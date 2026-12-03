import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133752__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xb1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xf5f50000f5f50000f5f50000f5f50000f5f50000f5f50000f5f50000f5f5
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0x55555555f5f5f5f555555555f5f5f5f555555555f5f5f5f555555555f5f5f5f5
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8080b1b18080b1b18080b1b18080b1b18080b1b18080b1b18080b1b18080b1b1
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x91919191b1b1b1b191919191b1b1b1b191919191b1b1b1b191919191b1b1b1b1
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5f555f55f5f5f5f55f555f55f5f5f5f55f555f55f5f5f5f55f555f55f5f5f5f5
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x55550000f5f5000055550000f5f5000055550000f5f5000055550000f5f5
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55000055550000ff55000055550000ff55000055550000ff5500005555
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00ff3300003333cc00ff3300003333cc00ff3300003333cc00ff3300003333
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xdf91df91b1b1b1b1df91df91b1b1b1b1df91df91b1b1b1b1df91df91b1b1b1b1
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x808091918080b1b1808091918080b1b1808091918080b1b1808091918080b1b1
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc00ff1100001111cc00ff1100001111cc00ff1100001111cc00ff1100001111
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5f550000f5f500005f550000f5f500005f550000f5f500005f550000f5f5
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc80df918080b1b1cc80df918080b1b1cc80df918080b1b1cc80df918080b1b1
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 5), (3, 7), (6, 4), (6, 7)]
def r1sG : List Nat := [1, 2, 1, 3, 6, 6]
def r2sG : List Nat := [0, 0, 5, 7, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (1, 5), (20, 4), (21, 5)]
def r1sG : List Nat := [1, 16, 1, 20, 21]
def r2sG : List Nat := [0, 0, 5, 4, 5]
def mpG : Nat := 0x1f
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6b15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x394
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_37
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (37, 5), (33, 32), (37, 36)]
def r1sG : List Nat := [1, 1, 37, 33, 37]
def r2sG : List Nat := [0, 5, 5, 32, 36]
def mpG : Nat := 0x1f
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_37.map (· &&& dom_37)
def goalM : Nat := goal_37 &&& dom_37
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000000c0000000c2200000022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 38 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_37 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_37 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_37 goalM u ys) : RunD dom_37 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_37 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_37 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_37 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_37 roots_37 goal_37 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_37 goal_37 := by
    have h0 : isConstB dom_37 goal_37 = false := by decide +kernel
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

end S_37

theorem low_37 : Lower dom_37 roots_37 goal_37 4 := S_37.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (16, 0), (1, 5), (3, 7), (6, 4), (20, 4), (21, 5), (6, 7), (19, 23), (21, 23), (22, 23)]
def r1sG : List Nat := [1, 2, 16, 1, 3, 6, 20, 21, 6, 19, 21, 22]
def r2sG : List Nat := [0, 0, 0, 5, 7, 4, 4, 5, 7, 23, 23, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 25
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfadbc351e6ecabc6e48675a6d86d7213c6af4623b9131d42a6dcdb7a8a1670c087f6a35c878286a9785844d07638776c6fc92d07623768e05ec46444588a62395885da2754de3b0753bbe8a5319304d213e0678d11c09a290a3360e608139382002f8e5c
  | 5, 0 => 0xe75ece4ed86d7213d0b7ba92c2772336be8db99ab98739f5a7c90e059907ccfb8a1670c087f6a35c6874ab8064332150521f5dd5435130c239a42a1b1475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fff00ccf000f0550055ff0000f000a0cc00ccaa00aa
  | 0, 1 => 0xf500f55f005fe000e0ee00eea000a00a000a3300330000ff
  | 0, 2 => 0xff00f0fc00fcfa00fa000033ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1bc2441812741948941840e40816841b42043040b41848741b02b41840a4281284080e84284884304074314244188204
  | 4, 0, 1 => 0x1c82b428411480c2b41840b41816941bc204185644184074194244
  | 5, 0, 0 => 0x194205a806102d2832840a32b02051cca102806508100328128328407500c203a00650910722840a619420580ca10280a1021006284083284045
  | 6, 0, 0 => 0x194204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x21fff6de0966ec4cc0b32699
  | 0, 1 => 0xde6b7fda0fbb4802194cd13b
  | 0, 2 => 0xfe4ff2ff9009edd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f10ff8067e00f98f10f98
  | 0, 1 => 0xfff067f98f98f980000ef1ff
  | 0, 2 => 0xff8ff8ff80eff98
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 4 => 14
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xea68d6dfdfd5357fb98739f5a7c90e05a1f2cdf06784440e4ba2125c4599c61d435130c241ed9eeb39a42a1b27e5fe2b19cdaf8417eb0134
  | 5, 0 => 0xfe4b2921bf0ce86eb9049c2f9b50d43d89d416e16de027f7155da402
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1122
  | 5, 0 => 0x46
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 5), (3, 7), (6, 4), (37, 5), (6, 7), (33, 32), (34, 32), (35, 39), (37, 36), (38, 36), (37, 39), (38, 39)]
def r1sG : List Nat := [1, 2, 1, 3, 6, 37, 6, 33, 34, 35, 37, 38, 37, 38]
def r2sG : List Nat := [0, 0, 5, 7, 4, 5, 7, 32, 32, 39, 36, 36, 39, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 43
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4d7f20fc
  | 4, 0 => 0xfad95aa6f8f122a0f6c07d10f027716eeb0a78f0eaf54d3aea1d2f46e7213d63e232a2f9e1c9923ddf3f491add571114db6b3943d014bf7ecb872bd7c7fb9ddec694e452c5a79aa8c12d48f3bc2b591ab6f5a4a5b18e0946a32d99f7a1a9fbda9c4232de9b5b931995f3f7ba8e460dcc8a847eb587ebf7b47ea6ce1f7cde2aef70a0ee8d6feb97c76ec2c0b3630cbc93586896514b7f51413d9f30b02bf217322a11f6340a789a530890624d
  | 5, 0 => 0xc694e452bac9b47cba6e77ceb8e17c76b6f5a4a5a7119739a58940fea25e47989b5b931992bf07eb8fe2317a8ac538fc76e5fe7b717e631c708f56693e9727f53bfcf2ea2b6625b4
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5f0000005ff000000000ff000000cccc000000cca0000000a0f0000000f0cc000000eeaa000000aa
  | 0, 1 => 0x3300000033550000005500000000ffff00000055fc000000cca000000000e0000000e0ff00000000
  | 0, 2 => 0xee000000ccee000000eeaa00000000f0000000c0ff0000000f0f0000000f00000000f0f0000000a0
  | 0, 3 => 0xff000000f0ff000000aafa000000fa00000000330a0000000a00000000aaf5000000f5aa00000088
  | 0, 4 => 0xfc000000fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x1000cd409410044c2100410048d430210e4084011421010040803cd408438d430210042c210041000ca42091004204007418400341440034
  | 4, 0, 1 => 0x14210e4204392408401a420238f44c40124204003421910041005434084018420401241005524097100408054f4216103420210e408454e4
  | 4, 0, 2 => 0x184012414401242000cf421d10342040ce408600f421910e42003d2408401c420401b408610e4
  | 5, 0, 0 => 0x22008401401421004008100490020200f4148084014808400350080843908084012521d084014808400e5008084010008401547c8084014008400d4202584015e2021005
  | 5, 0, 1 => 0x81000d000861004
  | 6, 0, 0 => 0x2021004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaf7fc20ffeab5a5083c70ad7d6ad
  | 0, 1 => 0x5296952017fff2fde9420f1c3fa0
  | 0, 2 => 0xffebfff5a83c70febc38f0143c20
  | 0, 3 => 0xffc3fadfbf40050a3400df5c96a8
  | 0, 4 => 0x3f7a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x364fe00ff23248c9b3e7cc9b326c
  | 0, 1 => 0x36dcd9301fff93f923200c9b3f80
  | 0, 2 => 0xc92326cc803e48fe0c18301f3e6c
  | 0, 3 => 0xfff3fecf9f0037000006cffff248
  | 0, 4 => 0x3e7c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xedf04ad9e90d1534d8a9a924d3f2299cbb4da4f5bac9b47cb8e17c76a711973976e5fe7b717e631c6d592d15480b2d214504d59a3e9727f53694e4722ffd691d2ffabb1e2533875d1e5b4ca90f8653f4
  | 5, 0 => 0xc4a547d2a7717904661cc8035e2627a4385d57c42b3eec7d195b4b5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa45ef
  | 5, 0 => 0x2a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (37, 5), (9, 8), (9, 13), (9, 41), (45, 13), (33, 32), (33, 41), (37, 36), (45, 41), (45, 44)]
def r1sG : List Nat := [1, 1, 37, 9, 9, 9, 45, 33, 33, 37, 45, 45]
def r2sG : List Nat := [0, 5, 5, 8, 13, 41, 13, 32, 41, 36, 41, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 13
  | 4 => 70
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeb2119cfdc067250cb72d0cdc7b34421c043fa3fb4466fe9949826e76e2d0f9f46abe82031b0a09328196cb7237b141000e1cb5c
  | 4, 0 => 0xeb2119cfea773f6ae1881e21dfb7a866dcaa443ada8d27a2d28f0753c8943edbbbebc898b619c79db55469d2b1f91fd6ab0508a0aa92a9bca869fa09a69388dda2a06c6aa1f077c0977cfcbb96742cca95edfde595b0734f9325444c90f4249c8f65b7a088bbb10786e53fdb8325b32f81bc4b2e802d4c587fefc1c279d9e81e71248e4e6fd065af6d99e3ad6d6501a26bd0124266aef32f6105323b604178c05d674b9b5d45a58f5c81ec1457d93220561e0fef50ee41a24dd77ead4c18468647b9d60d44e390f243b2aaef400b2c143ce9db2f39c93d9d382ae91e346b5c7232cf9561313ff8a02d806bf42733b7921868841e17f49c7214a8f7720a4382de
  | 4, 1 => 0xff1d27f0fbaae5a5fb545d4df5d6afa0f482d151ef26f23f
  | 5, 0 => 0xddb0cf78b77acba7b2d38d4ea8aa46bba69388dd9877aea990d2d7508c23bb3080b37b3d7fefc1c271248e4e6f5bcf956d6501a26be951bd57d9322050ee41a25044673d47453ff33816cd201ab71f56111e74520d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000000222000000000000c0000cccf2300000000088880000888b33000000000c0c00000c0c111100001111
  | 0, 1 => 0xc0c00000c0c20200000202cc800000000202000002020cccc0000000303300003030cc000000cc0313100003131
  | 0, 2 => 0x8880000088833000000333300000000cccf33000003330cc000000000333300001111ccc00000c0c303000000000
  | 0, 3 => 0x88000000880333000003300cccc00008889313000013130000000088880330000003344440000ccce20000000000
  | 0, 4 => 0xc0800000c08323200000000cccc0000c0c003300000000c8c80000c8cb03000002020cc800000cc8331100003311
  | 0, 5 => 0x333300003300cc880000cc8b322000000000c0000000c0002200000022c8c00000c8c000300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x204334500cc20cc30833cc91ce33410ccd0cc32ca0cc9207304318c10c531010cc20403
  | 4, 0, 0 => 0x431da42410d942d604345010d540431d842c10d742431cc42431cf45810d542d40cc42d40cf44c10d542d30cc45010c742d30cf44890404
  | 4, 0, 1 => 0x2c90cc404369542411c042c90cf42de04342d404042c331a4243315474904742c33da42433d542410c742c90dc42d404342d304042410db4
  | 4, 0, 2 => 0x26304740437d542c920042c101a42e0040424101542c37cc42c988342c37cf42e10cc42c930042c900f42c920342e004342410d540431df4
  | 4, 0, 3 => 0x2043308904342d104342e904342c10e842c204344c140342c17c042c98cc42c99c34266043494940342c10e4450204342e104342c90404
  | 4, 0, 4 => 0x4c10c74b0904342c90ce42c33eb448904342c10ea4
  | 5, 0, 0 => 0xb2410d2e2c9043500b04369002410d5400b243310b2410d5500b2433d0bb4904350090431d002d404342d42410d4b2410c7500b4c10d0b24140352c9043314b2410cf5
  | 5, 0, 1 => 0x2c98c10d652c9043500b0437d0b2410c0500b241011d2c90435
  | 6, 0, 0 => 0x2c90434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4e441bbe44fffe44e44000
  | 0, 1 => 0x1bb1bbe44e44fc4fc4c78e44
  | 0, 2 => 0xe7cc7b03be7cc40fc4e44e44
  | 0, 3 => 0xc78e7cfff1bb03b38703bc40
  | 0, 4 => 0xe44fc4fc4384fffe44e7cc78
  | 0, 5 => 0xffcffffc4038387e7c183
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5205200dff20576f20a56a89
  | 0, 1 => 0x5a9520d20056fa0ad6d78adf
  | 0, 2 => 0x576d7f05ff7ed20fa9f76a00
  | 0, 3 => 0x570f78ff6fa9056287adf520
  | 0, 4 => 0x856f20ff6280f76a56d7eff9
  | 0, 5 => 0xff8d7ed20528006f76081
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa516518cd1b05feb2d38d4eafb055569ea7503d90d2d7508bd349dd80b37b3d75e3805f43fba32d3816cd201bc82dc61944854e17fe20a208a80270
  | 5, 0 => 0xda2fe0cab229b2e98009a0d8376cf2bb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000330000, 0, 16)] (by decide +kernel) (by decide +kernel) low_37

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (9, 8), (24, 8), (9, 41), (33, 32), (48, 32), (33, 41), (56, 40), (57, 41)]
def r1sG : List Nat := [1, 16, 9, 24, 9, 33, 48, 33, 56, 57]
def r2sG : List Nat := [0, 0, 8, 8, 41, 32, 32, 41, 40, 41]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [62917932220416]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfbc2baf
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030300000000c000c000c000c0303000003030000c000c000000000202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0c734ac02b5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e7000e4290
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (10, 8), (24, 8), (10, 42), (26, 58), (34, 32), (48, 32), (34, 42), (56, 40), (50, 58), (56, 58)]
def r1sG : List Nat := [2, 16, 10, 24, 10, 26, 34, 48, 34, 56, 50, 56]
def r2sG : List Nat := [0, 0, 8, 8, 42, 58, 32, 32, 42, 40, 58, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x696907b1
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050500000000a000a000a000a0141400001414000280028000000000404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a3ceaaa00575
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3cc20f30d30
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 5), (3, 7), (6, 4), (37, 5), (6, 7), (9, 8), (10, 8), (9, 13), (9, 41), (10, 42), (11, 15), (11, 43), (14, 12), (45, 13), (14, 15), (14, 46), (33, 32), (34, 32), (33, 41), (34, 42), (35, 39), (35, 43), (37, 36), (38, 36), (37, 39), (38, 39), (38, 46), (45, 41), (45, 44), (45, 47)]
def r1sG : List Nat := [1, 2, 1, 3, 6, 37, 6, 9, 10, 9, 9, 10, 11, 11, 14, 45, 14, 14, 33, 34, 33, 34, 35, 35, 37, 38, 37, 38, 38, 45, 45, 45]
def r2sG : List Nat := [0, 0, 5, 7, 4, 5, 7, 8, 8, 13, 41, 42, 15, 43, 12, 13, 15, 46, 32, 32, 41, 42, 39, 43, 36, 36, 39, 39, 46, 41, 44, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 12
  | 5 => 72
  | 6 => 83
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeb119449e77cf7b5cc49f1a8acebd891ac520a3b80f570d27182d48f4d4e34874adefcca485a8b5d1e4afa45168a6367
  | 5, 0 => 0xe7130469e48a8095e3f455c6ddb8521adb2522cfcdbdb488c85013f4c807c373c70988d5c2894aaebdf12f0bbd7bdb4eba88da41b7b17cc0b6bcfae6b371c3aaaa652600a8bcd4b4a8446f49a3afc6269fbc9ef99bed8c9296ed3c6691d6f82a907949298ffa53ce8f6cddfe8c322c8f8c0fe4ea88b8b24b85505888821294d17ad99ba473d4e654683a5af267d2b18067714778645f12486336546e628879105c7fa4045c0f6e165ac1016b59ab46995412845953a8910d4bfc22cd47b6044a4566e8093d06e3c4371fd3e5371896cc3712b4b12cc0eefc2bf6e858246b0ba324541490236e979311f3255f0c46e6f50b674b41065899fd00a6b81b008bdde1
  | 5, 1 => 0xffd7ecf4fdcf4d87f8df4076f3eb527ff3b8b91ff323bfb6eea3818feb8d48c3
  | 6, 0 => 0xc640d33dbfeb6912bfd1519dbdf12f0bb56b9880b4931f91aa0e7879a99c7068a8640d78a58c2fe5a568b28ba3e855aea3ae2370a37fac289fb6d0a99fa9b1759da81bad99f2ef8598fa57c198cbe07998c5d9dc8f1154ce8db76d598932a25c7fa40e6c7df175d9794e7baa77a410a96eef96c16e9aaffb6ce020e06ccdcd16683a5af2680be3aa6619a163643bcb1262887910626ee82d6199633c60e5074d54ddcc1a50ae33c74ff25d8b4970cc8e47baaf7343aa6ef03c2024113afda5203752c90a374878f83654b14c3602a4dc337bce433321440530e710b82f9f757d2ba0e59d28eb49ca246b0ba323941d5b20487984137fdc2e12a2c9fe09e86dfb
  | 6, 1 => 0xff34a24cfe6d716efdcf4d87fb1f86a4fae0e8cefaa79ad1f93e1e1ff69f542df3b8b91fed5a32ebe35cd0e7e1e2cd2fdf321008dcbcbfbbd628af5ad4683e24cf99e309ce74a57dc8a5e75a
  | 7, 0 => 0xdb303c9fd975ad84d0d157b6cec1e1d59e01e506983672417f3856a26bca2ef02c66de4114f99a1c0bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafa0000fafaa0a00000a0a0f0f00000f0f0555500005555ffa000000000cccc0000ccccaaaa0000aaaa5f5f00005f5f
  | 0, 1 => 0xa5a50000a5a5aaaa000055555a5a00005a5af0f000000f0f005f0000ffffffff00000000ff000000ff00cece0000cece
  | 0, 2 => 0xffa00000ff00ff000000fff0ff000000ffffffa00000ffa00a0a00000a0a00000000ffff005f0000005f0f0f00000f0f
  | 0, 3 => 0xff000000ff55ffff0000a0a0f0f000000000ffff0000aaaaaaaa00000000ffff00000f0f0f0f00000000f0f00000a0a0
  | 0, 4 => 0xf0f00005f5f000000005555000000000f0fcccc0000eeeef5f50000f0f0f5f50000f5f5ff000000ffaa050500000505
  | 0, 5 => 0xf0f00000a0affff0000f0f0fafa0000aaaaf0f00000f5f5ff000000ff0fa0a000000000ffff00005555555500000000
  | 0, 6 => 0xfafa0000f0f0ffff0000fafaaaaa0000a0a000000000f0f000000000aaaaafaf0000afaf505000005050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28920640c2050428908f424508e428908d40c2184424c081408118b428920040c708640c508440c20404
  | 5, 0, 0 => 0x789742054a54205052890864d49084412570909b194a2421135689081654a258081529708119561420525545084494a542046550308119490861125242053494a1420515
  | 5, 0, 1 => 0x2892014d4a5450845289086115c2426d052898c211541420525282046454a2420535283081194988211252a1142054a5020505003142050a2452015289086814a7c50815
  | 5, 0, 2 => 0x54204649540c508152ab142055e24206a5a49142a14908101252890804d498820525294142114a24206752891c201491426e6525d081954a502040529614205491640525
  | 5, 0, 3 => 0x289201414a24206f5289164056e25d084554205049491c21925289882194a242004550204649496020525289882115c25809b52941c2194a26d0865003081190a26c0815
  | 5, 0, 4 => 0x2890b14d4a242040584508149431420465289882054a5021845289602114a2620b05
  | 6, 0, 0 => 0x2890b1050678a2450816247142052670a245084628908118462890814136289885081600a24708652891c2050600a502046500a25808152891420666289b45081602e25d081528908141267091420526
  | 6, 0, 1 => 0xa2421845b8a24204662941420466289081110600a24205352891c508462891580816289142128670a2580816b8915d081668a2450816289142112601514205252450814b2600908119252891420406
  | 6, 0, 2 => 0x289081180678a242046600a2421105b8a24205062450814b36289742046628908141962898820446a4a2450846289142065624508119262890816c662450811126289081190600908141252891c50866
  | 6, 0, 3 => 0xa50508152891420746289742050600a2620845a4a24508162891420606245081412600a54508152890816d0628914207262891421846289142c4160091421125b891420526289142053670914205b6
  | 6, 0, 4 => 0x28988508462891c204662891420736289d85081628915d084600a26208152890811aa668a242050628908119262891426c46d4a2450816289142110601c24509b5b8a245084670a24204662891421306
  | 6, 0, 5 => 0x70a2420506289142070600a2420405
  | 7, 0, 0 => 0x28914204660091420525289142044600a242050500a24204652891c50816289142052670a245081628915d081628914205b6289142050600a2450845b8a2450816
  | 8, 0, 0 => 0xa2450815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd7f6fde5008020ff03c0701a2b4952e50080201aeb795ae5d4b6ad1aff7fdf
  | 0, 1 => 0xe5288922e5d7c9721ad776ddff00bfaf1aff7fdffffc8020e003ff801aff7fdf
  | 0, 2 => 0xe503ffa0e003ffd0e003ffdfe503ffa000d4368d00037fdf1afc005f00fc3f8f
  | 0, 3 => 0xe003ffd2fffc8020ff008020fffcb6ade5d48020fffcbfaf00fc0000ff008020
  | 0, 4 => 0xff7fdf0003495200003f8f1aeb7fdfff2bc070ff2bc972e003ff8d00280902
  | 0, 5 => 0xfc368dffffc070ffd4b6adff03c972e003ff8fe5008020ffffc9721a280000
  | 0, 6 => 0xffd7c070fffff6fde5d48020000340500000368de5fcbfaf1a034050
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd3f67c8c41926cdf43d27c532e4993fcf22c009ce33848acd1b66c73be6d93
  | 0, 1 => 0x8c6d9befacd0659373926410df420183030dd3fffffe2c00f0b3ff80bcf33c48
  | 0, 2 => 0xfcf3ff80f0b3fffcf0b3fffffcf3ffec209024000001d3ff030c001320bc2d83
  | 0, 3 => 0xf0b3ff93ffffbe6cdf420000ffffbe6cacd02400fffe2d8320bc2c00df43926c
  | 0, 4 => 0x20bc6d9300004193000001839ce3ba6cdf6fda7cdf6fdbfff0b3ffec002c0983
  | 0, 5 => 0x20bc2c00fffffe7cffd3b66cdf43d3fff0b3ff838c400000fffe6d93532e0800
  | 0, 6 => 0xffd3f67cfffffe7cacd1b66c0001d27c0001926cacfdbfef53024010
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 106
  | 6 => 185
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf7442a1feaa3bdfadbf4883cbed31315b6bcfae69499b3923f459f2931760dda
  | 5, 0 => 0x9e01e5069d8c625b9d21200d9cc5f8c49c82c9f69b92291b9abb0586965ead8593c45f89928514f2917b94b38841deac87118744867ce0f085d467c0856cd4b5835002927ca7534a7b244cc67a1c3a707888607b77a440e2770e328a7026a4b66fa4431f6b5d8e7569727903675995f964f23adc609723715e3e476a5bb40a9f59ba30df54070b674f06653049b63bc447f2900147baaf73465417d64170ff043e567cc03d9c2bd43ba04c273b576e7936bd3355343fe858319f5b86310161f92f50551528eb49ca1e46686118dd5d5314ef6d5d10752dd70f8615460ae04f580aa2fc740918569a06e8b87e06c8027605fd3686058fe465052e6d76004b54a4
  | 5, 1 => 0xfe785e44fc5c8675fbd7d172f9d52d77f369625ff2a7cd47ee9f86a3ea239fa1e5fa791fe55a6561e4bfd567e45af6f6e43552a9df4d8796dec61877ddcec353db5d035dd9e2ffa5d9a72b47d98186fad975ad84d91a4a0dd732427ed24569e3cec1e1d5cd625111c7110009c22de737bda1d84bb7d18413b6d93705b625d094aef84b53ad6bcaf6ad675019a99c7068a8e72e78a8c18a2ba3a45cbea30fa849a07541eda0643fee
  | 6, 0 => 0x55e94f9355d9e0475580c9555014fdb04ec423294c7768a74bf1d4da4b8a6aaa4a9c2911463cb7eb4617139e45e89c5645dc8d8144dfc19e40f974af40a7d96c3f84ea353bc4c09a3b576e793b28c1d23adc66a73645a90036255c0235f94dd532acd744315a125c30d6ffe22f3d66202e016b932d532f8b246710b721de4b0821c360111facb8561f7033c91f5500e11cfb32361cb071271bb76bd819fcdcbd18baf7fa14bc681a12550207117b9b0a115886ef0ffda3820f49110e0e7023560d8a78630cf9cc920bf0396e0a68c50309bd6021098d0a84097b2278075a67fa06a6168f0641460f0628cfec0585ac3105427a1e053fdb7b0514ee4f0352024a
  | 6, 1 => 0xac6dc0fdac515e29ab6c1705a9b31502a892be35a848e060a835d8cba8076183a3a686d7a352bff9a32448b1a1ed23199f1817309eb346b09db35b6198f2bb2896ac9161958f6af29001bed48f6d2d8d8bf6bb2a8aafbc5e8a37eba789bd03a787659d5886e3004085a5f078855cdd6b80538a1c7ffebd7f7f841ff87f3856a27dd631057cb1d1a97c3a39737c1ba1ea7a2ae74278f318337788e3917738891876af7862759fbe6d752a9aed7436c2fc73774c1c735d5bff71f6c462719924807167d63b6e94334a6d13ab906cee0d7a6c84bd696a6fe817697534116832be5967243b1366e558d1604338f95ec168625e850c2e5ac8c95f5929e4ca5916ad99
  | 6, 2 => 0xfd811e5cfa8c0fccfa4cf9fdf7665bf7f5a92930f3adac55f34f8eabf2ac3561ee27fc4eee03d179ed7d5891ec8120f5eb7fc965eaf55d81e4de95fbe3fc6b4bdf16e2f0dee4b000de89143fde5a4849dd60eb97da8bdfaeda270f2ed8bda17ad7c2ee4fd70574bbd6bab829d2ad1fe8d0d157b6cfd813ffcfc0bdb8cf73437fcf0cd2a7cef53eedca851d4cca29b9d5c9cc12fdc70e3ce8c6174aa0c066cd23bfbf85dbbdcaf761bdc60a32bb9bf1d4ba3560b2ba05fa9ab98a0a69b942854cb88456d4b83c4765b79f8e82b6522288b37fd439b317d927b2fcac0fb2bc75b0ae962dd4
  | 7, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfd91a4a0dd37ae575cb56f506bcaa8a54a7be4e76a2db35a48151f4be7bde9db267219c70578aea253f42ac8c3c6da0a33c08d0233b576e7914de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x104402000030080201000000e10100410c12000024402201003240e20100314c4200003240a201003440a201002440e200000080e20100048402000004880201000080a20100144022000000000000000008010100420c1201003248020100304c02000030402201000280e201000000000100324c820100244402000020002201000080e200000400a2010000000002550400e3010034080201d424440300
  | 1 => 0x40100000000210100000c0101000000610000000c110100000c01000000002100000000e10000000c110000000411000034402200002400e20100320022010034480201003040e201002000e201003040a201000080620000300022010020480201003200a201000180e20000304802010004006200003000a201000400e201003208020100324022010010002200001000e200003440220100304c0201
  | 2 => 0xc910100000c4100000000a101000008110100000c510000000c8101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc1010200080
  | 5, 0 => 0x3464c092e58a95284c910244480f1c1c683182c50614244070c14204
  | 5, 1 => 0x44988832e4cf9b100cd964a0d22312884a0288501f3c74391386c49b
  | 5, 2 => 0x20c42a0604cbb05eb95095ab152c1c390ab44208a154594a30ea09a7
  | 5, 3 => 0x89d6a0c4b46659901
  | 6, 0 => 0x720dc0f3afdfb87ef1c1d7225e3b7cf5e0f72edcba72e480f7075bb6
  | 6, 1 => 0x7e41d437ef07b97a25cc13a3ce8f203c843850dfc220f84897f0601d
  | 6, 2 => 0x1f0c49d063df9d770dd107c75f3886f9f44870dc0f70f1e3c0674809
  | 6, 3 => 0x7cdc1c37cf1f453afa2bf7efdcc306e4789200dc423afa2893a41e38
  | 6, 4 => 0x86f5e3978f9e403a0e00f06f01b807004bf7eec1bf72f5cbe06e1ec3
  | 6, 5 => 0x3860e23878407c0720e1897915fb91efc4b870e1b3e
  | 7, 0 => 0x20244891240809122481012408102040809
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 83 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 83 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (16, 0), (1, 5), (3, 7), (6, 4), (20, 4), (21, 5), (37, 5), (6, 7), (19, 23), (21, 23), (22, 23), (33, 32), (34, 32), (48, 32), (35, 39), (37, 36), (38, 36), (52, 36), (37, 39), (38, 39), (51, 55), (53, 55), (54, 55)]
def r1sG : List Nat := [1, 2, 16, 1, 3, 6, 20, 21, 37, 6, 19, 21, 22, 33, 34, 48, 35, 37, 38, 52, 37, 38, 51, 53, 54]
def r2sG : List Nat := [0, 0, 0, 5, 7, 4, 4, 5, 5, 7, 23, 23, 23, 32, 32, 32, 39, 36, 36, 36, 39, 39, 55, 55, 55]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 183
  | 6 => 123
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2fc81ff5e593f64
  | 4, 0 => 0xf95561fef4264efbde00f72cd347e732d0dbdc0dcfd8a293cd3c9d06c743b3eec622744db348da69b2d98238af04ee5ba11526bf92c7526c879d747b86c554585d7d844353810f004ac6e1964990806d477cc4d332a07153312c96e12284dba71ea597ce0527b90b
  | 5, 0 => 0x5abcf18d59a7fbdf57da4b24564f041f540fa95053f0547b533f623d500091dd4e300d7f4a5eed7b49e3205649c342ed494c56c3488a720147e9cce5453857c83fc224e33e6c27083d20050d3cf2b6523ca844f03c2eb1733a540fb239eb185539ce728a38d1b1713873aed83783559236ad668833dede7b322b6e2731467b74304074ec2eb79c0f2c76de192c33bd772bd8e3e02b5278d728f4ed17272468b925a9b5162502796723ad25f1230b35bd22d77b901e65c3d21e2da31e1d40c8971cb8415817b9423b14a84fe01495423913306b9a116afbff1160608d1109f322101bad780f9514680f57846a0e875cd20e5085a70c0ef2c1080fd4eb01956e55
  | 5, 1 => 0xb761fc89b7069930b702b680b6a47099b1913521b13f6373b02750f7b0261a32aac4088faa0d13c0a97f557aa785382fa5b4b3d1a5733d19a4aac68fa46c1a02a167c6a89be657939a1274e497b127049498d9ed942ffa6993ff14a992d01575915ad95e8ff711ba8fe505fd8eec22088e9437b28c479de689aea4ae87c51b3e86f68bdc86c1b95a85fd88bb859b0d877fc77d477eff06bd7cc544177ba3cb3e7b44a7de7b31cc437b26855a7b1d297c7ab441cf779dfeb476fabc7673230d71720567326d2455a367e07d426792f4a0669a4d426616d6896613b43265df279165d52bf963a1244a6373119062c85bed626d0b085fdd56375be4a66a5ac0c3a9
  | 5, 2 => 0xfffdf544feca5dcdfca1812bfc8c1c49fc2f6ce1fb41c362faeab9ccfa927b35fa13ba24f7f7315cf4e43a9bee1ca843ebb4a0bbeb1779b7e833e052e7cc0585e79e3ee7e744e0e1e679e6e1e670c85ae663d545e59b5ebbe56e1000e4e2c678e38ad18ae34fd2c0e2c63db0e1a41161e02d4478dd752ba6dd405924dd32acfddc50306bdc1db74fdba86726da3a6357d9c1d522d96eeafad8a1bf30d7beb907d732f5bdd683ad0fd3cdd285d199ede0d1707197cf2b154ccc063bddc7e72408c5741175c2a622dcc029506abe626b3aba1fc414b9dbba3bb92321f8
  | 6, 0 => 0x80050d457fb17ead7ee32e967cd87af27ab441cf79ebcb45790761c8783eeb3e7468deda73a3229272908bda6ddf7d246d263ee76cf22bba6b70d9b56b454bb368111a2b67e3cb7066643a245c37909259a8b12d5996289b5798c2a256438df55627daf555bb1330551d18f75496adee5159c67a4f577b814e2c26c5479e5ac5446534ef43306d573d7cca673c5175ab3aa3c6ac397871f0355327d8288066f3284bd6bb272081ff26e1bf172573a1f82485f8792182bb761e286fb218a5906f1760dd5a16a5b5d91599063013c0a5611161dd780fa80a5c0f9514680ccf06a10bee6b3e0a5e13fe066ea6de0211824901e5f4470176ab710174c22d0011d4d2
  | 6, 1 => 0xffc7e226ff3c613efe41c9c5fc8c323bfb68c60afaeab9ccfa7716b0f93dd9c5f2f9d09deda90527ece08e9decb5009bebabc705e96d8581e6a16543e25311a7dfe6ef12dd1e0fa6d70844bdd6e07269d5b51dadd2764d4dd1707197d0a5c8efcfc39190ceb77230cc58dbc6ca21c25cca141635c7af0354c4a0223fc120ea1dc0f55c1bb2b6305cb1913521b1095055aff00714a90bb25ea6dc21d3a6bd2373a622e161a5b0cd17a46c1a02a3e41fb8a2103d099b752a4b9b499c4990c641178f1cbef18e6426ae8dfb50e08c479de68a5d2de187e8588e8544b8f78289d7c08140193d811e803b8118f013
  | 7, 0 => 0xfc6186b5fab4a6aeede69525d1cd36f1d0a1e235aaf62263a3f876e69661eed3963660d17af1d1cd6e2182752932dee32659db28236d2b7b11927a61
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff0000aa00aa000a000aaa00aa00aa00aa0f000f000f000f5f005f005f005fff00aa00ff000acc00cc00cc00cca000a000a000a0
  | 0, 1 => 0xaa00aa008a008aff000a00ff000ace00ce00ce00ceff00ff0000000099009900990099ff00aa00ff0088f000f000f000f055005500550055
  | 0, 2 => 0xff00ff000f000fc000c000c000c0a500a500a500a55a005a005a005aff00cc00ff00ccdd00dd00dd00ddff00ff00ff00ccff00ee00ff00ee
  | 0, 3 => 0x5500000077c300c300c300c30a000a000a000a22002200220022f500f500f500f5aa00aa00880088aa00aa00aa0088ff00a000ff0080
  | 0, 4 => 0x80008000800080ff00ff005f005fff00ff000a000a33003300330033ee00ee00ee00eeff00c000ff00c011001100110011fa00fa00fa00fa
  | 0, 5 => 0x330000003300000000300030f000f000c000c0ff00ff00550055fc00fc00fc00fcaf00af00af00afff00ff00cc00cc30003000300030
  | 0, 6 => 0xae00ae00ae00ae0e000e000e000eff00ff00050005ff000c00ff000c0000000033003388008800880088ff00ff00880088f100f100f100f1
  | 0, 7 => 0x1f001f001f001f44004400440044ff008800ff0088e000e000e000e0f000f000f000c000000000220022f000f000500050ff00ff00c000c0
  | 0, 8 => 0xcf00cf00cf00cffe00fe00fe00feff00ff00cf00cfff00ff000c000cff00ff00800080ea00ea00ea00eaff00ff00110011ff00ff00030003
  | 0, 9 => 0xc000c000c000cff00ff0044004403000300030003ec00ec00ec00eca000a000800080f000f000e000e0ff008000ff0080ff00ff00500050
  | 0, 10 => 0x3305000500050005f000e000f000e0f400f400f400f450005000500050ff00ff00dd00ddff004400ff0044c400c400c400c4
  | 0, 11 => 0xa800a800a800a8ff00fc00ff00fcf800f800f800f8ff00ff00ee00eeff00ff00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x101066080803
  | 4, 0, 0 => 0x183808042e4cb05414042804181c095404240854181c0944184c9004224008040e0478441404284418380834181c6804181c48b4142408840e04300404042844
  | 4, 0, 1 => 0x120429f4181cf0540e04d1d4184c01c40e6c09a4202409940e2408f4181c6834300428040e043034
  | 5, 0, 0 => 0x4a1c0853aa303815475548702141a8c26242a85184c2804ea98389021546130a0122a50e240855181cd8548a303810a0d460746041a8c26582805188808508a30381008546070220ea8c0e800835
  | 5, 0, 1 => 0x581c08808a1c08500cd4610260402a926240885181c02438a303a300c95887120442871204d085184cd8110a303b0021546010a117a8712042ae50e2568110ab0389109146075658428c0e1521d5
  | 5, 0, 2 => 0x181c0857ea3038924f946070021228c7a042805181d1bc64a4c4bb0215461302141a8712042ba50e25c8110ae03890221460702dc228c0e042b652e4c08508ad438902154634021422ac0e042805
  | 5, 0, 3 => 0x184e38508a307010a1146078c04028c261403258a1c4810ab103810a115493021422b10e0428450e0429a08a30392020143ad021422c30e042805181e10100b0438902154389021432c00e240855
  | 5, 0, 4 => 0x521d00100aa4389109148931204428c0e3429d5181cd8848aa43ca02154607020c428c92042805188808500b2038902154b8702140293120429952e1c08808ae03810a11460712342aac0e6c0855
  | 5, 0, 5 => 0x584c4810aa3098924154b8702167ace0e240885521d18100aa43811011489012042a8c0f302a75181c28348a3008500bd46072c166aa60e042835181d18100a5c3854811460798582a87021404b5
  | 5, 0, 6 => 0xeb408500a5c3812c154b870214ea8c26800805a41c4810aaa4385481146511204428c26244245521de010aa309892c214607020cea91260428454a1c08508a303bc0215460737402aac0e040085
  | 5, 0, 7 => 0x701c08500a309bc021546132c1422a90e0429d5181c0853aab039b0221438902219a8c0e6c0d35524c08500a303c70b3d548736042ab10e0428050e0429a00a309a3020146130220228c0e6c0855
  | 5, 0, 8 => 0x184c4b210a1c08508cd54870200428c0e8d90458a1c08508a303810021461336042a8014240854581c48548a1c0850c1143a01204d28c0e0401c518f448110b20389022146130a90229726240855
  | 5, 0, 9 => 0x2e1c48110a303a32c01438972042a8c0ef00885181c4d010a3039ba02156131204428c26249085184c4c70aa309810a75460e12042a8c27540855181ea0110ab03810a1146071a14228c0e800245
  | 5, 0, 10 => 0x2624085aea5c3890a9146077815228c0e040565181cd8100aa4385009169071204428c0e8c027518380853aa3038964854622120442a60e042805224c08500a303a3009146071090228c7a042845
  | 5, 0, 11 => 0xa439b022146130ac8228c120442f5184c48538a30981002146070200ea8c0e6c0885
  | 6, 0, 0 => 0x181cd89021580290e242a45b0a43890215860740042846004498902154607128c2a4600303810a0d4607128cb056005c3810a11460712055056181c481114d860712152046181d0090a91860712042a8600a43890221460702140276
  | 6, 0, 1 => 0x181c4810021860702140326181d5890a91800c26242a45181d5892c15800c2624b055181c4810a8580290e042845181d5890221800c26240885b2a43890215861312042886181c4810a75860746042846181c4810b59861312042806
  | 6, 0, 2 => 0x303891091400c7a240855181c4851091802c0e240855001c4810acd460712140246181c085000d800c0e251b25181e6010a01861026240856181c48548718607128c2b26181ed09021586075604284600309810a1146078e042846
  | 6, 0, 3 => 0xa43810a014607120442462e1c4810a1186071204b08600303a30201400c0e044045181d1810a01860702144046196c9890215860712480856181c4c20215860736240886181c48548a1800c0e800805181c0850011860740042806
  | 6, 0, 4 => 0x181c0960a118607021421d6521c4810a1194874024085600311090215400c0e152045005c38902154607021424f600303bc0215460746f00856181c0aa0a11860712042cd6181c4810a0d800c26242b25181e3090215860713300856
  | 6, 0, 5 => 0x181c49202218607131c085600303ab2c15460712059086184c4810a1186134024085600b03890221400c0e0429d5581c4810a21860712042d36521c4a30215860756042806181c0854811800c12042af500309810a01400c0e6c0855
  | 6, 0, 6 => 0x181d0090221860702159046181c4810a71800c0e14024500e03890215460740240806181c48110f9860712042dc6521d589021580292624085500c43890215400c0e040085001c4810a69460702140086184c4a30215800712b40855
  | 6, 0, 7 => 0x148712042886181c4bc0215860702140246184d5890215860702582806003039b02214607128c0886181cd810a21948712042806181c4a30201860712044046
  | 7, 0, 0 => 0xc0e240885181c4810a21860712042806181d5890215800c2624085500a438902154607128c0856181c4810a1186074024085600303810a01460712042b26181c4810a9186071204b05600303810a11400c0e242a45
  | 8, 0, 0 => 0xc0e240855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe44e6234c9465a65b3241e41fb6fb3ff6ef776caac64920980
  | 0, 1 => 0x69928cf26f376caec77ffe10024c22a76ef7537c37c12cd266
  | 0, 2 => 0xfff28fc90488125930d6d3679f6ef7b5b759dbffffedffffff
  | 0, 3 => 0x122115c92c8b4824832922989df6df334c9441a65b21da9dc4
  | 0, 4 => 0x7ffddffffca329aa9cdfbbfddfb27b90110089ff3ff9
  | 0, 5 => 0x9108480023037c2641fff366ffaff934fb67fffee649a09c0
  | 0, 6 => 0x69b6cd905906fffc20dc9dcd60004669041043ffca21be9be4
  | 0, 7 => 0x24f22fc91488b9339a9b61ba0df0df000022277c26c1fff320
  | 0, 8 => 0xb2fb1fffdffefffee7fffe512fff0807dcfee7ffc289ffe10d
  | 0, 9 => 0x20a2097ffcc8801401bf75fb24900806f86e83913989fff360
  | 0, 10 => 0x4803001b7c37c1be5be29609307ffdddbd9bdcd245222
  | 0, 11 => 0xd30d90ffeffb7fc7fc3ffff77fffff2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe00e007c40003e23f3000e007077033fc47003e23c21f11f98
  | 0, 1 => 0xf88f087007003e23c21ffe000ffff3bfc47843fe3ff00ee067
  | 0, 2 => 0xfff003fc47843e3ff3e0e0060f88f087fff9dffffc21f11f98
  | 0, 3 => 0x770f7fc7f85c000000000188fffffffc47843e23c21f11e10
  | 0, 4 => 0xf88f087ff819fffc0000ee1eff88fcc7c478401dc0cfff1ff8
  | 0, 5 => 0x770f780007a3fe3c21ffe067ff8ffc7c7fe7ffffc200e01e8
  | 0, 6 => 0xf88fcc0000003ffc00fc01c000000f7fc47843fffc21ffffff
  | 0, 7 => 0x770338000003e23c21f11f98ff8f080000623fe00c1fffe10
  | 0, 8 => 0xf8ff0bffc7fe3fffc2fffe000ffff087c47e63ffc0cfffe007
  | 0, 9 => 0x7ff800001c00ff11f98f88f087fc7e63e23c21ffe060
  | 0, 10 => 0xf7803801fe23f31ff1ff80700307fff9df803801f11e10
  | 0, 11 => 0x1f11f98ff8ffc7fc7fe3ffff31fffff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
  | 4 => 4
  | 5 => 303
  | 6 => 260
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x60d5dfeb37b5cf532f105b260d7f9284
  | 5, 0 => 0x2f628cba2f01460c2df9b9732cabd22e291e9b8d28d6b54c280e3ec227f7fc642785e81a2641350524d30e0824ccede723c37dc923bd7c7023a427d8236d2b7b2306d6c221f2984921dc2aed216f736e2031b5b71c7fa5c01b149f37188c48b31844727a16e4cd0216dfc61016338da816063eed15bdd65d147003531324f570129b5c1a11d274d711927a611161dd781111520010f1d9f410d1578a109f3db60f5a8aa10ef9711c0e9e59a00e1cb8e90dd5e3160da2f9fd0d120cf10d0aad740c8ccfdc0bee6b3e0bd4379909b7aed108062a3f0660ddc804660172045e3732045ab7b0041f2e100315344002ff716702c293f301b7e2cf00dc438b0082a92a
  | 5, 1 => 0x63c6dd3c62f84dda5fc322925fb3a89e5c3790925b991b255b56c96d5adcd6fc570148f456c63b8856c118695688ab8a5663738a558a7c0b554343e0544554de54055a6853ff0dc353d3409453458c9a528e8d7f525275a4518fd5e24fe65e384f06fbbf4ee082824e3e45aa4e15d9da4e02a51d4c4409254aafcc9e49c8ecb149841e5745efdc38457bbfa4457b4cf2451f143f4382bbe842a76e824164b1233f8baff33ee8b4943e8bad683e25e0c33e2180b83d3f326e3d2181f83c5ee2363c555c653a6a11633a654f7b39f41b30385631d338086f3c380738bc36e76c8e3684df7a35709fa5356bb2ba33fa7a0433665024329d73f33217f7b030264147
  | 5, 2 => 0xa2e726e7a2d352d4a23472f0a1eb800d9f7cdcd99f205b759e14228f9d7ade059c6e7c029bd98b6195d97c8f94c3d8c09415c6c4920ef29e91a76846916a2f6b8ed4d19d8eb7f25a8e6426ae8d0525538b25719789aa8a6c895e7c2986fc4d1886d07320865354b5854e68748467ac778369ee8282d6f4578102893f80b7ab8b801f96c97f92e5147ee4d3187d1170ee7cec9b947cbfd4cf7af1d1cd7a8b7d147a8385077a386d33796d8cd878f7d0e8785acab777f336ab75e89cac75d176d174ada41f736e589d7335e43e7272d9b9712742f96cf706e86b9b1da76a8e60ae6a4aab3d68768046681c07a1674ff75465d92a6b655a8968642d26be6411762e
  | 5, 3 => 0xdc75d3b2dc37c1bbdc0b1684d9a7a17dd835f070d818a8f8d7e09c59d7d32872d718c218d542f57cd4f725afd3b39ee0d3935ee6d2ff8acad2d23c0fd18f9ef8d0a5c8efd0a1e235d06838f1d00141c8cf830ee3ceb5bc05cdde0878cd25880eccc23ecccc58dbc6cc38d61ecb51e0cbcaaff8faca9b2298c86bf323c55844a3c406fc3bc346c10dc2130700c2001480c131fe94be2690aebdb787e5bbb1cd10bb4d8cf3bafd0aefba5e2504b91a9764b7f49462b5c39720b56a2eecb2b6305cb2925d80b1f8d860add37f9fac764bf0ab361cd9aaf62263a90d2d49a8f59d02a748c978a73fe64aa5f077dea5e2e6eba52d3158a466e28fa3e8e606a37f2c39
  | 5, 4 => 0xff48975fff419536ff0bdc41ff0a2cc1fedecd38fd751e30fd354897fc895cd2fc75d48dfc6186b5fc4e9a42fbfb31fcfbc0e648fbb4b1b6fb64c439fa0b2f90f82452baf7e48358f795a6d9f75bdc30f7360e85f717d710f6d6b13ef26dfe9ef2175796f14437f4f141aa86eec746bded66e41ced041c1eec2e89dcea73e928ea623ca5ea2da5c6e9e6352ee9b8e673e79ae56de6e2dca4e5a2b26ee5812b16e4da3be4e0a262eae068ccc4e013ff4ddf003928def1ffdbdd472ef5
  | 6, 0 => 0x37e28eb737b848e4362910ed35c30c2e302266fa2f7892332e461a5b2de1b1662b6d16a02b4844bd2b02e9f02afc17e62acabcd62aa13bac2a4c06a42a2078a22932dee32914454a286f41022866334e26f894a926f831bc25dd97ca25cd91e9221606b121ce839f216887d120430dda1c43f5f219b9edac196f7ac4183709d6180b7bd4175d0260161751111570480013e822e713e4127213d1ffbe13a671bc113d355410aca41e10a4e7011085cab810710c501056e1ad0ee6e7850edbe99e0e50dca60da71bfc0d483d7209fa3b3c0728131f054f4b9b04a480a003f2196303bcd46d03b8edb302524f20024a52df020b9a4601505f720124d170007a1d53
  | 6, 1 => 0x75a9ceb274e14ff7744373fa7334bded704b57ba7036e84f6fbbb0286f1f8b2c6f149ea96edab9be6ed249926ebff4bb6e01e2966de3f2776c172eb56beba3996b56a610699422da68c866b2674ff754663d229665b74ec265a3174d6553873963069edd62ca05e46175f49860769a715f12804e5eeb8f225d0008a459a155e658d505c45718155056da9a8256baafed568436f953f1da2d53a251f45276fd38521aea635118d6724f3d47dc4eae918e4dd5ab3149ec9e6449a9e39047cf14f8477f15a4459eca2344a985df448462504458d44e3f65ad7e3f020b743d22f5d73cdfb9a43cbba7903c7becc63b9052d43b4c0d7839f23b443839529037f33d3e
  | 6, 2 => 0xab07f9e6aa84bb06aa83fa32a96ded2ca8d71a2ba82ef62ba6a2efcea5e2e6eba57c9232a542467ea3c9ec13a13b8999a0dd3c669eda41989c0908a29adf2fac9ab4e8d7990c615598e07dbf970843d39661eed39553c75a94a79c2994214f82940093189367956492096e9e91484bc791225c20904b9e868fd40b788f79c49e8f3cef368f028b4c8e9ebe7f8e5b9c1a8cef5f288cbfbcab8c5f2bff8bf2a1508ad5df288a3b6098869f6fdc861e251481d0acf681b750a6815488a880acfaac807acd3e803d00ca7fefaa6e7fcce0a17fbd10297ec455b27e36a1b87df95a5e7dc654b37cb261947c89c1b17c80eb007a847ae579d197a078d1490b7824b799
  | 6, 3 => 0xfab4a6aefa846335f8c743faf861e2b8f663b0a6eff69d78edb8bde4ed041c1eeb919360eaa6bd03e758b1cae6a2e22ee5e0426ce55b1352e4c5ec90e3e3d251e2ec55e1e0ba0062df4f67d6dda2cb66dbfaeb30d9d115ebd90ff314d887ca38d831a0fed7593dc1d7555260d6f7db0cd54afb05d47c4ea5d3806238d3461684d18f9ef8cf4fe8d5cd25880ecc73d91bcc65f649ca278bb4c8f7905cc8be71d0c65f6010c5933e73c53e9485c5095a34c4abecbfc404e3aec1ead472c16b656abfd8abbdbfb5a7e5bfb4eddebf2880febe4f6e8cbd1cf6b4bc67f6b4bc5f6c20ba43f2f9b757434cb14e5d99b0102358afbb20acae08dd4bacc825b8ac3a71be
  | 6, 4 => 0xff936efeff6fe744fcc6ecd0fb295814
  | 7, 0 => 0xf7570b67f150752ed8f9f269bf98b147bef1a836ba2e0454a5e2e6eb82092a6e67d0cec255bbd1f454055a6844608fe23ed5279039ccfebc27b801ee2352f7d61249c6e810d1578a0ed4e76f0893e0840322b61c003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8814406c521080d22011020400a2030100c406d110080d0240101b44842030000c2080031441024629018180a203629004069100880d20209018080a2042090040606028811a20510224041204689084084110080c000508180000005628804064120081102401020000000300000000000000080000000c00c5203
  | 1 => 0x408044060001840ca240101b14022036290a4061001880c2440101b1481203000000090131480c24401023140a20400004206c5018811a220102420c52044000440802018811000310221484204628044088000880d2003101a0006203429004068521080da2011020400a2048498a4070031481024629020080a203
  | 2 => 0x851040010820800104410000508200081104000042080021440c0020881800801040018a2060020040c002008200081103208144064101880d0a0510190402203208804080010040c0042081a040a2034280c406c52008110203101b140a203400144068500880d8a20901b1406203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x608080
  | 5, 0 => 0x305c7162a502132404311202040f1c3468c022c50412203820418284
  | 5, 1 => 0xe911a2423d0152648f823c64d8e1c34e881870c81100421b3464208
  | 5, 2 => 0x4c957a458b9688586040810515aa04454813a0899d50748a73898525
  | 5, 3 => 0x544c59c4ab0433243c08f5a4811508109aa24c943108bc122105ca30
  | 5, 4 => 0x74a958108496ad7205c283ac44266ed84300821a8e02a08b324bda2d
  | 5, 5 => 0x4054391af813d4a2042864f0ab93aa86b510ec68808201026e20426
  | 5, 6 => 0x4116811501cc63c8a2c4370e1251020441028493c0901a377e79435
  | 5, 7 => 0x9a123259828cae42f024b106cd0994dc1440a1013e1126402051c23e
  | 5, 8 => 0x281a009204413310c80883338b87801659b347808f5c818370250ecb
  | 5, 9 => 0x66792083a3081e208445c80c02
  | 6, 0 => 0xa05abd72d4acd8115e4d61126ad4105a9176e58b84054df52a22684a
  | 6, 1 => 0xb565b8110cc453105c45aa45ecd82f4ad96a764bd5a756d08945a909
  | 6, 2 => 0xa54a8d71222b53aa22e046752e57b221f09a14e859a95acd3a424237
  | 6, 3 => 0x2e24b886f469536f65f577c22a17a94ebb309719d77c20209ae10bb3
  | 6, 4 => 0xa85eb89080ac88accc459a811b89a74ab55b74d997b2119be2f5c257
  | 6, 5 => 0x7cf99b76724bb72e26d84b2229331140437b2cea3ea8f84496f5ec84
  | 6, 6 => 0x12cdf5ba5440b7a95ebd92c584be0351f16ae5c489b76443e094a9b3
  | 6, 7 => 0xae22c542d29f17a352a16a565f5408cc4542e22533a549f54a924b89
  | 6, 8 => 0x120a93e
  | 7, 0 => 0x23708ddbb76e11b84081023708ddb846edc237
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 183 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 183 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 123 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 123 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (16, 0), (9, 8), (10, 8), (24, 8), (9, 41), (10, 42), (11, 43), (26, 58), (27, 59), (33, 32), (34, 32), (48, 32), (33, 41), (34, 42), (35, 43), (56, 40), (57, 41), (50, 58), (51, 59), (56, 58), (57, 59)]
def r1sG : List Nat := [1, 2, 16, 9, 10, 24, 9, 10, 11, 26, 27, 33, 34, 48, 33, 34, 35, 56, 57, 50, 51, 56, 57]
def r2sG : List Nat := [0, 0, 0, 8, 8, 8, 41, 42, 43, 58, 59, 32, 32, 32, 41, 42, 43, 40, 41, 58, 59, 58, 59]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcd0ac8aa8629c577d08ced0092380d5
  | 5, 0 => 0xe4fac21b9545ce88908cb1e86ecbae4326d84b29
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0ff0f0a0a0f0f0a0aa0a0a0a0a0a0a0a00f000f0f0f0f0ff0f00000f0f0000f0a0f0a0a0a0a0af000f0000000000c0c0c0c0c0c0c0c
  | 0, 1 => 0xf0f0f0f00000000f000f000f000f0000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10574631043054432104
  | 5, 0, 0 => 0xa90575391055a63905390585031054
  | 6, 0, 0 => 0xa39055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3b3b7fdbdb6aa6a499fffffc4c49dd352730000199792
  | 0, 1 => 0x1ffe003303fc0007ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff3fff51d02aa2a000383ff00c01ff1f03fe3e0798780
  | 0, 1 => 0x1ffff03fe3fc00003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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
  | 4 => 4
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe754307dc69d35e4738596fb3863b786
  | 5, 0 => 0xcf7e460eaec74b755bafac8c208dcd170f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c4101c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40
  | 5, 0 => 0x2fe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 0, 16)] (by decide +kernel) (by decide +kernel) low_45

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (16, 0), (1, 5), (3, 7), (6, 4), (20, 4), (21, 5), (37, 5), (6, 7), (9, 8), (10, 8), (24, 8), (9, 13), (9, 41), (10, 42), (11, 15), (11, 43), (14, 12), (28, 12), (29, 13), (45, 13), (14, 15), (14, 46), (19, 23), (21, 23), (22, 23), (26, 58), (27, 31), (27, 59), (29, 31), (30, 31), (30, 62), (33, 32), (34, 32), (48, 32), (33, 41), (34, 42), (35, 39), (35, 43), (37, 36), (38, 36), (52, 36), (37, 39), (38, 39), (38, 46), (56, 40), (45, 41), (57, 41), (45, 44), (60, 44), (45, 47), (50, 58), (51, 55), (51, 59), (53, 55), (54, 55), (54, 62), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [1, 2, 16, 1, 3, 6, 20, 21, 37, 6, 9, 10, 24, 9, 9, 10, 11, 11, 14, 28, 29, 45, 14, 14, 19, 21, 22, 26, 27, 27, 29, 30, 30, 33, 34, 48, 33, 34, 35, 35, 37, 38, 52, 37, 38, 38, 56, 45, 57, 45, 60, 45, 50, 51, 51, 53, 54, 54, 56, 57, 60, 61]
def r2sG : List Nat := [0, 0, 0, 5, 7, 4, 4, 5, 5, 7, 8, 8, 8, 13, 41, 42, 15, 43, 12, 12, 13, 13, 15, 46, 23, 23, 23, 58, 31, 59, 31, 31, 62, 32, 32, 32, 41, 42, 39, 43, 36, 36, 36, 39, 39, 46, 40, 41, 41, 44, 44, 47, 58, 55, 59, 55, 55, 62, 58, 59, 62, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 13
  | 6 => 202
  | 7 => 339
  | 8 => 132
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc7f3ac0
  | 5, 0 => 0xfcee151dde61ae49de38dc21ddbccd07db88c0b5c8fe126ebec715a8a798be069d61c140936275a878e3392161972c691b24c2c0
  | 6, 0 => 0x578d7c6255d6a4db55c4d39e5309052a4fd51ce24fa83aff4f737b704f1d92414de485074b68829548893a7a4835393f47741cc446e79ea746048a3f45da0f7045317110423af7d240d3a2cd3ea16ca23b5cfef23b082e5b37512a8a3686ab18359e99a2347150733462eab931a3b0c2318402cc2e0e27082c6d27da2c40d06d2a9652ee2a8082492a61bdaa299109a4294e8a68282c65ab27720d4823bc21a32315db4221a865d6218f8c6d212acd6b1e524f1f1cd1ee0317eb03f115aff9161504458814430f641439453a12c964eb12c20752101eae640f7752f40f5fd7bd0c30518a0a8e481a0a08059209c4dd7106c7114305e376d105976bed014ae29b
  | 6, 1 => 0xa01455d0a001e7959f73f7109ea2e5799c9d873e9c1a15d69b6f6d719b416e6b9afdcf6c9a87633c9a6c163e9678914495b47bd79562efe794c75a87938067bf8dfc1c578dcf3a748d4491b68bd50541891e122784ad754a842b89b4840898fe83b15b92837725b1823172d882027b8d81e2e9b081d07b75816a7cf38114f5697f63de687b3832d677bbc08c772dd007737389cd7225ef35713a714a6f49d96f6f19cca66e1afe096d7798196ccdd6fd6b3a40b669ee8ee269b7b8786925ecc26888bd1f679cbe186238f73561464e055fb68be25fafa1015f26e13f5d1a6ef65cc2535a5cb42c435c794e9459f67feb59df37c5598a546c58a3f7e157b0af52
  | 6, 2 => 0xf2ab5983f086b578f05058f1ea85bdc1ea056636e986d3dae94b0dd3e928f3b2e772a3ede75b50fce6082f93e4321785e3ea2a81e3816661e303cdf6e144c9dee06f6197de5a5684de3b5545da591b5fd8ae62b1d6dd4613d61245c5d3f09480d3cf3014d2ee56bad266fb8bd150537fd0bc9dfad0a493b8cdfd02b4cc2be02acb9dddfcc8a011cec343f675c26e06e6c23df577c1b1009fc179aa38c0e6812dbfdf7576bebeb84dbbecb7a4b8f3c6f7b8abd9f3b6c8444fb5165039b441968db229597cb18b9460af6170bfaf3f3f50acf39c53abf7829baa45d825a90a4082a7aa0571a731c418a4dc7a19a387c9bca3483e18a22da152a177ae1ca067d746
  | 6, 3 => 0xffa0a9adff256868ff0d80a2fdf8e96ffa13b719f7969ffbf7779a2df6c16267f453ab22f3cc4ff3
  | 7, 0 => 0x34824e4b347150733429636f33e033d933bc261333b3dc6c31f34f6830edcd5f30a99e143098c381303a51782eee210f2d81375d2d7eac952c002f4b2b66e9a32adefa3b29edc53c29dab51829d34d2328fbad8b28e93f50258befc3255eaa5025044d27226360b6222383cc212acd6b20dc7ec91f0aa0811d6bed7e1c6686f6181b10ba17d58bc3178afc10170706f516ea9e3c15527e7c138bc72e1227f09d11f61ac011664cfb108dfb000fe584bb0f8878f70f5896ee0f4449ac0ed4fd100d0a77ec0c7772010979a5d30895d519086df8bb05674b48043d33b903afd08102c4fbd3021b96a101bcd5160183aeef0128f12700a31847009978f5002afec6
  | 7, 1 => 0x61c762736185b90f60e6e5d1605ea9185fd524815fc49dce5fafa1015f83829a5f1e84675f1837695cc2535a5cb715065b791fcb5a4010f259767d6958acce975830b881580aba2258039e4a55d6a4db54b21510544656545385f47e52d8e4855271f78f525acf8f5134061f50e251354fe6377d4fc4d3114f968dac4f09552f4de485074dd216cc4ccddcfb4b98ba534a6101f3499855c348b71ecf47ef23c547a969a646ba48254651693a459ded5345220b3b451526ee4362abf2432c864e424c735b40ffb329404296163f8948a83f4ff09c3e5acb203cfa499c3c54033b3bd1ee373b5cfef23899b8e138112901376f1ca136c90eb035bd9f70354c0f9d
  | 7, 2 => 0x87d866c987bf553887bbc82b8759260286de1e44860bfef68534d07984ad754a832cb6db813a78e98114f5698103242c80e8d7027ec9c7b37eb814087d40fb817cc86c177c8d73057ae68b8d79f15f8f79700e8a7968f2b279524c8176554d027588598474fb6bb774f44fdf7225ef3571e21fda710a50a570fbe2147098f8c1706fc19e6f987e2f6f49d96f6f0fbf896e27620a6d08aee56cfbca986ca5bfe46c873f416c6767be6c11f35b6b3a40b66a9e81306a7bb2e16a6356dd6a05ecf069be6e3d6956b9526954782d6814c4b167fcab56676ea3176732ab5766c0728d66875fa3667a7b566673126164a6aa8e631a3e7162ad6d2f629faa9d628c736e
  | 7, 3 => 0xc2652823c127140dc0e82d6ac0aefa8cc08340e2bfbbd587bf61785ebf195232bf12365abea46b23be3b504ebe302c54bcfe4169bab5d615b9a2ae57b7ec80c0b7160865b6b24b4fb6a525bcb69fdd14b554a760b2b6ffd8b2069b61b01f066caf31501aad40cc1bad213a3eacc63ca4ab7bab3aa9744f92a721479da6768364a42ac53aa1939d90a05981919f1dec7a9e99c5e79e56811f9dfc23f69d3f16bb9cd5fbe69c6d66999b6f9ad19b6f6d71993636ee98b5e8a798a206619867106798038aa1967c8c2e96789144964c72dd912d82929081cf048fc881968e59b60b8e588eff8e3f90ce8d7747c38c3afb688bb117008af4dc708a1656d28858bf84
  | 7, 4 => 0xee803053ee0296c1edf34286eda378b1ed7b3b92ecb7fac6eba52384eb1a9bc8eaed3c19ea5edef2e9e2bbb1e9d0ea74e96d3b16e8e13f4fe8cf8ba4e85a7ff3e6dd4db2e6d3c175e6b7ca32e56c185ee3ea2a81e2e75c7ce114a939e054a0c7df0bc77bdef6e33dde808106ddf55066dc43e269daf3b57dda28fabad9ae8c4ed93d87e6d831ece1d8179fb7d7991e66d6b9fbc8d5f89068d5e6dcbdd507dde8d40806fed39eec29d36befc9d2a6e32cd1cce4d6d1ba769bce868ea6ce50728cce0a5812cd7fbe86cc2a346ccc231894cb52a65ecb349801c87d6749c7e4a317c7dbd7ccc7049024c67fbef9c631c44cc59019a2c406c3f6c3b607f6c2daf057
  | 7, 5 => 0xff46578cff2ee50eff0d80a2fedd3cb7fdaefc54fda54c19fae167e4facfb439f9b38880f70d5716f6b5bc52f58549d4f53d07daf39c2f4ef3394a08f332393ef31a1c8cf2ab5983efa2a6e3
  | 8, 0 => 0x764d3db5759045d873be14ec6a20792e68f8c50e679b211f6722ad0067103ec564d6e24c644d152063d8096f608a602b60364b425f67b3fd5d319ff65b8a9b5458bcfd2356713ef9552c15ca55119db153fb90b35325690851646639509cfade50429db54f85907a4f1c75a54716cec6435961483eca17bc3ca49d893c5cd0913bcc4b8e3a1aa6c236aa157733dbc03533ac494931c32ec330797d6f30452eee2c8995d124f1d90e21f40ce01f28e87e1eda7fdc1e586d1a1d291e5118b98c2016ed244d141f8fdd140ddc3213ec0a33121b9e4011f61ac011c9fc590cda57470bedd9ed0a5133e10a4a180909d73f870907828d0355f04501dd076b002afec6
  | 8, 1 => 0xf75ba0adeda378b1ebed4b1aea57a2c0e6b7ca32e5f93c5de5685c65e4ee680be1f09bdde042b81ddd44ebefdb42274ad6494dafcdef810bcddc3d11c9d81675c7abb727c52d073fc2d474bfc1cef2b6c18ac36bc11b76cfbbc01f92bb06d224bab4727ab7794bf6b141b29aafebc5d8ad70d8e4ac272790aaea7c7eaa6baa8ba906a98fa8fc3611a7cbc393a77db8c7a57263d1a4ae5f18a3bd12ada109793fa0c6aa12a039bc459deb9d439a8829fd97e4107295cb9afe9353153f8f0950aa8dbf9f568c0b847c8ac1d3288888016887a8462486ac8c488646d6de84135e9583490ab082fc96367f2d59fd7db0481d7d99201d7c20a1c37ac3e1087922d595
  | 8, 2 => 0xfeaa4057fa359d84f8350b36f76884fa
  | 9, 0 => 0xf92dd199ee12c54de5f2c308d8af2972d43a869fba47a138b749d50a9437159c8f8b65ae5d017f513e51fe3b3d084ce7358f846f2b694f54196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xddddddddddddddddb1b1b1b1b1b1b1b1ffffffff11111111ff11ff11ff11ff11ffff0000ffff0000ffb1ffb111111111cccccccccccccccca0a0a0a0a0a0a0a0
  | 0, 1 => 0xa5a5a5a5a5a5a5a5ffa0ffa000000000555555555555555533333333333333334e4e4e4e4e4e4e4eeeeeeeee00000000ffffffff00000000ff00ff00ff00ff00
  | 0, 2 => 0xf1f1f1f1f1f1f1f1f5f5f5f5f5f5f5f5aaaaaaaaaaaaaaaa00000000ffffffffa1a1a1a1a1a1a1a11111111111111111f0f0f0f0f0f0f0f0ffffccccffffcccc
  | 0, 3 => 0xffa0ffa0ffa0ffa0ccccccccdddddddd0a0a0a0a0a0a0a0a005f005f005f005fa0a0a0a0f5f5f5f55f5f5f5f5f5f5f5ff0f0f0f0f5f5f5f5eeeeeeeeeeeeeeee
  | 0, 4 => 0xe4e4e4e4e4e4e4e4ff00ff00ff5fff5ffafafafafafafafaffecffec00000000ffffffff005f005fff00ff00ff33ff330f0f0f0f0f0f0f0ffefefefe00000000
  | 0, 5 => 0xe0e0e0e0e0e0e0e0f0f0f0f0a0a0a0a000000000eeeeeeeeff00ff00ff0fff0f55555555505050505555555544444444ff00ff00ff03ff03cccccccccfcfcfcf
  | 0, 6 => 0xff00ff00ff55ff5500000000fefefefe5f5f5f5f0a0a0a0a0f0f0f0f0a0a0a0aff00ff00ff05ff050505050505050505f5f5f5f5a0a0a0a0ffecffecffecffec
  | 0, 7 => 0x1f1f1f1f1f1f1f1f50505050505050500f0f0f0f0e0e0e0eff01ff01ff01ff01ff00ff00ffeeffee0e0e0e0e0e0e0e0efefefefefefefefe5454545454545454
  | 0, 8 => 0xffffffffecececec0101010101010101f5f5f5f5f4f4f4f4f0f0f0f0f1f1f1f1ff00ff00ff11ff1100000000ffa0ffa0ffa0ffa0cc80cc80ffffffff01010101
  | 0, 9 => 0x303030303030303ececececececececfffffffffafafafaffffffffeeeeeeee000000000f0f0f0ffffffffff0f0f0f0ffffffffccccccccffffffffaaaaaaaa
  | 0, 10 => 0xaaaaaaaaa0a0a0a0f0f0f0f0e0e0e0e0fcfcfcfcfcfcfcfc000000000505050500000000333333330000000055555555ffffffffa0a0a0a0fffffffffcfcfcfc
  | 0, 11 => 0x30303030f0f0f0f0c0c0c0c0f0f0f0f5f5f5f5feeeeeeeee0e0e0e0ffffffff0a0a0a0adcdcdcdcdcdcdcdccecececececececeffffffff50505050
  | 0, 12 => 0xaaaaaaaaafafafaffffffffffefefefe000000005f5f5f5fffffffffffa0ffa0eeeeeeeeececececffffffff555555550000000011111111a8a8a8a8a8a8a8a8
  | 0, 13 => 0xaaaaaaaa88888888ffffffffa8a8a8a8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x101c4408d5062008f28a24188024d418e020092831c4468c512404011ea4070100354483103c62831c0068c5062050116a0c40a02194483101c328506100805
  | 6, 0, 0 => 0x67c8811a51818840600806067c7112a3184901044f156062008024518483103461d60644095385184831004a9b606205012a69849010640956120c4010c49818e22600956000c7112a314483085c09562020b012a5181842204a946
  | 6, 0, 1 => 0x120d4910255849010454156067c5012a01818422280956120c427023580101c440955120d31102558483101c0126062128a020181a43e440956120c0801a71828310440956460c0950071848310600866120d1012a8581880e040146
  | 6, 0, 2 => 0x6217811a518483105c0806120c42e1a3184830804a806120c4151875818814040126120c418022d8188300402d6207c71102558483105868c60a0c211025581882a68614612404011a7584835844a8c6120c41602ad848310580aa6
  | 6, 0, 3 => 0x63809500718490105808d606205011a8588080254d146067ca80185180031c0400d51241611025591833e04a806120c4001a3184831000632606212801851848310c408d606210012a8581880234e94606c07012a01828310040126
  | 6, 0, 4 => 0x67c88a025584836e640956124042e023581882204ab66120c8811a7184831058a8c6062102f0255819f1c0400d612404012a7584831004ab56460c8812a71848310046b460024188023d41883004d1460a0c4180201848366440956
  | 6, 0, 5 => 0x621c81005181881a310946067cc01005181882e04a946120c431025581880254e946207c09500518490100400d6120d1012a01818872800806062052f02358490100403260620b011a5188084a040146062009542b5848310580b86
  | 6, 0, 6 => 0x67c895185180031c4408d5460cf91025582831004aa16120de11025581880200694606c0711025581bb2204aad60620095745184836e44a8c6062008064518483444408d6120c41a1a318188302809a606217812ab5849010580956
  | 6, 0, 7 => 0x120cf801a31819f302808060620b8a025581884004a806202008d4251a00310440956120c4190255819f1c4408d606200957e5184832a0061c606205012a7581882c04a94606388812a7184831059f0c6120c4012af581882c2808d6
  | 6, 0, 8 => 0x67c09501098188404408d6207c8812a518483105800c60620501003581881404aba60a0c417025584838204a8060621c8a02018483100431561241b910255828310bc09561240401343584835804a806120c201004984836e04aa16
  | 6, 0, 9 => 0x638c012a0180031c5400c506205012afd8483300401c6120c401344984831004a8b61240f8100358188025402d60620a8c3a5181882c2809561240095007181882c346146062009a1a51849010580be6120d6110235848308600806
  | 6, 0, 10 => 0x120cf8100498483111408d6120cf911a3188082c046946120c8951871819f02006946067c7150031848310046ba606208811ab5848310546346062000d185181812a00e146120c4440255849010580806120e191025581882c05f146
  | 6, 0, 11 => 0x120c417025580031c600805067c8812b0984836eb8095600407012a01418840940806120d3012a0184831064a8c6120c2012a858483100404660620b01005181882c5461460620095345181a43e04a8060a0c4012a0188080254e946
  | 6, 0, 12 => 0x1240f910235848308bc095606208812ab5819f1c60080612408812a7184836e04a806207c7012a0184831004300612404012ad1880802006946
  | 7, 0, 0 => 0x20208812a34a389067c8980255c009067c89518c0c4012a3509479424188223463c9120c4160255c48310648812ae0c4110e04694706210252204ab80067c0950051a40906dc8812ae0c41114bc09578e241880254038310600950051c48310440958ce00483100400d6
  | 7, 0, 1 => 0x2480802350b0310467012a51c483584409596f34483109408079424808025403cc120c42e0255c188226008d28e241880254921700241882c04ab090620c2f0235c003104468c28c248082204acb7120c4162a3463c812404012a85c188225462128e241882a3109d7
  | 7, 0, 2 => 0x2481f2204ab0906227010035c48310bc09524f28490104408d7120c4150034638310605012a01c003106008028d2848310046a17a22418822046bcc120c4012a01e809062009542e0028310440956120c4394a04038020200950051a5090620c0100e0c41102567947
  | 7, 0, 3 => 0x120c4012a869b80120c4161a318009062009a1ac2418822046ab7120c4190256938906208811aa9c010104408d28c248082c04a8d720208812a84a3890620b812a49c4901004aa13ae0c4110e04a94706210113004ab80062008d425181882204a9228f204831004a9a7
  | 7, 0, 4 => 0x90241884a04038310445012a01c0033e4409528c0c455025401478e241882204ab890620c012a75c483104439524e0c42522280957062089814046b80120c41518758483115408d42f2048310b8a8c7120c41630046b8906208812b51c00906dc8812ad30483104408d7
  | 7, 0, 5 => 0x24188003463000620c0a020180090604a8038c241887260080712404012a006bc8120cf812a01c483607c09500e241884a54621700241882c05f358120c4110235c1882c04a8d28e0c4012a84e94790241882a0063890620895ae31c483105cc012af2048311580957
  | 7, 0, 6 => 0xb6241882204abc8120c4111a31e689062089518e00490105808d6120c411b4046b8310445012a49c4831046c812af244831004a9a70622a910234a380120cf810035a409062009568e24188300400d7120c4180255d3831044c012ab5c4831044a8ca4e2418822780957
  | 7, 0, 7 => 0x6212912a30a380120c4160201a4090620095bae2418823700957a2241882a0063831004a801a51c0090620b1518c2418822346217120c41102555b8506208812a49c00920200953ad2848358440957120c4172204ab89067c0950071e40920217012ae2418802550b47
  | 7, 0, 8 => 0x92241884a04038906200950049c490109409542e24188233808d7120c4110255d3c8120c4190255c48310600957ee2418822a0095790248080254038920208812b5dc188225400c28e241882254632794241882c046b890620b180255c4831004a8096e2418802550de7
  | 7, 0, 9 => 0xc42f0254a30906208812b85c00920200801ac241885c6009579824188ac04abc8120c4180201c4831044c01aee2418822046cf7120c4012a8693831082a910255c009062171518c001882c0469469224188ac04ab831044095c051c4831044095bef284831004a9d7
  | 7, 0, 10 => 0x241842204ab4a120c4010035c000063809500a1448310440957902480822046bcd12404110255e809062009500e24188aa5808d7120c41102365bc8120c4011a85e689062009542e001880254e9460a0c4113004abc9120cf812a01c4901044095a4e2418822046b87
  | 7, 0, 11 => 0x20208812a00a3c8120cf910255e8890620c0100e0c43940440957120d81f2204ab8920208812ac9c009062009568c001880200694620212910254a3d112404012a01c0092020b012ac001881404aa16124041102350b890621c812a85c1884a04aa128e24188aa04a9d7
  | 7, 0, 12 => 0x9824188300403890621caf0255c003105809528c0c4110235094700241880e040300120cf910235848311540801ae0c4113004014794241882c04ab80120c4010049800920217012ad40483104408d7120c4012a029b80120c8812a71b109062088d18e0019f1c04a806
  | 7, 0, 13 => 0x120c4112a30eb890622a960255f209067c09500e241884a5400c7120c41102369bca120c4151885e889062089518e241882c4468c7120c4111af863c9120c4011a85c1882204ab228e0048310640956120c411c604ab80062052f02558188724409528e2419f2204a9c7
  | 7, 0, 14 => 0x120c4012a032b8906208801a31c48310b8095a4e0c41130280807c424188225463c8120c4160235c483109488d18e241883004a9a7922419f2204ab80120d111025580090620a9a18d268831004a807c42480822046b8310600954251f1031044095a4e001882a310946
  | 7, 0, 15 => 0x241880234eb0310617812a51c18872445012ae0048310bc08d61240425025403ca12404012a85e88920208812af2048310b808d79a241885c04ab892020b110235c490104408d7ce24188b204aa179a241882206bb8906108812a49e40906200953af2048310bc0957
  | 7, 1, 0 => 0x120db910256938906108980255e40906200801af344831004a807002419f2a00634c120c4012a85c483105889518e24188ac60095700404012a84a30906212980201c0033e388812ac0c4111404a8d712404110254eb80120c425003184831004a80a4f6c4831004aa17
  | 7, 1, 1 => 0x6208af0254a38006205012a01849010440801ae24188b204a9d7c4248082204ab890621c812a01c1884a04a8028e00483106009a60620b110234a383104408d7c51c49010948811ae2418802550ba7120c4151a310b8310605012a85c009202009534c2419f3004a807
  | 7, 1, 2 => 0xa22418802006be6120c4110255c0090620b011ac0049010940806000c4012a68a34c120c42f0255e48906200953ae00483584409569a2418822046b890620c010049f209067c8812af2048310580957b6241880254eb8310440953a51e4890620b011ae0c44e02540147
  | 7, 1, 3 => 0x120c4112a325b8906208812ad1e4090620a8c42e004831004a9d606208810034a3801240f812a018188225468c28e00188222808d693441882204ab890620881ce55c49010588812ae0c4111404aa170620c0a5e04ab890621c910235c1884a4408d28e0c45502550947
  | 7, 1, 4 => 0x6208812af8a380120c40100c98003105400c28c0048310e40806000c4250200a3090620c011a85c483104408024e004831034621694241882a00638906208812b95e48906200801ae004833e60080612404012a350b80120c42e023580090620b812ada048310440957
  | 7, 1, 5 => 0x310588812a51c009062009574c001882204aad6
  | 8, 0, 0 => 0x241882204ab27002418872440957000c4252204a94700241882204ae9701444831004a807000048310580956002418822046a1792241882204a8d894241884a4409580120483104408d701344831044095700241882260080790241882204aa1800248082204a80700241882204ad270000483100400d6
  | 8, 0, 1 => 0x18822546146120c4394a440958942418822600958a1284831044095801284831044a8c70124483104408d792241882204aa189a241884a44095899204831044095800241883004aa17000048310546216120c4554a44095801244831004a807000048310b8095694241882204acb8000c41102540147
  | 8, 0, 2 => 0x1880255094600241882204a9d700241889c04a807012849010440957992448310440958902418822b8095800241884a04a80701284831004aa1701444831044095700241882c4408d7002418822046be7a024188aa44095800004901004aa16000c4113004a947002418830bc09570188483104408d7
  | 8, 0, 3 => 0x483109408069424188aa44095894241882204ad78120c4113004a8d80024188220400d70188483104409570024188225468c7000c41130280957120c4392260095800241884a4408d70024188aa04aa1701304831044095790241882204a80800004831004a9a600008082204a94690241884a440958
  | 8, 0, 4 => 0x120c4113004aa180000483104468c600241882254621700248082204a8d792241882204a8089b2848310440958902418822600958002418802546a1701204831044a8c792241884a4409580024188221c08d7000c4552204a94700004833e04a80600241883004a80700241882c4409570000483105400c6
  | 8, 0, 5 => 0x120c4552204a8d8000048310046a1601284831004a80700241882204a927120c41130bc0958012049010440957120c439aa44095800004831060080600241882204acb701204831004aa17000c4110254694700004901004a80600241882204acf794241882204a8d80024188233809570024188226008d7
  | 8, 0, 6 => 0x1244831004aa179024188aa44095800001882204694600241882c04a8d7000c411025509470024188025509d700004833e4409560024188aa04a8070128483104408d70140483104409579824188226009580000188025401460000490104408d600248082204aa17a124483104409580024188221c0957
  | 8, 0, 7 => 0x241882204ad7700004831004a9d6000048310bc0956012048310b809570000483105808d600241882204ae0790241882204a8d8120c4113004a8080024188225400c7120c4252260095800241884a44a8c70024188025400d79b20483104409580024188aa4408d790241882204ad2800241882204ad37
  | 8, 0, 8 => 0x248084a44095700241884a04aa17120c4113004a92801204831004a807
  | 9, 0, 0 => 0x90622a910255c003104409528d284831044095700248082204ab00120c4012a8584831044c012ae004831044a8c6120c4110254038906212910255e48906208812ae00483104408d6120c41102550bc8120c4110255c009062009500c241882204a8d7
  | 10, 0, 0 => 0x48310440956
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5dd1dbb6f73e69db48ecd08423811c4fffffff800a04513c0fc409f8fffc44ffd51027fc604313c8fcd08002811440dc0cb96f71e28ca08a890042300180
  | 0, 1 => 0x926b24b128c2661bc8fc900002001005c51d8b63332699bc8fcd1a423875cd2dc4cbdef71fb8eebfbbbf600200100fffffff800800403c0fc001f8fffc00
  | 0, 2 => 0xde3bfc271bf04f9379eff2dcefc9be6a3ae2749cccd96640000001ffdffeff922b242108c04611404440800081044ce3afc071bf00f83ff576edffdf9af6
  | 0, 3 => 0xf23f2407ebfff60037032e5bdcf9a7621840348c40d906437036fe0500027f822a24073bf26f99f7576ffbdcffe7fce3afc073bf26f9abfbbbf7fff7efbb
  | 0, 4 => 0x8e6aec973bd22e8bc0fc001fdfffe7fefbeff4fdffd9fe7ffffbe400200100fffffff814800dffc0fc001fafffccd31c503f8e40ff07fbffbff600200100
  | 0, 5 => 0x8e2aec071bd00e8338ebf004230018000000007ff5fbaefc0fc001f9fffc1f5c51d8b613300981714762d8cc48a22f03f0007e3fff03437032e5bdc7fe3f
  | 0, 6 => 0xf03f0007f3fff9980000001ffdfeefb7dd5dbf8c40d9064c7140fe31036419f03f0007e3fff018410402c08009806de7bfcb108c00603ffffbe5ffffffb2
  | 0, 7 => 0x71d513f8e42ff17d304360184cc026031c503f8e40fb06fc0fc009f8fffc04f03f0007fffffaec87100f63903ec1beffeffdfffffbfed31436258ccc8a62
  | 0, 8 => 0xffffffffffde2ec8400400800001004de7bfcb73bf22f8b38ebf01c6fc13e4f03f0007e3fff1100000001fadffc80f23f2406e39e2403ffffffe00201104
  | 0, 9 => 0x300500680001d0363fabbe5fff78bb2ffffffffdffd9fe7ffffffffff7efbb00000000e40ff07ffffffffc6fc03e0fffffffef79e2ccbffffffe73336599
  | 0, 10 => 0xa3ae274908c0060338ebf01c6f403a0cffaff97fffe2fc8000000008009806000000010861d33400000018ccc9a66fffffff908c00603fffffffffff8bf2
  | 0, 11 => 0x1d034c7140fe3903881231c503fef73ff9febfbbbf7c6f403a0fffffff8c48d946537436e5bdcf8a722dc4cbdef71fb8effffffff84ec0360
  | 0, 12 => 0xa3ae2749eccff67ffffffffffffeffb00000006f73ff9ffffffffffafffd80afeeefdfffde2ecbfffffff8cec9b6600000000002041120ea89c073330190
  | 0, 13 => 0xa3ae2748c48c0443ffffffe73330190
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff9ffbfff3e79de1ae5f4ed77d3ffffffffffca23b719fe5fe7bff8fffc67ffc00007fc000003fffffff288edc67ffe0e387ff0e08421a81840d7712398
  | 0, 1 => 0x96e161bb7dc6fe7fffff8f12882c00058599cbc2232719c007c71e003c7def794682c4a20b0003ff9b8f12882c000fffffffca20b0003e5fe0b1f8fffc00
  | 0, 2 => 0xceb9fd3f5ff4ffff7be7f6fdffdbfffa7a66343ddcd8e600000000d77d3fff86a1613b5dc4fe7c006470e000c1c67ceb8fd075ff48fe3ff838e1ffc38210
  | 0, 3 => 0xffffe3c7fffffe63ff838e1ffcf9e772106024080090000000070e0000006786a061035df4fffde57e7bf288edc67ceb8fd075ff4ffffff9b8f1fff3e398
  | 0, 4 => 0xdee0e1877fc68e63e5fe0b1f8fffc67efbeff47dffd8fe3ffff8f12882c000fffffffca20b019fe5fe0b1f8fffdef314702f8a00b701ffffbff12882c000
  | 0, 5 => 0xcea0e1075fc48e633ae3f41d7f12398000000035dc48e63e5fe0b1f8fffc0758599cbc22320181616672f08808000f97f82c7e3fff01fff838e1ffc39e17
  | 0, 6 => 0xf97f82c7e3fff19c0000000d77d23f8795f9efca20b0000c51c0be2802c000f97f82c7e3fff01c410402e08009c07def9fdbf7fc68e63ffff8f1ffffff98
  | 0, 7 => 0x315f1ef8a03b719d2062701008c0060314702f8a00b0003e5fe0bff8fffc07f97f82c7fffffe60c5180b02802c000fffeffc7ffff8fe16162721088c8060
  | 0, 8 => 0xffffffffffcf8e60000400e00001c07def9fdbf7ff68fe33ae3f41d7fd3ffff97f82c7e3fff19c0000000d77d3f98ffffe3c7ff0f0843fffffff2882dc07
  | 0, 9 => 0x700780001701fff838e1fff3a398ffffffffffff8fe3ffffffffff3e398000000000000701ffffffffffffe3f8ffffffffff0f0843ffffffffff3e398
  | 0, 10 => 0xa7a66343ddcd8e633ae3f41d7f12398fff8ff87fffe8fe0000000000001c070000000000f0f7bc0000000000c1c67ffffffffffcf8e63fffffffffffe3f8
  | 0, 11 => 0x701cc51c0be2802c000314702f8a03b719fff9b8f1fff3e398fffffffca20b0003ffe3fe1ffcf8270ffe6e3c7ff0f0843fffffff288ec060
  | 0, 12 => 0xa7a66343ddcdfe7ffffffffffffe3f8000000000030719ffffffffffffff98ffe6e3c7ffcf8e63fffffff288edc67000000000030719e9e818c0f7732398
  | 0, 13 => 0xa7a66343dd0d0843ffffffffff3e398
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 63
  | 6 => 817
  | 7 => 2192
  | 8 => 658
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcab3325fc9e7677fc155b74fa33446af879724af086b578ed709871ea16d973ea056636e66532dde0aabecbdae749edd47a080ac8a011cec23247e3b981f585b90d8b02b2712940b102f548aceae3eeabefd9fea8914504a8230f61a2f36979a08a055b9e4a56509ab6728f9653089592d69d81911814eb83a69fa8813b6d9b7ae68b8d79511e2775e5ebec7171491971181a8e6bca0dce6310c25c5fa590215e49f3795c8f731a56b5295752f115764d71ded93e403bb93d8749c43be9a8ff3b6a87533b2a1eb237beec773731830e3635066b32f11b192b9797e624851a212022f4041e03cadf1b9898d21a077bf2188e29e20f4adf6400594758
  | 6, 0 => 0x15ac2a1515955e0d1547847114dfe76b14d87be8144084f413fe5e0b13f4dc0a13cb90541202e40811fd73f411f9be4711f61ac011bacb9111a9e07e117ffd1e1143db1b1133706210de1144101190620fb421740f917e1b0f66ac310f3aec1d0e9344090e6880cd0e48170a0e36596b0d9af0810d891f440d54d6750d2a8c8f0c4a81e20c3da66c0bc672780b8dbacc0ad214a50ab1918c0aab84350a88703c0a7f4ee20a39781609b746fd097bd7d1090ff5b90811f4c707d4c35007c903990759c822073c0d4904a41c740489bf14047bc5da04068ad403bbdcbe021b96a101f700cc01e5c4b000c78cfd0090f864005bc26c00598859004c5d3b002afec6
  | 6, 1 => 0x276af4282737aeb1271970ac26ff6e5d26f2c6b126d13fef26c80b092696c2f12656c9b7263f8ca325eb732225e1affe25b373f4258befc3253be3bf23f5ee3523d5e3bf23988c452356c797234b191822fe8c5c22d5889422c1642922baf9682204d48e21f40ce021c0548721bedcc12166a3f220ffd92020b65f6f2039fdd720298d531ff1e3f51edcba771ec054711e586d1a1e4b2d621db37daa1da48c7a1d7590a21d54947d1d4a39ee1c69b91f1c66caf31c5fa6c41c4014e71bb2ab7e1b5b73361b40be721ac58be61aba8f0019fd42db19a4c687196a7d071929f3fb18319dc4174a5a50169b6360167b58e81658ec56163694bf1611630b15e62667
  | 6, 2 => 0x3a47cc853a163f8a39e4179e39c4ea2239b9eed639a7355639562719394ad9883909cbdd38e79afb38d4220938c2cc773893270338824fe53801d51a37acd33a379be92737723de636860a14363dd0503619fb4a35e4e0173580b1a4344e46473429636f33d88edc33d11c9533aec93d339a36b63363a6413341024f33259e9f32fc7e7c324365ac31c5695e31c3429f31b06d7031ad60fd3129f6cf30c7870c30bf5dbd3075b47d302988832fcdd5352fad6b722f4793a92edfcc8d2ece18e22e61000b2dd6ffb62d80ed182d6297c82cf6ecc32c50da8e2bb6215c2b7d4c432b694f542abf63832a94f8172a843ac42979221b27f5688927d4f8e127c12acf
  | 6, 3 => 0x4eeb233b4ed6dcd34ebe835d4e57c79e4e388fd74dd216cc4d93642d4d34f5a44d1138ad4cff85024cfa90244ce86b4f4ccddcfb4cc706e34c63df6d4bef001a4afed89d4aa19d12494d479c49267f3748facd0148e0583848c66437489aee2547a701874750c78a46e5c13346df97c846d5cc5c46a3d46645d9b2a445b84e38453f039744e93fdc44b1dc644459c9ea445019af4426b89144204dd043d138cb4359614842cbf85a419260b7418c357a417a81cf412b92cd40f2d0494064dfc44051e4893f09e0e23e5c5f9c3e1d1be33df2511e3da591203d7c4ca93d6089e83d3317003d0bc0d93cbf1f923bcc4b8e3b9befb93b565e153aec77f33a718107
  | 6, 4 => 0x663ce7a565d496fb6519c62664f83f6464d7174b64b7e7f9649b4bd2640d966a637f080162e51e3b629e7c65625824b161ca342c61b738f1618dd9006185b90f60fc8809607c1314602fe5745fa5e51f5f8da3675f67b3fd5ef7cc4e5d319ff65cea777a5c16bf1f5b7b93f25b0c89be5a6989205a4ea06a5a39767159f694795967bde75916d02c58bcfd2358a0e8565738c8965728381855e1950655a3aa0655282e4f54a656b7548cdaf65483357b5461d2e454083c6f53762d4053554ab2533a9370525acf8f51e6ea14518a1b895187bf6d5124e78350f6c9fc50e44819508cbf0e504b363e504905f4502473694fdecd1d4f8ea82c4f5f97b54f575ded
  | 6, 5 => 0x7a1f7c0279fbdd4c797e23cd793aa33b7922d595790b8b2d7898807c77a096e0779c93107758a99a773e0197772d50a8764d3db5759b32be749fe7d8747902a374297a2b7423dda973fedcbb73457604733dc54a728a3beb71f2137671e07b35716e977371317ba970c403fe70bcb25570883de370702599706fc19e70311ce3702b45056fd531076ee453ac6e7ca25e6e57bc156e4dbfb76e2c5b4b6e096dd56dce3ec56db4c9906cc426c26c36bd596c11f35b6c0be8756bc86f446a65a9046a00428d69a95f9d69904ec9696cc6e06934a9b368af7b6d683f67d56838883367dbbd1767d59b0167ae2a06676820696763208e67413a1866ad06a5669574e6
  | 6, 6 => 0x8bb4e0268bb18cf68b937bba8b4b17068b218f998aec9d418ab1a52e8a34f76c8a2b473189591f04892d643a88edede188a717678858bf848850afb087f64fc187a2f16d87a23c0d877491e9876762fc875c448b8755af51870757ad86ed63ac8686581286714ca0865934388604c0408572ead28534d079851dd989850cc0a88485fe98845f688783ee022b838237c8833bb76a82f7694682ac14f8826d70858207cc8882064d658106bffa80fe47ff80f382ad80f2f7cf80cc41a4808545537facd5a97fa017a47f31549b7ecd52bf7e610f977e5fcb207e2588eb7df1dfd67dded2337d99201d7d6e55587d636a0b7c686d067b1c1e097ad431057a2973c9
  | 6, 7 => 0xa0fceae0a0cf4819a057a2119fe520039f3f73b09eb63d339e7c15d89e391c8d9deb79959dd29d1b9dca5ceb9da6ed019d6179409d178b939d13f6189cea49f89c7169da9c4876109be0a5199b8b9d0d9adefea89a8829fd9a724778994c07b099059d2598ebe00198759fdf982e63b097f4298a97e7c1fa96b015619608e46d9594c3df9589321195841db89550403b94e7b02b94e17d3294aaca6c948f529d947ce46293caa97b9378aa91937393fc92dfe12892d3ebdb92cab86e92a96043916c0c5e912d82929070b4e69049a8149029d9b08fd99c608f33932d8ef53dc18edb9bef8eb84b138e54373c8e3f90ce8d7747c38cb0f9de8ca437d18c0b847c
  | 6, 8 => 0xb31c5a0eb2bcc0f1b2a00218b27fcfc3b2250bf3b211eadbb1f2c0d4b1e50e4cb18b16f2b0ccea1db088540fafebc5d8af9db915af9d787eaf91784caee4f036aec08856aea26e8eae62d9dcae2ead2dade6d926adb0c883adabc113ad70d8e4ad213a3eac7ebb8aac79be29ac637b96ac51f1a9ac221560ab909b99ab370524aaeccdecaad5a3f1aa7bd99baa4b9adbaa0b529ca9dbbaafa9c32299a9550891a8fc3611a8cb6c5ca86ecd23a83086a5a7be0c9ca74d968ba65a6e97a5b36755a5a5fe09a4d72814a4d67837a4a95203a4a10bd2a46b4d85a44d27bfa449e919a4362c60a3902b1ca2612275a1c44ad6a1a04a0ca16508bda12fb381a109793f
  | 6, 9 => 0xc66735e2c5ae029ac5a58a9fc52be73bc4aa4420c394d591c37339adc36d2814c360f11ac2d474bfc2652823c1f2a3d0c1d26feec1b58d84c1915923c139b96bc11e68bbc0f74b8bc0af5e87c0aefa8cc01b919bbeeb01eabedcf2bbbec2541bbeb9dc20be794a80be3330c4be2947dfbe1fb40bbddbcf5abda9b333bd56f6a6bd035fb0bcf0f175bce80b97bc57242dbc000b6fbbc01f92bbb7c15fba513469ba492b80ba4015f4ba04a7adb9ebf220b8d0bccbb8ba750fb8467b77b7b4ea74b75eae29b7328337b71a8f34b6d4add4b5d8941cb5b72fb0b562f68cb523bdd0b4d287a5b42c3e6fb40e12bbb3b589d8b39d4d71b38101a7b347dfd0b32dffc8
  | 6, 10 => 0xdd9322a1dd2849acdd235edadc359ed1dc29e450dbf9170fdbe06c38dbcdec76db3b6200db30ce04da6a801fda5811e4d98bb709d92529b4d8ce7b18d83588afd831ece1d82d10b4d7f8a3c4d7d85028d7d47c79d76065eed72c9c9ad6b0858ed6a77422d65f871ed62437d8d5d75e96d591fd29d520a88bd507dde8d5021c28d4ea5e64d4aff760d42f64bed385e85dd2e99fabd1c5a1a2d19faa06d0a43e8dcfa2773acf994254cf038d1acece7baacebcaa6dce868ea6cd2507f6cbdf9e0fcb5842e0cb52a65ecb210aa7ca81f258c929ca23c919fa03c8e2fa71c8d8a4a3c8af7b57c89fc9cec7e2fa0ac7adf1c2c794af50c76d08f5c75a0dbac7490dbb
  | 6, 11 => 0xf1a1102df09dcfaef09469dff021fed5f01aa8b6ee0bb427eddede16edb877c1eda378b1ed709871ed2150faecc96e03ecbb0f5cecb7fac6ec5291bdec359c19ebed4b1aebe746c0eb3d085aeb01a236eafd6f8dead85204ea00a4a9e9f82caee9df8d55e9718152e9484e72e9231bd4e8d423aee8729a50e82fca42e8095772e7772d12e7553bb5e7313ff7e6b7ca32e6aca05fe695cc98e66f6ee8e5dcf824e47f20c0e3f8c59de39955eee35d535be357f838e2ad7da4e2a1366ce25d2bd5e25c9ff3e21a3b07e1f01e39e19e9434e164f719e13aada6e12c5b95e09954fce0505652df8e9c47df60b63ddf0f079bdf085abbdee708d3de3fcb7eddb520c7
  | 6, 12 => 0xffc21017ff5dc7b5ff510b07ff2ee50efef87709fec438ebfeae66dcfeabea4dfdf9659afdaedd9ffd5e6b77fd45c0a0fd2f5ea0fd0f5252fcf5bcb6fce5d8fafcc9db6dfc02cecffbef4015fbcfd487fb2c06dafb23da13fb1d5a50fafa525cfae2cc68fae167e4fa5b5070f9f61ecef897ee73f876c0a4f80cc88af805289ff7c03bcef6649b78f662f703f5ec7cddf5e505e8f5b3f22df59f1446f4eb3cc5f414d5bff3ef80fbf3eb99b1f3cc07d4f3394a08f31a1c8cf2890dbff2663becf21f4530
  | 7, 0 => 0x835910107f8a01807cb813407c6446507a1618d07983db6074e33b20749dc20071ebcc60715ddbe0704b8810702eb1b06d133fa0694c2350683e8ed068338cf0674bcee0630021d0612365d060e2d1e060c322305f6b71805eac08505e4af2405dba0bf05c6c8a205ab6a7705a8d0ad05810d2f055fb0270532d237050abc0604d4175504cdc5750489cb8d047346790455404a04375bdb03e863b503ce392c03a7a7ad0373d93d036b6142036514f1034f053602f9226f02f6d6ac02d338cd02c083da028e48480271efe8026aed280221091901eed61c01b5ca5201b19fba01a61b81019dd7ac015f401000f211cb00ede4eb0061722f002a2f3f001528ba
  | 7, 1 => 0xf232de10ed7bfa40e90f1540e66817f0e5684bd0e4ce4f90e499dbe0e41de8b0e29a17e0de050250d9d32bd0d9a0e580d8893c70d7bead40d5e18c50d52fdb80d36a2ed0d20e65f0ce646df0cb2e1170c5621510c4d96010c1f09b30c11c00d0be1d1830bb355150bae5b370b70e1e80b66943c0b64c0700b5d6d290b56d81a0b2ee8bd0b0e6bee0ae95fc10ae4e73e0accf95f0a9cd3050a9737740a75aa570a6b59eb0a51d1c70a4ca9000a4a18090a3a77c00a3643350a1c88f40a0eeb570a01adfb09d73f8709d144ce09bde8e1097f4255096b9644096465950958d0af095537f90931d2630906142e090422d808c0586508b257fc08a69cdb0879c04c
  | 7, 2 => 0x17c0a16117be0f8e17919cb61770be481769b9701747ce4017340f3916f1fadc16c4ecbb169c9370169411ed167b58e8166b912e165c882416541029161b607615fbbd3415ef008615bf0bfb15b01190159b56a6156d65df15653d68151a21301515e2611512d6d0150dfc8014a46d62149a4ea1141f8fdd140c94de13d693d2139e8f961357233a1347a800133bd6551332ca0113285d6312f58b7b12e5b16c12d6319e12c424f21288b04612788d2e125842a7121b9e4011e861ff11d41d2611c9fc5911c99da2115e9105111b48b210f945ef10f57630109959ad1082e40b104dd56b102853e81000ed160fcf05c80fb172a50f4d50c40f408bf30f2e6d45
  | 7, 3 => 0x1ec9a9d01eb8c1751eb1f0a11e9a33da1e586d1a1e56c5721e546ac11e28fef71e2098c81e0902fe1df5c4f81db9edd31d7fe65b1d507c0f1d42bf941d2710f51cfa04b71cf060ab1c9476741c8ea6f71c8242da1c6ef0421c6a0b401c54452b1c4cd1951beec3151bdc203c1bb8628c1bb5a1481bb028501bac1b681ba9074c1b9b06e31b8f4bc21b67bfdb1b58f9441b34b95f1b23c71b1ae777391ac66f081a939d131a7cb64b1a28899f1a01da1419ed676819dee4d419ba77fe19b45c24199d63d31991f46c198a853419814002196c97d4196926bf1929eff618f4e10a18b26e22189dfeec18917f9418836164184a3f8417fa190117ec8ed517e17fa4
  | 7, 4 => 0x279325f427370c6c2726dd47270e251526e2372a2698269f26941af326804281266a576826498244262615ab2613f6fd261142e92601ac8525fd7cc625ce605325b75869257f2e5f2579079a25613c152549209624ffd71f24f4b17d24d5ba0324bc32c924b28a942485e17f2481a082246a0b8a2461748c23efb98523d1cb5123b5113223aa13392394a64e238c74952389cf18233e83e6233bab09226d14ea222d6aaa21ecf4e021c06e8b21bb080f21637dac214ac1992112506520bd045520a269f0208b0be720583cea20319d79202b40b220277b752014b8841ff874121fdc62ae1fd910571fcef5c61fc35d531fb94b3b1f46511d1f0cbac91f025750
  | 7, 5 => 0x2f45a48d2f244e602ef590472ea3657f2e94ca4f2e8d55c42e8028782e46958b2e41a82b2e35273a2e2cb24b2e1f778a2e1d68462de5036e2dc8054b2d8f74572d71f8132d6297c82d5fd9652d4ca52a2d3304032d13af9f2d0b08af2cf7f6d72cd48a3e2cd43f8d2cbfb75d2ca409f32c959cef2c60eef42c4e3a172c13df762c05dd8b2b694f542b687fcd2b410c012b32ee6b2b3290202ada82fe2ad101ba2acb48102abe25172aa950482a878d712a71985b2a25accd2a20277c29c9501129a55b41297cc0d429773b43297421aa2930d59c29095e4728f2496d28e98edd28e13c0c289f0ccc289b69732884112e2836701827fa169d27c003a927b96f1f
  | 7, 6 => 0x3610452835907712358f846f358938ee3582312935747c40356bd6f7353ffe893509393734ea9d8534ca2e6434c7ce2534af135d34aeaf2434ae4d7b348ee9a33451beab344e464734206ca6341c5d50340c055d3403b3df33f8b6f933bcfbac33b8069c33b5a96033b2c29e338c9ad23388509233102a5c32dfb21b32ca50d132b417ea329818b032887c6f32681bf43250885931deb3f1317bb894313f745931345a30312ec457311656bb310fb7433102705630f87f0530e763cc30dd2abe30da716d30ce71e730be5bfe30b123c530a6fc0f30888249302f8f99302c87ea302b6e7b2ff39f242fecbbef2fd90f922fcef3112fa732f32f8ef5e62f775b23
  | 7, 7 => 0x3dc8296e3db339ed3d71fd593d4fed473d3317003d1bf2473d0e5bb43d084ce73ce05b1a3cc314d03cbe4dac3cb0bca53ca49d893c9ce1933c887e7e3c71c0f03c71b2763c5fea2a3c5cd0913bfbc27a3bd23dc43b6671ed3abdf62d3aa0418d3a6bda603a6372fa3a62bd763a5731083a1fbb533a1a342139f6d3fc39bb472c39a6d15b39737e1339448f9938f9f1d038f6f11e38f267cf38c12eb938ad22a8389100233884d039387cf532385f36ed38334634382ca96f382293d1381a72d6380acf4537f131a537cad22737c08b40377c3792376a4f69375454ee374701c63709d18b36f1a5a336ca91d036817d763675237c36727dff3664453f3620a030
  | 7, 8 => 0x46d5cc5c46cfadf846bf151146b0993046a5aa934698bcb6467e2ca44646e00c463514bc462698db4625c7c7461a02e945df76c645b2ffb84566e49144e3171544bc6b5a44b0b53e448b58424488eff6446609b6445383ff443b9bc64430510f4408695243ff470e43f8662a43e12dec43b24b3943a70ae5433f9cee43063dc342fccdc142fc4e1d429bb6704277a4cd426fdff44250f7a4423f8f0e4190951a41633bce410ec54a410dc9c041065a8840e06b1a40811af040303e18400633023fbcee743fb0be803faa646c3f36e8fe3ef869953eeab1903eadf8b13e7a10813e51fe3b3e2a98cc3e1352903e066e433e0301fa3dd895033dd5a4303dd0bcdb
  | 7, 9 => 0x4e31041e4e29b0c84e10be834df7e6934da171e74d542c224cba213e4cb7f0c94ca1ce3a4c9ad3b34c8912274c63c6984c48a42d4c2e2dab4bc432324bafb81c4b9779ef4b92e1064b85183a4b6d7f204b6ac4ff4b5da2624b36da2c4b3259c04b1bff8e4aee95694ae0c4aa4aa1f8eb4a9df9b84a8e4a264a7819a44a4b0b574a34ecbe4a08d0f84a07ce474a01e74249db876449b3dc764988577f4965d1f74947538c492558114902b95548ff33ed48c91b3648ae4b264887d5014869a69c4861424c485d290d484eea4d4804f0f947f35d0c47a85bce478ccd3c477cbc9a477294e64758380247449f5b473a6d9247308869471cacd146f3f1d646e482c7
  | 7, 10 => 0x5518170655073dee54bb116254920a80548e179a547d82545478803b546ff03454357d4c5431b23f542a9fec541b76c2539e25065396465d53762d40535d66b7530dd69552ff7b5d52fe543752fb9a8452dfc42352d1768252b7c42d52996d67526d371c522087b852065b975200f47051db4f1a51d54e5151cea8ce51c4dc135194e4015148472e513ffd13510f768650fcb6f250fc017750f4e59f50eb246750d0328750c6eb7b50a3743350820d1d5047ce8950429db5500d7a314fc4320d4fad24b44fa6fc934f85907a4f5a6fd74f47ef4c4f2308104f1db0164f1c75a54f0819274ee29ddf4ee201a54e5d4b3f4e5a8cf94e5542564e54edce4e39dea6
  | 7, 11 => 0x5aedf30a5ae228c55ad670625aca5d735ab8a9c85a96d7c95a85e4375a757c235a69bac65a656b815a4109985a1effc55a046b2659e37c0159e2499a59be790659bd10fd59af6fa5599470e7597be0c1597460c8592353fc58eb648158c66bd658c2ef5958b5a95e58a5d32858a0e85658942996588ad6425880052b5874c9ef58612ef157b3284d5790c5c857531a345743f16f572d6c5b57106ce856d9d0a856d8e1aa56c321db56ba74a256abf8c15674fc5a56713ef9566bde3d565e118d56590b95564ff1ed5649f1245649e8d255fd478b55eaa36555e7a0d655ca845455b913ec55a9a5e65585c10e557159c5556da6c7553eb09b5539a68b552c15ca
  | 7, 12 => 0x623567bb6205d88361f8cac661d9161e61bfce0461a59074611cde09609ba710608a602b5ffed7895fef18d95fe54eea5fcd3a315faaa4325faa2c4f5f8fed345f67b3fd5f6459b65f3adfb35f16df6a5ef22cfa5ed02a425ecff8945ec7066b5eb20b5c5e88f3ec5e2767d55e1f89135e0044cb5dfffcaf5dd95d565dc38aea5da385a35d97f1e35d7fcda25d6da7b55d5b9bbe5d3cf5d35d257fcd5d1c1db05d017f515cff8ca15cf0a9455cea96295cda332c5ccbc6555c8704475c8048ac5c6d14e55c10fc105c0710505bef74535be7e2d45bc964bc5bab6f9c5ba39f565b9966485b777b845b6624905b212d615b209b945b1b4a615b10def85b0c25c3
  | 7, 13 => 0x6a6192b66a48327d6a161b4269e1dad669da458569cae70769c1909169bc6b2669b778fb69904ec969781d0269548d24693e0e7b691e0169690f0d6968f18a7b68cf673f68badc8d68ae8ce6689eda76688e3dd568832f49684fbf59684af3b7684a1167681eaba867e20fe067dbbb9d67d44f0c67cc5ab667c8226267bd3c87679b211f6795ef97678d779c677efbbb67792da067729a9d6768cb396722ad00670425a966f87fdc66f41fba667cc29c6658320f664606fd6620cb6065c078d865854d726555e60365033ab064ef0a7e6482e0276461a285644b6f096405166563af2e2c63a5592a639d7a8163965c2863519a7e62d0549d62685b916239d572
  | 7, 14 => 0x7206812871e224f471afb55271317ba97124adf07114f9d670e8ab9670e5328170e324d970db175f70ac39d1704b1802703978877025a4ba6ff02cf26fef05cc6fec830e6fe136d76fc2e2136f6ea19d6f658ee36f43ea976f34ebed6ef09bc76ee1075e6edf7c9c6eda19446ec76a1c6ebe7d056eacfb596e7696f56e6dbd796e6656486e00281b6d4a292b6d113c856cd1684b6ca18c5c6c9c2e946c94061d6c9372ab6c6b07056c4d15d86c44ab166c419f856c40dc156c31df5a6c0e3a246bf39e8e6bee9c076bdd6e0c6bce1fe76b9ca6a46b98f7886b86d8da6b6d22af6b5844706aefe1a56ae95ce96ad97ffd6ad963c86ac5e7666a85ebef6a6fd14e
  | 7, 15 => 0x7bd8a2127bd0f3f77bbe961b7bb243c27b5f89e47b32c04e7b103aa87ac3e1087aaa9a147a5ac6337a5716df7a2973c979eb7a8b79e90efa79c53e607976ef167955f1c47903deb678fb876978f61a3078db4aa878da190a78c8bc00788c2ff578734632786dfc597862d68977f91bf477dbdffd77d132a5772d50a876ed0d9476dd9dd876d1319476d0c1e376b1714b76a6eed276a40503767cc2da766bf3a6765f42f5765a45a97631c5f1761a4ad876010ff075f001ec75e78a2a7583337675715fc374c6a80d7481775d7480d2477464cfc57463a89f74391d8f734c9f76733dc54a7334bc72731d7dd673147dc172ab5f4f72968890727f3775722f6230
  | 7, 16 => 0x8363c3f6834f6b1f8342a82b833e6a86830ae4dc83079e2782f350d882c9e5be82aa449a82771924826c495f826158d581ffca6f819c32b281975c238183ce498176b02c814ef031814aa352807f6211806943d180458e7c8032d812803070bd7fd996ed7fcdd5817f84dd7b7f8349fe7f7cb5047f7b0f9e7f6c93bd7f39bdde7f34c9357f2d59fd7f28df527f2619507eee8de77edf668a7e9f37be7e9642097e78e3fe7e5eb0787e5281e77e4c27237d99201d7d7ff2037d784af97d6e9ad67d6871597d4a419d7d15484b7cbd2ffa7cb3b30f7ca027e27c9f7e7c7c7ba3567c68d96c7c5082d07c3f68397c20a1c37c1ebfe47c0482b87beafb7e7bde1731
  | 7, 17 => 0x8ae435ad8ac1d3288ab9e18c8ab719478aa2abe88a7eeab48a5e23ca8a46c1428a224c288a0e7ad089c7447a8997b887898c341e89476448892a7a7388edede188d0391188c3bb4f88880168886be25d885bec3388451f708844fe92882f600c8818b71987daf35787b698fb875e584e875b509f874ec12687276c6e87263362870c485c86e9c02a86bb989c8695098c865fd91e865f7def865a602686453eb985cc621c85b1d8b385aa2e9485a4cbd18574e5528562cae2855b7b00854e403f8521cc8f851a97dd84c8545684ba314f84a52c19845b963e8426bf8c84135e9583f73f8a83ee801283e19bc583cbd3c083bf71ac839a615d8394a9d483665084
  | 7, 18 => 0x931a0c2b92c2d20f92bb609592b77e2e92b684689296efa992953aa292646ea39249b326922ed62792118e3991ecb7d991cf0a429151d7769129b391912299f99112e7899061903f8ff3586c8feff76e8fdbeb5d8fd99c608fc8b38a8fbfa2c28f8b65ae8f7b5de48f6ec36b8f533e868f4be6f88f381db08f2f8aec8ed3aa658ecc8e8d8eb6e2ca8e6302838e29d7d78e26e5f78e236ec98e1c0a778df95a858dd424298dd05b6d8db72a9c8d9ceb668d6439be8cd297818cd24a138cb0f9de8c8dc66f8c839dfd8c82d77a8c5fd6378c50b03d8c343bd88bba63a28b6e36028b4b26058b3b80918b303b6f8b2f2b7f8b2d69678b277e8b8b21bf8e8ae6cf51
  | 7, 19 => 0x9a4707359a43ff869a31aaa69a21ca6d9a1dcd2a9a0181f199faab6499c82af1999ea8a99996391b9991c45c9909283a98f31a1e98dbb86e98c6cc95986e80b7984429e79836ef26980f33cf9773f4429747c874971f7fbf96ed6b4b96d72ef996d0132196bb290b96b8ecc996ac7d51969e14c4969c8921967edfc8967e837a9677bd2a965d3a9f96305e10962b571295dd264195dce18f95c7433b957a19a99553881e954d6df6954a07bc9531caaf9522500394e8795694e808c094e7b02b94e377ec94cc010994a0c60e9492ddb2947aa9c7944abafc9437159c9410b3b793c3b93993a6378693a07b2b938b73e2937ccf6b9353153f934ff48a934f2dc4
  | 7, 20 => 0xa0d1e825a0c9df3ca0a58af5a093d74aa08f5b06a0855b69a072054ba060d4e7a053e24fa0353164a0230024a01eb416a010042b9fde38669fc352389f8bf1c29f7c5e859f67cab99f2debc79eab00239ea199589e7c15d89e7368109e59eb029e4ff7719e3bb3879e33d4ec9df5c1719deb9d439ddf61e59dcf7e389daa7bcd9d9fc82e9d7c50a79d6b223e9d6a31f99d5561909d3e8f329d1ecbc39d1c0c8f9cf729b79ca6bdbc9c9c72169c95ad469c6bc1339c31e4e49c14133a9bdf7df39bda45ea9bd7494f9bd6e3609bc623109bb7af889bb404629b9703f59b751e6d9b6995939b2dce579b1a9d6d9b0524c49ab8455a9a91e6059a89cfb79a7253f1
  | 7, 21 => 0xa83d9ec8a82b7fa7a7fa5df4a7d23ce8a7cbc393a79f1c77a78d1eb0a78974f5a76199bca75d1072a75be693a7352dc1a73369e3a7301243a7153f15a7070867a6fce6a9a698a8f0a6892a12a6877131a636e1dca6365dcfa6128193a6116694a600dd48a58c13f4a57de989a53f8738a4f9fe3ca4bc745ba4b7b929a4acb5aba4a067c7a451de7ea4132b1aa3a12717a39c9fa5a3943702a375a935a3731f65a35cf660a32d150fa2e59c0ba2e0e1b0a2dae39ea2cb23f2a2b78801a296fa28a26b8c33a26ac316a267a41fa2612275a22b5e22a21667e8a214873fa1e53f60a1bb1368a18ed7a9a151f049a11122c0a109793fa0e8c05ba0e2096ca0e06406
  | 7, 22 => 0xaf6a54ceaf552038af470c66af44fbf8af2c52b9aedd696eaeacd1bbae7bad36ae7a07f8ae45eeb5ae43e66cae3f359dae37ebe9ae35b9d4ae1d65c2adf5efeaade8f265addac176adcd7a96adbb0c5badb0dd5dadaa99edada685f3ad9e7681ad4da109ad2df6ecad196c1aad0806d3acbf819aac9c6f7cac875790ac803bb8ac451088ac3c988dac3606a3ac272790ac203c81ac0d6336abcae0e8abc37832abbce04faba7945fab607af4aaf7e2b6aaf36980aaeb2637aade6832aaccedbbaa82d705aa6baa8baa4f8b80aa4ba25ea9deae22a9c34916a9bf1c36a90a17cfa9041706a8d0e661a8c3acb6a8a83ea4a86f31f2a862bd1da84a90f6a84315e6
  | 7, 23 => 0xb6b17062b680a6a6b657f013b655b38cb645a547b62871f1b6222de2b612cc7fb5f8321ab5e0fc76b5b77e2ab5af91d3b57154edb51ecd12b4ea58e9b4d870c0b4c9c506b4ae3bd5b451c1efb44a929fb42c3e6fb4002008b3fa8f0ab3b5ccfcb3842a74b3686ebfb35f3903b345a3a5b313de72b2a00218b28a2fa9b27defd6b27d94c4b275c1e6b274a0a9b24a1316b23ccd8fb1f47964b1ea3e9eb1db2302b1d74b79b1c6e4a7b19784c6b1918fb0b186b1b4b1838f47b177d426b16fd24db15c16f7b10ab2aab0e0351cb0c810ccb0b13b60b0a3297db0772feeb03e1077b01c3732aff1b80eafe9653dafd5efccafbbda67afa392a4af957413af7e5c2d
  | 7, 24 => 0xbd8d5e02bd86fac4bd5df9cfbd16353ebcf80b4bbce03adabca06b93bc885194bc878051bc7ca571bc6f13e9bc43f388bc1d99c2bc1a4499bbf2c6b6bbecc5edbbd3b528bbc7133abbb6e8b7bbac5b9dbba3605bbb9554cdbb49c479bb2895d7bb067030baecd58bbad421dfbac524ddbabaebcfba7bde4cba6ddb7aba559f49ba47a138ba2fc850ba2c20fdba132599ba0d7012ba05a08fb9fb3ed2b9f6f76eb9ca7d3ab9c6ad7bb96455b7b95bf854b93a9098b934a138b92347fcb91f90c3b90d8b02b8fa157bb8cbcec9b8b4c543b89bc33ab82ebfcdb7fafb32b7bc432ab7a8f6efb7794bf6b749d50ab737b8cab73008afb710c514b6fad8c9b6e2d1dc
  | 7, 25 => 0xc400d2dac3ec4dfbc399cfbac3975ae4c38ecaddc38bd864c3782a9ec353aa7fc3497a95c3248b03c319e2a8c3101f35c305f318c2ef53cbc2cb6f59c26e9b1ec2172a5fc20848b2c1cef2b6c1bcd408c1b2d3abc18ac36bc184087ec1739970c16eae9ec14fc581c124aa0ac11b76cfc11a504dc110a38bc0eb33dbc0df4715c0d3146dc0c437dac0c3705dc091d8acc08e90c9c08bbe84c080ee95c05ce08dc0324461c0258b7ac00a5197bfcda32bbfb77d48bfaacdbebf851e63bf760373bf654938bf52f044bf1361a9beec053cbee48814beadc470bea58f36be9793eebe4929dbbe274891be159bfbbe14a030be014fb1be01229dbdfd4cf1bdb59ca2
  | 7, 26 => 0xcb46da6ecb071bbecaec8159cacc3fb5cac93eebcabe2c2bca546425ca537f57ca363ac9ca04774ec9fba24bc9f8ee7ac9f3d846c9e8e892c9da2804c9791836c95e2ae5c93653c2c92a98a1c910eda9c90c165fc902d8dec8f8b2c0c8e2cba9c8da031cc89e822ac87d0e7ec87c4895c85246a6c8144c74c7e4a5b2c772956cc74cab47c72a8082c727fcbdc71ef5a7c71dce81c6e85493c6e33df1c6d9a3e1c69e7be3c672b34cc63b6dfdc6303997c62abf24c61d4f36c613f6dfc5f87b2fc5d82793c5c197f6c57c39f0c53eb494c53b428bc532c1fdc5108671c5067b7fc4bc0901c47d52b3c45b15b3c4588134c44af073c443edb3c42a308fc405f0aa
  | 7, 27 => 0xd23f035dd207a687d1d962c9d1d4b423d1bac628d1967357d18042d5d17926fdd16ca0bed12fe387d11a4340d117d7afd10ff778d0f8af51d0f1b7e3d0a5b7cbd09cd622d08e006fd06fa9abd025e584d012d5cdd00843b7d000bef7cfed907acfeb0639cfdf5c60cfbaf8aacfb93b24cfb6afd6cfa93ad4cf65523ecf5db29bcf49ee88cf0bda5bcf0aa8b2cef74cf6cee27a34ce8a0b2ece87419dce6b659dce314510ce1f2662cdf5d88fcd66305ecd52d7cdcd029b64ccffafb3cce6e03eccbf29a0cc9040d7cc8632c6cc6ca3f1cc6c27c1cc5dabe0cc5b0663cc4309eccc1d501fcbaf9afccbaf8a27cb8b3933cb76685acb69ce5ecb587f87cb5012d4
  | 7, 28 => 0xd8c624d8d8bdf33ad8af2972d8602d31d85ab20bd854e6dad84491b9d7f17e9ad7c80111d7ad4458d7745731d75e8d0fd71e836ad719f753d7093176d6eb828dd6e2b88bd6de9e40d69eb6ddd69b5c72d6951e9fd6827ea1d654e205d64187a9d631ba0ed62f196ed61d569cd60e2f3fd5e26cf8d5d805fbd5c50abed5b41e40d5a576d8d58f2765d58d792dd547b666d5220327d51f7162d5017327d4f26931d4f0f799d4dfb9a3d4c51439d43a869fd3f95272d3d3e2c2d3ce4731d3c5c492d3ad1db1d3a2fce4d398ba62d388e184d35d4250d338bdb8d33722c4d30f1c3fd30f0835d2fc88f4d2f6e418d2b65212d28c47b6d248728ed24558f5d2442e06
  | 7, 29 => 0xe01dd565dffb16f0dff99953dfec8c63dfec358ddfd01b60df99d6a4df604d6adf5e7ba2df382235df138139df0fbfd0dee561b0dedac138de9849e3de92f440de8ede08de83f433de5b4365de559161de4dbcd2de165839ddea6151ddbeb597dd74076edd4c907edd22f5f6dd06e3d7dccf3521dcc9e4eedcc898cddcc2d6ebdc8e32f7dc56894adc46d9ccdc3e4b99dc1cc0e6dc0b8b92dbf99c90dbca283cdba270bddb9c70a6db9b881cdb8a5ef3db73afb5db6af4f7db42274adb26083fdaf1b18fdae3d806dad3c4a1dacbece6daafeb3cda951939da07a48ed9fde2d5d9e0ee8ed9df23c3d9c9b650d9941435d98f9349d95b6233d916efbcd8f29331
  | 7, 30 => 0xe77177a8e75ca71de7589527e75621b1e74840b9e72b167be6ed781be6e489dbe6bbc9dfe6b6f618e68b8b1fe67125ffe666e665e65bb776e6334511e6215d69e5f93c5de5f2c308e5b41e25e59d96b3e58f84f7e5877c0ee56e18dee542f83be50cd6afe5059c48e4ff2422e4cbb41be4c29c88e4c211b0e4966ad9e46f7636e437c9cfe40a1f57e402f227e38f2d78e30df211e2f73a11e2a3a791e29cfeb7e276a43de25821fce2508843e24c29f7e244b55ee2293bbfe221226ae212fe62e1f35799e1ec4439e1bb3677e1b210e2e19798c9e1645e21e1560784e11f51a8e10c9b80e107e125e0db57dbe0d36f7fe09835b3e08ba568e04d6edde01ef971
  | 7, 31 => 0xf04df3e5f041e202f0296f4deffaf01eefa703a7ef3f2368ef3e65bdef2caca5ef0536cdeeea3911eec2ff80eea09446ee769129ee65610dee4c34a6ee28865dee12c54dedf00c4ced7dc820ed557aeded105b43ecf12439eccf22c6ec8250d3ec6e369fec5cb949ec39337dec20b13cec1d97a3ebedaf15ebed4b1aebaed3bfeb807364eb676dd0eb3f7c6ceb222eefeae25ed2eaa78c21ea7ebd3fea5d0618ea57a2c0ea51b237e9e08265e9dbd0a2e9d791d3e9b79b0ee9840b59e979a0dce95e0499e93d90ece928e2c0e9060583e8f6de26e8d1d785e8bab8e2e8b32ee1e8adb9a5e881f5cbe843e245e843adcfe841b03ee7db55e2e7baf5ffe7b446d5
  | 7, 32 => 0xf696d015f696936ef6874e06f66671a5f6450e0bf5f16f3af585ad9ef57ec026f573c6caf539372af5373f08f517e2e5f4fbad49f4f34cebf4d2a7daf49e1220f45a0e09f43bfc4af4211c37f4081177f3f19c1ef3ee0630f3e12f91f3bae781f3b1fbf5f3a8a818f39a89e8f3963ea6f39639ddf3733036f36f07c6f367d1f7f34e4c97f311585ef2d31e8df2afb1f4f2985e48f278c164f276b0dbf267e559f1d06b38f1ce1097f1ca0bb0f1bbb429f1a11ca6f19e9bd3f17c7acbf173b0a8f170600af16b38adf1529954f1505baef136cbbdf1167821f100029ef0d31038f0ce90d2f0c49457f0a4ef4bf09b91cef0799319f06c71b1f05e0487f04f03a7
  | 7, 33 => 0xfe03fa46fdfd4d15fdf0164bfde5495bfdb3f8dffd9d02e8fd682a30fd676c26fd652684fd03f230fcfad091fcecae0dfcc3aa8ffc02cecffbdefb6afbc1bc8dfbb4eadbfbb45d77fba175c2fb88fb78fb84f944fb50f6a5fb3e6e67fb31eed1fb2e4632fb2a5f25fafba4ebfad792e2fa72eb60fa2e3a37f9fb945cf9fb48daf9f779d9f9e0add1f9c5922bf9a363a4f9611aa0f9552142f9537693f9434ff4f92dd199f92d5579f9158fc7f8a762a8f83c89b3f82ca004f82530ccf8226be8f800b0daf7e7d309f7e23b98f7b4241ef7a19c54f782ab04f782419cf7712f20f76884faf763fa19f7623979f75ba0adf751c8d9f747c160f6f4ac3ff6a9cb55
  | 7, 34 => 0xfffea3a6ffb3113affaea4bbffaa18f5ffa839faff945926ff3d1588fedcbe71fed70af0fe82001cfe770e46fe5d7d6ffe4d6ccdfe35d11cfe282b53fe24198c
  | 8, 0 => 0x16ff67ae1658ec56159b56a6155b070714f312d414c25be7147be17a14755aa7144456111439cce414352eb413b478a212d88d1712a036a6128177ed126ac74e122bc8a911f546a611b6e00f116093e110eee49c10dfc44d10af5719109989db108a8de8106602d2100a04a91000623e0f4142b50f1c517e0ecd7e060eccb7400de1f81f0d31a8270d2c2e290cd4669f0cc838990c5bdf350b8bbf6b0b15b6280af1fed60aec4ce709efeca509d69a71099993f308b257fc0801277907a3890607852a5a07695452075d3abb0737ed1e06c8af81066458cd05c078cc0545f51c0544cdf604be9b5d0499b2c1020fff7e01c0cf2f00f26ece00cbc9bb002f4827
  | 8, 1 => 0x3069bd2d2fc81c1b2f1583e82ee5f83b2ea7d59d2dbb214e2c9d909e2c33b3742b5379482ad2a9b42aa950482a9cb8fe2a339e2929e93d1729667be1293de185292e66d92900b4f728a5bcb427a4a9782781934226c74c062668afb3249d63ef249231972481a08223fc0e4423d4986c2326239722f2b3902232fccd21a9023c20c3fe2c20bd10b42085ba6f207787b82039fdd71f96edc61f505e561eb180c41eaec2be1d43fbd41d0c61251c8eac3c1c8d2d2f1c1160c61c02e4e51b9b06e31ae554351a6beff41a51558f1a3039c41a28899f19b15e68196926bf194d07b418bc18ae1867ad141803566017c02815179ba5681773f9151742223f17237154
  | 8, 2 => 0x44dbb46144aae86244333198440fed9243fdcee443cfd02243cb072843a4cbbe436b49e54307780a42ed440f42a809fe424b4c7341e4c45341a234a6419ad8b2419260b7417604ab412582f040fd5c8940f62fdf409e34a43fd89f2f3fd242ec3f643da43f521ef63f1911403f14e4603eb72f933d9f9c853d0bb5b13d084ce73ce83b323c8ae61d3c79d3023b8c25f93b6b92a33a4a87f939a4d20d38db834b387f886f3860df7e382614fb37fc88ca37a8b67b376a4f6936fa74a8366d394b3627b04f36209e1535db239335a9aa7935a83339358af98e3578c84e34bd92e333c0c90032db8bcc3263f9b831c1895d31b30d7c313507a630bf5dbd307f0a65
  | 8, 3 => 0x62ba882062a89ff761b3740a61b0ce8d619f6a456131850560c081b760965ffb6013f4555fecffb25f938c875e4e7aea5c7dc4e75bf8a09c5b69bf095b1760205ab5abb15a910ab55a44828159d31add597ff8b9595bb8d457c4634856a65876567ab1f4562852a05619d07f55e7a0d6555e780a54bb116253fc1e2653d9433552652dd551d26b8151bfab7251a2f1b5510cb0e150ba5f8b509f8ca35046c4424fc5f4ae4f4e6d214f01e97c4ed13bb34cfebf194c8d80f44c50a0f34bba97004b43cfa04b36c4a04b0d46544a258bc54a0c99e049e5240848be36e947c09368479295b9472d13a346f3f1d646e757da46d9577146cd9c5045d1eda1452bb7f6
  | 8, 4 => 0x7673e45e7670aa4e7663a7c675e0497975b7bbb075a337077596bf2d74e1c74f745985b3742c1b037414985b73e927a173ba132f7331ad9a7278be2072675a3b72141cea71e3fb2171bc7d3271801e4470f150467082196870227bd6700149d46f9675c96f36b6b86f321f156f1f7e7a6ee55b736db5f55b6ce0bd3b6cd46e566cb455396c4c1a4e6bf5ec266bbf6b7e6b3d020a6afb3f026aeac5db6a866f276a75398c6a0e5a806999900369904ec969415288685bd80f684cac4267af13ba679e3ab867360e8c6716b47367108e52664b1a3365fc46bb655e0be16535248a64ede01564bb1a686438425e6430b85d63ff7f4763e020e463716914630363cc
  | 8, 5 => 0x90dec3a290943691903af60b902d5b0c8faa1b9f8f95124e8ed4acb68e349d828d4f66ca8ca877188c5ba5cf8c27a7848a0e7ad089941c66895dd9a188f2ca4188e1d63188c8f86088a3b6dc8863d05b8828e6b7881c49d687abe572877f470c87263362861a5c818614c0f085cf5b4385b3ccb185a3bc0f857f3777855c728484fccbd184d2c17584d0ab2d84013fe783b31a7d836a9b7e828241fd824ebd76820172698128f3f3811277058077f71980067e947e67abc27df614bb7dd7bdf57d57e2b57c3a52057af98ef17ae964887ae54d217a98c0657a5ac6337a51c3047a076bf27937382478e4f5a278d7caf1779b444e770282c076e1ad9c76abcfae
  | 8, 6 => 0xae9fb3e9ae6ff2a8ae31a166ae08364cadb8d1c0ada97aa9ac8d40bfaba7945fab75d046ab7128a0aac32e09aabb0592aa7319c3a99d0106a92e1f67a8fdcabba8f48ae1a8aceb64a888922ba7de7870a7787976a7420870a67110dca64e8b36a61c3eeda5ef21d7a4c9dd97a3ac4ce7a2729855a1a94993a156df12a08ce91f9ee8568d9dc6e8679cee05e09c26fc249bea8a5f9bca85189b63f5489b4c7f429b0132a19a8d182a9a80d3c49a02cdee98fd6fd797b3be83979476b89790a9e095b97c5095a70165956af0e495546bd09542aab194ffe11f94ea21509492ddb29452b81d94213f909406f9df93a06ffc93080b4c92e1305c928a057692427637
  | 8, 7 => 0xc6dc9e7ac66c1ee5c6579413c638f60bc58557c3c5825014c5742e9cc5547d17c5164b1ec3827a75c3753fb4c33bcbb0c2157f87c169a7a0c1522335c0edcc81c088584ac0701b3dc060a091c026c9e4bfd6d0e9bf75efa6be2c3e52bdf9dc12bdf4d4f6bd4fdec7bd4946fdbb9f4a6ebb553d6fbb32f41dbb2e47fcbaa031c9ba7a062eba322c81ba2b822dba11faf3b9fc0058b96ac126b9653685b8db3bf4b806c79fb800f691b7ef4a6cb7acf0edb6b375dab5f8321ab5f481dbb5e0fc76b51da5ecb41a71fab40e899fb3c7f7b0b3aa32ebb399a266b35ff266b1f1f8aeb19e29acb1838f47b0bd8805afe37ca7af99e6ccaf8e44b8af359018af0a244e
  | 8, 8 => 0xdeae0fc1de2570bcddce86eeddb2f137dc9a6785dc06615adbff73e2db7c6105db30089cdb27b5cbdae1e332dabcacbbda8a437ada067d68da025fd3d97d862bd963f390d857bca8d7fdd228d7cf11d9d7c5a81ed753c3f4d676da41d6363344d5be2d13d519e096d5053b33d48d31c6d428db12d4034cd6d3ba0645d358ca24d2c7c583d271ba71d20f18d0d1c77aa0d0bc3a17cff609b7cf7791e2cedaf033ceca0d03ce904c00ce16f6e3cd9f7303cd52d7cdcccd458fcca5cfb7cc2059facb884e68cb41d630cad7f953ca965058ca93785dca1e5d15c98e47ffc972257ac92fe007c9123a57c90dcec6c8de18bcc8bac5fac88323f1c8357a45c77d5d96
  | 8, 9 => 0xf4c886ecf4643038f42e45c1f2dc4118f24622c7f2218e7ff2084b3af1dccc71f1af9c79f198da04f13196a3f071128bf029aa86ef96d1c2eee28738eecba126eeca28f2ee18b783edacebaceda087bded03ec8bece124ddeccf062fecc677f9ec9f0221ec85e6b5ec663512ec58a0dbec01c0ebeb7d2b56eb500845eb406b8feb1c83beeacf38b1eac36ef1ea5d0618ea36d74ae9f6ba3be9e3dfc4e9877a69e8f3ed30e7baf5ffe7311744e72b167be6eaac2be6c3db03e6a45857e666e665e6527f1ce62388c3e603756be5563db7e45de151e4386609e3a3bb46e27df1c3e2760958e2182b15e183f5d5e0b0bd65e08821eadf3e7096df1b03fddf0b1436
  | 8, 10 => 0xff652815ff37a300ff123350fee14d72fe09dc14fdf4a2a0fd7d53ebfd1304b1fcd4c3e5fcbe9363fc4e4806fbadfa39faa3a2ccf8ec2452f7a272fef6b22f67f542c7dcf4da989f
  | 9, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fb03b1c5fa4234630a0e187958ff96af68302b3d677cbd18269904ec962a89ff74e31041e46d9577144efaef6448b58423ef2c9303ba45360242a74e01957081117a485a0167ebc1d0bc67278
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4000000020040c000000c01101800001000220400100010246040045041200c080000024401018011431480302ec9000b102805d920016205000000010a84100c70d920002400000008418a4020000108008804008c100011810011820006302000008400c40200000c520080c0020a2840181000002000620320a306a900800000000031041800000824010180000000000030000020a104020046095100c10000018a84100800c54508030200000000000020035091100c16386c900032000000020002203
  | 1 => 0xc20200001142008080020814091810000025402204000820b1006040062101018c08004a98a01181001181040a302000002a8044080046414028c08008a98a409810000005909202001024000c60000460d5200c000062a0205181000000000210300000628104060000814028c00006282c40181000004004020400312808146040026041008c00000000000003000000584020400230208046040046041200c0800000000000380095200023020000040024404000001002880c004c804031810018121402302
  | 2 => 0x629004040015480008c08008c804031810001a200123020018a8a900604000000a00880c0000288809020000040480202000004a8244080010416200c00008498a051810000024440205001000b0826040020016204c000062a90809810000000812204000000018a20200000411008100000122011018010505880302000002002440800000060488100000028031020000000000004000002088040a0031515008c08000010240101800d92000630000132010246040065101028c08000002404101800c520002302
  | 3 => 0x42020000000420404000301409180000000000a10300000000242020062141414c080040a0a401810019520002300001022090060400068d5200c00000020203102001802540230200034400246000041414028c0800c422a209810009905901302000000100c4060000000104404004c08209181000d905909300002020b1006040000100018810008c92801181001142504130200000840824060010515200c08004aa0a0118100000254402040000c0502460400000c500880c008a98a011810011810480300
  | 4 => 0x100c40a0065041028c0000ca08209180000000080a2030010003024600003140a048c08004090009180001012000630200310a2a026040020501200c08000100c051800010520002302000008280c4080060485200c00008c9000318100041354803000031080804600000004100880c000d1000318100099058413000000020900404000010000881000c2902401810000010002205000344000c600000010110081000ca10205180000000080620400000480824060000114104810008c082011800004120012300
  | 5 => 0x202209006040046416104c000000010011018004120012302002120100c6040026441200c080062a0240181000000080e2050020a010146040010402028c0800c4a02401810001a521013020022a629006040026416204c00000100c09180001894140a30200232209006040040402018c0800a4a9080981001092000630200000000042080020480018c080000024201028011905841302000040a0146040000040038814004c082011810000005880202000000a0244080041515200c08006c900091800018025402300
  | 6 => 0x22a829006040046441028c080062a1201181000001440220500000400044040000054008810000100c0518100119200023020000c0a0146000042402028c0800c4202011810009905841302000140b20a6040036416404c00004c80403180001950080a30000328408146040046455200c08002080409181000800181230200082849006040020480048c08008098a0118100002028123000032a4000460400424c5200c08004098a4018100181424023020020201014604000000902080c000022a01102001950080a302
  | 7 => 0x132010246000026441048c08004a9282098100101254023020018a01024604000001610480800c4a0a4018100000454402040023240900604000080a048c08004a9000118000000414022040018a010146040010414028c08000000c0510180099058813020022a4a0826040010495008c08006290009181000d92000230000132208146040000101008810004000403180001182544130200000828804080025494008c00000100c09181001941040a30200328208246040000010018814004002c409810018121480302
  | 8 => 0x212400046040020016414c0800c42022098100095250023020028aa4202604000004102880c000d12820981001944040a3000010001024600000008001880800000102090180055200023000012a208046040001814028c08008c082051800010120002302002120a0146040036416104c00002c82805181000003140a203002124a8046040046485008c08000020860902800180281230000000480044060026041048c00002090001181001010500a302001000b0826000040494104c0800c4202031800000005905202
  | 9 => 0x1020600000950088000000102401010000045441202000000000c20800000d5200800000000020082000002148020000000848044000000000100414000012a01101000000080a202000000b2024040042406028c08000000c07102800000000a101000008400a4060036416414c0000c0a0a011810001802812302002324080c6040025509008c08006282805181001010180a302000000400c4060000816414c080000000000040009905901300002284a0826000020002018c08004aa02011810009545041302
  | 10 => 0x1022060000085008800000010a091010000000041103000000102440400001150088080000004091000000000806202000000000000000000140288000000000428818000000006103000000a014404000000a048808000010201101000002140a202000004002440000000162148080000000808820000002812200000008080440400000941048080000000828820000000040103000006280440400000c54248080000202051010000020480200000000101440000000800188000000212401010000020002200
  | 11 => 0x8a90a4040000114104808000018a80901000001040220200000849004000000094008800000010205101000005050920200000a020a4040000000048410000000403100000004240220200000030144040000041200800000018a051010000000041104000008480c4000000000200408000000c05100000004548020200000828144040000101018808000028282901000004140a20000000030244040000101018800000002c401000000045480200000002a8044040000109018808000002c829000000000002105
  | 12 => 0x428144000000148404808000020a011010000020402200000004080c4060000055200800000002c409000000020412202000000000c20a0000105008800000012820900000004240a20000000628244040000041028800000000020882800004048020000000a010a400000000604880000002120510100000000c510300000a2a024040000115008800000002c8490000000204062000000082900404000000003841400000a2401018000041480200000002a90040400001484048000000000000028000031481202
  | 13 => 0x4080c404000008500880c000029280901000004248120200000a2a12404000004104880800001020910000000501052000000042804404000008520080c00002024090100000000c510500000629024060000085048800000012a209000000051481202000004081440600001152048000000000800820000014402203000000b2024000000041048800000010a401010000041481202000000b10240400000811048080000082051010000025002202000004081440000001010088000000280849000000045481202
  | 14 => 0x2420400000002144080000000010810000000041102000000000c2040000000104400000000040080000002140a20300000208044080000115214800000000002881800000588520000000808144000000109214808000002c2090000000404852020000040804406000014121480800000aa01100000004544120000000208244080000041008800000021220901000000000910300000a02124040000041018810000020220901000002544120200000a010a404000011410480000002928290100000000c1105
  | 15 => 0x2144000000000408800000000012100000000000420000000000284000000000848810000000081102000000018a20400000000284080000000848800000000105102000000020220000000004144000000000030800000000101102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x88401806078200409030181c02008040c00068181806058281208038180a04018080200
  | 5, 1 => 0x2c1e17080483419030602e0a020502000080400c120301812010a0582a0e0a04c0212
  | 6, 0 => 0x1b0d43e34018cc6431180bc4403170b4582b150a4502713094482311084401f0f074381b
  | 6, 1 => 0x259287c3e06124904723114882f2190882401106c7e3e0e0a47a3c1d87074321c8e06e32
  | 6, 2 => 0x30934c0481d17cbc5d2e16cb4592c15c50562a950a652289409e4e2683898031c0fc7645
  | 6, 3 => 0x211b8da6c19024386b031a858691b12cd06733194063921990503f1e18c9062061249e1f
  | 6, 4 => 0x3193d0257401fcfc7d0f94cf81c28870dc7b3d1c4f2783b9d80c753a028e672389c0646f
  | 6, 5 => 0x37245208f47235188b0f0a514891b879103827a1c520e3da1864853fa11062341178744e
  | 6, 6 => 0x3714d38524d8a09e084d0383e924c914c8374c1852e64161c12c9501a501263499912464
  | 6, 7 => 0x53994dc331f0994ca5371ec7c495228c84293e1b812624e289424e3d8b03c3e5027d3c9d
  | 6, 8 => 0x2a0c8c6b25887c0c44259444a504d2c140af571fd5a3c19ab03cab552a464443faa0d08d
  | 6, 9 => 0x5521064083e0994ebb5d294e0641bae47674322e16eb6061716a9a242d1662d190651460
  | 6, 10 => 0x61b0982540f125462237b0096801f8c87c22270a43e320fa0c3ebf192f894bd5209908bc
  | 6, 11 => 0x671ed9a3e6632cc8275ea947603651659200640fc0c4b63b198ac41f80d162d01970964d
  | 6, 12 => 0x3fb71b6da6cb610c4d6ba092ad627039485028355a830520703ed30188c58a469345a0cf
  | 6, 13 => 0x720edc6e21f0fc64e1660890cc7148f9329b41b15a0e00fb29bea16f12cfe286e8886e08
  | 6, 14 => 0x7513cfed501b5096e930110ece82493dce30140708ac134b3cc42913135cc1c279d10ee5
  | 6, 15 => 0x1a9852e1743c5e0ef32a20b21e77381ca4e04930002c58bb470e77636410a40f8ddd629
  | 6, 16 => 0x3d91092f823bdcfed47b22800f51f3d5a2f4761c89c7e79925e4a3320dce8271b391d2bc
  | 6, 17 => 0x814046030342f200ff5d3e1fccc6e1903c7e24191faa47e2a09afb128207cfa278dddaf9
  | 6, 18 => 0xe0b0527e8488c50f36a8c1ec3e8441c3e604a0de0d057238d4864823c0f47f60c0c5279
  | 6, 19 => 0x60b5e1e29149661c73543d852f1869ec643e6c085801c860fc96d185bec9a4b85071e2e0
  | 6, 20 => 0x819ba385d1b140ed1b8d21064373509633188bc5a2a3c3282628323dc4e2511248de203e
  | 6, 21 => 0x8926dfebc0c870de1e8696644263f48640e91647e2f1454121d81c10b010cf8194784b1d
  | 6, 22 => 0x3fa0e4a434680058b7268209429860b04a641cc9096a1800a4acf82792e470c25870b0af
  | 6, 23 => 0x134b64e6a91091740896078fa642497c6c21368f0524e3e4ada32a8e0225328939200d26
  | 6, 24 => 0x55a44807f45864ae1e2707a643a3f8e47e4398c05820c3dcc08c0997cb90e8b3f924ba03
  | 6, 25 => 0x133480fc93292e93a584a03070c464549b62c48
  | 7, 0 => 0xa400e8f461bd167f44a1d0a824da04fe7d3d9e4ee733a14ce66d3801a926e1e9b1926b34
  | 7, 1 => 0xa655ea9563fd32ab35aa54c473ba93c69f519a07e8950a7cd00739a75369916a5d2a9203
  | 7, 2 => 0x6d8de8f610456e9f3ba3d66c15faf576b93badce6b429ac87891583d9226d539c88d173e
  | 7, 3 => 0xaa078f6dbb44ea93671fd9db76692a92755c01cf84629b2d7c9008b258ec47c185280603
  | 7, 4 => 0x14d32016fa8121164f9e5bada8b9d5b006089a4fc536b0f1fe696155ce4536aabda45365
  | 7, 5 => 0x5a6ec599a5ce7848bb2ae72039d5d6e973b90fd3939245c6773e14db68e03af5c2ad60
  | 7, 6 => 0xaddf26916bdde9830ca180c0765add8c53796d97d5778acd6c4b59a2ddeb13d01dbae13c
  | 7, 7 => 0xb24ee922901a2e7780040deff7eacce4bf7d9acf6db39a00a680309b5803f573fd4cbeab
  | 7, 8 => 0x18a43d87a24e6895345d006186b1cd4df3b866169535b3e106084a3e0eb782c0878524f
  | 7, 9 => 0x14c58fe5fc5526814a01cd05344a15831360b9da89d7c3e4ec933b3e1205316a74f71139
  | 7, 10 => 0xf88e6b5f14d48ff52c151c613aadce669449d0a67229c61909142b6e36858ca9c32b18b
  | 7, 11 => 0xc9d7c4608a3d026b57ac4fb254c9bcd4068b14cfa7434c8d1abb731fe428b8f9ce383c7c
  | 7, 12 => 0x25e54917001cd9497cbecd72423c1026882901dca2c379ce32e794a3d9c3d5192e4c9f40
  | 7, 13 => 0x3702267839a0fea75b0466ecb70cd4d30630a0d587e4aaa3eb33422552a7398cbe58068b
  | 7, 14 => 0x9cce67d75bb50e8771bb4e6a93e9d5d807537d0a73d570e5609f7fae58e775acee72947b
  | 7, 15 => 0xabcfad73e01d495752b0524be19a50a672239daaeb555badcdb79fc1128507cac53a8f6a
  | 7, 16 => 0x1a5cc0662a2e1053939f569b629d1aaeacabd153f403001d96ed95add5321a13fe80dd35
  | 7, 17 => 0xa0023516bbae54ffa7d36958203cadf09576a9cd09048d200ead350cdfeb68e9ad61174a
  | 7, 18 => 0x9cd92cf41bb3eb594a1bd1c0603cad3756039edb6adaa6dd0353902436f2f740f5c6777d
  | 7, 19 => 0xd6db2a572a9d25567bb18fe6b70019f1b744244d674abc380e2d34a9ea916dba9d8ad429
  | 7, 20 => 0xb893ac1393e68b5d6eb900c53729d80c3e29b751c535b24121167f01cec4571bb67a6a4f
  | 7, 21 => 0x9ca1272089dd13659a525af63399d916814c55d52b13abd0a681590f55e73b0d79283f56
  | 7, 22 => 0xfa2e73426dd06684fdb5036b45da54c190014eceed9dae50c1176b29649f8c3dd9f2d83
  | 7, 23 => 0x2287a81b1dcee273b70468b2f5f148a7193512dfcfeaba84d73d64a18a6853e324e45143
  | 7, 24 => 0x6de670339bbea5b73a8000eaf74a7dc6e7529ad4cdc4814cea7d729c920b030be9f1b539
  | 7, 25 => 0xc70a49170ad6b70d3ba6eeab55404122998c01d3ead3b929fc534f0456df5582408e940c
  | 7, 26 => 0x18623798d14d128b5855d4b5a7fb6d573dbbc20c304ab9f5c40735374ecf743a9e7a721e
  | 7, 27 => 0xd4d0ae96b246ff7d73a107ed86f186f66b3ecf5da756d9f4000622c3e047f359ece9b675
  | 7, 28 => 0xbb13e2d4aabcf8bf399e5ceb429a14e49100a3022fa03c90a67593a6dc0f73b01e229fc0
  | 7, 29 => 0x2465eb2031855eb7829e92cdfc255edcf9341f962b335274ec9f35b21427f539d7062d44
  | 7, 30 => 0xcf4d6ae6414e4e7d72b3cea7f9e01d567339cf020dd6dc651cf95d9af0917819db6f8752
  | 7, 31 => 0xfe789b9555e7668299de92df53b8daea53ba9e0aff3918290696da5658df54498380735
  | 7, 32 => 0x6dd8c1d4cb9dac6029b550c1248b7619b759ab6df71c401dd6da039c9215739c54e43c1e
  | 7, 33 => 0x3de543d70d6e28394b01e3a6a2311924524fe2b6f197e4e212b18e55d068e0855efee772
  | 7, 34 => 0xe44faf3163f8c2a69cad0c0127bd500ee54f01cda72483fa122d34421638f519eed2cfc6
  | 7, 35 => 0xd2dccc5364209672a4aaa92b625d693c0735559228eab9cdcafdc3459234716bddee9a03
  | 7, 36 => 0xafbc667251852a9f39b75c4609c9d5529adbcf5d8074db64e70d6b2592301490ff1ee24b
  | 7, 37 => 0x9a8dc1029ba66a2d8ee4dc8c58e9c13e733a9ddccf9402fd4cdd3dcc6ee9e29b100eea30
  | 7, 38 => 0xc722e7c301480ef5424e4fab67f55d6ed803aacd70f679c88c473bc9cfa736d144e6a576
  | 7, 39 => 0xac4dc91392852948622c6938e1e52656cf48e5566881fca192c94bd019051ad0f00c913e
  | 7, 40 => 0xb00a6d35645f2c3f563feb7924bbc822ecdbd08973429a9e5469c3a2f2a7e49aa55a7171
  | 7, 41 => 0xb8e7b89982454aee1eb8e5f3e3f01df6a742cf530067bb64d66c1f9a00ca01eade1ca1ae
  | 7, 42 => 0xf87e666fa180eafa70f4d673839fd26b54a2455af4db9a80d08299f6e67d4f9c8955780
  | 7, 43 => 0xab078bf390187c079d55e2807ccada92de2926825579501ceecb390197eb023c9eeabd5a
  | 7, 44 => 0xb6e343971a1a2c9b399c80f0f9c60ddb3d39cfaad5603521f32e4525efcbe29a15daeb57
  | 7, 45 => 0xc4530528bb7530528bb9e2a9adbc65b30403bb162ebc2bb4d6e64e9cdca81649a1ee97a0
  | 7, 46 => 0x1922ea1e3e596da59cbdc4073bcf54b4b36b056a7b9da36a4ff7c865028752a4d005250
  | 7, 47 => 0xbb2904bc4185c2ef3bc9ceea55c128c0c864d6f36d9939acd0bf160fd30073e018c0907b
  | 7, 48 => 0xdd0a72765c345b65763e1fc11700f87b4e29042ae6b660455010083e526cf349ed807fcd
  | 7, 49 => 0xcd5084608a22900608929fead40c64fb9e50ab4f49f47e76b74a7f0400e734014a2eea48
  | 7, 50 => 0x244f6969ccf4f917d0b100e6b42a993c603f018a452869f5055658ce88e7a48a50dedeab
  | 7, 51 => 0x2680e2d869b6dc0739c880f4176ab4e6e5341bce4533e1bd489f429f656ed530e61e2c30
  | 7, 52 => 0x9cd4b4a1e6dce68fc4ac4e672033de3ae359e6de71e03a18c044628b5c765609cceae794
  | 7, 53 => 0xc100c4539e250e987fc04d2dcabb30fe732511a0e953699926d15aa21240608b38967772
  | 7, 54 => 0x24dc5ce29b6c026b3514e0ab53db9df8f8abe8cf8079ed45af474f14d0b0d3a3ddd89bba
  | 7, 55 => 0x6dd5e72eab6dd297bdb6f48bf87add109139cea0eeb3abe5cd56300fdc6844a01d3687c7
  | 7, 56 => 0xe9e1a8165dd1f00603558943d52ced62853d0f1fc5375b3563804db652a77751fcec5222
  | 7, 57 => 0x149f3264f9ce5674031f92039430faac9b9014e846116e25629eab246b62d87b155853ca
  | 7, 58 => 0xb6d72b6030f4d6c003d222f4a1cea17db61cb1d5c534dcb938619aa913e358cb9aac6f82
  | 7, 59 => 0x2c80c3d57c98df30039cd3eb225a252aeb5aea55e8193aa5267b97007571a7be0822d8ab
  | 7, 60 => 0x44d68f34b154eeb87c0820bf789dceb9a8b7a22c0783a360a761e9c87c9e30a5a910829
  | 7, 61 => 0xc49ba7dd60fd9c61d324dd5f029b75c3725f9c8d0073bb8e785352ae4e4be0014aaeb352
  | 7, 62 => 0x4587e73683263846abcf0a6cf3e14e4eb0250fd671f58cea2f1d4c14d32ac1e9ce2c0772
  | 7, 63 => 0xe9dda6825a19345365019fe7363bd96157d1a9023ae379e0deec003f87f8b76182927229
  | 7, 64 => 0xa51931a032c5b35b4d01e732b352fd910775245d34940acf36675111cd0f67ca1e7aa07b
  | 7, 65 => 0x26d3f078e129233adbdd51d561fbe4d75747e0daeb573279167f82d2d627b72bf4d37167
  | 7, 66 => 0x9ccec3f7778aacb21cae93c9d53a7c59568b2fd1e4a23b917c533d0f4db061e9c518ff57
  | 7, 67 => 0x4580d5772558fefd5b9cdd8913bdfaaea76ab955e7f4311f30f95fbb2aee53b376780629
  | 7, 68 => 0xc6e30ddd801d0de34a14a2eb184268a557d6
  | 8, 0 => 0xf0922bfdaf179677e4f1f67c5e1ec87891e0eff7a4b819cce46008eef7091dcedf6bb248
  | 8, 1 => 0x9c820916eed76fd803edf6bc9eb0477957ea04787d3dca6f6bd003a6f743c48f3f9bcc48
  | 8, 2 => 0xfdbbd3e70ffbbdbe69dd27dbd9f5fa3cc30f500cf80801aafbaab244ee77dcf10a7b9da
  | 8, 3 => 0xf4f9fc9eaa6fa7cbdcf37a860291480c900324023bfdd12fa8915501ce7b203f38c0067c
  | 8, 4 => 0x14f97da48ee022dd6ef2923bc48f52afc76ef3cefbfe7f5e06afecef777c5e8f37983e48
  | 8, 5 => 0xb77b3d829ecf6fc1def4fb7d3e6b779411e10ffafb208ef797ddeb14fb41181b87a3d3e6
  | 8, 6 => 0x1f67c5e3c0aafb9def7573c1d904776a9eef3123bfeded123d9d9046040648eff73d5df
  | 8, 7 => 0x9cf6fc957f4777cdddf5f9bdd57ee78fcfe8abfac53e7edd5fbbdef37789008f300fbbee
  | 8, 8 => 0xf5dbbd648f278ee1700476bb21f01f7090032476bd3e1b75bbb7e7f6fafc357f5777d403
  | 8, 9 => 0xf279bbb6ef2aac4bda9dd7fd7e2ecdbbd3d9ecf84061eee777c1eb9cf7e7208ede329b5f
  | 8, 10 => 0xf580fcdeaf578adde6ecfabd1e2f077bb3ecf078c0603f3f7c07def07a7ba1ef35bbba48
  | 8, 11 => 0xf5823c648ed7abd4039cf83b9e301d27b7eeb7776e16ef4f8fdbe601f77b357ef55fbbd9
  | 8, 12 => 0xae7a3d9dfaa777bdddf6777cde6f5fabc95cf2923bbe924023d7542479bd3eaf0797c048
  | 8, 13 => 0xf50c273e0245badc7cf376fce480ffabd7e8f77b3bde1f277bc9e6f7777c9e2b75bbb9e5
  | 8, 14 => 0xf200c9008f200c107cf4f82dde2f0633db3beef9091ee247889008019f03e039df8a761f
  | 8, 15 => 0xb876bd7e4edf9557e3f755fd808f00229349ef80c91dfae777cc03f4e324bddf280fb3d9
  | 8, 16 => 0xf277c0648edfbbc9eab77bbd76e9dfa806489cf7bba08047a3cd76f5d36ed81f377007dd
  | 8, 17 => 0xb7792abe1c087edc1fecfabb37601f77d16e047643f25f07a2abedf2dbbd048247afb830
  | 8, 18 => 0xf376410abf6fa891e42400c1176f3f67d003047b7b3e301923c1e3f37b411daeef980749
  | 8, 19 => 0x55aafd2032479c11dbb7122dc08f1e07b3eb0ffafcc03f40a7d5e2247a3ba480ff76ddeb
  | 8, 20 => 0x3d3e4ed80c61e1b71203fe0eff87d5ebf50c3cddc
  | 9, 0 => 0x22ae1f0f87c3f570fd5eae1f0fd5c3e48ab87c3e1f2402010482455c3f57ab87eae1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 5 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 7 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 8 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 202 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 202 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 339 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 339 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 132 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 132 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_133752__k11_aux

theorem PEqualNP.Outside.V_meta_133752__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736023796775432625 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133752__k11_aux.upper, PEqualNP.Outside.V_meta_133752__k11_aux.lower⟩
