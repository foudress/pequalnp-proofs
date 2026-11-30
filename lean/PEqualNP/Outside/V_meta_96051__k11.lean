import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96051__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1557377715573777155737771557377715573777155737771557377715573777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1757175737773777175717573777377717571757377737771757175737773777
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x555f5f5f555fffff555f5f5f555fffff555f5f5f555fffff555f5f5f555fffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1557175715573777155717571557377715571757155737771557175715573777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1555155515553777155717571557377715551555155537771557175715573777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (14, 6), (11, 9), (25, 9), (11, 10), (14, 10), (14, 12), (15, 13), (29, 13), (19, 17), (21, 17), (25, 17), (19, 18), (21, 20), (23, 22), (30, 22), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 14, 11, 25, 11, 14, 14, 15, 29, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb8a730de
  | 5, 0 => 0xe0fa09f4b41bdfa392b4184b599be9b234c45f931f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccaaaaaaaaffff000055555555ff00ff00f0f0f0f0ccccccccaaaa8888
  | 0, 1 => 0xaaaa00000000ffff333333330f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3216b53216a5532695531685732165532165532145
  | 6, 0, 0 => 0x532165
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffadfe77fffe111480620fc4ff073978f2da5eeeb7f9df
  | 0, 1 => 0x5bf8440003ddd25a11031a1c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff199003e337ffc001ff0732f80fe063870f0da066400e000
  | 0, 1 => 0x70000007fff25f99a71e3c3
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (37, 5), (7, 6), (14, 6), (11, 9), (11, 10), (14, 10), (14, 12), (15, 13), (45, 13), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (46, 38), (43, 41), (45, 41), (43, 42), (46, 42), (45, 44), (46, 44)]
def r1sG : List Nat := [3, 3, 7, 37, 7, 14, 11, 11, 14, 14, 15, 45, 35, 37, 35, 37, 39, 46, 43, 45, 43, 46, 45, 46]
def r2sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 10, 10, 12, 13, 13, 33, 33, 34, 36, 38, 38, 41, 41, 42, 42, 44, 44]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 3
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5448799749e5cb4610d68454
  | 5, 0 => 0xd975ad84cec1e1d596aaf7856f36f0fe3bc75c353b576e79058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000c0c0f0f000000000f0000000f000cccc0000ccccffff00000000f0f00000f0f0cc880000cc88aaaa0000aaaa
  | 0, 1 => 0xffff0f0f00000f0fffff0000ccccaaaa00000000555500005555ff000000ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x874046540432104
  | 5, 0, 0 => 0x8240d53840c5b824058240a5325405382405382495
  | 6, 0, 0 => 0x382405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xebaf3ceba808ea0f20b757f7fff808ebaf3cb757f75dfcdf
  | 0, 1 => 0x7f71450c3ffffff5df808a20320fe0fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc38030c38000c00e003341b2fff000c38e3c3001800c3c4d
  | 0, 1 => 0xfff3c71c3fff1b20c3000f3c3b2fc0fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(21, 5), (37, 5), (25, 9), (29, 13), (45, 13), (21, 17), (25, 17), (21, 20), (25, 24), (29, 28), (37, 33), (37, 36), (45, 41), (57, 41), (45, 44), (53, 49), (57, 49), (53, 52), (57, 56), (61, 60)]
def r1sG : List Nat := [21, 37, 25, 29, 45, 21, 25, 21, 25, 29, 37, 37, 45, 57, 45, 53, 57, 53, 57, 61]
def r2sG : List Nat := [5, 5, 9, 13, 13, 17, 17, 20, 24, 28, 33, 36, 41, 41, 44, 49, 49, 52, 56, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc12fa3edd735cadebbfffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c731ca4a9b1b47f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (37, 5), (7, 6), (14, 6), (11, 9), (25, 9), (11, 10), (14, 10), (14, 12), (15, 13), (29, 13), (45, 13), (19, 17), (21, 17), (25, 17), (19, 18), (21, 20), (23, 22), (30, 22), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28), (35, 33), (37, 33), (35, 34), (37, 36), (39, 38), (46, 38), (43, 41), (45, 41), (57, 41), (43, 42), (46, 42), (45, 44), (46, 44), (51, 49), (53, 49), (57, 49), (51, 50), (53, 52), (55, 54), (62, 54), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [3, 3, 7, 21, 37, 7, 14, 11, 25, 11, 14, 14, 15, 29, 45, 19, 21, 25, 19, 21, 23, 30, 25, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 43, 45, 57, 43, 46, 45, 46, 51, 53, 57, 51, 53, 55, 62, 57, 59, 62, 61, 62]
def r2sG : List Nat := [1, 2, 5, 5, 5, 6, 6, 9, 9, 10, 10, 12, 13, 13, 13, 17, 17, 17, 18, 20, 22, 22, 24, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 41, 41, 41, 42, 42, 44, 44, 49, 49, 49, 50, 52, 54, 54, 56, 58, 58, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 46
  | 5 => 326
  | 6 => 1094
  | 7 => 588
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffebee80f7f0273ef7cf3eabf6f61abfe4ec685fe0391039df7e8469dcd48dcbc36e4954c320af86be600ceaba27ffe8b9fe9a13b7c52499b232683fa8f1bae5a1bbebe7a00a298f9af15c52984c3ca692b4e2fa9178764c87f31df786f417b184cb3a52828dcbeb7b5b8b11772c9f007104e5c16453100263dcb6fc5b1262a85117621e4bee4e72403e33893d31c5f73d237fd83ca4706b3711b411312890db2fd035491612108010f7d79b0bbdda04076d17bd0727c311
  | 5, 0 => 0x2aa70c732a7da69e2a3fe82d29fbc6e529edff0329ac4d00291006a628272b9327620f46257ba6a5253575af23ccf28c23168817228d93e9222fa7aa2227b8ea22059dba219e8170213cf9441fb32b601daa737b1d810da61cf8f6011cd747a21c1c7a841b002e871ac41ef21a077bf219fc47ea1970c77019106d091907e3cc187607fd1872d13c185a89e817a063521767c2ba1679bc0d164dfc5b15176c4112b5bc461273d5a9125a21111228dc9511febad7117f2abe10534cd10f84636c0d95e0800d18def80ca3b5de0c742e780c452c910bd945520af8fa6308e13b0b08cb493108b92d54070e973a051c6840045ecb410439284703047f3702c279cb
  | 5, 1 => 0x61c2cce360fc1c815fa99b095eb570675c552d1e59feb2d259df37c559208d7658e5131e56a707f8552ed3dd54f5dc3a54d5fecd543d528a53e795f653cccdda4ef69ff44e78ca7a4e028a724df95c614d2447d54cb9e6f74c1417cf4b070e4a4ac84ee94a5d6ab848bdfc0f4886f7a646ec787a46dbb2b046968b0f4653fa2845bd16d2457412d245176058437c0e45425037a641c4bed2418eeea23f67f4943f20593f3e0f01bd3cbd7b4c3b919d5f3ad3b1d83acdf03d3a8bba23391f18a8377c4b013711b411360735fc3555fe0f355567fc34da33003420ed103297b8cb324ce7c83205ee5f318818e52ed94a462ea0c4482da204d02c4bbfe82c06780b
  | 5, 2 => 0x93e5a48e93c251119309c76191c655dd9124786390e53f188fd846358f1b078a8ec45de28db39b188d7ad53f8d37cbbf8ccd137e8cafd5908b3b552d8aa9f9f08a77018d89f3c0f589caa2fc8794e2a68544fd4984dad6718221bbcf819b2e44817ce8f4809133a9808474297f6292e57df554bd7d4f84c8798fd1f6785e020c78515d0a7619dae774f959ae74766711741931e273b7e92272e707a072e2c0cd72cb7e9971e8015a71e68dcf717959e871034d8770d2633670548dbc70471a2a702b27e76fbf23fb6edf2b426d74cb6d6d030f606ce531596b3e045469b6bb2568cf076068ad823868544bb466770d16666f6369638648ea6301fb9c62bd9c20
  | 5, 3 => 0xc8534748c67cb4afc61c1ea4c60e56c2c485f196c3cf65b1c35cd5c2c311109fc17b3d40bfad3c0fbca34d12b90e1790b8904216b79dbc8cb5e84a7eb5a82bdcb4ff0b77b434601db232683fb103f016af138f01ae8b98d2ae6232fdadb86cf9adb0d282acbb3982abcf8437aba61e62ab23472da980fb76a953f693a767b322a720c08ba6e4b26aa5609c5ba4bb1f25a2ef7dc0a2ba7c83a2657108a1b69374a1a68570a187abcaa186541ba12d846ea09d238da066bb49a002bcf99fe6e01a9e21115b9ddd49fe9d5553cf9d486d189d2651e89ce0db6a9b82eaa89a993f3498cb27a9963cecb29604d39c95de1d139584506794f4f937945e08f494092591
  | 5, 4 => 0xf7e8cdd2f76d57d4f71c1030f57380d1f5573c5ef40b3891f254173ff04523b9efa48b2eef5c74e5edc9933eecf195a3ec1554caebda979cebb91d81eadfd829ea9a61abe9a6647ce98ccb53e84899fee82d5e60e7e199aee782ba28e5fc05cee5b32a9fe50ac764e498c4b8e44c681ee4304913e41165bfe3ce92a4e30cd039e2ef0da3e27d0a13e205e249e1c992b7e1a7ccf1e106dc03dfa4ec62df181e21deddfea4de56981fde25625adcedaef2dca85b2ddbfe056bdbc1e69adb457bbbd7ad4736d72807bfd5f3382dd5ef7bfed49e74a9d4762169d3bcdb79d3191ab3d273ba2ad175bfbbcd966366cba49ca0cb916f33ca6c600cca480017c91a108f
  | 5, 5 => 0xffc5e994fe918f36fe78e775fbceb039f9890a78f8dc63a9
  | 6, 0 => 0x10f7dc1910d6ef02108dfb000f39231c0ee45dff0ed48efb0e3886180df503da0d58cc930c76b2fc0c7537a00c452c910b830a520ace5c210ac0be340a3edfed0a232fa50a077844097f42550979a5d30974f1a3095e84ee08defe500892ea83082a1dbb07477adc073c55f90737ed1e07183318070b6e2706e0d96b06b2fc1b0683cc490670b57b05f4183005eca6a3057fb2bf0567fa5105636ce90524aa2c04e292420464b11903f1a14a03e84179033c60d90334891e032dcf4702d338cd02ba592d027b432e026aed28023e5948022760e601e2382701d045a50188baf8017a77740156fab7011ce9dd0104b42a00fe20610084b00c0036e8be00196e57
  | 6, 1 => 0x1fa76a351ed2190f1df565bf1de8e6291d815c911d7550671d09014b1c47a89d1bdc203c1bba40231bac78411b8989a61b7a5ef31b555faf1b061d441af080381ae508631a9ac5731a977da81a00311a19f58fc019876c8d1932068f19084dea18a1f77718a1db0a18917f941861da4d181d4a45181b10ba1805e84c17eb34b817e5a7ad17e0b8df17da74f317729eb2176c3e87170095b5167d5873167b58e8165c8824165bdebe15eae9711576ce42151b48d314cd083e14a1cfb5149a449b146dd678143418a713e889c513b13c8e135be6a3131b153c12e47d931274662d126c23b3122c61ce121ff5b3121323f51203045e11d7ef0c1182c6e910fafe6d
  | 6, 2 => 0x3007fae52febaf682f364e4c2f2c033e2f16dd022ee1f1b52df8a9bb2ddc07642d850bd82d7eac952d3cb38d2c5b3a6b2c2031b22c05dd8b2baf016a2b88840d2adefa3b2a4452b82a410c0329767d2f296c54402967649128ebeb2e28c08ef9286cb4d5282d84df281ee37b27d380252791efa12713e13a26e5072726be558426b8bfe526b622e0266a5768264570c02608ac4425cfafe5254f9c3424e285d2247f245e245a4333244eb627241a1c8a23ed20eb23582dc023563ab6232cd4e122de102d228d93e922706454226a089222059dba21f40ce021d6d258212acd6b21203ea3204765262039fdd7202ee2f620211b141fe205301fd503bc1fcedf87
  | 6, 3 => 0x3fd129013fa021c53e51fe3b3d9603653d883b833d1f948b3cbd7b4c3cb3b2033c9524c83c904c443c2a5fd73bc2caa43b5ae4283b3a508c3a75cc833a728eb63a34dc6539f6d3fc39f45ca439aa4f6c39a6d15b39955ad5396b594f394fcac6394afc1539385a3238ed460a38bbee2c3899aedb38591bb53847fd76384380063837a20037ad689437a5ab2f378bca19372290a036e64155368ed393362870753582312935389f973508d2c834d659423456a4b433bf6f8233a4fb91334b791132db49ce32da63b932998b1f329818b032008a2931f34f6831cf9c5931be3162314fc4ae3134e2c231050b9e30c5a1fa30a120d930341d6c30218c363020be7a
  | 6, 4 => 0x4ecd1a174e967e4e4e7421054e4076434e2ee3624dc512ca4d8edfa44d704fb84d2663bc4d24cf014d0295c24ce69ba94cad02654c3ac3c24c17e98e4b60c7774b0cf1054a974fec4a9007dc4a56d0d44a12326249f04ff2494fd5c4494735504926b51048efa47c48948327481b774847e8ab4047ab732747a969a6479a42c347623978475821f2468c48ae466a8462465c454c45dc9cc345d63c9845d333c34544a004451d813444ff282544e3171544a6765a444c279643cfd02243a6d47543a5743a437826e343596148433fa33f42d567a842b0ef40421efd3341a9cd0c41814761417c5d42417ae7e74090fe9340599961405380cd4049694740429616
  | 6, 5 => 0x5d1eb4005d03b9ec5cfc81f05cf2b5ff5c8e153c5c83831c5c7a379c5b33ec8a5b141d745b0c25c35ae82afe5a86b4fa5a85e4375a75721d5a68458d5a5c30c55a4ed84f5a4d4c4e59dc808659919be15967cb1f591091b0590fd45658dbfe4c58d7e68458c20497586d653b5823896557258dfa57201259571324fb56c2b53356c1f2db56b21c84566abdf6563267f6559b09525586900f557f5c91557784d65528539554f6b5bf54f1735f547c7bae542a3bbc542533df53fedf8753fa739153c6822453bebeac531098e052b5191652816c3a51801c26516453ce514d96cf50bb4104509f321e4fd63c634f8a3cb44f852c6d4f69bbdb4f5a6fd74ed59129
  | 6, 6 => 0x6a145e336974934769627b626938c0c068c78de068bd765a689eda7667d9eb7967b8600567238104671865686711e765670c881e670627f366e4cb6d669d1aca667b89e2661766a56610a6ce658297b76579562f654ff6ea6535248a650bbeb564b1e0f76452eb0d6412729763d9d96f63b6134d6380543a63789d3c634cf6e1632c34926327452262e69bc962a8e978628d2c46627b8a146261cfa961c51f9f617feb5d6130f73c60c081b76058fe9f602bb2d3602b50d25fb4db715fae7b465f4b4c0b5f4a5e6d5f3c4a0f5f16df6a5efb57cd5e9c252c5e8b8a475e71f8f65e718f935e3446a55df3c6e45dd029f45d9e8de65d915def5d8023c65d51cc7b
  | 6, 7 => 0x797ec6d17976ef1679422b20792e645b7901513c7891b1e4787346327863c8f578629863784a37a478249e1f77c76e4b772d50a876627bc876583ef0764d3db5760f11d275e1ac3475dd0351756aeb367535c06e7512f2d97492632173e89d1d7393733f73838bc2737c6a247329c9f97288cc4f722f281472214a3d71fe05ed71e224f471ca993c718e49e4711aed517111845170ba280f70b28612706fc19e701c3985701370f87000db8e6f54a5216f5192916f0092436efa09de6ef069c56ee525036df384186d19a2926d030f606cd3af3b6c5e9d666c55d0e46c3ba0e76bc331326b91ef106b90cc7f6b6f08336b4d2e076b2ac9b66ab50f936a7ef1cf
  | 6, 8 => 0x881d533b880cdd5b87f329e787ae4c458747520087347efa8697e97e862eae4f862496c98614974685d1b7bf85c3efdd85a4a1268577d8858577c6ff8528ba2384ffe6e484bd5b55849fcae6835c35b982e41c9182d256fe82cf70fa829ee8b68287a333827d3729827719248239efe5815a7dfc8121df078103242c80f382ad80de6531809521478094d00f8076a51f8073565a80674d89801009e77fff210b7fefa5537fcf8a267fbb75a27fa1e4517f999b0d7f8aa3427ed302697e1c26677df369a47de83b6e7ddb12777d2404a57cc86c177c9940f27c440a267bdfce387bdd82ac7afe7e117acc2fde7a92b2b77a70f6017a2269da7a1a3cad7a028f36
  | 6, 9 => 0x97ef88039784a3d296d03f9e967933609617cd3395c0b75895840d70958263799522500393d611bd93bde836936a0d26934f2dc49312104f9309a0c392f9ae4292f6b0939291bd31925b9ccb924ad8ac923784189199b1d9912b58d69129b391912478639112e78990defff590d0378190c0e845909782709081cf04903f194c8fe727818f5e31ab8f58d8808ef463db8e8f081c8e725f848daa93db8d7cdbb48d7584e38d52ba738ced8c018c942b108c87dbf08c0b847c8bfbf3508bea21d78bba63a28b974f2d8b047cde8af4dc708af32bff8ae435ad8a8af92e8a7a9db88a0a542789f3c0f589f2d53c89cec5d188fcfe5588d133a788b703e6888a4536
  | 6, 10 => 0xa6e386d1a6bf7766a6768364a5da4240a5c26085a51dfaf1a4c467f2a4c1447ba4bc745ba3a74f86a34fd1cea31bb4eaa3011b0aa2dee76ea2c26954a2b12677a296fa28a2642b0fa24d3e86a204a732a1ea4d8da1e28b82a1b865c8a1755e4fa1648ba4a156c3c2a11b53dfa0fdb8f1a0ee7702a06d7a8aa03af27b9f9abfdf9f67cab99f6427a59f2bfd249efdaaf79ea165819e6e1c509e21115b9ddd68cd9dccd3d09dc7b8199d6407ef9d2651e89d1ecbc39d00bb7c9c8fa0169c808b149c6f54319b5a8a139b52b2589b27740c9aa6da719a2ec3229a006161997f147c9952a78899428cac993cbbb599179fc898b5e8a798b395e6989f410497ef9c39
  | 6, 11 => 0xb2c44ee3b28d777ab2670bb5b242d2e4b2295fe2b21e551ab1faa173b194ccd3b18fd4dcb0f756bdb0e62160b0b62913b027f170b0167aacaff5a17bafedb434afecda51af8d49edaf5aa227af2c52b9aee70befae8a636eae7a07f8ae651889ae0ad301ade90eb5ade4d713adce3011adc5e519ad70d8e4ad2c0b55ad1a0d32acbe2cbbac637b96ac451088ac2dfe5cac142108ac0d8531abe61769abcf8437abb4f5adab6b67d5ab5829a4ab42051eaaf860f8aaeb2637aab60831aa9e82cdaa7c5c56aa53f1fbaa4ba25eaa1152f7a99d8786a95a76f5a94cbb4ca8fc3611a8cc5a0fa80c20b3a7b2ffc7a78229f8a76b4f4da7625aafa7454648a7370c27
  | 6, 12 => 0xc3c97f77c3a85e1ec372a021c3409628c3248b03c25748e3c15a378bc1438dfbc13d0596c10cd7c1c0aefa8cc0a4546ac0389472bf841f7dbf54dca4bf3fcb31becb0a92bebd2cbbbea9175dbe9e9cacbe93f34abe553d39bd927faabcf80b4bbc9eab44bbc01f92bb9554cdbb2c83cfbb25780fbae49c3bba26d3d4ba0abab5b9a1b450b92f5c87b8835ffeb853a286b7de87c8b7bc51e7b792a617b75e26bbb73c469db6c22164b6b24ed4b686bea0b6187b80b5ed3c51b5e529a9b5d4bb52b5a0c1abb58ff299b58652d5b56049b5b53b688ab4c8726fb4be85ccb437600db40dfa38b4081b57b369e4f5b3667e10b324fe99b3097d2bb2ff0641b2eeaacb
  | 6, 13 => 0xd1a51e2fd1292a87d06626b0d02ede41d019e8fdd017e928d000bef7cffeb10dcfdf5c60cfa9f353cf93d6a0cf338479cf226115cf0fe529ce6a62a9ce604b23ce20d3cacdb5173bcdabad43cd74fbe3cd646e7dcd4223a3cd029b64ccb6957bcc90497ccc43ba15cc1b5c99caf6f347cad9106dcad7f953c91ee96ac8c3d232c8bf4a13c8a301e3c89b3aa8c8897092c87d0e7ec85246a6c84bbe41c80f6476c80b3e80c803b5f7c7e9128dc7e751f1c7dbd7ccc7933438c75cace6c6fa342cc6aebb1ec67fbef9c63bc52cc61d4f36c5e610b9c5d3a1b6c582ca07c576664ec5627f99c559034ac5342b32c4f09b0fc49e2c96c484c5f5c45ac750c406c3f6
  | 6, 14 => 0xe3ce92a4e3963e6de36a4b83e34e74c9e261417de25f9695e23c15bbe1d78511e1d1ec39e1c1513be17ef874e172e9bce1309fe6e12b8cdfe0551cf8e032bb3fe031007be0305efadfd902b8df9bd708deb9fbbcde7a6e86de3eef08de03ffacdd580b4fdcadea1cdc74d112dc5fc220dc530cc6dc4240a4dc240b61dbf99c90dbbbbc27dba5c180db4326eddb3264edd9e3af36d950d56ed8fc9c9fd8bdf00cd881560bd86b01e1d83420ded8078597d7fe104bd76bb5dbd7560820d73fc32cd70860edd59f3171d59bfc3bd54daa40d51552b6d4f89830d4f23805d4ce700fd499d050d4762169d45296d2d346af1ed30ca07cd2b65212d2421cc3d2097a2d
  | 6, 15 => 0xf2c1873df2ab5983f2962ebaf27dee33f2366c4ff1dfc445f18ea91ff15d8e07f15d8db6f13efbbbf10f47bbf0d41a31f0a2a9e6f03760b3efda37b6efb9afc6efb3174fefa703a7efa31478ef52b4eaeea97debee1be9e3ee108515ee066d8fedf3b601ed8df463ed5e15c5ed1a4f51ed14e65eed089abdecf662d8ec9c2465ec9aa4e8ebed4b1aeb76e500eb1a9bc8eafea8e1ea9f9574ea72c138ea0d4859e9eb0a87e9c4d5cfe9bd95f2e9b79b0ee9b624cde9b112a9e9a74710e9827d08e9414483e918fde8e8d6a521e8434d79e82f92fee7f1e0ade7c6c1bee7b160ece76ac327e5b37e5de56c185ee54da7b3e542f83be53c6fd6e489c5dfe44c681e
  | 6, 16 => 0xff0d80a2febbc6acfe70fa14fe6faf54fe509454fe2c1ca4fe133e84fdaefc54fda4bc6dfd977f69fd895fc9fd82f821fd1cc63efca0da56fc731467fc71951cfc02cecffb964055fb6b201bfb4be3ecfb2a5f25fafd6680facfb439fac0f34cfab629d6faa8e94cfa99b34efa449298f9f5fb7ff9eddb67f9e348d9f99e9bb1f9997546f93770f2f914bcf6f84ec1d4f8005957f7ffde7af7f00e50f7e9791bf7dddc3cf7b797d3f7a72054f794c018f7681821f760f6a9f6f9ec8ff6b5bc52f64d0fc0f6418703f62b4b74f61649e1f6019973f5ece40cf579840af524d273f4fbad49f4ac0386f421cbc3f40b3891f3c7c120f38f40d4f389f601f30425ec
  | 6, 17 => 0xffdfc2eeff99db15ff6a265dff49e5b7ff3a2dc7ff2ee50e
  | 7, 0 => 0x1b22957d1ae554351a28899f19e4b47719c2d80519b15e681983ef5b196939d2196926bf194d07b418b98c2017c2485d16ed244d169ad4dc14ef633714445611141f8fdd140ddc3213ec0a3313b478a213a260fd134220d9132f5a0212766fe611c9fc59107ac064106602d20f88aeee0f4142b50edcd7070ed48efb0ecd7e060eccb7400de1f81f0dd0f89d0db6ae630d7a66490d359d660a5133e10a4a180909d69a7109c8d28f0801277907852a5a07540f080737ed1e06e4120e06c8af810670b57b0544cdf6046cf47e0451cc9a043aed2d0402104d03a5f4b3038f05d20355f04502fbbdeb02f5fddb02cb099501dd076b01c0cf2f0185e19d00f26ece
  | 7, 1 => 0x3818317e376a4f6936ce802a35db239335a9aa79358af98e356e0b5e356a86a334bd92e33463105d33ac494932b9d019325683a631c32ec331701ec5315f0dca313507a630a94148300c253e2ffd69612ff00c9c2f55b7b22f474c872f1086872ee1b4002cfda1512ceb381e2c9d909e2b5379482b3beed92ad2a9b42a36041229f7564d29667be1292e66d928f2496d28a5bcb427b164f526f479f926c74c0626b609292668afb324f1d90e24c4815c24bad1af2326239722d42c94225227cd21f40ce0216845b4213fea01212bd53220bd10b4207787b82039fdd7201138cd1f49891f1ed943511eb180c41dad523a1d0c61251c1160c61c02e4e51b6588df
  | 7, 2 => 0x5164663951529dc4510cb0e1509f8ca3509cfade50429db54f85907a4f1c75a54eb1e7524d2f3c8a4cae6cf64c8d80f44c8364a34c1021324c034b734c02950f4b0d46544ae5bac348bfad1f48a30f4847e5621747c09368477294e6472d13a346f3f1d646e757da46cd9c504621c46945d1eda1452bb7f64514c0b444aae86243e02b9843cfd02243876b20435961484323f83b42a809fe419ad8b2417604ab408d44064027bccd3fd89f2f3f14e4603ecde4943eca17bc3eb5e2393e51fe3b3e518b853d32d0403d084ce73cc117773ca49d893c5cd0913c153f903bcc4b8e3ba453603a9cdd1a3a2919be395780d43913ae5c38f32a20386dc67538495668
  | 7, 3 => 0x6d7b8cdc6d7263e76d5d4dc16cb455396c96dad26c33a3606bf88c416afb3f02690b0d3968f8c50e686021f6684cac4267e36ec2679e3ab8679b211f6722ad0067103ec5664a2e4d6608c4136535248a64c1724564894ca36482b4d9644d152063d8096f626c61f962125aeb61356e3460c081b7608a602b606aaea56014a9d06013f4555fecffb25faaa4325d319ff65cfc81f05c6ed33a5b69bf095b1760205ad310425a0f56b159d31add58bcfd2357c46348571071d556c7b29456713ef9560409b255a96084555e780a55119db154f23f9c54bb116254aaa4ce53fedf8753ab05635310cae852b2351452652dd55264f3015223ea5a51f4736e5169512f
  | 7, 4 => 0x888801688863d05b878389bf87263362861a5c8185b3ccb1858d28dd857f3777855ede988507f4ca84fccbd184d2c17584135e9583f3378c83b31a7d83490ab08302b3d6825e62e7824f20f681f06d1281c3b156812fe8bb80cb920780b18522809d616c8077f7197f2d59fd7f087fb57efd0f3a7db0481d7cc8e7197c3a52057b3302f57ac3e1087a98c0657a9238007a5ac6337a3e2a5c79ff8fe9794886ac78e4f5a278ba6f2e77e48d2577cbd182776a85b4773a3b4c770282c076b0ffbe76abcfae768e6365764d3db57359c7d67278be2071e3fb2171ca993c71a8d4f0719204c5711403f87111845170f150466f36b6b86ee55b736ee525036e13b836
  | 7, 5 => 0xaa6baa8ba99d0106a9536d8da8fc3611a8aceb64a888922ba86f1acca77db8c7a7376a35a64e8b36a5ef21d7a5cfa42ba5c07eeda54349f0a4ae5f18a3ac4ce7a32c9765a1f4e361a0c6aa12a039bc45a022680c9f57d0349ee8d9bc9deb9d439de491ff9ce2885c9c0a3ca09b4c7f429b0e75849a385a6c9a31aaa699d4553f97e4107297aac54296d03f9e966e67f0956af0e495546bd094ea215094acc9529437159c93d86ffd935864a69353153f93494f8990dec3a290c0e8458f8b65ae8f0950aa8ef463db8ed4acb68e9d72eb8dfd48df8cac4f718c6c5e0d8c0b847c8b9a7c8c8b974f2d8b3625d88ac1d328895dd9a1895198f188c8f860889ee77a
  | 7, 6 => 0xc2157f87c18ac36bc11b76cfc060a091c0510313c026c9e4bf75efa6bf488357bf42ed9bbed51344bebd2cbbbead66f1be769f18be620e8cbc69a964bc0e880fbbc01f92bb5f66ffbb25780fbaf2a1aebab4727aba6f74b5ba47a138ba427f45b7f96484b7c62c7eb7794bf6b749d50ab65b2236b6498d71b5e0fc76b5111350b4659c05b413c523b40dd47bb40c0b47b34b2de9b19e29acb158ad0fb14a7c74b110084db102406bb0bd8805b0b62913b0b06ff8b0049811af99e6ccaf359018af0a244eaeaf7316ae96a897ae08364cadf62d26adcd7c31ad7136f2ad70d8e4ac719787ac272790abd3209dabb1a6e8ab1ee052aac32e09aabb0592aa7319c3
  | 7, 7 => 0xdc06615adb7c6105db3264eddb2c04c2db27b5cbdae1e332da5a94e6da067d68d99d6794d982c8fbd8fc9c9fd8af2972d80e38fad7fdd228d7c3a15ed7b2eb4bd64ef1c4d6363344d5f72ec6d43a869fd2c7c583d2755cb5d189d4a1d175aa0ed111535ad0c9d227d0bc3a17d0774f61d0657b73d03a22d3cff609b7ce8e225cce00b9e2cdef810bcdef7705cd52d7cdcc2059facbd6d1cbcbcb9f73cbbcb7cecb78c448cad7f953caccec61ca2c216cc9d81675c9ad816cc9ac6cdec98e47ffc972257ac90dcec6c8e27018c8a2587dc8357a45c82a4e78c7abb727c77e7691c68acfd0c66c1ee5c5ca4838c58557c3c5825014c4cca2acc3753fb4c2d474bf
  | 7, 8 => 0xfb34fe8ffab21684fa359d84f99e9bb1f92dd199f8ec2452f8a2bf0bf8037aa5f75ba0adf687dafdf61649e1f542c7dcf46969daf3c7c120f38a0ecff3498f0ef2f404dcf2218e7ff1dccc71efdc7d24ef96d1c2ef2e9b0feeca28f2ee82c328edacebaced98e6d4ed95a377ed5a8c58ece046c1ec7b5624ec4ae460ec01c0ebebed4b1aeb5f51f7eab44034ea7e1bbfea5d0618e9e3dfc4e9d243d8e9877a69e7baf5ffe72b167be6eaac2be666e665e604fcffe5f93c5de4e004dee47a7377e45de151e3963e6de27a972be2760958e1f09bdde1edd638e0637ff5e010dfbadfb8f64bdf1c1212df1b03fddea4ce9edd44ebefdccedae9dc9a6785dc851221
  | 7, 9 => 0xff123350ff0a3806fee73185fee14d72febb539efeaa4057fdf4a2a0fd13df5cfce97b37fcd4c3e5fc68aba3fc4e4806
  | 8, 0 => 0xf92dd199f61649e1f56a71faee12c54deab44034e5f2c308d8af2972d43a869fc68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa5d0888ea42346309437159c8f8b65ae8302b3d677cbd18269904ec96356820c62a89ff75df820a75d017f5144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf043aed2d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00fc00ff00fc00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaa8888ffffffff00000000ff00ff00ff00ff00eaeac0c0eaeac0c0a8a8a8a8a8a8a8a8
  | 0, 1 => 0xff00cc00ff00cc00f0f0f0f0f0f0c000ff00f000ff00f000f0f0f0f0f0f0c0c0aaaaa8a8aaaaa8a8ff00c000ff00c000f0f0f0f0f0f00000aaaaaaaaaaaaaaaa
  | 0, 2 => 0xeeeeececeeeecccc8888888888888888f0f0c0c0f0f0c0c0aaaaa8a8aaaa8888fff0f0f0fff00000f000f000f000f00000ff33ff00ff33ff5555555555557777
  | 0, 3 => 0x33333333333333335555575755557777ff00fc00ff00cc00f0f0f0f0e0e0c0c0ee00cc00ee00cc00ff005500ff005500f0f0f0f0f0f050505555555555555555
  | 0, 4 => 0xa8a8a8a888888888ececececcccccccc0f0f0f0f0f0f3f3f00ff00ff00ff00ffaaaa8888aaaa88880f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0e0e0f0f0c0c0
  | 0, 5 => 0xffffccccffffccccfffffcfcffff000000ff0fff00ff0fffff00f000ff00c000f0f0a0a0f0f00000ff00f000ff000000f0f0f0f0f0f0f000eeeecccceeeecccc
  | 0, 6 => 0xffff0000ffff0000c3c3c3c3c3c3c3c3fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fffff0f0fffff0f0fffffcfcffffccccfffff0f0ffff50500000000000003333
  | 0, 7 => 0xf0a0f0a0f0a0f0a000000f0f00003f3fffffeeee00000000fffff5f5ffff5555ffffeeeeffffccccf8f8f8f8f8f8f8f8eeeeeeeeccccccccffffffffffffcccc
  | 0, 8 => 0x5a5a5a5a5a5a5a5ac8c8c8c8c8c8c8c8e0e0e0e0e0e0e0e0fffffcf0ffffcc00eeeeeeeeeeeeeeeeaaaaa0a0aaaa8080ececececececececfffff0f0ffff0000
  | 0, 9 => 0xcc88cc88cc88cc88aaaaaaaa00000000aaaaaaaa88888888aaaa0000aaaa0000fffffcfcfffffcfcfffff8f8ffff0000ffffececffffccccff00ff00ff00cc00
  | 0, 10 => 0xa0a0a0a0a0a0a0a0ffffffffffff0000aaaaaaaaaaaa00003333333333330000ffffffffaaaa8888ff88ff88ff88ff88ffffe0e0ffff0000fcfcfcfccccccccc
  | 0, 11 => 0xff00ff00ff00f000ffffaaaaffff0000eeee0000eeee0000aaaaa0a0aaaa0000fffff0f0ffffc0c0ffffa0a0ffff8080fa00fa00fa00fa00fafafafafafafafa
  | 0, 12 => 0xeeeeeeee00000000ffffa0a0ffff0000aaa8aaa8aaa8aaa80000333300003333fffff0ffffff0000fffff0f0ffffc000cc33cc33cc33cc33ffff8888ffff8888
  | 0, 13 => 0xffff0000eeee0000ccccffffccccccccfffff000fffff000fffffffff0f0c0c0ffaaf0a0ffaa0000ff00ff00ff00000005050f0f5555ffffffffa8a8ffff8888
  | 0, 14 => 0xa5a5a5a5a5a5a5a5fefef0f0eeee0000fefefcfcaaaa0000ffa0cc80ffa0cc80fafaf0f0aaaa0000ffffffffeeeeccccfefefcfceeeeccccf3f3f0f033330000
  | 0, 15 => 0xeaeaeaeac0c0c0c0ffffc0c0ffffc0c000000f0f0000fffffff0fff0fff0fff0faf0faf0faf0faf0fff00000fff00000ececececececccccfffff5f5ffff0000
  | 1, 0 => 0xffffe0e0ffffc0c0ffff5555ffff5555ffa0ffa0ffa0ffa0fafac8c8fafac8c8aaa0aaa0aaa0aaa0ffccffccffccffcceeaacc00eeaacc00000000000000ffff
  | 1, 1 => 0xffffffffffff555500000f0f00000f0fe0e0e0e0c0c0c0c00ff00ff00ff00ff0ffffffffffffc0c0f0f0f0f0c0c0c0c0ffaaffaaffaaffaaaa00aa00aa00aa00
  | 1, 2 => 0x3333303033330000fafaf0f0fafa0000ffff0000aaaa0000eeeee0e0eeee0000fff0fff000000000cc00cc00cc00cc0055555f5f5555fffffffffff0ffffff00
  | 1, 3 => 0xccccccccccccffff9999999999999999f00ff00ff00ff00ffffff8f8ffff8888f0f0f000f0f0f000eeeeeeeeeeeeccccf0f0f0f000000000fafaf0f0eaeac0c0
  | 1, 4 => 0x55555555777777770000030300003333ffffaaaaffffaaaaaa88aa88aa88aa88ee00ee00ee00ee00fffcccccfffcccccffffaaaa0000000055aa55aa55aa55aa
  | 1, 5 => 0xfffffafaffffaaaa5555777755557777ccccc0c0cccc00000000ffff0000fffff0f0e0e0f0f0e0e0fff0fff0fff00000ffffcc00ffffcc00aa55aa55aa55aa55
  | 1, 6 => 0xa0a0000aaaafcfcfcfcfcfccccccccccfcfccccffffffa00000ffa00000fafa0000fafa0000ffffffffffffcc00fffff0f0ffff8080fffaf0f0ffaa0000
  | 1, 7 => 0xf0f0f0f0ffffffccffffffccf0f0f0f05050505000000000aaaaaaaaffff00ffffff00fffffff0a0ffff0000e0e0e0e0e0e0c0c0fafaf8f8aaaa8888
  | 1, 8 => 0xffff000fffff000fffff00ccffff00cccccccccccccc000000000000ffffffff0000222200002222cdcdcdcdcdcdcdcdffffffff5555555500003f3f00003f3f
  | 1, 9 => 0xffffffffff00cc00f0f0f0f0e0e0e0e0fcfcfcfc00000000f0f0f0a0f0f0f0a0fffffcfc00000000ffaa0000ffaa0000ffffffffcccccccc0000aaaa0000aaaa
  | 1, 10 => 0xaaaaa0a0aaaaa0a0f0fff0fff0fff0ff00f000f000f000f000000000a0a0a0a0ffffffffff00ff00ff00ff00cc00cc0005ff05ff05ff05ffaaaaaaaa0a0a0a0a
  | 1, 11 => 0x33333333000000001f1f1f1f1f1f1f1f3333000033330000ffffffffffff0f0fffff5500ffff5500ffffffffcc00cc00cfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 1, 12 => 0xff00ff00ee00ee00ffffffff0f0f0f0ffffff0f000000000ff00ff33ff00ff33ffffffff50505050fafafafafafa0000fafafafa00000000ffff5050ffff5050
  | 1, 13 => 0xf0f0f0f0f0a0f0a0ff00ff0fff00ff0fffffaaaaffff8888e0e0e0e000000000ffffffff11111111ff00fa00ff00fa0000000000fafafafaff00ee00ff00ee00
  | 1, 14 => 0xffff0000aaaaffaaffaacc88cc88ffffffffffccffccaaffaaff00000000ffffffffffff88880000ffaa0000ffaaeecceecceecceeccfe00fe00fe00fe00
  | 1, 15 => 0xffffffffc0c0c0c0ffffffff00cc00cc000000003f3f3f3fafafafaf00000000323232323232323200ff00cc00ff00cc0303030333333333ea00ea00ea00ea00
  | 2, 0 => 0xaaffaaffaaffaaff00aa00aa00aa00aa0055005500550055ffaaffaa00000000ff0fff0fff0fff0f0f000f000f000f00afafafaf0f0f0f0fffffffff00550055
  | 2, 1 => 0xf0f5f0f5f0f5f0f5ffffffff0f000f00ffffccccaaaa888800000000303030300000eeee0000eeeef5f5f5f5f5f5f5f550505050505050500000000033333333
  | 2, 2 => 0xffffff00ffffff00000033ff000033ff8f8f8f8f8f8f8f8fffffddddffffdddd0000aaaa00000000f0e0f0e0f0e0f0e00000000033ff33ffffffffff88888888
  | 2, 3 => 0xff30ff30ff30ff30fff0ccc0fff0ccc00303030303030303eeaaeeaacc00cc00ffffffff03030303ffffffffffffff00cccceeeecccceeeeffffffffcfcfcfcf
  | 2, 4 => 0xffff0000fffff0f0ffffffff0a0a0a0affff1111ffff11110f0f0f0f3f3f3f3fa0a0a0a000000000aaaaaaaa88008800cf00cf00cf00cf000000fafa0000fafa
  | 2, 5 => 0xaaaa8800aaaa8800fffffffffffff0f0fffffffffcfcfcfc00003333000000001111333311113333e0a0e0a0e0a0e0a0ccffccffccffccff00cc00cc00cc00cc
  | 2, 6 => 0xffffffffddddddddffffffff5f5f5f5fff11ff11ff11ff11000000000000aaaaaaaaaaaa80808080fcf0fcf0cc00cc00ffffaaaacccc8888aaaa8080aaaa8080
  | 2, 7 => 0xfcfcfcfc3322332233223322ffffffff000f000ffaaafaaafaaafaaaaaff0000aaff00000000fff00000fff0eaeaeaeaeaeaeaeaf5f5f5f555555555
  | 2, 8 => 0xfffffffff0f0f0f0f0f0f0f080808080ffff0000ffff5555fafafafac8c8c8c8ff0cff0cff0cff0ca0a0a0a080808080ff05ff05ff05ff05005f005f005f005f
  | 2, 9 => 0x77777777eeeeeeeeeeee000000000000fffff0f0ffffffff00000f0f0707070707070707ff00ffaaff00ffaaf0fff0ff00000000000f000f000f000f
  | 2, 10 => 0x88ff88ff88ff88ffffffffffaaaaaaaaffff0c0cffff0c0cffffffff0000555500fa00fa00fa00fa55ff55ff55ff55ffff00ff00fa00fa00000055550000ffff
  | 2, 11 => 0x11ff11ff11ff11ff00ee00ee00ee00ee00000000ffffaaaaf5f5f5f5000000005f5f5f5f5f5f5f5f0077007700770077fcfcfcfcfcfc00005f005f005f005f00
  | 2, 12 => 0xffff0055ffff0055ff55ff55ff55ff555500550055005500ffffffff55005500ffaaffaaffaa0000ffff0000ffff3333ccccccccfcfcfcfceeaaeeaaeeaaeeaa
  | 2, 13 => 0xf8f8f8f8888888880000000022222222ffaacc88ffaacc880000777700007777ffff4444ffff4444ffffffff05050505afafafafafafafaf0a0a0a0a0a0a0a0a
  | 2, 14 => 0x4444444444444444ffff0505ffff0505f8f8f8f800000000afaf0000afaf0000fffff0f0ccccc0c000ff00f000ff00f00fff0fff0fff0fffffa0ffa000000000
  | 2, 15 => 0x33003300330033cccccccceeeeeeeeffffa0a0ffffa0a0ffffffffffffaaaaffffffffeeeeeeeeffffffff0c0c0c0c000000000000f0f0dddddddddddddddd
  | 3, 0 => 0x1111111133333333f0f0f0f0c000c000ccddccddccddccddf0a0f0a000000000ffffffff44444444fff0fff0ccc0ccc0fffcfffcfffcfffcffa8ffa8ffa8ffa8
  | 3, 1 => 0xa0ffa0ffa0ffa0ff0f5f0f5f0f5f0f5ff1f1f1f1f1f1f1f1a0a0a0a0a0a00000f0fcf0fcf0fcf0fc0f0a0f0a0f0a0f0affff0000ffffaaaa555555555555ffff
  | 3, 2 => 0xe0e0e0e0e0e0e0e00000000eeeeeeee0505050505050505111111111111111100000000ffaaffaa00000000fff0fff0ffff3333ffff0000ffffeeeeffffeeee
  | 3, 3 => 0xfffffafafffffafa30303030303030300000000000ff00fff0c0f0c0f0c0f0c0fefefefefefefefefffffffffafafafaaaaaaa00aaaaaa000000000055555555
  | 3, 4 => 0xffffffaaffffffaaffeeffeeffeeffeeffffffffa0a0a0a0ffff0f0fffff0f0fffffaa00ffffaa002222222222222222ffffffff00ff00ff3300330033003300
  | 3, 5 => 0xf0f0f0f0f000f000aaaaaaaaaa00aa00fffffffffff0fff0fcf0fcf0fcf0fcf0f0f0f0f0a0a0a0a0f0f0a0a0f0f0a0a0fffffffff000f000fffafffafffafffa
  | 3, 6 => 0xffc0ffc0ffc0ffc0000000ff000000fffffffff0fffffff0ffffffffffaaffaaa000a000a000a000ffffffffaa00aa00000000000f0f0f0ffcccfcccfcccfccc
  | 3, 7 => 0x555500005555ff00aa00ff00aa00ff00ff00f000f000aaaaaaaaa0a0a0a0fc00fc00fc00fc00ff00ff00aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68240a1840e8180a1440e06c0a0840d0640a184010182e164010540a144098480a0840301408114078180a044078180a104078380a084068300a084010300a0b4050240a084038180a0440180802004
  | 4, 0, 1 => 0x78300a084078180a1440781408224010800a234068180a0440101428224050300a0840681410214078800a084078300a18407818081f4038300a08401018281f40d0640a084010180a1e40e8300a084
  | 4, 0, 2 => 0x7830101f404814102d4160300a0840306c0a044068ac0a084150a40a084010185027406824101f4078300a044010184c23407814102540301428244010300a1440601410114
  | 5, 0, 0 => 0x1b80874390428e00e060282140637010d810a2f078180a0451780818050428b804351a0214060f0601410a330101410215190080a081128080c0504051462020301430a2f010184c085078180a0818284c04060282145e020301428a2e01018101f5
  | 5, 0, 1 => 0x1b83c18050428bc04050409546e021311410a44010180a0851b8080c4313a9000a0811091404060282084a030101882235200087e050428080c05040f9466020301408a0f03014100451e8080c0511a8e01e0602861478020301430a3b010180a235
  | 5, 0, 2 => 0x1b8080c05022928043a02821464020301428a2e0101410225178180a041228bc040c02811492020301410a2f240300a0851b8080c0508283c0c0c0282146e020701410a031b8080a4751b80812460428c81e0602821406022281446a37010640a085
  | 5, 0, 3 => 0x190180a081228c8040c02821404060281046a5606818101f5068180a082aa8dc18050409145e0203020a8a53078180a085201480c0504294404450282140450030a010a40010189e085200080c460428080c052708d40406269303ea4b010180a045
  | 5, 0, 4 => 0x18dc0c610428001e06028110c00203014aaa372f8240a0852f0340c0504280c044526059406022e9142ca37240180a045188080c050428080c082e07d4b602030203ea40010540a0852d0080c05042800040602851006372c81400a40011600a575
  | 5, 0, 5 => 0x10180a0834a9a00406028214ac06028205aa020319c0a2351c0180a0808a90004060c07d45c060282048a66011600a575010149a4c11280c6e12029954700f0301410a3c010180a0850101850050228081805041914c6060282048a62010180a085
  | 5, 0, 6 => 0x1014105c11296c0405040894de02030149aa38078180a0452b03c0c050c29003a0602821406021d0a010a2f01018dc0853680812050428081a09028214ac070301410a0301118985752b0340a081129b01e06028214d6020301410a37350a40a085
  | 5, 0, 7 => 0x1b8080c790428180a4d260914f0020301430a4001014302251980856050428bc040c0407d4063701014eea023b0180a0852b0280c05042808ea0602821406740301410a0239818101f53901836050428cc04090407d404710301410a02380180a085
  | 5, 0, 8 => 0x2d80818050428dc04060207d4060242014aea02078300a085200080c080fa80c6e0627a0d406820320410a0f03014108051b8086a7f0429f8040902821404060407cfaa020301498275201f02405042900047b028214067a1f81410a02030a09c165
  | 5, 0, 9 => 0x18080c2800290004351a02146e854501410a40448180a885019e80c4f042a1c04060282146e021001410a32010180a185430080c052aa8dc040c02861404730282044a40428180a08501018720511a8180a082e0914b6060282048a0203138461f5
  | 5, 0, 10 => 0x1c03c0c080fa90004050408945c020301430a2f078300a0850101410223ea9990a06028214c0020301408a90150180a085478680c050c29000c050c09140409028211ca37010d51a0852b0180a0808a80c6e05042314040637020c8a8b050180a085
  | 5, 0, 11 => 0x1b8080c050a29cc0c0504091466090282048a933d0480a085178080c050229010406490214060f0301408a00068240a0841b808a0450428080c0504245466020601410a02029384622501018724c0b28dc04050208945e020301420a86010640a185
  | 5, 0, 12 => 0x190080c0504283c0c052708d46e0f0301408a4b010300a0851b80818050428080c050425d470020301416a40078180a085178300a08122958340602861404960301410a95010180a4d5010192805042808382802821480021d01410a0f030240a085
  | 5, 0, 13 => 0x301410243eaa700406028214040c0282046a5b160180a0852000936050428dc04581315d480020301428a2f240180a045200088a050428dc04064d05940470030203ea3701228820851c0340c050428dcb209028214f4990901410a024c0180a085
  | 5, 0, 14 => 0x178080c9f04280c6e02032794000f0601410856068180a185030149c231228dc0c050209146e020601408a37240300a085190082a05042a3c340602821480060282048a40010300a085018dd3a05042900b2060282146e02028204aa380781410225
  | 5, 0, 15 => 0x10180a0853280c0434260014ac0f030203ea0f0301410555200080c430b2a94040602971406371f81548a3728019460852b0680c050428080c0502191406a20324810a0203014b81852d8080c050c2a8404060288d50c020c81410a031b8180aa05
  | 5, 1, 0 => 0x20008101f11295804060282d480065181410a03012ac0a235011400c050a28080c0526931404062e8149aa37550480a085548081c050429781e060282141a060282100a031b8180aa85190740c0504283d32150282140406029314ea38078300a085
  | 5, 1, 1 => 0x588080c05042ac004060282145e021001410aaf010180a5c52b03412050428bc040c0286140406029395ca032901850085178080c040fa80c6e592315d404060295446a32010195a085010184c08562808e60602861480021481410a33010240a185
  | 5, 1, 2 => 0x1018101f4ba8080cb5028214bc020301446a02030149a2351ba140c2604280c1a0902821406b41f81410a03012cc8c575198341205042ac81e0602821406371f93d10a0203014105c5010180a5c0b29e8048a028214b6020301410a560781410225
  | 5, 1, 3 => 0x681812050428ec1e060282140637519142ca03010d402085012e00c050429000406028614040f0301408a020301410b753f00818050428080c050c1f546e020c81430a03010540a0b51b8096c340428c804060407d404060b81410a3701030101f5
  | 5, 1, 4 => 0x174021f81410a37012e40a085200340c050428bc040502089480060407c48a02030a00a4d5
  | 6, 0, 0 => 0x18dc340602861806020310cba16601a140c05042b186e9301014102261b808b0052715d804060282098bf6010180a0826ab1806855a0180a0861c0bc040504089806be078180a0861b8080cbd0286186e02030203ebc62b0080c0504191806372c1640a5762b2180406028218acbb0301410246
  | 6, 0, 1 => 0xcc04090282140686010180a0861b8080c0c028218c002032640a0861b808a0060407d806890301510ac6018080c050430d80637010180a656012640a082608986437010180a0861b8080c8d02821806370101984086608080c0504131806020310c98166018080c0504301806372c014ae246
  | 6, 0, 2 => 0x2f0dc04060407d80406339740a086010180a18563118063742818101f6200080c0556821806c603014102461b8080c082687d8ac37010188616601808b0b30295d8ac2f010198a08600008e606028214060203014106461b81932050c091806021a8d010ac60101850050431185e93010180a086
  | 6, 0, 3 => 0x648dc04580295d804060293830ac61b8080c180fb1180637013300a0860181850050409198237010180a086010185005041399962f010180a086650080c99028218063744819101f6648080c050408d8002f010300a0851b818120504091804064c81410c8601018ce0504131806c7010180a086
  | 6, 0, 4 => 0x18dc04d9043618ac020301410d7601818baa302821806376b01410d561b8080c05043518a637010180a086191000406028219a637690180a086018dc0c050434586e0202821a02261c0bc1e0602821880370301410246678dc04060282199237013380a086018180a18122b186e02668180a186
  | 6, 0, 5 => 0x1b8080c4e0c07d8067e050180a08601b8004060282190c02032640a1861ba080c99490219423703014102461b808101f6f889806370101410de6018080c180fb7580602041303e2266e0dc04060282199237010180a04601b6c04060286199237240180a086018194605041319b4020301410ac6
  | 6, 0, 6 => 0x1b8087499028218000203014107d5018dc6a59028218ac370328c0a086728dc04060407d806e40301410646718dc04060282186e02710180a0861bb84b2060282186e02030e40a186018dc0c180f8918800203014101f61b8191405040918062f01014302261c0cc0406028218062f012ac0a086
  | 6, 0, 7 => 0x648080c050c2b1806ca01018101f61b8080a08112f186e020301410e96018dc1a060286180637740180a086648080c280282180602030203ec86018ddce06028218ac37010203e2261b8080a082a889806370111410166730dc0c05040918a60203014102362b2a404060282186ee10301410246
  | 6, 0, 8 => 0x18dd043f0282180002030149c2351b808a0050408985e020301410bc6000dc04060281140637010203e22601a080c92042b19d637010180a0861b83c0c9902821804e1598180a086018dc0ca3028218ac2f01018101f6178080c050415580637750180a086018bcf812028218ac37010a40a086
  | 6, 0, 9 => 0x19f80405040899923701018301f6018dd0a050408980689650180a886018dc04290282186e02028209a226018087405042b186e025b0180a086178093215028218062f038180a086768dc04060282186e9303014102461b8088aec0282191e37010180a1861c0bc0c05040918702f010300a086
  | 6, 0, 10 => 0x18bd0a060282185e0203014104d6608080c050c2b186e024ca6c0a0861b8080c050c20180637448151022601a1804060c07d8062f078180a1862b0cc04060286186e024c9140a0861b8086a061c8218704b010180a086018dddc06028218bc37010141022617808a0060282180c990282098246
  | 6, 0, 11 => 0x1b9640c9902821870020301410236018dc04460415d9e660010180a086018080c05043c9806020301410ae6018dc3406028218062f448180a886201f004060282186e020286044c46018080c052693186e02032f40a086018bc04067882180637780180a086018dc04ef0282185e5e010180a086
  | 6, 0, 12 => 0x1b8080c050c37d8ac33068180a086018dc1e060407d806022281410ac6018080c5d0286185e020301430c46360dc04060282180637010fc0a186608dc04060c07d9ea37690180a0861b9f0048a0282186e020310c0a4d6013340c050413180406041303ec460101932050437586e0602bd010246
  | 6, 0, 13 => 0x1818104c0f891804b3032640a086018dc24050420d8040604138981f6018bc0c05043e99ca3701014102261b8080c05043e580637033e00a086018dc0a181109186e7c0901410c462b00c1a060282186e02029383022601980040504089806020301410f762b0081e060282186ef6010180a086
  | 6, 0, 14 => 0x101932080fab18062f03014302467f8080c05042b19fc370301410246018dc04450407d86e020301410fd61b8080afc04089806370101810fb6178080c0527061806020282044c861c0dc0406028118800203014108866d0dc04050408986e060407dbe2460101872050413187037240180a086
  | 6, 0, 15 => 0x1b8180a08122f1806378181411026018dc0406028618ac37030203e2461b8180a082a8918ac2f0101410226000e01e060282146e0202c04102260196c04060282186e7c09014104e61b808b00902821806ca0101410226728bc040602821a0037010180a086018dd120602a0d806590301410ac6
  | 6, 1, 0 => 0x18dc04060282d804064c81410646018bc04050408986e890301510c46018dc04062786190c02032640a086018dc0406230618067a448180a086018dcb2060407d80637030160f066018dc0c05444158fc020301410c4601b6c040602821a08020301410ac6730080a08112b186e850301410c46
  | 6, 1, 1 => 0x1bc1004060407d9cc37010203e226018080c051186180637290180a186648080c082607d806860101430226018dd04920408986e02030143108620008b0060282186402280180a086198080c050420186e021a8d010c46170086a060282186e500301410246018dc0c080f891992370101430226
  | 6, 1, 2 => 0x1b8080c992185986e89030149c8861b8080c05041718070d010180a0862d8dc0406028218800203014105761b8080c05044318060203014110b60180966060407d8bc370301410246019f80c05040919922f010180a1863f0080c050413986e06028209a246018dc050a02c2586e8503014104e6
  | 6, 1, 3 => 0x18dc05120282191e37010180a0861b8080c0504445982370101430226300080c05043118ac2f078180a086880080c05042b186e0245014105761b8080c050409d804050413044c461b8080c9a02821806371a8d010246018dc050f0282186e021a8d0104e6870dc040602821992373e0480a086
  | 6, 1, 4 => 0x2000854060282186e02030240a186010180a08643119822f010180a186010180a082637d8762f010180a086018087e0504131806a5010180a236018080c810282180714010180a186018dc0ca304059806370781410226018dcf612028218040602821911361b8180a181231186e89820180a886
  | 6, 1, 5 => 0x18dc0c920429186e060293830246648dd0a0602821806600301410246650080c05043118c00203014104e6608080c05042b1806020310c2cac601814104c11091806370101411156018080c080f99180405041389822601a1804060407d804060282158bf6018bc1e060282187a2f010180a086
  | 6, 1, 6 => 0x200dc040602861a303701014102268b9000406028218062f0301410116648dd120602a218ac33010240a086200080c05041719267a010180a086018dc0cf1490219ca370301410246018080c0504459806820101850086012640a08112b180602030a00a186018bc0406208218ac37010fc0a086
  | 6, 1, 7 => 0x1b808a00621821804063381410ac6018dc043f028219940203014104e6608dc04060407d87037010198a0861b81932a30282186e02030203ebf6018180a08123218062f011140a0868d0dcd406028218ac370282044246018dc04411a0219b4370301410246010180a082732180602034640a086
  | 6, 1, 8 => 0x1c7804060282180633010240a086508dc04060286180637010d0111d62b0bc0c05040918b602032280a086018080a086e889806372c81410226178080c05040c186e024c8203e2267f8dc04050408986e02034700a08601b280c0504091a3637010180a086548080c99028218cc020301410576
  | 6, 1, 9 => 0x1b809c2060286186e021d01410c46018bcb2060282185e0203264101f61b8080c0504489806020313c104c6018de4205040898060203118104c6018dc043f27821a08ca010180a086018dc0a081109186e02032280a186018080c0504481806378f8180a086430080c050c31186e820324810c46
  | 6, 1, 10 => 0x1c94040602821806025981410226019480c0504131992370301430246010180a082642186e020301410546018bc0c05040918062f010300a0861b8080c050449186f0401014102261b8080c670407d86e022c014af236730dc04060286186e0228019240862b12c040602821992020282098226
  | 6, 1, 11 => 0x930dc04050408980633010540a0861b83c0c0504311992020301410c8617c100406028219cc2f010141022601808101f112b18ac37010189e08601a180c050c0918ac37010188c0863d0080c9902821880020301410246430080c052706186e8203248104e6018194605042b1806021a81850086
  | 6, 1, 12 => 0x648dc040504089806370328c101f601a5404060407d8004001018101f5018dc052a0282180637034a4112861ba4c04060286185e02030141004664b280406028218702f010180a1862b0080c050408d8ac37290180a086938dc040602821806371d0141024601808b0052615d86e021d014104e6
  | 6, 1, 13 => 0x18080a0811191806020301410236880dc0405040898068601014102261b8080c050442186e0f03014104e6968dc048a0282186e022281410c46608dc0c050c0918ac37011600a576200080c430282185e0203014112c6198080c090282180c050413048c46010193205260618060203014112b6
  | 6, 1, 14 => 0x18080c05044c186640010180a08664a180406028618703701018101f6018080c05044bd85e02030300a0862b0dc0406028118ac37240180a0862b2ec0406028218642f010180a0861b8080c390405986e02048480a086178dc040c028219926f010180a086970dc0409028218067c3d0480a086
  | 6, 1, 15 => 0x608dc040504089806370110c2c2260192c041502821a6237010180a086032640a08122b18067a01018101f6018dc8a05040918040602821bac46001581e060282146e590301410c461b8080a08112fd86e0222814104e6018dc04ce0282188002030152408603014104e2609180637011600a576
  | 6, 2, 0 => 0x608bc040602821a6c37010180a0860101932080fb7592040010180a086018de6a060282185e020301410bf6200080c120282180637720180a08601c5004060282186e020301411346018dc04060281186e0203014113361b80a64060282180637240180a086018dc04582315d80602030040a086
  | 6, 2, 1 => 0x1b8080c05041f59b83701014102261b8080c180fb7d98286010180a186018080c4c0c07d8060602821ba2461b81932080f8918040645014104c6012cc0c05043119fe370301410246010180a082737586e5903014104e61780932050408999237078180a0861b80a700602861a6e37010180a186
  | 6, 2, 2 => 0x1b8340c99028218060602cec10246018080c05044e99cc0203014104c6013340c05042b1804e103014104c6458dc0406028219923701018820860183c0c05041918ac372f8180a08601018101f563118a62f010180a0861b8080c050408599e2f010180a0861b808ce050408980637014e40a576
  | 6, 2, 3 => 0x180908060282186e020301430bc601acc0c0504091964a9010180a086012cc0c0504139a7a37010180a086648dc04450282186f040301410246730dc0a0811091806379e0180a8862b0dc04060c07d86e0203014aa18601accb20602821806373e0480a186178080c6702821992060282098246
  | 6, 2, 4 => 0x10180a083231186e02032280a086018de820602821806370301411406430080c0504311806375181410226010187205042b1806060407c48ac601a540405040898004001014102251b8099a060407d80406041383eac61b8080c05044fd86e02030149c236018dcbe06028218063701018113e6
  | 6, 2, 5 => 0x1b8080c05268618800203014107d6018bc0ca3028219cc37010180a08601d14040602821992372c8180a0861b80a88060282188002030240a086018de86050408999e37078180a0861b8080c05045098062f740180a0861b808a006028618063701018301f6498080c0504131806a90101410226
  | 6, 2, 6 => 0x1a180c0504091a8e37010240a0861c0dc04050408990c0203014104e61b809c2062302186e02030e4101f62f0dc040602861806370110c8a166000bc0406028114062f010203e2261b8080d46028218067e010180a186648dc0c050409199237010300a086018dd0a060286185e0f032640a086
  | 6, 2, 7 => 0x2b1b40406028218ac02068180a0861c0bc0406028218063706818101f6648096606028218074a0301410c861c00c1e06028218067a0101410226018dc04351a06186f490301410246018180a0812191a203703014102461b8080c430b31180406028209c6461b8086acd1a021806370901411486
  | 6, 2, 8 => 0x1b8080c050453d982370301410246018dc0c430b09186e022c3840a5761b8080c432705986eaa010180a0861b8180a08122fd804064c9740a0861b8080d4e0282186e0203014114d61b809323f02821a9837010180a0861b808ce45028218e402030a00a086648080c080fab18063701014114b6
  | 6, 2, 9 => 0x1014102256311807550101410226a38dc048a02821aa837010180a086018dc0c050454d80660010180a186000c80406028214040602820c92c6018dd120602d49804060282246ac6018080a4c0c08980037010300a085018dea2060282186e99028204424601aa41e060282186e020301411506
  | 6, 2, 10 => 0x18dd46450282186e02030203e806018dc0c050455d80637448180aa46ab0dc040602955992020301410646018bc1e060407d85e064c814102462b0cc04060407d86602030141055664a180406028219ca37010180a186360bc04060282188082010180a08601018104c0fb7d806860d0180a186
  | 6, 2, 11 => 0x1b8099a0504089804050413844ac61b808101f11311806ca010180a186548080c05043118067c09014104c6010180a086fab186e02ac8180a0861b819460504311806021f81410ac6018080c050c3218063703014115861c0dc1e060282186e0633814102462b0dc04050c0899b437010180a186
  | 6, 2, 12 => 0x2b0dcf8120282186e02032649e086018dc045802d6d86e029c0180a0861b8080c9923021a6e37010180a0861ba140c050448d806370101430226018dc04ab028218702f010180a046010180a08262f186e020301410d06018141022122b18702f240180a086018dc0c05045698ac2f010180a186
  | 6, 2, 13 => 0x199780406028218063703014115e601808101f6e8898045003014104c61b819460504139aac37010180a4d601a540c050409180040030141024560a180406028219ca37068180a086178099a060282186e0203014115d6018080c5d0407d85e02030203ec46018dc043f0407d86e02ae0180a186
  | 6, 2, 14 => 0x18dd0a120282180406028209a4c63d0080c050431180637428fc0a086200086a060282186e021c81410226018dc101f110918063703014115f60101932050408d86e52032640a086018de3e060407d86e02041383e22601aa40c05040918062f010180a186018dc0434040019520203014104e6
  | 6, 2, 15 => 0x18bc04060282d86e022c2640a5761b8086a8a0282185e02030209c1f6018dd123f02a21ac437010180a086018080c28040598063703014102d61b8080d610282186e020301410a761b8080c052a859806373e0480a08601a140c050413180637035800a886018dcf83f02821806374101924186
  | 6, 3, 0 => 0x18dcb2050415d992020282044ac62b0dd0a060282186e024c8540a086018dc0e0602821806021a8d0104c6018080c4f042b18703703014102461c0dc040c02821806020311810ac6018dc1a050408980637010e80a18601a240c052622186e02030203e546178080c39028218062f030203e246
  | 6, 3, 1 => 0x18dc1e060286180717078180a0862b0dd120602a21806520301410ac6018bc1a060282180406028215908601d9c0406028218067a0301410246010180a4c0c311a1c3701014102263d0080c050413999237738180a086018decc0602d95ac837010180a1861bd8c0406028218ac7e010180a086
  | 6, 3, 2 => 0x1b8080c080fc2180637448180a886018bc1e0504089804064c8a00a086010180a4e260618ac33010141022601818501b02821806022c014aeac6648dc04080f88980637428180a0861b8080c4333859806371f814108861b8080c0504135992370328c0a0862b0dc04351a02199295010180a086
  | 6, 3, 3 => 0x178080c0504201ad437010180a0862b18004060282180637448189e886018dc0405b4da19b40203014104c6018080c051195d80c050409158c460101932050c2b1806373e0189e086018dc04450286186e02030981057647a180406028618060203020461f61b8080a0811201806060293030246
  | 6, 3, 4 => 0x19e80c054902186e85b80180a086178080c050448d804060407dbac461b80ade060282186e0203014116e6649e8040602821806370310d46166018dc14060282187002030141064601db40406028218060203014116c62b0dc0c050c091806ca010fc0a08601dac0406028618063701160ae1f6
  | 6, 3, 5 => 0x1bb340c0504091806020301430dd603014104e122b1806372c8180a186018dd0a580295d86e060407c48c461b8080c990c07d80637011600a0067f8dc040602861806370301410fa601808ba050408999202030149a4c6178080a0811311ae637010180a086018dc0c05045c9806373e01411716
  | 6, 3, 6 => 0x1818101f6e89180776010180a0862b0080c050423980406041383edd6648080c052606186e0d0301410c461b818cea30282186e0203024101f6019e80c1202821806370313c10886018bc043f0282186e021d5d40a08601a18340602821806370301430246018080b740408986e0202821be226
  | 6, 3, 7 => 0xbd0dc0405040898ac03078180a0861b81872050409180602598180a1861b8080c05045e580602030a0101f6018dc0406bc5dd96437010180a086018bc0a081109186e06041383e24601a080c920413185e02028209c226200080c05040619e637010180a0861bc100406028619cc370101430226
  | 6, 3, 8 => 0xbd8dc0406029359cc020301410ac601b280406278219167e010180a086013840c05042b18ac86010180a1862b0dd04064902186e02030ac0a0861b8340c050413980002030149a4c5698dcd406028218803701018101f60180874050413180602030603eac6010191405042b186e020301602086
  | 6, 3, 9 => 0x1b8080a0811421a2037010180a1862b5f404060282180686010180a1862029404060282186e0203228101f6648dc040602861806370113c102261783c0c05043118ac37010e80a086508dc04060407d806370111810226608080c0526061992060282048ac6be0dc0406029559925b010180a086
  | 6, 3, 10 => 0x2b0cc0c050409185e0203014110861783c0c0504139806022e9140a0861b9f126120282199237030203e246498080c05042b19922f0101410226018dc0c92045fd9cc3701018101f6018080a081188986e02035f80a086018dca4050408980056068180a0851b809c2060407d806020301430646
  | 6, 3, 11 => 0x16c04060282158237010180a186648dc1a0602821806370101b0a0861d8dc04060282186e021fe100a0861b8080c050c2fdb0637010180a1861be08040602821804062e81410c461b8087e050431180637c08480a0861b8180a0812201ac837010180a086018088a050413180637c00180a086
  | 6, 3, 12 => 0x18bc900602821804062e814104e61b8087e050413986e02036180a086019640c0504131804064c820981f61b808a0061a0219fe0203014104c6018080c430288d8ac37011140a086018bc04580295d86e9301018101f61b81410221231186e024c814302261c0bc04060407d8000203014105c5
  | 6, 3, 13 => 0x1b814104e1109180637011140a08647a1804060282186e020319c0a186018bdc8060282186e0602821be246018dc0c050404586e023da640a086018bc040602811806062e81410246018dc053c0295d85e060282048c46010180a4e2605985e02032640a1861b808120504089806371f81410246
  | 6, 3, 14 => 0x2b0dc040c02821806020286044ac68c0dc04060282186e020301410306648bc1e060282185e02030240a086820080c05041319cc020282098226718dc0406028618ac372c8180a0861b8080c7f028218060f03014102361bc10043f028218060214014102261b9f1321202821806e0010180a186
  | 6, 3, 15 => 0x200080c050408980637016340a0861b8080c4f04311804060407dbeac61b8080c050463186e020311810c461b80812051a02180637c5814102462022404060282186e020327c0a086178180a08270918063701014118a6c48dc0406028218803701014102261b8080c050462186e020301411876
  | 6, 4, 0 => 0x10180a0811b1186e0245014102261b9480c050431180637030141024601aa404060286180637010300a086c88dc04060407d942370101410226018dc0ca3028618802f010180a08601a5404060286180040010180a185018dcb2060282180790010180a236018dc0c050463d8063701014118e6
  | 6, 4, 1 => 0x17a8404060282186e0203118104e61b809c205040898fc02032640a0861ba140c990282187002078180a086178080c052708d99202031740a0865790004060282180637034840a086648dc043f02821806372c8188c086178dc0406028118067c0901410ac60183c0c150282180637010603e226
  | 6, 4, 2 => 0x18dc04060b65186e020301411936648dc0a0811091a200203014104c6018bc04060c07d86e89032640a8861b808b0052bb1186e020301411926178080c8a02821880020301468086018dc0c4f04091880020301410166010180a08562f186e020313c104e6018dc0c46040919cc370101410226
  | 6, 4, 3 => 0x1b8080c050465986e0203020aa1f6011400c05042b1806373e048101f6018180a081189186f04010189e086730bc0406028218063701014af956010180a082708d86e06028204908617809c2060282186e5203014104e61b8080c050401186e021aa64680861c0dc04060286199e2f078180a086
  | 6, 4, 4 => 0x648bc0c05040918067a010180a186930dc04060282180602030149800601809660623021806370101411976
  | 7, 0, 0 => 0xd0c020301410c031bd98040602821c066d1b8080c0504380c6e7c0301410247003246e020301410c031b8081a0602821c6e7c010180a082739586e020301410557018bc040602820aee031b80a780602821c0637010180a08ccb8dc04064c8480a087018dc04060282330ed3018dc04060407dc0637412240c0504380c04062181410ac7
  | 7, 0, 1 => 0xc6e020310c2cc03198dc04060407dc060203014104c0c380c6e060282049287000dc0406028217ec03010182405042b1eac031b8080c050c3e680637010180a0872b00c6e02030203ee031b8080c0504155c06370101886080fb8dc04060282110c47018080c054902158e00018080c0504191801101b8080c0504300c6e02028d010577
  | 7, 0, 2 => 0x18dc059b0301410e37011600c0504311c0637010180a0826b80c5e37010180a187018dcf80602a4810e038b8bc040602821cac37010180a080c3b246e7c010180a087018dc04060286044e001b80932050408980637448080c050c380c6e060282110247018bc040f0301410e37010180a0827221c00c11b8080c0504300e2e370101410227
  | 7, 0, 3 => 0x1c3246e020301410e00018080a08112b180637010180b6904380c6e0203014119e7018dcb0590301410e031b8080c051a061c06373e018240504380c6e0203014119d7018dc04060282030e031b8080c050b061c6e0203014105762380c6e02036700a087018dc0406028232ae031b808f60602821c002f01019320504300c6e0203048101f7
  | 7, 0, 4 => 0xc6e020407c44c0301161660602821c0003548080c0504300c6e020301411a07018dc0c050415c48e03178080c0504091c00031b81946050430dc0406028209c5770000080020301410a031b8180a9204221da6031b8080a08113b246e02030141088701e7c6e020301410e031b9600c0504091c06370101410221238dc045803014104e7
  | 7, 0, 5 => 0xab00c04060282098e03178080c4302821c0637010d40c3404380c6e020301411a278b8dc04060282188e001c0dc04060282186e82010193205043958063701014102276d00c6e020301410e00018bc04060407d806370110c0a08113e840637010180a087018dc0c120282110ed3018bc040602821c66e51b8080c0504380cfc37010180a087
  | 7, 0, 6 => 0x18dc04120282044e038b8dc0c0504091c0689010180a08263c5c6e0203014104e7019806e020301410e56ab0dc040602821c0633178080c0504380c6e89010fc0a087648dc040602820aee031b8080d6002821c0637290080c05043d1c06020301410ac7018dc04054902044e56018bc040602821c06331b8080a08113b246e022c0180a087
  | 7, 0, 7 => 0x1586e020301430c031b8080c050c07dcac37010180a081138dc04060282048c47018bc04060901410e03c80bc040602821c6e021a81932050439586e89010180a087000080c05042b188d1a2b0dc040602821e8e031b8080c080fb80006020301498186000dc0c990282048cc9018dc040602861c060203014104c11380d04020301410ac7
  | 7, 0, 8 => 0x2b0dc0406028202ce37010180a0827091c0637010180a0811380006060282048ac6018dc04432281410ec1018dc040602861c000203014104e5630006e02030203ec46018dd12020301410f1a018dc040602821c0637010180a0847380c0406028d0104c7019f0f4020301410e03010180a0826059c0637410080c080fb80f4637010180a087
  | 7, 0, 9 => 0xdc04061c81410c00018dc0c080f8918ac37010180ac5043800062f0101410226000dc0406041383ec031b8080a0811409c000301018101f6eb00d0c37010180a1876980c6e060282048e031ba24040627821c06021a8180a0856380c962f010180a08764c5c6e020301410e3701018860504311cac37010180a340438000637010180a186
  | 7, 0, 10 => 0x1b8080c120282188e00648080c05042b1800031b8340c0504315806370301410247018dc0d290282048e03be8dc040602821c0637010e80c0504380c5e020301410237018dc04066c81410e031b8086a060407dc06370310c0a081238dc040621814104e701e906e020282044e37010180a9204311d4aa11b8080c050438cc6e020301410c47
  | 7, 0, 11 => 0x18dc045802820aee031bb580c0504091c062f010182a0504380c6fa6010180a087a380c6e020282044fa5018dc040602821c0637014280c050c380c6e02030143109769b246e020301410e031b8180a9204091c06331b8180a0812380c6e7c010180a1871b8080c05490209ceff018dc040602821d9237010180a081238cc6e0203014104e7
  | 7, 0, 12 => 0x18dc04064d81410e3701019320504061c0637410080a08113d1c062f010180a087648dc04062181410e031b8080c4502821c0037010180a08403000062f078180a0860015866020301410c031b818240504091c07a71b8080c05043b98063701014102271b8080c12028209cf2d648dc040602821c00c91b8080c080fb324060203014104c7
  | 7, 0, 13 => 0x18080c050406158e031bc0c040504089e20031b8080c050438005e020301410c460000c6e021f81410c561b8080c050407dc06be178080c0504380c6fa8010180a087648cc6e020301410e031b8080c0504521c062f410080c050438006e020282044c46018dc040602a2030e03010180a082607dcacc91b8080c0504380c6e020301411687
  | 7, 0, 14 => 0x1b8080c433381410e031b8080c0504291c0637030160e08123800062f0301410246be1586e020301410e00178080c050413999237010180a0884380c6e022c0180a187018dc04350282044ee61b8080c0504089c0637010180a08a93b246e02030480a0870000c6e050408848d7b018dc040602821d4a370101932050438006e02028209c226
  | 7, 0, 15 => 0x18dc040602820c8ef5648dc040602821c00031b8080c4604300d0c37010180a08701aec6e060282048e033e0080c0504131c06373e0082405043df00637010180a087018dc0c0504091aae031b8080c052b861c063701019e20504380c5e021a8180a087018dc0406028220ce031b8080c080fe79d82031b8080c0504380c6e0203020301f7
  | 7, 1, 0 => 0x18dc04060407f44e37410080c0504139c00031b808b0052bb001922f010180a086a380c6e060282048e03528dc04060407dc0003010180a0811b0000637290180a0862b0dcf8020301410fa9018dc040602821c0037010180a0884300c6e0621a8c0a0871ba0804060282188e031b8080c080fe81c00c91b8080a081130000637010189e086
  | 7, 1, 1 => 0x178dc04064c81410e031b80a140602821c00370301410246230006e02032640a186018dc04060282212e382b0dc040602821c0637448080c054438dc04064c8141022701c5c6e020301430e031b8080daa02821c6e8901019320504380c6e7c010180a087018080c050413110e031ba080c0504091c0637428080c05043b246e02690180a087
  | 7, 1, 2 => 0x18dc04060282110e00018080c280282180689010180a085638006e06028209c2461b8080c050415e46e370101932051a021c6e02032640a080b380c6e020301410d77a3b246e020301410e38018dc040602821c06370101af0050c3b246e02032280a087000dc04060481410c37010d40c0504311cac37010180a08443d5806020301410ac7
  | 7, 1, 3 => 0x18bc04060282030e031b80824050415dc06a91b8080c0504380c6e02036ac0a087018dc04060286048e031b8d40c0504091c00401b8080c0504300c6e020301431657648dd04020301410e37010d40c0504139c0003010180a1856300c6e0202da410227018dc04050406044e03011600c0504131c0602030141022563d58063701018101f7
  | 7, 1, 4 => 0x18dc04062181430e00730dc040602821806a51b8080a0811380c6e7c448180a0872b0dc040602820aee03178dc04060407dc0637410182405043800063701018301f6018080c051a02158e001b8080c8a028218060203014101656380c6e02030203e227018dd1202030203ee561b808b00602821da6031b8080c050c380c04060282098577
  | 7, 1, 5 => 0x18dc0406028223ae561b808d40602821c0038178080c0504300c6e820101924087018dc040602a4830fad018dc040602821c06331b8080c050c380c6e02d60180a087018dc040602820aeec91b8086a0602821c0637011600c4604380c6e02031040a087018bd4a020301410e56018dc040602861c00c91b8180a0812300c6e022c0180a087
  | 7, 1, 6 => 0x1a2594020301410fb2018dc040602821c0637010180a08d8bd5806370101410227018dc040f0301410e03198dc1a0602821c6e02032640a080fb8dc04060282030c47018dc046a0301410e031b80b600602821c06370101b5e0504380c6e02030480a187018dc0406028235ce0001019320504131806370101a720504380c6e890301410887
  | 7, 1, 7 => 0x18dc0406bc01410e03178dc040504089c060203014101f56380006370101430226528dc04060282188e031be04040602821da603010180a0826380c6e0203014119472b0dc04060282100e031ba24040504089c06370301410181238dcf893010180a087018080c050413048e37010180a0827061eac03178080c05043b2406020301410ac7
  | 7, 1, 8 => 0x18dc04590301410e0301018860504131d9237010180a0826bed00637010180a087018080c432e81410e56698dc040602821c0637010180a08403800062f010180a1862b00c66020301410e03178080c0504089c003701018101f6fb000060203020981f62b0dc04060282048e0317a24040602821d92031b8080c080fb80c6e020301411b37
  | 7, 1, 9 => 0x1b808b0e10301410ec91b8080c0504061cac370101886050438dcf802032640a087000dc04060282178c031b809b20504089c0637010180a08123e8406370301410247001586e02030203ec001b8080c050415580637010180a08b2b80006373e0480a08601a946e060282048ea51b8080c0504139c063701014680811380c6e02028202c227
  | 7, 1, 10 => 0xc6e850301410c031b8080d2902821c0037010180a0826b00c040609014104c7a380c6e020301430e561b8080c0549021c063701018860504380c5e37078180a08701ed46e020301410e001b808a00602821a5a031b8080c05043800063701018101f6018dc04352c01410e03430080c0504061c06370101410226c380c040602a48104c7
  | 7, 1, 11 => 0xab00c6e060282048e37010180a0811311c0637010141022b438000637010d4680862b0dc04060901410e37448080c0504311c0637410080c050c3cb8ac37010180a0871b8080c990282110ec9528dc040602821c00031ba240c054433046e020301410187019f004060282158e031b8080c0504415c005e1b8080c05043000067e010180a086
  | 7, 1, 12 => 0x1b8080c051a02188e37010180a080b311c6e0203014104e11380006020282098226018dc040602822b6e031ba240c0504091d92031b8080a081138dd120203014104e7018dc04060901410e03c80dc040602821c0637010187e0504380c6e7c01018101f79700c6e020301410e031b809ac0602821c5e37010180a086238006e020301430c46
  | 7, 1, 13 => 0x1586e020282044c031b8086a0602861c00da1b8080c0504300c6e02028203e2276480c5e020301410e37010d59a0602821c6e022c01932050438dd1304010180a087018bc6e060282048e00018dc0c050c09185e37010180a082738006e02030149c186018dc04060282210e03010180a08442b1c0003300080c0504300c6e060282044247
  | 7, 1, 14 => 0x648dd12020301410e03011600c05042b1c0637010180a08db3800063701014102267a80c6e020301410e002b0bc0406028218ac3701018120504380c6e06028d010247018dc0c050405848e37010180a3404139c06370101810880fb8dc04064c814105771b8080c05041382cec9ab0dc040602821c064b1b8080c0504380006020301410c86
  | 7, 1, 15 => 0x18dc04d20301410e031b8080ca302821c0003430080c050c30000637410192408601e906e020301410e03010180a082bab1e8e03010180a0826380c6f66010180a187648bc6e020301410e031b8080c0583821c00c91b8080c050c3000062f010180a086018dc04060282046e031b8080c0504409c0637010181205043b246e020301410227
  | 7, 2, 0 => 0x18dc04064501410e00608dc0406028618000203014104c62300c6e7c0101410227018dc04060415c3ee031b8080c1502821e2e3701019320504380d7637010180a0872b51c6e020301410e03410080c0504131c0637011600c052bb8000637010e80a086018dc0458030203ee031b8080c05045c5c062f010180a0832380c6e020301410d57
  | 7, 2, 1 => 0xc6e022281410d5601a54040602821c0637410080c0504380006060282098246018dc040602862eee031b8080c4304059c000203014104e263324063703014102477300c6e020301410e37010180a080fb11c062f3e0080c0504380c6e850301410577018df6e020301410e031b8080c0504001c00031b83c0c050431586e82010180a087
  | 7, 2, 2 => 0x2b0dc04350301410e03178080c0504221c07171b8080c080fb800ac3703014102461c00c5e020301410e031b8180a080f891c0637016e40c050438dc0406028209c1f7018dc04050422044e3701019320504091c06021a8180a0826380c6e021a8480a087018dc040602822fee00010193205042b1806be1b8080c0504380c6e02dc0180a087
  | 7, 2, 3 => 0xbdb246e020301410ed3018080c05042b1c0637011600a08113801cc370101410226018dc04350301410e03528dc040602861c00c9010180a0826300c04060282048ac7018dc04060282374e3701019324302821c00031b8180a0812300c6f03010180a087018dc0c05040920ce00018dcb20602821800370101932080fb001fe37010180a086
  | 7, 2, 4 => 0x18dc04060407c48e031b8080c05046f5c0637016f00c0504380c6e0202820ae227018dc04060282106e0317808b00602821c000301018101f5630e05e37010180a0871b8080c9902a4810e031b80b760602821c66370101932050438dcf8020301410c47
  | 8, 0, 0 => 0x18dcf8020301410e00018dc040602821800561b8080c0504300c6e0203014101f70000c04060282098cc9018dc040602821c0637010180a3404380c6e020301410167018bc6e020301410e00018dc04060286180637010180a0811380c6e89010180a087ab00c6e020301410e03528dc040602821c0637010180a080c38019237010180a086
  | 8, 0, 1 => 0xc5e020301410c00018dc0405040898063701018240504380c6e020301524087018cc6e020301410e56018dc040602821c0637010188605043800063701018101f66980c6e020301410e031b8080c0504091c0003010180a085630006e02032640a08601c5c6e020301410e031b8080c050415dc0637011600c0504380c6e020301410887
  | 8, 0, 2 => 0x637010d40c0504380006370301410246000dc0406028209cc001b8080c050431180637410080c05043d1c0637010180a087
  | 9, 0, 0 => 0x637010180a086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4ff07e27fc0e72e5d7397c7cb69b3adb49ee75bf5efadff3bfffffff8004010fc4ff07e27fc0fffa987ffbd6c53b56fa9df2bf
  | 0, 1 => 0xfc4bb07e23fc0e72e5d7397c58fc4ed07e27d40e72e5d7397c7c5bf5efadff3bffc4a907e23d40e72e5d73960185bf5efadff3bf
  | 0, 2 => 0xfffffffffffff12912a89492a7e72a187393c6c5bf5efadff3bfff6edd7fb6118e40e507207c4003b44f81dc03fa40a105200c40
  | 0, 3 => 0x4964c524b6118a40a105200c40fc4ff07e27fc0e72e5d7397c7cfc4bb07e23fc0fc4a907e22d40e72e5d7396c58a40a105200c40
  | 0, 4 => 0x53b56f894d2b7f7bf7fdb4def718d1a28c6838303b00f81d803f5bf1aaadfb3af18d1a28c6838318d1a28c69fe7e72e5d7397c7c
  | 0, 5 => 0xfffbbafffbfeffffffffffe11803b12f81d82bffc4ed07e27d40e7244d7396018fc4ed07e26100e72e5d7397c58fffbbafffbfef
  | 0, 6 => 0xfff0807ffa108ae4a985721d64f7bf7ffbdfeffa60a185301c64fffedd7fffd7cffffffffffffffffedd7ffed580000000000000
  | 0, 7 => 0xe72e5d7397c7c0001228000283ffffff8004010fffedd7ffed58ffffffffffffff7bf7ffbdfeffffffffdb4def7fffffffffffff
  | 0, 8 => 0xbcdbb2de68fc3b69b3adb49ee7e72e5d7397c7cfffffd7ffffd8fffffffffffff5bf4cd2dff13cf7bf7ffbdfefffffedd7ffe118
  | 0, 9 => 0xb69b3adb49ee75bf5ef80040105bf5ef894d2b75bf0802dfa108ffffffffffffffffffffffe118ffffffffffffffc4ff07e27fc0
  | 0, 10 => 0x43244d219703cfffffffffe1185bf5efadfe1184964c524b6118ffffffadff3bffedffaff6ffe7fffedd7ffe118f7bf7fdb4def7
  | 0, 11 => 0xfc4ff07e27d40fff5effffe118fff0807ffa1085bf4cd2dfe118fffedd7fffd7cfff4cd7fff13cfc4ff07e27fc0fffffffffffff
  | 0, 12 => 0xffffff8004010fff4cd7ffe1185bf5efadff3bf0004450004010fffedffffe118fffedd7fffd58b52b355a91ed8fff1aafffb3af
  | 0, 13 => 0xfff0807ffa108b69f7fdb4def7fffed07fffd48fffffff397c7cfffedd7ffe118fc4ff07e26100000122d201ee7fff5efffff3bf
  | 0, 14 => 0x43244d219703cfffedd7ffe118ffffffadfe118ff6bb87fb3fecfffedd2dfe118ffffffffffffffffffffffffffef6edd24b6118
  | 0, 15 => 0xffffffd305c74fffa987ffbd6c0001228001ee7ff6ffd7fb7ffcff6ffd7fb7ffcff60807fb2108f7bf7ffbdfefffffedd7ffe118
  | 1, 0 => 0xfffedd7fffd7cfffa907ffad48ff6ffd7fb7ffcfffbbafffbfef5b65ed2db73bcfedffaff6ffe7fffbb07ffbfc80000000001ee7
  | 1, 1 => 0xfffffffffed580001228000283e72e5d5305c741b61ad0db03bcffffffffffd7ce72e5d5305c74fffffffffffff5845e02c27380
  | 1, 2 => 0x4964c524b6118fffedd7ffe118fff0802dfa108fffedd7ffe118ff6ffd0004010b40b305a01ec0a40b32d201ee7fffffd7ffffd8
  | 1, 3 => 0xb69b3adb49ee712912a89492a7e49e52f24fc43ffffffffff3bfe72e507397c48fffffffffffffe72e5d0004010fffedd7fffd7c
  | 1, 4 => 0xa40a1076b2d480000000000000fff5efffff3bf5ad5eaad6f3a7fc4ff07e27fc0fffbbafffbfeffff5ef8004010a7ba1fd3d8c7f
  | 1, 5 => 0xffffffffff3bfa40e555204c50b69a185b48000000f7f8005ef7e72e5d7397c7cff6ffd7fb6118fffbb07ffbfc85845e02c27380
  | 1, 6 => 0x12280012a7f7bf7ffbdfeffb69b3adb49ee7ff60807fb2108fff0807ffa108fffffffffffd8fffedd7fff13cfffedd7ffe118
  | 1, 7 => 0x7393c6cfffffafffffefe72e5d5204c500000002dfb3affff08ffffa13ffffedd7ffe118e72e5d7397c7cffffffadff3bf
  | 1, 8 => 0xfff082fffa10bfff08afffa12fb69b3adb480000000007ffbfef0004450004010b69b3adb49ee7ffffffd204c500005678004293
  | 1, 9 => 0xfffffffe27fd0e72e5d7397c7cf7bf7f8004010e72e5d7397c7cffffff8004010fff0807ffa108ffffffdb4def700056f80052b7
  | 1, 10 => 0x5bf4cd2dff13ce7be5ff3dfc7f03200d019003c000000219302cfffffffe27fd0fc4ff05a05ec003b00f81d803f5bf5ef8c6c393
  | 1, 11 => 0x4964c5000401018d1a28c6838349608024b2108fffffffffe39bfffa907ffad48ffffffda05ed0bedbbadf69fe71091228848283
  | 1, 12 => 0xfc4ff07e27fc0ffffff8c6c393fffedd0004010fc4ff57e27fd0ffffffd204c50fffffffffe118ffffff8004010fffa907ffad48
  | 1, 13 => 0xe72e5d7397c7cfc4ff2fe27fc3fff5efffff3bfe72e5d0004010ffffff8004010fc4ff07e27fc00000007ffbfeffc4ff07e27fc0
  | 1, 14 => 0xf7f80052b7ffffffdb4def7ffffffff6fff75bf5ef8004010ffffffffff3bf000f7f8005ef7fedffaff6ffe7fc4ff07e27fc0
  | 1, 15 => 0xffffffd305c74ffffff814c0370000002cfa38b5bf5ef80040104964c524b611803b00a81d802f08408024b2108fc4ff07e27fc0
  | 2, 0 => 0x5bf5efadff3bf03b00f81d803f0000000000000ffffff8004010fcdff2fe6ffc31841a00c203805bf5ef8c6c393ffffff8004010
  | 2, 1 => 0xe72e5d7397c7cffffff8c24390fffbbaadfb3af0000002092008000f7f8005ef7e72e5d7397c7ca40a105200c4000000024b2108
  | 2, 2 => 0xfffff07ffffc800044f80040371ad1aa8d693a7fffbbafffbfef00056f8004010e72e5d7397c7c00000025fa12fffffff894d2b7
  | 2, 3 => 0xfd6ff57eb7fd8ff6bb87fb3fec0840800420100ffffffda05ed0ffffff8424110fffffffffffd8b69f7fdb4def7ffffffdf6dff7
  | 2, 4 => 0xfff0807ffbd6cffffff8c6c393fff0807ffa10818d1a2acfa38b43244d00040105bf5ef8805290bc4bb05e21fc0000f7f8005ef7
  | 2, 5 => 0x5bf1a02dfb388ffffffffffd7cfffffffbdfeff00044500040100004450004010e72e5d7397c7cb7bb3fdbd9eff02900a8148027
  | 2, 6 => 0xffffffdb4def7ffffffde6cfd3fc4ff07e27fc000000000012a75bf5ef8105034f72f7d5a05ed0fff5efdb4d2b75bf0882dfb12c
  | 2, 7 => 0x7bdbeef4964c524b6118ffffff804c013fffffffffffff5bf0802dfa108000f7d0005ef4fffffffffffffe72e5d5204c50
  | 2, 8 => 0xfffffff397c7ce72e5d0105034fff0807ffad48ffffffdb4def7fcdff2fe6ffc343244d0105034fc4ff07e27fc00090028048003
  | 2, 9 => 0x76b2d48fffffffffe1180000007ffbd6cffffff80042930840800420100fc4ffffe27ff7e7be5f80040100090028048003
  | 2, 10 => 0x13b12f89d92bfffffffadff3bffff1a2fffa38bffffff8004c5003b00f81d803fa7ba1fd3d8c7ffc4ff07e27fc0000a100001ee7
  | 2, 11 => 0x3b00f81d803f03b00f81d803f0000007ffb3afe72e5d0004010bcdbb2de68fc30120050090018f7bf7ffbde018bc4bb05e20fc0
  | 2, 12 => 0xfff0807ffa108fc4ff07e27fc0a40a105200c40ffffffd204c50fffffffffe118fff0807ffa108b69b3afbdbeeffffffffffffff
  | 2, 13 => 0xf7bf7f894d2b700000024b2108fffbbafffbfef000e550004c50fffa907ffad48ffffff80040105bf5efadff3bf18d1a28c68383
  | 2, 14 => 0xa40a105200c40fff0807ffa108f7bf7f80040105bf0802dfa108fffedd5b4dc7403b00d01d803c1bf1af8df83bfff6ffd0004010
  | 2, 15 => 0x120050090018b69b3afffbfeffff4cd7fff13cffffffffff3bffffffffffffffffffff884c2930000000001c64b69b3adb49ee7
  | 3, 0 => 0x24b2108e72e5d5205c50b69b3adb49ee7e72e5d0004010ffffffd204c50ff6ffd5b05ef4ffffffffffffffffffffffffff
  | 3, 1 => 0x43b44fa1df03f18d1a28c68383e72e5d7397c7c43244d2196018e7be5ff3dfc7f18d1a28c68383fff0807ffb3afa40a105201ee7
  | 3, 2 => 0x18d1a28c683830000007ffbfef000000000000000000000000000000007ffbfef0000007fb3fecfff4c57ffe118fffffffffffff
  | 3, 3 => 0xfffffffffffff412445209601800000001d802fe60e587307c64ffffffffffffffffffffffffff5bf5e02dff3880000005200c40
  | 3, 4 => 0xffffffffffffffffffffffffffffffffa19703cfff1a2fffa38bfff5e07fff3884964c524b6118ffffff81dc03f4844c02426100
  | 3, 5 => 0xe72e5d7207c505bf5efac27390ffffffffb7ffcf72f7d7b97efce72e5d219703ce7244d739703cfffffff207c50fffffffffffff
  | 3, 6 => 0xfe4ff87f27fe400000f8000037fffffd7fffffcfffffffffffff4004402007000ffffffac273900000000c68383f69f7afb4fee7
  | 3, 7 => 0xa100000c40fc45e07e27380fc4ff07207c405bf5efa19703cf40f707a07ec0fc4ff02c27380
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80f007c07e00c70c1c638787c36831a1b406620070e18038000ffffff8000000f80fe07c07f800670180338060000000000701c
  | 0, 1 => 0xf803007c00600c70c1c6380000f80c007c07800c70c1c6380060007000003f01cf800007c00000c70c1c63800000070e1803f19d
  | 0, 2 => 0x36f31a1b786620000000000000c7001863800600070000038000ff0c1c7f80000c00c00600780007fcff83ff9ffff8f1e7fc7fff
  | 0, 3 => 0xc97ce5e4bf99dff8fffffc7ffff80f007c00600c70c1c03000603003001800600f80f007c00e00c70c1c6380860ff8f1e7fc0e62
  | 0, 4 => 0x36831a1b4066238f3e39c7ff9f07f01f83f807f007000003800038f3e39c7878338f3e39c7ffffc700186380060
  | 0, 5 => 0xfff31a7ff8662ffff1e7ff800007f3ff83f87fff80c007c00000c700006380000f80c007c00000c70c1c638780036f31a1b78662
  | 0, 6 => 0xfff0007ff80000e70f987381e1f78f1e7bc7e7e0600180300060fffc1c7fff87cffff1e7ff8662fffc1c7ff8860000000000799d
  | 0, 7 => 0xc00c00600781c0003e38007f9ffff3fb8000000ffff1e7ff8e62fff3fbfff8662c70c1c638787c36f3fb9b40662fffffffff8662
  | 0, 8 => 0xc77cfde3b89e10600180300060060018030707cffff1c7ff860036f3fb9b7f7ff007000003800036831a1b4767efffc1c7ff8000
  | 0, 9 => 0x30030018006000070e180000000070e180000000070000038000ffff1e7fffe7efffc1c7ff8000fff31a7ff8662f80fe07c00600
  | 0, 10 => 0x701cfffffffff80000070e18038000c97ce5e4b8000ffffff8038000f80fe07c07f80fff0187ff8000f78f1e1b40662
  | 0, 11 => 0xf80fe07c07800fff0e1fff800036f0001b780000070000038000fffc1c7ff8060fff0007ff8000c00ce06007980c77cfde3bf9fd
  | 0, 12 => 0x36f3fb8000000fff0007ff80000000e0000719c000ce5800799dfffc1ffff8000fffc1c7ff800031730598b861dfff0007ff8000
  | 0, 13 => 0xfff0001b78000368fff9b40662fffc007fff800ffffffe380060f87c007c38000f80fe07c000003883e3ffc7ffffff0007ff8000
  | 0, 14 => 0x3883021c4761ef7fc1c1b78000f7ff1e0038000f803007c00600c77c1c0038000ffffff9b78662f7ff1e1b78662cf7c1c64b8000
  | 0, 15 => 0x670f98300060fff0187ff80600003e38007fffff0ffc7f87ffcc70cfc63879fcff00007f8000036831a1b40662ffff1e7ff8000
  | 1, 0 => 0xfff0187ff8060ffff1e7ff8e62f80fe07c07f9cc7701863b80600000e0000719cfe8ffa7f47fe230730018386000000000007fff
  | 1, 1 => 0xfffffffff8e620003e3800078306001803000603f03fc1f807fcfffffffff8060c70c1c0300060f87fe1fc3ff9d0000e00007180
  | 1, 2 => 0xc97c0464b8000c77c1c63b8000fff000003800036f0181b78000ff0ffc00000003003001800600ff8fffffc7ffffffffc7ffff80
  | 1, 3 => 0x36831a1b47fffc90c046480800c0fc03e07f803fffc1c7ff8000c70c00638780036f3fb9b78662c70c1c0000000c77c1c0338060
  | 1, 4 => 0xff8f1e7ffffff0000e1800799dfff0e1ffff19d0000e000071803003e01807780ff831a7fc0662fff0e18000000f87f01fc38e1d
  | 1, 5 => 0xfffcfdffff19dff8fffffc7fff3680181b40000000fff8007fffc70018638707cff0ffc7f80000fff3007ff86000780fe03c71e2
  | 1, 6 => 0xe1800719df78f1e7bc06623683fb9b47ffff800007c00000c7700063b8000fffffffff8600fffc1c7ff8000ff7c1c7c38000
  | 1, 7 => 0x638787cfffffa7ffffe2c70c1c6380860000000003f19dfff01ffff807ffffc007ff80000600180300060c77c1c0038000
  | 1, 8 => 0xfff003fff8003fff01a7ff806236831a1b400000000007ffffff0000e1800719d3e831a1f40662ffffffffc0e62000fe78007f9f
  | 1, 9 => 0xfffffffc00600c70c1c030707cf78f1e0000000c70c00638781cffff1e0000000f870007c38000ffffff9b406620000e1800719d
  | 1, 10 => 0x7000003f01cc7fc1fe3ff87f07001c038007c000000000701cfffffffc07f80f80fe018006003ff31f9ff867f0070e18038181
  | 1, 11 => 0xc97ce58000000f9ffe7fcf8f83c9700064b8000fffffffff8783ffff007ff8e00ffffff98006003ef3fb9f787e33083021840602
  | 1, 12 => 0xf80fe01807780ffffff9c78783fffc1c0000000f80fe5fc07f9dffffffe380860c77cfde3b8000c77cfd8000000fffc1c7ff8860
  | 1, 13 => 0xc70c1c600781cf80fe3fc07f83fff0e1fff80000600180000000ffffffe480800f80ce07c0798000000063bf9fdf803e07c07780
  | 1, 14 => 0xfff800719df87fe19800600ffffffff47fe207f0ff8000000fffffffff8000000fe18007f9d3683fa1b477e2f00fe07807f80
  | 1, 15 => 0xffffff8300060ffffff83400620000007cfff9f38f3e38000000c17ce5e0bf99d07f01a03f80620870e1e4bf99d0000e00007180
  | 2, 0 => 0x7f0ff83ff1ff007001803801d07801e03c0062f87fe18000000f8ffe3fc7ff833803e01c0078038f3e39c78783ffffff83c0062
  | 2, 1 => 0xc78c1e63c787effffff9c00780fff31a0038000000000608781c0003fb80077ffff8f1e7fc7e7ec70c1c638086000000064bf99d
  | 2, 2 => 0xffffe07ffff80000cff80079ff38f3e39c78783ffff1e7ff8e620000e18000000c60c18630787c00000067ff9ffffffff8000000
  | 2, 3 => 0xf90fe47c87f9cff03187f806600870e184381813073e19800600ffffff8438181fffffffffff803683fb9b477ffffffff9f787e3
  | 2, 4 => 0xfff0007fff87cffffff8038181fffc047ff880038f3e3fcfff9f00000000000000070e180000003803e01c00780000cfd80079fd
  | 2, 5 => 0x70000038000ffffffffff87cfffffffbc7e7e000ce58000000c90ce5e48799d000000000701c37f31f9bf867f06801a0340062
  | 2, 6 => 0xffffffffc0e62fffffffff8fe3f90fe47c87f80000000000719d0070e18000000f70f1c1800600fff0e19b400000070000038000
  | 2, 7 => 0x7bc7e7ec87ce1e43f99dffffff8078003c07ce1e03f99d07f00003f8000000ffc0007ffc0670f9833f1fdff8f1e7fc0e62
  | 2, 8 => 0xffffffe38787cc70c1c0000000fff0007ff8e62c77cfd8300060f88fe27c47f820000000000000f88fe27c47f8207f01f83f8063
  | 2, 9 => 0x7ffffff36f3fb9b780000000007fff87cffffff800078338f3e39c78783f80fe1fc07f9dc7fc1f800000000f0038078003
  | 2, 10 => 0x7f01f83f807fffffff803f19dfff3027ff8602ffffff8000e6207701d83b807dffff1ffff8e7ff80fe06007980000f1e0007fff
  | 2, 11 => 0xcffc1fe7f887f06f01b837807f0000007fff19dff8f1e0000000fffffffff8fe307f01f83f807ff78f1e7bc0000f80fe07c00f80
  | 2, 12 => 0xfff01e7ff8062ff8ffe7fc7fe2f80f007c00e00fffffffc00e00f87fe1fc38000fff0007fff99d36831a7bc7e7e3073e1983f79d
  | 2, 13 => 0xc70c1c0000000000000003f19df873007c38600000fff8007ffffff31a7ff8662ffffff9c4060238f3e39c7f79f0070e18038181
  | 2, 14 => 0x36831a1b40662fff3027ff8602c70c1c000000038f0001c78000fffc1c1b4006007f01c03f807c3ff3ff9ff87fff80fe00000000
  | 2, 15 => 0x1700580b801d36831a1b7f7fffff0007fff01cffffffffff19dffffff9b7f7ffffffff9840602000000000787cff8f1e7fc0e62
  | 3, 0 => 0xc90c0464bf99dc70c1c000000037831e1bc0662c00c000000000ffffff9b40662ff0ffc1b00660ff8ffe7fc7ffef80fe07c07f9c
  | 3, 1 => 0x7f01f83ff07f3ff3ff9ff87e3cf0c1c678787c0000000000000c78c1e63c787e3873e19c38781fff0007fff19dff8f1e7fc7fff
  | 3, 2 => 0x30f3e398787830000001b7f7ff3883021c40602c90c0464808000000007c3ff9d0000007f87ffcfffce5fff8000fff3fbffff7ff
  | 3, 3 => 0xfffcfdffff9fdc10c04608781c00000003f807fc60c186307860f7fffffbfffffffffffe3bf9fd0070e0003f1800000007fc0e62
  | 3, 4 => 0xffffe1fffff9dfefffbff7ffffffffff800701cfff3e3fff8783fff0e07fff1800070e1803f19dffffff83f807fc80ce06407980
  | 3, 5 => 0xc70c1c60078000070e18007180ffffffff87ffcf70f1c7b87e7cc70c1c000701cc70000638701cffffffe007800ff7ffdffbfffd
  | 3, 6 => 0xfe0ff87f07fe000001f800007ffffffc7fffffcfffffffc3ff9d0000000007000ffffff80071800000001c78783f68f1a7b47e62
  | 3, 7 => 0xf1e0000e62f800e07c07180f80fe060078000070e1800701cf00f007807e00f80fe00007180
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 446 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 446 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 446 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 446 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 31
  | 6 => 463
  | 7 => 358
  | 8 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8f1b078a2da204d0
  | 5, 0 => 0xffb7fde4fb19cb81f4681f64f0ab5a4ce4f6e901e3d11f7ee350e91edc579d0bdc4240a4b604b11ab508f38ab0b4cb97b0802a1dafa75378abf0ed46a169e88995fd8d97927f0db5918e23c684400c7278629863758aa61e6b88b74469d634d368b06b503d9f5f8132ab05a81f49891f166d6f980683cc4902c31dfc
  | 6, 0 => 0x27b164f52668afb3253f8be5249e5ee6244ab23123a8da94213fea012014b8841f49891f1f3289d01efa8cde1e8569621de501eb1d62fcac1cb356241c1936d31ba8fd461b2a86891af1fb461ae5543519264f94185e1bcc185ae1601783d36c177a9dd21765f31f16e53d671658ec5615d150fb14ef633714ab87781418b8d51411bdaa1305faff12ded9d7107ac0640f0a2ca10ef87a470eccb7400ea563de0d8687440d8147990d7a66490ce919930c5373540b7b5f8909c80e5008e5298e08c0717608be569a0807ec25075016a5071ebcc606e4120e06b6b95906a5dad805eb79380573298d043aed2d043a407d031476fa0209db490035ca780010041b
  | 6, 1 => 0x4798997146fda8a045eb319d45b2a54c4592709745701e224487715b4421a80f43e02b984323f83b4285e062419ad8b24197cdb1413b63c64103154f40d65020408a05963f8b2cfe3f0b3c833ebf5c103da13db43d3209773d277efd3d0e51ae3cc117773c394efb3bcc4b8e3babd8623b610bf53b2a790d3ab9c1273a36cad5395f96ae390d0b5438650d423818317e37ad143d375eccc936874aba3624244534e1be41340c055d33f54673332ee49d3327dd4432c670d932b9d019325683a631180eb23116b5de2f7f7b3a2d6ecb4f2cfd4cb22cf517e02c9221e72c80035c2c5e54df2bde99f52b8ad2742ad82ba3298caa252884112e282e90b827bf8f03
  | 6, 2 => 0x6cc76c076c95b5226a498d1169904ec96821124f67e16b2f66ea28f066c30d4f6539ae4664ef0a7e64894ca364570b426356820c6317270862d8cb5d628562b1626869b7625d83b861e7c79560e58bdf6014a9d05ef5b1065eb15eef5e74b1945e656a0e5e199a5c5df820a75d3edab75d319ff65bfa05395b0b3ef558bcfd23588abc6557bff59157be53ea5745e0fb571cea8357050dfa56b9267355e27372557159c5549d984f53c061ca53334e99527c935651f4736e50fcb6f24fce55994dc3a9474cdf36fe4cc5fa3c4b84bc614b3060ba4af0b99a4ae5bac34ae1d1054a4adf6b4a19e0d6499b52454932a512491276ac48ef7a5e48bfad1f4883fa03
  | 6, 3 => 0x8b34a47b89e9d6fb89bd2e718990c85b8912047a88ad1ada87f051168604fe93858d28dd84fccbd184952cea83e137158341e6cc82843189825e62e781f06d12819b4b088182b759807da9b37fe8c8977efd0f3a7ec2ff147e6b005c7e2ece907deb91e97d1d729b7bb6e20f7b54260d7b366d597a98c0657a9238007a2be2bb79f4fabb79bb57ff794f6d0278b9448078101b4376ec03677677049a762c3e5d7602ecb775d6a326744fee30744d53a674391d8f73fbe2cc7364e1187359c7d672d87a3471d64e8671c71b6c71a8d4f071347e7f70d0c1256ff442ca6f81fc0e6ef970426ee8d5556e5c328b6e37ac586e13b8366dd89c0e6d5d4dc16cf1b3e0
  | 6, 4 => 0xb7c62c7eb749d50ab62bf158b574c2ceb533f09fb4a3af31b34b2de9b2a179deb2a00218b25bf2acb22ac669b19cb481b110084db102406bb0f45aa7b0d17b42b03b1c5faf58ea2faf0e81c7aeb1faadadcd0863ad81abe0ad10faeaac207a85abd3209dabb1a6e8ab52db62ab271925a99d6bb8a97755a4a85bc329a8255610a62bfff7a5d0888ea577da2ba56a1249a505814da4e102aba4d670c4a406231da39ac362a35a4b36a190249aa036e95b9ed629319e2dbe589cc395079c7b3be79c4321e29c224ca49c029e899b5bb1f19b5572649ad4709f97942172942d0a4992db9ffa91d7069f9180cfe590fb286990853dfe8f6a7ab58e6a85208e26e5f7
  | 6, 5 => 0xd825bc9ed7fb8f7bd78489b0d6d828a2d6090399d5dcd35bd4f3c4e7d4e16939d43a869fd3ca8f6fd23889ebd1f8e2cbd19460c6d11892ced03db7cacf6ae6fbcf2c69f5cec12179ce8e225cce00b9e2cdef7705cd5dbff6ccd7abf8cc37f673cb7a0fdfcb5c187fcadec611ca2c216cca011952c9e6e84dc9ac6cdec9706850c95d344bc955416bc92eff1fc8b74ff0c8a2587dc89d7b8fc6cda653c6bcc5edc65f3294c610ee06c5a7dcd0c2d474bfc2688bc0c1fd94bec1f8ba8ec1c72259c1134e17c060a091bf625b31beb94159be8a4766bdbc8780bc8b9d4cbc69a964bc0e880fbbf13299bbea8865bb2d697cb9719e2ab95247afb8852f28b8031352
  | 6, 6 => 0xf8e09f66f8d2d784f8a2bf0bf837603df7bad5e3f7b34be2f7ad0e01f6cf8829f6af865bf615496af5f4fc2af56a71faf55337a9f5336212f3e15271f3b571a2f38a0ecff3702408f3498f0ef1deac57f1d10e6ff1a30c32f1582cd2f0ffaaaeefdc7d24ef8bcdfbef0690bfeef3636eeeb6c0aeee12c54deda785b4ed41d198ed2e695fecde4c59ec6f887bec5ed828ec41d777ebf6128deb9e1ad9ea7e1bbfe4e004dee4db98e8e4444f02e3a2e59be2923d9de271cd96e2295a12e0c7af99e0b0c46fdea63821dea4ce9edd3292dfdcf7b9f8dcc9e4eedc7c286adc457716db8fa3d3db7af8fbdb2c04c2daba50fad96a2915d96867bad947d6bcd8af2972
  | 6, 7 => 0xff4c35b5fdf4a2a0fd93ab53fd56bc3dfd03f230fcaae456fc7d7b9efb6d2ecffad792e2fad3ffe0fa9321d7fa8559f5f9a8b337f9963cc4f95590f2
  | 7, 0 => 0x358f846f3578c84e335a9b0e31b30d7c30b17a1b3092a0e22fc81c1b2f57be142ee5f83b2e7627092d6782ad2ad82ba32aa950482aa4095a2880e0ed280c0815250869ae25029ba3242a74e0241a19e72358f6eb22f2b3902232fccd1f601c511df0a8231dbf2e791c91f0b51c7f660e1bd38e271b9b06e31a93f4c6197283231957081118bc18ae189246be17a485a017802805169ead13167ebc1d1658ec56161ad833159b56a614c25be7147be17a147387c8131d3b54122bc8a911f546a6116ab8e31044ef601000623e0e62c7b30db3a33c0d31a8270b8bbf6b06d33f740626d89105a02dba0499b2c103edab490346c6ec02c7e1c6007bfa2a002f4827
  | 7, 1 => 0x5df820a75db7a25f5d3edab75d017f515bcd8fcd5b53dfd65ab5abb15a910ab55a24f22f59bf3e13595bb8d458871ddb57be53ea5731eb8a571cea83563d6c9d55fdc57d55e7a0d653e4bf65538ed0be52bef5e2526f455b50c1bb7d5015e3964f1d7d8f4e31041e4cfebf194cccf8674ca3de694c6505a34c50a0f34b36c4a049c137dd48be36e947f73761479da6ee479295b9470ecdb246d957714541e84844efaef6448b58424488eff6443331984298d5fc40fd5c89409f8ab43fe16c1f3f1911403ef2c9303e22f7d83d7b1e3a3d628f123c394efb3bbd9fd83b8c25f93b41294f3a36cad538b8fc733889bf72375c328c3661bf253627b04f35958136
  | 7, 2 => 0x9244de839242763791ffdd07911bcb6190943691902d5b0c8ff96af68e6a85208d8425078b1d15ca8a7a9a9d89bf9e398875e2ba86c36049868acfaf85db428985cf5b4385a3bc0f859d96c6852f6aa284013fe782843189824ebd768130b34b8128f3f3804dee4d7dd7bdf57dc3c7c37b7c8fb079fc07f67858dcaa77d5519e75a33707748bed82739f2b3971cfbe3471cce63970d0c1256f1f7e7a6db5f55b6bbf6b7e6ad542766a75398c6a498d1169904ec9694152886874221a6724e6de67108e5266ea28f0655e0be164f1090064bb1a686438425e6430b85d63ff7f476356820c62a89ff761b3740a61b0ce8d5eec2d245ee65ec95e4e7aea5e199a5c
  | 7, 3 => 0xb49043bcb4505508b40e899fb40748eeb401a675b3aa32ebb37b151bb275c1e6b24f2404b1838f47b1295a81b084e60eb03b1c5fb0316723afe37ca7adf473f8acd99b96ac584a90aba7945fab7128a0ab271925aa014fa2a86c13e6a85bc329a837e8f9a7de7870a6ea9da8a5dd0329a5d0888ea4a77657a42a80b8a4234630a3dc3944a3bebdf8a37ea8d1a304b735a258df4ea10a5eb9a0e187959de979739cee05e09c26fc249bea8a5f9bca85189b2c66e99b0132a19aa7bad89941b91698fd6fd7988b180e98440b229839f57d9794217297941ecf976de83c96f519d9967edfc89549597394ffe11f94e23c7194dbd1b49492ddb293ffe5d592a93537
  | 7, 4 => 0xeac36ef1eaac3b0be8f3ed30e8dba282e78c552be7311744e703cb5fe6527f1ce5f2c308e50d18f3e4386609e3412cc1e1df1b87e183f5d5df9a4d5adf35f6a6de7c5035ddb2f137ddaadc85dd09d483dc5b1b28dabcacbbdab6ff36da5e734ed916e5cfd6912bf0d35f5289d358ca24d271ba71d1c77aa0d15e3226d11892cecedaf033cea8ef3bce16f6e3cc3c097fcc39a4bbc8de18bcc724aea6c708d5a6c629c73fc43bc065c3827a75c169a7a0c0cf08e9c0a94172c088584ac02871debe01f3a8bd4fdec7bd15572dbc1d1430bb70a784ba2b822dba11faf3b9eea521b99fd817b9653685b95ca379b8db3bf4b8b93da7b6e02c80b5f8321ab4f2b450
  | 7, 5 => 0xff33d146ff18459ffe971ab2fda9c5a0fd76da79fd533e5bfd373359fd1304b1fbadfa39fba0a51cfb6d2ecffaa3a2ccf9a8b337f9554771f8f9194ef85d4df5f56a71faf3e15271f31b7ab4f303c3f4f2feec90f29bf981f071128bf05ab396f04782b3f0457ffeefb5a3deee9b0dd6ee18b783ee12c54ded6973f8ecf9a39fec663512ec58a0dbec23b66cebf3dd49eb406b8feace13c6
  | 8, 0 => 0xfe971ab2f9554771c708d5a6c43bc065a0e187958ff96af64e31041e46d957711957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x21046100d0105200
  | 5, 0 => 0x1083208042882900510c1201a420a403484148069082900d20c12014621040200320406106410080000000a020a40340414806808290050105200a420a402000000028082900d2105201a020a400003104068082900d0105201a020a4034041480680829008000000000000001404148040084080a3108201
  | 6, 0 => 0x1882020002840000000010000a1000001c200000084040000001000000020000000400000008000000000000001000000040041440400000010008c10100000004000000080000001000000000000c2000000000800050808000000000000000000084040000000001001010020020200018400000000000012100
  | 6, 1 => 0x20a202000000080000000800000010000c2020000000800000010000210000000000000184000005080000000000000000200000008000708000105101000000040042040400000010000a101000000020000840000010808000a1010020a200000000080000001000000000001420200414400000508080006100
  | 6, 2 => 0x1c202000000080026080800021010001c202000000040007080800000020001c200000184000000001000000000020a2000000000800010808000e100000000000040040400000010000000200024200000000000000001000021010000000400008400002608080000001000000040041440000090808000a101
  | 6, 3 => 0x42020031040400070800010810100004202000000000009080000121000000000000018400004608080006101000242020002840400000010000e100000000000000000800010800000e10000000000000000040046080800000020001c202000000000003080000021000000c20200000006808290080000001
  | 6, 4 => 0x20a2020041440400000008000210000000000000000040000001000000000020a2000000000800840808000000000000002000000080005080520c120100000004003204040000001001001000000c2000001840400828808000000000000004000000080007080d21052010002420200400404006408080108101
  | 6, 5 => 0x2102020041440000000000000000100014200000284040009080800000020000c20200008400008288000000002000000020003840400070800000e10100000004000284040084080d10c1201000142000000000000800800000000100200202000000000000000800000010020a2000000000800000010000a100
  | 6, 6 => 0x210202004204040000001000000000000000000400400008408080000002000000040000000800000000010510100014200000000000084080800000020001c200000000000000000800000020020a2020000000400000000010510100000004000000080082880800000000000000400018404000000100108101
  | 6, 7 => 0xc2020000000800070808000000100004200000000040003080800021010021020200008404008008000000002000000020000000000000008000e1000000420200000008000000080002101002102020000840400030808000000100000004000084000000000d01052000020a20200038400000108000108101
  | 6, 8 => 0x308080100101000982020002840400030800000e10100000000004004040000000001051000000000000048404008008000012101002002000004040000090808000a101000242020000000400000000000000200000004000084040005080800c81010020020200230404000000000002100
  | 6, 9 => 0x8008288080000001000242020001840000000000000000200004200000000000082880801051000000c20200400404000908000100101000000020000000400840808000000200200200000384040084080800000020000c20000018404000108080000001000000020000000800000000000a101
  | 6, 10 => 0xc20200400404000908000000000000142020000000400840808000e1010000000000400404008408080002100000142020004840400608808000a10000000004000000080000001000121010000c20200000004008008080100101000000040001840000000010000a1000000000000000000000000000006100
  | 6, 11 => 0x20a202000000040000000800121000020a2000000000000050800010510100014202000000080001080000021010001420000000004000308000000002000000000000000000000008000a101000000040042040400000000010810100000002004144040000000800021000001c20200000008000000100006101
  | 6, 12 => 0x1420000000004000000000000002000042020000000800030808000e101001882020000000000070808000e10000190202000000080000000800000020000000400130404000000100000002000000020000000000000010000000200000002000284040000001001001000000000400414400002608080000001
  | 6, 13 => 0xc202004004040082880800000010000c2020000000400800808000e100001182020001840000000000000000000024202000000040000000800000020000c2000003840000000010010010000000002004144000000000800000020001c202000000000009080000000000000000400000000000000080000000
  | 6, 14 => 0x41440000030808000a1000001c2020001840000800808000000200000002000284000000001000061010020020200000000000000000108101
  | 7, 0 => 0x2000000080000000800000010000000200000000000000080000000000000020000000800030800001210100000002000000040000000000061010000000200000004008288000000002000242000000000800050800000000100000004000000040003080000000010000000000000004008408080000002
  | 7, 1 => 0x400000008000a100000000020000000800000010000000100014202003044040007080000000010000420000414404000000000000000000000040000000000000008000e1000000000200008400000000000000001000000020000000400000000000e1010020020200008400000000000000002
  | 7, 2 => 0x4000484040000000000000000000000000018404000000000012100000000040000000800000010000000000200200000000000000000000000000000000000000004000000100000001000000000000000000000000000000000200200000000040000000800000000000000200000008008288000108101
  | 7, 3 => 0x200000008000000080000000000000000000000800000008000210100000002000000000000000800000010000000200000008000000000000000000000020000000000840808000e100002102020000000000070808010010100000002000000000000000000000000000000400400404000308000000002
  | 7, 4 => 0x4200000000080000000800000000000000000000004000000000105100000000040000000400000000000000000000002000284000000000800000000000c20200000000000308080000000000042020001840400000008000a10100000002000000080000000000000010000000000414404000000080000000
  | 7, 5 => 0x40000000800000008000000100000000000000000000000800000000002420000038400000000000000001000000020000000400000010000e1010000000200000004000000080100101000142020000000000050808000000200014202000000040009080800000010000000200000004000000100108101
  | 7, 6 => 0x20000000400800808000e1010020020200000000000000000000001000242020004840400030800000210000000000000484040000000000000000000420200000004000000080000002000000000000000000000010000000100000004004004000000000000000010002420000018400008288080000002
  | 7, 7 => 0x2000000000000001000000000020a202000000080062080800000020020a20200028400008288080000001000000020000000400000000000000200000002000000000005080000000020000000200000004000000000000000000000040001840400000008000e1010000000000000008000708080000001
  | 7, 8 => 0x142020000000800010808000000000210202004144000000000000000000000000400000004000000080000000000000000000000800000000000000100000002004144000000000800000010020020000000008000000000000001000000040000000000640808000a1000000000000000000008288000000001
  | 7, 9 => 0x40000000000000000002420000000000000000080000000000000000003840400000010000000000000004000000000000001000000020000000200018404000000080000001000000040000000000070800000000000000000000000040007080000021000000000000000008000000080000001
  | 7, 10 => 0x20000000800000010000000100000002000284040000000000000010020a2020000000000000000000000100000002000000080080080000000010000000000000000000000000000002000000040001840000010808000000000000002000000080001080800000020000000000000004000108080000001
  | 7, 11 => 0x800000010000000000000000000000000000002
  | 8, 0 => 0x8000000000000002000000000000000800000000000000000000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 46 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 46 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 326 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 326 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1094 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1088 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1094 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528)))))) (range_split (range_split (range_split (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656))) (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))))) (range_split (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088)))))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 588 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 17, 81)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (28355565816056389904724954782935496567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96051__k11_aux

theorem PEqualNP.Outside.V_meta_96051__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565816056389904724954782935496567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28355565816056389904724954782935496567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96051__k11_aux.upper, PEqualNP.Outside.V_meta_96051__k11_aux.lower⟩
