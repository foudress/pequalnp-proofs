import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104968__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff0000000000cc00000000000000ffffff0000000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00c0000000cc00000000000000ffffff00c0000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffff00e0a00000cc00000000000000ffffff00e0a00000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 104), (74, 106), (80, 112), (82, 114), (88, 120), (90, 122), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [26, 40, 42, 42, 48, 50, 50, 56, 56, 72, 74, 80, 82, 88, 90, 96, 96, 98, 98]
def r2sG : List Nat := [58, 104, 58, 106, 112, 58, 114, 58, 120, 104, 106, 112, 114, 120, 122, 104, 112, 106, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [107933370839144, 107967596357744]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 58), (30, 62), (30, 94), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (72, 104), (74, 106), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 116), (86, 94), (86, 118), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [26, 30, 30, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 72, 74, 76, 78, 78, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [58, 62, 94, 104, 58, 106, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 104, 106, 108, 94, 110, 112, 114, 116, 94, 118, 120, 94, 122, 94, 124, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [112348664328296, 66101096376378, 112520868030576, 94790437714544, 101284929235038, 59572915038266, 107933438211176, 112382889846896, 112486642511976, 96998050904680, 85892474628190, 59504195561530, 85959984953960, 107950617817192, 99214254030440, 50708102539322, 94688567650398]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 7
  | 5 => 57
  | 6 => 114
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdcec3f98da110aadcf8689d65db4f94340cb6a8832d06e61148d68b9
  | 5, 0 => 0xf3f499ffec6dd608d804597fce31bc4fcd6b05b9aae6d0ada733ac83975dbdc396936fea90c0ac2a8ec78e808940eea8853305c57d7f806d7bbadaf1749a3b6c71bddbdb70b4a5d96d92f88469adc0c3669f3f45617257375d97c89b58910e8256db9ac6561f8072558a18274fb186a14a2dbea84527048f44d93fbb42f730bb42b58786418810ea3eacdbff3c9450323bf458b22dd9ab632b8dc87f2b2aee59298b0cbf2814efa623fbac6823b2b737206d47701d7dbdef1c43673013b4e3901311f5511036c0660f4efa150ef4b3f40ed6db140ed30eff0a5cef3c0816cdb304d8bc20
  | 6, 0 => 0x6de5a7056b08504c69a9113f66e2adcd6554d610641f764d63a15aab60d0e217606222845d9d2bf65ce13a79572f81a655be0dc4556cd20e54a75818545b1f935204903b4c3355634900c2cb45d0e994449e8a5c431dcaf940b4aaa73f58c65f3a9f44d438ed4b97365b98903632302c31349e7b313480692e50f9522dd9ab632cc3c1982c0bc92f29bc494728dd5a3c25e0acf824ddc689233de51b2208855820b6c2f51fd30ae51ef64d291ec0c4fe1e7f40b41c041e2e1756431316bd8a3616aba0df15f839c61361871f11d0d4880ed6db140bd32a630b71c0cb0b71a2b907abe1c70794ed70065f8dad052925b2045555b703b9f89f017a20cc0114de3f
  | 6, 1 => 0xfdfd1678f77c9c79f3f499ffef1d8f74e81100f4e28b4b38e0379701d9fb96b5d9d76163d7dcbb9cd53f521ed3864eabd37497c9d2f2f7e6ca6240cec349234bb61c3ed3af23100bae5a0ed7adb1ba19abe7c392aab263cfa9922db2a5fb77a3a419e321990ca5d29482782b941b813090e8d0e190c14e0790203fbc8c63d7168a55ecd689e759d38870eb7687c660a68130618c8091dd527ebd19ab7cb635c97bebb8af78a8109f77c76deb779e0587753dfea774da41bc72d87951721a0e6b718be26f70b5af5c
  | 7, 0 => 0xef1d8f74d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a6db65159ea5623e989b57019629d1cc91edaff877c76deb6b3ea21163fab46e635d6ed160b05f56606222844900c2cb47cb630845cf79b544996c483b20f4e134e3af23313480692faee1db2ebb9d352cdfff61297cd64f183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888880808080888888880000000155540001414000015554000000000002a802a802a802a802a802a802a802a8055555555000000000000000000000000aaaa0000aaaa0000aaaa0000aaaa000154015400000000015401540000000002222222222222222222222222222222255555555500050000000000000000000
  | 0, 1 => 0xaaaaaa00aaaaaa00000000000000000155555400000000015555540000000002828282828282828282828282828282844000000440000004400000044000000aaaa0000a0000000aaaa0000a000000155555555555555540000000000000002222222200000000222222220000000055555555404040400000000000000000
  | 0, 2 => 0xaaaa0000a0a00000aaaa0000a0a0000001540154015401540154015401540156a802a80280028002a802a802800280044444040404040404444404040404040aaaaaaaaaa00aa00000000000000000000015554000155540001555400015556aaaaaaaa8282828000000000000000055555555000000005555555500000000
  | 0, 3 => 0xaaaaaaaa00000000888888880000000101010101010101010101010101010102a802a80280000002a802a802800000055555555505000005555555550500000aaaa000000000000aaaa00000000000155555555010101015555555501010102a8000002a8000002a8000002a80000055555555505050505555555500000000
  | 0, 4 => 0x8800880088008800880088008800880101010101010101011111111111111112aaaaa802aaaaa802aaaaa802aaaaa804444000040400000444400004040000088880000888800008888000088880001111111110100000111111111010000000000000000000002aaaaaaaaaaaaaaac4444444404040404444444440404040
  | 0, 5 => 0xaaaaaaaa00000000aa00aa00000000015401540154015400000000000000000088888888a8a8a8a888888888a8a8a8a8000000055555555000000005555555500aa00aa0aaa0aaa00aa00aa0aaa0aaa00000000141414155555555555555556aaaaaaaa2222222000000000000000044444444444444444444444400000000
  | 0, 6 => 0xaa00aa00aa00aa00880088008800880155540001555400000000000000000002aaa8000202000002aaa80002020000055005500550000005500550055000000aa00aa0088008800880088008800880111540001115400011154000111540002aaa80002aaa80002a8000002a80000044004400400040004400440040004000
  | 0, 7 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaab41400001414000014140000141400002828282828282828000000000000000000000000050505050000000005050505aaaaaaaaaaaaaaaaaaaaaaaa00000001555400015554000155540000000000008888888888888888888888888888888c4444444444444440000000000000000
  | 0, 8 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0001555555554141414155555555414141422222aaaa2222aaaa2222aaaa2222aaac4444444444444444444000044440000aaaaaaaaa000a000aaaaaaaaa000a00141414141414141415555555555555556aaaa828282828282aaaa8282828282811551155115511551155115511551155
  | 0, 9 => 0xa0a0a0a0a0a0a0a0000000000000000000000014141414000000001414141428a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8850505050505050505050505050505058880888088808880888088808880888111111111111000011111111111100002800280028002800280028002800280055555555000000005555000000000000
  | 0, 10 => 0x8000800080008000800080008000800155555555555400000000000000000002aaaaaaaa22222222aaaaaaaa2222222555500004444000055550000444400000808080808080808080808080808080951515151414141415151515141414142aaaaaaaaaaaaaaaa22222222222222255445544554455445544554455445544
  | 0, 11 => 0xaaaaaaaa88888888888888888888888911551155115511551155115511551156222220022222200222222002222220055555555550055005555555555005500aaaa0000aa000000aaaa0000aa00000044440000444400004444000044440002aaaaaaaa8282828282828282828282805000500050005000500050005000500
  | 0, 12 => 0x155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x203460f41c3460a4160808a406144884061438440c14084406080804
  | 5, 0, 0 => 0x848030a814010061408850040195402940030a7cf0a5004019d0229401c361408a5006818512294010323408f50038c8d02294018061408450040b812c294010065408a50040185282940030434093500402812445401006140805
  | 5, 0, 1 => 0x401815629402a200c2815000c28d12a54010061519150040b85462940030a35404500848032a05401006150115004018d4e3d400e063538a500401854c2940104a3460a50040185024540102e1520a5004019546294010061510a5
  | 5, 0, 2 => 0xc281584540106a1408a5006da0d02294010063598a500406b22c29401062340ae500401850e2940032a0560a500848030a994010061580a5000d78d02b940100c1408a500401855a294010065409150040b95022940030a8160a5
  | 5, 0, 3 => 0x10061500a500401857245403a0a34084500402a0242940100655c8a5000c28d3ee1401006dcf0a5004028d64294d851a042366
  | 6, 0, 0 => 0x10909006140b00200c28d02a58010820c28114c008030a3600a600008032a04528020e828d022980100afc09214c008051a8c90a600401857c9c530042401851ae580100615c8a7ac008030a05e0a600401851a047b00201409e2429800e061468114c01d830a340846
  | 6, 0, 1 => 0xc28198b05300200c28d9629801006146a014c008030a3650a600848030b240b00072028d02298021201468124c00805024853d600423851a05b300200c6816e298046200c2b914c401851a9c504700401851b145300200c28d88298010063519614c02190061408a6
  | 6, 0, 2 => 0x1468124b05300200c281153d8021200c28d02c008030a8cf0a600401951a0453003040185022980100614a8114c0018502b270a6011880502485300200c2a7982980030a35cac14c008030b35c8a600401857e045300200c28d462980104a146a314c0001006140915
  | 6, 0, 3 => 0x40185034c5300200c2d2022980100a3518a6cc008030a0423d600848030a351b00200c2a314f58010061468122c008030b2538a601188030a04530042401850279801036146a314c008030af9c8a60040185a2785300200e80d4e2980030b240ac14c00803052408a6
  | 6, 0, 4 => 0x4018573305300200c2a7ae29801006140a014c008030a340d6600401be025853008c4018546298021200c2817ac008030a3540a6000c28d02b05300200c2cd02298046200c2a014c02a830a3448a600402be024853002094c8d02298010a81468114c008030a3460a6
  | 6, 0, 5 => 0x1701821a04530020146b924298021061468158c0018502b053d6004018502288b00216c28d022980100a0661214c001851a04f8a6008631006140b0006146a35829801006146da14c008030b6408a601188032a045300061409e582988030a340845ce008030a06c0a6
  | 6, 0, 6 => 0x8030a8052802014681242980100614f3914c02110061408a600401851b45c30034401850229819b0a3408a08e008031b78b0a600406812c485300200c28dba29801006146b914c00805623408a6206c28d0229b3808c0c28158298010061449e14c0231006140916
  | 6, 0, 7 => 0x21200c28198c008030a36f8a6
  | 7, 0, 0 => 0x1188030a04530042401851a058010061408a7ac431030a3408a7200c2e11a0453d5200c28d0229dd90061468114e008030a3518a6200c28d0229c39006146811229c8030a3409614e008030a04f0a6200e8051a045390061700d0229c010061468114c401851a0538a7
  | 7, 0, 1 => 0x401851ae4531006146d10229c8030a340ac14e008030a0660a642401851a04539006146811411c8030a6468114f708030a3408a700401857c045346200c28d0229c803361468114e001851a0560a6200c28d022973908e0c28d0229c825061468114e401851a05c8a7
  | 7, 0, 2 => 0x8051a0490a6
  | 8, 0, 0 => 0x8030a3408a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
  | 6 => 53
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
  | 0, 0 => 0xcc06301b6c0031c07fe0000f83fe07fffc0000000000ffc1ff81c00000781f8cc36b41b6dfff00e00000
  | 0, 1 => 0xfffe00000000007fff8f0c7399c71800c000000700c001ff81bfffff80000cc00001b6c3fc18c00000
  | 0, 2 => 0xc701ff81bfc1f007e0000c039e07fb0018c06d86fff83e00003fc00f801f8ffc73800003fc0007fff8
  | 0, 3 => 0xff00001b6c30018c0618600c001e07fbff1c07fffe000001ff803fc18c7fffe00f801e001fff1ce7fff8
  | 0, 4 => 0x3034006df0018c06db700ffffffffc0018006c060036801b01f3018006db6000001fffff3018c06db6
  | 0, 5 => 0xff0001e07e003e0f8000033f9cfe492403fff80007ff3fc61f80400e31fffffff36b40000330dad06db0
  | 0, 6 => 0xf83e006dc03ff000000000601ff81803e00781ff003034006dc00df007e0700ffc1e001c0000c001b6
  | 0, 7 => 0xffc73f9c7f8031c067006f0c7380000000e3180001fffffffffe003ff07fe0033c94be492330dad00000
  | 0, 8 => 0xffffffff81fff1ce7fffeff36be1b7ff30dad06c07ffc039ffffbc31ce7fffff0c739fff1bff3f2ffe48
  | 0, 9 => 0xf38c600000031ce00006f3cf7bfcf383ce3198e39c03634186df30da006db700c0398071bfc0007fe00
  | 0, 10 => 0x300061bffff000000ff36b5ffffc00da07fe070c3084030c7f31ce67df6fffffe1b6df33faffedff
  | 0, 11 => 0xff36b41b6dffcdfd07fb70036b41b6dfffe0ffffff00f801ff81c0325079200ffc7399c71800e0198039
  | 0, 12 => 0x3c3ffe7ffc7fcf7bd9f7dffffffe71c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc76b4bb6deabff47fe9755fa3fe97fffeb7bd5b68aaffd1ffa5d56a0bfa5fbcc76b4bb6dffffffd5b6c
  | 0, 1 => 0xffffff56db3feb7bffffbf0d7399c71801c842a497aaffd1ffa5ffffffd5b6ccc24a4bb6cffffffd5b6c
  | 0, 2 => 0xaaffd1ffa5ea817005a0055fa3fe97ff21dac2ed97ffffff56db15400b80168ffffff56db3feb7bffffb
  | 0, 3 => 0xffadeffffef0158c2618655fa3fe97ffffffffffffaaadc1ffa4fffffffffff00fa11e925fffffffffff
  | 0, 4 => 0x447234a96df0158c2e597ffffffffffe21da42ec97887690bb25f31dad2edb7000000a924f31dad2edb7
  | 0, 5 => 0xffadeffffed57e8fd016c33894b449200148400004aa05c016800000002a493ffffff56db331dad2edb7
  | 0, 6 => 0x55fa3fe97feabff455a04aaffd1ffa5d57e8ffa5ff55fa3fe97fea9df42fe97aaffd1ffa5d11c8d2a5b7
  | 0, 7 => 0xf5d73f9c7ba835c467086f0d739145100000000000ffffffffffeabff47fe9733894b4492331dad04924
  | 0, 8 => 0xfffffffffffffffffffffdd76bebb7ff31dad2edb7fffffffffffc35ce6f5d7fafff9fff5eee372d5a48
  | 0, 9 => 0xf28c6428a00148400004f3df7bdcf383ca3198e39c47634b96df31dad2edb750d2398871bfeb7bffffb
  | 0, 10 => 0x4052308861bfffffd5b6cffffffffffeabff47fe970c2084230c7f3def6fdf7fffffffffff77faffedff
  | 0, 11 => 0xfffffffffffb9dfd2ffb7cc76b4bb6dfffffffffffaaffd1ffa5c8a25051200ffffffdefb814a0198439
  | 0, 12 => 0x3ebffe7ffd7fcf7bdbf7dfffffff7bee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 99 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 99 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 99 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 99 then wireAt i else 0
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
  | 6 => 25
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xffb1a091f696dadadc71c598cf097fc5cbfa0de6c9dcc0d1c44f0aa1a44baa91989b57018d5c9d228bcd310f8329b9df726941796806fd8b66e4770a609abe9251a432014d2160bd4bbecf3c47cb63083238b51c297cd64f1f376cbd18b5d5e014e06d24
  | 7, 0 => 0xffa470198a8e20287d9312505f44859727880699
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
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(21, 85), (23, 87), (26, 58), (27, 59), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (69, 85), (71, 87), (72, 104), (73, 105), (74, 106), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (84, 116), (86, 87), (86, 94), (86, 118), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119)]
def r1sG : List Nat := [21, 23, 26, 27, 29, 30, 30, 31, 31, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 69, 71, 72, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 83, 83, 84, 84, 86, 86, 86, 88, 89, 89, 90, 90, 91, 91, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103]
def r2sG : List Nat := [85, 87, 58, 59, 93, 62, 94, 63, 95, 104, 105, 58, 106, 59, 107, 108, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 85, 87, 104, 105, 106, 107, 108, 93, 109, 94, 110, 95, 111, 112, 85, 113, 114, 87, 115, 85, 116, 87, 94, 118, 120, 93, 121, 94, 122, 95, 123, 93, 94, 124, 104, 112, 105, 113, 106, 114, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [113486713219184, 67204902971450, 109243825673584, 101289242737246, 94790452204912, 111313597643368, 56261511763258, 51811522078778, 109243942204520, 94899036055646, 87098434152533, 46566559667560, 95001712617584, 113453010146664, 112486642511976, 60676738410554, 109071487102064, 111434257623664, 56466459219312, 109037261575528, 101546940775006, 51811925911610, 84924914612840, 101289240981598, 86995354937429, 100319100823610, 67273622450234, 60607732543546, 94692072307294, 101525464180830, 101495399411806, 101598900416616, 87064814369384, 94950577432670, 112382906689904, 51811638931514, 98101873819240, 67307982186554, 51811722815546, 113512483022960, 94692879394910, 112348681164136, 111382835917416, 59572931351866, 101413293603688, 86996298000478, 113693007631720]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 7
  | 5 => 97
  | 6 => 844
  | 7 => 2316
  | 8 => 985
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf3488ea0f0c10aeba7ada925a5b97f829660c9e277fd72c65ca61dbc
  | 5, 0 => 0x9da76bae9cc213379c51e9d79b68845e940e401593e7f4a58cfda132865393cf7de6f93c7c4a66cd7be06dd07ab31aac774547a7750a62be70c223607017440665fa4573658459cc6573088d62db161f62cdc73c621b161261e7deb15ddd804c5acc90d25a05598357d7fa595536e74c53c0ddeb533e881152b7543a514a5e6e50a962c24c7fcb584b3d88474ab1d67248fd48c5403fd8a53f2a304035cf915634fd07fc347385d5335b279132cd0c0a318276e9313f8617310f5cd62bb03d9628b0af162841b8ef2788b401233fa7a0209e289b1f0386fc1c37567b1bbd99b91af16e8d130d23ac12635b471202088911487b8311074aba105e6d3d0836fca8
  | 5, 1 => 0xffe135f1fee957b3fdda3a0cfc80d8caf9966167f72d10eff2e52467eb36951dea373defe7bc4bc3e6e84e55e4c0f4ede27f41e8df8d2d93ded2ac0fddbdb170dd5aa972d24c05adcf7757fccee5fd53cb98289bc94ff981c7d37700c5bd1b9ac205f40fc01b3f5cb7e1f09ab7634a32aceef3e9a8a742c9a48b1f9fa318bb499e7a1a85
  | 6, 0 => 0x11ecef2f11cc76e710edf1c610919fd5105993cc0fc615a70f16fb550ef59cbb0e4a8c280e280cb80df0ff9c0db140450cf95e9b0c3a46490c20ffdc0bc3fe380b7dfeb80b486a3c0b33cd960aac3ef00a9d15310a2f024c0a1ac72509d210e409d0d3e209ce30d909a901a909412d99093a7e660915a1ce08927e790863b3ff0850850f0830fee3082c068507b04d350795294907693adb070b89e1070465bb062c6b880596386f0541990404ff16db047c4d100453b61d0415447903eb20ac032fb6a502cdda0202cbf13402941f4d0238e2cc01ecd2db01c6b55201b1e65201219ede00f95d6400f3a93900d88c97003fdc5800361518001d41520003386e
  | 6, 1 => 0x212149f620ee335520d94ed7206e010520300c511f8dc9211f871dfd1f60b5491eddfed21ec117201e5eebc11deb2bdb1da62bf01d8613a11d6be70e1d6355691d34a2761cf550131cdf26dc1cd49ec31cce9f001ca7590f1c8bfb3f1c46009f1c3e38eb1c1ed71c1c0d1ed41be680eb1b93525f1b5d86931b32835c1b0dbde119e6ffca19dadf931947bf59192be6e418f551bf188f1d4f1836ffeb1803c43e17f6bf5a17a6e83e177d525a1779f82c16c976ef16b705df165035ff15d4546e15cf6dc515c2586815972d2215640c1314e278c014820ea51470597014623305145438a3143e6857141ebd3d1392437d133ebeca12f62ab612809aea12635b47
  | 6, 2 => 0x364eb7db349a5f0734722c9b34532c2a3448811934456ae33419307833c761eb33ada989334a799e330f6397330a556732d0113432c6b75a32aaba9932211234318f4970314979923143b1473059e41f2fea1fbd2fa152162f94bfe52f5af4462f55647e2f1d73d62ed93d622e344c082df124ba2db2f07e2da6f0b22d4fb0c32d2f32f02cf8c7332cb5baab2c81572b2c6866752c50c5352c42ae5e2b6726602af0a8482ac4faa52a2f52af29c8cb7329b0a70429209a8728fb7df0280315b127db45b927d6a58a2613a92f25e81a0025a41ff8258e8d7425313fa2252dcc02250b311724d2b392244e43c523de13fd22e8094b22d15b6e21fe232b2197dfc2
  | 6, 3 => 0x47f95855479672224769121c46e17d2746cbaa32466328b5465ddf73462930d0462302e245ef533845d1d9e044f97d1144d9bf7844cfdaf944a580b94461082e445ecc50443bfc41441ee50343ee530d4309028f428e362041ddd3144172b99441497c3a40e5923640c6a77140bc6e7b409b92a2405ccce0403360e13fdc1ef93fcad2303f7eeaf13f78d3913f45da073f0b90a63ee78fa43e5c80253e56e5503dfea3b33dcc30113d4c050f3cf3df9e3ce68ea43cc953333c310b0d3bc6317b3b7ba1d53b6307fc3b4249bb3a8a906a3a7f170238e17e9b3876dcaf385faf2937f8f6b637d67a453701c37136d08c1136b869f236b18e5936783544366fd6a2
  | 6, 4 => 0x5c6c0c195bba091b5b75dbc85a7f16b6597edc385960bc74595609c8594311d459258995591270ca58d883305839207a57de976d55f473285569bde9553d3d9a54e992e754916d76547a6e6e5467e53654061b6a53e3264753ce98e553c86376525e19b4524bda18522f309251f6a62750a88b0f5017c7815016a4144ffd3d014fa38d9a4ea99a354e6e19e94e5ded604e2f83964dec45b34db47f194da5e7e34d9787324d8782494d6109374ce1cb144cc6ccd14c92329e4be2f8bb4b3effd14b2822084b06844d4a8557254a722e714a6445324a5047894a219f0049ebee5d49e550344948253f4908bf25490631db49048f0148fc575c48e7f280483f3084
  | 6, 5 => 0x7009635a6f8626ba6f1c74b16ec96d886e9e1e4a6df612796d4d492d6c859b126aea3e276abbddfc69ea25df69d8401969a70d63697f45a76895befe686aeec56807925567eb9d2967d056d067c7125a67bd7f8a67b5a769675008b46725c5516723038166f8971d66aa1c4c66856ab36635f1ed65f288a26508e83264fe970f64f1717864a1afd3647e84a464645aa963d6780863b6a3d762fde2db62c5afe0628b6c5f6227d9f460cce5f660c96820608c1e735fe4c5705fd774765f96e62d5f33fffa5ed28d295ec0473e5ebf4fed5ebd9cd95eaa8ee85dfb6d4b5de581595ddcfa6a5dc6bea85db23a3f5d89965d5d7594cb5d51ca1d5d3febd55d3d6f45
  | 6, 6 => 0x7feb76d27fc4f01f7f7170d37f6acbe67f54d1e87f237c287f1095c87e47aa247e395f3a7e37a26a7d70b6087d6f60087d5be2df7cde9c7a7cbf41307c8eff507c8677ce7c2df4ed7be06dd07b5614a57b1bcfc37b1997157a4a770c7a28668279ee21a079b7faf279898feb797c3ef178eee50d789afcba789ab80a785a2c24785222017825dddd7782534876defc7c76b2c35676a51748769db1c57678e652765cddc5764cd022764bdec475a55f5e75851533757f733b756cf263754a2a46751d6d8974c0cdf774690fc3741a191f7416b20b73787049734237c472b1743672a1b5b2728d3149727bbc5e7254f55b722364c87106f45370eea77f70761108
  | 6, 7 => 0x94f379a49452990d934d2aaf9346d33e934684f9934510cc92c0967e92b95d9b929e11c791cdb4fc918baf78915588ca91351b589119a56c90c23d7690635dc99060f2d88fb27d6e8dea5dfa8d42ed368cfa05048cf978fa8ce7b81e8ce2f3728cdb9e198ccc6c3b8c5e5bcf8c03d5198b588d408b3a1f988b18cb398af432508aea382c8a5195068a189f168975300e890e09fe888c3557886c064f87e8ffe287e3e4d687df844d878170d58756b36886c8702b8666fb608646a94285491ce1853bfdba84f2667084e8e3e6848f08a2841d8f1d83ffeda483ba11b9836314d583314b1e8302ae5a8287cbff81924a24814891e48117fabc80b83756805a8623
  | 6, 8 => 0xacf3c5caac9b6cabac8bc518ac493138ac0b3de5ac032952ab7ed8a2ab053593aae46116aa7230bcaa5e2456a9bea567a8529053a8268405a7fe80b0a7aedb59a791b04fa7500b46a5338722a48381f9a43f753ba3aeb1ada36f7707a2b3650ba291c028a26647dea25e9cd4a240cc71a1ebe4f6a1bdea7ca1b92b69a1520ad4a06045daa03c5d079fcf824c9f3a991a9f29872d9ebf66bf9e65fe039e0cb5959dc3b88e9db57c789d82d8899d588c439c87ce559c731d839c077d479bc7fbc59aa5fed89a82db1d9a7f5d0d99cd5d7a99a3a928993cdd8198b6f1c19848d82e976e3a2e976360a397387d579729eb0396fb80b596bcec9a96015a0395932e60
  | 6, 9 => 0xc0c07e70c0a6624ac0959fe3c0758a3bc067cfb8bf5f408abf446e33bf191d62bf16f4d3bef38e65be5d8c0cbd829aa7bc97b79dbbdce0babba435b4bb431585bb24717abb01e2b3baa8e02dba1a5619b98972ceb980bd87b9744cc7b96108cfb914f92ab8f764a3b82a0bb1b7e04773b7dfeb17b7b18010b78b7677b766b301b6d826f2b6221e0ab5aa436db577a973b56ba925b5530a50b5256d65b3a50b1fb38a57e5b37d4853b34873a3b3444b07b2a1c493b27d21f0b21a17efb20ff1dab1c02771b14f65beb0e8b449b0927f6bb0704765b0547f99b0397270b0359b59af98cc79af8a68baaf41d720ae63e354adf4fb33adbc3612ad9ee7dbad0984e8
  | 6, 10 => 0xd3356cd7d320b164d232792ed21f2196d206626cd1c1b12fd12d4ba0d1274413d0fbd89bd0c77dcdd07fd519d04729d1cfffdf98cfc79989cf7d78efcf7caaeacf71a7dfcf286e4bceb2b9efcd850bcccd67ac9fcd15374bcc7b0e6acc161020cbdd043fcbdd01decbb9cd70cb8f21edcb36d258cb2effdacb0b5b77cab14746ca7f789bca53ac06ca25ed66c9439cb4c8dd80b3c8596960c84cb1b7c7a14807c789a822c773f571c719a8dfc70c57e5c6fd90e2c6824d79c63cdb28c62a5cc8c5ea765ec5cf0c20c48591abc450f772c405e489c34a0c9cc289b0abc239ceefc22ba649c20fbe94c1986f18c18e893ec189b36bc11ed75ac0e8af70c0c0d278
  | 6, 11 => 0xe74f12ace704dad0e6e15976e6e12b12e6cf7983e69a245be65047c7e5723185e4785509e471dd2ce4311474e392bed3e34aa6e6e32cafc5e32aafe8e27c3b7fe253c49ae1f8ed3fe1f139dee16045b8e131d703e0fc45cfe084ab19dfc0a045df75ae2ddf50a2c7df4548b4defcaeebdeb8a4dddeb736b7de71a2feddb95492dd452f46dd116912dd0a9337dcfd423ddcb402cedc5fa172dc231f83dbd3254ddb5b1482db48fb73db3f6172db24fbcedaeef144da4b2cc5d9ba8fd8d98bf006d935fcf0d9136872d8c531edd8746a21d843f022d81a74a7d6b482abd5fb19e4d5f6cd18d5dd5e82d56a7d1bd4ec7c64d4cee57bd435e80dd4354575d35bda4b
  | 6, 12 => 0xfbbc7933fb9606b0fb7dfe83fb7ae3f6fb175b45fac83dc0fa27ea42f9a30f7bf94cd436f89c6e48f88fa436f880a269f78e6a51f75e2e1df73d86e9f6ee309ff6b22716f65632b5f644eba6f62b73d5f5d78a13f5408a50f4c6b76af4aef6eaf4a8210ff490ecd5f47430eef43e5c13f409146df30eb118f28e4b8ef267deccf24c1d8df1a39fc1f17813f6f175d1f5f0f64f1df0b0f64af028a48df00b98c9ef401ca8ed9dd6f6ed7aec5aed2fbd45ec6c7353ec3c05a8ec261583eb90175ceb6a032eeaedb126eaec39f0ea9b54f4ea914ffee9e194c4e9ce8a4ce9bcaf6ee8fb7285e89f982be8045390e7e4b7a9e7c2e805e7c2c2a1e7c226b0e7ac0757
  | 6, 13 => 0xff987b2dff508744ff197807fed4bfaafe24ca90fde2a828fddbca6cfdc67e3bfdb72b8dfd812301fc8a21fbfc607739
  | 7, 0 => 0x549c2720541990405356f3f052a474c0508f76c04c8ed3704c274a2049854cd047e33be0478f226045ad5920453a716044ef858044d57ac042d1db2042626ef0409a9b203e5d37903d8d98203d7999b03bc41f303b4ae7b039d8bc8037b898703747a5c03490a240342b742031333420307533202d6b59702c735ee02c3a51a02a51d260298add002941f4d0285c8da02793894026b0ef8024a68570239dd2002287e6b02225ac90217f6ea020a08be0205049601d9bbc601c7c30c01c0a2e701844485016d22d90169a9a5014b17eb0145ee0801452fa9010c7b6f0104198300e6e35400e3454100bde8f600bd337000b040de0037aeb9002734cd0026efe0
  | 7, 1 => 0xc451f2e0bfd43840beef12f0bb2e3920bb16cc90b840eb90b802fe30b5dff560b4e86960b37ca880ae8e80a0ad0b24e0ac65b250ac3c2f00ab1d04f0a91929f0a899ff40a44ae240a35e04f0a15f3e70a129a3c09e1454409cbe13e09c4832209c3526309a901a9098f4acd0935c21c08eebe4f08b4d95c089a90f10891d3ec086cb65f085d631f081f7bf4080ed28007f0224907dca6b807c1102c07b3f6a507a961d307986884079798d6077976380758499e075497ea0703f3cf06eb86ba06ea8bbd06e6a5af06e6829306d8467d06cb4f9006702c4b06477c680630f1ee0605157705f64e7405ea760e05bed63205b0d54a05a204e90593684105566afd
  | 7, 2 => 0x146ac20b141ebd3d1404aaa313f7d32513f3707213cca60e13b644a213aface313a69426131e5e41130b2f4212dfbd1b12d65d8612a578e812373fbc11f06ad911ed677b116af141115dfbf911523d8b113ef713112d10cb1129b4bb112796b711191dab111164b51100ace410feabb910fa400110f75cf310d0e74110c2f505109402711090d493107ee145105286ac102d0aa5101fb9ab1019c3b40fdc72e50fc21ad20f1eed950ef59cbb0eeb83030e9ae28d0e977a600e6fa2b50e68cf550e5432af0e3a65150e34febe0e3120a60e262e370e150fb00e05841f0e02eb100d1410b50cf472090ced781e0cd661dd0ca660d80c8d03de0c8b7cfe0c7697f7
  | 7, 3 => 0x1b5765041b32835c1b2429571b1bdf051aefe2661ace934f1a9dcbab1a8af6b41a82b8fc1a4307a91a3cd7d11a39ebfb1a2c8aec19f6988819edad7f19a79696196e624e1960133a193f4ae41939f47c1923326719011df918e545f218c30b6f18b8204618b4cf591883f6f6185e48ea1815c0da17e67a6017e62cd317c643f8179f56e0178610e31775f570175e0d3117498e5f1749637517219a4d171304c61706d02816f6743716d5794f16ba2c2216aed34e16a045db165f23e3165ad6cc1647d1e6161db57d15e7beba15e1007b15c96317158ea45c15670eae155f4a01154ba2b41536f5a015337e451506ec0b14e9bf2214cf928c14a557e014974cef
  | 7, 4 => 0x22cbbd5722c0e18222776461224692d0223b413321d7fe3c21af3d4421833ea12174f91121363e4a211924c5210ec14920d9d26220d7c66920bfad6f20ae5540209fd9b1208c4c272086e9f0207ba2a32058ebf12014f6c6200418632003596b1ff503dc1fd917271fc13bd91fbd67731fb56d7a1fa8382e1f5c86281efb0e661eb180e11e8d2ca81e8c7a9c1e89ccb61e8148d51e52e8751e22fe391e1e5e521e15127d1e01f7391df8bd821d74b63d1d6a60901d5f1f341d3c2d0e1d20e8041cdf26dc1cd1546f1cbc460c1c9de1971c9b82401c98c68b1c9097a41c8d0fad1c8014c21c71e4881c3ec4721bf5e1041beae5841bea47711ba487b41b5a390f
  | 7, 5 => 0x2994a218296c0c4f293a71f929019fa529018c1128f9aa7628f4c9af28e7344628d519c928ca9ea328c747de28a985ec2892993b286584982839bed82831dca627fd4f1127ca987d27b63e6b279ef90527805611277ca5ed275bfc03274e1048274327e326fe791626d21f0126668a43265d76572616ccf4260d67ab2604191425ec2acf25ba81a225b8ea7e259602d1258993a225771f2b255e07d72534f6d3251ff9a024f5ea6824d2d63e24b64aa324a7126b248b05f6246cacb8245a8f772457c97324115f1d23f9b3f023daaaca23d66c0123a126b0237cdf75237c27332378220f2356d75e233bb5892325fd22231151c22304fb0d22ee679722d29187
  | 7, 6 => 0x3096061d307cf70f306723463065364c30166e86300855542ff316df2fe1a3912fca71a22fbed3822fa98a592fa1bc442f9746aa2f8046622f712a4e2f4f3ae72f3605002ec3067e2ea2529b2e6d20802e5b0b2a2e2a28642e110d612d9d0b282d920e5c2d8fa4172d3c4e342cee09c62cd3970b2cc91d662cc663a72cc33c942ca479e32c9b14692c8ff57a2c6869772bdfa4212ba14e5f2b92fb262b895bc02b5f5dba2b57f9062b49c7542b41ce8e2b3be98d2b2f939b2b18875c2afbaad22ae907422adb17f52acd8b622abb391d2aafe87f2a71b0ff2a6230c02a5c92ff2a5397032a23f4e02a063f6b29ffda8d29e3487529d8b8d129c92c4f299da084
  | 7, 7 => 0x381509df37ffac0337fc627937970a7e3783701d37737a393765cffc373f0495372e54cc36c2c61036b1bf2b369d1aea367e6cc7365c1b03364f0eb9363948c73620580035e71c7335d31eca35d2f73e352a871634fe19b334c0a98034b1ebf23489fd6b347ab70e3449c641342ef2dd341521d833dc524a33a2557d339b81943395f47a338ca333337f6b0e334720653315346132ff6be832f7c6e732f4f68a32d0113432bdc41632b0d2f1328181fc327dfa0532607e9c32593d73325632be32226dfb320abe7131e7888831db9e1631d1dc0f31ac721c316c6eb53154b12131497992313229d3310bf02630fdb59830e893b330cc821c30c1874830c0c03f
  | 7, 8 => 0x402e194f4019330d401444b73ff50f153fd297383fa462ac3f8ec7693f84e48c3f66c3a93f53cc433f5170263f2e5e1d3f0028873ed3e4373ec585cf3e9ab4e33e4b1ee13e1b4fe13dff59f23df1af803dc114fa3dbcd7213db7b0323d8a41553d6d90453d45f12b3d459d153d2edc593c97c1f93c78725a3c763adf3c3222413c1464d73bbfd1513ba5b52b3b997b553b801cbc3b8014423b4f2ebc3b41eb9b3af7f12a3af6df5e3ac8ab9f3a7ddcbe3a5873ea3a4c804a3a1647b43a12801f3a04e49639f0f12a39b6142539ab11f43976a0a9396f1cf43969f3d6395d73d2395cdeed39566fbc39023eba390150a338d3cc223878e26b386169bc382d9bbf
  | 7, 9 => 0x46eb99b446a368d4468e74ce467018b6466de167464014534634331746168c2a4611317c45f90d0d45eb763a45c7f0564598f8e745846e9c45553f884552fee7453e4e04453a990044f1bd3d44e90a1544c5664a44c3d0ab445e0ad84412fe8643c02be143bbf7bb437e130c437d31f94371731e436df6ca434e2aa4432590b9431e5fe642cd217342cc11f3428bfec1427afdc5424d1e514234e40242308009422c28b8422bf5bf422a4e42421ddd7141dca50e41d6f37d4183e57e41774a69416c2cd94159779941551bd741322ff04128b8584119e2ab41108cbc40ec952a40d2088b40ce670140b80b074080d437407c882140777f62406c6a28406732c9
  | 7, 10 => 0x4d4045134d1e74774cf7253d4cafc42b4ca055284c83a5fa4c5d378e4c37c6724c30b8a94c1cf3cc4c0ef5b44c0247bc4be9b81f4be803844be2eb4c4bdef1464bd606374b93572b4b526d134b4d97c54b4cf95b4b467cb24b19bd6e4b0bb0284af1a7444acb698b4ab9616f4ab6d73b4a8b9c8d4a77870c4a50ca294a3ef61a4a38a5ba4a01d85b49ebee5d49dd75b749b20cd0498c6bec497e448c496f69e749680422496638ed494dc8ea494995e9493c1125491384b748e36a4a48529733484b38dc48471d16483e998a482c689d4800f8fb47fa249147f4ffc147afc9fa475c615a472df71a472c79c2471f10cd471a17ac470d60ae46ed84de46ec3db9
  | 7, 11 => 0x53877f18536a91e25340ee3e533f520a53387eaa5325fc025312a09a530a146a5300cffb52fb8e9552f73cc452ab4345529265b7527fbf77525990e1522f72ed52286dc1520bfec051ea0e2251bceae651a1b0b451755fe3510e3f3a510ba27b510786b550dcb16350d6549e50a88b0f508cb81250816e50505c8c795033f451502950cc5020cc435017c7814fe731ea4fdeef984fda814b4fd735c54fce385c4f9d39db4f95f2914f594f494f52bb704f475a144f2f8ef04ed237f84ed157c54e54faca4e50438c4e4887214e2ccf5f4e1e257b4e04f6154deb8f024deb255e4db234114daf738d4d9e9b624d9b1f0e4d7ce0cc4d745a754d6c88044d4ed767
  | 7, 12 => 0x5abff3265aa9b1995a9addfb5a5679105a18f8a05a04736659c7dc1a59b96e7759b0721d5986251659775ad45973576b595eb0c1593190ac58fedb6558b6388d5810bbf357efe95c57df5c5557c407de57b392b15756bf36572a366256d2f67356c89f9256bd3f8856b5173b56b3e7e056a325ad56522feb563011c755eca32755e8acb955e5f96d55c9a3d555c07f6f5596417f556ef3b3554a7fa655440f9955170b4054ff352254f0ea9854c5c3a154bf42b854b6764c54adaf9554984cb35497707f5476faa35465cdfe5462dc16543448ec5410e65d5406d71e53fe502253fc49d053e2c52953d021ab53cbd68853be1ef953b74a9a53a4f4655392541d
  | 7, 13 => 0x630a18df6309a56b63052a8962fb621c62f2ad8e6279d81662551a036236c44d62270064620cfb8261dfb506617bcd02616d90ec611354e860f9d6d760f5c7d660c96820606b45c56036b9166026668c5fbf91bb5fa1511e5f8fe6f15f77a7ea5f68a1e55f57bf115f13bdfb5f05f61e5eab79985ea905645e7a70745e3f459e5e248cf35e21f32a5df8fecc5ddd22a35dbf7c615d8b50955d51ca1d5d378f395d2df83f5d28b6d95d2251fb5d04cb7e5ccb50a95c6f06355c2afb815c03a08b5bffbba95bf9ce315bf8e8495be9bf4c5bca7e095bc1c96e5bc1399a5bc0aead5bb8ca865bb510a95bb272975b2f385c5b128f205b0364165ad2b60c5ac5f2ec
  | 7, 14 => 0x6b12ba756af45aa56ab5e7476a924c7e6a71bd546a5d6d8d6a43689a6a3c36a16a34abbc6a09992e69d17f0b69ca816569944ca76983ba136983752669745b96695d18486931d896692ad35568fe19c468da98a768d99ab1687ffb5a68619d0b68195819681828b06811d69167f50e0767dfa94067d199da67cc19c667b495fe678286006770f194676af88767626fc167479495671245e866fc8cd366e9484066d6c673669c6e56669befb8665b3665664bf56966411bde663dce8565f834e665f288a265cb6ba3659aa7d56566451d64e4a61b647651c3645d12ab64131d2e6401096263e67dd563e3c09563d7187c639973c2637cb390637b8abd63686534
  | 7, 15 => 0x73631c91733226f3732684b37321822a7318b35072f1848772bce2ca728ec54f72562a0c721be5d971f0a60171e9d2a171be836371bb686171b9222871b5487e71b223f271afdf0e718fe5f4716ac3be713c407e7131f8f0711e87ac70eea77f70ec57cc708f8134708c04e0706a167b70607915705ddad5705a60a2703d20ac6ffc06d36fbcbc376fb0790f6f0d31046ed9ebf36ea37a076e93a4626e6c0d696e6463096e3149cd6e0aa3406dd475796da50fba6da1d0876d25bd346cf2899a6cec92016cae71b66ca2f2a26c864e986c7766d76c30ddd46c15587f6bfb4b7e6bbc6e266bb3172d6ba464f66b7f01cc6b72a6146b72371e6b40a50a6b34f9f1
  | 7, 16 => 0x7b205a2c7b1bcfc37ad042277ab94d377ab8a1e47a94adbc7a43d3547a394ffd7a33cbf27a292f177a18cae87a0f24b179f6d08479f31e1879ee21a079a807f8797f781b796f7775796d353b795de0a77929a61479241d71792340e37907e91678c5d11c78c5c47778bfb35978b1654178a679a978a16cad78756459786ac26e786a8f5f783dceec77e133107791050e776d562d7756b3d07747599877311d34771e8ecc7713c9a176f2570576c1613876a42ad476981fb57695f685766d0f6d76547652758df98c7570a549756ed0747566af2775517b82754e146e754b7675754a76b374bbd4ba74a65cec746f70fc746eb095744c28c0743ee0ce73f7dc26
  | 7, 17 => 0x80b0623380acc0b28096d1e3804fcc118031dae5802d20f9801ee4e3801ede1180199cab7ff077797fecd0fb7fc4f01f7fbbfeb07f9eb9e17f9565377f708b5d7f480f877f34ac6f7f172dab7f16c98d7f0181c57ee2ae6c7ec7e80d7ebd748f7eaf71887ea358697e836c017e7800a17e738c597e4ebd5e7e2c17d27e1cc0b37e0913087e01dd267df8c43d7dd0fff87dadb6747d7f39fa7d53acf77d475ee27d2177ed7d13eaf27d0e86b97d0d2faf7cff4c067cfac94a7cd8600b7cd4847c7ca9f5047c9beb867c9094a27c5a822b7c4a36d27c35fc257c32201d7c09507f7be6b32d7be6350a7bdf4c367b7c66037b7562417b6057077b4e07a07b35e331
  | 7, 18 => 0x877ae398876543ae875cc5a7875bae168750cffc874acd00873df436872c744a872572fa86cc72ee86a4b7d68698f625869169978687d54986543c5d8647bd1d8645f255861c2e0f8592eb8c858695c5857a9b808576cc73856331c08550838c854dafc38539c4c284c913ff84a2a973848f9194847892e4845e76be84518e92840328a083fe0d7283f8cc0c83e6ada883b3d1098395fa128391d15a836a643883631c4282ee477482cf094782afd579829bc4ac828287ca826f628c82688dbc8266625e82649a208250c2748215a08081a40185816145a2815e45788159c9f08159c4538146fd188142ead881141d2980e9e49e80e6c36080dae06480c31ec9
  | 7, 19 => 0x8eea1bbb8eced4328ebddac68e99767c8e8552348e756af48e51afca8e441ff08e26ef948e26bfae8e1497698e0bc07a8e0a9d458dc931fe8dc0fb368d581d288d38fc838d32f1478d2a907c8d126c0d8cd964bb8cbe77118cafb00e8c5bedf68c2acdd78c0fcc978c0003358befe1b18bd8affb8bbf66068ba885288b8f72e68b41456d8b2c5d868ac43c358aa9e6148a36db318a3541e58a344baf89fc154189f3052f89e8d54489d827e9898c180c895177728949df098923114b88f0527d88dc4f8288d88a2d88b09445888c3557885e78c28850a225884a06e7883da61f883a1e28880cee86880948ff87fb68ad87ef607b87caa19887c5dd0987af6dbb
  | 7, 20 => 0x95738f3a950e478c94f7d82194bff630948bb7a094750ca294640375946084ed9450edb19436941593ff3e4593da54a193c53f1393ab894c939290c49390c7cb938157f1937bc7e4935e097d933652cc9329b468931487909303171f92d685dc92d2e28792cbdb9a92b95d9b92a543ce9275fb82926ace639267466c926503fb92562fbc9248a43492479861920fd1ec91e919b991d10b0191945fd99181ae309148ac6d91415855913362cd9113a2ba90fe0fbe90fb7e4b90faa97290f0952e90e37b6190dcb83e9066cae39063591e901edd42901c17b58ffa59268f9cdb348f7a01798f4c2bd98f4736618f43dacb8f203fe48f1981a38f156fc48eef412e
  | 7, 21 => 0x9cbc98229cb6c4159ca0039b9c8253ef9c5f67f29c2a058a9c1426b59bd8e9f99bd8a1b89bd756da9b92527f9b7673659b58c9a59b0e5f319b08f7629ac265ae9a9081629a90102d9a8eaf199a8db0ae9a5d01ff9a552cae9a383f6a9a1a2efb99e6ba9599c3a88c99be672699a96ef6999572f6998c3f89998905879964da9a995eda829921bf1c98f6efde98f6b6c898ede31198dcbe0e98d7655998cd05709886f9ef9856b995984822e49841accc981f8bc497dbfc7c97c25474977d31ec974009a1973910e497047a5c96ec295d96e4dc7b96cc2a1996a08176967f0342967128a0966c1a70966ae86f9667385795f7641a95e0fb9795d7360a957fab21
  | 7, 22 => 0xa28f9fb3a284122ba2754b28a25afe33a23c6f93a235a56da21bb82fa1f1abc9a1ebe4f6a1d567b1a1d49452a1bba7cca1af4b50a1805d3ea17cfcbda16d31e5a147638ea1237ddaa0e41da7a0dff563a0d5e191a0c97d86a0c6f477a0a5232aa0801229a0761805a06a69f0a04492c9a010f3e09ffc2c029ff356169fc1b3f69f73db939f7181e09f27e2609f22ad409f0120089edd66de9ed39f909ed032089ecfa8da9eb6d24c9e5494c79e47f86e9e176ecb9e0cb5959e0b91d79e0341399dfff9319dede79d9dec55739ddb5bdd9dbfc3e49dbd96649d8b78239d6834e89d5e80fc9d56dcac9d2c109c9d16fe069d1299bd9cf785229ce753759cda5ec3
  | 7, 23 => 0xaa32c403aa1d5a1ca9f54c86a9f31830a9c19100a9be5ca7a98b533fa975b853a9430d46a9301e27a92d2baba92d13a9a90571e8a8b36feaa8a6c1d8a8984b13a84c7657a8472532a830697da82e5aaba79333fca778ff00a7501816a71f7285a71f4004a6eefa16a6c3aad8a699e0a7a6971700a66ecf14a66dbff2a6572dcea638dc61a616e4bfa5feb2c4a5ecd2b1a5df2d46a5bae45ca5800250a56f79faa52e01a8a5037e37a4dddfcfa4d55030a49e2640a48ac15ca474ba55a46037bda44f2b4aa447573fa423c22aa401d783a3f43a8ba3b43106a3b4049ba39daa41a38c8de9a378b4b9a3307e98a30fcab5a2da989aa2c9a55ca2c6791ca2af6169
  | 7, 24 => 0xb1b2d846b1935d20b173d989b14e0abcb14dfac3b11cd10cb11c225ab0eb5c7fb0c7f7c4b0b93c27b07e5a4db070b436b06b73f1b05e22f7b044a1abb01f7f16aff3f7a7afe2a5d9afa095e0af98cc79af750a15af30a67baf24759caecd5a69aea20834ae725cb0ae536968ae42d19aae322b3fadf88a58adcaebecadbefb81ada54cd5ad94f1f2ad9295d5ad6c4fbcad5da6dcad3a037dad17eb54ace65a85acc4bd5cacbd1471acabc3d2ac9d4b7eac9565f9ac910fbfac82173dac65e7a8ac5bd2c7ac523555ac294578ac137f86aba21d90aba17a17ab8d39dcab74cbc3ab6b9f0dab392a54ab2b35feab23ce6daab21568aa9420a4aa7b3ef3aa5056b2
  | 7, 25 => 0xb908a40ab8cb82f2b8980e8cb874fc83b84ff1a5b84bc6d0b84b57f0b846c6edb8328c42b7f81430b7b18010b7a1f54db78e6097b77c9d72b77ba6d9b754e947b713d307b710088cb6d3c395b6d0dfbbb6b254fab68e32b8b629fb5cb6223002b5ffc42eb5e996d6b5cf45d4b5c72fceb5b8f130b5aa436db5a4d64fb59d8709b58526fbb561b2ceb55bb435b5582c3eb54488cab5371cfab530286ab45d2689b44b4698b42c08acb40e8a33b4098ec8b3ea3733b3e5304db3e0c6e7b3dd09e5b3dc40a1b3ac33e9b34f9867b32dd002b30c7f63b2d5cd26b2cda23cb2b0923cb2ab3aa7b28eac9cb2115aa0b20a6775b2050e1db203ce36b1e2c690b1c24a7f
  | 7, 26 => 0xc15d3254c12883b1c11c134cc0f11e14c0c99b53c0b3447cc0a2ffc0c05b6139c047c27ec03e47a5bffec577bffe1095bfd91259bfc17119bfb81cb6bfb78c9abf83f7c1bf7ad17dbf6b2baebf5f408abf40bc43bf198673bf16cc31bec49acdbe66df1fbe4758f3be3fb74cbe3316a8bdd57c3cbd816734bd58cf16bd1d9028bd166e26bcf52ed7bcb8b0f6bcb49530bc6486b8bc53f60abc346a2ebc21c0afbc1ef828bbfa41b6bbe8989fbbe2090bbbc864ccbbc3745abb878fc6bb70eca8bb4a70cabb3418a8bb1884c3bb005030bace1b3bbaae640cbaa2c51eba1b9cc9ba1a5619ba0d184dba0ae387b9e95d44b99e9bd5b98972ceb94cd0e8b9375b9f
  | 7, 27 => 0xc81d73e1c80901c9c802a480c7e6de3bc7d6f5bac7c61fb2c7adb006c7acca24c7a5f6c4c78033b1c7778c84c764c3e1c7383d11c6ebced0c6e5d93ac6e1bd74c6c363c7c68f7498c67ed741c66feddcc66150c4c64ed787c628f1cdc61e73d1c5b4b80ac59b4121c56630fac55a2346c5464492c537b917c5321e52c53154c8c522a6e1c51195efc509dd94c4b8d431c490a242c47e3942c45e17b7c3ede37cc3e0e389c3c6c763c398714fc3418c63c33ed08dc3246cf4c313fc70c2f8ab36c2d18c7bc2c02331c295c503c25ee56dc24e5a2fc23759ecc22a08b0c2043e02c1ef4465c1dcdf04c1b9050bc1ae50e5c17e92afc17df125c179a459c1609695
  | 7, 28 => 0xcf007eb0cefcf6b9ceaf8706ce9ae0cdce860bb7ce7418f4ce53eee3ce2a00c4ce26e691ce143b7dcdd59e19cdb5eb8acd74111fcd6bcaf0cd679067cd2dcdf1cd274301cd12cf75ccc6fde7ccb985a7ccb0237dcc9ce5a2cc7f1d10cc669e25cc5ede3ccc4a92edcc496e56cc478247cc2a4790cbedf5bbcbc5e90bcbbda1ebcbaf31f0cb91f61acb774feacb761153cb529d26cb48f4f9cb37e1d1cb37c3b0cb214f4fcb1e4658cb176c72cb03894cca9d48a3ca5bb9beca3efc4eca3a0df8ca155beec9e74de4c94813a0c945605bc93dc6ddc91b24fdc8df6f7dc8c84686c8c2d0b5c8ab8a9fc86f33eac8605c18c84a9a33c84197abc83d4718c83be006
  | 7, 29 => 0xd5411c2fd53f86afd515bb5fd43ee6d4d42dbc0fd42d09d5d40d082cd3e51f19d3e17c61d3d7d611d3c5372bd3bef083d3bc8600d39f0defd39c51fed39c40ead387fbd7d382411ed3678eead3208cfbd30e7a80d2f57a52d2bf91f9d2ba8ec5d2a55aa0d28a48fcd275bea4d25b286bd2514c02d240b5b8d2239776d2218c4dd2053240d202a09cd1f036bad1d9f268d1d31f08d1a9ac6fd1a91410d1a4b4c8d19b7059d14ba1afd144a0a0d130158dd12462ecd0f9b3c2d0dc7e4fd0d19668d0a2f2ecd07a79c9d06fa669d04e8caed045cd86d02cc86ad02833bad024ef3bd0100f4bcff07d63cfed7128cfd7189fcfcce651cf765337cf1a2b4acf03fb04
  | 7, 30 => 0xdd455094dd17d239dd0b76a4dca5f28adca588b8dc9f5b07dc7f5a22dc48edbadc33cd8bdc2f9540dc2a033fdc198727dc16dd87dbef145fdbbbd8b2dbb49797dba99926db6cb036db57c61adb48fb73dae8fa02daa84752da706628da46d51ed9ec8cf9d9c529f5d9bea2ced969bdaed95692e3d9521e35d944bbf7d8fdc39bd8c02ba6d8b3a6c1d8ae8f1dd860e58bd8540ed5d7fe70a0d7eff94dd7ef4a94d7e235f8d7c464a3d7c0e84fd7bedce9d7b78622d79fc674d75efef1d739dc77d72631afd725df11d7244ef1d71006a7d70533b3d6d19409d6cee20ad682427ad66adc9dd633f60ad6037abbd600bbaed600ba5dd5fe0f03d5e9451cd582a74b
  | 7, 31 => 0xe392bed3e37f4679e331f3dee2ecde1be2e1055ee2dbfd61e2a5312be27107e0e25b2778e25b181be2225662e2052596e1e899f6e1db0a1ce1a96f2de19c86b9e18d4dece182e072e13de105e11b01c6e0e9f8b1e0dd078ce0db54b5e08e32fbe0719ffae031ce2be02fe6a6e02ea024e02af850e0277a65e01c9ac7e0166d60dff0c459dfe648b0dfdf8bdfdfdf2583dfc005fcdf9b9c36df6f9a27df6f5b10df5e5e6edf5840d7df565032df358e02df1f8867dedf356eded644f6deaba988de8e167bde8b973fde7b799bde6cf44bde5a3219de50faa1de096a95de02e232ddf25f6fddf1c139dde397fcddbebd3bddb13911dda7b50cdd6b91dedd4c2fc8
  | 7, 32 => 0xea2a57a9ea14b0c9e9f35729e9ed5f11e9d6bf0ce9d38161e9d2a346e9c8c069e99d712be973ebefe96eb876e93d17c1e90c5db2e8eb90d0e8b96856e8a59ddce89a20e1e83f33b2e81ec80de7f9ecdfe7e545a2e7d97a98e7d186bee7c3d6c0e798ba22e7962871e7889a4fe772088ce753c180e74e801ae744fa7de7216365e6e9c486e693c195e668c321e64b1501e6249c66e61b3c73e603d098e5fdd998e5e99108e5d83bd8e5d3c32de5d309aae5abbc3ae5a54dede592816be58bbf71e5714e56e52a800ee528c86ce4d7559fe491634be485ba91e47c4251e471dd2ce453c108e44b8c35e4205b86e3fe676ce3fc4305e3f062c0e3d9d697e3932ba4
  | 7, 33 => 0xf0a51215f0a4b23ff0806e1df07dab7ef0759afdf06eead0f05a6807f05630cdf0497d27f008d9a9efeb3a30efd50b66efc020d8efb70a12ef8121b8ef241b62eefe3d26eef7d8abeed2b9b3ee9f484bee936416ee587d50ee46e8e8ee232b98ee0f50c6ee0f2c2aedfdd0efedbbba0dedbb4d49edb5ee6dedb54efbedb4ffc6edb1d2a7eda63b9ded9e5d65ed8889f2ed853575ed784389ed4a3ecaed44dcb7ed3ca6fcecb0f16ceca9b022ec963113ec8dda0aec8630b2ec84cd3dec1a5c24ec0c0acfebea2dceebc656c8eb935a2deb693e5beb600aeeeb477ce2eb1b9117eafbe6e4eaf38a52ead1ba51eab89a10eab87239eab46117ea5ac554ea4dbb54
  | 7, 34 => 0xf7ae3510f72cb833f6fbec46f6b5523af64c611bf62f1631f5ef30d3f5d73308f5aa601df590d538f57e62f9f54ef452f54c801ef53ae9b1f5353541f4f61812f4edef26f4e9bda0f4dc82a0f4cad83af4c404daf4bd442bf4b8e350f4b52652f4a67251f4a23e7bf498790ff4959a9af494a606f48dc47df48c562bf481db33f47c8197f44badfaf4328f65f3f424f1f3d87f7ff3c522d2f3a93316f39b116df3667e36f30a39aef2fce8b4f2f19ae5f2f00546f29d48ebf2967310f273dbfef270447af264f621f2536c16f2467e6df2437fedf23e7812f2366f09f1ee5b8bf1d2cbc4f1cff767f19ff405f180fe26f14c2303f0e6f45bf0ca90eaf0b3f493
  | 7, 35 => 0xfe399fe7fe2600bafe0fb265fde1c509fdd85e3dfdc22a3efdb3b671fd9c6aa0fd903369fd44abd8fd0e8beafd0886c5fcf9bf17fcf69d4efcd81474fcb48e90fc792c06fc6ebbb2fc6db308fc6ba056fc67ec09fc671ccbfc5978d2fc304385fbc92630fbc6e395fb99d0ddfb5e3d05fb48fb2efb44f4a7fab6d046faa06856fa88a085fa873b4ffa6d2ca9fa06cc4ff9f8a5f3f9f6ba5df9bdfba6f9b12052f968ac25f94cd436f9335969f928661ef8e60afef8d54773f8c94348f8b68fc1f8b26794f8aa079bf88171baf87c35dcf874c9fbf8720e51f86b858cf8633169f85763bff838a23cf82af933f7fd7f57f7fb6ad3f7f60feef7d7dc52f7bb82e7
  | 7, 36 => 0xffcb5020ffaaea1cff8e5b83ff797c13ff7515ceff71ab92ff58e65fff3a73d5feff169ffec1960bfeb90c99fe8323fa
  | 8, 0 => 0x144d75e4143b447a13e03d4013d5d67113b0aa6913741cbf13525e14134d6fbe1344524f12afea6012034bf411f56dd811a74fbc1134d98b1133706110fb98ac10cf47f7100ddd37100673930ff72b020f8b0a810f3fa5900ebc67fb0dadfa5a0cf90b1c0c5d09e50c3965cf0c0d30c80bfe0a830b907baf0b0609310a944c7d0a7c280e0a1fa6d609de22d109362f25091c8009090539cd089092cb0861fe1d0833f08107d6e69c076dbcc5072f7f9a0703f3cf0630f1ee052a6dd704d9263804782a160455b239039fa6b5034fb32f02c61e3b02794b7802364b0c021425eb020738450163536b01203cb5011ae94c0067243900274461002734cd001a2430
  | 8, 1 => 0x26516308264ef7d7263c19f42617efd52603f20d25cf8ed225b8ea7e2592bbe825050bbd24adcced24582c842456a36323d66c0123d4433c23c8f7f1239cfdf3237cdf752337f35b21d1e5fa21b11340211ed87820e76f1520d7c66920d53b2f20d44a15209f6777207f55312073dbac1f5f298b1f233dd11f1de2f31e7a9e281e52e8751e4a28f41e1e5e521d6cc1251d29cf891cf51ab41ceb37d71c8ec7671c4397801c21cf931b5611741ac0a6871a80a4a91a69146e19cec221194af0fa191da051190c087619056fde1827512417e236e617beeb92179e92531795e8971783eafc168f19c116410bfc15ecdf7b15c9f8f41526407d14e4c63814a557e0
  | 8, 2 => 0x351f4ba534f2412834a6bbf3348ca959342ef2dd3415ef493380ffa732d3b47832b0d2f1327bf0533271372f326090e23242a89b3209bee4316461b03158e5f731579351313229d330f8a76830ef0df930dfb2f830bd7041306723463061e1e0304d10ac2efd20052eeb9d9e2ecb0af82e8161812e5ad0f42e4ff8b42e1d54c32de250752dc2dfc42d8fa4172d85324f2d5db3a82d194d4a2d137bb42cb507312c54b4db2c15bd4a2c07c3d52b6edaf12b61d0852b1fd4852b18875c2ae1f8ba2ad6a3842a23fcd82a134ad929cf964b299e18fb28f9aa7628e43b1e28d3e30728d33cda28c93b4a28b34ca628775138286ba29d27dc96a027b71d74279ef905
  | 8, 3 => 0x462e36a145c7f056454ab35b451c491b451304ac44a1f912443d19be4340ea8c431145a4422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404bf1993fb6052e3f6bf1183f4c73e93f3c68383f236fb03ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583de0fba83d6ce5633d6725923d4653de3cecc7523cd658e83c82caf53c72e43a3c47a3c83c1a0eb13b860e3b3b833cf43b6409d33b20111c3ac0c3fa3ab903833a4ff2593969f3d6394fb8b4392c4c5d39278ce53918c5e238b598033878e26b38334b8d379bce51378e462f3758d8c13740a3f836703f8936652eb036650291360b263135d682b2
  | 8, 4 => 0x57273c3756d70d6f56cab36256bc14ea5628883b5627727b555817c9551c322b54faa4b65497707f5464510053fc49d0536d36bc53580fea52f4ce4052d9dbb352d7e4e852c74340529774c25288adbf528778155259d3f651e8ca4851b693ab5193eedc5148bef5508cd7fe5024b8534fd860234fd5168d4f47666b4f402cf04f18773d4ef8d9b44e54faca4d654bd94d625a1e4d54562f4d2c78994d1f0d0a4c976bcf4c5c6bea4bda97b44b7de2204b79a6c14b68370a4a80849f4a46c8134a3e124249d14abc493fdda948ecdfec48c49ed048812873485d335648262bfc479eb2bf4747e7a84732c7a147311ff74729fcca4719203d46a00c7e467d24f3
  | 8, 5 => 0x6388f31c637cf86f62ece91062e4a824629d57ab6256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f619d587e6182ff096170563461437d3a6119ebcc610435b360de9ed75ffebdc45fe8db155fdbcaf95f42f66a5efb95e65ed814615e9179445e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d7a95f95d5a6afc5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c84385a5c83f2055c6d87de5c09abb45be9bf4c5bc117205bb510a95b9c324c5b75e7395b104e755b03cc9f5ad63cb15abc8ed05ab1743c5aa50f235a659f515a5db14f5a3189ca59ae2624595bcad858d9d41758afec955843cc145759a0dd
  | 8, 6 => 0x74b531aa74a65cec749a9120744b2fc67432ac4a742490e1740f0c9873effae773d6544573c806ee739aba4d737e3fee72f0848b723112c2712eded371246430709f29e0709007b3702538916ffb47d66fefbffa6fed42076fc605806e9f6f316e6463096ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386be756ea6be59fe46bc50eb06ba28d866b6945db6ab65cf36aad1ab56a08f33d69f7689d69a020e96990f250698745fb697b9b7e68cac957679d2e7c66a00faf6633c4bb661c891c65f288a265c297b665a9e55465a3f96a65a071736589e6d0657e3cb165386bc5650d0185648b31c764551b28640b0b21
  | 8, 7 => 0x82912c538269d1828245fc6c81825f16815e91d780f867438096d1e380761e00805cdfa18040ebe5802bb5fe7f4e6f717f4caa8d7eb1fcf27e66cd0b7e439ce07e3c34dc7e29b6107e29734e7dd906fd7dbe67387d7af2fe7caee35a7cacc4a47c6652a27c5cd0ed7c5b23ec7c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a5260d57a4a86af7a0189a879e4cdcf799058d5796de2c778bbf1df789c2ad678684b4e781bbe8877f911f877e7dc9d7780824677666fac7761408c775fe21d7718055976f5200b769239d8767fbeac7656ba3b763302ef7610422375ae762f757993917546e97a7524f886
  | 8, 8 => 0x96bfd52d96598bf09631d63d95f6170295b644f095a5e40294c2039894ba15be946db52f943c37c09403e07a93ef512a93ed392e936e5d7d9354b5ac92e0a5cc92b76c1d925f47ca924c0e4492251e76913ca0a890f3b9b090e1f93d90bb5efa9016997d90063eec8fd5b8278ed83cbc8e51afca8dbb17a38d7050208cf9d90f8cf5db518ca08ee28c39ef2c8c2c63ac8bf9ac1f8bf8ef468bd8affb8bd5dd3d8b313f378ad60a1f8ac9c9408a80765f8a59084f8a4cadd08a31c075890870db887fc3178836d17687d44ae6878bfb77873abcfc873a7812869920c38679d8ee863e8dca85618e7784a4eb0984554d618429fe2383f51b858379858d8335bccb
  | 8, 9 => 0xa4d49b60a493f4f9a445f1fca443ceb6a3bc95ada390573ea2dc573ea2b5914ca2856c09a2801d8da22ad984a1f93924a12d1aaea1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849eb37de09ea809f79e80c2f39e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9c8471599c8387569c702a6a9c5450049c35912b9c2db8489b3bcf879b2729919af4a6149ac5a49b9a6fb1559a412a469a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c2999d40fd99563c299953801d9917c93398ede3119856c76d98183d3a980b978697ac1cb997a08bf0973ed5bb973e1753971b78fa971576b3
  | 8, 10 => 0xb3a73663b38bd90ab36f1e86b359fd8cb34f9867b3491b5db3415c51b3294770b3030af2b2fefee4b2eae545b2de2e72b2b08fa7b29d1a79b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13b12b8a76b0ba412eb08cb4d5b074c118af262ccdaf01c3a4aed3962eae9e95c5ae97cbcaae42d19aadeac070adb40031ad59fbe6acfa78fdac857047abd6dc81aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa2928b5a9dcb0daa9167427a8adeb37a8a06769a89c5e09a8836763a87d0737a7b45779a7451c10a69ea38aa6132c8fa5979a20a54897d8a53e5d47a5131d6fa50c4a0fa4df6420a4df4548a4dddfcf
  | 8, 11 => 0xc8df9adec8ddcc02c88e04d1c871ab81c8200e9bc8056c20c7b2b977c78ef939c74fc98cc749d4ecc6d9260ec665ab70c5abd77cc57e8c6bc4fea445c4d96a24c4c3a943c467ff31c397ce49c33e8f23c2e1d632c25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c1666d39c1162fb5c0b1d38bc01f313fbf932072bf344d4bbf05185fbe9151c1bdadf2e6bd29a123bd0b56b6bcfc50b1bceb6dddbca76cc7bc61b383bc4588b9bc2f8825bbec2fc5bb73ec4ebb57e24fbaf6b536bad1e529bac7e909ba9d028bba7e2584ba6412eab94a71c2b91fb8a3b91526ddb8a6039ab87c35b6b7f3667ab7304f88b6e81122b6cc9902b6b87180b6ad522db4c678f3
  | 8, 12 => 0xd9572f2ed92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d6324223d5d1d8d7d5a17579d56e1b5dd53e2f9dd513ef94d4f48d21d4a2d4acd4950c5cd46d5c29d4289873d3e96be5d3803890d32cb393d303e22ad2ef3c3dd2e7ae7fd2cc32a8d2239776d220727dd1f2a976d1bae1c4d18f0176d170931fd134612bd0c5d5bfd0a58c92cfe6e6c3cfa4cb5dcf7e006acf2a06eacee4c0d7ce88a557cdfdc547cd94c6eecd1d64afccc3229fccb1442ecc5e2bf6cb9ed109cb75a411cb64243acb61fcc4cb56f0a8caa8a944ca6f605dca247a61c9d63b18c9a9074bc9723d2ac95ae30ec93813c2c8f9ad78
  | 8, 13 => 0xe98d012ee945017fe8b74285e87f2d23e857eb01e8083267e7c3012de7ab06f8e7ab016fe7a23e5ee7919837e71ca81ee6c9add1e6b6c017e60659a2e5e6e061e5d309aae5b3348ae59bb07ae591dc4ae57b7d34e548998ee5439b84e4fa4eb6e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e3c899bae39c45fae27ec387e2699555e1b418c1e17f6a1ee15a8946e152439de11b01c6e06c94e1e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc27e956db9cc1d4db22e5a3db1011a3da67937eda3bba91da117184d980a4dad965f631
  | 8, 14 => 0xfa8ae9a3fa873b4ffa3b72c5fa15893bfa0434e2f9cf5244f9305a69f8213c27f80e543ff7e6fda7f7705476f6ba45b7f65a6128f61b22a4f60d202bf5fca222f5d284e5f5b7f4c5f589f083f54c801ef50052a3f4e5aef1f43ab31cf42ebc7ef412b20ef3c5772ef3a764faf3481209f2d80fa1f2d76f2bf2b86089f29d48ebf2355aabf2301733f1551f9cf0ca0198f09436ceefd70c9eefbf048eefa22a00ef8f5aa1ef56e089ef463ff4ee9ef714ee936416ee7ae469ee43f5cfedaebc5ded4cb68ced407379ebedfa60ebba85faeb9a0147eb9773f1eb937f53eb6e52dfeb693e5beb629153eb5d2db6ea5ac554ea35bd9ce9f35729e9b0e5b2e9ac4e8a
  | 8, 15 => 0xffa1947eff8781e4ff4ee851ff42f187fea82cddfe9888c1fe751494fe4a5a22fe2600bafe1aa226fdf36a02fdcbb131fdae81a5fd3f6a72fd23babefcfd74c7fc566e63fc53be82fc481500fc278b8cfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc9544dabc56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7faaa17977990a7af9c904481bd867a875885e9baae823aeeab7be7163e6992b6f751755fe34d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffff0000ffff0000cc000000cc000000ff00ff00ff00ff000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff0000000000ff00ff0000000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffe0a0e0a00000000000000000
  | 0, 1 => 0xff00ff00cc00cc00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffff0000e0a00000ffff0000e0a00000ffffffffffffffff0000000000000000ccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000eeaa0000cc000000cc000000
  | 0, 2 => 0xffff0000f0f000000000000000000000cc00ff00cc00ff00cc00ff00cc00ff000000ffff0000ffff0000ffff0000fffffffffffff0f0f0f00000000000000000e0a0a0a0e0a0a0a0e0a0a0a0e0a0a0a0cc000000cc000000cc000000cc000000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000f0f00000ffff000000000000
  | 0, 3 => 0xffffffffcccccccccccccccccccccccc000000000f0fffffffffffffffffffffffffff0000000000ffffff0000000000ffff0000f0f00000ffff0000f0f00000ff00ff00ff00ff00cc00cc00cc00cc00ffff000000000000ffff000000000000fffffffff0f000000000000000000000ffffffff00000000ffff000000000000
  | 0, 4 => 0xffffff00fff0ff000000000000000000ffffffffa0a0a0a00000000000000000ffff0000a0a00000ffff0000a0a00000cccc0000c0c00000cccc0000c0c00000f0f00000f0f00000f0f00000f0f00000ffffff00ffffff000000000000000000ffff0000aaaa0000ffff0000aaaa0000cccc0000cccc0000cccc0000cccc0000
  | 0, 5 => 0xeeaa0000eeaa0000eeaa0000eeaa0000ccccccccc0c0c0c0cccccccc00000000ff00ff00ff00ff00ff000000f0000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000cc00cc0000000000ffff0000ffff0000ffff000000000000fff0ff00f0f00000fff0ff00f0f00000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 6 => 0xffff0000eeee0000cccc0000cccc0000ffffffffaaaaaaaa0000000000000000f0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff00ff000000ff000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaae0a0f0a0e0a0f0a0e0a0f0a0e0a0f0a0ffffff00f0f0f0000000000000000000ffffff00ffff00000000000000000000
  | 0, 7 => 0xff00ff00ff00ff00ff00ff00ff00ffff000000ff000000ff000000ff000000fffffffff0f00000ffffffff00000000ccccccccc0c00000ccccccccc0c0000033333333333333333333333333333333ffffffffffffffffcc00cc00cc00cc00ffff0000ffff0000cccc0000cccc0000ffffffffe0a0e0a0ffffffffe0a0e0a0
  | 0, 8 => 0xffff0000f0f00000ff000000f0000000ffffffffeeaaeeaacc00cc00cc00cc00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaff00ff00f0000000ff00ff00f0000000ff00ff00ee00ee00cc00cc00cc00cc00ffffff0000000000ffff000000000000ffff0000ffff00000000000000000000cccc0000c0c00000cccc000000000000
  | 0, 9 => 0xffff0f0fffff0000ffff0f0ffffff0a0f0a0e0a0e0a0e0a0e0a0e0a0e0a0ff00ff00cc000000cc000000cc000000eeaaeeaaeeaaeeaa00000000000000000000ffffffffffff0000ffffffffffff00000000ffffffffffffffffffffffff0000ffff0f0fffff0000ffffffffffffff00ff00ff00f000ff000000ff000000
  | 0, 10 => 0xff000000f0000000ff000000f0000000ff00ff00f000f000ff00ff0000000000ffff0000fff00000ff000000ff000000ff00ff00f000f0000000000000000000fffffffff0f0f0f0ffffffff00000000fffffff0f0f0f0f00000000000000000ffffffff00000000cccccccc00000000cc00ff00cf00ff00cc00ff00cf00ff00
  | 0, 11 => 0xffff0000ffff0000ff000000ff000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffffffffaaaaaaaaff00ff00aa00aa00f0f0f000f0f0f0000000000000000000eeaaeeaae0a0e0a0eeaaeeaae0a0e0a0fffffffff0f00000fffffffff0f00000
  | 0, 12 => 0xffff0000f0f00000f0f00000f0f000000000000000000000fffffffff0f0f0f0000000000f0f0f0fffffffffffffffff0000000000000000fffffffffffffffffffffffffffff0f00000000000000000cccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 13 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafffffffffeeaaeeaa000000000000000000000000ffffffff0000ffffffffffffcccccccccccc0000cccccccccccc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333cccccccc33333333ccccccccf0f00000f0f000000000000000000000
  | 0, 14 => 0xffffff00fff0ff00ffffff00fff0ff0000ff00ff00ff00ffffffffffffffffffcccccccccccccccccccc0000cccc0000ffff0000f0f00000fcfc0000f0f00000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0fffffffff0f0f0f0ff00ff00f000f000ff00ff00f000f000
  | 0, 15 => 0xff00ff00aa00aa00ff00ff00aa00aa00ffff0000eeaa0000ffff0000eeaa0000ffffffaaaaaaaaaaffffffaaaaaaaaaaffffffffffffaaaa0000000000000000cccccccc88888888cccccccc88888888ffffffffeeeeeeee0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000f0f00000ffff0000ffff0000
  | 1, 0 => 0xfffffffff0f0f0f0ff00ff00f000f000ffffffffffffffffffff0000f0f0000000000000ffffffff00000000ffffffffff00ff00cc00cc00ff00ff00cc00cc00cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaafafafafffffffffffffffffffff0000ffaa0000ffff0000ffaa0000
  | 1, 1 => 0xccccccccccccccccccccccccc0c0c0c0ffffffffffaaffaa0000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccc0c0cccc0000cccc0000ffff0000eeee0000ffff0000eeee0000f0f0f0f0e0a0e0a0f0f0f0f0e0a0e0a0ffffffffffffffffccccccccccccccccff00ff0000ff00ffff00ff0000ff00ff
  | 1, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0f00033ff00ff33ff00ff33ff00ff33ff00ffccccccccccc0ccc0cc00cc00cc00cc00ccffccffccffccffccffccffccffccffffffff00ffff0000ffffff00ffff0000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a033ff33ff33ff33ff33ff33ff33ff33fffffffffff0f00000f0f00000f0f00000
  | 1, 3 => 0x3333cccc3333cccc3333cccc3333ccccffff0000f0f00000cccc0000c0c00000fffffffff0f0ffff0000000000000000cccccccc00000000cccccccc00000000ffffffff00000000ff00ff000000000000ff00ff0fff0fff00ff00ff0fff0fffffffccccffffccccffffccccffffcccc0f0fffff0f0fffff0f0fffff0f0fffff
  | 1, 4 => 0xffffffffffff0000ffffffffffff0000ffffffffffffffffffff0000ffff0000ffff0000f0f00000fff00000f0f00000aaaaffffafafffffaaaaffffafafffffffffffffaaaaaaaaffffaaaaaaaaaaaaff00ff00fa00fa00ff00ff00fa00fa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ccccccccccccc0c0ccccccccccccc0c0
  | 1, 5 => 0xff00ff00fc00fc00ff00ff00fc00fc00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffcccccccc0000000000000000ccccffffccccffffccccffffccccffffff00ff00ff00f000ff00ff00ff00f000ffff0000ffff00000000ffff0000fffffafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0000000000000000000
  | 1, 6 => 0xeeaaffaaeeaaffaaeeaaffaaeeaaffaacccccc00ccc0cc00cccccc00ccc0cc00ccff0000ccff0000ccff0000ccff0000afafafafafafafafafafafafafafafaffffffffffffff0f0ffff0000ffff0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffeeeeeeeecccccccccccccccccc00ff00cc00ff00cc00cc00cc00cc00
  | 1, 7 => 0xff00ff0000000000cc00cc0000000000cccccc00cccccc00cccccc00cccccc00aaaaffffaaaaffffaaaaffffaaaaffffffffff00ffffff00ffffff00ffffff00ffff0000fcfc0000cccc0000cccc0000ffffffffffffffffff00ff00ff00ff00cc00cc0000000000cc00cc0000000000ffff0000ffff0f0fffff0000ffff0f0f
  | 1, 8 => 0xcccc0000cccc0000cc000000cc00000000000000555555550000000055555555ffff0000cccc0000cccc0000cccc00000f0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00ffff0000fff00000ffff0000fff00000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffcc00000000ffffffcc00000000
  | 1, 9 => 0xf00ff00ff00ff00ff00ff00ff00ff00ff0f00000f0f00000f0000000f000000033330000303000003333000030300000ffff0000ffff0000ff00000000000000ffff0000ffff0000ffff0000f0f00000ffff0000f0f00000ffff0000f0000000ffffffffffffffffffffffff00000000ffffffffff00ff000000000000000000
  | 1, 10 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ff00ff00ff00aa00ff00ff00ff00aa00ffffff0000000000ff00ff0000000000ff00ff00ff00ff00ff000000000000000000ffff5555ffff0000ffff5555ffffcc00cc00cc00cc00cc000000cc00000000000000ffffffffffffffff00000000e0a0e0a0e0a0e0a00000000000000000
  | 1, 11 => 0xfffffff0f0f0f0f0fffffff0f0f0f0f0ffffff00ffff0000ffff0000ffff0000cccccccccccccccccc00cc00cc00cc00fff0fff0aaa0aaa0fff0fff0aaa0aaa0f000f000f000f000f000f000f000f000ffccffccffccffccffccffccffccffccffaaffaaeeaaeeaaeeaaeeaaeeaaeeaa000000ff000000ffffffffffffffffff
  | 1, 12 => 0xffffffff00000000ffffffff0000cccccccccccccccccccc0000c0c00000ffff0000ffff0000ffff0000aaaa0000ffffff00f0f0f000ffffff00f0f0f000f0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a00000ffff0000ffff00ffffff00ffffffffff0000fafa0000ffff0000fafa0000ffffffffccccccccffffffffcccccccc
  | 1, 13 => 0xcc00cc00c000c000cc00cc00c000c000cccc3333cccc3333cccc3333cccc3333fffffffffafafafa0000000000000000cccccccccccccccccccccccc88888888f0f0fffff0f0fffff0f0fffff0f0ffff33003300330033003300330033003300ffffffffff00ff00ffffffffff00ff00ffffffffaaaaaaaacccccccc88888888
  | 1, 14 => 0xffffffff00000000f0f0f0f000000000fffffffffff0fff000000000000000003333ffff3333ffff3333ffff3333fffff0f0f0f0f0f000000000000000000000e0a0e0a0e0a0e0a0a0a0a0a0a0a0a0a01f5f1f5f1f5f1f5f1f5f1f5f1f5f1f5fffffffffffffffff000000000f0f0f0f0000ffff0000f0f00000ffff0000f0f0
  | 1, 15 => 0xfffffffffcfcfcfcccccccccccccccccccccccccc0c0c0c00000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0fffff0f0f0f0f0f0ffff000000000000cc00ff00cc00cc00cc00ff00cc00cc00ff00ff00ff00ff00cc000000cc000000ffff0000ffff0000cccc000000000000ffffff00aaaaaa00ffffff00aaaaaa00
  | 2, 0 => 0xcccccccccccc8888cccccccccccc8888cccccccccfcfcfcfcccccccccfcfcfcff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000f0f00000ffff0000c0c00000000000000f0f0f0f00000000ffffffffffff0000fcfc0000ffff0000fcfc000000ff00ff00f000f000ff00ff00f000f0
  | 2, 1 => 0xcccc0000cccc0000cccc000000000000ffffff00ffffff00ffff0000ffff0000ffffccccf0f0c0c0ffffccccf0f0c0c0ffff0000aaaa0000aaaa0000aaaa0000f0f00000f0f00000f0f0000000000000fff0fff000000000fff0fff000000000ccccccccccc0ccc0ccccccccccc0ccc000ff00ff33ff33ff33ff33ff33ff33ff
  | 2, 2 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fffffffff0f0f0f0ccccccccc0c0c0c0ff00ff00fc00fc00cc00cc00cc00cc0000ffffff00ffffff00ffffff00ffffffcc00ffffcc00ffffcc00ffffcc00ffff0000ff000000ff000000ff000000ff00ffffffffaaaaaaaaffff0000aaaa0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 2, 3 => 0x333333333f3f3f3f333333333f3f3f3fffff0000aaaa00000000000000000000fffffffff0f0c0c00000000000000000ffffffccffffffcc00000000000000000000ffff0000ffffffffffffffffffffcccccccccccccccc33333333333333330000000055555555ffffffffffffffffffffffffcc00cc00cc00cc00cc00cc00
  | 2, 4 => 0xccccc0c0c0c0c0c0ccccc0c0c0c0c0c033330000333300003333000033330000cc000000c0000000cc000000c00000003333333333333333cccccccccccccccc0000ffff0000ffff0000ffffffffffff000000000000fffffffffffffffffffffffffffffcfcfcfc0000000000000000ff00ff00ff00ff0000ff00ff00ff00ff
  | 2, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff00fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ccccffffcfcfffffccccffffcfcfffffffffffff00000000ff00000000000000e0a00000e0a00000e0a00000e0a00000cccccccc33333333cccccccc33333333
  | 2, 6 => 0xe0e0e0e0e0a0e0a0e0e0e0e0e0a0e0a0cccccccccc00cc00cccccccccc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffff0000ff000000ffff0000ff000000ffffffffcccc0000cccc0000cccc0000fff0fff0f0f0f0f0000000000000000033cc33cc33cc33cc33cc33cc33cc33ccffffffff00000000cccc000000000000
  | 2, 7 => 0xff00ff00ff000000ff000000ff000000ff00ff00ff0fff0fff00ff00ff0fff0fffffffff0000000000000000fffffffff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0fffffffff0f0f0f0fffff0f0f0f0f0f0ff00ff00ff00ff00ff00ff00f000f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0fffffffffff0fff0ff00ff00ff00ff00
  | 2, 8 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffff0f0aaaaa0a0fffff0f0aaaaa0a033333333303030303333333330303030ffffccccfcfcccccffffccccfcfcccccffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 2, 9 => 0xffff0000ffffffff0000ffff0000fcfcfcfcf0f0f0f0cccccccc00000000ccccccccc8c8c8c8ccccccccc8c8c8c83333ffff3f3fffff3333ffff3f3fffffffffccccaaaa8888ffffccccaaaa8888fffff0f0f0f0f0f0fffff0f0f0f0f0f000ff00ff00ff00ff00ffffff00fffffffff0fff0f0f0f0f0ff00ff0000000000
  | 2, 10 => 0xfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0ff00ff00ff00ff00ff00ff00aa00aa00fffffffff0f0f0f0ffff0000f0f00000fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000ffffffffff000000ffffffffff000000000f0fffff000000000f0fffff
  | 2, 11 => 0xafaf0000afaf0000afaf0000afaf0000cccccccccccccccccccccc00cccccc00fff0fff0f0f0f0f0fff0fff0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffff0f0f0f0fffffffff0f0f0f0fffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 2, 12 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0000000000f0f0f0f000000000f0f0f0faaaa0000aaaa0000ffff0000ffff0000333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccc000000000000
  | 2, 13 => 0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa33333333333300003333333333330000fffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffff00ff00ff00ffffff00ff00ff00ffffcc00ffffcc00ffffcc00ffffcc00eeeeeeeeaaaaaaaa0000000000000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 2, 14 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaaf0f0fff0f0f0fff0f0f0fff0f0f0fff000000000f0f0000000000000f0f00000f0f0f0f0f0f0f0f0ffffffffffffffffffffffffffffffffcccccccc00000000ffff0000ffff0000ffffffffffffffffccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000
  | 2, 15 => 0x333333333333333333333333fffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffff0f0fffffffffffff0f0ffffff00ff00000000000000000000000000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaafffff0f0fffff0f0fffff0f0fffff0f0ffccffccccccccccffccffcccccccccc
  | 3, 0 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaf0f00000f0f00000ffff0000ffff0000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0afafafafafafafaf00000000000000000f0f0f0f0f0f0f0f0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 3, 1 => 0xffffffffffffffffffff000000000000ccc0cc00ccc0cc00ccc0cc00ccc0cc00ffffffff0f0f0f0f000000000000000033000000330000003300000033000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0c000c000c000c000c000c000c000c0000000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 3, 2 => 0xffffffff00000000ffffff000000000000000000f0f0f0f000000000f0f0f0f0fff0ff00fff0ff00fff0ff00fff0ff00f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f00f0f00000f0f00000f0f00000f0f000033333333333333333333ffff3333ffffcccc00cccccc00cccccc00cccccc00ccffffffffaaaaaaaaffaaffaaaaaaaaaa
  | 3, 3 => 0xc0c0c0c0c0c0c0c0cccccccccccccccc0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000ffff0000ffffffffffff0000ffffffffcccc0000cc000000cccc0000cc000000000000000f0f0f0f0000000000000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 3, 4 => 0xffffffffeeaaeeaaffffffffeeaaeeaa0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000000000000f0f0000000000000f0f0000cc00cc00cc00cc000000000000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000cccccccc
  | 3, 5 => 0xffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff00000033333030333330303333303033333030ccccc0c0ccccc0c0cccc0000cccc0000fffffffff0f0f0f0fcfcfcfcf0f0f0f0030303030f0f0f0f030303030f0f0f0fcfcfcfcfcfcfcfcfcccccccccccccccc
  | 3, 6 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ccccccc0ccccccc0ccccccc0ccccccc0ffff00000f0f0000ffff00000f0f0000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaccccccccccccccccccc0ccc0ccc0ccc000ff00ff00ffffff00ff00ff00ffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000fffffffffff0fff0fffffffffff0fff0
  | 3, 7 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f03030f0f03030f0f03030f0f03030f0f0f0f0f0f0f0f0c000c000c000c000ffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff
  | 3, 8 => 0xfffffffffffffffffffffffff0f0f0f00000ffff0000ffff000000000000000011551155115511551155115511551155fffcfffcf0f0f0f0fffcfffcf0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaff33ff00ff33ff00ff33ff00ff33ff00ffffffff333333333333333333333333fcfc0000f0f00000fcfc0000f0f00000
  | 3, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000ffffffff0f0f0f0fffffffff00000000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03030303030303030303030303030303ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc00000ff00ff0000000000ff00ff00000000
  | 3, 10 => 0xffffffccffffffccffffffccffffffccffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f000fffffffff0f0f000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ffff00ff00ff00ffffff00ff00ff00ffff
  | 3, 11 => 0xccccccccccffccffccccccccccffccffcccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 3, 12 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555f0f0fffff0f0ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 13 => 0x3333333333333333fffffffffffffffffcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaa00003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000
  | 3, 14 => 0xff00ffffffffff00ff00ffffffffff33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecccccccccc00cc00cc00cc00cc00cc0000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffff0000ffff3333ffff3333fffffffffcfcf0f0f0f0fffffcfcf0f0f0f0ccccffffccccccccccccffffcccccccc
  | 3, 15 => 0xffff0000ffff0000ffff0000cccc0000ccffffffccffffffccffffffccffffffccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaff0f00000f0f00000c0c00000c0c00000
  | 4, 0 => 0xffffffff00000000f0f00000f0f00000ffffffffffffffff333333333333ffff333333333333fffffffffffff0f0f0f0ffffffffffffffff00000000000000003333333333333333ff33ff33ff33ff33ff33ff33ff33ff33aaaaaaaaaaaaaaaaffffaaaaffffaaaacc00cc00cc00cc00cccccccccccccccc
  | 4, 1 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff3333ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0cc00cc00cc000000cc00cc00cc000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00ccccffeeffeeaaaaaaaaffeeffeeaaaaaaaa
  | 4, 2 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffffcc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fffffffff0f0f0f0fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0cccccccccccccc00cccccccccccccc003300ff003300ff003300ff003300ff00
  | 4, 3 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaacccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000
  | 4, 4 => 0xf0f00000f0f00000f0f00000f0fffffccccffffccccccccccccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff00000000ffffffff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00
  | 4, 5 => 0x11111111555555551111111155555555ff00ff00cc00cc00ff00ff000000000033333333333333333333000033330000ffffffffff000000ffffffffff000000ff00ff00cc000000ff00ff00cc00000033ffffff33ffffff33ffffff33ffffff00ff00ff00ff00ff00ff00ffffffffffccfcccfcccfcccfcccfcccfcccfcccfc
  | 4, 6 => 0xffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaa
  | 4, 7 => 0xcccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 4, 8 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00cccccccc00cc00cc00cccccc00cc00cc000000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffffccc0ccc0ccc0ccc0cc00cc00cc00cc00ffffffffffffffff000000ff000000ffcccccccccccc0000cccc0000cccc0000
  | 4, 9 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f03030303030303030ffffccccffffcccc0000000000000000
  | 4, 10 => 0xaaaaaaaaaaaaaaaafafafafafafafafafffff0f0f0f0f0f00000000000000000cc00cc00cc00cc00cc00cc0000000000ccffccccccffccccccffccccccffccccffff0000ffff0000f0f00000f0f00000f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ff
  | 4, 11 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff00000000f0f0f0f00000000000000000ffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000ffffff00ffffff00ff00ff00ff00ff00cccccc00cccccc00cccc0000cccc0000
  | 4, 12 => 0xccff00ffccff00ffccff00ffccff00fff0f0f0f0f0f0f0f0c0c00000c0c00000cccc000000000000cccc000000000000000000ff000000ff000000ff000000fff0f00000f0f00000f0f0f0f0f0f0f0f00f0f00000f0f0000ffff0000ffff0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000
  | 4, 13 => 0xfffffffff0f0c0c0fffffffff0f0c0c000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc000f0f00000f0f0000000000000000000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300f0f0fffff0f0ffff0000000000000000
  | 4, 14 => 0xfffffffff0f0f0f0ffffffffc0c0c0c0aaaafafaaaaafafaaaaafafaaaaafafafefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ffaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
  | 4, 15 => 0xccccccccccccccccccccccccf0f0fffff0f0f0f0f0f0fffff0f0f0f0cccccccccccc0000cccccccc00000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaaff00ff00ff000000ff00ff000000000000000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffffffc0c0c0c0ffffffffc0c0c0c0
  | 5, 0 => 0xccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c000000000555500000000000055550000cccccccccc000000cccccccccc000000ffccffcc00000000ffccffcc00000000ffffffffffffffffffffffffaaaaaaaa00000000ffffffff0000000000000000ff00ff00ee00ee00ff00ff00ee00ee00aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 5, 1 => 0xccccc0c0cccc0000ccccc0c0cccc0000ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff33ff000033ff000033ff000033ff0000cccccc00cccccc00cc00cc00cc00cc00cc00c000cc00c000cc00c000cc00c00000000000ffffff0000000000ffffff00ff00ff00ffffffffff00ff00ffffffff
  | 5, 2 => 0xf0f0f0f0f0f0f0f000000000f0f0f0f0ffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000
  | 5, 3 => 0xffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ffffffffffcfcfcfcfffffffffcfcfcfcffffffffeeeeeeeeffffffffeeeeeeeeccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00fffffffffffffffffafafafafffffffffafafafafcfcccccf0f00000fcfcccccf0f00000
  | 5, 4 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff
  | 5, 5 => 0xfffffffff0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555fffffffff0f0f0f0fffffffff000f000ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc
  | 5, 6 => 0xffffffffffffff000000000000000000fff00000f0f00000fff00000f0f00000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00
  | 5, 7 => 0xffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fcccccccccc88cc88cccccccccc88cc8833333f3f33333f3f33333f3f33333f3f00ff00ff00ff00ff00cc00cc00cc00ccf0f0f0f0f0f0f0f000f000f000f000f0
  | 5, 8 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 5, 9 => 0xaaaaaaaaaaaaaaaaafafafafafafafaffffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffabababababababababababababababab00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 5, 10 => 0xc0c00000c0c00000c0c00000c0c00000fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333333333ff333333ff333333ff333333fffcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffff
  | 5, 11 => 0x33303330333033303330333033303330ffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00f000f000f000f0000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000
  | 5, 12 => 0xffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfccc00000ccc00000ccc00000ccc00000ffffffff00ff00ffffffffff00ff00ff333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc
  | 5, 13 => 0xffffffffffffffff33333333333333333333333333333333000000000000000033333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff000000000000ffffffff00ff00fffffffffff0f0c000f0f0c000f0f0c000f0f0c000f0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff0000
  | 5, 14 => 0xffffffffffffffff0000ffff0000ffff0f0fffff0f0fffff0000000000000000ffffffff0f0f0000ffffffff0f0f0000ffffffff00000000ffffffffffffffffeeee0000aaaa0000eeee0000aaaa0000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff00000000ff00ff0000000000ff00ff00
  | 5, 15 => 0xfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccfcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f0f0f0fffffffff0f00000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ff00ff00c000c000ff00ff00c000c00000ff00ff00ff00ff33ff33ff33ff33ffccc0ccc0cc00cc00ccc0ccc0cc00cc00
  | 6, 0 => 0xf000f000f000f000f000f000f000f00ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 6, 1 => 0xfcfcfcfcccccccccfcfcfcfcccccccccff00f000ff00f000ff00f000ff00f000ffffffffffffffffffffffffff00ff00ff00000000000000ff000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffccfff0fff0fff0fff0ff00ff00ff00ff00
  | 6, 2 => 0xffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcfffff0f0ffff0000fffff0f0ffff0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffccccffffffffffffcccc
  | 6, 3 => 0xffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffcccc
  | 6, 4 => 0xcccccccc000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 6, 5 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00fffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400f0380d4030020280b4030020040b400c0202800401c0902004401c0601404400c02004004
  | 5, 0, 0 => 0x70700103827501c030442005026600007094110900b50000708c120382250000708411080145000100441f0380d50001e068110280e50001d070010380b500c1a008060040b60000700c0606c0b50001a0440a038195000180440a03817500007044090200b5000070580e05414501c03008130480b60000700c11004005
  | 5, 0, 1 => 0x700c010383150001a0240103830500007070160380b50001d0242f0040b5000100442e0380d50b007044200501760001a04420038195000070b40a0381750002c0681102819500003044060ac0b50001d00c0103814500010044010380d50002a0240f0380d50001a0a4010380b50000700c06004225000100440a0a00d5
  | 5, 0, 2 => 0x1a0280e0fc195000070f80a0383150003d084110280b50000700c160381450001a0443c0381950001a0440e0ec19501c1c0442402c3660000700c060e804500007044060e40b50003800c020040b500007044370d8355000070d00a038175000330681102819500007030110040b5000070c8160540b50000700c11028005
  | 5, 0, 3 => 0x700c091180450b0070442402c17600007030110280b500007024450140450001a1100a0381950002c00c020041450000700c430d835501c03008060480b60001d00c060040b50002c070020040b5000100440a0380d501c03044200503660004202401038415000070401102836500010044400380d50001d08c120380b5
  | 5, 0, 4 => 0x3044090ac4c5000100280e0fc0d50000707001038225000100440e0ec0d50001a04401038195000110280e12c195000070700f0380b50004a040110280e5000110280e1240d50000702412038305000071200a0381750000711c0a03804500010044200380d50000700c320580b50003800c020280b50002c040110280d5
  | 5, 0, 5 => 0x101580a0380d5000070242f0042250003d00c11028365000071540a0385450005300c0f0380d500007044060140b500007084110281950001d00c01038525068020242f0040b600007070500380b500003044061440b5000071400e13c0b50000700c4e03c0b5000070244d0384150004208c010380b50000700c0f038145
  | 5, 0, 6 => 0x715c0a038275
  | 6, 0, 0 => 0x580680a0383f02d80014c031580a0380d60000700c230040e08980001c340240a0384160001d00c110280e05180001c5f08c0a0380460002a178090280e0358000685d0240a0385c60000700c5b0240a01180001c030040e0885a60000700c111640a02d80001c110040e13c0b60004a0a8110240a03980001c03044060ec0b60001a0a4110280e02d8001601a0443c0380b6
  | 6, 0, 1 => 0x1c110800e034411a1c0001c1119c200380b600003044091145102d80019807070110280e60006501c030440103980019007070110383b60002c01c030240108980001c10044010380b60002c01c5f0240a0118000e00700c110040b600007070110040e02d80001c1c0440a0386360002a044091880e03580001c341840a0384160000700c060283f02d80001c03024600380b6
  | 6, 0, 2 => 0x70440a03815065800190070700a0383f60002c01c1c0446f02d80001c030440a1b81460000700c110240a1b5800044090280e1b041600007084110246b02d8000a8110240e0ec0d60001a008230040e02d80001c030244d0380b60001a044090280e17180001c030383b0fc1460000700c160386a02d80001c030441f03814600007070110480e02d80000c110240e1a40b6
  | 6, 0, 3 => 0x700c110247b1e980000c5e1e40a0380d6000071e0110280e02d80001c77070010380b60000717c090800e0118001d80717c090280e600018044090383b10580001c090580e0540b600007070111d40e02d80004474028510380b600007070111cc0e02d8000a8090280e0fc0d60001c044720280e05180014c100440a0380d60007101c210442002d80001c700280e13c0b6
  | 6, 0, 4 => 0x3044510383520d80001c030440a0a014600007044060041502d8002080700c110281460008101c030440a05180000c111e4620380d6000072007f0240a02d80001c7e044090040b60007d074030240102d80001c0304401038196000070440a0381505180001c21044090287c60002c01c1c0440a051800060090280e0fc4160006501c031c00a0398000001a0440a038195
  | 6, 0, 5 => 0x722c110247b02d8001900700c110180a60000700c112280102d80700c1c0440a02c367000641601a0440a03980001c03044091180b600007070112240e20d80001c1c0d00a0380b600003220090280e02d80001c3e08c0a0382260000700c870280e01180001c860440a038176000110280e13c8502d80001c032100a03814600007044091140502d80001c3e0280e0885a6
  | 6, 0, 6 => 0x7040110b80e02d800040110280e2140b60000700c110040e05180001c1c0448f0380b60000700c110280e14980001c031fc090288e600003044721bc0e05180001c032340f0380b600007070110900e051800040110240a0380d60000700c112300e0518000b0070f80902822600007044230800e089800068110240a0383060001c0440a0388502d80001c03044200d8356
  | 6, 0, 7 => 0x1c03044230040b0d9c0001c3408c0a03841600007070020040e02d80001c03044920283660000700c110480e0518000a8110280e0343560000700c110280e0c580001c111540a03814600071074030040e02d80001c03044062440b601c03008090040b0d9c00068112400a0380b600007044200381405d800194030440a03885600007070110800e05180700c110180102c0d7
  | 6, 0, 8 => 0x2c01c1c0440102d80001c1111c0a0380b6000070f8090800e08980001c03044750381460000700c970040e08980001c03044730381460002c01c030244302d8000b0070d009028416000070240e2581502d800060110280e1043560000700c112540e05180001c1c2500e0fc0b60005300c1107c0e0358000b00700c111bc1460001a044091ac0e17180024c1a024010380b6
  | 6, 0, 9 => 0x70440a2780e02d80001c030440a0389d60000700c110189c02d800070701c80a0380b60000326c0a038040d58000701126c0a0380b60002c068110240a17180700c110180a02c417000070700a0389a02d80001c110800e050416000030440a0388506580001c9904420038146000070440a0e40e05180001c210440a2600b6000030245103c0e02d8000681108c0a0385c6
  | 6, 0, 10 => 0x2c01c090581502d80007403024010380b600058068440280e02d8002941126c0a0380b6000070440a2904f02d80001c030d00a0381460005300c110282803580001c34024200384160001a174230280e02d80028c18044090284160000700ca22840a02d80001c1c044a00380b6000530440a0381503580001c110240e27c0b600003024160388502d80001c230580e0540b6
  | 6, 0, 11 => 0x7070110280b0d980007403024120380b60000700c1123c0e05180001c1c0440a2900b600003044060048502d80001c1c044a90280b60000700c110280e2a1803068020040e02c3570000700c0f0380d0d580001c5f0240e0ec0460000700c110b80e05180029c1a0440a038146000030440a038850518000b007070700280b601c03008090bc0102dc0001ca60440a038176
  | 6, 0, 12 => 0x700c940383f05180000c112700e2b435600007024120384101180001c112b00e054146000070f8970280e0898710b0070442002c4170000700c020040e05180001c1c2ac0a0380b60b0070442002c411a1c07070020280e02c04700007044090280e2a980001c1c044a10280b60002c01c110281505180014c03044010380d60000700c091141b02d80006811024200385c6
  | 6, 0, 13 => 0x700c112c4360d580000c111880e0343560002c01c030440105180001c092c00e0540b600007070110280e171800040110280e02c0d600c1a008091140102dc0001c1c2bc0a0380b60000700c110ec360d58000b01c0440a2140b600007070112b80a02d80001c1c1c0200380b6000070841108c2002d80000c5e0280e034356000070706f0383f02d80001c1c1c0240380b6
  | 6, 0, 14 => 0x72e0110280e05180001c1c0280e0fc146000031c0720280e05180000c1126c0a03814600007040110280e03580001c030280e2681460000700c0a0fc360d580001c092dc160540b600007070112d80e02d80001c110800e0541460000708cb50383f02d80001c0303c0e02c3560000707011028b402d80001c1c0440e0ec146000072cc110280e05d80001c031fcb20280b6
  | 6, 0, 15 => 0x1c044200388502d80001c1c044be0380b600007024162f41502d80700c020280e0505470001c044240388502d80001c03044a11bc0b6000070705d0280e02d80001cbc070010380b600042044090280e10580001c11028bb0381460000700c112800e05180001c10044400380b600007070ba0280e01180001c09028050380460006401c030240f03980001c03044062e40b6
  | 6, 1, 0 => 0x2c070110080a02d8000cc1a044090285c6000c401c030440a0d980001c0330c090280e60002c01c031c00a05180001cc20440a03814600003044c10280e02d80001c110280e13c0b60000700c01038220d58001601a0440a038196000c000c090040e02d80001c5f0280e010356000070f8090383b089807084110240a0d841700003210091440e02d8030240f2fc0e02c0d7
  | 6, 1, 1 => 0x1d00c230040e02d8000e00700c110280b60000700c112840a0518001c40700c160380b600007328110280e02d80001c030440a050366000c900c0903c0e03580001c11024200d8416000030080a038c80d580001c5f024c703804600007070010380b01180014c030442e0380d60000707011028c602d80001c11028bd0541460000700c112a40a05180001c1108cc50380b6
  | 6, 1, 2 => 0x700c112b80a05180001c031c0200381460000700c091140108980001c1c0440e3340b60b00700c110280b05dc000b01d00c090040b60000700c6f0383f0518000f41a0440a0380b600007294110280e02d80001c340240e0ec41600011330090280e03580019007070111bc0e60006501c030440a03980001c100440a0380b60000732c110280e05180001c032ac0a038146
  | 6, 1, 3 => 0x700c010381415180001c21358090280b600003354090040e02d80001cd40240a0384160000704423028d302d800068110240e0ec5c6000070d0093480e10580034403044090280e60000700c110040b34180001c0333c0a0380b600007070010383f02d80001c030440a2d014600003044091142b02d80001c032bc0a0381460002c00c110288505180001c5f3380a038046
  | 6, 1, 4 => 0x700c112f80e05180001c03370db0280b6000070f80a038220d580001c1c368010380b600003040110280e03580001c110180a0540b60000700c5d0280e051807074030040e02c3570000700c093640f02d80001cbc00c01038146000d801c030240103980001c21044d70280b6000071f8110240a02d80001c030440a0381960001a0240a0383f1718000a8110241f0380d6
  | 6, 1, 5 => 0xe0070112700e02d80037c1d00c010380b60001d0f8230280e02d80001c030440a318146000070440e0ec1505180001c2108c0a0fc0b600007378090040e02d8000b003044020281460002a0440a0386a03580001c03044062240b60000717c093740e01180001c03024160380b6000070445f0280e05180001c1c1c00e0ec0b6000070841108c3b02d80000c110800e214146
  | 6, 1, 6 => 0x70d00a038410d580001c110242034c0b6000180440a0386a10580001c03210e30280b6000070240a038e201180001c0a0383f0541460000700c1104c2002d8000780700c110280e600082190070701102980001ce1044a10280b600007070111ac0e02d8001601a044010380b61c40700c110800b0d9c0001c030440a038146000580440a0384b02d80001c030040e050046
  | 6, 1, 7 => 0x110240a038e702d80001c1c044e60380b60001a0440a0385c0d58000700a0383f2140b60006401c1c0440103980001c031c0a10280b600007394110240a0d98000b0070440a13c0b60001c0440e0ec8502d80001c03044060480b60002a044090282803580001cc21c00a0380b60b007044230800b105c0001c1c094110280b600007390030040e02d8000741108c200380b6
  | 6, 1, 8 => 0x72f0090bc0102d80001c1c044ac0380b6000070580e0540b0d580004409144390388360000700c11024e820d81a0440a0380d104687000650b00700c110298000b007040110280b6000072f03e0280e051800360070f8090280e60001d00c970040e02d80700c020240a0d804700007084090803f02d8000a811024010380d60002c01c1c0440a02d80001c030040e0fc146
  | 6, 1, 9 => 0x6401c090580e05580000c560280e0343560000700c700383b05180001c030240e2580b600007044200384f02d80001c03044093b03660000700c110243a13180001ceb0580e0540b60000700cda0040e05180001c1c0440e3a80b600018044090040e1058003a41c0080a0380b600007044240384f02d80001c030440a0d86860001a044d70280e17180001c1c044450040b6
  | 6, 1, 10 => 0x1c030442f0040b0d5c0001c030a4010380b600000040110280e03540001c110800e02c17600007070110800e02d80001c110280e3c01460006401c780440a03980001c110900e02c17600007070110900e02d80001c1c1c0ef0380b60006401c1c1c00a039800190070841108c0a60005301c030440a0d980001c11024ee0380b60000700c112840a3b582c01c030442002c147
  | 6, 1, 11 => 0x2c01c030440a06580014c030440a0380d60000700c11004f302d8001c42c00c020040b600018044091d40e10580001c0308c160380b60000700c11004f202d80001c030446b03814600007070110280e3c580001c11024450e40b6000073903e0280e02d8001940700c110800e600003044060288502d80001c10044200380b60001a174d70280e02d800380030449c038146
  | 6, 1, 12 => 0x110240a3e40e03580001cf800c090040b60001c044f70280e02d8001901c0440a03885600007070110280e3d980001c210442002c3560000700c0f0386a02d8000b00700c090580b60000708411024f502d80001c03008060040b6000030440e0ec85051800040110280e0343560000700c091143a011807044200380d1043570001d00c090040e089800068110280e170f46
  | 6, 1, 13 => 0x7070111bc0e05180001c03044ff038fe60000700c110800e06580001c0903c0e0540b6000180d0090280e1058000b00700c110281460005801c210440a02d800190070841102420600007084113f40a02d80001c03024010d8046000033f0110280e0358000743e25c0a0380b60000707011028bd02d80000c0a0383f21414600007024fb0381502d80001c09028fa038416
  | 6, 1, 14 => 0x7070114180e02d80001c33070110280b60000700c11038ea0518003a4030080a0381460000724c090480e02d80001c114140a0380b60000700c111140105180001c030040e1a822600104044090280e02d80001d030440a0380b60000700c112b00e05180001c5f0280e1a8046000030440a0390203580001d010446f0380b60000700c0903c2802d80001c1c0280e4000b6
  | 6, 1, 15 => 0x2a0450b0280e03580001c110280e1240b601c1a044090bc0102dc000710a0440a0380b60000700c092dc1602d80001d010440a03814600007070114240e02d80001c030442003814600007024010381508980001c031200a0381460000700c110900e05180001c031c0ef0381460000700c090390802d80001c03024b00380b600007084110250702d80001c2a0440a038146
  | 6, 2, 0 => 0x64074030240103980001cbc08c120380b60000717c090040e01180001cf80f8090280b6000070440e0ec4f02d80001c03024162f40b600007070111880e02d80700c110243702c3670000700c090040e0c180001d0e0240103841600007434110800e02d80001c11024204300b601c03044230800b0d9c00074030040e02c356000070705e0280e02d8000743e0240a038226
  | 6, 2, 1 => 0x6501c030440e0ed80001d110440902841600007040110383b02d80001c1c440110280b601c03008120380b0d5c0001c1c0443c0380b60000700c11028bd05180001c1c0440e0ec0b600007070110280e0898000b007070110800b6000070280e0fc4f02d8000a8110250f0380d60002c01c1c0442402d80001c11028150d83560001c0440a1440e02d80001c030240e244226
  | 6, 2, 2 => 0x7070110040e05180001c3300c110281460000700c11004360d580001c03045160388360006501c030280e0fd80001c100280e0fc0b60000700c0a4540e05180001c090280e4502260000700c0a0390005180001c090e41b0388360002c14c030440a03580000c42024010380b6000070700a0383f02d80001c3e0280e1a822600007025130391202d80007403024450040b6
  | 6, 2, 3 => 0x71060110280e1058001081108c0a0380b60005300c110800e03580001c3e0240a038306000180440a038411a180001c21044090480b600007330090280e01180001c340280e1a841600003428110280e05180001c1c1c06f0380b60000700c114240e05180700c02024450480b7000072f0030180102d80000c0903c0e2140b60000700c114180e0518001c42a0440a0380d6
  | 6, 2, 4 => 0x700c110240e46980000c090040e2142260000700c0a0383f0658004640700c110283560005f0240a0388501180001c0304462038146000070f8090040e08980001c110242003830600058068110280e02d80001c030180102c04600003008094600e02d80001c111bc0e0541460000700c1145c0e02d80001c030443c0381960000700c5e0280e05180001c030440e0ec196
  | 6, 2, 5 => 0x700d100440a05180001c030440a0391d60000700c110383b051800070111bc0e2140b600007044090dc0b0d98000b00700c110801460000700c090040e47180000c1102851038146000070f8090480e08980046c18044090280e60006401c110280e13d80001c2a044090283660001a044090280e06580001c1c1c00a0381460001a0440a0386a17180001c09080fa038416
  | 6, 2, 6 => 0x30440a214360d580001c03018010fc0b601c030440900436105c000a8110240a0380d60000700c0a0383f05180001c34024010384160006401c100440a03980001c030240a0392060001d00c110280e1498000684408c0a0380b600007070110391f02d80001c03044590040b600007070113bc0e02d80019007070110280e600007044090800b47980001c160386a0540b6
  | 6, 2, 7 => 0xc9070110280e0358000b007070110ec0b60001a044090040e17180001c111d00a0380b60000700c1102524039800060110240a038416000110240a03923035800044090280e12c5c600007070210440a02d80001c84024390380b600007070111140a02d800070110280e21414600007070110389102d8004881a044090280e600007070110280e48580001c031c00a038f66
  | 6, 2, 8 => 0x4a14c030440a0398000452a0240a0384160002c01c1c0283f02d80001c03045290040b600003044094a00e02d80001c0304479028366000070d0091d40e10580000c110b80e034356000070701149c0e02d80001c031c06f03814600007070110392602d80026c5f0240a0380460000700c11024011b5800060111840a0384160000700cda0180102d80001c1c045250380b6
  | 6, 2, 9 => 0x3d00c110280e03580001c1c0281b0380b60006401c030241603980001c090280e4b80b60007101c0303c0e02d80000c114b40a0381460000700ceb0580e02d80000c020040e0343560012c00c110280e05180001c114ac0e13c0b600007070700040e02d80001c21044230040b600007084110806a02d80700c1a044060040b70000700c160380b0d58000f8090280e214226
  | 6, 2, 10 => 0x340240a038851058004d00208c0a0380b600007070200383f02d80001c1c0900e0fc0b600007044094cc0e10580000c111bc0e21414601c03008010380b4c9c0001c03008060280b60000700c090393102d80001c1c0452b0380b6000110240a4c00e10580001c1c044dd0380b60000700c111bc0e48580001c1102439038ad600007044010381505180000c9b4bc0a038046
  | 6, 2, 11 => 0x700c11024620d980001c101580a0380b6000580b01a0440a02d800070110040e2140b60007101c030040e089807008090480e02c4170000700c110280e4d58001c40717c0a0380460001a044230280e0658001900700c110180160000700c5e0240a0d980001c1c044940380b600007070440280e02d80001c030440e47c1460000700c113bc0e05180014c030440e0ec0d6
  | 6, 2, 12 => 0x700c110392605180001c1c4e80a0380b60000700c110183a02d8000a81108c0a0380d60002c01c030443b05180001c03024fb0380b60000700c210440a05180001c0304445028146000071c00a0381505180001c1c045390380b60001a0440a0380b06580001c034e00a0385460001c060110280e02d80001c03045374d80b60000700c110389105180014c030280e0fc0d6
  | 6, 2, 13 => 0x700c110182002d80001c1c045360380b60001c1c00a0388502d8000841108c0a2140b60002c0a8110240a0358001601a044200380b60002c01c030283f05180002416038152140b60006501c1c0440a03980001c030240f0380b60000700c114f07b02d80001c110280e0549d60013b060110280e1058001902c01c1c0440a60001d00c010386a02d80001c1a0440a038196
  | 6, 2, 14 => 0x1c03044060040b105c000b018044090284160000700c0a06c0e05180001d41044240380b60000700c115000a0d58000440a03815214146000074fc090280e10580001c1c0440e3d40b60001d024010381502d80001c1c4f80a0380b600003044090280e4f580001c031100a0381960b007070110280b05dc0001c031c00103814600007084110280b1a18000601108c0a038416
  | 6, 2, 15 => 0x717d2f0280e01180001d460240a0380b60007101c3e0280e0898000a811024200380d601c03008095141202dc0000c11145440388360000700c200383f05180001d43044230280b60006401c1c0442003980001c0302401038226000070446f0384f02d80001c5f0240a0380460006401c1c0442403980001c03044dd03814600007070110394202d80001c21044090285c6
  | 6, 3, 0 => 0x21044090808502d8001940700c111bc0e6000070240a039491058000741c0440a0380b60000700c0910c0b0d980700c10044010380b7000070845d0240a02d80000c110040e2141460000700c560280e051800074030240e2440b600007070110280e06580001c030449403814600003045480280e03580001c0302412038226000071dc570280e02d80000c090280e51c0b6
  | 6, 3, 1 => 0x7070110394c02d80001c1c0383b0fc0b6000070701107c0e02d80001c03044130040b6000580cc1a0440a02d80001c034e80a0381460007101c340280e1058000b007044090dc0b6000070d00a038411a180001d4b044090800b60000700c114e40e05180001c1108cb50380b600003060110280e05180001c110280e13c14600018044090800e1058005281a0440a0385c6
  | 6, 3, 2 => 0x11b01c340240a03982c01c030440a05017700003024010395102d800068110280e5400b60000753c110240a03980000c1a0440a0381960000700c1104c1202d80001c0304536038146000031c00a038850518000a8111e40a0380d6000030440a5380e03580001c03044a15340b601c03044090bcb902dc0001c1c0440a1b80b6000070f8092f80e08980001c100440a038146
  | 6, 3, 3 => 0x7024010140e01180001c03045535480b601c03008010380b051c0001c030440a0502660002a0448d0280e03580001c030440e5081460002c0f4030440a02d80001c0308c0f0380b6000070f8090280e08980001c1c0b40a0380b60001a0440a0380d1a1800044090813003841600007070110280e09d80001c030440e3d414600071068110280e17180001c034f80a038146
  | 6, 3, 4 => 0x811940700c110298001601a0440e0ec0b600007070840280e02d800194070440a03815600007070110282802d8000b00700c0903c0b600007438230040e02d80020807070110280b60000700d550240a0d9807068230040e02c0470007101c160381502d80001d540440a038416
  | 7, 0, 0 => 0x2c04409028152140b70000704409004bd0540b70000700c21044090800b700003044091440e0ec0b700003044090282b0380b70007101c030440a0a00b700003045580280e2140b700007044092b80a0540b7000821c40700c110280b70000700c1155c0e0ec3570000700c112a4090040b7000c90a8110240a0380d70000700c11024450800b70000001c030446f0381460001d00c110240a0380b70000700d560440a0380b7
  | 7, 0, 1 => 0xc1a044020280e02c3580000700c230800e0fc0b70000001c340240a0384160000700c110255e0380b70002c01c030240a06c0b70004a01c030440a0383570006401c03574110280e70007101c032100a0380b70005301c110280e0540b70006401c03044095700a70002c01ca60440902841700007070110286f0380b70015b01c03044200380b70000700c091880e0fc0b70000700c11028bd02c35700007568090280e5640b7
  | 7, 0, 2 => 0x700c113dc0a0383570000700c4408c0a0380b70000700c110240a5840b70000700c113ac0a2f40b70000700c110240a0d84170002c01c03044093740b70000700c11025600380b70006401c030440a5100e70000700c110295f1a80b70000700c11024a10040b700003008090040e2140b7000c900c11024200380d70000700c110240e0ec2270000700cba0280e1a80470000700c110240102c36700007044090280e0545c7
  | 7, 0, 3 => 0x700c092d40e0fc0b70000001c1c044010380b60006401c03590110240a7000030240a1440e0fc0b70000700c110240e58c0b70000700c110240a5880b70000700d570280e0fc3570006401c030440a0389870000700d10044090ec0b70000700c113fc0a0381470000700c5d0280e1a80b70000704409028b40540b701c03008090040e02c04800007070110280e02c0d70000700c1108c940380b7000072f0030040e1a80b7
  | 7, 0, 4 => 0x700c115a1520380b70016700c110240a0380b70000700c090280e0fc2270002c01c03024200fc0b70012201c03044090280e70000700d6636c0e0ec0b700003024940383f2140b70000700c110240a03814700003044230040e2140b700003044200386a2140b70013b00c180440a0380b701c03044091140102c4180006401c0304409028bd70000700d3e0280e5940b70000700c112f80e1a80b700011024ac038152140b7
  | 7, 0, 5 => 0x2c01c03044092500b70000700d100240a0fc0b70007101c030440a0386370007100c111c86f0380b7000075b403044090280b700007044095b00e0540b70007101c1c044240380b70006401c03044790280e70000700c11024060040b70016b00c020240a0380b7000075a811024200380b70000700c110040e02c6870000700c110240a02d6970000700c110080a0381470000700c110241f0380b7000070445f0280e1a80b7
  | 7, 0, 6 => 0x641c40700c110383b70002c00c11024012140b7000070440e0ec6a0540b700007174090280e0540b701c0300809004120380b8000072f0090040e0540b7000a701c21044090280b70000700c11024ae0040b70000700c1108d390380b700000068110240a0385c60000700c110240e5b80b70002c01c03288090280b70007101c1c044200380b7000030601108c0a0380b70000700c110240a1b80b7000072e8090280e054047
  | 7, 0, 7 => 0x729811024200384170000700c110383b0343570017201c11024200380b70007101c03044120380b70001102420038152140b70000700c11024010385c70000700d3f0240a0380b70000700c010386a02c04700007044092f80e0540b70000700c11025710380b70005301c03044010380b7000711980700c110280e70000700c11025700380b70000700c110286a3180b7000070cc030440a02c3570000700c110256f0040b7
  | 7, 0, 8 => 0x710b00700c111bc0b70006401c030448d0280e70000700c02025360380b7000640b00700c1108c0a70011901c03044090280b7000070280e1a83f0540b7000030440a038855d40b70002c01c03044094e40b70000700c11024012d00b70002c00c18044090280b7000070701108c0a0380b7000bc0743e0240a0380b70000700c090801b0380b7001741902c01c030440a700007298030440a0381470000700c1102573038837
  | 7, 0, 9 => 0x700c110257a0040b7000075e41108d390380b70000704409028153180b70000700d78024010380b70000001c1c1c00a0380b60000001c21044230280b60007100c111c80a0381470000700c0a0383f0343570000700c11024c50380b70000700c11025770280b70000001c090580e0540b60000700c111bc0e5940b70006401c3300c110240a700007045760280e0540b70006401c03044970280e7000641c40700c0a0383f7
  | 7, 0, 10 => 0x700c110240e5fc0b70007101c03044750380b70000700c110240a02c4c70000700cba024010380470000700c115f80a0380b70002c01c1c044090280b70000700c110240a0397d70017c01c110280e0540b700007024010381502c0470007101c03044730380b70000700c5e0280e02c3570000700c090040e02d7b70000700c11025450280b70000700c1108d360380b70000700c1155c0a038147000c900c111e40a0380d7
  | 7, 0, 11 => 0x700d850280e6100b70000001c110280e0541460000700d660440a0381470000700c1160d520380b70000700c110240a02d82700007044610280e0540b70000700c111880e02c3570006501c030440a0380b70000700c1108c0e3d40b70000700c11028b402d817000072f0030240e2440b7000a75281a0440a0380b70000700c5d024010380b70014a00c110280e2140b700007045805480e0540b701c1a044090040e02c418
  | 7, 0, 12 => 0x7101c110800e02c4170000700c0a06d440380b70000700c090280e5240b70000700c110280e6200b7000070452f0280e0540b70000704409029870540b7000070445f024010380b700007044200380b1046870007101c99044200380b70002c01c03044094d80b70007101c11028390380b7000072f01c0440a0380b70006401c03178090280e70000700d860440a0380b70000700c840240a0380b70000700c110f80a038147
  | 7, 0, 13 => 0x6401c03044091880e70000700c110280e02d8d700007068110280e2600b7000110240a2f4152140b70000700c110240e6300b7000c900c112340a0380d70000306011024200380b70000700c110242f0040b7000030440a1440e02c3570000700c110280e5941470000700c010386a0fc0b7001741900700c110800e700003044a90240a2140b70000700c1162d8a0380b7000710b00700c1102814700007044092b00e6240b7
  | 7, 0, 14 => 0x7070112240a0380b70000700c110286e5940b70000700c11024013180b700003044092840a2140b7000070701136c0a0380b7000072f03e0280e1a80b701c03024010380b0340480000700c110280e08835700003044090288502c3670002c01c030442002c357000c401c030440a0380d70006401c03044230800e70000763c110240a038417000c000c110240a0380b70002c01c03044093d40b70000700c110258e0380b7
  | 7, 0, 15 => 0x7101c030448903883700000070110280e2140b60007101c030d00a0380b70000700c113ac0e0ec0b70006400c110240a1440e70000700c090040e104047000072cc030440a0381470000700c110240a0386370000700c096440e0fc0b70000700c090389102c0470000700d90044090280b70000700d100440a02c3570000707011024240380b7000072f0090280e4500b7000e900c02025360380b70000700c110286f038147
  | 7, 1, 0 => 0x1c03044010381460011b01c11024200380b70000700cda0040e1a80b7000640b00700c110242070000700c110240e6480b70002c01c03044fd0280b700007024010383f0540b70000700c11184010380b70000700c1108c6f0380b70004a32403044090280e700007070110280e02c04700071044720280e0540b70000700c110280e0500d70000700c1108c0a03819700007044090800e0344170000707011024200380b7
  | 7, 1, 1 => 0x707011028010380b7000a71c41a0440a0380b70000001c21044090800b60000700c114bc010380b70001d00c1108c0a0380b70007100c110280e2140b70006401c03440110240a70000700c11024120380b70002c01c03044920280b70000700c110240a34c0b7000c900c5e0240a0380d70000700c1154c090280b7000030440a0388502c6870000700c11028b464c0b70006601c03044090280e7000580b00700c110280b7
  | 7, 1, 2 => 0x700c110280e02d9a70007101c03044200381470000700d990240a0380b700007660030440a0380b70000700c110280e02c1970006401c03598db0280e70019700c110240a0380b70005300c110240a0380d70007101c030448f0380b70002c00c11028856580b70000700d95024010380b70b00700c1108c0a02c41800003044092b80a2140b70000700c116500e0ec0b70000700c1135c0e0ec0b70000700ceb0280e0fc0b7
  | 7, 1, 3 => 0x700c110240a02d9d70002c07403044090280b700007368090040e0540b7000076701108c0a0380b7000710b0070440a0540b70000700c110259b0380b7000a7068110240a0385c7000075281108c0a0380b700003044090280e2145c7000e901c1c0440a0380b70005301c030442e0380b70002c01c1a044230280b70005300c110280e2140b70000700c110280e02d8170002c01c03044091bc0b7000c900c11024620380d7
  | 7, 1, 4 => 0x700c11029a11a80b700003044090280e6800b70007101c03008010380b70006401c110280e1a81570000700c11024750380b70000700c11024450ec0b70000700c11024730380b70000304409081300380b70006401c030440967c0e7000075041c0440a0380b70000700cd70280e0fc0b70000700c11560ae0280b700007044eb0280e6780b70000304409028b42140b7000e000c112700e1a80b7000070440a038155940b7
  | 7, 1, 5 => 0x700c110280e6900b70000700c09038910fc0b70000700c700240a0380b70000700c11184750380b70000700c230383b0fc0b70002c01c030440941c0b70000700c1108c1f0380b700003008090040e02c0d7000821900700c110286a70015b01c030440e0ec0b70000700c110243a039a370007100c111c8010380b70000700c111ac0e1a80b70000700c1108c0a038147001a201c03044090280b70000700c21044090ec0b7
  | 7, 1, 6 => 0xe001c030241b0380b70000001c031c00a03814600007070110280e0fc0b70000704409028390380b70000700c091140a0fc0b7000072f03e024010380b70000700d540440a0380b70005801c03044200380b7000032e8090280e2140470007101c032500e0fc0b7001a701c03044090280b700007044cc0240a0380b70017401c03045a60280e70000700c11025a50380b70007101c112b00e0540b7000c900c110240e0ec0d7
  | 7, 1, 7 => 0x7070110280e02c8370000700c116a80a0380b70000700c093740e02c0470001d00c3e0240a0380b7000a70685d0240a0380b70000700c110280e02c1470000700c110280e6a40b7000030440e0ec6a2140b70015b01c030280e0fc0b70002c01c030440902814700003174090280e2140b7000e0044092700e0540b7000bc00c090040e2140b7000070240a0580e0540b70000700c210240a0fc0b70000700c11025a80380b7
  | 7, 1, 8 => 0x76bc110240a0380b7000821900704409028157000072f03e024120380b70000700c09039260fc0b70000700c090283a0380470000700dae0280e0fc0b700007044091ac0e0540b700007045ad0240a03841700003044d50240a0380b70000700c110240e6b00b70000304420038856580b700003044092f80e2140b7000c900c090280e0fc0d70000700c11025ab0380b70002c01c030243b0fc0b70002c01c030440907c0b7
  | 7, 1, 9 => 0x72f0030440a0381470006401c03044010386a7000d801c03044090280e70007101c110800e0540b70007101c1c0440e0ec0b70000700cda0240e2440b70000700c110040e5940b70000700c110280e6c40b70000700c11080b41a80b70001117c090280e2140b70000700c110280e050547000e000c840249c0380b7000070681108c200380b7001b001c1c0440a0380b70000700c110280e64c0b7000710b00700c110040b7
  | 7, 1, 10 => 0x7298110240e0ec4170017401c110280e0540b7000110240e0ec152140b700007044010381502c3570000700db4044090280b70b00700c110242002c4180007101c030280e2680b700007070da0440a0380b7000030240a1441b0380b70000700c340240a0380b70000700c11025b30380b70001d00c11024200380b70000700c090280e6c80b70000700c110280e13c0b7000030280e1a83f2140b701c1d00c110280e02c358
  | 7, 1, 11 => 0x7045b70280e0540b700007044eb0040e0540b700007044230280e0540b70000700c09250010380b70000700c11025b60380b7001742080700c110280b70000304409145520380b70007101cb80440a0380b700003024010388502c0470007101c1c0280e0fc0b7000070f8090280e1040470007100c701c80a0380b70000700c0906c0e0ec0b70000700db50440a0380b70007100c1126c0a0380b70000700c341840a0380b7
  | 7, 1, 12 => 0x700c11005bc0380b70000700c1108c0a0a00b70000700c11025bb039ba700007378110240a0380b700007070111c80a0380b70008201c03044230280b70000700c110280e02c1770007101c03044a00380b70000007403024010380b60000700c1c0440a0380b70000700c112240a0381470000700c110242e0380b700003045805480e2140b70000700c11025b90380b70000700c090280e6e00470000700c1136c0a038147
  | 7, 1, 13 => 0x7044090800e1040470000700d661c00a0380b7000df074030440a0380b70000700c11114011a80b700007298090280e0fc4170000700c8408c0a0380b70000700c11024200381470000700c100440a0380b70000000c110280e2141460000700c112b00e1a80b70006401c030440a038357000090280e0fc152140b700003044610280e2140b70000700c110248f0380b70000700c116f40e0ec0b70006401c1102401038157
  | 7, 1, 14 => 0x700c1108d8e0380b7000710b00700c700280b70007101cc20440a0380b70000700dc20240e0ec0b700003044090280e1b00b70000700c110240e7040b70006401c03044eb0280e70000700c093740e0fc0b70000700c117000a0380b7000030452f0280e2140b70000700c11038ea1a80b70000700c115600a0380b70000700c116fc0e6f80b70000700c110280e050047000e900c020280e1a80b7000821900700c11024017
  | 7, 1, 15 => 0x7101c11028bd0540b7000075e41c0440a0380b700007084110240a0800b70000700c110389102c3570017401c03044010380b700007390030440a0380b70007101c03044a90280b70002c01c03210090280b701c030440a0380d104358000070a8110280e1a80b70000700c110240a7140b70000700dc40440a0380b70000700c700280e5940b70000700c110240a70c0b70000700c110280103814701c03044010380b034358
  | 7, 2, 0 => 0x704409038ea0540b70007101c03044a10280b70000700c02024120380b7001741900700c110383b70000304409029730380d70007101c030440a02c3670000700c092500e0fc0b7000e9008090280e0540b70000700c111140a02c3570000700c116dc010380b70000704409114010540b70006401c03044d70280e7000e901c030440a03814700007044092b00e0540b7000032e89b0240a03804700007044090800e02dc67
  | 7, 2, 1 => 0x700c115480e72c0b7000c900c110280e0343570002c01c030443b02c3570007101ccb0440a0380b70006401c03044090389170007101c032ac0a0380b70006401c03044230383b700003024010383f2140b70000700c11025ca0380b71c40700c020280e02c0480000700c11025c90380b700007044090800e4980b70000700c090040e7200b7001c701c1c0440a0380b70000700c210440a02c35700003060110240e0ec0b7
  | 7, 2, 2 => 0x7070110240e0ec0b70000700d9508c010380b70006401c03084110240a700003060090280e0fc0b70000700c11025450800b70000700c110280e73c0b7001ce01c030440a0380b7001741900700c0a0383f7000bc0f8090280e2140b70006401c03044091140a7001cd00c110249c0380b70000700c110280e7300b70000700c110392602c3570000700c1108c120380b70001126c5f0240a0380b700c020240a0380b034048
  | 7, 2, 3 => 0x1741900700c1167c0e70008201c03044090800b70007101c031c0200380b7000075e41108c010380b7000070cc1a044230280b70000700c110240e7440b7000640b00700c110243b70002c01c030283f02c3570000700dd00240a0380b70000700c110280e0fc1470007101c031bc0e0fc0b70006401c0308c0a0383f70000700c094e40e0fc0b700007044090800e0540b70000700c11025400280b70006456c0700c110280e7
  | 7, 2, 4 => 0x700c84024200380b70001d00c1125c0a0380b70002c01ce1044090280b70000700c110280e05083700003368090040e2140b70000700c110280e5400b7001d401c030440a0380b7000710b0030440a2140b70000700c110240a02dd3701c03044091140102c0d80002c01c03044090480b70006401c03044090392670000700c090280e2680b70000700c11024200a00b70007101c03044ae0280b700003044090280e7480b7
  | 7, 2, 5 => 0x700c11029a164c0b7001b001c030440a0381470005300c110280e02c0d70006400c110280e1a88570000700c11025d60380b7000072e0110240a0380b70000700c110280e7540b70000700c1108c750380b70000700c11024452440b70007101c030440a0385c700007070090280e0fc0b7000e900c02024010380b7000030449b0240a0380b70000700c1108c730380b7000030440a038855940b70007101c032bc0a0380b7
  | 7, 2, 6 => 0x70a811024010380b70000700cda0440a03814700007298110280e1043570000700c11025da0280b70000700c11028bd1a80b70000700c117640a0380b7000110280e0548502c3570000700c7008c0a0380b70000700c11024a00380b70007101c030440a2d00b70000700c110280e0346870007101c030440e0ec1470002c01c030440a02d817000640b00700c090283f70000700c110240a7600b70000775c03024010380b7
  | 7, 2, 7 => 0x71f403044090280b70b007084110240a02c4180000700c113740e02c3570002c01c03044091d40b7000113ac0a038152140b700007264116dc200380b70000700c094d80e0fc0b70002c01c03044091cc0b7000072641108c200380b70000704423028390380b70000700c110240a7700b700007528030440a0380b7000030449b4bc0a0380b7000641c407070110280e70019c044090280e76c0b70000700c0a06c0e02c357
  | 7, 2, 8 => 0x70440a5100e0540b700064044090280e05485700007308110240a0380b7000c40b00700c110280b70000700c112341f0380b70007101c032e80a0380470000704409029bb03841701c1a0440a0380b1046880007101c030280e0fc1470000700c112340a0381470000700c11025de0380b70000700c110250f0380b700007574110280e0540b700007044230800e02c4170005301c030440a0380d70000700c090040e02ddd7
  | 7, 2, 9 => 0x2c01c110240a0e40b7000070701115c0a0380b70000001c110280e13c0b6001e1044090280e7800b70000700c200383f02c3570008219003044090288570007101c031740a0380b70000700c111c80a038147000070440a038980540b70000700c11025df0380b7000a7068110246b0380b70007101cbc00c010380b70006401c030240a06c0e700003044091ac0e2140b70000700c09038f50fc0b70002c01c031c0090280b7
  | 7, 2, 10 => 0x7045e50240a0380b70002c01c030440a02c1470000700c097900e0fc0b70000700c110240a78c0b70002c01c110242002c4170000700c112500e02c3570007100c110800e2140b70000700c290440a0380b70005801c030443c0380b7000e000c115609c0380b70001d00c09028010380b70007101c03044be0380b7000070440a039e20540b70006401c03044093740e70002c01c99044090800b70005801c030440e0ec0b7
  | 7, 2, 11 => 0x700c110240a4300b700003044010388502c357000030440e0ec856580b700007044090800e7a80b70000700c5d0240a0385c700007044790280e0540b70000700c560280e02c35700007044097a40e0540b7001e800c110240a0380b70000700c1108c890388370007101c1117c0a0380b70002c01c030453c0280b70000700c3408c0a0380b70000700de7044090280b70000700de6024010380b7000070681135c0a0380b7
  | 7, 2, 12 => 0x1c1c0440a0380b60000700c112d03b1a80b7000710b003044020280b7000070681108c0e0ec0b70005801c030280e0fc0b70000732c110240a0380b70000700cab0240a0380b7001ed01c031fc090280b70002c01c030440a64c0b7000070cc030440a1a80b70000700c110800e02d8170006401c03024200383f7001ec1900700c110240a70017400c110280e2140b70000700c117ac090280b700007434030440a0380b7
  | 7, 2, 13 => 0x2c01c030d0090280b70000700c11024452700b70000001c100440a0380b60007101c030440a3180b70001d00c110240e0ec0b70000700d5d044010380b700058068110240a0380b700003060110280e02c357000075e4030440a0381470001d00c110240a0382270007101c110383b0540b7000a70681108c0a0380b700003045b70280e2140b70006401c03044092500e701c03044091140a02c41800007024ac0580e0540b7
  | 7, 2, 14 => 0x700c110040e2600b700007068230280e0fc0b7001c701c030440a0381470000700c091bc0e0fc0b7000077c4030440a0380b70007101c030440a0380b70000700c11025f00380b70000700c11005440380b70006400c11024010388570000700c114e40e02c357000030280e0fc856580b7000001940700c110280e6001ef01c03044092240e70007101c030040e02c0470002c01c03044092248370000700c117b80a0380b7
  | 7, 2, 15 => 0x700c11025f40380b7000070cc110240a0540b70000700c11024012f40b700007044970280e0540b70007101c0a0383f0540b701c0300809028120380b8000072e0110280e5940b7000070448d0280e0540b70002c01c1108c0a0540b70002c01c030440a6580b70002c01c0304409028ed70000700c110280e7cc0b700007044090280e7c80b70000700c70024200380b7000c401c03044200380b70000700c0a2d06a0fc0b7
  | 7, 3, 0 => 0x700c110240a0385c7000e900c090280e7dc0b700007044090e4200380b70000700c110240e7d80b700003068110280e0343570006401c03044097d40a700007070110280e02c3570000700c5e0280e1a80b70005301c030440a0380b70000700caf0240a0380b7000073e003044090280b70002c01c03070110280b70001d00c090280e0fc0b70006400c18044090280e70000700c110256f0280b7000a70b01a044090280b7
  | 7, 3, 1 => 0x700c110240e0ec14700179044230280e2140b700007040110280e02c3570000700c110800e02c1470000700c11025fa0380b70000700c110240a7e40b7000640b00700c110283570000700c111e4010380b7000641c40700c111bc0e7000072e85f0240a038047001cd00c11024b90380b70006401c03044094e40e70000700c0208c010380b7000030440907c510380b70000700c112340a0a00b7000070440a0e5f80380b7
  | 7, 3, 2 => 0x700c114d80e02c3570006401c1c044090280e70000700c110800e64c0b70000700c232500e0fc0b70000304409114012140b70000700c11026000380b700003044092b00e2140b700007044232b00e0540b70002c01c03045580280b70000700c110240a0d8047000077fc110240a0380b70000700c111880e1a80b70000700c11025fe0380b700007044097f40e0540b70000700c11029fc1a80b7001fb00c110240a0380d7
  | 7, 3, 3 => 0x700c11038f502c3570000700e020240e3a80b70000700c0907c0e0fc0b70000700c34024200380b7000a300c18044090280b7000030440a1440e1a80b70000700c090280e0fc14700007178090280e0540b70000700c110256c0380b700c110080a0380b0343580000700c1162d520380b70000704409028f90380b70000700dc20240e4980b70006401e0100c110240a70002c01c03008090040b70000304409038ea2140b7
  | 7, 3, 4 => 0x700c1125c010380b70006401c03044094d80e70007101c030040e0fc0b70000700c5d0240a0380b70000700c11234010380b70000700c110240e80c8370002c01c03044230040b70000700c110280e1a82270000700cfc0440a0380b7000072f003024010380b70002c01c03044201a80b70002a044090280e2140b70002c01c11024ac0540b70000700c110240a57c0b70000700c11025180380b70000700d5d1c00a0380b7
  | 7, 3, 5 => 0x7101cbc0f80a0380b70000700cba4bc0a0380470000700c1c044200380b7000070440a0e5440380b7000a706811024200380b70000700c110240e8140b70000001c030440a0381960000700d100440a1a80b700007044230800e0540b70000700c110800e6580b70000700c11024be0380b70020401c030440a0380b70000700c1c044240380b700007044091880e0540b7000070cc03044090040b70002c01c03024940fc0b7
  | 7, 3, 6 => 0x1c03024160380b60000700c115d80a0380b7000030449b08c0a0380b70000700c110242f0280b7000110240a1440e0540b70000700e08044090280b70000700c110280e4080b70006401c03044200383570000700c1107c0e03435700007045570280e0543570000781c030440a038357000072f003024120380b7002061900700c110280e70006401c0304409038f57000070445f0240a0380b70000700c0906d520380b7
  | 7, 3, 7 => 0x8201c03044090ec0b70002c01c80044090280b70007101c031c00e0ec0b70017c01c030440a0380b700007440110240a0540b70000700c5e024010380b7001b001c031c00a0380b7000070445f4bc0a0380b70000700c110240a8280b700007044098240e0540b70007101c03368010380b700007044090280e0542270002c01c11024200540b70000700c110240f0380b7000070440944c0e0540b70000700c11560200380b7
  | 7, 3, 8 => 0x1c030440a03814600003574110280e2140b70001d00c110280e02c3570000700c1102a0f1a80b700007598db0280e0540b70002c00c1126c090280b70000700c840240e0ec0b70000700c110240a0d88370000700c112254403883700007838110240e4980b7000641600700c110280e700003834110240a0380b70000700c111bc0e02c357000030460c0280e2140b70000700c5d0260b0380b70000700c11024280ec0b7
  | 7, 3, 9 => 0x6401c03044091bc0e70000700c11026110380b70000001c03044060040b60000700c110240a61c0b70000700c09028280fc0b70000700c110240e8400b7000030440a5100e2140b70008201c030240a0fc0b70b00700c110280b1043580007101c110280e3c00b70006400c110280e215967000a701c1c0440a0380b70000700c110240a03830700007438110240a0384170000700c090480e02c047000a6060110240a038417
  | 7, 3, 10 => 0x70445f0240a0380470000304409028bd2140b7000070a81142c0a0380b7000641c4070440a0381570000704423028bd0540b70000700c112400a0380b70000304409144010380b70002c01d4a00c110280b7000030440a038982140b70000700c1155c0103835700071380030449c0380b70006401c030440a2d06a70006484c0700c110280e70006401c1a044230280e70000700c11024452e40b70000700c11848010380b7
  | 7, 3, 11 => 0x700c11026170380b70002c01ce5044090280b70000700c11029fc02d8170000700c110280e050fe7000070440a0381503435700007858090280e4480b7000821907101c030440a70000700c11024010382270000700c1108c0a02c36700003044098540e2140b7000072f03e024be0380b70007101c030446b0380b700003044098500e2140b70006407403044090280e70006401c03558110280e7000e000c11024ae2700b7
  | 7, 3, 12 => 0x700c110246b0385c700007084110240a02c4170000700c0e0ec3f02c3570000724c03024010380b70000700c1107c0e02c3570000700c110240a8680b70000700c11028280343570000700c11026190380b701c03008230280e02c0480000700d10044090040b70000700c110280e05035700007860110240a0380b70000700c110260b0380b70000700d5d008010380b70002c01c03044090288e700003044790280e2140b7
  | 7, 3, 13 => 0xb00700c020240a02c048000e001c11024390380b70000700c090040e02e21700007044090280e8800b70000363c110240a0380d7000030449b024200380b70000700c110240a87c0b70000700c110261e0380b70000700c090040e0fc0b7000580681108c0a0380b70007100c110383b2140b70000700c118740a0380b70000700d6636c010380b70000700c110240a02d1e70000700c110261c0380b700003044090280e86c0d7
  | 7, 3, 14 => 0x2c00c1108c0a2140b70000700c11025da0800b7000070a8110250f0380b700007044010386a0540b70000700c110240a8940b70000700c1108cae0280b700003108110240a0380b7000000b007070110280b600007044092b0bd0540b70000700c110383b02d8170006401c030240e0ec3f7000030440a03a242143570006401c030440907c0e700007070116000a0380b70000700c110280e88c0b70000700c110280e8880b7
  | 7, 3, 15 => 0x3044091440e02c8370000700c110040e0343570002c01c030440a02c6870000700c098a00e0fc0b700007044230280e89c0b70000700c1108c0a0385c70000704409898200380b70000752803044200380b7000a70cc1a044090280b70003300c110240a2140b700003044970280e2140b70007100c0a0383f2140b7000641c40700c110040e7000030448d0280e2140b70000700c11025bb0388370000700c090480e0fc0b7
  | 7, 4, 0 => 0x700d6636c730380b70022c00c020240a0380b70000700c700240e0ec0b70000700e2b0240a0380b70000700c110240e8a80b7000110240a144390380b70000700c110240a3a00b70017219007044090800e7000c401c030440e0ec0b700007044096ec200384170000700c110280e5940b70000700c090280e8a40b70000700c0a0383f02d8170002c01c03044093b00b70000700c5d0246b0380b701c03084110240a02c368
  | 7, 4, 1 => 0x7101c03044450040b70000700c110240a8bc0b70007101c03044ac0380b70000700e2e0240a0380b70000700c091d40e0fc0b700007044090e40e0ec0b70000704409080bd0540b70002c01c03044090285c700003045aa028510380b70000700c091cc0e0fc0b70000700c110240e8b40b70005801c1a0440a0380b70000704409004050380b70000700c112a4090800b70002c14c0700c110280b70007101c1c0446f0380b7
  | 7, 4, 2 => 0x23201c03024010380b7000c900c110241f0380d70007101c030440e3a80b701c1a044230280e02c418000c401c030280e0fc0b70000700c110282802c3570000700c11024a10800b700007044090280e3c00b70008201c030440a02c357000e91c4030080a0380b70000700cba08c0a0380470000700c110383b02c1470000700e310440a0380b70000700c110242002c3670000700e30044090280b700003178090280e2140b7
  | 7, 4, 3 => 0x3044091880e2140b70000001c1c044200380b60000700c110383b64c0b7000074d01108c0a0380b70006401c1c0440a0380b70000700c11038911a80b70000700c5d08c0a0380b70000700c09028160380b70000700c110240a02e37701c03008090800e02c0480000700c840280e02c357000072f00308c010380b70023600c110240e8d40b70000700c110240e8d00b70000001c1c044240380b60000700e330240a0380b7
  | 7, 4, 4 => 0x641c40700c700280e701c0300809080010380b80000700c0a0383f02c1470000700c111140a1a80b700007024200383f02c4170000700c110246b0380b70005801c031100a0380b70000700c1116c090280b70000700c110240a6840b70007101c2a0440a0380b700003044230800e2140b70000700c1108cbe0380b70000304409224510388370000700e38024010380b700007264090800e0fc0b7000070240a0e40e0fc0b7
  | 7, 4, 5 => 0x3045570280e2143570006401c03210090280e7000a701c030440a03814700007044d70280e0540b70000700c118e80a0380b700003046390240a0380d70000700c110800e02c6870000700c340240e0ec0b70002a044090280e02c0d70000700c210440a1a80b70007101c03044240380b70006401c03044090282870002c01c032e8090280470000700c117b8200380b70007101c031c0ef0380b7000070445f08c0a0380b7
  | 7, 4, 6 => 0x700c110240a03a4170000700c11026400380b7000070443e0240a0382270000700c110263f0380b70000700c110263e0380b70000700c118f40a0380b70007101d010440a0380b7000c900c110280e1a80d70000700c0a039930fc0b70002c01c030443b1a80b70002c01c03174090280b70007101c1c0440a0381470023c00c110240a0380b70002c01cbc00c090040b70006401c03618110280e70000700e3b0240a0380b7
  | 7, 4, 7 => 0xa7068110240e0ec0b70000700c1108c0a3180b70017401c030440a0380b70000704409038910540b70000700c11026420380b700003044090280e2142270002c00c11024202140b700007044230383b0540b70000700c110383b6580b70000700c116006f0380b701c0300809080120380b80000014c030440a0380d60002c01c03044092f80b70000700c11024ae0800b70000700c11039261a80b7000074ec030440a0380b7
  | 7, 4, 8 => 0x18044090280e02c4170017201e44044090280e70000700c113ac010380b700007044091140a0540b700003440110240a2140b70000724c3e0240a0380b70000700c11024200385c70000700c092240e0fc8370007101c030440a038f170000700c230040e02c047000070a8110240a0380d70002c01c1117c090280b70000700c1c0440e0ec0b70024301c110240a0540b70000700c110180a0040b70005301c03044200380b7
  | 7, 4, 9 => 0x700c110240a0391c70000708c0a0383f0540b70000700c0a0383f6580b70000700c115600e0ec0b70000700c092500e91c0b700003598db0280e2140b70000700c110480e02c3570015b01c110280e0540b70000700c090280e9180b70000700c11024202d00b700007084110240a0540b70002c01c03044090287a70000700c11026450380b70002c01c030286a0fc0b701c03574020280e02c0480006401c030440e0ec357
  | 7, 4, 10 => 0x24a068110240a0380b7000c900c110240a0a00d70000700c11024452240b70002c01c030240102c0470000700cd40240a0380b70005300c110280e0343570000700c110383b9240b70000704409039260540b70000724c11024200380b70005801c1c0440a0380b70000700c1c0280e0fc0b700007044090800e02e487000a7068090280e0fc0b7000c9044090280e0540d70002c01c110243b0540b70000700c34024d20380b7
  | 7, 4, 11 => 0x6401c03044090480e70000700c0902a4d0380b70000700c119300a0380b7000110280e1a8152140b70000700c110240a92c0b70000700d10008090040b70007101c030440a038f670000700cba02420038047000075283300c110280b70001a044090280e0344170002c01c03045805480b70007601c032e8090280e70000700c1135c010380b700007060110240a0384170000700c110280e2b43570006401c030280e0fc357
  | 7, 4, 12 => 0x7940110240a0380b700007070110246f0380b70000700c5d024200380b7000000b00700c1102814600007044340240a0384170000700c0a06c0e1a80b70000700c110240a93c0b70002c01c090283f0540b70002c01c03044610280b70000700c119380a0380b70007100c113dc0a0380b70000700c116000a03814700007298110280e1a841701c1a044090800e02c4180000700d580280e0fc0b7000641c4030440a038857
  | 7, 4, 13 => 0x70445f024200380b70000700c700280e02c357000030440a2700e0343570002c01c8b044090280b70002c01c030452f0280b700003046520280e2140b70006401c030440a0398170000326c090280e02c0470000700c09029c30fc0b70007101c030440a2f40b70006401d9800c110280e70000700c113740e1a80b70000700c119440a0380b70000700c111d40e02c357000030440a038850343570000700c111cc0e02c357
  | 7, 4, 14 => 0xc900c11024010380d70006401c03044091d40e700007264110800e02c357000070440a0e40e02c3570006401c03044091cc0e70000700c230040e0fc0b70000700c200386a0fc0b700007264110240e3d40b70015b01c03044010380b700007024ac0383f0540b70000700c110280e02e5670000700c11026550380b70000700c110240e3a80b70000700c11026540380b7000070440994c200380b70000700c21044090040b7
  | 7, 4, 15 => 0x72f03e08c0a0380b70000700c11114060040b70006401c03046570240a701c03044090282802c4180000700c110240a0d83570002c01c03044b20280b7000070a8110240a0380b70000700c112500e1a80b70000700c11024450480b700007044200380b1043570007101c030280e4000b7000070240a06c0e0540b70007101c030446f038147000646880700c110240a70000700c09038913a80b70000704409038f502c417
  | 7, 5, 0 => 0x7070110240a0381470000700c840249c0380b70000796c11024200380b7000710b003044720280b70025a00c110249c0380b700003044010386a2140b70000700e59024010380b70000700c11026580380b70000700c11024240380b70000700c116ac0e02c35700007044093740e0540b70000700c70024ef0380b70007601c03024010380b70000700c11024203180b70006401c031c0090280e7000c41900700c110280e7
  | 7, 5, 1 => 0x6401c030440a0381470000700c119840a0380b7000079801108c0a0380b70006401c11024200384170000700c110265f0280b700007978110240a0380b7000030449b0240e0ec0b7000030440a0388502e5d70000700c111e40a0380d70000700c0903c0e02c0d700007404110240a0380b70006401c99044090800e70002c01c03024010fc0b70006401c110240a0e40e700003044720280e5940b700007970110240a0380b7
  | 7, 5, 2 => 0x7101c03045060380b700007044090280e48c0b70000707011028240380b70000700c112240e0d48370002c01cbc0f8090280b70007101c1c044010380b70000700c340280e02c357000072f01108c200380b70007101c3300c110280b700003060110280e1a80b70000001c03044200381460000700cda08c010380b70005800c1a0440a0380b700007024200383f0540b70000700c11184200380b70000700c1121c0a0380b7
  | 7, 5, 3 => 0x326c090280e0fc0b7000075a811024120380b7000c901c1c0440a0380b700007044090580e0540b70000707011028200380b70006401c030440a0399370000700c114bc200380b70006401c03046630280e70000700e620440a0380b70005801c030440a03819700007044092500e0540b70000700c114e40e1a80b70000700c110240a038f17000034d0020240a0380b7001cd00c02024010380b701c030083e0280e02c358
  | 7, 5, 4 => 0x2c01c030440a5940b70000737c030440a0380b700007070110280e1a80b70006401c030d0090280e70002c01c03368090040b70000700c0906c010380b70000756803024010380b700003044020280e0343570000700c110b80e02c357000a7068110280e02c3570000729811024010384170007100d0a0440a0380b700007070111c00a0380b70007101c03045090380b70001102401038152140b700007528030440e0ec0b7
  | 7, 5, 5 => 0x7528030280e0fc0b70007101c031780a0380b70000700c11026670380b700003044092700e02cad70000700d5d0440a0380b70000700c11082660380b7000e000c1108c9c0380b70025a00c11026650380b700018044090280e0540b700007044230280e7800b7000640b00700c110286a700003044eb0280e2140b700174190070440a0381570000700c0907c0f0380b70000700c090040e9900b701c03044020800e02c358
  | 7, 5, 6 => 0x7100c111c8200380b70000700c1108c6b0380b70006401c03070110280e70000700c110240e9a40b700003178090280e02c0d70006429c1a044090280e700007044092f43b0540b70002c01c110281502c3570007101c111bc0e0540b70006401c1108c0a0381570006401c030440a0399670000700c110240a038f6700007044094e40e0540b7000070440a0381502e6870000700c112a4090ec0b7001742086401c030440a7
  | 7, 5, 7 => 0xa70681135c0a0380b70000700c11026140380b700003044090280e9ac0b700003044d70280e2140b70000700c110280e7880b70002c01c113ac0a0540b70000700c11024a10ec0b70000700d64044090280b70000700c020040e02c3570007101c03044620380b70000700c110243b02c367000070440902a6a0540b701c03044020280e02d3280000700c114d80e1a80b7000821900700c1108c0a70000702401038154480b7
  | 7, 5, 8 => 0x7101c1c1c00a0380b70000700c090040e9b80b700007044ac0381502c3570000700c11025774d80b70000700e6d0240a0380b70000700c11038f51a80b70006401c03045580280e70000700ca90240a0fc0b70000700c11024b102c367000072f03e024200380b70000700c11026150380b7000e00b003044092700b700003044091880e02c0d7000030a8110240a0380d7000072f00325c010380b70000700c110280e02e6c7
  | 7, 5, 9 => 0x729811024750384170000700c090283f02c3670007100c11028510380b70000704409038f54980b70000304409038912140b70000700c940383f02c3570026f01c030440a0380b700003044230383b2140b70002c01c03044091ac0b70003d01c030440a0380b70000700c1125cbe0380b701c03440020240a02c048000070240a2f43f0540b70000001c1c0440e0ec0b60000700c11025e90380b7000640b00704409028157
  | 7, 5, 10 => 0x306011024010380b70000700c1102a711a80b70007101c030440a038227001741900700c110040e7000710b00700c110800b700007044094d80e0540b700003044091140a2140b70000700c092b0160380b70000700c090280e4000b70000700c110246f03814700007084110f8090280b70000700c110383b02c687000070440902a700540b700007044eb2b00e0540b70000700c092840a0fc0b70006401c03008090040e7
  | 7, 5, 11 => 0x700c11024ae0ec0b70006401c03044230040e70006401c03044200386a70007101c03440110280b700003060110240a0384170000700e2b024200380b70015b00c110280e2140b70007101c110280e0541470000001c1c0280e0fc0b60006401c11024ac0381570000700c110280e9d00b70027300c110240a0380b70000700c0906c0e02c83700003084110240a2140b70000700c090280e9c80b70000700c110800e5940b7
  | 7, 5, 12 => 0x700c110240e0ec5c700007044200381502c3570000700c0a0383f02c6870000304409039262140b7000070440902a760540b70000752c03044090280b70005301c030440e0ec0b7000070240a0e41b0380b70000700c110280e8903570000704409038f50540b7001740b00700c110280b70002c00c110243b2140b70002c01c030440102c3570000700c119d4090280b70006401c03024940383f70000308c0a0383f2140b7
  | 7, 5, 13 => 0x7928110240a0384170000700e7b0240a0380b700007044090e5520380b70000700c11025060380b70000700c11024b40ec0b70000700c11029160380b70000707011024010380b70000700c110240a02e7a70000700c110280e9e40b70002c01c03045b70280b70000700c112340a0380b7000079643e0240a0380b70027800c110249c0380b70000700c110280e3c56570027701c030440a0380b70000700c110243a038837
  | 7, 5, 14 => 0x700c11025090380b70002c01c03044090287c70006401c11024200381570000700c090280e0fc5c70005301c030280e0fc0b70000700c090040e02c227000030449b0280e02c35700007044eb08c0a0380b7000079f003044090280b70002c00c090283f2140b7000640b00700c110240170000717c090280e02c0470000700c111bc0e1a80b70000700c092b80a0fc0b70000700c02024450040b700007044eb0800e0540b7
  | 7, 5, 15 => 0x700c1108c0e3a80b70000700cba0240e0ec0470000750c03044090280b7000070467e0280e0540b70000700c092241b0388370000700c09028b40fc0b7000e900c0208c0a0380b7000821900700c110242070000700c110267d0380b70000700c1108c450040b70000700c097e80e0fc0b700007298340240a03841700071070110280e2140b70005801c110280e0540b70000700c1108cac0380b70001d00c110280e1a80b7
  | 7, 6, 0 => 0xa6044090280e21441700007044091bc0e0540b70000700c110282003814701c03044200380b0343580002c01d79044230280b70000700c5d0240e0ec0b70000700c5e0240a0380b70002c01c03a04090280b7000110280e054856580b70006400c1126c090280e700003008090280e02cc87000072f003024010382270007101c0304401038147000070440902a800540b70000700c110267f0380b70000306011024750380b7
  | 7, 6, 1 => 0x700c11026850380b70000700c111c00a0381470007101c031c06f0380b7000070701a0440a0380b70017401c03044200380b70000700c11029621a80b70000700e84024010380b70002c01c03044092b00b7000070440a2d06a0540b7000030240a06c0e2140b7000070a81108c0a0380b7000070f8090280e9900b7000c901c030440a0381470000700c11024be0382270028301c030440902836700003044090280e892827
  | 7, 6, 2 => 0x70440a2f41502c357000e001c1c0440a0380b70000700c0e0ec6a0fc0b7000001601a0440a0380b60000700c1107c0e1a80b70000700c116dc200380b70006401d4a00c110280e70000700c110240aa180b70000700c110280e1a81470002c01c03044093a80b70001d044090280e0540b70000700c11024620380b7000070445f0240e0ec0b700003044093740e2140b7000e90b003008090280b70000700c110240a7f00b7
  | 7, 6, 3 => 0x700c11024b50380b70000304409028510380b70005801c03044010380b70000700c110280b0d835701c03008090040e02c41800003044090280ea240b700003024200383f2140b70002c01c2a044090280b70000700c118480a0380b70000700c092f80e0fc0b70000001c03044060280b600003a20090040e2140b700007070700240a0380b70000708411024230280b70000700c09028fa0380b70000700c11026870380b7
  | 7, 6, 4 => 0x7100c114b40a0380b700007070110280e02c1470000700c110240a0382270006401c03044a90240a7000714b0030440a0380b701c030080a0380b0103580000700c11025130380b700003044092500e2140b70000700c110268b0380b70000700c11561520380b70000717c090280e0fc0b70000700c110243b3180b70000704409029610540b700007044eb028bd0540b70000700c110268a0380b7000072f03e25c0a0380b7
  | 7, 6, 5 => 0x700c11004b41a80b7000070681108c010380b7000070240e0ec3f0540b70000700c111840e0ec0b70006401c0379c110240a70006401c0304409028367000070440907c0e0540b700007044090280e0541470000700c110243c0380b70000304401038856580b70000700d5d0463e0380b700003060340240a0380b70000700c110240ea300b700007044230280e12c0b70000700c11026090380b70006401c110240a2f4157
  | 7, 6, 6 => 0x1d00c11024010380b70000700c110240a03a9070000700c110241f0a00b700174190030440a0388570000700c114180e5940b70007101c110040e0540b700007044090480e02c4170000700c110268f0380b70006501c030440a0381470000700c090283f3180b7000075e41108c200380b70000700e8e024010380b70006401c03044092840a70000001c030440e0ec1460000700c090280ea362170007101c031c00a038147
  | 7, 6, 7 => 0x700e93044090280b70002c00c110288502c3570007100c111bc0e2140b70006400c1108c0a0388570b00700c110240102c4180029200c110240a0380b70000700c112b80a02c35700003044094e40e2140b700003044090042b0380b7000e900c02024200380b70000019007070110280e60000700d805480e0fc0b70000700e910240a0380b700007070110280e0ec0b700007070110280e13c0b70000700c114bc0e0ec0b7
  | 7, 6, 8 => 0x7101c030440e47c0b70000700d2f0280e0fc0b7000070a811024200380b70007101c03044ef0380b70023201c03a54090280e70000700c1108c0a2f40b70000700c11024d20380b70000700c110259f0380b7000000a8110240a0380d60000700cdc044090280b70000700c110280e1703570006401c030440a0386870000752803045270380b70000001c030280e0fc1460000700e940240a0380b70000700c610280e0fc0b7
  | 7, 6, 9 => 0x700c840280e1a80b70000700c110240a83c0b70002c01c030440a5100b7000640b003044090288570000700c110286a02d827000070f8090280e02c2270006401c03044092b80a70000700c11028281a80b700007070110280e02c1770000700c115200a0380b70000700c110261a0ec0b700007044091d40e02c4170029600c110240a0380b70008201c030440a1a80b70002c01c03574110280b70001c044090280e2140b7
  | 7, 6, 10 => 0x6401c0304409028b4700003044094d80e2140b7000070457e0280e0540b700000060110240a0384160029901c03044a10280b70015b00c110280e5940b7000030449b024dd0380b70007101c030440a03921701c030440a0380d1046880000700c1119c0a0380b70000700c11a600a0380b7000030440a03885a5c0b70002c01c030440a2600b70007100c111c80e0ec0b70006414c0700c110280e70000700c1102401038147
  | 7, 6, 11 => 0x700c5d0280e02c357000072f0030040e02c3570000700c110269b0380b70002c01c03044790280b70000700e9a0240a0380b70006401c03044098000e70007100c110280e2141470000700c1135c0a0385c7000072f03e0240e0ec0b7000e900d5d0080a0380b7000072f03e0240a0382270000700c700246f0380b70000700cba0280e01035700007070ba0440a0380b70007101c030440e2440b70000704409028050380b7
  | 7, 6, 12 => 0x7210090280e0540b70000700c11024ac2f40b70000700c112f80e02c3570000743803024010380b70029f00c020240a0380b70007101c03084110280b70000304409038f52140b701c03068090040e02c0480000700cdb0280ea780b70000704409028280540b70029d01c1c0440a0380b70029c01c03044091ec0b70008201c110240a0540b70007101c03044450280b70007101c700280e0540b70007100c720280e0fc0b7
  | 7, 6, 13 => 0x3044090280e5440b70006401cbc00c090040e70000700c1a0440a0381470007101c030440e4980b70000700c09a8c010380b70000700c110240aa880b70000700c110383b5940b7000070445f0280e02c35700071324030440a0380d7000710b00700c110ec0b7000070cc03044230280b70017401c030440a0383570000700c111bc0e02c1470000700c110240aa840b700003044090280ea800b700003044200388502c357
  | 7, 6, 14 => 0x1c03044090280b0d84180000700c110480e1a80b70006401c03044092f80e70000700c5f0240a038047002041900700c110280e70000700c84024890380b701c020f8090280e02c4180000304409aa40eaa00b70000700d5d044200380b7000070d0090280e02c4170006401c030440e0ec6a700003a9c110240a0380b70006401c03174090280e70000700c110240aa980b700003046a50240a0380b70000700c110240aa900b7
  | 7, 6, 15 => 0x74b01108c0a0380b70000700c700240a0381470000700c110800e2600b70000700c11025450040b70006401c1117c090280e70000700c11028c602c3570000700c5d35c0a0380b70002c01c03044970280b7000710b00700c0a0fc0b7000e001c030440a0381470002c01c030448d0280b70005800c110280e2140b7000070440e0ec1502c3570000700c11025910380b70000700c11081440380b70006400c1102420038857
  | 7, 7, 0 => 0x1c11008090800e02c4180000700c5e08c0a0380b700007044eb0383b0540b70006401c030280e1a83f700007070110280e02c4170000700c11024202f40b7002aa01c030440a0380b7000070a8111e40a0380b70002c01c031fc090040b70000700c110294e0380b7000070445f024c70380b70000700c010380b0103570000700c110240102c4c7000072641c0440a0380b70000700c0a0383f5940b70002c01c030440a0d8357
  | 7, 7, 1 => 0x6401c0304409028c670000700c84024010380b70000700c1c0446f0380b7000030440a2d06a2140b70001a044230280e2140b70000700c110280e170f470000700d11044090280b70000700c11025450480b70006401c110240e0ec1570000700c111e4200380b7000070280e0fc1502c35700003044091bc0e2140b70000700c11024010a00b701c03044020280e02c1480008201c03044090040b70007101c031c0010380b7
  | 7, 7, 2 => 0x73ac0a0383f0540b70007101ca60440a03841700007068110280e02c687000074381108c0a0380b70001a044090280e02c5c70000700c1108c620380b7000710440a038152140b7000821900700c110243b701c1a044230280e02c04800007044090480e0540b70006401c03024010380470000700c111d40e1a80b700007298110280e1046870000700c111cc0e1a80b70000700c110240aaac0b7000072f003024450040b7
  | 7, 7, 3 => 0x6401c090280e0fc1570006401c03044610280e70007101c03044dd0380b70002c01c03044095340b700007ab4110240a0380b70000700c115606f0380b70000306802024010380b70000700c700280e1a80b70002c01c03178090280b7000e000c092700e0fc0b70000700c11024c70380b70000700c110240e47c0b70007101c030281b0380b70000700c11024ef0380b70006401c03045805480e70000700c11ab00a0380b7
  | 7, 7, 4 => 0x700c116a00e1a80b7000075281c0440a0380b700003abc1126c0a0380b70017401c030440e0ec0b7000821900700c090283f70000700c11ab80a0380b700007264110800e1a80b7000070445f3380a0380b7000070440a0e40e1a80b70000700c116500a0380b70000304423028510380b70000700c110280e0885a70000700c091ac0e0fc0b7000c901c03044090283670000700c110280e0ec147000070440a0381502d817
  | 7, 7, 5 => 0x70cc03044090800b700007044091d40e0540b70000700eb0024010380b70000700c1125c200380b70007101c030800e0fc0b70000700c1108c0a03822700007044091cc0e0540b70000700c11234200380b70002c01c03044230800b70029d01c030446f0380b70000700e3a0280e0fc0b70000700c110240a03921700007044200386a02c4170006401c030452f0280e70002c01c03044091880b700007068110240a0385c7
  | 7, 7, 6 => 0x700eb60440a0380b70000700c1c0440a0381470007101c03044940380b70000700d10044230280b700003044090280e2141470000700c091140102c0470000700eb5044090280b70024301c03044090280b70000700c1108c3c0380b70000700c1102489038ad70000700c090280ead00b7000030440aacc0e2140b7002b201c03044090280b70000700c11026b10380b70000700c110240e2440b70000700c116dc0e0ec0b7
  | 7, 7, 7 => 0x700eb0024120380b70007100c110040e2140b70000700c0a0383fae00b70000700c110240a03ab770017401c030280e0fc0b70002c00c110240a1440b7000030240e0ec3f2140b7000071c0090280e0540b7000030440907c0e2140b70000700c010383f02c3570002c01c0304557028357000c401c110280e0540b70000700c110280e0501770000728c03044090280b70011b01ca6044090280e70000700c5e026550380b7
  | 7, 7, 8 => 0x641c403044720280e7000070440a0381502c1470000700c110240e4980b70000700c090280eae40b70005301c031580a0380b70017401c030459f0380b70000700e390240a0380470006401c03044098700e70000700c090040e3a80b70000700c112240e1a8837000072f03e0280e02c3570000700db70280e0fc0b70000700c340280e1a80b7000070a85e0240a0380b70002c01c0304409028227000030440907c9c0380b7
  | 7, 7, 9 => 0x75e41108c0e0ec0b7000070a811024620380b70001a0440208c0a0380b70002c01c0304409aec0b70000700c5e024200380b70002c01c03044092c40b70000700c110240eae80b70007100c180440a0380b70000700c11114060280b70000700c110040e02d8170006401c03024010383f70007101c110280e13c0b70000700c11025270380b70000700cba024dd0380470000700cba0440a038147000074383e0240a0380b7
  | 7, 7, 10 => 0x3b00020240a0380b700007afc03044090280e70000700ebe0240a0380b70000001c030240f0380b6000e900c020240e0ec0b70000700c090280eaf40b70000700dad0240a038047000072181c0440a0380b70006401cbc0f8090280e70000700c110280eaf03570000700cda0040e02c357000a7068110280e1a80b70029d01c030440a0381470002c01c03598db0280b7000070440a039930540b70007101c03045390380b7
  | 7, 7, 11 => 0x700c11b100a0380b70002c01c110286a0540b70000700c09080fa0380b7001cd00c020240a0380b70000700c70024010380b7000075e4230280e0fc0b7000c401c03044010380b700007b0c11024200380b70007101c034e80a0380b70000700c11026c20380b70000700c3e0240a0382270000700c110240eb040b7000e900d10008090280b700007044092240e054837000070d0090280e0540b7000070445f024dd0380b7
  | 7, 7, 12 => 0x70440a038156580b700007044090e4010380b7000651c40700c110280e70000700c09114010fc0b70000304409144200380b70000700c110240ab180b7000070a8110240e0ec0b70006401c030440a0396570000700c1155c200383570000700d5d36c0a0380b70000700c092b00e0fc0b7001a701c03044090040b70b00700c110240a0d84180006401c03368090040e7000641c42c01c030440a7002c501c1c0440a0380b7
  | 7, 7, 13 => 0xe000c112700e02c3570000700c110040e02c1470000700c090281b0380b700007264030440a03814700003046c70280e6580b7000030440997c0a1440b70000700c09038ea0fc0b7000071dc1c0440a0380b700007070110280e0540b701c03068110040e02c3580000700c099500e0fc0b7001fb068110240a0380b70000700db4210090280b70002c01c030440a0343570000700c020040e1a80b701c11024200380b034418
  | 7, 7, 14 => 0x700d10044090800b700003210090280e2140b700007298111840a0384170000700c11024dd0380b700007044ac0386a0540b70006401c110280e0543570000700c110280e0504170000304409028282140b70005301c100440a0380b70007101c03045360380b70008200c110240a2140b700003044092700eb2c0b70007100c700280e2140b70000700eca0240a0380b7002c901c0304409b200e70000700c1102420038227
  | 7, 7, 15 => 0x1c5f0240a0380460000700d6636c200380b70007d07403044090280b70006401c113ac0a0381570007101c030440e3d40b7002321900700c090040e700007044090280e3880b70007101c034f80a0380b700007045580280e0540b700007070110280e2140b7000821900700c110283570000700c110040e64c0b7000070a8090280e0fc0b70000700c940386a0fc0b70000700c111ac0e02c3570000700c090e801038047
  | 7, 8, 0 => 0x700c340240a038417002ce00c020240a0380b70000700c116a00e02d8170000700c114bcdd0380b700007008090040e0540b700003008090280eb340b70000700c34024010380b70000001c03024010382260000700cda024450040b7000075ac03024010380b7001ec01c03044090280b70000700c110240ab300b700007070110289c0380b70000700e590240a0380470006438003044092700e70000700e88024010380b7
  | 7, 8, 1 => 0x700c560240a0380b70000700c11024160380b7000a7044090280e12c0b70007101c030440e5080b70000707011029520380b70000700dc20240a0380b70000700c5e1e40a0380b7002d100c110249c0380b7000030440e0ec8502c3570002c01c03044011a80b700007044090280eb404170000700c11024940380b70000700c110240ab3c0b70000700c119080e02c3570006401c03044091ac0e70000700c440240a0380b7
  | 7, 8, 2 => 0x1c1c0446f0380b60006401c030463d0280e70000700c1c044010380b70000700c1135c6b0380b7000a706811024010380b70000700c110240eb500b7000030440a145440380b700c1a00809028010380b8000641c40700c110800e700007024940383f0540b70000700c112340a0383570000700c110240eb4c0b700007044230040e0540b70000700c110040e6580b700007044200386a0540b70000700c11b480a0380b7
  | 7, 8, 3 => 0x7044090280e13c0b70002c01c21044230280b7001741900700c110280e701c0306811024450040b80000700c115100e0ec0b70000700d5d440110280b70006400c110240e0ec857000030280e0fc8502c3570006401c03044010383570000700c1160ed70380b700007044090e40e02c8370000700c110280e02ed670000700c110800e034357000070440a03815b540b70000700c111e4620380b70000700d5d0440e0ec0b7
  | 7, 8, 4 => 0x700c11024bd0ec0b70000700c09b6c010380b70006401c03045b70280e70002c01c11024010540b70000700c11025390380b70000700c110280e02e68700007044090280eb680b70000700c11560010380b700003044090480e2140b70000700c110383b2600b70000700c700280e02c1470000700c090280eb640b70000700c11026d80380b70000700c11025f50280b700003060110240a0380b7000030449b0280e1a80b7
  | 7, 8, 5 => 0x6400c090280e0fc85700007044092b0200380b70000700c11024017140b70000700c110240eb7c0b70000700c34024750380b7002de00c110240a0380b70000700c110240a9a80b70001a044230280e02c0d701c03044020240a02c3680000700c110240a03add7002dc01c21044090280b70000700c090040e4480b70000700c0999c0e0fc0b700003068110240a0385c70000700d5d0280e0fc0b700003060111840a0380b7
  | 7, 8, 6 => 0x7044090281502dd371c42c01c030440a02c4180000700c0a038980fc0b70000700d3a0240a0380b700007070110240a0380b7002e200c090280e7200b70000001c030440a0d83560000700c110240eb840b70b00700c110280b1046880000700c111e40e0ec0b70002c01c03044eb0280b700071074030440a0380b70000700c020240e2440b70000700c0a5100e0fc0b7000030440a0388502d81700007044090280eb800b7
  | 7, 8, 7 => 0x1c1c0440a038146000e900c020280e02c3570000700c11026e30380b70000700c1108c0e2440b700093068110240a0380b70002c01c03358090280b700003044091cc0e2140b700007040110240a0380b70000700c111140102c3570001126c090280e0540b70000700c09028bd0fc0b70000780403044090280b70000700c112b00e02c35700007070110080a0380b70000700c02024450280b70019c044230280e2140b7
  | 7, 8, 8 => 0xc400c110280e2140b70006401d79044230280e70000700c11026e70380b70000700ee60240a0380b70000700c1108c450280b70002c01c03044d70280b70000700ee50240a0380b70000700c790280e0fc0b70000700c090580e0540b70000700c113acac0380b70000700c11026e40380b70000704409224390388370000700c11038ea02c3570006501c03044090280e7000030452a0240a0380b700003044091d40e2140b7
  | 7, 8, 9 => 0x110240a0e40e2140b70000700c110286a02c3670006401c030440911401700007528110280e0540b7000030685d0240a0380b7000070a8110280e02c3570006401c03044092b00e7002e901c030440a0380b7002e801c03044090280e70000700c1c1c00a0380b70000700c21044230280b7000070440a2f46a0540b700007045d90280e0540b70000700c11025360380b7000031c0090280e2140b70000700eaf0440a0380b7
  | 7, 8, 10 => 0x72981c0440a0380b7002c501c030440a0381470000700d3e0240a0380b70000700c1125c0e0ec0b70007101c030383b0fc0b70002c01c03044092440b70000700c090280f0380b700003044090280ebac0b7000c900c1108c0a0380d70000700c11ba8010380b70007101c030441f0380b70000700c112340e0ec0b700099044090800e2140b7000643a403008090280e70002c01c03044230ec0b70000700c1125c0a038227
  | 7, 8, 11 => 0x6401c2a044090280e70000700c110240ebbeee70000700c110280e0541470000304409029300380b70005301c030440a0381470007101c030440a1b80b70000700c5e024620380b7000030440a0388502c147000e000c110240ebb40b700011024200388502c4170000700c1108c0e4980b70020601c030440a0380b70000700c110240e3d40b700007bb011024200380b70006401c0304409038ea7000070cc03044090ec0b7
  | 7, 8, 12 => 0x700c110240a9c40b70000700c970280e0fc0b70002c01c21044090800b700071070111c80a0380b70000700c8d0280e0fc0b70000707403024010380b70002c01c0308c0a0fc0b70000700c11025330380b700003a20090280ebc00b7000036401126c090280b70000700c113ac200380b700007044a90240a0540b7000bc07403024010380b7000030440a039932140b70002c56c0700c110280b70000700c11025e40380b7
  | 7, 8, 13 => 0x7044092840a0540b70005801c030440a0380b7000030d0090280e2140b700007044090281502c3670000700c110280e2141470000700c110280e02d3270002c01c03044094980b7000e000c11024510380b70001d00c11024be0380b70000001c3e0240a038226000070701155c0a0380b70000700c110280e3203570002c32403044090280d7000070cc030240a0fc0b7000030449b024010380b70000700c110240e5080b7
  | 7, 8, 14 => 0x2f481c03044090280e70000700c11026f30280b70000700c110240abc80b70000700c1135c200380b70000700c110240aa000b700007071660440a0380b70001a044090280ebc40b70000700c11024450e80b70002c00c110286a2140b70000700c119f80a0380b70000700c110289c0381470002c01c03554090280b70000700c112b80a1a80b70000700c5e0240e0ec0b70000700d380440a03814700003044092240e214837
  | 7, 8, 15 => 0x700c230281b0380b70000700c110246f0380b700003070110280e2140b70000700c0902801038227000072981108c0a0384170000700c11029520381470000700c11026f80380b700007044090280ebddc670000700c110240a0381970001108c0a038152140b70000700c110280e02ef670000700c110280e1a85c700007070110f80a0380b7002f501c030440a0380b70000700c11024017700b70000752803044010380b7
  | 7, 9, 0 => 0x2fc01c030440a0380b70000700c090040e7dc0b70006400c110280e2143570000700c11bec0a0380b70000700c1108cdd0380b70000700efa0240a0380b700007070110280e5940b700007044097c00e0540b70000700c090280ebe40b7000710b007070110280b7000070440a0381502c6870021301c030440a0380b7
  | 8, 0, 0 => 0x75e403044090040e02e00001c3300c1a044090280b8000e900c110240a0388502e00001c03046fd0280e02c3580000700c110240a039ea02e0001c40700c110280e5940b80000700c110240a9940e02e00001c032e811024200380b80000700c11026a90280e02e0000b00700c110240a02c4180000700c110240a03a2402e00000c110240a0040e2140b80002c01c9900c110240a02e00001c030240a0386a0fc0b80000007403044090280e02dc001c40700c110f80a0380b8
  | 8, 0, 1 => 0x700c110240a0e40e02e00000c110240a0383f2140b80000700c11bf8090280e02e00001c03044090280e7200b80002c01c03044090287b02e00001c030449b0240a0380b80000700c110240a03aa802e0000007101c03044010380b70000700e02044090383b02e0009680700c11024200380b80007101c030440a0380b0360000000700c090383b0fc0b70000001c030440907c0e02dc000000700c110240a0381470007101c030440a1bc0e02e00001c0304409029390380b8
  | 8, 0, 2 => 0x700c110240a03ad002e0001c40700c1108c0a0380b800003368110240a0388502e0003240700c110280e02c3580000700c11028200380b0d600001c030440902ac80380b80000700c110240a038f502e00001c0304409029730380b80000700d95044230280e02e00001c03bfc110240a0380b80000729803044610280e02e00001c0304409029360380b800003044090280e2140b20e00001c03044090800e02c41800007044090280e055e002e00001c9900c11024200380b8
  | 8, 0, 3 => 0x710b00700c110240a02e00000c11024720280e2140b8000643240700c110240a03a00029c03068110240a0380b80000001c03044090282802dc001900700c110240a0800e8000002080700c110240a02dc000007101c031c00a0380b70000700c1108c0a0381502e00001c03068110240e0ec0b80000775c03044090280e02e00001c030440903aef0ec0b80000700c11c00090280e02e000b240700c110240a0380b80000700c110240a2e40e02e0003a403044020240a0380b8
  | 8, 0, 4 => 0x700c110240a03af702e0000000700c110383b02c357000e001c030240a0383f02e0001c4072f0030440a0380b80000700c1108c0a2700e02e00001c110240a0381502c3580000700c110240a0380b17200001c03044090286f0380b80002c01c03044090281502e00001c03068090280e0fc0b80000700c1108c0a0388502e0001900700c110240a0386a80000700c110240a0380b7760003800700c110240e0ec0b80000700c110240a0396502e0000000700c840240a0380b7
  | 8, 0, 5 => 0x1c4030440a0388502dc000b00700c110240a5480b80000001c03044090480e02dc0001c032e8090280e02c0480000700c110240a03a9e02e0000006401c03044090383b70000001c030280e0fc0b0d5c001c40700c112240a0380b80007101c03044db0280e02e0000b00700c110240a2700b80000700c11024ac0381502e00001c03798110240a0380b80002c01c03044090288502e0005e403044090280e2140b800007044eb0240a0381502e00001c03045850240a0380b8
  | 8, 0, 6 => 0x1c03044091cc0e02dc0001e0e00c110240e0ec0b80007101c030440a0040e02e00001c03044090800e0540b80022c01c03044090280e02e00001c03044090280e8d40b80000001c030440a0380b605c005d00700c110240a0380b8000001900700c090280e0fdc0001c030240a0383b0fc0b80000700c11024010380b0d600001c030440907c0a0380b80007101c030440a0380b01200001c03046950240a0380b80000700c110240a03b0102e0001c40700c11024200380b8
  | 8, 0, 7 => 0x2c01c03044092840a02e00001c0304409270200380b800007c0c03044090280e02e00001c030440902b020380b80006401e0700c110240a03a0000b00700c110240a02c3680000001c031c0090280e02dc00000c401c030440a0380b70000700cba044090383b02e00001c03044090800e2140b8000a701c030440a0386a02e0003a47101c030440a0380b80000001c03044091d40e02dc0001cbc00c11024be0380b80000700c110240a03a8d02e00001c030440208c0a0380b8
  | 8, 0, 8 => 0x7101c030440a0383f02e0007ec0700c110240a0380b8000a701c110240a0381502e00001f0400c110240a0380b800007858110240a0381502e0000000700c110280e02c1470000700cba0240a0383f02e00001ca600c1108c0a0380b80000700c11026260280e02e00001c03045680240a0380b80000001c11024200380b105c0001c0304409081520380b80000700c1a0440a0380b0d60000b00700c11008090280b80000001c99044090800e02dc000000704409028390380b7
  | 8, 0, 9 => 0x2f401c03044090280e02e0000000700c11024890388370000001c030d0090280e02dc0001c9900c110240e0ec0b80000700c110240a2f41502e00001c030455708c0a0380b80002c01ca600c110240a02e0001c40700c110280e02c8380006401c03068110240a03a00001c03044090800e02dba80000700f06044090280e02e00001c03044090280e02f058001721900700c110240a03a00001c03044090280eb2c0b80000001c030440a0399302dc003800700c110280e02c358
  | 8, 0, 10 => 0x700c11178090280e02e0000000700c1c0440a0380b70000029c1a044090280e02dc00b440700c110240a0380b80000700c110f8230280e02e0001c40700cda0440a0380b80000001c1108c0a0381502dc000000700c110280e6580b70000700d66044230280e02e00001c0304409082650380b8000000b00700c110286a02dc00190e001c03044090280e80000700c110240e0ec0b10600001c03045800280e1a80b8001b01c40700c110280e02e00001c030083e0240a0380b8
  | 8, 0, 11 => 0x2c01c030443e0240a02e0001c40700c111c80a0380b8000000b007044090281502dc000b00700d66044090280b80000001c03045580280e02dc0001c11600090280e0540b80006401c03910110240a03a00029c0700c11024010380b8000001900700c110280e0d5c0001c030440a0383b02c3580029c0b00700c110240a02e00001c030240a0383f02c4180000700c1162c090040e02e00001c0304402024200380b800007264030240a0383f02e0000b00700c1155c090280b8
  | 8, 0, 12 => 0x3044090280e215db02e00001c03574110240a0380b80000001c03044230040e02dc000000700c110800e1a80b70006401c030440a0386a02e00000007044092b00e0540b70000700c1108c0a0380b03600001c03044090280e89c0b80000700c110240a0480e02e00001c03044090280eaf00b80000729803044090800e02e00000c110240a0388502c3580000001c03008090040e02dc001900700c110240a0383b80006401c03044096980a03a00001c03045830240a0380b8
  | 8, 0, 13 => 0xb00700c110240102dc0001c0304409028750380b80000700c110240a1cc0e02e00001c0304580024010380b80000700d66044db0280e02e0000b00700c110240a02c0d80002c01c0304409028c602e00001c03044090280ec1c0b80000700c1155c090800e02e00001c03044090800e3d40b80000724c03044090280e02e0001c4075e4030440a0380b80000700cba0440a0380b0d600001c03044090280e02e4880000700d5d044020280e02e0000000700c092500e0fc0b7
  | 8, 0, 14 => 0x700c110240a03a1b02e00001c9904409028200380b8001b001c03044090280e02e00001c03044090383b4980b8000821900700c110240a02e00001c03c20110240a0380b80000700c110f8090800e02e00001c034d0110240a0380b8001cd01c03044090040e02e00000007044090800e0540b70000700d66044090800e02e0001900700cba044090280e80000700c110240a0380b88600019007044090280e0540b801c03068110240a0380b10640071c7101c030440a0380b8
  | 8, 0, 15 => 0x700f0a044090280e02e00000007528030440a0380b70007101c030240a0383f02e00001c030448d0240a0380b80002c01c030440908c0a02e00001c03044090383b0540b80000700c110280e02c410d600001c9900c110280e02c3580000700d8f044090280e02e00001c110240a0800e02c4180030901c03044090280e02e000000030449b0240a0380b70000700c11026530280e02e0003800700c110249c0380b80007101c03044090383b02e00001c030445f0240a0380b8
  | 8, 1, 0 => 0x700e38044090280e02e0000000700c112a4090280b70000700c110249c0383b02e00001cbc00c1108c0a0380b8000a700c110240a0388502e00001c030240a0383f0540b80023201c03044090280e02e0001900700c110240a0384180000700c110240e0ec8502e00001c03044090280ebc40b80000700c11024890280e20e0001900700c11024010380b80006401c9900c110240a03a00001c030440a0386ac2c0b80000700c11024200380b03600001e5b00c110240a0380b8
  | 8, 1, 1 => 0xc1108c0a0388502dc00c340700c110240a0380b80000000007070110280e02d80001c030470c0240a0380b80000700c020240a0380b01200001c03044232240a0380b80002c01cbc00c110240a02e00001c030240a2700e0fc0b800007044090280e0559e02e0000000700c11024a10280b70000001c03044090280b0d9c0001c030240a0383f2140b801c03044020240a0800e02e40001c03044095480e0ec0b80000001c110240a2f41502dc0001c030080936c0a0380b8
  | 8, 1, 2 => 0x1c03044092b80a02dc0000c11600090280e2140b80000700c1108c0a0040e02e00001c030440a0800e1a80b80000700cba044093740e02e0003a40700c020240a0380b800007044092b00a0381502e00001c03046390240a0380b80002c01c03044092240a02e0000b00700c11024db0280b80000001c030440a0380b1a1c0001c03044230280e02c048001c701c03044090280e02e00001c0300809028010380b80000700c09029520383f02e00001c030440908c200380b8
  | 8, 1, 3 => 0x7101c030440a0380b0d60000b00700c110240a0040b80000700e60044090280e02e00001c03044090280e02cc880000700d10044020240a02e0000000700c110240a2d00b70000700c116b4090280e02e0003a40700c1108c0a0380b80000700c11008090383b02e0000000700c110240a0385c70002c01c03044090280b0120000005301c030440a0380b7000072f0030f8090280e02e0000002c00c110240a2140b7000c901c030440a0386a02e00001c03024940280e0fc0b8
  | 8, 1, 4 => 0x700c11024db0800e02e0001907101c03044090280e800007068110240a0380b10600001c030448d0280e02c0d800007044090280e1a81502e00001c030470e0240a0380b80000700c3e0240a0380b0120000000700cba0240a0380470000700c110280e0540b0d600001ca600c110240e0ec0b80005301c030440a0380b0d60003a42c01c03044090280b80000700c020240a0383f02e00032407044090280e0540b80000704409028200381502e00001cbc00c11024200380b8
  | 8, 1, 5 => 0xc11024200388502dc0001c03044230280e02c8380000700c110280e2140b0d60000000700c11024be0380b70006400c110240a0388502e00001c03044090280e80c0b80000700c110240a039e002e00001c030240a0383f7200b80000700c110243a0040e02e00001c03044090280e0343580000700c113ac0a0381502e0000000700c110383b1a80b70000001c03174090280e02dc0001c0304409224200380b80000001cbc00c090040e02dc0001c03044230280e0fc0b8
  | 8, 1, 6 => 0x7c44030440a0380b0d600001c0304409080010380b80031001c03044090280e02e0001280700c110240a0380b80000001c030280e1a83f02dc000b00700c110240a0fc0b80000700c11c3c090280e02e00001c030440a2700e02c3580000700e59044090280e02e00001c03044090800e02c0480000001c1117c090280e02dc0001c03045570240e0ec0b80006401c03044090280e05600001ca600c090280e0fc0b80007601c03044090280e02e00001c03044090280e72c0b8
  | 8, 1, 7 => 0xe901c03044090800e02e00001c03044090040e1a80b80000001c03024010380b011c001900700c110240a2700e80000700c1160c090800e02e00001c0355c090280e0fc0b80000001c0304409028c602dc0001c030443e0240e0ec0b8001ef01c03044090280e02e00000007044090383b0540b70002c01c03044090280b20e00001c03598110240e0ec0b80000700c11024f70280e02e00001c033681108c0a0380b8000c901c03044090040e02e0001900700c110240a038858
  | 8, 1, 8 => 0x1c030452f0280e02dc0001c03044090280e9900b800003044090280e2140ba0a00001c030f8090280e0fc0b8000000000700c110280e0518000b00700cda044090280b80000700c110240a06c0e02e000000070240a0383f0540b70000001c03044610280e02dc0001c03598090280e0fc0b80000756803044090280e02e00001c0304489029440380b80006401c03044090295203a00001f1200c110240a0380b80000700c11024200480e02e0000000700c11601520380b7
  | 8, 1, 9 => 0x700c110240a039db02e00001c03047140240a0380b80000700c11024200380b20e00001d7900c1108c0a0380b8000072f003044970280e02e00001c03044eb0240a0380b80000700c1a0440a0386a02e00001c03044020280e02c35800007c4c03044090280e02e00001c03044090800e0fc0b80002c01c03044091c80a02e00001c110240a038154480b80000700c110240e0ec0b03600001c030440a0386a02d818000a71c40700c110280e02e00001c03044090280e5640b8
  | 8, 1, 10 => 0x700c110240e0ee3502e000000072f03e0240a0380b70002c01d7900c110240a02e00001c03428110240a0380b80000700cda044090800e02e00001ca600c110280e02c3580000700c11024016280e02e0001900700c11008090280e80000001c03024010383f02dc003800700c110280e1a80b80029f01c03044090280e02e0000007100c111c80a0380b70000700c090280e0fc0b03600001c03614090280e0fc0b80000700c110240a03a6e02e00029c0700c110240a0385c8
  | 8, 1, 11 => 0x700c110240a03aed02e0000000700c110280e5940b7000075a803044090040e02e0000000700cda024010380b70000700c1155c0a0380b0d600001c03044091c8200380b8000001c42c01c030440a02dc0029c0700c5d0240a0380b80006401ca600c110240a03a00001c030440a0386a64c0b8000e001c110240a0381502e0001c40700c116000a0380b80000700c110240a6ec0e02e00001c030440908c0e0ec0b80000700c2a044090280e02e00001c1a044090280e0540b8
  | 8, 1, 12 => 0x700c110249c5480e02e000000070440a0381502c3570000700d660440a0380b0d600032403044090280e2140b80000700c090280ea343f02e0003800700c11024890380b80000304409028200388502e00001c0304409028be0380b80000700c11024010380b68e00001c03044090280e02c228000e001c03210090280e02e00001c03024230280e0fc0b8000001900700c110280e1a9c0001c030440a0383b1a80b80000700c110240a0380bbba00001cbc00c09028010380b8
  | 8, 1, 13 => 0x700c1162c090280e02e0001900700d66044090280e800007044090280e0ec1502e000b246401c03044090280e80000038003044092700e02dc0001d7900c11024200380b8000072f003044090383b02e00001cbc00c110240a0382280000700c1a044090040e02e00000007044eb0280e0540b700003044090280e1a88502e00001c0304409028510380b80006401c030440902ac803a00001c03044090280e12c0b80006401c03045570240a03a00001c030443e0280e02c358
  | 8, 1, 14 => 0x1c40700c110800e02dc0001cbc00c090280e0fc0b80000700c11027150280e02e0001907101c030440a0380b80000700cba0440a0386a02e00001c0304580029520380b8000002086401c0304409029c0000c1102489028510380b80007101c1c044090280e02e00001c030240a0040e02c048000e001c03044090040e02e0000000700c110246b0380b70000700e84044090280e02e0001900700c110f8090280e80000700e16044090280e02e0000006401c110240a038157
  | 8, 1, 15 => 0x700c092240a0383f02e0000000700c116dc0a0380b70000700c0936c0a0383f02e00001c03044090383b02c048002dc0b00700c110240a02e00001c110240a038156240b8000005d00700c110280e02dc0000003044090383b2140b700007c5c03044090280e02e0000000700c110040e02c35701c03044020240a0380b10640000e88044090280e2140b80000700c110280e02c0d0d600001c03044092240e0ec0b80000700c11024db0383b02e00001c03047160240a0380b8
  | 8, 2, 0 => 0x6401c03046950240a03a0007340700c110240a0380b80000700c09028010383f02e00001c03044090280e91c0b80000700c110280e1a80b10600001c03b00110240a0380b800007c6003044090280e02e0003a40700c110240e0ec0b800007264030440a0386a02e00001c030240a0383f02c0480000700e8e044090280e02e000000030240a0383f2140b7000001900700c1102401039c0001c03044090040e0ec0b8000072e8110240a0381502e0001900700c110240a0380d8
  | 8, 2, 1 => 0x7044090280e0540b10600001d2c00c110240a0380b80000700cba044090040e02e0000b00700c110240a02c35800007264110240a0381502e0001c40700c110246f0380b80000001c0304409038ea02dc001900700c11024230280e8000003a403008090280e02dc000000700c11024450040b70000700c11c50230280e02e00001c03c64110240a0380b8000e901c030240a0383f02e0000000700c11024ac0380b7001741900700c110240a03a000000075e41108c0a0380b7
  | 8, 2, 2 => 0x700c090280e0fc0b20e00001ec300c110240a0380b8000e000c110240a0388502e00001c030240a0383f02e2180000743803044090280e02e00029803060110240a0380b801c03068110240a0380b012400b380700c110240a0380b80000700c110240a03acd02e00001cbc00c110280e02c35800003068110240a0388502e00001c03044090383b02c8380000001c2a044090280e02dc0001c0336809028010380b80000700c114b4090280e02e00001c03044090383b0fc0b8
  | 8, 2, 3 => 0x700cda0240a0383f02e00001c03044090800e02c3580000000c110280e2140b0d5c00b880700c110240a0380b80000700c11024010380b10600001c03044090286b0380b801c03044090280e02c0d10640001c9900c11024010380b80000700c112240a0380b0d600029c0700c110246b0380b80007101c03044090280e052000190072f003044090280e8000e000c110240a2700e02e00001c0304409a8c0a0380b801c03068110240a0040e02e40001c03368110240e0ec0b8
  | 8, 2, 4 => 0x3044090280e0ec8502e00001c030440a0040e02c358002990b00700c110240a02e00001c03044090280e02e828000c900c110240a0380b0360001c40700c111c00a0380b80000001c03574110280e02dc001900700c11024890280e8000713240700c110280e02e0001900700c11024db0280e80007101c030440a0800e02e0000b00700c111fc090280b8002f41900700c110240a03a00001c030440a0380b0103580031a01c03044090280e02e00001c03044091c80e0ec0b8
  | 8, 2, 5 => 0x1ed0b00700c110240a02e00001c030471508c0a0380b800007044090280e0540b71a0000000700c110240a2f40b7000e901c030440a0380b0d600001c030440902b1c0380b80000001c030440a0389802dc001900700c110240a0380480000700c091c80a0383f02e0001600700c110240a0380b80000700c11210090280e02e00029c0700c1108c0a0380b80007101c030440a0386a02e0000000700c11029440380b70000019003044090280e215c0001c03c6c110240a0380b8
  | 8, 2, 6 => 0x643a40700c110240a03a0001c407044090280e0540b80000700c11025bb0800e02e00001c1a0440908c0a0380b80000700c110240a03b0b02e00029c2c01c03044090280b80000700c110240a0380bc760000000700c111e40a0380b70000700c11026fd0280e02e0001900700c110240a0040e80023601c03044090280e02e00000c110240a038856580b8000c901c03044090280e03600001c030440a0386a0540b8000075e403044090383b02e00000c1a044020240a0380b8
  | 8, 2, 7 => 0xb00700c1108c0a02dc0001c030440a0380b0d48380000700c11024450280102e00001c030458008c0a0380b80000700c11024ac0280e02e00001c03045bf0240a0380b800007c7803044090280e02e00001c030440a0383f02c35800007298110240a0380b10600001c03044090040e2440b8000032e8110240a0388502e00001c030440a2700e1a80b8000001c40700c110383b02dc0001d7900c090280e0fc0b80000700eb0044090280e02e00001c030440a0386a2140b8
  | 8, 2, 8 => 0x7101c03044090040e02e00001c03368110280e02c3580002c01c03045800240a02e0001900700c110240a03883800007044090289c0381502e00000c11b1c090280e2140b80006401c03044090280e0fe00001c110240a038152140b80000700c110240a0e80e02e00001c03044090280e3a80b80000001c3300c110240a02dc000000700c1125c0a0380b7000001c40700c0a0383f02dc0001c03c20110280e02c3580000752803068110280e02e0000000700c112340a0380b7
  | 8, 2, 9 => 0x1741900700c110280e02e0001900700cda044090280e80000700c11024010381502e00001c03044090280e6e00b800003044090280e2140b1060000000700c5e0240a0380b70000700c111c0090280e02e00001eec00c110240a0380b80000700c092240a06c0e02e00026403044090280e2140b8000070443e0240a0380b10600001c03044090280e02f1f8002830b00700c110240a02e00001c110240a5480e0540b8001e101c110240a0381502e00029c0700c11024200380b8
  | 8, 2, 10 => 0x2321900700c110240a03a0000000304409028510380b70000700c18044090280e02e0000000700c1155c0a0383570006401c03044091c80a03a0001c40700c1a0440a0380b80000700c110249c0040e02e00700c110240a0040e02c4190000001c03044230800e02dc0001c03044090040e2140b80006401c03044230280e02e0000b00700c21044090280b80000001c03044091880e02dc0001c03047200240a0380b80000700c110080a0386a02e00001c0304409225520380b8
  | 8, 2, 11 => 0x19c00c110240a0388502e0001c40700c700240a0380b800007044020240a0381502e00001c03044340240a0380b80000001c03044090280e089c0000cba0449b0240a0380b8000000b00700c110242002dc0001d6b00c110240a0380b8000713800700c110280e02e00001d7900c110280e02c35800007298030440a0386a02e0001902c01c03044090280b80000700c11600090800e02e00001c0304409005520380b80000700e88044090280e02e00000c1a044090280e02c0d8
  | 8, 2, 12 => 0x700c11026db0280e02e0001c40700c110280e0ec0b80000001c110280e1a81502dc0001c03598110280e1a80b80000700c110240e0ec0b0d60001600700c1108c0a0380b800007568030240a0383f02e00001ca6044090280e0540b80000700e02044090280e02e00001f2200c110240a0380b80000700c1155c0a0386a02e000190075e403044090280e80007101c030440a0380b0520000000700d6636c0a0380b70000700f21044090280e02e0000000700d10044090280b7
  | 8, 2, 13 => 0x7101c03070110280e02e0001c403044090280e2140b8000075a803044090280e02e00001c030240a0383f02c3580006401c03044090800e02e00001c030440907c0e02c0d800007045570240a0381502e00001e0700c110240a0380b80000700c090280e0fd5902e0000000700c110280e0343570000700c11008090040e02e00001c03044090280e4500b80000700c110240a0391202e00001c03044092700e02c8380000700c110f80a0386a02e000000641c40700c110280e7
  | 8, 2, 14 => 0x32301c03044090280e02e00001c030440a038856580b800003044090280e216f002e0000000700c110040e1a80b70007101c032e8110280e02e00001ca600c110240a0384180000700c110280e1a80b03600001c03044090280ebbc0b80017201c03044090280e02e00000c110240a038152140b80000729803044090040e02e00001c03044090280e02d818000070443e0240a0381502e00001d66044090280e0540b80000700c110240a0380b68e00001c03044092500e0fc0b8
  | 8, 2, 15 => 0x700d66044090040e02e0003240700c1108c0a0380b80000304409029520388502e00001c0304423028200380b80000700c11024012e40e02e00001c110240a0381502c0d80000700c110240a1880e02e00001c030440a0386ac040b80000707403044090280e02e00001c110240a03af70540b8000bc07403044090280e02e00000c110240a2700e2140b80000700c1155c090040e02e0003a40700c11025360380b80000700c110240e0ec0bbba000a747101c030440a0380b8
  | 8, 3, 0 => 0x2c01c03044090282002e0001c40700c110280e02c418000a701c03044090383b02e00001c030440a0380b1046880000001c03044eb0280e02dc001c407264030440a0380b80000700c110240a0399302e00001c03c94110240a0380b80000729803044091d40e02e00001c03910110240a0380b80000700c115600a2700e02e00001c03044090282802c0d80000700c110f8090040e02e00001c0304409c900a0380b80000700c110240a0380b05200000007044090040e0540b7
  | 8, 3, 1 => 0x700c110240a0380d10600001c0359811024730380b80000700c1c044090280e02e00001e4a00c110240a0380b80000700c11024010380b03600001c11024230280e0540b8000072e81117c090280e02e0000000700c1135c0a0380b7000a701c030240a0383f02e0000b00700c110240a1a80b80000304409aa40a0388502e00001c03044090280e7dc0b800003044090280e8908502e00001c03ac011024200380b80002c3240700c110240a02e00001c030443e024120380b8
  | 8, 3, 2 => 0x75e403044094e40e02e000324070a8110240a0380b80000001c03084110240a02dc0001c03044090280e02f2680000700c11560090280e02e00001ca600c340240a0380b80000001c03044091140a02dc0001e0e00c110240a0380b801c03044020240a0380b01240001cbc00c110280e1a80b80006401c03044090280e0d600046c0700c110240a0380b80000700c110240a0398902e0000000700c110240e2440b700003044020240a0388502e0000000700c1108c0e0ec0b7
  | 8, 3, 3 => 0x700c11024200386a02e000000030440a0386a2140b70000700cba0452f0280e02e00001cbc044090280e0540b80000700c090280e0fd8402e00001c03044890280e1a80b8000a600c110240a0388502e0003240700c11024200380b80029d01c03044090280e02e0000000700c110240e4980b70000032403044090280e035c000002c01c03044090ec0b70000001c0308c0a0383f02dc0001c03045800240e0ec0b800003044090280e216a802e0000015b01c030440a0380b7
  | 8, 3, 4 => 0x44090280e0548502dc0000d66044090280e2140b80000700c11027280280e02e00001c03044090280e02f27800007044092240a0381502e00001c11024db0280e0540b80000700c11028010386a02e0000007101c1c0440a0380b700003045570240a0388502e00001c030240a0383f91c0b80025a01c03044090280e02e00001c03046c70240a0380b80000700c110280e1a80b0120000002c01c030240a0fc0b70000700d800240a0383f02e00001c030440908c010380b8
  | 8, 3, 5 => 0x704409028010381502e00001c030445d0240a0380b8000072f003044090040e02e00029c0700c110280e02c3580000700c1a044230280e02e0000000700c11024dd0380b7002c51c40700c110280e02e00001c032e8110240a0380480006401c03044090383b02e00001c110240a0381502c0480000001c030240a06c0e02dc0001c03044090280e02d7b80000001ca6044090280e105c0000c110f8090280e2140b8000e901c030440a0386a02e00001c035e0110240a0380b8
  | 8, 3, 6 => 0x1c03044092500e02dc0001c030440a0386a0fc0b80000700c11024db0040e02e0000b00700c1a044090280b80007101c030440a0388502e00001c03044090280e02f2a80006429c0700c110240a03a0003240700c111e40a0380b8000e901c110240a0381502e00001c030440a0386ac1c0b80000001c03024200383f02dc0001c03044090280e02cad80006401c030240a0383f02e0003800700c1108c0a0380b80000700c11ca4090280e02e0001c40700c110280e0540b8
  | 8, 3, 7 => 0x2e201c030240a0383f02e0001c40700c11029520380b80000700c11024010380b01200001c03044092b80a2700b800003044090289c0380b0360003802c01c03044090280b801c03044090280e02c0d01240029c0700c1135c0a0380b80000000c11024010388502dc0001c030472b0240a0380b80000700c110280e1a80b20e0001c40700c110289c0380b80000767003044090280e02e00000c110240a0388502c0d80000752803044090280e02e00001c0304409224010380b8
  | 8, 3, 8 => 0x7044090280e0540b20e0008d80700c110240e0ec0b8000000b00700c110280b0d5c000007101c030446f0380b70000700cda0440a0386a02e0000006401c03044230280e70000700c110240a0389102e00001c110240a0383f0540b80000001c03044094e40e02dc0001c03044230280e0ec0b80000700c116000a0380b0d600000003060110240a0380b701c0304409028010380b036400001741900700c110280e70000700f2c044090280e02e00001c03044090280e104048
  | 8, 3, 9 => 0xe001c03044090800e02e0003240700c5e0240a0380b800007368110240a0381502e00001c03044092240e02c8380000700c110240a0392602e000000640b00700c110240a70000700c1a044090800e02e0000b00700c110240a0ec0b80027801c03044090280e02e00000c11024230280e2140b80006401c03045800240a03a00001c03654110240a0380b80000001c1c044090280e02dc0001c0304409004120380b80000700c110240a0380b71a0003a40700c11024010380b8
  | 8, 3, 10 => 0x7cb403044090280e02e0001900700c110280e02c35800007044091c80a0381502e0000000700c110240e3d40b70000700c110240e0ecea02e0003240700c11024620380b80005301c03044090280e02e00001c03044090040e0fc0b800003044020240a0380b0360000007101c030440a0381470000700cba044230280e02e00001c03045bf0240e0ec0b8002c501c03044090280e02e0001c40700c110080a0380b800007044092240a0e40e02e0000000700c11025360380b7
  | 8, 3, 11 => 0x700c110240a3740e02e0000005801c030440a0380b7000c901c03044090383b02e00001c0336811024010380b8000001900700c1102420039c0001c03044090800e0ec0b80000700c11cb8090280e02e00029c07068110240a0380b80007101ca600c110280e02e0000b00700cba044090280b8000bc00c110240a0388502e00001c03044090280ebc00b8000072f0110f8090280e02e0000000700c110800e02c3570000700c11024010380b20e00001d7900c110280e1a80b8
  | 8, 3, 12 => 0xc901c030240a0383f02e00001c0304409082d70380b80000700c110240e0edbe02e00001c030240a0800e0fc0b80000000c110280e2159602dc0001c03044230280e02c4180032f01c03044090280e02e00001c9900c116dc0a0380b80007101c03045570280e02e00001c03044090383b1a80b80000726403044230280e02e00000c11024890280e2140b8000075e4110240a0381502e00001f1100c110240a0380b8000030440936c0a0388502e0007840700c110240a0380b8
  | 8, 3, 13 => 0x7101c110280e0540b70007101c03598110280e02e00001c03044090280e02dba80000700c11024940280e02e00000c110240a0388502c0480000001c030440a2d06a02dc00000070681108c0a0380b70000700c11024720040e02e0000000700c110246f0380b7
  | 9, 0, 0 => 0x1c0304409028010380b801c03044090280e02c04800003044090280e2140b701c03044092240a0380b801c030440936c0a0380b801cbc00c110240a0380b801c030440908c0a0380b80000700c11024010380b701c03044090280e02c0d801c030443e0240a0380b800007044090280e0540b701c03598110240a0380b801c03045570240a0380b80000700c110280e1a80b701ca600c110240a0380b801c03044020240a0380b8
  | 9, 0, 1 => 0x3240700c110240a0380b801c0304409028200380b80000700c11024200380b71900700c110240a0380b80002c01c03044090280b701c03045800240a0380b80000700c1108c0a0380b729c0700c110240a0380b801c03044090280e02c3580007101c030440a0380b701d7900c110240a0380b801c03044091c80a0380b801c03368110240a0380b801c03044090280e02c83801c03044090280e0fc0b83a40700c110240a0380b8
  | 9, 0, 2 => 0x1c0304409029520380b801c03044090289c0380b801c03044090280e2140b801c03044090280e0540b81c40700c110240a0380b801c03044090280e02c41801c9900c110240a0380b801c032e8110240a0380b80006401c03044090280e701c03044090280e0ec0b80000700c110280e02c3573800700c110240a0380b801c03068110240a0380b80000700c090280e0fc0b70000700c110240e0ec0b701c03044090280e1a80b8
  | 10, 0, 0 => 0x700c110240a0380b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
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
  | 0, 0 => 0xffff000000003fffffffc01980000000fc1e06407c07cc0003ffffe00000000000f600007fe003ff800000000000000fffff8003ffffc003fe0000000000007f8007ff800000078001e3000000f3cf67fff800003f060000000000
  | 0, 1 => 0x1e00078c000003cf3d9999833036cd5e665965966ffffc0000000000000000000000000000001ffffe001f3ffffffffffffc0000000001e1e03c738f190079e79e7bbfc0380f81fc3f0fc0fc0f980000fc0d800000000001ec
  | 0, 2 => 0xe03e00000000000000000003c000ffe000007fffb3fffc00001fff00000fff007ffff01f03f860000000000cc0000000660f03203203e600003c000000000000007b00003ff001ffcff000ffffe0000701f00001ffffe00000
  | 0, 3 => 0xffff1e39c78c803cf3cf3dc00003f83ffffffffffffffc000000000000ffffffff000000701f00001ffffe001f30000ffc007ff000003cf3d80000000000007ffff800003ffff80f8000000000000007fff800000001ffffe00000
  | 0, 4 => 0xfffe07ff00000000001fffe00000cc180000000000000000000000fffff000c98000001c0000001e78001e20000e03e00003c3f00003e60001fffffffe0000000000000006606c000fffff000cd80000f1ce000001e78001ee
  | 0, 5 => 0x1f81b0003332c8003ffe1e000700f010079e79e0000003ff001ffcff000000f87fff8cc0db357ffffffff9bffff00000000000003cf0000001fffff0007ffff800000000380f80000fffc0ffff9ffff8cc0db357999659659b
  | 0, 6 => 0x1fb9f000003cf0003ddfffe33036cd580000000003fc0380f81fc3000000000000007fe003ff9fe000001fccccc1981b66affffff2cb37980000000fe1e06407e07cc000380f81fc0000000000000007ffffc0000000000000
  | 0, 7 => 0xffff003ff800c03ffc000060001ff8000007f8000007f3ffff80f80000ffffffff007878001c0000001e79e79e20f0fe1c638737fc30c30c23ffffffffffff8000079e7b00003ffffe00000f3c000f77fff800003f07fffffffff3
  | 0, 8 => 0xe03e00003fc000003e1fffe3f036fdd8000079e7b333307e06dfbbcccb2fbeff8000700000001fe001ffff000001f8007ee000003cf3d80000000000007ffff8000000003ffffe00000000000000000001c0000001e7800000
  | 0, 9 => 0xffff1fc1ffffc00003ffc19980000000fc1e06407c07cc00007800000000000000f666660fc0dbf760000000000ffffffffffffc00003ffffe0001ffffffffffffffffffffffc7f07ffff00000fffff80007fe003f81fe000001fc
  | 0, 10 => 0xe00000003fc000003e00001c0000fe07f8007ff8000003fff80000ff000000fe0000700003f800000000000ffffe03e07f0ffffffffc01fe01c07c0fe180000000003fffc0000000000f3cf3c0000000fe003ff800001fffec
  | 0, 11 => 0xfffff8003fc000003f80001ff800ffe7f8007ff8000003ff000000ff000ffffe7ffffffffc0000000000000ffff1981b66affc003fff300001c07c0fe000000000003333000001f83cccb2fbef9fffff01f00001fffffffff3
  | 0, 12 => 0xe03e00003c3f00003e60000000000007ffffffffcc00007f07e03cffffffffff8000000000001fffffffffffffffffffff0c0000000001e1e03c738f190079e79e003fc0380f81fc3f0fc0000f987878f031fc6200187e79ed
  | 0, 13 => 0xf0f000380780803cf3cf3c599983f83fcdfe665965967ffffc7e06dfbb000000000000007fffffffe00001ffffff0f01e39c000003cf3cf3dc01fe3f83f01e0781f81f8303c3c78e71e32ff0c30c3f70000701f000000000000000
  | 0, 14 => 0xfffe07ff3fffffffffffffe007ff001fffffffffffc3c078e71e3200f3c000f70000701f00001e1ff8001f3f0001e38078c803c03cf3ddfe0000000000787e07e0003ffff80f81fc3fffffffff98000700003f81fe001ffff0
  | 0, 15 => 0x1980066a3fc003fff3000003f0360007ffff8007ff33306606d9abffffffffcdffffffffff3560000000000f0f018018608803cf3cf315fffe3f73efdd80000000003fc0380f81fc3f0fc0fc0000000701f00001ffffe001ff
  | 1, 0 => 0xffffe03e07f0ffc003fffe1fffffffffffffffff8007cc0003ffffffff00000000ff80000f0003c61fe001fffecf0f01e39c78c80000000001999833036cd5fffffffffff33307f07f9bfffffffffff80007fe0d8001ffffe001ff
  | 1, 1 => 0xf0f01e39c78c803cf3cf3c5ffffff836fff80000000003ffff80f81fc3f0fc0fc0f9f8780f1ce3c0401e78001ee00001fb9f0003ffffc003fffe0000000fc1f87e07e07cfffffffffffff00f3cf3cf70000001ffc007fe001ffe03
  | 1, 2 => 0xe03e07f03c3f03f03e7ffffc3fff001fffff80004fc3c078e01e3200000f3cf67fff8f1fffc6601fffe79ef0000fffff8003fffffffffffe01c07c0fe1f87e07e064fffff87ffe1cffffff0c309fffff01f00001e1f80001f3
  | 1, 3 => 0xf0f0e1c63f8cbfc30fcf0220001c07c00000079e00078bffff80f81fff0000000000787800000000001e79e7800ffff000000003fc003ffc01fffe3ffff01f807ff80003fc3c3fffffe32ffffff3cffffff8fe0ffffe1e07fffe0c
  | 1, 4 => 0xfffffffff8003fffffffffffffffffffffffffff8007fc000380f80000fffc0000f9ffff8fe0fffff99965fff9fffff1981b66affffff2cb360001f3000ff47f8007fffe3fc0000001983f0fc0fc0c9f8780f1ce3c0401e79e79ee
  | 1, 5 => 0xfe0007fc3fc003ffff9f9f833036cd5e67df7df66ffffc78e71e3200000000007fff8f1ce3ffe01e79fffee0000ffc007f03fc003ffff80001fffff000000007ff803ff306606d9abfcff2ff2cdfffff01f03f800000000000
  | 1, 6 => 0xcccc1f81b7fff332cbffffe00003c700f180079e79e7b8000078ffe00000fff000f7e67f8fe0ff37f9f97f97f9ffffffffffff0fffffc003fffe01c0000fe1f87e07e07cffffc7ee7dfbb00f3cf3cf700000f0003ff800001e79ec
  | 1, 7 => 0x3cf00000003c738f180079e79e7bbfffc6606dfffcccb2fffcd80007fffffff9ffffffffff0000fe3fc000003cf0003ddffffffffffffff8007ffff000000000000000000f3c0000007ffffc079ffffe001ff
  | 1, 8 => 0x1e39c000000000003d80001ccfc932a00000000190000078e7000000f3c000f7007f8fe0fc079ffffffffffffff003ff800ffc003ffff80001fffc00007ffff8007fffc007f07e03cf0fc0fc0067878000000001fffffffe00
  | 1, 9 => 0xffe001fff03c00fff03e00001c07c0000780000007c0000380180000ff0c30000880007ffffc001fe000000000000fffff8003ffffc003e60001c07c00007ffff8007c3ffffffffffffffffffff007fffffe003ff80000000000
  | 1, 10 => 0xff00e03e00003c3f03f03e60001ff800cd47f8007ffff0000000000000ff000fff0000007fe003ff9fe00000000ffffe67e4fffc00003ffcc800003c000f18000000007b00003ffffffffffffffff006600000003f060000000000
  | 1, 11 => 0xff00e03e07f0fffffffffe60001fffff0007ffff8007ffc3c078e71e3200000f3cf67f800cc003357fff81fff9b0000e00007f03c0003f03e1e1e1fff38fff7ff9e7ffffb33307e06dfbbcccb2fbeffffff800000007ffffffffff
  | 1, 12 => 0xfffffffff800000003fffffe1e03c738f190079e0007880003ffffe000fffff000cd8000701f03f81fffffffff3cc00000007e0fc3203f03e7fffe00000fff807fffff80c0003e6fec000fffff000fdffff8f1ce3c65ffffffffee
  | 1, 13 => 0x780000003cf3c01e1e3c7380e68079e061fbbffffe6fedfeb000000000078780f1ce3c6401e79e798affffe03e07fffc3f03fffe60001c38000e67f800061843ffffff001ffcfffffffffe7fff8cc0db35601e79e798a
  | 1, 14 => 0xffff000000003c3f03f0001fffffffc0fff80000000003ffff8718ffffff0c3fff08ff80701f000000000000000cc00000007e0f032032032667fffffff03e1f9bf83f833ffffffffffff00000000067fff800003f8600001ffe00
  | 1, 15 => 0xfffffe3fc7fcc03cf3cf3dde1e000700f0100000000003fc0380f81983f0fc0fc0f9ff80701f03f87ffffe0000000001e00078c000003fffd80001ff800ffe000000007b00003ffffe00000f3c0000000000cc0db351ffffffff9b
  | 2, 0 => 0xf0f01e39c608803cf3cf3dde1e03ff3ff1f0079e79e7b803ff80f8003cf0fc003ff98000000003fffffffe000000000e03e00003ffffc003c400003f83f01e000000007fc0003f8ff0000fffff000ffffff801f0000601ffe00003
  | 2, 1 => 0x1e39c000003cf0000000001fffffffe7ffff8007ffc3c380f81e02ffffff3cf980000cc0d8001999640019b0000e03e00003c3f0000001fe00000000007ffe07ff803c3c078e01e3200f3cf3cf77ffff0fffc39fffffe18613
  | 2, 2 => 0xf00f01f83f8383fc0fc0fc5ffffc07c0fe18079e79e7880003f8001ff000000f3cf67fff801fffffe01fffffe03ffff1e0007ffc00003fffd8000000000ffe000007ff803fffc6606d9abfffff000cde6660cc0db357ff965fff9b
  | 2, 3 => 0xf0fffc7f87f7fc30c30c3a00003303600000000000003ffff80f81e02000000000078787fffffffc0000000000ffff000007fffffffffffffe1e03c738f197f861861844000399f92654ffffffffffffff8f0003c6000001e79ec
  | 2, 4 => 0xf00000380780803cf3c03c40001c38c70007f86180004400000000000000000000f00787f0e31c39a01e79e79eeffff000007ffc00003ffffe000000000fffffffffffffffffff8ff1ff3000000000000007fe003ff801ffe00003
  | 2, 5 => 0xff00e03e07f0fc0003f03e00000007ffffe007fffff80fffc000000000f0ffcffc007f80000000001ffffff8000ffff1ff9ffffc03cf3fffddfffe000000007f800000000000000000000c0c80000f9f87870e31c39a01e79e7811
  | 2, 6 => 0xfc00000007e0f03e03e03e7e1e03c000f180079e79e7b3fc0380f81fc30f03f03f0600007fe000001ffffe001fcffff1e39c000003cf0003ddfe01c07c0fe180000000003c3c387e701cefff3c0c3097fff80000000001e7800000
  | 2, 7 => 0xffc000003fc000003f80001ff83fffe7f8007ffff3fffc0000000000000000ffff80001c03f07e1f81f81f3ffffe03e07f0fffffff03e60001ff800ffe7f8007fffc3c00078e71e0200f3cf00f77fffffff03ffffe001ffffc
  | 2, 8 => 0xffffffc007ff003ffc003f9ffffff800001ff8000007f333307e06d9abcccb2cb2ffff80701f03f8601e01e01e2ff001981b660fffffff03361e1fc00c00e0ff861861847c3c3f8ff1e32ffffff3cffffff8cc0db357e1f81f8193
  | 2, 9 => 0xffff000007fffffffc003ffffe1c07c0fe18079e79e003c3c060e61e2200f3cf3cf57fffffe3ffffffe187ffe1df0f01981b608bfffffcf337fe01c07c0fe1ffffffe07cffffc00ffe00300ffffff01ff80701f03f87fe001ffe00
  | 2, 10 => 0xfffffffffffffc3f03f03e7fe01c07c0fe1fffe07ffffc0003ff001ffcff000fffcc7ffff01f03f87ffffe001f3fff018018668fc3ff3ff337e00000700f010078078078bffffffffffff00000000ff80000fe0ffffe000000000c
  | 2, 11 => 0x1fc1f80033f2fc0033fe1e03c738f190079e79e7bbfc0380f81fc3fffc0ffff9e600000003307e1f81f81f3ffff1fc1f80f3fffffffc19fffffffff001fffff8007fc000000ffe00000fff00001fff8701f03f87e1ff9ff9f3
  | 2, 12 => 0xffff000000003fffffffc01fe01fffc0ffffffe07ffffc00007f07e03c000000000600000cc0d8001ffffe001ff0f0fe1c638737ffffc30c2799983f836cdfe7e5965fe7ff3f06606dfbbcccb2fbecdf8780f1ce3c6401e7800000
  | 2, 13 => 0xcccc1981b66af332cbefb361e1fc38c70007f861861847ff306606d9abfffffff2cdf8780f1ce3ffc01e79fffee0000ffc007ff3fffffffff80001ffffff187fffff9e7fff3f06606d9ab000000000000007f1fe0001e1ff8001ff
  | 2, 14 => 0xfcfc1f81b7eef33efbefbfffe01c07c0ffff87e07fffcc000380f8000000000000f9ff80701f03f87ffffffffffffffffffffffc03cf3cf0000001fffff0007ffffffffffc3c078e71e3200f3cf3cfff8780f1ce3c6400000001ec
  | 2, 15 => 0xf0fe1c638737fc30c30fffffffc07c0ffff87e07e07cfffffffffffff00000000007ffff01f03ffffffffffff300000000000000000000001999833036fd5e66597d97effc03ffffffc3ffffffc0fff8780f1ce3c65ffe79fffee
  | 3, 0 => 0xcccc1981b7fff332cbfff360001c07c00007ffff8007ffffff80ffffc3f0ffffc0f9ff80001f0000601f8000003ff00fe3fc7f0fc3ff3f03ff99fe3f83fcdf8000000000003fc7f07e03c00000000007ff87f1fe3fe7e1ff9ff9ff
  | 3, 1 => 0xfffffffffffffffffc0000000003c700f180078079e7bbfffc7f07e03c0000000000000070e000001fe00000010ff00fe3e07fcfc3f03ff3fe000000000f0000000780783c3c000001e3200000f3c00007f8fe0fc0781e07e07e00
  | 3, 2 => 0xffff000000003fffffffc000001c07c0fe1800000007cc0003fff81ffcfffc0fffffff87f01f03f87fff87f87f300001fc1f80003c0fc000181e1fc38c70e6ff861fff847c3c078e7000200f3c000f77fff8cc0db357ff965fff9b
  | 3, 3 => 0xf00000380780803cf3cf3ddfe0000000fe1800007e000333306606d9ab000000000000007ffffffffffffe001ff00001e000000003cf0003d800003f83f01e000000000000003ff001ffcff000f3cfe7f80701f03f87ffffff81ff
  | 3, 4 => 0xffff1f81b7eeffffffffffe000000000000787e07e07cfc3c000001e0000f3cf3cf000000fe0fc000000000000c00001e00078c00000000001999833036cd5ffffffffe6f33307f07f9abcfcbfcb2cf80007fffffffe00000001ee
  | 3, 5 => 0xfffff8003fff00003fffe01c07c0001f87e00007cfffffffffffffff000000fe078070e31c383fe18618011f0001e39c780803cf0003ddffffc07c0fe1f87fe7fe7cc003c7f07e03c0f00300306787f8ffcffc7c01e79e79ee
  | 3, 6 => 0xf000e03e0780bc3f03c03e7e0003c738f190079e79e7b800007f07e000fffff0000666660fc0dbf77ff965ffffff0f01e39c78c803c03cf3ddfffe007fffff807ff80000c03fc7f07e03c0f03f000067fffffff03fffffffffffff
  | 3, 7 => 0xff0fe1fe3ff3ffff0ff0fe61e01c00c00e0f80600600443c0380f801c1f0fc00c0f9ff80701f03f8600001e01e0ffffffffffffc03cf0003dc00003c73800000000000003c3c078e71e3200000f3c00000000000000001ffe00003
  | 3, 8 => 0xfffffffffffffffffffffe7fffe00000fff80000000000cccf81f920443334d041007ff8701f03f87ffff9ffff3ffff1981b66af33fff2cb360001ff8c7ffe7f861fffff7ffff8718e1cdff0c30c3088000701f00001e1ff8001f3
  | 3, 9 => 0xff1fc1f80003c0fc0fc19fffe3f83f01e7fffffff803fffc78001e30fffffffff600780fe0fc0601e07e0780c000f01c0380303c00c00c01e1e03c738f190079e7fffb8000078e71e0000f3cf00f77fff80000000001ffe00000
  | 3, 10 => 0xf0f0ffffffffbffffffffffe1e03c738f190079e79e7b800007f07e03c0f03f03f067ffff01f03f81fffffffff3ffff1981b7ffc00000000000001ffffffff800000007fc3c3f87ffe1cfff0c30c30980007fe003ffffe001ffffc
  | 3, 11 => 0xf0f01e3fff8cc03cf3cf3dfe1fe3c738f1f0079e79ffbbc3c3ffe71ffe000000000066660fc0dbf77999659659b0000fffff800000000003ff999833036cd5e67df65966fffc380f81ff3f0fc0ffcf9e6660cc0db35799fff9659b
  | 3, 12 => 0xcccc1981b66afff2cbfffffe1e1ff800ffe7ff9e7ffff00003ffffe000f0ffc000ffffff8f1fffc6601e79e79ee0000e67e49950ccd34d34c9ffffc07c0fff800007ff803fffc00001fffffffffff007fff80000000000001ffe00
  | 3, 13 => 0xf0fe1c638737fffffffffffe01c07c0fe1f87fe7e07cfffffff06dfffffffffffffffff8cc0db357ffffffffffffff1981b66aff3fcbfcb361e1e000000e680000061803fffc78e71fff00f3cf3cf77f80000000001fffffffe00
  | 3, 14 => 0xffffffffffffc03ffc003fe0001c38c70e67f86186184733306606d9abccfbefbefff8780f0003c6000001e79ec00ff1fc1f80f0000000fc19fffe00000fffff861fff847ffc380f81fc3fffffffcf9ffff8f1ce3c6401e79fffee
  | 3, 15 => 0xfffff8003ffffc003ddfffe3c7fffff807ffffffbfffc078e71ff300f3cffcf7667f8fe0ff37f999659659bfffffffff8003fffffffc01fffe3c738f19007fff9e7bb33fc6606d9bfcccb2cbfcd8000701f0000001e00001e2
  | 4, 0 => 0x3fffffffc000001c07c00007fffffffffc3c3f8718ffffff0c30c308fffff01f03f87ffffffffff0000000000003fc30c30c221e1fff8c7ffeff861fffff733306606d9abfffffcb2ff80000f0003c6001e79e79ee
  | 4, 1 => 0xccff1981b66af3f2ff2ff361e1ffffff0e6fffff861ffffffc00000000fff3cfff000000701f03f87e0001f81f300001e000000000003cf3d9999833036cd5e665965966fc3c078001e3200000f3cf67e7e0cc0db357fff7dfff9b
  | 4, 2 => 0xf0f01e39c78c803fffcf3dfffffff800fffff8007ffff0000078e71e3200000f3cf700000f1ce3c6401e78001eeff00e03e07f0fffffffffe7fe01c07c0fe1f87e07fe7cfc3c078e71e3000f3cf3cf7000070e003ff9fe001ffe10
  | 4, 3 => 0xcccc1981b66af332cbfff37fffe3c738f198079e79e7bbfc0380f81fc3f0fc0fc0f980000f1ce000001e79e79ee000000000000000000003ff9f9e33036cd5ffe79e79e6c000078e7000000f3cf3cf700007ffffc001ffffe001fc
  | 4, 4 => 0xff0000000f0000000fc01e1e1ffffff190079e79e7bbfffc6606d9abcccb2cb2cdffffffffffffe00000001ff00001fc1f80f03c0fc0fc1801fe3f83f01e0780001f833fffc00ffe00300000000007fff800003ffe00001ffe00
  | 4, 5 => 0x303e67e49950cc104104c800003c000f187f8007ff8003c3f8718e1cdff0c300008ffffffe000001fffffffffc00001e0000003fc003fffd9ffffc3ffffffffffffff84ffffc00ffe00300fff000fffff80f1fe3c6601ff9e79ef
  | 4, 6 => 0xcccc1981b66ac0000000001ffffc38c70e6ffffffff8443c3c00000000ff0c30c3000787f0e31c39bfe000186100000ffc007ff3c0003ff3f80001ff800ffe7fffffffffffc0380f81fc3fffc0fc0f9ffe60cc0db357fffe5fff9b
  | 4, 7 => 0xf0f01e39c78c803cf3cf3d9e00000700f010078079e78bfc0380f81fc3f0ffcffcffffff800000007fffffffe000000ffc007ff3fc30fffffbffffc07c0fe1f87fffe07cfffffffffffffff000fff0078007ffc03ffdffe01ffffe
  | 4, 8 => 0xf0f00039c000803cf000005fffe00738001007ff800008000078001e3000f3cf3cf60000000000001ffffe001ffffff1981b7fffffffffff37e0003c700f190000079e7b3ffffffffffff000000000078780f1ce000001e78001ee
  | 4, 9 => 0xccff1981fe6af332ff2cb37fe01c07c0fe1f87fffe07cc0003ff001ffc00000f3c007ffff01f03f87e1f81f81f3fcfc1981b66af332cb2cb37fffffffff0007ffff8007fffc0380f81fc3f00c00c008f8787fffffc640000000000
  | 4, 10 => 0xcccc1981b66aff3fcbfcbf7fe01c07c0fe180000000000000078001e3000000f3c0078780f1fffc6401fffe79ef0000fffff8003c3f00003e60001c07c0fe1f87e00007cffc0380f81fc3fffc3fc3f980007ffffc001ffffe001ff
  | 4, 11 => 0xffff1981b66af33efbefb360001fffff0007ffff8007fc000380f81fc3000000000000007ffffc001ffffe187fff0f0ffffff8cbffffc003fffffe3c7380007ffffffffb80003fffffffcff000ffffe00000f1ce3c6001e78001ee
  | 4, 12 => 0xffff1e3ff800c03ffc003dffe01c07c0fe18078000078800000000000000f3c000007fff80000000600000000000000e03e00003c3f03f03e600003f83f0007ffff8007fffc0380f81ffff0fc0fc0f980000f1ce0001ffffe001ee
  | 4, 13 => 0xffffe03e0780bffffffffe61e1e000c7000800618000040003ff001ffcff000ffff600000fe0fc00000000000000000ffffffffc00000003f9fffe33036fffe665965966c3c3f870001ccff0c30c3087ffff01f03ffe0000000000
  | 4, 14 => 0xffffe03e07f0fffffffffc5ff9833036ff5e66597f966ffff06606d9abfcffeffecd807f8fe0fc078000780780cffff000000003ffffff0001ffffc3fff0e7807ff80004f33f07e07d9bbcccbecbecfff80000003f8781901f8193
  | 4, 15 => 0x1e39c78c803cf3cf3ddffffc07c0fe1f87e07fffcfc3c078e7000000f3cf3c007e7e0cc0db357ffffff7d9b0000ffc000003fc003ffc000001ccfc932a0000000000003fc7f07e03c0003f000067fff801c03c05ffffffffe2
  | 5, 0 => 0xf0001e380780803c03c03dc0001ccfc900000000000193c3c07800000000f3cf3cf67878000000001ffe79ffe00fffffffffffffffffffff360001ffffffff8000000000000007e001fb8ff000ffffe7fff8cc0db35799965fff9b
  | 5, 1 => 0xf0001e39c000003cf3c03dde1e1fff38fff7f8007ffff3ffffffffffff00fff00001800070fffc001ffffe0001300001e39c78c000003cf3d800003c000f00000007807b00003fffffffc00000000ff80007fffffffffe001fffff
  | 5, 2 => 0xff00e03e07f0c00000003e7fffe000000007fffff9e000000000000000ff000ffffe00007fe003ff9fe001ffffc00001981b0003ff2c800337fffe000000007fffffff80c0003ff001ffcff000fc0fe7f807fffffffe0000000000
  | 5, 3 => 0xffffffc007ff3fffffffc0001fe0003f0000001f800003fffff8ff1ff3ffffffffffffff8fdcfbf77fffffffffff0f01e39c78c803cf3c03dc0001ff800ffe7f8007fffffffffe6fedfebfffffffffdf878701f00001e1ff9e79f3
  | 5, 4 => 0xffff000000003fff03ffc01999833036fffe665965966ffffc00000000f0ffcffc0066660cc0db357999659659bf0f0fff9c7ff803cf3cf3dc6667ccfc932a000001a699333306606d9abffcf3cf3cd80007fffffffffe186187ff
  | 5, 5 => 0xffffe03e07f0ffff03fffe7fe01c07c0fe1f87e07e07cc0003ffffe000fff3c000ff7f80701f03f87e1f81f81ff3333e67e4995000d34000c9ffffc07c0fe1fffffffffc3c3c3ffffffff00f3cf3cff80000f1ce3c6400000001ee
  | 5, 6 => 0xffffffffffff000000000000001c07c00007ffe00007cf33306606d9abffcb2cb2cdffff801ffc00601ffe00003f000e03e07f0c03c03c03e7fffe33036ffffffffffffffc3c078e71fff00f3cf3cf700007ffce3ff9ffe79ffffe
  | 5, 7 => 0x3fffffffffe0001ff800ffe7f8007ffff3fffc00ffe00000fff0000180000000000001e07e07e0cf0f01e01878c803cf3cf3dc1fffc38c70feff86187f847fffc00ffe00300f3c000017f80701f03f8601f8000003
  | 5, 8 => 0xff00fffffffffc3f03f03ff999833036cd5e66596597ffffffffffffc3ffffffffffff80701f03f87e1f81ffff3f000ffffff80bfffffc03ffe1e03c000f180079e79e0003c3f8718e1cdff0c30c3007fffffe003ff9fe001ffffc
  | 5, 9 => 0xcccc1981b66af3f2ff2ff3fffffc0000fe07ffffffffc0000000ffe0030000000001e6678ce0df35f9f9679679b0000e1c63873400000000220001ff800f187f8007ffff3c3c078e71e32ffffffffff800000000000001e79e79ee
  | 5, 10 => 0x380000003c00003c5ffe1c07c0fe180000000003fc0380f81fc300000fc000000070e31c39bfe18618611ffffe1c63873ffc30c30c23ffe1c07c0fe1f87e07e07cffffc78e71e32ffffffff00000000000000000001ffe00
  | 5, 11 => 0xf00e1c600737fc30030c23fffe000000007fffffff847fffffffffe3200000000007fffffffff357ffffffffff0000ffc007ff3c0003f03e1fffe00000fff800007ff803fffc00ffe00300fff0000078780f1ce3c6401e79e79ee
  | 5, 12 => 0xf0f01e39c78c803cf3cf3dc0001ff8c7ffeff8007ffff40003ff001ffcff000ffffe787f8f1cffc6401e7fe79ee00001e380000003c00003ddfffe007ff001ffffffff80c3fff871fe1cdff0ff0c308ffff800003ffe00001e7800
  | 5, 13 => 0xffffffffffffffc30c30c221e1fc38c70e6800000000003c3fffffffffff0c30c3fff8787ffffc001fffffe79ff0000ffffffffc03ffc003fe0001c07c0f00787e07807cfffff80f81fffffffffffff8000000000001ffffffffff
  | 5, 14 => 0xffffffffffffc00003ffc01fffe3f83ffff80000000003fffc7f07e000ffffffff067fff800000001ffffffffff00001981b000333ef8003379f9e33036cf7e6659679e6c000000001fff000000000000007fe003ff800000001fc
  | 5, 15 => 0xfff0ffffc7fffffff3fffffe1e1fc738ff97879e7fe7fbffc3f8ff1ff300f3cf3cf77ffff01f03f87fffffffff3ff0fe03e07f3fc3f03f0fe6000000000f007f8007fff83fffc00ffe003fffff0c309f8000f0003c6001e01e79ec
  | 6, 0 => 0x1fc0000f03c0000fc19e1e1fff38f197ff9e79e7f80003ff000000000000000078780f1ce3c65fffffe79ee0000fffffff03ffffff03ffffffffffffff8078078078803fc000000000f03f03f007ff87f1fe3fe7e1f81f81f3
  | 6, 1 => 0xfff01e39c78cbc3ff3ff3dc0001ff800fe07f8007e07f3fffffffffffffffffffffe0000000000001fe0000000000f01e01c00c0000f00f019fe01fffc0fe1fffe07e07ffffffffe71ffeffffffffff7f807fff03ffffe001ffffc
  | 6, 2 => 0xf0f0000000003fffffcf001fffffffffffff87fe7fe7fffffffffffffff0fc0000f9f8787f1fe3c65e1ff9e79fffff0fffffffcffffffff3fffe01fffff0007fffffe07fffc03ffffffc3fffff000ffffffffffffc65ffffffffff
  | 6, 3 => 0x1fe01ffffffffffffffffffffc03fff81fff000000000078780f1ce3c6401e01e01e2fffffffffffffffcf3ffffdfffffffffffe7fffffffffc0003fff80000fffc0000ffffffffffffffffffffe79ff
  | 6, 4 => 0xf0f00000000000000000001ffe1fc7f8ff980000000003fffffffffffffffc0ffffffffffffffffffe1f81f8000fffffffffffffffffffffffffffffffffffffffffe07fffc03ff001ffcfffc0ffffe7f807fff03fffe1f81f81f3
  | 6, 5 => 0xfffffffffffffffffffffdc0001ff800f187f80079e7f3ffffffffffffffffffffff80007ffce0001ffe78001feff00fffffff0fc3f03f03e7fe01ffffffe1800000000000003f8001ff0f0000ffcfe7ffffffffffffe0001f81f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff95656d5f3fffffffd59b800d5352fc1e86c07c07ceaaabffffea83fffff514ffaaaaffe803ff9540015d750aaaafffffaa0fffffd453feaaab2a800abe7fa8a7ffab1414178401e3055514f3cf67ffffffffffff555d75d753
  | 0, 1 => 0x5555df5007df3fd453fffd9999873176cd5e665965966ffffe5595b57caaaebaeb0055557ffffd507ffffea29ffffffffffffffeaabaebaea7e1e0bc738f192af9e79e7bbfc03aafa5fc3f0fc0fc0f9d5557ffffd507ffffea29ff
  | 0, 2 => 0xaaaafffffaa0eaabac002a6aaaabc200fbe2aa8a7fffb155540000157c00000aeb007ffffffffffff555d75d753cc006a9a96e0f43603603e60000bc2005002aa8a28a7b15557ff401ffcff514ffffe55557ffffd507ffffea29ff
  | 0, 3 => 0xffffdf7defdfbffffffffdc0000000000002aa8a28a2b3fffe5595b57cffffffff5655557ffffd507ffffea29ff5555ffd007ff3fd453ffff955552acad0007ffffa8a2b3ffffffffffffaaaebaeba9ffffcab2b6af9fffffffeac
  | 0, 4 => 0xffffffffffffeaabaebaea7ffff7bdffeffd5575d75c4eaaaaf7bfe883fffff514dfd0502f1ce1404abe78a29eeaa00eabe92a0fc3f01403e7ffffffffffffd5575d75d4eaaaaf7bfe883fffff514dfd0502f1ce1404abe78a29ee
  | 0, 5 => 0x88887f9bb2a0f776d9453ffe1e0bc738f192af9e79e7b95557ff401ffcff514ffffe7fffdef7ffbffffffffffbfffff95656d5f3fffffffd595555fffff541fffffa8a7fffd57fffa5ffffffd4fffffffffdef7ffbffdddf7df79b
  | 0, 6 => 0xaaaafffffaa0fffffd453ffffff7bdffeffd5575d75c4ffc03aafa5fc3a0ac0ac0a9aaaaffe803ff9fea29ffffceeeebdeffe6affffff6db7fba00d5352fe1e86c07e07cfffffffffffffaaaebaeba9fffffffffffff555d75d753
  | 0, 7 => 0xaaaa002ff800c02bac000060001ffa005407fa8a28a7f3fffffffffffffffffffffff8782f1ce3c64abe79e79ee0f0fa1c638736a830c30c23ffffffffffffffffffffffeaaabffffea83fffff514fffffffffffffffffffffffff
  | 0, 8 => 0xaaaafffffaa0fffffd453fffffffffffffffffffffffff7371fe6edfbbdddb6fbeffaaaaffe803ff9fea29ffffc5555ffd007ff3fd453ffff9ffff2acadabe7fffffffab2aaabffffea83aaaeb000a9d0502f1ce1404abe78a29ee
  | 0, 9 => 0x55550000055f000002bac01ba01d5352fe1f86c07e07cd55577d401f7cff514ffff66e6e3fcddbf77111455555355556a9a97ffc00002baea60000d5352541aaa8a28a7fd55540000157c00000aeb002aaaffe803ff9fea29ffffc
  | 0, 10 => 0xffd002a03fd451453f8aaabffa00ffe7fa8a7ffff2aaabffffea83fffff514ffaaaaffe803ff9540015d750fffffffffffffffffffffffffffffffffffd5575d75d4ffffe5595b57cffffffff562aaaaf0803ef8aaa29fffec
  | 0, 11 => 0xaaaafffffaa0fffffd453feaaabffa00ffe7fa8a7ffff15557ff401ffcff514ffffe7ffffffffffff555d75d753ffffbdefff7ffffffffff7ffe01d57d2fe1d056056054f7371fe6edfbbdddb6fbefffffffffffffffffffffffff
  | 0, 12 => 0xaaaafffffaa0febfad403e60000000000002aa8a28a2b000000000000055514514560000000000000aaa28a28acffffffffffffeaabaebaea7e1e0bc738f192af9e79e7bbfc03aafa5fc3f0fc0fc0f9ad2d2f0b1fc62aabafe79ed
  | 0, 13 => 0xf0f05e39c78c957cf3cf3dd999873176cd5e665965966fffffffffffffaaaebaeba98000354d495060000000153f0f05e39c78c957cf3cf3dc01fe2a82d01e0781f81f8303c3f2d72ab4eaa0c30c3a15500755f495074158000153
  | 0, 14 => 0xfffffffffffffffffffffff5554005ff001aafffa8a2bfc3c178e71e3255f3cf3cf755557ffffd507ffffea29fff0505e38878c957c53cf3ddfe0100480aa0787e07e0283ffffffffffffffffffffffaaaaffe803ff9fea29ffffc
  | 0, 15 => 0x5555bdc0077f3fd453fff795555fffff541fffffa8a7fffffef7bffdffffffffffdffffffffffffff555d75d753f0f01c29c70c957cf3cf35dffffffffffffd5575d75d4ffc03aafa5fc3f0fc0fc0f9d5557ffffd507ffffea29ff
  | 1, 0 => 0xfffffffffffffffffffffffffffffffffffffffffffffc0001aa6a4a8300000000a9aaaaefa803ef9fea29fffecf0f05e39c78c8028a28a285999873176cd5eeedb6db6ff3330e62ed9abdddb6db6dfd5557ffffd507ffffea29ff
  | 1, 1 => 0xf0f05e39c78c957cf3cf3ddffffffffffffd5575d75d4ffffffffffffffafebfebf9f8782f1ce3c64abe79e79eeaaaafffffaa0fffffd453fffe01d57d2fe1f87e07e07cfffffffffffffffffffffffaaaacaa54aafffea29ffeaf
  | 1, 2 => 0xff00eabe97f0fc3f03f03e7555543dff041d557580004fc3c178e71e3255f3cf3cf77d7d2f1fffc66abfffe79efffffffffffffffffffffffffe01d57d2fe1f87e07e07cebebe87bfe1cfaaaeb0c309ffffffffffffff5fd7fd7f3
  | 1, 3 => 0x5a5aa1c63d2c6a830e8a0235555fffff541fffffa8a7ffffffffffffffaaaebaeba9f8780a10a2860abe79e78acffff95656d5f3fffffffd595554005ff0018057580000febebfffffeb3ffffff3cffaaff8aa0b6af81e07f5fe0c
  | 1, 4 => 0xfffffffffffffffffffffffffffffffffffffffffffffeaaabffffea83fffff514ffeeee9cc5dbbff99965df79bffffbdefff7ffffffffff7eaaabffa00ffe7fa8a7ffff3fc02a2ba5dc3f0fc0fc0d9f8782f1ce3c64abe79e79ee
  | 1, 5 => 0x5555ffd007ff3fd453ffff9f9f87b57eeddeefdf7df6ffffff7df7bf7eaaaebaeba17afaaf1ce3efcabe79fffee5555ffd007ff3fd453ffff95555fffff541d557580054fff32e6beddebfcff2ff2ddfffffffffffff555d75d753
  | 1, 6 => 0xdddd7f9bb7fff776dbfffffe1e0bc738f192af9e79e7baaaa978ffea0355fff514f7e67f9ee5ff37f9f97f97f9fffffffffffffffffffffffffe01d57d2fe1f87e07e07cfffffffffffffffffffffffaaaaaf0803ef8aaa29fffec
  | 1, 7 => 0x55559540055f3fd453ffd59e1e0bc738f192af9e79e7bb7774e62eddffcccb2efbcdfffffffffffffffffffffffaaaafffffaa0fffffd453ffffffffffffffffffffffffd41405000143055514f3c5655557ffffd507ffffea29ff
  | 1, 8 => 0xa0a05e39c280957cf1453dc00008420010000000000102aaab7df7aa02fffff514f7007f8aa0b4078bea7ea7eacaaaa002ff800d57ffd4515f5555fffff541fffffa8a7fffc0200901540f0fc0fc0507fffcab2b6af9fffffffeac
  | 1, 9 => 0x55aaea916ff03c14aff03e15401d57d2541f87e02807cc282a8718e081aa0c300008d5557ffffd507ffffea29ffaaaafffffaa0fffffd453ff5555fffff541fffffa8a7fffffffffffffffffffffffffffffffab7ff9555d75d750
  | 1, 10 => 0xff00eabe97f0fc3f03f03e6aaabffa00ffe7fa8a7ffff3fffe5595b57cffffffff562aaaffe803ff9fea29ffffc5555421005df000002bac80a0a0bc200f182aa8a79e7b00001aa6a4a8355514514ffee00354d4bf070110150153
  | 1, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffffc3c178e71e3255f3cf3cf77faadef74bbfffffa9fffbf5500ea9007f03c1403f03e1ebebfff38fff7ff9e7ffffb7777ff6edfffffdb6fffff8000000000000aaa28a28ac
  | 1, 12 => 0x55556a9a97ffc00002baea7e1e0bc738f192af9e79e7baaaabffffea83fffff514fffffffffffffffffffffffffdd00ea9a97f0fc3603f03e6aaaa00000abe00000575802aaabffffea83fffff514ffffffefbef7efdffffffffee
  | 1, 13 => 0x50505e10078c155453cf3d94b4abc7385a72af9e2ebfbbffffffffffffaaaebaeba9f8782f1ce3c64abe79e79eeff55eabe97fffc3f03fafe60a0b438000e655000061843ffffffd5bffcfffffffffe7fffdef7ffbffffffffffbf
  | 1, 14 => 0xffff95656d5f3ebfaffad41ffffffffffffd5575d75d4d7d7e8718f5fdaa0c3aeb08ff80755f4bf874158158153dc006a9a97e0f03203a03a647ff2acad03e1793f83f833ffffffffffffaaaebaeba9aaaa800002af8000015d600
  | 1, 15 => 0xfffffffffffffffffffffffe1e0bc738f190051451450bfc03aafa5fc3f0fc0fc0f9ffd57ffffff87ffffffa9ff55555e1007df155453fffd8aaabffa00ffe7fa8a7ffff2aaabffffea83fffff514ffffffdef7ffbffffffffffbf
  | 2, 0 => 0xf0f05e39c78c957cf3cf3dde1e0bc738f192af9e79e7baa957aafa4abff0fc052bf9d5554ab2b4001ffffea28acaaaafffffaa0fffffd453fe00000000000000000000002aaabffffea83fffff514ffd5550017fc006015d600003
  | 2, 1 => 0xa0a05e39c280957cf1453ddfffffffffffffffffffffffebebfffffeb3ffffff3cffd5555ef7fd107dddf68219baa00eabe92a0fc3f01403e7feab2ac80abe7ffea7ffab3c3c178e71e3255f3cf3cf755551057fc106015d600013
  | 2, 2 => 0xf00f4b78af8396bc0fc0fc5ffffffffffffffffffffffd5557ff401ffcff514ffffe7fff8017feafe015d75d60355555e1007df155453fffd8aaaa00000abe00000575803fffef7bffdffffffffffdfeeeedee5dbbffffb6dfffbf
  | 2, 3 => 0xf0fa1c638736a830c30c2355557bdff441d557580044fffffffffffffaaaebaeba9fffffffffffff555d75d75355550000055f155453ffd59e1e0bc738f190051451450800010840020055514514767fffefbab7ef9ffffffffec
  | 2, 4 => 0xf0a05e39c780957cf3c53dc1415438c7040d5061800044000178400a0055514514f60787d0e31c39bfebaebaebd55550000055f000002bac000000000000002aa8a28a2b3ffffffffffffaaaebaeba9aaaaffe803ff9540015d750
  | 2, 5 => 0xff00eabe97f0fc3f03f03e7fffe005ffabf80575d7580fffc250951570f5ffcffc567fd54ab2b6a81ffffffa8acf5f55e39c7df957cf3fffddffff2acadabe7fffffffab22001aa6a4a83d0d80500f9f8781a51aa962abe79e78bd
  | 2, 6 => 0xfc006aba97e0f43e03e03e7e1e0bc628f182af9e79e7b3fc03aafa5fc3a5ad4ad4afd5557ffab5501ffffea29fcffffdf7defdfbffffffffddfeabfffd2fffd5560575d4e969687a701ceaaa280c3097fffcab2b6af9fffffffeac
  | 2, 7 => 0x5555ffd007ff3fd453ffff8aaabffa00ffe7fa8a7ffff3fffe5595b57caaaebaeb007f80755f4bf87e1f81f81f3ffffffffffffffffffffffeaaabffa00ffe7fa8a7ffff3c28178e71e0255f3cf14f77ffffffffffffffffffffff
  | 2, 8 => 0xaaaa6ab56aa0002bac002a00001ffa005407fa8a28a7f33331fe6edbabdddb6db6ffff80755f4bf87e1f81f81f3ffaabdefff70fffffff537e1e1f438c70e6d5061861847ebebfffffeb3ffffff3cffffffdef7ffbfff5fd7fd7b3
  | 2, 9 => 0x55550000055f155453ffd59ffe1fd7faff9faffe7fe7ffc3c178e71e3255f3cf3cf72fafd0e31ebfb541875d611fafabdefff2cffffffcf37fff55ffffffe1ffffffea7feaaa800bfe00300aeb00001ffaaffff4bffffffa9fffff
  | 2, 10 => 0xfffffffffffffebfaffafe7fe01d57d2fe1fafea7ea7fd5557ff401ffcff514ffffe7fffffffffffffffffffffffff0bcafd77cfd7ff3ff37fe00094710f01287807807880001aa6a4a8300000000a980000000000000000000000
  | 2, 11 => 0x88aa3dcbfa20f3f2fd0533fe1e0bc738f192af9e79e7bbfd57fffa5ffffffd4fffffe60014454b307a1b01b01b3ffff95656d5f3fffffffd595555fffff541fffffa8a7feaaa800bfe00300aeb00001fff87f5febfe7ebff9ff9ff
  | 2, 12 => 0xffff95656d5f3fffffffd59feabfffd2ffffffea7ffffc000000000000000000000044441cc5d9107bbb6ca29bf0f0fa1c638736a830c30c2399ba7b976cdfe7e5b65fe7f7370e62eddbbcccb2ebacdf8782f1ce3c64abe79e79ee
  | 2, 13 => 0xdcdc3d8bb76ef776dbefb7e1e1f438c70e6d5061861847ffbaf7bffdebfffffff6dffafaaf1ce3efcabe79fffeefffffff56fff3fffffffff9f5f5ffffff59ffffff9e7fff3f0f6afddbb88aaaaaa89d5507f5fe9507ebff8a29ff
  | 2, 14 => 0xfcfc7fbbf7eef77efbefbfffeabd57d2ffff87e07f5fcc0001aa6a4a8300000000a9ff80755f4bf87ebfa9fa9fffffffffffffffffffffffff5555fffff541fffffa8a7ffc3c178e71e3255f3cf3cf778782f1ce3c64abe79e79ee
  | 2, 15 => 0xf0fa1c638736a830c30c23feabd57d2ffff87e07f5fcfffffffffffffaaaebaeba9fffffffffffffffffffffff55559540055f2a8002bac01b998f7376fd5ee6d97d97effeabffffffc3ffffffd4fffafaefbce3efdffe79fffee
  | 3, 0 => 0xdddd398bb77ff332cbbef375401d57d2541fafea28a7fffeabaaffffc3f0febfc0f9d5000017480060158000003ffa0febfd7f0fd7ff3f53ff99fe7b97fcdfc5455c55c4c03fc5505a03c0a02b02b007ff87f5febfe7ebff9ff9ff
  | 3, 1 => 0xfffffffffffffffffffffffe0a0bc710f192af8a79e7bbfffe5595b57caaaebaeb00000050e0001015400000010ff50febe97fcfd7f53ff3fea00094200f002828078078141400000143000000a2800007f8aa0b40781e07e07e0c
  | 3, 2 => 0xffff95656d5f3fffffffd580000d53525418000000054ffd57fffa5ffffffd4fffffff87f5ff5ff9ff5f87f87f300aa1541680003c0fc050181e1f438c70e6d5061861846828178e70a0255f3c514f77fffdef7ffbffffffffffbf
  | 3, 3 => 0xf0004a388780957c53c53dcaa0000000aa000000560003bbbaf7bff9abaaaeb8a289d5557ffffd507ffffea29ffa0a05e314280157cf1453d8000000000000000000000015557ff401ffcff514ffffe7f80755f4bf87ebfa9fa9ff
  | 3, 4 => 0xffffffffffffffffffffffe00000000000028280280283c3c178c51e3055f3cf3cf60000000000000000000000050505e10078c0000028a281999873176cd5eeedb6db6ff33b8f72ff9abcfcbfcb6cf8000354d495060000000153
  | 3, 5 => 0xaaaafffffaa0fffffd453ff5401d57d2541f87e02807cfffffffffffffffffffffff878550e31c3835418618011f0a05e39c780957cf3c53ddffffffffffffffffffffffc003c0500a00c0a00300300787fafbcf7c7cbfe7fe7fee
  | 3, 6 => 0xfa00eabe97a0fc3f03c03e7e1e0bc738f192af9e79e7baaaaa5595a000fffff514566eeeffeddbfffffb6dffffff0f05e39c78c957cf3cf3dd5554005ff0018057580000c03fc5505a03c0f03f03f067ffffffffffffffffffffff
  | 3, 7 => 0xff0febfebff3febf0ff0fe61e01410c20e0d0060060046bc03aafa4bc3f0fc05c0f9ff80755f4bf87e1f81f81f3fffffffffffffffffffffff4140bc7385010051400050bc3c178e71e3255f3cf3cf700000000000000000000000
  | 3, 8 => 0xffffffffffffffffffffffeaaaa00000abe000005758008c8e0191204422249041007ffaffffebfffffff9fffffeeee39affe6af33bef2cb36bebfffac7ffeffaebfffff7fffed79df5fdaaaebaeb08d5507f5fe9507ebff8a29ff
  | 3, 9 => 0xff1541680f03c0fc0fc19ffff2acadabe7fffffffab3ffff7dd5bf7cfffffffff6007d0aa0b40601e07e0780c000f0140280302800c00c01e1e0bc738f192af9e79e7bbc28178e71e0255f3cf14f755550012b4000015d600000
  | 3, 10 => 0xfffffffffffffffffffffffebebbef38fbf7ff9e7fffb800000000000005014014067ffffffffffffffffffffffdddd398bb77fe2228abae260000d53525418000000054c3c3e873ae1cfaa0c30c309aaaaffe803ff9fea29ffffc
  | 3, 11 => 0xf0f05e3bd78cd57cf3cf3dfe1eabc738f1f2af9e79ffbbd7d7ffe71ffeaaa28aeba96e6e3fcddbf7799965d75db00006a9a92a0c00000002a7d9d87b57ecd5eefdf6db6fffd43aafa5ff3f0fc0fe8f9e6661cc5db357999659659b
  | 3, 12 => 0xcccc398bb66af776db6db7febebffe28ffe7ff9e7ffff2aaabffffea83fffff514fffd7d2f1fffc66abfffe79ef000042100080044410410c9feabd57d2fffd0560575d4ffffe5595b57cffffffff562aaa800002af8000015d600
  | 3, 13 => 0xf0fa1c638737fd75d75d7bff41fd7fafe1faffe7ea7ffffffffffffffffffffffffffffdef7ffbffffffffffbfffffbdefff7fffbfeffef760a0a000000a600000061803d7d578e71f7e55f3cffff77fffcab2b6af9fffffffeac
  | 3, 14 => 0xaaaa6abffaa0c02bac002a61e1f438c70e6d50618618473330e62ed9abdddb6db6dff8782f18a3c60abe79e79ec00550000000f0000000ac00aaaa00000abe00000575803ffebfffffff3fffffffcfffafaaf1ce3efcabe79fffee
  | 3, 15 => 0xaaaafffffaa0fffffd453fffffebc7fffbfaafffffffbfd7c178e71f7255f3cffcf7667f9ee5ff37f9d9779779bffffffffffffffffffffffff5f4bc7bdf192affff9e7bb3374e62ed9bfcccb2cbbcdd500755f49507e1f80a01f3
  | 4, 0 => 0x155451451595401d57d2541fafea28a7fc3c3e8718e1cdaa0c30c308fffffffffffffffffffffff00000000000000000000000bebfffac7ffeffaebfffff73330e62ed9abdddb6db6dfa8282f0803c60aaa29e79ec
  | 4, 1 => 0xccff3dcbfe6ff3f2ff2ff3f5f5ffffff5e7fffffaebffffffe5595b57cffffffff562a80754d4bf87e0a01f81f350505e10078c155453cf3d9bbbb7b976efff765977de6d414178401e3055514f3cf67efedef5fbbfffff7dfffbf
  | 4, 2 => 0xf0f05e39c78c957cf3cf3dcaaabffa00ffe7fa8a7ffff1414178621e3255514f3cf750502f1ce1404abe78a29eeff00eabe97f0fd7f53f53fffea1fd7d2ff9fafea7fe7ffc3c178e71e3255f3cf3cf72aaad0e002bf9540015d610
  | 4, 3 => 0xcccc398bb66af332cb2cb37e1e0bc738f192af9e79e7bbfeabffffffc3fafebfc0f9d0502f1ce1404abe78a29ee000000000000000000000019f9f739f7cf7f7679e79e6fc3c178e71e3255f3cf3cf755557ffffd507ffffea29ff
  | 4, 4 => 0x550000000f0000000ac01f5f5ffffff59ffffff9e7ff3330e62ed9abcccb2cb2cdfffffffffffff555d75d75300ff1541680f03c0fc0fc1801fe2a82d01e0781f81f832aaa800bfe00300aeb00001aaaa800002af8000015d600
  | 4, 5 => 0x303c254089108810410480aaabbea00fbe7fa8a7fffb03c3e8718e1cdaa0c30c308fffffffab7ff9fffffffffc5555df5007df3fd453fffd9ffff43dffaffd5575d7584eaaa800bfe00300aeb00001fd782f1febc66abff9e79ef
  | 4, 6 => 0xddddbdcbb77feaa28abae27ffff6bcefafeffffffffaf43c3e0510a14caa0c30c3000787d0e31c39b54186186115555ffd007ff3fd453ffff8aaabffa00ffe7fa8a7ffff3fc03fffa5fc3fffd4fd4ffffeedef7dbbfffffedfffbf
  | 4, 7 => 0xf0f05e39c78c957cf3cf3dde0a0bc710f192af8a79e7bbfc03aafa5fc3f5fd4fd4ffffffcab2b6af9fffffffeac5555ffd007ff3fd453ffff9ff55d57fffe1f87f5fe07cffffffffffffffffffffffffaaafffc43ffdffe29ffffe
  | 4, 8 => 0xa0a00029c0008028a0000055554005bd0010057580000bc3c178c51e3055f3cf3cf60000000000000aaa28a28acffffbdefff7ffffffffff7fe0a0bc710f192af8a79e7bbffffffffffffaaaebaeba9f8782f1ce3c64abe79e79ee
  | 4, 9 => 0xccee398bfe6af332ef2cb37fe01d57d2fe1f87e07e07cd5557ff401ffcff514ffffe7f80755f4bf87e1f81f81f3fcfc3dabf76ef33aebaeb37ffffffffffffffffffffffffc03aafa5fc3a0ac0ac0a9fd7d7fffffd67555d745153
  | 4, 10 => 0xcccc398bb66af736cb6cb77ff55ffffffe1d5575d6054d414178401e3055514f3cf67d7d2f1fffc66abfffe79efaaaafffffaa0febfad403e75401d57d2541f87e02807cffc03aafa5fc3f0fc0fc0f9d5557ffffd507ffffea29ff
  | 4, 11 => 0xffffbdefff7ffffffffff7f5555fffff541fffffa8a7fc0001aa6a4a8300000000a9d5557ffffd507ffffea29fffafaffffffacffffffcf3ffffffbefbdfbf7ffffffffbbfffffffffffffffffffffff8782f1ce3c64abe79e79ee
  | 4, 12 => 0xaaaa5e3ffa80d57ffd453dffe01d57d2fe1f87e07e07ce82805085000055f3c5145600000000000000000000000aa00eabe92a0fc3f01403e601542a82d0002fa9fa8a2b3fc03aafa5fc3f0fc0fc0f9d5556fbef5405ffffea29ee
  | 4, 13 => 0xffffffffffffffffffffffe1414000c7000800618000055557ff401ffcff514ffffe00550aa0b4000140560000000006a9a92a0c00000002a7bbba73176effe665977de6c3c3e8710a1ccaa0c30c3087faaf55f4bfff415815d753
  | 4, 14 => 0xfffffffffffffffffffffffbb9873176ef5e665977966ffff2f6bfddfbfdffeffedf807f8aa0b40781e07e07e0cffff95656d5f3fffffffd595554415ff0418057580004f33f0f62fd9bbcdcbecbecfee8014454bb8781901d8193
  | 4, 15 => 0x4a188280955451453ddfeabd57d2ffff87e07f5fcfc3c178e71e3255f3cf3cf77f7f5ef7ffb77ffffff7dbf5555ffd007ff3fd453ffff80000842001000000000010002a80005a0000002b000007fffefbef7efdffffffffee
  | 5, 0 => 0xf0005e388780957c53c53dc00008420010000000000103c3c178c51e3055f3cf3cf67afacab0a2af9ffe79ffeacffffffffffffffffffffffe0000d53525418000000054d5557ff401ffcff514ffffe6eee9cc5dbbff99965df79b
  | 5, 1 => 0xf0a05e39c780957cf3c53ddebebfff38fff7ff9e7ffffbffffffffffffaaaebaeba9d55550f7fc107555d600013f0f05e39c78c957cf3cf3dca000bc200f002aa8a78a7b00001aa6a4a8300000000a9aaaaffed4bffffea29fffff
  | 5, 2 => 0xff00eabe97f0e82b02b02a7ffff2acadabe7fffffffab000000000000055514514562aaaffe803ff9fea29ffffc8888bdcbb220fff6d94537fffff2acadabe7fffffffab15557ff401ffcff514ffffe7ffffffffffff555d75d753
  | 5, 3 => 0xfffffff56fff3fffffffff801540002d00000015800003ffffffffffffffffffffffffffffffffffffffffffffff0f05e39c78c957cf3cf3dcaaabffa00ffe7fa8a7ffff3fffffffffffffffffffffffd787f5febd67ebff9e79ff
  | 5, 4 => 0xffff95656d5f3fffffffd59999873176cd5e665965966ffffe5595b57cffffffff5677775ef7ff357dddf79659bf5f5fff9c7ffbffcf3ffffc22228420032a000001249033330e62ed9abcccb2cb2cd8000354d495060000000153
  | 5, 5 => 0xffffffffffffffffffffffffeabfffd2ffffd7e07f5fceaaabffffea83fffff514ffff80755f4bf87e1f81f81f322224234488000092400081fffffffffffffffffffffffc3c1faef5eb355f3cf3cff8000250c414040000000142
  | 5, 6 => 0xffffffffffffeaabaebaea75401fffd2541fffea28a7ff3332f72ed9abffdb6db6dfd5550017fc006015d600003f0006aba97a0d43c03c03e7bbba73176effeeedb7ffeffc3c178e71e3255f3cf3cf77afafffce3ffdffe79ffffe
  | 5, 7 => 0x15545145158aaabffa00ffe7fa8a7ffff2aaa800bfe00300aeb0000180000000000000a0280280cf0f05e39c78c957cf3cf3dc1ebf438c70fed5061875846aaa800bfe00300aeb00001ff80755f4bf874158158153
  | 5, 8 => 0xff00eabe97f0fc3f03f03e7999873176cd5e665965966fffffffffffffffffffffffff80755f4bf87e1f81f81f3faaaffffffa0ffffffc53ffe1e0bc628f182af9e79e7b03c3e8718e1cdaa0c30c308fffffffab7ff9fffffffffc
  | 5, 9 => 0xcccc398bb66af372db2db3fffffffeadffe7fffffffff00000002a40030000000001e6679ce5df35f9d9679679b00002082102040000000022aaabffa00ffe7fa8a7ffff3c3c178e71e3255f3cf3cf70000000000000aaa28a28ac
  | 5, 10 => 0xa0004a388280943c01403c5ffe1fd7faff9d057457454ffc03aafa5fc3a0ac0ac0a9800010410810200000000110f0fa1c638736a830c30c23ffe1fd7faff9f87f47f47cfffff7df7bf7efffffffff700000000000000000000000
  | 5, 11 => 0xf05a1c610736a830030c23ffff2acadabe7fffffffab3ffffffffffffaaaebaeba9fffffffffffffffffffffff5555ffd007ff3e9403fafe0aaaa00000abe00000575802aaa800bfe00300aeb00001f8782f1ce3c64abe79e79ee
  | 5, 12 => 0xfafadf7def8cbfffffcf3dcaaabffa42ffeffa8a7ffff7ffffffd5bffcfffffffffe787d2f1cf7c64abe7fe79eea0005e388280957c51453ddffff2adffabfffffffffabc3ebe871de1cdaa0eb0c308aaaa800002af8000015d600
  | 5, 13 => 0xffffffffffffeaabaebaea61e1f438c70e6d50618618443c3faf7aebcfaa0c30c3a9fd7d7fffffd67fffffe79ff00006a9a92a0c00000002a7f401d57d2f41f87e07807cffd57aafa5ffff5fd4fffff8000000000000aaa28a28ac
  | 5, 14 => 0xffffffffffffeaabaebaea6abfe2a82dabe05015d75803fffe5595b57cffffffff567fffcab2b6af9fffffffeaca8a83dabf220f77ef94537f9b9a73176cf7e6659679e6c000000000000000000000000003548015000000000150
  | 5, 15 => 0xfff5ffffd7fffffff3fffffebe1fd738ff97af9e7fe7fbffc3faff5ff3f5ffcffcfffffffffffffffffffffffffff05eabe97f3fc3f03f0fe6aaabbea00fbe7fa8a7fffb2aaa800bfe00300aeb00001f8282f1803c60abe29e79ec
  | 6, 0 => 0x551540000f03c0500fc19e1e1fff38f597ff9e79e7f80003ff400a80aa000000a87d7d6fbef7c65fffffe79eeffaafffffff0fffffff53fffffffffffffffd7f5ff5fcc03fc5505a03c0f03f03f067ff87f5febfe7e1fd1fd1f3
  | 6, 1 => 0xfff0de3dc7dcbd7ff3ff3dcaa01ffa00fe07fa8a7ea7f3ffffffffffffffffffffff80004aa000001fea28a28ac00f01401400c0140f00f019fe01fffd2fe1fffea7ea7fffffffff7bffeffffffffff7faaffff4bffffffa9fffff
  | 6, 2 => 0xfafa95656d0c3fffffcf159ffffffffffffffffffffffffffffffffffffafebfebf9fd787f5febd67ebff9e79fffffafffffffcffffffff3ffff55ffffffe1ffffffea7fffeabffffffc3ffffffd4fffffffffffffffffffffffff
  | 6, 3 => 0xaaaa956568002aabac00001ffffffffffffffffffffffffd57fffa5fffaaac0aeba9f8782f1ce3c64a1e51e51e2fffffffffffffffffffffffffffffffffffffffffffffea803fffa4a83fffd4514fffffffffffffffffffffffff
  | 6, 4 => 0xf0f01421450c0028a28a001ffe1fd7faff9d057457454fffffffffffffffffffffffffffffffffffff5fd7fd7f3fffffffffffffffffffffffffffffffffffffffffffffffd57ffd01ffcfffd4ffffe7faaffff4bffff5f81fd7f3
  | 6, 5 => 0xffffffffffffffffffffffea0a1ffa00f587fa8a79e7f3ffffffffffffffffffffffd0507ffce1505ffe78a29feffaafffffff0febfaff03e7ff55ffffffe1d5575d6054d5543fa401ff0f5514ffcfe7fffffffffffff5fd7fd7f3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 816 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 816 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 816 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 816 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 22
  | 6 => 391
  | 7 => 1257
  | 8 => 545
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf2c73034d99bc532d7c05e02be536b8db9112521b86b5bf8a64ef7959a41f07b9718d9378dac6cf08cc428cc894a1dab77c3d72d741986916e576ae65c25432852e85c8d4f9412984420cf301f0cf6690a9c740803bf0304
  | 6, 0 => 0x364602ee34e79eb633d19fc832cc137b3231ee4d3101187d30c874653070353230637ca42e9842742dd5c9662c9105d12c14dabd2b0929f52ac122472a26fd1929ca7a2a298292532928188f286543fe27ee10e5267f8edd25eb4ac925cad83224847da2232f8d6f21a2947d20c376242069bae42003b13e1e8c7a9c1d0fd1211b2e85a31a97f2cf18d2a75a1879b2c41724e13915183f9d14f377f913863b64136b9c1d127b9b9b114c7fd1101fb9ab0fd0aa560d6459380ce6efca0c57d5fe0bf17af509a01fff0960ff830941da630866236607a60eb007a38553072eb57c069b6ff704c0f1b504075c4902fa64f702e8fef701e21a6a01ccb6d400e1c254
  | 6, 1 => 0x5e2ba1635dcec52d5d8971d35cbf5f945ca33a875b88dcbf5b64898c5b589f905a7981375a0fde2d590280e158633aad574b4af056b43e71567ee64155a9dadd558ae2de52540c0b522fbdd751b9e6dd514f748e5081a1c5507917eb4feedd924e54faca4d5dc1f64c26540c4c18fe614bfb30de4b82e0c04b6f2da04a950d8948e1a3d04850e042473dd5be46ec499d46d9b8fa46ce753c46be6825468e138b457979c5455e67ee4320af3f428ec497427250554225071e41f8eb4d41680802406b17813fc4d69e3f9015443f8b9ebd3e2adf183d88d8a13d68660a3bdc90fc3a8933bb3a7317143a3cf0663a0e855f38acef7738514fba377761ad367d8b87
  | 6, 2 => 0x82fa8e6d821311fd812b696a812af409808fc40d802befd07ff13c817ede34b47e11d0057e07901b7df1358a7ca70bdc7c285b687ba8597c7b467f58799ea4ed799b9cfb797ae1b1792002d578af01257883a7497864e08b77fe08e077e64b4d77d5b63a771e711d7658686875fc9ee77526ffab7440c85f7354e88473265e647302176472273a617164192e7078b6157033969a7000c8856e7a30e36c5072606b7154076b5032e86af726306a7584256a65f4c5698d6631688e61f86853aea96816a5c3678bd479676af887666a024366225a9165ec33e365bdc8dc6545455564fb4fce632790a7625b211f61e3c6a161d5f1ff605dd7ca5f80e3455f563c24
  | 6, 3 => 0xa7d1e53aa7a97f4fa77f64daa713b1fea6efc297a4bdbc10a49c3252a45e44a2a44e825fa4142408a3233ff3a3111890a238eb5ba1abe264a0f9ee2ea0b2ec999f7473a69ef5b9dd9eb15ae19dfa1f719dd6cb639d8f88ab9bfd52719be009f69afd5b869a82816e9a584fad9a24fdb798d9e5aa9816e2ab980b9fd996d431ef96a669ad968049159645ce5695236d4493c8c0ef93c5e940921945c0918796dd90c3f5e190abe9418fe1d7028f7344128f0f3e068dd942608d487ed28d202e388ca2b5a98c9852738b85b21b8b78ca958b057fa18af39fb08af2765c8a72b481895c6056891748bc881643ed879e9e53871ca5ae8713cd0985dc5f1f8517d38b
  | 6, 4 => 0xd1ef6ff1d1ca8391cfea14eccf8ef8eccf3c6913cf07bff8ce28adb5ce0305d0c93ecc28c884d299c823f78ec78f4d73c7075d6ac6fe89e5c6534eaac53bbd2ec525a087c2483ff7c23df124c126144dc0d2b0c1c081e6bec0348002bffced92bf6f1fddbf2e0c2ebd921d9ebd059b76bcf5a770bca8abfbbc39c02abc341889bbd2d926bb7afdd8baaea668b9297969b9280ec6b84c8714b798594bb76a3220b71ed8f1b702951db69347b5b65fc1a6b5dd625ab4c380fdb42ecef6b34de1d0b2536edab1c28b8fafea98d1afb47083afa92db1ae5fdf3aade35c2eabf7b7b3ab621330aaaab21faa8d7831aa4b289da9b6d398a895137ea8497719a8303bf6
  | 6, 5 => 0xfc614396facd380efa450b10fa207b27f9aef1f9f95ab45af93e5c48f870c77af74b0d6af6ba2a1ff6abb283f4e23761f344501af3015782f2dafabef2029227f1c371abf185ecf7f13d666bf0d4e404efd90627ee46e8e8edd11dd6ed6d1646ed2363ddecc983caeb759dbceaf6664eea946691e944347ce9009523e8dffbfae8de2ad6e8a7fd54e5305f51e378c12ee34217c4e3157cc8e0d339a2e05d2cebdf9991cddf1c9c47ddf0dc82dd61e2dfdd20b77edcd94b06dcaaf5eddbcbd794dbc1b8badb63c9aadb3d6ce6da9c6dabd8e763bed8872043d7f65cb5d7b02a84d70cadb5d6338ffed61a04aad5cf886ed4ce59d2d4388c81d3821434d24490aa
  | 6, 6 => 0xffb3482efeab445afd7ab1c5fd78d512fcbf260cfcb60081fc8ff7db
  | 7, 0 => 0x119b4df511538e0b114521371101aadf10e7060f100754e30fd4a5750fd0eae90fc1bf1f0f944e600f544ec70f2360c70f1eccfe0d69f8b30d1898a10cde70a10cd582ae0c51f0e90c33e2950c0893570bab3c220b86887f0b20270b0a91bd830a5779500a4866b60975d7d2090035de08ff05a50894db8b087567170854b334081f8119076ca8b5072b8fbc06d3d5a7062a64c9061aca1006096410057d9fd9057547160562d82e0538722e052e909a04c9cdcd04bc783904b758f404149159034829b802df34f902bf725f02af43b6025be6850218019b01dfd2d501c1d4af016eee090139acb00133703400fe0bba00ddacaa009b16de006f46740049b348
  | 7, 1 => 0x1e4eeabc1e4bb9171e106b711dff30a61df2033f1dd37b561dcbd4a91db4c58e1d1043301cf4f81a1caf01861cadccc41c1b4f211c0f84c21bf30c731bc4a2331bb5f8361bb491571b8667f21acd78dd1abab8251aa030a61a609bfb19a372361995c19f196ff48c195e111b1958a0a71931313f1919e2161910df2a190d62d618fa936918780cfb1874ded01813dd1217e7412017bf34b4175808f016ff47ca16db87d5168c0136166030cc16577713163044fe1586ebcc152e33751524509814a27132148bcc921455064213db80c413b7452f137d159a13525e14134d6fbe130fd46b1302902812f79db512c267c9126ee6ee12344f22122b4304120d0f3e
  | 7, 2 => 0x2a365acb2a01efe62993a3d4296b42942931c029291bb89a290bafe228eb3d4b28c82b4228a03c07289afaa12899f5ac2891e9e2287a1f8428727a442849f1e8283e1289278b7ca527658a05275f683d27240e7a26cf67d3268b58172650a4c82636069325fbf88525efbf8325e8860825c8bcd825a9658c2592bbe8252993fe24dbb8c024b2ba81248f15d723f4142323e7aef323bd7fd6236221852351a01d231a64bb2303c0fb2273fc402210902221fd997521f97daf21811b9d216f5119214186472132c33720ef212b20ec656720cc784520a245902095c482208cfc25205b4efb202c095d200d1e751ff036351fd811c61fd4b6831f93c0b81e9c7e4d
  | 7, 3 => 0x37235dc3370cfcf836f204e136ee023836e9b4de36e058d83652973f362166ce3605e44435d2ac5935ab76f53582d56735595bd23506e00b34cc2cbc344473dd3416267d336bcf10334bd9f5332c4b1d327d376f32698501321e405131e4291431cb1f3231b8a78d31a30c973164e7e83160a5a63151dea330f62e7f30be633530ba657c30b1fb2c308333003061e1e03043c9653020404e2fce003c2fb9dcdc2f30353c2e9e47712e51cea52e44bd4a2e30869a2e2d98992e2afef12dc2b55f2d94e5da2d457aa52cf1b2a32ceadf432cbc75032c76e7bc2c680b9e2c6000622c46766c2c0bc31d2bc41b672b46e2812b0e75fe2b03ffa72ae9ebb22aa9d01f
  | 7, 4 => 0x4592b56e453a4809449cab7f446036eb444e344d444923304434ab2044241ded441b814543eda43a438a343e4361a93f42e0fc8442b07a5d425cbab8424ae69e420439e541ac32314127fb8d40cce3ab404261af3fe77fc03fe06fdc3f9658e93f61959f3f0ca2f23efcf6153ed9253f3eb9fe2e3e9706b43e76e4f93e5784fc3e0109173db5a0413d57ec1e3d53b7463cd24bcf3c01a6cb3bb55a9d3ba5cbe53b8dcaae3b7ba0d23b71b4d33b56b80b3b2e2d9b3abf5c353a7021c33a6e72be3a2551873a15bdcf3a13611739cae2fd39c351b3398723eb3971f2543927368d3926d0fb39170b0e390a1faa3823a33e37ed4d1737e6fc0437b7f2a03734ec33
  | 7, 5 => 0x55cf124055be50ef555b6abc551a3588550f26235463fdb55442c4755422d80d53f4d42853ee296a53ba1c8253997d045342b96e530eabba529eb81251fa356a51d60f3151a7b9e0516870d5512a4ed850ffbcde50e7c41a50d842ac50bcc399508cd7fe507e270f50163bdf4fdfb32d4f39a49c4ea8df604e9035b54e0b11554de93e584dd2f6ac4dcababa4d5727714d3320ad4cdeec904cd089404cb89b3b4c5c6bea4c3562914bf6ce9c4bda97b44b1d24574af7ca634ad913654abd17144a9105ab4a80849f4a1cc89e4a0caeb6495d7fa1493fe198490a59da48d96bda48c5f0bf4836fc7547518ffe473d216b46c36d35468e138b466e5e98459b72df
  | 7, 6 => 0x60da198d60ad96c660a9d6ec607a60be5fe2f2035fd6473d5fc444005fc39fa05f02e4255ef28c9d5e91c3d35e84eea55e60fb0d5e2ba1635e2af37d5e087dba5e0501665dfd2e695ddd122b5dd98a345db06e0b5d81b6995d6247a95d448e255d2738d75d2467545d1cc4d15cbea7345cb9cc0e5c8581a55c7829765c4423e25c19f3645bd404c65bcef71f5b839fc65b4f15a35b2601d15b255c2c5ae63bb05a7e8a5c5a3f1ea55a25d2055a1bef285a022caa59fde2ca59d13eaa58ff5b2158ee558458abd5f65821f3d65801c42a57896fd0578360915780e50357105f8757070c4f56c64e4356b38935567c598e56650c99563cbfc75627727b55d15a34
  | 7, 7 => 0x6cb7c3606cadcb4a6c85ab036c8448876c37439b6c3342826c1d2efc6c15e9156c0ef7276bc734426baec7116b7413c26af397156ac05b686ab67ff26aac39926a9dabb86a40c5b7698a675c69840b4f68f996fa68c920746889e073688551f26861b2b668493ead684275cb682b5ec467be2113679e9220679d2e7c6763b812675cdf6966c92d04669d7bca6643be06662a61c76609321c6604f7c46602c52a65e403f765a07173657a267a64e7d4c564cfb056648f60be64067e8a63e0daa3638280e9630d969562e9a1cf62d1bbfe62ccf2c462c3733962a1485e627e3655625000bf6248593a61b8fef36177b46f614187b8610e0eaf610723526101f15c
  | 7, 8 => 0x768856e2768628ac76754d9d7671f94a7658443676497d337609b9cf75ee77d775a999bc7570c6d27567283f755bd6f8755bd4ce7550630f750cc31e74ae44da74818683746f14e67431295d74262cd673fad5ba73a2ad4573991b2e7395e60173950a93737609257347d38f732c3d9a731dec59731551ac72bf060b72b8d05772b66a1272395a88722a8a6e71d1ec5d71c97196719afeef719899b9716dfdb3715faa2e70f0696570eaf74670abd6ca705096566fe18a426fb99b076f8996a36f4ed3d16f34b5376eb3f09e6eaed9536e62e1246e295eb96df22b9e6de78ef06db19ede6d97da976d95e93e6d9299316d01e5086cdf75ad6cd6c8606cc2c48c
  | 7, 9 => 0x83e2b03383bdb7d7836a57f88327345182f8a7a782e974c682b9ab558285c6918269d1828265d083823aeeab822b9d0b81e2ca16817ed1338141899c808509f280685adb7fefb15a7fc654f77f48c0817f40e1fe7f0d5c5f7e36f1407e1641fe7e09bf007df9b7d87deab6337da6bff47d6c15fc7d3698b97d2b15527d17b4527caee35a7c9707977c8e66227c69a8ba7c6316e47c049b887bfd909a7bf5e21c7ba40c627b3c6fc47b35cfc17b2246947af61b537aa4048c7aa2ea437a9af9cf7a804b167a7bde1f7a618aea7a38b0567a290b27799058d57915424778cfeaa478af36c178975718787a04a678273e62775bb929770df73176ec3a3b769aab27
  | 7, 10 => 0x919a97cf916f65b4912d01219126fbd29114064c9110daea90e1406c90da2e5190c20f4b90a7af9c90892e689084bf17905fae46904cd6c4904093518ff2cada8fe1d7028fcb74758f212ce38f0e14ce8f0716dc8eec82708ee289038ed7b53c8e6aeefe8e0f87228deb1aab8dbd8f4f8d8eda678d31ab898c7cc56f8c492e8e8c29a43b8bee0bd78be79df08bcf54e98b8c1a448b85b21b8b4205528afb01f28ad60a1f8ac96ee18abe55c88a6c67b38a4cadd08a34322289a815928955c37589457391882df267880d4a828805ca0187e642ab878029b2868ac88b867a87588653a9c8860495ee851dffa6846045eb8422344c841b59318411c8bc840254fe
  | 7, 11 => 0x9db3b2ca9d94ea5e9d693aad9d6738219d577f529d4c36309d4562d09d1992669d16f8909d09b6859cbee8b19c9face29c83ed149c7455d99c5450049c39a28a9be8896a9bab27c59b8fb2109b79574c9b69b2ca9b3bcf879b3747c49b2c04f29abd2e659ab5ef7f9a8f70539a63a1d99a53094c9a1f044199eba47299e8769b99d39a8b998c79b19966336f993a6305991a769d98e5c7fa98da5f1e98d1428798c5d58397be88cd97bb0c7997acbdb1979656a297457b0a969f2afe96908a20967bdb719539aad9950520b694c06ab99434956f93dbdd1893d1fa3b93cc4e5a9374e84893646bf093023c1b92b8edad928f374992581d029254013c91c827d0
  | 7, 12 => 0xab15b541aafa63baaae116caaaa6637ba9de97f6a9cc75e1a9979555a964a337a93de178a91f1655a8b65b9da8b2df49a8879c58a818ec37a7df69cca7ce4ed5a7bc976ba74de5aaa73adc65a6d67604a6a991daa67bea5ba6774b95a637c91aa6317da9a5fcf386a56db6dba52c683fa5131d6fa4d3afe8a4cde5cda4c9cd0ba4a9a228a476667ba454e127a3c6529da3233ff3a2ed63c6a2d4b0bba2d128c4a20951b7a1ff49c0a1d88848a17419bfa13bc272a0ea9daaa0b572eaa01da061a00816c69fe06cda9fdc26a59fd19a899fa9bde39f9a0f0a9f365de99ef5ef599ef5815a9ef135449ee8402f9e9ddfd89e85bb699e5b78069e57715f9e103f35
  | 7, 13 => 0xb9012b50b8d73c9cb8c36772b89a4bd5b88be143b845b87ab8428aa3b840d969b8407714b7ae08a2b7abe818b777c4cfb7599c14b739b4d9b6c11026b69bac16b636c3c8b5baa69bb5a174f8b57b861fb56e394bb504c5f9b4b13997b47ea17ab3bc8dffb398956eb3839ff3b350a29bb30afdeab2f71c90b2df2d80b2b73e45b1d7143db1cfdef2b17be717b16a41a4b12a0789b0d83faab091e1dab050b63ab00e4f49afff8846afeeef04afc067caaf95b2a8af7d8e39af5fa4cfaf44bdc4af12edf9aef18a41adcb1738adc0bf04ad977fb2ad78068bad71511cad4bf114acc838f7ac124d99abe01b03abbbaa1babb50135ab951a5aab88b128ab5b74a9
  | 7, 14 => 0xc6ac3bd8c639282cc637b3b9c62dc337c627700cc5ff39a1c5c6048cc57678aac53bbd2ec537b708c506b13dc4a4259ec491dd22c46b04dbc4491c82c39d3cfbc2cd0c77c28f84f6c28efe32c1fdc12dc1e6d52bc18604b2c1816788c15ab574c148890ac132c639c1062219c0f75b16c0ad224fc082a4b8c057779fc03691f8c0252a30bfdddbd3bfc0ef26bf9a88d3bf4c849dbebb03bdbe43c3e4be3befbebdc78934bdb64b1ebda6d551bd71a336bd67066dbd57b953bd071ab5bcaeb2babc9c0c5fbc440992bc39c02abc0d8811bb9ae583bb8b5491bb77a7e4bb6cec2dba8f6825ba8a9739ba286b0cba28122bb9b0e6b0b966b376b910bf07b9042b79
  | 7, 15 => 0xd3984e2ad3628d8ed2fe9e13d2f411f7d2f06e18d2d081b0d2ca58bcd2b03036d29bd30dd24a3b68d234f3ead1b12bfdd17678aed168923cd14c61b5d108534dd0b20019d09f043ed06afef6cfb91ec9cfa4cb5dcf5d67b2cf1008b0ced100d5cebd5b67ce85770ace0af198cdf784aecddc2cc9cdd451a0cdd1fc9ccda6858acd97494dcd88ff95cd88a925cd77485ecd726d92cd3d5fe9cc63f5ddcbc0b069cb82671bcb7e32e3cb64243acafd8a14cae3e5e9cae30c34ca5cb037ca2bc237c9f3fa85c9f06b21c9dbe0cfc9bb3a42c973b3c3c9544dabc952a32ec909674cc8feee80c8844109c861f688c7dde41ec784c775c77d6521c6db6c58c6b2796b
  | 7, 16 => 0xdfcc4edcdf293675dedfcd84de842ec3de6f68a2de5dd1ffde0c226bdd1950dedcd94b06dc8abbcedc77b289dc7605b3dc71d6f2dc3ecb7bdc27e956dc185a64dbdf2e83dbdadf04db8b9fa6db89aee9db8828b0db640746db126aabdac79d07da925f1dda69977dd9d3ab74d9a827dbd95f6dddd9541a87d8efed87d8ab8c6dd888c4b4d86c86d8d86b6d32d818a4a0d7c9d0fdd7b762f6d7a28d68d786c149d77df420d74fbb92d74b9fccd723b091d6f70c71d6dac6d3d6cf9d79d6338ffed61e9a62d58b596ad56132d8d540ef52d53e2f9dd4f9c91cd4d75b0cd4ce59d2d4a4a88dd4a2d4acd49bc31ad46bfa92d4610217d42cda16d40fa247d409145f
  | 7, 17 => 0xec649995ec4bcacfec3446d8ec327af5ebfe8fefebe9a055ebbf6fd7ebba85faeba62559eb8d1f50eb7388ebeb5b6847eb502601eb31f22aead661aceacb7e44e9a35f3de95de944e8d49d57e8bdf12de875cb50e835be74e804970ae7c77049e776ca17e776c717e74541a6e73c13c8e6d02b6de6cc7cd7e65905a8e5eb0704e5d9d306e5ba54d6e574d706e563cd62e54b256de53c10bfe500e72fe43dce63e43165f4e42b15fce3f39ebbe3e840e8e3d08cb2e3c85480e3a2571ce393a5dde38db4d9e353018ae2e261d3e2a182a8e293de15e24d3f82e2443485e243d4c0e23d0160e22c6feae20e9720e13cfe9de0f8803fe0cbc117e0c3e70ddfe41a30
  | 7, 18 => 0xf882ce78f86e9ce7f8604d8ef84907b6f8029c7af7db01daf7daad3ff7aedcd5f77d9447f766e720f75ce064f727ae49f70c3badf6be1b59f6ae2d55f6819ca5f65f197bf64e45d9f642f83df5ef83e5f5a8419df5788333f522f740f51d45bdf4e6690cf4e3d6c4f4cd8230f4668ef8f3e928d1f3cf99bdf3c5772ef383f695f35513bef31cbe89f2d5091bf2c05410f25616d1f25056e8f2426102f23d4da3f1e4bf45f16413b5f1558e16f0efa983f0804fb8f0771b39f043c8f6eff34a12ef7bc3b0ef505835eefdf988eec41471ee6744aaee5ea42fee5c41c7ee543b65ee3e41afedd11dd6ed8598dfed828e9eed7f06a7ed0991efece241e9ec953893
  | 7, 19 => 0xffdf9f6affa51c9eff68985bff5f177aff3d0c90ff1faa50fed01455fe9888c1fe6a0aaffde95df4fde618fefd9364acfd8d0b63fd5a7d4ffd3f6a72fd3b8b21fcef2995fcd99326fcd4e632fccf5712fc84f220fc614396fc5b0708fc29c4fafc09642efbcc198dfb762a92fb48ea22fb3c0fc5fb3647f0fb15e084fb10c087f9fde3c6f9ceb346f9bce6f2f9b23920f976400af905cab7f8c3ab85f8b10098f898d06b
  | 8, 0 => 0x188644d018668b02182316f1165c07191398ef50133beb4813172ba71306919e127e0843121250461203cd3d11aa665d0fd78a7a0fccaf800f597a970f5790440f3ad1d20f2555520f0eb80d0e0815b50dd52f760dcb36fc0dc84fe20d82bce40c773f860bb540450abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c15650a1983df088e2d4807db97c8078e7200074f616d074f5184072b442106f85203069910f8068a0226068504fc05dedabf05576b58053879fc04c06354048b09aa0449746d03c5ab72036a1861030b9f2e02b2e7c002aad2c5029f3d0301dbcf08012c95250109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x346eef69342fa729340a2dc333fa8a6f3281b02f32624d2e321af59831f62cad31cf51d531cd2cc231a90883313616a92efb36e42ee480802e5e87332d4e2c012c76797b2b7606152b6a57012b44983c2adb030f2a7f57d22a709c152a4383fa2a03bd0c29c1469029bd37e2298a64c92946da27292cd5a028f77bf62770017727335ae826e82b012629e4ba254a64ef24ebbc022406283b2386ef3923771c9922cbe4a522a83ace2272cfa3224ab55921bca9592192b39b216a7a5e20fe59dd20413c611f6c42e51f598dcd1dedaf2f1cb620801c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1ab270b81a0a904718f6971718d249fc
  | 8, 2 => 0x4c3413564c197ce34beff0934b8bd0864ad6c4c949e3d24e49ae78a44982a83a490f85aa48729a8747aa8650465f8381460f73274601619d45c4a49d455186bb4518904744cc331244bce07c4424224d43ef3faf43007ac4429c681a4273a13c4231548841063c8740fbaa51404f1c0b403c12c6403b100f3ff68f7c3f96d4a93f565a033ef803273e95daab3dd234a33d79f0be3d5b38783d421e443ceb48163c5548163bef7fd43b7a38d33b772aa23b6203c23ac240543a93fdb63a5d6d8d3a4adc8f3a3de66b39def1f938e1339038066d9637839df3375cae6737599ab236b8da2f36749073357b370535758c3a353ad8eb351f28e73517af4534b61b21
  | 8, 3 => 0x6c3fb0cc6c3b3fd86c2af9786c21c35c6bdfc9916bd100ab6a9ca6ba69dfb634696c7d4d69299735689a8b93687be4eb686b79bd67c38335670c27f966a83bea668492776673a3f365b7cff065ac0cb8658d4dec64fe0ced6498198863e0daa3632cf89861cbcfb86123ef47611f4c9560e283725faa0f485f0070025ec4e5225e6fdd7c5d9313835d2be6265c99a7b05c2fe5c95b642e405a07587a59d44cdb583a9aa157fe302e5709eed657071c3856f6dacc563eb45255b0691a55802c59551bf51d54e7127f54b439e8547a381d5408293353af9a6d5169f3c25146eedb5132e2df4fb656414f3dc68f4f23b3f54ee79c974ddd2f934d4d1ae64d092648
  | 8, 4 => 0x87eccaff878f7c00863dcb3485a5fba68533b15685096e7584cb225e848e7339847d64f584515c62838f1173835820f58338b34d82af41db81c436db8166b8128160916380bf2f298059a252800163fe7fd0a08c7fc58d287fb76cb07f3218677f19460a7e22d36f7e1a41d17ddf8e827cd1c3137cc8d37b7c5139427c29ac4f7b4906297b0410d47aa961167a74076c7a73dcc57a72d59579eed83c79eac4a479925e6378e8b0d57703944876c6f06575a3384475835276757c98e975001a6b7433b9e774202eff73f2d574731551ac72973ea3722f1a6071df6540716e180b706ee5426ff842d26fe334a96fdeeb236fbcfbd86efb5b9c6ecdba586def1a86
  | 8, 5 => 0xa787170ba7325707a6c36e48a641cd3da637c91aa5e1048ba595d4a4a4c972f6a4219285a34944c9a2bcd0bba2ac0e11a250b03aa1b7ccb9a1798e48a0879d3a9fe86e8d9f7083209f665d639ed6f20d9e6b37349d5b9bb69cacdeca9be8037b9a64342499ef25fd99eba47299d191d899601a5b98cdf0cd98a02c33988a940b976cea5a969dce7695cf9faa9575775e9430861d9422854892e93b1e9258643391b43b41916cbbed90bff9e990bdf75290af3f80904481bd8ea617348d8d8c8c8d6196138d217f1f8c564a1f8b44b64e8af104c38abc432d89b41fc0897f98c8896c6154891d8b73891622078900296988f3d1a288e0c85d88d9bf08887d9a7e
  | 8, 6 => 0xc401c7bcc3c94e1ec35c2706c31a71ffc28895cfc1c961a3c1c2c016c1a17268c18d666cc174ce48c0277fcebffa6377bf6ba5fcbee9bc69beaa9bedbea0b357be46a967be447e4cbe3cff8dbde04f65bda79e73bcb2b5c1bc493651bc1bf5eebbe65413bb314856ba5dd02cba193071ba0fad65b9a9397fb95728e1b917cd8fb8d96746b8be9dd4b89cf869b873dd03b6d8d75bb68da774b6074455b5f3d32ab428e0a8b2716118b07cfb78afe6373aafb0dd90af18598aaec60e88ae13f666ada8e087ada2c284acd12ef0ac905a35ac0707d9ac03c689abd1ae2faba80171ab24231eaa57ed2ba8b166afa873edcca85be6eea854886da8249728a7a52599
  | 8, 7 => 0xeada512aea1cb7a9e9ece1f0e9c11186e955a311e90c618ae7b46f4be7484ecae646e807e5b9d19ce4f1973be48cb912e2b31bb3e1daa23be10884fde079795be052c65fdfb9ecf3dc6d9039da3e4308d9ce1a0cd953f517d8a178c2d85ec19bd7202886d702bf77d6069045d5785759d56a2110d4faffb6d4029aa7d3261dd9d258d557d14d2c02d12c9509d0a04b2cd0198869cfe18f39cf3c511ccf2bfc21cdd866edcd8669b3cd75390ecd087d4bccf611f9ccc2315bccaea0ebcbfcd68ccb4cccc0cb0bf4d2cb078035caea6e3dcad798a1caada87dca61dc07c85c2247c6ff1725c6961c3bc5d12534c5abd254c57678aac541960cc520b378c4724e40
  | 8, 8 => 0xff59cf87ff1600c5fe02d276fd7c02acfcd07d12fb7f6cb6f921b10ff889789af7e6f7f4f7965a78f6b1a46cf4ea3e47f4d53b27f4c26ffbf4a87c20f3e99500f2d2750bf2cdd8a2f1c13b9ff1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ed0e96f0cb414af0c94cbff02010b5efced22eef86a911ed235708ec49cb77ec02065c
  | 9, 0 => 0xebbf6fd7dac79d07d292fa8ecbc2a3a1be137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x73114464544003611c3248040080119450544008511d3110c400831194505440080119450544008211d3110c400431d4464c4400451cc464544008211945054400261d4324c0400431d4464c4400451cc4645440083119450544008211945054400431d4464c44008511d3110c4008511d3110c4007210c464c440083119450544008511d3110c4008311945054400
  | 6, 0 => 0x63105200001d4414c0300001cc4140a3000009c065143000001e62105300001d441480300001cc41402300000c8650c9300001cc414123000001660105300001d441455300000003110c2000000a651053000000000000001001cc414d4300001d44140e300001d441402300000c065105300001d4414c5300001d4464c43000018863105300001c04645430000119450543000009c0640e30000040460153000000a65105300000d832480300001cc414c030000016631053000010c6510d300001c063105300001d441402300
  | 6, 1 => 0xd4460d53000009c054403000018c60105300000006510520000194631053000011463115300001c063105300001d44140a300001d41651430000016631053000019463105300001d441402300000d4620d5300000126510530000000601052000018c601053000000a631053000011c32480300000c0621053000000a60105300001cc4150d3000011d3110c300001cc414023000018c60105300000d4651053000011463115300001d4324803000009436095300001c8414023000018865105300000003010c200001c861508300
  | 6, 2 => 0x1e65105300001cc46454300000d4460d530000194631053000010c6510d300001cc41480300001c0614163000019d3110c3000000000000001000d44510c3000011460115300001c846454300001cc414803000001e6310530000114631153000000a65105300001c845514300000d4620d5300001cc41416300001d44150d3000001660105300001d441402300001946010530000194631053000000000000001001c063105300001c062105300001c8414163000010863109300001cc414153000011d3110c300000c8650c9300
  | 6, 3 => 0x1d416514300001c0464c4300001cc41412300001cc41412300001cc414853000011d3110c3000018863105300001d4324803000009436095300001d4414803000009c0640e300001cc414123000000e60105300000dc0640a3000019460105300001c061508300001d4464c430000000621052000009c065143000018863105300001d44140e3000001d651053000008063105300001d441415300001cc4141230000188631053000009c0640e300001c841402300001cc464543000011c3248030000194601053000000005480200
  | 6, 4 => 0x18865105300001c06310530000108450943000018063105300000c8650c9300001d4414123000011c32480300001d4324803000009436095300001cc464543000018860105300001cc41495300001d44140e30000054631053000018c32505300001cc41441300001d441480300001946310530000000160802000001263105300000dc60105300001c0621053000001662105300000dd6510530000188651053000009c065143000000000000001001c846454300001d4464543000011c324c83000018063105300001d44140e300
  | 6, 5 => 0x1c04140e300001d441495300001d4324c8300001d9450543000010c6510d3000019432505300001d441441300001c84140e30000188651053000001265105300000d4460d5300000403601530000080631053000011945054300001004644030000000160802000011463115300000d4620d530000054601053000001e6010530000194631053000009c6010530000119450543000004160105300000d5631053000019460105300001c0615083000001260105300001d441412300001d441485300001cc414c0300001d441480300
  | 6, 6 => 0x180621053000000000000001001cc414023000001e63105300001c841485300000806510530000012631053000010c6510d300001c061416300001cc414123000019d3110c300000d565105300001c8464c43000001e65105300001cc46454300001cc41480300001c0464543000010c6510d3000019d3110c3000001e63105300001d44140e300001c0464c4300000c065105300000d4620d53000018c62505300001d4414123000019460105300001c8414803000001e6310530000188631053000009c0640e300001d4324c0300
  | 6, 7 => 0x11d3110c300001c0414c43000019463105300001d4464c43000001e65105300001d44148030000194631053000001e60105300001d4324803000009c60105300001d416514300001cc4141230000000000000010001260105300001946250530000054621053000018063105300001d46310530000194621053000009c0640e300001d4464c4300001c841412300001d44140e3000001e651053000011945054300001d4464c43000011c054143000000a63105300001c84350c300001cc414c430000188631053000009c0640e300
  | 6, 8 => 0x10846484300001c063105300001d441412300000c8650c93000011c32480300001cc414c0300000d4460d5300001cc41515300001c0631053000000000000001000dc6510530000000000000010000065480200000dc0651430000194601053000008062105300001cc455143000000a65105300001cc41416300001d4414c43000018865105300001c06150c300001d441402300001c046454300001c06150c3000019563105300001c84140e300000dc0640a3000001265105300000144601530000012651053000011c32480300
  | 6, 9 => 0x11c324c03000001e63105300001d4414c0300001c845514300001c8414c4300001156510530000100651013000011c324c8300001c841412300000000000000100000000000010001e651053000018863105300001cc46454300000c0631053000019d3110c300001c0631053000019565105300001c563105300000d4620d53000001e631053000018862505300001c016500300001c0464c4300001cc414c13000011c25494300001c84645430000094360953000011945054300001cc414c0300001d416514300001c8464c4300
  | 6, 10 => 0x194631053000009c0640e300001d4464c43000000a631053000010c6510d30000094460953000018c601053000010865109300001cc414023000000a63105300000c065105300001c061416300001c163105300001d416514300001d432480300000943609530000188651053000018c60505300001cc41402300001c963105300001d5631053000001e65105300001cc464543000009c0640e300001d4414c13000019d3110c300001c8464403000018d63105300001c046440300001d4464c43000009c06514300001c045514300
  | 6, 11 => 0x1c846484300000d4620d53000011d63105300001c06141630000055631053000010c464c4300001cc41416300001946010530000114631153000000a651053000011446454300001cc41416300001cc464543000019460505300001d441402300000c063105300001cc414c5300000c8650c9300001c8464c4300001c0631053000009d651053000000045054200001d4165143000018d651053000000a631053000011d3110c3000001e6210530000180605053000010c6210d300001cc41402300001d4414c0300000d4460d5300
  | 6, 12 => 0x943609530000080650c9300001cc41480300001c8414c0300001c0464843000000a60105300000d4460d5300
  | 7, 0 => 0x150802000000061115200000001640e2000000000000001000000388020000000414c0200000004141620000000000000010000000000001000000000000100000631152000000000000001000002001520000000000000000000036480200000006010d200000000580e20000000000000000000026002200000004140a20000000405002000000042109200000000000000000000300c1200000001640e200000003100a200000000640e20000000000000000000000000000000004148020000000200062000000063105200
  | 7, 1 => 0x3601520000000300542000000015002200000000481620000000314c420000000414d420000000615082000000000000000000000000000100000058122000000006880200000003100220000000160d4200000000000000100000048542000000062101200000006110d2000000004806200000000480a2000000005880200000000485420000000621052000000000000000000004350c200000000490d20000000610c12000000000000001000000000000100000354d4200000001640e20000000614162000000004802200
  | 7, 2 => 0x100000000000000000041416200000004140220000000651052000000005414200000006011520000000058c420000000000000010000041412200000000480620000000600c8200000006311520000000651052000000005802200000001500a20000000621152000000041454200000003600220000000460d520000000260022000000045514200000000001610000000621052000000042109200000003100a2000000000000000000002600620000000464062000000000000000000000640e2000000003802200
  | 7, 3 => 0x1051000000060095200000000485420000000654c420000000621052000000000000000000000685420000000631052000000026015200000004509420000000354d42000000045402200000000480e20000000600d5200000004140a200000001651420000000600852000000031002200000000480620000000068802000000004815200000002140620000000460c92000000000000001000003510c200000000000000100000000000010000063105200000000000000100000651012000000065006200000000580a200
  | 7, 4 => 0x488020000000008c120000000654022000000000000001000006310520000000000000000000000000000000003600620000000068c4200000000640a20000000621152000000000840200000001601520000000048162000000000000000000003000a200000000480e2000000065105200000004208420000000300d4200000006150820000000260152000000000000001000004540a20000000038852000000000000000000000000000100000300c120000000360152000000000000001000003100a2000000000000000
  | 7, 5 => 0x650c9200000000488020000000000000010000063105200000004350c2000000021480200000004140220000000601052000000031016200000003100e200000001601220000000600c5200000003040a200000004601520000000254062000000063105200000000000000000000460d520000000000000000000063105200000006141620000000000000000000032406200000001040620000000611152000000005414200000001000a20000000300c420000000620d520000000314c420000000000000010000060115200
  | 7, 6 => 0x640e2000000061508200000000000000100000360152000000063105200000006010920000000000000010000000012100000004208020000000000000000000000000001000006510d200000000389520000000464c420000000000000000000031055200000000385420000000610c9200000004140a200000001651420000000314c420000000165002000000000000001000003240e200000000384120000000631052000000061095200000004150d200000000000000100000058542000000000000000
  | 7, 7 => 0x1000003000e20000000601052000000025480200000000000000000000310c020000000454162000000060115200000002005420000000354062000000000000001000006210d200000003101620000000324802000000020041200000001500220000000300c520000000621152000000030054200000004505420000000068c020000000454542000000030084200000000000000000000600852000000041416200000000640a20000000038062000000031080200000003000620000000651052000000004806200
  | 7, 8 => 0x6150c200000000000000100000460c92000000000000000000004140e20000000300552000000005840200000003110c200000003540e20000000000000000000041415200000006010520000000650c92000000000000001000001601220000000150c12000000020006200000004609520000000000000000000063105200000000000000100000000000010000046015200000006540e200000000000000000000610d52000000015055200000001500a200000003609520000000654c020000000464c42000000030016200
  | 7, 9 => 0x41480200000000000000000000000000000000002802200000003548020000000464c42000000006514200000004505420000000614162000000000000001000001640a2000000065105200000006310520000000414162000000003806200000001640e20000000000000010000000000000000000000000100000310d42000000016480200000006510520000000038802000000016012200000004551420000000048852000000065105200000003011420000000000000010000021484200000000000000100000058c1200
  | 7, 10 => 0x58542000000063115200000000000000000000600d520000000455142000000004895200000006510d200000003100a200000000010410000000464542000000004854200000000011410000000200062000000032412200000004140e20000000048412000000000000001000000000e10000000000000000000065105200000006010520000000610c9200000000688020000000310022000000036054200000003110c20000000048c420000000631052000000063105200000006310520000000160802000000042094200
  | 7, 11 => 0x6010d20000000048c020000000600c92000000063105200000002100220000000038122000000000806200000006210d2000000000000000000003248020000000000000010000041480200000001640e200000006310520000000254942000000000000001000006210120000000264542000000065105200000003640a2000000016412200000006310520000000038802000000000000001000000000000100000621052000000004806200000004645420000000300d4200000000480620000000400402000000036002200
  | 7, 12 => 0x3110d200000003100e200000004141220000000600c82000000025080200000003000a200000003140a200000006510520000000354122000000005802200000001500a200000000688020000000038022000000031002200000000000000000000028842000000000000001000000280620000000600952000000041406200000006110d20000000264c420000000620d5200000003140220000000260152000000036095200000006210520000000354d420000000150022000000000006100000000480e200
  | 7, 13 => 0x61416200000006008520000000414122000000060105200000000000000100000610952000000000000000000004148520000000360022000000000855200000000488020000000621052000000065105200000006510520000000455142000000065006200000000580a2000000046095200000000380a20000000610d5200000003100a20000000000000010000016012200000004140e2000000000000000000000488020000000464062000000000000001000000640a200000001505520000000651052000000010041200
  | 7, 14 => 0x354d4200000000480e20000000028802000000000000001000006510520000000631052000000041480200000004150420000000300d42000000000000001000006310520000000300c12000000036015200000003108020000000631052000000000000000000000000000100000000000000000062105200000000285520000000000000000000006854200000006010520000000058c420000000600c520000000064542000000000000001000006310520000000460d5200000000480620000000600d52000000000000001
  | 7, 15 => 0x65105200000004145420000000000000000000020081200000003101520000000068c0200000003000a2000000000000001000006540a200000000000000100000325052000000041441200000000541420000000620d5200000000000000100000651052000000000000000000003010d20000000414122000000060109200000006009520000000324c8200000000000000000000651052000000036015200000003600620000000164c020000000000000010000026015200000000000000100000000000010000046484200
  | 7, 16 => 0x4050020000000460d520000000350022000000061416200000001640e2000000000000001000000000000100000464c420000000165002000000062105200000003001620000000058c52000000000000001000000585420000000038542000000004880200000001651420000000464542000000005884200000001640e2000000063105200000004350c20000000000000010000005806200000000640a200000003100e200000004149520000000160122000000030054200000000690520000000000000000000031454200
  | 7, 17 => 0x4140e200000002549420000000414c0200000006310520000000310802000000030006200000003500a2000000032480200000000640e20000000100412000000045406200000003110c20000000610c12000000006006200000006010520000000150552000000000000001000006010d200000006510520000000160122000000000000001000000580e200000006010520000000420802000000065105200000003101620000000600c520000000650c92000000000000001000000001210000000631052000000016012200
  | 7, 18 => 0x161000000063105200000000480a20000000631052000000005880200000003000e20000000000000010000041412200000006510520000000000000000000000000001000004540e2000000035505200000003001520000000610c1200000003609520000000048c4200000006010920000000364022000000016402200000003100e200000001640e20000000651052000000061416200000000480220000000058552000000015080200000000000000100000600c920000000460c92000000000000001000000640a200
  | 7, 19 => 0x454802000000061095200000004210920000000038c1200000006150c20000000310802000000000000001000000640e200000000000000100000464c4200000000000000100000621052000000030016200000000000000100000314c420000000038402000000000000001000000000000100000360542000000041480200000006510520000000460952000000000000001000000280220000000100412000000030054200000000651420000000651052000000030406200000000000000000000068c02000000065105200
  | 7, 20 => 0x60105200000006510920000000200c120000000058d42000000062101200000006310520000000000000000000000000000000000008010000000324c820000000000061000000000000000000000640e20000000621052000000000000000000000000000000000200402000000000000000000006210520000000460c92000000035054200000004140e20000000631152000000000000000000003110c2000000060105200000001601220000000000000000000000000000000001601520000000260022000000005440200
  | 7, 21 => 0x1610000000048c4200000004645420000000615082000000000000000000004340a200000001601220000000000000010000061416200000003000e20000000214c42000000016012200000000000000000000450d4200000004148020000000150022000000063105200000000000000100000610d5200000000280220000000000000010000000000000000000651420000000600c5200000000485420000000651052000000000000001000003605420000000631052000000043402200000006250520000000048c4200
  | 7, 22 => 0x45412200000006310520000000414022000000000806200000006210d200000003248020000000048c420000000300c120000000000000010000065006200000000580a200000000000000000000254942000000000000001000000000000100000611152000000016500200000004141220000000600c8200000003010c20000000651052000000005802200000001500a200000004141220000000068c4200000000000000100000631052000000003854200000000000000100000160152000000004816200000006510d200
  | 7, 23 => 0x1640a200000000081520000000000000000000063105200000000000000100000610c9200000004140a20000000028062000000016514200000000008010000000214842000000062105200000006210120000000324c4200000000000e100000003104120000000000000010000036095200000004601520000000150802000000000000001000000000000100000414c4200000006210520000000600d520000000048c02000000000000000000006008520000000600c92000000000000001000000000e1000000000000000
  | 7, 24 => 0x541420000000620d5200000000000000100000621152000000065105200000001510d200000000380a20000000610d52000000000000001000003600620000000048c1200000000540a20000000100412000000015002200000000000000000000250802000000000000001000006510520000000048c02000000065012200000006110d20000000300d42000000004840200000003008520000000038022000000065480200000000000000000000300c120000000360152000000031095200000000000000100000354d4200
  | 7, 25 => 0x16500200000004150420000000324c020000000300412000000000000001000004601520000000058542000000015055200000006110d20000000601052000000065006200000000580a20000000631052000000063105200000004350c20000000000000010000065105200000003100e20000000310c0200000000590d2000000041440200000006011520000000464c42000000000000000000004141220000000600c820000000000000000000065105200000000000000100000058022000000061095200000001500a200
  | 7, 26 => 0x69052000000000000001000002008120000000048542000000065105200000006510520000000300d4200000000640a200000003108020000000300062000000006880200000003140620000000300c12000000036015200000000640e200000000000000100000000000000000021484200000006550520000000324c820000000621052000000061416200000000685420000000420802000000030095200000000000e100000003005420000000354c420000000600d5200000000288020000000650c92000000060085200
  | 7, 27 => 0x41504200000004350c2000000046095200000000580e2000000000000000000003100e20000000604c42000000000000001000001601220000000405002000000001855200000000280220000000000000000000005815200000001640e20000000000000010000063105200000003000e2000000005414200000003140e20000000620d520000000651052000000003854200000004505420000000621052000000003802200000000388420000000054542000000041416200000003600620000000058062000000003806200
  | 7, 28 => 0x651052000000006905200000000000000100000610c120000000610c92000000000000001000004208020000000314802000000061416200000000000000000000048022000000015080200000000385520000000000000010000063105200000006150c200000000001210000000210802000000065105200000001650020000000000000010000061115200000002000620000000414c02000000005854200000004151520000000354c02000000000000000000006150c200000006010d20000000631052000000000000000
  | 7, 29 => 0x480a20000000314c420000000464402000000000000000000002005520000000048c4200000000288520000000000161000000063105200000004645420000000214842000000000000001000003101220000000160152000000042094200000001640e200000000480220000000414c1200000006010520000000000000010000021402200000000480a20000000000000000000005880200000000640a2000000003880200000003108020000000300062000000006412200000001640e200000000640e2000000000000000
  | 7, 30 => 0x84120000000650c92000000000000001000004640620000000414c42000000005802200000001505520000000000000000000063115200000006510d200000001640e2000000000000001000003500620000000464542000000006880200000003100220000000450d420000000164022000000026015200000004609520000000414c0200000000685420000000000000010000026002200000004508020000000000000010000042109200000006110d2000000000000001000000640e2000000036412200000003000e200
  | 7, 31 => 0x28952000000004854200000003001220000000000000000000000806200000006210d20000000314c4200000001500a200000003248020000000364542000000004884200000003240a200000001040a2000000004806200000002549420000000000000010000062105200000003500e20000000000000010000025402200000000000000100000360022000000000000001000001500220000000360122000000045514200000003100a2000000000000000000000000000100000651052000000032402200000006150c200
  | 7, 32 => 0x485420000000068c420000000360542000000026015200000000000000000000354d42000000021454200000006510d200000004505420000000160152000000004816200000000480e20000000048c4200000000000000100000028062000000063105200000006150820000000000000010000036095200000004209420000000000000010000000000000000000000000000000601052000000065105200000000010c10000000160c020000000048c0200000006310520000000048c5200000000000000000000600c9200
  | 7, 33 => 0x10000000000001000006050520000000000000010000041402200000000640a20000000354022000000065105200000000380a200000003000a200000006510d200000000481620000000000000000000063105200000000485520000000414c02000000046454200000000588520000000000000000000061115200000000000000000000000000000000000000000000000000000100000300c4200000002508020000000414842000000035080200000006009520000000635052000000003802200
  | 7, 34 => 0x10000000000001000002545420000000048c02000000002880200000000000000100000600c9200000006310920000000000000010000000006100000006010520000000008062000000031016200000006210d20000000600c5200000003248020000000324542000000015041200000003510c200000000000000100000460d52000000000000000000002549420000000610c9200000004140a200000006141620000000165142000000000000001000003540a200000001640220000000000000000000004880200
  | 7, 35 => 0x414022000000045108200000000000000000000310c02000000065105200000001004120000000000000000000060105200000000390d20000000069052000000060115200000000000000000000311152000000020081200000006010920000000250802000000003802200000000589520000000000000010000062115200000000585420000000000000000000000000000000000280620000000324c8200000003241620000000300d420000000058412000000000000000000006310520000000360952000000043406200
  | 7, 36 => 0x310c1200000006010d200000003545420000000464c42000000046015200000000580e20000000000000010000030016200000000000000100000405002000000000000001000000000000000000650c9200000001640e200000004140a200000001640a200000006109520000000048d42000000000000001000004601520000000038542000000065412200000001505520000000300542000000060105200000006510520000000068c0200000000380a20000000610d5200000002641220000000651052000000005806200
  | 7, 37 => 0x100000324c820000000460c9200000006341620000000414162000000000000001000004140e2000000003806200000006141620000000631152000000004802200000002005420000000000000010000035416200000003110c200000000000000100000601052000000005406200000000288020000000048022000000041504200000001601220000000414c02000000000000001000000000000100000414c52000000000000001000004348020000000214842000000000000000000006510520000000610c1200
  | 7, 38 => 0x6310520000000000000000000000000000000000580620000000310022000000016012200000006009520000000000000000000000000001000000000000000000414552000000006905200000006210520000000324c020000000200812000000003815200000006310120000000000000000000000000000000000480a2000000000000000000000000000100000058802000000000000000000000480a200000003011520000000000000010000045054200000000000000100000310c0200000000000e1000000006880200
  | 7, 39 => 0x1610000000000000000000002802200000000385420000000065142000000030040200000004140220000000000061000000065105200
  | 8, 0 => 0x100100000000008510000000000c41000000000054100000000000000100000000c01000000000002100000000000000000000000161000000000055100000000000e100000000000a1000000000054100000000000000100000000841000000000000000000000000610000000000061000000000000001000000010d100000000010510000000000c810000000000d510000000000021000000000101100000000000e10000000001041000000000105100000000000000000000000000000000000006100000000010c100
  | 8, 1 => 0xc01000000000054100000000001610000000000000010000000115100000000008010000000000061000000000080100000000009510000000001141000000000000001000000000a10000000001011000000000000001000000008010000000000c410000000000000000000000000001000000000e100000000000000100000000000000000000002100000000004110000000000061000000000016100000000005410000000000c81000000000012100000000000e1000000000016100000000000e1000000000002100
  | 8, 2 => 0x151000000000084100000000000a1000000000012100000000000000000000000061000000000054100000000000610000000000c910000000000000010000000000000000000000210000000000000010000000080100000000011510000000000c010000000000851000000000012100000000000a10000000000000010000000084100000000001610000000000d410000000000021000000000000001000000000000100000000c1100000000000000000000000c410000000000000010000000015100000000000e100
  | 8, 3 => 0x610000000000c4100000000001610000000000d510000000000801000000000115100000000000e10000000000c010000000000c4100000000000000000000000c0100000000005410000000001091000000000105100000000000a1000000000000001000000008010000000000c91000000000105100000000000000100000000d51000000000002100000000001210000000000151000000000094100000000000e100000000004010000000000000000000000000001000000001210000000000121000000000016100
  | 8, 4 => 0xa10000000000000000000000000001000000000000100000000000000000000000001000000000a10000000001051000000000101100000000001610000000000000010000000002100000000008110000000000811000000000006100000000000000100000001001000000000012100000000010c1000000000040100000000005410000000000121000000000000000000000001410000000001001000000000000000000000000a10000000000000000000000000000000000001610000000000121000000000000001
  | 8, 5 => 0x95100000000004110000000000551000000000006100000000010c1000000000105100000000010510000000000061000000000080100000000001210000000000d510000000000141000000000055100000000010510000000000c51000000000000001000000000000000000000c9100000000000000000000000161000000000002100000000000000100000000c01000000000108100000000008010000000000000000000000000001000000000e10000000000c0100000000005410000000000000010000000104100
  | 8, 6 => 0xc010000000000000000000000095100000000010c10000000000c410000000000061000000000080100000000000000100000001051000000000080100000000011410000000000021000000000000001000000000000100000000d4100000000010d1000000000016100000000000210000000000c1100000000000a1000000000105100000000000e1000000000000001000000000e100000000005410000000000c8100000000000e100000000008510000000000c1100000000000000000000001011000000000000001
  | 8, 7 => 0xe10000000000c4100000000001510000000001081000000000084100000000000e10000000000c01000000000080100000000000a100000000010510000000001051000000000000000000000000000100000000c9100000000000a10000000000d410000000000061000000000000000000000000000100000000c11000000000002100000000000000000000001051000000000000000000000000210000000000541000000000000001000000000e100000000000000000000000c41000000000012100000000010d100
  | 8, 8 => 0x54100000000000610000000000c410000000000c41000000000000001000000000a100000000000e100000000010910000000001051000000000054100000000010510000000000c410000000000951000000000000000000000000000100000000801000000000006100000000010d100000000010910000000000121000000000040100000000000000000000000c0100000000008010000000001001000000000012100000000000000100000000000000000000015100000000009410000000000121000000000012100
  | 8, 9 => 0x100000001151000000000108100000000005510000000000c010000000000000010000000054100000000010410000000000000000000000000000000000004010000000000c4100000000000610000000000801000000000080100000000010010000000000d5100000000000e10000000000811000000000000000000000001210000000000121000000000105100000000001610000000000000000000000041100000000000000000000000000000000000016100000000000e10000000000141000000000108100
  | 8, 10 => 0xc010000000000551000000000000000000000000a10000000000061000000000000001000000000000000000000d51000000000080100000000000a1000000000114100000000000210000000001051000000000016100000000010510000000000021000000000000000000000010810000000000000000000000080100000000001210000000000c51000000000040100000000008010000000000c810000000000c510000000000c010000000000c4100000000000e10000000000c010000000000851000000000016100
  | 8, 11 => 0x10000000016100000000005410000000000541000000000000000000000001510000000000841000000000006100000000000000100000000541000000000115100000000008010000000000c0100000000011410000000000c910000000001051000000000041100000000001210000000000000010000000000001000000000000100000000d41000000000105100000000005410000000000c810000000000c4100000000000e100000000008510000000000c4100000000000000100000000121000000000000001
  | 8, 12 => 0x100000000d4100000000001210000000000000010000000015100000000008410000000000141000000000006100000000000a10000000000c910000000000c4100000000000a100000000000a10000000000000000000000000000000000000000100000001091000000000000000000000000000100000000061000000000002100000000000a10000000000021000000000105100000000008010000000000c41000000000094100000000000000100000000c0100000000001610000000000021000000000012100
  | 8, 13 => 0xe100000000000000100000000c11000000000041100000000000000100000000161000000000054100000000000e100000000005410000000000c41000000000105100000000000000100000000c410000000000c01000000000000000000000010910000000000061000000000104100000000000a100000000005410000000001011000000000084100000000000000100000000801000000000006100000000010c10000000000021000000000055100000000008110000000000941000000000105100000000010d100
  | 8, 14 => 0x4010000000000c410000000000000010000000000001000000005410000000000c01000000000104100000000000a10000000000c010000000000951000000000016100000000000210000000000000000000000080100000000000000100000000c410000000000021000000000114100000000008110000000000000010000000000000000000001610000000000801000000000105100000000001410000000000000000000000000001000000001610000000000161000000000002100000000000a10000000000c5100
  | 8, 15 => 0xc010000000000c4100000000010510000000000061000000000085100000000000a100000000011510000000000c01000000000006100000000000a100000000001610000000000541000000000012100000000000210000000000541000000000054100000000001210000000000c010000000000c410000000000061000000000000000000000010510000000000000000000000000001000000000000100000000d410000000000c1100000000000000100000000c5100000000000000000000000161000000000094100
  | 8, 16 => 0x100000000d410000000001081000000000041100000000001610000000000c410000000000c010000000000121000000000054100000000000a100000000000e10000000000000000000000080100000000000a10000000000401000000000002100000000010d100000000010010000000000541000000000095100000000000000000000000c410000000000c510000000000c410000000000000010000000002100000000001210000000000000010000000000001000000000e1000000000012100000000000e100
  | 8, 17 => 0xc0100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 844 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 844 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2316 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2316 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712)))))) (range_split (range_split (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856)))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))))) (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304))))))))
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
private theorem z8_976 : ∀ i, 976 ≤ i → i < 985 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 976 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 985 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592))) (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)))) (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282346708046930157523568730558169088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104968__k11_aux

theorem PEqualNP.Outside.V_meta_104968__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346708046930157523568730558169088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346708046930157523568730558169088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104968__k11_aux.upper, PEqualNP.Outside.V_meta_104968__k11_aux.lower⟩
