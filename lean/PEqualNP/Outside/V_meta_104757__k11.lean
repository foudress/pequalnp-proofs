import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104757__k11_aux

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
def goal_123 : Nat := 0xffffaa00cc0000000000000000000000ffffaa00cc0000000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000cc00c000f000000000000000ffffc000cc00c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa0000000000f000000000000000ffffaa0000000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00cc00c000f000000000000000ffffea00cc00c000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(26, 90), (27, 91), (41, 105), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (56, 120), (57, 121), (58, 122), (59, 123), (73, 105), (74, 90), (75, 91), (75, 107), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (104, 105), (104, 120), (106, 107), (106, 122)]
def r1sG : List Nat := [26, 27, 41, 43, 48, 49, 50, 51, 56, 57, 58, 59, 73, 74, 75, 75, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89, 96, 97, 97, 98, 99, 99, 104, 104, 106, 106]
def r2sG : List Nat := [90, 91, 105, 107, 112, 113, 114, 115, 120, 121, 122, 123, 105, 90, 91, 107, 112, 113, 90, 114, 91, 115, 90, 120, 91, 121, 112, 105, 113, 114, 107, 115, 105, 120, 107, 122]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [109209398631024, 91583255507034, 109175172132969]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc000ffc003ff0ff3f03c0ff0fce03ceccb0db32daaeffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ffcab7ff6ff3f4bd4ff0fce17ceccb5db32daaefffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (26, 90), (28, 60), (30, 62), (30, 94), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (70, 78), (74, 78), (74, 90), (76, 78), (80, 112), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (88, 120), (92, 94), (92, 124), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 28, 30, 30, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 70, 74, 74, 76, 80, 82, 82, 84, 86, 86, 88, 88, 92, 92, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 90, 60, 62, 94, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 78, 78, 90, 78, 112, 90, 114, 116, 94, 118, 90, 120, 94, 124, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [94790437452912, 63971026432060, 59503924899900, 94687758938190, 57570249035376]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2ef31284
  | 6, 0 => 0xfb022fcef1c05751ef1d8f74d37497c9c9dcc0d1a2731a4e83f0f7ea77c76deb4900c2cb3f07944f14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002200220022002200220022002200220055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa0001555400015554000155540001555488888888888888888888888888888888505050505050505050505050505050588888888888888880000000000000000000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaad5550000000000005555000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4365f0643725064765e064376d064375c0643760b643761063765a06943765638765064376506
  | 7, 0, 0 => 0x4376506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xf83c0ef03ff1cce243cfd368367ccb6fff0003ffe0003ff0ffc7b00c02000fd300006c036ffffffc0000
  | 0, 1 => 0x7c3f10fc03ff003c00e1c97c9833490e331dbc3023683670000000fffc001f000000ffffc000003ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3d2ff53ff5cce2d7cfd76976fccb6fffab43ffecadfff4ffdfb48c42d54fd72152fc436ffffffeab93
  | 0, 1 => 0x5c2d00ac0148002c008189689033490a331d2830276976f88a4c0054bc0013000000551b2b7ab43ff6c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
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
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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

def isoMv_125 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (26, 90), (27, 91), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (41, 105), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (70, 78), (71, 79), (73, 105), (74, 78), (74, 90), (75, 79), (75, 91), (75, 107), (76, 78), (77, 79), (77, 109), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 26, 27, 28, 29, 30, 30, 31, 31, 41, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 70, 71, 73, 74, 74, 75, 75, 75, 76, 77, 77, 80, 81, 82, 82, 83, 83, 84, 85, 86, 86, 87, 87, 88, 88, 89, 89, 92, 92, 93, 93, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 90, 91, 60, 61, 62, 94, 63, 95, 105, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 78, 79, 105, 78, 90, 79, 91, 107, 78, 79, 109, 112, 113, 90, 114, 91, 115, 116, 117, 94, 118, 95, 119, 90, 120, 91, 121, 94, 124, 95, 125, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [65074313711164, 95894260825200, 113650595164265, 82597512821838, 57639253666160, 111451371690608, 95791582442062, 82838769201242, 65005595217468, 82597511838798, 59572931881276, 113452487831657, 90409586867568, 58675015339580, 65074833027132, 109209398631024, 98101872184944, 113650594377833, 111279100284528, 65005593456700, 112520817502576, 58469125344828, 94687775781198, 82837960945754, 96032740960624, 59503941742908, 65108673449532, 65108674432572, 82838767431770, 116948929698416, 113487739698288, 57570265878384, 95911841394778]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 44
  | 6 => 551
  | 7 => 2387
  | 8 => 1170
  | 9 => 57
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe3eb092578952e9a
  | 5, 0 => 0xfe7528fffc9e3b22f67e80e5f15454adeee29c58e99a31f5e9973b3ce500e028e21b1687d2b4151cd20e6cd1cd77650ac5b8a4cbb2f4406fb1661f8eafca9d3ca990044da3e3d8b1a2e796b9a110b3ee8fd4d6328ad1f8e8893557608744236a803aa16c7fee0c497fb5094e7c9689747a7f8317757478fa6a33f6e668f3e0516285cc6f59e37893576c335b5113cb544b58acff45a349c63b6af21735bf9a032abca27b1b73f66a1427b6400c4bb137
  | 6, 0 => 0x2388e114230de6e3227cdd7821b7d72221945af4213c20d720c376241f1dea851d7b666a1d3fca581c478a001c465ea61bf8658f1afaa6071a562b2919be66e218fe1a4818aa20c1184ab14017f6bf5a16dc6ffc16acae38168b058315f1f44e15dcdad615ae576d1511e10714f2e7dd14952d9b1486977c14820ea513fd840713863b6412b3e27b1279e80e11cc76e70fc615a70fa9a8ee0f01ab7d0e228d240dfdc9e40da4120c0c449e520acb36360ac95fb70a57333709b682d9095f087e0937515f090b09950783f89c062a8c40047c4d100453b61d0425aabe03eb20ac02941f4d02340da3020acc9701e5ae7c01c6b5520186902f00d3bc6e00c13622
  | 6, 1 => 0x3dd9ec3d3dc53ec43d63938e3d59a9933cb17ee43c14537a3bf11e4f3b8b1ec73a7f17023a39cd813a20fb0f39fe346c39f0d07a39f035cf39d10b2e396ce8223929f31737ea9a4a37e1ea7f37dbcef537ccc28937b2460c37aecd14378053da3701c371368cab0d367d8b873659352534e409ad34e3dcaf3485aa123443161734024ad933a48887334a799e3313d60732de056a322e71ef31accc2f30e3552e30ba5a912d23ed9e2cc470a82c9b5c252c722a542c14dabd2bb4558229c851fd298dfb4428d42da227dcde3c277a1cc4274de056270d9af62678fe5e260033f725f9d85725d51cc52554cb7b24f8a9722495a00a23dca28723be073f239069dc
  | 6, 2 => 0x5b458e435a7f16b65a7e06c25a42e12259afb42359a5c11f595609c8594311d45912eafc591270ca58c4cf8958af886357d8c646572b2a7655f7757a54c2e86d5473df6053de97fc53b5d43d5344a9ed53326074531fc35f524bda18508c01605088e0424fb7de504f9ae58b4f4b97374f2fe88a4d0331b24c9785b74c1573b74b6d34be4b3e9d3f4a722e714a219f0049dfc736491a439a49048f0148b85656489c325f48881581487d011348761d8b465e42fb462baa9b4606c09b45821b8644d4bd194441ba77442f1a904416949943ebabbc4317e3274220107b411f5d9740a38dfa40a0566c406b17813fc4d69e3f8ded173f8ac88b3f65e7f43e18fce2
  | 6, 3 => 0x7e6629c17de191a77d5803057cfb40037cd0a2357c5316f07c4178027bea158a7ba5442379cd74b1793e80fe7906935b789afcba7845aabd777b720277672ddd76e0827275e2df497521280873a51432728d314972571e78720a766e71827a67714cac3770b43eed7013aba37009635a6f6609b36f1395bd6d9857e86c7441bd6ace7dd16a102b7868a8cb336858906967bd7f8a67bc39d967baf87d661f824865eeb88d655d0c4e65296ace64cceaec64cb721664c99bd26425a81963cc861c637507aa62ed0c36625d20d160f5a0e760cce5f65f20eae75e9937f15e72647d5e0673935dda439a5d31513a5cce53255cc451b75bd947e35bbe0abb5b75dbc8
  | 6, 4 => 0x9bac10fa9b468ff39a7f5d0d9a58c5f79a0784c19937019099259f9c98c57d1398ae475198aa92bf987f83bc9700e681965048c595f7e16b95932e6094317fce94193d6893f2853093b109d49358e15692f328fc91fc2bdc91396382910c389590952a708fd583a48e427e658dd0b7ad8d0997eb8cf978fa8cdb9e198c289b3f8c03d5198befd71f8bd1ffd18b3372418a36234e89f7d1be89bfe84e8969b73a8956d8cc890e09fe88c4b2de87dc5ec08756b3688709e46086c6255e86b4123185c92c2a85b60a38859a9d9f858214c6845d9c6c836b2d9e82015d0e81bebe2b817bd17a812efffb80ae08d9803246517fc6f6717f54d1e87ea27e177e6e664d
  | 6, 5 => 0xb896f78ab877ed30b83ef91db661ce22b5eacb2db5c34092b46417d7b430dc2ab3a25d56b31a9de2b2c6843fb2779262b1c02771b169cf96b14341cfb088981cb0704765b0397270b0139e27afed39c5af6be562ae9bd81fae585587adf4fb33ad743b45ad101839aca7f892ac51d227ab7ed8a2ab053593aa77a414aa1e1788a9f3d39ba9d352cba99c9a41a8f8ca61a806d3b1a7820168a7758228a72cd026a693e75ba56705e8a5627e44a52fdadba52699f1a5267c08a4416bbaa3e17beca39652c7a359ab5da2e796b9a2c7f492a2b3650ba27b76baa1bdea7ca171b1d1a16eb0f0a10f204ba038174b9f430d359f10b2649f06af359d7b12599cb7b198
  | 6, 6 => 0xd690940ed63167d1d5a8caf8d50c726bd4c3268dd44a7643d3144097d26ab654d23d34a7d20e6cd1d1ef4e40d12d4ba0d0236fbbcf8ef8eccf71a7dfcf1baa75ced7c643ce050d25cde12d76cda9f147ccccdd3bcbfe7f41cbc1d730cb78c11acab14746c9ce824dc9439cb4c8d88206c84dee38c7e7eeb0c72c4ad5c6f4f36dc6d2baefc62a5cc8c463debec405e489c33e15a2c2dbc266c2b52095c289b0abc27e78b9c18e893ec18e6182c11ed75ac01d4c69c00b2be9bf2e0c2ebecb5088bdf8c20abdc05793bd33e8c4bd0666c3bc577e96bbdb2620bb9ec7a7bb1c93a7badc8891bad05afcba017312b9fbcf51b980bd87b96108cfb946b902b9297969
  | 6, 7 => 0xeef722e5ee6b1b96ee3e668fed8394b7ecf4126dec45317dec41a986eb7e54aeeaec39f0eace9d9feaac4334ea8212b6e866a55de866021ce86049dbe824142ae7d1f96be7c2af07e7ac0757e74f12ace704dad0e68a1328e63e1187e630eb4ce62a4ff5e61719bce5fc3eaae582e842e55accb7e51ba887e3c38a0ee392bed3e387fa5fe3157cc8e3007142e2bd823fe2aae3c7e27839b0e17f090be11c4e58e106d764e0a272b6e05d2cebdf68e9fddf4548b4deca5c6dde2c2ce8de15e203dd9fd9aadd5f1ebfdc1bd68cdbcbd794db5e2894daeb2d0cdac790c0dab43414d9cc54e7d9c0cd35d8701b03d7f1e4ccd755e02bd7478246d72da9c9d6e1a078
  | 6, 8 => 0xffe8bc53ffb3482effadbfc1ff68ba9eff64e739ff20719bfeb0d464fd2d8d62fd110ed6fc4fae42fbf3b353fbbe1c20fb8af428fb7065a6faec67d9facd380efa8ebc6cf9cca946f9871a24f94cd436f744a425f7313fc6f6e03321f6b22716f5d78a13f5059b1cf490ecd5f48ff787f3e6424bf3c7877bf39412edf3284a41f28e4b8ef185ecf7f184c1bef1628940f10ab238f0295605ef069d33
  | 7, 0 => 0x6eb86ba06ea8bbd06e6a5af06e6829306931115067fba65067c257e0679547206702c4b065e0f1506477c68062a64c90625404d061fa53005f3d59705d95f5205a2884c059368410587632c056c0a58054191a105382aab04d04f7504c9cdcd04c274a204999e05044817e303d1490503ac647f03688d650342b7420307533203037fac02e3c52702d6b59702c36ffb02b3099f02af43b602a5da07029cf2ff02941f4d02884e510217769f01fe7fba01db182601d9bbc601c8edaf01c0a2e7016e37730162624001520e14010903cc00e3454100dc2c9a00c6e6fa00bd337000b1af680090104f006f4674006a65ff0061072c002734cd002483ea0016ae53
  | 7, 1 => 0xe150fb00da8d0900d8014360d3d499b0ce5b7c40cde70a10cd661dd0c902a490c8af2c10c5d80320c52c6710c18f2de0be626c50bda75390bd4b01b0baad0170b54e87e0b5267ab0b4e86960b4507a70b4428630b39e2650b37ca880b35b8ad0af91c830aef37990aec1de60a91bd830a6f5a300a61ec200a5779500a54bc5a0a3ba75e0a35e04f0a3338700a16031a0a0e18860a03363809e8b8d709d4292b09c3526309928d3a097a6621095079ee0933948308ff05a508f32e1e08aec66908a9fb4608a75b8a089a90f10898c72f0891d3ec08809e490877477e084aa35d0827c1c507c812d807b3f6a507986884076ca8b50752c675072f7f9a072b8fbc
  | 7, 2 => 0x14e9bf2214e04d8314a557e014a27132149189b6146ac20b14415da414339b25141e639313db80c413cca60e13c0d07813a8855013a74aa01385109f137d159a13525e14134bd769133b4337131525f912e3be4f12d65d86126d9114124bebdf124b489e123acfc012373fbc120d0f3e11a7f5891198a3781184775f11523d8b110d860010daede310cb88ff10c2f50510b8574d1092fa651090d49310820ec2106f59aa1062d7fb105fae6e105286ac1050cf87101631ce0ffd77280ffd0bac0fbec3860facef040f7fbddb0f682ec40f544ec70f51ff090f4dab8f0f3ec5f50f00ef090ea00bde0e9bbe830e9ae28d0e7231730e6fa2b50e617db40e34febe
  | 7, 3 => 0x1bf5e1041be5404a1bd03fd31bbca6341bb5f8361bb123a61baa94c31b7a376a1b6db82a1b591b101b072cbb1ae187861ad7126d1abab8251aa030a61a8af6b41a7a907b1a609bfb1a1c587a1a05dbac19f6988819edad7f198d37cb19832d151919e216190d62d619011df918f5ca4718d2771918c2ec0818a1d522188ddd571874ded01823ad111815c0da17e67a6017bf34b4179f56e0178e88c9175808f017115e6916e5b9d016d5794f16672ff0166030cc165ad6cc1651f184163d2d17162a77ff1626f008161fbdca160187df15f90cac15e7beba15e1007b15ce4e6915c96317157da31b15670eae1557faf4153bfe36152e33751511e10714ea93a5
  | 7, 4 => 0x22c9928a22bed460227764612271615e2254bfff22508b89222d056d21b8a3e121b89a862116864820e0c95520d44a1520cf6a4720c57e8d20b904b820b16fa020ae5540208e2214208cfc252086e9f0206c5824205b4efb204a2fe52014f6c6200418631ff036351f3c79491f384a711f35f31e1efd96b61ef8e0651eeae19e1ec9a6f71ec773911e89ccb61e8773b91e6fda161e54eed61e502afe1e4bb9171e2ef8a01e164d8a1df8bd821df847301de50b0d1d79596f1d63285b1d2d173c1d1df0f71cf51ab41cd9d5571cd38c101cbc460c1caf01861cadccc41c9097a41c8e841f1c8d0fad1c71e4881c5e9a9f1c5b2ca51c355ec21c1b4f211c0f84c2
  | 7, 5 => 0x29529a61293cc1c12931c029291bb89a29118cb728fb3b4428e7344628b48a2f28a985ec2899f5ac2879f2b528727a44285c4dd9284d8d952829122c27f01d0327daf619278b7ca5277ca5ed2773b8db277030e42757fe68274327e32738bc49268b5817267858ab266ee02626668a4326653d7e265d76572647d3f2263cde682634f4c4263428a32604191425fbf88525ea264325d99be225d0e70c25c8bcd825ba81a2259602d12534f6d3251ff9a024dbb8c024d1ae5b24b64aa324b201962490f636247d0fd3247402ee246cacb82457c97324547e9823daaaca23977c0c238c1e28237588cb231f235d231151c22303c0fb22f80cc922ee679722cbbd57
  | 7, 6 => 0x2f996bda2f96fda92f60310a2f4f3ae72f3605002efc0c8a2edc79862ea7b6542ea2529b2e9e47712e7a9d432e2d98992e1b1a982e17c79a2e0e63d32dfeff862dd1e7c02dcef4e22d8fa4172d7306ce2d36a8552cfc5ec32ce16d0d2cc663a72c9b5c252c9b14692c8ff57a2c8ec7e42c5edd722c4f33532c46766c2c1954252bf013192bbf38c12bba257a2bb31bf82ba9d5592b92157d2b895bc02b6bd6b12b57f9062b41ce8e2b2ee6b12b03cfe62ae907422adb17f52ada22932ad6f7972ab7031e2a90604b2a5c92ff2a5397032a2a827c2a23f4e02a23497e2a12516729ffda8d29fb7a3429e3487529e0b7ed29ce02d529b8cb4329930643296ceded
  | 7, 7 => 0x352a87163524f8263506e00b34fde58b34fd8f9434f621a834f5a8ff34ee810e34dbcbf634d5f65034b1ebf234b07cb834ae4b4a347ab70e3449c641343c79b93435bb983429b5c1340361eb33fed9d133aaa62733a2557d339b81943352c39633444f00333192483315346132f05017328181fc327dfa05327c845f325fc724325632be3233e70f322ea59131fa49f931e848ac31d1f65631cb1f3231c0736031bf4deb31b1172131a30c97318250eb3124f00d30fe9cc530fc9c9530f8a76830ed730b30ea050630e893b330d7469130c1874830be633530b8cf8c3096061d3065364c2ffe65202ff925e82fd35c222fce003c2fbed9f72fa98a592fa77c28
  | 7, 8 => 0x3c9cdd8f3c766e513c763adf3c7613233c5f2e903c58ab683c26095c3c1464d73c04213f3bdd40a63bb7bdcc3b8dcaae3b801cbc3b7d12d03b6bad703b4a39333b41eb9b3b3596cf3af7f12a3aef7cbf3adc471f3a6dfa2b3a5873ea3a39cd813a15bdcf3a12801f3a04e49639f0b0df39caa023398eef70398866643969f3d63960c47f395d73d239566fbc3927368d3904278738b4604b386169bc380135dd37e546ce377e35a0377d400337364ba436ee023836e9061036c96b7d36c2c61036ae235836a54b323698b3b8367e9fd236652eb0365c1b033652973f364a8554361313f135fff72035d2ac5935bd43ca35bd0c7535a76e1935a094a8357a787a
  | 7, 9 => 0x43c39038434e2aa44345535f4331a373432d4a3a4313e07742e5da05428bfec14264aa9e426080094246cc51421ddd714213fc7641fd432741e127b141dca50e41d1236f41c1df4a41ba6c90417fc0944173eeaf415977994128b85840fe280f40cb0ceb40b38b23406ff8b6406732c9404f3bbe3ff6b5433ff50f153fec9e6d3fea01423fd7371e3f9cedd33f939def3f7e665d3f61959f3f4384b93f3f760b3f3526313f0ca2f23f02dc7e3f0028873ef727893ed82e5f3e8150a83e7ea2cb3e7a741d3e4151ca3e18fce23e1330cf3e02b9c43df1af803de22c653d965fef3d6d90453d57ec1e3d3953f53d2edc593d0b30453cd70c963cd1237f3cb5178d
  | 7, 10 => 0x4b4903c74b49022a4b0b215c4afb42544af7ca634ad9d67a4ad8304c4ab3b23d4aa191504aa167104a77870c4a4e73654a0ee0714a07da0049fd5f1949dd75b749d394c2499967a84991c11b498c6bec496638ed494aa0a14943b9a248a6f85548a0f85a48798126485b9b8f485aadf048471d16483e998a481884464803ee5847c2e0ae47bfe513478b049c4784e9054776b23b4763d51247555d4e472c79c2472b46ac46dcc42c46a7880d4640145346343317462bf69346250cd245ea104045cebaee4598f8e7458405e845791cda455d472e45553f88454df6fc453e4e0444b4b4444482dbe7446036eb444e344d443b71ab443990f343f6006e43ed5e42
  | 7, 11 => 0x52e70f8f52cde0da52c8439f52bede4352b0354c529eb8125263dbb4525c07005246ebc5521abe4551f84f4f51d60f3151bd3112519b33e6516161f9515f6346510786b5508f844a504068655025c54b50216f3b500991ba4fdeef984fdc9dd44fd24aa64f9b58fd4f95f2914f902fbe4f475a144f3155844f2f8ef04f2366ae4edfaee24eddeff44ed921a54ec9c2a14e95a0e14e944edb4e663a524e0cadc64e04f6154dec75334deb8f024daf738d4da34dc14d9065bf4d5727714d00fea84ce3b64c4cdeec904cbf4ce24cafc42b4c83a5fa4c6223fa4c30b8a94c0fbdc54be803844bd606374bc22b444bb054c54b7097a64b6418664b5bdbda4b526d13
  | 7, 12 => 0x593432a1593190ac5913de8958c9fb5958b6388d586b5a9a585f81d55852ae1558261b235821f3d6581f7268581dde9757eebc4c57bbc0105790f39457896fd0571ac8f057105f8756f8a74456cf2e8f56b5173b56b3e7e056b3893556a9b72a56a319c9567f2d785672e87f56706fb255e79f9b55e5f96d55e3890655d28c7355999c045596417f5584b28755681191555b6abc55440f995510b39e54ff352254ff0d6654c5c3a1549851f05476faa35462dc16544f6d305442c4755410e65d54101a5e54096d6653fe502253e2c52953de97fc53da855c53be1ef953b74a9a53a9b55e53874a47536a91e2533f520a533ce560532dee845302960f52f635d4
  | 7, 13 => 0x5fd6473d5f8d5de55f80e1005f7e4f5f5f57bf115f01698f5ef28c9d5eec8e9d5ee1b02f5ec9502f5ec75b615ea479365e84028c5e7a70745e21f32a5e1180a65e08714e5e0501665dfd2e695ddd122b5dd98a345dca229c5dab64d65d448e255d2039a05cf5910d5cb7b4485c8581a55c6f06355c5f392f5c5e381e5c4483305c4423e25c40e5725c2afb815c13b8715c09abb45bffbba95bf9ce315bee89055beaa7ec5bd7019d5bc1c96e5bc0aead5bbae5095ba47d135b8875b95b4e31865b2f385c5af9d14a5a9e3d925a9269665a82492a5a6ac51a5a659f515a3f1ea55a25d2055a1bbdbb59fde2ca59e6eac659b96e7759a76ea1597b1e44595a8fb5
  | 7, 14 => 0x67a3644467886c83673ef015670e1cb866e9484066e2dce0669d7bca66411bde6604f7c46602d4796602c52a66028f3c65f834e665e1950165a3f96a656adec9655879f06526cf0a64e7d4c564e4a61b646eaf97645d12ab644556d4641f140363f9c22763f6989a63d7187c63d616fc63ad1c90637cb39063522ea46322d02c630f3999630a18df62f609ef62d1bbfe629bae856279d8166236c44d62369c91620cfb8261c56d4a61c4ca0961b2090b61a38306617bcd02612176f4610723526105ed1760f4fd0160b4ef9f60ad96c660989c8260927ba8608021b66073d743603d677f6039df88602730d060171ebd601628c4600c5bfc5fe8db155fd6dc10
  | 7, 15 => 0x6ee49ddb6ed9ebf36e93a4626e86f26e6e7d88a06e6c0d696e6463096e295eb96e10a14a6dff6f096dee6d9f6de78ef06dd475796da50fba6d5cf94d6cfe579d6cf2dada6cf2899a6ce793366c89386a6c8448876c6c735f6c4a3ae16c38bf4e6c269d1a6c0ef7276b956cd36b9178b06b7f01cc6b68de716b56f87a6b3c4b4b6b34f9f16b2975c86b12ba756b04a4196af397156ac05b686a9942516a7750716a5d6d8d6a3c36a16a09992e69fa57be69d17f0b6989a0f66983ba13695d18486937a9b768fdd11e68c9207468c8312968b92df768afb552689745af6884795d68631a7e685f1858681828b06810f87c6810395f6809bf0f67fe436467ba188f
  | 7, 16 => 0x75ae762f759330d2757ec6317567283f75220ce4751f57d87516bf6674ffc07c74fe44c97477b381746f70fc7415c8647404374373ed845973e0f25573c50db873b93c3b73a5f5c373a2ad457397b7297395e601737a66e673728860732c3d9a7321822a731e70dd73199b927318b350730a40b37300c12772fb49e772bf372772b66a12729972dc726aa55e725cb80172562a0c722e46e572226be5721be5d971f0a60171ee1d6671ca9ab871809d01716ac3be7145a06f713c407e7137565e711e87ac70ff8aad70e818fb70b89b57709b34bc70988420709007b3708c04e0705a60a27047e444703d20ac7000a1446feafa706fe36aab6f1395bd6f0d3104
  | 7, 17 => 0x7d2177ed7d033f977d0107c77cfc958b7cf3aa057caee35a7c8e66227c674eb07c6316e47c4de4f57bf5e21c7be6b32d7bdf791c7bd4fcb57b92d5907b8b765a7b87862a7b6994847b4e4f277b4e07a07b286e4b7b2246947b205a2c7b0f8c157af6e92c7acfa6757aad0ea97aa2ea437a9af9cf7a94adbc7a280e4579f31e1879cd94e079bc33b479a807f87994591679802c0d79478440792b006d790c87ae78fac20b78af36c178975718788830f178804a33787a557c786cfde4786ac26e7855014277f5cd54779190027791050e77848f7c776d562d775bb9297713c9a176f25705769aab27768628ac7664c19b76547652764023167603029975b65fd3
  | 7, 18 => 0x83b3d10983af9dc383a36f5383a1def08395fa1283901014836a57f883631c4283420aeb83089a6582f8317e82aa160b828dfe7f8266625e82649a208251b45282483f6782433bf5821844638168d1ec815d7e598159c9f08141899c813abf1b8139b63e812d36fe81123de180b0623380980f6f8094519480761e00804fcc11802d20f980295af17f6653577f6643967f615d1b7f480f877f172dab7f0d5c5f7ef0b9af7eeebb767ec36c387ebd748f7ea82eef7e92f75d7e8f65687e8830077e738c597e69d7817e0913087e01dd267dda7ac37dc3de7e7dbea5f77dadb6747d9d1b4f7d7f39fa7d78da657d595e407d573e807d4e079d7d475ee27d29f06f
  | 7, 19 => 0x88dc4f8288db1f0e88d0d83988bb8eed88856b3a885e78c2884a06e78822531b88100a5d880cee8687ef607b87bd0df287b2204c87acb578875cc5a7875bae168746381b871697bc86ef078086e9adc286d4761386d2dcde86b856108698f625868b433b868ac88b8681511886798d9d86721e108666cfee864f6fe98645f2558644defa85caad4c85c8c0fd85ab29b3857a9b8085264d1984f56da284f1a8d884c8866884bc4dc284b54a5f84a63bd98496e31e8494ef1284948c63848f9194847892e484634d4484554d6184518e92844e15b2842f58ea842ce8478429fe2384219e82841b1ca48411c8bc840eb8c6840328a083e2b03383d5cc5e83bdb7d7
  | 7, 20 => 0x8ec5d16a8ebddac68eaee2548e73314b8e71c3668e51afca8e4e612b8e441ff08e1d882c8e1bccad8de891008de81edf8de4625f8dde53a18dc931fe8d8cb23a8d7cb7618d711fb68d5a4e2c8d4c72af8d44168d8d391bff8d38fc838d32f1478d31ab898d2b7cd68d2739828d1a424e8d0e7f518d0962348cd964bb8c8f94688c54985a8c4661908c3351a28c1de0528c1c911a8bee0bd78be421fe8bdc157f8bd8affb8bd1ffd18bbf66068bb145458b34b7658b3372418b313f378af201d28adf24788ac96ee18aa6c8a88a89fb078a55d22689fc154189f3052f89b5f81089a68d6f898c180c8973e9a489717e80896d434e8959ec9e890a3ec588eb1ddf
  | 7, 21 => 0x965f42d8965daa899659883f95d7360a95c3dd109592daf69575994b95738f3a95607155955aa24e95567c7d9555e7ed954ffe07950e31d49506cb2f94b45690947d2523944ae957941a97b69414be2693ff3e4593e5cbe993da54a193b4f316939971f6939290c4938aa135937bc7e49305119f92f328fc92cbdb9a92addc8092a0c6cd928e11b59254013c92165aca9205fc0f91d10b0191a1805b919a97cf91945fd99181ceca9172b72491519451913fc5b2913362cd911b07129113a2ba9110daea90fc68cc90faa97290dcb83e9033c7bb9021a2cd901e67d3901c17b59004c8ca8ffa59268f7116658f4736618f212ce38f0fd9888f0d1f5a8ef1d9fd
  | 7, 22 => 0x9cc42ee09cbee8b19ca7fd439ca0039b9c59db959c1267809c115c8e9befbcf09bdba5659bab27c59b680f909b1fd6049b0e5f319b0d9c679aff38ec9afabf3e9ae143e99a8db0ae9a80d1d29a74c3bf9a71029c9a5d01ff9a552cae9a53094c9a3e72399a1ae87b99ffa31e99f2fabf99d39a8b99c2e0bf99a96ef699a7df6a9997dd09999572f6998ff0809980fa6c993a6305992c23bd9926d703991473a39907b8ee98f4315a98f0df7498ae4751989434b79886f9ef987ee8d7985fd8989831800498203fea981c1dba97f1a08897ec0a0897b63d41979656a2972ba97397258909971b8fdd96ec295d96c5a9eb96be1b9996908a209675137a966ae86f
  | 7, 23 => 0xa40baabfa3ff56f5a3d75291a3c6529da36da1b9a323c780a314a13ba3120dc9a2ff69a9a2feb719a2d4b0bba2d128c4a2d0e46fa2c6791ca23591f7a21b967fa1bba7cca17cfcbda17419bfa16eb0f0a14e09a6a147638ea13bc272a1340ca8a0c97d86a0bca6aaa0ba5741a07a6f98a03607f4a0331f3e9fe9ec669fc1b3f69fac8b849f73db939f5f43ea9f473ef19f4083149f3571869f2dd7079f0120089ef5815a9ef135449edafe179ea443139e9673539e7e74ea9e7d52aa9e6b8d929e5c51569e5a14da9e5494c79e522e459e4b06549e1e2fe69dede79d9dbfc3e49d94ea5e9d65f69e9d59fc909d4c36309d1992669d1829b39d0b531e9cf5ca78
  | 7, 24 => 0xac65e7a8ac5bd2c7ac564c50ac51d227ac2c6002ac2a84c5ac16f3faabe0428aabc4f88baba20c32ab951a5aab8d39dcab88b128ab4a57d0ab40e85fab392a54ab2b35feab1e6490ab05ec51aafa63baaaf7b587aa91324faa5056b2aa1d5a1ca991ef4fa964a337a92d2baba92d13a9a91a900aa8dc3fafa8d35f4ba8aa1022a8984b13a881cff4a853accfa84df81ca84b7043a7dcc229a7bcc1fba76d6ab2a76b286fa73eb1aba73cfccca736751fa71bd314a6d67604a6b712faa6a8f0bfa699e0a7a67bea5ba6292400a626a7f1a5fac5e0a5f962d5a5f12649a5b63417a541e7aea53e5d47a50d1fa2a500c3e0a4dd8c6ba4d55030a4cde5cda4b7ded9
  | 7, 25 => 0xb48a66c7b4098ec8b3a34628b34f9867b2df2d80b2d0ee38b2cbb00fb2b73e45b2b0923cb2789a5bb25f9167b24ac5edb2173e28b2115aa0b1e481e1b1d6f7a8b1c24a7fb1aaa775b17c3b22b17be717b175098cb151df95b13403f7b11e3baab11cd10cb0c05a58b0b93c27b0adb362b099554eb0909555b070b436b05ddf64b0121dedb0040d53aff6235bafdf39f1afbf71ebafbc9eafafae72acafa095e0af7c2f46af6debc9af57bd57af4ca8e9af30a67baef18a41aee51bb2aec5fbf8aeb9cc74aeb1f0d4ae996afaae536968ae322b3fadf88a58ade9067cadc0bf04ad97e07ead87244fad5428b2ad4d9ebcad49e388ad17eb54ac9d4b7eac910fbf
  | 7, 26 => 0xbc53f60abc2fee86bbc864ccbbc3745abbc060fabba7e2a8bba71e6fbb77a7e4bb700a64bb3418a8bb0557aabafdfc0cbade98cdbace1b3bbabe8c3aba7fb0abba7e2584ba2c5bceb9d3c315b99cedabb9530803b951b987b94cd0e8b9375b9fb9113bbdb9012b50b8e17e1bb8d0c4b4b89a4bd5b86bdc5eb84bc6d0b846c6edb8160f6db7f16464b7c8b347b7b5fe2fb7ae08a2b7abe818b7a1f54db7993085b78e6097b777c4cfb754e947b739b4d9b713d307b710088cb6a0808bb6783b91b6687e4cb6584a1db63d3effb6149251b60de1c1b5c10d88b5a4d64fb59b7a3ab55bb435b5582c3eb5504a53b54488cab5179399b50cda0bb4b86120b4acccbb
  | 7, 27 => 0xc2938dd3c2931cfdc25696b2c24e5a2fc244f79fc21db6f2c1f6f43ec1ef4465c1e6d52bc1bd966dc1baee68c18604b2c17e92afc17a63ddc1609695c15ab574c153693cc13b6b54c132c639c1322c55c1275bc5c112eb68c10ff2eac0f7b388c0e62d03c0c99b53c0b3447cc0979772c047c27ec041c7fec029304abffec577bfee87bcbf9f4a40bf9a88d3bf96f89dbf82158cbf7ad17dbf4c849dbf3fd4d6bf3f0888bf3a9d18bf16cc31bf127549bf071140bed35d5dbe8be309be568689be455becbe44c167be1065d6be0edd4dbdd7fd38bda6d551bd816734bd7b3ee4bd67066dbd635636bd482c64bd166e26bcd86f7ebcb82618bcb499b3bc62989d
  | 7, 28 => 0xc8c44279c8bb1e6fc871f6cbc861f688c83e3575c825cba5c813aa97c800b15fc7f61b65c7d6f5bac7846e85c76058dbc73cdfefc719b769c6f4f36dc6ce09bdc67ed741c66feddcc65ac91bc639282cc627700cc61e73d1c5fce653c5f95e5cc5f8d7a5c5c6048cc5c1ba04c5bbbe75c59b4121c5850d05c56630fac55a2346c537b917c53386e3c5321e52c53154c8c52bd675c522a6e1c506b13dc5049210c4dc8a9bc4aab6ccc4a55fa2c4a27a40c47e3942c47709d4c463f80ac4552337c4497720c43e23fcc42598aac3ec82f8c3e35657c3a53f24c39dfafbc3931b8dc33e8f23c33df6e4c3246cf4c30144a4c2e1893ec2d18c7bc2aac395c2a9caab
  | 7, 29 => 0xcf766348cf4c4c6acf407144cf0cfdf0cf007eb0cefcf6b9cec931e8cebd4ff2ce860bb7ce85770ace7c4248ce763cc4ce53eee3ce229952ce21b9b5ce21b05ace143b7dcdfef3fbcde4a846cdd1fc9ccd88ff95cd886acdcd7b9949cd679067cd3d5fe9cd2dcdf1cd1e72efccf20270ccc662e4ccbd058bccb0237dcca371dacc9c318dcc88d239cc6d2b70cc669e25cc493475cc478247cc3dd6abcc3033d8cc15e770cc057ca9cbeeca11cbedf5bbcb91f61acb82671bcb53f772cb308965cb214f4fcb05e4b0ca9d12e7ca8794b4ca5cb037ca4e20e1ca3efc4ec9ca2314c9815435c951df9bc945605bc92853b7c90df1b9c909674cc8f9ad78c8c84686
  | 7, 30 => 0xd600bbaed600ba5dd5fe0f03d5cb5d14d5b26c0fd5723b89d568b0f1d5221d85d4fca1f7d4c61c2dd4ac1b9bd4a41cafd46da0e1d46a395dd45cea96d4467142d43ee6d4d42cc3efd417075ad40d082cd4035e0ad3f0c7d1d3dcceafd3c8e790d39c51fed39c43abd39c40ead3984e2ad2c617f7d2bf91f9d275bea4d263a3ccd2218c4dd202a09cd1d9204fd1b12bfdd1a91410d1a54692d17164efd16d7dc2d168923cd16747ead15ac8aad1516c83d144a0a0d140a754d130158dd129873cd10a9143d0f9b3c2d0e8f49cd0e5cc5ed0e5aa67d0b306e6d0af28cfd0aad1dcd0563805d045cd86d02833bad008803ecfce2b98cfb91ec9cfb41cb4cf8088dc
  | 7, 31 => 0xdba99926db8b9fa6db8828b0db6cb036db57c61adb5596eadb3e4505db2d59dedb2656a1dae8fa02dad63e3ada706628da4d867dda40abe1da222d67da17b84ad9ec8cf9d9c529f5d9baf25ad9a827dbd9a07129d98405e5d969bdaed9657497d9541a87d92f797bd90c5cb6d8d29febd8c49050d8c1d1d4d8c02ba6d8b84927d8b3a6c1d83d9c09d8233b4ed7cd678fd7c0e84fd7b888aed7b762f6d7a57b10d79fc674d755e02bd74b9fccd73a597fd739dc77d72631afd723b091d6f55ebbd6ecf6dfd6cee20ad6901927d6751751d670a0d3d66a4724d6617c80d654ba97d64c5e49d63718a9d633f60ad63167d1d63069a2d6210114d61d082dd6076318
  | 7, 32 => 0xe1e899f6e1db0a1ce1843e2ce182e072e17f25fde144e1cae13de105e0f8803fe0cf0ae9e0a04c60e0958d46e06c77bfe05786c3e02fe6a6e02ea024e0277a65e01c9ac7dfe41a30dfdd4bbcdfc005fcdf7e4a35df6f9a27df565032df358e02df2ab0c3deea97d0ded644f6de50faa1de495e59de2863bfde1e15cfde1a2cf5de1622acde0c226bde096a95dddf66b8dda7b50cdd8c6fafdd87a3d8dd777b33dd6ea5dadd5f9754dd4a099fdd455094dd3d3700dd1950dedd191330dd188955dcd3cf97dcc11cffdca5f28adca588b8dca10135dc9f5b07dc3a75c6dc2a033fdc198727dc185a64dbef145fdbc2816ddbbe72bfdbbbd8b2dbb49797dbb46fdb
  | 7, 33 => 0xe89db55be824142ae7e61875e7e545a2e7e1bd1ee7ce666ee7bf7392e7ab016fe7962871e776c717e74bdd42e6ebad45e668c321e619fd63e603d098e602ac70e5eb0704e5d3c32de5d309aae5c06ca2e5abbc3ae5840e29e57f5db4e5714e56e5661d35e53031e4e4fa7372e4f43369e4d7559fe4ae3a4ae491634be485ba91e482eb0ce47c4251e441dd62e3f6a68ee3f062c0e3e115d3e3e10bace3d9d697e3aa4360e3a2571ce3932ba4e392bed3e37b7936e36cade1e36622a8e353efe6e353a926e33adfc3e329c42fe31ab5a9e316bd54e2f08521e2c2be6be2b088c6e2a5312be2a40986e293de15e2690cf4e2446f84e243d4c0e2269ec9e2079320
  | 7, 34 => 0xf008d9a9f00646fbeffe0a6fefd50b66efa14faeef728f91ef660c43ef5f6388ef2bee39ef189e53eeaa9cb3ee9f484bee9ecfa0ee893859ee5ea42fee5c41c7ee587d50ee0f2c2aee0badebedbe51e7edbb4d49edb1d2a7ed8889f2ed853575ed36b700ed2790bbed235c24ed22a832ed0991efecd489f7ecb0f16cec63bf3bec48cf8fec319ce4ec268c47ec20b726ec1a5c24ec1a55b1ebea2dceebdb1f48ebcdba36ebc656c8eba62559eba35667eb936030eb8a2c20eb7388ebeb50b2f4eb477ce2eb1ba777ead661aceac73b67eab89a10ea8212b6ea5ac554ea4dbb54ea2c7e8aea0dd1fae9f0726be9d2a346e9615dc4e95de944e8bdf12de8b96856
  | 7, 35 => 0xf6a6a6fdf665e77af64e45d9f60933aef5ef30d3f5e3c5c3f59c2682f59009adf574474bf55cc17ef5353541f523895df51b9b1bf4f61812f4ddef32f4d3bca8f4cad83af4c4b163f4b52652f4a23e7bf494a606f48dc47df481db33f4668ef8f43424c9f4216b0bf40ddffff3e928d1f3c3f0e4f3ba0ee0f3b3c8cff3897bc9f380d692f345da00f32ad085f2db4fabf2c866d9f28e22a6f2669c4ff264f621f26323a3f25e5fc3f2536c16f24d3e18f2467e6df2366f09f234ecb7f1ee5b8bf1e57f38f19ff405f19517eaf1474d74f13e1ccef0eb88a8f0ca90eaf0b3f493f0b3b958f0a226bdf08ed00df0804fb8f0759afdf05a6807f033ef0af02b4162
  | 7, 36 => 0xfd3b8b21fd1e2335fcb365c7fc792c06fc5978d2fc34924efc09642efb9fd784fb8547f4fb763187fb71f144fb7065a6fb44f4a7fb3400ebfb0291e7fafeb6b5faebec65fad4f1fafacdb0a8fac0a2e2faa06856fa96f7fdfa73d564fa6d2ca9fa009b7ef9deadd5f9dc8960f9c1622cf9ba22c1f992519bf968ac25f9573119f94cd436f93ef3d4f926833ff906bdb1f900f0f7f9009b8bf8f9f519f8d54773f8c94348f8aa079bf8604d8ef85763bff7ea53a7f7cd2e3af7c4f1aef7bb82e7f7b1e8ddf7aedcd5f7ae3510f7a652a3f7a09d8df785e04af76bee8ef766e720f7610cd8f7481018f7454094f709ad7ef6cd4f05f6be407ff6be1b59f6ba9977
  | 7, 37 => 0xffe8da52ffe836c7ffaaea1cff8e117aff797c13ff68985bff49b02fff206256ff0e5f39fed01455feb05e48fe8e9fb3fe6c9d00fe50734cfdac0e7dfd9c6aa0fd942647fd75bc15fd3d5f87
  | 8, 0 => 0xce9471e0cd5cba30ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0bfe0a830b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109c00ece09bf261d09b19a35095975070958a75709362f25092d7b59090539cd085d45d5084ce464082f42f208132e77072f7f9a06f8520306eb5efe0650719206313f630542e9eb05133d1404f8aa7204f0cf2c04c06354048b09aa04782a160455b239039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030207384501dbcf08012c952501203cb5011ae94c0028e6e600274461002734cd
  | 8, 1 => 0x1b7555841b2c93f61afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a69146e1a19358c19d9378519cec22119adf713198c7073194af0fa191da05119056fde18f6971718d249fc18a1d5221884162217d0b1b817beeb92179e9253168f19c115ecdf7b15c9f8f41566e6f21526407d14e4c63814a557e01472a59a14675938143b447a13f1825713e03d4013d5d67113b9b2991398ef5013741cbf13525e14133beb4813172ba71306919e12afea6012859ef0127e084312125046120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7105fae6e100673930fd78a7a0f5b4b4d0f4b63b70ebf39420dcb36fc0dadfa5a0d1f0d05
  | 8, 2 => 0x2993b03c29488055292cd5a028f77bf628e43b1e28d33cda28c93b4a283e128927b71d742770017727335ae826e82b012651bd62263c19f42629e4ba2617efd52603f20d25eb3ab625c7729b25b09a14258b0893252c39f925050bbd24bbdf59247c3e7f24582c84242898c82417f12f23d66c0123d4433c23c8f7f1237cdf7523511c7e22cbe4a52276c645224ab5592192b39b213adaef211ed87820e76f1520e0c95520d53b2f20d44a15209f6777207f55312073dbac204a082920413c611f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51e1f0c7f1de9b2d51d6cc1251d29cf891d12c60c1cf51ab41cb620801c4397801bfa5e071b7a5e6c
  | 8, 3 => 0x35099d5034fd8f9434f2412834ee810e346df1223415ef49340a2dc333fa8a6f33c660013380ffa732d3b478326090e23242a89b322fe9df321af5983211bcff31e4c1ee31caa44b31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352fd2b83c2f407caf2efb36e42efa42272ee480802ed6cecf2ecb0af82e8161812e5ad0f42de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d85324f2d616a342d0125432c76797b2c75d4d22c6d94d32c6412602c54b4db2c07c3d52b7606152b6edaf12b6276682b61d0852b57d14a2b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e2299e18fb
  | 8, 4 => 0x41bedf3841a5e610416b83fa41579f7d4129e34b40cb005240bb7374404bf1994005044c3fb6052e3f96d4a93f6bf1183f3c68383f236fb03f22939f3ef727893ea9d6383e8e344a3e70b6583e26646d3dc259163db6d5af3d421e443d156d413ceb48163cd658e83c9cdd8f3c82caf53c1a0eb13bef7fd43b6409d33b6203c23ac240543ab903833a909cad39b9f00639a40a0839a231d33969f3d63958a0f3394fb8b4394f0793392c4c5d38e1339038b5980337db8c59379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336652eb036650291362d840b360b263135d682b235a63ddb357b37053539ee0d351f28e73517af45
  | 8, 5 => 0x520cb61851e8ca4851b693ab50cbe845504068654fd860234fd5168d4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934bb054c54b7de2204a3e12424982a83a497468f248c49ed048812873487a7262485d335648262bfc4824f9f147b97a1f47aa8650479eb2bf4763d5124747e7a84745eed147311ff74729fcca4719203d46a7880d467d24f34674aa7a465f8381462e36a1460f732745c4a49d455d472e4553225e454ab35b451c491b44cc331244a1f912446905d64464ac9d43ce3f714328eb01431145a44273a13c426ce242423154884210a9cf41f729fd41dca50e
  | 8, 6 => 0x5faa0f485f42f66a5ee1b02f5ed814615ecd2f0b5ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2251fb5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c5a729c5c2887bf5c09abb45c0969285bd7019d5b4e31865b104e755b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a9e160e5a659f515a3189ca59e10fc7598a107858d9d41758afec955843cc14583fe4dd582b812f57fe302e57b36da45709eed656cab36256bc14ea55802c59555817c955432b3055229a3554faa4b653af9a6d536d36bc52f4ce4052d9dbb352c743405288adbf52877815526dcb4f5263dbb45259d3f65214412e
  | 8, 7 => 0x6db13d6a6d7021b16ce1db266ccba2d86caaddd26c7230226c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6ad2bbe86aad1ab569b0504269a020e96990f250698745fb6905f1de68cac9576865a0126810f87c67fe436467d1ec9567c38335679d2e7c6718f76466a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1650d0185648b31c7642c250c641f1403640b0b21637cf86f62e4a82462e151656256236e623d59bb61cbcfb861c4ca0961aab76f619d587e61705634615fcb716151ec7461437d3a612176f460de9ed75ffebdc45fe8db15
  | 8, 8 => 0x79eac4a479e4cdcf796de2c779478440790c87ae78bbf1df789c2ad678684b4e781bbe88781b5a2d7761408c775fe21d7703944876f5200b76ce8273768084537656ba3b763302ef7610422375f5044775ae762f75a33844757993917546e97a7506df3b75001a6b749a9120744b2fc67433b9e77432ac4a74202eff740d023d73f2d57473ed845973e2a59b73d6544573c806ee739aba4d737eae2a72f0848b72de8bd97265fc277261ed79724be98d723112c2716e180b712eded371246430709f29e0709007b36ffb47d66f7703606f18262b6efb5b9c6ecbe70b6e9f6f316e99fac66e6463096e6019a66def1a866ddf9bf86ddf391b6dc9ac696db8b952
  | 8, 9 => 0x863e8dca860986fd85e9baae85d3cf8785618e7784c7ef0684a4eb09848e733984554d618429fe238379858d8335bccb8319792382d244e082bdd06b82af41db82912c53826e74648269d1828245fc6c81a96b4a81825f1680f8674380bf2f29808328c380761e00805cdfa18059a2527fe33ba27f4e6f717eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dc3de7e7dbe67387d8efbe07caee35a7c64df8a7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b2665c67b0410d47ae5581c7a915ed17a7d51517a72d5957a4dbe1a7a4a86af7a32246e7a0189a879eed83c
  | 8, 10 => 0x92b76c1d925f47ca924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90f3b9b090e1f93d90ca03d590bb5efa904481bd9016997d8fd5b8278f7e85b78f532f108f50254b8f0d1f5a8f07ff298ebfc4d98e70a8f48e53f6198e51afca8dc667328d9263128d8d8c8c8d7050208d0962348cf9d90f8cf5db518ca08ee28c39ef2c8c11d1b58bfe1f158bf9ac1f8bd8affb8bd5dd3d8b44b64e8b313f378af104c38aebb8cd8addefd28abc432d8a80765f8a59084f8a31c075897f98c8891d8b73890a1709890870db887fc317887d9a7e8836d17687d44ae6878f7c00873e4523873abcfc873a781286df1b5f86a9c1b5869920c38679d8ee
  | 8, 11 => 0xa381d7eaa2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1dd5d1fa1227608a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f796eda9f7083209e7fde839e57715f9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9d1ccf2c9c702a6a9bdba5659b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99563c299953801d98a02c339856c76d980b9786973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d95f6170295b644f09575775e9535e3b294c2039894ba15be94964da39462b9ff93ef512a93b4f316936e5d7d92e0a5cc
  | 8, 12 => 0xb34f9867b3491b5db3294770b2eae545b288bb04b270e6dfb21132e4b1c7f7b8b1b9b89cb1aaa775b1835a13b12b8a76b0ba412eb07988ffafe6373aafb0dd90afb0ccd5aed3962eae42d19aae320383adeac070ade478c5adb40031ac857047ac6a2aeaac36fad4ac0707d9abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faaa0ea173a9dcb0daa9167427a8a06769a87d0737a86d7689a7b6a8d1a7b45779a7451c10a7325707a729c84aa6c36e48a69ea38aa676e48fa641cd3da6233895a6132c8fa5979a20a570bcdca54897d8a53e5d47a51d260fa5131d6fa4c972f6a4b1058ea3bc95ad
  | 8, 13 => 0xc35c2706c33e8f23c31a71ffc30c1d85c2f82f95c2938dd3c2797b39c25b793ec24ca125c24a4dcbc2054b3fc1c7c6d9c1905420c1666d39c1162fb5c0b1d38bc01f313fc007f3c7bf45b7d7bf344d4bbe9151c1be3cff8dbdadf2e6bda79e73bd919daabd29a123bceb6dddbcd86f7ebca76cc7bc61b383bc2f8825bbec2fc5bb73ec4ebb4b2d4bbb314856bb004d94baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba5dd02cba193071b9b6b765b94a71c2b917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb7304f88b6e81122b6b9fdb8b6b87180b6ad522db5c96880b54ee1f2b3a73663b398956eb38388a0b36f1e86b359fd8c
  | 8, 14 => 0xd3261dd9d303e22ad2ffd68cd2ef3c3dd2e7ae7fd2239776d220727dd2093797d18f0176d170931fd134612bd0c5d5bfd0a58c92d08ef8b3cfe6e6c3cfe6bf07cf7e006acf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cca371dacc498e70cba16045cb9ed109cb56f0a8cb53f772cb0bf4d2caada87dcaa8a944ca6f605dca5fb61aca4e20e1ca247a61c9eba3e0c9c5b1c5c9723d2ac95ae30ec93813c2c8f9ad78c8df9adec88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c74fc98cc749d4ecc712a95cc6d9260ec665ab70c5abd77cc5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c397ce49
  | 8, 15 => 0xdfdbee33df80c0bcdf7e4a35df632782df3590d5df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2863bfde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcae7700dc73032bdc400327dbfc84aadba8f6f6db9cc1d4db6181a4db22e5a3db194a79db1011a3da67937eda3bba91d980a4dad965f631d96314cbd92f797bd909a4cbd8bf007fd8a058a1d866e599d8233b4ed76b586dd7575791d744e4e4d702bf77d6901927d64c5e49d63718a9d621e117d6069045d5a17579d57b2f68d56e1b5dd54d50f2d513ef94d513864bd4f48d21d4a765cad4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2d
  | 8, 16 => 0xeec995ddee9ef714ee5c5056ee43f5cfedc89cd9edaebc5ded87fde6ed4cb68ced235708ec628b55ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb693e5bea8212b6ea5ac554e9ece1f0e9c11186e9b0e5b2e9ac4e8ae98d012ee955a311e90c618ae8b74285e8a34a82e7b46f4be7ab016fe7a23e5ee7919837e7489cb8e7484ecae6c9add1e6b6c017e646e807e642a797e60659a2e5e6e061e5d309aae5b3348ae59bb07ae56d3d5be548998ee5439b84e4fa4eb6e4ee52bee4c3df4fe48b24f7e4491768e3e7eb29e3db6be9e39c45fae2699555e25122e0e2079320e1b418c1e17f6a1ee144e1cae11b01c6e02ff8c6dffc3c88dff6d8e6dfdc66f4
  | 8, 17 => 0xfc566e63fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa551912fa3b72c5fa15893bf9305a69f891dd94f8213c27f7e6f7f4f7e43a7df7cd2e3af7c4f1aef7984b9cf7705476f6ba45b7f65a6128f65271f2f649ea54f5fca222f5d284e5f589f083f50052a3f4eb2b32f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef42190f3f412b20ef3e99500f3af6996f39a63bcf2d80fa1f2becd6af29d48ebf28e22a6f2806609f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0ca0198f0c94cbff09d6ea6f09436cef07ed1b1f02010b5effe5403efa70086ef8f5aa1ef83ac5cef56e089ef463ff4
  | 8, 18 => 0xffdd1f43ffdc5800ffa59132ff6babe3ff42f187ff27f417ff26a433ff11ddb5fea82cddfe4a5a22fe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfd22c8dffcfd74c7
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd8e70a8f485e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f71acd78dd19d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffeeeeccccccccffffaaaa00000000ff00ff00ff00ff00ff00ff00ff00ff00ff00aa0000000000ff00aa0000000000ffffeeaacc00cc000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ee00cc00cc00ff00aa0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffaaaa000000000000000000000000
  | 0, 1 => 0xffffaaaa00000000ffffaaaa00000000f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c0ffffeeeecccccccc0000000000000000ffffaa0000000000ffffaa0000000000ffffeecccccccccc0000000000000000ff00ee00cc00cc00ff00ee00cc00cc0000005555ffffffff00005555ffffffffffffffffffffffff0000000000000000
  | 0, 2 => 0xffffaaaa00000000ffff000000000000ff00ee00cc00cc00ff00cc00cc00cc000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff000e000c000c000f000e000c000c0000000000000000000ffffffffffffffffffff000000000000ffff000000000000eeeeeaeaccccc0c0eeeeeaeaccccc0c0
  | 0, 3 => 0xff11ff33ff33ff00ff11ff33ff33ffffffffaaff00ff000000000000000000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000ffff0000cccc0000ffff0000cccc0000ff00aa00ff000000ff00aa00ff000000f000f000f000f000f000f000f000f000cccccccccccccccccccccccccccccccc
  | 0, 4 => 0xff00ff00ff00ff00ff00aa0000000000ffffaaaa00000000ff00aa0000000000cccccccccccccccc0000000000000000cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ff000000ff000000ff000000ff000000ffffff00ffffff000000000000000000
  | 0, 5 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaa00000000aaaaaaaa00000000ffffeeeeccccccccffffeeeecccccccc00ff00ff00ff00ff00ff00ff00ff00ffffffeeaacc00cc00ffffeeaacc00cc00ffffaaaaffff000000000000000000000000111133333333ffffffffffffffffffffaaaa00000000ffaaaaaa00000000
  | 0, 6 => 0xcc33cc33cc33cc33cc33cc33cc33cc33ffffffff00000000ffffffff00000000ff00ee00ff00ee00ff00ee00ff00ee00ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 7 => 0xcc00cc00cc00cc000000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffeeccccccccccffffeeccccccccccffff0000ffff0000f0000000f0000000cccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffff00000000ff00ff000000000055555555555555555555555555555555
  | 0, 8 => 0xff00aa00ff00aa00ff00aa00ff00aa00cc88cc88cc88cc88cc88cc88cc88cc88ffffaaaaffffaaaa0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaccccc8c8ccccc8c8ccccc8c8ccccc8c8ff00ff00cc00cc00ff00ff00cc00cc00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 9 => 0x33003300330033003300330033003300f0f0f0f0f0f0f0f0f0f0f0f00000000000ff00ff00ff00fffffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000
  | 0, 10 => 0xffff0000ff000000ff000000ff000000ffffffffcccccccc00000000000000000fff0fff0fff0fff0fff0fff0fff0ffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 0, 11 => 0xfffffafaf0f0f0f0fffffafaf0f0f0f0f0f0a0a000000000f0f0a0a00000000000000000ffffffffffffffffffffffffffffaaaaffffaaaaff00aa00ff00aa00cccccccccccccccc8888888888888888ff00ff0000ff00ffff00ff0000ff00ff00004444cccccccc00004444cccccccc33333333333333333333333333333333
  | 0, 12 => 0xffffaaaa00000000ffffffff00000000aaaaaaaa000000000000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aa00aa00aa00aa00aa00aa00aa00aa00f0f0f0f0c0c0c0c0f0f0f0f0000000000f000f000f000f000f000f000f000f00ffffaaaaaaaaaaaa0000000000000000aa00aa00aa00aa000000000000000000
  | 0, 13 => 0xffffaaff00000000ffffaaff00000000ffffff00ff00ff000000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f000f0f0f000f0f0f000f0f0f000ff00aa00ff00aa00ff000000ff000000aa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa00ff00ff00ff00ff00cccccc88cccccc88cccccc88cccccc88
  | 0, 14 => 0xffffccccccccccccffffccccccccccccffff0000ffff00000000ffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fff0aaa0fff0aaa0fff0aaa0fff0aaa0000055550000ffff000055550000ffffffffaaaaffff0000ffffaaaaffff0000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 15 => 0xf000f000f000f000f0000000f0000000fff0fff0fff0fff0fff0fff0fff0fff000000000ffffffff00000000ffffffffff00ff00ff000000ff00ff00ff000000ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0aaaaaaaaaa00aa000000000000000000ffff0000ffff0000f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 0 => 0xfffffffff0f0f0f00000000000000000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c00000ffffffffffff0000ffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000ff000000ffff0000ff000000cccccccccc00cc00cccccccccc00cc00ffffff0000000000ffffff0000000000cccccc00cccccc00cccccc00cccccc00
  | 1, 1 => 0xfa00aa00fa00aa00fa00aa00fa00aa0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0faa00aa00aa00aa00aa000000aa000000ffffaa00ffffaa00ffffaa00ffffaa00ffffaa00ffffaa000000000000000000cccccccccccccccccc00cc00cc00cc00f0f0f0f000000000f0f0f0f000000000
  | 1, 2 => 0xf0fff0fff0fff0fff0fff0fff0fff0fffffffafaf0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00ff00ff00f0000000f0000000ffffcccc00000000ffffcccc00000000ffffeeeecccccccccccccccccccccccc000055ffffffffff000055fffffffffff0f0f0f0f000f000f0f0f0f0f000f000
  | 1, 3 => 0xff00ff00ff00ff00ff00000000000000cc00cc00cc00cc00cc000000cc00000000000000ffffffffffffffff00000000ffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00f33ff33ff33ff33ff33ff33ff33ff33ffffffaaaa00000000f0f0a0a000000000ffffaaaaffff0000aaaaaaaa00000000
  | 1, 4 => 0xfffffafafffffafa0000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ff00aa00ff00aa000000000000000000cccccc88cc00cc00cccccc88cc00cc00ffffffffffffffffffffaaaa00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffff0000000000ff00ff0000000000ffccaa88ffccaa88ffccaa88ffccaa88
  | 1, 5 => 0xffffffff00000000ffffffff0000ccffccffccffccffccffccffccffccffffffeeeeccccccccffffcccccccccccc0000ffff0000ffff00ffffff00ffffffffffffffffffffffffff0000ffff0000aa00aa00ff00ff00aa00aa00ff00ff00ff00ff00cc00cc00ff00ff000000000000ff55ff00ff55ff00ff55ff00ff55ff
  | 1, 6 => 0xcccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccc00cc000000000000000000ffffffff00000000ff00000000000000ffffcc00cc00cc00ffffcc00cc00cc00000000ff000000fffffffffffffffffff000f000f000f000f000f00000000000fcfcececccccccccfcfcececcccccccc
  | 1, 7 => 0xcccccccccccccccccccc0000cccc0000ccccccccccccccccffffffffffffffff0000555500005555ffffffffffffffffcccccccccccccccccccc8888cccc8888ff00ea00ff00ea00ff00ea00ff00ea00ffffaaaaffffaaaaffff0000ffff0000ff00ff00ff00ff00f000f0000000000000000000ffffffff00ff00ffffffffff
  | 1, 8 => 0xffff00000000ffffffff00000000ffffffffffaaffffffaa0000000000000000ff00aa00ff00aa00aa00aa00aa00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccccccc00000000cccccccc00000000cc00cc00cc00cc00ff00ff00ff00ff00cccccc00cccccc000000000000000000ffffffff00000000ffff000000000000
  | 1, 9 => 0xff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa00aa0000000000ffffcccccccccccc0000000000000000ffffaaaa00000000fafaaaaa00000000ffffeaeaffffeaea0000000000000000f0f0f0f0f0f0f0f0f000f000f000f00000005555ffffffff0000fffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 1, 10 => 0xffcceeccccccccccffcceeccccccccccf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccccccccccccccc8888000000000000000000ff00ffffffffffffffffff00ffffff00ffffff00ffffff00ffffffffffaaaaffffaaaaffaaaaaaffaaaaaacccc8888cccc8888cccc8888cccc8888ffffeeeeffffeeee0000000000000000
  | 1, 11 => 0x3333333333333333ffffffffffffffffffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffff0000ffff0000ff00000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00cc00cc00cc00ff00cc00cc00cc00
  | 1, 12 => 0xffffffaaff00ff00ffffffaaff00ff00aaaaaa00aaaaaa000000000000000000ffffffffffffffffccccccccccccccccffffffffcc00cc000000000000000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffff00aa00aa00aa00ff00aa00aa00aa00ffff0000cc000000ffff0000cc000000
  | 1, 13 => 0xfffff000fffff000f000f000f000f000ffffffff00000000f000f00000000000cccccccc33333333cccccccc33333333ffffaaaaffffaaaacccc8888cccc8888ff00fa00ff00fa00ff00fa00ff00fa00ffffeaea00000000ffffeaea00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 14 => 0xffffccccccccccccffff000000000000ff00ff00ff00ff00ff00aa00ff00aa00ffffbbbb33333333ffffbbbb33333333f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa0000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffff0000000000000000000000ffff0000ffff0000ffff0000ffff00
  | 1, 15 => 0x33333333333333330000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff00ff00ff00ff00ffffffff0000000000000000ffffffffffaaaaaaff000000ffaaaaaaff000000ff00f000ff00f000f000f000f000f00000001111333333330000111133333333ffaa0000ffaa0000ffaa0000ffaa0000
  | 2, 0 => 0xff00ff00ff00ff00ffffff00fffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaa00aa0000000000aa00aa000000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffeeee0000eeee0000eeee0000eeee0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0f0a0a000000000ffffff00ffffff00ffffff00ffffff00ee00aa00ee00aa00ee00aa00ee00aa000000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff0000cccc888800000000cccc888800000000f0f0f0a0f000f000f0f0f0a0f000f000ffff0000cccc0000ffff000000000000
  | 2, 2 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffccccccccffffffffccccccccffffffffffffffffffffffff000000000000aaaa0000aaaa0000aaaa0000aaaacc00cc00cc00cc00cc00cc0000000000eeeeaaaacccc0000eeeeaaaacccc0000ffccffccffccffccffccffccffccffcc
  | 2, 3 => 0xffffaaaacccc8888ffffaaaacccc8888cfcfcfcfcccccccccfcfcfcfcccccccc5500550055005500000000000000000000005555000055550000555500005555aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffff0000ffffffffffff0000ffffffffaaaaaaaa0000000000000000
  | 2, 4 => 0xfcfc0000fcfc0000fcfc0000fcfc0000ffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaaee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaaaaaaaaa000a000a000a0003333333333333333222222222222222200000000ffff000000000000ffff0000aaaaaaaaaaaaaaaa8888888888888888
  | 2, 5 => 0x55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000aa00aa00ffffffffaa00aa00ffffffffaa00aa00aa00aa00ffffffffffffffffffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
  | 2, 6 => 0xccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc008888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 2, 7 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00aaaaaaaaa000a000aaaaaaaaa000a000ffffffffff00ff00ff00ff00ff00ff00ffffffaaffffffaaffffffaaffffffaa555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc11115555111155551111555511115555
  | 2, 8 => 0xf000f000f000f000f000f000f000f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0f0f0f0f0c000c000f0f0f0f0c000c000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffccffccccccccccffccffccccccccccaa00aa00aa00aa00a000a000a000a000fffffafafffffafafffffafafffffafa
  | 2, 9 => 0xaa00aa0088008800aa00aa0088008800ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaa0000000000000000
  | 2, 10 => 0xffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaffffaaaafafaaaaafafaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ffffffffff00ff00ffffffffff00ff00ccffccffccffccffffffffffffffffff
  | 2, 11 => 0xaaffaaff00ff00ffaaffaaff00ff00ffff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000ffffffffccccccccccccccccccccccccffff5500ffff5500ffff5500ffff55000000ffff00ffffff0000ffff00ffffffaaffaaffaaffaaff00ff00ff00ff00ffffffffffccccccccffffffff00000000
  | 2, 12 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaffffffff00005555ffffffff0000555533ff33ff33ff33ff0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
  | 2, 13 => 0xffff0000ff000000ffff0000ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaeeccaa00eeccaa00eeccaa00eeccaa00fffff0f000000000fffff0f000000000
  | 2, 14 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff0000003333303033333030333330303333303055555555000000005555555500000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 2, 15 => 0xfafaaaaafafaaaaaf0f00000f0f00000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaaffffffff55555555505050505555555550505050fe00fe00fe00fe00fe00fe00fe00fe00
  | 3, 0 => 0xffffffffffffffffaaaaaaaaaaaaaaaafefeaaaafefeaaaafefeaaaafefeaaaaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa5555555555005500555555555500550000000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 3, 1 => 0xeac0eac0eac0eac0eac0eac0eac0eac00000555500005555555555555555555503030303030303030303030303030303faf0aa00faf0aa00faf0aa00faf0aa00ccccccccccccccccccccffffccccffff00ff00ff0000000000ff00ff00000000ccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaa
  | 3, 2 => 0xffffaaaaffffaaaaffffffffffffffff55005500000000005500550000000000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f00000fffffafa00000000fffffafa000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa
  | 3, 3 => 0xffff0000ffffffffffff0000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaa00000000ffffffffffffffffccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffffff0000ffffffffffff0000ffff
  | 3, 4 => 0xffffffffffaaffaa0000000000000000aaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000cc00cc00cc00cc00ffffffffffffffffaaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcf
  | 3, 5 => 0xffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaa0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccfffafa0000fafa0000fafa0000fafa0000f000f000c000c000f000f000c000c000
  | 3, 6 => 0xf0f0c0c0f0f0c0c0f0f00000f0f0000000555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000ffffeeee00000000ffffeeee00000000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333fffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 7 => 0xaaaaaa0000000000aaaaaa0000000000ccffccffccccccccccffccffcccccccc33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00fffffffffffffffff0f00000f0f0000055555555555555550000000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 8 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaa00000000000000003333333333333333ffff0000ffff0000f0f0000000000000ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffff
  | 3, 9 => 0x55555555555555554444444444444444ccccc000ccccc000ccccc000ccccc000ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0fffffffffffffffff000f000f000f000cc00cccccc00cccccc00cccccc00ccccffffffffeeeeeeee0000000000000000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 3, 10 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f30f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000aaaaaaaa0000aaaaaaaaaaaa0000aaaaffffff00ffffff00ffff0000ffff0000
  | 3, 11 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 3, 12 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00cc00ff00cc00ff00cc00ff00cc00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 13 => 0xf0f00000f0f00000f0f00000f0faaaaaaaa88008800aaaaaaaa880088000000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000aa88aa88aa88aa88aa00aa00aa00aa00aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff0000000000ffff0000000000000000ffff3333ffff0000ffff3333ffff
  | 3, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff00003333333333330000333333333333ffffffffffffffff0000000000ff00ffffffffff00000000cccccccc000000003333333333333333333300003333000055555555555500005555555555550000ccfcccfcccfcccfcccfcccfcccfcccfcffffffaa00000000ffffffaa00000000
  | 3, 15 => 0xffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaaffff0000ffff3333ffff0000ffff3333ccffccffccffccff00ff00ff00ff00ff00005500000055000000550000005500ffff0000fffff0f0ffff0000fffff0f033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 0 => 0xaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffccffccffccffccff0000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 4, 1 => 0x33223322332233223322332233223322f0fff0f0f0fff0f0f0fff0f0f0fff0f0eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc000000000000000000cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaff00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 4, 2 => 0xffff0000ff000000ffff000000000000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffff
  | 4, 3 => 0xffffaaaa00000000ffffaaaaccffccccccffccccccffccccccffccccffff5555ffff5555ffff0000ffff0000eeeeeeee00000000eeeeeeee00000000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00
  | 4, 4 => 0xffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000ffffff00ffffff00ff00ff00ff00ff00aaaaaaaaaaaaaaaafafafafafafafafaffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0
  | 4, 5 => 0xeeeeaaaa00000000eeeeaaaa000000000000000000000000ffffffffccccccccffffffffcc00cc00ffffffffcc00cc000000ffff0000ffff0000ffffffffffffffffffffffffffff0000000033333333ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000
  | 4, 6 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00333333333300330033333333330033003300330033003300ff00ff00ff00ff00fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000000055ff000055ff000055ff000055ff00000f0f00000f0f0f0f0f0f0f0f0f0f
  | 4, 7 => 0xff00ff33ff33ff00ff00ff33ff33ffcc00cc00cc00cc00c000c000c000c000ffffaaaaffaaaaaaffffaaaaffaaaaaa00000000ffffffff00000000f0f0f0f0aaaaaaaaaaaaaaaa8800880088008800aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 4, 8 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffffaa00aa00aa00ffffaa00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00f000ff00f000ff00f000ff00f000ffffffff00000000fffff0f000000000
  | 4, 9 => 0xffffff0000000000ffffff00ff00ff00ffffffffff00ff00fffffffffff0f0f0fff0f0f0f0f0f0f0f0f0f0f05544554455445544554455445544554455555555555555555050505050505050ea00ea00ea00ea00ea00ea00ea00ea00aaaaaaaafafafafaaaaaaaaafafafafaffccffcc00000000ffccffcc00000000
  | 4, 10 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000ccccccccccccccccdddddddddddddddd
  | 4, 11 => 0xf0c0f0c0f0c0f0c0f000f000f000f000eaeaeaeaeaeaeaea0000000000000000cccccccccccccccc00cc00cc00cc00ccffffffff00000000ffffcccc000000000000000000000000ffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccc
  | 4, 12 => 0xffffeaeaffffeaeaffffeaeaffffeaeafffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffcc00cc00cc00cc00ccccccccccccccccffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000
  | 4, 13 => 0xffccccccccccccccffcccccccccccccc00005555555555550000555555555555ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbeaeaeaea00000000eaeaeaea00000000000f000f000f000f000f000f000f000f
  | 4, 14 => 0xaaaaaaaa00000000a0a0a0a000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000ffffffffff000000ffffffffff
  | 4, 15 => 0xffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff15151515151515151515151515151515ff00ff00ff00ff00ff0fff0fff0fff0f555555555555555555555555000000003300330033003300000000000000000005055555050555550505555505055555
  | 5, 0 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccccccc000c000c000c000ffff0000ffcc0000ffff0000ffcc0000fa00fa00fa00fa00fa00fa00fa00fa00fffffffffcfcfcfc0000000000000000fafaaaaa00000000fafaaaaa00000000aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0f
  | 5, 1 => 0xffffffffff000000ffffffffff000000f000f0f0f000f0f0f000f0f0f000f0f000005555000055550000ffff0000ffffccddccddccddccddccddccddccddccddffffffffffffff000000000000000000aaaaaaaa88888888aaaaaaaa0000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
  | 5, 2 => 0xff00ff00f000f000ff00ff00f000f000333333333333333333333333000000000000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ff00ff00ff00ff00ff00ff00aa00aa00ffaaaaaa00000000ffaaaaaa00000000
  | 5, 3 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00aa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa
  | 5, 4 => 0xaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffafafafafafafafafafafafafafafafaf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 5, 5 => 0xffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffff
  | 5, 6 => 0xaaaaaaaa888888880000000000000000ffffff00ffff0000ffffff00ffff0000ffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff33303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 5, 7 => 0xc0c0c0c0ccccccccc0c0c0c0ccccccccfffffffffffffffff0f0f0f000000000f0f0c000f0f0c000f0f0c000f0f0c0000000000033333333ffffffffffffffffffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf
  | 5, 8 => 0x555500000000000055550000000055555500555555005555550055555500f0f0f0f00000f0f0f0f0f0f00000f0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa00000000ff00ff0000000000ff00ff00eeeeaaaaeeeeaaaacccc0000cccc0000
  | 5, 9 => 0xff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffff000000000000ffff000000000000ffff55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 5, 10 => 0xffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfcccffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 5, 11 => 0x555555550000000055555555ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 12 => 0xffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000
  | 5, 13 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffffffffffffffeeeeeeeeeeeeeeee
  | 5, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffccffccffccffccff00ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000
  | 5, 15 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffffffcc00cc00cc00cc00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 6, 0 => 0xfafafafa00000000fafafafa00000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffcccc
  | 6, 1 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffcc00ffffcc00ffffcc00ffffcc000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000
  | 6, 2 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fafafafafafafafa0000000000000000fffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000fff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 6, 3 => 0xfafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc
  | 6, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff0011111111111111111111111111111111ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000
  | 6, 5 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000
  | 6, 6 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffa
  | 6, 7 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0500404400c02004004
  | 5, 0, 0 => 0x3c030281402140c00c0a00408503c1d0041807140f06c060380850441a0641802140f00c0a03808500c170580102140f018010540d503c030181403540f00c0a04c0850480f00c0a0054110180104008503c030180e03540c00c060040b500c0a0040902140700c06004005
  | 5, 0, 1 => 0xa01d0041807140f06c060040d500c170180103540f00c0600404500c270041800140f00c0a0040d503c0301801035403098010601c505c060042209540c0840109008503c230041808940f00c0200408503c0a0041502140f0840106020503c030041f021403014010601e5
  | 5, 0, 2 => 0x30210641802140f00c0a06408503c030042c03542b00c050040850441a0042402140c00c19090085044060042a095403018010240d503c1b0280102142903c0301801503c030280102140f00c060640d5
  | 6, 0, 0 => 0x30e4010c81c0fd80003c030183e0600860003d03003018010218000d8010f0180c81c600034018010ec320c58000d8230e8180c8226000030e401060380718000d803004370c80860003608c010603208980003c030d4010600860001203c060041805580000c33064180c8316000340cc01060320c580003c030183006008600011018010bc2e0218000b40f00c06064086
  | 6, 0, 1 => 0x36084010605208180000c51064180c85060000f00c060044f02180000c33138180c83160004d0d81d004180c98001300f0184b0600860003600c19090320818000d81d064180c81c60000312849060321218000d80311c011180860003600c06004450fd8000480f00c060042460004403c030180103580003c030180110c0860003600c420044102180003c0301801100086
  | 6, 0, 2 => 0x3600c5c004180718000d8030180116c4560002d00c060040902180000c5a004180c808600003018010245902180000c39004321601c60003615c01060320718000d803018011045660003600c47060550218000480f00c060042560000f00c060641802180003c34018010600860000f00c061501802180000c33004180e0316000030184e0ec320c58000d80311c53060086
  | 6, 0, 3 => 0x120d8030642419180000c0618c320c42560000f00c060606202180000c330043b0c83160003600c060046109580000c390041807060600036074010603807180017c030185e0600860005d00c33004180c98000d847064180540860003600c490bc320218000d803018010c80d600003018260041802180001c0f00c060040860000f00c06004181418000d8031083e0c8086
  | 6, 0, 4 => 0x3600c6b064180218000d803064241a80860003600c690042402180003c03018011a0086000030e4010602e07180000c33004321603160006700c06004180218000d80311c190900860003600c060f8321598000d81d004320703f600003144010603814180003c030184e060086000030cc01060311998000d821064180c82060000f00c061941802180000c1701819060086
  | 6, 0, 5 => 0x1101801060720218001c4110181805008600036074010c8580718000d80306418190506000360183a060221c180003c030cc010600860006f00c010602c0218000d80311c19020256000360643c060320718000d823064180c82260000f00c06004080fd80000c06004180240860003600c19060321b98000d823004181b42260000f00c061b0180218000b40f00c010b0086
  | 6, 0, 6 => 0xf00c060045b02180000c51004181407a600006128790603212180000c51004321605060000f00c061e0181218001dc7104406004086000030cc010602e0c58000d803194241a80860003601801060321d98000d8031d47419008600036084010603808180003003018180500860000f00c060043b0218000d8031cc190600860003600c060042a0958000d80301814114256
  | 6, 0, 7 => 0x36074010601c1818000d80311c012000860003608c7f0603208980003c031f8190600860003600c190604507180003006004180540860000311c190607d0218000447c064180c8086000360846c0603208180003c030180116008600036018791ec320218000d806004151142560000f00c06004180818001100f00c0a0040860003600c1a0042402180003c0311c01090086
  | 6, 0, 8 => 0xc00c06004240218000d80301801228256000030e4012243207180000c062203221c25600036074010602e0718000d81b018860c808600071044060042402180003c06060140540860007101801060850218000a00607401060086000030cc01060840c58000d823004180e0226000120b40f00c0600580020c51004820c808600081084012003202180003c03004180b0086
  | 6, 0, 9 => 0x3600c0a004320218000d80323c010900860003600c8e004180c980000c06234180c80860000f00c06090140218000d8230041823022600036084010c85808180000c170180116008604406004320c422095c03044060642e02025700003144010602e14180003c03018010601e60003622c21004240218000d8061e42f0c8086000030a006004180218000d803064640203f6
  | 6, 0, 10 => 0x301801264180218000480f00c0600418600011018010609802180003c0325c180b00860000f00c06258180218000d803124180c89560003608c010c8580898000d801250180c82260009300c420043202180003003018010202560000f018010901502180003c03018012480860000301801060910218001c411018010202560000305c010602c02180020c51240180c8086
  | 6, 0, 11 => 0x3600ca0004240218000d89f004180c82260000f018010540809580003c03018010c80d60000c01821004180218000d821004180b82060003608c012783208980027403018010603260000f018010609c0218000d80326c180c80860000f00c060049a02180000c060047d1142560000f00c060280102180000c0606418024086000360184b060951c180003c0301814020256
  | 6, 0, 12 => 0xf00c060041829d8000d823004180b82260001200c17018010618000d803090641540860003607401224320718000d803018a60604860003600c190600829580003c03018012900860002d03c030180e02180028c03018010600060000f00c190600807180004406288180b80860009300c060043215980020403064240c8086000030184a1003212180000ca1004240c8086
  | 6, 0, 13 => 0xad00c17018010218000d80f00c060040d60000f00c190602c0218000d8190906405408600036004180c8ac07180003c030180122408600083144010903202180003cab018010602260000f00c060040803580000c19060aa1f4086000032a4010c8310958000483600c470042460003600c060040009580003c0301819160086000360183a0606d0898000d803064182a0086
  | 6, 0, 14 => 0x3144012083214180000cb4004180c81c600039004180c8150718002cc03144010c8086000b20d821004180c980003c030180e0600860000f00c060042f0218000d80306464268086000030ccb1060320c580020421064180c80860000f00c062c00102180001801060322bc086000030e4180c8140718000d80311c19060086000030e4010906402180003c03018012b8086
  | 6, 0, 15 => 0xbe03c030180102180000c39004240c81c6000bd0d803018010958000d803018012f04560003600cbb0041802180000c0600458024086000362e806004220958000d006004320c425600003004b9060320c580000c01060322e01c60000f00c06004820218000d81b0183e0c808600036018012dc320218000d803018b60604560004400c390041807180000c5100432140b56
  | 6, 1, 0 => 0xf00c06240180218000d80311c6c0600860003600cc2004640218000cc01060320543160002d03c060041502180000c51240180c850600036084010c82030580000c061282f0c80860003600c470046802180030006004320882560003600c060041002180000c010602c024086000030cc180c8140c580030006004bf0c82260002d03c03018140218000480f00c06064186
  | 6, 1, 1 => 0x36074180c81407180000c06138320c42560003600c06004450958001c411018010600860003607401090640218000d803018012fc4560003600c19060c502180003c03028010c80860003600c063101829d80030023004180c8226000030e4010c81c095800110030cc01060316000810846c0603202180000c19090641f40860003600c47004080fd80000c42004c30c8566
  | 6, 1, 2 => 0x361101d004180718000d80311c010602060003600c23004181158000d803328241900860000f00c06060140218000d80306482190086000120d8031a40109180005c060041802022600003144180c8141418000486700c06004186000030cc01090320c580003c03004580b00860000301801060c90218000d806320180c8086000c7018010603202180003c0301801060c66
  | 6, 1, 3 => 0x30cc01060ce0c580003c03108010600860003607401090320718000d8030180133470600006330011e4180218000d80f00c0a004086000030cc010c83109580003c03018b60600860000f018010601502180011003144010605060003600c19060aa0218001dc0f00c0600408600051004180c81514180004803018010600960008108401060320818000d80301801060cb6
  | 6, 1, 4 => 0x1203c030180116180000ca9004180c83160000003c030180103540003c030180100025600036004180c8d30818000d8d2074010601c600036084180c81408180000c17018180500860000f00c06004240218000d80301801344d0600003004180c8cf0c580003c03018010c425600003144010903214180000c06330010600860000f00c06004bc0218000d80301401090086
  | 6, 1, 5 => 0x3144010c8500958000d844084010602060003611c01090150218000d803360011900860002d03c030180103580003c03018010605660001203c03004180b180005c06004180540860000f00cd70180102180003c03018d606008600036074010c81c0958000d803064080fc6060000f00c06004d50218000d88b00c19090086000d400c51004180c98000d80311c24050086
  | 6, 1, 6 => 0x1d004180c87d0718000d821004240c8206000e0144010903202180000c170180109008600003284010603207180037c3600c06004456000de03c06004dd0218000d803018dc0c80860003600c1a0641802180003c0311c190600860003601879060db12180003c03018010202560003636801060320718000d823060320502260000f00c06004bf02180003c0301801364086
  | 6, 1, 7 => 0x30184a0603225580003003018190600860000f00c27004180218000d803018191142560003600c6b004240218001c411018190600860000f00c06004e509580003c0308c010600860000f00c06004460218000d84408c010602260003600c470049a02180000c51004240c8e460003600c060043238d80000c01060323885060000327c01060320c58000d80338401090086
  | 6, 1, 8 => 0x314401060e914180004406068010600860002b03c030180102180003c03144010900860000f00c060041803580003c03018181540860000f00c01124180218000d821004320802560003600c35004d102180000c17018010202560003622c210641802180003c03018530600860003608c01090320898000d803004180c8e86000e700c05004180218000d82100418080e66
  | 6, 1, 9 => 0x3004ee0603207180008401060321f42060003608c010c82209580000c06004ed0c80860000f01819060150218000d803064d91900860003600c06004ec0958000d823004bf0c82260000f00ceb004180218000e41d004180c81c6000030e40106064071800300060e8180c8226000ea00c060041802180003c03004ae0b0086000030e4010601c1c18000d80311c19160086
  | 6, 1, 10 => 0xc11064180b808071c0003c03018a20600860003600c19090f20218000d821004180c86e600036110030180103580003c03018190900860003600c060e81811580004406004323c4256000030e4ca0603207180003c030180111425600036004180c8f00218000d803194241900860000311c010907d0218000447c004240c80860003600cef0603207180000c39004180c81c6
  | 6, 1, 11 => 0x3600c19364f20218000b40f00c060040860000f3e0060041802180000c06060140240860000f00c060045902180000cf7018010c83160003600cf6004181158000d879124180c8486000f503c03018010218000000f00c0a004085000030cc01060640c58000d803018180c8f46000030e401060f307180000c33004180c470600023004180c87d08980037c0f00c06004086
  | 6, 1, 12 => 0xc00c0600458021800044fb018010600860000314401060321b98000d81d004180707060008314419060320218001c4110180116008600006004180540902180003c03014010900860003600c190905202180006c42004c30c8086000120d80311c190618000d8033e818190086000030cc01060320c580003c03018013e40860002d03c030280102180003c0301819020256
  | 6, 1, 13 => 0x3018010900902180000c39004184001c60000f20c060041802180000c51004181905060000f00c061601402180003c0301801020ff60000c00c010602c0218000d8fe084010602060000f00cfd0041807180020c51004180c85060000314401060501c18000d8030042c1142560000301801060323f18001c411004180b00860003607401060640718001bc0301801060086
  | 6, 1, 14 => 0x314401061051418002f81203c0301801600003004180c9040218000d81d328180c81c60003640c010603202180003c03060140b00860002d03c1b0180102180003c06005020600860003600c47004183198000d823288180c82260001b0180130c3215980003c06004790600860003608c010610108980003c06074010600860000f00c06004800218000d81d004180c81c6
  | 6, 1, 15 => 0x120d8033080119180000c06004090202560000f00c063281802180000c51004320c43f6000030183030c3215980003c010602c0540860000f00c060e81802180003c030280106008600036004180c90708980004406004180202a60000f00c064187402180003c03018010600860000f00c060041834180003c06004580540860003600ceb3101802180000c51004180c8506
  | 6, 2, 0 => 0x10c0d823004180c98000d90b018010603260000f00c010902c0218000d006138180c8316000121c411018010618000d821004181902060002d00c060050a02180003c033d8010600860004d00c39004180c98000d821004800c82060003608401060201c180000c39064180c81c600003064ee0603207180003c03019090600860003600c01090a802180042006004320c4256
  | 6, 2, 1 => 0x3608c010606408980020421004240c80860001203c03018180518000d84400c0a0040860003620c190606402180000c51004180c8e460003600c470042402180003c03440010900860003608c01060221c180003c1b018010600860000f00c0643c180218000d8061e4181207060003608401060320818000480c00c060041860010e03c21004180218000d8030650d060086
  | 6, 2, 2 => 0x3c030042c02025600036074010610007180003c03018970600860003600c473581802180000c33005120c831600011018014441802180000c0612832120256
  | 7, 0, 0 => 0x3642006004180c80870003603c03018011600870011524c03018010c80870003600cfd004241900870003600c061e0321604870011400c06064180c8317000361100301819020257001140d006004180c8317000361c403018190600870004403c06004180540870003600c06090380500870003600c06004080fc6070003622c03018010900870008100c06004180c808700036018180501544c087000360b44400c06004087
  | 7, 0, 1 => 0x3600c06478320500870003600c06004180211d70003600cfd060320501c70004d0d803064180c80870003600c06064184700870003600c010611b0b00870003646803018013440870003600cfe01801090087000000d823004180c82260011903c030180106008700003018180c8551f40870003600c06004324602570000300449060321f40870003600c010ec320b00870003600c01190580b00870003645c0106032458087
  | 7, 0, 2 => 0x3018010602e4840870003600c06200320500870003600c06004180c8c670003600c061b0180b80870003603c03004180b0087000120d803018180c86270003620c06060320500870003600c06004244800870003600c78060320b048700003044060602e0500870003600c060c814020ff70001200c060044a0603270000301839004320202570003647c03018010600870000314401090321f40870003600c0600432160207
  | 7, 0, 3 => 0x360181d060320500870003600c0649c740c80870012600c06004180c80870003600c01060320b02070000301801060e91f40870000301925004181f40870003600c060042e0203f7000120d803018650603270003600c7e064321600870003600c06194181a808700003004ae0c82c1f40870003601801090380540870003600c19490180c80870003600c010c85b0b00870003600c060641848c0870003600c0600432488087
  | 7, 0, 4 => 0x3600c06064184b80870007700c11018010b80870003600c06004184b4087000361dc0301801020707000363f401060320541c7000364b003018010600870003600c06005010202570000f00c0611c0106008700003018010612b1f40870012a0483600c06004187000120d8030184e0603270012900c51004180c80870003600c06138182100870003601879060320500870003600c010c8580b0087000360180106128054087
  | 7, 0, 5 => 0x36018011e41836c0870003601832160140540870003600c06004184c8087001310d803018010c8087000362ac06064180c822700036018010c815020ff70000301801061301f40870003600c97060380b00870003600c0612c2f0c8087000be0483600c060c814700006064180c8151f40870004403c03018010900870003600c0628832020257000362ac06004181b42270003600c06064184bc0870003600c0606801060087
  | 7, 0, 6 => 0x3601801060324e40870003600c060e0140202570003601801200320540870003600c06004184e00870003622c03018010202570001203c03018010603270003600c06005370c8087000364380311c01060087000361dc03018011900870003600c06004184d808700036110033f4010601c70011904406004184cc0870003600c19061350c80870003601801061340540870000301801061331f408700011018010602e054087
  | 7, 0, 7 => 0x36060320502c0540870003611003018012000870003600cfe018010202570000f00c06004184280870003611083018010600870003600c42004180207070010e20421004180c80870003611003018580500870000f00c0641801060087000361100301801020ff70003600d3c004180c81c7000364ec0311c010600870003600c33004180b80870003600c06004184e80870004400c06064181f40870003600c06064890c8087
  | 7, 0, 8 => 0x14003c03018010600870003600c0600520020257000120d803018010c83f70003611006004790600870003600c06004382680870003600c4700419060087000be04836018010c81570003600c420041819008700036110060740106008700036018010901544c0870003600c060043b0b8087000120d93f00c060041870003600c06004184f8087000120d8030186c0603270003600c06064184f40870003600c51004820c8087
  | 7, 0, 9 => 0x36018010e0150202570003600c06004310947070003600c06308010c80870011400c06138180c83170003600c06514240c8087000be510120d803018017000361300612c2f0c80870003600c06061430500870003611003060140b00870003600c06064ae0c8087000361dc03018010c80870003600d42004240c80870003600c0112418504087000361100600502060087000be0d803018010c8257000362e80301819060087
  | 7, 0, 10 => 0x1440d803018010600870003620c06004240c80870003600c06004640c42570000304406004240b8087000120d803018010611370003600c7c004240c80870003600c47004180201c7000361100301801060d070003611006004580540870000301819090321f408700036019061d032054087000360180106032054087000be048361100301801700003018010602e2140870003600c061e0180b84870003600cfd004240c81c7
  | 7, 0, 11 => 0x120d8030cc010603270003600c47004180900870003600c42004180c80870003600c33004182100870003611003019061d00870003600c970603251c08700003018a2060321f40870004403c03018010202570007103c03018010600870000330006004181b4087000360183a060320540870003600c19060380201c70003600c06004180b82070003600c0651832020ff70000301801061011f40870011400c06004180e0317
  | 7, 0, 12 => 0x36110010602c05408700036110030183a0600870000f00c06004184700870003600c060614a0500870003600c060642f0c80870003600c010603241c0870003600c060603252408700036018011e4240c808700036018ca060320540870003600c0600418021487000360181d004240c8087000df00c06004321f40870003622c0608401060087000120d803018011607070000003c03018190600860000330006064180c8087
  | 7, 0, 13 => 0x120d803018010611b70003611003018ca0600870003653806004180c82270014d00c06004180c80870003600c06004e5480257000120d803018010ec327000120d803018011905870003600c060043b2100870003600c7e064180b80870001203c03018010600870003600c240c8140b00870003600c06004323c425700003018180e0141f408700036018015303252c0870008b00c06004181f4087000360180106143054087
  | 7, 0, 14 => 0x3600c06004182547070008100c06004181480870003600c0623c010600870003600c0611c0116008700036438010603234c0870015100c51004820c80870009300c06004180b80870003601801055130202570003600c0600418158707000120d803004180b0707000364382106032050087001500d803018010c80870003600c190c8080703f70003600c420041853c0870003600c06004320c4257000033f806004181f4087
  | 7, 0, 15 => 0x1560188806032054087000120d803018010c85b700036019550047906008700036018010614a0540870003600c06004d90207070003600c06518180c80870003600c01061540b00870003600c0600418190567000120d803004181902c70003600c0606438160087000120d80f00c060041870003600c060041854c08700036018180b8140540870000301801061201f40870003600c06060f20500870003600c06004180c9527
  | 7, 1, 0 => 0x3018190c87d020257000120d803018010c85870003600c060046a1600870d811018010c8080882580003600d1009032050087000362ac06004180e02270003600c060048416008700036004240c82c0540870003655c06004180c80870003600c060e8240c80870005d45003018010603270003606c06060320500870003600c970c8580b00870003600cfd0043207025700006004180e0151f40870003600c06004bf020707
  | 7, 1, 1 => 0x3601801060325680870003600c01061590b00870003600c06328240c80870015800c06004320c42570003600c06004bf1900870003600c42004185280870015611003018880600870003600c06004890e00870003620c06004320202570003600c06004d91900870011400c33004180c831700003044060042e0202570003600c47004180b008700036110033d8010600870003634806074010600870003600c06064820c8087
  | 7, 1, 2 => 0x11400c060043b0c83170003601801104180540870003600c01060840b00870003600d5e004180c8087000361dc1b018010c80870003601801060f2054087000360181d00432020257000120d8031f8190603270015d00c06004180c80870003637806004dd0207070003600c060055c0c82570003600c19060380b0087000362cc03018010c80870003600c060042450c0870003656c03018010600870003611003004240b0087
  | 7, 1, 3 => 0x3600cd2018010600870003600c06584180500870003644001090320540870003600c06004820c8507000be0d803018190c80870003637806004dd1900870003600c06005600600870003600c010615f0b00870003600c320502c0202570003643844084010600870003600c06004180c8567000120d803004180c82c70003600c0655401060087000360184b060320209570003600c010606a0b008700036018011e432020257
  | 7, 1, 4 => 0x600418055131f40870003600c0600424528087000361101b01801060087001670d803018010600870003600c06061660500870016500c0600418470087000120d806060320501570003600c060902e0500870011400c06004180c46670003600c060043202164700036018a212c180c80870003601963060325880870003600c06004ae0e00870003600c0600432140b570011500c0630c320500870003600c0600418020617
  | 7, 1, 5 => 0x120d84400c060601470003600d6a018010600870011400c06004321603170003600c06004e50947070003600c0600569060087000361c403018011600870016800c06004180b80870003600c23004180207070003600c010c89a0b00870003600c060e8bf0c8087000031440109032020317001440483600c060601470000301801090381f40870003611003440010900870015600c06220240c80870003606c42004180c8087
  | 7, 1, 6 => 0x3600c06004584700870000330006004180e00870003643821004240c808700036004320b0150202570003600c060e8320202570003601801060325bc087000033f401060321f41c70003601897060320540870003600c06060520500870015100c51240180c80870003600c47064180c808700036018da004180c80870016e0d803018010600870016d0d8030196c0603270003600c190c8580201c7000445ac0301801060087
  | 7, 1, 7 => 0x36018010902e0540870008301801060321f40870011904406004180207070003600c06004243c8087000360183006032054087000120d803018010617070000301832160141f408700003018010c87d020ff7001150180130c320540870003600c060042f0e00870003601801584180540870003600c06061000500870003600c06004e51902570003600cfb018010600870003600c23004181900870001101821004180b8087
  | 7, 1, 8 => 0x8100c06064180c80870003600c06004185285670003601973004180c822700003018a1004180c80870003600c06288184040870003600c06004325c80870003600ca00180106008700c11018010602e0201c80000301801200321f40870003600c06064185c40870011400c01060320b03170003600c060054302025700036110030042c020257000361c403004180b00870003611003018970600870003600c0632832020257
  | 7, 1, 9 => 0x120d844018010601570000600479060321f40870003600c010602c470087000120d97600c060041870003600c420c0180c80870011904406004181900870003600c06060325d40870003611003018300600870000607401060321f40870011500c42004c30c80870003600c061003205008700115110030180130c087000365d006004180c80870014404836018010601570003606c06004240c80870008b0300301801060087
  | 7, 1, 10 => 0x3600c060052e1600870003600c06004185e40870003600c23004180c80870003600c06060550207070003600c01124180207070003600c970602e0b00870003600c061e0180c895700003060320502c1f40870000000c0600418024086000120d803018240c8147000b20d803018010603270003600c49060740c80870003600d78004180c80870003600d77060320b008700036018010605205408700036110030d401060087
  | 7, 1, 11 => 0x15600c06220320202570003600c01124181900870003600c060054a0202570003600c230e8180c8087000362ac06004321602270003600c06240180c8507000365ec03018010600870003600c062202f0c80870000600432160151f40870003600c51004240207070003600c060b8140202570003601801061000540870003600c060052f1600870003600c060044036c087000365e80301801060087000be04803018010c87d7
  | 7, 1, 12 => 0x3606c06004180c856700036018011003205408700003019061d0321f40870003600c19060080706070003600c01060325f41c70000301801060321f40870000f00c0600418374087000360183e060320540870003600c012b8240c80870003600479124180c80870003600c0625c240c80870003600c06060641540870003600c06004820e008700003018010e07d0202570003608401060320881c70003600c06004325f0087
  | 7, 1, 13 => 0x120d806004240c81570003620c06004183a40870003600c060057f0600870003600c010612f0b0087000ba00c17018010600870003600c060c0240c80870003600c06004d93c80870000f00c06004180240870003600c190c8580b00870003600c010612e0b00870003600c012b82c020707000120d97e00c060043270011403c03018010600870003600c51004241900870004400c06004581f40870011904406004180c8087
  | 7, 1, 14 => 0x36018010b8150202570003600c06360010c80870003600c012b8640b00870003600c06004f2020257000120d803018470041870015100c5106032050087001440483600c060042470003600c06004186000870003611003018011000870000f00c0600418050087000362ac01060320b022700036110030183e06008700001060320b0151f4087000030183a060321f40870003600c060042e268087000364382100432020257
  | 7, 1, 15 => 0x30180106032604087000362e803018011600870003600c0600424148087000120d803018190603870003600c01124180c80870000301801220320c4257000be0d803018010e00870000301801061431f40870004400c010602c1f40870003601819060150207070003600c01224320b0087000120d84400c060042470d803018210042e02025800003018ca060321f40870003600c060c84f05008700036110030180110c087
  | 7, 2, 0 => 0x3600c06004186100870011400c06004180b83170008301851004180c8087000120d803018010606a70003600c51004240c80870003600c060041860c087000120d803018010608470003600c06004186080870003600c5100424414087000120d80325c180c82c70003600c060606d0500870003606c06004320202570003600c06004180202a70d80304419060320201c80003650003018c40600870003600c0606014020457
  | 7, 2, 1 => 0x3600ca9004320202570015114401060320540870003600c060f8240c8087000360180106015620087000362e803004180b00870003600c060041861c457000033f439004180c81c70003600c06618010600870003600c060c0180c8567000120d803018320502570011500c06004c30c85670003601819060640540870003600c06004244000870003600c190602e0201c70003600c0600418614087000360d00606032050087
  | 7, 2, 2 => 0x3004240c82c1f40870003601801060150204570003600c060058b0c8087000361dc03018190c80870003600c0625c3202025700003018010614a1f40870003600c01090326280870000003c030180116008600003018390041802070700003300060043216008700036018010c84f054087000120d803019890043270003600c060641836c08700036130440184b06008700003018180b8141f40870003600c012b8320b0087
  | 7, 2, 3 => 0x3601819060320540870003600c0600418638087000060e41d004180c808700003018390041819008700036110030180113c0870003600c06240180e00870003600c06060320505070003600c061d0326340870003600c0600432080c170003600ceb004180c808700151110031440106008700036018010606d054087000120d803018010c89a70003600c0663001060087000df0d803018010c83170003600c06004184ac087
  | 7, 2, 4 => 0x3611003018540600870003600c21004241900870000003c03004180b00860002d1100f00c060040870019200c06004180c80870000330001060320b0087001440d803018190600870003600c06064240207070010e08401060321f40870008100c06004180e0087000120d806004320542570003600c06060326440870003600c06004184c00870003664003018010600870003600c060058f0600870003600c060c032020257
  | 7, 2, 5 => 0x3600c0600452020257000362ac06004180b82270003600c0628818020707000120d84400c06004257000120d87100c060041870011400c060041821031700006004180b8151f40870000301801104181f40870003600c42064180c80870000301801060f21f40870005f03c03018010600870003600c010bc320b00870003611003018190600870003611034018010600870003600c060642e160087001440483600c06004257
  | 7, 2, 6 => 0x3600c0600500020257001970d8030180106008700003018013b8180c8087000120d803018010611c70003600c06004890b80870008100c061b0180c80870000344001090321f40870003600c06004186580870001b01801060321f4087000df0d803018010207070003665406004180c80870000301801060326500870003600c0664c010600870003600c0606424190087000361300612c240c8087000120d803064180c81c7
  | 7, 2, 7 => 0x3600c010603266c0870003600c06004186680870003600c19060320219970003600c06064320c42570003600c0600432114257000df0d80301801190087000030184a060320500870001200c06060320507d700036018a21e4180c80870003600c190602e0b008700198018010602e0540870015100c51004240c80870003600c063bc180c80870003600c06288181900870003601801060320545070000301839004180c8087
  | 7, 2, 8 => 0x3018011281836c0870000301839328180c80870003600c332c4180c80870003600c06004180208a70003600c06064240c80870019f0180106032484087000030188806032020877000360d006004240c80870000f00c060059e0600870019d0483600c060041870003600c010e0580b00870003600c06004241b40870003611003018010605070003600c060f8320202570003600c06004240204570003600d9c018010c8087
  | 7, 2, 9 => 0x301830060321f4087000120d803018010612f7001a20d80301801060087000120d803018190c8587000120d803018010612e70003600c06288180c80870003600c0600418021a170003600c06005a00c80870000301801584181f40870003600c970612e0b00870003600c060041840408700036378060f8dd0c80870003600c01208320b00870003600c06004ae0b808700003004320b07d0202570000301897060321f4087
  | 7, 2, 10 => 0x4406004180c8080c42280000f00c11018010600870003600c066ac180c80870014404803018010607d70003600c06005aa0c808700036110066a4010600870003600c426a0180c80870003600c06004180c9a77000060044a060320540870003600c06064080947070003600c010602c021a670003669406004180c80870001201801060320547d70003669006004180c8087001a30d803018010c808700003018010902e1f4087
  | 7, 2, 11 => 0x3601865060320540870003600dad11c010600870000301839004183cc0870004400c060044a0600870000301801060521f40870003600c0606464020257000361300612c320202570000330006004180b80870003600c06004240c85070001211003018010607d7000120d803018012243270000f00c06060320500870003600c060051106008700036018180c8620540870011a03c03018010600870019801801060326b0087
  | 7, 2, 12 => 0x366401b018010600870000301801061001f40870000301839004180c81c70003601801374326c8087000360184e06032054087000361100301818188087001b100c06004180c80870011503c03018010600870003600db00180106008700036019af004180c80870003600c060042f0b80870003600cfe018010600870003600c06064180c8567000120d803064180c82c7000be0d803004320b00870003600c016b8320b0087
  | 7, 2, 13 => 0x3600c062403216008700036110030184e0600870003600c0600408114257000120d8ba00c060041870003600c972b8320b00870003600c060c8140203f70003600c06064bf0c80870003600c06064d90c8087000366d406004180c8087001b411003018010600870003600db3004180c8087000364fc0301818050087000361100301865060087000361dc03018010e00870003600c06004bf1b40870015100c5100432020257
  | 7, 2, 14 => 0x1200c06004240c87d70d81101821004320202580003600c06064320202570003600c06004186d8087000360d006004320202570000f01801060320540870008100c06004321600870003600c012e4180c8087000d40d803018010603270000301801100321f40870008100c06004180c8207000360b403018010c8087000030183e060321f40870003600c060046d020257000120d803018012b83270003600c0600571160087
  | 7, 2, 15 => 0x3018010b87d0202570003600c0606418021b970003600c06090321880870003600c90060320b00870003600db8064180c80870003600cfd004180707070004403c0301801060087000361c411018010600870003637806064dd0c80870003600c060050d0600870003600c060601444c0870003600c42004180e0087000361dd3f00c060040870003600c066dc320202570000301801128240c80870003611003018011a0087
  | 7, 3, 0 => 0x3600c06004081c0ff70003600c06194240c80870003600c33060320500870003600dbb004180c8087000000480f00c060041860003600c01124400c80870008100c01060320b00870001200cc0018010603270000f00c060041816008700003018190607d020707000364fc0600418054087000360186c060320540870d811018010600808870800036018016e8180c82270003600c01061710b00870003600c06004820b8087
  | 7, 3, 1 => 0x36110030186c0600870003600c06005be0c80870003600c06004321402570003600c420059e0c80870003600c06004800207070003600c06138240c8087000360300301801060087000363f41d004180c81c70003600cfd004181901c7000120d803018010bc3270003620c06004180207070015100c01060323880870003600c06004326f408700036018010c8150203f70003600c0616014020707000120d803018016f0187
  | 7, 3, 2 => 0x36018011e4180207070003600c23004181b40870003620c06004181900870003600c06004187080870003670406004180c80870003600c060ec32050087000360181d004180207070003611003018010203f70003600c0619058050087001c00483600c190603270003601879060740c80870003600c0600464020ff70000301819060641f40870004c0184b060321f40870008100c06004186fc0870003600c06004380c4257
  | 7, 3, 3 => 0xf00c060041861c087000120d9c300c06004187000360181d004181900870000f00c06004240c808700003018010c84f1f40870003600c750041819008700036438fe084010600870003600c06064e50c8257000120d803018190602e70003600c180502c0207070003600c23064180c8087000be0d803018010b8087000364a403064180c80870003600c06004801900870003600c06064460c80870003600c060611b050087
  | 7, 3, 4 => 0x3401801060321f40870003600c060c85b0500870003601801714180c80870003600c060051e0c80870003600c18190140b00870003600c01064241900870003600cfd004180c81c700003018010606d1f4087000120d803018010e05870003603c030181805008700036018011601502070700003018010607d020457000360cc010603205408700036111c40180106008700036018011e418190087000be0483600c06004707
  | 7, 3, 5 => 0x3600c06418740207070003600c190612e0b0087000364fc030180109008700036110030cc010600870003600c060c8580500870003600c061b0240c8087000120d803018012083270000f00cfd018010600870001200c06004321f42570003600c0600432020ff70003600c06004327182570003600c0606032050207000be0483600c060046470003638006004240c80870011904406064180c80870000301819060321f4087
  | 7, 3, 6 => 0x3600c06004240c8e47000120d803004180e02c700003018390041840008700036004180b0150207070003600c060e8180207070003600c01061320b00870003600c060c86202025700036018010611b0540870000301833004180c83170003600c06005c70600870015800c06004180c83170003600c061e01836c48700036018010ec320540870003620c06004180c8087000360180119058054087000030180112832020257
  | 7, 3, 7 => 0x3600c06328180207070003600c49064180c80870003600c06240180b80870000301819061431f408700036018780603205448700c1101851004320202580003600c06004db1600870003600c061943202025700036018011e4180c80870003611003018010ec0870005d0d803018010c82570003600c0641874190087000367200301801060087000360181d004180c80870003600cfd328180c81c70003600c06004180e0567
  | 7, 3, 8 => 0x15100c51004183a40870003600c51064240c808700036018010c85b0540870003600c06004d90e00870016511003018010600870000301801060321f45070008100c06004180b80870003600c060042444c08700036004181902c0540870003600c060e8181900870003600c0613832020257000120d803018690041870003600c06004180c9c970003600c06004ae4b80870003600c180c8140b00870003603c0600418054087
  | 7, 3, 9 => 0x36110030180116c087001440d803018011600870004c04406004180b80870003600c01060db0b00870003600c0172c180c81c70003600c33004240c8087000360181d328180c80870003600c06328181900870003601801728320540870003600c06004180c8d0700036018010c8580540870003611003018780604870003600c060059e0c8567000360180106032054207000be0483600c060043270003600c06004bf0e0087
  | 7, 3, 10 => 0x3600c06065ce0c80870003600c0600432020cd70003637806004dd0e0087000361f81906032054087000de03c03018010600870003600c42004321600870003600c06064183a40870003611003018011600870003600c192b8320b0087000361dc03004320b00870000373406004180c80870003611003018010602070000f00c060043202025700003019cc060321f4087000361100311c010900870003600c063e8180c8087
  | 7, 3, 11 => 0x36044060042f0c80870003600c010b8580b008700036110031f819060087000364fc0301801020257001440d803004180b00870003600c061b0320202570003600c010902c0207070003674006004180c82270003600c060042446c0870003600c06004180200070015600c06220180207070003600c060041873c087000ab30006004180c82270003600c060043109466700036004180c82c0540870000f00c0600418020227
  | 7, 3, 12 => 0x3600c06750180c80870003600c01090640b0087000364382100418020707000120d8030180106171700003018180c8621f40870003600c060603274c0870003603c0301801090087000120d803018900603270015600c06220181900870003600c231fc180c80870003600c061e0240c84870003600c060041850c0870003674806004180c80870003600c06064184cc0870003611003004180b00870003601801061d1054087
  | 7, 3, 13 => 0x30184e060321f40870003643821004181900870003600c06005d90c80870003611006060140540870003600c06004e50e02570003600c23004180e00870003600c06005531600870003600c01061d80b00870003675c01060327580870003600c06004240c82070000301801754321f40870000301865060321f40870003643821004800c80870003600c06004183a4507000122040301801060327000360181d004180c81c7
  | 7, 3, 14 => 0x3600cf6004180c808700003018010603277831700003018010c87d774087000a303c03018010600870003600d10004240207070000301839064180c808700003018193b8180c80870003600c010c82c0c42570003606c06004180207070003600c010602c7700870003600c0601401060087000030044a124180c80870003676c06004180c80870003600c06518321600870003600c0600513020257000120d803019da060327
  | 7, 3, 15 => 0x3600d10004241900870000353806004180c83170003600c060041878c0870003606c06004181900870003600c06358321600870003600c06005e20c80870003600c01090320b00870011904406004180e00870007100c11018010600870003600de1004181900870000301851004180c8507000120d803018180507070003600c06780180c80870003600c7e064240c80870003600c33004320202570000301801061df1f4087
  | 7, 4, 0 => 0x37a406004180c80870003601801060327a00870003600c060051b020257000361dc03018010b8087000362ac03018010604570003600c06004321605670003643821004180c8087000120d803004321602c70003600c060603279c087000120d803018181901470003600c06060327980870000f00c060045e0600870003600c06004187947070003600c3300418338087000000d80311c19060086000360180106032790087
  | 7, 4, 1 => 0x11500c06004c30207070003600c06004247b80870003600c06060381540870003600cd6060320b0087001194fc11018010600870003600c01124180e0087000360180106015021ed70013f00c06004181f4087000030186c060321f40870003600dec018010600870003600c06005eb0202570003600c010b00809470700036018240c8140540870003600c0625c180207070003600c06004187a80870003600c0606418404087
  | 7, 4, 2 => 0x361dc06004dd0c80870003600c0625c18190087000120d8060041805470700c11018010c8080c42580003600c51004240e00870003603c0301801020257000124c43600c060043270003600c0600418080e670003600c017c4320b00870003600c060c018020707001f01100301801060087000360184b060327bc087000df0d803018190c808700003018010c87d0203f70003600c061e0321202570003600c0611c18050087
  | 7, 4, 3 => 0x120d803018180c81470003600c060606a0500870003600c060c0181900870003600c06060840500870003637803108010c80870003600c06004320802570011500c06004c31900870003600c06004187c80870003600c42004180b80870003600c01060320b05670003600c010603233c0870003600c23004182300870003622c03018190600870003606c06004180c80870003600c011902c020257000361100301824050087
  | 7, 4, 4 => 0x15603c03018010600870003600c0600458021b970003600c06004180c9f570003600ca9004180c80870003600c06005f40c82570003600c012fc320b00870003600c06004801480870003600c01364320b00870003600c06004327cc0870003600c012b8380b00870003600cfd004184001c70000301801061131f40870003600c7e064d90c80870003600cfe01819060087000120d806004181901570016b00c06004180c8087
  | 7, 4, 5 => 0x360181906038054087000120d87700c060043270003600df8004180c80870003600c067dc180c80870003611006004240540870003600c010c82c0202570000314401060320c41c70003600c0625c180c80870003600c060042e0c425700003018011607d020707000120d80301801060db70003600c7e064320202570003600c06004327d80870003601847004180540870003600c0606418480087000030cc01060321f4087
  | 7, 4, 6 => 0x3600c01250180c8087000120d806004180c815700036018010606a0540870003637801374320b00870003600c06004187ec08700036018010608405408700003018010ec321f40870000301801190581f40870003600c06004400207070003625c180c82c054087001fa01801060321f40870003600c060f818020707000360181d004184000870003600c060c89a050087000120d803018c20043270003600c06004327e4087
  | 7, 4, 7 => 0x3401801060320203170003600c060f8181900870d8030440600408094708000367f803018010600870004403c0301819060087001440483600c0600418700003004180b07d020707000367f406004180c8087000120d8030180109070700036018320501502025700003018010611b1f40870003600c06004185980870003600c06004327f00870003600c010602c021b970003600c35004180c80870000f00c0600418054087
  | 7, 4, 8 => 0x20200c06004180c80870003613003124180c80870000301878060321f4487000120d803108010603270003600c0600432022017000120d84400c0600418700036018011e4400c80870003600c06800180c80870003606c060041852808700003019ff004180c8317000362e806004180202270003600c180c8550201c70003600c0600440190087000120d803018010b85870003600c2300432160087000361100325c180b0087
  | 7, 4, 9 => 0x301801060321f42070000f00c060041830c0870003600c063840106008700003018010c85b1f40870d80304406004640202580003600c06004180ca0370003601821004180c82070000301839004180e00870003600c06004181c808700003004181902c1f4087000120d803018010906470011400c0606032050317000361100301814020257000361c40301818050087000bd0d803018010600870000f00c06004181f4087
  | 7, 4, 10 => 0x3600c78124180c848700036018190601544c0870003681003018010600870003600c014b8580b00870003637803018010c85670003600c01394320b0257000361300612c180207070003600c0611c010900870003600c06004180b8567000120d803004180b82c700036018010f0180c80870011904406004321600870003600c01118320b00870003600c060601447008700003018010c8581f408700036018010c89a054087
  | 7, 4, 11 => 0x3600c012b83282c0870015120c51004180c8087000368280301801060087000361300612c18190087000031f819060321f40870003600c97090320b00870015100c51004180207070003600c01060328240870003600c01062080b00870003600c060041881c0870003611006004182700870003611003018012680870003600c06064240e0087000c00180106032020227002060da05018010603270000f00c06004181d0087
  | 7, 4, 12 => 0x114018010603205431700036110060041502025700003004180c82c1f40870003600c230049e0c8087000361c406004180540870003600c06004bf0b80870011500c06004c3528087000120d803018010903270003600c06838180c80870003600c06004180220d70003600c060044f0207070003600c06004241a80870003600c06004180ca0c70003600c06004242100870003600c06004d90b80870003600c0632818400087
  | 7, 4, 13 => 0x3643803064240c80870015100c5100418190087000030180106032840087000df0d803018010e00870003600c9f004180c8087000e703c03018010600870003600cfd064180c81c70003600c060c8581540870003600c061ac0106008700036064180c8150201c70003600c0112432160087000030180150c581f40870003600c060043283c0870003600c060c0185280870003600c06288180e00870011904401060320b0087
  | 7, 4, 14 => 0x120d803018010947070003611003064180201c70003620c06064180c80870003600c01061800b00870003600c060612f0500870011411003018010603170000304406064180b80870004d0d8033f4010603270003600c060612e050087000360d006004180207070003600c06060328480870003600c7c064180c80870003600c060046413c0870003600c0606432020ff70003601801060154700870021104406004180c8087
  | 7, 4, 15 => 0x3686406004180c80870003600e18004180c80870003600c180c8550b00870003685c06004180c8087000030041850c2c1f40870003601823004180c82270003600c0600418858087000120d803018d60603270003637806004dd0b80870003600c06854180c8087000362ac06060320502270003600c06004188500870003600c06064800c80870003600c06004180c86e70003600c0684c180c80870000606032050151f4087
  | 7, 5, 0 => 0x15100c51004184140870003643821004181480870011500c060061c0c80870011506c06004c30c80870003600e1b01801060087000030e401060320201c70003600c01061830b00870004400c06060141f4087000120d803018011902570003600c06224320500870003686806004180c80870003601879064180c80870003600c06004e91600870003600c0649401160087000360181d064180c8087000360d00600418190087
  | 7, 5, 1 => 0x36018190c85805408700036018010612e0540870003620c06004180c85070003600c0611c010202570000301a20060321f40870003600c06004181407070000f00c06144010600870004400c060041887c0870003600c060043213c087000000d803018011142560003600c060061e0c8087000be0483600c06064327000368740301801060087000001c411018010600860015100c51004180c80870003606c060c0180c8087
  | 7, 5, 2 => 0x3600c19090320201c70003600c0606438020257000361100301801060a770003600c01060e90b00870003688806004180c80870003600d25004180b00870011400c06004240c8317000120d803018012fc3270003600c06005331600870003600dcb064180c81c7000030184e060320203170003600c0606032884087000361c403018010900870003600c0600418020457000120d8030180136432700036018010612f054087
  | 7, 5, 3 => 0x3600c0600484020257000120d80301a230041870003611003018191600870003600c970c82c0202570003600c19060320881c7000360d006004180c80870003600c06004181905070003600c062b8320500870003600c39004180c81c70003600c06004e50b82570003600c23004180b80870000003003018010600860003600c06240820c8087000362e803018180500870001259c3600c060041870002d03c03018010c8087
  | 7, 5, 4 => 0x3600c01061330b00870003689c03018010604570000301888060328980870003600c42004c30c808700036064180c82c0540870022504406004180c80870003600c730180106008700003018240c8141f408700036110ab018010602270003600e24004240c80870004401801060151f40870003601801224320540870003600c060e8181b40870003600c0600424470087000120d803018010c82570003600c060046a020257
  | 7, 5, 5 => 0x3600c060641850c0870003611003064180b00870001200c06004181f47070003600c06004180ca2b7000030184a060740c8087000368a806004180c8087000361100301801224087000120d80301801061b970000301839004321600870011500c060c0c30c80870003601857004180c80870011904406004180b80870003600c0600418022297000368a006004180c80870000f2ac0301801060087000120d8de01801374327
  | 7, 5, 6 => 0x4400c06004180240870022e0d803018010603270019800c06004180b80870003600c060606202070700036018012b8320540870003600c06170010600870003600c060bc320500870003600c06004180c8507000362e806004180540870022d00c51004240c80870d803018010c8310882580003601801060328b00870003600c42004740c80870000003c0301818050086000033000606032050087000030180112818020707
  | 7, 5, 7 => 0x3600c0600501160087000120d803018011183270003611003018012b808700006004240c8151f4087000be0d803019da0c80870003600c060602e154087000060044a1e4180c8087000030e401060320b00870000f00c061e0010600870003600c060062f0600870003600c01124180b80870003600c06194180207070003600c06004244bc0870000301801128181900870003600c06004244b80870001200c06004181907d7
  | 7, 5, 8 => 0x4400c06004241f40870003600c06064185280870011400c06004320c4257000361c403018010202570003600c06004181141c70003600c06194181900870003600cfd004180e01c70000301847004181f40870003600c06060328c00870003600c0628832160087000120d80308c01060327000110187c004180c80870003600c51004240b80870003600c06138180207070003600c0606064188087000362ac06004240c8227
  | 7, 5, 9 => 0x3600c06004188c408700036018010bc320540870003620c06004180e00870000325c180c82c1f40870003600c060e0580500870003622c03018011600870000f00c06084010600870003600c06004320c43f70003600c0600438020ff70003600c19090320b00870003600c06138181900870000003c06004180540860000f00c7e01801060087000c001801060320540870000301819060381f40870003600c190c808070257
  | 7, 5, 10 => 0x4400cc0018010600870003600c06004328d40870003600c068d0010c80870000301801128180c80870003600c4906032020487000030cc01060320203170001246411018010603270003600c06004800e00870003600c01061010b00870001200c06004180c87d700003018010606a1f40870003600c060051c0202570000301801060841f40870003600c012b82e0b00870003600c06004180ca3370023200c06004180c8317
  | 7, 5, 11 => 0x3600c06060328dc0870003600c06064183c80870003600cfd004320703f70000301801060328d8087000362e8030180109008700036018011e4180e0087000df0d803004320b00870003611003018010bc0870003600c0606032188087000360181d004180e00870003600cfe018011600870003643821064180c80870003600c0620832050087000120d803004184b82c700003018320507d0202570003600ca2060320b0087
  | 7, 5, 12 => 0x3600c06004080fc707000120d803004490603270003600c061b0800c8087000be0483600c060043870001200c060041850c7d700003018010623a1f40870003600c01090328e40870003600e38004180c80870003600c0600520160087001b400c06004180c8087000360b40f00c060040870003600c061b0180207070003600c180e0140b00870003600c06004c30c85670003622c03004180b008700036018190602e054087
  | 7, 5, 13 => 0x3600c061b018190087000362ac06004bf0c82270003600c011263e0c80870003600cfe004180b00870003600c06004740c8567000368f483018010600870000301801060328f008700003018010c89a1f408700036018010e0580540870003600c06004248ec0870003600d10064240c80870003600c0600418260087000120d803018180c85570003600c33004180c83170003606c06064180c80870012a0d80301801060087
  | 7, 5, 14 => 0x24000c06004180c80870003600c01060328fc0870003600c01061200b00870000003c0301801090086000362ac06004320882570000330006004240c80870003600c06418740e00870003600c060043b0c83170003601801208320540870003600c06004640203f700006004320547d0202570000f00c0600418020317000be0d803018320500870003600c060052f0202570003600c060052e020257000120d80314401090327
  | 7, 5, 15 => 0xd87100c06004180201c80000f00c06004180200070003600c190c82c0202570003600c330041802070700003064180c87d0201c70003611003018012080870004400c060047d020257000120d80301801060e970007100c06004181f4087000120d8030192500418700036004180e02c0540870003600c060e8180e00870d80390401060320201c8000120d803004ae0c82c70000301839004180b80870004403c0301801160087
  | 7, 6, 0 => 0x3607401060320201c70003600c060043b0207070003600e42004240c80870003600c33004181900870004403c03004180b0087000120d806064180c8157000be0d806004320540870003600c06064240b80870003600c0600418114257000364fc03018010600870011500c06064c30c808700003018010611c1f40870003600c06065610600870003689021004180c80870003600c06328180e00870003638006004180c8087
  | 7, 6, 1 => 0x8100c06060320500870003600cf7018010c8087000120d84400c0606418700036130061e4180c8087000be0d84400c060040870003600c06061710500870003600c06288180b8087000367f8340180106008700036018011601544c087001440483600c06064187000362e80301801020257000be5103600c060040870003600c06004180c8e47000120d80301801061337000368f403018010600870003690c0301801060087
  | 7, 6, 2 => 0x31440106032020507001970483600c0600418700003018190c8581f40870015600c06220180e008700003018010612e1f40870003600c06064184000870000330006004bf0c80870003600cfd004321601c70000f00c06014010600870003600c061e0181207070003600c016f8320b0087000362ac23004180c82270000f00c060044b0600870003600c060043b190087000df0d803018010b80870003600c0606418148087
  | 7, 6, 3 => 0x3018010603291a457000ab01801060321f42270003601801060329100870000003c030180102025600036018781e4180c84870000330006004320202570003620c060043216008700003044060042e1600870003600c061e01819048700036018190f0180c80870003600c01090380b00870003600c33004180c80870003600c060041808070700036004180b01544c08700003018010612f1f40870001200c060e401060327
  | 7, 6, 4 => 0x120d803018190903270000301801062491f408700036018011e432160087000810180106032054087000360181d004321600870000301801224321f40870003600c06004181902070003643821004180e00870003601801061710540870003600d10194240c80870003601890060320540870003600c06064400c8087000120d803670060043270003600e48004240c808700036084010603291c0870003600c06004800c8207
  | 7, 6, 5 => 0x16500c06004180c8087000120d803018010610170003620c01060320b00870003600c060041893008700003044010602e0b00870003600cca060320201c70003611003018900600870003600c32160140b00870003600c060041892c0870003600c010c82c020ff70d80304406064320202580003600c51004180c85070003600c060f8dd0c80870003600c7e0641802070700003064180c82c1f40870003600c060064a060087
  | 7, 6, 6 => 0x36438211b0180c80870003603c03018010600870022703c03018010600870003600d10004240e0087001a30483600c060043270003600c7e064181900870010e03c03018010600870003606c06004180e008700003018010603293c087000120d803018a20603270003600c01200320b00870008111003018010600870003600c060642e0202570000304406004320c42570000393801090321f40870003600c06934180c8087
  | 7, 6, 7 => 0x3694403018010600870000330023004180c80870003600c012b92e0b00870003600c06004180c8207000120d803018180e0147000120d88b00c060041870003600c47004240c808700036018180501502070700003018012b8321f40870003600479060320b00870003600c06006500c8087000ba00c06004181f40870013b03c03018010600870003607401060320b00870003600c2106418190087000df0483600c06004327
  | 7, 6, 8 => 0x3600c060643213c0870003600c06004245c40870003600c0625c180e00870003600c06240240c8087000361100301801060c670015100c51064180c80870003600c010603294e5270000f00c06004e506008700036004321602c0540870003600c060e8321600870000f00c0600419060087000120d8036c006004187000360181819014054087000120d8033f806004187000be0483600c010c82c70003600cfd00418070607
  | 7, 6, 9 => 0x3600c060c0180e00870003600c06064181b40870003600c06005431600870003611003004580b00870011500c06004c30e00870003600c06060db0500870003600d061d0320b00870003600c06064180204570003600e56004180c80870003600c01060320b00870003600c0632832160087000120d803018010612070008100c06004240c80870003600c06004180ca5570003600c06006540c80870003600c010e02c020257
  | 7, 6, 10 => 0x36018180c814054087000000d803064241900860003600c0600418020a57000120d803018190c82570d803018010bc320201c80000301801128400c80870003600e59004180c80870003600c3a060320b008700036018010c8159600870015600c062201846c087000360d006064180c8087000361dc0301832050087000120d806004180e01570000f00c06004180201c70025700c06004180c808700003018010bc321f4087
  | 7, 6, 11 => 0x3608401060320202070003600c060042e020ff70025c00c06004180c8087001440d80301818050087000121100f00c060041870003600c01061430b008700003018190602e1f40870003600c06090140207070003696c03018010c82570003600cca060320b00870015100c51004180c85070d803084010602e0201c80000f00c0600418090087001c00d803968010603270003600cfd004180b81c7001150d80301801104087
  | 7, 6, 12 => 0x3600c06004180225e70003600c06064180c85070003600c97064180c80870003600c010c82c9740870003600c060906405008700003018010e0581f40870015600c06220321600870003600c06004800b80870003601801060db0540870015103c03018010600870003600c060054a1600870003600c42060320500870003611003018180500870003620c06004180b80870003600c06004a60600870003600c060b858050087
  | 7, 6, 13 => 0x3600c06004400e00870000301a63004180c80870003600c060f8180e00870000398806004180c80870001101801060dd0b80870000301801208321f40870003600c061b0181480870003600c06984010600870003600c06880180c808700036018011e4180b80870000301839004890c808700003018010607d0226070003600c06004182a0087000360181d004180b8087000361dc06004320540870003600c0697c32020257
  | 7, 6, 14 => 0x3699c03018010600870003600c06005710202570003601801090150207070000301a66220180c80870003600c010614a0b00870003600c060c8140c4257000120d806004180551370003600c0624032020257000361dc4400c060040870003600e65004180c8087000120d803018019903270000301801060aa1f40870003643821004321600870003600c180b8140b00870003600c17018010600870003643821004180c8207
  | 7, 6, 15 => 0x361100600418054087001f000c06004180c8087000365d803018010600870023200c51004180c8087000362ac060041840422700036018010b8580540870008100c06004320202570003600c19060329a00870003600c06004f21600870003600c061d4740c80870003600c51004320203f700003004180e02c1f4087001440d80600418054087000be0483600c060042e70015600c88060320b0087000120d80301801090387
  | 7, 7, 0 => 0x3018010626c1f40870d8030440600432020cd800003018010626b1f40870003600c06004183b00870000f00c06004180b00870003606c06004321600870003604406288180c80870003601801090640540870003600c06090320500870003642006004320202570003600c06004189a8087000362ac06288180c82270003600c062887b0c80870003610801060320540870003611003018b60600870003600c0600669060087
  | 7, 7, 1 => 0x3600c06004189cc087000120d803018010c8ff70000301a72004180c80870003600c06004189c40870003611003108010600870000301801060329c00870003600c7e064183c8087000030184a064180c80870003600c970602c0207070001200c06064180c87d70003600e6f018010c8087000be00c06004321f40870003600c06004189b80870026d03c03018010600870003600c06418740b8087000360187906032020487
  | 7, 7, 2 => 0x120d803018012003270003600c1d004180c81c70003600c0605008094707000361300612c180e00870003600c060042436c08700003018019d8329d408700036004180b82c0540870003600c060e8180b80870003600c01104180b00870003600c01060f20b00870000f00c0600418020257000120d883018010603270003608c01060320202270001200c11018010602e7000120d80301832160147000039d006004180c8087
  | 7, 7, 3 => 0x3600c0625c321600870003600c06190140202570003600c06004823a40870015100c51004180e0087000120d80600479060327000365f803018010c80870003600c06004185500870003600c060043221c2570003600c06328180b8087000120d806074010603270003606c01060320b00870003611003018012f00870003600c97060640b00870000301801128189dc0870000000c39004180c81c600036018010c8150c4257
  | 7, 7, 4 => 0x120d806004321601570000f00c06004180204570003600c060c032160087001150d8030183e0c80870003600c060049a0207070003600c0611c01060087001440d803018010900870000f00d10018010600870003600c19060320c41c70003600c0606032050567000120d803060320502c70003611003018010c42570003600c06004189e00870003600c060043813c087000360180109032054087000360d006138180c8087
  | 7, 7, 5 => 0x3600e7b004180c80870003600c06004189e80870000f00c06064180c8087001440483600c060045870000301801061711f40870003600c062fc32050087000120d803018010e02570003600c06004320227970003601801054080947070000301890060321f40870008101821004180c80870003600c06364320500870003600c42004240c8087000360d006004180e00870003611003018010900870003600c0600418564087
  | 7, 7, 6 => 0x11500c0130c320b00870000f00c06004880600870003600c01584180b00870003600c06004521600870003600c06004181482070003600c06004180ca7e7000120d84400c06004587000120d803019061d0327000120d803018010603270003600c069f4180c80870003600c06004189f008700036018d60603205408700003018010ca461f42570003600c0600464268087000110180106032020f170003600c97060320b0087
  | 7, 7, 7 => 0x3600c010c9fc0b00870003611003018d60600870028000c06004180c8087000360180106032054567000120d801060320b0157000120d8030183a0603270003600c19060080707070003600c010902e0b0087000369fc06004180c80870011400c06004180c47070003600c30060320b00870003601801190150202570000304451004240c80870015600c06220180b80870003600c060041857c0870003600c060c814020257
  | 7, 7, 8 => 0x3600c06004db020257000120d803018ca0603270003643821004180b80870011400c06004181903170003600c06004180e05070003600c06064320203f70003600c0606014021b970003600c06a08010600870003600c0600418a04087001440483600c010602c70003637806374320500870003600c061e0400c8487000364fc03018190600870003600c06005001600870003600c06004181144870003600e4100418190087
  | 7, 7, 9 => 0x3600c060f83216008700036018012fc3205408700036a1406004180c80870003600c01060520b00870003601801364320540870003600c42004180c85670003600c010c82c022017000120d8030180106143700003018180507d020707000361100301801060567000120d84400c010602c70003600e84004240c80870003600e00060320b00870003600c06004188e80870003600c06004180ca8370003600c19060640201c7
  | 7, 7, 10 => 0x3600c06004180ca8b70004c03c03018010600870003600c060641844c08700003004321602c1f40870003611003018013640870003600c060068a02025700036018010c8150202570000301818190141f40870010c0d8ab018010603270003600c19060241900870003600c33005120c80870003600c01061000b00870003600c0600418a240870003600e88018010600870003600c0106032a1c0870003600c06066860c8087
  | 7, 7, 11 => 0x3600c3e060320b00870003600c2306032050087000360d033004180c80870003600c06004220947070003600c06358240c80870003600c06118320500870000304406004184cc087001440d803018010202570003600c06240183a40870003601a8e060320540870003600c0600418a340870003600d10004240b80870003600c060068c0c8087000363781b018010c80870003611003018012fc0870003606c06004180b8087
  | 7, 7, 12 => 0x120d803018010614a70003600dff004180c81c70003600c19060320201c70003600c42004320202570003600e9001801060087000360180106015021b970003600c06064580207070003600c01100320b00870011400c06004180c83170003611003018010202570003600c0639432050257000000b40f00c060040860028f04406004180c8087001510d803064181900870003600c33064180c8087000120d803018180b8147
  | 7, 7, 13 => 0x360d0060043b0c80870003637844018013740870003600c06004184700870003600c06004240c8567000120d803004240c82c70003600e0e060320b0087000362ac06004180887070000301801128180e00870003600cfd004890c81c70000000c33004180c83160001200c06004180e07d70003682803004180b00870003674021004180c808700012558030188806032700006004180547d020707000361100311c19060087
  | 7, 7, 14 => 0x120d90e084010603270003600c0606032a4c4870000301801a48180c80870003600c060641846c0870003600c010b82c0202570000600418190151f40870011904406060320500870003600c0625c180b80870003600c060048902070700003018180c8141f40870003600c06060381880870003600c060643b0c80870003600e91004180c80870003600c0606464160087000361300612c321600870003600c065dc180c8087
  | 7, 7, 15 => 0x34f051004180c8087000120d80301801060f270003600c06138180e008700036a5403018010603270003600e94004180c808700003018010603287c0870003600c060c0180b80870003601801118320540870019d0d803018010600870015100c51004321600870011500c06004c30b80870003600d73004180c81c70003600c06194180e00870003600c190602c0207070003600c184b8140b0087000362ac0600418190227
  | 7, 8, 0 => 0x3600c06004180c8a770003600c06004580204570022d00c51004180c80870003600e97004240c80870003600c19060640b0087000361304b060320b00870003603c03018190600870003600c21004180c82070003600c0600432a580870000301801060db1f4087000360180139432054257000120d806004180b8157000120d803018011041870003608c0106032054087000360181d004890c80870003600c0600489190087
  | 7, 8, 1 => 0x361100308c010600870003600c06004ae020707000360d006004321600870003600c06064180c8207000120d803440010903270003600d10004241a8087000361100301801118087001191dc11018010c80870003600c4906032050087000030181850c141f4087000120d81b018010603270003600c06a64180c80870007700c06004321f40870003600c060046d1600870003601801062980540870003600c060643216c087
  | 7, 8, 2 => 0xbe0d80301801a7c32700003018010907d02070700036004184b82c0540870000301a9e06032a74087000362ac06004180c82270003600c010c84f0b00870003600c01878320b00870029c04406004180c80870003600c0600424021b9700006004180c8151f40870003600c51090320500870003600c0600418a6c0870003611003018013942570003600c06064321600870003600c1906032a680870003600c06004184b8087
  | 7, 8, 3 => 0x360d001060320b00870003600cae0c8140b00870003600ea2060320b00870000310801060321f40870011911011018010600870004400c06004181f4087000362ac060e8180c82270003600c010606d0b008700003018010b8581f40870003600c010602c0204570003600c06358320202570003600c06004ae1900870003600c011241836c0870014400c06004181f4087000030180130c32a840870003600ea0004180c8087
  | 7, 8, 4 => 0x3600c19060320225270013f03c0301801060087000360044906032054087000060041850c151f40870003600c06004400b80870000f00c06a8c010600870003600c060f8180b80870003600c06004321582570003601801060322b0087000120d803004320b0257000033000600418020707000120d803018970603270000301801090641f40870003600c061b0180e00870003600c06060e90500870003600c19060320b0087
  | 7, 8, 5 => 0x120d803018010902e70003600c23004240c8087000120d803018300603270000301801060320240870003600e24004180c81c70003611003018530600870004c00c06128180c808700012454030180130c327000120d803018015841870003600c060042f0207070003600e4e004240c8087000000d81d004180c81c60003600c06004181407a70003600c060043216050700036018180c8550540870003600c06004380203f7
  | 7, 8, 6 => 0x3600c0606133050087000360180106032aa02270003600c06004ae0c80870003611003018181540870003600c0600418a9c08700036110030044906008700003018010c87d0c42570003600c23004180c8227002a603c03018010600870003600ea5004180c80870003600c06004183140870000330006004181900870003600c06328890c808700003004180b82c1f4087000361440109032054087000031440106032a90087
  | 7, 8, 7 => 0x3600c010912e0b00870000000c51004180c85060003600c06358460c80870011904406004240c80870003601801060e90540870003601925004180540870000301878128180c84870000301801090321f408700036004ae0c82c054087000120d803018010605270003600c01060320b0507000361100314401090087001190180106032214087000360180106032aa40870003600c33138180c80870003600c060042f190087
  | 7, 8, 8 => 0x360180106032aac0870003620c06004820c80870003600c060048202070700003018011f4080947070003600c0106032aa80870000003c03018010600860000330006004180c80870000301839060320500870000301801128321600870003600c0600408095b970003611003004ae0b00870001200c06004321607d7000361300612c180b8087000120d803018010610070003600c33004180e00870003600c061383b0c8087
  | 7, 8, 9 => 0x33000600418ab80870003600c060042e13c0870003600c06090321540870d803044060041802045800003300060e8180c8087000120d803018011003270003600c01124240c80870000301801091431f40870003601aad004180c8087000120d8030183e06032700036018010613305408700003018d6060321f40870003600c060c8581880870015100c51004180b80870003600c060043b0e0087002ac0d80301801060327
  | 7, 8, 10 => 0x2b200c01060326280870003600c0613832160087000030044a060320b00870000301801060321f45670003600c51004322680870001200c01060320b07d70003600c0600432ac40870003600c23004bf0c80870003600c060048219008700003018011907d020257000361100606418054087001c00d803064180c80870000301801062b01f40870003600c06194321600870003600c06004180caaf700036110033ac01060087
  | 7, 8, 11 => 0x60e40106032054087000120d80301819060707000be0d803018010207070003670c03018010600870002d03c03018010600870003600c180c8620b0087000120d803018010b82570003600c23004320202570003600c0600418022b570003600c0606101050087000360d006004180b80870003600eb4004180c80870000f00c06004c406008700192110030180106008700003018010607dacc0870003600c061e0180e0487
  | 7, 8, 12 => 0x3622c03018180500870003600c06006b80c80870000f00c06004321600870000f00dad018010600870003600c060041815ab77000df0d8030183205008700003018b4004180c808700003018012fc321f40870003600c65060320b00870003600c06004243a40870003600c06494010900870003600c06004180e0207002b604406004180c80870000301801364321f40870000f00c06004180204870d80301801060322541c8
  | 7, 8, 13 => 0x3600c014b82c0202570003600c0625c184b8087002bc0d803018010603270000301851004320c425700119044060043202025700003018010c87d020257000120d80301819060647000120d84c0184b0603270004400c060e401060087000be0d803018011900870003600c06006bb0c80870003606c06004740c80870003600eba004180c80870003600eb9004180c80870003600c06004180226070003600c4e060320b0087
  | 7, 8, 14 => 0x3600c061b0321600870003600c0600418021a670000301801060322e00870003600c06af4240c8087000de01801374321f40870001254403144010603270003600c061b0180c82070003600c06004244cc08700011018010602e0202270003600cfe018180500870003600c06004180b85070003600c7e064180e00870003600c06004180240870003600c06004182a8087000361100301801114257000360181909032054087
  | 7, 8, 15 => 0xdf0d80600432054087000120d803018010604570003600c06061200500870003600c061e02f0c80870003600c330043b0c80870003611003018190900870003600c0600418b0008700036018a2060320540870000f00c01060320b00870000301801afc321f4087000120d803018010c84f70000301801af8180c831700003018010607d021b97000364fc03018011600870003600c0611c19060087000360180106101054087
  | 7, 9, 0 => 0x3600c06064181a808700036018180e014054087000120d834018010603270003620c06240180c80870003622c06004180540870003600c06064182100870003600c06004189b0087000360d006004182100870003600c06240180207070003600c06004189ac0870003600c0618c320202570003600c060c8550202570003600c0112432020257000030180150c7d020257000120d803018010606d70003600c061a401060087
  | 7, 9, 1 => 0xd821004180c82060003600c060045844c087000364a421004180c8087000120d80301801062c27000df0d84400c060040870000000c1701801060086000361dc03018860c8087000364fc03004180b00870000301839004240c80870003600c6c060320b00870008100c0600418020707000039380106032b040870003611003018a2060087000120d80301819060327000be0d803018010c80870003600c06005ae0c8087
  | 7, 9, 2 => 0x17a00c06004181f40870004403c03018180500870000301801128180b80870008100c06004181900870000301801394321f42570000f00c06004183440870001200c06004180b87d70000308c01060321f40870003601ac5060320540870000301801118321f4087000363f806004180540870003600c06240181900870003600c010c82c0203f70003600c01062c40b00870008100c06004800c80870003600c0600418b0c087
  | 7, 9, 3 => 0x3600c06004894000870003600c010602c44c0870003600c0606432268087002cb96c0301801060327000110180106032b280870003600c060602e1880870003601801061200540870003600c0600418b240870003600c06004e90202570003600c06b20180c80870003600c0649401020257000000d80311c010900860003600c33004321600870003600c0600418b1c0870003600c0600418b180870003600c0625cae0c8087
  | 7, 9, 4 => 0x36110f8018010600870003600c06b40180c80870003600c011602c0207070003600c0600533020257000be0483600c067683270003600c0106032b3c0870003600c060051b1600870003600c06138180b808700003004184b82c1f408700036018190c8150202570003600c06288240c8087000360183a06032020227000360180106032b3acd70003600c06004244040870003600c06194180b8087000120d80301acc060327
  | 7, 9, 5 => 0x3600c0600432918257000030184a060320204870003600c0109032388087
  | 8, 0, 0 => 0x361300301801090320220000d93f00c11018010600880015100c06004180c87d0220000d80301801060320211880003600cfe01801060320220000d80301801060326c8088000362ac0301801060081c20004543600c06004180e00880003600c0600676060320220000d80600418b48320540880003600c06b4401060320220000d80301801060329180880000301801060240c87d0220000d80304406004180e00880003600c01060320502c0220000008100c06004180c8087
  | 8, 0, 1 => 0x3600c060e401060320220000d8de00c06064180c808800036b5003018010c8080960000d80301801b4c320202580003600c0672c19060320220000003600c010c8580b00870003600c061e001060081c20000003600c06060640500870003600c061e0181d0320220004543600c060059e0c80880003600c0614401060320220000d8ab00c06004181900880003600d10018010c8080960000d80301851004184140880003600c06a8c180c8140220000003600c0606014020707
  | 8, 0, 2 => 0x362ac0301801060320220000d80301801060dd0b8088000000483600c06004180e1c000003601801060150207070003600c06004180e0580220000d80301801b58180c80880003600c7e01801060081c200000c06004180c82c1f40880003600c06b5401060320220000d8061e0011e4180c80880004403c0301801060320220000d80301801870180c80880003600c06064180c80808a0000d80301878004181900880003600c06004180c98a0220000d8030180122032020258
  | 8, 0, 3 => 0x3600c06004180b8140220000d84400c06a8c01060088000000d8060041819015021c005443600c06004183a40880003600c7e01801060640220000d803b6006004180c8088000000d803018180c814021c000d8ab00c060e8180c80880000301801060321f4080960000d806004180c8156b0088001140d803018010602e0220000d80301821004180207080026d00c06004180c87d0220000d8de00c06004dd0c80880003600c0600418b5c320220000d806a8c0106032054088
  | 8, 0, 4 => 0x36b700301801060320220000d8031f806004180c80880003600c01678180c82c0220000d80301adb004180c8088000be0d80301801060320220005440301851004180c80880003600c06004180caa8022000000361dc03018010c80870000344006004180c87d022000b683600c06004180c80880003613003018010c808096000a983611003018010600880003600c061e001060320220000d80301801678321600880003600c0600418b64320220000d8030182100418190088
  | 8, 0, 5 => 0x301801220180c87d0220000003600c060042e160087000124503600c06004180ca0004640304406004180c80880003600c06004180cadd0220004503600c0600418210088000120d80301801060dd0ca000001440d803018010600870003600c06a8c01090320220000d8036b40606032050088000000d80301801090081c1c000d80304406004321600880003600c0608401060320220000d8033f406004180e00880003600c0600418020311c2000000360180106032054087
  | 8, 0, 6 => 0x3600c06004e5061200220000d9ad0180106032054088000000d803018010c831095c000d84400c06004c4060088000000d803004180b82c021c000d806004180c8150204880003600c06004180c8083c60000d80304401060320b0088000120d80301801060320520000d8030180106032022de8000000d8030180109064021c004543600c06004321600880003600c06004180ca260220000003600c42004180c80870003600c0600418190080c6000000361100301801060087
  | 8, 0, 7 => 0xd84c00c06004180c8080724000d84400dad01801060088000363780301801060380220000003600c06004240c80870003600ee101801060320220000d8030180112c180207080003600c06004180c808b820001300301801060321f4088000361100301801060081220000d80301801060320203180003601963004180c8150220000d8030180106032b7c088000361100f00c06004180220000d80301897004180c80880003600c06004180cace0220004543600c01060320b0088
  | 8, 0, 8 => 0x3600c06064180c8150220000d80301801061430c80880003611003004180c82c0220000d80301a5a004180c80880003600c06004180cae30220000003600c06358180c80870003600c06a8c010c8080960000003600c06004080947070003600cfd004180c8080720000d80301801060329a00880003600c060044b06064022000000120d803018010c85870003600c06b8801060320220005583600c06064180c80880003600c06004180e00808a0000d84400c0600432160088
  | 8, 0, 9 => 0x3600c11018010602e0220000d90e00c06004180207080003600c06064180c87d0220000d8030180161c321600880003600dad01801090320220000d8030180161c3216c0880028f0d80301801060320220000d8030180106032b90088000000d8030180106032159c005b43600c06004180c8088000000483600c01060320b1c000d803004180c8580b00880003600c06004240c8081220000d80301801570180c8088000000d8030180119008095c000d8031f806004183c8088
  | 8, 0, 10 => 0x120da5b00c06004180ca0004543637803018010c8088001150d803018010602e0220000003600c06004320202570003600dad018d6060320220000d90e00c06004181900880003600cfd018010c8580220000d80301801060320c41c8000361100301801060d10220004643600c0606032050088000be0483600c06004320220000d80301819060c30c8088000000d803018012fc32021c000d90e00c06004800c80880003600c06004180ca530220000003600c06004d90c8087
  | 8, 0, 11 => 0x3600c06004e5060640220000d80301801064181900880000301aa3004180c87d02200000003018010607d0207070003600cfd004180c82c0220000d80301801b9c180c80880003600c0649c01060320220000003600c0600418021b97000000d8de0180137432021c000483600c060059e0603280003600c06004e5060081c20000d8030180106418020708000360440600418374320220000dae600c06004180c80880003600c01061870c82c0220000d80301801062e50c8088
  | 8, 0, 12 => 0x3600eea01801060320220000d93b00c06004180c80880003600c06004180c808ba60000d803018010c808120258002060483600c06004180ca0000000301801060641f40870003600c06004180caa10220000da2700c06004180c8088000364380301801060320220000d80301801ba0180c80880029c0d80301801060320220004643601801060320540880003600c06004180201c1c20000d87700c06004180c80880003600c0600441060320220000d9d70180106032054088
  | 8, 0, 13 => 0x124543600c06004180ca0000d803018010c8580202280003600c06418180c814022000b2c3600c06004180c8088000000d8030180139432095c000d80301878004400c8088000000483600c06004180b9c000003600c23004180c80870003637803018010c8580220000d803018010602e160088000000d8030180111832021c000d80301801060240207080003600dad018010c8080960004643611003018010600880003600c0600418190080720000483600c1101801060328
  | 8, 0, 14 => 0x3600cf801801060320220000d80301801060320201c8000000d803004184b82c021c000d80301801584180c80880003637803004180c82c0220005443600c06004181900880003600c060cc01060320220000011904406004180c8087001580d80301801060320220000000301801060321f40870003600c0614419060320220005443620c06004180c8088001510d80301801060081c20000d80301801394180c8088001560d80301801060380220000d8030180106024190088
  | 8, 0, 15 => 0x362ac0301819060320220000003600c01124180c8087001560d80301888060320220000000301801061431f40870003600c06b5419060320220000d8064180106032054088001440483600c06004180ca0000d8ab00c06004181b40880003600dad01801118320220000483600e0501801060328001190d80301801090320220000d803004180c82c0202280003600c06bac01090320220000d84400c0611c010600880003600c06004180e0150220000d80301801060320c4258
  | 8, 1, 0 => 0x3600c0600418020251c20000d8030180106032a4c088001510d80301801060320220000d80301801060c30e00880000301801060321f4081220000d84400c0641801060088000000d8031440109032021c000483600c06004180c85880000301801220180c8080c60000483600c060056c0603280003600c06bb001060320220000d8033f406004180b80880003600c06004180b0081c20000003600c0606032154087000120d84400c06004180ca0000d80301801060381f4088
  | 8, 1, 1 => 0x3600eee01801060320220000d8030180106032021e580003600c0600418055130220000d8030180106064020258000365004400c06004180220000003600c0649401060087000000d803004ae0c82c021c000d8030180106032a680880000301801060321f5210220000d80301878064180c80880003600eed01801060320220000d80301801060740e0088000120d803018180c8140220000d80301801060640b00880003600c06004180c9ef02200000dad01801060321f4088
  | 8, 1, 2 => 0x120d8033f406004180ca0000d8030180106032022528000120d806004180c8150220000d8de00c06004180b80880003600d1001801060640220004643600c06004320202580003600c06004180c82c0220000d80301821064180c8088001560d803018010611b0220000d80301906004240c8088000000d806064180c815021c000d8031f806064180c80880003600c06004180c8620220000483600c060041861c32800036ad80301801060320220000d8034400600418020708
  | 8, 1, 3 => 0x3600c0600479060320220004543600c06004c30c8088001560d803018010c8580220000d8030181d004180c80880003600c06004180c9de022000048361100301801060088002f10d80301801060320220000d803018010c858bc00880003611003018010611c022000510120d803018010600880003600c0600488060081c20000d803bbc06004180c80880003600c8301801060320220008b43600c06004240c80880003600c06004180b80808a000000361100301819060087
  | 8, 1, 4 => 0x3018780044a060320220005583600c01060320b00880003600c0699801060320220000d90e00c06004181480880003600c0600432160150220000d80301819060320203180003600c06004180c8081160004543600c06004740c80880003600d1001801060320220000d80353806004180c80880003600c0614401060380220000d80301801408180c80880003600c06006f309032022000bc83600c06004180c80880003600c0600488060640220000000301839004180c8087
  | 8, 1, 5 => 0x362ac0301801060380220000d803018010c8581f4088000000d803018a206032021c000d8030180106032b280880003600c06b8819060320220000483600c06004240c8088000120d8de00c06004180ca0000d803018180c814bdc088000000d8030180106101021c000dad400c06004180c80880003600ef6018010c8080960000d80301801062d30c80880003600ef501801060320220000d80301af4004180c8088000361300301801060081c20000003600c06064240c8087
  | 8, 1, 6 => 0x3600c01060c30c82c0220000d806004180c8155880880003600c06be401060320220000d80301878004180e0088000000d8033f80600418021c000d803004180c82c1f40880003600ef801801060320220000003600c0606038050087000000d88b00c0600418021c004640301801060321f40880003600c01060320b015022000000df0d803018010c8087001c00d80301801060320220000483600c06004180c8228000361300301801060640220000d8030190600432020258
  | 8, 1, 7 => 0x1560d803018010602e0220000d8060054c060320540880003600c067fc01060320220000dae600c06064180c8088000000d803018190c808095c00bf43600c06004180c80880003600c5100418090320220000d80301821004180e00880003600c01060740c82c0220000003601801060380540870003600c7e0180106038022000bf03600c06004180c80880003600c06004180cafb0220000d84c00c06004180c80880003600c06be801060320220000d80314401060320201c8
  | 8, 1, 8 => 0x1190d80301801061330220000d80301973004180c80880003600c06004180b8150220000d90e00c06064180c80880003600c06144010c8580220000d80301801062d20c8088000364380308401060320220004503600c06060320500880003600c012b8180c82c02200000c0641801060321f40880003600c06060dd0c8140220000d8033f406004890c80880003600c0625c180c82c0220000004403c0301801060087001510d80314401060320220000483600c0600432020258
  | 8, 1, 9 => 0x3600c21004180c8080720000d84400c0600418374088000000d8033f40106032071c000d8ab00c06004321600880003600c060041830c2e0220000d80301819394180c80880003600c51004180c82c0220004503601801060320540880003601801060dd0c8150220000d803018010602e1f4088000361300301878060320220000003600c06004240e0087000000d8060041805513021c000d80301801060380203180003600c1b01801060320220000d8030180106032020508
  | 8, 1, 10 => 0x3600c06004180c9ac0220000d803004180c82c628088000364fc0301801060320220000d80301801bf8240c8088000000d8830180106032021c000d80301819060320201c80000000c11018010602e021c000003600c060c8580500870003600c06004181d02e0220000003600c0600432020ff70000000c06064180c87d021c00049560d80301801060328001140d84400c06004180220000d8110180106032020228000360180106032050150220000d80301a41004180c8088
  | 8, 1, 11 => 0x3600c060044b060380220000d80301aff004180c8088000000d8060047906032021c000d80389006004180c80880003600c060641809032022000a983600c06004180c8088000000d8060740106032021c000d8030187800432160088000120d80301801060320560000d8ab00c01060320b00880004d0d80301801060320220000d8030180106032634088000000d8030180120032021c000480301801060321f4088000361100301801060140220000d8030180106032718088
  | 8, 1, 12 => 0x120d80301801060c30ca0000003600c06004380202570003600c78004180c82c0220000d80301821004321600880003600c0600418020481c200000036018010c8580540870003600c7e018010c8580220000d80301801128180c8088001140d80301801090320220000d80301801490180c8088001510d80301819060320220000483600c06004180c87d8000002f8120d803018010c9c00c003600c06004180c80880005d0d80301801060320220000003600c180c8140b0087
  | 8, 1, 13 => 0x1510d80301801060321420000d8030199e060320500880000301801060321f4089160000d80308401060320b00880003600c06004184d43202200000036004180c82c054087000000d8030183a06032021c000d80301851004180b80880003600c7e004180c82c0220000d91700c06004180c8088000120d80301801060740ca0000db0100c06004180c80880003600c060041819008122000000361100301801160087000000d803019061d032021c000d8030180109032050088
  | 8, 1, 14 => 0x362ac03018010602e0220000db0300c06004180c80880003600c06064180c8080960000d806004180c8157580880003600c0600432160080c60000d803018180c8140230280003603c0301801060320220000d80301801060324580880026d0d80301819060320220000003600c060041850c087000000d84400c010602c021c000d80301819060320b0088000364380301801060380220000003600c06328180c80870003600c06004180203119a0000d803018010603291c088
  | 8, 1, 15 => 0x3600c06004180c808c1a0000d803004180c82c0203180003600c97004180c82c0220000d80301801060328e4088000000d803018180b814021c000d80301801060324840880003600c06c1401060320220004503600c06004320202580003601801678180c8150220000d80301801394180e00880003600f0401801060320220000d84c00c0612c180c80880003600c0600419060380220000d90e00c061b0180c80880003600c0658c01060320220000d8030440606032050088
  | 8, 2, 0 => 0x3600c0600432162e40220000003643821004180c80870003600f0801801060320220000d87700c11018010c80880003600c061e0010602e0220000d80301801060380201c80003600c06c1c01060320220000483600c0614401060328000361100301801678180220000003600c01090320b00870003600c0600432050080960000000301801060381f4087001150d803018180c8140220008c83600c06004180c808800000558030188806032021c000d80344006064180c8088
  | 8, 2, 1 => 0x1510d80301801060380220000003606c06004180c8087000364684400c0600418022000048362ac03018010603280003600c06060320530a022000454360180106032054088000361100304406004180220000d80301801063090c80880003600c06084010602e02200000036018010602e054087000000d8030180110418021c000d8031f806004180b80880003600c060044b0c8580220000d80301801060240e00880003600c3401801060320220000d8110180106032054088
  | 8, 2, 2 => 0x3600c06004180c8080820004543600c42004180c80880003600c0112c180c82c022000454361100301801060088000000483600c0606032051c000d803c3006004180c80880003600c0606032160140220000d8030180106032020ff80003600c0690801060320220000d80301801678240c808800036c2c0301801090320220000003600d10004240c80870003611003018180c8140220000d8030187806032020488001190d80301801060081c20000d803018010c8080703f8
  | 8, 2, 3 => 0x30e0d80301801060320220000d80304406004240c80880000301801060320507d0220000003600c010c82c020257000000d8030189706032021c000d80301801061f40c8088000120d803018010629f0ca0000d8030180106032214088000120d80301878004180ca0000d84c00c06064180c80880011400c06004180c87d0220000d803004180ca530b00880030d0d803018010603202200000c0600418374321f40880003600c01064180c8080720004643600c0600418190088
  | 8, 2, 4 => 0x3600dd70180106032022000000120d806004180c81570003600c06bac01060320220000483600c7e01801060328000360180106032160150220000003600c06004240b80870003600c06061870c8140220000003600c060c0180c8087000be0483600c06004180ca0000011500c06004c30c80870003600c06004180e02c0220000003600c06005610600870003643803018010c8580220000d803018010602e020318000364380301801060320820000d8440180106032054088
  | 8, 2, 5 => 0x3600c06c4001060320220000d90e00c01060320b00880003600c06005ba060320220000d803019060041802070800000048361100301801061c000d8033f4060603205008800036110030180106058022000001440483600c060041870003600d1001865060320220004543600c06004240c80880003600c06004180e0080960000d80392006004180c8088001190d80301801060320220000483600c06084010603280003600c06004180cb0f0220000d803019a9004180c8088
  | 8, 2, 6 => 0x3600c01394180c82c0220004543600c06004180c8568000000d8030183e06032021c000d80300419060320b00880003600c0611c01060320220000d803018010c8580201c80003601801060320554b0220000d8060041861c320540880003600c06418010606402200000003018010c8581f40870003624c0301801060320220000d80344006004180e00880003600c060059e0c80809600000e4e01801060321f40880003600c06004e50c8580220000d8030180106432160088
  | 8, 2, 7 => 0x3637803018180c8140220000003600c060042e0202570003600c0641801060320220000d84400cfd018010600880003600c01060320b0080720000d80304406004320202580003600ef601801060320220000d80301801220180e00880000000c01060320b07d021c00000120d80301801090327000363f406004180c8150220000483600c06004180c8318000361100301801061870220000d8030180112c180b8088000000d8030180110032021c000d84400c06004240c8088
  | 8, 2, 8 => 0x3600c060042461c320220000d94000c06004180c8088000000d8030181906064021c00000361300612c180c8087000120d80301a5a004180ca0000483600c06004180207080022d0d80301801060320220000d80300418090320b0088003120d80301801060320220004543600c06004320202580003600c06060320500808a0000d8034f006004180c80880003600c06a8c19060320220000003600c060641802070700036c440301801060320220005443600c0600432160088
  | 8, 2, 9 => 0x365a00301801060320220000d8033f406004240c80880003600c06004180201c1820000d80371006004180c80880003637806004180c8150220000003600c060043213c087000120d8030180112c180ca0000d80301801bcc180c808800000544031440106032021c0000c060059e060321f40880003643803018010602e0220000483600c0600418190088000361300301801060380220000d803c4c06004180c8088001510d803004180c82c0220005b4120d80301801060328
  | 8, 2, 10 => 0x3600c06004180c91c0220000d80301801394180b80880003611003018010600808a000000120d803018010c82570003600c06004190602e0220000d81101821004180c8088000000d8030181906032021c000d8de1100301801060088000000d8340180106032021c3600c1101801064180c80890003611003018010c8080960009b43600c06004321600880003600c06c5001060320220000003600c06004180204570003600c06004321602c0220000d806004180c815020228
  | 8, 2, 11 => 0x3600c01060320b0080960000db1700c06004180c80880011500c06004180c87d0220000d80301801060320231680003600c01060320b00894a0000d803018010602e0201c80026d0d803004180c82c0220000d9d000c06004180c80880000000c06004180b87d021c002ac0330006004180c80880d80304406004180c8080724000d84c00c06220180c8088003150d80301801060320220000483600c06004180c80880003600c06004180caa402200000c1101801060321f4088
  | 8, 2, 12 => 0x3190d80301801060320220005443600c06004180b80880003600c06004880c8580220000d80344001060320b0088002b20d80301801060320220000d80301801090320202280003600c06004184b8320220000d8036b406064180c80880d80301801060320203108a4000d8de00c06004240c80880003600c06004180902e0220000d8030180161c32020258000120d90e00c06004180ca0000003600c06004180c85070003600c0600718060320220000d8034400600432160088
  | 8, 2, 13 => 0x120d80301801060320720000d80300488060320b00880031b0d80301801060320220000000301801128180c80870003600c0610801060320220005583600c0606032050088000000480301801060321f5c000d803c6806004180c80880000301801060321607d0220000d80301801060320224580011400c06004180c8080c60001100301801060321f4088000120d80301801394180ca0000483600c0600419060328002cb0483600c06004180ca0000d8033f40600432020258
  | 8, 2, 14 => 0x3637803018010c8080960000d803018010602e0202580000301801061870c87d0220000d8030180106032021998000000d8030184e06032021c000d80301801c70180c80880003600c06004180b82c0220000483600c06004180903280000301801060321f69d0220004503600c06004180c83180003600c0606032050150220000d84c00c0600432160088000030440614401060320220000003600c06194180c808700036018010603205408b360000003600c0606032188087
  | 8, 2, 15 => 0x3600d10018010602e0220000db1e00c06004180c8088001140d80301801060081c20000d8ab01801060320202280003600c0600418374081c2000558361100301801060088000033f406004180c87d0220000d8030181830c320500880000003c030180106032021c000d84c00c01060320b00880003600f1d01801060320220000d803018010c8080882580003600c06060320507d0220000d80301a84004180c8088000125443600c06004180ca000558360180106032054088
  | 8, 3, 0 => 0x3600c0600418190140220000d8030180106038020488000120d80301801060320b20004643600c06064180c80880003600c0600418c7c320220000003600c06004320203f70003601801060320547d0220000d80301801062fe0c8088000361100301801060150220000d803018010603213c088000000d93f00c0600418021c004503600c0600418190088000000d8030186c06032021c000d80301801060140207080003600c0600418374640220000d80301801530180c8088
  | 8, 3, 1 => 0x3600c06a5c01060320220000db2100c06004180c8088000de00c06004180c87d0220000d80608401060320202280003600c06004180c808c820004503600c06004180c8088000361100301801060c30220000d806004181d032054088001980d806004180c8150220005583600c06004240c8088000120d80301801060320960000d84400c06004181f40880003600c06004880602e0220000d8060041830c320540880000301a9e004180c87d02200004a6d0d80301801060328
  | 8, 3, 2 => 0x3600c06004180cb220220000d80301801090321f4088000000d803018010ec32021c000003600c06004641600870003600c066e001060320220000d84c00c06004180b80880003600c06144180c8140220000483600d10018010603280003600d10018010606a0220000d84400c06004181d00880003600c06a8c010c8580220000d8030180109032054088000000d80301801160081c1c000d80301801060325f40880000301801060321f40808a0000003600c33004180c8087
  | 8, 3, 3 => 0xd8030180106032081c0000cfd01839004180c8088000364a40301801060320220000d8ab00c0606032050088000000d803018010c85b021c000d80393806004180c8088000000d803004181902c021c0000c110180106032020318001c00483600c06004180ca0000003603c03018010600870003600cc001801060320220000003600c061e0180c8487000120d80301801220180ca0000d80301906064180c80880003600ea3004180c82c0220000003600c010602c020707
  | 8, 3, 4 => 0x362ac06004180c8150220000db2400c06004180c80880003600c06004184b82c0220000003600c01060320b00870003600c061e0180c8140220000483613003018010603280003600c0600432054080960000003600c7e064180c80870003600f2301801060320220000d84400c06144010600880003600c06004180c89c02200067c0301801060321f4088000000d803018010c858021c005583600c06004320202580003601851004180c8150220000d80301823004180c8088
  | 8, 3, 5 => 0x3600c06004180c9d6022000c543600c06064180c80880003600c1101801060081c20000d8442ac03018010600880003600c06084180c8140220000483600c06064180c80880003600c0600449060320220000d8060044b06032020228000000d8060603205015021c000d8031f806060320500880003600dad018010c8580220000d803018780041836c0880003600c06004321f4080960000d803018010c858020488001190d80301801060380220000d91700c01060320b0088
  | 8, 3, 6 => 0x361f806004180c8150220004543600c0600418190088000361100301878004180220000d803018012b8320b00880015600c06004180c87d0220000d8036b401060320b008800036c2c0301801060320220004543600c06004180207080003600c1101801060640220000d803004180c82c0204880003601878004180c8150220000003611003018180500870003696c0301801060320220000d803004180c82c4580880003600c0614401090320220000d803018010603234c088
  | 8, 3, 7 => 0x364680301801060320220000003600c06090320500870003600c0641801060380220000d84400c06084010600880003600c11018010603202200000036110060041805408700036110031f806004180220000d8ab00c06004180c82280003600c06288180c80808a0000d803018180c814020318002060d803018010603202200000c06004180c8151f40880003600c06004184040808a0000d8ab00c06004240c80880003600c06004180c808c0a0000d8060840106032054088
  | 8, 3, 8 => 0x3600c0600418190580220000d803018180c814b8c088000362040301801060320220000d806004180cace0540880003600c06144010c8080960004388100c06004180c80880000301801060c30c87d0220000d80301878004240c8088000120d80301aa3004180ca0005443600c06004820c8088000000483600c06004181c1c004543600c06004180c80880003600c0600418160081c20000d803018010c858020ff8003250d803018010603202200000c06004180c87db04088
  | 8, 3, 9 => 0x1440d80301801060320220000d803c9806004180c8088000362ac03018012fc320220000d84400c0600418020318000000d8030184700418021c000d80381406004180c80880003600c06004180b8081220000d84c04406004180c80880003600c0608401090320220000d80301801af8180c80880003600c06004180c80821e0000003601801090320540870003600c7e018010903202200000c06004181d0321f4088000360180106032054080c6000000120d80301801060647
  | 8, 3, 10 => 0x1190d803004180c82c0220004543600c060041852808800003018019d8180c87d0220000d8030180106032388088000000d8030183205008095c0000c06004180ca461f40880003600cfd01801060081c20000483600c06004180e0088000000483600c06004180c9c000003600c97060320b0087000362ac03018010c8080960000003600c06064180e0087001190d803018010c8580220000d8030180106032c28088000000d84400c0600424021c000d80301801063270c8088
  | 8, 3, 11 => 0x3600c0600418ca4320220000d90e00c060603205008800036110030180112c180220000483600c06004180c84880010c0d80301801060320220000003600c06004322680870000301851004180c87d0220005443600c06240180c80880003600c7e01801364320220000d803ca006004180c8088000368440301801060320220000d8030180109032020318000360180112c180c8150220000d8030187800432020258000363f40607401060320220000d8033f40600418190088
  | 8, 3, 12 => 0x3600c06418010c8580220004543606c06004180c80880000301801060321f6750220000d8033f406004180c80880003613003018010bc320220004503600c06064180c8088001140d83401801060320220000d80301819060dd0c80880003600c06004180c808cae0000d80301b2a004180c80880003600c06084010c8080960000d8ab00c23004180c8088000120d8036b406004180ca00000036018010c8150202570003600c7e018010c8080960000d80301adb00432020258
  | 8, 3, 13 => 0x3600c06004181900808a00000003018180c8141f40870003600cfd018ca060320220000d90e01801060320540880003600c01060320b1470220000d8de00c0600418190088000000d803018010611c021c000d803018e506032050088000ab00c06004180c87d022000cb03600c06004180c80880003600c0600418020221c20000003600c19060320201c7000004500301801060320c5c00000361100301801020257000000d87100c0600418021c000d8de00c0600418020708
  | 8, 3, 14 => 0x3601801394180c8150220000d80600419060320540880003600c06060240c8140220004543600c060c0180c8088001190d803018010602e0220000d93b11003018010600880003600c06004320203109600000c061e001060321f40880003689c4400c06004180220000d803004180c82c82c088000364384400c06004180220008943600c06004180c80880003600c06a7801060320220000d803018180c8140201c80003600d06004180c82c0220000d8030180112c240c8088
  | 8, 3, 15 => 0x3600c7800449060320220000d84400c06004e5060088000000d8ab0180106032089c0000c0608401060321f4088000361100301801064180220005443600c06060320500880003600d42018010603202200000006004180c8151f4087000031f806004180c87d0220000d8030180106032020228000000d803018010612f021c000003600c06064321600870003600c06004180cb2d0220000003600c06004184b8087000363780301801060320220000d8030180172c180c8088
  | 8, 4, 0 => 0x3600c0606032050620220000d8030180112c320202580003600c06004180c80815a0000483600c01060320b00880003600c061d401060320220000d8060041809032054088000361100301801060080720000003600c19060320b00870003600c061f001060320220000d90e00c06004240c80880000011003018010607d021c000003600c06004890c80870003600cfd01801060320720000483600c0600432160088000360180106032054080720000d80301801060320232e8
  | 8, 4, 1 => 0x3600c0600418374380220000d99f00c06004180c80880000301801060321f4080c60009b43600c06060320500880003600c06418010602e0220000db2f00c06004180c80880003600c06004e5090320220000003600c06004ae0c80870003600c06060320502c0220000d80301801064240c8088000000d8ba00c0600418021c000d8030180106032020958000124643600c06004180ca0004503600c06138180c8088001510d806004180c8150220000d84400c0600418090088
  | 8, 4, 2 => 0xf00c06004180218000000330006004180c8087001560d80301801060081c20000d80301801060380500880003600f3101801060320220000d80301801060320881c8002b20d803004180c82c0220000d803cc006004180c80880003600c010612e0c82c0220000d80301801090320201c80003600c060659e060320220004503600c06004180e00880000000c06004240c87d021c000d803018a2004180c80880003600c060603205008096000544361100301801060088
  | 8, 4, 3 => 0xd803018190602e021c000d803cc806004180c80880026d0d84400c06004180220000d8030180106032022cd80003611003018010602c0220005443600c06004240c80880003600c1101819060320220000d806004180c8150202580003600c0600418054081c20000d90e00c0600432020258001560d803018010606402200000c060041850c321f40880026d0d806004180c8150220000d80344006060320500880003601801060320b0150220000003600c060042f0c8087
  | 8, 4, 4 => 0x3600cfd01801061000220000d803cd006004180c80880003644006004180c8150220000d80301925004180c80880003600c06004e50c8080960000003600c0600438160087000120d803018010602e0220000d8030180106032bc00880003600c06004190c8080960000d803018010607d020708001150d80301819060320220000d84400c0600418020258003330d80301801060320220000d8030180106064054088000030180112c180c87d0220000483600c0641801060328
  | 8, 4, 5 => 0xd803004180e02c021c00cd83600c06004180c80880003600c06004240c82c0220000d80301801060c31900880000301851004180c8080c60000d8030180106074020708000361100344006004180220000d803018010c808070258003350d80301801060320220005603600c0600432020258000000d8030180120832021c0000003018010c87d0202570003600c06004181907d0220004503600c33004180c80880003600c060041830c081c20005583600c06004180c8088
  | 8, 4, 6 => 0x483600c06064180c9c00000be0d803018010c80870003600c06064180c8580220004380301801060321f40880003600c06004180cac10220000d90e01821004180c8088000361100301819060320220000d80301801060741900880003613003018180c8140220000db3700c06004180c80880003601801220180c8150220000d803018010c85813c088000361100301801060081160000d8030180106032054088001140d803018010ec320220009b43600c06004240c8088
  | 8, 4, 7 => 0x36378030183e060320220000d803018010c8580500880003600c060041850c7d02200000c06004e5060321f40880003613006004180c8150220000db3800c06004180c80880000301801064180c87d0220006603600c06004180c80880003600cfe01821004180220004503600c06004321600880003600d1001801090320220000d803019e1004180c8088001510d803018010c8080960004643604406004180c80880003600c06004180c87d0220000d84400c0600488060088
  | 8, 4, 8 => 0x26d0d803018010c8080960000003600c06004185c40870003600c06004ae060320220000003600c06240180c80870003600c06a8c01678180220000d803018010c82c0202580000301801060321f4080720000d80301801220240c8088001140d803004180c82c0220000d84c11003018010600880003600c0600418404320220000d803018010c858ce80880003600c01060dd0c82c0220000d80301851004180207080003600c060641861c32022000ce43600c06004180c8088
  | 8, 4, 9 => 0x3600cfd01819060320220000d8030185100418190088
  | 9, 0, 0 => 0x301801060321f40870d80301801394180c80880d80301801064180c80880d90e00c06004180c80880003600c06004320202570d8030180112c180c80880003600c06004240c80870d80301801060320203180003611003018010600870d80301821004180c80880003601801060320540870d8031f806004180c80880d80301878004180c80880003600c06060320500870d8ab00c06004180c80880d80301851004180c8088
  | 9, 0, 1 => 0x4643600c06004180c80880d8036b406004180c80880d80301801060320204880003600c06004180c80870003600c06004181900870d80301aa3004180c80880003600c06004180207070d84c00c06004180c80880d80301801220180c80880d80344006004180c80880d80301801060320202589b43600c06004180c80880d80301801060320b00885443600c06004180c80880d80301801060240c80880d80301801060320201c8
  | 9, 0, 2 => 0x120d803018010603270d80301801060321600880d84400c06004180c80884543600c06004180c80880003600c06004180b80870d80304406004180c80880d80301801678180c80880003600c01060320b00870003600c06004321600870d80301801060320500884503600c06004180c80880d80301801060dd0c80880003600c06004180e00870483600c06004180c80880003600c06064180c80870d80301906004180c8088
  | 9, 0, 3 => 0xd80301801060740c80880d80301801060c30c80880d80301801060321f40880d80301801060320540885583600c06004180c80880d80301801060320202280d8de00c06004180c80880d8033f406004180c80880d80301801061870c8088
  | 10, 0, 0 => 0x3600c06004180c8087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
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
  | 0, 0 => 0x1cfdf0079e0fbfffffcd801fe000ff000ff9fe001ffffc0000000000003fc00336000e66d8000007c0000000000000007ffff800fffff007f838000000001f1fe0019b00383f81e1f81c0c03fc3f9f98066d800000000000000000
  | 0, 1 => 0xcdb00000000fffffcd80001f8000f0000601fe1f8f0c73f7c01e783ec00000000000000000000007ffffe6c001cf1c0079e0fb000000000038000000001f1fe001fbf3ffcc93fffffffc00000c9fffffffffffffff8000000000
  | 0, 2 => 0xcdb00000000fffff0000038000000001f1fe001e2f3fffffe00001ffc00003fe018f80fc3c0fc7e7f80780c0c000000000000000000fc7860000000000001fffffffffc0000000000003ffffc0000007ed803cf001fe7e77efcf
  | 0, 3 => 0xe3fffffffff0700fff02061ff9b6ff000ff8000000000000001ffffe003fc00001fe7f8003fc003fe0000000000000000079e000fffff0079800000ff000001fe0019bff380001e0001c0000003f9f98e78e003cf07df878678bcf
  | 0, 4 => 0xff0007f8007fcff000cd800019b600000001fe0019b00073c7001e783ec0000000000e0000000007c7800078bcfff0007f8007fcff000007f800000fffff000000000000000001fe000003fc00001fe7f8003ffffffe0000000000
  | 0, 5 => 0xf000079e003f0f0cf079e019b600000001999959b00073f7c01e783efffffff7e7807ffc03ffc01807ff800001ccdb000000f8ffffffdf9e019b6fffff00000000000038c083fe187c13fffffffff8066d800000007fe6566c00
  | 0, 6 => 0x1c0e3800618f8f00f3f179ffffff00000001fffffff00070001fe001bf3fc003f7ff800003ffffc007ffff80000ff0007f8007fcff000ff800019b6cccb2dcd999959bcabffffe00000000000000000707f0003c0001807f87f3c3
  | 0, 7 => 0x1c000000000f8000000000001e00f0fc000601fe1e0fcc73c7001e783efffffff7e7800003ffffc0000000003f01cf1c0079e0fbf0f0cf1001c1fc0f0fc0e0601fe000fc3ffffe00000003fc003fe007f9924ccd348c9999a990d5
  | 0, 8 => 0x7f8006e4ff000cdffc3983000c301f5e1811e2f3c0336dfffffb980000000000066dbfffff737ffffe6ffe00f180079e0e3f0f0cf179ffe000000001f1fe001fff3c03f6d99f65b9f33f2bf7f58e78e003cf07d80780783c3
  | 0, 9 => 0xe30007f8007040f0000e861c1fc0f0fc0e0601fe1fc00003ffe01ffe00fffffffffff07f03fffff81fffffff3ff00000787e000000ff0007e1fffff0000000001fe1fc003fc001fe001ff000003f9f9f07f03c3f03818000000000
  | 0, 10 => 0x7f800000ff000007f9fffff00f3c1f600000000007fffe1fffe3ffffffc0606007e03c3f0301807f87e3f3e0cc0787e070200ff0fe7e600000cccb2dc9999959bcabfc00000000003fc003fe007ffffffc003fe0000000000
  | 0, 11 => 0xe0ffb787e0703ffffffffe6019800000000001fe19800000001fffffffffffffffff8066dbfffff737f80066ffe1cf1c0079e0fbc0c08c1615fe00000fff007fe001ff00070c1001e783ec00000c1e7f1871ffc30f820787987430
  | 0, 12 => 0xcdb00000000fffffff800019b600000000000000000383c01e1e01c0c03c03f9f980000330003726600066f2ae0fe00078000300ff0fe0003e0000f0001f9fe000030300336d99965b9800000000000000330003720000000000
  | 0, 13 => 0xfff80000000fffffcd801fe000ff000ff800000000000336d99965b9b333280194700003c3f0380007f87f3f3000007f8006e4ff000007f801830ccc30dcd998119bca80000198001b93fc003ffff8e60c003cf07d7878678bcf
  | 0, 14 => 0x1cf1c0079e0fbffffff179e00000fffff00000001ff00ff0001e0001fe3c0003fdff80780003c000180780783c300cc07ffe06e6ffff0cdffdfe64900000ffe000006400c0336dffffe003fffff37fe0066db332cb730000000000
  | 0, 15 => 0xe00007800070000000007e1fffc0fffc0ffffffe1ffffc00001fffffffc0000001ffff8003fc000007f8007fffc00f000079e00300f00f0786019b6cc000dc8000000000000001ffffe00003fc001f87ffffffffffff807f87f3f3
  | 1, 0 => 0xffffff87e0703000000000001e0000f0000601fe1e0f0fffffffffffffc00003ffff8066db332cb736666566c00000007f800000fffff007f839e38000001f1e1e19e2f3ffc00000000003ffffffe000e000003cf07c7878678bcf
  | 1, 1 => 0x7e0006e4cc000cdff401fff00fff007fe001fffff83f801e07e3f003fc3f80600000330003726600000328000007ffffee4fffffcdffc00000fffffdc8000000000073c7001e783efc0003c5e7f07f000000000007f87f000
  | 1, 2 => 0xe0ffff87fff0300ffffe7e7c1ff6f0fc0e0601fe1fcfcf83f81fffffc0c0000000007f8003fc003fe00000003f01cf1c00000000ffffff100039fbe00f3c1f7e1e19e2f3fffffffffffffc00000c9fff07f03c000380007f87f3f3
  | 1, 3 => 0xff0007f8007fcff0000000038000000001f1e000000f3000001ffffffffffffffe00000003ffffc006666500328e001ff801ff000000ffe7e7c7ffffffffe0e1fffe1d0c00336c0000000003fc330000066dbffffc006666566c00
  | 1, 4 => 0xe0ffb7fffffe70000000000019b6fffffdcc01fe198fc800001fe001b900000000000e60c0000007c7878678bcfffffffffffffffffffcd801c1fc0fffffe0601fe1fcfcffc00000000003fc003fe000060c3ffcf3737ff8666ffe
  | 1, 5 => 0xffffffffff80000000ffff839fff00fff1f7e1fffe2f3c73f7c01e783effffffc5e7fffffc00003ff807ffffc03ffffffffffffffffff007f800000ff000ff9980019bffffc000000003e3fc003fe007ffffc03ffc8d807ff99001
  | 1, 6 => 0xe30e38079e704f0f0c0ef99c1fc0f0fc0e0601fe198fc873c70000003e00000000007ffffc00000007f800000001c000000000f8ffffff179e01fff00000007ffffffffff80001e0001c0000003f8000e7ee003cf07df87fe7ebcf
  | 1, 7 => 0x1cf1c0079e0fbf0f0c0079839e3800f3c1f7fffffffffffcc9200000467fffffffff8e78e003cf07df878660bce000007f8006e4ff000fdffe019b6fffffdcdffffe00ff3fc001fe001ff000003f800000003fffffff807ff803ff
  | 1, 8 => 0x7fffffff00007ff9b6fffffffc000000000000001fe001b93300033795006603c3f0301007f8663f21cf1c00000000f0f0cf100038000000001f1fe001ffffc7000001e783e00000000007ffffc00000007ffff80000
  | 1, 9 => 0xfff807ff80300fff007fe00000cc000dc9980019b00073c7001e783ec0000000000066d80000000667fd66c0000fdb7ffffee70000000001c1fc0f0fc0e0600001fcfcffcc93fffffffc00003ffff8f80ffc3f007e007f800ff0
  | 1, 10 => 0x1cf1c0079e0fbfff0cfdf9fc1980f0c80e0401981fcfcc73c7001e783efc3c33040000000003ffc01fffffffffffffff807fffff00fffff806019b6fffffdcdff9959bff80306001e7838bc3c3305e70e7efbfffff7f8000000000
  | 1, 11 => 0xe30e3ff861f04fffffffffe39e38fffff1f7fffffe2ffc0000001e78003c3c3001e601f81c3fc0c0387f81f87c300cdb666596e600cc0cc64400000fffff001fe0000000073c0001e003efc3c03c5e78e0000000007c7f80078bcf
  | 1, 12 => 0xffcdb7f8007fcfffffffffe00000cccb2dc80000000003fffffffffffffc3c33c5e7fffffc000007c00000000001cf1c0079e0fb0f0f30e86001ffffffffffe01ffe00ffc0000198001b93fc003379500000000000007ffff803cc
  | 1, 13 => 0xe00007fffff0000000fe7e7fffff0000000000001fc00073c71fe187c13c3c33c4180066dbfffff737878660bcee00007f8007e4ff000ffffe01fb600000001ffffffb0000336d98001b933332b37957f8003fc003fe007ff80000
  | 1, 14 => 0x1cf1c0079e0fbfffff00001fe000ff000ff9fe0019bffb8f3effe187c13fffff3e18707f03c3f0381ff80780c0c00cdb00000000cc000cd80001980ccc80dcd999819bcabfffffffffe0000000000007f800003ffffe007ffffc03
  | 1, 15 => 0xe30e3ff861f040000000000019b6ffcb2dcdff9959bffbffffffffffffffc003fffffffffc000000000000003ff00cdb7f800000ffccacdff9c0000ff000e0000001fcfcf8c083fe187c10000000818000003ff2c8007fe65003fc
  | 2, 0 => 0xfff807ff80300fffff807f9ff8f0ffcff7e1ff9feffc0000000000003300033600007ffffc003fe007ff803ff00fffff800003ff000007f800000ccfbe001f9f9c00fb00336dfffffb9b3332b37950066db332cb736600066f2a
  | 2, 1 => 0xe0fe0787e070300ff0cc001fe000fffffff9fffffffffc0000198001b93f000337f77ffffc00003fffffffffffffffff800007fffffff007f80183000000001e1e198200383301e0001c0003fc3f9f980000003cf0007ffff80000
  | 2, 2 => 0xffffffff803fffff007f80000000fff00001ffe00003ffffe01e783effffffffe7ffffffffffffffffffffc0000cdb000006e600000cd80438000000001f1e0001e20000336c01e78003f3f3b37e67ff8e3ffcf3fffff867ffff
  | 2, 3 => 0xcdb0079e0e2fffffcdf9c3fe3f00f3c1f7ffe1fe3f3ffc000660004600000000007f9924000008c800001900100cdb60640602ccccacde4439fbefffffdffffffffbffffffffffffe003ffffffffe7fffff332cb730000000000
  | 2, 4 => 0x787fe000f0ffc007f9fffff00000001fffffff00c0336df9fe5b9b33feb37fd0e0003300037e7e0007efef00cdb666596e600000cc645c61c7ff0c3e08181841908000001ffffe0000000001fe0066db332cb736060460b0a
  | 2, 5 => 0xff0001980011833000321aa01fffccfffdcf99fff9bca80336d9f97fbfb3332b37977f9927ffffc007ffff993fc000007fffffffcc000cdffe00000cc000dc9fffffffffffc001fe001ff3fffffffff8066db03203730066066f22
  | 2, 6 => 0x1cf1c0079e0fbf0f0cf17fe019b600000001999959b003fc001fe001ff3c0003c5e78066d8030c3736060466f0a00cdb66659000ccccacde5001fff0000000199fff9b00073c7001e783effffffffe78066dbff2cbff6666566fff
  | 2, 7 => 0xcdb666596e6fffffcde5400000fffffdc9980019bca80336d800018033332b37917ffffffc003fe7f8007ffffffcdb7ffffffefffffffffffe640333402326666064357ffffe000003ec00003fe01ff9924cc1048c8181899011
  | 2, 8 => 0xfe0007e000300ff000001c7fc7fffc3e0e01fe1fcfcf83f800000000003fc3f9e18066db332cb737fffffffff00cdb7fffffffccccacdfffffe3800f3c1f7ffe19fff3c0000198001b90000033191707fdbffffff3ffffffffff
  | 2, 9 => 0xe0cc000cde15fffffffffffffffffe00003ffc7000000003ffffffe007ffffc03cf3fff87867ffcf1cf1c000000fb00000f1006019b600c301c5999959bc287c07e1e07e3f3fc03c06000066dbf3fcb730000000000
  | 2, 10 => 0x7ffff803fffff007f9ffffff0fc0e07ffffffffcc0336dfffffb9b33feb37fd007fff33fff73e666566f2a00cdb7fe79ee6cfcfbcde75ffffffffffe060000000003ffffffe001ff3fffffffff8e7ffc03ffc7dffffffffff
  | 2, 11 => 0xfff807ff803ccfffcd801fe000ff000ff9fe001e2fffffffe00000003ffffffe007ffffc03cf07df878678bcfff0007ffff918fffff327fbfffff00fffffe00001ff00c03fff99fffb9c03ffc00007ffffc03cf07dfffffffc00
  | 2, 12 => 0xcdb666596e6fffffffe54019b6cfcbfdcdff99f9bcbbffffe00000467ffffffe00f1fffffffff838000000000ffffff87e07ff00ff0fffe7c1fc000000e0600001fc00c0336d99f7db9bf3f3b37f7007ed803c0001e67e57efc3
  | 2, 13 => 0xfffff800007fc00000ff806019b6ffffffffffffffffff83f81e1f81c0ffffffffff8000000000000007f87f3f3fffff80000000fffffcd800019b6fffbedcdfff9d9bff80000199e79b93f3c3337f7707f0000000007ffffff000
  | 2, 14 => 0xe0ffff87fff0300ff0fe7e6019b600000001fffffff0007c07e1e07e3f3fc03c0006000003ffffc007fff8003fcfffffffffffffff000007f9c01c0ff0c3e001e1e61c0c3fcc9200000000cccd4c80000000330003726666566f2a
  | 2, 15 => 0xcdb7e7f96e600ff0007e039e3800f3c1f7fffffe2ffc000000000000003ffc000071871ffc30f82000780703000cdb7f8006e4fffffcdffc019b6fffffffffffff9bffffcc9260680404cccd4c868fe0003f0003fe7e0007ffff
  | 3, 0 => 0xfffffffffffffccccacde54019b6fcffedcdf9ffd9bff803f6d99f65b9c03c03c1e1ff9924ccd348c99800190d500fffe66596e6ccfffcde55fe649330002306666a6435400001fffffffc00003ffff8066db33fff73667ffe6f2a
  | 3, 1 => 0xf00667806e7ccf00fdfd7fe649000002326666a643540c00e1e0060103c00c0200000003f3f0372667f866ffa1cf1c0079e0fbf0f0cfff9e01fff0000000001ffe0000073c7001e783efc3ff3fdff8066db332cb730000066c02
  | 3, 2 => 0xcdb7ffffee6fffffffffffe00000000000660006400000001ff964003ffffc01fe000003fffffff80000003fc00cdb787e0000ccffacdfe1c1ff600000001fffffff000700701e07e3e3fc03c04060066db33efb737ffffe6fee
  | 3, 3 => 0x7ffffffffffff007fe39fbeccfbedfff9f9dfbfbc0336c00000003fffffffff8e78e003cf07dfff867ffff00fff807ff803fffff01818019b6cccb2dcd99fff9bcabfff81fff81ffc0000000007ffffc00003fffffffffc03
  | 3, 4 => 0xfffffffe597fe000000000001fffccfffdce000000000000001ffffe003ffffc0194000003fff00007ffff803fc1c000000000f8fffffffffe01fffccfffdcffffffffffffcc92000000000000000000ff8fc03cf07ff878678fcf
  | 3, 5 => 0x7ffff800f0ffc007f839fff00fff1f7e1e19e2f3fff36dff965ffbff32bfffffffffc0000000000007fc00e0fe3f87e1f0300ff3fe7e639e3800fff1f7e1e19e2f3c00001f9fe400333fe801fc7000000000000000007f3c3
  | 3, 6 => 0xf00787e000300ff0007e1fe6490034d2320066a6400400001ffffe003ffffc01f80e7ef800000007fffffec00ff0007f800700ff000fffffc61c700000e08000001d003fff8000000003ffffffe000066db332cb737fe657ffff
  | 3, 7 => 0xccccacd80039fff00f3c1f7e1fffe2f3f8c001fe187c103c3cc3a180066db332cb737e7e77efefff000780007f8ff000fffffffffffffffffe01fe000fc3fcc926669a4640000000007fff03fff03ff807f87f3f3
  | 3, 8 => 0xcdb7ffffee6fcfcecdfdc00000000000001e1e61d0c000001ffffe00003fc00000000003332c8007ffff8032800cdb666596e6fffffcdffc019b6ffcf3fcd999959bce800001ffffe003ffffc01e67f8003fc003fe7fffffffff
  | 3, 9 => 0xff324999a6919303043018a0000000f3c001e1e19e0f3fffffe00000003ffc33fe00700003c3f0381800007f3f3fffffffffffff00000fe7e639e38000001f7e0001e2f3ffffff99f7dbfc0000000000066dbc3f03017ffffe6ff2
  | 3, 10 => 0xfffffff8007ffff000ffffffe00000000ff800001ff00c7000001e783efc0003c5e7f07f03fff0f83807f87f3f31f01b078190fcff00a0181800000ccfbe001ffffe00fb00336c00001b9b3332b36017f8003ffffffe7ffff803fc
  | 3, 11 => 0xcdb667df6ffccccacdfde00000000000000000000ffc73c7001e783ec0000001e78066db332cb730066500000000007ffff800fffff007f801e0000f0000601fe1fcfcc73c7001e783efc3fffc5e7807efb33efb73e67e766f2a
  | 3, 12 => 0x1f0000781f8fcff00f018183e03f0f03f1f9fe0000303073c71ffffe3ec0000000007ffffc00003ff800007fc0300cdb666596e6ccccaffe5639fff00f3c1f7e1e19e2f3c70001fe0003e3fc003c5fff07f03c3f0381807f87f3f3
  | 3, 13 => 0x1f01f800000fc0000001800019b6000001c1999959bc280336c00001b980000000000066db332cb737ffff8000000c18666186e6cc000cde5401fffcccb2dcf999959bcabfc00000000003ffffc00007ffffffc30fff800007fc33
  | 3, 14 => 0xe0fe0787fff0300ff0fe7e7c61c7ff0c3e08000001d0c3ffffffffffffc0000000007ffffc00000007878678800e30e3ff861f040f0f300061fe6493334d0006666a6435073ff001ff83efc3ff3c5e7ffe6d800000007ffffffc00
  | 3, 15 => 0xfffffffffffffff000ff800019b6fffffdcdfffff9bca800001fffffc13ffffc01fe0e7ffc03ffc7d807ff80000ff00000000118000003200200000fffffe07ffffe00fff8c38ffe187c103c0003a187f8003fc003fe780007fbff
  | 4, 0 => 0xfffffffffffccfffcdffe00000fffff001fffffffffc0000000000003ffffc01fe0066dbf3fcb737ffffe6ffafffffffffffff0000000001fffff00000007fffffff00073ffe01ffe3ec000000000707fffc3f0381807ffff3f3
  | 4, 1 => 0xe30c37f8417040f0c20e861c1fc0f0fffe0601ffffcfcc0336d99f7db980000000007ff8e3fffffff800000000000f1c0079e00300f0c0000001ffffffffdcffffff9bff803ffe01e7800c03ffc00000066d8032c8016666566c00
  | 4, 2 => 0x7f800000fffff00000019bfcccbfdcd9999f9bcab83f81e1f81c0c03ffff9f98066dbff2cb736666566f2ae0ffff87e070300ff0fe7e63e03f0003c1f1fe01e03033fffffffffe003ffffc01fe000003fffffffff80780fff
  | 4, 3 => 0x7ffffee600000007fc39e3800fff1f7e1fffe2f3ffcc93ffffe467ffffc01fe0e7ef800000007e7e77ec0000cdb7fff96e6ffffacdffc00000fffff001ffffe03ff000001ffffe003ffffc01fe7f8003300037e7f8007ffef
  | 4, 4 => 0xffffffffffffffffffcdffc000000f03f1f80000000033ffffe01e78003fffffffe67f8003ffffffe7f8007ffff00cdb666596e6ccffaffff600000fffff001ff99400ff07c07e1e0003f3fc03c0606707f03fffff81807f87f3ff
  | 4, 5 => 0xcdb00000000fcfcecd8000000000000001ffffffff3fffffe000003e3fffffffe7fffffc00003ff800007fffffffffffffffff000000006000000fffff001ffffe00ffffcc9200000464000000000000003c3ff0007ffff803fc
  | 4, 6 => 0x1f01c0781e0fcff00c0181800000fffffffe0000000fff8c38ffe001c103c3cc3a18718003fc003827f8007ffffffffffffe07ff0000000001fffffff000ff9fffffff003ffffe0000046c00000c8008f80fc000007e7f80780c0c
  | 4, 7 => 0xfffffffff0700fff0006038000000001f000001e0f0c0336dff965b9bfffff37ff000003fffffff80000003f300cdb666596e6c0000c1614019b6fffffdcd999959bff80038e00186000003cc00007f8003fc003fe7f8007ffcf
  | 4, 8 => 0xfff800000030000000001ffffffffffffe0000000ffc00001fffffffc0000000007ffffc00003ff800007f00300000660006e4fffffcde55fe000cc000dc9fe001ffcab80001fe001c03fc003f9fffffffc00000007ffffff000
  | 4, 9 => 0x7ffffffc00000007fffe000fffffffffe001fffff83f81fff81c0c03fc3f9f9ff9820ccc308c99982190d5ff324999a691900330321a200000cc000dc998001fbfac0336df9fe5f9f3332b37fdfff8e000000007ff867fc00
  | 4, 10 => 0xfffff80000000fffffff801fe000ff000ff9fe001fcffffff81fffffffc0000000000e78e003cf07dfff87f8fcffffffffffffff00fff0000001fff00fff00600000000000336dfffffb9bfffff36000e78e003cf07df9f9ef9bdf
  | 4, 11 => 0xe0f007878070300000fe7e601fb6ccfb2dce000000000073c7001e783ec03c3000007ffffc00000007fffff88000000000000000fffffff8000000000000001fe001ffffffc001fe001ff3fc003ffff8e78e003cf07d8000078803
  | 4, 12 => 0xfdb7ffffee7ffffffdfffffffff0fc0e0601fe1fcfcffc001fe001ff3fc003ffff8e0000000007c7878678bcffffff80000000ccffaff801fffff00000001ff995ff0000336dff965b9bfc00001fe0066dbfffffff8000000000
  | 4, 13 => 0x1cf1c0079e0fbfff0cf179ffe6493334d2320000064357fffff99965b9bfffffff950066dbfffffff80000003ff00cdb7fffffffccccacde54019b6cccb2dcd9f9f79fce803f6c0000000333f2bf6000000fc000fc000000780000
  | 4, 14 => 0xcdb0000000000cc0cc00039e38ffffffffe1e19e2ffc0000001e783ec0000001e7fffffc00000007fff87fc0000cdb666597ffccccacde57fffff00000001e1ff9fe0000336d99965b9b3332b3795007ffffffffff80000003ff
  | 4, 15 => 0x7ffff800fff0c007f9ffffffff3cffe000000000383f81e1f81c0c03fc3f9ffff8124cc1348c1981a81014ff0007f8007fcff00fffffffe6493334d2326666a640038c001fe001c100000000007f99240c0348c9980299005
  | 5, 0 => 0xfff807ff80300fff0000039e3800f3c1f600001e0f0c00001ffe78003ffffc01fe700003f0003f2660007fffbffffff87fe7fb0000000000019b60000000199ff59b000033ef999e7b9b333ef37957ffffc00000007ffffffc0c
  | 5, 1 => 0xfffffff800000fffffffff9c1fc0f0000e0600001fcfcffcc920000046400003fe018e79e403df47df879ef8bcfffffffffffffc0000000000019b600c301c5999959b003fcc9200618064cccd4c8628066db332cb737fe6566f2a
  | 5, 2 => 0xff00078000700ff000fffe7c61c7ff0c3e081e1e61d0000000000000003fffffffffff8003fc003fe7f8007fffc0000000000000ff00f01819fffff0000000001fe000003fc001fe001ff3fc003ff950066d800000007fe6566c00
  | 5, 3 => 0xf0f0cf179fc1fc0fffffffe01fe1fcffc00001e1f81c0c0000001f9ffffffffffc007ffffffc0000cdb666596e6ccccacdffffe000ff000ff9980019bcab83f81e1f81c0c03fc3fff98066db30003736600066f2a
  | 5, 4 => 0xcdb666596e6ffccfcde5dffffffffffdcdfffffffffbfc001fe001ff330003fffd80000003ffc018000000000e0ffb7e7f97e7ccffaffff7c1ff8f0ffce0601ff9fcfcc00001fe187c100000000187f8003fc0007c7f8007ffff
  | 5, 5 => 0xffffffffff8fb0000000000019b600000001999940000000001ffffe00333fe801fc00000000000007ffffffffffffff800007ff00000ff80001fff00fff00601ffe00003ffffe00001ffffc03ffe078000000000000000007fc03
  | 5, 6 => 0xcdb006180e20000000001fe000fffff001fffffffff00336dff965b980000000007f8003fc003fe7f8007fff300cdb666596e60000000655fffff00fff007fffffff0038c381fe181c103c3c03a18000003332cb736600066f2a
  | 5, 7 => 0xf000079e0fb00f00f079fffffffffffffe01fe1fc00000001e1f8000003fc3c1f9800003fc30f827fffffffff1cf1c0079e0fbf0f0cf179ffe000ff0c3ff9fe001ffffffc001fe001ff3fc003ffff8e78fc03cfc7df8787f8bcf
  | 5, 8 => 0xff324800000000000032001fe0003334d2306666a6435783f8000001c0c03fc3f801807fdb33fcb73e67fd66f2a00cdb667ffee7ccccacde54019b600000001999959bca800001fe001ff00000001ff8066db33efb7378786003cc
  | 5, 9 => 0xfff807ff80300ff000001ffffffffffffe00001ff00fffffe00001ffc000000000700003c000380007f87f3f3fffff80000000fffffffffe0000000000ffe000000000ffcc926669a464cccd4006a707f27c3f3781807faff3f3
  | 5, 10 => 0x7ffff800f0f0c0079839fbecccb2dcdf9f9dfbcabf3c71e1e79fefc3c33fdff8e78e3ffffc7dfffff803fc1cfdf667df6ffccccacde55fffffcccb2fff99995ffcaf83fed99965b9b33febff9571ff1fc3f0383807f87f7f3
  | 5, 11 => 0x199a691900000001abffe38fff3cffe00000000000000000000000cccd4c86afff8e3ffffffffffffffffffcffc787fe7fb00ff0fe7e7fffffccfbedffffffffffbffffffffffffffc3c33c4007fffe3ffff3ffffffe7ffff
  | 5, 12 => 0x1cf1c7ffff8fbf0f0cf179fc0000fffffe01ffffffcfffffffffffffffc03c03c1e1f1871c000000007879874001f01f80000000ff00f01801c19b6fccb2fcd99995fffefffc71fe001ff3ffc33ffffffe6dbff2cbff0000000000
  | 5, 13 => 0xfffe07ffe07ffff000ffffffffbefffbeffffff9dffffffff81e1f81c0ffffc3fff9f07f03c3ff381f87fe7f3fffcfe0787e07fbf0ff0ff7fe39e38fff3c1f7ffe19e2ffc00001fe0000000000000007fffffffffffffe7e77efef
  | 5, 14 => 0x1c01c0001e0f8f000c01019ffe38fff3cffffe001fffff83f81fff81c0ffffc3f9fffffffffffffffe67fd7fffb1ccdb666596fefcccafdfdfffffffff3cfffffffffffffffffffff81ffffffffffff800003fc30c000787980030
  | 5, 15 => 0xfcffc0079e0fbf0ffcff79ffffffffffffffe0001e2f3ffffffffffffffffffffff9fffffffffffffffffffffff1f0048180681833005000080000000000001fe00000003f3ffdf9ffdffff3ffbfffffff803ffc03fffff807ffff
  | 6, 0 => 0xe0ffb00000000ccffaff80039fbeccfbedfe000000000073c71e1ff83efc3ff3c5ffffe6db332cb737fe657ff2afcffc7ffffffbfffffff7fe3e03f0f03f1f8000000000383f81ffffe003ffffff9fe7fffffffffc7dffffffffff
  | 6, 1 => 0x324801a68010033500001fffffffcb2ffdffffffffffffffff9fe5f9fffffffffdfffffffffffffffe657ffff1c0007ffff8f8ffffff17fe000000f03f001fe01e00033fffffffffffffc3c3001e67fff0000000007fff87fc00
  | 6, 2 => 0xf007ffff803ffffff07ffc1ff6fcff2fce0000000003fffffe0001c03ffffffff9fe7fe00000000787fe7f800000007ffe0000ffff0007f9ffffffffffffffffffffcabffffffffffffffffffc5ffffffffffffffff87fe7fbff
  | 6, 3 => 0xe0ffb7e7f97e7ccccacde55fffc0fffffffffffffffffffc001ffe79ff3ffc33fffffe7fe3c3ff3fdf878678bcfffffff87e0000ffffffffe1fffffffffffffffe19fffffffffffffffff3ffffffffffff8e3ffcf3fff878678bcf
  | 6, 4 => 0xfffffe66596e6ccccacde55ffffffffffffffffe1ffffffffffffffffffffffffffe7fffffffffffffffffff3fffffe07f8007fcffff0fffffc604133041200060620404073c71ffffe003fffffc5fe00000000000000000000000
  | 6, 5 => 0xe0fe0787e0703ffffffe7e7fe000000000000000000003ffffe000000033332b36007fffffc3ff3fdfffffffffffcffc787fe7fb0000000001f9ff8f0fc0e07e1ff9fefcfff36dff965ffb3332b3795000003c3f00007ffff803f0
  | 6, 6 => 0xfffffffffffffffffffffffffffff0fc0e07fffffff003ffffffffffc0ffffffffffffe6d800000007fe657fc00fffff80780003ffffffff87fe000fffc0ff9fffe1ffffc00001ffe78003ffc3001fe7fffdbfffcbffffffd7ffff
  | 6, 7 => 0x1c01c0f00c0e00001e01c0c3ffffffffffffffffffffe7f07f03fffff81fffff803fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffffea92ff514ffffeaa1ffffedd12554001213fd5437eb87ffffffffffffd5557d4e8f92ab6fffff850fffff567f9fea92ff514ffffeaa1fffffa3f81e1f81cad57fc3f9f9dbf7feaabae4255557c4c00
  | 0, 1 => 0xb7effd5575c84fffffdfae1d1fc0f0fc0e56abfe1fcfcfffffffffffffeaaabea747dbf7feaabae427ffffefd70fffffffffffffaaaafa9d1ffea92ff514ffffeaa1ffffd20400aaa28dec000008147fffffffffffffd5557d4e8f
  | 0, 2 => 0xb7effd5575c84fffffdfae1fea92ff514ffffeaa1ffffdb552400001ebc00002a6018b80fc3c0fc6a5500780c0ce85407828072b55550fe7e60000000000000aaaa0ac5c24aadb555d6003ffffd58b83efefb77efbfffe7e77efef
  | 0, 3 => 0xab68057580000aaf00001fffffffffffff5555f53a3e4aadbffffe143ffffd59fe7faa4bfd453ffd500054e8f92ab6fffff850fffff567f96e892ff5149a9feaa1bfff3a1501e0a01cad55543f9f9ae78e157cf1fdf878678bcf
  | 0, 4 => 0xff5497fa8a7ffff550fffff6fdffaaaeb909fffffbf5c173c70abe78fee828328547ae284155451fdf828078bcfff5497fa8a7ffff550fffff2556dfffff0a15555e00a3248001fea28143fd54159fe7ffffffffffffd5557d4e8f
  | 0, 5 => 0x58f142af9e37bf0f0cf079e4b9b6888a2909999959b483ffffffffffffffffffffff8055b402bac000055780000fffffffffffffffffffffff6fdfffffff9a95555f13a3000000000000015554158b85bf7feaabae427ffffefd70
  | 0, 6 => 0x5c5aaaaaebbfbf05a3f179ffffffaaaeb909fffffff5c3fd525fea29ffffd543ffffc955b7ffffc287ffffab3fcff5497fa8a7ffff550ffffe4b9b6cccb2dcd999959bcabfffff555d7212aaabea600747f03c3f0395aaff87f3f3
  | 0, 7 => 0x5c5082aa8a3fba0000a151f91f40f0fc0656abfe1ecfcfffffffffffffffffffffffc955b7ffffc287ffffab3fc5cf1c2af9e3fbf0f0cf179fd1fc0f0fc0e56abfe1fcfcffffff555d7213ffffffeb86d1924ccd348c9999a990d5
  | 0, 8 => 0xb74497fa8a6f6ff550dfffcb9a3055d347f7e1a11e2f3edfbfffffffbdaaaabe27475bf7fffffff7b7ffffefffe5cf1c2af9e3fbf0f0cf179ffea92ff514ffffeaa1ffffdb7f6db9f65fbf73f2bf7f5ae78e157cf1fdf878678bcf
  | 0, 9 => 0xa3041550004040f0500e861d1fc0f0fc0e56abfe1fcfcc02ada015d600157ffd58b87d7fb7fffffbdfffffff3ff80aa0787e000055ff0567e1fffffaaaeb909fffffff5c3fd525fea29ffffd543fffff47f03c3f03958055054283
  | 0, 10 => 0x92ab6fffff850fffff567f9fffffffffffff5555f53a3c5eafe1f5fe352aaabc0606747f03c3f0395aaff87f3f3e8fe0787e072b55ff0fe7e64b9b6cccb2dcd999959bcabfd52554001213fd543feb87ffffffffffffd5557d4e8f
  | 0, 11 => 0xffffffd7f5fafffffffffe741dc0a0ac0800abfe1bc5c000000aaa28ded5554159ffdbf7fffffff7b7ffffefffe5cf1c2af9e3fbe0e0ce171ffea92aa000909feaa1ff5c120400aaa28dec000008147d1871ea830e020787987430
  | 0, 12 => 0xb7effd5575c84fffffdfae04b9b6888a29091111513003a3d01e1e01cad57d43f9f992a24b31043736622066f2ae8fe0787e072b55ff0fe7e62e0120f0141a95400003032dfbffdddf7b9aaaabe270512a24b31043734400044e0a
  | 0, 13 => 0xb7effd5575c84fffffdfae1fffffffffffff5555f53a3c9736d99965b9b3332b3795747f03c3f0395aaff87f3f3b74497fa8a6f6ff550dfffc4b8b2ccc30dcd998919bca89512598821b9b755437fbd2e78e157cf1fdf878678bcf
  | 0, 14 => 0xdefbefffffbfbffffff77ff2556dfffff0a15555e00a33f1521eaa29fefd5543fdffa4780143c0195a8780783c3b7ee97ffea6f6ffff0dfffc9020000000656000004000edfbfffffff353fffff7ffe12e6db332cb734444544e0a
  | 0, 15 => 0xe85407828072b55550fe7e7fffd2fffd4ffffffe1ffffc00000aaa28dec000000147ffaa4bfd4526a7faa87fffc58f142af9e37bf0f0cf079e4b9b6cccb2dcd111151382a4aadbffffe143ffffd59fe7ffffffffffffffffffffff
  | 1, 0 => 0xffffffd7f5fafaaaafa9d0791f40f0fc0656abfe1ecfcdb5524aaa29ffc00002a74792e6db332cb736666566f2a92ab6fffff850fffff567f8b9e3855f3c7f7e1e19e2f3ffffff555d7213ffffffeb82e78e157cf1fdf878678bcf
  | 1, 1 => 0xa54497e2886e6dd550dfff40156d00aeb000abffeac5c3a3f814b5a914157fc3f8be12a24b31043736622066f2ab7efffffffef6fffffdfffd6fdfffffffded5555f13a3973c70abe78fefc3c33c5e7f47f0282b02002aff87f170
  | 1, 2 => 0xe8ff6f87f5f2b55ffffe7e7ffffffafebf5fffffffffcfebfdbfffffdeeaaabea147ffaa4bfd453ffffaa87ffffdefbed5575880ffffff72e1ffffffffffffff5f5ff3f3d20400aaa28dec000008147f47f03c3f0395aaff87f3f3
  | 1, 3 => 0xff5497fa8a7ffff550ffffeb8a10555147f7e0a01e2f3c00000aaa28ded5554159ffc955b7ffffc2877777a23ace8556f8295f2b5555ffe7e7475efaaaeb8081f5fe1d0c2dfbff555d7213fffff7eb85bf7ffffffe6a77777e6fac
  | 1, 4 => 0xfffffffffffffaaaafa9d1f6fdfffffffdedfffffbfffadd125fea29bdaa800227472e78e157cf1fdf878678bcfffffffffffffffffffffffff5fedfffffef7ffffffcffffffff555d7213ffffffeb85bf2ebffcf37b7ffae6fffe
  | 1, 5 => 0x6d5492aa8a4d400000a9d18b9f7d55fff7f7e1f5fe2f3fffffffffffffffffffffffb6aa4800003d78000054c03ffffffffffffffffffffffe4a892dd514fff988819bebffd525fea29ffffd543ffffa45db402bac848055790001
  | 1, 6 => 0x31a552af9e454f0f0c58f99d1fc0f0fc0e56abfe1fcfcd73c70abe78fee828328547fffffeaabae427ffffffd70defbefffffbfbffffff77fe0000000000000aaaa0ac5c3a1501e0a01cad55543f9f9fe7fe3d7ff3fdfaffe7fbff
  | 1, 7 => 0x5cf1c2af9e3fbf0f0cf179eb9e3855f3c7f7ebeb9eeffd204000000042555541d8b8ae78e157cf1fdf878678bcfff5497fa8a7ffff550fffff6fdfffffffdedfffffbfffbfd525fea29ffffd543ffff80000155451bd800000028f
  | 1, 8 => 0x92ab6d5575b2bfffff562e7fffffffffffff5555f53a3edd125fea29bdbb910337d7507703c3f03112aff86f3f25cf1c00514080f0f0cf1280b8a10555147f7eaaa1eeffd73c70abe78fee828328547fffffeaabae427ffffffd70
  | 1, 9 => 0xab68057580000aaf000004a892cc410dcd988819bcab7befbffffefeeaaabe8547dbf7feaabae427ffffefd70fffffffffffffaaaafa9d1fd1fc0f0fc0e56abfe1fcfcd20400aaa28dec000008147c2d54bc3f00422aff82bff0
  | 1, 10 => 0xfff5d7ff9e7fffff5cfffffd1b80f0d80e56abba1fcfcd73c70abe78fefc3c33c5e780000000000002aaa82b1706dfff80575faf00aafa98076fdfffffffdedfffffbfff853870abe78bcbc3c3345e77ffffffffffffd5557d4e8f
  | 1, 11 => 0xa30e3d5061c045f5f35eae1bdf7dfffff7f7fffffeeffc42850abe78143c3c3141e625f81d6bc0d97ad781f87c325cdb666596e6ccccacde552556dfffff0a1ffffeacff173c20abe28fefc3c03c5e7ef2843fd451fdffaa87bbff
  | 1, 12 => 0xffffffffffffffffffffffe4b9b6cccb2dcd111151382bfffffffffffffebebfe7e7fffffffffffffd5557d4e8f5cf1c2af9e3fba5a5ca757e0156d55fff6f60155e00a3edd125dc821b9bfd5437fbd4955b7ffffc287ffffab3fc
  | 1, 13 => 0xfaff6ffffff7bffffffe7fffffffaaaeb909fffffff5c173c7001450203c3c33c4a05bf7fffffff7b7d7d7ecfceff5497fa8a7ffff550ffffffffffaaaeb909fffffff5c09736d99965b9b3332b37957faa4bfd453ffd500054e8f
  | 1, 14 => 0xdefbefffffbfbffffff77fffea92ff514ffffeaa1ffffedfbff555d7213fffff7eb8747f03c3f0395805505428325cdb44451484ccccacda404b992ccc90dcd999819bcabffffffffff352aaabea74636fffc02bafd780557d4c03
  | 1, 15 => 0xa30e3d5061c040a0a3088016f9b6ffdb6dedffbb5bfffbfffffffffffffffffffffffffffeaabae4255557d4c00b7cdb7fedb4d4ffddadfff9f4a80ff514ef7feaa1fcffc0000000000000000000000494493ff6d8287feed2b3fc
  | 2, 0 => 0xab68057580000aaf00001f9ff8f5ffcff7ebff9feffc95125100012133110336900055b557ffdbd805578028f920007fa8a050ff550567f82152cddfbe0a1f9f9ca8fb2dfbfffffffbdbbbbbf37d712e6db332cb736666566f2a
  | 2, 1 => 0xe8fe0787e072b55ff0fe7e7ffffffffffffffffffffffcd5125baa29bdbf150377f736aa4800003d7aaaa87fd736d549000007af55550ffae629c3800a28101e1e19a2503a3f81e1f81cad57fc3f9f9c955b7ffffc287ffffab3fc
  | 2, 2 => 0x92ab6fffff850fffff567f80156d00aeb0000155e00003fffffffffffffffffffffffffffffffffffffffffffff25449000006a60000089804b8a10555147f7e0a01e2f3cd7b7dbbf7d353f3f3b77f67ffaebffcf3fffffae7ffff
  | 2, 3 => 0xb7efffffffef6fffffdfffcbfe3f5ff3f7fff5e1fe3f3f6840066208464880008042a408000000084800001000125cdb646516a6ccccacde45fffffffffffffffffffffffffffffffff353ffffffffe7fffffbbbef7355557d4e0a
  | 2, 4 => 0x90ab47affe050f5ffc567f9fffffaaaeb909fffffff5c297bedf9fe5b9b77feb7ffd3eaa4b75453fffe2a07efef25cdb666596e6ccccacde55461c7aa0c38081c1c61908000000aaa2814000000014612e6db332cb736464564f0a
  | 2, 5 => 0xda1001988211933110321aa4bdffccefbdcd99ddf9bca89736d9b96dbdb3332b37976d5db7ffffc287ffffbb3fc254496ea8a7ffcc440cdf5e4a892cc410dcdbaaa1bfdebffffffffffffffffffffff92e64b03203532266066f22
  | 2, 6 => 0x5cf1c2af9e3fbf0f0cf179f6fdffaaaeb909ddddf9b483fd525fea29fffe9403e7e792e2c9130c3736060464f0a25cdb666594c4ccccacde504bdff88aeb90999ddf9b48173c70abe78fefd7d73ddff92e6db776dbffe666566faf
  | 2, 7 => 0xb7efff777dee6fffffdfef56fdfffffffdedddddf9beb89736d91945a9b3332b37917fffffffffffffffffffffffffffffffffffffffffffffb4640333442326666064355b552400001ebc00002a601e5090488104848181891011
  | 2, 8 => 0xaa00056000000aa000001d7fc7fafc3e5ebffe7fdfcfa3f81e1f81cad57fc3f9f992e6db332cb736eeed6ff7a25cdb6eedb7ffccccacdf5fffebafff3cfffffeb9ffffc9512598821b9b3110337957ffffffffffffffffffffff
  | 2, 9 => 0x25449662086e6cc440cde55ffffffffffffffffffffffffffff555d7213ffffffeb83efae957cf3fff87867cfcf4c508000003ab00000a10064b9b6cccb2dcd999959bca85c07e1e07e352a803c060652f7dbf3fcb734455544e8a
  | 2, 10 => 0x92ab6fffff850fffff567f9ffffffafebf5fffffffffcedfbfffffffbdbfffff7fff12f7ff33bef7366777e6f2aa7cfbf7679ee6cfcfbcfe75fffffffffffff5555f53a3fffffffffffffffffffffffae7df557ffdfdfaffffbbff
  | 2, 11 => 0x25effc4575c84cceefcda41fea92ff514ffffeaa1ffffffffff555d7213ffffffeb87fffffffffffffd7d7fcfcfdabb6fffff959fffff767fadaa9200000f5e000015300c97bff99df7b9a22abe27057ffffffffffffffffffffff
  | 2, 12 => 0x25cdb666596e6ddddadfef46f9bfcfcbfdeddd99f9bcbbfffff555d7637ffffffeb8d1d7beaabae020555784400edfe9787e07af55ff0fffe6d0a8000000e56000015000cd7b7dbbf7dbdbf3f3b77f736fedb63e8bd7ee7e57efe3
  | 2, 13 => 0x6d549000007af00000a98064b9b6dddb6fffbbbb5bffffa3f81e1f81cad57fc3f9f980000000000002aaa82b170fffffd5575c84fffffffae16fdbefffbededfffbdbfff8d7975bbe79bdbf3d3377f77d7fb6aabae007ffffff170
  | 2, 14 => 0xe8ff6f87f5f2b55ffffe7e64b9b6888a2909bbbb5bf5c05c07e1e07e352a803c06064955b7ffffc287ffffab3fcfffffffffffffffffffffff441c5aa0c38001e1e61c0c368c9244492000cccd4c82812a24b31043736622066f2a
  | 2, 15 => 0xa5efb7e7f96e6ddffadfff4b9e3855f3c7f7ebeb9eeffc000000000000000000000051871ea830e020787987430b7efffffffef6fffffdfffd6fdfffffffffffffffbffff68c9264692424cccd4c868feaa4bf5453fffeaa87ffff
  | 3, 0 => 0xfffffffffffffeeeefedf5f6bdfefdffededfbffdbfff9b7f6db9f65fbf63e2be7e5ed1924ccd348c9999a990d525effe677dee6cceefcde55b46493334d2326666a6435400000aaa28dec00000014792f7ff33bef7366777e6f2a
  | 3, 1 => 0x6df496e7887efdcf40fdfd6902000000021222220641440c00e140060102800c020052f74bf3f43736eff86fffa5cf1c2af9e3fbf0f0cf179e0156d00aeb0000155e0000173c70abe78fefd7d73ddff92e6db332cb734444544e0a
  | 3, 2 => 0xb7efffffffef6fffffdfffdb42002200000066220641424aadbffffe143ffffd59fe00000155451bd800000028fa5efb7c7f1484ddffadffe1fffffaaaeb909fffffff5c05807a1e07e342a803c04065bf7fffffff7b7ffffefffe
  | 3, 3 => 0x92ab6fffffb7bfffff567fefbfbeddfbeffff9f9dfbfbc9736d111452137776b7eb82e78e157cf1fdfafae7bbff00ab68057580000aaf000004b9b6cccb2dcd999959bcabfffa5fffa9ffeaaa82a747fffffeaabafd7fffffffd73
  | 3, 4 => 0xfffffffffffffaaaafa9d1e4bdffccefbdcd1155f1382a4aadbffffe143ffffd59fe4955b7ffffc287ffffab3fc5c5082aa8a3fbf5550f77fe4bdffccefbdcdbbfffbfdeb68c92444920008889480002ef8e957cf1fff878678fcf
  | 3, 5 => 0x92ab6fffff850fffff567f8b9f7d55fff7f7e1f5fe2f3fff76dffb6dfffff76bffffb6aa4800002420000054c00e8fe2f87e1f2b55ff3fe7e6b9e3855f3c7f7e1e19e2f3e02ac9f9fe410377fe959fc742a03c140395aaaa87f3f3
  | 3, 6 => 0xc8fa0787e032b55ff0f67e690649002492120044a400064aadbffffe143ffffd59fe7ffffeaabae427ffffffd70ff5497fa8a7ffff550ffffe42082000008080000011003fffff555d7213ffffffeb812e6db332cb736eeed6ff7a
  | 3, 7 => 0x25cdb44451484ccccacda40b9f7d55fff7f7e1f5fe2f3e8c38f541870103c3cc3a1812e6db332cb736e6e56ef6aff5497fa8a7ffff550ffffffffffffffffffffffffffff68c926669a464888948042ffff4bfff53ffffff87ffff
  | 3, 8 => 0xb7efffffffef6fefefddfdc00000000000000a0a00c0c24aadbffffe143ffffd59fe4955b7bbbec207ffffab37825cdb666596e6ddddadfef44b9b6cccb2dcd999959bcaa4aadbffffe143ffffd59fe7faa4bfd453ffffaa87ffff
  | 3, 9 => 0xda324999a6919323253018ab1e2855f3c6f7e1e19e0f3ffffff555d7213ffffffeb8742a03c140395aaaa87f3f3ffffffffffffffffffffffeb8a10555147f7e0a01e2f3fffffffffffffeaaabea747dbf7ffebfaf537ffffefff2
  | 3, 10 => 0xff5497fa8a7ffff550ffffedaa9200000f5e000015300d71420aaa28fefc1403c5e7f47f03c3f0395aaff87f3f31701b0781b0d4aa00a018192556dfffff0a1ffffeacff09736d11145a9b3332b36917ffffffffffffffffffffff
  | 3, 11 => 0x25cdb6eedb7ffccccacdf5e0000000000000000000000173c70abe78fee82832854792e6db332cb734444544e0a92ab6fffff850fffff567f891e0050f00656abea1ecfcd73c70abe78fefc3c33c5e792f6fb33aeb736676766f2a
  | 3, 12 => 0x1701f8781f8d4aa00f018182e03f0f03f1a95401e030337befbffffefeeaaabe8547b6aa4800003d78000054c0325cdb666596e6ccccacde54b9e3855f3c7f7e1e19e2f3f79421fea28feffd543ddfffd7fb7ebfaf95fffffff3f3
  | 3, 13 => 0x50090000008400000018004b9b6cccb2dcd999959bca89512400001a980000226015bf7ffbbbef737ffffeff7a25c59666186e6ccc48cde544b9b6cccb2dcd999959bcabfffff555d7213ffffffeb836aa4800003d78000054c03
  | 3, 14 => 0xe8fe0787e072b55ff0fe7e642082000008080000011003ffffffffffffeaaabea747fffffeaabae427d7d7fcd40a30e3d5061c040f0f30e861b46493334d0206666a6435173ef0abff8fefc3eb3c5e7fffffeaabae427ffffffd70
  | 3, 15 => 0xfffffffffffffffffffffff6fdfffffffdedfffffbfffa4aadbffffe143ffffd59fe2e7df557ffdfdd0557d0a8f481000000010900000200032556dfffff6f7ffffeacffe8c38f541870103c3cc3a187faa4bfd453ffffaa87ffff
  | 4, 0 => 0x25effeeffffffcceefcdf5f2556dfffff0a1ffffeacff000000000000015554158b85bf7fffbfef737ffffefffafffffffffffffaaaafa9d1ffffffaaaeb909fffffff5c173efaabffefee82abe8547f47fb7c3faf95aafffff3f3
  | 4, 1 => 0xa30c3550414040f0d20e861d1fedf0febe56abffffcfccd7b7dbbf7dbdaa2a3a27477ffffffffffffd5557d4e8f00a140051400000a0c000016fdfffffffdedfffffbfff802ada015d600002abc000012e6da2228a426666566d20
  | 4, 2 => 0x92ab6fffff850fffff567f84b9bfcccbbdcd9999f9bcaba3f81e1f81cad57fc3f9f9dbe6dbff6db7b7766566faee8fe0787e072b55ff0fe7e62e03f0f03f1a95401e03033ffffffffff353ffffffffe00000155451bd800000028f
  | 4, 3 => 0x2aa8a272000000051cb9f7d55fff7f7e1f5fe2f3f6aedbffffe567ffffdd9febefefa22aaa427e7e77ed60b7efb7fffb6f6ffffadfffd2556dfffff0a1ffffeacff24aadbffffe143ffffd59fe7faa4bfd453ffffaa87ffff
  | 4, 4 => 0xffffffffffffffffffffffe00000050140a00000000033ffffffffff353ffffffffe7ffffffffffffffffffffff25cdb666596e6ddddadfef52556dfffff0a1ffffeacff05c07e1e07e352a803c0606747f03d7f53bdaaff87f3ff
  | 4, 5 => 0x35edf44555484fcfceddac00000000000000aaaa0ac5c3ffffffffffffffffffffffb6aa4800003d78000054c03fffffffffffffaaaafa9d1f2556dfffff0a1ffffeacff12040000000424000008000c955b7ffffc287ffffab3fc
  | 4, 6 => 0x1701d0781e0d4aa00c0181800000555146f60000000a3e8c38f541870103c3cc3a1851820aa8002022faa82f570fffffffffffffaaaafa9d1fffffffffffffffffffffffd204000000042400000800082804800000420000000c00
  | 4, 7 => 0xab68057580000aaf00000b8a10555147f7e0a01e2f3edfbfffffffbdbfffff7fff00000155451bd800000028f25cdb666596e6c8c8ac9e144b9b6dddb6ded999959beb80028a001860000028c00007faa4bfd453ffffaa87ffff
  | 4, 8 => 0x1fffffffffffff5555f53a3c00000aaa28dec000000147b6aa4800003d78000054c03b7efff777dee6fffffdfef5fea92ee410dcdfeaa1ffdebe9501fea29deffd543f9fffffffeaabae427ffffffd70
  | 4, 9 => 0x2aa8a37b000000051ffea92ff514ffffeaa1fffffebf81fffa9deffffc3f9ffed1820ccc308c9998a190d5da324999a691933335321aadaa92dc510fdfb8a81fbfac9736db9b65fbf3332b37d5fffaeaaa8a2427ffae7fd70
  | 4, 10 => 0xfffffd5575c84fffffffae1fea92ff514ffffeaa1fffffffffffffffffeaaabea747ae78e157cf1fdf878678bcffffffffffffffaaaafa9d1e0156d00aeb0000155e00002dfbfffffffbdbfffff7fff2e78e157cf1fdf8f8e79bdf
  | 4, 11 => 0xe8f407878072b55f50fe7e6dbfb6dcfb2fdf1151553a2d73c70abe78fee828328547fffffeaabae427ffffffd70000000000000055550562e00000000000000aaaa0ac5c3fd525fea29ffffd543ffffae78e157cf1fdd050650a8f
  | 4, 12 => 0xfffffffffffffffffffffffffffffafebf5fffffffffcffd525fea29ffffd543ffffae284155451fdf828078bcffffffd5575c84fffffffae1fffffaaaeb909fffffff5c2df36dffb6dbdbff76b7fff12e6db776dbffc444544e8f
  | 4, 13 => 0xdef1c7ff9e3fbfff5cf77fe90200111042320000040217fffffdddf7b9bfffffffbd12e6db776dbffc444544e8f25cdb6eedb7ffccccacdf5e4b9b6cccb2dcd9b9b59fce9b7f6d1154521373f2bf6b00000b4000ac000000780000
  | 4, 14 => 0x25cdb44451484ccccacda40b9e3855f3c7f7e1e19e2f3c00000aaa28dec000000147fffffeaabae427ffffffd7025cdb666597efccccacde57fffffaaaeb909fffffff5c2dfbffdddf7b9bbbbbf379500000155451bd800000028f
  | 4, 15 => 0x92ab6fffff850fffff567f9fffffffffffff5555f53a3fa3f81e1f81cad57fc3f9f9c901248c134081181a81014ff5497fa8a7ffff550fffffb46493334d2326666a643568c105540010102800022002d08240c0348c9100290005
  | 5, 0 => 0xab68057580000aaf00000b9e3855f3c7f7e1e19e2f3e4aadbffffe143ffffd59fe76aa4bf1443f7eeaa87fffbfffffffffffffaaaafa9d1f4bdf6a8ae2909bbff5bf5c0973ef999e7b9b333af37957ffffeaabae427ffffffd70
  | 5, 1 => 0xffffffffffcd4fffffffff9d0a80f0500e56aaaa1fcfcd2040000000424000008000ae79e557df5fdf8796f8bcffffffffffffffaaaafa9d1e4b9b6cccb2dcd999959bcab68c926669a464cccd4c86adbe6dbbb2cb737feed6ff7a
  | 5, 2 => 0xff5497d2807afff550fffe7461c7aa0c38081e1e61d0c000000000000015554158b87faa4bfd453ffffaa87ffff00000000000000000000001fffffaaaeb909fffffff5c3fd525fea29ffffd543ffffdbe6daaa28a427feed6fd70
  | 5, 3 => 0x5050050281d1fc0f5fd4ef6abfe1fcffc00000a0a00cac000000141ffffffffffe6a7ffffffffc25cdb666596e6ccccacde55fea92ff514fffdc881dbebfa3f81e1f81cad57fc3f9f992a24b31043736622066f2a
  | 5, 4 => 0x25cdb666596e6ccccacde55ffffffffffdedfffffffffbfd525fea29ffffd543ffff80000000000000000000000edffb7e7f97efddffaffff7d1fe8f0fe8e56abff9fcfcc00000000000000000000007faa4bfd453ffffaa87ffff
  | 5, 5 => 0xfffffffffffffaaaafa9d1e4b9b6888a2909999959b4824aadbffffe143ffffd59fe00000000000002aaa82b1706d549000007af00000a98060156d00aeb0000155e00001b552400001ebc00002a60180000000000000000000000
  | 5, 6 => 0x25cdb666596e68888a89c15ffffffffff9a9fffffffff2df36dffb6dbdaaa22a27477faa4bfd453ffffaa87ffff25cdb666596e68888a89c15fffffaaaeb909fffffff5c28c385541810103c3c03a1812a24b31043736622066f2a
  | 5, 7 => 0x48f002af8a37b50f00f079ffffffffffffffffffffffff23e81e1f80cad57fc3d9f980000000000002aaa82b170defbefffffbfbfafaff179ffea92ff514ffffeaa1fffffffffffffffffffffffffffae78f557cfdfdf8787f8bcf
  | 5, 8 => 0x48100000000000000020001b46493334d2326666a64357a3f8141581cad57fc3f8b992f7db33bcb736677566f2a25cdb666596e6ccccacde544b9b6888a2909999959b48000000aaa28dec0000001479af6fb77efb7b7c7c76cfce
  | 5, 9 => 0xab68057580000aaf00001fffffffffffff5555f53a3db552400001ebc00002a601f42a03c140395aaaa87f3f3fffffd5575c84fffffffae00000000000656000000000f68c926669a464cccd4c86af47f27c3f2795aaffaff3f3
  | 5, 10 => 0x92ab6fffff850fafaf50798fbfbeccebadcdf9f9dfbdabf3d71ebe79fefd7d73fdffef7df7ffffdfdffffffbbff7dfdf6efdf7ffececeedf5edbbb6cccb2fdf99995dbcafb7fedd9de5b9b77febffbd74ff0bc3f0397aaff87f7f3
  | 5, 11 => 0x8882119000000010bffebafff3cfff5541953a3c00000000000004444048287fffffffffffffffffffffffcffc7affe7fbf5ffcff7ffffffffffffffffffffffffffffffffffffffebebfe7e7ffffebffff3ffffffe7ffff
  | 5, 12 => 0xdefbefffffbfbfafaff179ff5fedfffffef7ffffffcffffffffffffffffebebfe7e7d1871ea830e0207879874301701f85015884aa00f01801dbbb6fcdb2fdfbbbb5fffefffd75ffe79fffffd73ffffffeedbff6dbffd544554e8f
  | 5, 13 => 0xfffe97ffea7ffffff0ffffffffbefffbeffffffbdffffffffa5f5f81ebffffc3fff9fc7fa3d7ff3bdfaffe7f3fffcfe87afea7fbf5ff0ff7ffbde38fff3c7f7ffeb9eeffe48001fea28142a800001467ffffffffffffff7f7fefef
  | 5, 14 => 0x1401c0281e0d0a000c01019ffebafff3cfffffeb9fffffebf81fffa9deffffc3f9fffffffffffffffffffffffff7dddb6eedb7fffcdcafdfdffffffffffffffffffffffffffffffffffffffffffffffc10516a830c000787983030
  | 5, 15 => 0xfcffc7affe7fbf5ffcff7ffffffffffffffff5f5ff3f3ffffffffffffffffffffffffffffffffffffffffffffff1200481806810220050000924000aa000001feaa0ac5c3f7ffdfbffdffff7ffbfffffffa4bffc53fffffa87ffff
  | 6, 0 => 0xedffb54571484ddffaffae0fbfbeddfbefff5151d53a3f73ef1ebff8fefd7ff3ddffffeedbbb2cb737feed7ff7afeffefffffffbfffffff7fe2e03f0f03f1a95401e03033ebfdbfffff143ffffff9fe7ffffffffffffffffffffff
  | 6, 1 => 0x224801248000022500001fffffffffffffffffffffffffffffdff7fbfffffffffdfffffffffffffffffffffffdefbefffffbfbffffff77fe2402d0f03f0a15401e00033fffffffffffffebebfe7e7ffff4aaab02427fff87fd70
  | 6, 2 => 0xdafb6fffffb7bffffff67ffdbff6fcff2fdf1155553a2fffffff5fd7ebfffffffff9fe7fe282ba2407affe7f97092aa07ffea050ffff0567f9ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 3 => 0xedffb7e7f97efcceeaedf57fffffffffffffffffffffffffd75ffe79fffffd73fffffe7fe3d7ff3fdf87d67cbcfffffffd7f5c84ffffffffe1ffffffffffffffffffffffffffffffffffffffffffffffffaebffcf3fffd7867cfcf
  | 6, 4 => 0xffffff777dee6eeeefede55fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe97ffea7ffffff0fffff040412204100006062040437befbffffe343fffffddfe4955b6aabac005555780000
  | 6, 5 => 0xfaff6fd7f5f2bffffffe7e7fea92aa0009095400153003fffff555d7213bbbbfb6907fffffffffffffffffffffffcffc7affe7fba0aaca951ff9ff8f0fe8f57ebff9fefcfff76dffb6dfffbb32bb7d7c955b7ebfac007ffffab3f0
  | 6, 6 => 0xfffffffffffffffffffffffffffffafebf5fffffffffcfffffffffffffffffffffffffeedaaa28a427feed7fd70ffffffd7f5fafffffffffe7fffd2fffd4ffffffe1ffffe4a851ffe78143ffd7159fe7fffdbfffdbffffffd7ffff
  | 6, 7 => 0x1401c0a00c08000a1e01c0c3fffffffffffffffffffffffd7fb7fffffbdfffffff3ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 827 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 827 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 827 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 827 then wireAt i else 0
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
  | 6 => 11
  | 7 => 608
  | 8 => 388
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf9009b8bcc600834bf40d2faba2c5bcea7f9c59b8de81edf846c4b5e834807d05cb52d154a8180af19da1b23
  | 7, 0 => 0x16d9da4616a045db1566e6f214c20e4a1467593813f7d32513f182571399e5af1306919e12e1a7ed1268610c12344f22122445001221086011ed677b11bef23911baf47f10cb24df10215d4f0fd0eae90fd04d310f3ad1d20eb4685e0ddfc2d80d69f8b30cebf57e0cd142340ca67d530c7697f70c51f0e90bffd62a0b20270b0ae507220ac65b250a6e173a0a4627ff0a448bfe0a27a3d70a04f852098bc15f0975d7d209380fd408d25643079798d606eb5efe06ce89bb069f90bd05f4b6be05adbcb6056a15c80508f76c04f27c6e04bc783904b784ae048b09aa0469870f039d8bc80285c8da02451e7e02364a0801dfc6050195f83c00ddacaa00d8554d
  | 7, 1 => 0x2b57d14a2a9d141729d8b8d129bbf25329a144a829689b07294e8bb328f77bf628ab0abf287f38ec283e128928370b7227b71d7427b0a806279a93582795f4ba27848d5326cf67d326bde4b62699e7922690bff925b09a14255e7f55254d36b0253a3e04252e773f24e08d7224d2d63e249f76b323f4142323d66c0123bd7fd6237cdf75220049b521aab8b821811b9d217042062133f62820e5525020cdd0012095c4822057ef31204a0829202c095d1f88a60e1f545e271ec5cdd51de9b2d51dd37b561d5ce7251c9b82401ad303bf1acd78dd1a7d1fc81a7b5e1e19a37236195f3bea193520121931313f18c41f8318780cfb17d0b1b817c643f816fee696
  | 7, 2 => 0x497468f2495f0b0c490f5ab548eba98648d1af47487a7262452fd3f8449cab7f43eeb5a243c02be1435449374238d4a8411cef864062af313fa462ac3f341a963e87bd2c3e2400eb3e06d4c33db5a0413da1925e3d7fd1de3d79f0be3d6446dd3d459d153c1d7d8b3ac8ab9f39b5888339a231d33994500d3926d0fb37235dc336e9b4de357581233539ee0d347febe2343e2e1c3431acea341521d8335a973e330fd5ca3293c93d32607e9c3254bfcc3202a677313a5c5430cc821c306c487630166e862fab20bf2f3b37e52f2ce4cc2eecde952e8bd2fe2e51cea52e44bd4a2e2af0ab2df7d7e62dc2dfc42d964cd22d3c4e342d0125432ba14e5f2b6264c4
  | 7, 3 => 0x66991e5365cee4de65a550f965a07173647e4f7464320024640b0b2163e67dd563e0daa3638ebfe462e1516562ccf2c46252273e6220231a61f528b461b8fef35fc444005f58cc9f5f4ccf1d5f24a6265ec9c80b5e7a48b85d9fa41b5d81b6995d2738d75d2251fb5c75eba05c35b7855c2887bf5c19f3645bf685265b72c7095b5bdba75aa9b19959cbb9135991bd9f5991b0c859775ad4595d752758ff5b2157fe302e57b36da4577cac465756bf36566cd1dc54f0ea98543f07e953f4d42853d69f4a53877f185225c30b51b27c0b508cb8124f794c924f3dc68f4f29e0d14ddd2f934c7b214e4c76b6584be2eb4c4bd466e34a9105ab4a4638e34982a83a
  | 7, 4 => 0x800163fe7ff7c77e7fefb15a7f7740317f1ebabe7f16c98d7f03fa247e36f1407e1a41d17dfe23147dab24af7ceb1ffd7b694c667b6057077b3c6fc47b2cdee67b2665c67ae5581c7a9013887a7d51517a4dbe1a79f6d0847843119678273e62774daf8576d780d6762e75cc7542fefd7514a647744b2fc67420d8ed740f871773fad5ba731dec5972f059f3728c1df77265fc277261ed79722f1a6071b92228719899b97187a637705096566def1a866dc9ac696d9071996d3548756d0f56f16caaddd26c543ca86bdbbe3f6bc734426ba53ddb6b606f4e6a77f3216a7398016a31dc946889e073680d38bc67fe6ecb679e9220679d2e7c6770f19466ea5593
  | 7, 5 => 0x9b65e7b79b53d81d9a9a9c9d9a5a1d339a3a2cdd9a1675e098d5e95c987f3c6597457b0a973c9ebe96d95f65969f2afe9661c83b956f33f7950e478c93e0da4193646bf0928f37499117501e90f27a009085ce4d9066cae38ff1716e8fcb74758faa386b8f9cdb348e70a8f48e1e8e358df3f5888df2c8258deb1aab8dc0fb368db6e1138da15e9c8d67acaa8d6196138d5a122c8c5bedf68befe1b18b41cc588b05909f8afb01f28a6c67b38a11c34589a81592890a1709890870db87e6404787a8c8a686a9c1b586a6bff6868e9052860986fd85325e86846045eb84408b8683b5fb2482c7909582bdd06b82af60f1829bc4ac8269d18281f164978031dae5
  | 7, 6 => 0xb3e0c6e7b3a760c3b398956eb3467aafb2de4f3db2ab3aa7b288bb04b21132e4b1e2c690b14d27d4b12b8a76b1209a82b03607c1b01f7f16affadb47afb0dd90af18598aaec08c48ae532b4aae42d19aae320383ad222919ac52b293abd1ae2fab658904aac1d3c5aaab4b85aa66fef0a9873909a8a488f4a89574a1a84c7657a7d3d57ba6233895a5b70c88a5285e4ba5131d6fa4e9eed6a46037bda454e127a3f4557ba2e7a993a20951b7a1dd5d1fa1b94fa8a144e972a11191f4a0ef8ea5a0d8e4b1a0b572eaa00a0aa49f9ed0dc9ee8402f9eb04ee49e57715f9e3937269d693aad9d2c109c9d1ccf2c9cf1bbca9c76cb349c6c5b109c542b6c9b69b2ca
  | 7, 7 => 0xda208f12d7eff94dd66adc9dd621e117d5f55755d5c22955d53a5323d4f9c91cd4a27a0dd40fa247d2239776d1f036bad0070b00cffe75a4cf1008b0ce428ef9cddc2cc9cd88a925cd221a8cccf611f9cceb452acc76e58bcbc0b069cba16045ca0578e5c9c41893c994b0ecc952a32ec8024131c7d6cdfec57678aac4a68e92c45af3f8c439c78cc412c2bac3f6374ac2a5a972c25b691bc219a844c1816788c11c134cc0ad0e6bc07bc497c03691f8bf9eb5febeb18fb5be28080dbd343ab3bd0f724abbacd4a2baa2c51eba28122bb9b383c1b99d2edcb98de3f4b89c9b0fb7a087e6b7599c14b725aa10b6b87180b678c9cab5f12616b5c738d6b5c72fce
  | 7, 8 => 0xf323f456f29d48ebf0efa983f0c94cbff0af8180efc8a02fefb97255ef03871eeefdf988eec995ddeeaa50fcee232b98ec95637bec3446d8ebf8487beb693e5beb5b6847eab87239ea86bbdde9fc7404e9e44460e965b42be8d49d57e8b7d65ee888e5d8e804970ae7ff7344e7c40904e772088ce6d02b6de5fdd998e59e1bbbe56d3d5be4cb9d88e43165f4e3d1af63e30f56ece2e37376e2e25028e2134819e13cfe9de13c0a65e123dac1e11b01c6e0df838de0b62dfedfcc4edcdfa6d682df5e8ecfdf0e1470dedfcd84de8292f4de6f68a2de635fcddc48edbadc3ecb7bdc2f9540dc1e7956dbb068d3db89aee9db80ec10db640746db4e918ddb126aab
  | 7, 9 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff6babe3ff27f417fefc7330fef5b678fdd7a6affdb3b671fd5d2f32fcef2995fc86c718fbb3eaeffb7d8017fb7b65c8fb762a92fb48ea22fb1d43cff905cab7f72cb833f6819ca5f674c7e6f5c9ffdaf5aa601df55246cef4df953bf4c76597f4a87c20f4737d4cf473714bf35e7998
  | 8, 0 => 0x254a64ef24ebbc022406283b23ba19b02337f35b22a83ace227957f71e6c691a1dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d1a3c9bce1a0a90471795e897165c071915d59321158378621383d22813753dcd12dcf8021203cd3d11f56dd8113370610fccaf800fc3b1df0f597a970f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0e0815b50dd52f760d82bce40c773f860c0d30c80a318f1509d68ccf08f35af2089092cb0833f08107db97c807c4f17b074f616d069910f8068a02260611f02b060e483705dedabf053879fc04d926380449746d03b7b65302aad2c502364b0c0225911700e490f200e34df100ddf2a3000825aa
  | 8, 1 => 0x4b8bd0864b68370a493fdda9490f85aa48729a87475dbbe84732c7a146710d20455186bb4518904744fac76444bce07c43007ac442a966054127055141082a1641063c8740fbaa5140656172404f1c0b3ff68f7c3f2081f13ef803273eeef4383e95daab3e050c1e3dd5d1c13d79f0be3d64d1663d5b38783d4653de3cecc7523c5a87423b7a38d33a93fdb63a5d6d8d39b58883386f3fd6378e462f375cae6736749073360eea8235758c3a353ad8eb343d60ba330fd5ca32f7a62632ebe7773281b02f31cd2cc22eaf12402eada9342e4d59812dbc729b2c1b908a2b745f432a709c1529c14690298a64c92946da2728775138281f54352795f4ba26404a90
  | 8, 2 => 0x767fbeac75835276757c98e974c2d76b74b531aa73f5bfea73d84285722f1a6071ed8a3970c409cc701cc08b6ff842d26fe334a96fdeeb236fc605806dbc6b376d9071996d9049156be756ea6aa615616a865dcd69dfb6346992b6f7696c7d4d687be4eb686b79bd6820446d67fd978d670c27f96673a3f3658d4dec653f837664fe0ced64ea79b163e0daa3638ebfe46379968f632cf89862df2e2261ea5a3f611f4c95610435b360e2837260b4fdac5f0070025e7a48b85d9313835c4f4d0e5c19f3645b642e405a07587a586cdc5d57071c3856f6dacc56e8bb2355ca6f1f548865cf547a381d53f2a6e153a138d55169f3c25146eedb4ddd2f934d092648
  | 8, 3 => 0xac905a35ac03c689ab658904aa179779a9873909a854886da8249728a7d86a90a7d6ccb2a787170ba624e046a503ab16a4219285a390573ea31aba40a2801d8da11191f49f665d639f1e214a9ea809f79e6b37349e2ebeaa9d88b8ae9c2db8489a2e810c9980045f988a940b96d0746a9676bde995cf9faa95a5e4029501a0859422854893ed392e92e93b1e9222e77090bdf7528ed83cbc8e6174548dbb17a38d6196138c564a1f87eccaff878bfb7786ca8c4985096e75847d64f584515c6283f51b8582fcaaae81c436db8162dfe3800163fe7fd0a08c7f3218677e1a41d17df89e587d7af2fe7cd1c3137b9511f57b42f7367b0689127a73dcc5769239d8
  | 8, 4 => 0xcd087d4bccf611f9ccc2315bccaea0ebcbf8a2e1cbc2a3a1cb644391cb4cccc0caff024acaea6e3dcad798a1cacc134fca61dc07c8d4d1d4c8200e9bc7b2b977c6961c3bc65c11b6c5d12534c57106b6c439c78cc401c7bcc3fbbc62c3c94e1ec319c056c28895cfc2838668c23db30dc1c961a3c1a17268c11ea7c2c0847af0bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be28080dbe137c31bd803bb0bd343ab3bcb2b5c1bca839f7bc493651bbe65413bb57e24fb8d96746b8acea46b893fc46b87c35b6b873dd03b64c94f2b5f3d32ab2f317fab29d1a79b1c03c6db1209a82b074c118af18598aaec60e88ae13f666ad2b887facd12ef0
  | 8, 5 => 0xfb7dff07fb692170fb443382fad91c3efa8ae9a3f9cf5244f98822def83aaf27f6b1a46cf6288c93f60d202bf5c820e0f4d53b27f3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f110d2ecf0cb414aefced22eee7ae469edd61869ed407379eb937f53ea52f08fe79942e3e682d354e5b9d19ce4f1973be3693597e2b31bb3e2a438f4e1daa23be052c65fdf752a01dd82e64bdd4e61d9da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7a55292d7202886d70629ebd6d9413cd5785759d544fd3ed3803890d33ae6d7d3360f72d2ef6187d2cc32a8d292fa8ed20732cdd12c9509d0a04b2cd037d80ccfa4eee7cf2bfc21cdaa8891cd2c68a3cd221a8c
  | 8, 6 => 0xff4ee851ff1600c5fbb07c3ffb7f6cb6
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x58400008010000048400001410000038400000a100000184000000001000000080084100000000000002100004304021080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10000100000
  | 7, 0 => 0x66d9834c5b5675a96563387366515432
  | 7, 1 => 0x66cd3625ca3353689893535252596573
  | 7, 2 => 0x6333c63354a3a54a33656dc547513864
  | 7, 3 => 0xb861356b56336cc3d325d6a7c1663563
  | 7, 4 => 0x355936653a64366b63623335526d6c6d
  | 7, 5 => 0x381dd65356136d636665b33566635135
  | 7, 6 => 0x86597653c926a6337646669635365537
  | 7, 7 => 0x7375556633a3c435339d534536631345
  | 7, 8 => 0x55a69636505b53a379555966c3c35564
  | 7, 9 => 0x3a5746a53b656638c55666b62492c6c6
  | 7, 10 => 0x19c3c663b33b34575488a93662626566
  | 7, 11 => 0x64b431a55365c36555bd368536545c56
  | 7, 12 => 0x66d5566591513a336366355736551dd5
  | 7, 13 => 0x6362b6a86353763831362ab23a5333c6
  | 7, 14 => 0x8333b56365233c333363533b33859966
  | 7, 15 => 0xd6634963b36673565533d63466a53dda
  | 7, 16 => 0x375365555996563c615c536363437333
  | 7, 17 => 0x663286a5545663a6369cca5433546366
  | 7, 18 => 0xbdb33583566355153325656168aa8b34
  | 8, 0 => 0x396535d6653665369833536552633375
  | 8, 1 => 0xb376655353d553a5653313356663c633
  | 8, 2 => 0x3575336333336333c3533334b9356335
  | 8, 3 => 0x766cb56653535363354956355433a566
  | 8, 4 => 0x3a3332369633b33337c3653338a35935
  | 8, 5 => 0x635a6633533b536335635c5835358323
  | 8, 6 => 0x563326363356353364c63bd336d33356
  | 8, 7 => 0x58363d23354556363566536663533363
  | 8, 8 => 0x56353733634357663365353633633535
  | 8, 9 => 0x63c563323533c366335339353636d966
  | 8, 10 => 0x32b34673336a5335a6333633653a8433
  | 8, 11 => 0x33366665836333362335563663368d5b
  | 8, 12 => 0x656d
  | 9, 0 => 0x3333333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_544 : ∀ i, 544 ≤ i → i < 551 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 544 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 551 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))))))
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
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2387 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 2384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2387 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576)))))) (range_split (range_split (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720)))) (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))))) (range_split (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 (range_split z7_1312 z7_1328)))) (range_split (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 (range_split z7_1456 z7_1472))))) (range_split (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 (range_split z7_1600 z7_1616)))) (range_split (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 (range_split z7_1680 z7_1696))) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 (range_split z7_1760 z7_1776)))))) (range_split (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 (range_split z7_1904 z7_1920)))) (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))) (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080))))) (range_split (range_split (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 z7_2144)) (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224)))) (range_split (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304))) (range_split (range_split z7_2320 z7_2336) (range_split z7_2352 (range_split z7_2368 z7_2384))))))))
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
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1170 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 1168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1170 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))))) (range_split (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008)))) (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 57 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 57 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281920771063031841838208153078988800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104757__k11_aux

theorem PEqualNP.Outside.V_meta_104757__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920771063031841838208153078988800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920771063031841838208153078988800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104757__k11_aux.upper, PEqualNP.Outside.V_meta_104757__k11_aux.lower⟩
