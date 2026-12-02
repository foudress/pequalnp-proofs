import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126057__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaaccaacc
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x3333ffffcccccccc3333ffffcccccccc3333ffffcccccccc3333ffffcccccccc
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xaaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00cc
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xfff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff00ffff000000ffff00ffff000000ffff00ffff000000ffff00ffff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafcaafc
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3333fffffcfcfcfc3333fffffcfcfcfc3333fffffcfcfcfc3333fffffcfcfcfc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x333300ffffcc00cc333300ffffcc00cc333300ffffcc00cc333300ffffcc00cc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfffc00fcfffc00fcfffc00fcfffc00fcfffc00fcfffc00fcfffc00fcfffc00fc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff00fffff000f0ffff00fffff000f0ffff00fffff000f0ffff00fffff000f0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x333300fffffc00fc333300fffffc00fc333300fffffc00fc333300fffffc00fc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3333aafffffcaafc3333aafffffcaafc3333aafffffcaafc3333aafffffcaafc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 9), (10, 2), (8, 9), (10, 11)]
def r1sG : List Nat := [0, 1, 1, 10, 8, 10]
def r2sG : List Nat := [2, 3, 9, 2, 9, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233854466]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34af6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_50
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (16, 18), (16, 48), (50, 18), (50, 34), (50, 48)]
def r1sG : List Nat := [0, 0, 16, 16, 50, 50, 50]
def r2sG : List Nat := [2, 32, 18, 48, 18, 34, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [55191168745986]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc435e44ba7e781e89d91fdab639ee085
  | 4, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20000000200000000500000005200020002000340014000000028000000280004000400040004
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x429a10d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38031fc3e70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa2395aae35
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_50 == dom_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 5 := S_50.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_26 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_28 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_56 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_13

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 0, 4)] (by decide +kernel) (by decide +kernel) low_50

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (10, 2), (8, 24), (10, 26), (16, 18), (16, 24), (16, 48), (50, 18), (58, 26), (40, 32), (42, 34), (50, 34), (40, 56), (50, 48), (58, 56)]
def r1sG : List Nat := [0, 0, 10, 8, 10, 16, 16, 16, 50, 58, 40, 42, 50, 40, 50, 58]
def r2sG : List Nat := [2, 32, 2, 24, 26, 18, 24, 48, 18, 26, 32, 34, 34, 56, 48, 56]
def mpG : Nat := 0xffff
def pool6G : List Nat := [64021755724290]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 2
  | 4 => 28
  | 5 => 62
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8a19bd1714f4f64a
  | 4, 0 => 0xf23c27fde2632eaadbac8cc8d0d856a9b8088b61a964429ea250d14ba053b7a69ff50da86e42983760471b5658b478b0565f419e5625a1d34ef003a549df5ed444a7a1193c90e68a3b38e3ec341e2fdd2431880322054b431b3a39f70d863f3a0cea218e0b6140a407cef569024dc038
  | 5, 0 => 0xf4911456d60916b7d0d856a9cf074846cab89c70c86a053fc668b0f8c0294cc3b6f26b97b46862b9b384d419b0fe4baca7da44afa48f6966a2c6dbfea123a2cd98ad8da5969ae9a5938ea95e84f48bc681a9d3c57e4eebb1785b6ef8769223f671983b8a700f5aa06f26fcaf66383af161bf42375bbef9d059b170e857e82288565f419e5538142c4c3906574b61587f4568f6ce442f851e4340e7743c0939fb39a8a7db35df6cb52e0d71ed29442c832736583c21ace4d81e34789a1bd657a31b47b30715dc187a1225ef0f0d863f3a0b4df6860b274dbd0b18c3f0048e2057046a0da903d5d6a602c263b601544ee5013b055d00f19af3
  | 6, 0 => 0xfb5682bad2fd553fba082a5bb6f26b9781e510196a067f6b4c3906572736583c1d5f388d1bd657a310d86e840d863f3a
  | 7, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80808080808080901010100000000000000000808080d0500000505000080808080202020341414140000000280028002800280404010104040101
  | 0, 1 => 0xa0800000a080001414000414140004028002800280029010101010101010000a0a00000a0a00000001414141682828002800280505000005000000
  | 0, 2 => 0xa0a0a0a0a0a000141400000000000000828280008282d05050500000404002000a0002000b41414140000141400028280000000505050005050500
  | 0, 3 => 0xa0a0a000a080a0141414141410141282820202828202404000004040000a0a00000a08000000014140000140282000002800000000000000000505
  | 0, 4 => 0xa0a08080a0a000140014141400141682800002020000505050405050504a080a080a080a0840400000404000000800080008000d05050504040404
  | 0, 5 => 0x28282828202000050505050505040420202020000000141014101400140282828282800280000000500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1010cc20403
  | 4, 0, 0 => 0x472ca408910c45d61cd40811d545011cb40841d344811d14090207408f04c408e047410c34a40811cb408c34b404c2ca408920741011854
  | 4, 0, 1 => 0x80418d480118b40891cb410130a43c11ca409f1074784046474170a409b04740811da409904745811d84
  | 5, 0, 0 => 0x960472d401011ca40a41011d42123046574404729400811cb40901231d421011e2508404761405d604740841c635427411cb508404785570841cd508404c2d520811cb5
  | 5, 0, 1 => 0x123047294008734b40011cb290210130a50840472d428c11cb50811cb45501011ca55c45811d4212604750022011d024011cb5084587354212504758021011d5e0840475
  | 5, 0, 2 => 0xa422011d400891074084581314210734b5084a811d691011ca5084047154274404c50842011d429811cb580210735601011ca5084047a14010734a48020472d429c40475
  | 5, 0, 3 => 0x811c62d6d084047500404c29022440475b021011d6911604754821011d4210132255c21011d4210730d58045811d4210132b5020101190204730b5
  | 6, 0, 0 => 0x901011d4008404740840471957084047508404771421011cc50840472d60084047500210735001011ca40848c11d400811cb4
  | 7, 0, 0 => 0x840474
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdb14db0000ebd3e0dbebff00ae1cf70b
  | 0, 1 => 0xd300d3e351e324eb2c1f00ffff1cd300
  | 0, 2 => 0xffe0d3002cffff1400e3ff1f2c00fffc
  | 0, 3 => 0xff1cff1cdbf4d300d3002c1cd300001f
  | 0, 4 => 0xdbe0ae1fd300fffcff1c00e000e3ff14
  | 0, 5 => 0xff00fff42400ff1cff1c0003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b3518000048e3f81848fc82a2580732
  | 0, 1 => 0xa378e7fa5da7e4ca1c07037de2d8e2d8
  | 0, 2 => 0xfffae0805c87fc875c87fc871c02e3f8
  | 0, 3 => 0xe3f8fffffbfd0330e3f81c02a2580005
  | 0, 4 => 0xfbf8be5fe3b0fbfdbb7de0c84482ffb7
  | 0, 5 => 0xffb2ffffe482ba58feda1c07
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 46 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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
  | 4 => 28
  | 5 => 57
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd9bab88ee4c9b3bd2fd553fbde0fd06a7da44afa123a2cd93306d848e6c4fa487893ada840a8b2972ba41ce66383af16374d8135b89050157e822884f4c7e014e1d21103dc672513a292b0939a8a7db39328e702b0465fe23a0af021d5f388d1bd657a318a46c340d1025cf048e2057
  | 5, 0 => 0xfb5682baf39db464dd3d5b49d7bb23d4d2fd553fc089ddd3bc2f3210ba082a5bb0cdb3a3a30b3694a14678529961fec5960915b590ae3df685cbc80181e510197cda8e897644c9a875403e9a717f4f576a067f6b6612986f60ea6672600a6ef65ed914ca5b3a51d2594e9ccc56e6f957563554a8556ec0d54ff457fd4b42de06487f7b2845b866083981e06830d4870d2c8491032c3a02322c22113a28582eb223eef55a22b924ce1f310f2f1ed32c591d5f388d1bac6aad1a9bd5af17316c9213db13d0133129de10d86e840fc991340ae00cd30644dd2c02e12cbf006ae14d0044dd0c
  | 6, 0 => 0x5ed914ca4b42de061bac6aad
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84005080481000000400000308000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x712631d0dac80dc8da088
  | 5, 0 => 0x4916d24e01706d2486498416
  | 5, 1 => 0x249a55908a45849b6c2
  | 6, 0 => 0x92
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 62 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 62 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 8 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 8 := S_58.noCircuit

def isoMv_30 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_60 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (0, 32), (10, 2), (12, 4), (14, 6), (8, 24), (10, 26), (12, 28), (14, 30), (16, 18), (16, 20), (16, 24), (16, 48), (50, 18), (54, 22), (58, 26), (62, 30), (40, 32), (42, 34), (50, 34), (44, 36), (46, 38), (54, 38), (40, 56), (44, 60), (50, 48), (54, 52), (58, 56), (62, 60)]
def r1sG : List Nat := [0, 0, 0, 10, 12, 14, 8, 10, 12, 14, 16, 16, 16, 16, 50, 54, 58, 62, 40, 42, 50, 44, 46, 54, 40, 44, 50, 54, 58, 62]
def r2sG : List Nat := [2, 4, 32, 2, 4, 6, 24, 26, 28, 30, 18, 20, 24, 48, 18, 22, 26, 30, 32, 34, 34, 36, 38, 38, 56, 60, 48, 52, 56, 60]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 8
  | 4 => 96
  | 5 => 899
  | 6 => 1053
  | 7 => 222
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xded9d9e9d20c5a4bcf150ea0a48424de96df9e574a703025101a7b1a0e1750da
  | 4, 0 => 0x892c0b1f86cf568f8537a00a835f5db682ee471980295b9d7d7a6edd7bd5e11379dadea17502b40771a6de736f88630f6e4ee14965c0b20d634e027f60eed3755ac680d956060db054ba11b45193632c4d5ae4524ccec0db458c1cdd43cd166b42eaa6343eb1b67c3d97002e3b22e8af34e0929f321611783140bd5e3046aaa42c253d66270b21ec26f1bd4d2422f08522cb4ad8227b63511f1f974e1dbcdca31d68c0c91ca706fc164c5e4c155abe3714ff0ec01400693c1204b2a01003cf8d0fc43a420f82ab920f67bee30e178eaf0dd8412f0c4cfc730be2624f09e80f84096c5dcb0781cecc0638722f02b88b0d025d29f20245a2ac00e183850050aad1
  | 4, 1 => 0xfeb29d41ec85d54aeb5f96ffe5bcad29e41e9fdce26aec68d836c02fd1355362d06c66afca4aaff3c68d3007c65c45dbc2022d6abb5b6711b734f49cb37fa5a3b352ab2fab87fa46a5d180d6a2443fdca1ae08b7a04c0c1396df9e5796d091a69578351694ba549592a7858c91dc59778ff4fae88c7cfec98c6dd3f58c417c88
  | 5, 0 => 0xa1e9aa909d2ce3509c642ad09ab8d6509a9e649099c52ab094acf7c0942315d08d8a11608baaece086c53f9083b6e8f08153a2207f6539507bda4d4079de148076d7adc073d83830724031306ffe8ae06d245ba06cdd10706648d12064877370639d41805be3e2305b5b15a05b160f70595f2ca057ae56d05742103056e0cb6052b58a6051b2aec04661e66040665ce03f20d2603deb8a303c9ae36038b1c25037bf65f03660287034d010b03482c8c0338d64b030295d502cafc5f02afcbfb028d6e32020d7ef201dce02301b1090d01abbd3c0151acb000eab0180085bbbc0041c951002655080024adec0016eb8400099c190009757600053ab000013b15
  | 5, 1 => 0x148fb43914160a8413a2d607138431db134f6b39131a9f5012f4bbe712bba81a12a55da1126c4d431232435a122742a3120ec54c11fcd5af11cf9b4c11ced04b117a6d5c1172c9fb1153b12d10df3dd010ad3df4109d157710871b5d10327b531031d2d3101c081f0fd476750fccf8070fc43a420fb936cf0f558f940f45ab120f3cde7e0f2ded530ef851c60edfad130edab3650ecf69b10e725d730e5ca3420e4492f70e311d910dede2770da803360da30a4d0d8bb6740d3d166c0d27fcaf0d07e0390d067fc20cfa0e540cf7ef400ce714fe0c7affb90c2b9abe0c1065950bbf4e860bae2dad0b459d2b0ae835e20acd79f30a95d0570a8690e00a212b54
  | 5, 2 => 0x1e7b47641e68b2ed1e6856ad1dd2de041d9eb4181d8e44e31d7906fb1d5e29a41d27f8571d1b4e531cec34631cd7df0b1cb1ab461cac98e81ca4bd681c9821f21c67ccb51c5b7f321c2f6a4d1bd5a4181bbec1b01bbda4211baa96f01b77b8921b27888d1b1a41391afdb48c1ae1abf71ad8e98a1a9fe57f1a8afe021a5a9a1f19f600da19e4420f19b72d1619b6745d19ad5d0419a67a5819785b9c193c295018f5b04418e8b90618bfe6511876250f18454d0118114477179b8b39174fcc0616f7b2ba16c24ec916919f2616906828163f2d0e161cdfed161b48eb1614be1f1602d05315a3d98115798a2c1524db4815114b1914f2f7e614dd102914b98afd
  | 5, 3 => 0x2c78e56d2c78573d2c30b2c22c0fda232c0346bc2bc162312b93ae172b7c3cb52b4f73b22b1cab0d2ad7dfd42a704a062a56cb162a415bf12a1beedf299be38f298de9d9293b0daf2901c0a828e566482882d2c82844220528311b7b27fa2e1c277a3abc275aff0c26e4cab926b131082674e03a263aeccb2622c38c25fe4fc725cc5cd924b7eaf32433218124319f1d241c0f042410365f23f5cd5f23e5d2a923e4e18523d9472123b5fae9239d981423685a1a23486008233d55b52332956122d0abd322c499652279a7162271b741214a9cf9211914b8204ebb66204be7fa202bd8901fe877711fc4656b1fa15c361f4d45e31f242a5c1f0eeae91e9fbfaf
  | 5, 4 => 0x394e4590393fb6363938349e38e62a8738c23de438bd608938bd03ed38a7e374386beac9386708dc38594ea2385560b93800cef637e5e27837c0756637af9de736d0e41136bdca27368dce35366e83a63645c943362099eb35e8a88c35dc274b34221af63408b65733d3f66c33ba6688335ea8bf330e4de83218fc8831ff1f1b31dd763e31be965a31be00753193b69631845a80314c655e314801ea313eb793313cfab33139e98f30d9c12b30d5533d30bf4e9e30bb85f43073e0e0305bab1730366b603022b99c2fddb4732fada0ad2f9cde872f4446d72ef0488d2ecbeefc2e63981a2e35096c2df5b01b2d5c7aed2d4a6e112d45fe712d1323af2ce5c1da
  | 5, 5 => 0x44af187d4489e7fb43cb6cca438031f74367042042fe54b842ed052542af9eb642acd66e429b101542834749427da41e427bc83b424c9f6542123842420af80b41e2930d41de3f16417ef96d4157b65c41136b344112884640f2cfba40e33b6340c629ac40a3309a400ff4533fdefbdc3f342a2c3f28e1073f22f3873efc20563ecaef673eb28d693e9324bf3e6979193e4265043e21fbaf3df607c43df0f24f3d7d7f743d505a293d41182a3cd9247b3c86dec53c8243f33c6617373c5d80473c3c26e13c36702f3c2042a93b8ba5933b7a2e5b3b3f1ce73b318a033b2562af3b22e8af3ae3ae393ab0166d3a8ee6a43a5c02b939a317c339a0c02e3978bb25
  | 5, 6 => 0x50dc04ba50ac2bf65000467b4ffcf6f94ff2c8464f4e28184f2a35044f2228024ea63f8f4e988b174e6ba9de4e64d06f4e343be04e0c76154dff498f4dabe5944da879c54da0c1bc4d9d13df4d7438cf4d5253444d2d74ca4d2169184d0206c54d0173414cbb90734c9411ee4c7aad4f4c71b6e84c37ab464c1a0dd64c06d1014b5d862d4b36f8974afdf6a14adf4eb64a2b654c4a1a9ab149fdbc2249f9357149d675b949cc0b1649c0a52149b0618649abe0874976a1b04954c77b493828e2490c078c4900bcb548e42d6048e3a36e480e9f2c4781eaa14751e0e34743731746ff3b7d46d62ec1466e0ca3463f621c458c275c4504ebc144ff66b844feb9ca
  | 5, 7 => 0x63c3d03a6302eb316289563c6283e68461b8956861b38cea61a63a6260ef13e660c93f71606f603f6068789b601e727f600de1675e0361e15d67ecf35d5568e75cf7324b5ca79ec05c90a8925c7e22f45bf587635b84b1f05b649ede5b2f51a75ae8adbc5a7286955a6d37ac5a50aab05a4344e259f018fc597b8902595d8250593235d2592838e5591d130559020cb458f60d7d58e53d1058cb5468583500235791ae725758aa6757579a765715225756cac03156c983bd569d8d2256968d5255b325b355a6e017554cfffe551bdb2655023a8e54eea338544e4e2753ad50a353a34aa8535c72b3534eccbf530671cc52b16c5e51f0195a518dafe550e40f75
  | 5, 8 => 0x71a992127194a39d7183a0667155f86d7143f31a710a773f70b09196705d0c427054ce016fc95b1b6fa9cabe6f71091b6ee026c56e9b6eff6e8b77466e4c1fbc6dc3080a6db6bb4d6d7a98396cab67d46c1ca0306bfc2f956beb17c96bc1416f6b3877a26b1b58cd6b024c256adeb3576ab707406aab4f2b6a8b44a96a3d292f6a134aef6a031ca6699e86c26956066d6949adb76921564968f41fdf68dd9c8068b9c4cf68b5a572689a4da467b298ef672a055f66c52754669f39c8669aae346609987565ebf4d665d5af3e6596c2616501be4b64de31c264c2c73164b7d75f649f80156499a097647ddb9264748265646e0a4464050b8b640257ec63df47fb
  | 5, 9 => 0x82e4f1938226b178819a0eb18171190380f8819780baa119804e2af780416466801a738e7fc5b26d7f36883d7f31674b7ed33a167e88852e7e85ddeb7e6bbbab7e29ec877da943a97d80c9477d6de1a27d57ee377d45a71a7cafb2ba7c9e5d917bc35f7b7b5ab44b7a1694b779ba4a05793e597278a6d2ac78a42ebf77fdf6ca77c2c41b77b8b90c76f546fd76aaeecd76770e0f76590c6e7649b62d7647aef575a2c695754db644752be47d74e31c2074a6ba1d74822af1744cbd95743998fa73fff67173bdb918737ebb3e7372d15b733e73e37330177972db6dc372d7ab1772d3d9bf72a8e0e8728e5dc272862e11725c5a937218060a72129e3971fa3961
  | 5, 10 => 0x97d2060897bc481d978a32ba976c3f999627112695727392946ae4d994551dfc944ea254944adf1593b580a69345d6649300238292d9455e92bf5d9a92a7858c922eec01922c4fca9139f4b8910357c29027e3a18fc977bd8f7383e08ecf50bd8de9a1878dc4d43d8dbefa158d92f4448cfdceb48cd7fd578c56a3608bbce21d8bbc96868b35e3208ac4a4db8aba80988a9167e78a791d118a3615eb89ec3e4989c7b91289a5b995898dd67e897e55858979770f892e25b68835bb2a880963bd8715ce0e8648b546863e6ffe861abbbd85ec4df585d3804f85a324a685368fbc84beba9a845064b683fd92f583b78c0a83a0551283968e8c8352d4898321871f
  | 5, 11 => 0xaf94a042af4810b3af1324a4aee0a481aea53290ae6eb0d8ae45f4f2ae199d85adb6e08aada66fa2acfca35aac727b3eac3f998eac24dc4dabf5a02dab80cabcab6fc513ab623569ab48cf4eaabf3743aa927692aa7b1e26aa3fc552a9906e15a8eff818a86f7ab7a840dcf8a80e5a24a7e85b7ba7d0ac18a75f5d7ea703b155a58e6391a4e49bcca4d1756da4ce8adaa4536820a3e6d2d8a361fb8aa3445d29a1d3e4aba196f6aaa11f0c63a0180587a0014c8d9fff3b9d9fbe58799f99b1579f41b2b09f0955ba9ea3df5c9e13900d9e0c56599dcb3e8c9d7191129d57a8af9cb2b0399c7a175b9c078b0c9a8dd2f299e48f319941db8d984dc561981da398
  | 5, 12 => 0xcb318555cb0b9464cac1d7d7ca9239a8c9c16df5c9a5d801c9064b9bc8ebbf23c88d8887c872601bc7ceeb9ac7aa5e2fc6ac9784c678c988c5f3fdf4c5b834a5c59627f4c56ae92dc53d4134c46efcf0c3af0c15c37fa84ac37b74f2c26bec06c1bbec2fc1994016c18cd61ec1497befc13d3653be9ac436be3fc884bdebf676bdc4c4bebd29dd35bc878192bc4561dfbc1ce76ebbfe5100ba7357a9b9e42015b8b7bf54b89ef350b81fa4adb8080d24b7f2ac84b6fb2facb55b1f6cb51bd7edb4bebf14b47cef82b4522135b43d80b0b419b6e1b40eecf8b2e8371fb2e4f128b1ebf11db1d5b858b1637052b101cbb6b06a3d44b01dc617b006d346afe16256
  | 5, 13 => 0xfbc7d744f99cce54f8de2c29f801b70bf60078c0f5fd4df4f5d2d0c7f5140486f4b63c0af418d01cf2d3a633f1de74f2f13f24feef93e931ef447c51ee4be684ee296117edbd07b4ec4d4a99ec3572c3ea8e45beea75e2b7e9118f34e7ee3bdae54db939e54125e0e50b1943e45abe3fe3a64116e3367eb8e222616edd05a34adcc50193dc3ce32bdbd4e5a0da19e750d9f1014dd981077cd8115138d6e1c8d9d6750993d5780a32d4f6cbced486b0eed46d7bc5d44d103fd3733ee5d29c3a53d20f31b5d1e51914d1de8af7d150430ad1242ed1d055086cd01431ced010728dcf8f02d6cd4fd44bccde276bccd26099cc610c5ccc49a753cb96e1fccb65fc8b
  | 5, 14 => 0xfee3ab85fc9d027efbe82edb
  | 6, 0 => 0x79cca92079867eb076b8de8073af0750715047606f4c98506d489cd06bfb5d306afbd02069ebdef0670b70b0667bb34066213db064abe9e064369ff0613459606099ff805f68a8805bc8d1b059086b5057fa431057ad287053c0fbf050aee2104ebd86b048e871c0488d1fe0472bb69046f076004206e2404161d31040f8ba004026b0903fdcd6903f375cc03e87e0a0383aa9d0361ba81034f117d030fb6c902e46aa302ae82c602a599d1028882b8027a4c7302794a43024e7a870247aafc021f3eef01e6c92c01e4754c01d0424901cbdcec01b1090d01689d260166062d01472557012ae32a010504d8006b74420043a3ea0040cc230025ea3900037caf
  | 6, 1 => 0x11c8a4ad117fa3d5114432ce113d7a22113c6f3e111d5ed810fb3928107766161072c227106662df1063a88f103de8d0102e577d0fec31830fcff5290fcf02680f8ab47b0f2477fc0efa62fd0ec110860ea882cd0ea5c5100e46ac9a0e311d910dfb81030ddc2c880dbb77920dba92800d9a8bd10d7e31780d18341f0d07b4dc0cf3e3b20ce714fe0ccc0f4f0c60e1090c484cee0c3ee73c0c12a68f0c0ac07c0bd39fee0bbefc5d0bbe3da60ba50fe50b49a4bb0b3859990acc1d080aa9d6310a97b53a0a641d1c0a527e2b0a03933c09ee013909b1f3f309a1116f098e11a4093444a9092f3118088abbf6086dba790858e18e0838a89a08022d1007b841c5
  | 6, 2 => 0x1be3d1aa1b9275331b79593d1b40efd71b1a41391af76f701ae18bfa1aa4217b1a9512d51a8c94f41a81a9531a77c7a71a59befb1a53d0971a0609441a017a38199e689b199ce5821991130f1968f4261965a1f81919421e1900e65918cd64ab18b9209c189f271717da679e170856d61698adfe168fbb53168e9afa168d1896167340ec162f240e161ab70115ea11eb15d826d015ce39f315ca5b5615acfeeb15a3d98115a061c515a0492c1580eb56157cfb5d154b657a154434ba1543760315114b1914c9bc0a14c49aac149b741214614e89143078bd13f2b9a013f1ffef13c5de99137d07531331ac7c12e27dc412e2214412aeb99512a174f61212d9f2
  | 6, 3 => 0x255adc75252c033724dc54e824c2adcd24772190247086752438efb724385141241ccbec23f290e623cc3c9f23c42e182378bd4b233f3a9823329561230e4ad922f83f9f22dc4a2222bd2937229dc06a226cf8c4226acb1d22474c02223379582218b77b221281742205d5102157aaa621218dda20dfb17120cc5aad20a1408f2078518b207819f520645cae20537a2a2045ccf7203282461ff3064e1fcf918f1fa9078d1f83464d1ef798f01eec9cf41ed45ee61eb856bd1eb560f71e7933131e6b194d1e27298f1e194ab61e0ae9661df015871dd91f4a1d7eb7131cec58821cd7df0b1ccd8d441ca9f0671c76a99e1c62e90c1c44e65d1c1115081c0e900b
  | 6, 4 => 0x2ebb9bea2eb8d72f2ea27b962e44c4e12e3dd9972e2c73f02e2480bb2e1cd8122df117972d91e3a02d29ddbb2d2193012d2095b22cf1538c2cc2cad32cc1be092ca5c78a2c8ff2f92c8e86b52c1d67632c0fc8bf2bfe913c2bd4349e2bc532f62bb691f42ba9bf092b93ae172b5dd8fd2b09e0352a92fe1d2a8caeaf2a702a0b2a59308a2a415bf12a33170b2a1beedf2a0dd3bd29e206dc29b5428a29a36902298f55d0297843ef291fa81029186e5428de30d228c7ad96287c13642851b3092844220527c2f4d22782b9422779b7d9276de57b276895e42729ced126e8400426d6c1b426bd120d2693736b2686acca267190df26002e4725cd785525b8a1e7
  | 6, 5 => 0x3870a98d384b1087383a2e0338344a6e382f2578382d0d6c37f53d4537d071e837a1d8d937868d6337761b5d377584763760653a3701285136bff91f36bcf4db36a4eed635f6d61e35f67f4f35dc274b35d2c0ef35af567e35451bb6352ccc0d351cdba6350b182f34dec0c234cf7d3e34b6dd55348ed73c348acc1b347955b33463a36733ca4af2334ba6d93325fe1432f5f8b732f41ac432cc251032b221f232af39c532ae4c223280db6f327bbae33203dddf31ea5eef31e2e5fb31cca9f431bc07d7319a093631845a80315799cf3156b3a8311bfede30f8fa893043c7ea3019da682fbf12cb2fa8ddb42f3b8ffa2f349df42f21353e2edcc07e2ecfcdf2
  | 6, 6 => 0x448103d9444b92d344461b7f4416d3e643f23ae74320d5ca42d5789941db27d94199e8ef417e52fb417b9a58413ce67c4136ab9c4132573f4123fbbd40d83ead40c049e8408f396d4080ba3b4055d1bd3fffdc803fde550c3fb7c9c53f9d2f8b3f7ce2913f71a1db3f5d803e3f3612d33f2ed2b23f19163d3f0faa7f3f087e6b3f0806c53ecd30613ecbdd173eb1351e3e70ef873e074dc53d9cd4ca3d707d5d3ceec5c33cd2833e3c86dec53c4e7aaa3bf7673c3bf4526c3bda1abf3b46053d3b3f1ce73abac5563ab2cceb3a7fa3203a6e0c623a25d43a39ad5a5c39ac906139710a1739673ad4394bf5503948c5ed3933b75138a963b938a5daff389adb95
  | 6, 7 => 0x50fcc6e850d492ca508691325077f74650495e374fc7d2464fb0e2604f52abc44f05ab8b4eec96be4ecb9eda4eb1a8aa4e41dfb14e2117234e0bb66e4db1f9424d92f24b4d7438cf4ce12c834cd359394cad04f24c678aa94c4b5ef24c4a8f804c48e8644c329d504b84b5434b5e89f84ad6f9334a8b0c974a5d770a4a44cb874a20727349b5bbf449aeb0bd4968b5bc490417a748ceff7348506312483d081e4827baa5482203a6480e9f2c4802599047febe8c47fa1e7647e5178547e319ef47c8ba9c47c0968d47a9fbd2477195a3474a1cb147395e6046d4219f465afb59461c8b6145ed099145e8489345cd20d545631431450ce5d744ff66b844832e7f
  | 6, 8 => 0x5d2abf145ce4cbbd5cc548395cc1619a5caa32125c3d2d6f5c38eb2d5b855a2c5b6c18095b15fa695b12e2675a9b5a295a83d4185a5e5a2d5a5558095a3862225a0c694c59a51d6a59857ed8593106e0592c1ab158c5eb3f58c35e7f58c255ed588ab430581566475801fd9157e9520e57b003c9577d6b3b57614d0957579a76570f68b1570d3c4356e0617956d9550b56d595ca56c983bd56928f37563ac17455ed1f335584fe8f549836425485f4a054706f5a5468d9ed544ccf9654140ee153a34aa8537a43e45345dd7e532718c953079ab85300e36552d249215295bbb052374bc552358bc9521b33c551ae2e8a51a9597651a2249451965fdf516ea4ac
  | 6, 9 => 0x6a5fce9d69a8071f69a49a50697a82f1697606986954d97b6948246b68bc497668b846946819786c6808ccf167f9de9067ad30e96789599f6787a0be6767a3ba670a286566df974d66a8370e6692ab186666dc74663f92a466193291661062df65da34b765d1977c656dece6654269df64e9d73b64e88e6f64b7d75f646285c963ffa30763cb550663c3d03a63ad0e9263891b3c6380b72562c7f7d162b31a8962687bfa6263678662477a7562061a6e61dbbf10614b3815614735a6613e7332613ba03e610f1cdb608a9f4d6076cfa8606f989760681beb5ff990325f6095325f49fbba5f3b9e515e2b8efb5e1b2f245ddaa89d5da6ec165d3a2cd05d392c2e
  | 6, 10 => 0x777045b1776b91d3776151ed772c524b76f2b3ef76a859d57673ba9e76590c6e762096ab75e0b18c75c48b5275614dff7551b770752c2745751cca7f74eb6ee674822af1745954d1744ecc3d73fa894e73cefed673add38d7342df8773161a927308903772fad31c72fa960072cc0b7b72b3eeaa72aa591a71eaf12c71d9c03b71c54b2271c3083d71b099a171a47ac47183a066716ae3dd70a982ef70531b5b6fede87a6fc95b1b6fb6c4606f8b4c7a6f18d2bb6e813bdb6e2c83ed6e1ed8f46e124dd26e10a2af6e060cf06dde0f726d9bac7a6d24e4eb6c8815b16c2f1a536c06dec06bf455b36bcc7b3c6bb12fc66b72dbd46b4a05286b024c256ae7973e
  | 6, 11 => 0x861c190785fda86885d2f2e68494988f8474009a844ce05c84314a68841dfad4840c070383f830dd8396d89b830753fb82ad5218829fc5f68219413181739c31814ede078128e3b580fdfb9c80d7a75580cd162b80b060f580989ef5801a738e7fa3f4fd7f3d5ee47f2997437f0e61d27ecb75c87eb6a0327e4279557e2d4e6b7df248597d915c997d7aacb87d7476d47d1177cf7cf1f8797cdafc457c7279ab7c5493f07c4ebb707c02f0897bbc7ded7b8287bf7b5ab44b7af2d96f7ac876c87ab66eff7aa45ad47a6fd7d779f7c33879d6169079d0db1b79a78aab7996a827798f639c791ae4b578a42ebf783c388878397e15781cdd4a77f0dbed77f06c14
  | 6, 12 => 0x966798649603a4b795d421ec95bd7503959fd6a294e33b39947b45029477902c9444cafc943f86f4942a0d1d93d9543d93949bbe92e0dab592d588d292a03a0a928706f0927e964091a3fccb912a7b6090e3bde69098614b906f09868ff3b6008fd858fd8f1b3ffc8f0c42bf8edb25ef8eae767b8e7576068e70ddfb8e6304858e5e24428d1684a28cdc88a38c76f40d8c740f078c4008aa8c2c9ff48bed265d8bdc23338b37dea68a791d118a5de56e8a0463008a03a44989c7b91289b429df89150d4f88ff49d688da588588a16b1388937c508863be70884e34f2884046a38839a7fd882b296a87a74e918741589f86c65e5286b8280d867c473a862d02ec
  | 6, 13 => 0xa7599c53a757b4d5a6f6b7fda6ad9aaea615f95ca5406aa1a53e5650a53b654ba5076053a4ec9cd2a4d42552a43bc4aea3eaf04fa3907ab7a36a66aba35d452fa32aba4aa2534b17a23cdbcfa19e0cc7a181dde3a16944b8a1659b5ea0ccd7a4a0cb2c81a07c5053a00953c49fdcfc579f9d7e379f6923639f45e50b9f429f839f3b0b0a9e78a8d49e02cf069dcb3e8c9d1a586f9d17cfd69cf4474b9c9d4a0d9c5980089c5782f99c2480f39bf823529b639c509b3e33919ae068b29ad083e49aa83f809aa5df9499fe3e1799fa307999d42fd399b32e4e990d5ab698b6ebee9824dcf197b3ca6e97a5f6109799c0c5978a601c972ceee6972af24a96b4604f
  | 6, 14 => 0xbdf1ad62bdc126debd1dcc50bd04fae8bcd8682bbc8b1cb3bc78d755bc287cd6bc1ce76ebbdfb473bbd686abbb60053abb2d4797bafad075badb3aa3bacdd994bab9b1cfbab92fbeba8e8cfcba77c33fba2b42eaba0a4b06b9dbc58fb9bafff8b96d7f6eb93d5c98b90cd62bb869af75b7a2a8cab76e79e8b7353acdb715f283b7076a2eb64fe6f2b579806ab56914afb4a23299b4882589b327c82db26d1bb8b25ab3acb09b41fdb099661ab0476fefb0387db5af71f368af1d7bd2af0dcb3faebfca3fadecc7adaccd01d8ac3f998eab7df2a5ab39ea67aaf6c25aaaf10976aa9e5d01aa7b1e26aa37669aa956c9a8a956a925a836564ca76750b3a76663cc
  | 6, 15 => 0xdf8881bcdeaaf880dc4ec149dc4cc3b3dc4a21ccdc3fd92bdc12233bdbeb7b3bdb4b17dddb137164d7d8d0e1d7b1a20ad7a932b2d7093210d5ac8046d547a33ed43a6548d39034ccd372282fd2518ce1d11134d3d04908d4d0481906cf68d5f4cf246f1ace46f4b4cda2ca5bccd87294cccc670dcc96b730cc3a1baccb743bbac9e5f907c8e2e6e8c87ea608c71bcb45c6c4ffbdc61a2a54c5f4b069c5cfe48dc5ceb85ec5cda1a8c595b59fc57232fac46aab2ec42e8fb0c3f2941fc3abbc83c345e25fc2a3927fc287ed87c26bec06c15479bac1266826c10de000c00db739c00121b1bfff3029bfab4dc4bf6971c4bf317ddfbecc2b5cbe9e652abe441a03
  | 6, 16 => 0xfc9732f4f95380fff7ea60e9f77c5361f6562d31f3e48b2ef1b9cefff186afb8f1707268f13f24feedc74ee1ed4f052aed2d0843eb39a5a2eafde500ea91e764e9eea853e8243db3e632a2e3e56670ace458b37ce3386da2e2baaaa0e2203333e20dc4d8e1640949e0a9b7a8dfeac8fddfa3c476
  | 7, 0 => 0x36c831cd364db4603490b0e3345551e233f562683392251532c4db0d3163803e2f4a3f3c2f0179542e1ebf902cdb1c992bcc839029fd525229e206dc29186e5428d6cd9d272af6b72470867523777857227553e121bfbc86214c6644209953102078518b1f7c0f2b1eea002e1e20ac6f19a66dcb1943b97d1804e7bc17b655ee16d39e66163958e9156fc06115437603133c174a12f1c33112a14670129cf0fc11f3356d1168d0ce1110da7010c9375f10c692c6106662df0fda308c0f9f7bc20f1004450f0569e00eff21c10d603d620c9289f50bb0ff430ba50fe50b1203990a421ed209ec976e0838bf6e06605fe6064f7d62057bc36f0247aafc0095fe58
  | 7, 1 => 0x6e5e6a026df76dc76d738d916d4e52e86c9c546d6c0304246bf221a06beadd156a97b20168e5567068cf34176787a0be669c8384661d735d655fb6a16505d29364c2a1836454f5736304fc6861e6c5f360bfae8a601e48095dce554d5c0cc67b5b478ae55a72549f5a555809586bdc58582b078f56ccb4fe55ef0eb75467a6c853dc7c3d52d24921523f3cd54d2dc2674cdf4d914cb9d3a64c93db9b4a70dfc04a5d770a4968b5bc49310f4346c45366463c5ecc462e9501456314314515da174466171743ca1e2542e20aab42a4d7b04234885741ac8afc3f3ca5fc3f2ed2b23f087e6b3bba20ad3b4d48c63a5fb8e93a05754b38fce69d38eb2da838289a4e
  | 7, 2 => 0xc6847878c5cda1a8c2a3927fc283c206c17fe893bf456216bef230a9be959525be66fc16b9475bf0b5e6587bb41dda91b26930b2b2517993afb786cead36b41cac1fffb2a962e3a7a76663cca6407c03a62453c0a16944b8a02e17639fd82e499f5840cb9d523bd39c421e9a9774de7896cb22e9958633c393dd575c93bdb5d993787a5492e7664f92d7c9cc915cd8778f4fdf338d99ad0a8cdcff488c55a9f28ac78e468a016f8989b29a0b86d6be7b8634cdb6861b12ef850e409183a83304833f375f8176b97580cc57747e4bf55c7c4ebb707b35d1fe7aa9ae6b76bb935a76a859d5754bf8cc7414286773aa5780736dd1a17284e5f0722e1b31709df2ce
  | 7, 3 => 0xfeb5ff2afd38dddbfa9491ecf6e4c00af4e3fc31ed2bffb1ebaefa78ea45da62e7d44018e501d4c8e3e22931e36f554fe3583137e276f2b0e1607d66e04aa215df8881bcdf87792adee29ef9dec720cedc4a21ccdaa5b390d7c1ea25d5cacec8d1f4c782ceaa3ac2cea83d2cce85b9cacbc489f5c7a31cb7
  | 8, 0 => 0xef945754d1229a47b0c2758fa21300479e7b792b85d3f3cd8159b5297d2307bf616ad6cd4e683ff44a8681084a759e842e159a2620b8053b1a3d9d9101faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800000202020201540154015401548888888aa2a2a2a44444444010101010000aaaa0000aaab5554000155540002a802a802a802a804444444400010001
  | 0, 1 => 0xaaaaaaaa0000000155500041555000422222222222222225555555555545554888800000000000155555554444444448888888880808081111111155545554
  | 0, 2 => 0x8888888822222222444444444444444400000002222a222d555555554545454aa000000aa0000000000000004040406aa200002aa200004444444400000000
  | 0, 3 => 0xaaaa00000000000000015400000154000082aaa00082aaa444411114444111100000000aaaaaaab5554000155400002222222220a0a0a0d050505050505050
  | 0, 4 => 0x88228822882288235554000155540156a802a80002a802ad555550055555500aaaa00000000aaab5511551155115512200a200a200a200d555555555505550
  | 0, 5 => 0x22222222888888895555555444404442a802a802a80aa809111111155555555aa0000aaaa0000ab555555540404040622222222aaaaaaad455545554545454
  | 0, 6 => 0xaaaaa0a0a0a0a0a15554000155500002aa82aa82aa82aa85555555550505050a8a8a8a8a8a8a8a91111111155515552aaa80002a8000005544000055000000
  | 0, 7 => 0x8888aaaa000000015555555555515150888a2220888a2224444555500005555aa88aa00aa88aa015554000141401416aaa2aaa2aaa2aaa5555555500540054
  | 0, 8 => 0xaaaaaaaaaaaaa8a955540001515000008888888aaa22aa2555555554444444400aa00aa00a800a95401540154015002a00aa00aa00aa00d055505550545054
  | 0, 9 => 0xaaaaaa00aaa8aa015401540150015002aa28000aaa28000c4444444454545450000000000020003555400015510000000000002aaa2aaa5554000055540000
  | 0, 10 => 0x2200220022002355115510000000022222aaaa22222220000000055505550aaaaa8a8aaaaa8a9515000015150000088880002aaa80004444444400110011
  | 0, 11 => 0x8888000088895555414155414142aaaaaaaaa802a80555555000000000000000000000a000b5541414155415542a2a2aaa2a2a2aaa4400440044004400
  | 0, 12 => 0xaaaa00015555540154015402aaaaaaaaaa22aa2545450505454505088880000aaaa00000404040404040406aaaaaaaaaaa80004444555544445555
  | 0, 13 => 0xaaa0aaa02220222155551111555511122220000222200005555555500004444aaaa0022aaaa0023415141514151415222222a2a22222a2c444440044444400
  | 0, 14 => 0xaaaaaaa0aaa0aaa000000001555541428282aa828282aa85554555455505550a8a0a8a0a8a0a8a155544445555444448888000088880005555000155550001
  | 0, 15 => 0xaa00aa00000000011154015511540154008802a8008802ad400540054005400aaa8a0a0aaa8a0a15555554155555540008aaaa8008aaaac400440055005500
  | 1, 0 => 0xaaaaaaaa0000aaaa0001555400014142a2a2a282a2a2a28555555555555550088888888aa88aa8955555555554141422222aa222222aa20000000054545454
  | 1, 1 => 0xaaa8aaa0aaa8aaa044455554444555540002aaa80002a805555444455550000a0a0a0a0a8a8a8a80000000000015556a2a2a2a000000005501550155015501
  | 1, 2 => 0xaa88aa88aa00aa0155544444000000000002aaa802aaaaad5545500555455008888888888aa88aa0014001400140016a2a2a2a282828280000554400005544
  | 1, 3 => 0xaaaaaaaaaaaaa0a15541554141415542aaaaaaa80002a805555555550505454aa00aa000000aa0155415541514151400002aa200002a804444000044444444
  | 1, 4 => 0xaaaaa0a0aaa8a0a15555555541415556a802a80280028004444444440404040000000aa000000ab5551554155415542aa22a802a802a805500550055555500
  | 1, 5 => 0xaaaaa0a0a8a8a0a15401555554015556aaaaaaaaa8000005544444455000000a0aaa0a0a0a0a0a000055554000555540002aaa00002aaa5050555550505550
  | 1, 6 => 0xa8a8a8a8a8a8a0a15555540155415402aa222222aa222221111001111110011aaaaaaaa0000aa8955540001414000000002aaa800000005050555450505554
  | 1, 7 => 0xaa00aa00aa0aaa0b4155415541414142aaa2a2a2aaa2a2a555555545555555400020a0a00020a0b51515151514151428282a2a282828281111111100000000
  | 1, 8 => 0xa0a0a0a0001555555555556aaa2aaa282828285555555511110000aaa80000aaa0000155515551515151528282aaaa82828285500440055004400
  | 1, 9 => 0xaaa8a0a0aaa0a0a14541454145414542aaa802aaaaa802a8000005500550055aaaa0000aaaa000a011001100110011282828282aa82aa85454555554545454
  | 1, 10 => 0x88aa88ab5555555410101012aaaaaaa2aaa2aaa55550044555500440000000000aa00ab4141515141415152aa82aaaa82828280001000100010001
  | 1, 11 => 0xa2a2a2a2a0a0a0a155555554000044440000000222222220000111100001111a8a8a8a8aaa8aaa80154015401400142222222aa222222ac444444444440000
  | 1, 12 => 0xaa00a000a000a15555555555515542aa82aa82aaa2aaa5555444400000000aaa0a0a0aaa0a0a00000001400140016aaaaa2a2aa82a280000010100000101
  | 1, 13 => 0xa2a2a2a2a2a0a2a11111555511115512a88aa802a88aa80555055505550505022222222220022000001555400155556aaa80002aaaaaaac444444400004444
  | 1, 14 => 0xaaa8aaa8aaa8aaa0040404041414141622222222222a222d050555050505050aaaaaaaa220022000000015400440156aaaaaa22aaaaaa25555555050505050
  | 1, 15 => 0xaaaa0000888844015400440154000000000000282828000000055554444aaaaaaaa0088008844444444444044428282aaaa8282a2a5555555555440000
  | 2, 0 => 0x2020a0a02020a0a0000000000440046aaa2aaa000000004455445544544454aaaaaaaa0a0a00014141414155515552a802a802aaaaaaa8000000055005500
  | 2, 1 => 0xa8a8a0a0a0a0a0a1554555455541554000000002aaa8888d51155115510551000000000aaaaaa00141400001414141402a002a002a002a5555000055550011
  | 2, 2 => 0x20002020202020000141404041416aaaaaaaaaaa28285555555000000000aaaaaa00aa88aa000004015400040156a802aaaaa802a805555555554545050
  | 2, 3 => 0xaaaa0000aaa00150015001400142aaaaaa82aaa2aa80011555500555555aaa0aaa8aaa0aaa955540154015401540002a802a802a800000000011111111
  | 2, 4 => 0xaa88aa891111111111011102aaaaaaa80002a2a5550555555505550aaa02220aaa022211515111115151110000008080808080d544000000000000
  | 2, 5 => 0x888800008800000000040014000400140002aaa8008aaaa8001000100050005aaaaaa00aaaaa00111100001111001122222aa2222222225454555550505050
  | 2, 6 => 0xa8a8a0a0a8a0a0a1555151515541414000022222aaaaaaa8000000000555555aaaaa8a8aaa8a8a95141514155415542aaaaaaaa82a282a4444444455554444
  | 2, 7 => 0x80808080a0a0a0b4151415141414142aaa00002a8000005555001155550055aaaaaaaaaa88888954015415540154162222222220022000011005500550055
  | 2, 8 => 0x8a888a888a888a88000155540001551002a802a8022002200000505050505050000aa00aaaaaaaa14001400141414140002aaaaaaa80005555555555554444
  | 2, 9 => 0xaaaaaa00aaaa00000154000001540002aaaaaa22aaaa2221100110011001100aaaa0000888800015151555551515556aaaa2002aaaa2004444444445444544
  | 2, 10 => 0xaaaa0000aaaaaa000044000000440000000002a80002aaad55544445544444400aa00aa000000015555515155540002a8000002aaa80005511551155115511
  | 2, 11 => 0xa0b115511551111111002a8022002a80225555000055554444aa00aaaa0000aaab5555111111111112a8880002a8880005555555544445555
  | 2, 12 => 0xab555400004444000002a8000000000001110111011101110aa22aa22aa00aa015541554155555556aaaaaaaaaaaaaa25555554455005500
  | 2, 13 => 0xaaaaaaaaa8a0a8a155115511511151100002a80000000005544555555445555aaa0aaaaaaa0aaab5541554141414142a802aaa800000005544554455405540
  | 2, 14 => 0xaaaaaaaaaa88aa0155555555555555400002222000000005555545455555050000000000808080954015401540155540000000000008888101000001010000
  | 2, 15 => 0x2222000000004444000155540000000028280005500000055005500aaaaaa88aaaa00015555555511100002aaaaaaa80088008d555555555005555
  | 3, 0 => 0xaa00aa008800880155544445555400000002a2a00002a2a5544554444444444008800880000000155115511551000000800080008000805555005555550000
  | 3, 1 => 0x88888888888800055555544555555000000000a0000000a0044004401540156aaaaaaa802a80005555444454544444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10140c60200820c04010398080806301004086010280cc020401980802003
  | 4, 0, 0 => 0x11804300d407808442141007c1a1e4078041a1d400860381b4060680210406004200340780802194010602e064010042c1540a004260b4010400c124060440210407838020d406008020b40500412034
  | 4, 0, 1 => 0x8c8061b40a0c4021040a004160340a0c002104008605e034170041a034010b40210406008022c4118601a064078ac3016415008022940a09026104010a020064010604e1b413094300d40609004104
  | 4, 0, 2 => 0x78e8020d407808722741c00820064118d4020d41b88c020d41a03c0427401004081240a00458034010041a0440a0d802104010d402174170080216418894300d41a0084a0d411804660d412008641b4
  | 4, 0, 3 => 0x1004204340a0088410407808820d407804661c4011002006401004581240a0047e0341f008021040100408104008602e034078607a0641a03c560d400840061240a004780340100416124078ec301c4
  | 4, 0, 4 => 0x1004204b40a12802104078d4023d401004524940a1200210406008200640000802043010400c434239180210405008120640600802104060d8021040a0080204401004304541a008020442200802044
  | 4, 0, 5 => 0x6128021040a008023c4010d4022f40a0080251401004305040a13c041040a008580640000802053060089c1040a00802054128601a0340a0400c03407934020d40a00816064010605e06415008024c4
  | 5, 0, 0 => 0x7844020d3128501e02009814c21f1a8340ca0f00860c05f50797804010b2974b8021a83541e0200858b6a022d0041a1b507804b20d01a83c22182c15d46856088041aa0f1a804aa035120081a1b2a294c02520686d440020083458a14078042c035
  | 5, 0, 1 => 0x1003c1a0601a9b00435008354ba31008cc20a141200802105079ac30582ba808d40d0306d46e020681836a0f010046669507808722234283c48310c0594bc310083436a20010041a6751003ccc3106a99402180800d404640681836a0f0100466635
  | 5, 0, 2 => 0x108830780da83cee02068194ca240106020a34010041a7651000802100b283c02750b00d41e023a0042ca0139834061b5079c86a0138a83ce0390083541e02378042ca0f1c8042c0351003c340d0328d402160186d46802110400ca0f370d4766d5
  | 5, 0, 3 => 0x1a03c2c0601a83c48021c85941e020c058faa0f0c160ae0351a158020d01a89004350b06d404331481836a0f1c920f80d5079ec020d01a8e490010686d41e7a0d0041aa34010042c675078601a790f28d01e660680d41e021c804c0a441a80420035
  | 5, 0, 4 => 0x1a044020d0da83c72481116141e24011ec1aa0f3d8441a0650100430830daa081e1a0083541e24010e4d0a82078041a03522090043508283c02334080d41e02008cca2a02008cc528052e8c4fe180b283c307e0680d41e4a008602ca38078081a065
  | 5, 0, 5 => 0x2e9fc300d46a8511802008414028b0680c36a340f8041a8a50a005120d01a83cdc6436819404880083436a34438041a8651a004780d01a83c22010c05941e010c03438a0f012141a06507890903306aa10627f0c03541e3b088602ca0f33178040d5
  | 5, 0, 6 => 0x7808023349a83ccc0206a494680f11044b0a0148834061b50123c020d0da83cee660d03541e011983520a0f3b9981a0354103c480206a8ec26180686d41e0119980daa1f00860aa0350008c021806a0091e3b0686d41e1830018bea0f008cd1c035
  | 5, 0, 7 => 0x10042c1b2a283c04180689d41e354d83406a0f4d0041a03522004261805a83c4c350083541e010c03532a0f18004660d50780426184c285004970084152c010c05806a0f1a8041a9550780802331e283cd6010c059440310083436a0f012506a0d5
  | 5, 0, 8 => 0x1a068020d0da83c76180b00d4180f0100548a340784c1aa351c844020d0da83c04a250835404355003436a9f07868020d507998941806a83c62011983541e9e0083406a0c10008021054e804300d01aa70d8010680d4ca020086058a96010601a065
  | 5, 0, 9 => 0x7809560d0329843e0106a4941e0d3101806a9d008601a8d507998221806a83c720106aa9488021a80458a0f00980c4035010041a1b24a83c6a0106aa5468240f84c1aa0f00aa01a03507a9c040106aa981e0106a194ba023f834c4a0f012941a5b5
  | 5, 0, 10 => 0x780802b006a83c02180b23541e021c80452a0f088602c0652f008020d0da83cdc8f1d9b54400f330081aa0f578041a03507890223306a83c043506a8d404010686cb6a0f570602c1e51a03c445801aab4681f0083541e3911044b0a0f122b0300d5
  | 5, 0, 11 => 0x78056e0d01a8501eb60103541e245a860daa20078082c0650780430b401aacc02180680d448310c03436a2001158020d51a090b81306a83c02a806a35404010c20436a5d0100466105079b91e0136a8d10eb200835468870083562a0f0083406805
  | 5, 0, 12 => 0x1307c021806a83d7a110083541ebc240041aa441204c301051a1b0020d01a83c220106aed448130c05836a0f1c9f01a035078e5284806a83c02ba0680d472010680c36a0f358602c06507805720d01a82804185c01941e24099901aa02198400c1b5
  | 5, 0, 13 => 0x7889801836aa081e020085941e025f8340ca3406818061b5308803e0106a83c72222c00d41e66098cc1aa24010e41a1b507808441813a808300d3e86d41e010680c24a025f0340c1b50799862180b283c62330681941e020c1f82ca0f330601a035
  | 5, 0, 14 => 0x79b86a01472805920d0186d41e016403406a0f250883058505008020d63a84402180686d4041f068198ea010c0358c8a51703c04010b280802330804941ec5088041aa3462008020d507b0c029106a83d84010680d41e016095406a34008fc1a035
  | 5, 0, 15 => 0x10ccda060da83c02d23017d41ed10083406a6b008601a1b50108c021806a83c02131982d41e0200835a0a0f678c0020d5010059c0d0da83d9a1806b3141ecb1a8041aa341887c020d51a008200665288004010686d43e010c03514a0f120601a795
  | 5, 1, 0 => 0x7998040d31283c02133698941e6e0c1b4faa0f08804661650603c620106a83cf601069e5404010c059aead6010041ac750100466830da83daa660103541e24240d41aa24013241a1b5078d8023306a8d03e010985941ed40c1b40ca34011fc1ad35
  | 5, 1, 1 => 0x1a0081a066ea8d01e0136b7141e37188041aa0200b6c1a1b50780872010828083e0d0336941e02008cdb2a8701004305551f03c040106a91060010c04141e350083520a3b0c034061b5078c4026406a83ccc180687941e0119b6006a0f3588830585
  | 5, 1, 2 => 0x6174040108283ce00106b4153a011983406a010c0351a1b51003cdc0136a83c04df06819422180681836aad0f804300d5220c4021808291002180580d41e010c1b520aad008601ac6507804309801a83c6a3000835468de010041aa31008602c1b5
  | 5, 1, 3 => 0x22009221003283ce0011983541e0206819a0a010684006c751a1983e1306a974b8180680d41e11008358ea610f8041a625010e402160da8d01e0206b3141e6601035c4a0f011001a06507b84040106a880040d0306d43e180681914a0f009481ae05
  | 5, 1, 4 => 0x24004660d0da8501e022103541e021a8583ca0f008ccd0035078906a1106a83c04011998141e310c03598a0f010340ce75000b804010b203c4813198415cc0f010041aa44010e40210507809ca0106a8d1c8020681941e660138c1aa140780820065
  | 5, 1, 5 => 0x41008020d0da83004010684141e020083486a0f010e4766d50a008720108283c02180b1e541eec0083406a0a0100430eb51a03c020d752808307e0686d50ee9008601aa34010580c1b536004300d01a8d0020d7400d404182c15c36a0f010042c125
  | 5, 1, 6 => 0x100592160da9743e180687941e020c035e4a0f78b00306d507bc0481306a83c04017783541e010c3b91aa0f508c0300d5078081a9251a83cee0206b3141e661b84c1aa0f011ec445850f805820d01a83c04390801941e021abb41aa342200820065
  | 5, 1, 7 => 0x7998660d01a83c04016918141e31508601aa0f1a804c05f507805e80d01a8801e26008354ee660103436a141a0082006507868020d63a83c04bf0696d42844010400ca0f00b482c035079206a010b2bcc02180b00d4c21f718041aa20078041a955
  | 5, 1, 8 => 0x1007c020d01a83c221806a8d52c021a8041aa0f010ccc00650603c040106a83d7ab5009b54280f011b40ca0c078d8020d507809ee0106a83c04cf008355e624010602ca0f01035ec06507804308136a83c04d20681941e241a83406a0f01005ea0d5
  | 5, 1, 9 => 0x78041ada01a8080289068494400f0103546a4707918020d5360601a0601a8d0040106bf141e94098cc1aafb010602006507808020d7d283c02f90680d422011983436a6c00860c0035078c00233082880341f0083541e6e0c1f8daaf80f804300d5
  | 5, 1, 10 => 0x7808020d7ea88c3e010c03541e361a8041aa0f010d4760d5000084a1806a08048020f83540014010400c80f010e4da0655a804306d0da83c02335c00d41e31008cc20a0f008cc1603501034c4060da83c040d0310d4280f01004e2a0f1d860dadc5
  | 5, 1, 11 => 0x7804da6201a80802180841941e35088042ca0f188601a1e5078041a032a283c482b0c03541802828041aa0f01006080d581808020d63a80803020686d602180680e00a34010340cc6543804300d7fa83c4411199614681f0085806a0f0c035fc035
  | 5, 1, 12 => 0x603c040d03283c040d8381941e370085806a5d3f8601a9550794c8c0106a8d0b8020681941e013205806a0f4a120660d507808300d6628801e0d01879414021a80570a021c9f01a1b50780830550329843e180b01940401080598ea440086058035
  | 5, 1, 13 => 0x78041b0a01a83ce830008354680f1204c2ca0f06819b403507808200684a83c02184097d41f08008601aa010c034f21b507888665801aab43e011983541e5e188041aa1407920020d5010e444580da8d10e010680d41e02760042ca0f188041a5b5
  | 5, 1, 14 => 0x10340c1b4028d01e02069f5402d20680c36a20188041a1051a028021601a804300d01c3541e1100a441aa5d010041a8050780a18010b28d0040106c2d41e31008ccdaa14438041a0351503c020d01a83c343500859468660f83406a87008cc1ab15
  | 5, 1, 15 => 0x78091e3b06a83c028b0680d41e021c8051ca0f0100420d050794ca40d032880041f008594681a0083420a1407928020d5079986e0d01a80466600186d404011498836a34078ec220d50780a1c010b29b002330680d4680f250041aa0f010cc52065
  | 5, 2, 0 => 0x1a008440105a83e26021a83541e021983624a0f888601a1e5079986a0d01a8d01e6b00835428010684006a0f0123c020d507804b28101a8501e11008356200f010340ca0f00c3c1a0351a21c1a0601a83c04010b3694000f008607a8340103416065
  | 5, 2, 1 => 0x1a844020d0da83c040106c5d4047f19835a6a0f008cc5803507808024c09283c040106c5941e027183546a65010052210507808020d25a83c48130698941e0200858a8a370f8041a8a5078d42c0601ac541e110083541e4a1c8041aa208a008020d5
  | 5, 2, 2 => 0x1a03d5c0d0f283ccc1806a5541e350083554aad010046610507c74040106a83c021806c7143e350083514a0f0146c020d51a468041f06a8601a038c86d4680f0d0041aa020c0400d18507a50660d01a83c480d4900d4c21f760041aa010c154061b5
  | 5, 2, 3 => 0x78082c066d2984481f1a83541e24188601aa651880430105078081a068f28d044010800d404ec0083436a0f01004dad0543804305558a83cbc02008354400a010042ca3443808021651a034200601a83c48300c0354ca340100420a025f03420065
  | 5, 2, 4 => 0x7a50903506a80830980306d4400f188340caad1b87c020d5079dc340106a8d048130686d41ef1010d4d0a440086078035079dc020d01a83c040119c8941e910681806a0f1bc68040d507808020d90abe240010c0354ca140100420a20078041b1f5
  | 5, 2, 5 => 0x32808720108283c05230085941e77120081aa87008601a8d50780844012628d004010699d4680f330c41aa5c010601ad352385004010828801e240d035468240108820a20078901a0350a0088c0108283c04740083541e02260340ca0f0d0e4020d5
  | 5, 2, 6 => 0x7808720193283ccc021a8594400f1b0041aa0f2f0081a0651003c043b06a83c02c90680d41e243d8441aa0f8984c300d50a03c1a0601a83c76110c03564a011983406a0f0086038dc5078050a0d01a8d01e1a0681941e4a008601aa0f920041a035
  | 5, 2, 7 => 0x1a008440116283c0474068194ba0200840c4a0f33334300d5078e4026001a8d0040d160194c223008601aa0f01004303d5079ac021806a850a6020084141e24460d41aa0f0085924035078d41a6d0f28d0040106c9d41e77330c41aa0f010e4b0575
  | 5, 2, 8 => 0x28040104a03c94180681941e019403406a610f8d40216501005b6830da8301e022703541e3b098cc1aa0f110443068510008440108283d4e4a008354680206818cea0f010e402d8507c76260206a808026d3106d41e240105924a0f1800430165
  | 5, 2, 9 => 0x10340cda0da83c04910b0194000f158601a80a008617003522004303f01a83c021806a35402330800c36a340107c1acc532808021808297536180680d41ef109860d0a0f008625203541008020d08283d863500835418340100420a0c2200802105
  | 5, 2, 10 => 0xa03c021336a83c6a0d0f17d41e370103598a34078041a79507c4c941806a83d7e010680d41e020083658a0f010e4026851003e560206a83c900106b4141e6b0c0340ca0f01004ea16515008020d0da8301e02009b541e260086254a0c0a00802105
  | 5, 2, 11 => 0xa03c9e0206a99804350686d41e31008ce5ea6501060200650086102030da83c043506b314280f010580ca0f1a83406a350a00802100328d01e4f0103541e392400420a0f010041b2e507890623306a83c48e30680d41e010c0365aa000600802104
  | 5, 2, 12 => 0x780802320da8086a010846141e2b0c03546a34011581a065078086aa106a83c220119835404941983436a0f898601a03507808d46d032974fe180b00d488021a8400cb31078081a065010d42c060da8d0021306b194040119cc036a0f0c0340c8d5
  | 5, 2, 13 => 0x3b808020d0da91002910800d4c2340f8340ca0f00835a003559808021806a88034010686d4048b0681836a14012241a06507ccc040106a83cd60119835404010684024a0f1dad4306d507808026031283c043900ae141e021c80416a0200cc81a1b5
  | 5, 2, 14 => 0x7844660d03283c9001320354f6110083436a0f1c804200351a110021001a83c0401068494180f240041aa0001004302f407890040d6828d002160186d404250c035a6a340500802715010d402980da8801eb60103541ee30085806a0f010ac300d5
  | 5, 2, 15 => 0x79ec44112c283ce8c30083541e3908804daa0f12008721050100466630da99826180686d428340084006a14220042003500050040105a00430602f86d41e021a85946a1f008601b34507804300d3ca83c261806b3141e01198351aa0f12009c6165
  | 5, 3, 0 => 0x7a84261806a91004740084141e025d0340ca1401004261050603c940106a9100401082494280f009b406a0f012dc1a065010042c920da83c020d7b00d41e020083576a0f010340c80579804300d01a804300d01cd54c2140100420a0f578081a065
  | 5, 3, 1 => 0x7805a46001a83c6a3b088354681a0f8041aa0f478ec260d51a07c020d01a87c02180b22941e4a1a8041aa0f0c0340c79500050021001a11094010c04141e020681824a0106988061b5078ec226406a8d01e6e3681941e350b00c3ca34078041a955
  | 5, 3, 2 => 0x7808300d9c28301e2401035418650100420a14010049c1050784c301651a83c026a0680d41e3100cdc1aa0f009901a0350780a6c0106a8c402330686d41e2409a441aa0c078041a035078041b0701a80426184c06d41ed20681806a610c0340cc65
  | 5, 3, 3 => 0x9d808021808283d7a01290354280f1204c1aa000a008022c41a07c1a0601a8d03e010687941e02860041aa0f008cc5203500834061b402910041805819468661887c1aa20010e402105078086b3a06a83c04a20083553e0f5b0081aa0c0780803395
  | 5, 3, 4 => 0x79c8307103283c04010b4fd41e029f0340ca180b018061b5079a81a0601a83c6001488356200f0083406a0f320340c0351a0c4020d0828081a100331d41e180680d98a0c2e808fe0d507cf4023306a83e78010c0354ca021a80420a340100420575
  | 5, 3, 5 => 0x8601a03a1a91004e30084141e0211161a0a02718042c1b50603c04010b283c040da10194c2010c03682a0f120d42c0350086020038c283d42180680d428020084006a0f010b4020d507a3c220106ad00280200841488180801806a0f00b00666d5
  | 5, 3, 6 => 0xa008021009283ce8010680d41e010c0368ca0f009cc2c0357980802330b2910040108049404180801a8aa0f010042d44522008302c0328300435008414680f008363ea820107c020d52e85004010828801e241883541e311c8041aa0f1c8041a905
  | 5, 3, 7 => 0x802180ba11004010c0f141e02878340ca6501004300b507890941806a83c0401a431d4ca4a0086020a00010042012407998bc3106a8501e36008354880200860a2a0f12008e80d5078c0021806a8d0020d0199d41e02009b424a0f010068e625
  | 5, 3, 8 => 0x3c601806819488021a80416a010680c36545
  | 6, 0, 0 => 0x3080802180699d8c25d011fc300d60084c300d3686d81e01600601a0360003c6218068194000f00860c05f54e83c02180680d81e01a50cc1a036078dc3e010680d8000f37004c86d5078092e011983581f49008601a0360789004330681981e5301004661662e808021806b198000f010050a0d5
  | 6, 0, 1 => 0x3083c300d0300d81e6e01004308e60003c4813198354180f01088020d6079b8040106a498c20f010041a6260780a963500835800202e808fe0d51a03c020d0186d81e72008601a03607804660d01ac580014078081a06507808300d032298000f3304c300d5079b80401199b58ba020f804300d6
  | 6, 0, 2 => 0x78dc0422008358000f010042c925100d01e020085981e35008342c0360787c6a010680d81ef101004660d61a03c040106a8d81e0211004c80d607808660d035399080f120086a0d607b5004180681981e35570041a03607d3404010c03580418068580c1b60789004180b5318041f0c0340c1b6
  | 6, 0, 3 => 0x78086a013003581e020084c1a6261a090041f008358c21f008601a0660025804010c03541e02008342cc7607d4002180680d90e0f0f804300d62e97004010c03590e0f01004660d60780802184080da9e02008601a1b60003cdc35009b540422008602c1b622008300d0801981e02008601b066
  | 6, 0, 4 => 0x174fe180680d41e025a8043016643804300d0186d8405d078c4020d60780802c10680d81e24010d41a16607890041f1a83581e0200835240361a03c040106b718ba0f010046610607804306d0b00d8880211004301060780802333680d8000f010e41a065000086a0d0306d41e5608804300d6
  | 6, 0, 5 => 0x7d480401198358000200861061b53083c04e30083581e0200835241b607808443b0c1b58c2370107c020d60003c020d3100d41e24010d41a6861a090b8020083581e11008601a576079b822010c0358000f010ec300d507808021806a4193e34078041a036079b876010c1b580401a88601a1b6
  | 6, 0, 6 => 0x79ac02180695d8880f01004306061200802180b06d8ba34078041a03607808660d0354d8680200834366760100466520686d8000f088043016501004300d0dc2d8c234010041a1b61003cdc020083581e2401004c80d61a03c020d0187981e0218004300d62203c02180b00d81e021106020066
  | 6, 0, 7 => 0x784402180680d8000a0100430b851003cf4020083581e56008601a0360003c0401670594882401004301060000802330806d4c2020f8d4020d607808021806d5981e0218804300d607808021806d558ba0a01004300d6000801e02008594ba020f8601a06607d5062010c03581e02008602c676
  | 6, 0, 8 => 0x27402180680d41e02008cc2c066008601a100186d81e11008601a1b60003c040106c254400f01068020d62e83cbc02008359f00f01004300d61003c04010680d804010c03436d362e83c04010696d8ba3407890040d607af00435008358680f370080216607998040119835868020084c1a1b6
  | 6, 0, 9 => 0x787c021806a298ba87008601a036078095c1806a8d81e2401044300d607804303c0680d81e02ac804300d63083c04015b8358ba0f120c4300d60003c6201198354ba02008601a0b6ac03c04010c0358000f01088306850003dc6010680d6ae02008601a1b607804300d2b80d81e6e008601a036
  | 6, 0, 10 => 0x3c48027183541e010c15406b16010d4020d0db758021806960061b60789004180695d8405d010041a1060780536180680d81ef101300300d61a03c04010b00d81e3924088020d63083c02330680d8ba0f01004666d61003c04010686d81f5a008601a0360003c04bf008354003400834061b5
  | 6, 0, 11 => 0x780430160197d81e023d844020d60128002180686d9080f1204c300d60003c043506a8d41e010c058e2036000d01eb6010356800f008601a03607d7004010c035800020f8041ac753083ccc020c03581e0200b00301660780ab6010c0358a602008cc1a1b6008601a030da2981f4b0084c300d6
  | 6, 0, 12 => 0x7808300d0317d81e020f8d40216607a3004350083581e02188601a0660780802183017d81e02008340cc7607808300d388198680f11044020d6001740401198414ba0f25004300d63083c04180b01981e02198340cca60780802180b3ad8888c01004301060780426330680d81e021a804520d6
  | 6, 0, 13 => 0x7808021806a8d8ba0f08804300d60789026180685981e240f84c300d607808300d0346181e240104c660d607804300d01a3584034010041a1b60780844010c1c5888024b80430106078097ab50083593e2007808020d60000802333686d41e660104c300d607808660d0801981eae0c034061e6
  | 6, 0, 14 => 0x78d4020d01ac5804010c4c01a1b6078902618069a180218069b4061b6079b802183000d840020f8d4020d6079b804010698995a0f0f804300d6078c4021806cbd95a0f01004660d60003c040d0342541e021aa5c020d6010601a060db4d81e0211004661062e9b8047f0c0358ba010c03420036
  | 6, 0, 15 => 0x3c30160300d41e6e0100430d8607808021806d758ba24010601a106012d402180686d81e02008601adc6000d0040106b7550e0f008601ab160003e26020c0354ca3407808020d61a03c02600680d8ba020f804660d60003c6a0d018794005d011fc301650003ccc180680d41f14010d4020d6
  | 6, 1, 0 => 0x4402180686d4c20f0100466d86238d01e02008358ca1407808020d61a198041f008358ba3407808021663087c02130c0359d2020c0340c1b62e808fe180680d8ca0f18804300d6000801e02528354680f01118020d61a03c44010680d81e0288804300d607bc404350083581e020c5781a066
  | 6, 1, 1 => 0x7808720106b4180020010041a1b52e83c62010c0598001f008601a8a50a03c044600835804010c0343667601004660d0dc0181e660107c6a0d6078900401198418680f010041b5f60a03c0401290358c202008601a1b63603c02180680d81ef101004306d60003c04016f83541e0200834c4036
  | 6, 1, 2 => 0x15886a010686d8000f110443058507808660d368198140f010d402166b083c04010c0358003472008020d5000501e020084141e1806818061b607804308e0b00d8004401005221050003c040106b4141f6001004300d6238501e02008358680f12008440d6a003c04010c36181e020880430166
  | 6, 1, 3 => 0x79986e020083581e0211004666d62e83c021806a359880f01004300d607808300d470198680f012b8020d60003c04e30085941e020c0340ca363297404010c04181e010c0fc1a0363283c0439008358000f010ec660d50780aa0180b0199080f18804300d60780ac6010c0598686e010041a1b6
  | 6, 1, 4 => 0x7809c6010680d81e0200860c0dc60003c043900841400342200802105078080233069c58880f010cc1a06607808020d0b59181e6e0100430686101741e020681981ef012008020d6078e444010680d8283407808026d6000d004010b06d4680f120041a03601004660d0306d81e021c804a40d6
  | 6, 1, 5 => 0x780466890680d81e24010e4440d6a003c04010c059a9202008601a1b60780acc010c03581e66010d4020d61a008020d0186d81e020c0340d656010043016a606d83e010c03406b1607808300d035758ba02008601a2c6078c43e010c03581e020c0400cca6078086201198358000f098601aa35
  | 6, 1, 6 => 0x78086a0106a29802180680cbe1b60003c623500835400ad0f804300d5328080218068418ba0f330c4300d63083c04ec008358280f29808020d63083cdc010c1b5800141a00802105000508802008414280f010cc1a06607a3004011984181e02718041a1b60100580180686d81e023f8601ad36
  | 6, 1, 7 => 0x78083e390083580435008342c1b60107c6a010686d81e11008601a79607998041806b318c20f1a8041a036078092e01198418680f0083406c762e83c300d0300d80418068183667607808021806d9d81e770107c020d60003c0401690354ba0f010041a626079b802330680d8c2020c0340c1b6
  | 6, 1, 8 => 0x3c04011998141f4b008601a0361a03c0213069b581e021c8cc1a066220086a01068418400f01088020d6000501e02009b55bc0f01004300d607808300d0337581e6637008300d607ba4021806a298ba02008602016601004300d3186d81e024a004660d607808d40d033298000f010041af65
  | 6, 1, 9 => 0x78086a0d080198000200834c41b501004300d3c06d8041f0c0340d53607da402180680d80501008601a676060d01e02008358184407808020d61a03c040d0b019868020083420066001b002180680d4c20f120086a0d60a0d0041f0083581e6b11004300d60003ccc020c0594680f015a0020d6
  | 6, 1, 10 => 0xd0040106b1941e6e00b00306d60780802910681981e660f84c300d6078915c180680d8ba370107c020d6078086a0d0187981e0119834061b60000028020084101e66010601a0360003c0439009b54680fa7808020d63283c04010c0358680f01088021663083c056a0083581e010c1801a036
  | 6, 1, 11 => 0x7809da010c035800610f804301652e8c402180686d8ba020f8d4020d607808300d9c81986887078041a0361003c48020083581e02828d4020d60780830160300d81e02008602c1e62e8d004010686d81e02b58d4020d607b9004180681981e021a88802106060501e020083581e2408804300d6
  | 6, 1, 12 => 0x1a03c4802008598000fb50041a03507808c80d3681981e023a25c020d6000d0b80200835680610f804300d60603c0439008358041f008601a8a60780844010c4e581e02008cc1adc6009fc300d0186d81e22088601a0664203c04010c0358000f01004305550003c48350680d40411008601a1b6
  | 6, 1, 13 => 0x1003c6a010680d8280f010041a06607db002180680d81e0257004300d607805820d01ac581e021104430586078087222008598000f010ecc80d51a03e560200835800023f8601ad35000301e02008354000f010041b07501004300d2b86d81e771b808020d607805220d0800d8c21f008601a036
  | 6, 1, 14 => 0x1a03c020d0800d8000f010d4760d5078086a0d368198ca0f010601a06607860c00d0300da203407808020d61a03c040106b4d81e0211060b05761a00844560083581e77010d4020d61003c040106b1d8040119834366762e83c04015d0358400f0d0d4020d60789002180680d8000f01004d40d5
  | 6, 1, 15 => 0x8601a030db758c20f010d402166000d0041f068194680f010042cc762e83c04180b019800613307c300d50003c0401198a540002008343680507804300da700d83e01098601a1b60100426330686d81e02110041a6261003c48021a8358ba0f33008300d607808261806a8d804010c058e21b6
  | 6, 2, 0 => 0x3c041806b3141e010c0a41a03600004660d0186d41e24010601b4e64203c0418068198c20f1204c300d60780876010c03581e021a8041a5f61a03c020d2c00d81e02188d4020d6568083e010c03581e02008601afc6078086a01069c58c20f01004e60d60780844010c3618880f010d41a066
  | 6, 2, 1 => 0x7808020d0824981e02570601a066078087222069618011007808020d50003c04640681940034438041a035309743e010c03580034010041a0b50019804180686d41e8c008601a036078091e3b069b581eae008602c036078086a0106c618880f01060da06607808660d034258000f29804a40d5
  | 6, 2, 2 => 0x1a03c02a50680d81e2208804660d60003c6a010b00d4880f01004307161a00844010686d8d802008601a03607a5c02180680d81e010c036a6036308d0040106841800020c0580c1b507890300d0300d8000f011a81a0650780802183005981e023a0041a106078900401069898000f2f0c4020d5
  | 6, 2, 3 => 0x78058018069b581e240125c300d60003c724800835468020084c1a106078601a06a700d8000f01284300d53083c04014883581e010c034076d61a03c020d3680d8680f010042c096748086a010686d81e7a1a8041a03607808300d340198680f012c81a0660780844010c059800440106020065
  | 6, 2, 4 => 0xd0020d0800d41e660f8601a036308083e010c05981e021d8601a066078080213488358000f015a8021651a1101e010680d8680f015b8020d607844021806841804010c0a41a67601004300d0834d8280f010046610607808023306b418000f120086a1650000802180846141ef1008601a036
  | 6, 2, 5 => 0x780ad4010680d81e021c804661060003c048f1d83542834078041a0360503c02180b00d82844078041a0361003c043500859ade3407808020d6078086a0106a3980439110041a1b6078086a0106a8d81e02008601b0b61a09004010686d81e021ad40021661003c04010684181e24010d41a036
  | 6, 2, 6 => 0x780ae4010c0359080f01004660d60003c04012603541e02008601b716078601a06a980d81e02008cc1b7060000802184c06d4140f010601a066000801e310083541e6601088300d6308501e02008358ba0f189fc300d60003c02910680d41e0200834da9260003c048f0083541e023a005220d6
  | 6, 2, 7 => 0x799802180680d93e0f010041ac760a03c0401098358dc02008cc1a1b62203c040106a498c28701004300d60780426180697d8ba0f37004306d607808300d369f581e22008601a79607dd004014883581e02110602c0660780802180b53981e02008358f73607808021806b4d88887008601a036
  | 6, 2, 8 => 0x7804300da600d81e010c034068a62203c94010c03581e021100430b86078086a0106b758016f07808020d50780430160300d81e3b088601a6d630998041f0c0358680fa4808020d62e83c6a010680d80435008343667607808300d0581981f1301004300d6000d01e1a008354c2021a8041a1b6
  | 6, 2, 9 => 0x7480426180686d804010c1801a1b62203c22010c03581e021c804666d60003c48310c03541e024b804301660789004180b01981e5301004a40d62e83c48021a8358000f2f008020d5008601a160186d8c234078081a0660788822010c04181e2433008300d607a3004010c05980014078041a035
  | 6, 2, 10 => 0x3c0474008354000f1204c30165078087601198358405d0107c020d60003c72010680d4404407808020d6079e804350085980034010041a2c51a21c04010680d8ba02008cd120d60003c04013985941f1a0107c300d61a03c0401528598000f010cc200650003c043b199b5488010c03420036
  | 6, 2, 11 => 0x1a1b804010684181e01098cc1a6d6100501e020083581e02008601b346308903e010c03581e010c034da036078601a100300d80034010041a6750017468023f83541ef10100430166078086a010b00d81ee4010d4020d60780830160353981e020c0340cd36798080218068598000f009d41a035
  | 6, 2, 12 => 0xbb0801e02008358186507808020d607804300d01dd581e3511044020d60a03c04012703595a0f008601a03607808660d0b01981e020f8cc1a0661a03c040d5201981e01098601a8e60003c94010c03540034078340c03507bc404010c1a181e021a8041b3960789026180680d8000f12008720d5
  | 6, 2, 13 => 0x5683c48020c0358000f01005221651a008020d0800d8ba0f010601aa361003c04390083581e2208804306d6100086a010686daf00f01004300d60a0d01e02008598000f08804300d50794c043306819aee0f01004300d62e87c02180680d8000f1d844300d507ba4041806819aee0f010ec300d6
  | 6, 2, 14 => 0xbd03c04180681981e0200a441a0363283c04350083581e35009801a0361a03c04010695d81e02b10d4020d69d83c04010c0358000f35804300d52e890041f0c03581e02718041a1063291004010c04181e020c0580d536bc83c04010c0358680f009fc1a036079b8300d3681981e021a8041ad06
  | 6, 2, 15 => 0x7808021806c9d81e021c958020d62e83c300d0187981e2446004300d62e83c04350085981e18069b40c03607804300d3687981e021c8d4021062e890b8020c0358ca0f01004306d6079b862010c03581e66010043016600008020d0d9514000f01540314c51003c043100835802180680c37006
  | 6, 3, 0 => 0x7804300d3880d8000f570601a1e52203c300d0300d93e34010041a1062203c0435009b59043407808020d607808300d160198c20f008602c0362203c04010698981e0200d28660d6078087201448358680f01068020d6000501e020085941e02008602c8a62e808029106841a803407808020d6
  | 6, 3, 1 => 0x7dec04010c03581e02718041a6d60780830160332981e01098602c036078c402180686d800021a8042c1b5078906a010680d8280f010041a62607804300d01c6181e021aab8020d60003c021806a354280f010041a0360780872010695d81e6e010e4020d60019404010c0416801407808020d6
  | 6, 3, 2 => 0x78042664069b59d2010c034061b62203c04e30083581e02009d41a036000d01e020b01941e240104c30166000d00456008355e202008601a1b62e83c04014883581e020c0402c066078e4900119835ab00f008601a036078086a01069a180401be0601a1b61a03cdc020681980044010d402105
  | 6, 3, 3 => 0xa0d004010686d8042200860521b6078080218069458000200a2c1a1b50005004014483541e0225004300d61a03c040d0300d81e02008601b7f607808021806df981ef101088305862e8083e010c05980418148340c1b607d6c02180680d81e021c8041a1b6002081e020083541e02008358f7d6
  | 6, 3, 4 => 0x603c0435008358c21f008601a8a6078096a011983581e021a8342c06607804300d4700d81e010c03406a362e8501e020083581f50008602c03607804660d3680d868020f8041a066078601a060197d81e021d844300d607804300d0f17d800611a07c020d50780430600197d81f8001004300d6
  | 6, 3, 5 => 0x7c4402180680d81e020c0340d456078080264068198000f08804660d53300802180686d81e0200834c58162ea1c04010c03581e0200860780d6079ac04010c03581e0200b241a1b6078086a220085981ef137004306d6000d03e010983541e02a80601a0660780ac6010c03581e02008601acc6
  | 6, 3, 6 => 0x2e8d01e02068198c2010c034061b60003d5e02008354003407808445852203c04180b019a800f01004300d622008021808019804010c036981b601004300d0da298000f01034c40651a03c0401068498880f010041a126078086a010682d81e02008cc1a6762203c02130c1b5804010c0580c1b6
  | 6, 3, 7 => 0x2e83c48180680d81e180681806a3607808027f069898000f01005740d5078e402330680d8000f010056e0d5078095c18068798680f59004260d607804300d01b7581e020c0340d83607890043500859a200f01004c80d60780b04010c0358280f010041a1260780942010c0358000f010041a805
  | 6, 3, 8 => 0x78900435068418400f010041b26607b9002180680d8000f008601a79507804660d0197d8ca0f25004300d6000d0040d0306d41e02478ec020d6078d4020d0800d8000f010041a1250789004391983581e021a8041ad36000d01e6e009b541e02008cc2d4c61a03d5c010680d8ba02008601a106
  | 6, 3, 9 => 0x10601a6d0306d81e01098601a0b6bd03c0435008359e60f010043016607804660d01e1581f84008601a0360794c0401199b581e6e1a8041a6d60780802180b28d8000f00b481a0350003c90350083540061008601ac650789004014883581e025a8043010607ba4043500835a800f010601a066
  | 6, 3, 10 => 0x3083c6e020083581e010c058061e61a03c040106d3981f6b1a8041a0360787c22010c03581e0208804660d607808020d36b1d8c20f01004c80d60a03c48020083581e0256004300d60107c021806b4d8ca0f008601a0361a0083e01098358ba0fa7808300d62e80844010c0419082007808020d6
  | 6, 3, 11 => 0x780802133203581f8601004301663091004010c0418880f1a8041a0363283c04010c4e58ca0f12008300d6078086a01068b18400f0107c020d6000d03e010680d4ba0f008602c0360780802186c83581e8c01005220d6079ec4411008358c202008602c1b61a03c0422068198004401004300b5
  | 6, 3, 12 => 0x78086a010805981eae008601a036078ec22010c0358000f009901a0352200802130c0418880f120086a0d61a03d180200835800610f8601a0652e83c48020c0598880f00860da03600008020d0831d4680f008340c0360100426180b06d8680fc4008020d6078092e014883581e01c38601a036
  | 6, 3, 13 => 0x1a21c1e02008358ba02008cc1a106078080218069e581e023a0d4020d60789004ae0c03581e010c034d00361a03d64010680d81ee90084c300d60011002180800d41e0200860c00d61a03cdc02009b581e24098601a1060003ce4010c1c541e9718004300d632974047f0c035800010c058061b5
  | 6, 3, 14 => 0x78c002180684181e22008602c036078083060068198686e0107c020d63283c04010c05981e02008601b8a607ab8300d0300d81e021ad40020d60780a961806819b120f01004300d607d3cdc010c03581e02240d4020d60780a021806b4d8c20f010d41a0661a03c040d0331d8000f33008660d5
  | 6, 3, 15 => 0x78092e010c03581e02009901a03607809220d080198c2020f8601a06607a3004010c03581e24008602c0360003c6e02008597120f010601a066078095c010c0598000f01004c81652203c48130c03581e2401088301660011004010c0b141e010c034160362203c0435008598000f1a8340c035
  | 6, 4, 0 => 0x3c0401878354021830034061b6078086a0106e2d81e8c010601a0665683c62010c035a800f01004306d6010601a060db758280f010054a0d6a003c04350083580034050080216507888300d2c00d888020086020036a011004010c04181e7201004307160100430160186d81e24010d41aa36
  | 6, 4, 1 => 0x1e02008602d8d60003c04910681942844078081a06607804300d01bfd81e24098601aa3607804300d1600d81f8c01004300d6078086a0d0300d8000f120081a9250003c60010c0356ec3407808020d60003c020d4900d41e024b8601a066
  | 7, 0, 0 => 0x789004010c0342ce003083c04010c05981e240107c021806b80004010c0340c1b63083cdc02008601ae5d07808021806b4dc000007808761806a8001e020c034da0660003c0435110041ac840789004010c035c0002008601a1b80303c0422008601a167078083e22008601ae001a03c04013f8358005d0107c021806b0015a0f01004300d6
  | 7, 0, 1 => 0x780802130c03406e0f01004300d0d99dcc20f01004300d0db8001e6e008601a0360003c0401098602cc00078900435008358000f01004300d8c31841e02008601a037a01841e02008601ae0f120080218069a1c000f01004660d08303cdc020084c300d70003c04010c034bec000780862010c0358000f01004300d38b000880f010601a066
  | 7, 0, 2 => 0x3c02180680c3cc000a03c0401198358000f01004300d6e3000880f01004660d600080ba0f010041ac000780802333e0358c25d07808021806b8001e02008601a8e60003c04010c03546c000780aa0010c0598000f01004660d36b0001e010c034061b60780802130c03436e007480802180686d81e6e01005801806b800000f008602c035
  | 7, 0, 3 => 0x3c04010c05836c0007808021806ce58ca4407808021806b83cdc02008601a1b70003c04010c05806c0007b9004010c03581e02008601a16a638001e021a8041a106000d01e02008342cc0f330083e010c035c005d07890041806b0001e021c804660d60003c04010c035bac002e83c02180680d80002008601a1b33b000c202008601a1b6
  | 7, 0, 4 => 0x78080218068400ce002203c043500835800001a0083e0106a800ba0f01004301660003c04013f8cc1ac610789004010c035c000f010d4020d36b000ca0f01004300d60003c02183003406c000003c0433068194000f01610021806b03c04010c034061b70003c040132034dac610780844010c035c00440780802180830001e2208804300d6
  | 7, 0, 5 => 0x78084456008601ae000780876010c03581e02008601a6d0338001e021c8d4020d60003c04010c034d0c001a03c04b200835800002200802180828000002008602c1b50003c48010c03406c00078095c010c0358000007808026406a800880f01004306d62e83c04010c03406e001a03c0401068198008407808021806b03c04010c034061e7
  | 7, 0, 6 => 0x3083c04010c034b0e0f01004261806841c000f1200802180b3000c23407808020d60780844010c03436e6107808021806841c000f01004300d05b000000f010d41a0650780802183003406e0007d3c04010c0358000f0108802180b3000140f01004300d60003c0418068580cc4407808021806819c000f0084c300d36b03c042208804300d7
  | 7, 0, 7 => 0x3ca602008cc1ac61078080218069b5c000f008601a5801b0001ee901004300d62e83c0422008601ae00078080233068598000f0107c023306b000680f010041aa4600000680f0083406a00078084418069618000f008601a1001b0001e02008601ad360789004010c03406e001a03c0401098358c20f01004300d453800000f0100466105
  | 7, 0, 8 => 0x680f010042ca000780802180805980034079b8040106b000002007808020d5000001e11008601aa002203c02180680d8000f01004300d1631101e020084c300d70003c0218069b406c5d0789004010c035c000007808020d492802f40f01004300d607bc4dc02008601ae612203c04010c035c1e020084c300d36b8001e6e008601a6d6
  | 7, 0, 9 => 0x1e180681806a0f01004300d3680dc000007808020d312800005d011fc300d50003c04010c1b42cc000780aa0010c03581e6e01004300d36b8001e021a8041a166001841e020c0340cc0007804300d0197d81e02008601a5801b800680f010041a0360000802181483436c000780802182c05981e02008601a1001b83cdc02008601a587
  | 7, 0, 10 => 0x1e020c0580ca0001004300d3686d8005d01004300d08303c04010c034065f72e9101e02008601ae00a003c04010c03580002008601a580db03de20211004300d7078080218068580ce00000d004010686d4000007809c60106a9101e02008601a037a01101e02008601ae002e8d01e0200835800440780802180b31741e02008601a107
  | 7, 0, 11 => 0x2203c4802008601ae00078080218300358000f57004300d01b03c0497008601a1070003c054b008601ac0f46008021806841c0061078086a0106b000680f010041ac76001741e020c0340cc0f010880218069b5c003407890040106b03c4802008601a10700000c21f008601aa6107808021806b61c000f010601a0601b000680f01088020d6
  | 7, 0, 12 => 0x3cf4021a8041ac000003c0435008594000f0125c021806b0001e02008601b536078095c010c03406e00078900418068198000f46008021806b0001e010c0340c0360000802180686dbac0007808021806d398c20f01004300d0338001e0200a441a10600184041f008601ac000003c056a008354000007890043506a800000f1a8041a035
  | 7, 0, 13 => 0xf12008261806b0001e020c034200660003c02130c03406c0f01004300d0300dc00000a03c040106a8001e020c0340d536000001e0200a441aa000a1101e02008358000f330083e1806b03c4802008601aa370003c04350083406c0007808300d035398ca5d07808021806b800000f1204c300d5
  | 8, 0, 0 => 0x780802180684181e2401004300d62e83c04010c03581e02008601a0360003c04010c0594000f008601a0350780802130c0358c20f01004300d6078080218068198000f010d4020d50780802180685981e020f804300d60003c04011983541e02009fc300d60003c0418068194880f01004300d6
  | 9, 0, 0 => 0xf01004300d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf24ff11cc90fc070c900ee3cdbfc470db00fffc93fc00cdbc0fe3cdbfc07
  | 0, 1 => 0xffff0003c93c000f36f0aa3fffc3f8f24f0003ffffd570c90044032403f8
  | 0, 2 => 0xf36ff55c3243d570000fabffffc3b8c00c00000003c47f24f0003cdbc000
  | 0, 3 => 0xf24f000036c03f80db00fe3fb7c1570000ffffc93c000f36ff99eae28330
  | 0, 4 => 0xc12cfabfc93fc07cdbcf01fffffff8f24f0ffffffc3f8c12cfabffffc3f8
  | 0, 5 => 0xc900aa3fffc150cdbcfffc3243fffc00c001fffffc47f36fffffefbc3b8
  | 0, 6 => 0xfbcf0cc3c93c000efbe0fe3fffc330fbef0ee3cdbc3f8f24f0003c93c000
  | 0, 7 => 0xffff0003fffc3b80120faa3fffc3ffffff0fe3c93c0cfffff0fe3fffc000
  | 0, 8 => 0xfffffee3c93c0000c900fe3fffc2a83243000336f03b8c9acfefeef2c330
  | 0, 9 => 0xffff0fe336f03b8f24ff01fcdbfeef0000f01fc93c00000000fe3c93c000
  | 0, 10 => 0xf01ffffc000ffff0aa000003f8fbeffee3c93c0000000f003cdbfc07
  | 0, 11 => 0x1200aa3ef3c330ffff0fe3fffc0000000f01fae383f8ffff0fe304b02a8
  | 0, 12 => 0xf003fffc3f8ffff0fe3ef3c330f24ff0001043c47fffff003fffc3ff
  | 0, 13 => 0xefbe0543cdbfea8f24f0003fffc2a8f24ff01eef2c330f77f0bbfcdbc2a8
  | 0, 14 => 0xffff0fe00003f30afba0fe3fffc3f8ebae0ee3fb7fd570000f003c93fc07
  | 0, 15 => 0xcdbc0003c93fc070000f01f26b03b8fbcf0cc3ffffff80db0ffff04b03f8
  | 1, 0 => 0xffff0ffc36c0330fbef0ee3ffffff8f36f0fe3fffc330ffff0fe000003b8
  | 1, 1 => 0xffff0fe036c3fff0db00fe3cdbfc00ab8a0ee000003fffbef000336f3fff
  | 1, 2 => 0xffff0fe3fb7c0000db0fffffffc3f8f36ffabc4107c07fbef0cc036c03f8
  | 1, 3 => 0xfffffcc3bef83f8ffff0fe3fffc3b8cdbc0fe3bef83b80db00fe3c93c2a8
  | 1, 4 => 0xfbcf0cc3fffc3ffcdbc0cc3cdbc2200000001ffffc3f8ffff0fe336f3ff8
  | 1, 5 => 0xfbcf0cc336f03ffffff0003cdbc000bbcb0cc036c3fff0db00fe2bee83f8
  | 1, 6 => 0xfbef0cc3fffc3f8f36f0aa00003c07ffff0fe3c93c0000db00002bee83f8
  | 1, 7 => 0xcdbcfffeef2c330fbef0ee3ffffff80430f33fefbc3b8abaa0cc03240000
  | 1, 8 => 0xf33c36c3fffffff0cc3ffffc00f24f0003fffc3b8afba0cc304b02a8
  | 1, 9 => 0xfbcf0cc2be68370f24ff01c0003c07f24ff01cc90c000ab8a0fe3fffc3b8
  | 1, 10 => 0xfabffffc088ffff0fe3c93fc000000f01eaea83b8efbe0cc00003c07
  | 1, 11 => 0xaf9a0cc3fffc15700000aa03240157fbef0fe0c90c000f36f0abfcdbc000
  | 1, 12 => 0x32430003fffc3f8efbe0fe3cdbc000eb8e0cc00003c07fbef0ee01040047
  | 1, 13 => 0xaf9a0dc3fffc3f8cdbcffe3bef83300c90054036c3ffff24fffffcdbc2a8
  | 1, 14 => 0xffff0fe01043ccff36ffabebee8330ffff05400003c07ffffffe3fffc330
  | 1, 15 => 0xdb00aa036c03f80000f33c0003ea8ffff00003240150afba0ee3fffc000
  | 2, 0 => 0x430f33c0003c07ffff0003cdbc2a8fffff002ae283f8cdbcfffc00003f8
  | 2, 1 => 0xfbcf0cc3bef83f80000f55f36f03f80000ffe14117ccf32430003c93fc07
  | 2, 2 => 0xf11c10c3ccfffff0cc3fffc000ffff0fe00003c07cdbc0fe3fffc330
  | 2, 3 => 0xdb00fe0c90c000ffff0fe036c3fffefbe0fe3c93fc070db00fe00003d57
  | 2, 4 => 0xfe3cdbc2a8ffff0ee3bef83f8ee9e0543cdbfea80410f11fc93c000
  | 2, 5 => 0xf24f00000003c070db0fffc0003c07fffffcc3c93c000ffff0aa3fffc330
  | 2, 6 => 0xfbcf0cc3efbc3300120fffc0003ffffbef0ee3aeb83f8ffff0cc3cdbfea8
  | 2, 7 => 0x5065f33eef2c330f24f0003c93fc07ffff0aa336f03fff36f0aa00003c07
  | 2, 8 => 0xf77f0ba036c03f83243000010c3ccf0db0fffd10d3ccf0db0f003ffffea8
  | 2, 9 => 0xfffff000c90fc00fffffaa03240150f24f0003fffc3fff36ffaa3cdbc2e8
  | 2, 10 => 0xf24fffe00003c0000000fffcdbc2a832430003efbfc00c00cf00336f3fff
  | 2, 11 => 0x33fcdbc2a83243f003c93fea8cdbc0fffcdbc2a8c00cf003fffc3ff
  | 2, 12 => 0x1fc93fc00324300003240150cdbc0fe3befbfffffffffe3fffc3f8
  | 2, 13 => 0xffff0ee3fffc3b80db00003fffc3ffefbe0fffbef8330cdbc0003fffc3f8
  | 2, 14 => 0xffff0fe3ffffff801200003efbff300000022336f03ff0000055c0003c00
  | 2, 15 => 0xf00032403ff0000f00300303f8fffff003fffc000fffff01ffffc3ff
  | 3, 0 => 0xcdbc0aa3fb7fc0009a00ee3fffc2a832430003fffc00004100103c93fc00
  | 3, 1 => 0xc90f003ffffff80000001c0003c07fffff003cdbc2a8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4100cfcec3ffc9fbefc0d8104003f000fff03ffc0cc0c4f000d80000
  | 0, 1 => 0xfff08013b23dfd2036f1aa7fffffff00000003ffc3956fc90a45bf27ffff
  | 0, 2 => 0x360654bf243956000f1aa7fffefbfcc0c4f000001040cc0f5f000d80000
  | 0, 3 => 0xfc008000000000023e020ec027c696000f7feff03bbc0036a4982ae28b32
  | 0, 4 => 0x309caa5bf03fffbcc0330eff03ffc0fc0080ef3dbd7e9101c8a13fffbbf6
  | 0, 5 => 0xfc9f9ab7ffc3956cc0c4f03f27ffffcffc4fffffc3044036f7feeeffefbf
  | 0, 6 => 0xff8aaccbf03ffc0ef8e6fcbffeab36abef3eec0dbdffbfc0ccf0330313c0
  | 0, 7 => 0x3f00013fffffffff60e5a40fc003fcc0f5f03f02ab09efef7fefffcec3f
  | 0, 8 => 0xfffffffff03ef80fc9fdfb7fffe6ad33f3b0ff30313c0981c8e12efeef3f
  | 0, 9 => 0xfc0fff033030380dc1fdf100dbd6e900000003f03f7c0000f7fefb03dfc0
  | 0, 10 => 0x3090a05b3d8000003ff1ab40039bf2ffefffeea03cf80fc0fff000d80812
  | 0, 11 => 0x36000a7fe3bbf2fffccf13f00200000011027be39bf2abef3eec0030280
  | 0, 12 => 0xf7f03f0333c0ffffdfb6ae3cfb2000f7f015043044ffffff100ffc6bf
  | 0, 13 => 0xef80654bfdbffe9000f1a03ffc202dfc9fff5aafacf3b037f1ab4003c680
  | 0, 14 => 0xff8eefc8003dff2ab8a2ccbbfb9bf2ab8e2ecbf27ffd6fc00e503f07ffc4
  | 0, 15 => 0xcc000000cffeebf33f0a0fe2030380ef8f7fcbfe3fff233f0a0fc00313c0
  | 1, 0 => 0xfff080fc0fc0036ab8f3ecbfffffc4036f5fa7fffbbf6036f1aa4003cfbb
  | 1, 1 => 0xef8f7fcbffc397f03f00013fdbffc0ab8f3eec000003babe0000370733c4
  | 1, 2 => 0xcf6c4f03f24200403f330ffb03dfc0036f3aec41c640dabea2cc80d80029
  | 1, 3 => 0xffffffdbbe28b32fff08013ffeab3fcc000003be38bb203600000003c6a9
  | 1, 4 => 0xff8fffcbffeab3fcc080c000da822003f000ffbe39bf2cc0c4f03303dfc0
  | 1, 5 => 0xff8fbecb3ff13fffffccf133db13c0bb8aacc84fc203f03e000eeafe8b36
  | 1, 6 => 0xabef3ecbf03bbc0cf6f5fa7f243956fff080b7f02ab0003f00012afa8b3b
  | 1, 7 => 0xcc0d5f26efeab36efef7fefffbfffb10708036afb8bb2abea2ccbf242004
  | 1, 8 => 0x553240ffdfffefea2ccbffc3944ec0e6f03bfbcfbbabfa2cdb30313c0
  | 1, 9 => 0xef8e6fcbbe29b72fffffffc0fccc3ffc0fff240d8c429ab8e6fcaaffcfbf
  | 1, 10 => 0xf3aefffd648dffefffeffdbffe9000330eeafa8b3beffa2cd84042004
  | 1, 11 => 0xff9aacdbffc2016000f1aa40240016abef7feccfca83603ff1afc0dbc680
  | 1, 12 => 0x3382a0cbffffff6ef8f7feffd82000ef8e6fc801c440dffeeefc80040004
  | 1, 13 => 0xff9aedd80ffc6adfc0cef03be39bf2fc90c5100fc443ffc0fffec0d80029
  | 1, 14 => 0xefef7fc950574cd036f1aa6ae28b32fff0c5100fc083fff6fffa7fe2ab32
  | 1, 15 => 0x3f000b7300114000011024003dfe9fff390b7f243956abfa2cffffff7c4
  | 2, 0 => 0x5470c1340000812efe00000cffeebffff5d312ae3dffbcc0f7fec00313c0
  | 2, 1 => 0xab8a2ccbfe7bbf6000f7f4bf273bd6000f7f0150174c923e330eff03ffd2
  | 2, 2 => 0x1010c11001c104dffffffdbfe02000fc0fdf004fc203fcffc4f13fffefb6
  | 2, 3 => 0x3f000d88f88832ff8fffc8cfcec3fefee6fefffcec3f000c4f000001952
  | 2, 4 => 0xf5fa40db82a0fff080ffbff9bf6ec8e6f495dbf6e9001041133000000
  | 2, 5 => 0xc0a0041c200d03f020fc404640dfc0fff00003c6a9036f1aa6afe8b36
  | 2, 6 => 0xab8e2ecbbfb9bf2036f7fec000cc3bffefffeeae39bf2fffbbcfc0dbdfe9
  | 2, 7 => 0x655326afa8b32ec0c4f03f27ffffffffdfb731f13cd036c0a00cfcec3f
  | 2, 8 => 0x476f5ba40fc002d33f390b401d54cd000f7fed10154c903ff7f13fffffed
  | 2, 9 => 0xfc0fff00c00ec00ff6fffa73001140fc0f9a02affcfbffc0fff000dbd6e9
  | 2, 10 => 0xfc0fff00c00280003f000fffdbf7e933f08013ffbffc0cc0f7f03f273bd6
  | 2, 11 => 0x24cffe6ad3363b0a7f03ffe9cff000fffdbe6a9fc0cef03fffe6bf
  | 2, 12 => 0xeff00394030008003b201952fc9ccf13be3dffbffffffb7fdb33c0
  | 2, 13 => 0xfffeaedb3dbc7a9000000033ffd7ffeffe6fffbe28b32cff000133db93e0
  | 2, 14 => 0xffffdf13ffffff603600003ffbfff20005122730313fb000000495003040
  | 2, 15 => 0x6500024003f0005530330313c0ff6fff03fffe684fff0a05bfff33ff
  | 3, 0 => 0xcc0c0a03f27ffc403e000ef3dbc6a9036000033dbd7c044004103fffffc4
  | 3, 1 => 0xfc90e513fdbffc000700034c24ec3ffff3b013fdbefa9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 398 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 398 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 398 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 398 then wireAt i else 0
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
  | 3 => 1
  | 4 => 42
  | 5 => 812
  | 6 => 1308
  | 7 => 263
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd1355362
  | 4, 0 => 0xfd5af6effbc7d744f5140486cc18d91eca1949bdbe1eb08fbcb17a3db9264ee8b8b7bf54adb6e08aac56985ca9906e15985a355e780e3fb3640257ec618496f26128ded2608282e2601d51f25a767546592f16235784d85a4d21691848c76f3648c6162047158b2d4622cc2f3f7ce2913f45eac33edbc8593b61d2212dd8b08a275702f525c5c2511faad2720ff7be810c77e97706f4fa0e049d60c1043f921a02e372e80094b606
  | 5, 0 => 0xa4f74cf0a0ea6660a0877dc09acbfbc096511bc093b440b0928ef01090d8cb00902241808eb50fb08e08a200838a89a0834f383083294040815602d0802f8cc07fe44430764b80c074a18440715047606df283d066fa79306567a1d05e7e80b057e89740578c0b0056213420511efe204f87cb304e7b8a404e59f1d04955267040aca5704025c610400cde903aa83aa03a91b85037beaf4035596890345f419030fb6c902da678c02cebba002ab90ab02a9d428028882b802794a4302647427022995010201404e01d006aa01cbdcec019b5e29013d87d8012ae32a01127cdd010f0fce00b8ffa400b2b0bd00b01712004ab143003d59e40036dc05000e4d6b
  | 5, 1 => 0x17b655ee17a10576172af62316fff605168e9afa167f446b164031bb15f9118d15ecfb941580eb56157d75ec156162e215368cd914ec319814763ea614614e89144c466b13f31eb713ed426813ea8911139b110f1376e985135fb72a135a5ea61359cbdd13461672131b285d129d9da3120d80e2120c5c8611857a37117d2b6011568b24114bbefd113d4db010f8fead10ebb2eb10815f45106adcd2103d99e5102e577d101b46490fc9393c0f4b5de20f0a18dd0ed328f20e34955b0e15fe800dedb5560d72c5ea0d3289370d1aafa00cb5a2780c99170a0c5d82800be3aaf20ba50fe50ba2e2290b7b26960ae0eb8c0ad5ec3b0abc3b260a94482b0a71eff9
  | 5, 2 => 0x22f9080822e3e6f122b5d1a0229c16a022516ba72247f7f72205d51021fb021221c7345f21a624952199ecef21724ac220afb75e209dd8f320844c7220697e91204d08d61f6e9d281f5b48791f3224101f2001a11ef4a6fa1ee0f5c51ed45ee61e9d85341e260ed21de057c11dc6f98c1db00d791da0ddde1d8b65bc1d661c741d3761a81cfc38fe1cb2448f1cacd1a81ca8ba771c90ee971bfd1be71be201441b9e7c541b8694141b78cbd61ae18bfa1ad25a751ab3e9d81a8b9b851a5b6b101a15401519d9e8c619bd195419b34235191a4b8018fa7bf918e1198a18c2bf9a18af11f9186ad43118557ad4183ca1221804156b17f8a08c17ed126517cd9c14
  | 5, 3 => 0x2f1eceb32ef199dc2e952c8b2e916c992e8d2ce52e159a262de54bbd2d80dc282d74d27e2d62a02f2d2193012d126e932d030ebc2c30c4cc2c00d37b2bfe913c2bf129bd2bd4349e2bca95592b715c1b2aed8adb2ad728ff29d0a40b29c8821c298bf0552989647a2986c32e2915be80290f510728f9a02b28d9ef1328a6bb2828918792287c13642852bc6e27fff19727c016aa279fd724278238c327504b7d271c7c55270b7b2b2685a011265a172c2650f699263ff02b2616c88a25de9fc625d1c64a2591a7f0258fc3ac2575f468252a9817252080112505e91d24678ed22456b9282438efb7241ccbec2414a2ce2403b42523a7ded72378bd4b232181e4
  | 5, 4 => 0x3d9e6ac63d4ed1fd3d1f720a3d16b26d3cdc4fe43ccf25883caf1b143c84e43a3c50103e3bda1abf3bc907423bba20ad3bb52ce13b788ad83b4752b53aef7d553ab0dd673a19d02039ad5a5c397769e838f36d5838b9533738af493c388ffccf385903363842e3563760653a372f60813722ccc236fd6e7236e2e95436d26988364588a83610205b35f67f4f35d084f535c66ea4354ba7e2353fa750350b182f34ef840134dec0c234a0fc63348b907a3462f4ef3436676c341f3df033e927d0339f5699338524a8331a8a843304432532c8d73d32bbc4e7325fd99a325eb2743243a03e31cca9f430e30c0a3082f10c305148992fec7e7e2f85b82f2f5d3d69
  | 5, 5 => 0x4be4de084bbd97f14b8a6f2f4b78dc304b5186f64b1084494adab4254ad19db34ad143a44ac0a4db4a93caf14a70dfc04a44cb87497cd89b4956ac5e49310f434924a5be4911887448d1f7a8489403dc48782ff7482203a64812602c47c30e63474a1cb1470e526b468a16b8466bbcc846699ea54654d09d465112034646f8644606725d45d6845a45c60b21458511f74569687e450ce5d744bbbdb444655be54448732d444770db441ee78543f44f6e43bc819d43b3887f439b05d64380add2431f64864319015542e20aab4283c30e4229d210420034e441fdeb0441a645f2418482c8412d52794100eba340c049e8404c76484002b6f33f7ce2913f5d803e
  | 5, 6 => 0x5c14e1e05c0cc67b5ba267c25b7814475ada20b459e1555359e1055959c2b45759c1e86759c07aa458f5769d580b675457e9520e57e04507576037ae5742664d56f8333056d9550b56d7bec256b62a165697d026566c071d5669c2a7563e5a2355ed1f3355da815155651d14554c0fba5544c1595539f904552e6423545cb23f542cd4945429d1025414358453e2163f5394cdd8537b0ae152ddfc5b5288574b51c36e0c5189557851704bfe5164e5e751580f0651556b9e511a3208510d7251508691324fc7d2464fb0e2604faa9c6b4fa068874f8094664f52abc44f50e4e34e7fe76a4e0396b74da611834d7d43484cd9ce094c93db9b4c66de244c0410ad
  | 5, 7 => 0x6e0ca2726d24e4eb6c7793ea6c1f03056bc1e7d36b6622856a97b20169fcf0fc69da978669a512e468b624e868b364786862a5426856dfd66813d06767eddfbf6763842a66b03ffa66a8370e6666011b6619329165da34b765a420bc65355b27650e63826505d29364e6ecd46411cb6e63c8d328639f6c93639d95dc638a24d06377f2ad632e6ab263058f3462d2d0b762b2e5bf6261167861f18c8561e71c7c617a67c7613ba03e6106ef1b60fd094860ad405360a79935607e4791603e1a9d603141e65ffb52095fde601c5e9178815e7c5b685e47645e5debe0825de2c0165d569ddb5d091dc55cc548395cb18c275ca015535c3d2d6f5c2c593d5c2bb308
  | 5, 8 => 0x7d6a4c8f7d1c07c37d0cdb577c4ebb707c29c3657bda7f8b7bc2b7377baa708f7b521aad7b0aa60c7ac96b7279a7bd9e7970c4cf794783347895a0267879c6a5786d12ae7818a8d87816c4ef780293f277f06c1477ed08c777ab50357769a24f7738fddf76beaceb769d418576529162747c3bc67455d372743c8e21743b90cc742e505a7414286773d34f3973cefed673b88e70739bd2de73965e8f738ac043736d201b731ede5a72f0bf0172aa591a729d2aa7728d91aa71eaf12c719988d371529bf171445562711e259970f6cdce70edf3fe70ced36d7072bbe56fe1c4fc6fa4acfc6f944a616e9b8ffc6e87c2666e5f1be36e462f656e3fd7dc6e1ed8f4
  | 5, 9 => 0x92f7f61792d7c9cc92d588d29293d22592429dc5922d1364922251d3917f1420915cd87790b220d490a9aad4906f09869051d89f8f0e29b28f086df58dd183188dafd2858da1d0db8ce94c6b8cd5d5b88cbb23138bfe3a348b328fc98b04474e8af57dd68a8303a489f12c9089bc1a338941f16d88ff49d688894a5a87ea96e487d6740f87d34ceb87829fbb8708d7f986d370a886c8aefe86c408ab867f8db18611993585d3f3cd85d31fbb84a9f027846104f083f717e983c3a54983963290835e8c9e833f375f833d9ddf8335eab682ad5218828ff56d81e23ce3809f1c877f90485a7f761a457f76197e7f3537217eeaf6da7e4bf55c7e180fff7d890ad8
  | 5, 10 => 0xafdae1bdafc6e3e5af96b2b6aebeacb0ae1201efad8d79f2ac1fffb2abf8e344ababd971ab9f7b75aade6acdaa9c065caa3de088a9f97b92a92e6962a90d1b34a90822d7a85e8a78a72a1354a662087fa6091723a562a871a4e6a2d8a41c4912a3e40c83a371fcf6a35d452fa3451628a33dea5aa32a8902a318bebba129ca95a121e104a0fa1487a07a0f599f9197c89ef24c469e8b46929e4367279df508b09d7736749d771fee9d72cb139d523bd39d484b309c9e9d479c421e9a9bb81b239b639c509b13f0f49ab415d999e3bd02996e682c9966ab289841fb049719635596d2990195bd750395a1a6aa9516c72a9477f72f941c09ef9383c94393787a54
  | 5, 11 => 0xd73042c7d6b7eb83d6454e8dd24bc967d1464417cfe9c8fbcf695c4bcf1025d7cef38287ce85b9cace5f080ece03816fcdf4d0b0cca28068cc827f23cbdc80f5cbc489f5cb743bbacb742ac9cace72c0ca7d3db6ca4950e7c9c87347c98236bec7a31cb7c6ae4cf9c5b27fe9c46aab2ec284018fc274ab00c23a972ac1ed3a8fc1792e1ec175b184c170d78dc15cc1abc0af2a06c0206f46bffb7578bff417d9beaa1a58be8157f4be3deca1bc6cf0e6bacf3bd2ba0aea68b9abada9b9a199e5b9505ff8b9375ae3b7eb3688b6c17868b6bf1620b6b1a1bbb6287dbbb5ff2e0db42a5a18b3b28bc2b30ffa90b26930b2b09b41fdb099661ab0476fefafff0d62
  | 5, 12 => 0xff8542fafbdbf361fbb09223faf38bb1faf37397f9cc8aeaf91fee82f8cf8b89f817bf2ef6cac03cf63a321cf5fb5a9ff4e3fc31f4a7c461f463b41af3234234f293a19ef1a9bc8ff02de3f1ef14cb1bede4e836edb3598becb5d4bfebaefa78eaf18d1aea3f4bb0e96ed202e9275f78e84f83e7e4e04b0de43fdfd2e2baaaa0e276f2b0e25bb8e7e249d52de1f85ecde0ff06e2e073c5b3e04aa215dec3178edb6d08addb5cb112d9b4dce5d84b93bf
  | 6, 0 => 0x70c65d906ef9f1906e3e70106a2e62106748bf1066fc16c064e983005f1af8705f0ed4205cf3eac058cb9a1057bc36f0577b48a05619231055d1144055c6c690502d10604dbbacd04c4c4db04a648100480980c046142ed045c430c0454ac58043fcd5f043edab10419fed804166f31039e6ef50389a9680339e45902fccd9e0286c3fb028340a6028054ef027bf796026f726b02673ecf0258152c024652ac01faf53b01cacaa301c7176f01a88ed5019b2e280192db44018fa1c001836db8017aad240134fb1401334583012b26390106ee160103fc4600e5a11400ca522c0095fe58008a41d3005dde9e005183e9004ab14300362500002bcd740019c658
  | 6, 1 => 0xeb310440eb222920e9f4a040e9b23420e7c94ba0e67ea200e3a84df0df9f5cd0d603d620d448b8c0d3050e80d281b5c0d232e080d1b819a0d0f63510c99170a0c9816230c8c108c0c7a8ad00c794e150c7323c80c72b6c70c70c05f0c6241440c1cd0980bd496ec0bcac1950b6cddc10b2bb0f30af3f5660abc3b260a904c020a6374660a601dbd0a1df8690a05ebab0a049f0609e8227d09e2d53209e0b10209c3bbe209c25712098a7345097b2e910974acb70950c334094534ad090390ad0902ea6208fb7af408e2248108a4a652089a11e60851498908464496083918730838bf6e0835ac870807e47a07d43bd807a15ad8079b6018079626f1074f154e
  | 6, 2 => 0x18205e8218172fd718141b60180fc1881801111617f86ab917ee48b617e7883517e043aa17c830181799f7b2173c0c851653f42b15dd45f515d1f59015ccaacb15cc215215caccce157f21461539161d1514191514c4c02614bded3613e3a08713da2e3313ae7dfe1380465013677a97135f2e651355d8d11352fa22134f62a5133ab7ef1326348a132049f61308438a1261d1ac12243a6e11b91b60119de6b2119c0bb51192cca8116e1dae114826e111405395111c58061110da701102bcb910faba9710e6372210cdf41910c692c610bc82da10ad9005109041c4103cb59a102c3418101de0230fda308c0fd0f8940f968ca50f3428470f21640d0ed22317
  | 6, 3 => 0x1fa54beb1f9fbe151f9f9ad51f893f6b1f7c0f2b1f5b853f1f47c8171f059ddd1ef4bb591eea002e1ec46d371e8c3e451e7626251e51df251e20ac6f1e09178f1e03f1c71df5f9091df5f4fe1ddc9ad41dcee4f41dcdb9531dca61691ca110e71c9671331c9359631c8b48501c89bdbd1c74dc7a1c5e06571c551b1a1c21a9091bc1fa9d1bb3ed9e1b9e420d1b961bdf1b86b2901b4f0d311b1172941ad907da1a7efe611a60a4711a593a9d1a3d9d911a1b669419eeaab519bd195419aa96a319aa5ef619970be91996f2b619622fa31944d0ef1943b97d191164481903200418e1198a18dd535218cca47a18cc313f1868507f1855e349183fe347183d86ec
  | 6, 4 => 0x26f4692d26a7d8c82693cda3268b47122679b96f26753ad626749b65266e50eb2668dd2926665ea2264772c7260cd70625ee2d7925dedb5625dd4af525b7d65c25840aeb256aea28255616f8253e7e39250d9b6b24ba2bed24645def24461b9a2445d86823e1958623c2f59923963d75236dc4ae2357798d234c314a2314682a230c24dc22d5e67422c72bd022ad7109227f2c85227553e12247f7f72244f1642208b2f52206e6a821eefee921ce070521c5b0922156a214214c2bb0213612cf211f5a1e2101821b20fda78f20fa5f5820f8cee720e09dd120cabb1120b8053b20a86a9b20995310209649b82024f984201106fa1feaf64a1fd04bf71fc3fe16
  | 6, 5 => 0x310cae9730d0a907309ac3613071bfac306fb576300ad86e3005780d2fe977eb2f9ed6502f9385702f728d8c2f64430d2f5d5ce72f56b5af2f4a3f3c2f0f388d2efb289b2ef0b2372eaacdd32e741e6e2e4c606d2e2556de2e159a262def36912d6c200a2d5422672d179bf52cdb1c992c2c4f8d2be4b8a32be23d4d2bcc83902bc49c8e2ba42b672b88119a2b704f762b0154782ad1da792ab3fe9b2a9f3de52a845c9e2a81a46f2a68e0052a2c0b2429e4ff8029ccfb7429ab90f429a99119299c6476298b81f22965a47b29518bd728d6cd9d287b366d286beceb2863f0a2285d9a7c27bf37c4279058002759ec60275790002742a8a0272c33b8272af6b7
  | 6, 6 => 0x39fe304639f6b36d398f139f3973791339468ace393601be391f0ad3391c605e38d6bf9838a271dd389daba43843e8dc38289a4e3771cf083707614a36f9648336c831cd36b5993936a699f9367b5424364db46035b7008935690c9835202604351c61d83503672134ef840134e3130434d70fb434d25bed34ad56203494fb7934776902344334b5343c8eaa3433755f341dc98c3401af2933f5626833e0f6f533d88f7433b670b333a16ebe33922515334907cc33126f613304c69432d1662f32c083ab32a037b9329c4a01325941863256c1f6324f3ba7324315e23210798431d5c3b231cf5ade31b15e7e31a30bc53173b69d317029b7316c3c9e310fd5dd
  | 6, 7 => 0x4292138142652742424ed1ea42447140422ea46b4222113941f2aa6641bfaa8140f8924740d54fd840b1127c40852814406b7d1f4049b3363fff155e3fe8a57e3fdb46ce3fd2bdf13fbdf6b83fab01183f898e433f1c20c33eeef8253ee1380b3ec1997d3eb9adfb3e92ed743e8704713e4ef0c73e04f8863dfba2d23dec0a6b3dd496fd3dcdb1d23dc649703d6841a33d6473453d2f9a8c3ce438bb3cd28b403cc908a63cc0757d3c9eac083c9cb1393c839e733c7436733c6ee3e53c63bad63c5737783c1f24533b8de0f63b6755d63b5f30243b4d48c63b4545c83b0bd35b3b0427223aef7d553aec76c23ab380243a8a78203a51c5573a1109c73a05754b
  | 6, 8 => 0x4e2f5b7d4dde4eb74dacbfe74da914a44d36b7554d3679b94d2dc2674cdf4d914ca56c574c89cfa04c4ed2444c49e4e84c31f5604c0994514beb466c4bb9f4bf4b7f81dc4b53e9914afee46a4ac8185b4a8681084a77d1c64a759e844a3cf0054a07e85849a6837f4981975f496ce94749495b6948f9162848f1cf4d48b25dcc4890fd494843d4e84835faca482adca447adbb1347247a0a46ca788e46c0f6b946a8490f468a16b8462e950145f541c145eb157545d04c4145a9382c45093d4044ee87dc445a1fc0444f34bf440a12bc43f8c1e643f803f443d3752c43c929c743b84743435dc1e3434657e942e20aab42d2f6a542befb0e429964564298aca8
  | 6, 9 => 0x5814941b5810a0ca580b675457e83cae57e6679d57ca377c576aa49b5762f41c57548e225723ad585714918d570126735700f8dc56d0d04d568e7d49566a328056115adc55e65bb455c9de22558ff0f15561b102556108ad55270735552501bb550b403454ff7b3654e62d6b54c47eaf54b326ae539ebd565363c82753624ab45354a45253497b3752adc3c752a7e716529c0b01526e792a523400f35212111c51e9746251c4ee7651b1c349518ac152516db04e515e69e55084eb3b50790f26504759fb5027f7a84fedd10a4fd90ede4fd13ef14fc5335a4f841d304f6d0dd34f65e1d64f1cb44d4efb8ecc4edb4e4b4e683ff44e629b174e5f96a14e5e85e7
  | 6, 10 => 0x62a401bd62917201628ecb52628844756277e8b8625fffc2620f562461917c20616ad6cd615418296151089c612dc77360d2a4e760cba1d7608c9ce3607b59ca6053bbe5603e89cb5fc606365f6d6c9f5f35f0995ec44aa15ebcc7675e3eb0395e1246ad5dfe6c9b5d4da9325d314b495cdfa3935cda4e285c952e7b5c9156cd5c4358d95bc5f10d5bb3c22b5b9b57615b0f42f15af95a305adb316a5ad248ee5ac93ca15a9a2fc45a866d6d5a72549f5a67b0c45a4704fc5a419a4d5a339ca559bf91d9597cd536592f25375920845059077f885900723458d9169658aff4f358902adc588b0df7586e15b4586bdc585844b4e9583577ed582b078f5821cf97
  | 6, 11 => 0x704a43346f7204086f644e056f59a69c6f54c0326eec71006ee9d6696e9323da6e7163806e5e6a026e3764376e2ea1576dc0aca76da1a5546d969e716d8e9db86d7d85bd6d5923ba6d511bed6d4e52e86cc8ef006cac0f1d6c0304246ba311456b7354d66b3a9b466aded1236aa5f6876a6c73d46a4ff6426a4e45bd69e619b869a44c46696d68b368e7f48468b3c978684400ce6816db2667a3cc7567a00d346793fb27671e2d39670538de66d8e17166aea64e663d024f663a77a9662ed3d9662b80176619e6a46616f5f165ca7ef765565868650deb7d6505d29364e6fa1264cfcb5f64acc58e64904d846413f2a163b337246395127d6393953e62c4d538
  | 6, 12 => 0x7c1793ac7b990e0d7b597ee87b1814187a7763907a5095a47a30be8079e85f7479b6a23979b1fb09799bba18798c60ac797a2a457924c0c47924287778f9e33078dc7fe678bbc6ef78a89a5578a11590786d12ae773811aa76e1daad76d1c53b76a4ac21768a4ba27665b07e76529162764eef9d76325e6475d30a1675b44ea5756f3022750b4f6274cf2b63748e47a474870a1c745818c17454483f740a946173c2cd4a73c1f9e473bd2c3573aa578072e91fab72d9aada72af184f727451e6725d6b3e725d2ce27258893f7233bb10721ffa40720617a871d852be71d192f7717d13577169db4b71489c5c71329355711ae65d711a7d2c7095e1bb7075b30b
  | 6, 13 => 0x8605489c85d3f3cd85ca1ab885b5e65085a4f998854ca25b85419264850401d184f1d59784669e32840a370583f7d0ed83f7088283f131f083e1b85e83d6e4eb83d04dc483c50d6a83b43a8f838440f3835c4b9f82ea71aa82b568968262c6eb8256026b823c678182313e7f82189cc481b8aeee81a5dc2c819564e28159b5298093d2858090ad85804d7c1d8016a6f18001b3698000ff177ffae2447fa48ab47f67245b7f6299947f38021c7f169c8c7f0950ca7ee9505e7e9cd1627e4bf55c7e41769e7e3ea3c17dfe55387def5c557de55d3a7dcbd3407dbfdbf57d6cbb227d2307bf7d1c71b07cfe2d237cdf58357c283c837c1cbd3d7c1adfd67c19d744
  | 6, 14 => 0x8fd2afed8fb310058f5c14c58f4f3ce28f3af9928f31d1008f10a66a8efa16c08ec5b27d8e5f06ba8e5bd80e8e5bd4038e26a1db8db74ff48d99ad0a8d67e1cc8d3484618cf2f8e88ce20b168cd14d498cc6f31e8cbb23138c90b5948c8736d58c55a9f28c3d5b5d8c085b7e8bdbf9c58b80fb738af1db7b8ad484c68a8145998a7459a98a3d997c8a329c168a1ab9c68a016f8989ee9fe189c143c489be5dcb89b2ec9d896abd0e89378a188906aff288f2e98388f1c89288956586881d2b18873aa9388730e733872383d8871e7941871d08cc86eb0e1586d8662a86d6be7b86d370a886c9817e86beb6a886a051358681ec2c865b0967864e39a98634cdb6
  | 6, 15 => 0x9f2d7bef9f2d73bc9efc99819ef1b5759eda09169e9b50d29e7b792b9e6ef9659e3f09139dced4c99dc919de9d859a7d9d0a80149ca412189c879c8d9c417d899b55a9069b485d449a664d869a08ca7699cb3bf5998c85cf990d9c2d98d8ca0298a88475984988d397f199e797be37a197be21ea9790d5bc975e25909748164b9726f00696d18d5196c37d85968e5c799639ec0d95dadf539564c933956470fc95314192945faf0e9428b4cd941748ee93c9c8cc93bf9976938d2eb9930f3d07930e45b792f0429c92b41a0492919ddc926ae38d9233e60a9202a21b91ab45119168240691432c2590d4224d90acb4f8906da9a18fe113f68fdf97088fd3c834
  | 6, 16 => 0xadd29deaadaeb49bad726bb2ad35eb07ad35db03acd1fa43ac3284b5ac31d9dcac2e13baabd9d5d3aba23f9cab97c7faab8cf8c4ab261b9eaaee3883aab47f5aaaa6b8c3aa3de088a9e6a521a9e1dfa4a9cacdbaa962d356a95d0e01a90d1b34a8fa2f8da89bfaaca8889954a7f76650a7cb0ee3a7b150d2a7a461b3a797960ba781683ba750d856a687ec6da643a6c7a562a871a560df36a5383af2a483a891a42880d1a3f1c887a3a0003ca39960d9a339ffb7a31f8887a2e51edaa2e25a0da254054ba2130047a2056289a1ea4761a1ae3550a1411324a13980f0a1183b5ea104b7e1a09d2757a06208bf9fd86c919fc48e2a9fa3b9ec9f9545139f8a1b47
  | 6, 17 => 0xbdfa7115bd701282bd407761bd378c76bd2bb12abd0aafa5bcbbf95bbbc139c4bb868e0dbae8b5b4baa472fcba89d851ba71a487ba21208fb9bfc0bcb8f531c9b8f1937db8e5b63ab8d8eba2b8817721b87d3c2db7eff8bcb7a9a4d5b7781218b6b1a1bbb646922bb6408133b62d1fdbb625538eb619d504b60ae20bb5d61797b541b369b5398362b45706ddb448b408b42304c7b36423b9b3075339b2f3e644b2bb88e9b27bb531b2688431b2340b2db180fa14b174a945b11b6fb4b0e64cabb0df7b5ab0cc624fb0c2758fb0424fb9b04041acafdc7d46afce7564afb786ceafaf04d2afa3540faf9bf0daaf42b67baf33a48aaed1a22bae95b5f6adf8e4ad
  | 6, 18 => 0xd34e943cd3366370d32c0161d31929e5d1229a47d087c082d02c8312d024832fd023b140cf8ba40aceff7773ceaa3ac2cda354cccce75ed8cc8eb9a5cbf52e74cbc44c05cb7175c0cb4facb8cad3ec36cab11daaca8697bdca20aa4dc9339848c92e3ef1c8e5e82ac8b7cda3c86441e3c85ee1aac7c28e74c77c1925c6b6995bc6adc8bbc68fb06cc67d7229c63f6d76c5aacc6ec5748736c5692bb7c52f8cedc5132b72c4203b83c3e797fbc397105ac2875639c1eb80cbc1a137dcc1993723c17fe893c17444d6c165b967c11bbed9c01ca0f8c008f1bcbffece45bf4b3f66bf48bb90bf0aff3ebed38855be959525be9311c5be3b8545be1fc57ebe16a6cf
  | 6, 19 => 0xef0503edeedbbeeeeeab4411ed2bffb1ebc3ba88ea45da62e9813e87e971ababe92639b5e8d70013e8d4c686e8cb4603e7d44018e797a286e742af5be7033ddae6efd524e69a32fee66ea870e6121aa8e5fb13d6e5628cc9e5569bbee3e22931e3c75ae1e36f554fe356b180e1fd404de1607d66e110d8a9e0c012abdfc87dc5df87792adec1afb2de1f3401ddcf88ccdd53a086dd2f55bddcb1fe0edc2a4051dbc130ccdb9adc85dacc58e3daa5b390d9039d75d8a653a3d89326f7d81a8edbd809c98dd7dfa6e0d7df3c7bd7c1ea25d6eb9f61d6d0174ed6b7eb83d69b2eb2d5d00b3ed5cacec8d546f26cd4b558c6d4524f42d3e85c4fd3a9eaffd39dd231
  | 6, 20 => 0xff6dbd92fc76e857fc041d0cfb944ea0fb3d9dfafaf37397faec2b97fabff539fa9491ecfa60b367f9f0b11ff97ac943f7f1b1f0f7cdb544f6e7b623f6a6e839f67b869af675d4d3f4e3fc31f4969f18f433a826f19eb4d2f16b19c4f13b4fd4f113de5df016b3baef945754ef8e2729
  | 7, 0 => 0x2747676426d2e27b26cc10b625f45a0a258313ae244abdba23bc3a9b22dd9ca4226651e721db51da21cd34232051a90c1eb9d5f81dec13431dc3af571a2c5dcf19b565d918c456a217a7488316a6373316463ad91619e36c15ae8ff11539161d13ee11db138046501355d8d112461eb011b6feb8118c6b43116db9181102bcb90fcbd32f0f9ab6450ec7ac510df60a700de22c090d4089fe0c99170a0c5338110b5e997d0b281df30b0d3e1c08579eff080f00b6080324a10718dce906c6225405dbbfc905ae739b059b0b8a0594355204ef2b3004e11b64042a3ed9040787cf03b345850381888d036994cd035c15e301dd375501d871d8018fa1c0005183e9
  | 7, 1 => 0x5c4358d95aad7f8c59fb86ad59f4d09f5826421256f90c6b552343ac54a1a6015494958f5468780953ac821552feffc15242a5305157cf37509a8c8350071d664f6fd5cb4ea2bb554df35b904d54d3a94ce1e6e64bd84eaf4acfecb54a8681084a7d4910490a709148e9f6c246d2512246c3f18245e3386645093d40422df7a841782dc64136c7c440c995974014b6a63fe85f393fd77cb53ea55e613e3c9fad3d76e5f83d2da0e73c89f64e3b5ae7103b4a048c3b0dd7453a6b1b71370f05cb3607d9b8345938ed3441efc1333fcb4b3330c95132261acc316c3c9e2fb477982eb68aad2d81c1522d70dece2a9c8e8b2a7fdd4329a42bec27dd5e9b275849e8
  | 7, 2 => 0x99ffdb2c98620f5397a135e59409aec99373b4d791ff33659196cede90cb0ee88efe3bb08ef976338e9b850a8d943e6f8c26b56e8be7ff488b03fdee8ac2c8c98895658688911e0388630882881676f0876dc0a48337133a8185187680241e067ee4c9277e7f6fcb7ccd7b8e7cbc990a7b62296b7b4d420b7878e1b37800731176e7eac776534a6675d049fd75569c7772b13d5d728c1fc3725c78906f59a69c6f0a97d76e9142d06de239ec6dd95f946db4f8616cd73de56b77f6f66a0ad5e069ab8c8268f94eed677ee248674561c567347f4166acff766529033c647ebd88641ad7b962a5bcad616ad6cd5ea56f395e948cb55e2b7e095e1f4b135da4eeb5
  | 7, 3 => 0xf4aca09be4f63585e2d339aae106bd8adf74b22cdf503134deccbe1bdec25b51dc8f015fd982450dd86d9421d736a5c2d62b74ecd3f3557dd10a79aecfbca813cfaf19ffcc662034c8b7cda3c8a6574ec79a7315c6adc8bbc401fdd4c328de13be623699be012b86bdab1f0abc7c23c6b9d7929eb8c2340bb89ae6efb6e1c6c4b6d6810ab6cffbabb4fb7aabb4047721b0128facafb2c151af9bf0daaf57cabfae3e3fdfae1cb33dadf46327ad0c9604ac1b3a35aaca5296a91889b5a90d1b34a8270bc2a650ab2da5170262a48f84a6a339ffb7a2130047a19586529f91547c9f7764109f2d73bc9e8d53559d4afa529d20215c9cf12cd89bfca26f9b95b145
  | 7, 4 => 0xfdfd34e7fd34185efc7971e2fb1051ccf70f6671f645b695f5a862cf
  | 8, 0 => 0xe96adfeab9f5ec8ea92b75245f32b75e2957f7c71a38d81412ad22850c99170a02274ca8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2c8408260a000000000001c0000012401028000000008103000aa4010860a000004d32080c0000004051028000c048c1305ca9880909a80a00304c0028c172a4602446a028000a0400e3050000000000002000004d23080c0000000608808000000000005001aa0801c60a00304c0018c14000000001081650c1048c0405001800918260a00000000344072a6002460a028000000000003ca9080910a80a00000000284080003020071828000000000002ca8080908280a00000000000132840824402028000000000000
  | 1 => 0x80908260a0021508134c1400408100718280055200023050002c8409a60a0000000104418000001c03102800000000a103000040909a60a0002812304c14000008203102800020380a305000004289a40a0021484008c1400a612201182800000080e205000aa0701460a0002812104c140020808071828005520006305000002801c40a000000000840c0000000070818000034002205000000000c2040000000000018000018a26102801402440e305000006080c40a000000032040c000000002883000000008c103
  | 2 => 0x822060004410038c14002a900051828005114002305000000401c40a0000806028c1400010242098280000038022050012a0908260a0001891008c140000082401018000001802205001286280460a0045480210c1400a400a0718280145420413050002c8291860a000280e008c14000000020081001483144c305002908298260a0005905200c140000020031028000a2440e305000000301c40a0000002018814000001c05102800c1048c0305000000881c40a000000013440c0005004031828000031402205
  | 3 => 0xa20600054d0028c1400a881c051828000203806305000004601c40a0000005200814008090042182800941340e305000000501c40a000008030481400000200510280000414802050012a0909a60a000000d0308140048920011828000000048102001282080460a0003806028c14000018260102800d500806305000004611a40a000588c018c140000182061028015000806305000146880460a000000031440c00001a005102801501340a305002902080c60a005044d030c1400288a0051828014831402305
  | 4 => 0x2c0800c60a0045402028c140000018051028005532002305000aa0101460a0041409200c14008402426982800d50400a305000004808240a002348c018c140026a18429828000000084102000006880440a0030490300c14000b18003182800511400e305000aa0401c60a00000d0018814000a8a007182800002140a205000004600c40a00144c9230c14000002007102800002400e2050011a0911860a0000080028814000301c011828004d31002305000aa8610a60a001548c038c14000a81c051828005503806305
  | 5 => 0x1a26800460a00000500288140000098071028004d1300a305000220801460a0001812304c14000300407182800002100a205000004610840a0031012134c14004a0a26018280000314c82030012a0100c60a0001811038c14000a8a005182800060484d305001186801460a000180e028c14004290807182800003140e205000002090a40a00000410288140000180031028000014480205000000301440a0000085018814000001a0510280000214022050012a0701460a0000108134814006a8a0011828000030002205
  | 6 => 0x8010a40a000010d2008140000210209028000024002205000004880440a000004d214814000011a03102800004148c205000002001440a0000091038814000021a4290280000104c0205000002681440a000000c0188140000000260828000001440205000004000c40a000001213481400001900110280000048c0205000006491840a0015490300c140000024609028000021484205000006001440a000004c0288140042024429828000004885205000002881c40a00058c0028c1400a2a10609828008c0488d305
  | 7 => 0x201c40a000004d0388140000218209028000032402205000006080440a00000001044140000100011028000014402205000000018220a000008d0288140000122201028000004880205000002000440a00000001344140000018071028000031002205000000010020a00000000084140000108071028000004841205000002800440a0000085038814000011a07102800003040a205000000010020600001012108140000000030828000021002205000000008020a0000000300414000000042082800000140e205
  | 8 => 0x681c40a00000810088140000012071028000010402205000000001420a0000101214814000021a2010280000144c0205000004898040a0000090018814000000040882800002400c205000000001820a0000000038414000011805102800001440a205000000010a20a00001083048140000000030818000013406205000004080c40a0000105304814000021842902800000488c205000006881440a00000122348140000022051028000003480205000002681840a00000002304140000212609028000043081205
  | 9 => 0x234414000012060102800004044c205000008009a40a0000100234814000021a42102800003148c205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xa84c121409828220509044200f0703404000602c1409040200e02030080a04018080001
  | 4, 1 => 0x14020c05000170885c2c00
  | 5, 0 => 0x158a852040f0a04e261281004240808c44210107804200f8783a1c0e06c3404040082619
  | 5, 1 => 0x1b8a4140a0f04c00360f04c04351a098260219800643118000042f170085a1e000b00802
  | 5, 2 => 0x130180041190001002200fc701e01008143e140783c3d0f04004021e0ec3c2a1d0e47013
  | 5, 3 => 0x2704c4c290f08410262684c98082580894492411c3c11230008a02001100043210a43c02
  | 5, 4 => 0xf0080057030801a042b020041e2a95052120002808040114ca45101078423810000a04f
  | 5, 5 => 0x4c706001114921e2f978205d0f00886261004c225c05078545b2d1640458000080442
  | 5, 6 => 0x98a0241200008001e08990c662098002002001840002010840413098280410268787038
  | 5, 7 => 0xf0780413330403c1e36008266b1f9a87026021a4d002339984c02020a40465010a43804
  | 5, 8 => 0x3a0184073068080072041b40826020340471131c04e6f2c0081a54030e03202089b8046d
  | 5, 9 => 0x3c8a4e60009108f03f0100854543b8209a30130f0ec02000080813020a0ea080984c4c2a
  | 5, 10 => 0x3f8380802051f804001000820043e9f0442009800f629010080404010ac4c2609878da7a
  | 5, 11 => 0x984c000000008840001078004e248080486138083e85010a50826130010682408840880
  | 5, 12 => 0x479980828000382008470411a0242a30100245a28042a1c021125f022204c114382c7026
  | 5, 13 => 0x4a8e528083f07826220524c0408248992408210084c241201008001324470024804c2630
  | 5, 14 => 0x10093e1002058049e042747a714e099364e4d26530271302c1c13010092e044b04c0011
  | 5, 15 => 0x1501008081304032a40817c26420828c3c02010003c1e13289420a15280101308800b026
  | 5, 16 => 0x1c29c08aa000e04c1e0104000a91300950101c0082008108784ca75300826270e00826a5
  | 5, 17 => 0x884c2651098343c1321008cc02010100002080787013558084002068201445130980044
  | 5, 18 => 0x1c04c3c02082c96202582bc08022fab81026000640863030e0042a138088c2156ab03c08
  | 5, 19 => 0x139600820010a840265b0440c260304c04b5012d0042a5389804000129c52b3130e08c00
  | 5, 20 => 0x37a9ccc260104576195d0340445002e570025b8200413099981404032242213230084c5a
  | 5, 21 => 0x800826105f8450a024b03512065f07804bd090097889081184c1302189121e041180408
  | 5, 22 => 0x278e18413608784c02012489a26131c800464b0483c040991c54022707800c03a9344c1e
  | 5, 23 => 0x98ac9a131c0104c26133198a26010a4041e62008043800044261653b000c13618e90e5a
  | 5, 24 => 0x64a1404021c09d90025089c08c70800144000104c10116282004000102c8c02011107002
  | 5, 25 => 0x1c0797ca70402c00ca040380410
  | 6, 0 => 0x804c26080100826136489944040830c10020104ce8cd0100998cb0404c7208040202002
  | 6, 1 => 0x21ec3c390134820082d82004d16831c04456587408083280810cf010659c08130100435
  | 6, 2 => 0x6c02152d71300148d61335820100400804d50104c46386a34c44381483420082104c8408
  | 6, 3 => 0x2f8988a451490810db1c8643a884480820100404c3c040136886260f0082610013647226
  | 6, 4 => 0x43020848909808e826098080410098e9c4e170289be750980804de08375b8dc010212613
  | 6, 5 => 0x23008040d130087002013a010cc020a426e7268083c08730a1902612b25cae4718204600
  | 6, 6 => 0x13b010001c96004264422010a70980808eb753a44c043a0991c356eb8c728c1c0980804
  | 6, 7 => 0x9809b6080988c2013013bdb610499148aa02c04dc4ee003b432106700804081c0a44c1e
  | 6, 8 => 0x2f82086f3023c88a3832bac405f7882054026884c0408200a810f00804c1013010002002
  | 6, 9 => 0x21220ea0201311eca2538217038089d04c003f8983208133b83c0809865ea267a021d600
  | 6, 10 => 0x1300804040984010100980990f801011ba2609898da041c00010740439426d92296054f7
  | 6, 11 => 0x1304c20027da9c26382d880be5f75841dc02040a82626040102025010084cfa09b11f289
  | 6, 12 => 0x67af8041301098321e7e0084c260211404020108026040f00826020c808f60252010202a
  | 6, 13 => 0x402004131402986720030c08026e82008302c17c103809b1c04dd1522410a20984db8fd
  | 6, 14 => 0xf0781013040082613803fce402131b426380989826001482004fe0116054020980804ef
  | 6, 15 => 0x13021a8266e1c8700809a9c26080404c60270980a04085bbf1c8c30009404456e04e0274
  | 6, 16 => 0x1500820750133086a200361ca5b04008da080117df004818980846458781102134041026
  | 6, 17 => 0x83b202002043f9f41309be20ca709c14265813000042a0cc119a661488004c3010881046
  | 6, 18 => 0x21020106d0101010261c8e0db0823008b002369e8265f6b0219c132f8e596040800810a0
  | 6, 19 => 0x8496010020404c04c86c00804ee133bd4e38050211813010400408150a5c442098982602
  | 6, 20 => 0x1584e1a3024c304c04100aa160801420706d09919d2dd3a042140006b1804130110c8c46
  | 6, 21 => 0x1482226f51341426191cc4916108882026430c84d9626880421e748704c10130104c2029
  | 6, 22 => 0x104040497c021bccf8380a281382b88041308394100802375c4e021020b02508041ce1e
  | 6, 23 => 0x5380808ee2fb95b0aa524540425213a5d4261301020d609821dc930432c0438150642604
  | 6, 24 => 0x640204e7415099125f739083802150101042014584c0804275daee0400a0ef0708102613
  | 6, 25 => 0x80414c38000202613010082638668e886388b84e20020829c1043513d9b2450245800c7
  | 6, 26 => 0x514684c028b29c26020804026a7643a04cf20104c21191284008ef748208c1001022308e
  | 6, 27 => 0x229c08be53460100201361b20409908111614bcc262601320e8dd0402004027289808b8
  | 6, 28 => 0x130e010043a90c108e1280820a78b91810028e0e1101322894111b083600408000000826
  | 6, 29 => 0x8448262965bf1c2300882026a00136026cb1c09820040f29c711d77359e2046bba1b613
  | 6, 30 => 0x5c1023c08043240026368102626098a8f6082c3d80445330a8081d8340804ff0e29c8cc8
  | 6, 31 => 0x368204acb90448b11f8109826a72c43c260853b20260254a9dba082300810e7233ec0413
  | 6, 32 => 0x1112022339c54027980a42fb72b2c543a0229c1038233f9faa70f0404c2a1829c0026
  | 6, 33 => 0x1484c26135302026235b89826fc75809e6080c82010e1013414512538208ccb010099e13
  | 6, 34 => 0x10784c197c8221c081c84da046130403a7f0984d9c025f04dc8a7130097c3864841ba13
  | 6, 35 => 0x6880810107a3100439150202602138748c1e7002010026581219231cb3010460400a44d6
  | 6, 36 => 0x72b4c1046748097c020ca98040868009d42601008ea0209b2d4e29641084d12023fc2026
  | 6, 37 => 0x9a18100d6206471000109990e253c4404048b00826046d17d521e15395c60244c0872d8
  | 6, 38 => 0x4704c1002538222c088541432a7011182610534900489013c40826884580c0272a9c2602
  | 6, 39 => 0x2384108e043dc08df36aa61a426c0080458460211ca788008091b0f45a0829878080413
  | 6, 40 => 0x881b64a041182004b81c494da2a1c162381054801ee0800040108c043218e27
  | 7, 0 => 0x72bddca080834420e27d449de087b809eee5083dc4c08080402608133be1ef20438c1008
  | 7, 1 => 0x81041a208043961e088db89c2e57bb864cef9346dde10688081008043941010080082608
  | 7, 2 => 0x8901026ee0100a36e5688221e13013b804ee04021eef28d84c20ef7084c4c0893021caee
  | 7, 3 => 0x4395df267739410d17bb9604d189099dcef8d84dcaf28abb9deee7702236e37282010e2
  | 7, 4 => 0x70811c4089309a36ee72821c32687b95ca0893021caee81022360287c6dca0213385e413
  | 7, 5 => 0x7782236ee8dc6e2ae30438636f27146ddd2604454040870c9820ee8dc3ddd028dbba2410
  | 7, 6 => 0x79395f4e50446c10f78dc4a1ee1773bde5128dbca24ee0446dc70f71021eef27738804e5
  | 7, 7 => 0x8d808040871345ef0f87b8e370f04385c726083881008728102608793ea1e1089021dc02
  | 7, 8 => 0x395c4e27bb95c2e2
  | 8, 0 => 0x10080402010080402010
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 8 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 7 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 96 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 899 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 896 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 899 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)) (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896))))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1053 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1053 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 222 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 222 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 10 := S_62.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (3689480536234699516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126057__k11_aux

theorem PEqualNP.Outside.V_meta_126057__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689480536234699516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689480536234699516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126057__k11_aux.upper, PEqualNP.Outside.V_meta_126057__k11_aux.lower⟩
