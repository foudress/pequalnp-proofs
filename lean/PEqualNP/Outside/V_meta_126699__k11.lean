import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126699__k11_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xbb223322bb223322bb223322bb223322bb223322bb223322bb223322bb223322
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x6666aaaa222222226666aaaa222222226666aaaa222222226666aaaa22222222
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffccff0033003300ffccff0033003300ffccff0033003300ffccff0033003300
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf3303330f3303330f3303330f3303330f3303330f3303330f3303330f3303330
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3c3cf0f0303030303c3cf0f0303030303c3cf0f0303030303c3cf0f030303030
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfb323332fb323332fb323332fb323332fb323332fb323332fb323332fb323332
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3636fafa323232323636fafa323232323636fafa323232323636fafa32323232
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff66ffaabb223322ff66ffaabb223322ff66ffaabb223322ff66ffaabb223322
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff3cfff0f3303330ff3cfff0f3303330ff3cfff0f3303330ff3cfff0f3303330
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff36fffafb323332ff36fffafb323332ff36fffafb323332ff36fffafb323332
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (3, 1), (10, 8), (11, 9), (11, 27), (16, 17), (16, 24), (19, 17), (19, 27), (26, 24), (26, 27)]
def r1sG : List Nat := [0, 0, 3, 10, 11, 11, 16, 16, 19, 19, 26, 26]
def r2sG : List Nat := [1, 8, 1, 8, 9, 27, 17, 24, 17, 27, 24, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [17674228402177, 17639751221512]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe59022bb685cbe29d277db139a0613537e5d8f92543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000000f0fc0c0000a0a0a0af0f0000f000f00c0c0c0c5050505
  | 0, 1 => 0x3030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x324842714432144214642154432104
  | 5, 0, 0 => 0x32144
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0003ff00334fc0c38f3cccb
  | 0, 1 => 0xc3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xea001fa20b75fe0ebaa2048a
  | 0, 1 => 0x5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (3, 35), (16, 17), (19, 17), (18, 50), (32, 33), (34, 35), (34, 50), (51, 35), (48, 49), (48, 50), (51, 49), (51, 50)]
def r1sG : List Nat := [0, 3, 3, 16, 19, 18, 32, 34, 34, 51, 48, 48, 51, 51]
def r2sG : List Nat := [1, 1, 35, 17, 17, 50, 33, 35, 50, 35, 49, 50, 49, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 4
  | 4 => 58
  | 5 => 24
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf03b3cd3da9a19e9cdf3729f706a96af
  | 4, 0 => 0xf6f188c5ea4023ace93708cee48ad369de6ded5fdada81c5d9ab9915d619b687cc90d529cc3cd03acb366b7ac9da66c1c68e4ed4c5df4773bcd4d2d0bc9cac43b6e75c00b2508c7eb18ccb36ad55f646abe3b9dda35f290e9e9958d19bf89883983bd00a980fc0f2979fbf148a71200f8554751a7f495d5279940d0f752aceaf74635c277316d6a06e05d360614609e05b724b845ae88119587818bd574cc84f564b80b047c8ff9c4213af59416b76d541107ce13cc60ec63bb626922ce8441f29c5ac2a2724ebdc2677d96b24a513e52368236322cc126d1f36c27516da80370d0f8b7c0b2809a1
  | 5, 0 => 0xe49a92e5dc4a32a1cc3cd03aa20b34f19e9958d19e4f78d69c3a66817edf20c877ee626874635c27614609e057b2db944b5405dd4ae3d7b647c8ff9c459eb59a4213af592e5ade2929c5ac2a26366b082368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080008000800000000c000cf000f00030003c0000000c0000f000f00000000c0000000c000ca000a000a000a00000000f000f
  | 0, 1 => 0xc000c000000005000500050005f0003000f0003f0000000c0000f000000000000f000c00000000f0000000f0000c000c000c000c
  | 0, 2 => 0xf000a00000000f000f000f00003000f0003000fe0000000e000030003000300030000f0000000ff0000000f000fa000a00000000
  | 0, 3 => 0xe000e00000000f000f000a000af0000000a0000f000f000a0000f000f000c000cc00000000000030003000f000fe000e000e000e
  | 0, 4 => 0xc000c00080008c0008000c00080000c0000000cf000c000f000cf000a000f000aa0000000a00000000f000000000000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10118c510130c204c20403
  | 4, 0, 0 => 0xc805240c810e42414c0424804640c8392444804040c9201414920142c8050424f04740c920e40cd20140cc20142c8040428920140c40474
  | 4, 0, 1 => 0xcd05340d120140c8681420f101420f052424805940cb20140c960740cb20e42483c145c920142483ce458b20140c805540d420140c81014
  | 4, 0, 2 => 0xc806140c8060425f2014248380420f68140c405340c14d2478921046c93c140dd20142c83c1470920140c9053414905340c939346c31014
  | 4, 0, 3 => 0xc99c1420404040cb053420148040c998140c806540e4101424f05340e322242480404
  | 5, 0, 0 => 0xc92c805400cb201400920f050324804750c920405560c92015003204050324805250032014903258201500324805039092015003248390324805050c920101432480535
  | 5, 0, 1 => 0x6c324805438c92015009201010324804e50032414d032483c150c9201895e0c92015
  | 6, 0, 0 => 0xc92014
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc858036ff27230ff03236c85803f
  | 0, 1 => 0xce00de9f9e7e30f803f80f8e33b6
  | 0, 2 => 0xf803ff8373f23031241c7f8ff200
  | 0, 3 => 0xce03fd6f843fd0ffdb20031ff3b6
  | 0, 4 => 0xce5b236061bfbef8fb21007001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa10000fffe920ff929205b7c01b
  | 0, 1 => 0xae92920f5efd20f483fa4f4e2ba4
  | 0, 2 => 0xff93ffc5b7fd38516c2c7f4ed6c4
  | 0, 3 => 0xff93ffff4e3ffcff92920516ffff
  | 0, 4 => 0xae92ba40a13fbcfffd4180b102df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 58 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 58 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 8), (10, 8), (10, 42), (16, 24), (18, 50), (26, 24), (26, 58), (32, 40), (34, 42), (34, 50), (48, 50), (48, 56)]
def r1sG : List Nat := [0, 10, 10, 16, 18, 26, 26, 32, 34, 34, 48, 48]
def r2sG : List Nat := [8, 8, 42, 24, 50, 24, 58, 40, 42, 50, 50, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699408205832]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c78066376
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd4e789ef754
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_30 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_54 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_54 : Lower dom_54 roots_54 goal_54 7 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_30

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (3, 1), (3, 35), (6, 4), (7, 5), (6, 38), (7, 39), (16, 17), (16, 20), (19, 17), (18, 50), (22, 20), (23, 21), (32, 33), (32, 36), (34, 35), (34, 38), (34, 50), (51, 35), (54, 38), (55, 39), (48, 49), (48, 50), (48, 52), (51, 49), (51, 50), (54, 50), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 0, 3, 3, 6, 7, 6, 7, 16, 16, 19, 18, 22, 23, 32, 32, 34, 34, 34, 51, 54, 55, 48, 48, 48, 51, 51, 54, 54, 55]
def r2sG : List Nat := [1, 4, 1, 35, 4, 5, 38, 39, 17, 20, 17, 50, 20, 21, 33, 36, 35, 38, 50, 35, 38, 39, 49, 50, 52, 49, 50, 50, 52, 53]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 2 => 3
  | 3 => 57
  | 4 => 440
  | 5 => 463
  | 6 => 155
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbc25fb787251867247be69ec
  | 3, 0 => 0xf66e5a9cf2bdcc5aec91c9c3e8125841e7fbd16de66cef84e2e21c80e17cb8a8da64537dd83f0b97d815f628d573129ed3d15dc3c9a2d17bc2c41e0abe2da42ab863d79bb73add42ae9cadb7ab27d4e6a8d6efdda49dffa49d51d1439972e85b9830705e94e3fb1a8edb68dd7e9987c67c51bc4876b6e3767492e75d7472ea6e7420a3e973c2581b6f2e542b6e7bc6cb6c9477da6547a03e606fd0ae5b3927545669f0945221b2505196178a50f9fa3e4fa4ce854c3f3b973f11d034368ebc983071c8ba2f48ce612a4aecb020227f3f1f1686a812e9f4500bebf1be05227bd103679e4f
  | 4, 0 => 0x28fa4ff628d008f927be1d2b277861fd266c383e25fa6d7225508ee0254ccd0324cdf28e229f72f6220111a0217d913120fd22981f6ca2d51f6897cc1eb105271eb0feb01e9e2b441e8260c81e463aae1e3f9d731d3b0e311c8432001c4e3b0c1be41dc21b9975ff1b8068561b1a65f31a85fa7919bfdd3119780ffa1924d9c9167b24a2161d1feb15d8648514fd4f8914f7363613c809a7121853b41152da7010e78e270fc6c2090d55bc9e0d210e400b8a36010b6cb16c0a9b11840a88dbb00a1b001509e39d8c08f148e508e6c059082155c506dbc7bd06443086063f7267062221fc05be9635059d21cf0574f63a054fbd8e04baa72d036971e30117e9e7
  | 4, 1 => 0x4a7fdd4c4a2a0d094a050e2e49dc771e4950855c493cd15c48e97dd24851e61548362c3448122d3c47c98abc46fbb80646e932e344cae352447ed2574448eefd43b8877543a6baa54381ddf4431fdd7e42b0ef9242aeb3a942aca6db425257a241ac96de3f220d953ea092a53e2bdd603de46e2e3d478cc63c9fbcfa3c7b53583c79ba103c442c6b3c3fbc1d3a4976583a2ec691398d5ecb391c57fe3915edd338d10c4e3883f34637d5777f37c77a5035999a57342a2e6431c49b6c314e9b003071c8ba305154cc2fea1dfa2f9ddb0f2f9117222f48ce612f11318d2e4f0e582d9555db2d80258e2d06e7d82cfa55f12c80c1cd2c1c3e512bd3be9f29634dae
  | 4, 2 => 0x67e48fe167e2849d67a6a5f9676158ef6745052766c258b7661ef28966002bc7657cb829649af0f163d685eb63a5f89562bed20a60b272ae60a564d96030d2485fc7a4f55fa85fbd5f918c375ebe09f05e7598c05e6a3c2a5d8ea9185d4c9e675c9b06865b58bce85b0fc96f5aede8ae5a9dc7405a24dccb5945a2ad590a5f9358fba1b7588c9eab57ff394a5746185b56936ced5622072855a56d8d5534da4c54dcbc00549e63ec548c94cf5417f2ea5409f5bb5407e8ed535a15af5161c93d5144f22150a05c944f4a22c74e6ef19d4e4e9e4d4e0039924dfaff0c4d415fee4d3b42684cd70f0c4c2caeff4b8e72774b3fa90a4accd69e4aa86cc94a973ae6
  | 4, 3 => 0x96749979960030c2958cad04931fe8db93194be7928d206591a9da3b914b8e6d8fe33ce48e4f066c8db0a5168d53d1038ce05b298c5a2f788b2c66958afc57ca8a08a81189f61fc589e37f0c8909f8c88793b1388749097587273f7086f6a30085f87c7a845c07ba840cd30482922ca5819b33a57ff215977f7520af7f294c697e87fad27e0808457df851877d4a3e177cf4ee197b00855b79d1248378ae640678a7c19376d7fa3b7694901676386f267506df0873b235c573ab797d73074bde7295ae4572648293724972e071bb0cdf714fb8276ee9eb2a6e27f68b6de924be6d8ca5b56d8a7a8b6b11b3526ae6eb876a166d1e69f562946906c1ac67e8e0a8
  | 4, 4 => 0xbea3a6c2be5f620ebe3978c1bd51bacdbd1aed54bd064c9dbc2021febc03e194bbb981fbbbb4abc4baa3e5fab9b6aa4db9aa9282b8f0f364b8e974bdb8745b55b7148671b6ef3c80b6adf2f2b685febeb5d9a07fb5b4a1a4b58cddd3b52da34ab3e5bfaab3a2c9beb26d316cb197ffedb1663225b03d37ccafd0d4e0ae9cadb7ae55dcd0ae01eb18ac25b84fabcd84f9aaa89f82aa9181d7a9b81f1fa70fb580a6903a25a629cd1ba5de5a07a5a346faa4c58149a4aceb65a4748df9a19694d5a189c413a00af0139ec916d39d937cc99d742ee29cdbe3ad9ca7354f9b2406fc9aca763d9a653ada9a0f02bf99a9e095990b13b79830705e976d3df496f25c04
  | 4, 5 => 0xd888a378d882e451d83ec367d80dd82bd7ea0422d73f2029d6334bc4d61a8cf6d606fa02d5ed0dedd5a4f60ad57232ced5336ecfd4662a0dd3f1b852d3c6e382d3c4dffad331b7ebd31dba8ed3161bbbd21c1bead1ee63a9d1a2adc8d12dbcf0d11e0714d0cbbfe2d0ca269ad097e9d3d0283b15cf7e0b0fcddc2c80cd3e9094cd33a502cd14c40dcd0d512dccd45fd0cc25e409cc17e6dacbff280ccbb154b4cb77386bcb2c6d5ccb17a031cab170d9ca446683c8d91384c8d351c6c8b10b38c87a9aeec7b43088c69ffe55c63d1239c6344064c5a63d1fc497e90dc220d572c2105e14c14ac27bc107fcb4c0f2d263bfd77bdbbfc3c9c2bfc2688dbf09a925
  | 4, 6 => 0xff375811fc456537fc3423f8facf592afa7cdc96fa6ff8b6fa6851f5f9483de1f9247f2bf86aaac1f7e49d03f7ab4ce1f76f07b7f6873d54f5e476fef5b83b87f58750c8f581d2e8f5150d54f502df38f441dfbdf40b53adf3f47b7cf36ad424f022bd96ef779a42ef703036ee87df11ee19bff6ed88e145ed14d027ec1409bbeb24b425ea7273b2e7c51d5ae7373316e52bca32e45df77ce31f2a8fe28fd621e2794926e19992d9e07ead8ce07d1b89df29c0dbdf21b96aded049d6de143f0eddf695e4dcc16977dc72e243dbb74a48db5290badb4c2490db13b1bfda375a24
  | 5, 0 => 0x2112468020bb6a7e1fe2e5a81f09214a1ed680df1e87e6341e68984d1dd04d181d8df0f21d5efab71d5a65521c1870671b036c2a1ad2050e1ac06ed11aa4173219476c5e1924d9c918b84e6918901fd7187643b8176902e41681166f154e821c1439b7b014254708140db552132a788012d8675c12bc849512bbd8ea129e43a6128d348b12732bf91196420810d7a64f10d0d7740f9e9b550f436fd70f318e3e0e855b330e0e21e10daddf380cb850be0c30b3ae0afd117c0aea89300acc842609574b9208e399bd08881aa3081ba8db06b817c805be963504c1926e04b534a903dba74d037b8b66033a57b40317d3a401cf366e0117e9e700df4ea900698a1a
  | 5, 1 => 0x4b3fa90a4a2a0d0949c7bb3149a574a3496f045948362c34479467c047317ba44728a9cf4541417a43532488425257a2423f2be640dc37624076fbff3ffe12903e4624383dfab6083deab07f3d6c46413cf84aff3cf1ce1e3cadeb663b984f653ada66a73a9efbed3a36781c3a2ec69139e55ccf3968c4c03920dc1b3915edd33873e36837e3a5eb37c0b33c37a25c5d377a682936ce09ea3582410c33619ad731c49b6c313e27ba30c53e4b303084592f9117222f4a463b2f1bb9ed2eb5a7642cc1ee642b9d08ed2aac888a2a509d4c2a13907b292595a3281c248426d2c37226c25f7125b9eab425ae8663257e65272568f7642433a96e229f72f6228afe40
  | 5, 2 => 0x68e053f768b1805a682b9c81676d8b9f6722664f6719bdd966f72a4a655260e7653c8b06644c764263f89633628dfc44617184f46169bf3560cc15f660a42e2360201ab1601e2a46601622d55fc86b725f8ac6735db5d2e25cb9776a5cb369645ca0d6015b4fd8ea5b2bc38f5b0681c55a9dc740597d0ce3586f5d6a5834b75a57563e485727b52f570ef66156669c3955b10a0e54e621bd54b9496554b38bf7546681a4535a15af52971733528bf8cd523779745222265b51c0294d51be9005518c533e50f7a8094f7d74b54ed095eb4e092d784dfaff0c4dc8c93b4dc741aa4db6c5b64d415fee4d1a4d744d0c50454cf391774cee3a9a4ba5da444b5e3558
  | 5, 3 => 0x8ad806f789db29c48905d1d18891d0db881c25b187168b6786dafa0586b2ffa0864426f9859c54d48492e3b5844a88ec83c806cc83c78b6083b0070a837aa28b82ddd5d9820c535282068c4a81ff31d3815de5b5814ab06580a7cba680a42741802bc17c7d9a27bb7d93132c7d59d7557d4118877ccf838d7bfecf127bdd862b7b6462217b452ff47aed6f137a3ca74c7a34eea97a18e896792e091478637122784492a5777ba6bf76aca4f27639fc3a75f748a374e8e4e7748eb71b741b80b272efed3672bed5de7271719d723e2bc270a3efc1705627a86f03f3bc6ece74386eafad766e0939926ca4b1e66c37d11a6c191d906bd9aa466b66dd1d6b14a648
  | 5, 4 => 0xb5f25f4db51e97cfb47c482fb2b904d7b2b0c192b1663225b0defd6db0de8765b041918db03d37ccaf4377c3af1e20cdae748ef9adeebf5cad752b38ac020fbbaa53db52a9eeb961a9c47264a9b373daa8b28696a760a1a9a6c88fc0a644f84ba5a346faa4e92e5fa393dc61a2b27db2a0610c40a05d0137a00a06cb9fa5681b9f3406de9d2728e69cdbe3ad9cd8872d9c74d1c19b1b070d9b1a89439a4b5ebb9a0f02bf99ed12ed990b13b798ccc16498282bd79820019695f1b8f495eb9fa195b05a1a958808d5949a160c93b248c99271f2e79268c57a92030db890e7699290bb2b748f0652f38e4a26098d9e03a08d0eac408c76b4a68bd2b2bf8b7d451b
  | 5, 5 => 0xd3dbef0bd25632a8d234dab8d232cdead1528fb8d09028a7d020db87cf4307b8ceef6877ce35c959ce2fabd3cdcb7877cdc718e8cd92c3cfcd23b2bacd21186acc82dbe2cc341275cc25e409cc17e6dacbc14009cb9cd634cb1e7674cad0e089c90696a7c8e9365bc87f61efc862fcdac7dd9c4ec70ee3bdc69656bdc5c4b6d5c5bf4cbdc41446e9c3b51c74c3a558fdc2cc7588c288549ec14ac27bc12ba9cac1299cfcc11824f0c0e3a28dc09e9b8bc07962dfbfd77bdbbf09a925bd942665bd6fbcc3bd6e237bbd3895d6bc1458c7bb5ac16abb3ddfc3bb232ffcbb1cb31bbb0eb5ecbabca4c8ba0be326ba0a573eb9785cb1b8c9e0eab8bbe3bbb6a9abd4
  | 5, 6 => 0xf7cc63a6f788f981f72cd891f57529def542eb7af502df38f4b56547f38a17b0f30e767af2af764af2442192f23126c6f1df15a2efde5495ef56ee4fee75cf42edcc1caeeda4955ded14d027ed0d792bebdb54f2ea7273b2e9d3326ce8dd4a13e8d6ee08e8c074cee84cb380e6a61793e6712194e635e7aae58f5a5ce3f9ae4ae3826e05e2b009c6e205458ce1a6dc19e0ee4516e0d5e4b4e085f5a2dff797dfdf6a022bdf5ea595dee2cd73ded049d6de831283de4107d2de2ce3a8dc7461a9dc0b9f39d9f00b22d9daa401d9476b82d79396cad777e05dd7167093d6aa0da7d699d6f8d62943b7d5d1256bd595dfe4d580fe3ad57599e9d44e7f1ad44999c0
  | 5, 7 => 0xffc4e970ff7c643dff36bf03feecbaf2fed8b44ffe93f8adfdd64c2cfd04f0f3fa1bb6e0f9aac578f9a7f592f9a2cd71f90c06b1f84e1aa4f7efc273
  | 6, 0 => 0x6ec086196e98fec86e0939926e01e2966b66dd1d69b4de3964ee17b563a4733161ca4e1f5fd736de5f214d135d68cb145d0008a45acf0d6c5a3bd4ed58880035580588fe579e7712568a494f566a03545246f923511544f24e872d3a4e181c254d1a4d744d0c50454a42cbd74973cb5a44a985df423f2be6416dcc4a3ffe12903ea447dc3d08c2323c111c863c031f573bb10e3339399ae9379e153f36e6c8b83570b19a31d366d83135faf830128a382b4844bd2aa7dd4525dd97ca1dd04d181c0f70781b3fc8261b036c2a1817f7ea16a4c38514a6b234102df2b50ffabc5e0cc71c2a09fa3b3c0690be3f05874d20046f0bf602faf5b502524f20002a16d0
  | 6, 1 => 0xcde2a405cc341275cb1e7674c635aae5c4478df3c36c2677c1d0a0cdc16b656abde63789bb2ae187bb232ffcba154586ba0a573eb2b904d7b2329125b0102358ace08c61ab07f9e6aa19ff0ea9108defa83e7578a6c39883a6a2efcea52812d9a393dc61a25e8e6ba1afd3e9a0d74f139e5364229d34064799acb7d4996aad23956856719519b073941ee1eb93ccd0c793679564928aab7391555d7d909e10f68f79c49e8f028b4c8dacba298d5c733b8d251d1987ac813386b2ffa085a99e1484d010b8842ec11f82c39fd9820c535281653cb1802b286e7df95a5e7b10204b77d2da8f7669934975f748a375a9ceb27325903172d37f0d705c0bc3704b57ba
  | 6, 2 => 0xfe4e40c0fe3581f2fcf3387dfc39995ffbbdf829fb295814f365db08ec090fb3e9a5e9c5e80e2744e7eb93b5e6dc6557e540dfade4ecff9ee25e28a0e114841ce0bcd4dde07f2fdedbfaeb30d84aa7b3d4c76889d44e7f1ad3806238d32be2dfd071de20ceef6877ce35c959
  | 7, 0 => 0xf150752ed8f9f269cb373542bf98b147ba2e045467d0cec255bbd1f444608fe22932dee327b801ee24ee7d802352f7d6165cbfdc1249c6e811927a610259a61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000cc003300cc0033fa00fa00fa00facc000000c800c8fa00fa00320032cc000000000000fa00fa00fe00fecc000000cc00cc
  | 0, 1 => 0xff00ff00330033cc000000cc000005000500050005cc00cc00000000ff000000000000cc00cc00cc00ccff00000033000033003300330033
  | 0, 2 => 0xfa00fa000500053300cc003300ccf000f000fc00fcaa00aa00aa00aa00000000ff00ff00000000cc00cccc00cc00c800c80000ff00000000
  | 0, 3 => 0xff00ff00000033ff000000ff00ff05000500fa00facc000000cc00c80000cc00cc00ccff000000ff00cc3300ff003300ffff000000ff0000
  | 0, 4 => 0xff000000fa00faff00ff003200320000ff00ff0000fa000500fa0005cc000000ff00003300ff00330033ff00ff00fa00facc00cc00330033
  | 0, 5 => 0xff0033003300330500fa000500facc000000ff00ff36003600360036ff0000000000ff33003300ff00ff33003300cc00cc00000000ff0000
  | 0, 6 => 0xfa000000fa0000fe00fe00cc00ccff00cc00ff00ccff00ff00fa0000fa00fa00000000fa00fa00ff00ffc900c900c900c900000000ff00cc
  | 0, 7 => 0xcc000000c80000c800c800000000ff000000c80000fe00fa00fe00fac8000000c8000033000000330000ff003300ff0033ff00fa00ff00fa
  | 0, 8 => 0xff00fa00fa00faff000000fa0000fe00fe00fa00faff00ff00cc00ccfe000000fa0000c800c800c800c8cd00cd00cd00cd0000ff00ff00ff
  | 0, 9 => 0xcc00c800000000cc00c800cc00c8ff00ff00c80000fe00fe00fe00fefe000000fe00000000ff000000fff000f000f000f0ff00cc00cc00cc
  | 0, 10 => 0xff003300ff00ffff000100ff00010000cc000000cc330033000000000000ff000500ff00000000fa00faff00ff00cc0000cc00cc00cc00c8
  | 0, 11 => 0xfe00fe00000000ff00fe00000000ff00ff00ff0000ff003300000000cc00c800c800c8cc00cd00cc00cdcc00cc00ff00ffff00fa00ff0000
  | 0, 12 => 0xfa00ff00fa00ff0000fa000000fafa00c800fa00c8ff00fa0000000033003200330032cd00cd0000000005000500ff00ff00003300ff00ff
  | 0, 13 => 0xfe00cc00000000cc00ff00cc00cc00000000050005ff00cc00000000ff00ff0033000000000000330033ff00cc00ff0000ff000000cc0000
  | 0, 14 => 0xcd000000cd0000fe00cc00fa000000003300000033ff0000000500000000fe000000fefe00fa00000000fb00fb00fb00fb32003200320032
  | 0, 15 => 0xcc00cc00cd00cdff003200ff00320000cc000000000000ff000000fa0000ff000000cc00000000ff00faff00ff0005000537003700370037
  | 1, 0 => 0xfe00feff003300ff0000aa00aa00ee00eeff000000ff00facc00ff00000000330037003300370000ff003300ffff00c800000000
  | 1, 1 => 0x33003300370037ff000500ff00050500000005000033003300320032ff00ff000100010100ff000100ff3300ff00ff00ff0500ff00000000
  | 1, 2 => 0xfa00fa00c800c8fa000000000000ff00ff000000ff3300ff000000000100010001000104000400040004ff000000fe0000cc00ff00cc00ff
  | 1, 3 => 0xff000000ff000500000500000005fe00cc00fe00ccfe000000cc0000ff00ff00c800c8000000000500fffa000000ff00ffcc00cc00c80000
  | 1, 4 => 0x1000100ff00ffff00ff00ff00cc05000500000000fa00fa00fa0000ff00c800ff00c8fe0000000000000500ff000500ff000000000000ff
  | 1, 5 => 0xff00ff00fe00feff00fe00ff00feff00ff00ff00fa00000500ff00ffff00ff00000005cc00cc00cc0000ff000000ff0033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x50420302201002
  | 3, 0, 0 => 0x50c1b31a010a30f0519318170a30705163150014307000d30500133050e12305111030f0e0d3050c0030b030a3050002309030830705063
  | 3, 0, 1 => 0xb050030f030e30b0308307240a30523123052213318030c305001232105003050212318052031f050e31e010a307030e3180a1d307051c3
  | 3, 0, 2 => 0x51c1330f0502307182c31e051132b050a305002a31805293000d1330e0d1230705003050028327050a326050e3050a25309030a30f050e3
  | 3, 0, 3 => 0x10e1230705223320500305191230718313050e3032f050c3070a2e3052d123
  | 4, 0, 0 => 0x1e32050a4050a4010407050a3f40b050a1040b050a3e4073d050a4073c0a3b42118331140f18053a407390508438370a1340736050e435050e13434180508418053311418050c084
  | 4, 0, 1 => 0x34050a4a446050a0c40b490014418052a1240748050e44718330a40705024240746050841845330a40b050a12444050c0e443050a0c40b050c42407350e0d40705410e439050a0c4
  | 4, 0, 2 => 0x44050e1341805410c4073c370a4490a1425418050e12407180550418054e4f407054e0e439050a1340718030a40f050e0844d050a0e4074c4b4243446050a41836050c40f490e144
  | 4, 0, 3 => 0x4818050c407050e5541f18050a446050a1340b050c08418450a3e40f180554407050a53444070e0d407050a10407390a0d418320a52434180a0d4510b050a41805001340738374e4
  | 4, 0, 4 => 0x50013318050c4e4180559124074b0542407490014400050e123580b050a444050c4a407460a0d457050a0c421330a0e407050208407050a2d44900142840756050a418450c424
  | 4, 0, 5 => 0xf05084a40735051942118330841a050a13407050a1945d46050a4470b330a418050a2a444180c0d4075c05084071e050840b05081340718055b40f3905084050a0c0240718055a4
  | 4, 0, 6 => 0x4900142a418620a0d421180a614050a0213418050a6040b0a0c0d4050c0e424185f050a418054e1341849142940705113f45e18050a4070b080d407054e4a41e050a0c4070905084
  | 4, 0, 7 => 0x74b050840768050a40f18030a45d0b0508407670a664070a020d41a150a1440705650e46418050a4050a0013407184e0d40f18080d4050a0e124071e050046405370a4071805634
  | 4, 0, 8 => 0x2146330a418330a6d44b050a0c44605330a4480b050c421330a4a41e050a1346c18050a444050c0240739053a46b180508407050e6a407050a40469050a024050a231342b490a144
  | 4, 0, 9 => 0x7050e7540774050a407050a73472050a0e40718717041805081244407051945d050a024074805024186f050a44418052a4071e0a0d40b0a0d134050e421340f18050a407056e4a4
  | 4, 0, 10 => 0x2618050a407050e78418050c6a40b05330840705001340b050a2a4050c0e08407050e1241e150a144492d1412407770a0d4070b055b4071805114070e420d41876050a40f4902144
  | 4, 0, 11 => 0x7050a7c4050a4a1240b5f050a4490e143040747370a4074b0a0d45d0b0a0d40b050a614050a0c55407050a7b42f490c144050c424a418050a7a40705085544b050a134790b0a0d4
  | 4, 0, 12 => 0x6c0b050a4180a0d12407180582407050a81418050c124050e08134180c420d418010a1348018050a4640b050a40718057f40f090508405330a024077e050a4491419124050a0c7d4
  | 4, 0, 13 => 0x50c084a4184c5f4241a050a124490e85124070a0d5540b330a0d40a0c0e0d40f0b050a40784050a4050a5513405830a4a439050c084070e080d407491422418050c78407183c424
  | 4, 0, 14 => 0x72f050a407050a8941805422a4180c080d43905081340718030840f18050e418050a884070b4c42407490614418050a874050c0242418050a4f4070b051140786050a4050a023e4
  | 4, 0, 15 => 0x51050a02407080d4a4050a0e2a4185f05424050a0c10407410e0d41e050a124211e050a405084a1340705081040739080d48b18050a449000214407050a8a40a0e0d134070542194
  | 4, 1, 0 => 0x7050e704490c001445f050a0e4071805004050c020844407050e40743050a40705905540a0c0d4a418080d1340739050a40718058f43418050a4000f050e3078e0a8d40718058c4
  | 4, 1, 1 => 0x50a2d134185f050840a0d4a134356c050e4050a0c194070a0d1046c050a0e43864370a418410c0d40791050a40705190840746050a418052a08464050a0e4050a1013418050a304
  | 4, 1, 2 => 0x705110e407050840407050a944050a2a4a40768050840f180308418050c7040718429346418050840718419241e0b050a418010a124490014134490e141240f050a0e4000705003
  | 4, 1, 3 => 0x4d18050a4340b050a40747960a495050a104074c0e4240757050a40705374e4050a19134050a0c4041805620a468050a0c40a0c020d41e05081346c1805084071845424071a050a4
  | 4, 1, 4 => 0xf39050a49b07050e41e050013407050a0040f07050e464050a4a418050a9a4070a190d41805990a407050a024180a2a0d418050a9840718054e40705970e45f050a4a40f1805084
  | 4, 1, 5 => 0x74914164050a4013407370a9e4075c050a4071e050a40b050a13468050a134079d050e42618050840b050a5241805110c46c050a4a4185f0a0d4079c050a407050a2341e050a284
  | 4, 1, 6 => 0x690b050a4070a0d4040705770a4490c141b407680a0d40f491419407056e10457050a2a4184c0c4240709050a40f050a4a40b050aa0464180a0d4073c0e4240739050e4079f050a4
  | 4, 1, 7 => 0xa607050e479180aa54790b050a40705114a42118a40a407a3050e4440b050c44468050c407a2050a41e0a0d134077e05084050a022a46c180a0d407380aa140718056e41805970c4
  | 4, 1, 8 => 0x184c4213407051955407740a0d46b18050a45d050a404050e13124074b050a4074c424a40b4c330a44407050241805111349b18050c40746051140f180a0d418050aa740f18050c4
  | 4, 1, 9 => 0x4902141240738370841849201445d180511407184c7841f490e14407050e0840718010a407860508418050a12421050a10407a8050a4070b054e40f0b050846418054e40718110d4
  | 4, 1, 10 => 0x1805830a4aa18050a43438370a449231412407050a7d40b050aa94210b330a4072f0508449142213434050a0e449001412407050a55438370a0c405330a40435050c0e45fa2050a4
  | 4, 1, 11 => 0xf09050a418050aab45f4b050a41872050a484050a134050a0c8940b05a40a407050a1b4
  | 5, 0, 0 => 0x70a0e0d4071805080d5394914081350f18490e1450718050a6a50007390508407180a0d8d507050a0e0851805590a135071805650a500050a0e134071805a40a518050a0c4a50018050c084ac0718050a50786490a145
  | 5, 0, 1 => 0x7183c050a5001805081340718050a1054914084a1350718050a3e5071867050a50749140810518050a421350718050a545000705084a418050a0c0d507050a0e0255d070b050a5072f490a14507490a1489507050a424a5
  | 5, 0, 2 => 0x7180a0d4a5000f490e14418050a0c085000718080d40718050a12551490a02145490a0e142a507180a420d50718050c4250718050a755490a0c1410518050a4a13500050a0c4a41832050a135073818054e51e490a14125
  | 5, 0, 3 => 0x70b05330a518050a0c02507050a0c0e518050a0d135078e18050a507184900145490c02140854407490e145184c5f050a50739050a08500180a0c0d4074990145550739490a1450718050a7850718050a92507050a0d4a5
  | 5, 0, 4 => 0x356c490e145490a0c141956c490a0e14500070a0d4a418050a081350718050a195510718050a507491419085071871050a51849142a08507050a084a5070b4c050a5490a141013500050a4a1340007050a10418490a14305
  | 5, 0, 5 => 0x18490a8512507491408405075818050a507490a14945490a142a4a507684914085070b05370a51e0b490a14500050a0c02407050a0e1350f490a0e14507180a080d500074900144490a2d141350718050c08500180a0d134
  | 5, 0, 6 => 0x95490a141050757490a1450718050a66521070b050a5490a14191351e18050a135490a0c1440568490a0c1450718050aa551e4914081350718050a4050007050a1946c184914085071a490a145071868050a50018050a2a4
  | 5, 0, 7 => 0x7050a404000768050a407490a231451e490a142850f39490a145006418050a41e49001413507490a001450f07490e14518050a0c1355d07050a0e500185f050a407490a0214507050a0c4a5071805081350f184914085
  | 5, 0, 8 => 0xb490a14a0507184c054250718050a2850739490e145490a1440135001e050a134075c490a145210718051150718410a0d5006c18050a4071e490a1450b490a1413568490a141356918050a0c56c490a144a507180a0c0d5
  | 5, 0, 9 => 0x5d18050a0c5440b490c1454468490c145490a02142a518050a135250718496e145690b490a1450718050a93507050a0e3b5000f18050a407496e141055d07180508507050a4a13557490a142a50709490a1450f490a144a5
  | 5, 0, 10 => 0x705900a4a55d490a14405490e141312507050a0c025070b050a4054407490214507180a0d1350718050a705074c050a0e5074718050a50f18490c145071805083a500071805114a607490e145071845050a50705330a0e5
  | 5, 0, 11 => 0x7907180a0d55d18050a13507a8490a14507180533085071805960a50718050a2a5356c18050a50f0b491408518150a141355d07050a4a507350b050a5074914195556b18490a14507050a4a5550718050aa150007184c424
  | 5, 0, 12 => 0x718490a855073818370a5073518050e50718050a115184c050a0c507185f050a5073c050a0e55d07180a0d50718050a61507490e140850705370a0e51805330a0c50786491408507184c0508518490a141259507050a4a5
  | 5, 0, 13 => 0x490a0c14895076c18050a5071805970a507490a141b5071805085451849830a1450705330a4a507490a147d507184c0a4250b490aa9145072f4914085076418050a507490a1455535490c0e1452107050a0e5073805370a5
  | 5, 0, 14 => 0x9b0718050a518490c14085071805590a5184c050a1350f0718050a518050a0c3e51805370a0c507470b050a50f09490a145074c050a4a51805330a13544070b050a5440768050a50718050a8d5071e050a13507180537085
  | 5, 0, 15 => 0x490a14401050b490a14105073918050a52118050a0c507184c0a0d50f1849143a507189d050a50739491408535490e1413507050a0e1955107050a0e5341805370a5000738370a4210718050850718330a0d5000735050e4
  | 5, 1, 0 => 0x70b050a0e52107050a4a5071846050a5a60718050a50718710508507a318050a51805370a135071832050a50b490a1412507050a4a10544490c0e1450705370a4a50767050a4a5070b05960a5440718050e539490a0c145
  | 5, 1, 1 => 0x18490e1412507380b050a5004407050e439490a141350f490e140850735050a0e5386418050a518050a13125000739050a42118050a135003418050a4210746050a50718050a6d50718370a0d51849142a1250748490e145
  | 5, 1, 2 => 0x73518050854818490c14507490e14555180b050a0c51f18490a1450b490c14085078e180a0d50f184914545000746050a407180b0508507490a1410507180a0d925510b490a145184900141352107180a0d544490e14135
  | 5, 1, 3 => 0x70b050840f3949140854407050a0e5490a0c02145070b050a42500490014134004418050c4184959141250718050a02500490e1412444490c144a53518050a0c557490a0c1450749021408507490a2d1455d2118050a5
  | 5, 1, 4 => 0x70949140850f4914084a5073549141950735050a4a507050a4a6651a490a1413507490a14195071e18050a5180b050a135000b050a0c4074c4b050a518490a142a5075c4914085071e49140850b491408135070b050a4a5
  | 5, 1, 5 => 0x71e4900145490a02141354407180508518490a1460507180a0da55070b050a0d50007050a02407180b0a0d50718050e4250718050a9e5211805330a5071836050a53518050a135000718054e4000f18050841e490a0c145
  | 5, 1, 6 => 0x7490e146a507490a1440500071e050a4000b050a13469490a02145490a23141350768490a1455d0b4914085490a00141351845050a0c54418050a0c507180508705490a0e14125340718050a50735180a0d5071805410a5
  | 5, 1, 7 => 0x718050a52507496e144a500070b0a0d40007050e42418050a13285002118330a4074818050a5480b490c1451e490a141356c18490a14544490c02145073949143a507184b050a5070b050a0855d180b050a56b184914085
  | 5, 1, 8 => 0x718050e08507490e147554418050a1350718050aa0518050a0c2a50718050a4e5184914081250f18050a085440749141955d490a0214507484902145070b050a025441849142a54407050a4a50f18490a1450738050a0e5
  | 5, 1, 9 => 0x7381805085071805900a5180b05330a507491408555790718050a518050a0c0e518490c146a54407180a0d5074900141350b490a142a5440718050c500074b050a4490c0e1408507490e14125005d0b050a4076918050a5
  | 5, 1, 10 => 0x7050a0e4a5950718050a50007050e0840f0718050850f0949140850018050a12407050a0e425490a0c147d5490a144a125070b050a0c53818050a0c507184c330a5490a0c145550018050c42407490a147b50718050a555
  | 5, 1, 11 => 0x490a145513549830a144a539490c1408507480b050a50738050a4a50007050a554073918050856c0b490a145000b05330a407490a1481518490c1412518050a0e13500050a0c0e4490e14081350718050a3a507ad18050a5
  | 5, 1, 12 => 0x738180a0d5490c14084a50718050aa951a490a14125ae0718050a5210718330a518050a0c425071805084a5070b050a13507050a0e0d53818050a1350f0b490a1450718054208507180a0e0d50718050a3b5
  | 6, 0, 0 => 0x735490a0e14618490a1413126000739490a14500210718050a5070b490a0e146a60718490a14600071805370a507490a144a106440718490e146073918490a14607490a0e141965107490a0e146000735490e145071849590a1460f0718490a1460007184c050a5
  | 6, 0, 1 => 0x73518050a50735490a144a6071e18490a146180b490a14136000b490a0c1450007180b050a5070b490a144a600070b49140854407490a0e146004418490c1450718490a021463518490a0c1460735184914086180b490a0c14607180b4914086004407490e145
  | 6, 0, 2 => 0x440718050a50f18490a14086070b490a021464407490a144a618490a1413286074818490a146070b490a140865d180b490a14600071e490a145000b490a141350000070b050a44418490a0c14644071849140860007490a021453518490a14136000f184914085
  | 6, 0, 3 => 0x7490a0e144a6950718490a1460007490e140850f071849140860018490a14125070b490a0c1460718490a14556071849900a14618490a0c0e146440718490c146005d0b490a145076918490a1460718490e140864418490a141360718490a14a0618490a0c142a6
  | 6, 0, 4 => 0x1849590a1413600490a0e1413518490a0c144a60018490c14085000007050a0e40718490aa914607184914084a6070b490a1413600073818050a507480b490a1460007490a14555073918491408618490a0e1413600490a0c0e145000718050a0e50718490a143a6
  | 6, 0, 5 => 0x18050a0c40718490a1475618490a144a13600490a0c144a500184914081350718490a14106000718050a4a500000718050840718490a1454600074914084a507490a0e02146000718050a4255d070b490a1460718490a146a6000739491408507490a0e14086
  | 6, 0, 6 => 0x7180a0d418490a14081360718490a14196510718490a146000718050a085000018050a13407490a14084a600490a144a1350007490a14105000007050a4a418490a0c0214607490a0c0e1460739490a14086000718050a0d518490a0c140860718490a14126
  | 6, 0, 7 => 0x6918490a0c1460007490a14405000768490a14518490a0c141365d07490a0e146000718050a0c507490a0c144a607184914081361e18490a141360718490a144060007490a14195071868490a1460018490a142a500490a0c0214507490a0e141360718490c14086
  | 6, 0, 8 => 0x5d0718050a55d07490a144a607350b490a14607490a144a5560749900a144a607490a0c02146070b490a1440607184914083a65d18490a0c146000718050a135000f18490a1455d0718491408607490a144a1360718490a14286001e490a14135006c18490a145
  | 6, 0, 9 => 0x44070b490a146440768490a146071e490a14136076c18490a14600071805330a50718491408546073518490e1469507490a144a65d18490a141360718490a142a6356c18490a146
  | 7, 0, 0 => 0x718490a0e146440718490a14600070b490a145073518490a14607180b490a1465d0718490a1460718490a141360718490a0c1460718490a140860018490a1413500000718050a40007490a144a50018490a0c1450718490a144a600071849140850007490a0e145
  | 8, 0, 0 => 0x718490a145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff0003e38fc03f8e0d3f3e3834fcf8e00003e380000f8e0f3f3e383cfc
  | 0, 1 => 0xffff0c0fe383c00071f2c0fe3f0000ffe00003e3f3cfcffe00c001c0c303
  | 0, 2 => 0xf8e02c0c1c703fce0c0f3f262824ac0000fffc0003cfcf8fcd3f0007c000
  | 0, 3 => 0xffff000fff83fff071fd3f3e383cfc001cf3f3ff83ffc071f0fffff83f00
  | 0, 4 => 0xffe0d3f3fffc000001ffc03e3ff403f8e0fc001c7c303ffffd3f3e3f0303
  | 0, 5 => 0xffe30c0c1c00bfcf8e0fffc0070800ffe003fc1c0ffff0703f3f00003f00
  | 0, 6 => 0xf8e0d003e3f3cfcfffcfff3ffff400f8e00003e383fffffe3dffc0003ffc
  | 0, 7 => 0xf8e0d003e380000ffe0d003e383cfcf8e0d0001c00300ffe3fc0fff83ffc
  | 0, 8 => 0xffe0d3f3ff83400f8fcd3f3ffffcfcf8e0d003e3834fcfffffffc007ffff
  | 0, 9 => 0xf8e00003e383cfcffffd003e3f3cfcf8e0f000007c0ffe0c0c3c3fff3cfc
  | 0, 10 => 0xffe3ffffff8ff03001c03f01c0c000001f2ffc00034fcfffff003e3f3cfc
  | 0, 11 => 0xf8fc0003fff0000fffffc03ff8c000f8e0d3f3e3ffcfff8fcffffff83f00
  | 0, 12 => 0xf8ffd3fc00000fcf8e0d3f3ff8000007000c03fffc000071ffffc000ffff
  | 0, 13 => 0xf8fc0003e3ffcfc00002c0ffff0000ffff0c000000303fffcfc03ff83c00
  | 0, 14 => 0xffe0fc03e3f34000003000fff80b00001c03f3e380000ffe3dffc0000000
  | 0, 15 => 0xf8fcffffff83f00001c0000007c0fc001f03f00003ffcffff2c0c1c7cb03
  | 1, 0 => 0xf3f3ff8ff0098a0f3f3ff83ffcf8ff00001c7c303001f0fffff80000
  | 1, 1 => 0x7032c0ffffff0307002c001c0c000ffff0c0c1c7c3ff071ffffc1c7c000
  | 1, 2 => 0xf8e0d3f3e380000ffff03fc1c7c00007030c0c0070800ffe0f003e3ffcff
  | 1, 3 => 0xffe0fc0c007c003f8fcf3f3e383c00ffffd3f00000bfff8e0ffffe3f3400
  | 1, 4 => 0x703ffffffffffc071f0003e383400ffe0fff3e380000071f2ffc00000ff
  | 1, 5 => 0x3ffffcfcfffcfff3ffffffc001ffffffffc003f8fcf003ff83f03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff2320c84c837cdefdffcc840800cdefdffcc840800cdefdffcc840800
  | 0, 1 => 0xfffffffcc84080032102000cbf08c8ff102000cbf08c8ff10fc03340f737
  | 0, 2 => 0xcdef032337b37c8c4cacbca26965ad0000dcdc000000032fc232003bc0c8
  | 0, 3 => 0xffff23fffc43f373210fcdcc84080000ec0323fc43f00cdefdffffc43f00
  | 0, 4 => 0xff10fcdffffffff00efdf2334037003210fc0337bf7fffffffffccbf3fff
  | 0, 5 => 0xff13fcdccbfc8ff3210fcdffc4ff37ff1020df340f737cd0300000003700
  | 0, 6 => 0xcd00dc03fffc8c8fffcff23fffffc8cdef032337bf7ff00ec03200003700
  | 0, 7 => 0x3210200003b00c8ff102003fffffff000000033403700ff13fcdffffffff
  | 0, 8 => 0xfffffffffc43f00fffffffffffc8c8ff10fc0003b00c832fc232003bf7ff
  | 0, 9 => 0x32fc2320cbf08c8ffff2323fffffffff10fc0003bc0ffc4cacbcbfff08c8
  | 0, 10 => 0xff13fcdffc43f0000ec0323340c00000ef03fc0003737ffff2320cbf08c8
  | 0, 11 => 0xffff2323fffc8c8ffffff23fc4c80032fc2320cbf08c832fcfffffffffc8
  | 0, 12 => 0xcdefdffc03bc0ffcdecdf23fffc8c8cd03dcdccbf08c83210fcdc000f737
  | 0, 13 => 0xfffc2320cbfc8c800000003fff08c8ffffff200003737fffcff23fc40800
  | 0, 14 => 0x32102003fff3fc8000300dffc4080000ef03fffffc8c8cdefdfff340f737
  | 0, 15 => 0x32fc2323fc4ff3700ec032003bc0ff00ef03200003737ffff2323fc4ff37
  | 1, 0 => 0xdcdffc4ff0089a596b7fc43f3732ff2323340f73700efdffffff08c8
  | 1, 1 => 0xcd03dcdffc43f0032102003340f737ffff232003bc0ffcdefdffccbfc8c8
  | 1, 2 => 0xcdef03233400000ffff23ff37bc0c800000000c840800ff10fc00cbfc8ff
  | 1, 3 => 0xff10fc000000000fffcff23fc40800ffff23200000037cd00dcdccbf08c8
  | 1, 4 => 0xdcdffffffc83210200337bf7c8fffcff23fc4080032ff23fc0000037
  | 1, 5 => 0x3ffffffffffffffffffffff0000dcdffffc8c832fc2323fc43f37
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 175 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 175 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 175 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 175 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 81
  | 6 => 119
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xace08c61a6c39883a25e8e6b95685671909e10f68becfd33860fb6ec81653cb16fa3799353016b984c97fd1a4a42cbd72ec4e8b32d9bee5a2191710f0b2533b607e4d1ef06bbd796
  | 5, 0 => 0x922fadfd91555d7d8d656882885206a2845a9dcb81cdc284744eece2740cad3f71820bf4708aa1ea6a21336c67f7a29064d3d8fa6009937f5d67370a5aedabc051ad35a85121a7004c4e1f054b947fe74992c903487d2d024716a2843f1aa7613f0caa323881e68a37690dcc343f85d331fe6c7d3017bb652db168202acd1ee428e722a527b801ee256e084124ee7d8024b4692323d3c0c52352f7d622b2b23f22b257692286c967219d163e211e20f120f292ef18ab0a55165cbfdc11a1cfc611927a6111571557112b875510f1d9f410c64bf21088f7080fd0a7050d03c6170c8ccfdc0c6141da0937a4a1043d44300411b62e0259a61c01b905af018d77ad
  | 5, 1 => 0xd88af31cd4c76889cc75e86dcb373542c9521ed7c70430d7c487d95cc1e57ce7b59fecddb2c635faa83e7578a5e2e6eba398ed3ea38af00f9d34064798bdcbb0967cb25a
  | 6, 0 => 0x551d18f753cdca984bae297f4a5d54564895ebd047cf14f847bc2be140c6c3393cf767d53c61b921378cbae236a95e293660e9cf362910ed326207382f7892332f6b81272de82edb2c7c9cd62afc17e62aa13bac2932dee325cd91e925905e7a22afdb2821b5d50c216887d120430dda2008f5051cab59be1b6867671b3338d01b2a451419b85bdb183709d6180b7bd416175111155351c314724fd713d1ffbe13a671bc133ae37c12c3ee3b12bc9db9128b312f1249c6e811b5628a10aca41e1085cab80fe011240fa80a5c0f2d56380b0410e4085d19c906dbc7c406b039c2044a20d503f2196303de45710392d44e0211824901e5f4470176ab71006f3617
  | 6, 1 => 0xfa5cabccf2ad2002c94cc53dbe4f6e8cbc45387bbb8aaf28af4f0081ac3a71beaa84bb06a82ef62ba5e2e6eba3c9ec139b4be6c19adf2fac96d3b4199329b419929fd01e92096e9e8bf2a1508b4123388a68fb878603f16f82d09a5981ac4a317fb85caa7fb17ead7e36a1b87c76cc3279d197a0792c266a790db97574c71c52744373fa72c2b7ec6fbbb0286eaf2bbc6cdb5fa66b56a61068c866b268111a2b67d0e458650a9fb5642975e763069edd602887c15e606e165d5db0445c49072359d128af5996289b58d845e6572b65df57227ddb5658a8f755bbd1f4
  | 7, 0 => 0xede69525a5e2e6eba3f876e69661eed3963660d13ed527902659db28236d2b7b23419d790893e0840322b61c003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1220710000000000000006810240000314c420100024641000000a0388040084182400003400a201001a005100000000000040009100400003100a2010000c07100800123008000062908402000180a201000040510000090300800004880c4020024402200001080710080006038800000501c400003000a200000040710000080038801a240004600003200e200a212207180b4484018c06804881c600800400e300
  | 1 => 0x70808000001840400001002000030002200000000708000010028800006010040000200022000002007100000c932080000000042000000006100001a040100000c8300800000001420000320022000018260100000c1200800006200c402001400a201001884210080084018804002801c4020020480200001926410080091038804006401c4020034084201001a203100800c831080400688044000032006201
  | 2 => 0x324400000019220200000c1100000004208080000204400000019020000000c51010000064080800003104040000180200000000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5091220382021828106100800608080
  | 5, 0 => 0x4024f9e3a7049b3424c982e584150e504130e4888d203c70d1818586
  | 5, 1 => 0x64c582f46a172d187d32c56a94a8429cf9d36651a64a549244639121
  | 5, 2 => 0x3c76e82392ee1bb646d4f1f08d19a1
  | 6, 0 => 0x7afdfbb8d020c0631603162c60c58859ac33d0a1418059fbe7cd4b3d
  | 6, 1 => 0x6af61bd8af5fbf8d022bf8478f48850e2c67cd5dc583158be8b163be
  | 6, 2 => 0x2cf5abb86c5dc262f9fbb7b058b16b063c56b2a0c77725abd7a5a43b
  | 6, 3 => 0x59ec594c62c176d5f9e80f60c282f5f3e94fe047
  | 7, 0 => 0x3c78f163c78b163c58b1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 57 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 57 → Z 3 i = true := (range_split (range_split z3_0 z3_16) (range_split z3_32 z3_48))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 440 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 432 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 440 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split z4_112 (range_split z4_128 z4_144)) (range_split (range_split z4_160 z4_176) (range_split z4_192 z4_208)))) (range_split (range_split (range_split z4_224 (range_split z4_240 z4_256)) (range_split (range_split z4_272 z4_288) (range_split z4_304 z4_320))) (range_split (range_split z4_336 (range_split z4_352 z4_368)) (range_split (range_split z4_384 z4_400) (range_split z4_416 z4_432)))))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 463 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 463 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 155 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 155 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (3, 1), (3, 35), (10, 8), (11, 9), (10, 42), (11, 27), (11, 43), (16, 17), (16, 24), (19, 17), (18, 50), (19, 27), (26, 24), (26, 27), (26, 58), (32, 33), (32, 40), (34, 35), (34, 42), (34, 50), (51, 35), (48, 49), (48, 50), (48, 56), (51, 49), (51, 50), (51, 59)]
def r1sG : List Nat := [0, 0, 3, 3, 10, 11, 10, 11, 11, 16, 16, 19, 18, 19, 26, 26, 26, 32, 32, 34, 34, 34, 51, 48, 48, 48, 51, 51, 51]
def r2sG : List Nat := [1, 8, 1, 35, 8, 9, 42, 27, 43, 17, 24, 17, 50, 27, 24, 27, 58, 33, 40, 35, 42, 50, 35, 49, 50, 56, 49, 50, 59]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 12
  | 5 => 132
  | 6 => 148
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7c05570b85f676cb4d3438bb16c1958a721b481679d99d54d26cd52313d80922373db4a0ece2aba0da2b2a607db0130
  | 5, 0 => 0x86592fb584e5d0f28373639f7fb0b2837d3bef657c1c17347bf4df697b7a8efb7b6127ac74f5078874ed768972245903704288986eecf4856d0a4dd96b80ad7a696516b76341d44a60784b955b794efd5864abc354d19328533450c64fdb9a334d26cd524c1250dc480b13b747c736e644c08072426726bc41b591713def1dab3db7d4b939ce784a37f023432ecd43292dbb10ca2b49df182aa4390a2a971f5128aef61a28402ab72551b6502493db1223e422662348de19230ab1c32292bad322396a891a74fa5717cbe56315c7fb381145c8b10dcc620c0d4100500bb75ff10a21b2010886f90b063d2b6d05bb7c08053ff4f804ac3d3b03f3e906023176c5
  | 5, 1 => 0xf508459ff223f341ef520349ef2fc12eeaec3cf1e8bc100be778ff23e1813b6be138982fe0ff092fe0d8e75be0452f9edfc046bbdd474e94dc0d00b1d91be07fd642a772d5092bced4eba1afd26ba7ccd020af71cdbce5a4cc334545caad909ac9e93b37c527271bc3e5d254c3880513c24164b4c168111dbfc81d7abf938d20bed1a4d5b937cce5b5842af3b0c9d09dafef201caec42151ad2f37f5a7d46140a721b481a55c3e1ba1c21e15a17edefaa159237ba1366c63a07b4c549fe19c989dda571799fdc88a9947a54499040e1697b2bbe89653187f95dfbc9394b85f8991715b768f8b6ad38a65208b8a5d13b488d3735588c82a588809784087ee7bba
  | 5, 2 => 0xfee1d07cfe2bad36fac360dbf66ea65a
  | 6, 0 => 0x5cb73f135af908cd5a4eb0955a1c091958550ce054abd7a954a8fd2553f08e0653660379519c681a4ee5a14d4db527d74c9a59724bbcd94549a5ccad495a244b480b13b747e10776467770444505fc7644c40fa44446364142ab7d4b41b5917141a37f503f6479383de9876c3dafc7e23cfbeaba3c55fb0539802031397b49a2385031763416765831a80ded2f4793972efef5dc2c4877812c18e56929dfe90328402ab7274abf172683c86d235c074822e0944b205d02071f67255c1c2d5a561c2b91e01c2883c71afd6b9b1550288013d1fcd7134e83c40fd568ce0fa2f1830e310d2b0d4100500bb75ff1093102920911589f090c821007e169e40657c985
  | 6, 1 => 0xd8cbbff0d7f7b97cd736d694d471e80fd0c36bd4d0b1d339cdef792acdeaa29bca1aedeac9e93b37c9193029c75c9e4cc1d8da44bf00110bbd4cc0b8bb78fa15ba7235c7b32afe92b1857134b0895a51ab8fb10ea60b8ae6a576a76fa30732c0a2d8a1e6a15648f7a01711039d1f6fec9c1bdd46961dd611925c6e2e9257979f912c7f73903d756d8f5fb4df8ec3f0f58b8e71108a8ad0ab8a001e73883e11d28715e09a81729c49810f99d27f60166a7d3bef657bb00366795292f673f2fc8a734caeea6df560916df08a026d3f2b766d380ad06b26dd0e69e39a5d696d0a1367df950a641c84cb6216d57f5ebcee5f5e119dbf5dd032dd5d0e41fb5cf4d252
  | 6, 2 => 0xfdd207b7fab971d8fa89b57cf61500dbf508459ff1474e22f1098be0efa8af33eee77627ec490353ea01995be8c92918e63fe7e1e3671ea8e021f484dd36efa1dceac13fdc502ae6dc3b20a1da90f8f0
  | 7, 0 => 0xe4fac21bdf9b2bafdd329d31cf7e460ec093b47ebc640ccdbc5f363ebb341e12a967b5099d544d899374a8b28c1e741e7d6da2186ecbae435bafac8c3d562263104786800d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030f0f03030f0f00000000c0c0c0cf0f0f0f03030303505050505050505f000f000f000f00c0c00000c0c0000a0a0a0a0a0a0a0a00000000f0f0c0c
  | 0, 1 => 0xc0c03030c0c0303f0f00000f0f0000909090909090909f0f0f0f000003033030c0c03030c0cf0f0f0f00000000c0c0c0c0c0c0c0ca0a05050a0a0505
  | 0, 2 => 0xf0f01010f0f010100000000f0f0f0ff0f0c0c000000000000f0f00000f0fa0a0f0f0a0a0f0f0000a0a00000a0af0f03030f0f0303303030303030303
  | 0, 3 => 0xe0e0c0c0e0e0c0cc0c0f0f0c0c0f0f0000f0f03030f0fe0e0e0e000000000000c0c00000c0cf0f00000c0c0000e0e00000e0e0000f0f0f0f0a0a0000
  | 0, 4 => 0xe0e00000e0e303000003030000e0e0e0e0e0e0e0e8080808080808081010f0f01010f0fc0c0c0c00000000f0f00000f0f0505f000f0a0f000f0a
  | 0, 5 => 0xe0e0e0e000030300000303f0f00000a0a0000e0e0a0a0e0e0a0aa0a00000a0a0000c0c0f0f00000000f0f0c0c0f0f0c0cf0f0f0f0c0c0c0c
  | 0, 6 => 0xc0c000008080000101010101010101f0f0f0f03030000f0f02020f0f0202f020f020f020f02f0f0f0f01010101f0f00000f0f0303000050500000505
  | 0, 7 => 0xf0f0f0f02020202c0c0c0c08080000e0e0c0c0a0a0000f0f0f0f0f0f0000f0f0a0a0f0f0a0af0f00000e0e00000000f0f00000c0cf0f0f0f08080000
  | 0, 8 => 0xf0f0f0f0f0f0c0cf0f000008080000b0b0b0b0b0b0b0b202020202020202000000003030303808000008080000000000005050f0f0000f0f05050f0f
  | 0, 9 => 0xc0c08080c0c0808000000000000f0fc0c0c0c0c0c0000f0f08080f0f0808c0c0c0c08080808f0f0f0f0a0a0a0a5050000050500000000f0f00000a0a
  | 0, 10 => 0x5050505f0f0f0f08080808404040404040404f0f0f0f00000f0ff0f0f0f0e0e0e0ef0f0f0f0c0c0000f0f0f0f0f0f0a0af0f0e0e0f0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x140c7814143818d40a0c0874180c101406080864060820640a0c1014140c08b4140c4884060438640a0c104406080804
  | 5, 0, 0 => 0x148418902a29009025145033e080a8a067809b5140c4813aa3819c121145030404828a062409b5146818908a2819912114c0312080a8a2e0c481506242142ca5418902514503124c928a220c2105
  | 5, 0, 1 => 0xa3818908a29483041147031204028506241015502818208a28189029d4c031204a28e0694e2450a381814ca28189021d45034a652285140c10151c0c0900ca0ce090251450312051a8312882145
  | 5, 0, 2 => 0x1c0d2a248a148831205470312057a8a06080ae5140c09036a44189025942831204a28a5a0c48450014182028381a54859450332240a851c0c1015140d60956a0d509025145110604828a060439b5
  | 5, 0, 3 => 0x670c8902a2870348d95a8e06240a8a680c09050a3818902a28733024147030840b285060809052a3818120ac870312054503021c82910625101514c418902a2818956c141820240b2831204d965
  | 5, 0, 4 => 0x140d28248a3819c02414703441082a92a0c10151c0c4840ca28d03024145031205ca8a0664090506048142cae01890405428e0610828344080905062510136a0c48202194189021cb28a0625b815
  | 5, 0, 5 => 0x220d10120af1683120545110624228a760d59050a4418120a0d101205141890250328332240965000c1010c80c4a2021d47030404329106048165303818120a29d03120545110605328506048145
  | 5, 0, 6 => 0x140c10136a616831205540a06043a8e06240c156a3818120a28182084145031210da8a06240c050a3818120a0cc8944055d8312acb2bf1c0c0905140d2a428a381897c0547037a240a8a220c1015
  | 5, 0, 7 => 0x144418902a281842051638a06080a951c0c4845151818902a28189081d450e0716228c1c0c4815760c4a256a29483021d41890410b29506241015140c10186a281ac1309452d060482a906080965
  | 5, 0, 8 => 0x67048202a0c4a204114503120642a906881015
  | 6, 0, 0 => 0x2870308414703120421661c0c4820259850e06265816942968312058503120481461438189030d85035824101614381890925800a060809050028189026d548e0624096614381814841850e0604210614381820241850e062409b6
  | 6, 0, 1 => 0x1c0c4a20405854c1c0c481600281812051400e0624216514ec1890405850e0604814630287031205850e060559060028189021d450312080c26523818944058511062409061438189021d8003120809658e287031205870312052166
  | 6, 0, 2 => 0x281991205450e067c4816140d2991205a50a06241016000c4812859450e340c481614381991205800a220c090514381899a0587031204a16614ec70312118003128810151c0c481565985111c0c09061c0c4a20291870312880846
  | 6, 0, 3 => 0x1c0c4a202518529062410161c0c4a202ad850e0694090614381899e0580181c0c48150a287031205a50a1c0c484614ec1890251850e06240ce650281890405850e06240c960038189441147034a7048160028d03120545031204a126
  | 6, 0, 4 => 0x50281890251850312080a46140c48202118028140c10151c0d289025985501c0c481614a47031211a50a0624094650287030405800a760c4ab5000c4a20251453b1c0c4ab614381ac1205940a1c0c4846140c49302519e0a1c0c0906
  | 6, 0, 5 => 0x140c4820251850e0626281600296831205450312080ab6143818902b987034a25101614396831205850e06240b0614381892605850e060484460028189041145290624094600147031205450e062410460029483040545291c0c1016
  | 6, 0, 6 => 0x1c0c4a2024185031205594614381890955aa0a062409460a381890241850e06240b6600281890851698a1c0c4816a4281890405828a1c0c09061438189085187031204816614381890299a88a1c0c4816140c4814851850312042146
  | 6, 0, 7 => 0x381a20241540a340c4816003818902194503120808767828703121185033c24094614381a51291850e0694484614ec703024180051c0c090552547031205ab0a1c0c48167828189040585034a24101679287031205800e06048165
  | 6, 0, 8 => 0x288831205690a1c0c48161438189035585111c0c4816140c4820241800a1c0d2a4550287030241850e060482667828189025185034a240946942870302419d8e0624096614381c5024185031204a1b61438189035daa0a1c0c4816
  | 6, 0, 9 => 0x14381890841850e067848167638189440585291c0c0906
  | 7, 0, 0 => 0x143818902ad800a1c0c484500281890405450e06240a4614381890211850e0624101614a47031205940a1c0c481694287031205800e0625101514ec7031205800e0624096500287030241450e0624090678287031205850e06944816
  | 7, 0, 1 => 0x281890251450e06240946
  | 8, 0, 0 => 0xa1c0c4815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1df03ff8007e7f3ffc0c063bfd653000e0f87107e0038805358001fffc
  | 0, 1 => 0xe23fc01ff07f803f8c5f5fffe00031dc03fe7ff800038f3f3f9c7e2853
  | 0, 2 => 0xfe3ff018007ffffff0000003e01ffe3f14ff800006b3f8ffc063860603
  | 0, 3 => 0xe3cfcfe71ffe7fc07c0fffc78000001c00fe7f07e003883f001ffe2800
  | 0, 4 => 0x1c00fe0e0018038f3f3f9c4029ac1df03fff1e00003f83fca6001c1fc
  | 0, 5 => 0xfcfe0018000ff805001c41f9ace20140071f80003ff3fff9ffff9fc
  | 0, 6 => 0xe2014000e18180fffc0c01fc1fe00000e0f87ff8180ff83fc0603e0053
  | 0, 7 => 0xfff000071e0a0038f05001ffffe00fe0ffd67f07e00007c03f9ffe2800
  | 0, 8 => 0xffffffe7f00a003f8c5f5e00000000000301f100a000003affe03fd7ff
  | 0, 9 => 0xe20fcd6000007ff8f3f001fc1fface3c14d67ff8a6b0703ac0003e01ac
  | 0, 10 => 0xeb29fff8a6b0073a0a1ffe01ffffffcfe7fffe003fffff59ff9fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36f27bf80028203ffebefeb35545290af2f96486c202995575a000ee80
  | 0, 1 => 0xc93d85bfe87fa02499cb35fff117f36c27a47ffc45232f36391494aad2
  | 0, 2 => 0xfd2ff490003badfff2229005e017fa6f55ff812804b7f4ffd6e6864e37
  | 0, 3 => 0xefcdde465fec7fc0bc9effdfb114802c00a47e86c203b437501fffbbc8
  | 0, 4 => 0x2d00b69a013803bf777db048a18812f22bfe5e44523f43fd2525fe5ff
  | 0, 5 => 0x5552801800dff437501debbbada40554065fc4523ff3ff91fffb1c8
  | 0, 6 => 0xc90d8400811104bffebe91fa3fea5b4bf7fbfffd556bf43fd6e0140052
  | 0, 7 => 0xfff8db6e5e6c723bf37791fffffc8ff5ffd6fe86ea000bc0291fffb1c8
  | 0, 8 => 0xfffffe47e86c202d9ddf7e4820a25000271bc0028200000886e05e457f
  | 0, 9 => 0xcb4d8c4000000df2f36391fe9ff88cbcd8e47ffeefb5642a80005e016d
  | 0, 10 => 0x22097ffec7212622081fff117ffffddf6fffec723fffffdbffbffed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 4 => 2
  | 5 => 91
  | 6 => 192
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcf3851db2933390a
  | 5, 0 => 0xcbb75136ca2b79edca1c9840c7790d20c6d5942dc6c1e011c3fa3775c3c715fac093b47ebfc14c6bbf22f0bbbf10d775b3b99276b1591820ab4b065baa51af40a9c5fbbaa96f1a36a767e30ea26e8690a022b85d9fcbeed69e3d16699c7ebe65967b719a92949db79290565f8f5fb4df8f5284d98dc8e47a8c1e741e8928a02e81d2e59e7719ca2875c45037747f3a16736d57096ecbae436e5a87dc6d3f2b766c6ec55b699167cb68a4bde06047d42a5bafac8c5b42a7935add447959485b1d57dc792954abd7a9515d429a4bfabfc049a5ccad4283d7363d8a7e9e27882bf81fc687291527bcfd117139680f0260ba0ec24c770c7bc84308f8d77203211e5b
  | 5, 1 => 0xff4d73eefb64177ffb5f798cf945d06af4d6245ef452b6d3f01e9ab2ef50afffef290268ec793aa8ea5b3edaea0025f7e97dba26e62e0954e5cff3aee4fac21be4285a08e266222dde580fcad984d15cd8cbbff0d736d694d6bd5c32d6146af8cf7e460eceabddfbcd0878ff
  | 6, 0 => 0x42a53907417c960d3e7591563e70bac73d5622633d45a29b3ce606333b3b2f843aeb8cb53a9ef4f83983e33f396d0f6e38c9eb16385ec8e5384701be378eeb7936af15f834c5507734996d143483af6e330cd1c63060454f305ed37a2eb3dbda2d2ec19c2cc19fda2c72e1272bb463682b7939922b11d46e2a827dde28a459e925991dde24bd8a78249d61082476f5f62407673222dc1420213b33881f65d2121e44300c1c311d641bc5544f1a7060ed19c45e5415ba0beb15a12d8a15862d3b151cd5a214ecd21f125ffa721090bc161036f8d60f0260ba0e6d31dd0e5af45c0e2ff8a70d0755ad06b4a15706a72c5f0620e99a0447e24702ba013b029e0a34
  | 6, 1 => 0x96a54a3293621e3d92e607d592cc13e392590b09907948c58feb42498f8041d08d6399e48be91fc3895ee1208902944a8114018c7f95e64c7eb9f2877cdff2217c9d7c067c3005ce7aac864c7768dd48766ca3b675b96b537493c4e07361c2ea7010d4096842039367821226670c46a4640fd9c6629c355a61acb0385fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35e63dae35d6d0d235d06a59a5b7c3a9358f63c65563736fb53de0391523241d6518fca9750fd74fb501b71054ee98b7b4d507cb84d0b67864c80fcfd4c2eb4744bc13e3c4a25c1144a002b7b49ce25c8494e4b3548d48d6a47979cfd4638bc0343e5a6ea4370c8e142ab3da9
  | 6, 2 => 0xff7f26a1fd61eb87fd1d9b12fc9147a8fbd605ebf7ca0fc7f73f2308f55d50b7f4550ffaf42f1989f33df63bf123dd7ef0dd32ccf0dc2aa3ef6113a7e8943925e7ec2142e0633eb1df9b2bafddc13115d9ec5d2dd929f383d7735298d6dc53aed6572792d57ca830d579ca03d50c53cbd49358f3d3d117a3d2dbdfc6d2502e8fce10085dcdf7ec3ec6d05b76c59e75ecc3c051f7c1a9de74c0e81057c0b515ecbffd4df6bf94ae4dbf8fd7bebf67a6ecbc5f363eb960281ab8ac1506b3e83135b112bc66b0a5462eb038cdb0ac2d6267aa1a58f5a828d88ca62f7472a5a38837a4a5e337a3f04d9fa3954a7ca2c942209fcbeed69f150c9a9dae82859d42d0d7
  | 7, 0 => 0xff8168a2ff13f26aebb17d13b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf30f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180a200000080e2000004884200002100e2000000806200000000610200000c01020021006200001400a200003100a2000024406200000004c102000280e20000104402000000000002000000210200204802000031006200001400e200003448020000000c41020034406200000180e200000080a20000420c12000000000000000000e102000000c10200000000010021002200d121006300841400e300
  | 1 => 0x81100000008010000000c9100000004010000000c5100000000e100000008410000000c1100000004110000000c410000000851000000002100000000a100000000610000214842000031484200003100220000420c520000240412000031084200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40
  | 5, 0 => 0x45514a51348b44341024f38d3032ca2ca2481431c61440c2
  | 5, 1 => 0x8848454d465572044c7de69d0d445c2d16cd6901d961758b
  | 5, 2 => 0xa94b41a45a90468b6853c34d60cb2da44c0de8cb
  | 6, 0 => 0xb510f040346fb45b119eeb6c2d10d144646ba914294689e6
  | 6, 1 => 0xb4bc289ad18bca8150466aa84439a8aa8451a06c6da512ed
  | 6, 2 => 0xe7bb2b864430c6b501a80e71519d99a64274460f2bafba7
  | 6, 3 => 0xb11683c6646b4679d1b91443aaac6aa03cc3446b67b6f9c5
  | 6, 4 => 0x19199a9a7aa6a30a26a26451b6d6a86910e6185b914430ed
  | 6, 5 => 0xce844644baad46a46aba84519b29e6b831ae6869e746e0c3
  | 7, 0 => 0x6186186446446186451186
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 132 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 132 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 148 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 148 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 4), (0, 8), (3, 1), (3, 35), (6, 4), (7, 5), (6, 38), (7, 39), (10, 8), (11, 9), (10, 42), (11, 27), (11, 43), (14, 12), (15, 13), (14, 30), (14, 46), (15, 31), (15, 47), (16, 17), (16, 20), (16, 24), (19, 17), (18, 50), (19, 27), (22, 20), (23, 21), (22, 30), (23, 31), (26, 24), (26, 27), (26, 30), (26, 58), (32, 33), (32, 36), (32, 40), (34, 35), (34, 38), (34, 42), (34, 50), (51, 35), (54, 38), (55, 39), (48, 49), (48, 50), (48, 52), (48, 56), (51, 49), (51, 50), (54, 50), (51, 59), (54, 52), (55, 53), (54, 62), (55, 63)]
def r1sG : List Nat := [0, 0, 0, 3, 3, 6, 7, 6, 7, 10, 11, 10, 11, 11, 14, 15, 14, 14, 15, 15, 16, 16, 16, 19, 18, 19, 22, 23, 22, 23, 26, 26, 26, 26, 32, 32, 32, 34, 34, 34, 34, 51, 54, 55, 48, 48, 48, 48, 51, 51, 54, 51, 54, 55, 54, 55]
def r2sG : List Nat := [1, 4, 8, 1, 35, 4, 5, 38, 39, 8, 9, 42, 27, 43, 12, 13, 30, 46, 31, 47, 17, 20, 24, 17, 50, 27, 20, 21, 30, 31, 24, 27, 30, 58, 33, 36, 40, 35, 38, 42, 50, 35, 38, 39, 49, 50, 52, 56, 49, 50, 50, 59, 52, 53, 62, 63]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [37495317930802]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 115
  | 5 => 1118
  | 6 => 2043
  | 7 => 912
  | 8 => 165
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8f8862868d9c47178979ac71869fc02d86314ed87f5991847c6415da7bbd5e1f777cfcca769921a673b9d98b7243565b72430a17719413e070183fbb6ef2d59f6bdb2bba69ce9926685f12a3633ad62a5eed37865e224fd25e10cf835bc4d8a256d356d45519e1af534f286652bddaa650c9495b50c56476507258bb4e2743ba4ba50ce2479c3946466de0f0461d8379453eb24b43d2e55442802d704149a4773ec708ee358bdad4336cb6192f21eaad2b9888c52b313f8a26e7d3032020c2af1cb6fe4f1bfbfa2619120a04134720af12b749f00e3dee840dac91550d930d770d195a2f0aee1bd90a232f6d09c02d120919d093045e0c3a01bca87e014775b3
  | 4, 1 => 0xff5446fafe434456fddd99e7fd7830b3fc1a1a1afbe89558f8b95d6ef2269f5bf1c20327f07b81e0f073c81ff031a98aef376307edc4a72dea325541e877fd4ce7a4773be50e18c8e26cda87e053292cdcfecaefdbd9178bdb951d33d0a10268cf2a9641cdcf9f8fcdc209afcbff6c96c91ea5ffc68a47d3c3e4ff90c211d5ecc1ff16cebf112510bced9973bba7e5c5b9e7e5d8b81e83ddb683a94cb3a46131b29aaf0ab1af0d09b0ddce80b01aff49ace86b98abcd8633a6bb8ae4a608f71ca18f6f1d9ed21eea959fcbab
  | 5, 0 => 0xc879abc0c74ab3f0c65fd260c5cd1cc0c488e150c2a01ad0c054e6a0c0276630bbfe0760bae7f140b63d7de0b4a9eea0b39e61d0b092fad0aee553b0ad5302e0a9fcd4c0a9f25040a9ac77d0a62879509d1e41009672dae0935a1de09332bc80919d093090b2516089b7333085ceef30851a2fb083b9b3d08381e8907a5a5100750ed6c0737c38f072c56b7069167160683679d06679c7d0665302e05eca46405a327d8059b89bf0591fc8e0522d3180517e48d05160f7f04afe9240484651403bbf9f303bad6e703ad616f039929c202a85962026caf8501e44fcf01c9eb4501aa0818015d6d6d013a50570111d8d300e431cc00996c61007e9c3f0056b26e
  | 5, 1 => 0x19704fc6192f3a8b190e64d317f96a7f17f4e79b178a61ad177fe8cc177199241750ecd617196b461655fe07165103e7163c75cd1612ca641610520f15f6478014fbc9b4149fc232148ed2581481b00e147c77a2145bea5313c60f341354d6971338e34d1310df49130126a412d4e37c12ae77fc1275c48d1265156b121de33811c57a1c11af8a3d11704fad11684b4011286c851111d90610f709c210ebfef910e65aa010e09cbb10da3415106ba9be101077420f6712890f4e97c30f0886bf0effdec90ee8dfba0eb34b450e6293500e2d2a0e0e29e7050e192e380e0af5770e009ffe0d213aee0d1615910cd8240e0caa426a0c9c97110c9aa0830c8c7b55
  | 5, 2 => 0x2712fcda2711811126f4775d2690a25a268cf4572681e4c52661111826610c79263499c22610132d260deda225c4e7df25a5f1f62567a208252db93a250e831a24f2c72624bfa4a5248b15ef2461383b24348750240300db23d0bbf523269aae22e620aa22e143a5224c9ede2247e421222f3aff21a366392144996c20b09bc82097011a206fb450205a7287202b8596200950ff1fdbd0bb1f7ad9101f314d9a1f2670681eeca9861de17bfa1dbe3bfe1d933e421d4bf8d71d3e1ee11c857cda1c74486c1c2d1c3d1c112b451c0d616b1c0721981c007c231b6f3d451b62089a1b577dab1a2fad841a2b130019f567c619f4357619e5dd4c19d3b86a19988c85
  | 5, 3 => 0x3634a39e362b9b54361aec3235be941c35ab3176358bdad4351521a135062cc234bf2994349fa9af34968db834328f8f33bb1f4633268071330ed490326ebac6325e425c3256579c3246c0ae3220908531dfe17931aadbd1319019c5313a4d093130f89631280f2530c3f11b30af931b30847aae3073cb8c3028a49d2fea70062f21eaad2f14e7782ef3480d2da485bf2d73444f2d495c822d43526d2c717fce2c500ec92c27c66b2c081de72c038ab52b9888c52b96693c2b6e40312b68005e2b2c66b32a9331bd2a6244812a1ac06c2a10cc8b29c9d44f291b5ac328d7f3c028cdbb54289af7412898fce727da898627c9730e2781464a274617f02714e71f
  | 5, 4 => 0x45f7300045db9390459dd11c457bf49f4503ffa544f93d1b449bf40644956c9e4423e60e4406815443676bd2435c761e42e0d7864225f520421cb749415a05c24149a477413faf2540bba93b4090b22240500f5a404646c840323431402f4324400fd4db400d688c3f3be19f3f08979a3ef662d63ee169e93eccdae53ecb0b763ec467f83e4e39563e26027d3e1e60973dde6d3f3dd4aaec3d45ad2d3d404f243d13c7073caa3b483c9238333bd70eff3bc557db3ba3896a3b6382ed3b336cab3b11f3683a7150953a61f5a53a347eec39e5d20d387cb90b384e2d6f3815164b37a44d7e3788ae53375ad98f3723d399370f4f6436f05f9136ba864836b21ebd
  | 5, 5 => 0x52fb859a52c0a5ac5295c13a529236ff52417e065236b976520695b951dcb31651939faa51745d28511d8ab1510a0ba950e356a6506408964fbb02c24f359bee4f1984594f1232944efa9e9e4ecb5f144eb175594e989b314e3822804ddcde994d877b744d6b488c4d5a996a4d53881a4d0bc2944d0566104cff7f1e4cdbbaa74c9771fa4c7b36924c32ea794c17f2934bd79dd94ba715b34b8c5e794b51b8864b3f2da74b18880b4b10839e4acdfa6b4a4314ac49c40cd2497ee30c4976d3d3496fd3084943948248f2776948b0bf1d48b07a454869d0b5485fceb04858b8bb48393ff048313b8347bca66947856c854763cc91469796d6468a62da4644cf6f
  | 5, 6 => 0x62309b2f61fe11f561aaa7626182c1e460ca658a608b97c160020f9b5ff7241d5ff160795fa531265f1bb5c55f18d11b5ee929ff5edc3cf25ecb5f475e991a7a5e6923d15db6898e5dac5a295d6fbb745d2098ca5cc007fb5c93f8d35bf735d65b3fdad85b2344e45b2333585aa1af185a49b3335a46019659bed4ab59bbacdf596b99075923116e5921f31f58f36c5e587e074d5805d34457b407d2578e2c1f578b6a515720b3ef571a8c8956c4ab575658c8ab562d5bf4562206e356101c22560b293c5604bfaf55ccd9ed55ba04b2557b02c555717f1a55346b5b5516019154a2928d544e05d853ce218d5375b2bb53635ebc53551000534b82cf534460de
  | 5, 7 => 0x6df0e5866ddac7ed6d94a6ac6d74b6846d63f8346d20e8b56d01b7d16cdff6a96cddcf086ca62fc76c77f9416c44488a6bf8cff86bb7ba616b6ffd2f6b1d9d546b1a092a6afb7fd26aec2d2b6acb83ad6ab8edda6a9dbb6e6a4d6d9d6a41a09a6a0cd73769c6e7ac69ae9f206913afbd6875712868126bce67f22cd567eaf55367e7343d679f638d677ccc786744bb5c66eb8acb66dab0b366d6532c66c7eb14667bd8e866050e4f6586112d6577dc7c6552cf0e6546b0c565421641653323b3651ca01865182944647726ec6470147d64684b48640b088f64075b6063f586c863b56eed637a578063288a3262b54ff562822c6c627a3ebf6259487362310293
  | 5, 8 => 0x7d4e2a857d3cb4c97d3a31fa7ccea5d27cae437b7c376b237bfaa76a7be1b4937b02e2c37a484979783013be781aa63978190a5577e43a3e777aecb7777327df775c530376d6509276c7f5a8769acaaf7615918f755fadcf754252cb751b83fd7518f37b744a289b743b6b06741a92ba741988f373ee200373e55cfa739f752a73787fea73746a47733990ce732105ae72c8095b72aa25307231d32f722c89d3720f1b8d71df6d20719dec3971579ecf713a40d87106c56f70c28f1870b787c270a7b28d709776027059340b700bbbc46fe8c1406fd3d3b26fc324906fc043126fa219306f5d70516efcd4cc6ec0d2d66e8b85236e8846a56e6ee7a76e04588f
  | 5, 9 => 0x8e0217a28dec03c48dcba5748cfd485e8cec993c8c9af02a8c50b3068c23d5698c15bb1b8c07bf978c0458118be8119d8a4c17138a0743b4897ede1c89552793891d092e887397728871a138886e5825881fce27881cc4bf87a9cbe0879e202a87796a3f8778576a87518ca68737e27886c8286686c4566686c34b5386b76f9986314ed88607b3b0858c377f853496d7850a31ab84d682f084826cd883e6a9c983dd5e7d8364b7b78315a35a82702571825581ab820b6f7782084c4181789844812b55e080fb30548095247b80833676804754027fa3b36b7f83cbee7f21a8fe7efc5baf7ef3d34a7e7d775c7e303def7de22ade7dc8f4b47db625ee7d55ecd2
  | 5, 10 => 0x9f0c2fc99e9470529e54ca8c9e26ac7d9e03543d9df237dc9d9311269d11419a9d0092789c6afb9a9c5d88539bcf7a929b53831b9b3a98289a962df49a729de89a34bcd39a10369b9991241a9900734898f8b3e898e5c6f797961eb79784ab14974d7f1797487f489730ee809717ce8b96d50727968dcfb6962356f6958ee8ad95658a6b94edd94294c6d6ea94822848943caf10940c010994013cf993fb51e793f1eb919325aa3392f6c26192afa0929295f283929276d79281c7b592263fab91a3b17291a15ea29115fc5f90b72d4b9072cb3c906ce3b58fdf7b618fd594528fc3ac8a8fb3619a8f5b47db8f4a603f8f40ea238eb2ac0b8e526cf88e303a1b
  | 5, 11 => 0xac5d000aac3ee99aabfbf1ddabe47440abb19796abb084c1ab700fcfab65985eab0fb469aafc83bdaaeed215aaec6c44aa7c893eaa54681ea9dc855aa9ce20b0a990f99ea8dcb999a8a0307ca89e507ba87120dca85de92ea851fd24a7b196d9a7a95ab7a78d4435a7638458a70d9634a6fbfba7a6e3eacba6b28880a6a9f02fa691cd46a63b1a9da5ff9881a5d84b2ba5a09ce3a4a2deeba4899814a46e8a92a4615724a44963fea41b26bfa4124eeca40e3662a3f5a5fba3edcb12a3be45f0a38e70fba36f200aa3399d69a2edf19ca25c1f05a2417014a2396ba7a1b99c24a1af1359a16bfcb5a1659328a1479beba07023729f9ffc559f5e81489f34e423
  | 5, 12 => 0xbd8596dbbd4bcb99bc95e2efbc87f5f4bbd6f016bbc65193bbb81446bb20d0a2bb176d9cba96d876ba317f82b9e7e5d8b8d38f6bb8ae163cb82a18e8b7b47ecbb7694cd7b6d8cd53b6d00e05b6b08eb6b6466a2cb5b20868b546679fb53886f8b50119a4b4ab1b21b4a5110cb3ef9381b32b86dab32aab8bb3063269b3003706b29246b1b228257ab221d189b208659cb1bf3a87b197804ab196d398b1728b2ab13b91f2b128baf2b11f7914b11b603db0702e06b0391f90afea88d4afb1358cafaf5988af91a487af3c4825af2d198daecd88b6ae93430fae4972d7adc2cb18ad965861ad723a6dad5d6af5ad591660ad547bdcad28654dac9a6723ac915267
  | 5, 13 => 0xca14b1f4ca129e89c9f0f164c9ea87d7c979ab49c95fe505c9311b5cc91e6a8ac87eb0a2c8594423c7b073f5c7a5fdeac6a86ba4c5ee3a63c59dc07fc503aff6c500ddf0c4db0b85c499dd6ec45b8826c449d0bec4434e43c4268102c41cb73fc3eff9e7c3e46436c3cf17d0c3b6c96cc3aec4ffc396ae9fc327167ac32489b0c2a1b2f1c27c248dc2572170c21f7766c158fb6bc14f007ec12f5979c0d8b6a1c0d5ec5ec0bb327fc0ba0065c0818921c0516f36c01a3fe6bfde77aabf45bbc9bf3b53d7bf12c465bf0d9defbee6e355bee310d0be957161be8f07d4be850163be78c3ccbe707b6cbe27f72abe065a35bdf6c976bdf59b0bbdaa519dbd8ee227
  | 5, 14 => 0xd627c9d9d5cf00efd57b47dad5635221d558b256d557a66bd52c9a69d50b12e7d481aea7d47ddca7d470f5dad438c700d3df068dd3a056ced3395c78d32dd33ed2ee6babd2d95ccdd2a0ec46d29f5a64d2673c6ed24fcabed1c152cfd18e3918d12139b4d11280add0f6e4a9d0cf299bd05a145dd03f6719d029abb2d004b5bdcfcb8f54cfc1a42bcfba775acf63f241cec58b30cec04844ce48edc0ce484570ce0fc07bcdfd6cb2cdb442f2ccec4739cc51c1bdcc07e309cbe9c430cbbd9f45cbbd4b9ecb8bd6bdcb4270fccb3e0644cb2447a9cb23b5c7cae3931bcadf3709cabe34bdcaa4d71aca67c9bcca59b886ca3fe43eca3e90d3ca392686ca1624ad
  | 5, 15 => 0xe6b299f7e69f4d38e679094ee65a9008e6053868e5c39b28e5bf2a16e559cff4e558bd1fe5447128e518482de50e18c8e4ecc733e4d17a13e48e8d68e4741fbae3cabec4e3ba28f6e33712a5e2af5967e2a75f83e29b5592e26cda87e22a529ce0eaa5c1e0bb1521e0b0ad2fe0b048a2e0615aeee04bfd18e0216007dfe8eeb5dfdb6ce7dfc4559edfb9be0edf8813a4def7e0fcdee76cc2de4caf3dde3de884de3d8875dd990425dd71dac1dd6ce7dbdcfafcf7dc9629fadc2c737adc139f9bdbd9178bdbc4ca67dba1d148db852bb5dac452aada80b59ada48e8c3d9597699d929d922d8f1c613d7d1bdbfd7ab8c9bd79b3e8dd6f753b2d6e4d25bd6dad86c
  | 5, 16 => 0xf663d4fef65e936bf63937a1f5f98026f56e89f1f4637670f37f4b50f36e8a2af329cbc9f322a11af30b502ef28f41d6f25b5257f24debcaf21add65f202ea3ff1c3136ff1a75153f1842e55f16cd2aef1391ea4f0aa45dcf064da56efbd8e07ef732265ef6ea3afef376307ef1f1969ef048d6aef01222ceeeac77bedfcbe77edb89dbdedaf0eeded6948b3ecb7d0b6ecb7ca54ecb431b1eca86f64ec74ee96ebeeffdcebec4380ebe56f5debabe196eb664abceb6010e9eacac7dbeaba18b9ea5b900aea4bd142ea02e20be9e9447de9cc53b8e992c132e95fd094e9390b47e8b54b69e8721513e859e0efe802b967e76bd804e76aa60fe74e6b28e6b37917
  | 5, 17 => 0xff9a01d9ff4c626aff45f8ddfee7a7a9fee24133fea7bb51fe76bab6fe6fc589fe662369fe4c0b07fe141a6dfdea9f08fd88f8f3fd77502efd5cc029fd4b2ac8fd16b8abfcba87fafc02f918fbc50249fb16f136fa9b4f6dfa46477ef9c2ef72f93d1447f8a5f285f8625353f75509aff694b52af6806c3f
  | 6, 0 => 0x71004fb06e40f3d06c96fd406b675ea0665ec980643b8d6062ad4b0060ac35e05e9fbd205bc231805a5e9c6059b89bf058ada9d0555afeb05547df60551ba3404ec777d04cac22e049d25060489251f047919590462e13504431a6a0425a4c204232cd5041fa19003f0643903eb1add03e8e17a03c315e103ad730f03a901fd037da26a03628801035085680308c7e302f7143802eacbd302ea6b1302de405902d69f1a02c8e6e8025c1278023e9e8f0237c3e80219ed1902087bcd01f9071201b496ab0169f429014e3bad013cee970113a8f20111d8d3010f4bf801068c0900be0f8800a5414f00a0e3c80099314e009455770056b26e00468b5f00142a83
  | 6, 1 => 0xf94b7240f321bae0f22f68b0ef43ac00edbb4830ecf1ab40e77170d0e4eb23d0e2d2a0e0dbb81110da765ee0d833c450d6f8b620d5cfa4c0d587b960d24339f0d213aee0d08f1500cee65510ced8fed0cb713fb0caa426a0c9993480c902cf20c3848b00c30f9f80bfe00940bfc63cb0be6965e0bc6c92a0bbe1b9f0b8cf5900b58d8d50b4b77760b315f0d0b06be610ae56bd40ac4810c0aa1a89d0a9e09980a8c5b150a694d7e0a62069e0a5ec67d0a5af4870a44eb840a0e47d209d61b67095022a3090b251608ce866108a072f40873d5b30851a2fb0835a9290822619d07fd3be207af9c730796b6c907457b3c072e88d00722e32e07226285071fa697
  | 6, 2 => 0x16e91daa16cce12916b101fb16a448ed16a36fcf165f9a4b1651824e164af8181640d4591602f36b15dfab0315a2909c159393731581dfc8156e1b74153f5165153ee1961539681b152bb36214fbe69814ce5d9314cb6ead14c0b87e14abcecf148d1295146a4426145988191432ec4a14230f881409d58f13b8279213a10ab31310df4912fe2e7a12cb544512b9621812ae77fc12a56a0c129bae3b12949f4e1225de3011fb14a311d382db11c8de6811b6fc221195b460117d81901169233711565f281153a42f1127d242110c790110e09cbb10901e0e1062846010452a3e103133c4102fdefb1027aa661004b54c0fecc2260fec0c2a0fc6face0fa7cc4f
  | 6, 3 => 0x1fec140e1fcfa9df1fb710e01fa058a91f598c981f4831901f4745541f31f0791f16147a1f01785e1eef49ab1eeca9861ed07ae61ece09b31eb4bc571ea1138c1e6874261e6452a31e38c0a41e30a1531dbfbaa61d81fd131d382cdb1cd2c4391ccc47c11cb68c0b1c93e75c1c35e2ee1c0d616b1bfdf2541bf5a8261beda89e1bd476ef1b6b2c341b4d8cf61b4bba0e1b4698101aea78ea1acb0ba71ac5c0f01ab26d9f1a5b9fb919ecd0ff19e5dd4c19e56f2e19621d171943d6c4190e64d3190e608318e23b8618df36c918a46d0b18a3b661186082be183a4bd417f2bfb317da9a7f17da397617be563b17b74e4d176c5ab01768b154175c03851721e8a8
  | 6, 4 => 0x27166db026f4fcfd26ac4c792699ffcf26946570268d3de526854b1a2667ae7926610c79263b7ae2263499c22633f1bb261acaa725f8c60b25bf9581259518be2547794f253487332526b08e2524ba002522c60c25219b7625170f6c250e831a24dd581824d9111f24c36bec24b2d1ea246eefe82457fd7c244f08152438cb33240f8aa62403105f23fc237623f2e48023adf5ca23840fd8237dd525230caaff22df4d8122c7844e2279e4df226e3cfb22553f182255319c22437df1222f3aff22163d20220fc3a821f3143521e77c1721b3d682217018cf216f4d0a20fee48220e09ed320a57ec620a4d2a320923149205821a420581338202b85962007b505
  | 6, 5 => 0x2ced266c2cd2b7a12cd140fb2cadc8ac2c59fb412c4c6b372c1bb5f82c1701f52bea77e52bd75ff62bba55ae2bb455962b66b6272b019d2b2affed782afc94f02a87e4f32a866ef82a74bb742a7172a32a5e83262a4a6ca22a3b5b312a38a75c2a3265fc2a2f6f272a10cc8b2a0c4ea229fa692a29f264bd29d9060c29c6fc5329b9a19e295a6ea4294dafc5294b9c4d2924f5cb2923be042914f0db290e6f67290c10212906f06c28f03dd628dc051f28d82d2228bf7f0328ac651028a3e2282888fceb28849f642874ec22286f3f492806714527da89862781f1a6277e0ee627640d1f2761fdbc274fe38f27473bdc2741387e273cdeb4271f79c5271d03af
  | 6, 6 => 0x35e342663574399434dda90934cc358c3487700934536039343ff9fa340e1f3033f8f19533f7e2b033e5d79f33e35f8833e01f6733dff9a633dac73733bf120333b695ba335c51aa334ffd2d334c4017333d7296331903f53297902032899a19326faecf3245c23a32255b443216919331ea2d2a3158e42831180fb330e876d830c85a4930c3f11b30bebb6330984fe33070b5123069274f30563e473028a49d2ff4e5ff2f9b8d3a2f9962242f83a4cd2f6a3da02f5223272f4a4d7c2f3688632f05d7502ed5d6e02ec68f4a2ec1baa32e9ce3e12e9415132e77d9262e1c5b9d2df413b32db23a662d9f5b052d704e302d5aa8702d495c822d43526d2d07f12e
  | 6, 7 => 0x401912e640166ce43fe548863fd30d0e3fca291d3f9234303f9037fc3f46e30b3f440f533f22a6413e668dbb3e5f849d3e1b8d943e155d7d3dff9cf73dc5a8a23db96d203dacff803d5106953cfaf0783ce9ce813cb2ec153c4c99333c237fb33c1c2b6e3bde31033bc557db3b8ab9333b3c55883af562d13ae4916e3abbcf633a7da8133a68caf13a5e20533a1b810d3a1b0c9d39f0f97f39dca0273991d72b397f04c33959152c3945976438f8e5d538aaa801389dbddf388bdea63863119f3844b42738423a813819856b3814eae73804f28d37cfb5333782646c3718fcff371529ca37019b0636dbb3a03693dc6c366e9dee366d4b7036433e063640c805
  | 6, 8 => 0x4763cc914763b96f4751a42f4741362e4723a6fc46f44ced46b6b4cc4652c7fe46527ac84641cba6463e658745e72af345cd56d445c4616d45b1710845770110456b1e31454f9ab4452fe5f14501fbb344e7c06b449bf40644923764448471544479583b446bbcac44349373441e71a943ef3e3743af3cfe43aebfc6435c761e434600734324da0a42ece9ae42a97c8c4274edd6426bd60b42608fb34255f82b4255dbdb424b102242404c084225f520421e5f3741f60e4e41ca99fb41c3821741bcabeb4157d4d14138a737412c850b4127f8154118c5da40ea5cfa40ad8484409dbdb3408c8881408c78d9408c479b40821e884066ccc64064a303403676c5
  | 6, 9 => 0x4f1653d24ef2388e4eb5b4d14ea505af4e996b024e898f1c4e57492b4dba241d4d9abda14d8edcd34d737dc34d6c60124d6948c04d4d1e324d1b78474d0bc2944d09c49c4d0127ca4ce2fcfb4cd88e604ccac7a24cbca90c4c8854ca4c43e6994c3e9e9c4c372a894c370bb74c1e4a214c19ec9a4c02c9d44bfed56f4bd79dd94bd2f6384b8810e64b5d1c364b4734504b3f2da74b3334694b2d2a544b0999ff4b06fd434afbdc8d4aba24b44a9f8f564a9b31cf4a4964aa4a4314ac49c663b549bac05a498ef9074980af3e49649e7e4951d845491bd852488bc7084869d0b5484d5b07483c058f483b3db647faa47247e7bc2d47a5fd8c47911d9a47856c85
  | 6, 10 => 0x57a9fcf657756c9d576475f1572efaf25701da7b56bf080056936d0f565b4eaa5623bb8256189119560b293c55e9373355db0f7055ca68a1559ea38255672fad5558b8e055346b5b550b454154f9919654f9274b54f3f26c54d9695e54c98b3c549bf6a4547af45b547444b8540373fd53e9e12253d1394953bccc5a53aef795538fe294538da78c5375b2bb53625e945356271252fef98852fb6a1252a791a252898196525d5e0952580024524ca569522dbdfa521c67765214aa5151a9ea7a51a4a11e514b12b5512e26475128d6d751043be350f8ac7750a2fd33504ba82d50104ea34fed327e4fab2bc94f9968e14f94b3b84f91b4f54f79f1ac4f6db1e2
  | 6, 11 => 0x60bea60e606ff89c6054d030604e258f603dfc1e60068f305fecac895fc220ef5faa85695f91f89c5f8a045f5f7482df5f69c0b45ef3fcba5ee158835ea379c95e81497d5e7a8a095e7582e75e621be35e5f01f35e516cc15e4b4a8e5e301eaf5e191b0b5df816895df3fea75df1119e5db6898e5dac5a295dab93345d6fbb745d4f16835d42fd7c5cff445c5ce246d15ccb41d05cc40bfd5cb9aca85c42f85a5c221d3d5c08387e5b6ed33d5b2911a35ab4a3255a94132f5a4bd84959d86af759d6d5d159c0e6e659af2fc2591d449258e6e9fc58c2445e588d9f46588a168d5873abfe5865ca34581e56d3581e3ccb5812f48e57f2afe357ecac0957e5440f
  | 6, 12 => 0x6817a0a7681525fa67df783867c9767b67b3bedf679f638d678b6c69676c89586760abba6759aaef673217926701af4666fd597f66eb8acb66d25f7f66c7e6c4669a522c6698bd0a6678795f663ec9c2661b136a65bc73326570d48e6560256c6556bf16654da4786546b0c56525e0f1650eee8564f0a33b64a9d589648d413d64816ebd64717da264523e16644d1ba8641ca38d6419208c641677f663cc98b163cb353363c86553639b1f4d638b133062e31502628e1f32627f44856249404c624698d6623eccf16231029362041e4661d1b73a61c3936b61b8deea61a1c7a16182c1e46168418b613f82756118351f6110d35560e2d23860caaf6d60bf0630
  | 6, 13 => 0x6f0762986efcd4cc6ec2778a6eb775716e9542b96e4de07d6e460a806e1205b36e1199796e0ccb526e0bd6ec6dde4ffe6dc212596d8832046d80836a6d7097216d3c4d136d15aa516d0aacf76d01b7d16ced654e6c9b4d406c65ff4c6c3fc87e6c3ce28b6c21fa676be0540e6bdf297d6bd7716d6bd751156bce7a5b6bc6b6806bb8e00d6b71535b6b5bd4536b10ca356b1076f56af1b31c6aec2d2b6a970aeb6a7092a76a6402e96a2d00426a28a2bb6a1cc2606a115fad6a0dd1c369fb3d0069f43c4e69e5fbed69a72edf6997c5ce69942526697ffd3d69608063692bdd2b69130d6368fc6ae468e3e4a7689900546882d240687f47316878dda468210c05
  | 6, 14 => 0x75147f6974f0842674d3f38f74c1694974ae833e7470c9cc74586f9e7442a092743b7d9e73f5012373ee979673e9c59173ca971273c4b80973c1fec173b2bec473aee8717364daac734e8129734a44b1731690a7730f3ee27305d51c72f7461e72dc4c4d72d3ccb072ac6f7072a80f55728c6a747287b7df72822d8c726cce85725c1f63720d1ff271d4f6f77185a7fb7176102171509468711355ce710820ca70fc8b6c70e1ff6d70b647c3707f9921706f390e7058c2fe7044aaef703e2b917020915d700eb7dd700b238f6ffd04326fe7db276fd420e86fcfc3616fb6ddb76fa102586f8ad5c46f8a0fec6f6d5cc36f4ec4d46f4b0dfb6f2f7d756f20acc3
  | 6, 15 => 0x7d0793be7d058dac7d02a9027cf00ea47ceb959b7cd301e67c95220c7c9118857c82f2617c7487ee7c5d6f3c7c53c1ba7c4bae157c376b237bfb44597be18cde7ba061757b9d92d47b9632107b88769f7b6728497b59935b7b2b43647b125dba7b04583c7af5cd237adacc857ab2b2a97aa9dfe27a71fd957a2a56e67a28a0217a1381827990e637796e8b68791ac1cb79130ddf78f217ba78cade9f78338b1a78220e7977f4e17277eaa3cb77e43a3e77808294776857dc775570ee7747d0937716da0a76dd444576c59662769206df765d68697628c58a7615918f7603a20775dedd2f75dd285e758422be757169767564ad49754692a1753bbf77753225b2
  | 6, 16 => 0x858bd14e85893b748566a45f8530494484c4889a84c02b1384b044598485cb658457cd16844d7fe383fa4e4683d06f6083ce595183c1e59383be99a48394ac0683460006833088ac832bee28831cfb9a83078edf830677ff82e5e7de82d7871a82c6f904828033c282702571825101298246f95082253c0a8200f11981eff05b81e37614819f5de081884cda81642f67810c04ef80fc468780fb305480f60d5d80e94bee80c493f9809d5df28043e6718043956c8043205a80297d0a800724b27ffb005c7fc0a3e67fbe9fee7f72b4f87f62e91e7f5204917efb2be67eed08177e852d727e303def7e2a3b537e2960657db625ee7d9776957d6661117d1bb841
  | 6, 17 => 0x8c8f62828c7839808c755d0a8c58f2218c58bf8e8c526aa18c0f781c8bee30768b7e7e938b5222d88b4331ef8afc1b6f8ac0db5f8ab2f69b8a9a0bcd8a78e5368a71c43c8a61d1288a190d4089f1958889c5d06989a1924889998287898eec6d897ede1c894ccd2a892e5f6f892b2b75891535928907753b8900c5c188e557b988d605128872dabd8872b2d788374584882b78818828d27f880814dd87d60079879e202a879877078783b265877dd8c987518ca6873715318713ce208710437387102152870f709986f5569086c8286686c13a7a86b76f99868d5b27868447dd86816da386759c4e862fb3cc860feea68609e49185fbc0c285cd73d785a7b3b0
  | 6, 18 => 0x9386dd159367aacc936776a2932d16b3932c2ab29305de889300a9eb92f0a70592eeb42f929cafce929276d7923a9ded922542ed91d7f7ea91cf34e191ce8d639181ec749171309e9134ef8a911df503910e123290a33c15909328fc906ba98c90546c49902f49c8901bab16900f7e6c900a9c118ffd415c8fd3b23c8fd184018fc945078fab6aab8f875f0b8f5a6e908f57542e8f520f258f4176b68f36949e8f313e158eb596118e814de98e650cbf8e521d428e4167e18e1e29448ddfe8668dd299278dcff3258daa1af98d9e151c8d9d15a18d8bf1178d7193948d67a03d8d2d13b98ce6acb38ce6a1b08cd12dab8cd0dda38ccbc73e8caaaabd8ca4ac37
  | 6, 19 => 0x9be002ac9bd1a6839bc4dc0f9b9ffdd59b268cb09b0700e59abaae0b9a9fcea69a9155969a8fd5bd9a7ad4369a6799f09a65ab259a640f909a3bcf5e9a21430a9a02b1c199f0b0ca99b85bb099332cef9900ba9198ecbaaa989f22ed9854b8109843d074982dcce897da30d297d0423697b52fa497b472249798fbd7978aeae797603d599753cb92974bff0a97470b68973e0273972e54f4970790d996d5072796c515a996bb1c3996980014968ae664966c445b963d7322963c828b9619eba59602e23c95cea0a895ce122595cd443f955cffc69516555094edd94294c0287994b2557f94b1cd8f948be9ff945336909442876e94128a94939a074f938cfc40
  | 6, 20 => 0xa4a1cc16a4a14780a44cf350a4398764a41b26bfa3caa814a3760f66a36ed993a36ccea2a316bd59a2f40992a2b14e63a2558b2ba20a7dd3a1df372ca1d081b0a1b99c24a19e8e68a18e0665a16bfcb5a139028fa0e80e50a0e765c2a0be20b2a08ea996a07b08aba059fd58a046ef4ca040f568a02cb127a02a5eb5a007c8529fdf79df9f7667479f706dfc9f1e7f639f190cec9f085dca9ee5083b9ebb71f09e8ca1789e62843d9e51ba6f9e35799b9e12c09a9e03ef8b9de4939b9dd2c8949dc1076d9daef70d9dacc47b9da6b8bf9d61ad4d9d4b3b369d4357ab9d4169a29ce633969cd77c2a9c8ba43c9c39c4d19c3816869c2308429c165cff9c0d1f87
  | 6, 21 => 0xad0879e5ac5047b3ac3c44dfac1cda75abee3e8eabb57d5babb55850ab9e1fabab714945ab32c9cbaafc83bdaadf93c4aaab2d57aa9bcd12aa84c811aa410c20aa17716ca9b35beda97c5946a97a5e2aa977fbbfa96a1a70a951e810a941fcd0a938ecc8a8e7c3e0a8d61035a8c6e5fea8bda1efa88586e3a86994dea83ff9e5a83da029a8004ba9a7f6c6fba7f5f69ea7ea500ba7ccd95da7749036a768b603a767c4cea761c405a75ffc04a718cf7fa711f4c0a7071bd4a6a9f02fa69d112ba698b3a4a67f26a7a65b791fa63f3bdba6069ca6a5e3b0fba5d76bffa5622f51a54f6474a5443246a53b648da521ba5fa5217945a50a055ea5040cb1a4e5433d
  | 6, 22 => 0xb5b20868b58c3656b56e82fbb56d4520b55ab52bb553c220b51ac667b4ec4693b4d37bc2b4760343b433c99fb4144b34b3f081d7b3da96e9b3c077e7b3884dd4b375f973b34f6252b3391e95b3003706b2b0aed1b29246b1b28d051eb261ecb1b241cc37b23cc321b230188cb22686f7b21b3d97b1f86188b1f433a7b1ca46d7b182cd65b150a8b1b13bff40b128baf2b0997879b086b46ab06dcec0b059d67ab047a573b01a1bb1b005a0c7afd298c5af9fdc67af837dacaf682fe4af0d2a38af01c1baaef908b6aed1bb60aec26e3daead7073ae4972d7ae22aac1ada76c4fad8e86a5ad736dbfad5d6af5ad5a84aaad457261ad451fc2ad343826ad2658ac
  | 6, 23 => 0xbea1f12cbe9c3ce7be957161be0d42e9bda286a4bd9117c6bd53d361bd3a3567bce903b6bcd01e0cbcc93a25bcc4b105bc4ec8fabc45683ebc3f67a8bbdcf348bb97d63fbb780b19bb03455ebb01d5d1bae8f027bade8d69bac33e89babe1049ba6ccc57ba54d381ba130a9db9e7e5d8b9c82e13b9b95279b98bf4fbb9662056b9328575b92a88fcb924700fb908b7f5b8ee50bbb8bdd8a0b8aba9edb88005dbb8781f7bb86cf120b84ab7ebb8307591b8090d57b7f85e35b7cae5eeb79c6e28b79afb7eb78d843cb7694cd7b741e310b728d45cb71ff587b7008ccbb6fd4bd9b6e39ec5b6cf9edeb67d1bb2b672ec4db6528695b63263e5b6132796b6098fa0
  | 6, 24 => 0xc59dc07fc56714d5c544ddd5c51f6b4ac4e71987c4e227fac4d0604bc4c6422ec4be4989c498e368c47ba52dc442442bc4309080c424f284c3eff9e7c3c22312c3b6c96cc3b35b32c3aec4ffc39cd8e7c37be390c368b087c33777c5c33724cbc327167ac31e338ac309f0b3c2e1560dc2ce05aac277ad83c26e2425c24b2f0bc2337a0ac2333be5c1fc26d3c1f89a62c1f5a55ec1a81dd7c17b8502c162fc10c15b89bcc155b11fc13a47b6c102b321c0f01531c0d016e8c0bd90ccc0a363a8c0a1d9fbc0818921c065f5b1c029a601c023438ebfb21cefbfa3f920bfa3740bbf98eb40bf75ac35bf55d49cbf4f6b0fbf3f2e3cbef0bc29bee310d0bee11a42
  | 6, 25 => 0xcc2e23f5cbc90078cb8a5083cb7b109acb50fcd6cb4adefbcb42ee47cb3f492bcb3e53c3cb123d34caebcf1acad0e0fbcaa4d71aca80c593ca776932ca4fcd58ca46d7f1ca309b0fca28c181ca129e89ca0d47fbca053456c9d772a4c9d21138c9b7b6cac99b131fc99a5ca8c97bea9ac979bc5fc959e7b6c957ccedc94232b5c8e9e98ec8deccfcc882ef8cc874a251c871b4bbc869edc5c8666125c8594423c83e4005c80bf343c7c661a2c7b7c5bac7b49533c7b073f5c778d091c7782b83c754217ec7426057c6f1f69bc6d86eafc69ca27fc6882862c66b717cc63bd50bc6304c47c630403fc6192c73c611388cc5ff84e1c5f21c30c5f1c97bc5aefb8f
  | 6, 26 => 0xd540748ad4fdfd47d4c05e9ed46fa902d4563d67d4506b10d43dce1ed4304213d42f228fd421ddb7d4142b79d3e407bcd3a05d3bd39be04fd37bfb41d345578fd3395473d3225edfd2fafcb4d2d0abd8d2c443ecd28b4ad1d2418309d206d394d1ec08d2d1c152cfd15e8603d12fcce9d1148372d1040b95d0ea0eedd0aacc62d09f6e1fd088750ad029abb2cfed85a7cfa9126ecf815831cf3c9b38cf2569d9cf0cc0b7cedc23b3cea61717cea3ba82ce73fb75ce22f777ce0fc07bcde3034bcdbaeee8cdb442f2cdb02916cda9252bcd8487b6cd7a2a27cd2f1573cd1ff137cd0e3d8cccbdb43acca50714cc91a490cc7d1af6cc75cd80cc369ee4cc334abe
  | 6, 27 => 0xdd430eafdd40e54cdd252bbedd1711f1dd0fbf03dcd0bb3cdccce8b7dca949f0dc7f4948dc7f211bdc78dfbbdc6782cedc59314ddc272536dc0ba383dbbe1c0bdb996ea7db942984db36b795db35a380db2f53ccdb143513db039671da5416ecda48e8c3da37c9d6da210345da0bf0e2d9ef27aad9ea39d6d9d29713d9c1c278d9c0c7fdd98db59bd9014583d8fe25f2d8f2c638d8a21d5ad88d5d96d880b05dd8793256d8677eabd82b4a7dd81b5769d812c440d8080215d7d1bdbfd7aa4bf0d77a9627d74ef11dd723e865d723d1d7d70fdf8fd6f6d013d6f37394d6cebbd3d6ba4c02d6b569a7d67cb812d6322ca1d5fcdcbbd59e56b2d56f9778d55324be
  | 6, 28 => 0xe4dc3127e4d746b4e4ad8039e47d962ae46bd503e457b0c2e4400377e41b6b47e3f9c5ace3f608cce3ea3446e3d8124ae3b66ee1e3879866e36df3bae353f5c1e32e3876e2ed87dde2eab5d7e2cd4903e2bc5e72e2afa10ee2abe1e6e283b555e27b0ae1e24857d3e2457040e233a8a5e22d262ae1f2a759e1d9d1cee1ce3c1de19eff59e1989ce6e17511bbe166039ee0b31950e0b0ad2fe09294d7e064b24ee04963c5e028fadce01ff02de0181ecadff149c1dfe5d4c4dfaf5596dfa1222fdf89cc2cdf21b6b4df1a1a49df193160df16bac0df0d8f40debfc445deb8ef85dea3d84cde9d79fede90b991de5ffd3ade4e97a6de1989ddddc42252ddb66aa5
  | 6, 29 => 0xed4dca28ed2b0b2ded1b76d8ed0bc824ecfb0f57ecb7ca54eca8f5b0ec80f177ec363563ebe74499eb9e1ad9eb8c4ed5eb8c1123eb7a8daeeb664abceb5908fbeb2a23f2eaf121c0ea2870faea17b04ee9efddd1e9a72385e955c923e9555d99e92399f5e9222d5fe90d8daee8c90ef0e8bf700ae8b3c52fe8a14114e8721513e86165f1e84490d7e843906de829bc25e82868bae804840ae7fc7670e7dac94be7d45fbee7638330e74fa4ade7366989e71095b6e6ff3745e6fa121be6f3b73be687862fe67ca006e679094ee66053bae65498efe6542dbee5c1f8f9e5bf2a16e59a4bdce58fd5d1e5447128e537b5cee5284288e4fc8805e4e7283fe4de09df
  | 6, 30 => 0xf6806c3ff641f4f5f63f00ebf62f9867f6243629f60e9d1ef6081e7ff5ce6ebbf5a1df99f5851674f5214b0ff4cd7857f4b0dd9cf4aaabf7f4aa0e2ff49985baf46c3fb4f447eab8f409fbd6f3b1f3f9f39b5cfef370b377f344ee0ef3428a3df31c627bf308eab5f2f4eacef2e43772f2d30240f2c9116cf2c2977ef2a0011bf29ec97ef2990c24f26b4278f25acdc1f208a702f2089434f1cac614f1b844adf108ab95f0d84392f0d10cbaf0c334b4f0641644f04616b6f045a346f03989e2effabef3ef86f5d1ef86c8e3ef522887ef416a37ef245a5bef157d7eef146274ef13a82eee6380e4ee482fd7ee2167f6ee138399edebb732ede63768ed952c64
  | 6, 31 => 0xffd55692ff9a01d9ff9397f1ff4c626aff2976baff1c1c05ff06a372fee24133fed47da8fe9a8516fe41b788fe0ac46afdd2d838fdce8aa5fdbc0983fdae2d85fda395f5fd8e77c1fd88f8f3fd685e3afd18a6e5fce1b8e3fc368724fc02f918fbba2e3dfb82dc0cfb53ab65fb317900fb0367befac94b07fa9f327afa8e31bcfa52f568fa4327dffa328ed9f9f873fcf9f8183cf9f67c58f9c2ef72f9a7c4cff9a541c4f98ba92ff9878d4ff96f039cf9325897f8e7669af8d7cec0f8d61695f8bdf422f89941bdf86a8d81f8447545f83da9bff8122d21f769dd71f74999c6f6fc0bbff6d6c8baf6913c14
  | 7, 0 => 0x17b74e4d17919cb61700c59e16d3bafc16a7cc09168319a4160edf1215e1990c14c0a0a114bb94d1147e440d147a21d1146a44261419704e12bca856129ab5831231c29f11bafc9e115a8b5e113a76791137e093112ec5f510ac6f651082e40b0ff20cf30fd7ce110fa21c940f0a85bc0ef2837c0e4dee2b0e2361c90c3207be0bd00f4f0ba3426c0b7f044b0b14e3140b054ebf0ae4e73e0a596e4d0a200d4a0975e90a095022a3073fa10a073f358006a947f1069d9d16056f1f0404fa6d9d04e90f2c04e3ea0204715e160462e135043e05a503f0643903a901fd02e65fec02c7e1c60297582001e39d9301dfe0b30118105d0095b9cd0064e2c8002f4827
  | 7, 1 => 0x29c6fc5329b0a11129354f5d2924f5cb290c102128cf43bb28a3e228287632fc284bde85282ec36b26f4fcfd26b85e4826459a8e263b7ae225e713c92599745a2594fae8252f532324f9dce224f42f5c24ee891424cde724245399b12414ac97237dd52523496eb822df4d8122b5b2cd2284a55022519d4e221a9aa722163d202207d0b821da3c2021677a51210fff4e20c1bbc2207a6d261ff253b41fb710e01f53cc101f4831901f26c67e1ea7e76f1e8f19361e8abbaf1e74154f1e3063461de273a71dbf2e791da24e121d7d6fd81d134ea11d05f3ec1b5236211a21427719ecd0ff19b30317193d834c1929710d18df36c918bef31e181c66c017e0543f
  | 7, 2 => 0x3c3b1a483bc557db3b6bd4fa3b2204c23aa063f23a7dbf433a19c66339df800d393591f538d450d138c7e76238af98d738505e50384577a038423a81382ff8983813ed9637f0999937cfb53337cf471537b61383374bf4fe3738272e372daeab36f8386a3673c20a3640c80535c4726635536b763545db6c34dda909348e20d43434cfff33d5d38b3357f35b333cb642330b0db83276ea7c326f88ab3223799331f3ad7630e8066130984fe330548532300fb6172fe61d022fa0d4092f3d7c162f11aa292e1b0bab2e19b6e22e11824d2df834f12dd5e4112db0d2b52dada2082d86f0c22d71bd232c60eef42c1701f52bd75ff62b6d142c2a7a04d929e63bb2
  | 7, 3 => 0x4b9c124d4b9011cd4b5a26174b4480574b3334694b2d2a544b21a99d4a97a0934a8a4a334a43d3284a058ddf49c137dd4926b66b48c27d5d488bc708485e935b4819470e480db24247faa47247dc3ca447c2ddf347b0d43a47a37985470ecdb246fec8c246f8474e46da15bd46c5dd0646bcd2a7465ec40946591730464e6a7745cd56d445c4616d45ae248b453113c3441e71a943ef3e374310887542c2e9064258c7cf4255f82b421a2bfb4217fdc041ece8464197cdb1417d0e5d4167ad0c40c925684064a303401912e640166ce4400015073fae19fc3eed05893eca76ba3e41f98b3e155d7d3d1bc8603ce0858c3cdf47d43cd921923c9e943e3c4e2a8a
  | 7, 4 => 0x628e1f32613f827560d6c195603fd0125fede60e5fa683d25f165cf25f029dc15ed434e15e4e7aea5d2de73a5d0c7e285b96d7675b3ade7c5a3d40ba5a13531c5a06035559c808ea59af2fc2590c380558df3ab858ce695558c5a066585a2a155852a2d8580558f4578aac055767f304572f6f4b5675b68d55ff4fba55b553525573e7fe547db4535457235753e5082753b2767452c780f0528d690b5270d8745229d1e151e1ba9751cd376f51af4ea551274a7d5102dbdc50a8fdfc508168075000697a4fed327e4f91b4f54eb232304e5a8cf94e40162e4d6d7cb44d5f062e4d5415874d20604a4cfe92794cefaf374cdc0f7f4c82491d4c0633844bddeb9a
  | 7, 5 => 0x7780829476d0c1e376a905cb7677772d7635acb1755f448473f5012373d6807173c4e75773c1fec17395b6b073792aa2734290c772b363237243832571a6a4417185a7fb70e2b6a670dbeb20704735f06ffe82386f9a4d206f93c2616f2f7d756ec2778a6e4020fa6d8340c86d7b8cdc6d484f906cdc10756c7367036b8495886b78b4ba6b5d55aa6b36f6196b04525f6aeaffb16accd4e26ab49f896aa680f36a9131aa6a2102706a20e39e6a0822086a03c48169eca1bb69a3b2ce696f4e1b68a3fc9b689900546889673d688509b667b3bedf6625159d6618f65065d19414658fd573654da478650d7ee364de24d4643c9fe564283d6e6360d8f762cd2e29
  | 7, 6 => 0x874a584a868447dd8682d83b86691f188662b58b85fefde185fab09e85e6d6fa85c27500859d96c6858bd14e85893b748575445084eb872d84bc376684b1beab8428a1a983a64b1983a4ffc2834096fd833088ac82ceeec982771924823c15fd8236f38f8233ff668077f719803070bd7ff6a2d57fc0a3e67fbb8f217f8b9f887f666af67f54b74b7f042df97f020d067efaab3c7e749db47e64255d7dd684707d9776957d85c2ea7d6309e97d175aba7ccb306a7cc351b97cbde2f17c8d51b07c48d9da7c2538ca7c1000dc7ba061757b9632107b88ac747b59935b7b38ee6a7b182f727acc1eb87ab82e7a7aade3e4789e7b0c785e3a567838433a77eaa3cb
  | 7, 7 => 0x9500b1f1948be9ff94129d7193b55ce1936dfaa5935b415d931bfd9992fe5750925aa1b392255585920ea5c791d39d7891ae8ff091a46cd191807ce7915d347f9100688e90ff694490f916c990bda497909647579091e73c906c0573900a9c118f875f0b8f3a6c4f8eefc3af8ee781e68ee663538ecbd7548e5910f58e2e82d68dbdf8cf8db99b488da43b2d8d4a10308d3ee2228d389cbb8d0a84aa8ce6acb38cd12dab8cac4f718c7f1aa08bfbdd9a8b6995a68b3228d28a97396f8a71c43c8a593dff89f4a08989c128fc897ede1c8945ac3a8922ed3f8900c5c188db8b0388d6051288c8450e885e3a658859dcde8816d82988127aa287de143587cfd3d4
  | 7, 8 => 0xa5d99579a58b67cda56181dba53b648da4fda607a4f94880a4a14780a3f9c68da3f3bc78a3b74bbea3928d7aa324254aa26fa34ca241a4fda23757caa17e83eda0cfbfc5a0c15f01a0b0d0eba06a0ba9a059fd589fdc527e9f5f6f169f2b7f469ee5083b9ea9b9c49e578d549e2dbe589e1354f19dd2c8949dc1076d9dacc47b9d709db19ce503cd9c14133a9c13384c9b9ffdd59b8c0a079b0590289ad9e68b9a5e5fd59a3d99a19a21430a99bd15a699724e86994ead7699151b4b98dfa50a9812780897fd5969978aeae7977abe1e976ebc47974b8d77970499b296fce5c696ef813696dbefa196d9589b9653bc0d95d47bb295ce1225956a5a7b95522fc3
  | 7, 9 => 0xb63e8ff7b62da85bb59f078bb54a1540b51ae499b50f60a7b4aeed90b4265a72b29c2d66b275c1e6b192dc29b176d427b1514e89b0ea81d2b0cde9f1b08687b5b0513e29af07cceaaee94286ae7d00e3ae4e5323ae3e4430adf95653adf473f8ade71943adbb5be8ad7136f2ad444677ad412c15ad3be70cac7f5ec2ac790898ac4ee4a6ac3bf529ac2b3fc8ac10f692ac08012babee3e8eab16eba0aabb0592aab59f25aa98fa0faa621167a9f95003a9b1ca52a8ca05aea8c6e5fea8857aaaa86aafe8a862bd1da85dcbb9a85b9d7ea7db6d6fa7c0ae1ba778c454a768b603a715035ca6ff0d79a6ea9da8a671cd8ea65cb2a4a5fc713ea5f1ecc4a5f1b9ba
  | 7, 10 => 0xc8874e18c885a4f9c8496d2ac7b49533c722c4afc6c4bdccc6b0bde5c6796609c66f5ecac5ea2390c5b6b144c54b9becc4e227fac486e912c4828b8bc42913c2c3c143e6c39a1deec2f3dd45c2e1560dc28ba3fdc25f908bc235e03fc1c2ba89c158b17ac1009540c001fad0bfdd0efabfc90f13bfa3740bbf55d49cbf22da76bef0bc29bee00d07bea7f899be78817dbe16890ebe14369cbd603f2ebd3a3567bcd2d4d4bc5b1a16bc3b9256bbf8f310bbf87ea0bbce6b82bb969c62bb35131dbac15411ba68db5cba21ee6db9f6f76eb9f61632b9aeb3f6b9990009b92a88fcb8d108c9b8b47832b8a485f2b8714e6fb85171d7b8307591b7da88b1b7113bed
  | 7, 11 => 0xd81b496fd7d1bdbfd78df30ed775cce2d71f8aded71460e3d6f28fdcd6d828a2d69581d4d656c907d64c550ed5ddecded584d365d5731d33d55324bed509cd6ed4c05e9ed48503a5d483c0b8d466f399d45cc434d43c5e7cd41c3bccd407a009d3fcff7dd39be04fd38bef4ed37ec09ed3571d07d2d61e7ad25fdb2ad24d694dd17225bbd15fd15ad147f21dd0ea0eedd0cfaa91d0b135efd0771b12d076dd05d034bb2ecfe2396fcfde0b8ecedca012ce65c6cdce43ae61ce317d5acdf75e9dcd9233cdcd6d5593ccbb9347cc334abecc2be8edcc2086afcb98325dcb914436cb2f4a48cb28b545caeae6caca06b25cc9d81675c9a27d44c9413e94c8e9e98e
  | 7, 12 => 0xe9a6e87ee974286ae964e881e8bab8e2e8614119e7fc7670e7f71fe2e76e0466e72c0a9ce6afdadae6267365e5a19da1e59e6d1ae59a4bdce5789150e4de09dfe4c24696e480bfe6e41a242ee3dbf417e3dba162e398d376e3879866e30ed408e2d0f16ee2ba3832e2afa10ee2a82170e2457040e2142472e1d9d1cee1ca1e8ce19d3319e1989ce6e152886ee0d03624e0d00919e0cb2df4e0b7dd91e061856ae057fc0ce01d51f1e00acab9dfd170aadf89cc2cdeec8b08deb9eecfdea768b3de4fcd98dde49a94ddc42252ddad2fe6dd4816eadccce8b7dc7f4948dc6b91e6dbf71ad0db3dab48db240d4edb0a778cda38a0e1da210345d9c6cb2fd95ce76f
  | 7, 13 => 0xfba0428cfb2abd33fa9321d7fa81b775fa10fd1dfa02b6eef9f57b6af9aa4650f9208f7cf89941bdf83ada6cf821a1bdf80adb2cf7d411bdf7ab9a5ff7778d82f7430902f68bf541f533636df50dc04cf4b893baf4a423e9f49f418ef4858158f4668ff9f41c0488f3ea91f5f3e6b4a2f38dafeef3596f5ff32a4c71f2e7d52ef2c89847f293b9c6f21b9d94f20bb59ef1fe0360f1ad3564f165d328f1232c5af0e4d49bf0ba83bff0b563faf07522b8ef4e0924ef44657fef304840ef19a4d0ee94a449ee894606ee5637baee43714fee138399ed26731fecf6989eec747ceeec0614beebecc28aebccdb32eb9e1ad9eb7a8daeeb3f5f94eaa78c21e9bcda61
  | 7, 14 => 0xffdc7f40ffd55692ff9397f1fe9a8516fe85185bfe51f9f1fe09c814fe01f6b1fdce8aa5fd8afa16fd73a413fd03f230fc898e6bfc8751e5fc49d521fbadfa39
  | 8, 0 => 0x690b81846874221a67108e526438425e603fd0126001d5a75e4e7aea5a24f22f59af2fc2563a36375619d07f55fdc57d55da7180533d435d52c780f051bfab72505960924dcff4e94be20cd84b5b950a49c137dd47b0d43a470ecdb244bec81043c6f6a642de074342d860fb4167ad0c4133469f40c92568409f8ab44004728e400015073ff1a89f3f17a76a3bcc4b8e3b8c25f9380b1a5e34bd92e33263f9b830a6803d2f21b87a2cf45da32a311d8a28ef7f8a2358f6eb21da3c202108f1491dbf2e791d7d6fd81c3bd1d8186b8f5c17941e37168319a4131d3b54126f593f0f970d4b0d2e3d6609efeca509d69a710499b2c102c7e1c600f8abef002f4827
  | 8, 1 => 0xd028ed66ceb7c1d8ca62e07fc9d81675c9473f5dc6b0bde5c6457565c3753fb4bd4946fdbd15572dbc41653bbb969c62b535655eb275c1e6b19f34c8aff87daeaf8e44b8adf473f8ad7136f2acd99b96ab8e1314aabb0592a9536d8da91c00b9a7de7870a768b603a70cc526a6ea9da8a648124ca643b4c5a3ac4ce79e333c499cee05e09c4dfd449b0132a19aa7bad899f9d8c39972845b995ffd2396221b2195d47bb2956a5a7b9492ddb292514478917f8e97902d5b0c8ec5c3078d8425078cac4f718c29f8e18682d83b859d96c68402ce3782f7afae8077f7197dd7bdf577fd2b03764401fc7527cfcc73e927a1739f2b39719c4e5b705ab05b6d7b8cdc
  | 8, 2 => 0xfffdfc59ffb3f673ff22893efdf4a2a0fd73a413fbadfa39fb6d302afad240c7f9034c66f894e436f80adb2cf635b7f6f50962c5f3c7c4c5f26d989feeb98278ee9b0dd6ecc677f9ec604022ebe13684eb7c0bb4ea15c0d4e78c552be72b167be59e6d1ae183f5d5e0cb2df4db6b6f8adb240d4edabcacbbd9e2caf7d7dfee19d71460e3d69e5019d65b2656d3083581d304bc80
  | 9, 0 => 0xf9554771ee12c54dbc1d1430b749d50ab03b1c5fa0e187959311a7b362a89ff75d017f514ba676e2481af57146d957713ef2c93019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333ffff3333ffffffff0000ffff0000363636363636363600000000ffffffffffffffff00003333ff00ff00ff00ff00fafafafafafafafacccc3333cccc3333
  | 0, 1 => 0xcccccccc333333330000ffff0000ffffcccccccc00000000c9c9c9c9c9c9c9c900ff00ff00ff00ffffffffff00000000fafa0505fafa0505cccccccccccccccc
  | 0, 2 => 0xffffffff0000ffff3333ffff333333333333ffff3333cccc3333cccc3333cccc050505050505050500000000ccccccccffffffff33333333cccc0000c8c80000
  | 0, 3 => 0xcccc0000ccccccccffff0101ffff01013636fafa3636fafa3333333333333333fafa0000fefecccccccc0000cccc0000cccc00000000fffffafafafa05050505
  | 0, 4 => 0x3333ffff0000ffffc8c80000cccccccc0505fafa0505fafaffff3333ffff3333ff32ff32ff32ff32fbfbfbfbfbfbfbfb00000000ffffccccfffffffffafa0000
  | 0, 5 => 0xcccc00003333ffff000000000404ccccffffffff01010101fffffffffbfb3333ffff0000cccc0000fafafafafafa323233330000ffffcccccccc0000ffff3333
  | 0, 6 => 0xfefefefe00000000cccc0000cccc3333ffff00000000ccccffffcccc00000000fefefafafefefafac8c80000c8c80000fefe0000fefe0000ffffffff32323232
  | 0, 7 => 0xffff333333333333cccccccccccc0000ffff00000000ffffcccc0000fefe0000c9c90505c9c90505ff00ff00fb00fb00ffff0000fafa0000ffff3232ffff3232
  | 0, 8 => 0xfafafafa32323232ffffffff0101333300000000fefeccccfafafafafefefefe00000000c8c8c8c8ff00ff00ff003300ffff0000ffff0505ccccffff00003333
  | 0, 9 => 0xf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffff0000ffff3333cccc00000000ccccffff33333333ffff000000000505ffffffff00003333fffffffffffffbfbfbfb
  | 0, 10 => 0xcdcdcdcd00000000fafa0000fafa0000fefeccccfafa0000ffffffffffff3333ffff000000000000fefefefefefefefec8c8c8c8c8c8c8c833333333ffffffff
  | 0, 11 => 0xfbfbfffffbfbffff3232fafa3232fafa000000000000ccccfffffafafffffafaffffffff00000101fffffffffafafafafafafafa000000000000ffff0505ffff
  | 0, 12 => 0xcdcd0000cdcd000000000000cdcdcdcdff00fffaff00fffafffffffffefe0000cdcdcdcdccccccccffffccccffffcccc0101050501010505ffff3333ffff0000
  | 0, 13 => 0xffff0000ffffcccc00000000ffff000000000000333333333333000033330000000000000000ffffcdcdcccccdcdcccc33333333000000000101010101010101
  | 0, 14 => 0xffffffffffff0000fffffefefffffefeccccc8c8ccccc8c8ffffffff333300000000ffff0000fafafefe0000fafa0000ffffffffcccc0000ffffffffffffcccc
  | 0, 15 => 0xccccccccc8c8c8c800000505000005053232ffff3232ffff0000cccc0000cccc3333ffff0000ccccffffffffcccccccc0000ffff0000ccccfefe3232fefe3232
  | 1, 0 => 0xfafac8c8fafac8c8ccccccccc8c80000cdcdcdcdcdcdcdcd00000505050505050101ffff0101ffff0000ffff3333ffffcccc000000000000fffffffffefefefe
  | 1, 1 => 0x505000005050000cdcdcccc000000000000cdcd0000cdcdffff0000333300000000000005050505ffff0101ffff3333ffff0000ffff3737ffff0000fefe0000
  | 1, 2 => 0xffffffffc8c80000000000003333ffffc8c8ccccc8c8ccccccccccccffffccccfffffefe00000000ffffccccfefecccc0505ffff0505ffffffff0505ffff0505
  | 1, 3 => 0xccccffffccccfffffffffffffbfb0000fafafffffafaffff0000fafa0000fafa0000fefe0000fafafafa3232fafa3232cccccccc0000cccc0000cccc00000000
  | 1, 4 => 0x3232323232323232cdcd0101cdcd0101fefefafafafafafacccc0000cccc04043232fefe3232fefe00003333ffffffff0000ffff0000fefe0000fefe0000fefe
  | 1, 5 => 0xccccffff00000000ffff0000c8c80000fffffafafafafafafffffffffafa3232fafa0000ffffffff0404040404040404ffff3333cccc0000fefe0000cccc0000
  | 1, 6 => 0xfefefefefafafafafafac8c8fafa0000cccc0000cdcd050500cd00cd00cd00cdffffffff050505050505050500000000ffffffff01010000ffffccccffff0000
  | 1, 7 => 0xff04ff00ff04ff00ffff3333fbfb3333fefefefe323232323333ffff3232fafa3737373737373737ffff3232ffff0000ffff0000ffff0404fffffffffefecccc
  | 1, 8 => 0xfefefefe0000333333333333fefeccccfefeccccccccffffccccccccfafafafafafafefe00000000ccccfffffffffbfbfffffbfbfefefefecccccccc
  | 1, 9 => 0xfefe000000000000ffff333300000000ffff3333ffff3232fafafafafafa0000ffff0101ffff0505000000003737ffffccccfefeccccccccfffffefeffffcccc
  | 1, 10 => 0x505ffff00000000ff32ff00ff32ff00ffffffff0000fafa0000ffff000000000000ffff3737fffffafafafac8c8c8c8fffffffffffffafa0000333300003333
  | 1, 11 => 0xff00fffaff00ff00fffffafafefefafafafa0000c8c8000001010101ffffffff0000cccc0000ffff00000000cccc00000000fefe0000ccccffff0000ffff0101
  | 1, 12 => 0xfafafafacdcd0505cdcd05050404000004040000ccccccccfefefefeffffffff3232000032323232fefefefe33330000ffffffff3737ffff3737ffff
  | 1, 13 => 0x101010133333333ffff0000fffffffffefefefefafa00003737ffff00000000ff00ff00ff00ffccfffffafa0000000033330000333333333333000000000000
  | 1, 14 => 0xccccfefeccccfefe3333ffff3737ffff00ff000500ff00053333323233333232ffffcccccccccccc0000cccc0404ccccffff0000fbfb0000fefecccc00000000
  | 1, 15 => 0xcccc0000cdcd0000ff32fffaff32fffaffffffff0000ccccfbfb3333fbfb3333fafafefefafafefefbfbfbfb333333330000cccc0000c8c8010133330505ffff
  | 2, 0 => 0xff00ff00ff04ff04ffff3333fafa3232ffff3333ffff37370000000000003333ffffcccc333300000404cccc0404cccc32323232fffffffffefeffff00000000
  | 2, 1 => 0xffff0101ffffffffccccfafa0000fafafafac8c80000333333333333ffffffffffff33333232ff32ff32ff00ff00fefeccccccccccccfafafffffafafafa
  | 2, 2 => 0x3333333332323232ccccfefe00000000fffffefecccccccc0101ffff3333ffffff00ffc8ff00ffc8ffffffff3333ffff3333ffff000000000101ffff0505ffff
  | 2, 3 => 0xc8c80000c8c8cdcd0000cccc000000000000fffffefe0101333301013333cdcdcdcd01010101c8c80000ffffffff3333333333330000333333333737ffff
  | 2, 4 => 0xc8c8000000000000ffff000005050000ccccccccccccc8c8fefefefefefefafafffffafaffff00000000ffff0000c8c8fefefefefefe0000fefefefefefecccc
  | 2, 5 => 0xffffffff05050000ffffffffc8c8c8c8fbfbfafafbfbfafaffffc8c8ffffc8c80000000005050000fffffffffafaffffaaaaaaaaaaaaeeeefbfbfbfbfafafafa
  | 2, 6 => 0x505050505050000ffffffffccccffffffff050500000000cdcdcdcd05050505ccccccccccccffffffffc8c8c8c8c8c8ccccc8c8cccc00000505050504040404
  | 2, 7 => 0xc8c8fafac8c8fafa3333333337373737ffff0404ffff0404fafafafafbfbfbfbc8c8ffffc8c8ffffcccccccccdcdcdcdcccccccc040404040000000037373737
  | 2, 8 => 0xfffffefefffffafaccccffff0000ffffffffffff04040404ccccc8c8c8c8c8c8fafafafafffffafa323200003232000037370000373700000505040405050404
  | 2, 9 => 0xfafaffff0000ffff0101010105050505fbfbfbfb00000000ffff0000fffffafa00000000fafa000000000000333300000000fafa00000000fffffafaffffc8c8
  | 2, 10 => 0xfafafbfbfafafbfbfbfb0000fbfb0000fafafafafafafffffafa0000000000000000010100000101cccc0404cccc0404fefefafa0000000000000000fffffafa
  | 2, 11 => 0xfffffefefefefefe000033330000fffffefefafacccc000001010000010100000000000000000505fffffffffafac8c8ffffccccfafac8c8fffffafaccccc8c8
  | 2, 12 => 0xfffffffffefefafafefefffffefefffffffffffffffffefefafaffff00000000ffffffffccccc8c8c8c8c8c800000000ffffccccffffc8c8cccccdcdcccccdcd
  | 2, 13 => 0x4040404000005050000ffffffff0505ffff00000505000000000000fafafafa0000fafa323232320000000004040404000000000000040400000404
  | 2, 14 => 0xffffffffffffc8c80000000001010101ffffffff0000050533333737333337370000373700003737
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1004361a4010041019401060100e40b808021640081c161240500802154010041a1440101c261240880802104010041e0e4030081a0c4050180a0b405008120840180802074030080a0440180802004
  | 4, 0, 1 => 0x30081e134010043429408804340b4088080228408808022740100434264010201a25408808341340509046224010043421410008021f4050080214405018040c405078040c405008101d403008301c4
  | 4, 0, 2 => 0x1004342e4088080e13401804340b4018083413403060100b416818040c4010040e214030081a05405008121c405008340c416008021a415808020f4030041e0b4088184622408808541a40888c021a4
  | 4, 0, 3 => 0x50080236401024100441a808020841a00802004010040e124010cc64124100081208405004000b405008620c40500800134010040004405008180e418018462240d04c1612401004102f4088040e0b4
  | 4, 0, 4 => 0x5004280b408808021a405018180b405008281340100428044010047812405008382540100420124030081804405008103b4088e8021a405008340541c80830084050e046224030086e0c405024100b4
  | 4, 0, 5 => 0x100434454011103443401808021a4088086632408908021a4208083008408868260b4010041a00401004801a405008620541a00802144050080a0e400868162141f808023e41e808021c40106826214
  | 4, 0, 6 => 0x2580802084010043e4a401060101a41e808101342480802084240088e1a4050204a0b4030086e05423008021a40500802004010041e1a40086816124010204a04401024100d401068261240880802074
  | 4, 0, 7 => 0x26808020f401004104c41e804100b4
  | 5, 0, 0 => 0x5008ac0830a828c0020404d414022f820bca02040340e13505008021a2ea97068022b0214b6060100410a5a011641058503008ae1c09a8280401040a1414020495810a0601154020852a14c04010e281804522894141402008204ea110113c9c075
  | 5, 0, 1 => 0x5008026a0d284404010d1a541402289a01ca2d03008a45150119c101302281804010e199456020083438a0632804100d505008103230a88004010403945a060102026a060100438215310081a1a09a990a60200821414023186826a0a3100802145
  | 5, 0, 2 => 0x1154e4010429c404010d049404010d03824a3901004106b50880810130728284601040694e00a010040ea6f01004106e500028040904200802080d0494040106868daa1103008d813512008020806a808a4010d049440021995810a5301020266b5
  | 5, 0, 3 => 0x1004346e0929dc2202008694140218944d0a0a3b008ac7553a008021c072818460106871414061188810a1101088021a50509046010e28089e0f0d139448020087024a0200820e6045268080208022808021a098494c4020086842a20010c402085
  | 5, 0, 4 => 0x300810132528d0480200871404080684cf8a11010041a0e50509004010d28280408099cd4144d0102026a0a12008541c53d02804013da828044f001394f40200834f2a0200868a21251001804010e280802500e0394b4390116438a0a011e002085
  | 5, 0, 5 => 0x5008ac08422808021a3e011414020087106a0a01004388252e008021a0928e004010401144002008200ea110100434815010dc020803a8440c020e04d5000601164fea7a0500802105248089e082728447202008214045604034fca0a01004387d5
  | 5, 0, 6 => 0x5008020846a951180200821414020d04cf8a4101164108b505228040104281804011f049414890100410a7a44008020d5051d804870d281804010421941402009d4f8a0200868082150882804010d2880c402008694c4021b80434a0a0300844855
  | 5, 0, 7 => 0x10ccac0802282804014a81d4ee390100410a1115808021c538808108109a81804014a0495265c0115810a0a2e008102553b94c045228a96848022c871414920100420a5c010212204505240041c47a82804010807140c024702026a02008680e125
  | 5, 0, 8 => 0x500802990d28089e08261394400200820f8a02188041004537808021a0228086e01041f142e020082130a4b0113c104e5010cc103202284404010d1b549a0200834daa80030086e515100e4040809a8444802008214f4970100434a530100410965
  | 5, 0, 9 => 0x10dc020850297004552b0214141e0107026a1103008021a508818042a0e280c0c0200a7d52e020086838a030113c004e54f018040104282804310404d414654e82138a110308c021c501004100d4da828b8024d07149a022783c9ca710100410105
  | 5, 0, 10 => 0x4b808020808281804013604940c020083cdaa1101004d20e5380ac040106a828040104291414020082146a7a01034341351601804010e2818040809a8941402008581ca030113c9c075010041007022a4c040104069414020082142a024e8201a9c5
  | 5, 0, 11 => 0x5609004010e281804ab0404d48202008201aa0a11804100e5030090aaa0228295202008214b4022c820e6a0a012a00208501004100e092818042206a9d41402291440ea02008341c6d505090042253a828040153021414025295810a0a010200e135
  | 5, 0, 12 => 0x1c8081013022808aa010406955c02008201aa0a568081091505008021a36a878040104035404080d14026a022783c9c0e501034341c09a81804013f84941406010200aa0a15808021c505018045202a8080208409ad4140632a7410a0a0129410325
  | 5, 0, 13 => 0x2804010a2028040104821468021880410ab30102034b253b8fc04010e280802083e01140c020087024ab1030080208558008e401042828044f270554405c0115838a0257820260e5000280c020620089e0d27051404310082024a6f0100434125
  | 5, 0, 14 => 0x18018041c09aae014020086940c025bad810a0a0100410b550100410a002280802940d011404010401c24a0a0300410b450b8089e4e0b28280452289f1414022b020fca5408808021a5101e804010d29e8043700869414020404cf8a0a03008541c5
  | 5, 0, 15 => 0x3008a40d5da88004010d071404370086838a0a01148a2a0512008101302280004010d08506802008200ea110100434a7505008101350280c140200869414ba0100438a0a0100438795030086e513428297202008214c4020086824a5c0115810865
  | 5, 1, 0 => 0x10cc021a092829100200871422020d07026a020081cf80450113c10192728280cbf00821414be0100410a06012f4021c508818042253a84404012c869414020082178a5a010c4b20853894c04010e28086e010420d52e2b0100410a0a1200802075
  | 5, 1, 1 => 0x2d18804590d282982024d02140c0229164fea7746008021c5013006e010d2828041a098494b4022c8200ea5c0115838045050080e133e280802083e049404010421834a031200802085088180401042880040104041460240100410a110500802075
  | 5, 1, 2 => 0x44041a09a008b2080d22d4040104034b0a5405008021a53d0081a13072828040162069414652b0201ca3401004107c50300810133328ac04080684d460061180438a0a01004109b50501804c304281804010430952602008201ca060102026215
  | 5, 1, 3 => 0x10343813072a4c0c02008714eeae0100410a0a01005920e503008a26802282804014c81d4f40a0106826a11010053e0e50501804bb342a4c043100821414c80100434a060100410c7505008021a632828049d04271406060100434a2001314021a5
  | 5, 1, 4 => 0x3d0280401142b2c040104035558060100438a0a01020fa13508818040103a8288202008214b4022c820f8a0a01004ce1c501004108302280802084101140455008201ca0a0300844a7501004341c022988a602008f940c020082194a0204140260e5
  | 5, 1, 5 => 0x32804100d0728299a02008214c4020081c08a0a01148a2835052b80401042a4cc40200869472020083438a060106826125050780401042828040809a0d414020404d04ab301021640e505008341c09a81804013a8494b4390133010a0200a7c1a7c5
  | 5, 1, 6 => 0x8818040d09a828c4020384d4ee023900410a0601154021c52a338040104280802081e011414020089c38a06010048008512008020d362880560200821456021b80410a060114038135050089e4e0a2a400408478114e8060107026a020082020045
  | 5, 1, 7 => 0x4001804d206ab44a60266021414020081cdaa026280434045688e40459042808021a68011414026006826ab30300838b25050180401062828c0020e04d4f4020086824a0a56808ac1c50519402080d29e8480200835414020404026a640133c02085
  | 5, 1, 8 => 0x12008020d0e29d0480200821404012b06824a0a03358021c505018040100282804c50d04d414023900410a0a0106826d053d0d004010d29040408098115aa0200821a8a02278689c21505008020869a88004010e03945a060107026a021b804380e5
  | 5, 1, 9 => 0x3780802086d2a5c04080d04d46006010894ea4d0100438045010dc62010e2828040104365404010d0c824a0a01021227e508808381307282846010d071414d80100410a020086838125120080208282880a60200871404086b84c1ca020095c101a5
  | 5, 1, 10 => 0x1164100e45a80c0c020082140002008682480a01005880e5088e404010e2808021a093694a602008210ca7701004105851c80802082529e80c0200a194225c0115810a5a08808021a51a008021a0e2828047800871414061188838a02008210c0e5
  | 5, 1, 11 => 0x3008020822a8297e0104069414380107026a0a15808101350300802860e2808ce080684d440880100410a0a3b00862515440086e0104280802080d3714222401004d8a621a0080207505008021c6da81804440410d470020087008a0a12008023e5
  | 5, 1, 12 => 0x1a008021a6828440c023484d422022900434a0a6f804100e50308c02080229dca6020e04d42202278a09ca0005008102540537804dd04280802070204942202279384ea0a01004388d5050ac045228a96804590d0714a88c0100438a0a0100410585
  | 5, 1, 13 => 0x3008020871284448020087140401043841ca1101004341350300810130929c422020086942202008681ca771c808021c5030081a1336a8280433043814044f0d13852a0601164388b501004100d39a84404010406949a02008201aa700100434045
  | 5, 1, 14 => 0x1c008020806a80802083c8114140200a7cf8a0200869ce1250532c040104282804e6043954a602008f838a7a010040e0450300802e409280862010e011422530100434a1101004345157181804010e29c014020d04d4b4022c82020a0601148a2125
  | 5, 1, 15 => 0x51953a080728280408099e54560200834daa0222004341250897004010d29e814020384d414390100438a9e03008021c501004101a63a82804310e04d422600100410a390100410d45030098a01432808020d0d1f14680601148a2a0a26808021a5
  | 5, 2, 0 => 0x158089e0f2728440c02008f94b8020403522a020082034ca5010040e1c02288004080d04d404370406826a0200b115e0e503008020807a8280c02048214142401004d8a0a01005d20e503008021c70a8287023008714220601005d0a2b0100410125
  | 5, 2, 1 => 0x10ccac0806a9c4720200821404012b8201ca5a0300830085050080e1c09a80802080d3b142202008680ea4808808021a52301804010428280ceb008215a2ea0115810a001e8080208444008020802282804220d29d404521b868a2a712980810135
  | 5, 2, 2 => 0x3009da010428449a020082142e0200871a8a2056808ac085010c4020806a8086608068c94a60200820baa0a03194021c505220045228a82846010e039414a90100438a0a012a0021c505220040809a808021c070494140200b10f8a48030088e085
  | 5, 2, 3 => 0x500802630d2808029f579f14000a030080a80200821b80e5088e0040104280802080681d4044f2701c42a971c8080208501004387c02281804012b8714eece0100438a0a0100434ef5380d004010d29d00c02008215dc020082094a3401004380e5
  | 5, 2, 4 => 0x5008a41a5da8440c02009b140c024283554a9303008a451503008a4d206a96804590e039526060102026a020099c100450500802000d28280c010e2d1414022b070fca2d03008020850500838133e28b43c02008214c4020083434a5c013c0ac085
  | 5, 2, 5 => 0x802070920297c0200871404010403984a39010201a1350100410996a28440c02009fd4146500820f8a7701005021c503008021c6e2890041c09811422f10100410a1101004100e50500812083f2808a41a288114043100821b8a02390041a1c5
  | 5, 2, 6 => 0x1809004010e281804550404d414f3010040ea0a1c00844a753d0ac040d09a9c0a602008f9422021880410a0601004104a5013c002080d280802af040694040104034f8a0301004101a505008020839a8c00401040694140200821e4a0a2680802085
  | 5, 2, 7 => 0x113c102f272808a4372883942202008200ea2001020260e5010dc101307281804010e3094b4880116410a060100410f850500802f73e282982024d0714140200821eca02008201aa050501802087aa80802080731d422060100438a0a1200802f45
  | 5, 2, 8 => 0x113c004e0229e8b8022b03540c02008718ea0a013e8021a50500802087ca808101a09849414024e87138a20298081013501004108608289004080684d422020081c1ca1131008021a5010c4020863a828046a0d04d414020086842a0a010894e0e5
  | 5, 2, 9 => 0x501804010a282804332b0215fa0a0100434a0a013f0021a5010041a073e28800c020e04d4142401004eaa06010dc381351a008101a09a808a43718945414f10100410a24010043404505009f6084e2880720200821472021b80410a021b8c410135
  | 5, 2, 10 => 0x533404010e284414020d04d414ae0100438a9701004108150507804010e28440401041f14b8022b020a0a0a37808021a50880866010d2970045606871422020086808a0a0100410ff5050086608192829fc0104069414410100438a0a1200834135
  | 5, 2, 11 => 0x30081a5134281804010d82141402292ec1ca0a030098813503008021c80aa0014026906940500008201ca201200802085120086e010429519c0200871414020404d1aa0601004342150881804017a29d04802009b1414020082000a06010210c135
  | 5, 2, 12 => 0x5008a4315da808620809811414020086a04a0a011c8021c503009980845a808020806a0d404010403504a02008203450503008029f092808020d0d0714e8020082034a1112008101353b8e4040809a81804180422d4b4026602034a02291441c045
  | 5, 2, 13 => 0x8808021a09298804010681d4220601004eaa1112008020d55c08004010d2809e0010403946802278009ca02290c4a2045018080208072c0c0c02008214044f2701c24a2401004a01c510008ac083f294c04081f04d46002008201ca7412008021c5
  | 5, 2, 14 => 0x10200e13022844b8022b071415050100410a0a010053e7954bab80401042844040123869414020086a08a2d01004101a5050e4045228a8440c020d04d46a02278209ca90010201a8f52e008ac0825280802080684147202008207ca0a1c80810135
  | 5, 2, 15 => 0x15808021c022808020d0d341414028480434a06328041004503009e0010e2818040157871406060100438a0a01420109c53100834130228c00c0200871414068380410a0a830080208508808021a36282804010d1ed404f01880410a5a030088e1c5
  | 5, 3, 0 => 0x5240049d042c2c0c02008214142b0107026a0200820b0d45103b80401042808021a021b5448020082008a0a012a01013501020260e092828044f1b139414020082140a7a08808021a53d134040106a82804014a069404c50083434a0a03428021c5
  | 5, 3, 1 => 0x3008a40d28a82848022914540c230087008a1101004ac1a52980802088628280401621e54040104069aea0a01068266d50198804010d282848020404d404010406894a3401020260e50b80810136a29dc04010d0494140200870b0a200100410815
  | 5, 3, 2 => 0x3008020810ac38720200821414061194438a341c8080208505008022836a8280401039f140456041f808a3d01004106b505018461c09a80810133e01140c020e04c24a1101004343251c8080208092950a602008214b4028682034a1101004341c5
  | 5, 3, 3 => 0x300810136e2bf414020081d4145c0102410a5a01330100e508890040134a828ca010e039414021982122a02390201a135010055e083e29c4c40200a05422600100438a0008808021a41c008020d0e2818040104199468060107026a7a03008020f5
  | 5, 3, 4 => 0x38008020d0d2829fc010401d4b8025595810a0a0100434145010041050072808020d0e0394e802008201ca0601148a2dc50f0086e010428184601040354f402188041aa0a1208c0208505008020887a98868020d04d448020082024a770102102135
  | 5, 3, 5 => 0x5018040c34282a2601040394041a0981024a7701004101052401804470e28280401041f5468240100410a0a31008663250100410814b2829bc022b021624020082222a0a03008a268505090042a0428283c02289a1414065f82026a02008201b105
  | 5, 3, 6 => 0x1004101a5128b4040104039414620100400a0a01004111453d008020d03a8000c020083d0220601148a2a02188041050503008021a0929dc7a0200821404310083438a0a01004108350500802084129680c0266071422060102026a0a49008021a5
  | 5, 3, 7 => 0x168086201042828c00200871404010681c38a74010041007503008020814a96848022c821404015582034a7a010682604510008e40104282804010404141462010040ea1101004d80e501274109c0228280401041ed4e8060100438a02008201a795
  | 5, 3, 8 => 0x31008021a28282804850d2a951002008201aa0a01149a41a50545404010d284518020086940c02290dd76a0a010043479503008101363a82804c000869422380100438a0a1f808021a5088ac040104280802080394141406010204aa0a01004103c5
  | 5, 3, 9 => 0x5104040809a878040104011414023387026a7a010041a7c501068381302280802086b839404010403894a0200c58100e5050098a010d294c04010e1ad4140200869a0a41010041004505008a4563aa81804225381145a060100438a0601148a2c75
  | 5, 3, 10 => 0x509004018ca8280401039ed4141e0102026a0601004111850001804180420440c021502152e020082034a0227938280452980802082528440c0200c5d41401043d41ca1178808021c5570080208022ae00c0200a1942202008701ca110308c02085
  | 5, 3, 11 => 0x5018045206281804010e35d4400200820b0a11010c4021c50100410503e281804010e129458060100410a0200834387c505008021c39a8c004010d0714144d0100438a0a57008a451501004101a8d28283c0229145414ae0102026a0a011490e1a5
  | 5, 3, 12 => 0xc04010d20280c231129d41406010042ca11010040e1c505018040c28a828040104051414380100438aac120080208501004ce0806a82a2601041f142202278689ca060102202135030f404010428280c0204031414020086a38a060100636085
  | 5, 3, 13 => 0x1004341221a80c04010d3414ee3f0100410a0a2e008389150500802070929e81402198c94e20200a0438a5c010dcac0852d3a8045604282804011f1f1404570406826a2401034381351e8089e4e0e282804720404d40c02292ec08a022903434515
  | 5, 3, 14 => 0x10043e1a09281804b76602161c060100410a6215808020d50500866560e2828051e0404d40011010040e802008201ca2501004101a10a8280401044414e00a0100434a0a78808021c501315e0010d288072020087140c02008223aa3f0113c7c4e5
  | 5, 3, 15 => 0x1c808020843284404010e1f14140200820f2a0200aac100e51580810130228280401140694f40a010040ea06013c010135030095e0809a828043100871406060102026a0001068261240881804018ca82804c40983941402198c838a340113c9c145
  | 5, 4, 0 => 0x30097a010429e8040106a09414020d144d0a0227900344e503008880873a828040809961414bf0406826a060100438a25050090aaa072880040104069404014f83824a5a20808b20850500802070a28440c0200a05414f30106826a0200820b0045
  | 5, 4, 1 => 0x3008020817282804fb0447d40c0200aac38a24010041a1a50522004010429e8040157839422020406826a06010040e12501070260e022828480200a7d460380100438a0227834004e50500802070e28e404590422d440240100438a24010dc021c5
  | 5, 4, 2 => 0x4b94c04010428c004010e039472020087008a0a01480021a508808020d0d282804010d2554ee8c0100410afd01004109850100434500e2808029f3e0114000a010040087401004341c531008021a51284448020e04d52e02008201ca0a01004d87c5
  | 5, 4, 3 => 0x580e4040104282848023604d414020081da0a9703008021c505194101307282872020e04d44802009b008a97010cc1032505009800103a82804010034145a0601144d0a65008201c045010055e1c072828049f099f140602008701cb0303008021c5
  | 5, 4, 4 => 0x7e80802086a2c2c0c02008714eead0115810a53014840208512008021c022a5cc40200869414020087140a022b820260e54b808020803a80c044f0d13940452069441ca0a83008021c5030080218042bcc68020086941402628040ea0a01004387c5
  | 5, 4, 5 => 0xc020414026a0601034381353a018040809a970045604049414240107026a0a010041122501148620d28a8800401043514b4020086824a1112008021a501004100e10a8440c0200a7d4140229068a2a02188201a135
  | 6, 0, 0 => 0x113c3e1a2704984802008201a1c6050180524008218f40a03008029f60548c04010403980006011540208501004100d0d04d92e0a0300802086001e85602008354e202008201a1a601004100d0d0398c42b0113c1a4e61014c04012b021800110113c9c0752a0440c02008718044f041381ca26
  | 6, 0, 1 => 0x1004100e02049814024e804ac086000295a022b021414060114810bb60300802085d8118b40a0100410586052c00c020404d80401040343451608818044f27465814060107026aa62d48c0c02008218143901004101060501a4c020082180c0229020260463d018040106869814060100411256
  | 6, 0, 2 => 0x50080208039798400601004ac1c60881804010e29d8220227938387c60300810130701181402278209c79668818040104011814020082035276002cc0c02042c94ee06010201a1360501804010401d8900a030080208603008a408288118600a03008021c6050089e280d1398f40a0113c9c076
  | 6, 0, 3 => 0x509004010401181406010053e1c601004101a0239d80c020414426046030081013021b98044f4f9381c126310d00c020087180c0200b9010046050093a010e0399a2ea03008020860500802084e1f18002001004100e5000086e010403941402279380e14608818044f4093981406014a0021c6
  | 6, 0, 4 => 0x50089e4e038718000200820341250500802c404039814027d804100e600080a602008214002401004100d53d0089e0d272098152303008021c60300802080d14180c0200834341c6030086601040358142401004341c62e00802080686980c022793838a26688280c020404d8220601004b21c6
  | 6, 0, 5 => 0x5018045206945814f301004101a6030080256042198b80601020260460300802af04039800021b8c402085120089e0d0d1398f40227abc9c0e603008021c020499660601020260460300802081f03580c02279380e12605018044f044a58f402008201c046030e4040104011814240113d3e4e6
  | 6, 0, 6 => 0x28044f001394e802278689c1c6310089e1a27289814061c808101360501804570404d8002003008021c5000180437008714003401004101a503008020806aa981402008203468605018052100821804010403434076050089e4e361f18220a01004341c62d028b8022b02181402008201c7e6
  | 6, 0, 7 => 0x400280401040398140200b48100e6088089e0d0d139804012b0201c0460300802084781181406010881068603008021c360118ee8c0113c104e6000284802008694b40a1c808021c67e8089e082726182e02008201c046050080208538398044f0d138a01c60113d3e4e3e0118f40a01020260e6
  | 6, 0, 8 => 0x5018041c3604d8f4060100438046089880c020082181402278009cd06000440c020e04d41406011a8101360b8280408098398044f57938380e605008021a0e1a58140601004102162a0280c02008718060227938380e681818044f2707180401040701c0463b9e81402008698ee5a01004101a6
  | 6, 0, 9 => 0x180401042194222401004101c605008101c098398f40a1c80802086000441402008694ee0601004108b60501804010e1f981406013e802086010053eaf040399000a03008027f605008ac0809839a540a03008020860501804014fb418b402008201a0e63b8800c02008218480227938d8046
  | 6, 0, 10 => 0x798d0044f0d13985a0601004106860500862012c8218140211004341c6400280431008218ec0601004100d600168045904069414530115810136120180401040118140227938387c6320280c02008218f40a0300838136050089e4e03b4180c0200820086b6050e40401041fd814060100410a06
  | 6, 0, 11 => 0x50180408099ada580601004100d6050080208590399fa0a0300802086400280c020087181406013f002086001dca6020404d4140200a7c107c60501804016907180c020095838046030080285040118144101004108b60517004522b0218b80200958100463b82804010d0718140601004112b6
  | 6, 0, 12 => 0x88180401040118140601158381360501804010422d8b406010041a1c6052487202008218143901004101c62d0284802008718145c01158100e605008029f071f18145c03008108f60001804590422d4400a0300802086050900c020404d8143901004ac08605008020d0e0398140200a1c100e6
  | 6, 0, 13 => 0x8818044f4f93980452008201a0e60500802590401d8f40a15808021c67e8089e0827351814020082034d4605170a6022b02180c02008201a6c6000280452288394142401004106c6120089e4e0e01180011120080208505008021a408718146f03008020860881804010d071800771c80802085
  | 6, 0, 14 => 0x50089e082709d8e80a03008021c601004100d0983981406010050e1c60501804010e2c98f40a01004346d63d0284802008218f40601148020d60518804012c8698140601004341260014c0401040f9422240113c344e6000086201040114044f041381c216050180401039f18220a0300810136
  | 6, 0, 15 => 0x280452189455000a03009a408605008a401040698f406010041a136689680c022c8218000a1c80802085050089e08141398f406010041a0e605009f601041f18145c03008ac1c6030ac0401040358000a010c410135052b40c020404d8a8530113c9c1c63b94c04010406980c0200820fe0d6
  | 6, 1, 0 => 0x500802080d0398142401148021c6480180408098118142401004ac08605018052d008218140284004100e63d0180401069458140200bdc100e60b81804010403580c020082008c760114862010403581402278689c5d63880802080d2058140601020d2136000440c02008694040104034a20e6
  | 6, 1, 1 => 0x500802080d3958140200820346e605188040143869804010403808e760018804010d0114140229004345163d0280c020086980c0227938382160509004010407180c02290041050603008a40106871814620113c9c146970180401040118140601148440860300844010401180002008200e045
  | 6, 1, 2 => 0x3008020d0e04da5c0a0300810136030080208280398b4061c808b20860501804220404d82202278689c696050180401044098000a010200e1350509004010e04d80c0200834380e60300810130222d8140219958101a60509004010e0398b802008201a0e6158089e0d2707180c02008201a326
  | 6, 1, 3 => 0x3008020d288718044f040689c126050900401288718140219820343263b8280c02291458000a31008341350113c1a1a271b58140200964107c60002804a80082144802278201a4e60000802080704965c0a03008a45161801804010e29da5e0a03008020863d1700c020083580c0200820a0136
  | 6, 1, 4 => 0x388089e1a270498044f0d1381c126053cc040104039822060100410126598280401040698000a15808021c52d0280401041cd970200300802086030080208289418000a0319402085050086201040698142429808021c605018040809cc181402602a00208638028044f2701d8de02278209c6e6
  | 6, 1, 5 => 0xd00401040394140200820d00e6120089e4e0e049814ad01004ac0860501804010d07189a02278209c04631008020806869800170100410d45050180433008218149001004107e60882804010e039814060100410966310089e1a2708585a06011480208605018045f008218145c01004101a6
  | 6, 1, 6 => 0x4b8280401040698044f27140380e6050080208072618044f0d138dc1263b844044f0d139814060100411316088180401238218b41103008021c63a0089e4e0e0398140601004110460002804010d1b54140601021021360501804010420d8140601004108260518804014f8398000a1200802085
  | 6, 1, 7 => 0x31018040809811868240113c9c1c63b9680401040398ee0a1580802086088180401041b182202278349c0e605018040199821814240113c344e63d028044f271ed8140601004103e6054c80c02008218b80601004105062e01804010687180c020087008e763d0089e0d271e58145c12008021c6
  | 6, 1, 8 => 0x501804014a0218220227869024e6052400c020423d80c029a0201a13605018040104041814021880410686030098a010403580c02008201ad06051880c020081d814240100410d06000280c230087142e0601004106b605008021c348398000200820f80450001804010e04940c020082138046
  | 6, 1, 9 => 0xd00c02008714000a01158107e50113c344e020858220a0113c344e6030080208021b5814060100438686051800c02008718000a01020267c5050180401044e18140601004113760113c344e3e011814f303008021c69b028040104039814022793838826054d40c020404d8f4110300802086
  | 6, 1, 10 => 0x50080208071cd814060100411396050180408099b58b4201c80802086381dc1402008698066203008020863b82804010e0398a88c0113c104e60300802cc0403580c02278f89c1260500844010e0398ee0601004101260016804590403956006012dc02086010cc0208068698140601300021a6
  | 6, 1, 11 => 0x88ac044f2707180c0227a509c126088180401040718140200822760e6050080256042058140601314021a601004100d071f18220601148021c60501804019d021814060100434d060881804012b02180401040f81a1a60113c344e038498ee5a03008021c605008100d0d04d8000239004100d5
  | 6, 1, 12 => 0x2d0280431008218152c0300802086088089e1a271b589a02278349c6d64b818040104069822240113c104e6298089e08272598140601004113e610028b8022b0218153d03008101360881804010e04d800621a008021a5050080208408c98220601004380e605018053c00821814760300802086
  | 6, 1, 13 => 0x401e81402008698142b01004106d6050089e990d13981402008681c7c63d0280401690698de02278689c0463b8180401041fd80c020404d540463b94c04520082182e02278209c98608818a602008718005a03008b21c5088180401288718140204244260e60500802080d1f180c022a804100d6
  | 6, 1, 14 => 0x300802590422d80c0200a7c10046890280c02008218225c03008021c605008021c072718049d008201c0463b94c04010404d90006010dc020863b85c0c02008218ee5301004100e6000440c020082141402008227e0e605008101a09a3d8000200868081250509004010e1f18b40200964101a6
  | 6, 1, 15 => 0x113c104e038118140601004107f62d028c402008698c4340300810136030080208069d5814024e820260e6052400401040698140601148027f638828040104039814060100438d462d02804010401d814020082034e063b94c040104145822060113c344e605008021a0e29d806060113d3e4e6
  | 6, 2, 0 => 0x1e804010d01140c0204034341361002804010406981402008201c6e6050086e01040698e00601004100d60500802083e2618140229004a20e60501804220e29d8143803008021c62d1c40c0200821814060127c101360500802590d0718145c31008ac0860501856020082181402279382c0e6
  | 6, 2, 1 => 0x2d0280c02690218140601004114163b818a6020087180c0227938d8126030089e0f271b58ee5c29808020860500802080d22d82e0a0300802086012dce401040358220227938d20e6050090a080d04d8000a01274109c5380ac044f069398140601004114060548c0c020404d8901103008021c6
  | 6, 2, 2 => 0x113c1081271ad814060150c02086598280401040398149203008020860500862010404d8007a0500834135101700c022b0218b439010041004605008620104039814a90113c104e6030081013020498044f041381c126050180452008718140601004394260113c1a4e071b5800060100410c75
  | 6, 2, 3 => 0x8021a0e0114b40a1c808101360514c04310082180006011486e5153d0080208068698e00a03008021a6050086201041458e20a03008021c6000800c020404d40006010dc101353100802080683981402290c402516051700401040398142b0113c9c1c605170049d0403981402008680e7c6
  | 6, 2, 4 => 0x51880452008698005c01158100d52d0280401041f180c0200820fc046378089e1a2704980c02008201a916050180401288718000a2080802085051700456040118140229004100760501804010e1b981402278689c6d63d02804014f8398f46203008020d6050180401045118000a0300844a75
  | 6, 2, 5 => 0x1004ac080686981406010c4021c63b8fc044f2707180c02008214e046000283c02008214044f04138f8046030089e4e0e04981402008200e136051700431008218f4060102026046050180401043698e20a01004100760500802080383981402008201d1f600028041a0e04d4145c75008ac086
  | 6, 2, 6 => 0x300802d204011822064600802086051884802008718140200820a207601004100d0d0718140601004107960518804010d04d8140601020267e6598280c02008718143f03008020863b80802080d0118e20a31008021a60518804010d0398f40a0300802076053044802008218000a5700802085
  | 6, 2, 7 => 0x3b82804080d04d8146229808021a61001804010406980c021b804101a62a044044f0d1398140200821a87c60518804010d145804010403434326310180401041418140200a7c380e60514c04010401d900060100410046050180485042a98c406010041a1c6050180452690218000a0113c9c145
  | 6, 2, 8 => 0x240280c02008719000a03008a45163b818040809ac98145c010041007605008100d098398c402278689c12603008101c098119000a0300810136030093a010403581406013140208603008ac08098118e20629808020860113d281a27011814060100410d060113c104e03849a8a0a0300810136
  | 6, 2, 9 => 0x501804bb0e04d814020406902136000089e1a270855a20a1c8080208605008a401041f186802278209c076050191002008218145c31008021a601828044f0d1398140200820349660300802080210d8b406010201a13605008be01040698140227938387963d0ac04010401181406010040e1c6
  | 6, 2, 10 => 0x500802081f0698000a011c8020850501804524382180c0200a1c100463894c044f270718f40a1580810136053780c020082181424010043804605090044f2701d81402008201d496055200c02008218ee06012dc02086053a8040104069a8e0601004100d6030080346040358400601004104a6
  | 6, 2, 11 => 0x280c02292ed41462010043407640028560200821814020082034aa6050ac0401690218140200958107e6050180401043d18600601004101c6050080208099f180c0278004ac0860009004010687140c021b80410686051880c02008f98b8060115810046051d8b8022b021814380100438a76
  | 6, 2, 12 => 0x300802080252d806240113c104e608818044f041398220a0113c9c076050180401045298140601004111c60514c0401041f18000601148a204595028040104039814020404d1e0e60113c9c073e01181402008203410605018040d0e04d8140200820a27c605008a401042818b40200964100e6
  | 6, 2, 13 => 0x7e82804010403980030030080208503008020806aed814064600802086030089e08273098140601004387c6052400401040398145c01004107c603008a4080684d8ee8c0113c9c1c60501804440082181402008714e0e601004100e021ad8044f04138f812605008020807281814060115402086
  | 6, 2, 14 => 0x3008100d098398a80a0113c344e63d028b8022b0218400a01004100e60880802080d071814021b804100e6688180401040358140227b10344e61a0089e08271f18145c030090e0862d1e814020086980c02290201a5160000c0c02008214000001004341240500802590e0398000a01005880e5
  | 6, 2, 15 => 0x3008100d2884d814060114802756055300c020082181406013e8021c632028043100821806060113c344e600029e602008694147601004101a62d0800c02008218149029808020860500802080722d8140601070268f6050090a08098398b40601004b21c6089880c02008718002b0100410045
  | 6, 3, 0 => 0x1201804010e01180c0262bc002086000280401041615a20a03009980860500802080d0498152c01004101a60300802080910d806060100410d060002856020404d4140601534021c6050180401041d58142401004100d6050080208039f18140601004ce086050089e1a273198140200820f91f6
  | 6, 3, 1 => 0x3114c044f1f13996606010201a1363b988a602008218f402008201a0e60517004560407181406013f0021c6030e4040104035814060114834516050096e72008218149003008021c62d02804010d071814021b8c402086050089e992701d8e00a0300802086088089e9f27039804b7008201a1a6
  | 6, 3, 2 => 0x8818044f2701d8140601004388b60501804850e04d8146203008026c60113c104e410118140200820346c6100280c020087181406010dc021c6050d00401040698044f0d13838046000440401040694142403008381362e01804080684d80c0200964107f60300810130239d80002008701c045
  | 6, 3, 3 => 0x5018054f008218142401004386c61a0180401438218f40a01148021a6051880401040398001112008021c50b8080208068398000a01070260e50113d3e0d271f18f40a0113c504e6030080208340118f40615808020d603008020806d3980006010202612589028040104069822060100438046
  | 6, 3, 4 => 0x1004100d0e0398142b01004101a6088280c020e04d8140200820fe1a6052b40c022b0218400601148020863b808020807011814f303008101362d028040104041804012b0201a0e603008020806a3d8f40a01004101a6401680c022c82180c0200834386c63a0180401041b1814024e804109c6
  | 6, 3, 5 => 0x300802080254184802278349c6c63d0180401068718140601148a2686052b47202008218f40a12008021c60002804014f9f14f40a0100434136000d00c020404d4f40601004ac0d63d1c41402008698f40a01004340e6310089e4e038118140601020266862d1c40401040699000a4400802086
  | 6, 3, 6 => 0x3008a437009459aa0a03008020860500aa201040698000a1c808021c5051880431008218a8ce0113c104e63d02804010d1458ee0a01020260e6030086e010404d81402279384e1c6050180408289a18400601004100e60501804010421982e0a01004101a6030086e010403980c0227900104e6
  | 6, 3, 7 => 0x3d0089e1a270498000a12008026c5051880c0200871840062980802086120180401040358f4240113c1a4e605008a4010420d80c02008201a6b605018041c3484d8000a32804100e5030086e0104145814c10300802086050180408a904d8ee5a030081013605018042200a9d8140229004341c6
  | 6, 3, 8 => 0x113c344e680118140601148441c60300802560687180c021100438046030080285040358e20a01004341c605008021a0e0398140219804100e60509004012b0718140601004115362e00802560403581406014b4021c60300802080d0498145c01314ac0860500802080d0c98ee5301004103e6
  | 6, 3, 9 => 0x2e0180437008218140200868a21c63b8287202008218140601274020860500802e60406980c0200820a01c6053a804010403980c021b8c4020863a0180401040718c4060100410a263d028b8020086981402279380e6d63b81804010e01180c020095810506053cc560200821814020086838136
  | 6, 3, 10 => 0x5018055500821814060113c004e63b8280c020e04d81406014800208608818040104035814620100410076050080354040699660601004108b60501804220e04d8680601004101a6088284802008218145301004341c63d0d0044f0d1398140601004109560500802081f0398405c0300802086
  | 6, 3, 11 => 0x50919c020082181402198c402086050086201040118b40a03008a45160113c344e0e0498142403008021a60500802085503984802278209c5060500802080d36984802278349c1c63a090044f041398f40a03008023e62d0180401040f99fa0a01004107c62d0280c020404d804010403938046
  | 6, 3, 12 => 0x50900401041a589a02279383804605018043300871814020404c1c9c60517004010d071822060100438126000086201040354140260004101a60500862010420d8005a03009980853d02804010d01d8146001004101c605018055600821815470300802086050ac04016e82181406010068c086
  | 6, 3, 13 => 0x881804010e1b181406010047c1c6050098a01040698e25301004101a60500802080d3418220a03008021a605018040809b5186802278689c1c6053a80c020087182206010048e1c60001804010687140074030080208500028480200871414060100438e86378089e0827369814060155c02086
  | 6, 3, 14 => 0x1818044f04139815590300802086000089e1a270494220200820380e60501804010e2a98140227b109c0e605008021a038718140219804100762d01804590406981402008200e0462d028560200821814022f804100760113c344e0936981558030080208605008b2080d04d8f40a2680802086
  | 6, 3, 15 => 0x50180401429a1822240113c9c6c6310d0044f2701d8f41103008021c6051d8040104039814022793838db63b818a6020404d81462010cc021a605090044f1f139814620100434046970180401040358ee0a12008020860300844010403580002008201a0754801804080684d814240108802086
  | 6, 4, 0 => 0x388280c020404d9a20a030080208603008025604129804b7008201a0e6ad0280c02008218ee061c80802086050080208070498152c01004100e603008a401288118002d030080208503008021c021b58146201004107c6001880401068694140601148101360500802cc040698e2060100410046
  | 6, 4, 1 => 0x50180408099b98220601004ac1c6050180401720218044f2701c0812600008101a0981140c0200ad8100d6000440c02009b14140601148a20e605008101a09ac98b40a01004380e6051700456041d58005301004106b52d0180401040498a88c0113c9c1c6088900c02008218b402008201cd46
  | 6, 4, 2 => 0x50080256043518220227820344e6268089e08069398e002278689c0465981804010401186802278689cd060500802083603980c5301004103e63b85c0401040398143401004100e60004404010403940c0218804100460500802080d39d81476010c4020860002804670404d414060102026e56
  | 6, 4, 3 => 0x5018720200821822240113c9c1c60113c104e7083981406010c41013638844044f0d13982202278689c0e6050ac0452008218140601004105d6010053e08070118f40a03008026c6051d80c02008718140601004115c605018a602291458140601004115b6050096e010406996002008201a1a6
  | 6, 4, 4 => 0x3008020806a718142b01004100e63101804080684d8000a01004107350500802083f8398000a26808020850501804630404d8145c0300810136030096e0106871814240100534086050180452189458140200820f80460501804010e0498152c03008021c605008021c073518143801004101c6
  | 6, 4, 5 => 0x50089e9f271f180c02008200e046050180401045398a602278f89c1c63d0089e4e038118f40a03008027f63b94c04010407181406010048e1c600018040104129422530113c344e6051700c02291458142b0100410136000080208069f1414024f820260e6388285602008218ee5301004ac086
  | 6, 4, 6 => 0x5008025604039822600113c104e603008a401040498c4060100434046051d8c402008698044f068689c7c60501a4c020404d8143403008021c6000440c02008714142b0100410516050180401350218e07a03008020d6088180401041a58144d0113c344e60b8280401040398044f04138f2046
  | 6, 4, 7 => 0x2870020082140c02008201c126030089e4e0e3858140200820640e608818044f273a18140601004111763802804010406985602278209c126158089e0d271b581406010200e136051880c02009d58f40a010c4020860500802083a8698403901004ac08605008a4010e03980c02008201a6d6
  | 6, 4, 8 => 0x113c9c070e0118140601004fe1c60113d88af270398680601148020860517056020082180c02278201e4e62d0291002008218140200870260e60002804010d1f1414240113c9c6c6030080208098498f40a03008021c6051880c020d04d8c4060100410216050089e4e7483981406012a002086
  | 6, 4, 9 => 0x5019d64f041398140218804ac086050180401041ad814621a008021a68902804010401d82e060100410d46000f4044f041394140200944380e60514c0401040c980c0200820a212608818044f1f13980c0200820dc1263b8440c020082181402008200e6c605018560200871822060108802086
  | 6, 4, 10 => 0x5018055d008218140218b3c020863bab40c02008218f40a010041007605008030d040698140218804101c6001c40401042054680601004101360501804010d1b58140200d50100e6088089e1a2701d82e0a03008021c6050900c02008218680601004100e605008a431008718145301004380e6
  | 6, 4, 11 => 0x517004010e0398140601004641c6050080208071e58140260004100e6298089e08271758b806010041012603008020806d79804521b804101a6050081013071f98f40a31008021a600080720200821468060100410516052a4044f270718044f270701c126050089ec4271f18000a2e00810915
  | 6, 4, 12 => 0x380d0044f0d1398b40601148b20863a018044f041398140200958100761a0089e4e0e03981476030090e0860002804332b0214224d0113c104e60300802080208582e022793838d46088280c02008218406203008020863101804370082181402008203491603008100d09aa980c0200820f8046
  | 6, 4, 13 => 0x380280c02008f9814022c820260e60518804012b069814880114802086050180401aa0718ee530100598086050180456041f98000a010cc10325050080208038718049d008201a0e6050098a01040398b8340300802086050180408099f180c020404d1e046050080208073418eece0113c9c1c6
  | 6, 4, 14 => 0x3008e401040358143f03008021c60530448020087181462010043432603008021c538118044f27070f80460557c0c0200821814020081c380e60518804010d0718b40601164100e60501804010418580c0200aacac08603008029f040358140200820640763bcb80c02008218000a010c402085
  | 6, 4, 15 => 0x5018041c5384d81402628c402086001e80401068694c40227834344e60113d3eaf271f1814024e804101a6088191802008718f40a010cc021a6480180401040118140200b30100e6055840c020082180401a30201a0e6050180401b00218b40200820340460501804c0008718044f040349c076
  | 6, 5, 0 => 0x5018042200821814060114438a760002804010401d4140601314021c60300802080222d814060100438d062d02804080d04d80c024282026046050089e000d1398c43403008021a6400287202008218400601004100463d0280401041f1814060100410c76050e40401041618220601004106d6
  | 6, 5, 1 => 0x50180401044c182e0a01004107c60500802080739d9a20a2e008ac086100280c020404d81406010dc1013608818044f271b18b45c03008b20862d0e404010403581406011643813605018040104265800020404c1c04505008101359039a5c0a570080208637818040104011a5c0a0300802086
  | 6, 5, 2 => 0x802080d1414140601005981c6050180422009458000200834341c503008021a02049814025b804100e6050080256041f196002008201a0e62a028480200821814760300802756088089e08270398140219804341c605018040809a2d81406010041119605008021a0e01181406011486e516
  | 6, 5, 3 => 0x802af040394144d0113c104e60501804010e3d1804520082034046000089e4e038494003901004100450113c104e0730981402008701c7c6030080208069f9814620100434d060113c109927351926060114802086051700456040358000a030090aaa50500802080e1f18ee0227a049c1c6
  | 6, 5, 4 => 0x1004101a07011814060100438e76053cc044f2701d8ee02008201a1a63814c044f1f139814060100410846381dca602008218044f57820344e603008020806a9d8000601070260450113c100d271f18060227820344e605018041c09ac9814b001004101a63d01804080684d814240100410a76
  | 6, 5, 5 => 0x500802080d5898f40601004340460501804b700871814020082034bb60500802083a83996006010041a1c640018040104035822060113c9c1c60509004012c821848020082038046030080334040358140229020341360300802d2040358040104068260460002872020404d4e2020082034046
  | 6, 5, 6 => 0x3b81804080981180c022b0201a1363882804080d04d8ec06010dc0208605008101a098398146203008a45163d0280c02009d59a20a01004101a63802804010403981402290203451601004101a288118000a01004107c50501846010e29d8040104068086e605018049d04271800970300802085
  | 6, 5, 7 => 0x500ac80104039814530102034136050089e1a270858f42b01004100d6050180401041b582202278209c07605008101a2884d9265c030080208605008101a09b95ac60a0300802086000c00c02008714f40a030083413603008100d0e04d8140646008021c6030089e4e0e309814240102038136
  | 6, 5, 8 => 0x30080287040358140601004ea1c60509004010687181402a7804100e6051040c02008218002401004100450501805660082180c02008683804603008660104011aca0a03008020860002804010428165e0a03008101363781804010404982202279380e0e608988044f0d1398b8020082034046
  | 6, 5, 9 => 0x50780c02008218140601148a2046050080208488398000a1200810135120089e1a270118140601068381360501804330404d80c02008207c046380280c0200871804521b804100e60517004080d04d8b80601158100d6054f40c02008218146215808020865982804080d04d8143901004101a6
  | 6, 5, 10 => 0x5008021a0e1b1814060113c9c1460501804081f04d8001101004341c57e828044f0d13980006011481a5152a0440c02008218407a0300802086050180452042a981406010cc10516030080208550118044f069380e7c6050195c02008218f40a15808021a601004101a03811814ea0300810136
  | 6, 5, 11 => 0x280401039f16ce0a0300802086051bc044f0d1398146201004380e63d02804012b069804521b8c402086088089e1a270118c406010041012605008101a0384d8140601004115e65c0280c02008218145301004109160001804570404d4140200820348f66a82804010403980c0200a5010046
  | 6, 5, 12 => 0x500802080d4458b402008201c046000180401040854f40a010043432603008a437008718f40a0100410826030086e012b0218140601020273760881804010429d82202278209c7c6018280c02008218000a01004341253d02804010d0718e80601004386c638028c402008698600a0300802086
  | 6, 5, 13 => 0x500802084a83981406010053e0863a090044f271b18140200820346b6001e80401068394000a2e008ac1c5000ac0401040354140227820004e62d01804590422d8142b01004108260501804010e245814024e804100e61001804010407180c021b804101c605018041c099a1814060100411686
  | 6, 5, 14 => 0x53040c020087181406011c8020860500aba01040698140200958341c60500866012b0218140200a14101a63b0180401040118140601022721362d0280408098398a8ce0113c9c1c605018040809da58000008808021a43b96872020082180c02278689c216050900401040698220601004b2086
  | 6, 5, 15 => 0x51d80c02291458b406010043804600008020d0e0394220a01004101a6051d80c020404d8ee0a2e008ac08605008021c070118007a05008021a505008021a190718140219804103260500802083f841a5806010041004612018040106871814ea01004ac0860881804080e04d8140200d18100e6
  | 6, 6, 0 => 0x2d1880c022c8218000a03008a26850882848020087180c025b8201a1360113c100d27209814060102026126054b00c020404d8044f040689c506030089e9f27049814020404c1cd460113c1a1a270718e80227820344e605018049d00871800200300802085000080208280394005a1c808b2085
  | 6, 6, 1 => 0x52c0040104039a06060113c104e6120089e4e2807180c025b8201a5160501804fb008218e8240113c9c1c62d0280c020e04d80452008201c0460500802080d185814022b0201c9c6030080208069a18140601004110c6052b404010406982206010041a1c6030080208360118152c03008a4516
  | 6, 6, 2 => 0x2804010420d4140601005880e6000280401042094140601020d81362d2c00c02008218ee02008201a0e61001804c500821814340300810136000440c020404d4140601558021c6689dca602008218000a01004341c5050919c02008718140200820346962a0280c020082180602278209c0e6
  | 6, 6, 3 => 0x1d00c02008714140200822c40e6053200c02008218140200821760e6030ac0401040118140601004107e60509004010e1a58140601274107e60501804010431980c0200820fe046088089e1a270498140229020260e6010041013070118c402278349c0760001804010d049422240113c1a4e6
  | 6, 6, 4 => 0x970280401040698140211004101a60524004080d04d82e060100410046011486201040118140227a7c9c7966882804010403981402278689d046053cc0c02008698140262804ac1a60501804010e5a98140229020a20e6010041051070118ee020082034816000180401280714040104038086e6
  | 6, 6, 5 => 0x400280c02008218140204144260e60002920020423d41406010041058603008a4010e0118ee5a0300998086088089e1a271b18000a0100410105050089e1a271eda8a0a03008020860501856020404d8001103008020d53b8280401040698000a31008020753d0280c02291458140601020fe136
  | 6, 6, 6 => 0x158089e4e0e01180c0200820640460113c1a1a273418000a30008021c53b82848020087180c02110041a1c6050e404520082180c02a1804100460b8280c020404d8142401088021c6030089eaf2707181402290c4101360514c040809839806060113c9c1c605018040809d01814b003008021c6
  | 6, 6, 7 => 0x501804015d87192e0200820343260881804010406980c0200a7d5e0860501804520e04d81402290c4105163d044044f0d13980c0200870260463d134044f069398140227a50344e60519402080727180c02008701c0460002804c0008694b40a12008020863b8180401068718b802008201c046
  | 6, 6, 8 => 0x1004100d072718000a0100434d0505018041c098398ec340300802086499880c02008219a20a03008021c6051700408098398140601148a21c60300802510e01180c0200870086e6050e404010404d9660a01020260e60113c344e021b58140601006c41c6050e404010403984802278209c046
  | 6, 6, 9 => 0x5008021c360398140629808381360004404010e039414060114438136298089e08274318140227b109c79603008020802369806620113c344e63100802080d0118140218804100d6050093a01041f18b40a0300998086050e40401041458ee02278689c1260002804c5008694222403008021c6
  | 6, 6, 10 => 0x50ac04010407187a02278209c6b63d0180401040498ee5301004106b6051707202008218f406010041a6d6050ac04012b0218140200820349c60518804080d04d8009701004101a52e01804010e01181406010053e7c62a14c044f0413981402008211e0e6088089e1a270718e80a0300802086
  | 6, 6, 11 => 0x50900c02009b181402008201a07603008a4010403580c026280410046050900452008218140632804100e6051700c020e04d81402278a09c6d60509004014d0718e07a05008021a603008020868011814060130010136598280c020e04d81402279380e7c63d02804010e039814061c808021c6
  | 6, 6, 12 => 0x2d0180401041ad81406013141013638818040104035814240100410136010cc02080d01185a0a030080208605018040809b418220601004386960b82804010e0398142401004100e60518804010686981402008201c6b60b8080208073518f4060113c1e4e60500802080d1b580c02278209c216
  | 6, 6, 13 => 0x8890044f271a58142429808020860113d5e08271f18140611804101c60509004010414580c02008203812603008a401069458e2620113d024e60501804526602180c0200b30100460500802560e039822600113c9c1c60501804010e23d8140200a14100e600044044f0d13940c020095810126
  | 6, 6, 14 => 0x881804220087184802278209c126088280401040399fa0a0113c9c0761a01804012b0218000204034341350514c04012b0718140601005ee086000287002008714040104038f8046000285602008214140601004391760500866080d04d8f40a010041079605008101a098118220a03008026c6
  | 6, 6, 15 => 0x51704802008218140601004386b6380089e0d0d139814020404c1c7c65981804010403581402278689c1460113c104e280398007729808021c50113c1a4e0e0398b41103008020863a0089e08270398140200820345e6030086201040358680601004101c63b8440c0200871814021982034516
  | 6, 7, 0 => 0x18040104049440060100410866000180401069b5468240113c104e605018040142871ace0a01004101a60113c1081272598145c01004ac1c6890089e082744580c020082024da605008101a09aa9804014f8201a0e600080b8022b021414ad01004100e6050900c0200871800110300802695
  | 6, 7, 1 => 0x501804b70404d81402278209c8265801804080684d8145c030099808603008a401043718007005008021a5100080256040698140601004104a605008036b040398f40a440080208605008020803c4581402008201a7c6030088801040118000a0308c020852d0180459041fd8140200820d20e6
  | 6, 7, 2 => 0x51880c0200a7d8044f040349c7960113c101a272898140252804101a63b24c0c020082181406010041068605008029f04069814620113c004e60300802080681d8141e0100410686088280c02008718f402278349c07600018044f079394c43401004101a6030089e1a270498ee3d0113c104e6
  | 6, 7, 3 => 0x2d0e404012c821a98060100410046053380c0200871a5c0a01004100e6050084401040398b40601164101c6051700456041f98149001020260e63101804010686981402008701cd060548c04010406981402278209c7b605018040809db18e8060113c9c1c60501804b704145814de1580802086
  | 6, 7, 4 => 0x314c0401041ad8140601004a2686000280401041e5414060100411526088180452008218040104068081260300802083a8118007a050080207505188044f2701d8220227938d80e6000280431008714140601004116e6052b40c02008718140200821320e6055b40c020404d8ee0a01004100e6
  | 6, 7, 5 => 0x86e0104069414060119c10136050fc044f0d1398222b0113c104e60113c104e039418140200821a89c605180044f270718044f069380e1c63a0089e082701d80c02278209c29603008101a09811814060100411506380180401040118144d01004106d61a018040104341814902980810136
  | 6, 7, 6 => 0x52400c020e04d822060100410516050180401045bd8ee0a010c402086380280c020404d8c402278689c506001c4a602008214140200821020e62d02882020082182206010041013608a30044f0d13981402278689c7969b0280c02008218220601004100e60501804083a84d8002001004101a5
  | 6, 7, 7 => 0x3d0089e0d271f18142401004107c63d00802080d011814060100410736051340c02008218000a4400802085030080208738498143901004108b6310080208070118a60227938386b6050089e1a27341a5c0a03008021c608818a602008218140601088021c6000280401038714400a1c80802086
  | 6, 7, 8 => 0x3d02804080d04d9007a03008020d60017004560401140c022200410126089700c02008218f40601005a40d605188040809839814024e8201c9c6030080208488118140200820347e62a0284802008718140601004113b6088089e4e0e03980c022900410c760501804010e46580c02008201a7c6
  | 6, 7, 9 => 0x509004010e29d81402008201c6d6400280401040698144d0113c9c1c60500802d2040698145301004109c601004ac080d0118ee0a31008021a638028560200821814240113c9d19603008a4370404d81402279380e7b605018040140871814020082034a7603008100d09a3d8ee0a0100410076
  | 6, 7, 10 => 0x2d0080208068698ee0601004106e6240440c0200821804010406864046050180401045c58140601004347c63101804010e0118044f04138a07c6050080256041d580c020083438a760113c1a4e0e1f1814060108810a76050e00c020082181406010041170601004101a0e01180c02290dc10516
  | 6, 7, 11 => 0x2804010e1f14400601004100d60501804010e271814620100434816051880c020e04d8140601005341c6030093a01040118141e011480208605008101a0e04d80c3d0113c104e60509004012c87181402b3004100e60500802084081d814621c8080208605008ac080d04d9200601004100d6
  | 6, 7, 12 => 0x88089e4e0387180c022a804ac08605018049d0404d81402730203413610018720200821804010406808da6388280c020082181402278209c1462d0180408098118000204034260e5051700c020424580c02008201a8b6030090a080684d814020404c1c04638818040104205814020406864136
  | 6, 7, 13 => 0x501804332b021814ae0100410516051700456040698000a01004ce08505018040104395814060100411736b90280c02008218140200834341c605008028704069814060100410ef6380d00c0200821800030113c344e50501804010e1b58007a030081a13505018044f27059814020082034b26
  | 6, 7, 14 => 0x5018041c098118003901004100d5050180431008218400200958100e6018089e1a273418ee3f0113c104e6ba0280c02008218000a01148345150500802af0403981406010cc10326050089e4e038498e20227a049c1c60009004010e011414020404d540e6050089e3e271f18ee0a01004107c6
  | 6, 7, 15 => 0x140200a7c100e60001804082804d4c40601004100d600018040d0e04d414621200802086310d00401040398145c030093a0860002848020e04d4044f040689c21638028044f0d13980452008201a1a6
  | 7, 0, 0 => 0x5134044f04138dae34030089e0827341c0c530113c104e35b8001402278209c7960113c101a2701024e000501804010401d8007a050089e4e03b028044f042649c0e73b828044f041381ce0a67018044f27071cc4060113c1a1a273828044f270701cd07051880c0227a7c9ce0a0113d3e080d139c0c02278201a4e03b84414060113c9c1c7
  | 7, 0, 1 => 0x5018044f2707232e0a3b1880c0200821c0c02278201a4e3e38284802278209c7c73d0089e080d13808e0a26818044f04139c000a03008100d09b188044f041381c04708818a602278209ce00050089e4e0387180071298089e08273028044f042049c0e79b0280c02278209ce11030089e0827039c000a3101804010d31c00c02278209c047
  | 7, 0, 2 => 0x3b818044f04138dce0005018040809a3d814060113c344e3e3800b40601004b20860518868060100410e62030089e4e0e011c044f040689c1c023828044f041381c6d70002804012c8201cc200501804012b021cee0a310089e1a273800140601004107c6380285602278209ce0a030089e8127071cee0a0113c104e03b95014240113c9c1c7
  | 7, 0, 3 => 0x8014060100410c0a030089e4e0e1b5c000a0300802590e30000002008201c0450113c101a27011b4e7105018044f04139c000a480180401043000b40a01004101a638818044f042049ce0a2e0180401041d5c000a03008021c53b1e81462030080208700028044f27070f8c0a310089e1a40939c140601004100d0d3828044f042049c077
  | 7, 0, 4 => 0xc020087008a0a0113d3e0827039c007a03008020806b1880c02278201a4e7051884802278209ce621a0089e0827039c140227abc104e073828c40601004101c700090044f2707008c00000280408098394ee0a0113c104e3e3828c40601004ac087000280c020082116c000501804850404d8140227834344e0e39c068060113c104e7
  | 7, 0, 5 => 0x501804010407008e0a030089e082701dc044f041381c040938280c0200958100470000014060107026ad12d0280c0200821cf4060113c1a1a273800140229004101a6120089e080693838e00000287202008214f40a030089e9f273800f42b0113c1a4e6388089e08068689ce02278201a1a27039c140601274020807395022060113c9c1c7
  | 7, 0, 6 => 0x1dc14060102026c0a120089e1a27071c14240113c104e023828c4060100410d0700028a6020082034c0a030089e9f27071c000a01004101a28b18868060113c9c1c7001e814060100434c00030080208068718000a1200802080e3000ee0601004100460002804010406826c0003008025604035800710500802080d3000140200820340e6
  | 7, 0, 7 => 0x14240100410a11050089e1a27071c14f30113c101a273800140601004341c6000280c021980410c060113d5e0827039c000a2e00802080d3018044f2707008127030089e081f0349ce7a0113c104e07011c000227820344e093028044f620209c0e72d0280c390100410e00120089e080693980c0227820344e283818044f068689c1c7
  | 7, 0, 8 => 0x89880c02278209ce0a0113c344e0e1a5c14060113c104e10b95014060113c9c1c73b8280c020082034e02278209c1c07011cee7a050089e1a27380014060100410aa6050180452008201ae000500802080d01d80c0227938386c02380014240113c344e6000280c02008207cc170113c104e07011c00340113c101a2730089e08068689c077
  | 7, 0, 9 => 0x50089e9f04138f8e7a05018560200821cee0a0113c344e0e3b44145c0300802087001681402008201cc24030089e0827011c140601004101a40b8280c02008201a517030089e0827010d6e11120089e0827071c0011050089e1a2730280c02008201a1370113d3eaf041381ce0a03008020806839c14060113d3e4e6839e80c022793838047
  | 7, 0, 10 => 0x28040104039a8c70051880c0200821c0011120089e08273028044f0d2049c1c70501804010404d1ee0a37818044f04139cf40a0300802560438440c02278689c1c708818044f0413808e0a2e018040104035c000a3b0180401043028044f4f9381c7c705018040104070d8e0a0113c1a4e0e039c00110300802080e33f414060113c104e7
  | 7, 0, 11 => 0x280c0200820d8c00000440c02008214f40a0113c344e36b9e814240113c104e705018044f0d13824e00298089e081f1398005a0501804010e30280c02279380e7c73d02856022793838e0a0113c101a27351c0006012dc020806b018044f040349c6c7000280c020082024c0a120089e08271b1c000a9601804010431e8140601004101c7
  | 7, 0, 12 => 0x5090044f0413838e000501856020082180002278209c07023000140601004107f6050089e080d1381ce00050080208098398ee5a05018040104385c0c02278201a4e7388089e080d2049ce0008818044f0d1398f4060113c1a4e073800140229004100e60501804012b02038e06158089e0806939cee530113c101a2739d014060113c9c1c7
  | 7, 0, 13 => 0x28b802008201cc00050ac044f270718000a03008020819302848530113c9c1c7000089e082703824c000501804520087180c02278209c50073818044f06938380e705090044f270701ce000b8280c02008218000a011486201043000145301004100e6050089e080d138dce00310089e1a270118000a0100410510731e814060113c344e7
  | 7, 0, 14 => 0x5018044f0413a08e0a030098a012b021c000a0113c344e36b0280c02278209c82705188044f4f9381ce0005090044f04139800340113c104e0730280c02278689c1c7310089e08068689ce000b8089e08273518220a0113c9c1c0738280c02278209c967000280c020087026c0a798089e0827039c22060113c104e093800140601004380e6
  | 7, 0, 15 => 0x5090044f04139a0e770501804010404dc2e060113c104e35b828044f27070d20e7000089e08271f008c00030089e4e0e0498ee0a0300802080739dc142b0113c104e700028c4020082034c11030089e08271b1c14060113e66082738280c02278207c4e7000280c530100438c7705018045200821c000a0300802510e3028044f041381c987
  | 7, 1, 0 => 0x3b818044f0413824e000501804c5008218000a03008020868300068060113c9c1c6030089e0827010dae0a30018044f27071c14f3030089e4e0e39dc140601004105179b028044f041381ce7a08818044f04139e5c0a03008020828b8280c0227a50104e700028b8060100438c000501804c00082180c02278201a4e683828c4060113c9c077
  | 7, 1, 1 => 0x501804010403938e00310d0044f0d139822060113c9c1c073800140601005980860000004010403434a11030089e0827071c000a010cc02080d3000140200820340460113c100d27038f8e0a030089e1a27341c044f040f81a1a2739dc145c0300802087381dc1402278689ce0331018044f04139c000a03008b20809b1dc140227938380e7
  | 7, 1, 2 => 0x3b85c0c02278209ce77298089e0827039c0011030089e082730280c0200964101a7000089e1a2701024c0a120089e4e0e1f1c000a03008020873b028c40601004100d7050ac044f04138dae0a0113c344e071f1c000003008101302280014060102026b2608818a6022793838e0a0113c101a271f1ce07a0501804010438001402008201c7c6
  | 7, 1, 3 => 0x1c014060100410c00050180401041d58ee06298089e4e0e385c14060113c104e70001804010406808c003d0089e1a2701181402278209c0e3739c00c02278201a4e7050089e08271f130e0a030ac044f04139ce20a0113c104e0738280c022793838d47030089e9f0413808f1205018044f04139c000a030096e01043001600601004100d6
  | 7, 1, 4 => 0x5018044f04139b4e003d0280401040698e20a0113c104e03b828044f041380e0e700028c402008201cc0a030089e4e0e1b9c1406010053e080739e8140227a7c9c0e73d1880c02278349ce000113c344e0e0118f402278201a1a2739c014060113c344e7388280c022793838e620113c100d27039c1402278689c073e380014060102034136
  | 7, 1, 5 => 0x50089e9f270701ce0a298089e082701dcc4060113c1a4e0e3800000a2e008ac085088191802278209ce0a31090044f27071c044f04034344e0e38280c02278209c797000280c020082122c0a1f818044f04139cee0227820344e0239c414620113c344e705188044f0d1381ce7a05018044f2701dd005a0501804010438000c02290dc02086
  | 7, 1, 6 => 0x280c024e80410c002d0180401040118000001004100d072828044f040689c9673d0ac044f0413808e0005008020807011814060113c9c070e38001402008203432600028c4060100438c000500802080d0718e206298089e082738280c02278209cd070002804012b02034c0a3114c044f0d139c1402278209cd43e39880c02278209c507
  | 7, 1, 7 => 0x14240100438a0a030089e0827529c000a03008021c023028a602278209c7c70501804012c8201ce0a310089e1a2701dc00240113c1a4e0e30280c0229004b2087051880c02278f89ce002d0280c020404d8ee0a310180401043a0014060114802087050089e081f0689ce0a120089e4e0e011c00003d018040106a818044fa30201a4e7
  | 7, 1, 8 => 0x88089e080d13838e5a05018040104069c140601004100d0e380006060113c104e600000044f0d13824a00052c00c02008218000a0113d884e0733f41402278209c0e70501804012b0201ae0a03230044f04139c00060114802080230280c0227938387c70113c104e07010d6e0a2e0180401041f9c00000300802082828000006010041a1c5
  | 7, 1, 9 => 0x280c0229020a2c0003008020828811800060100410043730284802278201a4e7050089e082701cf8e00050180401042ed8ee0a0300802081f380014f30113c344e6000280c022902026c0003008020809811814060100410135938000c02008201c046089880c022793838e0a2e01804012c821c007703008020806b0005602278209c046
  | 7, 1, 10 => 0x51880c0227938d8e0a0113c101a271b1c005c030080208023028680227820344e700044044f040689cc0005018a6020404d8000227938380e0231dcc4530113c104e73d0089e08069381ce000501804082884d8e00a030089e082738900c022793838047000280c020404c1cc00688280c02008218140227820344e09380c0c02278209cd07
  | 7, 1, 11 => 0x3b8089e082703808e00051700c020404d8f40a0113c101a273818044f06938386c73a018044f04138d8e0a120089e4e0e1b1c14060114802080d3801660a0300810136001e81402008201cc0a310089e0827039c000a030e4040104300022240113c9c1c60b8089e08069381ce7a030ac044f06939e240a0113c101a2738440c022793838047
  | 7, 1, 12 => 0x280c02008211ec000501804010e1b182e0a0113c101a273800001103008021c53d018044f0693838e0a12018040104071c00170500802080731e814240113c9c1c700028044f4f938f8c0a0300802080d04dce20a0300802080d38280c0200820340e73d1c41402278689ce7a050089e1a27039c044f040349c1c073828560227820344e7
  | 7, 1, 13 => 0x38828044f0d13838e0a0113c344e0e039c220a0300802080e3800145301004ac08605018045200820d0e060113c101a27049cee530113c103e27380014240113c9c6c6001e814060100438c0a31018044f27071c48060113c100d273818044f040349c6b7000280401040701cc0a0314c040104069c140601004101a28b800140200958100e6
  | 7, 1, 14 => 0x8818044f040349ce000517004012b021814620113c104e03b8d00c0227820344e7088284802278209ce0a298089e1a27071c1402278207c4e07380014240300802086000280c0200820d6c060113c104e28071c00003b94c0401042828b80601004101a73a018044f0413838e62030089e0827289cee060113c9c1c023829e62b0113c104e7
  | 7, 1, 15 => 0x5090044f04138d2e00088280c0200821822060113c9c1c0938280c0200820340773d028044f0d1380ee0a300089e0827071c14060113e8c0827382848ce0113c104e7050900c02278689ce0a0113c101a27369c140601004101c34b9e814060113c7c4e77e828044f04138f8e773d0280c0200821c000a0300802560e30001406010050a086
  | 7, 2, 0 => 0x3d0289a02278209ce11030089e4e0e1b1c00000500862010428280c02278f89c1c7000295a060100410c7705018040104071ce2530113c101a273828044f040689cd072d0280c022900410e1105018044f0d139c14060108802080e39dc140601004ac08700018044f0693838c003a018044f041398000a120089e4e0e30280c022793838e87
  | 7, 2, 1 => 0x2920060102026c0a0113c104e07049c0c0227938380436b828c402278209c7c700188044f068689cc5a05018040104145ce2060113c104e0239e822060113c9c1c705188044f0d13808e7705090044f04139c0002278201a4e03b16814060100410137088089e08270701ce5a05018040104039c1402278689c070e3828044f041380e047
  | 7, 2, 2 => 0x50089e08271b01ce06298089e081f139cee170113c104e0738286802278209c0e700044044f041381cc5a051700c0200821cf40a03008020836b800000a31008021a5000440c0227938d8c0a3101804012c821c140601004100e6a3800a602278209c6b6088900c02278209ce00970280c02008218000a030084401043000000a0100410075
  | 7, 2, 3 => 0x51880c0200a1c10e00310180401040118140601148020828b800044f040349c7c6388285602278209ce0a158089e0827039c000a268089e08273028044f04138f804705018044f2707024e0a0113c9c1c07351c140601148020809b8280c0229004100e705018044f04138bae0227a7c104e07011cf40a030089e4e363ac0044f04034344e7
  | 7, 2, 4 => 0x28c4060102026c060113c100d271b5c14060114862010438280c5301004100e731018044f0d13808e0a03008020828839c1434030089e4e0e380022060113c9c1c6381e80c02278349ce11030089e08271a5c2e0a0113c104e0739dc14060100598087030089e082701c08e0a0314c045200821cee530113c104e0e38280c0200820260e7
  | 7, 2, 5 => 0x30089e08271b824e7708818044f04139c1402278209c07363828b80601004100e70501856022793838e00050180401041b58000a0113c344e3e31e814060113c9c1c731018044f0413842e0a0314c040104145c0c02278209c0e0939c0140227820344e7051700c022900410e0a0314c04010404dc00000500802083e2800140601004109c6
  | 7, 2, 6 => 0x280c020404c08c7a050089e082701dc145c0314c0401043800e20227821024e6051700c0200820a2e0a030089e1a271b5c2e0a030089e4e0e382848060113c104e71a018044f041381ce0a298089e4e0e039c14060113c104e35b828c4340113c344e789028044f041380ee17030089e0827351c145c03008020809b8001402008201a1a6
  | 7, 2, 7 => 0x50089e4e038701ce0a310089e1a27071c0c0227a7c100d2739c014060113c7c4e7381dc14060100410e0005018040809aa981402278209c070e3828044f041381cd07030089e082701042e1105018044f04139c000003008100d09a818044f04138f8047050089e0827038f2e060113c100d27579c14620300802080d39e814620113c344e7
  | 7, 2, 8 => 0x310d00c02278689ce000548c0c02008218f40a0113c104e3e38440c02278209c6d70001804010403434c003d0089e0d0d1398b40a03008020845b8001406010053e0860501804330082034e0a0300802080d011c2206460089e4e0e3800c43403008020860113e8c08069381ce00050093a01040398143f030089e4e0e3800400601004ac086
  | 7, 2, 9 => 0x40060100410a000001804370082156002278201a4e07395014240113c104e705018044f0413a32e0a0113c344e0e011c2e0a0113c104e3e3800007a05008021a50001804010401024c803d0280c0200821c14060113c10992738280c02008201c7c73d0280c0200b4810e6f030089e0827011c000a0113c104e03b0280c022793838d07
  | 7, 2, 10 => 0x381dca602278209ce003d018040104011814b00113c101a273800000a01004341c5000089eaf041381cc0a03008025904071c1406011486e0104396814620300802087050089e4e0e038f8e0a310089e1a27341c005a050e404010430280c020082038a77050089e0827070f8e000113c101a271418000227834344e0e3018044f0d13808127
  | 7, 2, 11 => 0x280c0200b4810c0a03230044f27071c000601004ac08023000ee0a01004101a638028044f041381ce000501804010429d8000a0113c104e3e3000f40a03008101360113c101a27010dce7a030089e1a27011d60060113c1a4e0e3890044f0413838047000280c0200820fcc710113c101a27011c044f040689c0e0239dc044f04034344e7
  | 7, 2, 12 => 0x1e8142b0100410c0a310ac044f04139c14240113c1a4e0e38004802278209c0460002804010406902c000501804080e04d8146203008a401043818044f0d1383804737818044f0413824e000501804560404d8005a03008020806b1e85602278201a4e705018044f04138dae00050080208068398000601004101c023001000a0300802086
  | 7, 2, 13 => 0x30089e940413808e0a0113c344e0e1b1c000a2e01804560430002202278689c1c6051880c530100410e00050180401068718000a03008028704315022060113c104e7051880c0200820a2e7a050ac044f0d139c044f040689c070239e8140601004101a7051880c020082026e060113c103e27011ce00a030089e4e0e3828c40601004100e7
  | 7, 2, 14 => 0x180452008201ac0a2e1880c0200821c140601004101a0e380c14060113c104e700028044f0d13824c7a050089e1a27071ce8060113c9c1c363800000a03008a451538028c402278689ce00050089e4e039f18140601004ac080d38280c02290041004705188044f270701ce62030089e0827049c14060113c104eaf3b44ee0a0300802087
  | 7, 2, 15 => 0x501804010414408e0000044044f0d1394000601004100d09b028480227820344e7000180401040341cc0a030089e9f04139c140227820344e35b800f402278349c0e6000ac044f040349cc0a158089e0827209c14060100410130238280c02008201c047050089e080d13a22e0a0300802080d0c9c00060113c104e10b1e81402278209c827
  | 7, 3, 0 => 0x882848022793838e0a2e3a80c0200821c000a1201804010e3000b80601004100d600018040104011cec000113c104e2803980002278349c1c073028b806010041004708828044f040689ce0a0113c9c1c07011c007a050089e1a2730280c020082026aa712018044f0693838e00000285602008214140227d18104e0738000c02008201a516
  | 7, 3, 1 => 0x5018044f621381ce00050089e08272098ee02278201a4e073968140601004107f7051d80c022900410e00050089e1a2707181424670089e4e0e3828044f040689c6972a0280c02278209ce0a580089e0827039c000005008021c072968f40a0300802087000000c020082024a0a030089e0827431c22060113c1a4e0e3818044f04138d8047
  | 7, 3, 2 => 0xb818044f0413808e5a0501804012b021c14f3030089e1a2739dc044f04069024e700018044f2714038c02278209c0e021b9c0074030089e4e0e300000340300802085030ac044f0413808e0a120089e4e0e1a5c000a0300802083430280c02278209cc670004414060100438c77050180401041adc00060113c344e09300014f30300802086
  | 7, 3, 3 => 0x3d0280c022900410e11030089e080d139c0c0227a7d5e08273818044f270701c0473b818044f0693838e0005180044f270718ee0a120089e4e0e382a58060100410517052c00c022793838e000501804010e1a5800772d018040104300022060113c1a4e63b828044f040689ce0005188044f2701d8b40a0300802080e3800ee0a01004100e6
  | 7, 3, 4 => 0x3a0280c02278209ce0a0113c9c1c36039c14060114802560439e81406010041051700044044f270701cc060113c104e02369cc40227820344e0239e8140601004101373d0280c02008201ce003b8280c020087182224030089e4e0e38001402278689cd06000280c021100438c00001680c022c82140c02279383804373828ec5c0300802087
  | 7, 3, 5 => 0x2804012c82034c7a051700c0200821c140601004101c09b9c0f40a0113c344e7030089e082734008e0a0300802080e039cf40a0113c9c1c0738285602278209c1c73d018044f0413824e77298089e08271adc140601004ac080739e80c02278349c6d70501804520082038e1705018040104039c000a01004100e4e30280c0227a7c9c7c7
  | 7, 3, 6 => 0x51700c020095810e060113c104e0e049c00770314c04010431c40c02278201a4e708818044f27070d2e17050089e4e0e039c14240113c104e0738280c5301004101c705188044f068689ce0a0113c104e071adc14060100410510e385c044f041381cd4705018a6020095810e0a0113c101a271b5c1424030089e4e363828044f040349c077
  | 7, 3, 7 => 0x440c0227938d2c0a030089e4e0e1adc0077298089e4e0e3000140601004106e61a018044f0413838e00050180452009458ee11030089e4e0e38000002008203404508828044f041381ce00388280c02008218145c0300802080e38089e0827038f8047000285602278209cc7a050089e08271e5c220a030089e4e36382848530113c104e7
  | 7, 3, 8 => 0x310d0044f040689ce0005008029f040398006203008020806b000e00a0113c344e6002cc14060100410c0a31018040104011c1402278209c0788b828044f040349c7c7000280c021880410c0a0113c104e34839c00060113c104e0930000c02278349c6d60000014020406826a060113c104e09369c044f4f8201a4e07382848060113c9c1c7
  | 8, 0, 0 => 0x28044f4f8209c0e7001880c02278201a4e7051880c02278209c048000280c02278209c6e700000044f040689c046001c414060113c104e7001dc0c530113c104e705018a602278209c1c805018044f04138380e80b8280c02278209c0e83d0280c02278209c0e8001dc14060113c9c1c7000280c022793838697001dc1402278209c0e70000068060113c104e60004414060113c9c1c7
  | 8, 0, 1 => 0x28044f040689c0e705018044f041383804800000f40a0300802086000000c022793838046001e80c02278201a4e7051880c02278209c1c800000044f041381c0463d028c4060113c104e805018044f04034344e80518868060113c104e8000280c02278209c7c700000000601004100d5000001406010041004600028c4060113c344e7000280c02278209c0770000014620300802086
  | 8, 0, 2 => 0x5018044f04069024e805018044f040349c0e83b8280c0227820344e800028044f040689c077000280c02278207c4e70000014240113c104e6000280c02278689c1c700000140601004101c600000140601004ac086051880c02278209cd0800028a60227820344e7001e814060113c344e700018044f040349c1c7000284802278209c1c7001dc0c02278209c047001c4140227820344e7
  | 8, 0, 3 => 0x3b8280c02278209c0e800028c40227820344e7000280c530113c9c1c7000280c0227938380e70005c14060113c104e700028a602278209c0e7000280c2b0113c104e7000280c02278209c6c70000022060113c104e6000280c02278209c1273d0280c02278209c1c800028044f041381cd4738028c4060113c104e805018044f04138386c8000440c02278209c1c73d0280c2b0113c104e8
  | 8, 0, 4 => 0x28c4060113c9c1c700028044f040689c1c7001e8140227820344e700028c402278209c0e705018044f4f8209c0e800000140601004100d6001c014060113c104e700018044f040689c047002c00c02278201a4e7051880c02278201a4e800000000a01004101a5381e814060113c104e800028044f041381c7c700000044f04034344e600028044f040689c047000280c02278209cd07
  | 8, 0, 5 => 0x18044f04138086e73b8280c02278207c4e800018044f041381c047001dc0c02278201a4e705018044f040349c1c80002960060113c104e700000000a03008021c5000000c02278209c506000000c02278349c1c60000014240113c9c1c6000280c02279383804700000000a01004100e53b828c4060113c104e800000f4060113c1a4e600000044f040349c0e600028044f041381c047
  | 8, 0, 6 => 0x3b9e814060113c104e80002848060113c104e7000280c02278209c6b700000ee530113c104e6088280c02278209c1c8001e814060113c9c1c700028044f04138380e705018a60227820344e8000280c0227938386c70000022060113c9c1c6050900c02278209c1c80005c1402278209c0e7388280c0227820344e805018044f040689c0e8001e81402278209c0e700000ee0a0300802086
  | 8, 0, 7 => 0x60100410045051880c0227820344e800028044f04034344e7000280c02278209c6d700000140601004b2086000001402278209c7c605018a602278209c0e8001880c02278209c0473d0280c02278209c6d80000014620113c344e605018044f041381cd48000001402278209c0763b8280c02278209c1c80004414060113c104e705018044f040689c07805018044f0413838698
  | 8, 0, 8 => 0x28044f04069024e700028044f040349c0e700018044f0413838047001dc140227820344e7001e80c02278209c047000001402278689c1c600000140601004101a600000f40a0113c344e600018044f041380812705018044f041381c7c800018044f04034344e7000280c0227a7c104e705018044f040689c0480018868060113c104e700000000a0300810135381dc14060113c104e8
  | 8, 0, 9 => 0x2848060113c9c1c700000140629808020860000014060100410516000001406010041013600000140601004100e600000142b0113c104e6000001406011480208600018044f040349c0e705018044f041381c04805018044f040689c1c8051880c530113c104e8000280c02278349c1c73d0280c0227820344e800000b40a0300802086051880c02278209c0e8001e8142b0113c104e7
  | 8, 0, 10 => 0x3b8280c02278209c6b800029e6060113c104e700000145c030080208600000140227938380e6000000c02278209c126
  | 9, 0, 0 => 0xa030089e080d139c00060113c104e0231dc14060113c104e7000280c022793838c00050089e0827039814060113c100d273800140227820344e605018044f0413838e7a05018044f04139c00000501804010428000c02278201a4e605018044f0413808e0a31018044f04139c1406298089e082738280c02278209c0e7
  | 10, 0, 0 => 0x14060113c104e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1fc007ffffffffe03fff000000001e3c1000a00000003fffffffffffffc00000007000003c00ffe00ff0e003e8ff5f8ff0e1fff800007
  | 0, 1 => 0xff0fe0007000070001fc000fffffff0fe000000000fffe1c3efff5fffffffc3ff001fffffffc00000000ff0ffc3e800a07ff0fe3ff8ffff8
  | 0, 2 => 0xfffffc000fffff00f1fc0070000700f1fc007ffff800f1e0007ffff800f1ffc1700a07000003ff8ffff8fffffc00700007ff0e003e800000
  | 0, 3 => 0xff0e03ff8ffff8fffe1ffff00007000003c10ff5f800f01c00700007ff0e03ff8ffff8ff0e03ff800000ff0e00000fffffff0e03c1700a07
  | 0, 4 => 0xf1fc000fffffff0e03ff8ffff800f003c17ff5f8fffe1ffff00007000003c00ffe00fffe1c3efff5ff000003fffffff8fffffc3e800000
  | 0, 5 => 0xff0e00007fffff000003c10ffff8fffffc00700007fffffc3ef00007fffe03ff800000ff0e003e80000000f003fffffff8ff0e03fff00007
  | 0, 6 => 0xff0fe000000000ff0e03ff800007fffe00000ffff8ffffe000000000ff0e03ff8ff5f8ff0e003e800000ff0e03ff800000fffffc00000000
  | 0, 7 => 0xfffe1c00700007ff0fe3ff800000fffe00000fffffff0e03ff800000fffffc3ef00a07000000000ff400fffe003e800000fffe03fff00000
  | 0, 8 => 0xff0e0000000000fffffc00700007000003ff8ffff8ff0e03ff8ffff80000003e8ff5f8000003c0000000fffe03fff00a07ff0ffc00000007
  | 0, 9 => 0xf40c003c0fc1e0ab0a002a8cb558fffe03fff00007ff0e00000ffff8fffe1c007fffff000003c17ffffffffe00007ffffffffffc3efff5ff
  | 0, 10 => 0xfffffc00000000ff0e003e800000ff0fe03e800000fffffffff00007fffe0000000000ff0fe3ff8ffff8ff0e003e8ff5f800f01fffffffff
  | 0, 11 => 0xfffffc3effffff000000000ff5f8000000000ffff8fffe03fffff5f8fffffc00000007fffffc3e8ff5f8ff0e00000000000001ffc17fffff
  | 0, 12 => 0xfffe03fff00000000003ffffffff000003c00ffff8ffffffff800000ffffffff8ffff8ffffe3fffffff800f1fc00700a07fffe1ffff00000
  | 0, 13 => 0xfffe03fffffff8000003fff000000000000070000700f00000700000000000000fffffffffe3fffffff800f01c0000000000f01c00700007
  | 0, 14 => 0xfffffffff00000ffffe3fffffff8ff0e03ff8ff5f8fffffc007000000001fc000ff5f8ff0e003e800000ffffffff800000fffffffffffff8
  | 0, 15 => 0xff0fe03e8ff5f80001fc00000a070001fc000fffff0001e0000ffff800f1fc000ffff8ffffffff8ffff80001fc000ffff8ff0e03ff800000
  | 1, 0 => 0xff0e003e8ff5f8ff0fe03e800000ffffffffffffff0001ffc1700a0700f1fc007fffff0001fc007fffffff0e0000000000ffffffff8ffff8
  | 1, 1 => 0xf003c1700000ffffe0000000000001fc000ffffffffe0000700000000003c1700a07fffe1ffff00007fffe03fff00a07fffe03ff800000
  | 1, 2 => 0xfffffc3e800000000000007fffffff0fe03e8ffff8ff0fe3fffffff8ffffe000000000ffffe3ff8ffff800f1ffc17ffffffffffffff00a07
  | 1, 3 => 0xff0fffff8ffffffffffc3ef00000ff0ffc3e8fffff000000000ff5f80001e0000ff5f8ff0e003e800000ff0fe0000ffff80001e000000000
  | 1, 4 => 0xfffe1ffff00007ff0e003e8ff5f8ff0e03ff800a000001e0000ffff800001fffffffff0001fc000ffff80001e0000ffff8
  | 1, 5 => 0xff0ffc00000000fffe003e800000fffe003e8ff5f8fffffc3e800000ff0e03ffffffff0001e3c1000a00fffe1fff800000ff0e03ff800000
  | 1, 6 => 0xff0fe03e8ff5f8ff0e003e800000ff0e03fff00a07fffffc3ff001ffffffffc1700a0700f1fc00000000fffffc00700000ffffe3fff00000
  | 1, 7 => 0x3c10ffe00fffe1c3ef00007ff0fe00000000000f1fc000ff5f800f1ffc1700a07fffe03fff00000fffe03fff00a00ffffffff8ffff8
  | 1, 8 => 0x3ff8ffff800001c00700007ff0fe3ff8ffff8ff0fffff8ffff8ff0e003e8ffff8000003ff8ffffffffe1ffffff5ffff0fe3ff8ffff8
  | 1, 9 => 0xff0e0000000000fffe1c00000000fffe1ffff00000ff0e003e800000fffe1ffff00a07000003c17fffffff0fe3ff8ffff8ffffe3fffffff8
  | 1, 10 => 0xf1fc00000000000003c00ffe00fffffc000ff5f80001fc000000000001ffc17fffffff0e003e8ff5f8fffffffffff5f800001c00000007
  | 1, 11 => 0x3c00ffe00fffe03ff8ff5f8ff0e003e80000000f01fffffffff0001e0000fffff000003ff8000000001e0000ffff8fffe03fff00007
  | 1, 12 => 0x3e8ff5f8fffffffff00a07000003c1000000ff0fe3ff8ffff8fffffc00000000000003ff8ffff800f003ffffffff00f1ffc17fffff
  | 1, 13 => 0xf01c00700007fffe03ffffffffff0fe03e80000000f1fc00000000000003c00ffff8fffe000000000000f0000070000700f00000000000
  | 1, 14 => 0xff0fe3ff8ffff800f1ffc17ffffffffffc3ff0000700f00000700000ffffe3ff8ffff80001e3c10ffff8fffe003ef00000ff0fe000000000
  | 1, 15 => 0xff0e03fff00000000003c00ffff8fffffc000ffff8fffe1c3ef00007ff0fe03e8ffff8fffe1c007000070001e0000ff5f800f01fc17fffff
  | 2, 0 => 0x3c10ffe00fffe1c3e800000fffe1ffff00a0700000000000007ffffe0007000000001e3c10ffff8000003ffffffffff0ffc00000000
  | 2, 1 => 0x1fc007fffffffffe03e800000ff0e003e80000000f01c007ffffffffffc00700000000003c00ffe00ff0fe3ff8ffff8ff0ffc3e8ff5f8
  | 2, 2 => 0xf01c00000000ff0fe000000000ffffe3ff8ffff800f1fc007fffff000003c00ffff8fffffc007fffff00f1fc0000000000f1ffc17fffff
  | 2, 3 => 0xff5f8fffe03ff800000000003fffffff800f01c00700007fffffc00700007ff0e03ffffffff00f01c0070000000f01fc17fffff
  | 2, 4 => 0xff0e0000000000fffe03c1700000ff0fe3ff8ff5f8ff0fe3ff8ff5f8fffe03fff000000001fc000ff5f8ff0fe3ff800000ff0fe3ff8ffff8
  | 2, 5 => 0xffffffc1700000fffffc3e8ff5f8fffe003efff5f8fffe03fffff5f8000003c1700000fffffc3e8fffffab0a002a8ffff8fffe1c3e8ff5f8
  | 2, 6 => 0xf1ffc1700000ffffffff8ffffffffffc00000000ffffffc1700a07ff0fe3ff8ffffffffe003e8ff5f8ff0e03ff80000000f1ffc1000a00
  | 2, 7 => 0xff0e003e8ff5f800f01fc1700a07ffffe3fff00a00ff0e003efff5ffff0ffc3e8fffffff0fe3ffffffffff0fe3c1000a00000003c1700a07
  | 2, 8 => 0xffffe3fffff5f8ff0ffc000fffffffffffc1000a00ff0e003e8ff5f8ff0e03fffff5f80000000000000000f003c170000000f1e3c1700a00
  | 2, 9 => 0xff0ffc000fffff00f01fc1700a07fffe1c00000000fffe03fffff5f80000003e8000000000000070000000000000000000fffe03fffff5f8
  | 2, 10 => 0xff0e1c3e8ff5fffffe003ef00000ff0e003e8fffffff0e000000000000001c00000007ff0fe3ff800a00ff0e0000000000000003fffff5f8
  | 2, 11 => 0xffffe3ff8ffff800001c000fffffff0e03ff80000000f0000070000000000000000a07fffffc3e8ff5f8ffffe03e8ff5f8fffe03ff8ff5f8
  | 2, 12 => 0xffffffff8ff5f8ff0fffff8ffffffffffffffffff8ff0ffc00000000ffffffff8ff5f8ff0e0000000000ffffe3fffff5f8ff0fffff8fffff
  | 2, 13 => 0x3c1000a000001fc000ffffffffffffff0000000f00000000000ff0e00000ff5f8000000000000000001e0000000000001e000000a00
  | 2, 14 => 0xfffffffffff5f800000000700007fffffc00000a0700f1fc00700a070001fc00000a07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31defc4cfaeffffff103fff5100037718e0db0cc6b000001fef5d66ffffffe010aefffc88093f24ffe04f95e6dbebff5fbce211fb305d66f
  | 0, 1 => 0xce2fe24dfaefff000efc000aefffce2fe2010a2990c88e71f24f3394377f6c0db001fbfffffe010a2990f95091beb51a04ce2fe3b30f3990
  | 0, 2 => 0xfffffe010aefff31defc4cfaefff31defc4cfa299031dee04cfa299006a19241400a04000001b2051000fffffe4dfaefffce2103b3051000
  | 0, 3 => 0xce2103b3051000fff113fff51204377f6e0dbae5fb31d01c4cf0c66ff95001beb51000ce2103b3051000ce21020100c66ff95e6c404a2394
  | 0, 4 => 0x31defc000aefffc80001b205100006af6e414ae5fbfff11ffff5d66ff9d09ffefffe6ff9de7dfefff7ff000001fef51000ffffffbfbf3990
  | 0, 5 => 0xce21024df0c66f00000000000000fffffe414a2b94fffffffffffffffff103b3051000f95e6dbebff5fb31d001fef51000ce2103fff5d66f
  | 0, 6 => 0xff7fee010a2990ce2103b305d66ffff10201000000ffffe2010a2990ff7f6fbfbff5fbc80001b2051000ff7103bfb51000fffffe0dbaedfb
  | 0, 7 => 0xfff11e4df0c66fce2fe3b30f3990fff1020100c66fce2103bfb51000c88091f2451a04c88093f24ffe04fff103bfb51000fff10ffff5d46b
  | 0, 8 => 0xf95e6c0cbae5fbfffffe414aefff000001beb51000f95e6dbebff5fb000001b2051000c88093f24ffe04fff103fff51204ce2ffe010aefff
  | 0, 9 => 0xf04c493c2fc1e2a91a24aa9cb559fff103fff5d66fce210201000000fff11e4df0c66f0000004040c66ffff1024df0c66fffffffffffffff
  | 0, 10 => 0xceaff2010a2990f95001beb51000ff7fe3bfbf3990fffffffffffffffff10201000000ff7fefbfbffdfbc80e61b20f319031d01dfef5d66f
  | 0, 11 => 0xf9defdfeffffff315e6c0cbae5fb00000000000000ffff6ffffff5fbfffffe010a2b94ffffffbfbffdfbf95e6c000a2190000efc404aefff
  | 0, 12 => 0xcea103f3451000000001f2451204c88efff24fffffffffffbfbf3990ceaff3b30f3990ffffe3ffff399000809040400a04fff11ffff51000
  | 0, 13 => 0xfff103fff51000000001fef510000000004cf0c66f31d0004cf000000000000000c66fceafe3f34f399031d01c0000000000801040400204
  | 0, 14 => 0xffffffffff3990ffffeffffffdfbce2f63b30f3190fffffe4dfa2990000efc000aedfbff7103bfb51000ffffffb30f3990ffffffffff3990
  | 0, 15 => 0xce2fe3b30f399000009000000a04315efc0cbaefff000ee0000a299031defc000a2990ffffffb30f3990000efc000a2990ff710fbfb5d46b
  | 1, 0 => 0xf95e61bebf3190ce2fe3b30f3990ceaff3f34f3b9400009040400a04008efc404aefff000efc4cfaefffce210201000000ffffffbfbffdfb
  | 1, 1 => 0x6a10241400000ceafe2010a2990000ef0000a2b94fff1024df0000000000040400204fff113fff5d66ffff103fff5d66ffff103bfb51000
  | 1, 2 => 0xffffffb30f39900000004cf0c66fc80ee1b20f3990ce2fe3ffff3990ffffee010a2990ffffe3bfbf399006affe414aeffffff193fff51a04
  | 1, 3 => 0xce2fffb30fffffffffffffff3990f95efdbebfffff000e6c000ae5fb000eec000aedfbf9500dbeb5d46bce2fe2010a2990000ee0000a2990
  | 1, 4 => 0x31500c0cb0c46bcea113f3451204ff7f6fbfbff5fbce2103b3051000315eec0cbaedfb00001dfef5d66f000efc000aedfb000eec000aedfb
  | 1, 5 => 0xce2ffe010a2990fff103b3051000ffff6fbfbff5fbffffffbfbffdfbf95001fef5d66f06218201000800fff11fb3051000ff7103b3051000
  | 1, 6 => 0xff7fefbfbffdfbf95e61bebf3190ce2103f3451204062f6001000190fffffe414a2b9406a19201000800fffffe414a2990ffffe3ffff3990
  | 1, 7 => 0xcea193f34ffe04fff11ffff5d66fff7fee0dbaedfb31defc0cbaedfb37f19e4df0ce6ffff10ffff51000fff103fff51000ffffffbfbf3990
  | 1, 8 => 0x1beb5d46b00001c4cf0c66fff7fe3bfbf3990ce2fffb30f3990f95e6dbebff5fb000001b205d66fffff7ffffff7ffff7fefb30f3990
  | 1, 9 => 0xff710201000000fff11e01000000fff11ffff5d46bf95e6dbebf3190fff113fff512040000004cf0c66fce2fefb30f3990ffffefffff3990
  | 1, 10 => 0x6affe010a2990f9d093fefffe04fffffe010aedfb000efc000a2990000efc4cfaeffff95e6db20f3190fffffffffffdfb00001c0000c66f
  | 1, 11 => 0xc88efff24fff94ffff6fbfbff5fbf95001b2051000008011fef5d66f000ee0000aefff000001b2051000000eec000a2990fff103fff51204
  | 1, 12 => 0x1beb5d46bcea193f3451a0406210201000000ce2fe3bfbffdfbfffffe0dba299031500dbeb5d46b31d001fef5d66f37fffe4dfaefff
  | 1, 13 => 0x80104cf0c66ffff103fff5d66fff7fefbfbf399037fffe010a2990c88093f24ffe04ffff6e010a219031d0004cf0c66f31d00000000000
  | 1, 14 => 0xce2fefb30ffdfb31defc4cfaefff3771000db0000031d00c4cf0c46bffffe3b30f3990000ee0000a2990fff103fff51000ff7fe2010a2990
  | 1, 15 => 0xce2103f3451000f9defffefffffffffffe010a2990f9d01dfef5d66ff95eedbebffdfbf9de7c4cfae7ff000ee0000a299000801c4040c66f
  | 2, 0 => 0xc88093f24ffe04fff11fbfb5d46bfff11ffff5d66f0000000000c66fffffe24dfa2990062fe2010a299031500dfef5d66fff7ffe010a2990
  | 2, 1 => 0xefc404aefffffffe3bfbf3990f95e6db20f319031d01c4cf0c66ffffffe4dfaedfbf9d09ff24ffe04ff7fe3b30f3990f95efdbebffdfb
  | 2, 2 => 0x31d01c0cb0c46bce2fee010a2990ffffefb30f3990008efc4cfaefffc88ef3f24fff94fffffe4dfaefff31defc000a2990008efc404aefff
  | 2, 3 => 0xe60000a2190cea103b3051000000001fef5d46b00801c4040c66fceaff2414a2b94c80001fef5d66f31d01c4cf0000031d01c4cf0c66f
  | 2, 4 => 0xc8000000000000fff10241400000ce2fe3b30f3990ff7fefbfbffdfbffff6fffff3190000efc000a2990ff7fefbfbf3990ff7fefbfbf3990
  | 2, 5 => 0xfffffe414a2990ffffffb30f3990f9de6dfefff5fbffff63ffff319000000040400000ffffffbfbfffffa91a24aa9cb559f9de7dbebff5fb
  | 2, 6 => 0x6a19241400800ffffffb30ffffffff19201000800ceaff2414a2b94ce2fe3b30fffffffff63b30f3190ce2f63b30f319006a19201000800
  | 2, 7 => 0xc80e6db20ff5fb31d01c4cf0c66ffff183fff51800f95e6dfefff7ffc80efdb20fffffce2fe3f34f3b94ce2fe2010a29900000004cf0c66f
  | 2, 8 => 0xffffeffffffdfbce2ffe010aeffffffffe010a2990ce2f63b30f3190f95e6dfefff5fb3150000cb0000037f1024df0000006a18241400800
  | 2, 9 => 0xf95efc000aefff00801040400204f9de7c000a2190fff103fff5d46b000001beb510000000004cf00000000e6c000a2190ffff6fffff3190
  | 2, 10 => 0xf95e7dbebff7fff9d001fef51000f95e6dbebff7fff950000000000000001000000204ce2183b3051800ff7f6e010a2190000001fef5d46b
  | 2, 11 => 0xffffefbfbffdfb00001c0000c66fff7f6fb30f31900080004040000000000000000204ffffffbfbf3990ffffe3bfbf3990ffff6fb30f3190
  | 2, 12 => 0xffffffbfbffdfbff7fffbfbffffffffffffffffdfbf95efc000a2990ffffffb30f3990c80e60000a2190ffffe3ffff3990ce2ff3b30f3b94
  | 2, 13 => 0x900000ce6ffff193fff5180006a10201000000f95e6c000ae5fb31500c000000000621820100080000008000000800
  | 2, 14 => 0xffffffffff399000000040400204fffffe010a2b9431d09c4cf0ce6f00009c0000ce6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 373 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 373 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 373 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 373 then wireAt i else 0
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
  | 4 => 9
  | 5 => 630
  | 6 => 2148
  | 7 => 1760
  | 8 => 440
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xda3f8c037d3a31fa7b4d743b666f8c8063f586c85dac5a2919937d2516371f4114f4e94c
  | 5, 0 => 0x19b30317198e0bf519155d9a18f9b07d181f5c8717be563b1763984b17606cb516d3bafc16c4edde165d53ed1604d93415beeb6a150c904a14f5fa47148ece37142874d614241b4213f1212113d787be138293b3134e237e133d6ab1118a7e591100d88110a303580fa36a570ef620890ec55e950e91680e0e86ec310e690c0b0d9200070d812b6c0d7313710cc9e1890c9993480c902cf20bef9f230bc091000ab639070ab3b6030a3c21060a39133108bd663b0873d5b3081c2d280758c419070fe37706f5766b06d4f59706b2cf9d058ada9d0518d2aa04ebb32104709ee3046a3556045edffd04067dac03508568029b8ca70263237601b0441e002e2d51
  | 5, 1 => 0x3623d83c354ce11634f3652a34c5f4fd34254afa3420f72833bf1203332feb4732dec13331ca2d5e3127c72e311e816f30c85a4930a121d73050a32c3021ed262fa1b8842e9078eb2e3f973c2df1f7cd2dbcfd052daaf8362d9f5b052d23f3f72d213ff92d11148b2c8ec3382c21e6702abb74b32a768d7d2a32bf932a311d8a29dfee9629c6fc5329b9a19e290e6f67285254d5284ad7272837622d2761fdbc266610902410e5ff235b023f22fa264922b5ac2021cd72062173d45a211e581720d4f40920d1fee220c1bbc220c065cd1fec140e1f4831901f1871ef1e54887b1de273a71d1924141ca20bb71c93e75c1c27b28d1bc771ce1aa1d27119b30ed1
  | 5, 2 => 0x4c6fea824c6ec7534c483eba4bd9fde84ba676e24b76b7414b690be84b67155a4b3aa0cf4b1b6c794a94f25d4a2c800749e1af3649c0307f4885f7df4862574047ac67744751e5504741362e47096342466de0f046527ac84641cba6461f584145e53dd345c07b0945744bd34543d3b84531a50544a6ddd343ef47ef42f8e765427bf59542380380420b4f4d41bcabeb4181db2b4115d2ec40fd5ed040e51e5a408018e340767cef3ff300993f86321e3f1841c93e7753313daeb60a3d8c173d3cc6da2b3cb0b1493bfa621c3b0bd7433af562d13acf6def39e3660d39b3a86038c382ad388db24338285f063812c0f837827ed5377d550c3693dc6c362d2388
  | 5, 3 => 0x5fecac895ea379c95e63b4e05e474de75e1e71495df811555df6fe805d42fd7c5cd31e195cafa6ca5c4aee4f5c149a6f5bed77d35bea9cee5ba0c7dd5af98b245a95bb935a68ba6f5a3a3e0a591c602c58354bef5805294f57a9fcf6578aac0557877db5572ad23256e84390569899a1553c35a45508eaa454df3f3b543dc0d254366f0d5413124253b27674532a1a9c527e746b5277c493526c19305223bb975157660f5103396b5075f4ff5057e1825049cdfc503cc4845034c017500804e94fe7697a4fad11924f8b68554f6751254f336b804f274d9e4ec535384e95150d4e4b6acc4e38fb994e181bed4dd0ad344dc271224d1d75204d0784394cd75e00
  | 5, 4 => 0x79b9ebf7793dc56c7838433a77ec45d477eaa3cb77cb72c477808294763d782a75dd285e75dbc43b75c997a475ac36877527cfcc7504ee8674f8102b74e7610973f1aead73cbf4577332136172ff04667245252e72438325720750c971ca6c407189606b71836c4170dbeb2070ae75d36f56a2866eb321426e3ddb996e0ccb526d36a8476c4533da6c0fc7446ba015616b7c3a0b6b04525f6b00ea446ad492be6a972bd66a7092a76a3dbfcc6a3c65bd692f4508691687c467fc1caf679a302b6747936366cee3db66a6fe5d65c7f19564a64cf7646d27486457b8d764468d636403262862ae65f562aa54a5625f93726154062f6148775c613c19f460a2f39d
  | 5, 5 => 0x963f7e209591202e94fd92f594f9d0cb94d79e1394a045d993e53e95934013d292514478922184d79210d5b591ce8d6390a927ed909328fc8fd680808f30c5758efb954e8eefc3af8eae93708e399f248d97d3eb8d440aa08d2d13b98cdcad868c8f62828c1ffcf18bd25d828b683c4b8b459d7e8b2f1a608a7cb69b8a58d3508a0ef40b8984d97f8888f43087d2fbec879d77da8751d24987252d928648ea8a8633b2a3862b3cdc858c338684e10c3084c3a4d7848de084845964678306675782f2ca2982e04190829db9168200f11981c637b3817adef68043e6717fae24d87f6306447e7d7adb7e3f89237c8f518e7c5918487c0cc3fb7b9632107b647e77
  | 5, 6 => 0xb01919b3b00858ccaec3bc5baeb53617ae0f396eacb180aeac720f26abce2ca8ab72a49eab6ef72faae88714aae382fdaa5dada3a92f7dc2a919e274a8c6e5fea89d4531a8935c83a83ff9e5a823544ea73868b7a6d5e66da66bd864a609641ba5945feba574b86fa53ba7aea5328aa9a4a1cc16a4445153a3caa814a37086aaa3262faea2d77d66a2bffcb9a27e2ff7a146b396a0d8ced4a037faac9fc72dc29fafc2729f96da619f3473149f2b7f469dacc47b9d6697d39d4d4d419c57b8e69bc4dc0f9b7f85069ae452529ab3252699a73606999aa29e995ffd2399303d82991f8e609916280a98ec3cf8989ac47f983f5190978aeae7976be3e0974a7c24
  | 5, 7 => 0xcf927296ceabf038ce42a703ce3d912fcc9dd345cb38ae1ac95ed2aac86e0180c84b52f3c7b7c5bac77b5de9c6b65d4ec66eee95c658f26ec5f1c97bc5d370f3c57ee0edc3d14735c319d784c2e1560dc27ff097c04aa8d5c0450d1bbfa7a4a3bf6041e8bef0bc29bee00d07be702842bd4e5561bd49ec33bd3a3567bce587d4bcae9fb5bc5523c9bb24e106ba4965dab9feba1bb9cf579ab9c94d85b9b936e2b9835fbbb8aba9edb7c31157b72c2a95b71492dab696c7a3b672ec4db64cf76bb63f9cb6b5946a7fb54ef2aab4c54cd2b4b0734ab460849eb3fe0f85b3f081d7b3ccc674b31338fdb2e70791b2ba94dab22707a1b1947e32b192dc29b033f0e2
  | 5, 8 => 0xe86165f1e76036f2e622116de51011a5e4a4bc1be49a5f45e46f230de42ff80ee40c1d32e30ed408e304b8a5e2912454e230e9c5e1f231f8e1db2c10e1d05f1de1ba6673e13a2eb1e0f99a13e00acab9dffbadd3dfec457ddfe5d4c4df89cc2cdf51781fdf1a1a49dee93c54ded04b94de9cd9bbde4e97a6ddb66aa5dc63bae2db4d22a4da5a98cdda210345d9f24790d9b6e1dfd991bdacd96c3294d90f501ed8a58e97d85d98f1d8363cdcd7c528bfd7720720d6c90fc4d614f41fd603abeed561307cd4efcbcdd469dffed4559f41d40b679dd407a009d3ffd025d3e9c7a9d3c73146d2d875e0d2c7c6bed1fadc8ed1278431d121ef1ecff6cbdccfe27136
  | 5, 9 => 0xff61bb5dff4b0c75fe2a74e7fdde0bf3fdd2d838fd7f4d91fc898e6bfbf9c040fb94870ffb82cfe4fa9f327afa93d200fa68c7b1f9aa4650f987b2e9f987669bf82963eaf8220d4ff7ea2544f7722843f71bbc3cf6f68dbff63309e5f5d94fb7f47add3ff42ce663f4255ea5f3f28470f3a6f279f37185e3f34fdca6f2ddf8aaf1d25236f1ccabddf1bb01a6f1741404f1133c55f00cb30befab03caef24513aeeb6fdabee8ada4fee08bcfcec72a7a1eb3f5f94eb2974e1ead42c02ea3c84a6ea325541e9f5b68ce9e65d5ae9cc01bfe9c8f894e955c923
  | 6, 0 => 0x6d5c6db06bb06a906b91a6f06a86b4d069517fd067a8ac3064a35ab063f6cdb061e05de05d65c5305d08a4b05a5c0d5059ee2dc0559ff55054e9c7d0527f50f050293ad04de24d704d0ca2204cb7ae004c7570904c04ebe04be3e5204a1dcc80492a257047d309c04709ee3046a91ae0459e28c0453e1d40449ae8b042597eb04067dac03ebf4e603e55e0d039e971403792fbc033ebdc303326492032f00e302f1b20a02b40aec029773dd02889cf4027884920267e1a30258faf402574bfa024168cb0224008501c6ad4b014bc24600f8abef00ee908c00d8b167007eb388007afc3b007849fb005e95ac004b332d0047f9d90026b79f00149251000b22f8
  | 6, 1 => 0xd20f8ef0d0908cf0cff51670cf9aa310c9164a50c7c9ded0c5d55280c469efe0bf9fb480bec660e0bdf82cd0bdab2630bd60fb40ba3de910ba267560b8a29110b3a146e0b33b4e00b04352e0afa98cc0af416b80ae0a9b60ab611dc0aa9b4530aa2cf870a9263430a87626c0a5c7f880a39c2fd0a1d71ad0a0bbe02099d55d2099a4ec4098f40110967b64e0943de0909134cc808ff621c08f32ee008d7f62e08abced20896f54a0881d3f008608506085b2b92085acc53085a7af108265c8d081c2d28080ea78c07df8e7307d0354107b5d9a607b12f8c07ada96c079e139d079640c0075c78b70751654d073fa10a073e29920723c123071d706606e7aecd
  | 6, 2 => 0x138293b3131216b1130a42f512fd4c6512f2bf4512f1099a12e96d5c12d70cef12cb3c9612a0b59712927f5a126cd2121264b5261248cd19124870181216be4a1212edd91211cc66120f368c1209c73d11cc86b411bafc9e11b4e2df11ab04f011a11bee1194ac46118a7e5911723c11116cd26e115b3b40113bf2a6113a1efd1139b48d10ea83b810cf42e7109cfdf9102afada1013b51a100936680fe59c630fb683c40fb365d10fa4d98d0f9428400f6ff6020f6984fe0f54e9e10f4b7f560f3f6eb50f0b63060f0a85bc0efd143c0ede47ef0eb9fa7e0e9a97700e91680e0e69417f0e1911b80e1584ce0df68af20dd026c50d94dbb10d6f925e0d585032
  | 6, 3 => 0x19e3982719d00b4819a0ed4b1981758e197e5ef6196ca7cb195d2c08195728c31938597f192738b9191889361901fdb218f20c7a18e0211b18d7fbc518bef31e18aedc52186127e317ef90be17ef694517e779d617a9a2f417a7ac6617a69f2b17941e3717800f75177af52117627c401717ef131717391f16f7bf5416df391716dc805f16db04f816a54fd4169e943e167a9ba116597d231618d4d3160edf12160c8b551609aed21604d93415f8ffb015f380c015d3fd2b15c123761586c0d9155c002a1542dcd7150bda0f14f5fa4714e90f5814de2bb314dac25814b3faac147e440d145c95e01458a9b514532810143e4e881417c17a13e2366c13aebb4a
  | 6, 4 => 0x206144c92059dcea2057b9fc204f70b12037131f1ff4e3db1feed9c61fc9036c1f9ad8ca1f9a1c051f7102991f40b2951ef021f71ed0b5e61eb85b9f1e7fceb01e7e9a2e1e5871201e552ff11e427fef1e1805381e17a3541e0677ff1dee4fe91de32f971da1cb6f1d85645c1d78cb1d1d5969661cd3d46f1cbc53e41cb46d641c9240be1c9097291c7283ac1c6943061c6528f71c361e051c29621f1c1a92ba1c0d5a231bf132cb1bcffe4f1bcef93e1bcdfd4e1bb9f6c01bb74aef1b84fd981b75bec71b5992c81b4e0daa1b460c681affbe971ab2bc441a9dc2201a8de77f1a8610df1a600cd41a301c441a23bf021a1cc3931a1c032919fd7c3419fa48b6
  | 6, 5 => 0x2888a98d28345fd02825f8ed281c2b87280f22da27f4c6f527d328ff27b15d1327b0d718276337a927522a72272e6964272d068726a73e22268dd7a826769d6e2671ac21264c7a112640d4382607fbaf2600384c25fedaa225d256fb25c93b2c25b258fc2594b96b2584a03e25429c00251b597325136b592503a1b124ff68d124df4e52249ca7842497fd6a2458ebcc24519ad8242ebb7b2410e5ff2407d7ae23f4b75f23ef4b252373e1a223496eb82310c8af22b5ac202284a550227af515225a76ca22540d3d2248b7e422476f9b2246998c221a9aa721f6ebb721f0559321e9618b21e614dd21bc1703217970352111e5172108f14920a2a468207e57de
  | 6, 6 => 0x2f33a4a42f1c08fd2f037fa02eeab0682ebf8fc32e8419ad2e70df342e6b86c72e69e0d42e6962da2e62aac52dada2082da0ea2a2d72427e2d71bd232d4c69322d3a886d2d35dbd32ce028e92cdff8702cc356352cbdc02f2cb28e532c958c6b2c8ec3382c8805ed2c7c8b472c52e3f22c07bc9b2bb17a5e2baf1c552b8a1abf2b6f0a062b6b03532b5ceb582b2092b22b0cefc52ad7324e2acd12e92ab3b9702ab2e9cf2a81c4de2a7a04d92a6d33e42a6888382a58c3ac2a4dabe12a4702852a32bf932a311d8a2a1e43ba2a00c6512a003f022a000c7229f698c929ead76929aed19b29aa68e7294f2e80293f63c5293846992928a1cc28ef7f8a2889102e
  | 6, 7 => 0x359b996f356fdc14354ce116354a449c3525a253350b75c234f705b334f0ab0034cf01c334cc3ec634bd92e334aec5c5349209c0348c7ef334683344346158cf34413d48343f3a3b343d3db7340ce55a33fa5f5933f90f6433eeb11b33dd85a733a8c35133a3c333335046f8331675463307bdda32ec5b1032e64ae232e064d132dfd22e32b6cd9432b14bfe327d2f5b32720ccb3262cc5032207efa32124cbd321162e531c15fa5318026e6317aa100316c6b9a316361c8315af5bb3150f5213139f5ee31274298312251c030fb7f1c30bedb8c30b9351930858c02307e3a3d30518a992fecab712fe739492fbf71042fb047f82fa98cef2f862a342f745640
  | 6, 8 => 0x3d0253093cd739413c97fef73c9184a43c80d5823c6eb1183c3fac3b3c3b1a483be9a1293bd5662c3bcc4b8e3b9446c33b6627693b1284b53b03d50d3b02fbfb3adafde23abb77e73a9cd6b73a7dbf433a27c6b13a1c7a383a0f53ea39c6f46539baa24d39a0183439606420395c571c39099c9838ff03b038f771fa38e4844138d44a0238cdb21238c7e76238c382ad3886e3f8387439a6386c8d3d38505e503813ed9637e0ac6d37d2ad4537aad334379ce6b837998a22379314f33777e3dc3750470e3740a0ea374004623723bd62371c85d236eb3aa536dd829436a2bed53682093a367cfcc936305827362d23883623d83c361d2c1c35f299ac35aa3877
  | 6, 9 => 0x4457de104451ecb1444fe8774443362244214075440547784404d0ff43c6f6a643bea4ae439d5c13439737054389540d43653f3d435879ff43279bb14300590942eec98d42b68c11429efff7427bf5954258523d421c5b47421a2bfb4217fdc0420363f041de2f5041bd06fb41bbc25141955bbf418260784172a496415aeab3413fb9aa4126084b411a64854114b85d40f65d47405dd9494055f017404ac3d64014ad944003fe723ffd5c943fc503453fae19fc3fa469c13f241bd53f17a76a3f082ffe3f06fc0a3eeb51e03ee8bb633ee089533ebecbf03ebbd6c93ea2c1223e72fa8c3e5e26d23e4618253e18d7413dcc24fb3d8351963d11a26d3d03fa86
  | 6, 10 => 0x4b66081f4b49544c4b41e56f4b0b17e04afcca434afc9c7d4ae0b1bd4ad3cc7f4ac4e6c04a9957624a13fd504a00982649eccae149c0307f49847c32497e73774958cfec494a5c564911bd5c48b6b0954885f7df48694724486065644857927448459f95483769f8481c977a481af57147f4b73747e7e09147b0d43a47a37985479d62c94796a890479567b64777208d4760c84d4729811e4700889046f8474e46eed67446bcd2a7468430ed467c114a46784f77464e6a77463c2cbc4634af0e46345e1d46058d86460355af45e2a0da45ce452445b0841445ae248b459f21be458cbc99457e481245771038453987cb44f7498744bec81044b670a9449c4f16
  | 6, 11 => 0x526bd3e852238f6b51de610f51d90d7851bf91f951a86884516823125166b263514f01225123d4055117cbc0510d3a9a50e89f7350c338f950c0277150ae5f71506210e75057e182504f4815504bd577504483b2503713fb50201906501b42cd500f30924ff570cc4fe90cb74fd8041d4fcab29b4f9a8e494f6753574f6751254f46cf964f119f154ee04e1f4eb232304ea5613b4e8cf05e4e85d9384e7cbae94e3753cb4e32f6444e31d03c4e267c6b4e24f3c84e0bc50d4de0df564daa36a74da4c21b4d3fb61d4cfa0d594cd72c0a4c9715d64c87f5e84c8409a44c82491d4c45bb624c42d4bc4c296f234bdbcfb44bc0fb524b76b7414b7565ca4b6696bb
  | 6, 12 => 0x5891488f5884d88a58756b0e586093fd58328cb05814c30357f2381e57d8d9b157c1cbc057aeb05d5770e1e25767f304574e93a75738c8965722cd2d56db1cd556996a5c56913b89564852af562ac9f15628785c55fdbeae55e67cec55e5387155c739ac55c2cb1855b5535255814be2556fe4a6556fb8b15541aeef553ea8c25533ac73552b9174550d493054e66bd954cf68425488aae9547db453547285645445fa7e543a904b543431fe543411045416fb6f53f499c553e5082753ba317653a28114535385a2534ab8e45336b8fd532a16bc5301cc4f52ff612152fb62c252e382fd52ddb7e452a6ae46529833e25297ab18528d690b528b6c0a5270d874
  | 6, 13 => 0x5fa683d25f99d6475f6bb3125f4e32875f2cd89c5effaad35eea7c035ee736b75ee3f50c5e9c19425e8560c05e785e9d5e69f0ca5e412ce55e3cb7995df811555df6fe805dcded355d97b4845d874df55d700a055d46ede75d3731075d2a94a75d0c77595cfd162a5ce9bef95c8b63b65c6db3fa5c612b185c54b0425c4d90815c380ad05c1258d85bf230795be1eaf75b879b7e5b5b0ef55b54b3295b44f4b05b0d31125b041bae5a4aeae65a3d40ba5a182ee55a13531c5a0f440d5a0215485a01c40e59e43a0359db28f7598e76475986c4f05984a1ac591c602c58f5af2a58df3ab858d60aa258cd4e7258c5a06658bdbb6f58b945d658b1e40558a681c7
  | 6, 14 => 0x66a6fe5d665dac4f664c9510664c2f27664a7a62663b914765e2e28765cfd49065cc6fe365c9699f65aad1ed653d59ad650c000864e22aa864d0bf6064c6d77564c27ffa64c20715649606a06472568964656f736459f3ba6457b8d76432c5736429fd3c6413ee2663f8aff463d6b6b463ca947c63ca428163a585f6635e23ba635dd2c9635c492c634751b06320e8ba631b7cec63082e6b62fab6b962b513026268b52a6262fc7761d91fd661ce981d61a85c25617b615d61599571614ab52161470706614659b6613a67d7612ebc2460e2bf4c60dd687760c6d0bf60c336cd60af9c8360adbd97608d9b216021db6760068d7e5ffc52005ff527345fa71300
  | 6, 15 => 0x6cf427476cd889a86cbeada46caf0d1f6c90c5d16c7eecf46c6350ff6c4d91ad6c499eed6c4533da6c3542b36c11f7616c0fc7446bf4c8ef6bd590206bd4b6d86bb351d46bac49096baa51806ba973c26ba7d62a6b7c3a0b6b750ce16b4e6c3e6b38b5e76b32515e6b0375f26af3da536a9131aa6a6c8b746a59c2696a51107d6a4a1d6a6a332afe6a3216a16a0b7b6e69ce120269bf549169bf2bb569904ec9698bd5d06971b522696f4e1b695ec3066952e3cf694f2362694d01df6944bcec690793eb6905446068e257af68abb7fe688a1a08686b5a1b68596dcc68443c3d681ddbe967d9f28e67d5896a67ae2a0667aa0866678cb94867108fd666b5330c
  | 6, 16 => 0x7402dff273fa5a79736fae1473610fee7335d5f272ac6e7d72a825a272992d5d7287d195725bbf5472547cce724580d5722798b9722046f471fcea2971e9d8e071d8eb5e71bff55a71bb236d719c4e5b718f5a99716404f7711f694370f58ce470cbf5c070a1859e7084e85f70684c5270619c7a70538b68700d937e6fcfd8016f9a4d206f94cf206f7a12c66f62dc4c6f40d1d86f359c266f1814726f0d190b6f07d5bb6ee5fd676ee0fa866ecb6b586ea6c64f6e810ec46e5fcce66e5339d36e5019a46e4020fa6e1e97fe6e1c860e6decada56dd141616dbc8c6b6d87d8706d874aa26d7e5c546d75403c6d51290c6d38a53e6d04f3006d00eeaf6cf443de
  | 6, 17 => 0x7cbde2f17c961ec17c8d51b07c42295b7be0d6677bd06fe97bce93987bb643587b88ac747b7c3e447b5afa847b0c26657b05ef737af58d5b7ace37bb7aaae3897a997eb17a7cdc7679d474d579c6337179a7e608799728a6798a9fc479327bb2792d0d1a791be73378fcd70d7872bda2785fa6327838433a782415f1782206cd780088c677daae6b77c55aac778c06a47780fb4177624413774b0ecb772b89f476faf05676b0399c76a905cb7661243976584f427635a7dd761f23d676168e6675f962ef75eb968475dfc5107568f79d755df33a755a79807527cfcc74fb665074a56e4974827188744c41d974475de9743df678742ef8db7406109c74056be1
  | 6, 18 => 0x8490d644848de0848441018483edb6c183c89d4883bc7003838db62183892e768380696e82f7afae82bc605e82b3a394829d365f829024de8271b1c48260f4378230654a821bd6e08212a17981d5018b81b95e8581b3650c8164758d813f2d60813536ab812224a0812015518109ff1580dfeefc80da4cfd80a5e15180983ddc8076d50680496b597ff6a2d57fae24d87f642b987f4e935f7f25f1db7f1777117f147bfc7f042df97ec307d97ebc473f7e749db47e4c53707e3a429f7df47f4e7df3de4e7deb6e807dead1f87dd684707dc165867dbef2477dad7fd67da631b27da513db7d9eb3917d896ae27d85c2ea7d175aba7cf8cb1a7cd4d2537cc0b86d
  | 6, 19 => 0x8c1993098c0f72138c0a9f328bd911b58bae74508b94e6418b8df5428b6995a68b6093968b20802e8b0b13738afd01478ab0bf4e8aa3bbea8a7cb69b8a593dff8a5485bd8a36bb0a8a2f0bc189f99f2b89f4a08989ef0d2789e7bc8d8989ed48896611f289521f458911fc3e890f898388f94bde888c49d1888103bd88353a1c8830dd4b88263da48826236d88157aae87e0301387c473cf87aa95b5877a72a2873f833087191cef8707b28d86ea582786e8590d86cf0d1286c846d18688b2068678980e863c52008630416885e6d6fa85e5f49685c28c4c85924ae3856e517e8561ada48555555c85520b1d851f3cd585170f2b850ecf198500f488849708d5
  | 6, 20 => 0x9430b97b942750119413488a93f26c8693d5679c93c59c2293bbf4f593b36f8b93689444934013d2931e2abe9311a7b392e6972992de4a8492d58d509297fb5292514478922d10e8921da36c91f51a1c91dac50e91bf77f9919f34d39197f1de915d347f91586d8791230adf90f74d8490e8dc4d90e5b2b890b2909d908daaa690765f51902efd15902d5b0c8fc92d168f89f0808f7338528f6d44288f5085748f4dc8cd8f3e57ad8f33d5d28f1414ba8efd31c88ef3b5ac8ee9e74d8edbe4d18ec5c3078eb833058e984dba8e6988f38e496d6c8e456ddb8e1f01908e1e3f138e19a2948e1008d68daad1ab8d9e03038d4b9b6b8ccdc8ff8c7bbc128c5b51aa
  | 6, 21 => 0x9d709db19d6821b19d4cde2b9d04818a9ce8fa0b9cd0642b9cc921189ca7301b9c98c4d39c78080b9c70c3469c3e8c879c29610a9c2915af9c2807f49c0315849c0285f99bd83f439bc5371f9b9080d49b833c229b7f85069b7ad4ba9b720f3d9b4c36999b2837f29ad6f4829a833e0f9a6b29799a4df7559a42f02f99e9d8fd999e962f9977094d996508b4995ffd23995f446c9953966b993ddeb8992c4bf998f6549998f3820498bcf9df989db145989c351898846f0a9883db0e9867263297f7ac6797a6512297738201976ebc4796f3f9f896df69659676e13c96221b2195d61dbb95d47bb2956a5a7b95243caf9508971d94dab58494c919ee94748377
  | 6, 22 => 0xa81a78cca7e90f7aa7e88edda7be7d27a7003576a67a4655a678d2fda672cc17a6430309a63cf8e3a638fe2fa5d19ea5a59749c6a57dc87ea56531e1a5595382a544ee36a526474ea4e8e1e1a43d4965a414c3d2a3f1bb7da397dca4a386c0b6a359b614a3575a4ba33ad223a31bba80a319ed80a30b7545a2aa9003a294da2aa277b86ba2719fdfa2679424a2617d36a247a78ea225b8b7a201a62aa1ff4e3da1e5ad2da1c6e32da19148f5a17dc1c8a1751e8da1357bb7a1043f25a0f03f3ea0b8d782a06c22fb9fbc35f69fafc2729f780cee9f64b6dd9f530a4b9f0665129e96153a9e40f7b69e333c499e2dbe589e2970999de983ab9dc071919db99ad4
  | 6, 23 => 0xb12afd51b10a7c71b109f906b0d994c9b07e27e4b077cd80b070eea6b06b51fcb0671e5eb0513e29b03b1c5fb003d03dafcf69d0af897c06af654899af3bade5af0aa068aeeafebcaed79866aec146beaea39eaeaea095bfae9c3838ae90db0dae84c024ae7d00e3adff5873adef9647adab1850ad47b6daacebb321acdf7ea9acd99b96acd67a8cac3d0bf8ac23770babce2ca8abb9e90fab6ee287ab2de287ab16eba0ab104e2cab007428aaeaedbeaacb691daab68f95aaaa98c2aa9dc542aa686ebfaa28492aa9e5c256a9dfc1b8a9cbb650a99b7138a9977747a97c1302a970ff98a94dcd72a9224b24a918f247a8d4115ca8857aaaa87983a4a85516dd
  | 6, 24 => 0xb8f869d2b8dc5f9fb8c652beb8aee9c4b8a44966b89cfd0db8714e6fb86b4037b85d5b0eb82639b7b7c9a448b7bd58aab78f450ab76ed194b76a0bedb7672aa5b757dc7bb749d50ab7113bedb708a9a3b70799ddb7068820b6fffff1b6bea379b6bd90a4b6849c66b655c0a5b64cf76bb6292977b5aaf0e3b5920b39b58bf81cb57b4c84b54ef2aab54092b9b529dd40b51cfdedb50f60a7b50332e2b4686764b37af815b3501e66b3285cb0b3173eb0b2e76adcb2e629e4b2ccc738b2ccb0a5b2cb3aa1b2c175fab27d9b32b2513d8fb21af600b214a86eb21379fbb1ff5f29b1f28e9ab1e3f9e6b1e2f250b1b26dd7b18dbb25b1800259b174842cb17163d7
  | 6, 25 => 0xc34406e5c31c6290c2c6c31dc2acfeebc28ba3fdc2619df0c2549486c21d4508c1f77cb9c1d915a9c1c70030c16aefadc163a421c15a5e91c159ac2bc1597537c1293455c057dcb0c054c534c04aa8d5c03c1a33c034e9f1c00e030fc001fad0c000a180bfe89dedbfd4a007bfbbdf42bfb30211bf9108d0bf48e0dabef9cd8ebee00d07bed2e863be36d43abe21d293bdf7e538bdb218bfbd647950bd1e4afbbd15572dbcfc8b9bbcfa5819bce94946bcd2d4d4bccec179bc96641abc6a1a83bba0f8dabb969c62bb52e545bac4107aba75cb0eba68db5cba4e19afba339d20ba0be16bba03252eb9f7b83bb9aeb3f6b9835fbbb9695cedb92ef280b9014745
  | 6, 26 => 0xca2df395ca1f1a87ca1112cdc9e71b01c9ddcd5cc9cc67a8c982bb16c96680a4c95c75cec9479c46c9473f5dc9413e94c8e35dbbc8d5555cc8d25efbc8c11560c8874e18c87cd93cc854b586c84b52f3c81fd297c81d7169c81aa497c80594b8c7f4ddc9c7e00441c7c739eec7b7aeb6c7b4ccabc743a29cc72f8917c72f4d6ec703ba5bc6c4bdccc6b0bde5c6af7e5bc6a587aec69fc17bc69f2374c69a7444c6871d18c66eee95c6657fb8c626c05ac60d2c35c5f533f3c58eb160c54de27ac53a8182c50bc5fec4fa61aac4e7f1d3c4d65968c4d0488cc4c93b16c4c83599c499e8aec455b04bc45040fcc442cc2fc411d583c3f33c02c3e8c150c35e9056
  | 6, 27 => 0xd088fd25d0771b12d075394fd028ed66d010df88d00dc16dd0063465cff3c6a8cff21666cf9fe325cf619863cf5675d6cf5135e3cf301675cf0eead8cf039674cef8b3a1ceeebceccedbf343ced5f299ced10f1ecea7a038cea02713ce9df8d8ce99753dce749a89ce5471fdce1dc8c9ce0f4db2ce06f2b6ce030975ce02f19acdda0e16cdd589a0cdb44059cda92cefcd9233cdcd76d6dfcd5c6867cd287798cd0fe32accea9e1bcce89966ccd4c706ccc6631ccc9f0dfecc9c67fccc341514cc2be8edcc281fcdcc2086afcc1fd94dcc06486ccbf91155cbf6aa7ecba8149ccb7aebc7cb483c17caeae6cacac6fddccac508a1ca9f85e2ca9b5895ca5dd79b
  | 6, 28 => 0xd7db332ad7b92f81d7b3256cd78df30ed782366dd76d37a2d72e0afed71f8aded710454bd6b821f5d69581d4d6800490d62c7fa5d5bd9889d5ace93ed5acb183d57dfa10d5632aa8d5545f4dd52b7480d516027cd5145689d511c220d4fe6ac1d4f90971d4d667dfd495e55fd48766e8d4809f8ad4699934d45cc434d436cf52d4321e4fd429749dd3f5d841d397cdb9d382fc13d37e4266d342cdbfd338ca91d32c3465d3083581d2d4658fd2af24b9d29a4b31d288d398d27124e4d25351ecd24a5c85d2341fa3d21de24ed20f5e90d20a72c2d1df0b4fd1b69e5bd191dc10d1533eefd1473c62d110dd83d104bfa1d0fed55ed0e63ad1d0b135efd0a46cc1
  | 6, 29 => 0xe16282bce108ba34e103af6be0e84fe9e0dc0cd2e0cb2df4e097d0c5e094a693e06b033fe038718ce0275f05df81022cdf7681a2df53746ddf53492ddf136423def6d38cdebfb73edeb0901cde5f4686de3480bcde093b74dddb76f1ddb245a9dd5472a8dd4816eadd3825b6dd2ef914dd13bf13dd04c06cdcc670ebdc986bf4dc732d96dc17b00ddbea6988db7af9dfdb6b6f8adb4c1e21db46c6c6db382d48db240d4edab80914daa9c564daa44bd8da3d8f20da103fbcd9be76add9620a97d9603b35d94e6c82d9401faed90eb8edd90c5e1dd90ad4f0d90a7895d9084435d8f03c11d8ae9d70d874b6fcd8614466d85d422bd83fbbe2d8333dc1d7e89202
  | 6, 30 => 0xe9d98eb2e9ba1a49e9a2796be9953b6ee959bb20e955f8f1e9494df9e9228601e91d64e4e8e1be33e8a51adae8a3732ce871b0c3e83447f1e82527d1e823bea0e79de25de73a987ae6f764f9e6f3dd8ce6c33bd2e6c13314e6bbe961e6afdadae6994e34e68a500fe667038ce6352adae623ff66e612cf56e608b658e5f3dcd0e5eb736de5a19da1e57522c1e56535d0e54b9b7ee5494743e4b995b6e4a8ac86e4a554cbe46b313be4691c66e458c67ce4134e42e410a71de3edee1ce3dba162e3c9eddee37b31c1e373eeaee35fdf58e359dd65e34348bfe3269a00e30ed408e2e04905e2a460eae23b4e6ae201e50ce1cca3f3e1ca1e8ce1bb1f1ce16d937e
  | 6, 31 => 0xf3d14e57f3677490f360de44f35f2646f355f451f33de023f3151073f2dfcd8ff2dfc1bcf2a97fa3f253b7e5f23f7728f1ffdc8bf1f2f049f1d39f90f1cc68d0f19eca53f17d65edf1692000f155e33ef0ac70bff08f4444f0773f73f05806a4eff47388efdf9423ef9a9990ef80696eef532941ef304840ef146dddef141a4aef087ffbeeedeb4beea3dd90ee7e0671ee7cb39bee40bb83ee109fc2ede0a3c3eddd97c0edc57d8dedb271d1ed68ee97ed38ace9ec73e126ec604022ec57ffeeec53cd85ec2c7eeaec2843caec25d390ec1b31cfec0d6e24ec06a5f6ebff514febd114e4ebd094a0ebc72e12eb3157a7ead42c02eabcf59eeaa9104fea5e36bb
  | 6, 32 => 0xfad240c7fac61c12fa827104fa81b775fa802e48fa64acfcfa4d92c9f9e45291f9d50ba3f9ce4aa8f9a73f74f983b390f973046ef95c34a5f95b3a6ff9399c7af90e9536f9034c66f8a473fff894e436f8888720f8765496f84470b4f8220d4ff80adb2cf803443df7e26563f7db919cf7cd2ccef7bb296af79be1a1f78a4d77f7560a7bf7172cc2f70cb1aef7050a76f6a9d082f6a9523bf6a0f4f7f68f667ef669945af64471eff635b7f6f634499cf63145d3f627ac43f61738a6f6051e6df5f5b6bdf5f54933f5c435bdf5bded48f58b6c46f5624733f51efb6cf5093a99f50371c4f4dfeb9df4d43ffff4c5b724f4c12a7cf48b6e33f439b9f7f3f20921
  | 6, 33 => 0xffdfd8a7ffdc09dfffba3704ff592fe7ff240698ff22893efec97e3dfe97082afe85185bfe199f2afe0c92dffe0ba313fdf4a2a0fdccd4a4fd98688cfd784d05fd744d74fd73a413fd68b1befd61e638fd430247fd3b5006fd03f230fcba237bfca40623fc913a38fc204838fc09d64efbb5788dfba0428cfb88bb32fb6d302afb4872a2fb3dabdbfb32b020fb254b58
  | 7, 0 => 0x6c644d906a93f0606a31a4406a2a037068d4b13067a8ac3065b88aa06465de5060d968705cad42105ab6a770587ba440551f2ae0532d23704e13ce004de24d704ddb5730499b2c10483261b0463370a043c1e4f041cbc31041ba119040dd74d03fca73d03f28e3f03dfcc3803df157e03ddb4b703da36c403d54b5403d42f3f03aca4ae037feef90371beab035efaa80341fd4b0303e9c302a36d9d024afa51021a30de0214279f02137a5001b60d1501b3c5c501adcae4018f91e4018e690b018d297b0144fa480143b54c0139d12b011f243300fb7f9100f8abef00ebdafa00cc52f700bcc88900b510d500987829007eb38800252651001492510005b198
  | 7, 1 => 0xe592e150e5684bd0e4468b30e41de8b0de050250ddf3a3b0dde4b6f0dcca99c0db9bef30d9b2ce80d6a41550d4e74ae0d16ec7b0cfdf2310cab27dd0c4deed10c3025590c2d1daa0baf26cc0baab07b0b71f4c70b52c67e0b2837460b2284d00afaed940acb52490abbe4cd0a79066f0a5db90d0a03957009f7460b09d41c9d09baeccb098a34cd098807b8097f4255094b711c093a4f3508f2644d08cb9ce108a6cd850888e5a708500e2a0835910107f9458e07f8a01807ccb65107cb813407c8d1c207c3669907983db6078c5152078828ae07850d32077cf015077a263207439307073fd0d80735b00807344a21073325e00712cede06ee887a06d1977a
  | 7, 2 => 0x14dccde814c6220014c1c47914bc04d614b7c4bd144955d91444c7db142e49d61425a526141e218313fda56313eef65413be398213b009e013ad7a42137535e3136786d4135c68c2133bd655132b161a1308d35312f1c91312af8f0b129002a01288b0461275461a1236eff1122ebf77122391de1212edd911dbe10811ccceba11bb263e1194d57e1194ac461185825a117d40391175279411514c77114ab62b1148fe2d113fcc381127b80a110f9da310c9a576108dfb00104dd56b0ff4d18d0fe9b4720fb89c5c0fb640b70f88a23a0f7daac60f52f7e70f52f1180f505f990f4449ac0f3fbb250f342ea80f27162b0ec114e20e791c2b0e61175a0e5b6182
  | 7, 3 => 0x1acfc10e1a9fe78b1a8dde0a1a83ee8e1a7690e11a6b10fc1a528cec1a1c03291a0fd8341a0a201f19f26b7519f1274919c4d8d119729319195e48381957081119324a89192783c2191c8807190f233f18aff3f9189eabce18911d6918820b06186b8f5c186a062f184e84e3181b6ec818164e4f17f14bac17c0c8c917bee38a17a69f2b179a106d1783d36c17681054176707ad175242cc17460c8c16f86d1d16e6092016dc805f16c7550716c4ecbb168e4be61682538b167ebc1d16420dfe1635ced616295c7e15fe66f115f4f61115cc3d4a15c5698315b704b515a2c2eb159966f8158ad4da1585b9881567627915653d6815613a261546cee014eee25d
  | 7, 4 => 0x22a81639228611c722670883225a76ca21f84f4421f0559321c08c8521752651216592fb216307a3215c2f812156469b213f14b7211c3c792118d8ca210940e420e5450f20a9da7420814bc4206d00e3206032062051b98a202b40b2201d447c1fce16b31fcadddc1fb085321f572db41ed73f901eb906901e9a33da1e82e74f1e73f7591e6e6ef41e6345d71e1c09df1e108f861e05f2111df4fadf1dc9b08e1d7f2fa61d6d20af1d48e0fa1d3e982e1d2f26441d1ff9bc1cb356241cb305331cae27d11c7283ac1c60b0121c0377111bd404c41bd07d241bb82ee11b8240731b7bcb871b5e255b1b4bbe1f1b2cda2e1b28d2581b0cee2b1b01564c1ad093c7
  | 7, 5 => 0x297400f8290d0a7b28ef7f8a28e07b21289b697328938c3a288ca76e287c3b2a285d0825281a6ae62817f98f27bf8f032789306227872db92761c81c275a273d2741e00f272db5f026f3c2d426f3378926e93a0326e6f1df26bfc63a268dd7a82663c3e1264959b12640d438263eab7e2607fbaf25f87f7325e5f83b25e269af25cfa0f025c7bf3b25bf9df125ae656825a172b725a09b1c259b0773257d279f2571fe822507dd4b24a4de90249df047247eefe4245dbecd243ddeef242944c223efb98523dcc04023cc8ef023cb2a4223b178ee23ab3eec236ebaf8233c06a32333cdd02313969e22ec6b9422c3dc7a22b1a1ff22b12ef022abddb322a97567
  | 7, 6 => 0x30dae18130cc7bd630c8af5d30b5147d309eb8c1308a8d7e30825b7b3080bc5e307c5741303247ff30056c062ff39f242fb4080e2f9ebac62f8af3d52f7456402f5c13f82ee6a1a12ed45b9f2ec99ef82e70df342e1f778a2dfd8d012de811242da174432da067992d9d3db82d8a2b0a2d8800f82d7e00272d727c8c2d0147e32cf45da32ce31b062cc81fd62c67e4362c51898f2c3674722bff5cb52bee5fc72bdb5fbd2bc334592baf1c552b9f72c22b93415e2b4228192b411ce62b08aee72afbe5a92ae9294e2ae3339f2adb479b2abf74ef2ab937612ab0e0152aa8dd792a7126642a70a8f02a6888382a21282a29e3d32f29dfb61929bfe79b29a8bdd2
  | 7, 7 => 0x38069b7a37f910a137e4209d378ac5323763510937410a95374100aa37223166371be021370638d336d73a47365ffa153645d967360ea90e3600279135d968a535d151bd35ac22d835937adb359318f73565382e3564cd08354e07fd354c5427352a7ba0350d185535017f8434f9af3534c4dcdf34c3851934aa393b34a7d0ef348f27bb34886c2534824e4b3464738834289e6833eeb11b33a2dd74339643cd337098c03327db9d33102a5c32f5b1f632ec5b1032dfd22e32bf0f6a32be68f6329dd293328462333270438c323cfff73228266f32176792320f04dc31da15a731bc306331828063316e3c87316c6b9a315af5bb310be6853109819831068344
  | 7, 8 => 0x3efbbcfe3ef2c9303eba0a033e9e9afd3e8c7c4f3e7d21eb3e682fc53e4fe5173e43b4d13e4191e33e3948983e2a98cc3e0eb9bb3dfe163c3dfd3a643dcea44f3dc5aefb3da547b63d9b84013d8f351c3d8524413d35d18c3cd9f9de3cba8dcd3ca233863c771e663c6f81ec3c4497623c4249073bfbc27a3bd827d03bd5662c3bd23dc43baf8d7b3b9777a23b8ba3563b62a3043b43414d3b22fa393b050e923ac40a993a7a6f103a77570a3a75749a3a48df3c3a1efbbf3a046aa139f7320a39b580a5397efc373977cb6c395f96ae3946c71738f9f1d038e61ba638e3f667389c942b38879a07387cf532386105133849e4bb381e8e55380d96e93809a3d7
  | 7, 9 => 0x45f3d85945e42a4f45de9edc45ce452445bec02945bd00e645ad53a8459b34fa4566e4914564a47d45493aec45433271453c0259451c5fcd4518414b4516de6e44bec81044a2471a449c5ec3445b8408443651f84405f1b843e8b28943b052f243b028d8437e9152437a468b437932cb43660d61433dc74343358e7043133224430bde5b42fd434042eec98d42ce1fb542cae763429a9f0d428a25ef4281d551423d3c4e423ae50a41c764f341be98b941a4fbf64133469f41055e2c40e705af40cbaaac40acb21b40657b4f405d427c40557fc2404c164c400633024004728e3fed51263fe0c39e3fd339723fcfecc43fcdca783fc6f07c3f66d0453f1506d3
  | 7, 10 => 0x4df9f5914dd683584dc9b5e14dabd0274d9a1fdf4d70021b4d5aaba94d4eaa9f4d05e0e44ced57874cbeda754c9757d44c87034d4c4c82ac4c4773204c2e2dab4bf313a44bdc9a504ba676e24b7565ca4b5b950a4b2460544b1336884aee95694ac781234ab175a44aad9ff14aad2e1c4a9c663a4a97e4d44a6b30c84a04c69849f1948249d9a00e49d8c6ff499b5245499983634985e5aa49847c32495fe91e4957497e48e93b5348d8910148c22d9b48c10a3548b6ead0486b9cc54860daab4859eb6048579274481c977a481af57147ea9e3847d4af504798a982477433fa4735758f46eae78446d957714691e89a465dfdcd4628e160462101e545faf317
  | 7, 11 => 0x553eb09b5539a68b5529dc49550d954954bff8aa54ba88d2548cc5b5548c96bc5466d4b0542c26ec5416fb6f540bc72853ae3ed35394105e53857156537f0d0e5359b3fb534f6bbe5336b8fd530f7a3a5301cc4f52bc8da352b8d9aa52996d675297ab18528cf084528622d35271494b524b30b652368d015227159e521c231651eb337051e4374051d54e5151c75d8e51c02e4f51affe5e51750ba6514cded1513a1edf51004d2d50fb838c50d632f750d022c950bc4138509d684b506ea1c95048a4f0501c3f0f500480924ffb3acc4fe884164fadd6df4f7da1224f47ef4c4f23cdd54ee557034ed6a6994eabf50f4ea2fe414e42b01a4e2ff7f04e2af682
  | 7, 12 => 0x5c8c99095c71e0035c5f9ddf5c47feb95c4617e25c12300f5bb9c0fe5bb789ce5b9be8b05b6d297d5b4487ad5b26af105af33ad65aedd26d5aec2af05ab8a9c85a83b6975a5f46385a24f22f5a1b567d5a07365859cb464e59bf3e13595af484594545ac592d6d0e58fc5c9c58e5b7075886ae9e584ac7a4582e833e58119e9857d50b7557c41e7d57bd1bb157b0cc4c579b0a8c5790cf045789f01b57897c4a5786818d574a3c0757418df9572f07a256f73cc156f3747f56e8db97569fd4f8567bd343565e118d56566524563b7be7563a36375626438a560d6b1355fdc57d55f19fd655e3586255cd3a7555ca84545583620955825803557cecda553ebd91
  | 7, 13 => 0x642fb806641e36046417ee4563ca382663a054a9639a5bfb63877279638276f16363145663609ad2634f7dbd633f989362e1216e62b5130262b1b16e62a89ff762780c986245d4796241b5f762415fa3623567bb622d0e09620b185c6202dc1a61ef1f5f61eea8e661c7627361a87c95616dfee361670805614251e66123394760fd5a8260eba85360d9c79e60d99d8460d5ea6c608f820d6088d7de6040b8566006332e6001d5a75fb39a9b5f8e30995f6459b65f5c7c7d5f0fe0325f043c6c5ee0352e5ed1d7c75e531b045e349bbd5e0129b55dd47c0b5d46ede75d2da2335d017f515cd2934a5ccd4f9f5cb2738c5caee87e5c9b101b5c90af7e5c8f60f5
  | 7, 14 => 0x6c212bb26c1cce2b6c0ecbaf6ba2e3c56b7feb6e6b6f74586b47c1046b298e046b2864856b21f2666b21c4956ad97ffd6ac103f16a9e878f6a80edbd6a5e2e496a06ec336a01089d69d6d8ac69c0cc8069aad33969904ec96985d50269548d2469506ea26930df5d68e6a22a68e6746468e057d568d14f8f68bda46668a31cda689eda7668832f4968615e39684b70a668361fb8681ddbe967f16aa267e8804967e8562f67d6a2c867aa0866679d177f677e5f126742a7d3672e598166aee1236682c6ce6680be2a667312616658320f66531f0b662141df65b4cf4a65873ab06518d08c651670c3650bc90d64ef0a7e64c414f1649606a06465e9316438425e
  | 7, 15 => 0x73eda9e673b11193739f2b39736b23c9736679af73599098732b86d6732194cf731d845a72fae8f172d86db472d043c0728293f2725c5d4b72579b0d72246832721801ef71f97bd071ebea7c71db444a713d5d89711d249a7113eea3710ef20770cf852b70cd5ae470cd1cdf70c78fcb70b7ddd070b6a2d3708a83af707543f1706563f47062fba8705ab05b702ad9376fc2e55f6faaf30f6fa312836f7696206f508a4a6f43ea976f3fca9a6f0dabec6ef712816ead10e06e9837586e69550f6e3ce54c6e2c414c6e19f0676e0a48e06e09f0ed6dc1dc046db48a826dabeb1f6d8466306d84318d6d72199c6d5d19f86d51290c6cee2f236cca26066cbe2a81
  | 7, 16 => 0x7de629e77dc7732a7cd453ea7c9121957c85f1297c6f38a77c2b04cc7bf632327be0d6677b7c44f17b6734f97b2108ee7a578be17a5716df7a273dd17a21e2b77a129f1079d6185279cbc2de79b8d5a179aa9ed17999a798798a1c5b797cba9a79717365792ecc97790df8a578f708f978e63b3a78a460fa7873094278389ad57821e3f2780206cc77fd2b0377f91bf477d84c0477784e2e7772fc0877709cd7776e7993775b76347759a961771e7005771e382076a414e1769bbbec768995db767b2076766eb0717668e036765f42f5761c649775d1f9dd75c01453750ca51474d6685b74c4f4bc74a817af7480d247747ec105746d4f6b74587c4e74125043
  | 7, 17 => 0x87d4a50f87a9a46787583bdf8738fb4987276c6e86e005b086b039ef8670145a86680667864345b385c3ca758589477e8574e552851adf4e84917cef8490d6448455f69584366cf783d855cf83b647ca83b341868394a9d48315c73282cc028f82bbb30e82b0af5c828b485b826f4ff68263bf7c826157308243cba1823e560d82389025821c9d5a81c08e9b818f5ddd814a10338147aab0813536ab812d517a811c6c58810ac0a1808a579e80467aa980184bef800872337ffaba187fefa6ae7faa46a77fa181447f51bf777f348d087f30deed7f18940b7f0febd57eeda02d7ebc473f7ead0eb47e97957e7e8178267e59ee0d7e3d243d7df065657debd82b
  | 7, 18 => 0x8f4ddcde8f35c2358f295bc48edf64cb8e3df0cb8e3d634f8e29d7d78e032ec18daaa0f98d8750b98d8425078d7ea7078d4cb4338d11a7158ccad26d8cb5433f8c8726568c8473f68c839dfd8c4b9b6d8c39f18b8c29f8e18c1735008bd6858c8bad13c98ba884568ba664528b8f54ec8b8379158b68343b8b55b5f88b33bd8c8b0eb3688afce5448aeac6968ae860ef8ae70e7a8ae403688addff2e8a7a9db88a389d958a2f0bc18a0bb91589fbcf4889f99f2b89dea0d689dd480289bf680789934ba98991ae11898ea18f897fa661896611f28940cc2b89384425891c294588ed4dd988ddb23a8869664f8856635b883ae8648833f5518827a7ae87f32b42
  | 7, 19 => 0x9b0132a19adfe94f9aa7bad89a7ff6a89a7476f999ba47d09972845b9944d26b990e95b298f6549998f5fe4c98c4c27c98b80fa2986826a99866b45d981060a698056a8897b00b58979765409791bdef9781008d974d2156971c53999705bf1a9691a5db965c958996309a1396221b2195cdd5a69575de8b956ff4f1956ad328954c1bfa949a11839492ddb2947c97ec94510f6094422729941f7fc493f6927693d56e6b938d5b47934451679311a7b392fb6e8992e53e3792ddd806927a6ffc92646ea3923619c09227ce5f91ecb7d99190d7d4918e7986915985fb911fadd9911f93a290a405ea908305449071a97c903e54b58fba4da08fa4fb548f793280
  | 7, 20 => 0xa7d1e605a7d19474a7352dc1a717833da7147ac5a707a43ba6a91b0da6904805a61f1203a5ca07faa5ae4bb6a5295b17a526474ea4f6c58da4f18a74a4d4300ea4626ff5a449eecda42ea023a42629e7a41a194fa3c386e0a33be304a30914bca2aa9003a29e8063a277b86ba23eb6cca2374eeda22ce2b4a1f6e937a1c6e32da1abc75ea1778e08a13f7d83a0e18795a0a63845a09fc8efa05b89aba04acc1e9ffc79609ff515579fbed9729fa3366c9f9d3cf39f1f0e929ec9c6e39e9e79ad9e8fb9389e71a95d9e672afb9d4e037f9cee05e09cdc8e519cacdfc09c902e479c43152e9c26f96a9bddb6359bd7bab99bd4a9df9bab3d6d9ba8ca2e9b900999
  | 7, 21 => 0xb1a5ccdcb18db9fbb1526c2bb0d183e5b0c8226bb0bf6537b081d339b03b1c5fafdef203afdee24bafbec6c4afbac733af94802eaf897c06af81c9c5af46e0bfaf0ce2c6aee1256baedcbf88ae603738ae49084eae40f7faadcd7a96ad8eec61ad73c9c2ad4c7c09ad3a5d5bad3811e5ad37a0b4ad36c015acfdeca1acdd8d93acab26bbac9aea20ac5360daac2f45c2ac08d977ac0816faac037a7babf9e0bdabe1eddfab94a992ab87daeaab550ef5aa668231aa452991aa1370f5aa036af0aa01a329a9f47719a9c2e99ca99fc019a9984c37a9816701a9536d8da8efcbfaa8e6779ea8757e8da85db265a84f1e24a8382814a82f164ba7e3b322a7de7870
  | 7, 22 => 0xc0c8e1f4c09467eac07b4285c03b98d5c011214ec00f909ebfb0bb14bf9ec9f1bf1f539ebea3cee7be1c8973bdd2684abd8aa715bd4a1200bd3a9077bcf03cf9bcf02e12bcb86fe5bc8b374ebc3d97dfbc1d3206bc1d1430bc134880bbd376a8bbcf9297bbc6376dbb657160bad421dfbace50b4baa1a551ba910802ba606b29ba5a9b2dba11dfdbb97a58bbb96c89dab9695cedb964aca1b86d15f6b7ec3a94b7d3b0e4b760e134b749d50ab7491c53b727b69fb6e02c80b6b718a2b698dfa2b6967739b66db2f5b64e4806b62871f1b61f16c7b60d800bb5e1844eb5902909b5757aa2b52edf34b4dded9cb4ddd1dfb4c0d9ecb487e28ab2df328bb2d9e540
  | 7, 23 => 0xd04cf1bed0063465cffd51e2cfe93710cfd785f5cfcdd1cdcf5e5c13cf1d2820cf14d538ce610c79cdeda824cdb941b7cd7353edcd6ea9d3cd63cce8cd4f2080cd2585ccccf280e1cce43bdfcc8a6da6cc86101fcc6e980bcc40c275cb9da282cb0a1549cad58b08cac05273cac00df4ca231198c9a948cac9a3c0f6c95e68d2c958ba6ec8d4c5a5c8b54104c8a0677cc8718533c85246a6c8122111c7f30247c7b58e37c785491fc76cf62dc765eae9c75ad77fc72544adc65e3b39c60450b3c5e2b97bc5a8550ec4eae811c48f46d8c462aae4c3e795adc36bb496c3101f35c2e887f9c27a55c5c255cfcdc1affebdc167bf21c1438dfbc1413232c124aa0a
  | 7, 24 => 0xded9d2a8de41b497de3e9d1bde3480bcde25f21addf7daf6ddea7967dde75179ddbe77eedd9cd9f8dd32b8c1dcc83e9ddc20ac21dbf3b568db31204adad3212ddabcacbbda803c01da53f26ada19a2beda10a257d9fbc8cfd9f7d6d2d93cbd2cd8efac19d8c633b0d8b638d2d8ade861d86ead8cd8455461d7f5b952d7e19022d7cb19fdd7cac01dd7806269d76d37a2d703b661d68e214dd65b2656d64732f5d5b9dda9d5847515d5791cf1d558a97bd553e3d4d4f2818ad4f171c4d4a7688bd436cf52d3f2f48ad3eac63ed394c8cad375d003d338ca91d305e4a5d2d4b27bd2a056a9d2877f7fd20f7cd6d144c328d126a029d0fed55ed0b51288d0677319
  | 7, 25 => 0xead47602ead2714dea8a5dbdea1bf58dea15c0d4ea09b134e9e08265e96a3721e964c3aee93213fee8e8897fe8aee088e8aa366ee847af82e817cb7ce7c7a543e7bcc94de7bc1e00e7b655d3e76c92fde75621b1e7464db5e731742de72b167be6cd35a2e6aaed47e63e8d6de63d6335e6352adae6074950e6047c7ee5fb9a8fe5deb5b0e5c9dc28e55cef05e48f5f95e4844c2be458c67ce3d6f748e3ad11cee3245969e3106e12e2f59de5e2e43991e2d1c9bae2c0314fe2ba2073e2b31458e283c095e23a18e3e22ca416e1fbad6ae1d29937e191b347e149f95fe12ddecce1285b69e070368be04b75d7e03e6c6ddfe154a0dfb96348df4d7c08df130c3c
  | 7, 26 => 0xf6f4507cf6da13f8f6d88400f689afe1f64bc137f62993c9f5c50b11f54c2ef2f517e2e5f50962c5f4fa1d32f4d9ee70f4a1f9dcf469dc77f416578cf3a77070f396896af367d1f7f34d028ff2fe2e70f2f2c08bf2e2e158f2d2fee7f2c03fc6f28f27b0f21bf636f1dfb028f1db2d7df1692000f15784b8f123cc2af1160c4cf0be3d76f0a99a95f078efccf072ab7feff44aa9efed77cfefc9cb55ef311449eee8ad45eede60b2ee9b0dd6ee12c54deddd9e8feddbee4ded89bb0ced3b0dcaed2bde41ecf44181eced6e5becd894d3ecc5cb2aecbae705ecabd4caec91781fec87d0bfec834d24ec59521eec3e49e4ec20b13ceb9e1840eb9304d6eb7c0bb4
  | 7, 27 => 0xffb67bdaffb3f673ff4c5aa3fef2921bfed227d0fe81a8acfe7e7e7afe224973fdad107afd6ada13fce0ab73fc5d0fbafc5a4e79fc491e6dfbf3135bfbabc326fb9c1d90fb651287fb3e4a8ffafd96fafa0187f4f964d1c6f9554771f94b357af935f608f9034c66f894e436f7a84e94f7650bd1f74a131cf6f63604f6f4acd7
  | 8, 0 => 0x194eea6e1917953718ed5c0818b98c20180f157b179ba56816c885cc167ebc1d167506e114c25be7147be17a147387c8144456111435991e141a2b17140ddc3213ec0a3313b478a2133606d912fd05a512d88d1712c7ac7e12b53745128177ed126ac74e11f546a611afac1a1106cdc710bcd6ce0f741bf20f52f7e70e62c7b30de1f81f0db3a33c0d359d660cda57470cd4669f0cc838990c11c00d0b8bbf6b0b15b6280af1fed60ae68dfb09c8d28f093db680080127790790ca2a07852a5a075d3abb07540f080701029106d33f7406940e5505a02dba0548460e0406a80e03e572760346c6ec02b51b88022dc36b01c0cf2f01737d8800f26ece009cec3f
  | 8, 1 => 0x35e8537e35db239334d1c21a34bca48e33e83ed833ac494933833edf33513a6032c96d1e32c6a5cf31c32ec3315f0dca307f0a652ff1212a2f55b7b22f1583e82ea7d59d2dadaeb82d6782ad2cbbaac62c9d909e2b7a0cc62b384c952a5066c52900b4f728b52a3028a5bcb42862de562818739c27928aca26c74c062639e611257200952563fe1924ba3ed623fc0e4423937e852315feea22af2a832205790021f40ce021d460ea212bd5321fd5f0941fbe639e1f97a2cb1f505e561d4bffee1d43fbd41d42c60e1cdca4e31c91f0b51c1d526b1b9b06e31b96e8611b92f38f1ae554351a51558f1a4426601a2efa081a2ecfee19edd2a919e4b47719959b0d
  | 8, 2 => 0x53e9ff7853ad13b65123e0195111b38450d632f750ba5f8b50a840dd506e3a1a503ef8504fed6a864f2308104ef5be6c4ef3597f4def43ed4dabcdca4cfebf194c50a0f34b8b4c2a4b550f714a0c99e049d837ae4937a4af48a30f48479295b94749554c46d9577145c57163458b61604541e848452bb7f644aae8624488eff6443935d24433319843fdcee443cfd02243cc4196438a011542ea7fa941a234a64125de8a412582f0411da5b73fc0243e3f521ef63eca17bc3da3a9703da141243d41059b3d2d88393ce7d84a3cc117773c79d3023c05e1c63b9517d93a9cdd1a3a97ffb83a4a87f938f6b3ae3889bf72387f886f386dc67537fc88ca376a4f69
  | 8, 3 => 0x79fc07f67985c09776cf8eee7673e45e75b7bbb07584e27373f742fa72f58c2c72c1bc4471801e44706ffaba705b213270519bba6fef2b266f36b6b86ee55b736e84119e6e160c566e0cb12c6d97aec66d686cfc6d42739e6d16df326cd46e566bf5ec266bee9c076be3cd786afb3f026a75398c6a314b076a0e5a806999900369904ec967d35725679e3ab867360e8c6722ad00655e0be1655be55d6525ac4a64ede015643af67263ff7f4763ce023662a89ff7618d5a7e6162aa7e61279f2a611f665760f5b642608a602b604bbc7e6013f4555e4f53365e471a635e0ed8325db7a25f5b7badac59bf3e1358bcfd2358652e3d56cff38d56cdce4e53fb90b3
  | 8, 4 => 0x9d3b975e9cf9c3bc9c6b500d9c26fc249bce994c9a7af97c99661cd898d247e097a2ad88979476b89790a9e097181da9961d7107960bbbd995b97c50958aec459452b81d936ed52892e1305c9291ef969244de839242763791ffdd079150519691204c6790943691906c6bd98fe353b78faa1b9f8ef8c9ee8ea1b5b78e5c135a8e3118c78d4f66ca8d29a2818b3625d889d6b7918969c355895dd9a18911bc2488a3b6dc87a8462486bb2776867440dc86396e4985db428984013fe7836a9b7e8319913682fc963682adecd88260f229824f20f6816c4ed88129707a8128f3f37e2a903d7c1b05047bdc910e7b7c8fb07ab727867a98c0657a7938dc7a5bb7ea
  | 8, 5 => 0xcd7353edccca684dcb884e68cb78c448cb5da1a9ca94fea2c93ee6dcc92fe007c90dcec6c7fd48dcc76b3ee8c74aa3c2c6dc9e7ac66c1ee5c6579413c638f60bc492f2f4c3101f35c1ad5ec7c09467eac088584ac026c9e4c02126d4c016ba9bbfb0bb14bdb86e86ba7a062eba53eca2b9c192a0b97ac3e0b90cbe98b8e919f6b6e02c80b5c668b8b536f93db41a71fab35ff266af7aafbbae5dd3faadb8d1c0ad70b361ad1f9a1cac840cc0ab858806ab7128a0aa70fe3da92e1f67a91efdbfa7787976a7697e48a5dd0329a5937c4ea4c9dd97a451de4ea304b735a2bf698ba05927dda022680c9f33e81a9f1f0e929df24a1a9deb9d439de491ff9dd97e95
  | 8, 6 => 0xff33d146ff123350fe5a0e72fab21684f9baadb9f8037aa5f7fa7a3ef7e5a0b6f7e1aeb9f6b00b97f6a010b9f62f2c48f5b49804f4ed8e48f452118af36e4cfcf29bf981f1dccc71f179c596f08a2e90f0715766ef2e9b0feee8ad45ed070007ec4ae460eb5881baeace13c6ea2a9a5ce9877a69e8f3ed30e8a9e5dbe6c3db03e3cc9162e2182b15e1f09bdde1d16d94e03fa7b4de2570bcdd88a1d8dd44ebefdc06615adb747efcdae1e332dada05f9d82c71fad80e38fad6363344d4a0f089d45050ead35f5289d2c7c583d271ba71d0c3bd27cf7791e2cdc8ba32cda49f1a
  | 9, 0 => 0xf61649e1eab44034c708d5a6c0a94172ba47a138b40748eeb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d669904ec94e31041e448b58423e51fe3b3ba45360358f846f26bd9f66242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c9020301c8061e31054049010000028840900b705905881403620344082480715204d401900d028602c86a01c740605881403409882a0248071d0694520500e32861a840a01a04c5410c4403ec1820b180800814101631100c00002a040900b1194414124032c8b00b1028060000081140804000020840900a0584454064038c9026a00c80681654c401900c000022840900b7185205044038cab040a1a80715204c401900c000002c4090080000000000026000c0a02480000000810188040000102821008000020412201
  | 1 => 0x4080c2a024806814150431100c004c8a807180754d8204c4403cab284098880719310164150132a6c1026220180002018123006e32a40a088060036041100c0000c620a091804758c454814036a8346a102806000080e048c01028aa2862201f650c0590d4038e9a80b102806813105403900dbaca10203201f3119510814030000c070246000000000000014b28202c40a01a0595410064038e9b0409888061e464d420500d02820a807201f51192040e4036c9020b20a807192041641500d80ca1820920076481058c4403
  | 2 => 0x6e80c0b102807d54648101900c3c408a809201800c0050123006c90203024807d46148103900d80ca2020920073119204064038eb284080c80600460c1300c0102ca18a072019741a204124038e9b0a2102807cc4541620500c0000000000008181a2041240340a302a81c8061e3105404900f988c90209201a04c40590440340a086200c8061e6311520500fb28a9020320180099150023000000003102403d941016415010008c02a031800788103812403ca9020301c8060060115008c01b26202c40a01800d900812300
  | 3 => 0x2006000c600816351501900f2a4080c09201b501a354814030f1b0a2902806810694c41500d02c21aa03201b640605881403e6a2a6200c809440694520500fb28602c86a0000000000000008eab040a1a806810690403900f988aa2840a01e55190180e40440a080301c806d94301620500d02c2a2a6220180118104403006e8344081c807d5430d420500d0282a0807201b64d82040640340b1882a08807193101631501102ca18a09201a0458058c440340a326a80c8071c1641620500d028a98803201d150451081403
  | 4 => 0x40a0a0b1888060040016404c01b8c290203201801000180e300eca080b20a806816150d31100d02ca20a09201a0504059054030018a62024600d5464d420500e2a40a2803201a050d43006403821880b102806816550c31100e326202c82a01a04d545406403ca9028680c806593101620500c3c600280920047594204c4403002300a81c600814640603900f8a6c10262201a04c4058c5403ec9880b18a808d94101620500f8a8c10262201b6481450064036c9b00b102807d44648131100f2a40a0803201a04c5058c4403
  | 5 => 0x6a9028200c8071d3608103900e38c290207201c651805881403002180b21a601d53608141100c000c02c60180655190180e4030f2080b102807040181620500e3aca90203201f311920504403a2988a2102806813640604900e326202c62a01c1504058814032c80c0b102806dd0688104900e080d1020720180000001041014080c2a01c8060000054204804ba0d10207201b64d820412403ce9028a80c807cc4654520500c00800040718020515430c4403001800a01c6011c6148131100fb26202c40a01a05944140e403
  | 6 => 0x40a306281c807152051403900d02c620a03201b14c4058814036e30a8a102806810385404900c3c6202c40a01a04c5310124034083462024806dc5154420500fb2861a840a01b71450588140340a18a221a806000600e048c01b8c290209201e15842040e4036a9028a80c8070d6311520500e280d22a40a01c350c058814038ca3040988807c4464d420500c0060980091800001a300123006a9026200c807d93101631500c00200a801180474d8204064038e30a4080c80681460c531100c006c08209180460d851481403
  | 7 => 0x2306081c600813550401900d88ca18a092018000e050123000022a629886000063101048c03b06282c62201b741a514814036200c0b102806d93608141100dba0d22a40a01e5594204064030008220024600813100604900e38a2a8840a01c714505881403829880b102807d46148104900f2aca10207201a0505310124038ca304080c8060030002048c003cca102072018001a454c4300002302081c601194608103900d028c18a03201800c0059013000f1022a01c806811600e04900d026202c82a01b6481058c5403
  | 8 => 0x2326a10260600454c0008c0000409a8091818008101812303001028218860600354c0008c0000c222a03182000d541006303002326a00c6080036416204c0c008c90282181801150588130300102a221a60600654c4018c10000000040880b54813500640300180030246000000145204804aa408a807201c70c505881403030344081c806810180e04900c000002440900f351531006403e620a0b102806816150c31100c008202c829802058c414124038c9020b18a806592051403900f0ac210209201d141a51081403
  | 9 => 0x1026aa086060016514038c0c000000003080800d9450813030021a0b102606000000014040400c2902091818018445481303002080b10260600204c5048c0c00ca80c07182000c5410c4304001022a01c6060031054048c10008c902031818001a20412303002304081c6060036416304c00008202c62182000814140e303001020b2086060041504310c100040a1a09181800814100630300230a29026060065481410c0c008aa28071800008135406303001b24081c6060063101008c000040a0a621818008141406303
  | 10 => 0x3086a9026060035515008c00008c1020318180119354813030010282a086060051544204c0c008c1820118000184204123030031a8a8046000006881038c0c008c80c071820001a51081303001b24080c6060045514204c0c008c9aa031820008145406303001028201c6060031016410c1000c2a186218180104310063040028a0b1026060031416204c0c008a9a803182000814350430300318828246060000115204804008602c86982000813100630300102070246060000814048c00008c82c62981800c415012303
  | 11 => 0x1b0a290260600204c5038c0c0040a98829818000015002200003284080c6060061081018c0c006a82c40981800d5350813030000c0b102606000000004840400caa08031820000035006200003286281c6080045481018c0c008c82c40981800d851081303001b240824606002050d430c0c00c290207181801041500e3040022a6200c6060043016204c0c006c82c829820010c5010d300000000a01c400000180e048c0c00a202c409818018c45481303001022a0246060035515018c0c008c0aa07182001842040e303
  | 12 => 0xb00b1886080061514204c0c006c10203181800590588130300202600246000063515018c10006ca8a409818008131406303001020b21a60600454c4018c10008c02c40981800d5204063030000040a0a4020020416310c0c00070a8091818010c35081303001028a18a60600354d4018c0c004082c6298180115450c4304001020301c6060020515314c0c00c290203181800d901812304001b04081c6060036016204c0c008c82c80980001152040e303001026a00c6060031054038c100040a2a07181800551500e303
  | 13 => 0x232a21026060065481018c0c000020007100001942040e30300000070244000031504310c0c000d1a840981800813100e303000348201c6080041006038c100040a186218180104058c430300034a29026060061515310c1000c29a8409818019420412303002b240a186060036081410c0c000020001100000d951081303000006000c4000061115018c0c008c9a80318180000454c02000032a6200c6060041504038c1000c620a821820000030412200001026298860600650c5048c1000ca90262181801582050d303
  | 14 => 0x302861806000045514310c0c00ca102621818008141412303001b0409886060046416304c0000000aa80100000194500e300001020b20a606000001404880000620a807181800552040e303001880b18a60800204c4048c0c00caa0803181800815150c303001b28a00c6080041054038c0c006c82c82981800d5400023000018a0b1886080046416414c0c00ca80c091820000005006200000000b1804000046406038c0c000d2988298200184354063040022a6a00c6060043016434c0c002c02c40981800c405881303
  | 15 => 0x1028a9886060031016410c0c0082188031818008143006303002324098860600354d4008c0000c2a1a621820019441412304001028a01c6060065406038c0c008202c8298200000008062000022a8a00c608000000203880000030a80918180105410c430300102869886060045016204c0c000a828071800010d430063040000001024400002050c038c0c00001880910000195430c4304000006a0824000056081414c0c000000c0710000000059012000032a4081c6060046481048c0c008282c409818000035002200
  | 16 => 0x2000a01c60000650c5048c0c006c82c8098000185205043030010262a086060000105204804002c02c62181800061500e304002326a80c6060046402038c0000ac102629818011535002300000348a90260600000d54008000060a00601800000015012200001b2030246060020514310c0c006a02c4098180100058c030000232a29026060036081048c0c00ca18a0718180119350023000032a60004600000005530080000001800910000115430c4304000346a9026060065105038c10008c0aa0718180105058c4304
  | 17 => 0x60046081310c0c00001a809100000811540e30300000030244000031016314c0c006a9880318200118314c4304001b28a00c6060020514018c0c0086a2a40981800c5058c430300200600046000035504018c1000c6a2a0318180195018123030000060004400000694c414c0c00c21aa0318180115450c0300001028680c6060036481410c0c0000228209000001a4100e303002080301c6060046481038c0c00c2a2a6218180104510813030032a800046000041504038c0c0040a1a071818018c41504303
  | 18 => 0x18a62024606000014c404800000d18809181800004100e20000218a221a606000014c414800006a9880318180000450c1200001806a0046000000115310800008c18a62181800d9204c430300188a2102606000001640080000c290262181800001500e2000000c2a01c606000001643480000002280110000115430c4303003288281c6060041416310c0c00629880918200185434c430300034620246080065105048c0c008202c8298180115450063030021a8600c6060043144434c1000caa1862181800d545406304
  | 19 => 0x4098840600000c1300800000022a0310200000414c4204000008698840800001043108100000202601000000041504204000000b102406000001641081000001aa821020000041006204000002a01c40600000d50188100000218601000000031412200000008601c4000000040048800000008209100000c401812303000008a01c40000000164148000082988091818011831406303000b0070246060000100018800006202c82981800d9058c5303002306281c6060045514038c0c00c620a031818000045006200
  | 20 => 0x8201c408000008104880c0000188091018000000000004000006298840800000d4048810000018803102000000381220300000a021a400000011401880c000002c6210200000531052040000007024408000010531080c000021a821020000041406204000006298840600000d541080c00001028210180000454062030000082188406000010d43080c00000a8071020000045081203000008a988406000010d430800000002c6210180000204062030000086a18408000010541080c00001aa011000000045402200
  | 21 => 0x8200c40600000d501880c000021a0910000000434122030000040a0a40600000c0038800000002c8290200000310122040000060804400000008103880c000021a0310200000204c5203000006a00c40800000c503880c000021a62101800004540e204000008601c406000010140080000002080710180000450c4203000006a10240600000060488100000228629020000031412204000008281c408000010c008800000000c09101800003040e200000008a98a4060000006038810000021a071020000015012204
  | 22 => 0xb18a406000008143080c0000288409018000035006203000008a81c406000010c31081000002988290180000514812030000082824408000005404880c000002c6090000000450c4204000006a0244060000000048400000018a09101800001540e204000008a9024060000100300800000020a03101800000540e20000000a221a4060000115038800000010286901800000180e203000008281c40600000c501880c000021a821018000031006203000008600c40600000164348100000228071018000005904203
  | 23 => 0x8a98a408000014143080000001828010000000434c0200000008680c406000010d03880c000018a82101800004500e204000008a1804000000144434810000018a821020000040402200000008081c400000014543080c000020a091018000043006204000000b20a406000005503880c000021807102000004500620400000a2a18408000010d048810000021a80100000003100e20300000861884060000000008400000022a60900000003100e204000008a988408000001643480c00001aa4090180000450c5203
  | 24 => 0x41441000000006288180000000811030000000218200000000041040c00000008608180000000121030000000024208000000031040c00000006008000000000c5104000000021a200000000041041000000008288180000000c110000000002182080000000310410000000080880000000000e103000000021a20800000000384100000000868818000000100100000000000c208000000001840c000000003080000000000e100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1010050040400c0200400
  | 5, 0 => 0x6c1a004190080106017058150501304811040010140003c0e000040340c02c06028090200701800
  | 5, 1 => 0xac170b405024050b0060ac2a0a428008050382700826010250042408c22018210801f0781d07002
  | 5, 2 => 0x10440000000fc3e0843d0043c0ec340e8130e4000042a0e0370d8350d0330c83104401044300bc2e
  | 5, 3 => 0xa855150530a851024521445013c050084e134170100f1304b128491204700846114011102a10c42
  | 5, 4 => 0xe86405c01004010040518c62024611800117c5e0145d000061705b16833164580800115c5115801
  | 5, 5 => 0x75018111d0731c8711c06f024071b86d01401014041b06b018040146a044021a46819c6619417
  | 5, 6 => 0x200011fc261f87d1f00b0100405c590a87b1e805004180187905c0103802000051e005018771d846
  | 5, 7 => 0x4010148c0d00922c040048a0080409800000042240d2201d07c870102b218850a8840008320881
  | 5, 8 => 0x2680126498008971c096004050049525004018930102d2480900466244061d4900248f2388d00868
  | 5, 9 => 0x38a6008432948710001010a40182f28c0509ca20a853284a027c9e0049d03861270811349b0103d
  | 5, 10 => 0x2cc042c8090a805070b1258b02bcae2b4282b0ab010040040402402000aa008a9004530a8a8234a7
  | 5, 11 => 0x817004152fc042087328cbe2f4042f0011a8000a4bb0a8632e8672e4b8010b72d85f2d4011ccb4
  | 5, 12 => 0x5ccc0ec4132c391f8000a8ca018c932018230050042a014c73180d314c430cc20600105cc12a0c0
  | 5, 13 => 0x18c04010d718406358d5350060040d0a80134cd2008d1010173400233c2a3381701000000cd0240e
  | 5, 14 => 0x38c5405c2a008e20fc050080100001068e1170e037cde26417004dd09c05004dc36cda000d9270d8
  | 5, 15 => 0x10ed3b0042e88a2d0090884205c7800000008043ac01308ea1b8020dce9024e839ce63947c390be
  | 5, 16 => 0x4173e88e024f90002a0042c310f8010f73d8522e8f5004003d0f3054f23c42f3c00d2f8ef254ee
  | 5, 17 => 0x4ca08101010ce00500010ff004fe01000024010dc00310323f496120fc0080221817328fb00817
  | 5, 18 => 0x11c83018002410b0145d05c0502406004f64281733d091290841d06415043550305d020080115c0e
  | 5, 19 => 0x18372bc8c024ae43cda00910010a10110f160041450e0090d2a50c
  | 6, 0 => 0x4911148c040041d0011c489214811f4791d2b0044710e46cfc3fcac4691946117459154511344911
  | 6, 1 => 0x113647d27005354d133010044c9314c11e4bce44852e3fd2d4b11e4ac5c4a9294a11f49d2601125
  | 6, 2 => 0x5294947d4851c00519454dc05010d251143509415013f4f93d2b121010044f13b0153a4e53801137
  | 6, 3 => 0xa9604cd5f579565755c56d5a56558481574e11d559325555454d52545445414f5394d5314b4c143
  | 6, 4 => 0x5012b591325bd6e5b56c5ac011451b5191c5a9695a13759d6646d65569110a96458d400a96258544
  | 6, 5 => 0x444095e5114982a5e11e4fd1d445715ad774b1765d5645891c02574000564a1735c80e0a97101570
  | 6, 6 => 0x615116100060cc90a8041711f541275913d609816017f5f9115dc043217d5f1545ed210057a4442a
  | 6, 7 => 0x6459063d5a4f58e445206358c5e115444fc010045fc0462c0449000045113a81d628026258861d86
  | 6, 8 => 0x665944b91f3fc0449d9865d115680465925654745b82a6517f6192162c04489930119258c055c144
  | 6, 9 => 0x4c94456da3688d2509a15f56b6813253d920099f569284459e5d85c675246718f5e0025419b3919a
  | 6, 10 => 0x5d93a5f52a6c02a5fd1e6bdae565ad6b1966acea6a9a95ad9e49da84cda75f5a3699a55c9a400002
  | 6, 11 => 0x63da06e9b9025b862c026ddb658db5005b4015b34852b4d5b201528549266c52462cac0111158da0
  | 6, 12 => 0x171c32b15a4458f6d5c27058b2b1c0445bf539be649bd011634c14c459330a9406f0566b8056ed1e
  | 6, 13 => 0x15245116b7255861517659794fdc81713971d7254161561c651132445510a8057153d53da37116f
  | 6, 14 => 0x145370a91e0155a5693d4d9ce56804145655cd5a5f5cd73001569525d5cb52d5001165485114a1ca
  | 6, 15 => 0xa8024cd6b611bc6854a68d960c8510a91166d434c1167496a46d38745504f4096492854800741cf
  | 6, 16 => 0x76dda7645c761d74cdd600002671b07557d54140445567518b700056216374c021702a0a9b901511
  | 6, 17 => 0x58d3049c04439e2785e04c1110c9966c02a77dde005dd53cac63c043a9243e97d7702a4451b55578
  | 6, 18 => 0x69597541865b91e0118147d27689e679432749e45d932445b86e4ac145d00112167d374458b78d6e
  | 6, 19 => 0x7a9c01458b74944445e95400147c2a4597d6e4047a15e771965480179c00701965bd87705a674804
  | 6, 20 => 0x74956171b7681b6701764f1f47cd1b011f27c5f07bdee7b5116c9d40117f0a9e17b11b63deb78d79
  | 6, 21 => 0x49d377ed3d44d8d56111015d77e95462d21025f958da14c1cc44400145f8005f77d842011f510176
  | 6, 22 => 0x80a0158d3d5de007251f7fdb845c04001404e45c571a3011635f5644c82a011c57f9fd6491f711fc
  | 6, 23 => 0x1604701845680480d433e94f591480a9d252c017685c0117572c04771d8004040113f0052101144
  | 6, 24 => 0x95a799f78280515992559ef65935145ac010047011d5ee0900442786084d92173ddf81e0656e05
  | 6, 25 => 0x544470054a1374780403a0d4540583032749330445c74c0553d876cd864714a59c0282d1b51004
  | 6, 26 => 0x58e1484d944b0bb5dd7d68c045782a5f612009c044576591927480e4456b17190846105560f83977
  | 6, 27 => 0x2b02a2b218558517a8ac61943521a185d635482a0a9787b6165ac1d4a1116761501578004ac0a943
  | 6, 28 => 0x8851c0118b881996bde887d4f87a1d7e956015434fe1c0258b5011e0021b8696356a194456e50137
  | 6, 29 => 0x5f42a444517cd778919d7498f471ec01111621435e16488dbf011945ad8f559377ed9756d7053e22
  | 6, 30 => 0x4922a5ad786c12b59074695288a5bf8a1446f9f949227011c05de26470a37e133009f5894045919c
  | 6, 31 => 0x1964dd3a62d3d548046f9115d92858d93470096716b8b11149111459215dc02445110122b5d972
  | 6, 32 => 0x6ed8f4c57d651b301602559db4455043911502007422f8b80450cac44546005115ae2d0011f00527
  | 6, 33 => 0x93560dc18da350114f4cc2a60c04746342b2044c91644633652218c94455971016318c0006a596
  | 6, 34 => 0x6f977549d400802005568e5437ad645c91171977444000105c8e0018151c0aa3750c02651db43954
  | 6, 35 => 0xa8012b00522d81011bc0a996471435400474804719445d9114a0005d82a5e12145a2b0a82a8e804
  | 6, 36 => 0x5ba3f795110023e4f5118623d5101d011645dd32649568f0ac6511c701500120b6723b6ec096f164
  | 6, 37 => 0x905500113c0a9e35c82a57dbd4fe4047cac44d115ad5a004005b9d70117200626011e36511100962
  | 6, 38 => 0x4c6446582a4811c47a1c652434751d891110055a62d72748045ad118a9309082a629ff8916a85588
  | 6, 39 => 0x86d877480064dbe591f247e485c6470017747d745fd5c146467800400645145a55fdc065a242b17d
  | 6, 40 => 0x64a4a279af6413a5ad117491f648000a801700052953c7454f4dd1b62d1d0a80044563775119263c
  | 6, 41 => 0x640517994682a4c0056b56d1f674a30117264d636edc04c1a34dc024c9110118763dfc92e3268c04
  | 6, 42 => 0x118f76deb771525c91b935115c405010046059d50d8b0102a0a937454517d8a510238170058f800
  | 6, 43 => 0x10094f530045e35595b8292f0a9e11450e88615074048a9330082a46d957757b558010113314543
  | 6, 44 => 0x744047ed86011114c1325dc0017005011295ee4f011646f02a834514c11c011869397646e0b54804
  | 6, 45 => 0x4461c0a9d2011bc64a0f7885c559935e13084d11670028911f4ec000115d50d7d009144ddc000516
  | 6, 46 => 0x2ed5b94617591a353e202e4050099446c01591c04715b4797f62d24011ef00404450516c25044404
  | 6, 47 => 0x46c056c6535e11f6711149e3b28d214a25249129701466b9214c1ff6e0054ccac444050157786d30
  | 6, 48 => 0x5e1635c654011c84c144501376c0092b004479784ad184a02a4edc1491634bd2b44635594046d5b1
  | 6, 49 => 0x10044391f53e59961c044c090115b7400003930856579594465dbe9542a0a8ac53d9450144685d2
  | 6, 50 => 0x445bf8f23147d2b4a16b325514917275804001ff458c853e0e8d42a015c156dbe648ac444510255d
  | 6, 51 => 0x5b976664045d928001784911447d265413a0155260d93445118ad5660e5a4adb046c2a4a226491e2
  | 6, 52 => 0x96d7c3482a885315ec004f5115e1115000456926009114cd4358d11025ac7dd62471115405158d40
  | 6, 53 => 0x650045c60a7fc2a5b96d56d11971eb5f804145830117858d72005925f40453c005580478d775dc04
  | 6, 54 => 0x10048ac029782a591700117d7fd278365d4e156004047d1d20116b4717d490010a9164456a5ad63
  | 6, 55 => 0x95004625bb5da5398000661725fc044ae0a025285400261177474015fdea4911153e5f0100958217
  | 6, 56 => 0x62e635400494e625de4663e3b62d402b11194523985705fe0d83a532b18b0055058d110080400991
  | 6, 57 => 0x652677c6666185175dbd68d6e2b02a6d5a35d9fc47128010052b14f5e9c34911b63c049956e17264
  | 6, 58 => 0x6c58d0155b8153301268391114442a6bd5268d536e1be70140444010019e8d930444045dd921453d
  | 6, 59 => 0x490029557d0a8ea541436811b011724dd9c5fda17491144521145d20100054210679ee0057f54978
  | 6, 60 => 0x7fc42649406c00056c0568e1370451459306553d0a9e3558044cd1f64911499bc4cd7f4a02a2b1fb
  | 6, 61 => 0x5c91168d640051b50dc64457b01236000048f99248511541a349804950024fe036f1ca5c91b5b911
  | 6, 62 => 0x582035fc0400133702446b95f48d1b009d29a80279a695e1374459447dc100138011d25900101116
  | 6, 63 => 0x7bd5b541ff7a93367002945ee2b17653c049b20e649269ad3f5813364d1c5ba535b402702504458a
  | 6, 64 => 0x5d9b94dd29775896b8ac559a39b4004399c5e972011275fc0400964486135fc045fd9254c015f94f
  | 6, 65 => 0x9b9448363d005fc5013b7dddb0111f49d2b4ddc14a23b491bb438095002a3e97168d114857a44578
  | 6, 66 => 0x1467056e26010004c1e30c91e62d77510fc7894f0093d4f54068c1150d377753d4b26f6614850d92
  | 6, 67 => 0x4cd762b15f
  | 7, 0 => 0x9ea2fa0e85a1283a0a818f680961671467f9fa7d9f27b9ce7a9e678146779d9bb9d5119d2739ca71
  | 7, 1 => 0x8bdc79ea74a5a955da94a1679a4e92a4690a3281a3d3da3a7d8be75a368ca2e8a9ea8914688a1e86
  | 7, 2 => 0x5da9ca01bb9fa7b1d283145c744693a6c7471deba068ca6a8f9fe866b5112b28b9be99a6281a5dbb
  | 7, 3 => 0xaa2a7a9aa57ae7ca2a7e8be774f69ea92a3849c7a8aa1a82728be8ba7c519e27fa7a8da767d8fe83
  | 7, 4 => 0xac6b0a256797a7da0a8ca1eaf9ce884f5ebaba80ab5bbab285a366baadc7aaa8eaa5bba22731469c
  | 7, 5 => 0xaeda8aeab993680ae28fadd76a8a3fa2281a6eb6759bdad66ba4a72a16b4accac9d295aca7dab672
  | 7, 6 => 0xaa71a0d677c9e0b02bf75a807aeaaafa936edc77ae799fdada3c51a4a9e44681146b6a42bd9eabc
  | 7, 7 => 0xa029ea3e84a7a58a7111a6e98ae27ea06c76ee6fb1ac5a6285b1272a56778f4acb0ec2aae9e9fac1
  | 7, 8 => 0xa52a1a7e9eb2e5e146739decaa26959be7da0ac9a3681445764462fa36c897ac4ab53d9ca837ae77
  | 7, 9 => 0xb0074af2bfb42beb3ece7c8ac59e7daa576a969f9fe4eb35eba223fa95c7b3278a2ec9adaa41d297
  | 7, 10 => 0xae2b79da809faa0a4ab59d272b46ce2b2a2a9a737caa0a7e7d4468975a7f9fe74a4a7a97ac7a0672
  | 7, 11 => 0xb4e7cb4a9c7cac4a32ad9ddd69d29ba0298aa679a7ac5962cf5da77a2111a8511a56129f28ea127f
  | 7, 12 => 0x59e9ca2ed7a06ceb5a8d9e680a66589fac4a4ea775a737ca749aec91d2d59cad40aa77a0a9fb3511
  | 7, 13 => 0x14567b628eaeed39ee77146c7a7aa578176afe8c4e9e0b02cea02a8a2804a78042b2728168bad62f
  | 7, 14 => 0xb6d76ae6dcb3e8ca0677b6eb697ab244451b6911b667fa7e922b290aaacf9f22fa4c51a268d9fe05
  | 7, 15 => 0xb5a95b12e0a6474b36dfa4e7db3e94a1111b7ac8afad05da05b763faad3d84a7ab2ad41466fa027d
  | 7, 16 => 0xa9ad81d2e01468ca8a051d2beb3ee4816e3b1ae2b8674a6e8aae9f2a127fa4ac8aaa891467ca1511
  | 7, 17 => 0xa31a4011bd5da774f680b1282a3eaaadad8ae004a66e5b3a05aae7eab6854f6839f688afed7af82a
  | 7, 18 => 0xad851a52aba92dd9ead9b56056f6d0011adaa6de9ded8adab68beddab9a8a7e73b668fa12ca9f6ae
  | 7, 19 => 0xa52deba27c9cac86b53da82abb7681b5a05b9c51b99c7b8692b0111afece9e6be9decfa66deb7a89
  | 7, 20 => 0xab6b7b3e8fb86e90a9bd8bee9a8a5eb82e7b2167b8ea0a15bdb5a7314684446e16ee72b3a749fa52
  | 7, 21 => 0x4468c446a1a4abfabad8afac484acea0e8eb26d76f6a91d29971e8c9f5a4ab9bbaaec4146eba22ea
  | 7, 22 => 0xb768baaa8c7ae58a829ea16bfa10518fe52a55ad9ee77a06d1bb6b6bb27db64aca25f2a529a6edd6
  | 7, 23 => 0x7aee5bbac8b52b5a8ad64f677146a0b6051146d84f6529ce3f6b5bba3e05a06b0b7911a629fa769b
  | 7, 24 => 0xba4749f6bead2a98fedd9f2f1a02cebc051a2e129deef9cee175a94ad9769f074a213db6681a3281
  | 7, 25 => 0xbcade75a92baab693a89ad2c89e693bb28ab59bbb86a47823d6f5eb145e09d2dd146deab6dd6eee0
  | 7, 26 => 0xa262f6f6f3a82a2bc5112b176a7e776ee9d8fe8ca2a3daeadba0e5844699792e8ada86a7ae16927f
  | 7, 27 => 0x9e6b1b2a05b8eee6f69e75a94a6a8db8294011ebae1bbabeaeaaac8a7680b10517ae8cadee3b6681
  | 7, 28 => 0xa8aefbd60594aa09fdadbd2c8a4a52a06d6a527fad1f27ae72146c1baa9d6a2da782aea3680a2df2
  | 7, 29 => 0xa1ee85daa9ad1c7a228faba9ca067db5a4eb66eba19118bdbda1474aa5ebb0eca8fe3fb5eb4146d0
  | 7, 30 => 0xa06728167cb6e8da0258a62ecb26adb169d2b29ea6eb89ca99bc68e2b281a4acfa86f6b127eb5a95
  | 7, 31 => 0xb62a559c51a7a8bb12804f697a52c1b2685a06b184a8da4ee3b4e522b27f6b6d19d292a7ae1a7e82
  | 7, 32 => 0xad2d98493da2685a269d4ea88b62051d004ab167146c4446a5afe99aba9db9273a36b5a36946f6ad
  | 7, 33 => 0xa2a83abedea62c5b5add145116b6bf2b2a29ded6a02a0afab6aeef89de80b1ed94468fb3ece012f7
  | 7, 34 => 0xad2e0b8aada36fa446e39dec897ae19f69eb2511a0293a1298a3ac8446860aaf9b5ab4aae9e146cc
  | 7, 35 => 0xa1a8db76c4ababbaaa78a7aa58fe776eeb6aeed9a0051ada9db82a5a6851b62987c911a027dafab8
  | 7, 36 => 0xb3a792b2e3a12e45dac8a10519e6bfb58519aea5146beaee7f146aba493d14451b42fba32bebd6de
  | 7, 37 => 0xbea849fac4aad767929b71e846eee0b66941468ca12957ae7cbca2f9d2989cae1146abba851a4ea2
  | 7, 38 => 0x4f6987aefcb3a8c146b8146122b205a8aa5a82a0aaa98af93d445118fe96a662fab673b72c9146be
  | 7, 39 => 0x6eeab144acb3edb146a5a882aa6167a7681b127e9e851b3abf5da7f1469271efbaec516f63fae051
  | 7, 40 => 0x59e8caadbd8fe05b2c512b1d65da8abbc51af9114f69caa9768f5adb12bbb3911a1684bbabea968c
  | 7, 41 => 0x444acbce77782e1ad911b66cda96be446fdb4ed3b22d84468ca76b4a8e870aa9ea32a0a12b494911
  | 7, 42 => 0xb7ab8ab68bb22d31445101051b5a8da02eea7af9b769d5daae146de7cad8b7689b76bb6f404979e0
  | 7, 43 => 0x2b2bba0a58a3051b59bba3eb69de7f94911145adb82c3a0685a8afe7cab4b79d614679a76e15d851
  | 7, 44 => 0x146fa9cdbd1468b2b2cfa62e07aef1a324da36fd9e2dba46ae9e511a62c8a7a9faec516f69e8bd11
  | 7, 45 => 0x948516b6bba04511467faf288aeecea35c7b86a59fd119da7494a4ea2e726b62fa06aea227fa0a6b
  | 7, 46 => 0xab6bea2caca36a5a0a95b22be816b12b111b7451a129daae77a168d010519e2cfada9e01298b653d
  | 7, 47 => 0xaac2aafad6a4ec0b9eb4a2eb4a4abf94a8da02beaf27fada87ba2739febb446f9a0a8d44511a3ed8
  | 7, 48 => 0xad911a1851a7aad962cb9dd11bc8514eac4b8851afa84b56c4a76d697a869fec9a0284b3911b02bf
  | 7, 49 => 0xa105114451beedcb02cfa2ebfafab6bba58b3e8c759768feb6a3511446ad7cac9446ac75a8da0a85
  | 7, 50 => 0xab576a36fa5d851a12c94f67e14673a62d614511b06a51468cb59c79fe8aa128dafc51afaa2a32dc
  | 7, 51 => 0xb66879deb62b29da96b6af8aca2051b263fafa87b627e4468abfe82145ebacadcb59c7a323fb66c9
  | 7, 52 => 0xb22e1a1051ab27eada8c145114f5bb146c6a32c0aeedeafd3db6ed359cacabebeb76adaaafb4f65e
  | 7, 53 => 0x5da96a12b69fe85afac98fdbda3c04a2851b9e8fb0ea5afead012bea128b816c8a32ab0a967012e0
  | 7, 54 => 0xafc51af851b668ca628bb7a8ca7511a1292a76c91469ea3051b7e82815119cf01c028f446e8144ac
  | 8, 0 => 0xc0f08c1b09c3c511d30ec370cc0074c2ee6c2ad2c2708c1f06c1451c12d2c163fc1303c0ad2c0051
  | 8, 1 => 0xc5307b4ad2c1f09c3f00c0302c4f08c0f12c12d21d30cc1703b4b11c1ee6c42e6c3b0cc0b0a14702
  | 8, 2 => 0xc4851c1b11c3304c2b16c0ed28fee6c2b12c470ac3ae6c1074c46d2c570ec1b13c0b04c270ca7305
  | 8, 3 => 0xc3b141d2e6c4b031463fc5f0dc2708c3b00c3f09b9b04c5b04c1ad2c5307c2712c5316c2b0bc1c51
  | 8, 4 => 0xc2851c5f02c4b13c4709c4b00c4b0bc5ed2b9b03c1718c1b08c0314a7305c5851c4f14c1f02c26e6
  | 8, 5 => 0xc5706c1f081470414712c470ac1316c4a3fc46d2c0f14c1b11c5b13c1451b9ad2c5f11c1b14c4f03
  | 8, 6 => 0x1d311c0f00b9b02c4311c330bc2b15b9b04c1b15c5708c26d2c0308c2304c0b0414713c3302c4b09
  | 8, 7 => 0xc2319c5709c2b19c2304c12d2c5451c5f0bc5302c3b04c4708c0313c1ad2c3f131470fc4f05c5f0c
  | 8, 8 => 0xc3ee6c1700c4319b9b03b9b09c6704c6312c2f1ac4f09c5b11c0314c5b06146e6c1300c2314c4b15
  | 8, 9 => 0xc0851c6714c331514704c230db4b0fc6319c2f1014718c1b16b9b03c1b14c62d2c1716c3312c530a
  | 8, 10 => 0x14711c4b0db9851c2f09c3302c4706c0b02c4718c3712c5716c3714c23181463fc5851c52d28fc51
  | 8, 11 => 0x14718c1319c563fc5b17b4b14c570ec130cc030dc2051c6451c52d2c0b1914711c3704c0b0ac470e
  | 8, 12 => 0xc6716c2312c3451c5b0fc0b0fb9b16c230dc4ae68ff16c0312c6074c0316c4714c37141470dc2312
  | 8, 13 => 0x8ff02c5b08c6308c5851147051471614714c5c511d302c0312c170214719
  | 9, 0 => 0x8fe3f8fe3f1d23f8fe3f1d29c1d0741d0741d0741d0741d0741d23f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 5 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 115 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 115 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1118 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 1104 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1118 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400)))) (range_split (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464)) (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544)))))) (range_split (range_split (range_split (range_split (range_split z5_560 z5_576) (range_split z5_592 z5_608)) (range_split (range_split z5_624 z5_640) (range_split z5_656 z5_672))) (range_split (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 (range_split z5_800 z5_816))))) (range_split (range_split (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880)) (range_split (range_split z5_896 z5_912) (range_split z5_928 (range_split z5_944 z5_960)))) (range_split (range_split (range_split z5_976 z5_992) (range_split z5_1008 z5_1024)) (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 (range_split z5_1088 z5_1104)))))))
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
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2032 : ∀ i, 2032 ≤ i → i < 2043 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 2032 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2043 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 z6_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072)) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136))) (range_split (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200)) (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264)))) (range_split (range_split (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 z6_1328)) (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392))) (range_split (range_split (range_split z6_1408 z6_1424) (range_split z6_1440 z6_1456)) (range_split (range_split z6_1472 z6_1488) (range_split z6_1504 z6_1520))))) (range_split (range_split (range_split (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648))) (range_split (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712)) (range_split (range_split z6_1728 z6_1744) (range_split z6_1760 z6_1776)))) (range_split (range_split (range_split (range_split z6_1792 z6_1808) (range_split z6_1824 z6_1840)) (range_split (range_split z6_1856 z6_1872) (range_split z6_1888 z6_1904))) (range_split (range_split (range_split z6_1920 z6_1936) (range_split z6_1952 z6_1968)) (range_split (range_split z6_1984 z6_2000) (range_split z6_2016 z6_2032)))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 912 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 165 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 165 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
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

def target (x : Fin 6 → Bool) : Bool := (18390167581835277106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126699__k11_aux

theorem PEqualNP.Outside.V_meta_126699__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18390167581835277106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18390167581835277106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126699__k11_aux.upper, PEqualNP.Outside.V_meta_126699__k11_aux.lower⟩
