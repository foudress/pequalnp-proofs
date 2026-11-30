import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102090__k11_aux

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
def goal_123 : Nat := 0xffccffcc88000000aa00000000000000ffccffcc88000000aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0ff00f0f00000aa00000000000000fff0ff00f0f00000aa00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcffccf8f00000aa00000000000000fffcffccf8f00000aa00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 57), (27, 59), (27, 91), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (49, 57), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 98), (67, 99), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 98), (96, 104), (97, 99), (97, 105), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [25, 27, 27, 34, 35, 40, 41, 41, 42, 43, 43, 49, 50, 51, 51, 56, 56, 58, 58, 66, 67, 72, 73, 74, 75, 75, 82, 83, 83, 88, 89, 89, 90, 90, 96, 96, 97, 97, 112, 112, 113, 113]
def r2sG : List Nat := [57, 59, 91, 98, 99, 104, 57, 105, 106, 59, 107, 57, 114, 59, 115, 57, 120, 59, 122, 98, 99, 104, 105, 106, 91, 107, 114, 91, 115, 120, 91, 121, 91, 122, 98, 104, 99, 105, 114, 120, 115, 121]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [124568435648610, 82648514640232, 98214919823963, 82580061381211, 99205613566306, 124568334983784]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 8
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc129187eb74e804fb12e2e5e9594311d4ae66f7240ad52b72bf6304a0a3179df
  | 6, 0 => 0xd717d1f4c71ce7d47dacd9be60d528e8595bf14b569c0c2d4ae66f7241e4e9c02020335518d2c191
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00a0a00000a0a00000a0a00000a0a00003030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0x5050505050505050505050505050505a000a000a000a000a000a000a000a00f0f00000f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0f0f0fa0000000a0000000a0000000a000000c0c0c0c0c0c0c0c00000000000000005050f0f05050f0f05050f0f05050f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb43625436a05432095436805436205362705462505432105
  | 6, 0, 0 => 0xb4d36c64d3c0964d36f064d36c064d36e06d36c70604362054d6c5064d3c106436c206
  | 7, 0, 0 => 0x4d36c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe0001c031f9e771eff07061e063fc0007fff800f8f9e1f9f00d8006807ff381862387fffff80000
  | 0, 1 => 0x33c92be44a000c34006c7f0ff01fe01f30db506ed7000001ffffc00c000000700c7e600000ff27ff97f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x524000011575f9e771e55050614063feb6fffffbaafaf9ebf9f01d902ea47aa281862387fffffd55bc
  | 0, 1 => 0x33892b444a221cb42aec7f0ff41fe91f31db52eed7000000aa90e01c902aa4755d7e715470fe26fd15b8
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (25, 57), (28, 92), (29, 61), (29, 93), (40, 104), (41, 57), (41, 105), (44, 108), (45, 61), (45, 109), (49, 57), (52, 116), (53, 61), (53, 117), (56, 57), (56, 120), (60, 61), (60, 124), (68, 84), (69, 85), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (81, 85), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (97, 105), (100, 108), (100, 116), (101, 109), (101, 117), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 25, 28, 29, 29, 40, 41, 41, 44, 45, 45, 49, 52, 53, 53, 56, 56, 60, 60, 68, 69, 72, 73, 76, 76, 77, 77, 80, 81, 88, 88, 89, 89, 96, 97, 100, 100, 101, 101, 112, 112, 113, 113]
def r2sG : List Nat := [84, 85, 57, 92, 61, 93, 104, 57, 105, 108, 61, 109, 57, 116, 61, 117, 57, 120, 61, 124, 84, 85, 104, 105, 92, 108, 93, 109, 84, 85, 92, 120, 93, 121, 104, 105, 108, 116, 109, 117, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [84856159163496, 84787708127316, 49603875984441]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x31a45350
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc033330000333300003333000033330000cc00cc0000000000cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0003cfcf0ffcf03f00ff03f000000f0fc00f00f3cee3bccb2ca0ddb6ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8acfffd4a5fcfcf5ffcfa3f53ff4bfa5e8acf5fd45f17f3cee3bccb2ca5ddb6ffffffaab6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (25, 57), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 110), (47, 63), (47, 111), (49, 57), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 118), (55, 63), (55, 119), (56, 57), (56, 120), (58, 59), (58, 122), (60, 61), (60, 124), (62, 63), (62, 126), (66, 98), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 98), (96, 104), (97, 99), (97, 105), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 22, 23, 25, 27, 27, 28, 29, 29, 30, 31, 31, 34, 35, 38, 39, 40, 41, 41, 42, 43, 43, 44, 45, 45, 46, 47, 47, 49, 50, 51, 51, 52, 53, 53, 54, 55, 55, 56, 56, 58, 58, 60, 60, 62, 62, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 83, 88, 88, 89, 89, 89, 90, 90, 90, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [84, 85, 86, 87, 57, 59, 91, 92, 61, 93, 94, 63, 95, 98, 99, 102, 103, 104, 57, 105, 106, 59, 107, 108, 61, 109, 110, 63, 111, 57, 114, 59, 115, 116, 61, 117, 118, 63, 119, 57, 120, 59, 122, 61, 124, 63, 126, 98, 99, 84, 85, 86, 102, 87, 103, 104, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 114, 87, 91, 115, 92, 120, 91, 93, 121, 91, 94, 122, 98, 104, 99, 105, 102, 108, 116, 103, 109, 117, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [124568435648610, 99090234430555, 60607682011705, 78302341064788, 68304380848185, 98214718497371, 86995354870363, 98197538231387, 60676704392505, 98123346695288, 86028990233940, 111253464372329, 84787708127316, 99090234434139, 51811522335801, 110287669389666, 56261478208569, 87063805908072, 111408655853666, 111391475988578]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 346
  | 7 => 1916
  | 8 => 1117
  | 9 => 55
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8d62d46
  | 5, 0 => 0xda159dddd3825238bf32a7a9b3c6b007ad594847a94ad0c89fc97b608d0f9db24726bc563a2a889c3919c83938d8394a27e4f11023ea698d19b064a60a67e43208e776ae
  | 6, 0 => 0x2c970c382c6866752b750b5d2b69f9332a17a9e12a164d3b29c81c5529a09bea299c2670280315b1275e69d925b9ed0824d2b392247cf127232f8d6f232d7dfd23200de621fe232b1f94a1201f8dc9211f45397f1f327bd01e92d2c91dc119841ce117df1b5e1607192461a717f6bf5a17f2eab216c1148413852a8912f62ab611cc76e7115a5ed310bdd451107f6c671052256b0f16fb550db140450bd5ec950ad5c9900a2f024c09d210e409a901a9090e2226086ee131085353ab076cf73c06e4dad006cd1f940603578705951e0205381f41047c4d100473cc2e04496a9d04426fbe03eb20ac03acdfc303ab1aac02146de901c6b55201b1e652003fdc58
  | 6, 1 => 0x5960bc74594311d4591bd10358e982b256e3dfc0568bc85c5662fb695268998d522f30925192b8b35117c2034f4bdbdb4f30967e4e8cb96a4e36fd8f4d9787324c21a7304b62c99d4a722e714a697e874a265f5449ae2e9e47f63a7847b0c7944793156a473dd5be46fd14e246d9b8fa441394bd43d19833436ce6d04239034341f8eb4d41a5d8143f9176583f1896333ef79b673ed28b7b3dd8cb843cc953333ca2fe733a8f6eaa399e1cfe3961eb18391049ab381e986637a6a9f9377b979e3701c371360e5e193603aac233354f043310a8c532351e9e3116447e30d6b87e309eb6543062692d2f8e83012f2796872eee88e32e9053dd2da74bb62d055ec8
  | 6, 2 => 0x9108ebf790de8919908eb704906e65aa8f0f99788e606cdb8d07e7708cdb9e198ca733d78b7ba5d78b72df238a6e238f891bd43d890e09fe88bd2a1284487954843d215083b5c2aa812efffb806943d2805a86237f54d1e87f34ed207d48d6c27c19726d7bea158a799b9cfb7953e13b78d09c45789afcba78896202785ac92b78288c0377e0581a7722fc9176e9c1b175e43537756cf263748d93dd722539c571b9e9a2719e4bcd7009635a6f9c77186f1c74b16ee8b40f6dcdebc969ea25df67d056d065667e0765650de963411d77628b6c5f60cce5f660a975a85f3e7bea5edf06845e322b505e0cd01e5d7662ae5d3febd55cc313585aad21125a3bd204
  | 6, 3 => 0xbf191d62beff80b3bc784f37bbdce0babb206be1bb1c93a7babd3c41ba1a5619b9f8ae9fb9d0f8b7b96108cfb8ab96dcb794a8c8b74a1265b640ca41b5f8c31eb5e99cd9b4b3c42eb37d4853b297fff9b24642beb21a17efb1c02771b19fd703b068ef45b059fd84adb63f87acf99bbfac7fdd07ac7ace23ac0b3de5a80c3dd7a7f6a02ca6edea1ca67213a3a5627e44a50cc0e9a4e2838ba4767bf9a3ebf3f0a237b807a1f67768a169a27da002e1b29e98b8de9be020fb9bda2ff19ba2eaca9aa0f1cd9a505a7d9a1eabe899a7d87c9927d0b596d51bef954e3bd594f379a494826a0e941b8b309418620e941383c093c13eca92f8abb691a72a0d918796dd
  | 6, 4 => 0xeafacdc8ea8d62a6e8dffbfae8bba345e80e3787e7b6b711e7ac0757e731e634e704dad0e6c9c847e6a55c08e4757345e42fc448e34217c4e30084f0e2bc49cae088c4aae05094e7df4548b4ddb95492dd77d778dce21512da55e741da10618ad98b6396d900220cd8746a21d800d213d7c85b0bd61d19b2d4e98136d363ba75d20d3cb6d00565d2cf9a0c5bceeaff33cdd1b7a7cd00918dcc210704cb78c11acade41f1cab14746ca8af9cdc9439cb4c93cede5c8d13379c70959b9c61f989ec61acb92c5cf0c20c463debec44d9194c405e489c289b0abc2727a90c237861ec18e893ec11ed75ac0aa297bc0577e98c001035dbfdac4c8bf5f408abf446e33
  | 6, 5 => 0xfed3f6a6feada39dfe0a2758fd9ce33afd5b544bfcfe4c87fc8ff7dbfc5866b7f8bf57faf7644e26f74b0d6af5d78a13f5389e9af490ecd5f3cec7c3f2b7d272f19eeec4f11e59f7f0eb1e4af00d1653efb45a68ef7d8045ed971111ec680c11eb6be5e1eb61ea16
  | 7, 0 => 0x894db8b0891d3ec0875671708740a7a0863fbfc0854b334083d721d07f001d107dca6b807c4f17b07b3f6a507afba6c076ca8b5072f7f9a06eb86ba06e6a5af06cb4f900693111506846534061fa530060a6a3f05d95f5205b0d54a057ed5c205433d8904f27c6e04efe59204bc78390484cc9b045ad592044817e3041491590406ef9303d7999b03ac647f037b898703652a72034829b8034602490313303702f1115b02d6b59702c3a51a027bfc24025be685024a6857023627df023088800220a75201d9bbc601c8edaf01c7c30c01c0a2e7016eee0901314bf401261974010daddf010c7b6f00ddacaa00bd3370009d9877002bd6910026efe00015c2d3
  | 7, 1 => 0x10ffcc9c10f75cf310e836ae10c2f505105286ac0ffd77280ff63e310fd243600fa26a3a0f4dab8f0f3ec5f50f3385cf0f2360c70eb7cbd60e977a600e6fa2b50e34febe0e18e35e0e150fb00d9699ce0d1cb5990d16d6460cd582ae0cbe7aec0cb1462a0ca67d530c7135af0c5044100c3a54940c33e2950c0d2bf30bda75390b9cd77b0b9a2f320b802fe30b67d7a50b5267ab0b37ca880af567840a9c659f0a91bd830a8dbed60a6e173a0a5779500a4866b60a448bfe0a43a2c80a3b04730a35e04f0a27a3d70a16031a0a15f3e70a03363809ff173d09a901a909928d3a098f4acd097f320209744d7509380fd4091783d608ff05a508e436ce08b4d95c
  | 7, 2 => 0x19edad7f1979665919574436194a4127193520121901ba8619011df918c2ec081838238b1815c0da17fc2e0c17e67a60179f56e0178e88c91784a5ec1776e90c175e0d31175808f016fa6d0e16ebb48e16ac913716672ff0166030cc165ad6cc163044fe161f05b6160187df15efc27f15e7beba15e1007b15c96317159d0695158ea45c1557faf414e9bf2214cf928c14a557e014a27132147ae8ee141e5dc113db80c413cca60e13b644a213b0aa6913a5768b138e48961384daeb137d159a134d365e130fd46b130cb9c81302a2501302902812f79db512cb213812ba189012344f2212210860120d0f3e1193db23113ef7131129b4bb110d86001100ace4
  | 7, 3 => 0x21fd997521f97daf21b89a8621af3d442174f911215484e721462e592119934a20e5525020d44a1520cc784520b904b820ae554020a9d5a3208cfc252086e9f0207ba2a3205b4efb20525893204a2fe5204a0829202c095d200418631f5c86281f303c131efb0e661ebb6f221e6fda161e54eed61e4bb9171e2997161e106b711e0e51b91df8bd821db97ebd1d9eec041d6b72a91cf51ab41ceaccc41cd9d5571cbc460c1caf01861cadccc41c71e4881c402d061c355ec21c1b4f211be5404a1bc856901bbca6341baa94c31b71347e1b6db82a1b56186d1b265ac11b1bdf051ae00c811a8af6b41a82b8fc1a48036e1a4084d81a35a33b1a17ac7819f69888
  | 7, 4 => 0x2b00915b2ae907422a9d14172a994cca2a71b0ff2a6230c02a5c92ff29e34875299c2670296ceded29018c1128fb3b4428f4c9af28e7344628c82b4228c747de28b48a2f28a985ec2891e9e228727a44285c4dd9283e332628370b722829122c2795f4ba278b7ca52773b8db277030e427531fb9274327e3273ffb7f27240e7a26cf67d326bde4b6268b58172688cd3c267a268c26668a4326360693261f058326089d152604191425b1f571259602d1258993a2256d331d252dcab1252d1c2924b2ba8124a7126b2465667b241bded523daaaca23aa15062398168023622185233bb58922ee6797228d49a2228314d12277646122508b8922296db4221f1fc4
  | 7, 5 => 0x32698501325fc72432574ada322e896b320abe7131fa49f931db9e1631b11721318250eb311bb38730f8a76830ea050630c1874830be63353096061d305d900f2fce003c2fbed9f72fa77c282f96fda92f81dc8a2f60310a2f4f3ae72f3605002f2ce4cc2f1cdf502eecde952ee22eff2ec860f22ec3067e2ea2529b2e8511de2e4f5a0a2e30869a2e2d98992e1b1a982e018f942dfeff862df7d7e62df55b692dd1e7c02db8c1c32d8fa4172d6bd8602d4a41062d2626e52cf1b2a32cf0b8ef2cd3970b2cc663a72c9af34c2c8c0ea52c6d3d172c46766c2c3c23272bf82b272bb7946e2b92157d2b895bc02b6264c42b57f9062b57d14a2b41ce8e2b33cd12
  | 7, 6 => 0x3b8dcaae3b772aa23b6cdcb23b6018463b4f2ebc3b30234f3af7f12a3a8f6eaa3a6e72be3a6dfa2b3a6750383a1361173a12801f39b5888339ab11f4399419c33960c47f395d73d2395041b7390150a3386169bc37ed4d1737e525f1377e35a036fff84636e9b4de36c2c61036ae2358369f1995369d1aea367e9fd2366f70bd365c1b033652973f364a8554362166ce35d2ac593582d56735548116352a871634f5a8ff34c0a98034b1ebf234a4212b3489fd6b347febe2347ab70e3422af8e33fed9d133a2557d338ca33333754981336bcf1033689a1a3352c396334133a43315346132ff6be832958d943293c93d32865e7f328181fc327e91ab327dfa05
  | 7, 7 => 0x459acc524598f8e745553f8844f1bd3d44e89d0944c5664a449cab7f447f0811446036eb445e0ad8443990f343ed5e4243d6d2d5438d9ffd4357b9f7434e2aa4432daa8d4313e077428bfec14286ca78427afdc542669154425cbab842308009421dfd1941dca50e41d1236f41c9edef4128b858406732c94062af3140383abf3fea01423fa042613f66c3a93f61959f3f565a033f521db63f4290713f2e5e1d3f0ca2f23ef440913ef08c283ea41c313e80882b3e5784fc3df1af803dbcd7213da1925e3d8a41553d79f0be3d6d90453d53b7463d3953f53d2edc593cdde42c3caba7043c799cf33c763adf3c7613233bf15eaf3be1bdfc3bce382f3bbfd151
  | 7, 8 => 0x4f52bb704f475a144f3dc68f4f3155844f30de944f0acf314ef13e904e8a9fb74e6690584e04f6154deb8f024dd2f6ac4dcababa4d9eef3e4d9dd3c94d745a754d5727714d4045134d23f2344d00fea84cdeec904cbfb1264cafc42b4ca055284c83a5fa4c1cf3cc4be9b81f4b5bdbda4b4d97c54b453a6c4b0bb0284af7ca634a8b9c8d4a80849f4a77870c49dd75b749b1e552496638ed494dc8ea491384b748eba98648d1af4748a074f0489bf2044890b207485aadf0484b38dc48471d16483e998a47f5327947f4248547bfe5134776b23b471a17ac470c69ff470492d146ef871d468e74ce466de167464014534634331746250cd24611317c45f008c2
  | 7, 9 => 0x57d5f08357836091577cac4657725e565744d1d657105f8757070c4f56cf2e8f56b5173b56b3e7e056a319c956832d6156706fb2566cd1dc563cbfc7562a450e5600458e55eca32755cf1240556ef3b35569db405561a41a554d3e56551bf51d5511d20554ff352254ff0d6654f180ab54c5ed8654aff8ce54ab7b945497707f54907275548979ee5476faa3542b245f53ff568753fe502253f4d42853e2c52953b93c0053b74a9a539ffbf05342b96e533f520a52e892b351d60f31519b33e6517d032a512a4ed85105728150a895735052a9ec50216f3b501cef11501af78e500b2b294fee32ef4fce385c4f9dc3754f9b58fd4f9572af4f7e7cf44f56601e
  | 7, 10 => 0x606915e760633bfc603d677f6039df886036b916602730d05f58cc9f5eab79985e7a70745e7a48b85e2af37d5e240f755e21f32a5e087dba5e0501665dfd2e695db06e0b5d3e28165d3864b65d2738d75cc313585ca815a85c6f06355c5f2fc45c5e381e5bff5dc45bf9ce315beec3b25beaa7ec5be9bf4c5bd7019d5bd404c65bc1c96e5bbb63e35bbae5095b5bdba75b2f385c5af9d14a5ae63bb05acaf7bb5abda2825ab49b4a5a93e17d5a82492a5a659f515a50481d5a42c9925a3f1ea55a25d2055a1bef2859d13eaa59b96e7759b50b9859b0721d598bd1275913de8958da27b558990b0c588dd5fc586e969a5810bbf3580f9c8b580d9510580195ae
  | 7, 11 => 0x6a5d6d8d6a28a5d769cf6743699a39c269837526697306c769659e8c6931d896692ad35568f996fa68e1c6ae68da98a76889e07368825b346869785c68493ead67fe6ecb67dfa94067626fc1675cdf696747949567429e446706b16a66fc8cd366e2dce066d4866a66c92d0466b227d966a7d9e9668c1d89662772626624343c65f834e665cc0cbf65cb6ba365a3f96a65a24d6f65a1aa9e64e7d4c564b2fce3645d12ab643c4cfc6401096263d7187c6368653463598c06630aa44262f9466b62e1516562ccf2c46261d50e6236c44d62369c916227006461c4ca0961ba7c19617e618d612176f4610e0eaf610723526105ed1760b4ef9f607c51dc606b45c5
  | 7, 12 => 0x7412062773ec8ea573e0f2557377417d737609257372886072f1848772395a88723873b2722188bb7219f05b71f0a60171d1ec5d71ca9ab87199e6aa717cb6c0715faa2e713c407e70fde92470dab2b370c409cc70abd6ca709007b3708f8134708c04e070770a3c705a60a27047e444703d20ac6fe36aab6fe18a426fb564ed6f2fc79b6f0d31046ee49ddb6ed9ebf36e93a4626e3170506e295eb96def1a866ddf322d6d97da976d9071996d7311ac6d61a6ed6d5cf94d6d3864836cf2dada6cf2899a6cec92016ce793366cc0946c6ca2f2a26bbc6e266bb9b00a6b7f01cc6b71051d6b34f9f16b2975c86b12ba756af397156ac05b686a91573a6a775071
  | 7, 13 => 0x7b2cdee67b2246947b205a2c7b0f8c157ae2c92f7ad33f027ad042277ac3e5427ab94d377a9af9cf7a7bde1f7a6cb7da7a43d3547a3115a57a18cae87a11fe8b79f31e1879c7bf12799058d57947844079241d717911f3f078c7fc7178bfb35978a679a9786ac26e77fcaf7477e914aa7791050e776d562d774daf85771b1afa76f40fa176f2570576cf6a3a76bc47ef769cd141768628ac7684d7477671f94a7655c9c1764e922d761b00327603029975eb62dc75be4e0675b65fd3759330d2758df98c758401bd756ed0747567283f755e06ef751f57d87516bf6674ffc07c74dd188574c31e337480cfe8746f70fc746eb095743ee0ce7429c6ea7415c864
  | 7, 14 => 0x8469c0f9846045eb84554d61842ce847840328a083fe0d7283cb0ce183bdb7d783b3d10983631c428327345182688dbc8266625e82649a20816ef6648168d1ec816145a28159c9f08142ead8813b656d8113aba380b062338096d1e380761e00806bd0108056f254801ede11800163fe7fa386e27f7b8afc7f7740317f6643967f0d5c5f7ef40c837eeebb767ed72b9e7ebd748f7eaf71887e2c17d27e1a41d17e15482a7e0543c57e01dd267de9c7417dd76e347dd0fff87d7f39fa7d6c15fc7d573e807d48d6c27d475ee27d2177ed7d0d2faf7d033f977cd4847c7c6de0167c4de4f57c17c3c97b6994847b4e4f277b4e07a07b3f20127b3c6fc47b303ff8
  | 7, 15 => 0x8c8f94688c492e8e8c4661908bea85a18ba7fbe18b7973b78b333b408b313f378ac96ee18aa2b39f8a9de6938a990d948a6c67b38a3541e58a344baf89fc154189f3052f89d827e989a8159289a68d6f898eedb2898c180c896d434e895177728949df0988eb1ddf88dc4f8288db1f0e88c9ffe5884a06e7880cee8687f8a54687ef607b87e6404787c5dd0987895217875cc5a7875bae1686f5959186e9adc286d4761386cc72ee86b9a1618698f625868b433b8687d5498676cf7186543c5d8653a9c88647bd1d8645f255861c2e0f85d32e1385caad4c85bd7b3185ad787d85ab29b3858b4554857a9b8085325e868505c93884d58833848f9194847892e4
  | 7, 16 => 0x95ee74c195c5ea9c95774b2a95738f3a9537cc9694c45f1a94b8725694b4569094b35c5a949cb6d394750ca2946084ed9441725a943f0d8693875126937bc7e4935d902193455bfa933652cc9334d6a19303171f92cbdb9a92a543ce929de29c9248a4349247986191d5fadc91d10b0191c827d091945fd991748ace916babf3913362cd9113a2ba9110daea90f27a0090dcb83e90cb44529098da1c9063f77e8ff1716e8f8fbb278f599bbe8f4736618f212ce38f1e1dd48f0e14ce8f0d1f5a8ef1d9fd8eec82708eea1bbb8ec5d16a8eac1c1c8e51afca8dc6d0338da15e9c8d6196138d4c72af8d44168d8d33e3ab8d32f1478d31ab898d2a907c8d0967c2
  | 7, 17 => 0x9d1992669cf785229cda5ec39cbc98229ca0039b9c8b4a339c83ed149c8253ef9c7455d99c663a479c5f68719c5f67f29c5450049c115c8e9bfcf2f59bab27c59b7673659b0e5f319b0d9c679aff38ec9adddd159a9a9c9d9a90102d9a8f70539a8db0ae9a5d01ff9a552cae9a3a2cdd9a383f6a9a1ae87b99ffa31e99f0740999eba47299d39a8b99c3a88c99a96ef6998c3f89993a6305991a769d9907b8ee98f0df7498ede31198d7655998d5e95c98d1428798a8cb259886f9ef986c12939841accc981f8bc4981c1dba97e1972497ad9c0c97acbdb197a19848979656a297332a1497248a2996ec295d96cabf27966c1a70966738579621f4229606b4f0
  | 7, 18 => 0xa52e01a8a5183773a4d55030a4d3afe8a4cde5cda4c9cd0ba44f2b4aa355d875a3120dc9a30438a1a2ed63c6a2d4b0bba2d128c4a2af6169a23cb56ba23c6f93a22520e9a1d88848a1d49452a1cdfa4aa1bba7cca1996e1ba17cfcbda14e09a6a144e972a128f1b7a11191f4a0fb21b0a0ea9daaa0c97d86a0ba5741a0a291f7a0675eb0a05e6b1ca03607f4a0331f3e9fe9ec669fac8b849f73db939f55cc2d9f4f3b7b9f4636889f28fb8b9ef5815a9ee8402f9ed902429ed032089ec525f09e937c8b9e7a98829e5b78069e522e459e2165459e176ecb9dede79d9dbfc3e49dba3eba9db7aeba9d8b78239d833d0d9d693aad9d68ba619d487c209d29943f
  | 7, 19 => 0xae322b3fae320383ae27b593ae053432adf88a58adede56aadc0bf04ad8f2f48ad673362ad49e388ad3c9579ad222919ad17eb54acabc3d2ac9d4b7eac65e7a8ac5bd2c7ac52b293ac2a84c5ac124d99abc7603fabc3169aabbbaa1babb50135aba17a17ab8d39dcab7527d1ab40e85fab392a54ab2b35feaaf7b587aa9420a4aa7ec95eaa66fef0aa5056b2aa1d5a1ca9f31830a999d69aa98b533fa93de178a92d13a9a8f88e46a8dc3fafa8b65b9da8b2df49a89ea247a890d603a82e5aaba7803ad8a7501816a6d67604a699e0a7a699b8eba6935b48a668c145a6572f44a638dc61a626a7f1a616e4bfa610798ba5f12649a5d11986a5b70c88a5a23351
  | 7, 20 => 0xb89a4bd5b874fc83b84bc6d0b845b87ab8364a28b7f7ffa1b7ae08a2b78e6097b777c4cfb75f0935b7599c14b754e947b6d0dfbbb6c11026b6a0808bb678c9cab6783b91b5f18713b5f12616b5a4d64fb5a174f8b57b861fb56e394bb55bb435b5582c3eb5179399b4cd11d0b4b86120b4b13997b4098ec8b3dd09e5b3dc40a1b38e477eb35d48eab2f71c90b2df2d80b2de4f3db2754e97b25f9167b2115aa0b21132e4b2050e1db203ce36b1d6f7a8b1c24a7fb1bad7c1b17be717b14d27d4b146292cb10c4537b03607c1b00c6a1baffadb47aff3f7a7afdf39f1afa095e0af95b2a8af9154f4af7d8e39af6debc9af667fe5af1f06f9af12edf9aeb15ffc
  | 7, 21 => 0xc0c99b53c090f7cfc07bc497c05b6139c059c81fc047c27ec03e47a5c03691f8bff10ca5bfee87bcbfd91259bfb5d86fbf9f4a40bf9eb5febf9a88d3bf96f89dbf7ad17dbf6b8354bf6b2baebf602095bf5f408abf4c849dbf2e94b3bf16cc31be3fb74cbe3316a8be31eb63be0edd4dbdc78934bda6d551bd6609febd482c64bd2c47f6bd166e26bd0f724abced9093bce39d11bc53f60abc21c0afbc1a0e58bc0d8811bbfa41b6bbe24509bbc864ccbbc5da1cbbacd4a2bb43bf1abb427227bb3418a8bade83e6bace1b3bbaae640cba8f6825ba1a5619ba0ae387b9f98eaab966b376b951cb63b94cd0e8b94bde28b9375b9fb9113bbdb8d73c9cb89cf869
  | 7, 22 => 0xc9b4237fc994b0ecc94813a0c945605bc91f10f5c91bed65c8f6e72fc8c84686c8bb1e6fc8ab8a9fc89e641ec871f6cbc861f688c854c46dc825cba5c820d431c813aa97c800b15fc7ff40e8c7d6f5bac7d6cdfec7adb006c7ac598cc7a59af4c77b0414c7383d11c6db6c58c6ca3cd4c694e9fcc628f1cdc61e73d1c5fd924fc5c6048cc5c05a0ac59b4121c56630fac55a2346c5464492c537b917c53766f3c53386e3c53154c8c526a1a9c4f3ccf3c4a55fa2c4a27a40c45af3f8c41bf71ac3ede37cc33afd29c2d18c7bc2ac82fec2589c56c254dd41c24e5a2fc1e6d52bc1dcdf04c18604b2c1816788c15d3254c14a74a5c13f4979c1384c06c1275bc5
  | 7, 23 => 0xd1b12bfdd181a991d130158dd0f9b3c2d0e5cc5ed0e2cf0cd0d19668d08de2d9d06b46ecd06336b0d0590796d0563805d04e8caed02cc86ad02833bad024ef3bd0070b00cfcce651cfb91ec9cf7262f4cf03fb04cf007eb0cefcf6b9ce860bb7ce763cc4ce143b7dcdd54932cdd53e1bcdd1fc9ccdcaa175cd8b460ccd69eea3cd3d5fe9cd333cd1cd2dcdf1cd274301cd221a8ccd0b20feccf611f9ccf1fc32ccd6c374ccb0237dcc9ce5a2cc8c178bcc88d239cc478247cc3dd6abcc2a4790cbe94350cbc0b069cb82671bcb64243acb503a95cb48f4f9cb214f4fcb176c72cac62a48cac3a190caaacbaaca3e3972c9e74de4c9c9b956c9bb3a42c9b7449f
  | 7, 24 => 0xd8bcdf0bd8b3a6c1d843b87ed79fc674d761f70dd74fbb92d74b9fccd739dc77d70629ebd6f70c71d6ecf6dfd6e6c563d6d0b800d6cee20ad6751751d654ba97d65213a9d64c5e49d6377cd4d633f60ad627f433d61e9a62d6037abbd600bbaed600ba5dd5fe0f03d5f4d95dd5e11923d5c22955d59a69e7d58069dad5669d3bd540ef52d515bb5fd5028768d4faffb6d4f9c91cd4c3fe82d4a27a0dd4a25d6ad43ee6d4d42dbc0fd42cda16d40d082cd3f0c7d1d3dcceafd3c8e790d3a96ad8d39c51fed3984e2ad387fbd7d382c7acd3628d8ed32725d8d303e4a1d2dd2693d2cd0fbfd2c617f7d275bea4d271b2e9d240b5b8d2218c4dd202a09cd1e85b86
  | 7, 25 => 0xe0dd078ce08e32fbe0656ffee02ea024e0277a65e01c9ac7dff0c459dfdd4bbcdfcc4edcdf9f142bdf857193df7e4a35df752a01df358e02deea97d0debaf748debad3e1dea0d563de635fcdde50faa1de1a2cf5de096a95dda7b50cdda77ca8dd8c6fafdd749ccbdd455094dd34b1b8dd1950dedd191330dca5f28adc7605b3dc1e7956dc198727dbf17df2dbef145fdbbbd8b2dbb49797dbb46fdbdba99926db8b9fa6db8828b0db57d808db57c61adb4e918ddb126aabdaeafa2fdae8fa02daa84752da7d8061da78f9f4da706628da222d67da208f12da17b84ada10618ad9ec8cf9d9bea2ced98405e5d969bdaed944bbf7d9310d54d8ca2c7fd8c49050
  | 7, 26 => 0xe8bdf12de8b96856e8a59ddce87bdcd7e83f33b2e83a225fe835be74e7f9ecdfe7e1bd1ee7c77049e776c717e6c04563e69c1567e668c321e65905a8e630e206e603d098e5ef5695e5eb0704e5e99108e5d3c32de592816be575d4bfe574d706e56cbd64e53031e4e4f43369e4d7559fe4d3fea7e4cb9d88e4bed49ae48cc53ee485ba91e473f0f1e41a6e12e3e840e8e3d9d697e3c85480e3b596d1e38db4d9e36e83d1e315edcae2ecde1be2d39074e2a785dae2a5312be2a40986e2989782e270f368e25b2778e2443485e243d4c0e2269ec9e1ed1569e1e899f6e1a96f2de19ab778e193e6c9e182e072e13de105e13c4d92e0f8803fe0f770d9e0f0d7fc
  | 7, 27 => 0xef3c85c6eed29caaee9f484bee9ac4e2ee587d50ee4b3756ee23b6ebee0f2c2aedee4617edb5ee6dedb54efbedb1d2a7ed9a551bed853575ed828e9eed7f06a7ed4a3ecaed3d216ced36b700ed279227ed2790bbed10be9eed0991efece846cdecb0f16cec8630b2ec84cd3dec5b0c38ec581153ec1a5c24ec1a55b1ec0c0acfebcdba36ebc656c8ebbf6fd7eba62559eb7c2e94eb7388ebeb6cff7feb600aeeeb5b6847eb502601eb477ce2eac536a7eab89a10ea86bbddea6f674aea5ac554ea4dbb54e9f35729e9d6bf0ce9d5f3dbe9d2a346e9c8c069e9c7d1f7e9a35f3de96612c8e965b42be95de944e93e7fe9e93d17c1e90c1447e9000c28e8eb90d0
  | 7, 28 => 0xf65173b6f5ef30d3f5603df3f55246cef54ef452f5261e7ef50b5f9ef4faca9ef4cad83af4b52652f4a87c20f4a67251f4a16f80f494a606f4920bdcf48dc47df4809262f47418e3f4737d4cf469caf3f4392e95f41d8411f419dd68f4119e02f3c522d2f39b116df383f695f380d692f371a3e4f3667e36f3643e79f35513bef33ec79ef2f19ae5f2f00546f2d5091bf2cf0fadf2c866d9f28e22a6f25e5fc3f255bc5af2467e6df236e2b7f22a66b7f1fdc921f1ee5b8bf1eab913f11a2739f0efa983f0eb88a8f0cbc6f1f0ca90eaf0c94cbff0c4bb2ff0befecff0b3f493f0af8180f0a4b23ff008d9a9efed1434efeb3a30efb97255ef7bc3b0ef5f6388
  | 7, 29 => 0xff8e5b83ff797c13ff7515ceff5f177aff49b02ffef5b678fe8e9fb3fe8323fafde618fefdd85e3dfdcf3e09fd9c6aa0fd9364acfd8d0b63fd44abd8fd3b8b21fd0886c5fcead502fcbd73d5fca1b367fc792c06fc7440fdfc6db308fc67ec09fc5978d2fc29c4fafbc6e395fb9fd784fb8547f4fb44f4a7fb3a3182fb0291e7facd6278faa06856fa6d2ca9fa1d9856f9fde3c6f9f6ba5df973ffa9f9573119f928661ef91d0ef5f8b10098f8aa079bf86e9ce7f85763bff8534844f84907b6f7f60feef7c4f1aef7aedcd5f7ae3510f798daedf78595cbf76914c4f766e720f75b0221f6f0d14df6be1b59f6a6a6fd
  | 8, 0 => 0xf5b4b4d0f0eb80d0e0eabe20dcb36fc0dc84fe20dadfa5a0d3268a60d1f0d050ca67d530c96cc030c8c6ab90c773f860c61d3620c5d09e50c3965cf0bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a1983df09b19a350958a75709362f25090539cd08f35af2088e2d48084ce464082f42f207c4f17b078c2302074f5184072f7f9a06eb5efe069910f8068a0226068504fc0542e9eb053879fc05133d1404f8aa7203c5ab72039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d030225911702211b0c0207384501dbcf0801203cb5011ae94c00e34df100ddf2a300cfb35b0028e6e6
  | 8, 1 => 0x1d29cf891cf51ab41ceb37d71cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1afe2ed51aea0a4d1ac0a6871a8a871e1a69146e1a3c9bce19d9378519cec22119adf713194af0fa191da051190c087619056fde18d249fc18668b02182316f117e236e6179e925316fa6d0e168f19c116410bfc15d5932115c9f8f4158378621526407d14e4c63814a557e01472a59a13e03d4013d5d67113b9b29913b0aa6913a622901398ef50137f559c13753dcd13741cbf136e7e03134c04e31344524f13172ba712afea6012859ef0127e0843120d0f3e12034bf411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a0fc3b1df0f8b0a81
  | 8, 2 => 0x2c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852b18875c2ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c14690299e18fb2993b03c298a64c9292cd5a028e43b1e28d3e30728d33cda28c93b4a286ba29d281f543527b71d742795f4ba27700177273c54d62629e4ba2603f20d25b09a14254a64ef252c39f925050bbd24ebbc0224582c84242898c82406283b23d66c0123c8f7f1239cfdf32386ef39224ab5592240676921462e59213adaef211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac204a082920413c611f6c42e51f598dcd1f233dd11e1f0c7f1d6cc125
  | 8, 3 => 0x394fb8b4392c4c5d38b59803386f3fd638334b8d38066d9637db8c59379bce5137839df3375cae673758d8c136c21e2336b8da2f36a4a3bc3665029135d682b235758c3a353ad8eb351f28e73517af45342fa729342ef2dd3415ef49340a2dc333fa8a6f3380ffa732b0d2f1327bf05332624d2e326090e2321af59831f62cad31e4c1ee31cf51d531caa44b31b1172131a90883316d48f4316461b0315b8c3831579351313616a930f8a76830ef0df930dfb2f830be6335306723462fa0f73f2efa42272ee480802ed6cecf2ecb0af82e8161812e4d59812e1d54c32de250752dc2dfc42dbc729b2d9c2f0a2d8fa4172d8ab2772d85324f2d5db3a82c75d4d2
  | 8, 4 => 0x47b97a1f47aa8650479eb2bf4747e7a84729fcca467d24f34674aa7a466ebc01465f8381462e36a1460f732745f21165454ab35b451c491b44cc331244bce07c44a1f912447cc9884464ac9d443d19be440aae1c4340ea8c4328eb01431145a44273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4123d2d441082a1641063c8740c7e70740bb7374404bf1993f565a033f3c68383ef803273ea9d6383e8e344a3e70b6583dd5d1c13dc259163db6d5af3d79f0be3d64d1663d421e443c5a87423bef7fd43b772aa23b6409d33b26574a3ad1ad2e3ac240543ac0c3fa3ab903833a4ff25939b9f00639b588833958a0f3
  | 8, 5 => 0x5709eed656e8bb2356cab36256bc14ea55eec6f455b5695755802c59555817c9551c322b551bf51d54faa4b654e7127f5497707f547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c74340529774c25288adbf528778155259d3f65214412e51e8ca4851b693ab5146eedb5132e2df50a5f51e5024b8534fd860234fd5168d4fb656414f3dc68f4f23b3f54f18773d4ef8d9b44ee79c974ea4dd984e0283ef4d654bd94d625a1e4d54562f4d4d1ae64d1f0d0a4c197ce34beff0934bc1e32f4b8bd0864b7de2204ad6c4c94a80849f4999d4f84982a83a48ecdfec48c49ed048812873487a726248729a87485d335648262bfc4824f9f1
  | 8, 6 => 0x653f837665386bc564ea79b163edca6b632cf89862fdb38362e4a82462e1516562c0d36d6256236e623d59bb61c4ca0961acaf4061aab76f619d587e6182ff09615fcb7161437d3a612176f4611f4c9560e2837260de9ed760800df65ffebdc45fe8db155efb95e65ed814615ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df503545df314645d9313835d7a95f95d5a6afc5d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c6d87de5c2fe5c95c09abb45be9bf4c5bd7019d5b9c324c5b642e405b104e755b03cc9f5ab1743c5aa50f235a718fc25a659f515a5db14f5a3189ca58d9d41758afec95586cdc5d5843cc14
  | 8, 7 => 0x737e3fee72f0848b722f1a60716e180b712eded37124643070c409cc709f29e0709007b3701cc08b6ffb47d66ffad12e6ff842d26fefbffa6fed42076fe72bac6f534a0a6efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6db13d6a6d9071996d7021b16ce1db266ccba2d86c9dac1a6c7230226c53776b6c3fb0cc6c2af9786c21c35c6c0355d96bc50eb06ba28d866b6945db6ab65cf36aad1ab56aa615616a64da186a49ed7c69a020e96990f250696c7d4d6905f1de68cac957687be4eb67c3833567226952670c27f966a83bea66a00faf668492776673a3f36633c4bb661c891c65ac0cb865a9e55465a3f96a658d4dec6589e6d0657e3cb1
  | 8, 8 => 0x7e29b6107e1a41d17df89e587dbe67387cd45cc07cd1c3137cc8d37b7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af7a11fe8b79eed83c79eac4a479925e63799058d57947844078e8b0d578cb407b78bbf1df789c2ad678684b4e781bbe8877f911f8778082467761408c775fe21d7703944876f5200b76c6f065768084537656ba3b763302ef762e800a75ae762f75a3384475835276757993917546e97a7506df3b748f851c744b2fc67433b9e773f2d57473effae773d6544573ce2ab6739aba4d
  | 8, 9 => 0x8ca08ee28c564a1f8bfe1f158bf9ac1f8b46ae338b44b64e8b313f378b240d1c8af104c38addefd28abc432d8a80765f8a59084f8a31c075891d8b7389002969887fc3178836d17687d44ae6878f7c00873e4523873abcfc873a781286ca8c49869920c38679d8ee863e8dca85ac8cf985618e778552cf1784c7ef0684a4eb0984833e2e847d64f5847427a684554d6184515c6283cb0ce18379858d8335bccb82bdd06b82912c5381a96b4a81825f168166b81280f8674380bf2f298096d1e3808328c380761e008065600a805cdfa18059a252802bb5fe800163fe7fe33ba27fd0a08c7fc58d287f4e6f717f4caa8d7f3218677f07cb617eb1fcf27e439ce0
  | 8, 10 => 0x9b2729919a6fb1559a6434249a412a469a1ae87b99f3538199ef25fd99eba47299e605dd99d191d899b0d3c29980045f99563c299953801d98ede31198c4220c98a02c339856c76d973ed5bb973e1753971d1063971b78fa96d0746a96bfd52d969dce769631d63d95f6170295beaa369575775e9510fdda946db52f9462b9ff943c37c09430861d9415222e93ef512a936e5d7d92e0a5cc92b76c1d92586433924c0e4492271bc392251e76916cbbed913ca0a89132947790f3b9b090bdf752904481bd9016997d90063eec8fd5b8278f7e85b78f0d1f5a8e6174548e51afca8d9263128d8d8c8c8d7d2b808d7050208d6196138d217f1f8cf9d90f8cf5db51
  | 8, 11 => 0xaba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faa9167427a89c5e09a87d0737a854886da8249728a7d86a90a7d6ccb2a7b45779a7a34756a7451c10a7325707a707e295a69ea38aa699b8eba6132c8fa5b90342a5979a20a54897d8a51d260fa4b1058ea493f4f9a3bc95ada34944c9a31aba40a2dc573ea2b5914ca2856c09a22ad984a1f93924a1b7ccb9a1227608a11191f4a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fdffdca9f9d36f59f7083209e937c8b9e7fde839e3da5289e2ebeaa9db428559d99e6009d74f3089d5b548d9d4346a79cc887c49c702a6a9c5450049c35912b9b53d301
  | 8, 12 => 0xbc1bf5eebbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba5dd02cb9b6b765b9a9397fb917cd8fb91526ddb8c5c946b8acea46b8a6039ab89cf869b7f7ffa1b7f3667ab77b7096b777c4cfb6e81122b6d8d75bb6c6f64cb6b9fdb8b54ee1f2b5416367b4cd11d0b3a73663b398956eb38e477eb38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b288bb04b2840b19b2716118b270e6dfb21132e4b1c7f7b8b1c03c6db1b9b89cb1835a13afe6373aafb0ccd5aedf1bd4aec60e88ae9e95c5ae42d19aae320383adeac070adb40031ad8f2f48ad8c860fad3efc7bad2b887facfa78fdac857047ac6a2aeaac0707d9ac040c56ac03c689
  | 8, 13 => 0xcb0bf4d2cb078035cacc134fcaada87dcaa8a944ca6f605dca247a61c9a9074bc93813c2c9317ce4c8ddcc02c871ab81c8056c20c7d6cdfec7a1eb60c74fc98cc749d4ecc712a95cc6ff1725c6961c3bc665ab70c65c11b6c5c05a0ac5b466f5c5abd254c57e8c6bc57106b6c56e85b2c520b378c4fea445c4c3a943c401c7bcc3edbbc0c397ce49c35c2706c31a71ffc2f82f95c2838668c25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c174ce48c0b1d38bc05ae385c01f313fc007f3c7bf6ba5fcbf203be4beaa9bedbea0b357be9151c1be46a967be3cff8dbe137c31bde04f65bdadf2e6bd919daabceb6dddbca839f7bca76cc7bc61b383
  | 8, 14 => 0xd866e599d7a55292d76b586dd7575791d744e4e4d70629ebd64c5e49d5d1d8d7d5a17579d56e1b5dd56a2110d54d50f2d544fd3ed4faffb6d4f48d21d4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3c19d67d3770f2dd33ae6d7d3261dd9d303e22ad2ef6187d2e7ae7fd292fa8ed271b2e9d220727dd1f2a976d1bae1c4d170931fd14d2c02d134612bd0cad57cd08ef8b3d0198869cfeaf2a6cfe6e6c3cfe6bf07cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce21b05acdfdc547cd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77ccf7257bccf611f9cc498e70cbc2a3a1cb9ed109cb75a411cb644391cb64243acb4cccc0
  | 8, 15 => 0xe7484ecae6c9add1e6b6c017e6666fb2e646e807e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee42de242e3e7eb29e3db6be9e3c899bae39c45fae2b31bb3e2699555e1b418c1e15a8946e152439de11b01c6e10884fde052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df752a01df632782df333469df3041e7def13f23deea97d0ded08536dec9a6b6de979f3fde635fcdde2301cdde1a2cf5ddcd7784ddcd5c28dd2676c2dcae7700dc6d9039dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3da67937eda3bba91d9ce1a0cd98aad38d980a4dad96314cbd92f797bd909a4cbd8bf007fd8a178c2
  | 8, 16 => 0xf6ba45b7f6b1a46cf65a6128f5d284e5f5b7f4c5f52ca743f50052a3f4ea3e47f4e5aef1f4d53b27f4a87c20f42190f3f412b20ef3f7ad9df3b5d1abf3a764faf39a63bcf2d80fa1f2d2750bf2becd6af29d48ebf28e22a6f284aa95f2806609f2721ab8f2301733f16dda4df1585dc2f1551f9cf110d2ecf0fa02bdf0ed0e96f0ca0198f0c94cbff09436cef08bbb4af023cf4bef83ac5cef602a22ef463ff4ef3c85c6ee43f5cfed4cb68cec628b55ec4d3744ec49cb77ec02065cebbf6fd7eb9a0147eb9773f1eb6e52dfeb629153ea6b2033ea5ac554ea1cb7a9e9f35729e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7ab06f8e7a23e5ee7919837
  | 8, 17 => 0xffdc5800ffa59132ff8781e4ff42f187ff11ddb5fea82cddfe1aa226fe02d276fde618fefdae81a5fd23babefcfd74c7fc959272fc566e63fc278b8cfbd7cab9fbb7c077fb692170fb443382faea3f8cfa3b72c5fa15893bf9305a69f891dd94f886cad6f8213c27f7e6f7f4f7c4f1aef7705476
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd85e9baae823aeeab7be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffff0000ffff0000aa00aa00aa00aa00aa00aa00aa00aa00ffffffff00000000ffffffff00000000ffccffccccccccccff00ff0000000000f0f00000f0f00000f0f00000f0f00000aa000000aa000000aa000000aa000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffccffccccccccccffccffccccccccccccccccccccccccccccccccccccccccccf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0ffccffcc00000000ffccffcc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa0088008800aa00aa0088008800ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00
  | 0, 2 => 0xfff0ff00f0f00000fff0ff00f0f00000ff00ff00cc00cc00ff00ff00cc00cc00cccccccc00000000cccccccc00000000f0f00000f0f00000f0f0000000000000aaaa0000aaaa0000aaaa000000000000ffffffff000000000000000000000000cccccccccccccccc0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xff000000ff000000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff000000000000ff00ff00aa00aa00aa00aa00aa00aa00ff00ff00aa000000aa000000aa000000ffccffcccccccccc0000000000000000f0f0f0f0f0f0f0f00000000000000000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 4 => 0xffffffffffffffff55ff55ff55ff55ff55ff55ff55ff55ffcccccccccc000000cccccccccc000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff0000000000000000000000000000ffffffffffffffffffffffff
  | 0, 5 => 0xf0f0f000f0f00000f0f0f000f0f00000ff00ff00fa00fa00aa00aa00aa00aa00ffffffff00000000ff00ff0000000000cccccccccccccccccccccccc00000000ffffffffaaaa0000ffffffffaaaa0000aaaa000000000000aaaa000000000000cc33cc33cc33cc33cc33cc33cc33cc33f0f00000f0f00000ffffffffffffffff
  | 0, 6 => 0xffffffff0000ffffffffffffffff0000ffff0000000000000000000033333333333333333333333333333333ffffffffaaaa0000aaaa0000aaaa0000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffff55555555555555555555555555555555aaaa000088880000aaaa000088880000
  | 0, 7 => 0xddccddccddccddccddccddccddccddccf0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00aa000000ff00ff00aa00000000ff00ffffffffff00ff00ffffffffffffffffff00000000ffff00000000000000ff00ff00ff00ff00ff00ff00ff00ff3333333333333333ffffffffffffffffff00ff00ff00ff000000000000000000
  | 0, 8 => 0xcccccccccccc0000cccccccccccc0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a05555ffff5555ffff5555ffff5555ffff33333333333333330000000000000000ffffffffffffffffff00ff00ff00ff00aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00ff0000ff00ffff00ff0000ff00ffbb00bb00bb00bb00aa00aa00aa00aa00
  | 0, 9 => 0xaaff0000aaff0000aaff0000aaff00000000ffff0000ffff0000ffff0000ffffffffffff00000000aaaa00000000000055aa55aa55aa55aa55aa55aa55aa55aa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000f0f00000f0f00000ffff0000ffff0000
  | 0, 10 => 0xff00ff00ff00ff00aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55cccccccccc00cc00cccccccc00000000ffffffff00000000aaaaaaaa00000000ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000000000000000000055ffffff55ffffff55ffffff55ffffffffccffccffccffcc0000000000000000
  | 0, 11 => 0xff00ff00ff00ff00aa000000aa000000ffccffccffccffccffccffccffccffcc00330033ffffffff00330033ffffffffffff0000ffff00000000ffff0000ffffffccffccfcccfcccffccffccfcccfcccffff0000ffff0000aaaa000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000
  | 0, 12 => 0xcccccccccc00cc000000000000000000ff00ff00ff000000ff000000ff000000ffccffcc00000000ff00ff0000000000aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaa0000000000000000ffffffffccccccccffffffffccccccccf0f00000f0f00000f0f0f0f0f0f0f0f0aaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 0, 13 => 0xffff0000ffff0000ff00000000000000fafa0000fafa0000aaaa0000aaaa0000aa88aa88aa88aa88aa88aa88aa88aa88ffffffffff00ff00ffffffffff00ff00ffaaff00ffaaff00ffaaff00ffaaff00ffffffffff00ff00000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0a000f0f0a000f0f0a000f0f0a000
  | 0, 14 => 0xaaaaaaaa55555555aaaaaaaa55555555cccccccc88880000cccccccc8888000000000000ffffffffffffffff00000000eeeecccceeeecccceeeecccceeeecccc88880000888800008888000088880000cccccccc88888888888888888888888800ff00ff33ff33ff00ff00ff33ff33ffcccc0000cccc0000cccc0000cccc0000
  | 0, 15 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaacccccccc88888888cccccccc88888888fcfcccccf0f00000fcfcccccf0f00000ffff0000ffff0000ff000000ff000000cccccccccccccccccc00cc00cc00cc00ffffffffaa00aa00aa00aa00aa00aa0088888888888888888888888888888888
  | 1, 0 => 0xcccccccccccccccccccc0000cccc0000aaaa0000aaaa0000aa000000aa000000cccc3333cccc3333cccc3333cccc3333fff00000f0f00000fff00000f0f0000088008800880088008800880088008800cccccccccccccccc8888888888888888f0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffff00000000ffffffff0000
  | 1, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ff00ff00ff00ff00ff000000ff000000ffff0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f000000000000000000000
  | 1, 2 => 0xf0f0c0c0f0f00000f0f0c0c0f0f00000ffffffffffffffffffffffff00000000aa88aa8888888888aa88aa8888888888fc00fc00fc00fc00fc00fc00fc00fc003333333333ff33ff3333333333ff33ffcccccccc88008800cccccccc88008800aa880000aa880000aa880000aa880000aaff00ffaaff00ffaaff00ffaaff00ff
  | 1, 3 => 0xaaaa0000aa000000aaaa0000aa000000f0f00000f0f000000000000000000000cccccccccc00cc00cc00cc00cc00cc00ff00ff00aa00aa00ff00ff00aa00aa00aaaaaaaa88888888aaaaaaaa88888888cccccccccccc0000000000000000000055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaa
  | 1, 4 => 0xffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffffffff00ffffff000000000000000000ff00ff00ff00ff0000ff00ff00ff00fffffcfffcf0f0f0f0fffcfffcf0f0f0f0ffccffcccccccccccccccccccccccccc0000ffff0000ffffffffffffffffffffcccccccccccccccc3333333333333333
  | 1, 5 => 0xffffffff00000000ff00000000000000cccccccc33333333cccccccc33333333cccccccccccccccc8888000088880000ffff0000fafa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0a0a0f0f00000f0f0a0a0f0f00000999999999999999999999999999999990000ffff0000ffff0000ffffffffffff
  | 1, 6 => 0xffeeffee00000000ffeeffee00000000f0f00000f0f00000f0000000f0000000fafafafafafafafa0000000000000000f0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff00fff00000fff00000fff00000fff00000ff00ff00f000f000ff00ff00f000f0005500ff005500ff005500ff005500ff00
  | 1, 7 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffff0000000000000000ffffffff00ff00ff55ff55ff55ff55ff55ff55ffffccffcccc00cc00ffccffcccc00cc00fcfc0000f0f00000fcfc0000f0f00000
  | 1, 8 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000fff0fff0f0f0f0f000000000000000000000ffff0000ffffffff0000ffff0000ffffffffffffffffcccccccccccccccc00330033333333330033003333333333f0f08080f0f08080f0f08080f0f08080aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f00000f0f00000a0a00000a0a00000
  | 1, 9 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffff5555ffff5555fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888555555555555ffff555555555555fffff0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaa5555aaaa5555aaaa5555aaaa5555f0f0a0a0f0f0a0a0f0f00000f0f00000
  | 1, 10 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aaa00aa00aa000000aa00aa00aa000000aaaaffffaaaaffffaaaaffffaaaaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 11 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffff00000000ffffffff0000ffffdddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222aaffaaffaaffaaffaaffaaffaaffaaff88cc88cc88cc88cc88cc88cc88cc88ccaaaaaa00aa00aa00aaaaaa00aa00aa00
  | 1, 12 => 0xffffffff00330033ffffffff00330033ff44ff44ff44ff44ff44ff44ff44ff44eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0ffffffffffffffffffccffccffccffccccccccccccccccccccccffccccccffccccccffccccccffcc
  | 1, 13 => 0xccccccccccccccccccccccccffffffffccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffffff000055005500550055005500550055005500f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaa33333333333300003333333333330000
  | 1, 14 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555550000555500005555000055550000ffffffffffff0000ffff0000ffff000000000000ffccffcc00000000ffccffcc55505550555055505550555055505550aaaa888888888888aaaa888888888888
  | 1, 15 => 0xff00ff00ff00ff00aa00aa00aa00aafafafafafafafafafafafafafafafafaffaaffaaffaaffaaff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00aaaaaaaa88888888aaaaaaaa00000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff
  | 2, 0 => 0xffffffcc00000000ffffffcc00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaa00ffffaa00ffffaa00ffffaa00ffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000ffccff00ffccff00ffccff00ffccff00aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 1 => 0xffffffff00000000ffffffff555555553300330033003300330033003300330000ffffff00ffffff00ffffff00ffffffaa00ff00aa00ff00aa00ff00aa00ff00ffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff00ffffffff88888888ffffffff88888888ffffffffffffffffffff000000000000
  | 2, 2 => 0xffffffff00000000ffffff0000000000ffff0000fafa0000ffff0000fafa0000aaffaaffaaffaaffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0a000a000a000a000fffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccffff0505ffff0505ffff0505ffff0505
  | 2, 3 => 0xff00ff00ff00ff55ff55ff55ff55ff555555555555555555ff55ff55ff55ffffffccccffffccccffffccccffffccccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 2, 4 => 0xff00ff00ffffffffff00ff00ffffffffaaaaaaaaaaaaaaaaaa00aa0000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ffffffffffffffff555544445555444455554444555544440f0f00000f0f00000f0f00000f0f0000ffcc0000ffcc0000ffcc0000ffcc0000aaaa8888aaaa8888aaaa8888aaaa8888
  | 2, 5 => 0xccccccccddddddddccccccccddddddddf0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa030303030f0f0f0f030303030f0f0f0faaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa0000000000ffaaffaaff00ff00ffaaffaaff00ff00
  | 2, 6 => 0xff00ff00ffffff00ff00ff00ffffffcccccccccccccccc4444444444444444aaa00000aaa00000aaa00000aaa00000ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000
  | 2, 7 => 0xff00ff00ff00ff00f000f000f000f000aa00aaaaaa00aaaaaa00aaaaaa00aaaaff00ffccff00ffccff00ffccff00ffcccccccccccccccccceeeeeeeeeeeeeeeeffaaffaaffaaffaaffaaffaaffaaffaa11111111111111111111111111111111eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00
  | 2, 8 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffaaaaffff0000ffffaaaaffff0000ffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030
  | 2, 9 => 0x5555555555ff55ff5555555555ff55ffaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa5555555555005500555555555500550000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafafff0fff0fff0fff0fff0fff0fff0fff0
  | 2, 10 => 0x550000005500000055000000550000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00ff55ff55ff00ff00ff55ff55ff00000000ffffffff55555555ffffffffccccccccccccccccccccffffccccffffaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ff00ff00cc00cc00ff00ff0000000000
  | 2, 11 => 0xccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff
  | 2, 12 => 0x5555555555555555ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aa00aa00aa00aa000000000000000000
  | 2, 13 => 0xff00ff00ff00f000ff00ff00ff00f000aaaa8800aaaa8800aaaa8800aaaa88000000333300003333000033330000333300000000555555555555555555555555f0f0fffff0f0ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff
  | 2, 14 => 0xaaffffffaaffffffaaffffffaafffffff0f0c0c0f0f0c0c0f0f00000f0f00000ffff8888ffff8888ffff8888ffff8888ffffccccffff0000ffffccccffff0000ff00ff00ff00ff00ff55ff55ff55ff55f0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000
  | 2, 15 => 0xffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafff00ff00000000000000000000000000fffc0000fffc0000fffc0000fffc000055557777555577775555777755557777aaaaaaaaaaaa0000aaaaaaaa00000000ff00ff00fc00fc00ff00ff00fc00fc00
  | 3, 0 => 0x3333333333333333ffffffff55555555ffffffff555555555555555500000000555555550000000000000000ffffffff00000000aaaaaaaa555555557777777755555555777777770000ffff0000ffff0000aaaa0000aaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 3, 1 => 0xffffffff00000000ffccffcc00000000f0f0f0f0f0f0f0f0a0a00000a0a00000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa55775577557755775577557755775577aaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ff00ff00ff00ee00ee00ee00ee00aaaa8888aaaa8888aaaa0000aaaa0000
  | 3, 2 => 0xff000000ff000000ff000000ff00aaaaaaaaaaaaaaaaaaaa00000000000055ff000055ff000055ff000055ff0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffffffffffffffffffaaffaa00000000ffaaffaa00000000f0f05050f0f05050f0f05050f0f05050ff55ff55ff55ff55ff55ff55ff55ff55
  | 3, 3 => 0xffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff
  | 3, 4 => 0xccffccffccffccffccffccffccffccffaa88aa88aa88aa88aa00aa00aa00aa00aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffccffccff00ff00ffccffccff00ff000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 5 => 0x33333333333333333333000033330000ffff0000f0f00000ffff0000f0f00000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff000000ff00ff00cc000000ff00ff00cc0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa000000aa000000
  | 3, 6 => 0xeeee0000eeee0000eeee0000eeee0000ffffffffffffffffff00ff0000000000aaaaaa00aaaaaa00aaaa0000aaaa0000ffff0000ff000000ffff0000ff000000333333333333333333003300330033000000fff00000fff00000fff00000fff0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f00000ffff0000ffff5555ffff5555ffff
  | 3, 7 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffffffaa00aa00ffffffffaa00aa00aa00aa0000000000aa00aa0000000000ffffffff55555555555555555555555500ff00ff0000000000ff00ff00000000
  | 3, 8 => 0xff00ff00ff00ffffffffffffffffffffffffffcccccccc0000000000000000eecceecceecceecceecceecceecceeccffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ff00ff00ff55ff55ff00ff00ff55ff55aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffffffccffffffcc0000000000000000
  | 3, 9 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffeeeeeeee00000000eeeeeeee00000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 3, 10 => 0xffff0000fcfc0000ffff0000fcfc0000ffaaffaaffaaffaa0000000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaa55555555555555555555ffff5555ffffffff0000ffff0000ffaa0000ffaa000000ff00ff00aa00aa00ff00ff00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000f0f00000f0f0f0f0f0f00000f0f0f0f0
  | 3, 11 => 0xff00ff00ff00ff00aa00aa0000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000000000000000ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000cccccccccccccccc8800880088008800ffff0000ffff0000ffff0000ffffffff
  | 3, 12 => 0x33333333330033003333333333003300aaaaaaaaaa000000aaaaaaaaaa000000fffffffffff0fff00000000000000000f0f0fffff0f0ffff0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fffa0000fffa0000fffa0000fffa0000fff0fff000000000fff0fff000000000fffffffff0f0f0f0fffffffff0f0f0f0
  | 3, 13 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0fff0fff0fff0fff000000000000000000f0f00000f0f0000000000000000000000000000ffffffff00000000ff00ff000000aaaa0000aaaa0000aaaa0000aaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 3, 14 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5f00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 15 => 0xfcfc0000fcfc0000fcfc0000fcfc0000ff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000ffffaa00ffffaa00ffffaa00ffffaa00000f000f0f0f0f0f000f000f0f0f0f0ffaf00000faf00000faf00000faf00000ffffff00ffffff00ff00ff00ff00ff00ff00ff00aa00aa00ff00ff0000000000
  | 4, 0 => 0xaa00a000aa00a000aa00a000aa00a000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000feecceecccccccccceecceecccccccccc
  | 4, 1 => 0xccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee555555555555555555555555ffffffffaaaaaaaa88880000aaaaaaaa8888000055445544554455445544554455445544ffeeffeeffeeffeeffeeffeeffeeffeeffff0000ffff0000cccc0000cccc0000aaaa8888aaaa0000aaaa8888aaaa0000
  | 4, 2 => 0xff00ff00ff00ff00ff00f000ff00f000aaaaaaaaaaaaaaaaaa88aa88aa88aa88cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00fffcfcfcfc00000000fcfcfcfc0000000000ff00ff00ff00ff000000000000000000000000555555550000000055555555ffffffff00000000eeeeeeee00000000
  | 4, 3 => 0xffffffff00000000ffffcccc00000000aaaaaaaa88008800aaaaaaaa88008800ffccffccffccffccff00ff00ff00ff000000000000000000ff00ff00ff00ff00ffff0000ffff0000aa000000aa000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 4, 4 => 0xffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000fefe0000fefe0000fefe0000fefe0000f0f0f0f0f0f0f0f000000000f0f0f0f055555555ffffffff55555555ffffffffcccccccccccccccc00cc00cc00cc00ccaaaaaaaaaa00aa00aa00aa00aa00aa00fff0fff0f0f0f0f0ff00ff0000000000
  | 4, 5 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffccccccccccccccff00ff0088008800ff00ff0088008800ffffffffff00ff00ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0
  | 4, 6 => 0x505ffff0505ffff0505ffff0505fffffcfcfcfcf0f0f0f0cccccccc00000000fffffffff0f0f0f00000000000000000f0f0f0f0f0f0f0f05050505050505050ffff0000aaaa0000ffff0000aaaa0000aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc
  | 4, 7 => 0xfffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000aaaaaa00aaaa0000aaaaaa00aaaa0000
  | 4, 8 => 0xaaaaaaaaaaaaaaaaaa000000aa000000aa008800aa008800aa008800aa008800ffffffffffffff000000000000000000faf0faf0f0f0f0f0faf0faf0f0f0f0f05555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffffffffffffffffaaaaaaaa00000000
  | 4, 9 => 0xff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00ff00ff00aa00aa00ff88ff88ff88ff88ff88ff88ff88ff88ffffff00ffffff00ffff0000ffff000033333333222222223333333322222222fffcfffcfffcfffc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffcc00cc00ffffffffcc00cc00aaaaaaaaaa00aa00aaaaaaaa0000000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000aa88aa88aa00aa00aa88aa88aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 4, 11 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccaaaaaa00aaaaaa00aa00aa00aa00aa005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050
  | 4, 12 => 0xffff0000ffff000fffff000fffff000fffff000fffffff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00ffffffffff00000000aa00aa00000000000000ffff0000ffff00ffffff00ffffff555f555f555f555f555f555f555f555faa888888aa888888aa888888aa888888
  | 4, 13 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000ffffaaaaffffaaaa0000000000000000fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcffff0000ffff0000f0f00000f0f00000ff00ff00fa00fa00ff00ff00fa00fa00
  | 4, 14 => 0xff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a800550055005500550055005500550055ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ffffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
  | 4, 15 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaff00000000ff00ff0000000000ff00ff0000aa00aa00aa00aa00aa00aa00aa00aa00000000ffffffff00ff00fffffffffff0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
  | 5, 0 => 0xaa88aa00aa88aa00aa88aa00aa88aa00ffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500
  | 5, 1 => 0xfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888888888888888ffaaaaaaffaaaaaaffaaaaaaffaaaaaaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 5, 2 => 0xf0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffcccccccc00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 5, 3 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffcccccccccccccccccccc33333333000000003333333300000000ffffffffcccccccccccccccccccccccc000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0fff0fff0fff0fff0fff0fff0fff0ff
  | 5, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 5, 5 => 0xffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffffccccffffcccc000000000000000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 5, 6 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefefff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 5, 7 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffff00000000f0f0f0f000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000
  | 5, 8 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000fafafafa00000000fafafafa00000000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000aaaaaaaa000000000000000000000000
  | 5, 9 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00ffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000
  | 5, 10 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafa
  | 5, 11 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffff8888888888888888ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffff
  | 5, 12 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000faf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 13 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffcccc0000ffffffffcccc0000
  | 5, 14 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400c02004005
  | 5, 0, 0 => 0x1d02c0e070125000040080e06c00500004018050681950100600c0b0040060000c0081801c0050000405c0e004005000160081501c005000100500e04c12501009008010001160101000c0201c0060000403c020040050000c0080e004005000060300d014005000060300b028005000090080801c0050100600c02014006
  | 5, 0, 1 => 0x100307c02078006
  | 6, 0, 0 => 0x60580b05431001800010100080e0c0006000040402f038070018000100602c0e0b8006000100b402038070018000741002c2c0781260002b040020382a0018000180c00818078006000230400b038050858000100602c290780060002809c040400e01d8000100603c0b098006000060240b0941e0018000742402c0e078126000230880b0381e0858000801d0400b0381e6
  | 6, 0, 1 => 0x60903e0381e0498000100602c050001a6010090080e01c000e1c000103d0080e01c0060000602c080783c0018000ec1002c1e0d43660001d02c0e0783a0498000e4040400201c00600004018050e0190458000400b0381e0dc3660001d0400b0783504980008c1002c0e0782160000603c0b05405001800010100080e0d0006000040400e01c330018000180f02c050c8006
  | 6, 0, 2 => 0x60300b0603100180008c1002c47078216000040404603845001800074100381e0481960000408802038070018000101000807000446000040400200400045800010430080e01c386000060240b02042001800010100500e04c0060000c07c020381e0018000184102c0e0780060000404002038070858000100602c400d4006000040180b0fc260018000ec0b0381e0e8366
  | 6, 0, 3 => 0x40080e13c3a0018000182d0381e0e01960000402c0e0704e0018040241f0081e0001170000403c1f0081e0018000400b0380713436600004040021143500180004002038010c8006000060300b0380500180008c100080e078216000040180b0384c001800010060381c12c0060003b0400e0783606580012827010100080760001d0400b0384904980009c0412010038076
  | 6, 0, 4 => 0x40400b0381e1718000100616c0b0140060001002c0e0785a049800018100f80e124126000270181602c150798000180c1640b014006000041600b038570018000100602c0e158006000060240b1541e0018000180b03854070006000040400203853149800018160541e0001960000404002038510018000101011807000116000040080e1143a0018000100603805140196
  | 6, 0, 5 => 0x1d0400b038070498000180902c08014006000040400211c070018000100602c1c00011600004018100781a065800018100386418c196000620400205407001800018240381e04819600004008070e8000458000100603c0b014006000101180e01c3200180009c0404061038076000040400203860001800010020380717c0060000417802060070018000180b03805174006
  | 6, 0, 6 => 0x60301602c1e0018000180c0601e000196000040186902c0e0798000100602c3f0140060000602c0e07032001800010101a00e01c0060000603002038050018000080e01c3a0c8006000060240b0780019d8000ec1002c0e01c36600004198020381e00180008c1002c0e0c4216000040180f02c0a0018000400201c350c800600027010100080e1158000186502c05000116
  | 6, 0, 7 => 0x230400b078350858001d4060400b0381e600004040021d0730018000100603c02014006000060400b150720018000180b0541e1c4006000060300b1c00500180009c040400201c116000101bc0b0381e0498000181602c1501c006000040400b0386e00180009c060300b0601e6000060300b0606d0018001b0090080e01c006000041ac0203801001800018090381e1a8196
  | 6, 0, 8 => 0x3b0400e0784b0d98000180900808078006000040180b1f457001800010101f00e01c0060001d0400e0784b0498000107b02c7a078386000060240b038790018000180c02c051e00060000404002038130018000181003849048196000060400b0387700180009c100080e01c3260002302c0e0783a085800010100080e00400600004040021d8070018040180900805000117
  | 6, 0, 9 => 0xc04002038070018000580b0541e138006000060300b01483001800010020380715c006000040400201c8200180008c102040e078216000040180b07072001800018160541e12c006000620180c02c05001800010100082c01c0060001002c0e07880001800010061fc0f014006000230400e07821065800010240080e01c006000060300b060070018000741002c0e1f8126
  | 6, 0, 10 => 0x60240b020310018000100602c0e06c0060003b0400b078360458000186502c0e014006000230400e078212218000ec1002c870783660000404068038010018000100602c0e070006000061fc090201e0018000741002c1e0481160001d0400b038130498000180c02c050d40060000404002038860018000101002c85078006000042101003807001800010090080e004006
  | 6, 0, 11 => 0x405c1f0381e001800010100080e240006000100080e01c4d001800010100087d01c006000060300e014000658000180c0601e12c006000060400e1508f2398002341002c0e078006000040080e1803a0018000180f0300b014006000040181002c0e23180404009008070001170000403c10008070018000ec8b02c0e07836600004040020388a0018000101002c7d224006
  | 6, 0, 12 => 0x40400b038980018000a0040400e01c006000040409703807001800258100080e01c126000060240b2481e0018000180c0400b254006000060309402c1e001800074100500e078126000101600b038540018000300b0601e13800601006040030081e001c000180902c1e24c006000060240b2480500180009c060300b03805600004040020389100180008c1002c0e01c216
  | 6, 0, 13 => 0x60240b2741e00180004002038450c8006000042700b038890018000107b02c1e0e0116000060301002c9b001800010020380100038600004040021e80700180009c040180f02c0560001002c0e0784d0d98000101002c0e0d0366000230400b078212698000100603c050001960100600c1f02c1e001c000101000845000116000060400b03899001800010060080e070006
  | 6, 0, 14 => 0x10008070c8000458000741002c0e014126000a10ec1002c0e0798000109c0080e01c006000040185e0340500180008c100381e12c216000040181002c1e28180001810038540648e6000270180902c0807980001002038010e80060003b0400203807001800010100080e27c00600006024080780006580001010008010d40060003b0400e07836279800010061780b028006
  | 6, 0, 15 => 0x1002c0e078a70858000100602c40000446000040404601c35001800298230400b0381e60004a01010008070018000101f02c1e2941160001002c0e150892398000741002c0e0781260003b0400b038050d9800010480400e01c006000040180b0381e291800018a303018078006010090080e01c01001c000100602ca2014006000041780203801001800010100080801c006
  | 6, 1, 0 => 0x404002038b0001800040af02c0e0783660000422c0b078360458000181602c15014006000060400b2b81e0018000108b02c87078366000040400201cad0018000101002c0e2b00060002d1ec0b0381e0e18000ec102ac0e07836600004040aa0380700180001046038070e8006000040181002ca90018000100605c0e0140060003b0400b0381e0d98000400b0381e2a0126
  | 6, 1, 1 => 0x60300e0144b001800010101840e01c006000062dc0b038050018000180902c0801c006000060580b0540a0018000100602c1c0d400600004040b60388600180008c1002c1e084116000060400b038542d58000182d2d00e07838600004008070d43a0018000100b0381e2cc006000042c8b10381e0018000181002c7d150006000040180b0384000180009c0404002038016
  | 6, 1, 2 => 0x60300b0600500180009c040400201c356000060400b0381e2ed8000ec100080e078366000040180b038ba001800018b90240b078006000100080e15007001800010100080e11400600004040b803807001800010100080e13c0060001d040020381e049800010160080e01c0060000c02c0e0144e00180009c04040460380760100902c0e004000d9c000181602c1526c006
  | 6, 1, 3 => 0x62700b038540018000100600c0b0140060003b0400b038c10d98000100f02c0513800600006058020541e00180001010038073000060000602c0e078bf001800010100088701c006000042f80b0381e001800010060400b038bd6000270100602c0e07180001002038900e80060002701002038070e980008c1002c0e2f0216000040180f0144b001800010060381c000196
  | 6, 1, 4 => 0x1d0400b03831049800010c50400b0381e60000902c080784e001800074100f80e0781260000602c180785d0018000180c02c0e098006000062700b1f46400180001010008c401c1160000422c0203807001800010170400e01c006000960180b0381c049800018090201e12c006000040180b014c30018000180c02c0e004006000060300b01400045800010103080e01c006
  | 6, 1, 5 => 0x40400b038c90018040180902c0100011700004040c8038070018040181000c0b01c007000040180f02c01001800010100080e31c0060003b0400b038310d9800018a30300e0140060000401810078c60458000101002c0e224636
  | 7, 0, 0 => 0x27010101600b0381e7000040180b0b01e0e8007000040180b014350e80070000401810038d3000197000043480b0381e34400700004040d003807138007000cf010100080e01c007000040180b01c3a000117000043381002c0e07800700006040cd0381e0c8007000040181002c0e330007000960741002c0e0781270000404002038070e8007000040181002c0e32c00700004018ca0400e07800700062010061780b014007
  | 7, 0, 1 => 0x4018100384500019700004018103400e34c007000060402d02c1e00011700027010060400e3581e700004018100381e354007000270101002c0e01c4e7000040180b078570d4007000040181002c0e070007000040180f0400b0c400700004018430381e12c387000040400b0381e138217000040400203807000117000620181002c1501c00700027010061fc100381e7000040180b07857208007000040182202c0e350007
  | 7, 0, 2 => 0xa6010060400b0381e7000060400b038420c800700004178100080e01c007000040180b078820e8007000040181002cdd370007000040181002c1e36c00700027010060400b038d37000040185e02c0520c007000040181002cda364007000040181002c0e36000700004018101180e0c4007000040181002c0e35c007000060301002c1e0d400700004018220381e12c00700004018100784b000447000040181002c4701c007
  | 7, 0, 3 => 0x4018103400e0c40070000410c0b0381e138387000e2010060400e01c0070000404002038071cc007000060300b0381e0e8007000060400b01c350c8007000040180b3840e01400700027010060400b038457000040400b3801e138007000040181002c0e37c8e700027010060403e0381e7000040185e02c050d400700004018100f80e124007000040180b078350e8007000040407b0381e12c007000de0181002c0e078007
  | 7, 0, 4 => 0x40401e0d44b138007000040181002c0e350007000ea010060400b078007000040880b0381e138007000040400b0784e0004470004a09c040181002ce970000008c1002c0e0782160004a09c04018100784b7000040181002c1e3a0007000e70181002c0e07800700004018e602c0e0c4007000060400b394780c8007000e40181002c0e1900070000438c1002c0e304367000061780c02c0e014007000060ec100080e078007
  | 7, 0, 5 => 0x40181002c0e3c0007000060406502c0e078007000040186602c0e078007000040401f0080e00400700004018100c44b000117000040181002cef078007000040181002c7e1c8007000040181002cee01c007000ed08c1002c0e2f0007000040180b038053b000700027010060400b038317000060400b038bc0c800700004018103ac0e01c007000040180b038da014007000040181002c7d0c4007000040400b0381e168007
  | 7, 0, 6 => 0x40180902c0807800700027010060400e0788f7000040381e12c3a138007000040189c0080e07800700004018103d40e078007000040400b038453d000700004018102040e0c4007000040181002c0e3a4007000043cc100080e078007000040400b03805138007000060400b0381e3c8007000040400b34c4e000117000040181002c0e1e40070000602c0e01c3a0c8007000040180e014000e0197000040181002c0e3c4007
  | 7, 0, 7 => 0x27010b20400b0381e700004018100080807800700006040020783200011700096018100f80e078127000040180f02c180780070004a010060400b078117000270100602c0e014387000040401f0081e000117000040400b038890c40070004a09c040400b0784e7000040181602c0e014007000060400b038540008e70000401810008310d400700004040020380500400700004040f70381e1380070002701006040f60381e7
  | 7, 0, 8 => 0x40400e0788923c0070006c0180902c0e01c00700004018fd02c0e014007000040181001c000641170000401802038310e8007000040181002c0e3f0007000040181002c3f0c4007000040186b02c0e004007000040181002c0e3ec007000040181002c0e3e8007000040400b0381e138007000060400b0385401400700004018103e40e078007000040181002c0e078f87000040400b0c44e00011700004018240381e000197
  | 7, 0, 9 => 0x40400b03900138007000390181002c1e0c800700027010060900b0381e700004018480400e078007000040181602c0e078007000040182402c0e124007000e2128040181007800700004040020381e004007000060ec1002c0e30400700004040ab0381e13800700004018100b01e000197000040181002c0e1f8007000040181001435000197000040180b0381e3fc00700004040fe02c0e224007000960181002c0e0c4127
  | 7, 0, 10 => 0x1002c0e34c4e0c8007000040181002c2c124007000060400b0381e15000700027010060400b01c1170000603c0c0400b078007000040181002c1e084117000060400e0c44b0c8007000040400b4181e414007000040741002c0e01c0070004a010060400207800700004018100389b12c007000040181002c0e410007000040180b0381e40c00700004018100381e40800700004040b40381e138007000040190102c0e014007
  | 7, 0, 11 => 0x6c0180902c08078007000040181002c0e430007000040180f02c1e0e80070000404002038071140070000442c100380712c007000040180e07857000197000044281f0381e12c007000040181602c0e028007001090181002c0e190007000044201002c0e078367000040181007882000197001070181002c0e07800700027010060400b0b01e700027010060400b014357000040180e0143a00019700004018101181e0d4007
  | 7, 0, 12 => 0x404002038070c4007000040400b0389b138007000040180b039150e8007000040181003805001147000270100602c0e0143a700004018460381e0e800700004018100380544c00700004018103401e0d40070001007c020381e0c8007000040181002c0e079127000040180b4441e0e8007000044401002c0e07800700006030100381e0001970010f0181002c0e078007000040180b03805438007000044280b0381e434007
  | 7, 0, 13 => 0x60301002c0e1b4007000960182402c0e078127000040182202c1e000117000040181002c741cc007000040185e0380500019700027010060400b078357000270100602c0e078577000040181002c6d0d4007000040185e0601e12c0070000438c1002c0e0c4367000040181002c490d400700020258060400b0381e700004018100080e3d0007000040184302c1e0e01170001002c0e0c44e0c800700027010060400b078827
  | 7, 0, 14 => 0x4468060400e078007000040400b0391913800700004018b102c0e014007000040407b02c1e000117000040181002c05000117000040181002c0e460007001170181002c0e07800700004018102041e0d4007000040181002c7601c00700004018d00381e0e8007000044581002c0e078007000040181002c87014007000040181602c0e26c007000040181002c7a0c4007000270180c0400b0381e7000060400e01c32000197
  | 7, 0, 15 => 0x401810038d601c007000270181002c0e01c327000040181e12c3a000117000ed08c1002c0e078217000060400b0381e0c821700027010061780b038057000040181002c0e004007000040400b07889208007000040181002c0e470007000270100602c0e0783a7000040187f0400e01c007000040180b0386d0e8007000960181002c2c078127000040180b1f41e0e8007000040180b038490e8007000040191b02c0e078007
  | 7, 1, 0 => 0x40181002d200d4007000040181011c1e12c007000040180b0381e47c00700004040460381e01c00700027010100381e12c4e7000040185e2500b0780070000442c1002c0e114007000040181002c0e04c00700004018810381e0e800700062018100541e12c007000040181002c0e47800700004018090380512c007000041780b0601e138007000044741002c70014007000040400b078890d40070000402c0e0788915c007
  | 7, 1, 1 => 0x40181002c0e498007000cf0181002c640d400700004018100392512c0070012409c040180b038057000040181002c0e48c007000040406f02c0e07800700004018100f80e01c00700004018100080e37c8e70000402c0e078890e8007000960181002c1e0d412700004018100380548800700004018102ac870780070000401802078350e8007000040400b038c100036700004484100080e078007010100240b03807000368
  | 7, 1, 2 => 0x60400b07832000447000620400b0541e138007000040180b039200e800700004018100392a12c007000040181002cc4014117000040240b03805138007000040181002c0e4a4007000040188b02c0e014007000040181002c0e098007000060ec1002c0e0c40070000402c1e0e84e00011700004018102ac1e000117000040192802c0e0140070000610c0b0381e0c8387000040192702c0e014007000e209c0401810038317
  | 7, 1, 3 => 0x40400203805138007000044c01002c0e078007000cf0180b038640e8007000040181002d2f078007000040192e0381e0e8007000040400b11c1e138007000040412d02c0e078367000960180b0381e0e8127000000180c02c0e01400600004018102d01e000117000ed08c2202c0e07800700027010060400b0392c700004018100381e4ac007000060401e0d44b0c8007000270100604002038317000060880b0381e0c8007
  | 7, 1, 4 => 0x40180b0381e4dc007000060381e12c3a0c800700004018100380723c007000040181002c314d8007000040189c02c0e0c4007000040400b03925138007000040400e01c4b000367000042c81002c0e4d4007000044d01002c0e3d0007000ed08c1002c0e01400700004018100381e4cc00700132010060400b039317000101ec0b0381e0c8007000060400b038050c8007000620181602c15078007000040180f0401e000197
  | 7, 1, 5 => 0x404002078070d4007000040181002c0e2f0217000040400b0392a138007000040181002cec0d4007000044ec100080e01c0070004a09c060400b078327000040181002c784e8007000044281f02c0e004007000040181002cda0d4007000040181002c0e14c8e7000040188b02c0e078007000040181002c7d19000700027010060400e014197000040181002d391e000700004018103d80e01c007000040180b03938014387
  | 7, 1, 6 => 0x40181002c080c4007000060400b0c432000117000040181002c1e500007000040180b4fc0e014007000042c81002c0e01c007000040181002c9b000117000040188b2ac0e0780070000438c1002c1e0d4367000040193b02c050d4007000270100603c1002c1e7000040181002c0e4f8007000044f40b0381e13800700004018103340e014007000e2010100381e1380070001002c1e0d44e0c8007000040181002d3c078007
  | 7, 1, 7 => 0x40181003849000197000044281f02c1e000117000040180b0381e4e0387000040080e078070e800700004018100080e1f8007000040180b038ec0e8007000045101002c0e078007000040180b038da0e800700027011430181002c1e70002701006040460381e7000ed08c1002c0e078007000040400b3b81e138007000040180b0381e508387000060400b0381e0c800700004040eb0381e138007000040181002c0e079417
  | 7, 1, 8 => 0x40181002d190001170006c018090381e12c00700004019482c40e078007000040181002c0e51c007000040182402c0e01c007000040185e0400b26c007000040181002c0e518007000040180b0381c0001270000438c0b0381e0e836700004018160080e07800700004018100386d0001970000442c1002c0700011700004018101f41e0001970000b0381e0e84e0c8007000045141002c0e01c00700006040ab0381e0c8007
  | 7, 1, 9 => 0x40181002c0e53000700027010060400b038497000040181002c0e52c007000040181002c2c01c0070000401810038c112c007000040182202c0e2f000700006040020381e150007000060400b0381e0dc0070004a010060400b0c40070002701006040d00381e7000040180b1e81e0e8007000040180b0381e07000700004018102e00e078007000040400b0380752800700006040b40381e0c80070002701006041490381e7
  | 7, 1, 10 => 0x40195002c1e0001170006c0240b0381e138007000040401e138000641170002701006040810381e70000610c2d02c0e078387000040407b02c0e218007000040400e0788900019700027010060401e12c117000040181002c0e53c007000040181002c0e53800700004074100381e12c007000040181002c0e534007000040400b0384500036700004018a30400e07800700027010060400b0386d700027010060400b1f41e7
  | 7, 1, 11 => 0x40400b038c1138007000040181002c070d4007000040180b0380715c00700004040d00784e000117000270100604002078357000060400b0381e54c007000040181002d52078007000000100603c0b014006000040181003920000197000060400b0389b0c8007000040181002c07208007000040181002c0e544007000060ec1002c1e0d4007000040181002c0e108007000e209c0401810078357000cf0181002c0e150007
  | 7, 1, 12 => 0x10b0400b038070c8007000e209c040180e0783a7000040181002c0e2f00070010a07c0b0381e0c8007000040181002c0e218007000270101002c1e13811700004018100381e554007000040180902c0e004007000060301002c0e01c007000cf0181003864000197000100b47b02c0e078007000060402d02c0e014007000040180b0381e550007000040180902c05000117000270101002c0e07889700096018100381e048197
  | 7, 1, 13 => 0x40181002d2500011700004018100080e004007000040195802c0e078007000960181002c0e124127000040180b038070e8007000040181002c92014007000ed010100080e01c00700027010060080e0783a7000060400b039190c8007000040189c02c1e0d400700004040020386401c007000040181000805000117000040181002c0e55c00700027010060400b039207000060ec0b0381e0e800700004018100381e558007
  | 7, 1, 14 => 0x40180902c0e09800700039010060400b01400700027018100381e12c327000040181002d5d0d4007000040181002ca2078007000e2010060401e000117000040400e01c4b138007000040181000887078007000040181002c0e5715b7000060402d02c0e078007000040181002d2a000117000045681002c0e01c007000061780b0601e0c8007000060400b0381e5640070002733c060400b038647000cf0181002c7d190007
  | 7, 1, 15 => 0x40400b01c000d8117000060402d2d00e078007001630400b0381e5880070000438c100381e0d8197000040193b038050001970000401810038d312c007000040181002c0e584007000040181002c0e4e1607000040180b0c4350e8007000100381e1383200019700004018103ac1e000117000040195f0400b0780070000401810038ec0001970000401810038da000197000040180b038050f0007000040181002c0e578007
  | 7, 2, 0 => 0x45941002c0e078007000040180b0396401400700027010100080e07807700027010060400b038ec700027010060400b038da7000041fc100381e138007000000180902c0807800600004018100384512c007000060240b038050c800700004018101e81e000197000103400e0784e0c800700004474103ac70078007000040180b0201e0e80070000602c1e0e83200011700004474100087007800700004018100080e098007
  | 7, 2, 1 => 0x40400e0796b138007000040400b038d313800700027010060400b1e81e70016a0400b0381e5a40070000604002038050c8007000040181002d68078007000ed08c1002c47078007000060400b11c1e0c8007000040181002c0e59c8e700027010064ec0b0380570000401810038df23c8e7000040401f0080e014007000060240b03815014007000045981002c0e078007000040400e3581e138007000270400b0381e138327
  | 7, 2, 2 => 0x40181002c87304007000040181002c0e228007000040183d02c0e0780070006c0180902c1e000117000060400b0392a0c8007000040400b03845138007000040400b1c01e5b4007000040182202c0e078217000040403e0381e1380070000401810008c4078117000040188b0080e0780070004a0100602c1e0e8007000040181002c0e5b0007000040180b038571e000700004018170400e078007000060400b039250c8007
  | 7, 2, 3 => 0xed08c100080e07800700006040eb0381e0c8007000040400b03831138007000040181002cc1000117000040181002c0e014217000040180e0144b000387010060400902c0700011800004041720381e138007000040400b0381e5c4007000045c01002c0e078007000040196f02c0e078007000040741002c0e04c007000040181002c0e5b8007000040180f0400b01c007000040181002cf40d4007000e2018100381e0c8007
  | 7, 2, 4 => 0x40180b038f40e8007000040180b038600e8007000045d41002c0e01c0070001002c0e01c32000367000045d01002c0e01c007000040741002c1e000117000040181002c3f3b0007000040405802c0e37c0070000401802038da0e8007000040186b02c0e014007000060ec100381e00019700004018101180e01c007000060400b3b81e0c8007000040189c02c0e190007000060401602c15078007000040197302c0e078007
  | 7, 2, 5 => 0x45ec1002c0e078007000040181002c0e5e80070006c0180b0381e0f0007000060400b038540c4007000040180f02c0e01400700004018240381e12c007000040181002c0e5e4007000040197802c0e078007000040181002c0e5dc007000270183b0400b0381e700027010100080e01c00700004018103400e01c00700004040f60381e138007000040400e0788f138007000040181602c0e0c400700004018105d81e000117
  | 7, 2, 6 => 0x40181001c4b0001170017e0181002c0e078127000040181002c472f0007000040181002c0e5f4007000040400b0385301c367000040181002c0e240007000040180902c0e10800700027010060400b038077000060400b038071340070000410c7b02c0e078387000040184302c0e014387000040181002c7d01c0070000402c0e0144e000387000040189c0381e000197000040180b038050017c7000040181002c0e078217
  | 7, 2, 7 => 0x60400e0785423c00700004018102040e01c007000040181002cdf0d48e7000040180b038df15c8e7000040400b0381e608007000040188b02c0e304007000040181002d810d4007000040181002c0e600007000045fc1002c0e07800700004018100b01e12c00700004018100143512c007000040182202c0e014007000040181002c05000447000040181002cdf2088e700004018100c435000197000040181002c0e244007
  | 7, 2, 8 => 0x27010060400b0c4357000040180e0c43a0001970000401810008070d4007000040900b0381e138007001860181002c0e614007000040181002ce0078007000060400b0381e610007000040407b02c0e014007000040180b368d90e800700027010062700b0381e7000040181002c0e60c007000040189c02c7d07800700004018100201e00019700004018100080e10800700006040fe02c0e150007000060401e0c800064117
  | 7, 2, 9 => 0x40181002c1e61c117000040400b01c4e0001170004a09c040181002c057000040180b038df0e88e70001d0400b0381e0c800700004018100788212c007000040180b039810e8007000062dc1002c0e078007000040187f0401e0001170000401810008e51e0007000040405802c1e000117000040180e0144b0e8007000040184302c0e078387000040400b0388901c007000040400b038073d0007000060400b038c10c8007
  | 7, 2, 10 => 0x401802038070e800700006030100381e12c0070004a010060401e000197000040181002c0e62800700000010100080e004006000040180b6240e078007000040400b0b01e138007000040181002d88000117000040400b01435138007000040180e0785712c00700027010060400b0201e700004018103581e000117000270181002c1e0c8117000040182202c0e078007000040181002c1e00044700004018100080e2f0007
  | 7, 2, 11 => 0x40185e0380512c007000040181002c450001170000402c0e0143a13800700004018102ac0e014007000060402d0080e07800700004018100f81e000117000040181002c0e2540070002809c04018100381e7000040407b02c0e078007000040181002c0e014007000960181002c0e01c127000040181002cd300011700004018432d00e078387000040181003831001147000270100602c0e0c43a7000060402d02c0e4a8007
  | 7, 2, 12 => 0x40181002c31000117000040181002c0e634007000cf0189c02c0e190007000040407b2d00e07800700004018102d00e014007000040181002c0e630007000040400b078351380070000402c0e07857138007000040181002c0e62c0070004a09c040181002c1e7000060400e01c4b0c8007000040181002c870c40070006c0180902c0e108007000040400b07882138007000060240b0380807800700004018103dc0e078007
  | 7, 2, 13 => 0xe30ec1002c0e07836700004018106440e0c4007000061fc100381e0c80070000402c0e0783a138007000060400b07854208007000101600b0381e0c8007000044741002c700c4007000040199002c0e3b0007000040181602c1e0d4007000060400b0387e1900070000401810310d60781170000663c1002c0e078007000040181002c7e0d40070000401810038f40001970000401810038076380070000c0400b0381e138007
  | 7, 2, 14 => 0x40181002c0e0280070002765004018100381e7000040181002c0e4000070000438c1002c0e01c367000040180b0387e0e800700027010060400b038f47001930101002c0e01c007000060400e3581e0c800700004018103d81e0001170003901006040020780070001002c0e01c4e0c8007000060400b078540d40070000602c0e0785415c00700004018100788f000117000040199202c0e014007000041780b03805138007
  | 7, 2, 15 => 0x46600b0381e65c007000040400b038891e0007000040180b01435438007000040241f0080e0780070002701006328100381e7000042c81002c1e000117000040180b03801000387000060400b038d30c800700004074100500e078007000040181002c7a01c007000060240b038050001270000404002038d3138007000040181002c0e658007000040181002c0e654007000040180b014000e0117000040181003831488007
  | 7, 3, 0 => 0x60400b0381e674127000040181002c47078217000060400b0783267000700000010101180e01c006000040181e0d43a00019701006024020381e000388000060301002c180780070000466c1002c0e078007000060400b038450c8007000060403e0381e0c8007000044281f02c0e014007000040181002d9a078007000040181002cc40c4117000040188b02c0e0c40070000602c0e078540e8007000040180b039990e8007
  | 7, 3, 1 => 0x66880902c0e078007000040400b0381e684007000040185e02c18014007000064201002c0e078127000040181002c0e680007000040180f0401e12c007000ed08c1002c0e0c4007000060400b038310c800700096010100080e01c007000040400203831138007000040181002c0e26c00700004040020387001c0070000467c100080e078007000040182402c1e0001170000401810038df0648e7000040199e02c0e078007
  | 7, 3, 2 => 0x4018103340e0c4007000040181002c0e694007000040181002c010d4007000040401f3d80e0780070000442c1002c0e01c00700027010060400b039817000044281f02c0e078007000040181007835001147000270100602c1e0d43a7000040400e01c000d89e700004018100381e69000700027010060400e0144b700004018100381e68c007000040182402c0e4a400700027010060400e0c4197000040180b03826000387
  | 7, 3, 3 => 0x40180b69c0e0140070000403c1002c1e138007000040180b0143a0001170000602c0e01432000387000270100604002038077000273a8040181002c1e700004018100080e078217000060ec1002c0e01c00700004018100340e0140070000404002038070a8007000040400e0144e00019700006040f60381e0c8007000e209c0401810038077000040181002da6000117000060400e0788f0c8007000040181002c0e27c007
  | 7, 3, 4 => 0x1ac0180902c0e07800700004018101f41e12c00700004019ab02c0e07800700004018100384912c007000040180b07857000117000040181002c1e294117000620181002c15014007000040181002c0e6a8007000040180b038010e8007000040180b0381e17c007000b20400b0381e0c8007000040180b0381e6a4007000040180e0783a001147000040182202c4707800700004040d003805138007000040188b02c0e6a0007
  | 7, 3, 5 => 0x1010008070d4006000040181002c1e6bc007000040181002c47014007000040400b03807048367000060301002c1e000117000040184302c0e4a8387000040180f0580b078007000046b81002c0e01c007000040400b038df2248e70000404002038071e000700027010060400b038e97000270101002c0e0144e700004040460381e138007000040181000c0b078007001ad0181002c0e07800700004018100386d12c007
  | 7, 3, 6 => 0x40181002c1e6cc007000040185e02c0500011700004040d00381e138007000040180b0783a00011700004018100387e000197000040400b0381e6c8007000040181002c1e30c00700004018430080e07838700004019b10400e078007000060900b0381e0c8007000040400b0381e6c0007000a10101002c0e01c007000040195002c0e078007000040180b21c1e0e8007000040181002c260d4007000040189c02c0e01c007
  | 7, 3, 7 => 0x40180b038260e8007000040400b03849138007000060400b0b01e0c8007000060400b014350c8007000040400e0788912c0070000001002038070e8006000040181007835488007000040185e02c0e004007000046d0100080e078007000040407b02c0e4a8007000040181002c0801c007000060400b01c3200011700004018220080e07800700004018100081e00044700004018160381e000197000040180902c0e014007
  | 7, 3, 8 => 0x40181002cee014007000000100602c0e070006000040188b02c1e0d40070001d0400b0381e00012700027010060400b0387e700004018103ac0e014007000040407b0080e078007000060400e07854000197000040401e12c4e000117010060240b03807004008000270101002c0e0784e7000040400b0386d138007000044740b1c01e0e8007000040400b1f41e138007000040181002c0e6d4007000e2010060400e014007
  | 7, 3, 9 => 0x60402d02c0e0c4007001bb0181002c0e6e80070000602c0e0143a0c8007000040181002c0e6e400700096018100381e12c127000040180e079220e80070002701006120100381e7000040181002c0e494007000040181007812064117000040180b038056e000700027010060580b0381e700004040026dc0e078007000e212827010060401e700004040810381e13800700006041b602c0e07812700004018100392012c007
  | 7, 3, 10 => 0x46f01f02c0e078007000040180b3101e0e8117000040741002c0e078127000040181000831000117000040185e02c0e098007000ed08c1002c1e0d4007000e2010060400e078007000060400b078350c80070000602c0e078570c8007000270181002c0e078547000040400207835138007000040181002c0e4a80070004a010060400b01c0070004a09c04018100081e7000cf018100386412c007000060400b078820c8007
  | 7, 3, 11 => 0x40181002c7d37c007000040181002c0e7040070000602c0e0783a0c8007000620181002c1526c007000040181002c0e079c07000040080e0783a138007000040400b0380700036700004018102d00e4a8007000040180b69c1e6fc007000040180b0381e6f8007000040400b0392013800700027010060401e0d41970003b0400b0381e00036700193011bd0400b0381e700004040023940e01c007000040180b368350e8007
  | 7, 3, 12 => 0x408c100080e01c00700027010060381e0e8197000f308c1002c0e078007000960181002c0e1f8127000040181002dc51e00070006c0180902c0e014007000040181001400064117000040181002c0e079c4700039010060400b0c40070001002c0e0785422400700004019c302c0e078007000cf0400b0386413800700004019c202c0e078007000061780b038050c8007000ed08c0b0381e0e8007000960400b0381e138127
  | 7, 3, 13 => 0x438c100381e12c367000040193b0380512c00700004018cd0381e0e80070000628c0c0400e07800700004018107200e078007000100381e12c4e0c8007000040181002c072b4007000040180b039460e80070000401810038ec12c007000230400b0381e048367000040181003801000197001c70100610c0b0381e70000401810038da12c007000040ec1002c0e078367000040181002c0e37cb5700004018100381e718197
  | 7, 3, 14 => 0x40180b0394c0e8007000270111a018100381e7000040181002c0e73c00700027010060400b01411700004018101181e00011700004018101e81e12c007000040181002c420d400700004018107380e078007000040181021c1e000197000040741002c0e014007000047341002c0e07800700004019cc02c0e07800700062010100080e01c007000040181002c0e72c00700004018107280e078007000040181002dc91e0007
  | 7, 3, 15 => 0x40400b038ec1380070000604002038310c8007000040400b038da13800700004018100080e26c007000040180b0381e748007000040181002c741e0007000040401f0080e0c40070006c0180902c0e078007000044281f02c0e49400700027010060400b038017000040181002c0e2c0007000040180b03805000507000040181002c0e74400700006041d00381e0c800700027010060400e079147000060b40b0381e000387
  | 7, 4, 0 => 0x40181002c6d000117000040181002c0e754007000044281f0080e078007000040181002c49000117000040181002c0e750007000040741002c0e078007000040180902c0e464007000044ec0b03805138007000040181002c0e304007000040180b038420e80070000474c1002c0e07800700004018103401e00011700027010060400b21c1e7000040181002cbc0d400700004474101c01e000197000040181003826000197
  | 7, 4, 1 => 0x475c1002c0e078007000270111d0400b1c01e7000040180b038bc0e800700027010060400b038267000040181602c15078007000060400e014320001970000009c04040020380760000404002038070d4007000040180b394780e800700004019a202c0e014007000040180b03805001d67000040400b1e81e13800700004018102ac0e3040070000442c100080e01c007000040180b01c350e800700027010060400b078117
  | 7, 4, 2 => 0x40405802c0e014007000040400b03807001dd700004018103101e064117000040400b7700e078007000040188b0381e000197000060ec100381e12c007000040185e008180780070000603c1002c1e0c8007000040181076c0e07800700004768100080e078007000040181002c05764007000047601002c0e078007000040181002c0e0c4217000060402d02c1e0d400700004018102041e00011700004040020381e114007
  | 7, 4, 3 => 0x404002038df01c0070002b0181002c0e190007001bb0180902c0e014007000060b40b0381e0e8007001e0010b20400e078007000040180b0381e77c0070000401810038d6014007000270181002c0e01432700004018107780e07800700006040460381e0c800700027010060400e0792270002701006040610381e7000040400b078890001170000603c1002c15078007000040187f0400e014007000040400b0381e2a0007
  | 7, 4, 4 => 0x6040d00381e0c8007000e209c040400e0784e7000960181002c1e04811700027010060400b4f01e7000040189c0381e12c007000040181002c0e78c00700004018020783a000117000040184302c0e0c4387000047881002c0e078007000040180e3683a000197000270100622c0b0381e7000040181002d20000117000ed08c100381e000197001e0019e10400e0780070000407c020381e000387000040181007838064117
  | 7, 4, 5 => 0x40400b03807138007000060400b038490c800700027010100080e0784e7000040181002c0e079e57000040400e0784e001e4700004018100c43512c007000040182202c0e0c4007000040181002c3100044700004018100f80e014007000040187f0400e078007000620181000815078007000cf0181002c64000117000044741002c704800070000410c100080e01c0070003b0400b0381e13800700004018090080e014007
  | 7, 4, 6 => 0x40400b039ea13800700004018100201e12c007000270100602c0e3683a7000060401e12c32000117001bb0180902c0e078007000060400b039e97a0007000040181000847078007000040181002c0e620007000040181002c1e79c007000060900b0381e000127000273b4230400b0381e7000040181002c0e798007000040400b34c35138007000270181002c0e078327000060400b0386d0c8007000060400b1f41e0c8007
  | 7, 4, 7 => 0x40180e0c44b0e8007000060741002c0e07812700004018100381e001ed7000ed08c102040e078007000060400b0381e7b0007000040181002c1e0001a7000040181602c0e01c00700006040810381e0c800700004018100080e494007000060400b0386400063700004040020381e7ac00700004018100381e5ac007000040181002c0e34c007000390100602c1e0e8007000040400203807004007000040407b02c0e0c4007
  | 7, 4, 8 => 0x40181002c0e114007000041ac100080e01c00700004018100080e4a80070004a09c040181002c317000040181002c0e7c80070000402c0e34c3a138007000040180b0601e7c400700004019f002c0e078007000040401f0081e0d4007000040181002dc520c0070002701006040cd0381e7000040181002c0e13c007000040181002c0e7bc007000042700b0381e138007000040181002c1e7b8117000040400203807000527
  | 7, 4, 9 => 0x4040020780700011700004018105c80e0780070004a010060401e12c007000040181002cec000117000040181002cda00011700004018103d80e0140070000438c1002c8707836700004018100380523c0070001002c0e078890c800700004018101a00e014007000040181003842000197000040400b0c435138007000040181002c0e7d0007000060400b0385401c0070000604002078350c8007000040181002c0e7cc007
  | 7, 4, 10 => 0x40400203807000367000060400b039200c800700004018100381e7d8007000040181039478000197001f50181002c0e0780070000407c020381e0e8007000040180b0381e1c40070000438c1002c1e0d8117000040193b02c0500011700004474100080e01c007000040181002c0e0c400700004348100080e078007000040181001c35000197000040400b0201e1380070001002c1e138320001170004a010060400b3a4007
  | 7, 4, 11 => 0x4018100381e7ec00700004041fa02c0e014007000047e41f02c0e07800700027010060400b01c35700004018102d00e0c4007000040180e01c3a000197000040181002c1e0d421700004019f802c0e07800700027010060400b038427000040400b039f701c0070000401810038bc0001970000402c0e0c43a13800700004018102ac0e0c4007000060080e0783a0c8007000042c81002c0e014007000060ec1002c0e078367
  | 7, 4, 12 => 0x41781f0080e078007000060402d0381e00019700027010060400b038bc7000041ec0b0381e000387000040180b03805000387000040189c02c0e37c00700004474107fc0b0780070000401810038f412c007000043cc1002c0e078367000040182402c0e01400700004019fe02c0e078007000067f41002c0e0780070004a0101002c1e138007000047f01002c0e01c00700027010060400b39478700004018100381e18c197
  | 7, 4, 13 => 0x4041fa02c0e078007000040181002c0e6a0007000060ec1002c87078007000040184302c1e0d438700004042020381e138007000048041002c0e0780070006c018090080e07800700004018102040e2f00070000438c8b02c0e078367000040180b038900e8007000040181002c2c014007000040181003807001147000270100602c0e01c3a7000040181002e00014007000040193b02c0e098007000040180b0381e0e8217
  | 7, 4, 14 => 0xe30400b0381e0c8367000064ec0b038050c8007000060ec1002c1e000117000040400b038f4138007000040180b038570008e7000e209c040181007811700004018100080e304007000040181002c8701c007000040182202c1e0d4007000040182402c0e078007000100080e078070c8007000060400b038ec0c800700027018100b40b0381e7000060240b0381e0006a7000060400b038da0c8007000040400b03a03138007
  | 7, 4, 15 => 0x40407b02c1e0d4007000040181002c050d4007000040180b03857014007000040181002e00078007000060400b1e81e0c800700039010060401e000197000044281f02c0e0c4007000040181002c07000117000270100604002078117000270100657c1002c1e7000040181002c0e81c007000040181002c05208007000040180c02c1807800700004074100080e0780070000407c0b0381e818007000060400b0381e816047
  | 7, 5, 0 => 0x40400e07889300007000040189c02c1e0001170000401810038df12c8e7000044d0100080e078007000040181002c0e698007000040400e34c4e000197000040181002c0e82c007000040181e0d44b0e8007000044741002c7001c0070000401a0a02c0e014007000040400b03a0901c007000040180b0783a000447000060301002c0e014007000040187f0240e014007000040181002c0e820007000060400b038541e0007
  | 7, 5, 1 => 0x40180b0381e15c007000040180b0380500212700004018100380748800700027010060400e0c44b7000060400b03864844007000060400b8400e078007000040181002e0f078007000041ec0b0381e0e8007000040180b038050e8007000040400b03a0e13800700004040d0038d31380070003909c040181002c1e7000044281f3d80e078007000040181002c0e834007000040185e02c180c4007000040181002c0e830007
  | 7, 5, 2 => 0x40180b0c43a000117000042c81002c0e464007000040400b038df1388e7000040180b0381e852127000040181002cc401c117000040400b03981138007000040188b02c0e01c0070000402c1e0d43a13800700004018102ac1e0d4007000040400e0144b138007000060301002c0e0780070004a09c040180b0783a7000040400e0c44e000197000060ec8b02c0e078007000270101002c0e34c4e7001e00181084c0e078007
  | 7, 5, 3 => 0x270101002c0e0c44e700027018100080e078327002180181002c0e07800700004040020380713800700004018100381e140197000040185e02c0e014007000620181002c150c40070000401a1702c0e078007000040180b0381e0e8007000270101007c020381e7000040181002c0e85800700004018102d01e0d4007000e209c060400e07832700004040d003831138007000040181002e15078007000040400b038d37ac007
  | 7, 5, 4 => 0x4018b40381e0e8007000060400b038df1508e700124010068700b0381e700004018100080e34c00700027010060400e01c197000000741002c0e07812600004018100381e084197000040400b0380586c007000040181002c470c4007000040400b038010003670000401a1a02c0e078007010060240b0380701400800004018ab0381e0e8007000040400b0784e864007000ed08c1002c0e01c007000060400b038070c8007
  | 7, 5, 5 => 0x1240100602c0e01400700004018160381e12c007000040181002c0e88400700004018100080e11400700004040020381501c0070000407c0b0381e000a5700004018100387e12c007000062700b0381e0c800700004018103340e01c00700004018108800e07800700004040020385301c0070021f0181002c0e078007000060400b03849000127000040181002c0e8780070000401a1d02c050001170000404002038070c8007
  | 7, 5, 6 => 0x60400b0201e0c8007000060400e0785412c00700004040f90381e138007000040400b0381e86c007000000ec1002c0e07836600004018103d80e494007000040422502c0e078007000060402d02c7a07800700004018101f00e078007000060400e07832890007000cf0181002c0e88c007000040180b0783a888007000e2010060400e0c4007000060400b0c4350c800700006030101640b078007000040181002c9b0d4007
  | 7, 5, 7 => 0x401a2902c0e078007000040185e1640b0140070000442c1002c070d400700004018102040e078217000040180f0400b014007000044281f02c1e0d40070006c0187f0240e078007000040181002c0e8a00070002b010100080e01c007000040181002cee0c400700004018430381e0e0197000040181002cf4000117000060422702c0e078007000040181002c0e4b000700004018103ac0e0c4007000068981002c0e078007
  | 7, 5, 8 => 0x40407b0381e000197000042c80902c0e078007000040580b0381e138007000060400b0381e17400700004018101180e0140070000401a2b02c0e0780070022a0180902c0e078007000040181002d190d4007000040400b0387e1380070000602c0e0c43a0c8007000040181002c0e31c00700004018220381e000197000040181007800064447000040185b0400b078007000040180f0400b254007000040180b0389b0e8007
  | 7, 5, 9 => 0x40180b039190e8007000040180f0400b0780070000422c0b0381e00036700027010060401e0d44b7000068bc1002c0e07800700027010060880b0381e7000040181002c0e8b8007000061780c02c1807800700027010060400b078447000040181002c0e8b40070001002c0e078541380070000401802038050003870000401a2c0400b0780070004a0181002c1e0c80070000442c0b038070e8007000040400b03904138007
  | 7, 5, 10 => 0x40181002c0e454007000040181002c1e8d41170000401810038318d000700027010101ec0b0381e700027010060400b03805700004018222040e078007000040181002c7d014007000040400b0390c138007000048cc100080e078007000040401e0d44e000197000060400b03a320c8007000060400b0387e1500070004a09c04018100781970100907c0b0381e000368000060400b8c41e8c000700004018103400e014007
  | 7, 5, 11 => 0x181602c15078006000040181002cdf0448e700004040d00783513800700027010060381e12c3a7000040181002d81000117000040400b0381e8dc0070002b0181002c0e0a800700004074100f80e07800700004018100144b000117000040181003a3607800700004040090080e01c007000040181002c081080070006c0180902c0e0c400700004018100c4000641170000450c060400b078007000040180b0392a000387
  | 7, 5, 12 => 0x40181000807000117000040181002c0e8e0007000040741002c0e0c400700004018103400e078007000040181002c0e0c000700004018100381e084887000270101002c1e0d44e7000040381e0e84e00019700004018105240e078007000060400b038f40c8007000040400b038890008e700004018102040e01400700004018240080e078007000040180902c050d4007000060402d02c0e01c00700004018100380112c007
  | 7, 5, 13 => 0x27010060400b0381e7000060400b0381e13400700004018108e80e078007000043400e0783a138007000040181002c0e1b4007000040400b03889014007000040181002c0e124007000040181002c0e0d0007000060400902c08078007000230400b0381e00021700004018100082c0780070000401810008050d4007000040181002c0e8e4007000040181021c1e12c00700027010060400b0c41170000438c100381e0d89e7
  | 7, 5, 14 => 0x4018100382612c007000040180b11c1e0e8007000040181002d2a0d4007000040400b03801138007000040400e0784e001147000270100b0381e0e84e70002701006040ab0381e7000048f01002c0e078007000040400b0144e000117000620180b0541e0e80070000438c100080e01c0070000401a3b02c0e078007000040181002d250d400700004041ff02c0e01c007000040400b0381e14c367000060406502c1e000117
  | 7, 5, 15 => 0x40180b039250e8007000060400b0381e900127000040181002c0e07a3f70002701006040b40381e7000960181002c0e01412700004018100081e2080070000408c1002c0e07821700004040021d00e01c0070000401802038050e80070019309c040400b03807700039010060400b01c007000040181002c0e8f8007000e2010060401e0d400700004018108f40e07800700004474101c01e12c007000040407b2d80e078007
  | 7, 6, 0 => 0xa1010e30400b0381e7000040180b0392a0e800700004018840400e078007000040400b01c35000367000060400e0c43200019700006030100080e07800700004018100389b00019700004018109100e014007001c70100602c0e014007000040181002c0e90c007000040180b0381e908007000040400b0381e224007000040181002e4107800700004018103ac1e0d4007000040400b21c1e13800700004018020381e15c007
  | 7, 6, 1 => 0x10060240b03807000388000040180e0783a920007000040183d02c0e01c007000040181002c0e480007000040181002c0e91c007000040181002c0e918007000060400b038df0c88e70000442c101180e01c007000040181002c0e07a457000e2010060381e0e8007000060400b039810c80070000602c1e0d43a0c8007000040181002cfa000117000040400b0784e000117000060400e0144b0c8007000040180b038263b0007
  | 7, 6, 2 => 0x40185e0080e014007000960181002c0e0781270000442c100380700019700004018103101e12c117000cf0100602c0e15c007000040187f0400e0c4007000044281f0381e00019700004018eb0381e0e8007000040188b0381e12c007000040742402c0e078007000040405802c0e0c4007000040401f0080e01c007000040400b03826138007000040181002c3f078007000040181002c7e000117000040181002c0e07a497
  | 7, 6, 3 => 0x401a4c02c0e014007000040741002c2c07800700004018109100e078007000040184302c7a0783870000402c0e01c3a0003670000401810038d60c4007000270181002c0e0c43270000492c1f02c0e078007000cf0181002c0e1900070000604002038070c800700027010060400b0389b7000040181002c1e9280070000404002038070008e700004019b602c0e078387000040181602c1e000117000040180b3b81e0e8007
  | 7, 6, 4 => 0x40180b0381e93c007000040185e0580b078007000040180b03a4e014007000040192d02c0e078387000040180e3684b0e8007000270110b0400b0380770000438c1002c0e01436700000010100080e114006000270110a07c0b0381e7000040185e0601e0001970001002c0e0144e0c8007000ed08c100381e12c007000040400e07922138007000040400203807014007000060400b078540001170000401a4d02c0e078007
  | 7, 6, 5 => 0x40181002c0e954007000040181002c1e950007000040180f0240b014007000040400b3101e1381170000422c0b0381e138007000040407b02c7a078007000040181002c7a0140070000694c0902c0e07800700027010060400b03919700004018100f80e0c4007000047f01002c0e0040070000401a5202c0e078007000040181002c0e944007000040181002c0e940007000040181002c0e9008e70006c0180902c1e0d4007
  | 7, 6, 6 => 0x25a010060400b038df7000040180b078d90e8007000040181002c0e3b0007000040181002c0e964007000040181002c0e368007000040741002c1e0d400700027010061780b0601e7000060301f02c0e078007000040185e02c181b4007000040181002c0e960007000040181095c0e078007000040400203807000127000040181002cc10d4007000040400b0393e138007002560180902c0e078007000040181002c0e01c217
  | 7, 6, 7 => 0x27010100381e138197000060400b0387e0c8007000046f01002c0e01c007000060400b0541e9780070000401a5d02c0e0780070004a010060400b9701e700062018100541e0001970000402c0e3683a138007000040181002c0e96c007001bb0181002c0e1900070000401809038050001970000438c1002c0e078367000040193b02c0e0140070017e08c1002c0e0780070001002c0e0784e0c8007000040181e0e800064117
  | 7, 6, 8 => 0x40181002c0e4e08e700004040cd0381e138007000040184302c0e01c38700004018103d80e0c400700004018100384212c00700004018100388f0c4007000040740b0381e0e8007000040181011c1e000197000040180b038057c4007000060301002c70078007000060580b0381e0c80070000438c102ac0e078367000040181002c0e980007000040180b038c10e8007000060300b0381e0140070000401a5f02c0e014007
  | 7, 6, 9 => 0x60240b0381e990007000040180b0387e070007000040180f04002078007000040181001c3512c00700027188060400b0541e7000040182202c0e01c007000040181002c0700044700004018100392500019700027010060240b038057000040181002c0100011700027010103400e0784e7000060400b0380598c007000040181007800045147000040400b0381e988007000270100602c1e0e8117000040181002c0e984007
  | 7, 6, 10 => 0x4018240f80e078007000000180c02c180780060000401810038bc12c007000060401e0d432000197000040400b0381e99c36700027010060400b11c1e7000040400b0381e99800700004018100392a00019701006040090081e0001180000401a6502c0e078007000060ec1002c0e01400700004018102d07a078007000042c81002c0e0c400700004018103947812c007000040185e02c70014007000e209c0401810038057
  | 7, 6, 11 => 0x40182402c0e0c400700004018100f82c078007000040187f0401e0d4007000040405802c1e0d400700027010060426a0381e7000060400b0381e98c007000040181002c0e4d4007000040181020447078007000040400b03842138007000040180e01c4b0e800700027010060400b039257000040400b9a40e01c0070000401a6802c0e078007000ed0400b0381e29c007000040407b02c0e01c007000270100604002038057
  | 7, 6, 12 => 0x60402d0381e12c007000e209c04018100381e700004018103581e0d4007000040189c02c0e014007000270181002c1e0d4327000060381e0e832000197000040181002c1526c007000040400b01c35138007000040400b038070026d7000040181002c2600011700027010060400b0392a7000040400e01c000d819700004018100381e0026c70000001010008070001160004a09c040181002c077000040400e0784e9ac007
  | 7, 6, 13 => 0x40427102c0e0780070002701006040eb0381e7000040181002c0e01c007000040400b038bc13800700004018100080e1b4007000040181002c2c0c400700004018100087d07800700004018100381e001e47000040181002c0e9c000700004018100080e124007000040400b0381e9bc007000040181002d5d000447000040180b0381e9b8007000040400b39478138007000060301002c1e1e0007000060ec1002c0e078007
  | 7, 6, 14 => 0x40181002c0e7a8007000044d0100080e0c4007000040181002c08014007000270101002c0e01c367000060400b014320001170006c0180f0240b078007000060400b039180c8007000040181007922000117000040181002c0e07a7270000608c1002c0e078217000040187f0381e0e8007000041600b0381e0e8007000040181002c1e0849a7000060ec102ac0e07800700027010060400b3b81e7000040181002cd30d4007
  | 7, 6, 15 => 0x40189c02c0e078007010060240b038050040080000401a7402c0e078007000040180f07c0b078007002730180b0381e6e0007000040181002c450d4007000060400b038010c800700004018100f81e0d400700004428100080e01c007000040180e3581e0e8007000060400e07832001147000270180b0381e0e8327000040185e02c051e0007000040188b02c870780070000402c0e01c3a13800700004018102ac0e01c007
  | 7, 7, 0 => 0x40181002c0e9d800700039010060401e12c00700004040020381e22400700006040af02c0e078007000040181002c310d4007000040180c02c0e014007000040180b038570c4007000060400b21c1e0c8007000040180b038059d40070006c018090381e000197000100b40b0381e138007010060241f02c1e000118000040180b038d30e8007000040181002c820c400700004018102d00e01c007000040188b02c1e000117
  | 7, 7, 1 => 0x4018100381e9e4007000040400e34c4b13800700004042780381e1380070000401810038c1000197000040181002c0e574007000ed08c1002c1e000117000060400b078320001170004a010060400b01400700004040023100e01c0070000401a7702c0e07800700004040020784e000117000040180b038450e8007000060301002c0e0c4007000040183e0381e0e8007000040180f02c1e014007000040180b0384f0e8007
  | 7, 7, 2 => 0x27010060401e06411700004018100788f0d4007000060400b038260c8007000040180e0785723c007010060240b0381e0040080000649c0b038050c80070000004002038070c8006000040181002c0e14c52700004074100381e0001970027b010060400e07800700004018103ac0e480007000040180b3683a000117000040181002c0e1440070027a010060400b0381e700004018100788f20800700004018100080e480007
  | 7, 7, 3 => 0x40180b01435000387000040182402c2c078007000cf018100080e190007000040180b038da9f400700028010060400e078007000040400203807000387000cf0101002c0e224007010060240b0380500036800004018103d81e0d4007000060400b0381e9f0007000040180b038310e800700096018100080e07812700004018fe02c0e15c0070011d0400b1c01e0c800700004348020381e0e8007000271b0060240b0381e7
  | 7, 7, 4 => 0x44281f02c0e01c0070000649c0b0381e9f8007000040180e0788f0e800700027010060400b039d57000060400e079220c80070004a010060400b078007000040400e0c44b138007000270101d0400b0381e700004040020381801c007000040181002c0e37c63700004040020381e434007000040741002c0e124007000042c81002c1e0d400700004040020381e65c00700027010060400b038c17000390101002c1e138007
  | 7, 7, 5 => 0x40181002c42000117000040182402c1e0d4007000042c80b0381e0e8007000040181002c0ea00007000040187f03c10078007000060400b3101e0c81170000622c0b0381e0c80070006c010100080e01c007000040181002c0e8c800700004018100381e000c670000401a1d02c0e014007000040181002c0e9fc00700004018100381e1a8197000040405802c0e190007000040400b038d301c00700004018f60381e0e8007
  | 7, 7, 6 => 0x40181002c0e18000700027010060400e01c4b7000100080e0784e0c8007000040181002c7a4a800700004018100381e12c217000620180c0400b07800700004018100080e3b0007000040180b0380717c00700285a10060400b0381e700004018100080e368007000040181002c0ea0c007000040181002c0e80c007000230400b0381ea08007000040185e02c1801c00700004018108080e078007000040181002c0ea04007
  | 7, 7, 7 => 0x27018100381e0c81970000401810a200e07800700004018100087a078007000040400e01c4e000197000040181002cbc000117000040181002c0ea1c0070000602c0e3683a0c800700194010060400e078007000040181002c0e3d00070000438c100080e078367000040193b0080e014007000040400b0381ea19dd7
  | 8, 0, 0 => 0x6c0181002c0e07832002000010060400b0386401c008000040181002c0e0780018e00001006a241002c0e078008000040181002c0e0796d002000188040181002c0e0c4008000040181002dc503805002000010060405902c15078008000040181002e310381e0020000101002c0e34c1e138008000040181002c0e07a050020000181002c0e0601e0c8008000040181002c0e07a7d002000010060400e0783112c008000047f0060400b0381e0020000100608c1002c0e0c4008
  | 8, 0, 1 => 0x4018100381e01c000660000128c0181002c1e000118000040181002e8b07800046000000040181002c0e37c8e7000040181002dc50381e002000000040181002c0e604007000000100602c1e0d43a001c0000004018100380512c007000040400b0381e0c44e0020000100602c0e078780e800800000010060400e0c400065c00010060400902c0e078008000040181002c0e07a8a002000010e30181002c0e014008000040185e0400b078000460003b4040181002c0e01c008
  | 8, 0, 2 => 0x40400b0381e1396900200033c060400b0381e0c800800004474060400b1c01e002000010060400b03a0907800800004040fe02c0e0784e002000010e30181002c0e0780080000009c040181002c0e0c5c00010060400b038310d4008000040181002e8e0381e0020000181002c0e0783a0c800800000010060400203807001c00010060400b7240e0780080000401810a340b03805002000010060400b0381e6e000800004018100b40b0381e0020000110b0181002c0e0c4008
  | 8, 0, 3 => 0x4a48060400b078000460000101002c0e0784e7ac008000040181002c0e0140023a000010060400b3941e0d400800004018101640b03807002000010060400b03a91078008000040181002c740381e002000010060401f02c0e014008000000101002c0e0144e001c001b0040181002c0e10800800004019480400b0380500200009c040181002c0e0780780000401810a400b0380700200001006a3c1002c0e0780080000438c06040ab0381e0020000181002c0e07832000118
  | 8, 0, 4 => 0x40193b0400e0784b0020000100608c1002c1e0d4008000040181007c0b0381e0020000100610c1002c0e0c4008000000101002c0e0784e001c00012950181002c0e078008000040180b3940e0783a002000010060429402c0e0780080004a010060400b0381e0020001b0060400902c0e078008000040181002c0e07a670020000185e0400b0381e0c800800096010060400e07800066000a4c040181002c0e078008000040181002c0e37c31002000010060400e1c01e000198
  | 8, 0, 5 => 0x62010060400b07835002000010060400b0381ea5c00800000010060580b0381e001c00010060400b0380500012800027258040181002c0e07a0003b40608c1002c0e078008000040181002c0e07967002000000040181002c0e1f800700004018103f80b038df002000258040181002c0e1240080000401810a580b0381e002000010060400b0381e0008e800027010060400b0387007a000010060400e37c1e23c008000040181002c0e1907800200001006040020381e138008
  | 8, 0, 6 => 0x40181002c0e07a11002000010060429802c0e078008000040181002c0e07a86002000000040181007835000197000620100602c0e0783a0020000113b0400b0381e13800800004018100381e1e00006600009c040181002c0e01c00800004018100080e0541e002000010060400b0381e000218000000181002c0e07854001c000100608c0b0381e0e800800004018100080e07832002000010060400b0381e014008000040181002c0e07800142000010060400b038056e8008
  | 8, 0, 7 => 0x40181002c0e07a9a00200000027010060400b07835700000010060381e0e800065c00010060400b038310015b800027010060400b0381e1e2000010060429902c0e078008000040181002c0e0c4000da0000110b0181002c1e0d400800004474060400b03831002000010060400b0381e6e800800004019a20400b0381e002000010060400b0381e001d68002920181002c0e07832002000010060400b07831000118000040181002c0e0780004a000010103400b0381e138008
  | 8, 0, 8 => 0x10060400b03801001c00010060400b37c1e208008001ac010060400b0381e002000010060400b0381ea7000800000010060400e07800451c00388040181002c0e0780080000009c040180b0381e0e9c000100602c0e078350e8008000040181002e9b0381e002000000040181002c0500011700004019480400b03919002000010060400b039e90780080000442c0602c0e0783a002000010060421c02c0e07800800004018103f80b078000460000100610c0b0381e000388
  | 8, 0, 9 => 0x40180b038df0783a00200009c04a10060400b0381e800000010060400b07800045c000181002c0e078310c800800004428060400b038050020000100610c1002c1e0d4008000040181002c0e0789b0020003b404018100381e12c0080004a09c040181002c1e002000010060400e0786412c00800000010060400b21c1e001c00010060400b0381e8500080000401810024020381e00200001006040e50381e000198000040181002cdf078350020000100602c0e37c1e15c008
  | 8, 0, 10 => 0x4a78060400b0381e0020000101002c0e07864138008000046601002c0e0784e002000010060400b3100e014008000040181002c0e07919002000018103f80b0381e0c8008000040184302c0e0783a002000010e3018100080e078008000040181002e9d0381e00200001006041ff02c0e07800800004018230400e078000660000110b0400b0381e01c008000000111d0400b1c01e001c00000040181002c0e09800700027010060400b3940e07a00000000010100080e01c006
  | 8, 0, 11 => 0x40181002c0e014000e200009c04018230400b0381e80000401aa30400b0381e002000012a20181002c0e078008000040181002c0e07800a8600064c27010060400b0381e8000000181002c0e01432001c00010060400b0381e97800800000010060400e07922001c0018804018100381e00019800004a80060400b0381e0020000110a0181002c0e078008000060400b0381e0c9e8002000010060400ba7c0e0780080017e010060400b0381e0020003b4040400b0381e138008
  | 8, 0, 12 => 0x40181002cc40381e002000780040181002c0e0c4008000040181002c0e0600500200009c62010060400b0381e8000040181002c1e0d4000da000010060400b03831370008000040180907c0b0381e002000a14040181002c0e07800800000010060400b3101e045c0001006042a402c0e0c40080000401810a340b3b81e002000000040188b02c0e07800700004019480240b0381e0020000111d0181002c1e0d4008000040181002c0e34c4e002000010064ec1002c1e000118
  | 8, 0, 13 => 0x40199f0400b0381e00200001006040020381e0008e8000040181002c0e078000e2000000040180b038da0e8007000040181002ea60381e002000010060240b0381e014008000044740602c0e0783a0020001b0040181002c0e01400800004018100900b0381e0020000110b018100381e000198000003b4230400b0381e001c00a94040181002c0e078008000040181007c020381e002000000060400b0381e0c800700000010100080e0784e001c000110b018101180e078008
  | 8, 0, 14 => 0x40181002c0e07925002000010060400b0381ea9c008000270110b0181002c0e07a000010060400b038310c800800004018100080e0780500200000004018103340e078007000040405902c0e0784e0020004c827010060400b0381e80000438c060400b038c100200009c04019bd0400b0381e80000009c04018100381e065c00010060400e0783500019800096010060400b038070020000100602c0e0783a000368000040181002c0e0c44e002000010060400b0387001c008
  | 8, 0, 15 => 0x60400b0381e0c962002000010061fc1002c0e07800800027010060400e0784b00200033c040181002c0e01400800004018100080e0780004a000010060400e37c1e000198000040181002c0e0143a002000010060400b0381eaa8008000064ec1002c0e07832002000010060400b0381e4a8008000040181002c0e07aa90020001b0040181002c0e078008000040181002c0e05431002000010060400b038070a800800027010060400b0381e0d600001006042a802c0e078008
  | 8, 1, 0 => 0x10060400b038bc001c00010060400b07864000118000040181002c0e0783a002000000040181002ce51e000700027010060400b038df07a000000040181002c070d4007000046f0060400b0381e0020000101002c0e07807000368000040181002c0e01c78002000010068281002c0e07800800004018430400e07800066000010060400b0381e002ab8000040187f040090381e002000010060400b0380500011800000010060400b03842001c00010060400b0381e15c008
  | 8, 1, 1 => 0x40181002c0e0799d0020000101002c0e37c1e224008001bb010060400b03805002000010060400b0381eab8008000040181002c0e0795c002000ab4040181002c0e078008000040181002c1e0d6ac002000000040180b038070e800700004019b40400b0381e002000010060400b0381e4c4008000270100610c1002c0e07a000010060400b0381e002128000270101002c0e0784e00200033c040181002c0e078008000040185e0400b038050020003b4040181002c1e000118
  | 8, 1, 2 => 0x40181002c1e0d44e002004018100240b0381e01c009000040181002c0e078009b6000010060400e078000d819800000010060400207800045c000111d018100381e000198000040185e0400b0381e002000010064201002c0e07800800004018100240b03831002000010060400b6dc0e078008002af010060400b0381e002000000060402d02c0e078007000040181002e690381e002000188040181002c15078008001e0010060400b07835002000010060407b02c0e078008
  | 8, 1, 3 => 0x4018101640b07800046000010e30181002c0e0c4008000040181002c1e0d432002000010060400b0381ea08008000270111d0181002c0e07a0000128c0181002c0e0780080000401a1d0400b078000460006ec040181002c0e078008000040181002c0ea2c1e00200001006ac81002c0e0780080000401810ac40b0381e002000010060400b3940e01c008001e00100602c0e0783a00200001006042b002c0e07800800004428060400b03925002000010060400b0381e304008
  | 8, 1, 4 => 0x401810a340b0383100200001006178101640b07800800004018100381e01c4b0020000100602c0e0783a0c800800004018230400b03807002000000040400b038d3138007000040181002cdd0381e00200000004018100383112c0070000442806040020381e0020003b4060400b0381e0c8008000040180b0381e0e84e00200000039010060400b078007000060400b0381e19032002000490040181002c0e07800800027010060400b0381e0da000012920181002c0e014008
  | 8, 1, 5 => 0x2b7010060400b0381e002000010060240b03818078008000040181007c0b03831002000000040400b0383113800700004019480400b0383100200000006040020381e0c8007002b6010060400b0381e0020000111d0181002c0e480008000040181002c0e07ab5002000000040401f0080e0780070000401810ad00b0381e002000010060240b0381e0003880000401810008c40381e002000188040181002c0e01c008000040180b038150783a00200001006042b302c0e078008
  | 8, 1, 6 => 0x44280607c0b0381e002000010060400b038050c400800096010060400e0784b0020000100602da70381e0e8008000060405902c0e078320020000100604002038180780080000401810038700784b0020000100610c1002c7a0780080006c010060240b0381e00200009c040181002c1e000118000040400b4180e0784e00200001006041b602c0e078008000040400b0381e01c4e002000000040181003807000197000040181002c0e0c40023a00001006040020381e000388
  | 8, 1, 7 => 0x40181002c0e0c40004a00001006040fe02c0e01400800004019da0400b0381e002000010060400b0381e0006a8000040181002c0e07845002000011482c81002c0e078008000ed010060400b038bc002000010060412d02c0e0780080006c01006040020381e00200000027010060400b03807700004018100240b07835002000010060400b038070d400800000010060400b0381e085c000100602c0e0783a9f4008000040181002c0e34c1e0020000110b0181002c0e01c008
  | 8, 1, 8 => 0x10060880b0381e001c00000040181002c1e00044700004018100080e0783a002000010060400e0787812c00800027780040181002c0e07a000010230400b0381e0003680000401810ae00b0381e0020000100607c0b0381e000388000040181002c0e37c07002000000040184302c0e07838700004018100381e13800066000010e30181002c1e0d4008000040180902c0e0783a002000258040400b0381e138008000040181002c0e078310020000101002c0e1c01e138008
  | 8, 1, 9 => 0x438c0602c0e0783a00200071c040181002c0e078008000040180b0381e014000e2000010060400b0381eae8008000040181002c0e079e800200001006040020381e00011800004018100381e0c8000660000100610c1002c0e01c008000270181002c0e07832002000010060400b0381e61c008000040181002c0e079690020000100602c0e0783a6e000800004ae4060400b0381e00200001006040d00381e138008000cf01006040020381e00200000004018100783512c007
  | 8, 1, 10 => 0x40181002ebd0381e00200009c040181002c0e0783280000012827010060400b079c000101002c0e07878138008000040181002c0e079eb002000af0040181002c0e078008000040181002c0e01c01002000080040181002c0e07800800000010060381e12c3a001c00010060400e0541e00019800004019f90400b0381e002000aec040181002c0e07800800000010101ec0b0381e001c00000040181002c0e0140070000401810a340b0783500200009c040181002c0e0784e8
  | 8, 1, 11 => 0x40193b0400b0380500200001006040c4038d6078008000040181002c1e01c00046000010069301002c0e078008000040181002c1e0d40023a000010061ac1002c0e01c00800027010060400b0381507a000000040181002c31000117000040181002c0e07a2300200001006a340b0381e0e8008000040181007c0b07835002000000040400b07835138007000040181002c0e01c0014a000010065201002c1e0d4008000040181002ebe0381e00200001006178100080e078008
  | 8, 1, 12 => 0x40181002c0e07800b020000110a0181002c0e0c4008000040180f0400902c1e0020000100602c0e0783a0008e8000040181002c0e01c000da000010060400b0381e81800800004018103940e0784b002000010060400b0381eafc008000060400b0381e0c8008120000100607c0b0381e0e800800004474060400b03807002000010060400b03a4e078008000000100b0381e0e84e001c00010060400b078050d4008000040194802c0e0783a002000010d20181002c0e078008
  | 8, 1, 13 => 0x40181002cc4038310020000100697c1002c0e078008000040185e07c0b0381e0020000110a018103d80e07800800004018103400b0381e0020000100608c100381e12c00800004018100240e07800066000012c20181002c0e078008000040193b0400b0381e0020000181002c0e07864000128000040181002c0e37c780020000101002c0e0784e65c008000040181002c1e0d40004a0000100602c0e078050e800800004b04060400b0381e002000010060400b0381e344008
  | 8, 1, 14 => 0x40185e02c0e07805002000010060400b038310003880000401810b100b0381e00200009c04018100240b0381e8000000181002c0e0c432001c0018804018100381e12c0080022a010060400b0381e002000010060400b0381e002c3800000010060400b0389b001c000100602c0e0783a0001280000401a9802c0e0783a002000010060400b0381e7c4008000ed010060400b0381e086000010060400b0381e58800800096010060400b078000460000101002ce50381e138008
  | 8, 1, 15 => 0x1e001006040590381e002000010060400b03ac507800800000010060400b03919001c00010060400b038180c4008000040181d0400b0381e002000010230400b0381e138008000000110b0400b03807001c00010060400b07835a70008000000110a07c0b0381e001c00010060400b0380500160800004019e10400b0381e002000010066401002c0e078008000060400b0381e01c32002000010061781002c700780080000438c060400e07800066000390040181002c0e078008
  | 8, 2, 0 => 0x62010060580b0381e002000010060400b038640140080000009c04018100381e12dc0001006b181002c0e078008000040181002c0e07800582000010060400e0783512c008000040181002c0e07800112000010060409c02c0e078008000044d0060400b0381e002000000040185e02c180780070000442c060400e0784b0020001b0040181002c0e0c4008000ed010060880b0381e00200009c0438c060400b0381e8000040181002c0e1900023a000188040400b0381e138008
  | 8, 2, 1 => 0x100602c1e0e800045c00010060400e078000648e8000040185e0400b07878002000010060400b03ac807800800027010060400b03a5c07a000010060400b0381e29c00800027010060428d02c0e07a000010060401f0381e00019800000010100381e13800065c00258060400b0381e0c8008000040180b0381e8503a002000b1c040181002c0e078008000060400b038700783200200001006040020381e0c4008000ed010060400b03805002000010060400b0381e000a58
  | 8, 2, 2 => 0x9c040400b0381e139c0001006042ca02c0e07800800027010065201002c0e07a000010060400e07805000198000040400b0381e0d44e00200033c040181002c0e0c40080000401810038df0784b00200012827010060400b0381e800000188060400b0541e001c00010060400b038310e800800004428060400b07835002000000040180902c0e0140070000442c1002c0e0784e002000b24040181002c0e078008001e0010060400b0380700200000004040d00381e138007
  | 8, 2, 3 => 0x44280602c0e0783a002000000040181002c0e494007000040181002c0e570310020000100610c100381e12c00800000010060400203805001c0009c040181002c0e0788e8000040181002c0e01c4e002000010060400b0383100011800000010060400b11c1e001c00010060301002c0e078008000ed010060400b0381e00200009c040181007c0b0381e8000040181002c0e07a75002000010060405802c0e078008000040181002c0e07864002000010066601002c0e078008
  | 8, 2, 4 => 0x4018101640b03805002000000060400b078350c8007000040181002c0e14c07002000012cc0181002c0e078008000040185e0400b03831002004018100240b0381e00036900000010060400b0392a001c00010060400b3941e000118000060400b0381e1e032002000010060400b038070c80080000649c1002c0e07832002000010060400e0780004819800027010060400b0381e016000424040181002c0e078008000040181002cc40783500200001006042cb02c0e078008
  | 8, 2, 5 => 0x401810a400b0381e002000010060400b0381e1b40080002b010060400b038070020000000602c0e0783a0c8007000040181002c0e07849002000000040400b038070003670000410c1002c0e0784e00200009c040181002c0e07812800000010060400b3b81e001c000100602cc40381e0e80080000401810b340b0381e002000010060400b07835000388000040181002c0e054070020000101002c0e0784e414008000040400b038df0784e002000000e2010060400e078007
  | 8, 2, 6 => 0x27010060421c02c0e07a000958040181002c0e078008000040180b038180783a002000b3c040181002c0e07800800062010060400b07800046000010060400e0784b0003680000401a530400b0381e002000010060400b3740e0c400800004b38060400b0381e0020001b0040181002c1e0d400800004474060400e0784b0020000181002c0e37c1e150008000040180b0381e0e8000e2000618040181002c0e07800800004018230400b07800046000010068741002c0e078008
  | 8, 2, 7 => 0x4b48060400b0381e002000010060400b0381e4800080000401a330400b0381e0020000111d0400b0381e13800800062010061781002c1e002000010060400bb440e078008000001b0060240b0381e001c00000040181007800064117000060400b3940e0783200200009c040181002c0e01400800004a48060400b03831002000010062c81002c0e0780080006c0100602c0e0783a00200038827010060400b0381e800004b40060400b0381e002000010064ec100080e078008
  | 8, 2, 8 => 0x27010060400b0381e002000010060400b0381e99000800004428060400e07800066000018230400b0381e0c8008000040181002c0e0794a00200000027010060400b078117000cf0181002c0e07864002000000040741002c0e0780070000442c060400b0780004600033c040181002c1e0d400800004514060400b0381e002000010060421302c0e07800800000010060400b038c1001c00010060400902c0e01c008000040181002c1e0d43a0020000101002c0e0784e000368
  | 8, 2, 9 => 0xed010060400b11c1e00200000004018100380712c007000061780c0400b0381e00200009c04428060400b0381e8000040181002ce10381e002000010061781002c1e0d4008000040180b0381e0e800046000010e30181002c0e01c008000620181002c0e07832002000010060400b0381e000b58000040180b0381e0e80084a00033c040180b0381e0e80080000492c060400b0381e002000010103f85802c0e078008000e30183b0400b0381e002000010060400b07835ab8008
  | 8, 2, 10 => 0x10b0181002c0e0783200200009c040181002cc40381e80028509c040181002c0e07a000010060400e078000e019800004018430400b07800046000b4c040181002c0e078008000040193b02c0e07805002000010061780b0381e0e80080000401810a340b03807002000000060400e0783200019700273010060400b0381e002000010060400b0381e3b0008000040181002c0e3681e002000010060400b1d00e01c00800004018103100e07800066000010060400b37c1e000118
  | 8, 2, 11 => 0x27010060400b0381e0e2000010060401602c0e078008000040181007c0b038070020003b404018100080e0780080000009c060400b0381e0c9c0001006b501002c0e07800800004018100080e07864002000000040400b03807138007000060400b0381e0d432002000010065201002c0e01c0080000401810038180780006600001006040fe02c0e0c4008000040181002c0e07800812000258060400b0381e00012800000010061fc100381e001c00000040405802c0e078007
  | 8, 2, 12 => 0x4474060400b078000460000181002c0e37c1e0c800800000010060400b03845001c00010060400b0381e001ee800004018fd0400b0381e00200033c040181002c0e190008000040181002c0e01c0500200009c040181002c0e0601e800096010060400b0381e04a000010060400e0784b13800800004a48060400b078350020000115a0181002c0e078008000040400b0381e13800776000000040181002c0e34c0070006c010060400e07800066000010060400b038070008e8
  | 8, 2, 13 => 0xcf010060400e07800066000010060400b0381e01c00800004b58060400b0381e002000010060400e0783a0001980000438c1002c0e078000da000018430400b0381e0c80080000401810038150784b002000010060400b0380700012800004a480602c0e0783a002000000040181002c0e0c400700004019010400b0381e002000010060400b078000d811800004018100381e12c3200200001006042d502c0e078008000271b0040181002c0e07a000780040400b0381e138008
  | 8, 2, 14 => 0x40193b0400b038310020000101002c0e0541e13800800000010b20400b0381e001c0001810b600b0381e0c80080002733c040181002c0e07a00033c040181002c7d07800800027010060400b0381e0ea000000040180b03805000387000040400b0381e13832002000010060400b0381e900008000040181002c0eb5c1e002000010060400b0381e43800800096010060400b03805002000010060400b0387001400800004018100381e00019046000010060400b4180e078008
  | 8, 2, 15 => 0x40181002c0e079420020000181002c0e0783200036800000010060900b0381e001c0001006040b102c0e078008000040181002c0e07ada002000011740181002c0e0780080011d0181002c0e078320020000101007c0b0381e000368000040181002c0e07800b66000258040181002c0e0780080016a0101002c0e0784e00200001006178100381e00019800027010060400b0381e04600009c040181002c0e079318000040181002c1e0c435002000010060400b03938014008
  | 8, 3, 0 => 0x40181002c0e0782a00200009c04018100080e07800800000010060400b0b01e001c00000040181002c050d40070000401810b6c0b0381e00200001006040090381e12c00800000010060400b01c00045c00010060400b038051e0008000040181002c0e07938002000010066401002c0e0c4008000e209c04018100381e00200009c040185e0400b0381e8000040185e0400b0386d00200001006040fe02c1e0d4008000045d4060400b0381e0020000100602c0e078310e8008
  | 8, 3, 1 => 0x40181022c0b0381e002000018430402d02c0e07800800004b70060400b0381e002000010e3018100381e12c00800000010060400b07882001c00010064a01002c0e07800800004428060400b038070020000100649c1002c0e078008000000100602c0e0143a001c00018230400b0381e000128000044d0060400b0383100200049027010060400b0381e8000040183b0400b0381e002000010063f80b0381e0e8008000040181002c0e0793a002000010060400b4e40e078008
  | 8, 3, 2 => 0x10061780b03805001c00012dd0181002c0e078008000040181002c0e3683a002000000040180b0381e0e800700027012920181002c0e07a000010060400b3100e01c008000040181002c0e07985002000010060400b0784e000118000040181002c0e07889002000010060400b0381e3d0008000000180c0400b0381e001c0058c060400b0381e0c800800000010060400b07835001c00000040180b0381e15c007001e0010060400b07800046000010100240b0381e138008
  | 8, 3, 3 => 0x40181002c0e06007002000010060400b0381e43400800004018100381e12c0023a000010060400b0381e65c008000040181007c0e0784b002000010060400b4fc0e07800800000010100381e12c4e001c00010064ec1002c1e0d4008000040181002c1e0c800046000010060400b03807000388000ed010060400b03831002000010d20180b0381e0e8008000040181002c0e19031002000010060400b3940e0140080000438c1002c0e0784e002000000060400b038070c8007
  | 8, 3, 4 => 0x62010060400b0380500200000004018100080e0c4007000040181002c0e37c1e23a000010060400b0381e6040080006c010060400b03807002000780060400b0381e0c800800004018100381e0144b002000010064ec0b0381e0e8008000040181002ce50381e002000010060400e0783100019800004b78060400b0381e0020000100608c1002c0e014008000040428d02c0e0784e00200001006040fe02c0e19000800004a10060400b0381e0020000100602c0e0783a344008
  | 8, 3, 5 => 0x10060400e01400065c000181002c0e078329f800800004b80060400b0381e002000010060405902c0e0c400800004018230400b0381e002000618040181002c0e0c40080000438c060400b0381e0da000010060400e0784b00012800193010060400b0381e00200009c040181002c0e078318000060400b0381e138320020000101002c0e0784e0008e800004018100080e078070020000101007c0b0381e1380080000401810b7c0b0381e002000011480400b0381e138008
  | 8, 3, 6 => 0x40400b0381ea184e002000010060400902c1e000118000040181002c0e01c00046000010060400b0381eb88008000060400b03815078320020000110b0181002c0e014008000000100603c1002c1e001c0033c040181002c0e01c0080002701006040fe02c0e07a0001b0040181002c08078008000040181002c0e01483002000188040181002c0e078008000040181002c0e01c3a002000010060400b07835000448002e1010060400b0381e0020000101002c0e07805138008
  | 8, 3, 7 => 0x40181002c0e1f81e002000010061781002c0e01c008000040181002c0e37c0023a0004c8040181002c0e0780080000401ae40400b0381e002000010e30181002c8707800800004019bd0400b0381e002000010060400b0387e000128000040181002c0e078008d600033c040189c02c0e0780080009601006040020381e002000010060400203870078008000040400b0381e1380004a00000027010060400b038057000040181002c0e01435002000012e30181002c0e078008
  | 8, 3, 8 => 0x10060401e12c00045c000181002c0e07a050c800800027010060400b0383100200000027010060400b0381e7000040181002c0e37c05002000000040181002c0e1b400700000010060400b1f41e001c00010060400b038071cc00800000010060400b03849001c00010e30181002c1e0001180000442c060400b0381e0020003b4040181002c1e0d400800004018100381e0003627a00001006042e502c0e0140080000001006040d00381e001c00010060400b078640d4008
  | 8, 3, 9 => 0x10060400207835001c00010060400b0381e04836800004019ae0400b0381e00200001006040020381e1e0008000043cc060400b0381e00200001006042e502c0e0780080000401810a340b07800046000010064ec100381e000198000040181007c0b03801002000010430407b02c0e07800800004018430400b038050020003b4040180b0381e0e8008000040180b0381e1903a002000188040181002c0e26c008000060400b8c40e07832002000010060400b0381e0f0008
  | 8, 3, 10 => 0x4018103340b0381e002000010060401f02c1e0001180000438c0622c0b0381e00200009c040193b0400b0381e8000000101002c1e13800045c00010065201002c1e000118000060400902c0e0541e002000010060429402c1e000118000040181002c0e01401002000010060400b0396407800800004428060400e0784b002000010060400b038313b0008000a1010060400b0381e002000010060400b038df078008000000101002c0e07889001c00018100240b0381e0c8008
  | 8, 3, 11 => 0x4474060400b03805002000010060400b0780500011800004018103100e0784b00200038c060400b0381e0c8008002e7010060400b0381e002000000cf0181002c0e19000700000258060400b0381e049c0000004018020381e0e800700004018101640b078350020000181002c0e078328c000800004a48060400b038070020000100610c1002c0e078008000040181002c1e0001123a000000040181002c0e480007000960101d0400b0381e002000010060400b0381e002e68
  | 8, 3, 12 => 0x401810008e50381e002000010060400b07800048118000060428d02c0e078320020000100602c0e0783a6fc008000040186b0400b0381e002000ba0040181002c0e0780080000401810b600b0381e002000010060400e0784b000388000040181002c0e0780014a000010060400b03805098008000040185902c0e0783a002000010060400b0380500036800000018100381e12c32001c000100610c102d00e078008000044281002c0e0784e002000010060400b0381e004008
  | 8, 3, 13 => 0x10064ec0b03805001c000181007c0b0381e0c80080006c010060400e0784b0020000100603c1002c0e078008000040181002c0e078260020000001002c0e0784e0c8007000065201002c0e07832002000010060400b0381e00036800000010100080e07807001c00000040181002c0e3b0007000040181002c0e07854002000000040181002c0e36800700004474060400b0381e002000010060400b03807114008000040400b3100e0784e002000010060400e0601e12c008
  | 8, 3, 14 => 0x4018102500b0381e0020000181002c0e078050c8008000040400b038180784e002000010060402202c0e078008000ed010060400e078000660000100608c100080e07800800000010060400b1e81e001c00010060400e07864000198000060400b0381e0c80023a000010060400b038070c400800004018430400b0381e0e200009c040181002c1e0d4008000040400b0381e138000e2000010060400b0381e0017c8000040181002c0e0780056e0000000438c1002c0e078367
  | 8, 3, 15 => 0x40181002c0e1c031002000011630181002c0e078008000060400b0381e0c80004a0000111d018101640b078008000cf010060400e0784b002000012ea0181002c0e07800800004018100381e12c3a002000010060400b0381e002e98000273b4040181002c0e07a00025804018100f80e07800800027010060400b0381e1920001b0040400b0381e13800800004018103f80b03807002000010060400b0381e001c68000270100602c0e0783a00200018804018100080e078008
  | 8, 4, 0 => 0x40185e0400e0784b0020000002701006040020381e7000040400b0381e0e84e00200001006040020381e0d40080025a010060400b0381e002000000060ec1002c0e0780070000442c06040020381e002000000e209c04018100381e700004019210400b0381e0020009cc040180b0381e0e80080000401aec0400b0381e0020000100602c0e3681e0e800800096010060400b038310020003b404018102040e0780080000401810bac0b0381e002000010060400e0784b000118
  | 8, 4, 1 => 0x40181002cc407800046000000040181002c310d4007000040181002c0e07aac00200001006042a402c0e078008000040181002c0e1e031002000010060400b03805138008000040181002eed0381e00200009c04018101640b0381e800000010062700b0381e001c00010060400b0381e001dd8000040400b0381e138000460000110a0181002c1e000118001e0010060400b038050020000181002c0e7a41e0c8008000cf0101002c0e0784e002000000040181002c0e01c007
  | 8, 4, 2 => 0x40181002c1e00038046000bb8040181002c0e078008000040181002c1e01c35002000a94040181002c1e00011800000010060400b0201e001c00000060400b07832000117000040193b0400b03807002000010060400b038050c8008000040181002c0e0c4f4002000258040182402c0e07800800004018430400b0392a002000010066481002c0e078008000041781002c0e0784e002000010060400b0381e10800800004a48060400b039810020000100604002038df078008
  | 8, 4, 3 => 0x40181002c0e07a7e0020000100602c0e078070e8008000044281007c0b0381e002000012ef0181002c0e07800800027010060400e0780006600033c040181002c0e37c008000040181002c1e0d50e002000010060400b0381e13800800096010060400b0b01e002000010060400b0381e2f0008000000100602c0e0c43a001c00010060400b03815014008000060400902c0e0780004a000010060400b03831614008000040181002ce5078780020000100610c100080e078008
  | 8, 4, 4 => 0x447406040eb0381e0020000111d018100080e078008000060400b3100e07832002000012920400b0381e138008000047f0060400b03805002000010060400b3940e0c40080016a010060400b0381e002000258040181002c1e0d4008000040185e0400b0601e00200001006042f002c0e0780080006c010060400b07800046000010060400b0381e14c008000ed010230400b0381e002000010060400b0381e0c800800000128040181002c1e001c00428060400b0381e0c8008
  | 8, 4, 5 => 0x10060400902c0e014008000cf010060400b0780004600078004019480400e078008000040181002da70381e002000010060400b0783a000118000060400b0381e0c8000e2000258040180b0381e0e8008000040181002c0e7dc1e002000000040181002c0e3d0007000040180b038700783a00200001006040020381e000368002f1010060400b0381e0020000ac040181002c0e078008
  | 9, 0, 0 => 0x10060400b03818078008010060400b0381e000388000060400b0381e0c8007010060400b3100e0780080110a0181002c0e078008000040181002c1e000117010060400b0381e000128010060400b0381e014008010060400b0381e0008e8010060401f02c0e078008000040400b0381e138007010065201002c0e078008010060428d02c0e07800800004018100381e12c007010e30181002c0e078008010060400902c0e078008
  | 9, 0, 1 => 0x9c040181002c0e078008010060405902c0e07800800004018100080e0780073b4040181002c0e078008010060400b0381e190008010064ec1002c0e078008000040181002c0e078007000040181002c0e01400701006040fe02c0e078008010060400b0381e0c4008012920181002c0e078008010061781002c0e078008010060400b0381e00011833c040181002c0e078008010060400b0381e0e80081b0040181002c0e078008
  | 9, 0, 2 => 0x100610c1002c0e078008010060400b038df07800800027010060400b0381e7010060400b0381e0d40080110b0181002c0e07800800004018100381e000197188040181002c0e0780080100608c1002c0e078008010060400b3940e078008000040180b0381e0e8007000040181002c1e0d4007010060400b0381e1e0008258040181002c0e078008010060400b03870078008010060400b0381e01c008000040181002c0e0c4007
  | 9, 0, 3 => 0x10060400b03815078008010060400b0381e0c8008010060400b0381e138008780040181002c0e078008000040181002c0e01c007010060400b0381e0003680111d0181002c0e078008
  | 10, 0, 0 => 0x40181002c0e078007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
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
  | 0, 0 => 0xe0001ce40000000db400036f5f801fffc00001ffff80007ffc00007006668000000db60db87fff8000000007fffffffe0000000e0f9e1cf3ff003ffc00000000000000001e1f800007e3c000070000000000000000db87ffffffffffff800000000000
  | 0, 1 => 0xe0f9e1cf3ffe3bffff8d80001c1f3c39e799c771c7f1b00fc00007fe3f3c3f0ff0cff780000000000007ff1dfffe00003f00001fe0fcf0fc3f033f1e000000030300000006db061800000000000003fc00fff000000007000f0e006671dc71fc60
  | 0, 2 => 0xfffc3ffc3f1e0001c003c3801fe007ff871800000000000003338ee38f0000000000000000787e00000000e0001ce40000000db40000001fffe000000000000000000000000383e7873cc0000000000000007f80fff807f801ffe1ff0
  | 0, 3 => 0xff0000000ff0000003fe1c71839cb3359401b6edb56debf003fff800003ffff000000000000e00ccd0000001b6c1b7000001c00000000000000036e00001c1f3c39e60000000000000fc00007f83f00000000000000007000f0e0066001c701c60
  | 0, 4 => 0xffffffffffffffffc7fcccbffffff924f923c0003800000003338ee38fe3000007f80fff807f801ffe0000fc00000000000ffffc00000000001fe0000001fe007ff87fc3fffffff8000000000000000000007ffffffffffffffffffff
  | 0, 5 => 0xf0fc3f003f1e00003803ff40000006db06dc3fffc000000003fc00fff00000000707cf0e79e671dc71e000ffff1ce400000fffffffff6f5c00000000000001b680000003ffff801f870333071e380e3180000000000007fffffffffff
  | 0, 6 => 0xfffffffff00003ffffffff801fffc00000000000000003fffc7c1878c30cc711c701c9ffff8e7200000006da0001b7a03800001980c800d8360236140001ffffffffe000000007ffc71cf8c69994d7fc922495242f000007000000006da0001868
  | 0, 7 => 0xe3f9e7df3ffe3b9e7f9d807e00003fc1f9e1f87e0600000000700000003fc00fff0db87ffffffffffff807fe001ffffffff000000000ffffc0000001fffe01fc001fe01ff8007803ffffc7c1878c33fffffffffff80007f80fff80000000000000
  | 0, 8 => 0xe0f800000cce3b8e3f8d80700000330191e1f86c047e3c7fff8c6fffffffc92ffff242ffff8f830f186000000000000fffffffffffffff003ffc3fe1c71838033340001b6edb56dc0000003f8003fffc00fff000780000f80cfd8000001b6c1b70
  | 0, 9 => 0xfc001cfe0000000ffc00036fe07fe0003ffffe00007fff8003fffc000000000036d000000071c671f2332e57feda493448afc0ffffe01f030f03c0fcc0e00001c1f3c39e7ffffffffffff8e30739666b28036ddb6a00000000000000007fffe0001fff
  | 0, 10 => 0xff01fff00000036d836e038e638373346a00496db2edd40003800787003338ee38f0007fff800000000006dbb6d4000fffffffffffff00db400036f5c00039c800000000000000003ffff8ffffffffffffffff24780007ffcffff9800000000000
  | 0, 11 => 0xff01fff000000000036e00001fff3fffe7ffc77ffffff3ffffffffffffc00710000ffffe007fff0000000001fffe0000000e0f9ffcf3ffe3bfffffd9f801fffc0000001b6800000000fc383e7ff3fff3feff8fff7f0000e7200000787fa0001fff
  | 0, 12 => 0xe001e1c000000000000000001fe0000001fe0000007fc00000000000003fc00fff000071c6000000000006dbb6d4000ffff1ce599aca000000000001ffffc1f3c39e7fffffffff1b00000000000003c3f0fc0cfc7f1c60e7200065006da0015b7a
  | 0, 13 => 0xfc00fffe00000ff0000000001c00039c80000001b680006de80000738666b08030cdb6adbc7fffff80fff807ffffffffff0e000ffe5fff00ffdb7ffc3ff5fffffe03ffe00000000000003fffc03f8003fffc00fff0ff800000000cc000787e1b001f8f
  | 0, 14 => 0xe38ce31a6653500db76da890a000001c00000199c771c7e1a00003fffffffffffffffff00070007e7ef0e79e67dfc71ff7e000000e00000000c3000030d0000001c3031840186618561a3fffc7ff878ffc03ff000f1cf8000707c000006671c0001c6c
  | 0, 15 => 0x3f00001fe0fcfffc3fff3f1ffffe39cb3359401b6edb56de8000003860630b338ee38fc3400000000000007e7fdc71ff8ffc00fffe00000ff0000003fe00001c1f3c39e7980071c07183fffc7006668000000db60db800000070c0c61006198615868
  | 1, 0 => 0xe0f9e1cf3cce3800038d9c00039c800000000000006dc00fff83e078c33338e1c70e3600000000000007ffe00001f8f0000000181800000030c030c00001c1f3c39e60186618561a00fc0000000003c3f0fc0cfc781ffffff0000000001fffffff
  | 1, 1 => 0x3f00001fe0fc00d836023615c71839cb33594000000000003f0000007fffffffff000000071c60e72ccd657f924492a4850000ff01fff00ff0000003fe1f80039c80000001b680006debf003fff800000036d0000dbd01f8000000000000000000000
  | 1, 2 => 0xf0fc38033f1ffffffffffffffffffffff80000000038606308030cdb6ac3400007000ffe007e001ff01fe0ffff1ffe1e3ff331c471c073e000000030300199c771c7e1800000738000000030c0000dbc7fff8e7f0007f807fe001fb7f
  | 1, 3 => 0xe0001c000000000db400036e0000000000000000000000000000038007870033000e380e3000000e00ccd007f801ffe1b70e38c00e1818c200db76dab0d00001c1f00000000000000000071cc739666b2bfc922495dbd0fc6718dccd657f925b6d4485
  | 1, 4 => 0x3fffffffffff00003ffffffe00000003ffffffffffffffffff003ffffffc000000000000000007f80fff80007fe001e00f03f00001fe0fcffffbfffff1e0001c1f3c39e799c771c7f1b00ffc0007ffffffffffffffff8000707cf0e79998e238e0393
  | 1, 5 => 0xffff000000000ff000000000000003e0c3c61999c771c78e4c000383e7873cc030c0000c347e000e7200000006da0001b7a03f00001fe0fcf0fc00003f1e0700000000001e1f86c047e3c71cc0f8e1e718cf1cc71ac7481ff8000fffff80001fffffff
  | 1, 6 => 0xe38c000000000fffbffffc0000000000000001e00000007e038ff07397febf80000000000001f80000ff07e78001f801f80fc0000fffff0000fffffc001e0001fe0000001fff800007ffc00000007f8003fc00fff0fc000007180fff807f801ffe0480
  | 1, 7 => 0xffffff01fff0000ffc003ffe007fffe00001fffe000007ffc071cf8c69994d4036ddb6adbd71c60e7200000006dbb6d5b7affff000000000000000003fffffffc7fcccbffffff924f923c0003800787003ff8effffe3000000000000007e7fc0001f8f
  | 1, 8 => 0xe38c1ce40000000db400036f407e00003fc1f80000000000000ffc0007fffffffff0000ffffffffffffffffe671dc71fc6cffff1f061e30c001c400007260000000300181e1f860047e3f8e30739666b28036d0000dbd0000000000000006c00001b0a
  | 1, 9 => 0xffff1ce599acafffffffff6f5f801fffc00001ffff924afffc0fc00007f83f3f3feff8ffc7f1c60e72c0c61006dbb6d5b7a1c73e31bfffffff248925490a07e00003fc1f9fff87ffe7fff81cc7391994d4036d2495dbd01c00000cc064787e00001f8f
  | 1, 10 => 0xe38c1ce599aca00db70c2b6f407e00003fc1f981c070067033f03ffff807c0c000d036203800000e000000000001b6c1b70e3ff1ce5fffff00db7ffff6f5fffffffc001ffffff8007fffff00003f80000003ff000000781ff8000ffffff87e1fffff8f
  | 1, 11 => 0xfffffffffffff00db76dab6f5fffe000000001ffffffff800071cf8fef9f7dfff9ee79fe768000700c30218e6104410a404ffff1f061e30c001846180625fffe39ff335fe01ffedb7edfc000003e6063cc038ec30fc3670000e00ccd00006dbb6c1b70
  | 1, 12 => 0xffff00060000cffffffffc0060001fe33ffe63fe417ffaffd38e33f3f7e7bef33effbeffbf7fff8e72ccd657fffffffe000fffffffffffffffffc0003ffe07e00003fc1f9fffffffffffc0003ffe7fffcf338ee38fe360000707cffff9e671dffffc6c
  | 1, 13 => 0xe0f9e1cf3cce3b8e3fffe0001c1f3c39e781c070067033fffffff800003fffffffffff80007180332807f800492048000000001e00f0f0fc38033f1e0001c1f3c39e7fffffffff1b00000038606308036ddb6adbd7fff8f8300000198e238e0393
  | 1, 14 => 0x3f00001ffffcf0fc3fff3f1e00000003fc001e1f87e007e3c0fcc0007f97f7c3f0fc9dfc78e00718d000007f9240000485fffffffe00000ffffc0003ffe0001fff3fffe6000000007ff001c38c01994d3fc902494242f0000070c0c61006db8615868
  | 1, 15 => 0xffff00fe000ff00db40028015c7f839cbff5fde1feffb77fff8e33ff97fff2bfc00fff0ff800000e72ccd65006dbb6d5b7ae38c1ce599a0000db76dab6f5c71801c30318401b6edb500000ffc0007fffffc3f0fc0cfc7fffffffffffff800000000000
  | 2, 0 => 0xfc00000000000ffffffffc00007ffc1f3fffff99c77ffff1b000000007873cc0000e38f00001ff8e00fffff80001ffffb70ffff00fe000ff00ffffffc01ff81ffffc03e061e0781f980000003ffe7ffc03ff8efff0ffe71c60e72fffe5006dbfff5b7a
  | 2, 1 => 0xffff000000000ffffffffc90a00003e003c60066000e380e43fffc03ffffffc03ffffff00780000e00fff8000001ffe1b70ff8cffff99acafffff6dabffff801ffffffe01fffffff87ffffffc03860630bffffffffc347ffffffffffffffffe0000000
  | 2, 2 => 0xffff000000000fffffffc0001f80039c800001ffff80007ffffffc73fe66bfc036ddb6adbd7e07ffff00f8180000000000003f00001fe0fc000036003601fffffffffc1f8000000000000000383e0003cf338e000fe367e01ffff00280ffffe0123fff
  | 2, 3 => 0xffff00fe000ffffffc927c91e38e7c634cca6bffff924f923ff003ffff873cfffffe38fffff1c60e70ccd61006dbb6d5b780000ff01fff00ff0038e03fe007e00003fc1f9fffffe067ffc0e00700666b200360db68dbd00000e72ccd6500001b6c1b7a
  | 2, 4 => 0xfffffffffff003ffc3fffc71839cb3359400006db000038000739666800036ddb60dbd00007f80fff807fffffffffff1c00e31a60431ff248821490bf801fffc000001e07800001c00003ffe000003ff8e0000ffe70000e72c0c61006db8615b7a
  | 2, 5 => 0xe3fbe7df7cce3b8e3f9da07e00000001f9e1f800067e3fffffffffffffffc000000ff800000e00ccd00006dbb6d5b7afc0ffffe01f030300401c00e1c71839cb3359400006db06dc000007006668000000db6000071c67f80fff807fedbfff5ff0
  | 2, 6 => 0xffff00fffffff00ffc003c01e0001c1f3c39e7984110429010000070000000003600000dbd7e39ffff3329affffe492bffffc0ffffe01f030f03c00000e1c71839cb33595fffffffffffc0000000000000036ddb6adbd7e007fff000007ffe00001fff
  | 2, 7 => 0xff01fff00f0003f003f00071838033359400006db56dc00003fc07fffcffc00ffffff80000707cf0e79e67dff7dff7ee38cffe5fffcaffdb7ffebff438e606040c2086608020802078e3383e7873cf33effbefe367ffffffffffff80001b6c1b70
  | 2, 8 => 0xffff1ce5ffafe00db76dab6f5ff1839ff3359401ffedb56dfffe33fff800003ffffdb6affffe007fff000007fffe0001fff0000e0f9e1cf3fffff8e3fffe000000000000001ff8007803ffffc7397febf8000000000007fff8f830f186180e03800383
  | 2, 9 => 0x1c73e3fe665ffff248925491fc70039cb3359001b6edb46de871cf8c69994d7fc0024902407fff8e72ccd65007ffb6dfb7a1c73e30066500ff248925490000e60000cca6a0000124a80000fc00007f83f3c3fdff6efff81f87f80ffffe7ffe1fff9fff
  | 2, 10 => 0xe30000000ff0000000901f81ffffc000001e0781f981c3f003fff80700c3c0f03830387ffff1ff332ff807fe001e48f0000fffffffffff2489257ffe0001c1f3c39e799c77ffff1b00e007006603200360d808dbd00007000f0e007f801ffe0000
  | 2, 11 => 0xe0f9e1cf3ffe3bffffff9c71839cb3359401ffedb7edfffffc7f9e7ef38036ddb6adbd7ffffffffffffff924492a4851c73e31a66535000000000001ff19ffff33595ffff80007ffc0003ffffffffc00000000fff80007f80fffffff801ffe1ff0
  | 2, 12 => 0xff248925490bf801fffc00001ffff80006debf003fc0000003ffff0000ffff1c67ff2fffe5006dbb6d5b7afc00fffffffffffffc0003ffe0001fffc00000000000007fff8000739666b08036ddb6adbd00000e00ccd00000000000000
  | 2, 13 => 0xff01fe000ff003ffc3fe1c00039cb0300001b6e1806de80ffc000078c3000001c700000000718d3329aff924492a48503ff0001fffff00003fffc001fffe0003fffffffffffff80000ffc0000000000000ffff0000000707ff0e7fe671dc71fc6f
  | 2, 14 => 0xffff1cfffffff00fffffff6fe00000003c01e1e1f800007e3ff003fffe0630bffffc30affffe007fff000007ffffc71ffff0000ff01fff00ff24bffd7fea07f80003ff5fde1f87fb77e3c0ff00007febf80000ff6e0007e007fff000007fffe0001f8f
  | 2, 15 => 0xfc00fffe00000ffffc00038d9fffffffc00001ffffffff80038e3c739667f2c036ddbfbdbd00000000000000000000000000000fff800000ffff80003ffe3fffc634fce7bfe491e7a92178e30739000000036ddb6a00000007000ffe007f801ffe1fe0
  | 3, 0 => 0x331c471c0727ffffc634cca6bffffffff921471cc000000003fc92249500000007ffffffff800000001b7a1c73ff1e7e73dff2489254f2e07fe0003ffffe00006db500038e00739660320036dd808dbd71c60ff3cfde7006dbb6d5bfb
  | 3, 1 => 0xffff000000000ffe3bfffc00007e00003fc1f801b000006c2b8e30739666b28036dd808dbd71c60e72ccd65006dbb6d5b7affffe31e6653dff3cc925490fc71839cb3359401b6edb561a00003fc07ffc033000fbe0fb870000e72c0c61006da0001b7a
  | 3, 2 => 0x1fff0000003ffc0001c71839cb3359401b680000003f0038ff800003ffff000024781f80000ff07e7fffffffff8ffc00fffe00000ffffffffffffc718000000001ffb6fffd000001c00001980d3c3f02404fc78e39ff8dfff9aff925ffebff5
  | 3, 3 => 0xe000ffe400000ffdb40003ff40001fe03ffe01fe006db07fc0000000000000000000000fff8000707cf0e79800000001c6cfc00fffe00000ffffc0003fe00001c1f3c39e799fff1c7f1bf8e3073f666bec03efdb6fdbf01ffff80fffffff801ffffff0
  | 3, 4 => 0xffffe0ffe1cffccfff8e3f8de000039c33358400006db06dc38ffc739666bfc036ddb6fdbd7e007fff00f800781e07e0070fc0ffffe01f030f0000fc00e00001fe03ffe01ffc77fffffc00ffc0007ffffc0000fff000071c60e72ccd65006dbffffb7a
  | 3, 5 => 0xffff1f061e30c331c40000727f800000000001ffff80007e3ffffc000000003ffffdb6a0007fffff80000007ffffffffff00000e00000000ff003ffc38c038e7c63400001fe49124a9217fffc03f8003fc03ff000ffff80000e00ccd00000000001b70
  | 3, 6 => 0xe000fcfc00000ccfbc0003efdffffffffffffffe007ff800038000739666800036d0000dbd7e007f80000007fffe0001ff0ffff1f061e30c3300071c072007e00003ffff800007ffe00000fc00007f83f3fff0fc0cfc781ff8000fffffff925fffe485
  | 3, 7 => 0xf8000f300e38003c019fffe01f0001e601ff800780300000000000003ffff0000ffffe007fff000007ffffffe1fffffff1c0199a00fffffffff6e0000000000000000006db00003ffff8c69994d7fc922495242ffff800000000007fe001e000
  | 3, 8 => 0xffff00fe000ffffffffffffffffffc1f3c39e60000000000000003f3e7e7bcf338efbeffbe7fffffffccd650000000000000000ff01fff00ff00000000000001fe37ffe6bfe007ff87fd40e00738666b28036cdb6adbd7e007fffffff9800000000000
  | 3, 9 => 0xe38c1ce599aca00db76d836f407e00003fc1f9e7f8fe3e7e7ff003fff800003ffff000ffff80007e00fcf007f801ffe1f70ff8f1cff99acb00dbf6daf6f407e00003fc1f9e1fffe07fe3f8e3000000000333effbef00001ff8000ff07ff87e1f81ff8f
  | 3, 10 => 0xfc00e0f800000ffffc0003fdfc719ffcbfff940000000000038000739000000036ddb6adbd0e39f18d3329aff925fffe485fc00fffe00000ffdb40003ff5fffe01c80019401ff8007802b8e30739666b28036ddb6adbd00000000ff07e787e00001f8f
  | 3, 11 => 0xff01fff00000036d8000007e00003fc1f9fff97e4efe3c0ffc0007ffffc000000000007e007fff00000667de0001f7e03f00001ffffff0fc3f033f1ff801c1f000001ffff800071b0000383e7873cc0000c300c307e007fff000007fffe0001fff
  | 3, 12 => 0xffff1f001e300331c471c0721c71838000000001b6edb56dc3fffffc07ffff00000000000001ff8000fffff800000000000e3801ce5998ca00db76c2b6f5c001ffc800001fffe80007ffc0fc0000000003fff0fffc0007fff8000ff07e7fffffffff8f
  | 3, 13 => 0xe38c1ce599aca00d836da36f407e1fe03ffff8000000000003f003fff8000000000000000000007ffffffff800000001ff0038c000199aca000036da8001c7fe39cbffffe01b6edb56deb8e33ffffffffc036ddb6afff80000e72ccd65000000001b7a
  | 3, 14 => 0xff8cffff99aca00db76dab6f5f81ffffc03e06180701c18183fffc000000003fffffc0c00071c60e00ccd64006dbb6d5b7a1fffe31a665ffff248927c90a38ffc634cfe6ffe4913fb9217fffc0018000300071000000180007f80fff807f801ffe1c60
  | 3, 15 => 0xe0f800000fcff80003fde0001fe0000001fe007ff800000fc0000000003fffeffff0007e007fffccd007ffffb6c1ffffc0ffffe01f030003c000c0e00000380000001e1f800007ffff003ffffffc03fc00fff0ff800000e00ccd007f801ffe0000
  | 4, 0 => 0x1c01980000000360036e007fe0000001fe000000078003ffffffffffffc00000000fff80007ffffffff800000000000e3ff1ce599aca00db7ffff6f407fe0003fc1f9e1f87ffffe3ff03ffff80000fffff0003fff8000707cf0e79e671df7dfc6c
  | 4, 1 => 0xe0f9e1cf3ffe7b9e7f9dbc71839cbf3df601b6fdf7ede871cf8c69994d7fc922495ffff1c6007000000006dbb6d58680000e31866531ff2089254909c719fffbffff7fff7fffffffbf003fff800003338e0000e3670000e7200000006db8615b7a
  | 4, 2 => 0xff01fff00ff003f003fe1c71839cb3359401866db56de0000383e7873cf3f8fe3ffe3e7ffffffffffff807fe001e00f03f0000000000fcffbfe3c001fffe01fc001fe00000000000000038c69994d400000000242ffff800000000667dff7de000
  | 4, 3 => 0xffff000000000fffff8e3c001c71800030300001b6edb561800003ffe7fffcffc00fff0ff800000000000007f801ffe1ff0fc00fffe000000000000036e00001fe03ffe01fe007fffffc0000383e7873cc0000e38f0007fff8000000007fffffffe00f
  | 4, 4 => 0xffff000000000f0ff7fdb8001fffe000000001ffb6fffd00038003f3f000003f3ff0000fff81f80000ff07e000000001f8f1c73fffffffffff2489257ffe0001c1f3c39e601c7000780338e307006668000000db60db801f80000ff07e7f801ffe0000
  | 4, 5 => 0xffff000000000fffc3fff0001c71839cbffffe01b6edb56debfe30739666b28036ddb6adbd0000707cf0e79fff1dc71fc6c0000000181800ff003ffc30c1fffffe03ffe01ffffffff80000003fc07ffc03fc00fff0ffff1c60e72ccd65006dbb6d5b0a
  | 4, 6 => 0x1fffe31bfffff0f00bfffc00007e00003fc1f999c771c78003fffc0007f83f00000000000001f80000ff07e781204808485fc001ce400000ffffc00036f5c00039cb3359401b680006de80003fffffffff338ee38ffff8000707cf0e79800000001c6c
  | 4, 7 => 0xffffe0f9ffcff000000000001fffe39cf3359c01beedb56dec0fc00007f83f3c3f0fc0cfc7fe007fff000007ff1c0001ffc0000ff0199a00ff003ffc3fe007e00003fc1f9e1f87e067ffc71cf8c69994d7fc92249500070000e7200000006dbb6c1b7a
  | 4, 8 => 0xe38c1ce599aca0000000036e00000380303000000061806dc3ffffffffffc000000000000001f80000ff07e787e1fed9f8f1c73e01860431ff2489254809fffe01fc001fe01ff8000003c000383e7fffff338ee38fe367ffffffffffff806dbb6d4000
  | 4, 9 => 0xffff00fe0000000ffc003c01e0001fe03ffe01980071c071800003fc07ffc03fc00fff0db800007ff0fffe17fe19fff5ff8fc00fffffff00ffffc0003ffffffe38083041066388e380c480fc3ffe7ffffc0000000000001f80000ff07e007e0001800f
  | 4, 10 => 0x3f00001fe0fcf0fc3fffff1fffffc003c3801fffffffff1838e30700666800036ddb6a0007fff8f830f186198e238e0000ffffff01fff00ff003ffc3fe00001fe03ffe01fe007ff87fc00000700666800030cdb6adb871c60e72ccd65006dbb6d5b70
  | 4, 11 => 0xe38c1ce599acaffdb7ffeb6f400003e0c3c618000000000e4c0003fc0787003fc00fff0ff800000000000006671dc71fc6ce0001ce599a00000036d836e038e7c634cca6bffffffffffff8e30739666b28036ddb6afff8e38718d3301a7f9244808485
  | 4, 12 => 0x3fffc001fffe01ffffffe0007ffff80000003fc07ffc03c000ff60ff80000007f0007f80000000000fffff000000000000036d8000007fe0003ffffe01ffffff803ff1ff8ff9994dffc9f249724280000e70c0c61006198615b78
  | 4, 13 => 0x3ff0001fffff00003fffc001fffe01fc001fe01ff80078003fe33fffe66b280000000000001f80000ff07e00000000000003f00001fe0fc00003f03000007e00003fc1f9f9ff7fc7ffbff003fff800003c3f00000fc780000e00ffd007f801ffe1ff0
  | 4, 14 => 0xff07fff0cff003ffc3fe7c71801c33319401b6edb56da871cc0068000d40092000500280007f80fff807f801ffe1f80ffff00fe000ffffffffffc01fffffffffc39e6000000000003f003fff800003c3fd0000ffff1c60e72cc064006dbb6d5b7a
  | 4, 15 => 0xe38c1cff99aff00db76dab6fe0001fe03ffe00000000007fc38e30039000328036d000a00500007ffffffff807fe001ffff03ff0001ffffffffffffffffe0000000000001fffffffffffff033fff8068083c0f036203801f80000ffe7ff87e1ff1ff8f
  | 5, 0 => 0x1ce199a0000c336d836f1ffffffffffffe00007fff8003fffc000000003fffffffffff80000000000007fffffffe000e3ff1ce59fbce00db77deb6f400000003ffffe00000000000071cf8c69994d7fc9200002428e00718d332807f9244920485
  | 5, 1 => 0x3f0fff9fffffffffbfffffffc71839cb3359599f7fdf7edebfffffffffffffc3f0fc0cfc7fe007ffff0e79ffffe0001fffe38cfcfdf9efb00db76dab6f5c71839cb335940186618561a38e33ff9666b2bff6ddb6affd01ff8000ff1fe787e1f8f9f8f
  | 5, 2 => 0xfffe01f030000000000e1c7f80003fc1f9e1feffb77e3ff003fffffffcffffffffffff81f8707cffe7ff87e1f819f8ffffffcfdf9efbfffffffffefdffe1fffffc1f9fffffe067ffffffffffffffff338ee38f00071f80e72ff07e787fbf819fff
  | 5, 3 => 0xfffffffffffffccfbfefbfefdf801c1f3c39e7fffff1c7f1b3f003ffff873cf338ee38fe367fff800000000198e238e0000ffffe0f9e1cf3cce3b8e3f8d9f81e01fc000060007800180000fc00387fe3fbc3fcff0eff7ffff807fff07ff87fff81ff8f
  | 5, 4 => 0x38000e1998ca00db36c2b6d5c719f9fb3359599f7edb57dfbffff83e7873cfffffffff0000ff9f18dff2fefffe5f93bf8f0000fff9e1cf3ffe3b8e3fff9ff19fffffff95fffffffd7ffc0003fc0000000000000000007fffffffffffffffffb6d5fff
  | 5, 5 => 0xfffffff9ffff3fffffffffff9c71838083041000308c300c4bfffffc07ffff3ffffffffffffe000f8300000198e20000393fc00ffffe1cf3000000000000001e000003e06000001f9800000000000000003c0f03f303801f8707cff07e7e7fdf819fef
  | 5, 6 => 0xfffffffffffffffffffffff1ffffffffffffffffffffffffc0700f8c68014043c02009100000000000000007f8000000000e3fcfcfdffefffcfffffbfffe07e1fe03fc1f9fff87e067ffffffffffffffffc3fdff6efffffff8000ff07e787e1f819f8f
  | 5, 7 => 0xe38c0001980c800db76dab615fffe000000001e1f87e0600000003f007e78033000fbe0fb87ffffffff0e79ffffffffffffffffffff99acafffffffffffff81e3e0c00600060080380043fe30739666b2bffffdb6adbd00007f80ff0007f801f801ff0
  | 5, 8 => 0xffff1ce5ffafefffffffffffffffffffffffffffb6fffd7febfffffffffffff338e0000e3671fe000000000787fbfedc000e38cfcfdf9efb000000000001ffe1ffffff9ffffffffc7fffffe30000000003ffffdb6a00071c6000000000000000000000
  | 5, 9 => 0xffffffffffffffffffffff6f5ffffffffffffffffff1c7fffc0003fc0666803fc00db60ff87e000000000007ffffc71e000ffffffffffffffcffbfe3ffde07e1c003ff9f9f9f87fc67fbfffffff97fff2bffffffffffd7fff8000000006671dc71e000
  | 5, 10 => 0xfffffffffffffcc0038e038c1ffe1ffffffff9fffffffe7ffc00007007fe803c000ff60ff87fffffffffffffff1dffffffcfffffffffff00ffffffffffffffe0000000001fffffe0600038e33f397e7b2b336dfbeafbd7ffe7fffffd7f7fffffeddfff
  | 5, 11 => 0xe3fc1ce5ffafef0fc3f033f1ff801ffffc3801fffff1c07fffffffffffffffffffffc0cffffe007f80fff807ffffffe1ff003f0ff01ffffcf0fc3f033f1fffffffffffffe0186618561a3f0000000000000000000000001f87fffffffff87e1f819fff
  | 5, 12 => 0xffffe0f9ffcffffffffffffde07e1c1f3ff9fe0000000000000fc07007febf3c3f0ff6cfffffffffffffffffffe1fff9ffffc00000000000fffffffc0001c71839cb3359401b06c046c2bffffffffffffffffffffffffffc67ffffcf7dffffff7dffff
  | 5, 13 => 0xffffffffffffffffffffc3ffffffffffffc1f9ffffffffffff8e33f3f7e7bef338ee38fe3671fe7ff2fffff7fffbfffdffffff0fffffe0fcf0fc3f033f1fffe00003fc1f9fffffe067e3fffc3fffff83f0000000000007ffff07c000007ffffffffc6c
  | 5, 14 => 0x3fffffffffffffffffffffe3600007f80f0e007f801c701ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe2003ce48884855db524836f5fc81fffd550b9ffffa4907ffe0420f106668015525db60db87fffc948aabd1ffffffffe930b5bff6f9f5ff3ffebfffffaf89480925d540b9e1f824007e3e0000f1022200155254920db87ffffffffffffd55b56dbf6cf
  | 0, 1 => 0xb5bff6f9f5ff3ffebfffffaf8492bc9f3c39e799c771c7f1b12fc1b5bffe3f3d3f4ff0cff7dadfc948aabd1fff5ffffe9304bf0492ffe0fcf0fc3f033f1f0210688323400aa92edb065c244aa480555c03fd25fff0498124af268f0e51e671dc71fc60
  | 0, 2 => 0xdb6adb2fff75cfffd7ffc3f7f2255ec83ebe01fe92fff875c0925602450528f338ee38f410252024975502e787e09001f8fe2003ce48884855db524836f5ffff2522aaf47556d5b6f8000925793e7873ce228aa28fa2648957fa0fff807fa4bffe1ff0
  | 0, 3 => 0x9000ff40aa800ff4952483fe1c71879cb33594abb6edb56debf903fffaaa173ffff4920fffc8955f20eef807fa4bffe1b70912abe41ddf00ff497ffc36e16b7fedf3ebfe755455b6fd1312fc124bff83f282d0b40cb4780007220f0e0066209c701c60
  | 0, 4 => 0x554952481260fdef877cccbff556d124f923c925793478728f338ee38fe3048957fa0fff807fa4bffe1ff0fe40929000000ffffd24812612255fe83ffe01fe92fff87fc3ffffffffffffeaadab6dfb67800036b75542e2aa4a9241fff
  | 0, 5 => 0x4b60492ffe05cf0fc3f003f1f2255fe83ffe01fe92fff87fc3fffe4a4555e8fffffffff498124af27cf0e79e671dc71fc6cffffbef5ddfebfffffffff6f5c400210000000abb6a49024c12903911f870333154e380e31a52024975502e7afea9241fbf
  | 0, 6 => 0x6d6eaa85c000000002d9ffc81fffd550b9556d00005b3f6da86c1878c30cc711c701c9ffffdf7aeeff5fffffffffb7a4bc0492fba0dcf0fc36023f1e0000dadd550b8000000005b3c71cf0c69994d6a8922495242f1001a70404202aeda9241978
  | 0, 7 => 0x34b7e7f9e7df3eee3b9e7f9d897e0925ffc1f9e1f87e067e3e44aaf90777c03fd25fff0db8376ab6ff5547f805b4001f6cfffff9291557a3ffffffffd260ddaa017c001fe016d0007803f6da86c1878c31dd755d705d9c8957fa0fff80550016da16c0
  | 0, 8 => 0x2495e4f9e1cf3cce3b8e3f8d89780925f741b9e1f86c047e3c77ff0c6dddedea892b6df242edb50d830f186110a028a0283fffffffffffffffffffffffffc718798333504abb6edb56dc244aa48bd55d73fd25fff049fc8951fa0cfd803ba4bbee1bf0
  | 0, 9 => 0xee403cfe8885c55ffd24836fe037e0002aaf4600005b6f8003fffe4a4555e8fffffffff498395361d2332e555490493448ab40fb6d001f030f03c0fcc0e0492bc9f3c39e7bbd7f5d7f5f38e30f39666b29576ddb6adbd252024975502e7afea9241fbf
  | 0, 10 => 0x912aff41fff00ff497ffc3fe11ab278b73346aaadbedb2edd4925793478728f338ee38fe307fffc948aabd1ffffffffe930fffffffffffffffffffffffffc40079c911090012400004929ffff0efdddffeaadab6df247dadffffcffff9d55156dbf6cc
  | 0, 11 => 0x912aff41fff00ff497ffc3fe16b7ffff3fffe7ffd7fffffff12901b5baaa17000500000b67ff207fff5542e555b400016cfb5bffff9ffff3ffebfffffff9fc81fffd550b9ffffa4907ffdbfd7b7ffff3fff3feff8fff7f5203ef75542e7affa9241fff
  | 0, 12 => 0x2495e4d1e1ca388a2a8a3e8812255fe83ffe01fe92fff87fc2d6fe4a4555e8fffafffff49871c60840889412aedbb6d4930ffffbef5ddfebaab6adb7e495ffffedf3ebfe7fffffffff5f1290124baa8173c3f04800fc7f1421e72444652aeda9255b7a
  | 0, 13 => 0xfe40fffeaa85cffffd2483fffd480fbdd550b9ebfea4907ffe8630f38666b09572ddb6adbc7fffffe8fffd1fffffffffff0f32affe5fff48ffdb7ffc3ff5ffffffa3fff47556d5b6fdb01bb5402f8003fd57ff492f49fa5a02497dd02e787e1b001f8f
  | 0, 14 => 0xe38c518b3329655db76da9b6a492b49e3839c799c771c7e1a00001b5baaa17155254920ffff34afe7ef4e7deefdfd75ff7e200024e08084044c3104030d0492b49e3839c799c771c7e1a1bb5426f8283fc02da000f1479200727c504286671c8201c6c
  | 0, 15 => 0xdbfadb2fff7fcfffd7fff3f7fffff7debbbfd7ffffffffede8925693c70738f338ee38fc34376ae4dff5a7ffe7fdd71ffaffe40fffeaa85cffffd2483ffe492bc9f3c39e799c771c7f1b3fffefb4777e8fffffffffdb810421270c0c61226198615868
  | 1, 0 => 0x2495e4f9e1cf3cce3b8e3f8d9c40079c911090abb6a4906de894ab93e2d2d43338e5550e366d206d975502e7ffea9241fbf0000244181800444130c030c0492bc9f3c39e799c771c7f1b12fc124bff83f3c3f0fc0cfc780dfb6b7fffff800016dbf6cf
  | 1, 1 => 0x4bf0492ffe0fcf0fc3f033f1fc71879cb3359401244925492bf9024a4000003ffff492049871c61e72ccd6500491249524a912aff41fff00ff497ffc3fe1fc817de911091ffffa4906debf903fffaaa173ffff4920fffa5f82497ff07e505a1681968f
  | 1, 2 => 0x4ad0492fea0fcf0fc3a033f1fffffffffffffffffffffffffe8630d38646b09572ddb6acbc009076a0ffe007e249ff01fe0db6a1b2e1e35c331c471c073e492b49a38394799c771c7e1828000f38222101572d4920dbc776a9e7f4447faaffe925fb7f
  | 1, 3 => 0xe2003cc08880055db524836e09480925d540b9416800005a3c925793478728f338ee38fe3048955f20eef807fa4bffe1b70e38c34e191ac255db76dab2f0492bc9f3c39e711455147d13071ceb9d3335a6a89224959250ee6618d9994b551252494485
  | 1, 4 => 0x1bf6d6ffffff00002db7ed9e0000000000000aa92a49024c3fdabffffffd72aadab6d0b67c8957fa0fff80550016da16c0ffffdbbfff7ffffffffffff7f6b7fedf3ebfe7ddc77beff1b006fc000555e8d5525ffff498124af27cf0e79ccd57555f55c
  | 1, 5 => 0xffff9291557a3ffffffffd260492b132e9695f99c771c7aa8c925793e7873cf338ee38fe367f207fff5542e7fffe9241fff4bf0492ffe0fcf0fc3f033f1e9780925f741b9e1f86c047e3ce3989f8e1e7199b1cc71ac7480df8000aabd1800016dbe000
  | 1, 6 => 0xf7bf9291557a3fffbffffd2609480925d540b9e1f824007e3faff1f7bffebfa82d8b64eb67a5f82497ff07e787e1f819f8f6f6a00bf5575c00b6adb4001fb481fedd550b9fffaa4907ffe44ab6c07fdc03fd25fff0fd808956180bbb80550016da0480
  | 1, 7 => 0x6ed56dd0aa8a300b68003ed81212bfe8155147fe92a497ffc071cf0c69994d7fdb76db56daf1c61e72ccd652aedbb6d5b7affff9291557a3aab6adb7c000ddaa837c441fe016d0007923ed6ffdb47d7e8fffafffffeb8372064df5502e7e7fc9201faf
  | 1, 8 => 0xe38c3ce599aca55db76dab6f5b7f5b65ffeff955685b6e5a3c06fc000555e8d5525ffff4987fffffffffffff77bdefbfeef4a4009060a00c0014000005069580925f541b9e1f864047e3f8e30f39666b29576ddb6adbd252024975502e787e09001f8f
  | 1, 9 => 0xffffbef5ddfebfffffffff6f5fc81fffd550b9ffffa4907ffdbfd726fffd3fff3feff8ffd7f1c61e72ccd652aedbb6d5b7a1c73c31a66535aa248925490a97e0925ffc1f9ebfafe967eff88ccf393335a5576d6db5dbd25e02497dd06e787e1b011f8f
  | 1, 10 => 0xe38c3ce599aca55db76dab6f497e0925ffc1f9c1e87a067a3ed03edb4007c0c3c0f03f303840841e20ccd002aa4bb6c1b70e3bf3ce5ddfeb55db7ffff6f5fdabfffd551ffffffa497fffdb90002f80017002da0000007a5ffa497ffbfff87e1fdbff8f
  | 1, 11 => 0xfffffffffffffffffffffffffffff2522aaf47ffffffffa4c0f3df9fef9f7dfbb9ee79fe768208e00c30218c4104410a404db6a1b061e30c331c471c0727dfba79ff335feabffedb7edfc925493e6063cd138ec30fc3671841e60ccd002aedbb6c1b70
  | 1, 12 => 0xffff9297557afffffffffd2672a77feb3ffe63fed3fffaffd39e77f3f7e7bef77effbeffbf7fffdf7aeeff5fffffffffb7affffffffffffffffffffffffe97e0925ffc1f9ebfafe967efed6ffffe7fffcfbb8ef7dff7612dff27cfaff9e671defbfc6c
  | 1, 13 => 0x2495e4f9e1cf3cce3b8e3f8d8492bc9f3c39e791c57147f133ffffffffffffffffffffffff88116180332805500049204804ad0492fea0fcf0fc3a033f1e492bc9f3c39e7bbd7f5d7f5f08210938606309572dcb2acbc6db50d830f186198e238e0393
  | 1, 14 => 0x4bfa492fff7fcf0fc3fb73f1e96c0925ffc0b9e1f87e007e3d2fcd24bff97f7c3f0fc9dfc78e20618d1100a551240000485ffffffffffffffffffffffffe0000dad1550a0000000005b3061cb0c29994d2a8902494242f1421a70c0c612aedb9655978
  | 1, 15 => 0x6ed500be000ff00b68003c01fd7f8fbdfff5fdebfeffb77fffcebbff97fff2bff6dfffaffd00001632444242aa4a9241b7ae38c3ce599aca55db76dab6f5c71869c323584abb6edb565e12ffd24bffdfffc3f0fedffc7fffffffffffffd55b56dbf6cf
  | 2, 0 => 0xffff9291557a3ffffffffd2604b7fc9f3ebfe799c77beff1b0025400050528c0000a28f00040df9e20eefd1aaa4bffffb706ed500be000ff00b68003c01f681f6da003e061e0781f981c2d4abffe7ffd43ffaffff0ffe71d71e72eefe52aedbfff5b7a
  | 2, 1 => 0xffff9291557a3ffffffffd261225436003c60066108e380e41bffc02fd55ffc02dab6df007c0951e20eef802aa4bffe1b70ffccffffbbadefffff6dabffffed5ffffffeb9fffffff87ffffffedbc757f8fffffffffcbc7ffffffffffffffffffffffff
  | 2, 2 => 0xffff9291557a3ffffffffd261fc81fffd550b9ffffa4907fffbf74f3fe66bfd57ffdb6fdbfda07db6800f818501405a60404bf0492ffe0fcf0fc3f033f1ffffffffffffff556d5b6fdb3c925793e2823cf338e410fe367f21ffff556aeffffe9363fff
  | 2, 3 => 0x6ed500be000ff00b68003c01e38e78634cca6b5449124a9217fb57ffffaf3ffffffebafffff1c61e70ccd612aedbb6d5b78912aff41fff00ff497ffc3fe097e0925ffc1f9ebfafe967eff0e20f19666b215765db68dbd40841e32ccd242aa4bb6c1b7a
  | 2, 4 => 0x912aff6ffff5cff497ffc3fffc71879cb33594abb6edb56deb8c20f39666921576ddb60dbd48957fa0fff807fa4bffe1ff01c51c31a62435aa248821490b68016da0010001e07809001c2d003ffe2aa143ffaf4920ffe71421e72c4c652aedb9655b7a
  | 2, 5 => 0x2495e5fbe3cf7cce3b8e3f9da95a0925d541f9e1f824067e3fffffffffffffffffffffffffc0841e20ccd002aa4bb6c1b70900a364000b000300401c00a1c71879cb33594abb6edb56dea0420f106668015525db60db879d77fe0fffc17fedbfff5ff0
  | 2, 6 => 0x6ed500be000ff00b68003c01e492bc9f3c39e711455147d1330800f1922212157654920dbd7f39ffff776beffffedb6bfffb40fb6d001f030f03c0fcc0e1c71879cb33594abb6edb56de80000000000001552549204987f207fff5542e7fffe9241fff
  | 2, 7 => 0x912aff41fff00fa483fb43f810318788333504aa92edb56dc246fffd07ffe8ffd25ffffff8124af27cf0e79eef5fd75fd7cf3aeffe5fffcaffdb7ffebff430c406040c2084408020802079e77d3e7c7bcf77effbefebe7ffffffffffffffffffffffff
  | 2, 8 => 0xfffffffffffffffffffffffffdf9879ff335bcabffedb56dffff33fffeeeb7bffffdb6afffffb57ffffffae7ffffffe1fff2495e4f9e1cf3ddebfaebfaf80000000000000000000000003ffffffffffffeaadab6dfb67edb50d830f186190e038a0383
  | 2, 9 => 0x1c73c33e6657daa248925491fc71079cb33590abb6edb46de871cf0c69994d6a8922495242f7ee9e7accd75aafffb6dfb7a1c73c31066521aa24892549000066000088a420000124a80012fc124bff83f3d7f5fd2cfdfedfd7fb7ffffe7ffebfff9fff
  | 2, 10 => 0x1000c30022000aa0000000901681f6da003e061e0781f981c2d016db400700c3c0f03a3038376aa0df1107f805b4001e48f00006d6eaa85c000000002d9e492bc9f3c39e799c771c7f1b30e00f196623215765d928dbd48957b20faf807fa4bffe1d70
  | 2, 11 => 0x2495e4f9e1cf3ddebfaebfaf9c71879cb33594abb6edb56debefb8ff9e7ef39df7ddf7adfdfffffffffffffd55b56dbf6cf1c73c31a66535aa248925490bff99ffff775bdffffedb57ffc0001b5baaa17000000000b67c8957fa0fff807fa4bffe1ff0
  | 2, 12 => 0x1fc81fffd550b9ffffa4907ffff903fffaaa173ffff4920ffff9d77ff2fffe57fedbfff5ffafe40fffeaa85cffffd2483ffe0000dadd550b8000000005b3f8e30f39666b29576ddb6adbd40841e20ccd00000012481240
  | 2, 13 => 0x912aff41fff00ff497ffc3fe1c40079cb13090abb6e5906de804a8000050c0000001450000000020851100a0000000004854bff492fff7ffa0b42db7ed1fffff2522aaf47ffffffffa4c006fc000555e8c0000b6df000124af27ff0e7fe671dc71fc6f
  | 2, 14 => 0xefff3cffddfff55fffffff6fe95a0925fd41f9e1f874067e3ffb13fffeae37bffffcb2afffff6afffff5e7ffffffd75ffff912aff41fff00ff497ffc3fe097f8925ffe5fde1f87f277e3c06f0000554a880000b64e0007f207fff5542e7fffe9241fff
  | 2, 15 => 0xfe40fffeaa85cffffd2483ffffffffffffffffffffffffffff8e3cf39667f2d576ddbfbdbd48954900aab80550016da0000fe40fffeaa85cffffd2483ffe3af78634ece6b54491a6a92178e30f39666b29576ddb6adbd48957fa0fff807fa4bffe1ff0
  | 3, 0 => 0x110842080221ffffa736eef6fffffffffb6d471ce084111486a8922495000000036b75542e0000000016cf1c73cb1e6e53daa2489254d0e037e0002aaf4600005b6f80038e00f39662321576dd928dbd71c61ef3cdd672aedbb6d5bfb
  | 3, 1 => 0xffff9291557a3ffffffffd26097e0925ffc1f9e1f87e067e3f8e30f39666b29576ddb6adbd79d75f72eefe57fedbfff5b7a5e73c31e6653daa348925490fc71879cb33594abb6edb56dea44abfd07ffc03fd25fff0ff871421e72c4c652aedb9655b7a
  | 3, 2 => 0x12a00015570000002db40001c71879cb33594abb6edb56de9f9030ef888172aada0000247a5f82497ff07e7afebfa59fbffe40fffeaa85cffffd2483fffe75d2502aaf05ffb6fffd24c129c124bbb81f3c3f06c04fc7cebdffadfff9affb6fffebff5
  | 3, 3 => 0xf200ffe4aa848ffdb52483ff52255fe83ffe01fe92fff87fc0000000000000000000000000124af27cf0e79c4515451f44cfe40fffeaa85cffffd2483ffe492bc9f3c39e799c771c7f1b39e74f3f666bed57efdb6fdbf48dfffa0fffd1ffa4bffffff0
  | 3, 4 => 0x6ed5e4ffe1cffccf7b8e3f8df431879c333584ab96edb56de38e74f39666bad576ddb6fdbd5a055b6800f800781e07e0070b40fb6d001f030f03c0fcc0e16b7fffa3fff47ffd7ffffffc006fc000555e8c0000b6df00071c61e72ccd652aedbb6d5b7a
  | 3, 5 => 0xdb6a1b061e30c331c471c0727fc81b77d540b9ffffa4907efffffe4a4555e8fffffffff4987fffffe8fffd1fffffffffff0912af641f5f00ff497ffc3ae038e78634cca6b5449124a9215bb5402f8003fc02da000f007c0841e20ccd002aa4bb6c1b70
  | 3, 6 => 0xe600fcfca8858ddfbd2483efdfffffffffffffffffffffffff8c20f39666921576ddb60dbd7f207fe8554007fffe9241ff0db6a1b061e30c331c471c072603740002aaf4000005b6e00036fc36cbff83f3fff5fd2cfdf80df8000aabd1800016dbe000
  | 3, 7 => 0x249500b8000f300a28003c018ddaa0170001e6016d000780300000000000001552549204987fb57ffffffae7ffffffe1fffffffbed1ddfa3fffffffff6e10210200222400aa92edb024c3ffff4e6dddedeaadab6df242b76a804800051805b4001e000
  | 3, 8 => 0x6ed500be000ff55ffd24bd27fffffedf3ebfe7556d5b6fd1329677f3e7e7bcf77affbeffbe7ffffffffffffd55b56dbf6cf912aff41fff00ff497ffc3fe12255fe97ffe29fe92fff87fd78e30f39666b29576ddb6adbd7ffffffffffffd55b56dbf6cf
  | 3, 9 => 0xe38c3ce599aca55db76dab6f497e0925ffc1f9e3f8fe167e7ff903fffaaa173ffff4920fffc8957f20fef807fa4bffe1f70e78d3cf599acb55dbf6daf6f497e0925ffc1f9e1f87e067e3f9e76424545a8f77effbef49825faa497ff07ff87e1f81ff8f
  | 3, 10 => 0xfe40fffeaa85cffffd2483fffe75dffcbfff9555245b6d5b2b8800f39222121576d4920dbd0e39e18d3329ad5124492a485fe40fffeaa85cffffd2483ffeddaa0168001d6016d0007802b8e30f39666b29576ddb6adbd252024975502e787e09001f8f
  | 3, 11 => 0x912aff41fff00ff497ffc3fe097e0925ffc1f9e1f87e067e3c06fc000555e8c0000b6df0007f207fff5542e7fffe9241fff4bf0492ffe0fcf0fc3f033f1ffc81edf1410a1ffffa49075f0925793e7873cf338ee38fe367f207fff5542e7fffe9241fff
  | 3, 12 => 0xdb6a1b001e300331c471c0721c718798333504abb6edb56dc3ffffffffffffeaadab6dfb67a5ffa497ffbffd05a16dbf68fe3843ce5998ca55db76cab6f5f481ffdd550b9fffea4907fff6fea480555e83fff5fffc4987fffeddfffbffffffffffffbf
  | 3, 13 => 0xe38c3ce599aca55db76dab6f5b7f5fedfffff955685b6e5b3ed002db4002000280a0000020000036b75542e0000000016cf018c000111282000024928001c77e79cbbbfd6abb6ffffedeb8e31f7beeeb79576ddb6afff800016324442400000000124a
  | 3, 14 => 0xffccffffbbadefffff6dabfff681f6da003e061c0701e98183fffe4a4555e8fffffffff49871c61e72ccd652aedbb6d5b7a1cf7c31a665b7aa248927c90a38ff8634cee6f5449136b9215290000180003000500000001c8957fa0fff807fa4bffe1ff0
  | 3, 15 => 0x6e40edfeaa85cfcff92403fdf2255fe83ffe01fe92fff87fc3fffe4a4555e8fffffffff4987fa47fffddd2e7ffffb6c1fff240524d00080300028000c0819480fadd550b9ebfaa4907ffffdabffffffd73fffffff0fffc8955f20eef807fa4bffe1b70
  | 4, 0 => 0x81003c41988005549764836e0012a000000146000000078003ffffffffffffeaadab6dfb67800036b75542e0000000016cfe3bf3ce5ddfeb55db7ffff6f497fe925ffefffe1f87f6ffe3ff917fffaaa17fffff4923fffd2cefa7cf8f79eef5ff7dfd7c
  | 4, 1 => 0x2495e4f9e1cf3cce3b8e3f8d9c73a79cbb3dd6abb6fdf7ede871cf0c69994d6a8922495242f1c61a70c8d612aedbb6d59781433c31866531aa2089254909ef7ffffbffff7fff7fffffffbf903fffaaa173bbde4100f77f1421e72c4c652aedb9655b7a
  | 4, 2 => 0x912aff41fff00ff497ffc3fe1c71879cb33594abb6edb56de8925793e7873cf378fe3afe3e7ffffffffffffd55b56dbf6cf6ff58091554a3fcffbfe3d240ddaa017c001fe016d0007803c000104288805000000000242ffffc948aabd1ffffffffe930
  | 4, 3 => 0xffff9291557a3ffffffffd261c718698323504abb6edb565c2d6ffffe7fffcfffafffffffe00000000000002aa4a9240930fe40fffeaa85cffffd2483fff2255fe83ffe01fe92fff87fc0925793e7873ce228aa28fa267fffc948aabd1ffffffffe930
  | 4, 4 => 0xffff9291557a3ffffffffd261ffff2522aaf47ffffffffa4c3b903f7faaa173f7ff4920fffa5f82497ff07e505a1681968f1c73ef7eeed7daa2489256d9e492bc9f3c39e711455147d1338e30f30666a09576ddb6adb86dfd6d97ffbfe7ffebfff9fbf
  | 4, 5 => 0xffff9291557a3ffffffffd261c71879cb33594abb6edb56debff32fbd666b2bffffdb6adbd5a4afb7cf0e79fff5fd75fd7c912ab641d5f00ff497ffc32e1ffffffa3fff47ffffffffffc244abfd07ffc03fd25fff0ff871c61e72ccd652aedbb6d5b7a
  | 4, 6 => 0x15bf8211557a30a00adb7c000dfeb937ffe9ffd9ef7bc7fabfffff6efffdffeaadab6dfb47a5f82497ff07e505a1681968ffe40bef488848ffffd24836f5c40079c911090abb6a4906de89257b7ffaf3ff338ee38ff77800032345042800000000144c
  | 4, 7 => 0xfffffffffffffaab6adb7ed9fd79879cf3359cabbeedb56def6feb6cbffdff3ebf0fedcfc7ff207fff5542e7fffe9241fff912aff41fff00ff497ffc3fe097e0925ffc1f9e1f87e067e3c71cf0c69994d6a8922495242f1841e72ccd242aedbb6c1b7a
  | 4, 8 => 0xe38c3ce599aca55db76dab6f50000788313000aa92e5906dc3ffffffffffffeaadab6dfb67e5fc2c97ff97e7afebfed9fbf1c73c21864531aa2489254808ddaa017c001fe016d0007803c925793e7873cf338ee38fe367ffffffffffffffffffffffff
  | 4, 9 => 0x6ed500be000ff00b68003c01f2255fe83ffe01dc827be87b8244abfd07ffc03fd25fff0ff858d77ff0fffe17fe5bfff5ff8ff6afffffff5cfffffffc3fffb6d434083861066388e380c4bffffffffffffeaadab6dfb67a5f82497ff07e505a1681968f
  | 4, 10 => 0x4bf0492ffe0fcf0fc3f033f1fffffeda3ebf47fffffffff5c38e30f30666a09576ddb6adb86db50d830f186198e238e0393ffffffd1fffa3ffffffffffe12255fe83ffe01fe92fff87fc28630f30666a09572ddb6adb871c61e72ccd652aedbb6d5b7a
  | 4, 11 => 0xf3aebee5ddfcaffdb7ffeb6f40000120c14018000000000a0e44abfd07ffc03fd25fff0ff80000000000000222088200820e3083ce599a4855db76d836f438e78634cca6bfedbb6dab6d78e30f39666b29576ddb6adbd0e38618d3301a551244808485
  | 4, 12 => 0x4b7e0122aaf4600055b6f800244abfd07ffc03fd25fff0ff8000000170002e00000000000fffff9291557a3ffffffffd260037e0002aaf4600005b6f8000f1df0e69994dea89a2497242d0421e70c4c612ae5b9655b78
  | 4, 13 => 0x1bf0001557a300002db7c000ddaa017c001fe016d0007803fff33fffeeeb7aaada924ab67b7fae4dfffa7fd45b56d1f68f4bf0492ffe0fca0b42d032d1e97e0925ffc1f9e9fa7e867ebff903fffaaa173ebfa4800fe7c8957fa0fff807fa4bffe1ff0
  | 4, 14 => 0x912aff47fff0cff497ffc3fe7c71879cb33594abb6edb56de831440068000d400920005002c8957fa0fff807fa4bffe1ff0ffff92bf557ffffffffffd27ffffffffffffff556d5b6fdb3ff903fffaaa173ffff4920ffff1c61e72ccd652aedbb6d5b7a
  | 4, 15 => 0xe38c3cef99ade55db76dab6fe0000da8155000000000005b018a100290003280248000a005000036b75542e0000000016cf4bff492fff7fff5fd7fffff7e0000000000000aa92a49024c2d032db40068083c0f036203825faa497ffa7ff87e1fd1ff8f
  | 5, 0 => 0xa1083ce199a4055cb76d836f1fffffffffffff556d5b6fdb3ffffe4a4555e8fffffffff49800000000000002aa4a9240930e3ae3ce59dbca55db77deb6f4000000000000000000000000071cf0c69994d6a89224952428e31618d3328a551244920485
  | 5, 1 => 0xfffffffffffffffffffffffffcf3b79ebb3dd7bbf7fdf7edebfffffffffffffebfafedffe7ff6afffff5e7ffffffd75ffffe79dfcfdf9efbddfbfefbfefdc71879cb3359489a669a569abce33ff96eeb2bff6ddb6affd25fd2497ff1fe787e1f8b9f8f
  | 5, 2 => 0x244000800000000000081d7f8b35ffe5fdebfeffb77effffffffffffffffffffffffffb7faf6ffffe7ffc7f5fd1ffcffffffefdfdffbfffffffffefdffe1fffffd1f9fffffe967ffffffffffffffffbbdef7dff77f5f83ef7ff47e7affbfa59fff
  | 5, 3 => 0xffffffffffffffffffffffffffdabedf3c39e7fffff5d7f5f3fb57ffffaf3ffbbdee38ff77edb509000a180198e238e0110fffff6f9f5ff3eef7bdf7f8d8480a012000006000500018001afd1b7bffe3fbd3fcff0eff7b7faa4dfff07ff87f5f81ff8f
  | 5, 4 => 0x63842ce5998ca54db36c2b6d5cf19f9fb735b5bbf7edb57dfbffffdbe7d7fcfffffffffebe2ff9e59fff2fefd7e5f93bf8fb495fff9ebcf3ffebfaebfff9ffddfffffffbdfffffffd7ffe4003fd02aa002a8000000b607ffffffffffffffffffffffff
  | 5, 5 => 0xfffffff9ffff3fffffffffff9861030083041022308c300c4bffffffffffffffffffffffffed200d8305006198e21040393fed5ffffebcffaab6a8a3ed9e001e000002e0600000169800000000000000001405012001837f876ffff47e7e7fdfa19fef
  | 5, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffc500e0840014042802009100048004900000007fa4a9240930effdfdffffefffdfffffbffffb7e1fedffd1f9fffafe967fffffffffffffffffffffffffffffffeddfffbfffd7f5fdbff8f
  | 5, 7 => 0xe38c18a5992ca55db76dab675ffff2522aaf47f5fd7f6fa4020423f107e78037525fbe0fb87fffffffffffffffffffffffffffffffffffffffffffffffff2014240000600060080380043ff32fbd666b2bffffdb6adbd48907fa0ff4007fa4bfa41ff0
  | 5, 8 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbdef7dff77f5fe0840aa9517affbfedc930e79dfcfdf9efb88b2acb3ec9dffebffffff9ffffffffd7ffffff324a4444a0bffffdb6a49871c6084088941004912494000
  | 5, 9 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffe4423fd06ee803fd25db60ff87f6ac948a0a51fffffd75e930ffffffffffffffeffbff7ffde97e1dadfff9f9f9fa7fc67fbfffffffd7fffafffffffffffd7fffc948aabd1f77bdefbe820
  | 5, 10 => 0xfffffffffffffeef7bdf7fddffff5ffffffff9fffffffe7ffe04a1f507fe803d525ff60ff87fffffffffffffffffffffffffffffffffffffffffffffffffffe12522a8141fffffe9624c38e33f397e7b2b776dfbeafbd7ffe7fffffd7f7fffffeddfff
  | 5, 11 => 0xebfc7defffafef0fe3f93bf9ffc81ffffd78b9fffff5d07fffffffffffffffffffffffffffffb57fe8fff807ffffffe1ff0dbfaff6fffffcfafc3fb73f9ffffffffffffffddef7beffbbff9024a4000002aada000000025f836b7ff47e787e1f819fcf
  | 5, 12 => 0xffffffffffffffffffffffffedfebdbffff9ff516d5b47db3f2fe1f5bffebf3d7f5ff6cffffffffffffffffffffffffffffff6a929155700fffffffc1261c71879cb33594a1b46d256d2bffffffffffffffffffffffffffeefffffdf7fffffff7dffff
  | 5, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff9e77f3f7e7bef33cef3cff377dff7ff7fffff7fffbfffdffffff0fffffe8fcfafebf033f9fffe1b77ffc1f9fffffe967effffc3fffffa3f2aadab40cb67fffffb7cfaff9fffffffffd7c
  | 5, 14 => 0x3ffffffffffffffffffffffffc8007fa0f5e007fa4bd741ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 754 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 754 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 754 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 754 then wireAt i else 0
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
  | 6 => 69
  | 7 => 409
  | 8 => 286
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe9403c0ae90c1447e8b97a78e5ef5695e3bb6459e338d020d99e4a44d8c9006ac9b4237fc92f5442c81233afc3036550c26bc6bbbf2435efb75dfd9ab0fd2a78ac28bbc9a999baf8a8624add9fc4467d9d45752e9a023bb9966320af93d41fde9283f14e9098da1c8ff4f07d812722767fb7ccd47c898e7c7ad33f027a8cbf957763a8e076f40fa175c3f434759046166cc0946c69f231ba61b6d6545eeac36f4be2061049252855470c69ff46194a9e4545f8f444e1324b403d35b23cbc73f73c4a03b635db947c313c3a952dac575c2c9fd0ad2b14fcab2a7d9c13273c54d623b2a37322445b1810660fa80fa9bf150d80a3210d1abe44049bf5f4020cf523
  | 6, 1 => 0xfeb45bfef58e3e29f419dd68f3114266efe8cbf8
  | 7, 0 => 0x2592bbe8254d36b023f4142323d66c01231a64bb231151c221377e6e20d7c66920a2b740208cecac202c29fd2014f6c61faac7411f88a60e1f8615fe1d6a60901ceb37d71c9b82401c546d421bf5e1041ba8c3501b11a84e1aa030a61931313f190c0876173278ed16d9da46165b478e1634d8161629b54d146ac20b13a9910b125c976f12373fbc1224450011ed677b10e7060f0faae4700d6cdfe80d16ba5e0cfefdb80c7697f70c51f0e90bfbc44d0ae567ad0ae507220ac65b250a1983df0975d7d2090035de074f518406eb5efe068504fc06702c4b05d2cba30508f76c04e3e22c04c274a2049854cd039d8bc802dd727602862a770285c8da00e34541
  | 7, 1 => 0x4be2eb4c4b2646134ad8304c4acb698b4982a83a49680422494534e1487a726247deb861466083eb44b8afa1440aae1c43c02be1436c9d5f42cc368342b550e64184ed8141353852411cef8640b9507d403d35b23fa462ac3efccb483eb9fe2e3e9706b43e3769f53e06d4c33dcf56f83db5a0413d459d153d2176a73c5a87423c1464d73abf5c3539c351b3390a1faa342ef2dd34169700335a973e32b0d2f132607e9c30e893b330d7436830cc821c306723462fcb2f6b2f996bda2e44bd4a2e06bcc32dc2dfc42d3c4e342c76e7bc2ba14e5f2b2ee6b12b18875c2b03ffa7289b556e2859872027b71d74273c54d626c7c58d265d765725b09a1425a9658c
  | 7, 2 => 0x7a7d51517a4ecad679f6d0847929a614788830f1779c153b7780824675ae762f754a76b3744b2fc6740f8717731dec597318b35072fb49e7722f1a6071b92228719899b96f6c7b246cc2c48c6c15e9156bf34f786a77f321687f3cf668631a7e6819581967daed8f679e9220679d2e7c6770f194670364cb65a0717364e4a61b63e67dd563e0daa36351ed8062c373396101f15c5fe8db155f57bf115ea479365e211ece5d8b50955d0b8ef85cbea7345c09abb45b2b97465b2597be5aa9b1995908c12d55e5f96d55919f6c53877f1852ffcd5b52f646eb5249aa2d51fa356a51b27c0b5132e2df508cd7fe508cb81250145d9c4f794c924f18773d4e0283ef
  | 7, 3 => 0xa257c8cfa13bc272a117e473a04492c9a00a0aa49e57715f9c542b6c9b3bcf879a1f044198c4220c9845fb439751a6df973c8cc796d95f659631d63d962e593b95d53d9c95cca77594880f3c945846b49430861d90faa97290da2e5190892e689066cae3901edd428fcb74758eef412e8e1b7a948df3f5888deb1aab8dbd8f4f8c5bedf68b240d1c8b09eb378b02c9b08ace899789602e07894a7d9388aaf131887a3a62868e905283e6ada883a1def08395fa1282bdd06b82b9ab5582af60f18269d182823aeeab81c81fbc81ab1ba0817ed13380685adb7ff077797f34ac6f7f16c98d7e36f1407e0913087d6d98b07cd45cc07c35fc257b694c667b35cfc1
  | 7, 4 => 0xcc76e58bc9c41893c9544dabc7bf2e41c77abe22c6ebced0c639282cc5fd5b5ec506b13dc4f0cb8fc4a68e92c3edbbc0c3569fdbc3418c63c1ef4465c16ce0f6c1609695c11c134cc000232dbf6ba5fcbebb03bdbdb67b22bd816734bd57b953bd3559e1ba7e2584b9e95d44b7a1f54db71e3614b5c738d6b5c72fceb5a40fa5b50f4362b458f66fb426bb7db398956eb2b65ccfb288bb04b1fa7147b151df95b0f9b8a0afc067caae8a98b4ae42d19aada54cd5ad71511cace98892ac013418abc4f88baafa63baaa2adcf2a9430d46a84c7657a7f0e008a7a34756a7732e94a71f7285a5b5c75aa5131d6fa4bc5e18a4acc873a46037bda423c22aa411b0a7
  | 7, 5 => 0xf51d45bdf4c76597f3e928d1f323f456f29d48ebf270447af264f621f1558e16f06e3af4efc8a02fef5b5754eefdf988eee682d4eed2b9b3ee5c41c7ebe9a055eb9773f1eaf38a52eab87239e8d49d57e8314373e7627b59e5fdd998e5cf861ae5ba54d6e59e1bbbe3b02d3ce3240b5ce30a9fcfe123dac1e11b01c6dfc005fcde979f3fde6f68a2dc9f5b07dc2f9540db2c0f0edab666a9da925f1dd9c529f5d9b7814cd92f797bd8c02ba6d86c86d8d86b6d32d7a28d68d72631afd6dac6d3d5d1d8d7d58b596ad54e76d7d53a5323d3bef083d23315a7d21ab375d1f2a976d008803ecfa4cb5dcf1008b0ceb9b6ddce21b05acdb691f7cd679067cd12eb77
  | 7, 6 => 0xffd52eb8ff5f3e72ff17005dfed5b306feb90c99fe379514fd017ca4fcd99326fbb3eaeffba17b77fb7b65c8fb401a7dfa7ade33fa2780ecf9ff19d6f9387697f798801bf72cb833f6bc8ae0f6819ca5f5feb24ef5aa601df5a8419df58e3e29f53ae9b1
  | 8, 0 => 0x3674907336703f89360b263134f2412834b61b21346eef69343d60ba32f7a626304d10ac2f2a78582eaf12402e5ad0f42d194d4a2b6276682b44983c294880552946da27264ef7d72592bbe823ba19b02337f35b22a83ace227957f721bca9591dedaf2f1d12c60c1b23c1681a017ca417beeb921795e897165c071915ecdf7b143b447a11f56dd811f2fca411337061100ddd370f5790440f3fa5900f2555520ebf39420ebc67fb0e0815b50dd52f760cf90b1c0c51f0e90c0d30c80bb5404509d68ccf092d7b59089092cb0833f08107db97c8074f616d05dedabf04d9263804c063540449746d03b7b653034fb32f02aad2c502364b0c00e490f200274461
  | 8, 1 => 0x7159e1636fe334a96fdeeb236e6019a66dc9ac696be756ea6be59fe46bdfc9916992b6f7698745fb686b79bd67fd978d679d2e7c65a07173650d018564fe0ced642c250c640b0b2163e0daa361ea5a3f6119ebcc5faa0f485f0070025c4f4d0e5abc8ed059d44cdb59ae262457273c3757071c3856f6dacc563eb45255ca6f1f5459f5dc53f2a6e15169f3c2508cd7fe4f47666b4d8b8bdc4c976bcf4b68370a493fdda9475dbbe84732c7a14719203d46710d20455186bb4518904744fac76443007ac441f729fd4127055140fbaa51404f1c0b3ff68f7c3f2081f13e95daab3dd234a33d5b38783d4653de3cecc7523c82caf53a5d6d8d38e13390378e462f
  | 8, 2 => 0xa873edcca787170ba729c84aa6c36e48a5131d6fa4df6420a4bc5e18a443ceb6a390573e9f665d639f1e214a9e6b37349e57715f9d88b8ae9d7dd3be9c8387569c2db8489be8037b9b3bcf879af4a6149a2e810c9a24df759a1f044199a889eb98cdf0cd980b9786971576b395cf9faa95a5e40293ed392e92e93b1e9222e7708ed83cbc8dbb17a38cbc55858bd5dd3d8ac9c940890870db878bfb7785e9baae85096e75848e733983f51b85838f1173835820f58269d1828245fc6c823aeeab8162dfe37ed6088b7e66cd0b7d7af2fe7aa961167a73dcc5796de2c777666fac769239d87610422374c2d76b74b531aa7432ac4a73f5bfea73c806ee723112c2
  | 8, 3 => 0xe9c11186e682d354e5b9d19ce48b24f7e4491768e1daa23bdd4e61d9dcdb46dbda3e4308d8a058a1d85ec19bd6d9413cd3803890d3360f72d2ef3c3dd2cc32a8d12c9509d0a58c92d0a04b2ccfa4eee7cfa4cb5dcf539ec1cf3c511ccd087d4bccaea0ebcbf8a2e1cad798a1c9d63b18c9544dabc88e04d1c7bf2e41c7b2b977c78ef939c77abe22c3c94e1ec28895cfc23db30dc1c2c016c11ea7c2bf932072bf043721bd803bb0bd29a123bc493651bb57e24fba6412eab94a71c2b91fb8a3b8d96746b87c35b6b7304f88b6b87180b68da774b5f3d32ab2fefee4b2f317fab12b8a76b0ba412eb074c118ae13f666ac905a35aa57ed2baa179779a9dcb0da
  | 8, 4 => 0xff4ee851fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fad91c3efa8ae9a3f9cf5244f98822def649ea54f60d202bf5fca222f589f083f4062968f3481209f1b3c92ff1714c2bf11ca230f0cb414af07ed1b1ef86a911ef56e089ee40ed3bed407379ecdca221eb937f53eb5d2db6ea52f08f
  | 9, 0 => 0xfbb07c3fac905a359222e7706992b6f7475dbbe82eaf1240227957f7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa208000012100000a82000032040000600800008010000004200000000000005080000161000001c200000000040003080300d42008a9804001a3008012a60100058c0200600144014430080180031003000e2002a980400c1300801b040100600c82000a98040000420405800910030054200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x124a432cac2ac4a4890209c061144120c4100400
  | 6, 1 => 0x100a2785cc1384b0a409631ce1096b4b1256096d
  | 6, 2 => 0x6805c5
  | 7, 0 => 0xdced2ce73a34ad194a59b5b38bc6d21569294e51
  | 7, 1 => 0xb5ed2ccf96cdb14cca7cacb53b2f168a659c6eb2
  | 7, 2 => 0x8dad994ad4971929e776cca59976d6b6659cd259
  | 7, 3 => 0x96372bcf32cda5b92336ce656ccb36cf259b4b52
  | 7, 4 => 0x95ad7b5678ccb768e652b72f2b6b36966d2d4b9a
  | 7, 5 => 0x93a55dca748ca569ef12b6736c4b78e66d696ad3
  | 7, 6 => 0x96e56b581695658e6ed1b5b1ab5a5295b92c4a56
  | 7, 7 => 0x95fb195a96b665294b9ac4321cf2d894ad495ad7
  | 7, 8 => 0xce732dcb38ce6f296732c5e52957589dad6b4ab1
  | 7, 9 => 0xdcad6ccafac5658b52b6acb37b523694e95cca52
  | 7, 10 => 0xcdab2b52d4cf237ce296adb329eb31edad7de692
  | 7, 11 => 0xb6ef297296b6e56b56f9a4656eee56b4b02cce5c
  | 7, 12 => 0x1c14b33c96d695b3acdb3994ad296732
  | 8, 0 => 0xe4ad2b5a56b4ad2b5a56b6e52b4ad2b5ad694ad5
  | 8, 1 => 0xb7296b6656b4ad6b6ed8b4ad295ad6b62d99cad4
  | 8, 2 => 0xb6ed6ada7195a5695a56b62569da56b5a52b5af2
  | 8, 3 => 0xb5adbb4ad7b5ad6b5a96c5ad2b5f969dad695ad2
  | 8, 4 => 0x94b14b5a56b5e59b5ab696636b5b9695652b4ad1
  | 8, 5 => 0xb5b17b5ad695a56b4b9695ad5ddad6b523294ad6
  | 8, 6 => 0xb66d695a52b6eb695a36b4ad6cdad2b5256b6653
  | 8, 7 => 0xbcab6dc653b56d795a92b4ed2b5f32b4a52b72d2
  | 8, 8 => 0x2518db94c4a52962569ca56ccadbb7352ccad6
  | 9, 0 => 0x5ad6b5ad6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 346 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 346 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1916 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1904 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1916 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)))))) (range_split (range_split (range_split (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)))) (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))) (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))) (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))) (range_split (range_split (range_split z7_1680 (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)))))))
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
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1117 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 1104 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1117 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544)))))) (range_split (range_split (range_split (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)) (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672))) (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 (range_split z8_800 z8_816))))) (range_split (range_split (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880)) (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960)))) (range_split (range_split (range_split z8_976 z8_992) (range_split z8_1008 z8_1024)) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 55 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 55 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266785987540832883394340110618066944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102090__k11_aux

theorem PEqualNP.Outside.V_meta_102090__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785987540832883394340110618066944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785987540832883394340110618066944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102090__k11_aux.upper, PEqualNP.Outside.V_meta_102090__k11_aux.lower⟩
