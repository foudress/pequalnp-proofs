import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110763__k11_aux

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
def goal_122 : Nat := 0xffccccccff00cc00cc00000000000000ffccccccff00cc00cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeeeeeff00cc00cc00000000000000ffeeeeeeff00cc00cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffeeeeeff00cc00fcf00000f0000000fffeeeeeff00cc00fcf00000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (24, 88), (26, 58), (26, 90), (34, 98), (42, 58), (42, 106), (50, 58), (50, 114), (56, 58), (56, 120), (66, 74), (66, 98), (72, 74), (72, 88), (80, 88), (82, 90), (82, 114), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [10, 24, 26, 26, 34, 42, 42, 50, 50, 56, 56, 66, 66, 72, 72, 80, 82, 82, 96, 104, 104, 112, 112]
def r2sG : List Nat := [74, 88, 58, 90, 98, 58, 106, 58, 114, 58, 120, 74, 98, 74, 88, 88, 90, 114, 98, 106, 120, 114, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [114461586901592, 55088632711738, 72749002406474, 61754790398522, 114461821786186]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa81bbd1394313c4089219d1853eefe4324ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a00014140000141400001414000014168002800280028002800280028002805050505000000000505050500000000a0a00000a0a00000a0a00000a0a00010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000
  | 0, 1 => 0x4040404000000000404040400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x352805743525452605435205432105
  | 6, 0, 0 => 0x435205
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
  | 0, 0 => 0xffe71e1c4c3337fc07f0c70f1c0c67f73ccc87ff800
  | 0, 1 => 0x1f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54830e146cf777fe17f4e78f5cbceff5308887ffd5b
  | 0, 1 => 0x2e13f4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 98), (35, 99), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (72, 74), (72, 88), (73, 75), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 97), (96, 98), (104, 105), (104, 106), (104, 120), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [10, 11, 24, 25, 26, 26, 27, 27, 33, 34, 35, 41, 42, 42, 43, 43, 49, 50, 50, 51, 51, 56, 56, 57, 57, 65, 66, 66, 67, 67, 72, 72, 73, 73, 73, 80, 81, 81, 82, 82, 83, 83, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [74, 75, 88, 89, 58, 90, 59, 91, 97, 98, 99, 105, 58, 106, 59, 107, 113, 58, 114, 59, 115, 58, 120, 59, 121, 97, 74, 98, 75, 99, 74, 88, 75, 89, 105, 88, 89, 113, 90, 114, 91, 115, 97, 98, 105, 106, 120, 113, 114, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80381038185048, 56192456084026, 123330946031970, 62789358012986, 91505137705304, 91444605507681, 114703282100298, 80449992546378, 47396195227706, 114461603750232, 91444605504098, 91376288686666, 62858076899898, 123503016233570, 62893091608634, 91504735046241, 73852825778762, 80579280331082, 80509887209816, 114461838629194, 90272482156874, 56261007133242, 62858244672058, 123262125891928, 62858596993594, 114530558108002, 55088647987514, 80622716541002]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 1
  | 4 => 39
  | 5 => 313
  | 6 => 1274
  | 7 => 738
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x56368ce5
  | 4, 0 => 0xfb25a8c6faf6292cf5e09b8ff112f258efe4fe18ed8d5516eab1aa54eaa683a2db76961bd4926356b94cd1e5b00ea1a7a3722c9ca0a18c778b0374286f709cfc6eb3c61263ba400f6097a5aa54199cdc53c8fb18526861824534c0f0419869153f9d6d0b2f8f7af12cbf60662cbc35b92881983e226edcdf221f653515b41348115ac05310cb66890daf6e790c0c7e0d0c0afdba08b2250903f8737e
  | 5, 0 => 0x33b57c063371f99d32f0a18332a9a6ec30dbdca830baf3852fad05372d405a172ce124fe2b9bed672a3d928429c31b862903ca4d28e5a070280b130d27fd16f52708bf4026bde76826734cba2596ff7c2573e87c251d5ffb246a4eae2217d9d020c2e7ea207281ea20246f371f903e051dca8f021cb299bd1b9934191af812711a3131f3199b160c1932ee2a18f43b6d18dd456e15e223fb159c155c1405847113a76bed13a065ff135449d0122271ac11f1be3c0ff9bf300e4d4c150d9db0dc0d58bfe30d0b55280bc641af0bbf09400a458654099045f5090cd7cd0818801807ead2a806d4574a0643bd4d05f059db059063b8031fa32801c9991e00c98260
  | 5, 1 => 0x63379ae36142d04c60fe185860e54e3f60802fcd605657435fc337685f563f875f0389b45c9672b95c70a84c5c306f215c1ddafe5b027ae15add9dec5ad6abed5ac6b0755a4138d2592f48c2577560ff5722ba695697198e54615c69538aaaa35298a75650fac91650243f8d4fe889cc4fdcb8ab4f7653774ef94ef94e9430874e6cea904d866f3b4cf0c90f4ce06f2d4c84b60d4c3d604e4bd841dc4ae9aa3c4a8c2c8f4a5afdc346fafeb246b5795544cd78394342a86642dc09bf427e8eb14272c0923fafe01f3f9b86823bb7bdfa3911f582388262fe384571f6376c06dd371546bf37134a36369770893592cfb934ebc2d033fcbf9833d8f29833d119b4
  | 5, 2 => 0x934d9ce9918605f3918064759091ae3e906417488f4dbaac8f186df68ea06ccc8e89c9218dfc13b58d9564c08bebf8cf8b4ba5c38aac71198819c11f87e82caf87537e0087392404872bb39b8508a38b83e1c48383d7c955838d7e2e835c4805825f66a781fa483581d04b27819f2447810bb01c7fa0aa227f16adae7e5b29247d56b22d7c3e81327c29b8a37abb42ca7a84118479c6eb15782d40887489da35745d5dc173cfa1d2736eca647262492c723877ce71d3be9371a16f166f8866f66f0bd48d6e9f60dd6e84f1246cebbdd4696b8a6e68ee96f66861f9e46817220c67b93eb7672d5a8166ac4c336613a5f56510697b64f1855b64d829316490e09f
  | 5, 3 => 0xcb1d861fc9854914c7638a85c639ff83c32eb1c3c2dbf737c2d5d01bc2d383d9c2974e98c2794028c137d914c10ecfcac0af6ba0c02b069dc020088cbf043f95bee677e1bdd095d1bc9f9209bb9470fdb9a29c71b94cd1e5b8c137bdb88a3725b7943d54b6740ba2b048ae25aeb18f4fae4db21baddde226ad730bdbacf88709abfe47e5abe730c0aa967240aa6d1596a944bda2a8f239f2a8d209c5a8819c05a5efae43a510591fa4e0f948a37c2bfea22a8be8a21f6536a1ff7bbda1b0ef0ba19a5d4ba1205cada04cc9699ee1cb909e3fc0019d57c6179d4b684c9cbb16219b232f5a9aacf7ba987390ed98686a3b9527d0b09441f49e941f3aed939f1507
  | 5, 4 => 0xffc67497ff8c2226ff2703b4fcd603cefcca2b19fac63cfbfaaaa2f7fa6a76bafa246d8ff9b3b938f9756ffff6420ee5f5a24b1af50c7009f4fb8173f4140139f1045f6ef026a22cf0099421efc8c3c9ef4fdea2ee19921eed817d23ed6ab381ed4687e2ecf9d159ecb66a4deaa7beebe9273714e8db0639e89f9cace73c4fe9e6f235ebe6e72599e6d8583fe653c9ade60bc8bee55a8e0ce34fda13e318a8cde2b47150e24f52dee2298408e06b46aadffbdb95d71f3641d66f98bfd6138684d6085fd2d4c7f67dd47981c8d3da94e4d26a851fd23b0585cf57fa8ecf47eabacdab9717
  | 6, 0 => 0xcbee0020cb143380caa71f00c5ea3000c5aa6700c4709700c2bf1980c076f2d0bea981c0bb7528a0baed0a30b1aacb90aa227f00a95eded0a9368e50a8b978c0a328ee50a2c09220a171a0f09ee834509bb57d8095d3cca092fc9eb08ea7fca08c95f3008bddadf0868e515083f47b40822b26208207ec70818801807e6394507da2fa307d9ff4207d5e89d07bf4624075b4ebc0755e558070f8b3006f8bd64069606d5061b319b059fb07d056ea75e055de091053ae23b05134c66031a7e4c030f579a02cf468c02a7ba0a028e6d2602897326025cff6f01ce5272013c5a61012ff42d01071bb5004cd8630040acac003c01a50030a985002a7cc9001254f4
  | 6, 1 => 0x1ab474641aa29f171a8a0a2f1a8076931a2ee82e19fa1ca6199d1831198191511933cd55191d5aa6188e733318710c9818379b571786212517824ed51751932d16cf211b16a83d531627f16315e82b8515e7169a156f1bdf1545c7d615352573151f7c2f14d06b5c149ff3531493b95014519a7f140f868613f03af313a50aaf138cfa3c1368e6a613554fed13360da212c7aebf127671c0124a623f120194a711d421de10c68f3a10bb7a9f10ac0ec2107b57a91046203f102dd5e8101c33cc1015aa4e100ecf880ffe76110f7986ae0f394ae60efd0e790e99a8c70e7341350e11997c0de4505d0de27ef80db3bb9a0d994a400d741e970d4befcd0d182620
  | 6, 2 => 0x2682d3f5268237bb2656d23f2646248025951d302522201a2510a19024df34b724d40e0524c0193a24b3617c246c7075246a4eae24495ef424038b8e23a74e26235fa41522dce43722cbaba822715be021d6a3ef21b081ca2191886b2162623021571e2b21374d34211af90120dc6f7720c2e50d20a3b56a20a1ba89205f407b20203355200eea851ff75add1fc3bc8b1ee6e86c1ee32b8f1ec491de1ea1d04a1e9403d81e3e87d91e23ebb61e21f50a1e07a5031e077b601d61d45f1d0db0121d07cde01cd9d4cf1c9152101c8e27361c682ca11c5906dc1c3601ef1c055b221ba8cc191b82992e1b66da291b55776b1b4677341ad7e6741ab9c1fc1ab7c2bf
  | 6, 3 => 0x340f18aa33f6c1d633d5f4b83341d9a732e787b232bec7703281074e327118f43239c0e83226272a31ebb33d31df5ddb3199afee3186152b317eeb3731577c4c313ac7da311ac2d030f29ab83097264a302a871f2fd1e4382faee49e2fad05372f993c9d2f77b87e2f59c1842ed612702ed04d9c2de06ae12dda5bf42dd8bb682db484a52d9e40102d96bcf12d2205422d1433ad2cecd84a2c5aa4582c3c2ef52c3735b52c1006552bc7c3ba2b4883662b2d55ba2ad17b282a5f8fc329d8846c29c187ee299eb5ad295417aa2929769529200527291c484a2908bcec28df2003283c533c27fd16f5273a7c352712f18a2708bf4026f7da1526e5a93626ca6ecb
  | 6, 4 => 0x3f2137b23f1eccd33eb58e123e87c87a3e55d81a3e3b013f3e0ac5133e083f9e3de099023dd727943d58824e3d2e16aa3ceec8093ccf0bb33c8734ba3c8670dd3c72dda33c21d4ad3c04834f3be1a4353b5cd85a3b0eb1033aedf5e13ad683293aa4a8a43a6aab113a3cdaea3a124cf039e4fd5539cdcb2f39cd91be3992de3f398b3072395ff118392392e23908f6b33906f89138e995713895e290382d1129381378af37abcd0537743cef37565e503716539d36fd4a8236c721f236beeb7b36bbbaf136a26d763667a43736586fbb360dd1b83600e07535f794d535d43cf1354ba35b3503f3653502dd7a34f3007434aa099b349a6fa534857cbe346adc4a
  | 6, 5 => 0x4bd9a82b4bceb68e4b18ce154b0f92284af653434af240994ab81bb74a8b5f5e4a7620ad4a2d14034925fc524913dfcb490f600648e9baaf48c63b17484c8521483651ee4819b5bd4810444f47fc502347e6c32647e3731647b33d34479158a94745424b473829bb46f709a4464c988345fa763245f3f920453f059245324fab45155f0c44c3cb9444b8a4e2448117ab43eaa26043e9740a43da22b343a3a0a44388df2943822b02435caf9d4355becb433ab8da42f68ce942a125e2427e8eb14237e6d74217a25b41ead75e41e4e9c041d958e341c795eb41a16bb6415429b34111c6c540f15ce940a0c0f2405e7a273fe9c6623f84a7f03f57ea703f3bfa35
  | 6, 6 => 0x5a531aa95a43f17f595ca7ad591baf8258a9ed665888709c5883a1e65878ed5d586404ab57d3e71657d2882357972bfe571575d6570d35b7570b1a5c56c5bbc356a51587569c0c2d5697198e5674e573566a8f1555fbfc3f553fedd9550db61555054a3954f00bfc54e5624654837ddb545bb3445458b894544b76bb5431a2d353fa612153bb93f45343943453167b6752ff57d2521fdfe1521fc9de521cd30051c8eddd51c63c4051a49f8751739b095171467651486dfe5130265f50198a7d4f9e68364f95822e4f4e7bc74f35e6894f02ebb04f00d2814efc7cb64e8aa5394e7e7eac4dd4bcc04dc9b2254d78d07e4d73d5954d7333684c9f8daf4c23f419
  | 6, 7 => 0x679c65396795717c66cf1f3166cb785b66b9818866ad8ea666831e566642d828663c4dee662abd7665ce98ce65a68b546568570f65660af364f1669364d219066492ecc8647897146450e60c640a53dc63a6849763900c8563805f4362c4464962b78d1362b20a18628bdf2d622168a7620bcf586191650a6156b01c6139ef0860d3110060c102ef603fb66260346073602fccd45fcff0825fb09eb45f8a2a925f317e025e7e005d5e4b27485e43ecfa5e27dd905dff1e575dab42d55d8d42165d8c4fd05d7871c85d218ec55cde3fdf5ca572a65c695f0f5c31c2335c0015dc5bda4a105bd7035b5baa16695b7972955b47aa265b2f3a545a830f1b5a6d5b6b
  | 6, 8 => 0x742a5496741c57e373d7bf5c73ac35bd7397c962738af2ab7384cf5a736f298b733d9b0d7335fce1731afff8730249b572cc25d572c9e94f727cfbae7210dd2671f1d41371d8b132719dddf371631ea17120817c710dd6a470c9fb06708e25c87081ac627063da31705f114d703a19516fd708a86fc10d036f97aa356f89c2286f83dcec6f5f33a06eb1f70c6e7152396e46a0af6dc929406db887b86da421ae6da1cddd6d9d835c6d74d1d66d3ac4536c89aa906c484bf96b863cb86b812f796b79bd416b37ba6b6ae3f1606ab8e32b6a915ec06a74348b6a4b866b69c1b40c698c5d4e6988138c6929ab2668fce02668c540ce688b0d8a688a877967f38097
  | 6, 9 => 0x828866a18261a032824a1839824007e5822bf4438191fab2817e29888175551f8057f4fb7fadc44f7f941f3d7f89baee7f7005987f6d0b1f7f60d11c7f1ac5467ec4e8b67ec1449f7e6915e07e5858477d588f0e7d3b66707d2e68bd7d1e672c7d18cb5b7d0b6ce37cf38afd7cf1d5a47ca873677c7ac7117c5c3e3a7c4df5ec7c0a6c857bbb9a387b7e27247b44655e7ae7bf3c7ac742837a7686bf7a4f7e387a38aaab7a1f797c79ced3db79c6eb1579bfbea8796ac8de79474e64793b3f7b7904505578e8865e78a749f978624dd2783772d278284d3478163fff77729d397665d0d97646175c75955ff3757efadc74ea75e274b9908b74adc2be7464170e
  | 6, 10 => 0x90535dc98feb6aa18feaef0b8fe830248fcf137e8f6e46348f4a205b8f3bd15c8ef76c298eefa9a98eea02338ecd10398ec3a9c08e99908e8e33d09b8e2dc6118de164808d9564c08d7c2add8d3e73ac8d3b8b078d39fbf88cad97338c68e7718c6510fe8c29bfa68be064b38ba7a6c58aadbace8aa0da168a5c8b148a384c1c89ef66bc89cfabe889ab8fb289a922538928752188e1770388d58bc7884f54fc87ed1f4e877d525b873975038709384686f9520d861a410e86158f3a85ca329985a5ba0485664988853c8659849e699d847d86588458963784506af3843d636283f4a95683ea612683e1c483833e246482f2f85082ab8ac38294af8d828988db
  | 6, 11 => 0x9c93a0139c88cd8c9c1292919bf09f279be7da9c9ac36bb79a782a8b9a4451e399a2659c98edd794988e172f98810c9e983b546b982a874497fea1c797f546d197c03c17975aae6b97231b3c971fb4ed97058e1996b96a3096b2bc1096a2042c9662dc619648f17d963a03e9962c778c95c51df3959b5561956afda8956125f3952391ca94a3b668948e9fba9463c642942829cd94242d8c9417f38994031d39939c7a67938347cd93733fa9935c3a47934d9ce9931a93be930f4c7493096b089302295d92e2782b92df794092d7f19e92a53748928b0229927b31d39212161091e89d289190c983915b58f9914f4949913740669123ea0b90f71d709091ae3e
  | 6, 12 => 0xa8c35995a86ad086a8515acca8372eeda82e5c49a7c98f4aa7c08d75a7601692a74d2539a7151a37a6ddb8bca6bd3141a680d329a5db0c78a5c58bcfa543ce79a4eb2b92a4be85d3a45f7227a4476123a42cc581a42679bda42313eda3f0aaaea3cc80aca32b882fa3187cc6a27ed801a265c116a22e638ca1f59619a1d73a00a1b4ed52a1b01d60a190d1fda1761a73a159ebfca134bc03a130470da123250aa11d8050a0dae984a0bc9756a0952a42a06594479fdb0ea29f6f322b9f5ef1569f37cea99f1a3c619ef1f2379eee967d9edcd3239ed0914d9e5d4a479e2837cc9e183e119df86d5d9df179a09d8c5b2e9d559a969d4b684c9d15313a9d0d17d7
  | 6, 13 => 0xb405a3e6b3e3e03fb3cc6ea0b33a8d37b301fb4eb301a05cb1f9aa30b1a2a4bbb19f98deb199334db17fa8dab172b696b1639814b126d56ab0fd4a43b0f78795b09efd09b0718491b066933cb0145188b0142933b0092ad6afd5874baf8b7fb7af545670af52e2a9af323b86af0c1708aef2a3adaed45cdbaec7f490ae60252fae4bcb92ae29c769adf98688adee7611ad59476dad5862ddad4d3c2baca5e2b7ac2eb2d4ac21417fac1147d0abb26484ab6dd8beab2a5ab4ab0576e7aaf8af18aad5eddbaaaa80efaa956e47aa8c529caa6d0be4aa587e44aa1c053daa1b47c1aa1732cbaa0c0c19a9f4a4b6a9bc8a73a98482b3a945c227a93cc1d4a909ae08
  | 6, 14 => 0xc2268afcc18d8c8cc187860dc17f4a58c0d863ecc072df3ac024fb2bbfa25034bf7ed932bf4e78bdbf35acfcbf27a363bf061462bed19de1bea8f3d7be875c3dbe58567ebe52ed5bbde1a792bde0c82ebdbc9ee1bdb6241fbd5d73e6bd152898bce1403dbc9f6a65bbb483f9bb9cb4cfbb90b43dbb34fb1dbaff1220bafa3574baeda55ebad819c4bac3c0b7ba9cdd76ba8886ecba121cebba0f284cba06f639b9b8b33eb999ef4cb9427ab2b922b32cb82792ccb7c3bb2eb71ac66cb6fcc493b6cc6888b6a6a657b6748041b6555c62b6298457b610d4d8b5ef7cbeb5dca9f4b5ab43c2b5a9a958b5920bf1b45e9366b45521f8b444b889b4401bccb419d0a0
  | 6, 15 => 0xcdd7b940cdd642b3cdd53615cd8b6038cd1a0691ccdeb539cc717e5ecc3af916cc1f2377cc16033bcbef814bcbe7244ccbdbfd9acba4b284cb84ecdfcb52799acb1a5408cb1a2804cb072525cb01783fcae1ed4ccae0b431caca898cca5e17e6ca5bfffeca19604dc9e74253c9d56c6fc9a488b7c94200dec93ac147c923dbdcc9154164c90663aac8c73da1c8493bc7c8458994c817ad80c7f31278c7b3ef82c78e5bafc7043893c6bde6e1c662c55ec64a92acc643c7d1c6212cbcc5f85444c5df2ba1c5d2ff79c5976671c5832872c5290ba2c51c7e6cc4f8c126c44cc58bc3cc44f4c3b67ea1c3991644c3558868c3463a16c31695c5c2e0e9d6c2a6ec65
  | 6, 16 => 0xdaf8b723da83d142da3fa1c7da295156da0e06e9da07badad9ff7ed1d9cab51ed9a26dedd93dd396d90d9a13d9026c00d8f4b324d87465a5d85e717fd83861dcd81bcf7ed80caad5d80c16f4d7d4aa80d7d40e16d7afca9ad793bfecd785021fd756c25cd752183ed717d1f4d6d959d4d66983c7d655ec7bd638b8f7d604d237d518bbd5d4ff43a2d4a10299d4744635d42372b7d410e82cd3f27742d3c0ae8bd3a36e95d37f76add31827e1d30f78ebd2eccefed2ce99c5d2b4939dd2b3f113d258b4aad2121ea4d20b1954d1503622d13034c1d0acdda1d02de644d0120a5ad01199a7cfae5d68cf3bf536cf1dfdd8cef6e7c1ceef7d01ced15b06ceb25a8f
  | 6, 17 => 0xe7e5e327e7c4ab14e79e7be0e747dedde70c202ce6c4556ee6a6833de6817028e65dfbf7e65b9d67e653c9ade61b7a71e6157938e607588fe59abcebe5912eede534f360e524e7cde4e28d35e4503181e40e1538e40bd24ce3d52045e3b8beb7e39933fee38d7cf1e3602212e34abd51e33a1f45e307a4f4e2b47150e24f52dee24e1404e245c790e225a0bfe1f925fae1d275e3e1132f28e0fcd00ce0e2e707e074289fe051b426e04ef02fe04c12a8e04bb649e0386beadfcee44adfc241f9dfb89aacdf7ada8adf42654adead62f0ddd4bbbfdd7fc5f5dd556aa8dd4895a6dd36e4eadd353634dcfcac01dcbeebdfdcb48f5cdc64384adbab001bdb9e956d
  | 6, 18 => 0xf6368631f5e96914f5d234cff5ca5195f5835670f50b7ac5f5033515f4d9ecb7f478a77ef431fcf7f3d5b0c4f38c241bf2d6cab2f2c55599f2af5740f2aa4d29f28ce414f256a0cdf25476f9f20c8d15f1d65012f1a5997df19c4743f17f2a4af1760e4cf109eb8ff0e34746f0de6233f0809037f05f7c13f040754aefbe538aeed09412eeca7922eeaafaf7ee94b720ee6f66a7ee27589bedbead41edb68a1aed6a6748ed403444ed2b754eed1ecaeced173005ecedc7f0ec292ce5ebfa062fead9fdb3ead2cee1ead2c053eacab9d2ea5dfd7ce9fa40a2e9e79f01e9b6660fe9804419e978a5ede89de410e8943cebe86bd98de856ab96e830a922e8087e3c
  | 6, 19 => 0xffebcb5fff882422ff5f7167ff3c51d0fed868cefec00f7cfe9714fffe6b19b2fe2fc85afdc8b306fd860bacfd653be7fd30928afd223201fcbfa0a9fcb8b856fca382bcfc9d0594fc58a00bfc45a9d0fc045832fc0420d1fbff014afbf06a85fbe0be6dfbd69b6efbc4353cfbaf2b07fb8513c6fae112a9fac3b2eefa9b3f43fa9898cefa80bd5efa72a3bafa6844a9fa3c44c0fa20467cfa1a77f5fa0c2d95fa0656cff9fbead3f9f77045f9b5b57ef973de09f95cb629f924d62ef919907ef8dde8acf8c2f0bff84faabdf807c443f7f7c9fcf7b6b50ff77f6e05f728a104f6f6d772f6979228
  | 7, 0 => 0x17019fdc16da8b0f15fc966e15e7169a159fdd6e1591b07a158dfdcc157f5514155ce7de14da073c14501b7e13f04d2b13a4c8d91368e6a612e3eec312d358fd11d9147d10c68f3a10877f100fe501130fc770d10e3f29530e31fe6c0e2c145f0e0bfe4b0de813b90de7df710d8d18330d6fd83d0cdcbfac0cc883210c40a1d30c076f2d0bc379b30bb2a70b0b5cbab70a91e3420a20d1010a154df509eedb4308d58d9a0868e51506f8bd6406b4283b06a815230652e92806199eef04f9368d04c3c981044b9a710438395403b933c803691b930353fb780336bb8202d86edd028facb101e41728012ff42d00d6ba3900c7368e0060a4f100410e9300036e50
  | 7, 1 => 0x2e36356d2e0ebae82e0a06bc2de06ae12cf6ead22cc06d712c9017ea2c3c2ef52ba53df42adad7442aa341192a64c9092a56ffdb2a4cf9df2a4789132a140a4b29cc76da29566118291c484a279b11302712f18a2708bf4026ca6ecb2646248025ad09a323b408a9239ed24f234433722312cad4229b70a4224e2fc921e9e55121bafd0620fec7bd2084677e2020335520170cbb2013dd241ff75add1f5d98951f5895b51ebbc7fe1eac91451e5d82ea1d70e6021d500fcb1d01a1091cf98a011cce6d5a1c9ca70a1bd630c31b1cd72c1b06a7491ac3ec721ac18ce01ab474641a1e1dce19a3f21b197aebee195ac5ff1940d25419181ea518a376aa174e6197
  | 7, 2 => 0x4293be18427b9ebf4260b93941e4e9c041224f0040a0c0f2408bb97f407147b03fdb71ed3f074be33efebc5d3ede2b543ed2bc743ec0eb5e3dd727943da18b1d3cf7e42b3c999f173c3ba5483bf723813aeb3e263acd987f3a7deab83a51eacf3a0d165439f6e6713992de3f3977a1dc38de045d384236a83817ed5937abcd053752931137390c443733800436f5cea4363ea0bf3500f0fa34f079c034d4f11134ce2f2834901c96348294743458409a344d270633d950b23341d9a733352a4932c7f4663245024f3219026631d42deb317a3987316df3dd314494fb30ebf21430608bdb2fd3f9992fbdc9b62fac95dc2eb0c5532e8e2d512e6a0a942e664a2d
  | 7, 3 => 0x57b68b4f574e292056e4c72a56ce9747569c0c2d55d9716d557abcb1554acb825548aee355286a1d55051bca54c47c1952ff57d252bead63529a7f28517146765167cd6c515430d0513237be5124d7dc50ae45ee50a43cf64fcdd1c44fbc899c4f246daf4ed43b7f4eabdec14e9cd5044db83a234d73d5954d11e3194cccdad34bfb4c3b4be729fa4b6f30ef4b4ae3804b27b88f49d0b30748b394a2488ef4d54852b2fd4819b5bd4810444f47346c5b4724aab546ecf04046c0f05746b577e646a671934657c6c246025d4e45899ee445855553454f66e144e8fe0744beabab44787db04463b849441ecddf43ea82e843cf73df43c44d2d435caf9d432a279e
  | 7, 4 => 0x7063da3170585f046ffe11716fc3b5cc6f6b5be16f0a91e26ec29a046e51e6666e28f4d16e1f086e6dc929406d8a14846cc4fbe86bf57e186b99920d6b7485da6b6d06266b5e29756b47f9926a4add8f6a090d3d686708a8683b08bf67d51b3e6792710b67035e496666fa1f6616008365e12fb765a20698659e3a276568570f64c2274763f7cd6663e3779e6325410c62ce2b1d62b2378362b20a1861b9d10a6191650a6106e5dd6055de8d602f6f5a5fe2ec705f6186d85ebc9a965eb59f145e5e55825e3fafe85dc9f9d05cd79dab5bdefcb95bdbba5e5b9e0d005b75927c5ae762a959cd143859cb9d27597afee259206ba1590d583a589270d957ce4385
  | 7, 5 => 0x8638627485dcdae6852166c1849e699d846a0a0a8458963783cfc13f83b2814983a70ccc83467d858333e972831f807982e80c8e82e0e51181d68e2381a7a2db80f08819808a8eda802ffdab8014f4177fede8257e6092157e4a996a7e1df2267e007b527da070c97d4e94aa7d3b66707d25e6bd7c3937ae7c2515ef7b62037b7b599e377b422a8c7ae7160d7ac742837a9a84097a83f2d77a0c894179d1f5dc79b4b5e6795180ae78ad79a37826c03477bf137f7773e10e7716073176f8c73b76c2c74b74ba5f89741bfee37383db47737d85327373bd037335fce1731577ef72ecf2cc72dcc2ed725ec2797257cebc72274a8c718140077109bc1970ad54ce
  | 7, 6 => 0x9dd616049d79396c9d25f65a9c90aff19be5b8609b9d1d5a9ab7efac9aa8ec559a3a991f9a2645809a09efa999f6b1b599dd9aca99ac9e57984efabd981a8fbf980b843197ea1b9d970475319691d7889662dc61965ec548962fb244955680e695327ccb948258e5942378e493d5e8dd931a93be927b31d39257933692263c0991b101dd914f638a90b299f99060c6da90535dc99015f7a19009f16c8ff8e6528f89111b8f28ea918f084f948ea719558e89078f8e2dc6118d4448e88d3cf7a78d0ffddc8c6510fe8c3875ca8c35c4f78bbdf5228ba0b52c8a8805ea8a60d5cf89a92253881bbd8988071dbe87ed1f4e87db1dd5876d70e286e590be8662fb77
  | 7, 7 => 0xb277a1dab1f9aa30b1d349e6b18409d4b10f9177b04fbf60b0398f7db03219afb0142933b0050adaafd93876ae9fa7cbae84dfb4ae29c769adf49517add08d75ad4c55b8ad3b9333ad380d8aad1acd94ad061b83ac6e6b4cac4e87a0ac2eb2d4ab6dd8beab4c298cab149ecaaad2c5a2a9cbd429a99fd440a8da9b51a8903ae1a87dd6cea8515acca816d6f7a651f3fda63bc41aa60b72aaa5bc7f85a5771cdaa56c0001a54f0acfa4ffe906a3960552a37fd56fa33532b4a2d3fe88a2577732a22e638ca1e4e598a1a0dc57a18f0c7fa108f444a09a3470a09204afa08fa2eba06594479fa2f9879edcd3239e5d4a479e5110449e26c2869e190b949e0b8372
  | 7, 8 => 0xc8ea75d6c8bc1351c8901368c81a3cacc72c4052c6278140c5bd7ac7c5a945c4c52d7750c4df7e10c4dd5b2fc498b4f3c48117bec47051a7c35efe00c31ee260c2e0e9d6c1c29250c12f2195c0d024f1c09dea4ac024fb2bc015c6afbfcb28acbf8a7398beff8efdbe82f696be6110fdbe56f6adbe45c73ebde62b99bdd29142bdb330c0bd3828d2bc3a921ebbff4f8abb9cb4cfbb920fedbb7154c2bae1b2adbad819c4ba756dd7b9c91325b96860c7b8e5c5a5b8be47cbb8a857b9b83df343b827c360b82792ccb825c402b7d64162b7ce58d8b71ac66cb6fb7880b6e696feb6ac9533b6970836b55abffeb549f4efb3997487b313b80cb2c0f985b27e03f5
  | 7, 9 => 0xdcf592e0dcced7c4dc60f330dc5212eddb34632ddaef8eb2dad2684edaa66865da70bb82da6193eada3681c8d9b80babd9a1dbc8d969283bd94fd760d924799bd9183f98d7d9f036d717d1f4d6553734d64caa49d645b68cd5b6f79fd5a42fe4d4e50f83d4cce91cd456d064d43b11edd3f81c5dd3a88a53d3259ac6d25ade2cd230a453d1e8f524d1b83b88d17f2342d12a0bb5d1241eead1202538d0b671f7d028772fcfeb68e2cf42ac47ceeffb72ce5802ebcde1c312cdc2e1becd99213dcd28a3efcd1a0691cce7e4cbccdeb539ccde6d14ccd822a0cccdb1f3ccbae2aacc576bd1cc3c94e0cc03978acba66481ca5e17e6c9f7ef36c9a4c1e7c99b7d26
  | 7, 10 => 0xf59f4918f4fa8aadf4f5115ff4b6c0eaf43f5995f432769ff4168e98f3ef82caf3db2703f3983173f3913db6f2e8d555f184d398f11f3858f098d230f040754aefddfad6ee9cd90bee7f9915ee47ca5bee22d52dedbb1116ed813fdaed69d689ed484213ecc0d984ebceac3cebc56f1feb631b23eaff1a92eac16df2eabab195eab2558fea063cdae9f1b767e998044ce9937253e8a0c683e7793745e735c8bce6f22dbbe6d783a8e593c427e567c43ee5292cb6e464cb2de39f6d89e388f41be369d59be2ff1316e2f3d800e245c790e237fda9e18fdf17e1832cd0e15538c5e049d22adf679b93deb2413adead62f0de8ca654ddd3771bdd9263c7dd4895a6
  | 7, 11 => 0xff9a0727ff3c51d0ff0c7c2ffe79b710fe6b19b2fe525650fcb9aa9efcb65cd8fc45a9d0fbaf2b07fba95028fb7f7199fa925800fa0d2672f9fa6e2df9f77045f9e12689f9d1c014f99db6f8f95820c1f941f0def9142fe4f87ff0f8f821172af81160b4f7e95c25f7c973cef7c73f88f7aafa6df785d0d7f7476b78f73944c0f6470184f5f9d2ca
  | 8, 0 => 0xe388f41bdf0605d7daef8eb2da6193ead717d1f4cd1a0691ca5e17e6c8bc1351c8901368b313b80ca097e2039c90aff192263c0990717f2f7dacd9be7d4e94aa60d528e860128e285f6186d85ae762a9569c0c2d4e9cd50441e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10101010f0f0f0f010101010f0f0f0fe0e0e0e000000000e0e0e0e00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0c0c0f0f0c0c0f0f00000f0f0000f000f000f000f000f000f000f000f00f000c000f000c000f0000000f000000e0e0e0e000000000c0c0c0c00000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c000c000c0c0c0c0c000c00f000c000f000c000f000c000f000c00f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000c000f000c000c000c000c000c00e0e0e0e0e0e0e0e0000000000000000f0000000f0000000f0000000f000000c000c000c000c000c000c000c000c00
  | 0, 2 => 0xf0f0f000f0f0f000f0f0f000f0f0ff000f000f000f000000000000000000e0e0a0a0e0e0a0a0c0c00000c0c0000f0f0c0c0f0f0c0c0000000000000000f000f000f000f000c000c000c000c00e0e0e0e0c0c0c0c0000000000000000f0e0e0e000000000f0e0e0e00000000f0a0a0a000000000f0a0a0a00000000
  | 0, 3 => 0xe0a0e0a0c000c000e0a0e0a0c000c00c0c0c0c000000000c0c0c0c000000000000000000000000f0f0f0f0f0f0f0ff0c0c0c0f0c0c0c0f0c0c0c0f0c0c0cc0000000c0000000c0000000c000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f000f000000000000000000e0e0e0e000000000e000e0000000000
  | 0, 4 => 0xf0e00000f0000000f0e00000f000000f0e0f0e0f000f000000000000000000f0c0f0c0f000f000c0c0c0c00000000a0a0a0a000000000a0a0a0a00000000f0f00000f0f00000c0c00000c0c0000f000f000f000f000f000f0000000000e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000000000000000000
  | 0, 5 => 0xe000e00000000000e000e0000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cf000f000f000f000e000e0000000000e0e0e0e000000000000000000000000c0c0c000c0c0c000c0c0c000c0c0c00f0e0e0e0f0e0e0e0000000000000000c0c0c0c0c000c000c0c0c0c00000000c0c00000c0c00000c0c00000c0c0000
  | 0, 6 => 0xe0e0e0e000000000f0f0f0f00000000f0000000f000c000f0000000f000c0000000000f0f0f0f000000000f0f0f0f3030303030303030303030303030303e0e0e0e000000000e0a0e0a00000000c0c0c0c0c0c0c0c0c000c000c000c00f0c00000f0c00000f0c00000f0c000030f030f030f030f030f030f030f030f
  | 0, 7 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0ce0e0e0e0e0e0e0e0a0a0a0a0a0a0a0aa0a0a0a0a0a0a0a0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0000f0f00000f0f00000f0f00000f0f00f000f000f000f000f000f000f000fa0a0a0a0a0a0a0a0808080808080808c0c0c0c0c0c0c0c0000000000000000
  | 0, 8 => 0xf000f00000000000f000f0000000000f0f0f0f000000000f000f000000000000f000f0f000f00000f000f0f000f00f0f0f0f000000000f0f000000000000f000f000f000f000f0000000f000000f0f00000f0f0000000000000000000000000000f0f0f0f000f000f0f0f0f0ff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 0, 9 => 0xc030c030c030c030c030c030c030c030000000000f000f0f0f0f0f0f0f0f0ff0f00000f0f00000e0e00000e0e00000000f0f0f0f000000000f0f0f0f0000f0a00000f0a00000f0a00000f0a0000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f00000f0f00000f0000000f000000f0f0f0f0f0f0f0f0e0e0e0e00000000
  | 0, 10 => 0xf0f0e0e0f0f0e0e0000000000000000f0f000f0f0f000f0f0f000f0f0f000f3030303030f030f03030303030f030ff0f00000f0000000f0f00000f000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0ce0e0e0e000000000e0e0a0a00000000e000e000e000e000e000e000e000e00f0f0f0f000000000f00000000000000
  | 0, 11 => 0xc0c0c0c0c0c0c0c0c0c00000c0c0000c0c0c0c0c0c0c0c0c0c0c0c00000000f0e0f0e0f0e0f0e0000000000000000f0f0f0f0c000c000f0f0f0f0c000c00f0f0f0f00000000000000000f0f0f0ff0f0e0e0f0f00000f0f0e0e0f0f0000e0e0000000000000e0e000000000000a0a0a0a0a000a000000000000000000
  | 0, 12 => 0xf000f0f0f0f0f000f000f0f0f0f0ff0f0f0f0c000c000f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f0f0f0ff000f000f000f000e000e000e000e00c0c0c0c0c0c0c000c0c0c0c0c0c0c00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ca0a0a0a0a0a0a0a0a000a000a000a000000f0000000f0000000f0000000f00
  | 0, 13 => 0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0af0f00000f0f00000e0e00000000000030c030c030c030c030c030c030c030c3030303030303030c0c0c0c0c0c0c0c10101010f0f0f0f030303030f0f0f0fa0a0a0a0a0a0a0a0a0a0a0a000000005050505050505050505050505050505a0a0a0a0a000a000a0a0a0a0a000a00
  | 0, 14 => 0xf0f0f000f0f0f000f0f0f000f0f0f00f0f000000000f0f0f0f000000000f0fe0e0e0e000000000e0e000000000000a0a0a0a0a0a0a0a0a0a00000a0a00003030c0c03030c0c03030c0c03030c0cf0f0f0f0f000f000f0f0f0f0f000f00c080c080c080c080c080c080c080c08f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 15 => 0xf0f00000f0f000000000f0f00000f0ff0f00000f0f00000f0f000000000000f0f0f0f000000000c0c0c0c00000000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff0e0f0e0f000f000f0e0f0e0f000f00f0f0f0f0f0f0f000000000000000000a0a0a0a000000000a000a0000000000f000f00000f000f0f000f00000f000f
  | 1, 0 => 0x1010101010101010101010101010101f0f0f0f0f000f000f0f0f0f00000000e0e0e0e0e0e0e0e0e000e000e000e00c0c03030c0c03030c0c03030c0c0303c0c0c0c0c0c0c0c08080808080808080000f0f00000f0f0f0f00000f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f030f000f030f000f0f0f000f0f0f
  | 1, 1 => 0xe0e0e0e0a0a0a0a0e0e0e0e0a0a0a0ae0e0e0e0e0e0e0e0e0e00000e0e0000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f00000f0f000000f000f000f000f0f000f000f000f00c0c0c0c0c000c000c000c000c000c00f0f0e0e0f0f00000f0f00000f0f0000f000f000f000f00000f000f000f000f
  | 1, 2 => 0xf000f000f000f000c000c000000000000f000f000f000f0f0f0f0f0f0f0f0f1010101030303030101010103030303e0e00000e0e00000e0e00000e0e0000f0f0f0f000000000c000c00000000003000300030003000300030003000300e0e0e0e0c0c0c0c0a0a0a0a00000000f0a0e0a0f0a0e0a0f0a0a0a0f0a0a0a
  | 1, 3 => 0xc0c0c0c0c0c0c0c0303030303030303f0e0e0e0f0e0e0e0f0e0e0e0f0e0e0e00f000f000f000f000f000f0f0f0f0f00f0f00000f0f00000f0f00000f0f00f0000000f0000000f00000000000000a0a0a0a000000000000000000000000f000f000f000f000f00000000000000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 4 => 0xf0c0c0c0f0c0c0c0f0000000f000000c0c0c0c030303030c0c0c0c03030303e0e0e0e0e000e000e0e0e0e0e000e00e0e0e0e0e0a0e0a0e0e0e0e0e0a0e0af000e000f000e000f000e000f000e0030303030f0f0f0f030303030f0f0f0ff0e0f0e0f000f000f000f000f000f0030303030c0c0c0c030303030c0c0c0c
  | 1, 5 => 0xf0f0000000000000f0f000000000000a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0b0030f0f00030f0f00030f0f00030f0ff000f000f000f000f0f0f0f0f0f0f0ff0e00000f0e00000f0e00000f0e0000f0c0f0c0f0c0f0c0000000000000000f00000f0f00000f0f00000f0f00000f00000000f0f0f0f0f0f0f0f00000000
  | 1, 6 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0fa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0000f0f00000f0f03030f0f03030f0fa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0fc0c0000000000000c0c00000000000000003030000030300000f0f00000f0ff0f0f0f0f0f00000f0f0f0f0f0f0000
  | 1, 7 => 0xf0a0a0a0a0a0a0a0f0a0a0a0a0a0a0aa0a0a0a0a0a0a0a000a000a000a000ae0e0a0a0e0e0a0a0e0e0a0a0e0e0a0af0f0f0f0f0a0f0a0000000000000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0af0f000f0f0f000f0f0f00000f0f00003030f0f03030f0f03030f0f03030f0ff0f00000f0f00000f0f00000f000000
  | 1, 8 => 0xe0e0a0a0e0e0a0a0000000000000000f000f000f000f000f000f000c000c00f0f000f0f0f00000f0f000f0f0f0000f0f00000f0f00000f0f000f0f0f000fc0c0c0c0c0c0c0c0c000c00000000002020202020202020202020202020202a0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f00f000f000f000f000f0000000f0000
  | 1, 9 => 0xf0f00000f0a00000f0f00000f0a0000c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0fa0a0a0a080808080a0a0a0a08080808e0a0a0a0e0a0a0a0e0a0a0a0e0a0a0aa0a0a0a000a000a0a0a0a0a000a000a0000f0f00000f0000000f0f00000f003030303030303030303000003030000a0a0a0a0a0a0a0a0a0000000a000000
  | 1, 10 => 0xf0f0000000000000f0ff0f0f0f0f0f0f0f03030303030303033030303030303030000000000000000a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0000f0f00000f0f00000c0c00000c0ce0e0e0a0e0e0e0a0e0e0e0a0e0e0e0af0f0f0f0f0f0f0f00000f0f00000f0f0000f0f00000f0f0000000000000000
  | 1, 11 => 0xf0c00000f0000000f0c00000f0000000000f0f00000f0f000f0f0f000f0f0fa0a0a0a0a0a0a0a0f0a0f0a0f0a0f0ac0c0c0c0c0c0c0c0c0000000c00000000000000f0f0f0f00000f0f0f0f0f0ff0f00000f0f00000f0f00000c0c00000000000000f000f00000000000f000ff0f0f0f0f0f0f0f0c0c00000c0c0000
  | 1, 12 => 0xf0a0a0a0f0a0a0a0a0a0a0a0a0a0a0af000f0f0f000f000f000f0f0f000f00e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0ff0f0f0f0f0000000f0f0f0f0f000000f000000000000000f000000000000000000000030303030000000003030303f0f0f0f00000f0f0f0f0f0f00000f0f0000f0f0000000000000f0f00000000
  | 1, 13 => 0xe0e0a0a0e0e0a0a0a0a0a0a0a0a0a0af000f000f000f000f000f0f0f000f0ff0000000f0f00000f0000000f0f0000f0a0a0a0f0a0a0a0f0000000f000000f030f030f030f030f030f030f030f03f0f0f0f000000000f0f0f0000000000a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0ac0c0c0c0c0c0c0c0c0c0c0c0c0c0000
  | 1, 14 => 0xf0f0000000000000f0f0000c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0ff0f0f0f0f0f0f0f0f0f000000000000a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0ea0a0a0a000000000f0f0f0f000000000000000000000000f000f000f000f0000000000c0c0c0c000000000c0c0c0c3030303030003000303030303000300
  | 1, 15 => 0xf0c0f0c0f0c0f0c0f000f000f000f005050505000000000505050500000000f000f000f000f000a000a000a000a001010101010101010f0f0f0f0f0f0f0ff0000000f000f000f0000000f000f00f0a0a0a0f0a0a0a000000000000000000a0a0a000a0a0a000a0a0a000a0a0af0f00000f0f0f0f0f0f00000f0f0f0f
  | 2, 0 => 0xf0f0f0f00000000e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0af0f0f0f0f0c0f0c0000000000000000a0a0a0a0a0a0a0a0f0f0a0a0f0f0a0ac0c0c0c0c0c0c0c0c080c080c080c08f0f0f0f000000000f0f0a0a00000000f0f0f0f0c0c0c0c0f0f0f0f00000000f0f00000f0f00000f0c00000f0c0000
  | 2, 1 => 0xf0a0e0a0f0a0e0a0f0a0e0a0f0a0e0a1010101050505050101010105050505a0a0a0a0a0a0a0a0e0e0e0e0e0e0e0ec0c0c0c0c0c0c0c0c0c08080c0c0808f000f0f0f000f0f0f000f0f0f000f0ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0ef0300000f0300000f0300000f030000f0f0f0f000000000f0f0f0f0f0f0f0f
  | 2, 2 => 0x50505000505050005050500050505c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0000000000000000c0c0c0c0c0c0c0cf0f0c0c0f0f00000f0f00000f0f0000a0a0a0a000000000f0f0f0f0f0f0f0ff0e0a0a0f0e0a0a0f0e0a0a0f0e0a0af0f0f0f030303030f0f0f0f03030303a0a0a0a000000000a0a000000000000
  | 2, 3 => 0xf0f0f0f0f0f0f0f0f0000000f000000e0a0e0a0a0a0a0a0e0a0e0a0a0a0a0ac0c0c0c0f0f0c0c0c0c0c0c0f0f0c0ca0a0a0a0a0a0a0a0f0f0f0f0a0a0a0aa0a0a0a000000000808080800000000f0c0f0c000000000f0c0f0c00000000e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0ff0000000f0000000f0f00000f0f0000
  | 2, 4 => 0x5050505050500000505050505050000e0e0a0a000000000e0e0a0a0000000000000000f000f00000000000f000f00a0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e0000f0f0f0f0f0f00000f0f0f0f0f0fa0a0a0a0f0a0f0a0a0a0a0a0f0a0f0ac0c0c0c00000c0c0c0c0c0c00000c0c00000000000000000000f0f00000f0f
  | 2, 5 => 0xc000c000c000c000000000000000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0ff0f00000f0f00000f0a00000f0a0000f0f0e0e000000000f0f0e0e00000000f0f00000f0f00000f0f00000a0a0000f0c0c0c0f0c0c0c0000000000000000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0f0f0f010101010f0f0f0f01010101
  | 2, 6 => 0xe0e0e0e0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0000000f0f0f0f000000000000f0f00000f0f00000f0f0f0f0f0ff0f0c0c000000000f0f0c0c00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f03030f0f03030f0f03030f0f03033030000030300000303000003030000f0f0f000f000f000f0f0f000f000f00
  | 2, 7 => 0xc0c0c0c0c0c0c0c0c0f0c0f0c0f0c0fa0a0a0a0a0a0a0a00000a0a00000a0a0000f0c00000f0c00000f0c00000f0ca0a0a0a0a0a0a0a000000000a0a0a0ae0e0e0e0a0a0a0a0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0000000f000000000000000000000000f000c000f000c000f000c000f000c
  | 2, 8 => 0xf0f0f0f000000000f0f0f0f030303033030303030303030f0f0f0f0f0f0f0f2020202020202020000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c000c0000000000e0e0e0e000000000e0e0e0ee0a0e0a0e0a0e0a0a0a0a0a0a0a0a0af0f0f0f0f0f00000f0f00000f0f000000f000f000f000f0000000000000000
  | 2, 9 => 0xe0a0e0a0e0a0e0a0000000000000000f0c0f0c0f000f000f0c0f0c0f000f00f000f000c000c000f000f000c000c005050505050505050000000000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef000f000f000f000f000f000f000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0ac0c0f0f0c0c0f0f00000f0f00000f0f
  | 2, 10 => 0xf0f0f0f000000000f0a0f0a00000000a0a0a0a0a0a0a0a0202020202020202f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ee0e0a0a0a0a0a0a0e0e0a0a0a0a0a0af0f00000f0000000f0f000000000000a0a0a0a0a0a00000a0a0a0a0a0a0000c0c0c0c0c0c0c0c0c0c0c0c08080808f000f000f000f000f000f000f0f0f0f
  | 2, 11 => 0xe0e0e0e0e0e0a0a0e0e0e0e0e0e0a0af0f0f0f0f0f0f0f0f000f0000000000e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a5050505040404040505050504040404c0c08080c0c08080c0c08080c0c0808000000f0000000f0000000f0000000f1050105010501050105010501050105f000f000f000c000f000f000f000c00
  | 2, 12 => 0xf0f0f0f0f0f0f0f0c000c000c000c00f0f0f000f0f0f000000000000000000f0f00000f0f00000f0f0f0f0f0f0f0f0000000000000000f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0f0f0c0c0f0ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af000a000f000a000f000a000f000a00f0e0f0e000000000f0e0f0e00000000
  | 2, 13 => 0xf000f000f000f000f000f0000000000000000f0f0f0f000000000c0c0c0cf0c0f000f0c0f000f0c0f000f0c0f00a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0000f0a00000f0a00000f0a00000f0af0f0000030300000f0f00000303000000f000f000f000f000c000c000c000cf0c00000f0c00000c0c00000c0c0000
  | 2, 14 => 0x50f0f00050f0f00050f0f00050f0f0000f0f000f0f0f00000f0f000f0f0ff0c0c0c0f0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0f0f0f0f0000000000000000f0f0f0f0c0c0c0c0000000000000000e0e0a0a0c0c00000e0e0a0a0c0c0000f0f0f0f0f0f0f0f0c0c0c0c000000005050505050005000505050505000500
  | 2, 15 => 0x303030303030303f0f00000f0f00000f0f03030f0f0303f0f0f0f0f0f0f000f0f0f0f0f0f0f00a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0f5050505050505050505000005050000e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0af0a0a0a0f0000000f0a0a0a0f000000f0f00000f0f00000c0000000c000000
  | 3, 0 => 0xf0000000f0000000f0000000f0000f0f0f000f0f0f000f0f00000f0f0000e0a0e0a0e0a0e0a0c000c000c000c00f0f0c000f0f0c000f0f0c000f0f0c00a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a000000000000000000000000f0f0f0f0000f0f00000f0f00000f0f00000000f0f00000f0f00000f0f00000f0f0f0f
  | 3, 1 => 0x303000003030000030300000303f0f00000f0f000f0f0f00000f0f000f30303030000000003030303000000001010101010101010505050505050505a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f1010505010105050101050501010505c0c0c0c0c0c0c0c0c0c000000000000303030303030303030f030f030f030f
  | 3, 2 => 0xf000f000f000f000f000a000f000a00f0f0f0f0f0f00000000000000000000d0d0d0d0c0c0c0c0d0d0d0d0c0c0c0cc0c0c0c080808080c0c0c0c08080808f0f0c000f0f0c000f0f00000f0f0000a0a0a0a0a0000000a0a0a0a0a000000a0a0a0a0b0b0b0b0a0a0a0a0b0b0b0bf0f0f0f000000000f0f0f0f000f000f
  | 3, 3 => 0x303030303030303030303030f0f0f0ff0f0f0f000000000f0c0f0c0000000000f030f000f030f000f030f000f030ff0f0f0f000000000e0e0e0e00000000f0f00000f0000000f0000000f0000005050505050505050500050005000500f0f0f0f0f000f000f000f000f000f00e0a0e0a000000000e0a0e0a00000000
  | 3, 4 => 0xc000c000c000c000c000c000c000c3030000030300000f0f00000f0f0000f000f000f0f0f0f0f000f000f0f0f0f0000f0f00000f0f00000f0000000f00f0f0f0f000000000f0f0f0f00000f0fc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0000c0c00000c0c00000c0c00000c0cf0000000f0000000c0000000c000000
  | 3, 5 => 0xe0e0e0e0e0e0e0e0e0e0e0e00000000a0a0a0a00000a0a0a0a0a0a00000a0a5050505050505050505050500000000a0a0a0a020202020a0a0a0a02020202f0f00030f0f00030f0f00030f0f0003f0f0f0f0f0f0f0f00000000000f000ff000f000f000f000f000c000f000c00f0c0f0c0f000f000f000f000f000f00
  | 3, 6 => 0xf000f000f000f000f030f030f030f03000000000000000000f000f000f000ff0f00050f0f00050f0f00050f0f0005e0e0e0e0e0e00000e0e0e0e0e0e00001010101010101010303030303030303f0f00000f0c00000f0f00000f0c0000505050500000000000000000000000030303030303030303030f0f03030f0f
  | 3, 7 => 0xa0a02020a0a02020a0a02020a0a0202f0f000c0f0f000c0f0f000c0f0f000c0000f0f00000f0f0f0f0f0f0f0f0f0fe0e0e0e0a0a0a0a0c0c0c0c00000000f0f0f0f0f0f0f0f000000000f0f0f0f00000000f0f0f0f0000000000000000f0f0f0f0f0f0c0c0000000000000000f0f00000f0f00000f00000000000000
  | 3, 8 => 0xf0f0f0f000000000f0f00003030303030303030303030300000000f000f030f000f030f000f030f000f030000000000000000f0f0f0f0f000f0000f000f000f000f000f0f0f000f0f0f1010101000000000101010100000000f0f0f0f000f000f0f0f0f0f000f000f00f000f00000000000f000f00000000
  | 3, 9 => 0xf0f0f0f000000000c0c000000000000c0c0c0c0c080c080c0c0c0c0c080c08f0f00000f0f0c0c0f0f00000f0f0c0ca0a0a0a000000000a0a0a0a0a0a0a0af0f0f0f000000000f0f0c0c00000000c0c0c0c0c0c0c0c0c0c0c000c0c0c00f000f000f000f000f000f000a000a00f0c00000f0c00000f0000000f000000
  | 3, 10 => 0xe0e0e0e000000000a0a0a0a00000000f0f0f0f0f0f0f0f000f000f000f000fa0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f101010101010101000000000000000000f000f000f000f030f030f030f030ff0f0f000f0f0f000f000f000f000f00f0f00000f0f00000c0c000000000000a0a0a0a0f0f0f0f000000000f0f0f0f
  | 3, 11 => 0xd0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c003000300030003000300030003000300000000f0f0f0f000000000f000f00a020a020a020a020a020a020a020a0200000000f0f0f0f030303030f0f0f0ff000f000f000f000c0000000c000000f0f0f0f0f0f00000f0f0f0f000000003030303030303030300030003000300
  | 3, 12 => 0xf0f0f000f0f00000f0f0f000f0f0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0af0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0000000000000000505050505050505f0a0f0a000000000f0a0f0a00000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c5050505050505050404040404040404
  | 3, 13 => 0x505000005050000050500000505f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0af0f0a0a000000000f0f0a0a00000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf0f0f0f0c0c00000f0f0f0f0c0c0000f000f000a000a000f000f000a000a00f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a
  | 3, 14 => 0xf0f0c0c0f0f00000f0f0c0c0f0f0000f0f00000f0f00000a0a00000a0a0000c0c0c0c0c0c00000c0c0c0c0c0c0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0bf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0af0f00000a0a00000f0f00000a0a0000
  | 3, 15 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0cc000c00000000000c000c0000000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0000000000000000f000f00000000000000000000000000f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0000000050505050000000005050505
  | 4, 0 => 0xf0f0f0f0a0a0a0a0000000000000000f000f000f0000000f000f000f000000c0c00000c0c00000000000000000000f0f0f00000000000f0f0f0000000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c
  | 4, 1 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0cf0a0f0a0f0a0f0a0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0cf0f00000c0c00000f0f00000c0c0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000050005000500050005000500050005a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ff0f0000000000000000000000000000
  | 4, 2 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0f0f0f000000000a0a0a0a00000000c0c0c0c000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x9004080010000241f0780040001d0240602100d0701b0681950000c060050590000180805c0040340c02016049400034030541440000d0301304900004409020004000100240f0010000300e0040040000d0300b0290000240801c004000020180500100001003004004
  | 4, 0, 1 => 0xd0082e0010000302d0142c4000090182b001000024060200040000d024080a9000024290900040000e0182800100d024050581250002701808001000040090141940000901805099009014250900050000d00c23049000024060141940000c00c0105100003022084204
  | 4, 0, 2 => 0x300602026400031018080010000240603c00400009018300010000300602c0040000c0bc050990000081e090004
  | 5, 0, 0 => 0xd0d8050680050000d024080f80050000d024050643d50000d0383c0a000503403024050001260001d00c060143b50000c018080e80050000c018050e80050000d00c230e43850001d00c090180550000d0081e0680050000c018080001650001d0dc0c00c055000360141a0d40050000d0081a0d00050000c00c330c8005
  | 5, 0, 1 => 0x90f0080d40050004a0300308420500003124060140050000c00c480142c500003024050040050000c11c1a0d01950000c00c010003850000c0883c0142050000c10c060140050000c1183c0141650000c0141a1140050000c00c290900050004410c050684250000c0141a1041650000c00c061003850000d0243f020005
  | 5, 0, 2 => 0xc00c060140050000c00c5201400500009018510140050001d030030140150000903c1a0d400500009140050681650000d0243c0200050000d030080580a50000c024060200050000d0304f0680050004e030470141a5000030184d0140050000d030030142a5000030141a13000500003014010ec0050004b00c06014005
  | 5, 0, 3 => 0x5c0241e0680050000d00c230e03d50000c00c050685b50000d024080000a50005a00c590140050000c11c050645850000d0240f0680050000d024050901950000c00c0601457500056018050e80050000d0241a1540050000d008400683850005411c050681950000c14c060200050000d030320583d50000c00c06020005
  | 5, 0, 4 => 0x44038050680050000d0243c0ac0050000d024630680050000d00c4d0140a50000c00c3401c0050000c00c33014005000020141a0d400500062030030040050000d0241f0140050000d0303218416500003018051800050000d030510145d50000d00c5f1083d50000c0180504c0050000c0885e0682050000c00c060145d5
  | 5, 0, 5 => 0xc00c051ac0050000d0303f04c0050000c088051a82050000d0241a0d01950000d0240f1a4005000220240506820500046024050681650000d0240f1a00050005600c060140050000c0141a19c19500066024050680050002700c0601400500065030220141a50000c00c060ac0050000c018640140050000d00805068005
  | 5, 0, 6 => 0x1c80d0701b0680060340c0fc080001660000c00c061c40050000c00c060840050004e034090141a50000c11c050681950000c1c0060141650000d1bc0901419500003018340ec005000030186e0140050000d0300504c0a50000d0301a1b400500003024060d00050000d030031b01a5000220141a0ec205000460141a0ec165
  | 5, 0, 7 => 0x7600c05068005034090141b0681960000d0243c03c0050000c088050803d50000c118050583d50000c00c750140050000c00c060c00050000d008051a40050000d030640140a50001d030030183450000d008050f80050000d0243c0c00050000d00c5f1d04250000d0303c02c0050000d00c1a1cc0050000c014070e8005
  | 5, 0, 8 => 0xc0187c0e80050000c00c010d000500009018050001650000c1ec2f0140050000d024050687a50000c118051e41650000c00c0617c0050000c00c5217c0050000d024050645850000c1e0050680050004400c5f0684250000d0c43c02000500077024060140050000c0fc1e0e80050341c024050681960000c00c0603c005
  | 5, 0, 9 => 0xd00c050687f50007e00c5e06820503409014250680060000c00c0801c0050000c1ec060200050000c00c0501c0050000c00c061780050000d02406020005000060143a0ec0050000d0083c0140050000c11c051a4195000030180508c0050000c00c3f1f40050000c11c051a019500009018050e80050000c11805184165
  | 5, 0, 10 => 0xd00c090142a500009018080680050004400c050681450000d00c840680050000c00c3f0780050000d0085f0680050000c00c0620c005000090141a0d41950000c088050902050000c1180509016500072024060140050000d208030141a50008100c060a00050000d0141a2000050000c044030140050001d030060143a5
  | 5, 0, 11 => 0x3018050ec00500003024060200050000d0240821c00500003024060140050000c014010e8005000370300301400500086024050900050000d030850141650000d00c0508c0a50000c00c061f00050000d024050681950000d00c3f08c00502405078240001660000d024050580a50000c0182d0140050000c11c3c014195
  | 5, 0, 12 => 0xc1181a0d01650000d0308b0141a50000d0248a0680050000d03c1a05c0050001d030030180850000d00c280503d50001d0300301805500072040090140050008900c060140050001d034090f00850000400c1e0900050000d010030b80050000d0300506888500003018080ec0050000c11c0f0681950000d0f00805c005
  | 5, 0, 13 => 0xc00c180140050000d00c8e0144250000c118320681650000d024051a41950000c00c1e0001250007e088050682050000d024051a01950000c1f4130683850001d0340903c1a50000c00c062340050000c088060140050008c00c060144250000c0381e0900050000d0300e0b80050000c0881a0d02050340c00c08000126
  | 5, 0, 14 => 0xd0243c0141950000d204030540050000c014930681650000c140050681650000c00c0624800500000024060200040001d034020141a5000090f0060200050000c00c1e2440050000400c060140050000c00c0102000500086024050682050000c00c1f0780050000d0240f0003d50000d240020140050000d0248f020005
  | 5, 0, 15 => 0xd0240f0681950000d030130e43850000c018340e80050000c00c062600050000c01497068205000470141a0ec195034090fc0500016600096030460141a50000c00c1e2540050000c00c060141950000d030032340a50000d00c940145750000d008050003d50000c0380601400500047024050681950000d02429068005
  | 5, 1, 0 => 0xc118050681650000d008050900050000c0141a2742050000d0141a2700050002226c050682050000c088050809a500009078080900050000d0242e0200050000c11c050643d500046124050681650000d0385f0680050000c00c060142650003100c060140050000d0240f09000503003014250900060000c26405068205
  | 5, 1, 1 => 0xd024a403c0050000c28c060140050000c00c3f2880050000c284060140050000c00c1a2800050001100c090140050000d030030689f50000d03003100125000031f4230683850000d030030b81450000c00c060d000500003014070ec0050000d27809020005000030240501c0050007b024060140050000c08805068205
  | 5, 1, 2 => 0x340c00c050581260005400c060140050000c11c050901950000d1bc0903c0050000d030130e03d50000c00c211f400500009018050200050000d29c08068005000030fc1e0ec0050001d030030140750000c00ca60680050000c00c060c800500081030030040050000d024a5014005000030243f0780050007e00c06014005
  | 5, 1, 3 => 0x30180505c0050000c088051a42050000c118051a4165000ab00c060140050000d0141a05c1950000d030082a83d50000d2a405068005000a8030030141a50001d030030fc1e5
  | 6, 0, 0 => 0xd030030b8340018001c80c11c050003d60001d03403068340ed800034030141a2c40060000d15803014000f58000340c14c080900060003100c050683500180003003118050900060000d0301a0d03a0018002c0af0141a0e80060000d03003014ae00180003003018050004260000d00c05068ad0018000340c00c0821c0060000c14c03018050018002b01d034090141a6
  | 6, 0, 1 => 0xd0306f0143a00180003403024340003d60000d2e0030141a0018002dc0c00c060140060000d030032d8340018000303c018050e80060000d03032068000598002d40d030030140060001d0346f00c09015800034030141a2d00060000d03003014b300180d00c090141a0001470000d204032c81a00180003003018400140060000d158050903a00180003003078240d0006
  | 6, 0, 2 => 0xd010030143e0018000340c0c81a0e80060000d204032f42800180003403024050000a60000d030030141a2f18000740d030030f00860000c00cbb01435001800034ba00c050680060000d20403068b90018000740c00c051f41a60001d0340c00c3c0158001280c00c5e0682060000d1f8050683a00180d030af00c050000a700000030060143a001400034030240f068006
  | 6, 0, 3 => 0xd03043068340018000340c318050680060000d00c050ec000298000340c1c0050583d60000d314030141a001800034c400c050680060000d0300330c1a0018000343100c050680060000d030343083a001800034030245f0680060000d03003014c10018000340c0141a3000060000d00c0f0683b001800034030d03b0003d60000d030bf00c050018000340c0143a2f8006
  | 6, 0, 4 => 0xd00c05068ca00180003403014241800060000d030220f005001800030030fc060140060000d03003068c90018000340c00c8a0680060000d230030f0051098000340317c1a0ec0060000d1dc0506817001800034530c4080680060000d030032140500180003403024053200060000d030030140031d8000340c01413090006000620301e0683a0018000340400c051a4006
  | 6, 0, 5 => 0xd03003348050018000340c00cbb0140060000d00c05068d1341800030031781a0002060000d33c030141a0018000340308c1a0003860000d00c49068340018000340c00cce0680060000d030470141a0658000304400c050680060000c00c0533435001800030030147d0003d60000c00c8f0143500180003403024cc0140060000d030030f08d0018000340c014cb0e8006
  | 6, 0, 6 => 0xd0300e014690018000740d030030140a6000af00c05068d70018000340c00c1a358d560000c00c1a0d0350018003500d030030140060000d030532ec080018000340e014280680060001d03477024050698000300311c060140060001d0340c00c0f0698000740d030030d03d60000d150050683a0018000344b00c1a0d00060000d00c5f06800109800034030141a34c006
  | 6, 0, 7 => 0xd0300323c0500180003405068170e80060001d0340c3740301580003403024dc0680060340c0140809000059c00030030141a36c0060000d00c092f405001800034da00c05068006000651280c00c050698000340c00c051a41960000d070030a01a0018000740d0300317c1a60000c11c05068d900180003405068170001660000d03003014680658000340c00cd8068386
  | 6, 0, 8 => 0xd00c09014390018001f8030141a0d40060000c1bc03014350018000340c00c0f0003d60000d0300301442029800034032f4050ec0060000d030031786a001800384030141a3800060000d0300323c08001800034030245e0680060000d0307001461059800034df00c050680060000d00c490c81a001800034030141a3780060000d1bc4b00c050018000340300805068006
  | 6, 0, 9 => 0xd03003068340018001c80c11c05068196000b02bc030141a00180003403014390ec0060000c014b60e835001800030030c81a0d40060000d030030fc400018000348c00c5f0684260001d034090141a059800034031781a0ec006000e400ce30141a0018000340c00ca40140060000d030690d03a001800030030781a38800600086030030141a08180003477024050003d6
  | 6, 0, 10 => 0x4a00c050683b0818002044400c050680060000d00c053601a1098000740d00c0508c1a6000e42bc030141a0018000740d024050683a60000d010030f0050018000340c00c400140a60004a030030146a0818000340c398050680060000c00c0601434001800030031181a0d0006000e50340c00c0500180012803024050682060000c00c34308350018000340c00c5f0003d6
  | 6, 0, 11 => 0xd030a30141a00180003409014000583d60001d0340c00cbd015800030030f0060140060000c00c060141e0018000340c00ce80680060000d03003014e700180003005078240e80060000d0302e0143a0018000340c00c3c2480060000d1581a0d03a0018000740d0141a0e83b600000034090f0080014001c80c11c050900060000d1580301424001800024050201a0d4006
  | 6, 0, 12 => 0x1d0340c00c050e5800034090143a0003d60000d00c09090340018000340c1001a0e83860000d030052d83a0018000340c00c320680060005400c05068350018000343100c051a40060001d0340c00c5e0698000000c00c060200050000c00c3c018080018000347e00c0506800600000030030180500140003003018050002c6030030781a000200e1c000340c1bc03014006
  | 6, 0, 13 => 0xd030030a41a0018000304400c051a40060000d030030f005065800034033b0090140060000d0301306834001800034eb0241a0d00060000d0143a0ec000f58001880c00c1e068006000ea030030141a00180003403090340ec0060000c00c053a4350018000340c0383c0140060005c034090141a0018001c80d0141a05c0060000d00c0508c000f58000300311832068006
  | 6, 0, 14 => 0xc00c05090f10018000740d204030a01a60000d1240506800059800030470141a0801660000d03003178000f58000340c0885e0680060000d00c1a0d0600018000000d0240f0680050000d03003068f00018000340c00c053bc006000030141a05c350018000340c3b8050680060000c00c470141a0658000340901408068006000033b405068350018000340c1c005090166
  | 6, 0, 15 => 0xd124050683a00180003403024053e4006000f800c05068f70018000345400c050680060000d030033d81a001800030031a4340d40060000d0303c0d03a001800030f500c050682060000c00c053d035001800030030147d0900060000d3cc0c00c0500180007472034090141a60000d0100317c1a00180d030030fc05000167000ac0340c3c8050698000340c00c3c260006
  | 6, 1, 0 => 0xd02405068fd001800034ab00c050680060001d00c090141a0d58000740d030050e83d60001d0340c00c240d18000340c00c053a4006000fc0340c00c050018000344b0141a0e80060004a03003014200f58000340c00c0501c0060000c3ec05068350018001280c088050682060341c00ce30141a001c0003403024051a80060000c00c06014000298000340302405000fa6
  | 6, 1, 1 => 0xc00c2e0143500180003404008050680060001d00c050683b0d58000348100c280003d60000d030030141a4158000740d4100c00c0560000d0300340c1a0018000340400c280680060000d00ced0141a001800030050683a0d400600102030030141a001800034030146a0ec00600101030030781a0018000350000c050680060000d030ff0201a0018000340c00cfe0d0006
  | 6, 1, 2 => 0xd03003014f40018000740d030034340560000d030034301a00180003003014930680060000d030031a0340018000350b0141a1800060000c00d0a0180500180003003140050680060000d030030fc340018000350900c050680060010841c0c00c050698000340c00c3e0d00060000d03003418320018000340c00c0f0681960007203409014000f5800034030141a05c006
  | 6, 1, 3 => 0xd230030141a0518000340c00c3f0780060000d4483100c05001800034770240509000600003024050d4000f58004440c00c050900060005a03003018050018000340c00c0f0900060000c00c40068350e180003003014b60d40060000d0c4030f0050018000304400c054400060000d0310f038050018002c0af00c051a40060000d030030150e0018002d41d0340c00c346
  | 6, 1, 4 => 0xc46803014240018000304400c3c0140060000c00d19014350018000340c0141a0e80060000d0300317c240018000740d460030141a60000d03003015170018000740d030030146a6000030143b0d4000f58004580d030034541a60001d03403024050698000351400c050680060000c0880506800081800030460141a000166001130740d030030158000340c3ec05068006
  | 6, 1, 5 => 0xc00d1d0683500180003003078080900060000d030030b8080018004700d030030140060000d1f803014690018001c80c11c1a0d00060340c00c1e000380f5c000345600c1a0d00060000c00c051f51b00180003003018050002060001d034030141a0ed800030032601e0680060000c10c0506835001800034f500c050684260000c118050683a0018000000d00805068005
  | 6, 1, 6 => 0xd088090141a0018000340c00c400683860000d03003014b60018000340901424000166000090141a0d52500180003403015240ec0060000c00c05068070018000340c00c5f1d0006000b000c0506923001800030030f0340d40060000c00c0548835001800034034841a0ec0060000d00c05069201098000340c00c321a40060000d0311f0141a0598000340c00d1e014006
  | 6, 1, 7 => 0xd00c0508c2400180003403024060140060000d024050903a0018000740c00c050d43d60340302405068004a9c00034220141a0ec0060000d024050206900180012c030141a0d40060000d031290201a0018004a00c00c050680060000d024050ac1a0018001880c00c1e1a40060000d03003015270018000340c088051a80060000312405068350018000340c00d26014006
  | 6, 1, 8 => 0xd1bc030243400180003530024050680060000d030034741a001800034090141a3640060000d02405068004bd800030034b81a3c40060000d4b4030141a00180003403018050ec0060000d1500301468001800034050903a0ec0060012c030030141a0018000340c1c01a0d01660000d030430141a0018000352b00c050680060000d030053083a0018000340c00d19014006
  | 6, 1, 9 => 0xd2040e0a01a00180000c46124050680060000c4cc03018050018000340c278030140060000d00c490141a001800034090141a4940060000c1100317c1a0018000353200c1a4c40060000c1ec0301805001800030031f41a0d00060000d0300317824001800034050683a1800060000d030030f0340018002c0af00c3c0140060000d03003015220018000345400c051a4006
  | 6, 1, 10 => 0x13a0300301805001800030030141a0d400600000030470141a0654000340c1c0320681660000d00c051a4170018000340347c050693960000d00c9b0141a0018000340c100130683860000d03133144050018000740d030220141a60000d0300506938001800030051a43a0d40060000d03003015370018004d80c00c050680060000d00c05069350018004d00c00c05090006
  | 6, 1, 11 => 0xd00c051843b00180003003014354f00060000d00c4d0141a00180d03009078080680070000d03003014004ed8000740d030030180560000d030053f83a001800030530201a0d40060000d1f8030f0050018000340c28c3c0140060001d0340c014240e980003403024051840060000d03003428050298001c80d0240506819600072150470141a0018001280c00c05090206
  | 6, 1, 12 => 0xd02405068005018000740d00c090146960000d030051a03a0018000340c088050003d60000d030034fc1a0018000340c0fc050e80060000d0300329405001800034030143b4f80060000d00c050693d0018000340c0143e0e80060000d030032900f0018000348c00c051083d6000720340901424001800158050683a0d40060000d204030a0240018000340c00c3c0c8006
  | 6, 1, 13 => 0xd0301c0201a001800030030141a50c0060000d024510141a0018000740d00c051a43b60000c00c2e0140100180000c09014240d40060000d030030d0000298000348110c050680060000d0243c0140800180000c0901805068006000b50740d030050e9800030030141e3340060000d1dc09068340018000340c00c05508006001412bc030141a0018001880c00c3c078006
  | 6, 1, 14 => 0xd150030f0050018000340c0140b0680060001d0340c00c0518580051c0c00c05068006001460340c00c400698000300504c1a0d40060000d038090141a00180003003018050200060000d030030d0005158000340c14c0806800600003014240ec350018000340c00d440680060000d030031003e0e180003003118050680060000c00c053083500180000c060141a0ec006
  | 6, 1, 15 => 0xd0241a0d000059800034090141a0801660000d0314a0141a00180003003018055240060000d04003024050018000340c00c050685760001d0340400c05069800034030141a5200060000d038050683b00180000c05068600d40060000d00c090141a065800034090141a0c00060000d158050683a00180d070030241e0680070000d03003100690e1800034771bc09014006
  | 6, 2, 0 => 0xd00c23068340018000740c00c060141a60000d00c3c0141700180003409068340e80060000d0300301401001800034090140f0680060000d0304301469001800030030182f0140060000d00c09014005318000341c00c1b0680060000d02405068600018000303c0143a0d40060000d00c090148700180052c0c00c060140060000d00c050683b065800034ab00c3c014006
  | 6, 2, 1 => 0xd031500141a0018000340c00cbd0d0006000960340c1c0050698000340400c050003d60000d1bc09014000598000340c014130680060000d030030140053d8000340c538080680060000d3ac090141a0018000340c00c050685d60000d068340e83b00180003003014fe0d40060001d03003014240d5800034030143b0014c60000d534090141a00180003403014870ec006
  | 6, 2, 2 => 0x1d034030243c01580003003014680d40060000d03003418050018000346f024050e80060000c00c3f014350018000340c0f0080001660000d1500303c1a001800030030143e0d4006000b50340302405001800034030141a1800060000d00c09015520018000740d0300e0141a60000d00c490146900180003403024051d00060000d030035441a0018000343101408068006
  | 6, 2, 3 => 0xd0303c0203a001800034bf00c090140060000d031580141a0018002180c11c050680060000c55c030141a001800030051f41a0e80060000d030030d1560018005540c00c06014006000b5034030143b0018000340c0f0050e80060000d00c055483b0018002d41d030030143560000d03003550050018000340c00c390d00060000d00c051d03b0018000355300c05068006
  | 6, 2, 4 => 0xc00c3c014070018000340c00d5f0140060000d0315e0141a0598001c80c0141a19c0060000d1f8031781a0018000340c038050003d60000d03003574050018000740d0301a0d03a60004a03003068340818000740d030030154c60000d030030155c0018000740d030030148760000d030030f15b001800034090141a5680060001d034030f0050ed8000340c00c05564006
  | 6, 2, 5 => 0xd02405068005998000340c00c080f800600128030030f0050018005940d590030141a60007203409068340018000340c00c050f80060000d03003014190f580011003024050680060000d0300358c1a001800158030141a0d40060000d03162584050018000000c00c0501c0050000c00c401f41a0e18000340c00c3c1003860004a03003018050018000316000c05068006
  | 6, 2, 6 => 0xd030430f00500180003403015680680060000c00c46014690018000340c088050900060004a1f8030141a0818002d41d0340c00c0560000d0300359c1a0e180003456024050680060001d0340c00c05549800110030141a0ec0060000d230030142410980003403024bb0140060000d030640141a0018000740d030030147460000d00c28068000518000340c00c3f020006
  | 6, 2, 7 => 0x4400c05068001098000356a00c1a0d00060001d0343100c0506980003456014690e800600003068340ec350018001c80d1bc090140060000d03005069690018000340c0143a0000a60000d1c0490141a059800034032ec050ec0060341c0240506800059c000340c14c081a4006000030241a0d0350018000340c03c1a0e80060000d030340e8000f58004b00c00c3c014006
  | 6, 2, 8 => 0xc00c050696e0018000356d024050680060000d030055b03a0018001c80c11c050680060000d00c09014cd0018000345600c050680060000d00c490f005001800034030248f0140060000c1c00506835059800034030141a5ac00600000030030fc1e0014000340c17c1a0e80060000d03003015490298000348c00c051d042600081030030782400180003481030030b8006
  | 6, 2, 9 => 0xd030035c8050018002b00d024050680060001d0340c00cbb015800034030241a0d00060000c00c055c41a081800030030f0080d400600096034090141a0018001f8030141a0002060000c00c3c014350018000340c00c055c00060000d00c053343b0018000740c110030141a60000d00c8f0143b0018001bc03024050d40060000d12c030f0050018000340c0141a5bc006
  | 6, 2, 10 => 0xd00c05069760018000000d024050681950000d398050683b0018000340508c1a0e80060000d00c051a4600018002304400c050684260000d030035d41a00180003003014350017460000d00c1a0d03b0018000740c00c1a0d03560000d030090f008001800030030781a0017360000d00c3c134050018000340c014131a40060000d030031a8340018000343100c050003d6
  | 6, 2, 11 => 0xd1bc03024050018000340400c050900060000d0317900c050018000340301578068006000030243c01805001800034030141a5dc0061c80d0240506c1a001c00030030141a1040060000c11003014000f58002300c00c060140060000c1c0460141a0598000340c10c5f0680060000c2bc0301805001800034030240539c0060000d030035c41a0e18000340c1c005068166
  | 6, 2, 12 => 0x6203003068a2001800030031183c0140061c80d070090141a001c000340c00c050002c60000d00c090c81a00180000c3c018050ec0060000c00c051f41a001800030030f00550c0060340938c050201a001c00034090f0510140060000d030035e8050018000347e00c051a80060001d0340c00c053358000340c2f4050e80060001d0340c00c8f0158000000302406014005
  | 6, 2, 13 => 0xc00c06144050018001dc090141a0d40060000d030050e43a00180003403024343080060000d02408068000e18000300303c1a0d40060000c00c340d4000f58000340c14c3c0200060000d030030157b0018000340c448030140060000d00c4008c1a0e1800030030180521c0060000000c060143b0014000340c00c3c0200060000d1bc030143b0018000340c1781a0e8006
  | 6, 2, 14 => 0xd5f8030141a0018000340c00c8e0140060000d0300903c1a001800034030d0c20ec006000e50740d03003015800034560f0050e80060000d030eb068920018000340c00c050017460001d0340c00c1a0d18005f40d024050680060001d2c0af00c0506980003003014350000a60006200c090781a00180d2bc09014080680070000d030030157c001800034030c81a0ec006
  | 6, 2, 15 => 0xd23003068341098000740c00c3c0180560000c00c05069820818000340c00c050901960000d204280683a0018000340c00c400e43860000d0305306830001800034030141a6040060000d0300e014240018000340c00c1a1540060000d600030141a001800188030781a0ec0060000d030030697f0e18001280c0141a0e82060000d030030f00515d8000300317c1a0d4006
  | 6, 3, 0 => 0xd610090141a0018000340c0f00504c0060340c00c0507800029c000340c00c3c0145d60000d1dc090141a00180003003015830d40060000d0300303c1a0018002c0af00c050003d6000090141a0d4000598000340c0881a0d00060000d030220141a0818000340c118050681660001d0347e00c050698000001d030030180550000d01408068170018000740d0306f00c056
  | 6, 3, 1 => 0xd00c3c014600018000340c00c056140060000d03003018340018001c80c11c051a40060000d0300302000029800024050683a0d40060000d15803014690018002c00c00c060140060001d0340c00c343098000340c090340e80060000d03003014000498002040c00c060140060000d03003014000298001c80c11c051a00060000c0147d04c1a0018000740d030030c81a6
  | 6, 3, 2 => 0xd1f8220141a0018000340c00d8906800600003024500141a0018000340c374030140060000d030030156c0018000340c00c1a6200060001d03409014080698000141a0e83b0d40060000d0310f00c0500180003403014173e40060000d158050698700180007462030030781a60005c030030781a0018000340c00c5f0680060000301423068350018000358602405068006
  | 6, 3, 3 => 0xd638030141a0018004440c00c1a6340060000d02405068000598000340c00c056300060001d034f3030030158000340c00c0562c0060000c00c5e0683500180000c09014b60d40060000d030030c8000f58000340c00c05628006034090141e06800059c000340c00ccc0140060000d00c091a434001800030032f4050d40060000d0300307c050018000347e00c050003d6
  | 6, 3, 4 => 0x4a03003014202698002180d024050680060000c00c05090a20018000316000c3c0140060006203003078000f58006400c00c0506800600003014b60ec35001800034030a01a63c0060000c00c1e090000e18000340c00c2e0003860000d030020141a00180003003018050a00060001d0345400c0506980003003014390d40060000d00c690d03b0018000340c00c0560c006
  | 6, 3, 5 => 0xd0300318c1a001800034050683a0ec0060000d0303c190050018000740c0141a0e83560000d030031843400180000c090141e0900060000d00c090b80500180003403024056480060000d00c0508c1a0018000340c0146a0e80060000d02405020000f58000343100c050900060000d024050683a001800034030240545c0060000d03070014690598000340c00c05644006
  | 6, 3, 6 => 0x8100c28068350018000304400c050900060000d030036540500180000c05078240ec0060000d030032f405001800034030b8050ec0060001d034030141a05d8000340400c1a0d0006000000300301401001400030030147d1a40060000d030030f1940018000340c00c052440060000d64c030141a0018000300323c060140060000d47c090141a0598000340c00c3c0ac006
  | 6, 3, 7 => 0xd010030781a00180003003670050680060000c11c05068000658000740d030031a43460000d00d9b0141a0018000340c00c056680060000d030031781a00180003403024400683860000c664470141a00180003403024052d80060000d03003660050018000345400c050003d60007202405068350018000340c65c05068006000af00c05068006598000340c00cdc068006
  | 6, 3, 8 => 0xc00c06250050018000319e00c050680060000d4e84b00c050018000340c00c321840060000c11003014740018000340c0141a67400600072030470f005001800030050e8350003d600066030030141a0018000345600c3c0140060000c00c240d035001800034031001a0ec3860000d00c052d83b0018000348100c5f0680060000c00c06068340018000740c00c052d8356
  | 6, 3, 9 => 0xc00c220141a0818000348100c280680060001d4700d030030158000340c00c1a67c0060000c00c460141a0598000740c00c050782460000d03003014950018000740d030030b80560000d10c050683b0018000340c00c0f1a00060000d0300e068340018000340508c130680060001d0340c0141a0e980003403014170003d60004a030030141a0818000344302405068006
  | 6, 3, 10 => 0xd230050683a1098000740d03003014b660013600c090141a001800034030141a6900060000d0300e0781a001800034030f0340ec006001a3030030141a001800034036881a6840060000d03003014140f58000349e00c090140060000d1dc09014690018001c80d024050680060000d03003068340658000340c00c0f1a40060000d00c056801a001800034030243c0d0006
  | 6, 3, 11 => 0x720304703c1a0018000740d00c050ec3d60000d698030141a001800031a50141a4940060000c00c051a8350018000340c014130e40060000302405068350018002c0af00c050900060000d030700f0050598000340c00c340014c60000d10c05068001098000340c014970680060000d0300317c690018000740d00c090143d60000c00c3f0141e0018000340c00c3421c006
  | 6, 3, 12 => 0xd03003434050018001380d030030141a60000c00c48018050018000340c00c740d00060000d024051a4000598000340c6a0050680060000d0307c069a70018000340c00c3c1c40060000c00c3c0147d0018000740d030430141a60000d030033b0050018000340c018050e80060000d030030fc280018000356a00c05068006000030141a0ec350018000350403003014006
  | 6, 3, 13 => 0x1130340c00c0500180003403014231a40060000d030030c8240018000340329c050680060000d024051a43a00180003003018050003860000d014136801a0018000740d030030f03460000d02405069a70018000340c00c05069aa60000d1f803014240018000340c6a4050680060000d03003100380f58002d40d030030d00060000d03003548340018002c0af00c05548006
  | 6, 3, 14 => 0x3118090141a00180003403015ae0ec0060001d0344b00c05069800034051a43a0ec0060000d03003014003e98000340c00c3c0c00060000d03003015ad00180003403024050680060000d070090201a0018000340c00dac0d00060000d230430141a109800035ab00c050680060000d030990141a0018000740d00c490141a60000d030035745e001800030030180501c006
  | 6, 3, 15 => 0xd031621440500180000c460141a0ec0060000d6c8030141a00180003409014080900060000d00c050683b0018000740c00c050683560000d03003014006c580003453024080680060000d03003069b00018000316200c060140060000d030036bc050018001880c00c1e090006000620340c00c2e0018000340c10c050003d60000d460030141a0018000343100c1a0d0006
  | 6, 4, 0 => 0xd031b70141a0018000340c0141a6d81660000d03003014aa0f5800034040141a0e80060000d00c49014000f580003003018590140060000d1dc090f005001800035b500c050680060000c11003068340018000340c00c3c03c0060000d030036d0050018000340c014610e80060000d14c080683b0018000340c00c056cc0060000d03003178690018000345400c05068196
  | 6, 4, 1 => 0xd00c09014c20018000740d030051a43a60000c00c05069bb6e9800030220141a0d40060000d030030141a6e58000340c04c1a0003860004a03003014690818001dc0c00c060140060000c1c003018050018000340c00c3c17c0060000d0889b0141a001800230030141a0d44260000d1500301424001800034036e0050680060000d030035e85f0018000340c00cbb0d0006
  | 6, 4, 2 => 0xd030030141a1e980003003018050d40060000d031990141a05980003403014c20ec0060001d03003118050698000348100c281a4006001bd0348c00c050698000340400c400683860000c014240e83500180003409014130680060001d0340c00c050698001c80d024051a00060000d03003014191618000340c00c056f00060000d538090141a001800030060141a0e8006
  | 6, 4, 3 => 0xd03003015c20018007040c0141a7000060000d03003334340018000340c0f07c0e80060000d014130683b0018000340c00d210680060000d0300323c340018000340c0201a000aa60000d0243c01400059800034030142405c0060000d00d1f0141a1098000340c00dbf0d00060001d0340c14c080698001c80d024051a40060000d0141a05c60001800035be0141a0e8006
  | 6, 4, 4 => 0x3014690ec350018000343c0143a0ec006000b02bc03068340018000340c08805068006000030147d08c1a001800034030f00508c0060000d030050683a0658000348c00c05068426001c1034090141a001800030030180500016600003024051a435001800034090f0050e80060000d03005069c30018000340c0141a2740060001d034560141a0e98000340c00c05490006
  | 6, 4, 5 => 0xc00c05069c70018000340c00c060140060000d03003069c60018000340c714050680060001d0340c00c053098000340c0143a0014c60000d00c09014fe0018000340c14c080003d60000d024bb0140800180003003018050e8006001c40340c00c050698000340c014870e80060001d034030240509180003403124051840060000d030030840008180003003118050003d6
  | 6, 4, 6 => 0xc00c3c67005001800030030147d0e40060000d00c090fc0500180003403024050f80060000d031c90141a0018000740d0300504c1a60000c00c051843500180003403014fe0ec0060000d158050e8000f5800034020141a0003860000d00dc80141a0018000340c00c3c1780060000d03003018080018000740d00c050903b600000030220141a0814000000c11805068165
  | 6, 4, 7 => 0xd030055483a0018000340c00c400903860000d00c3f0143b0018000340c014740e80060000d00c050f83b0018002d41d034030240560001d034030141a1818000340c00c050540060000d1f803068340018001880c00c1e3340060000003003018340014001880c00c8f0780060000d0306f00c34001800010030141a0d40060000d00c0901468001800030030f0060d0006
  | 6, 4, 8 => 0x340c00c050941a001c0072c0c00c050680060000d4e80325005001800034090141a0001960000d030037281a001800034ba0141a0e80060006203003018050018000740c00c051a4356000b50740d00c050ed8000740d0303c0143a60000d664090141a0018004a00c00c0521c0060004a030030f00508180003403014680ec0060000c00c46014790018002d40d030050e8006
  | 6, 4, 9 => 0xc00c0573c1a00180003003118051840060000d030030f08300180003403014600003d60000d030037381a0018001c84702405068006001cd00c05068350018000740d03003014fe60000d314050683a0018000740d03003015cc60000d02408068340018000340c10c050900060000d0c4050683a0018001c80d0243c0140060000d204030f0280018000340c014130003d6
  | 6, 4, 10 => 0xd1500306834001800034090f0080680060001d0340c00c051a1800030030141a0d41960000c110050683a00180003409078080680060001d0340c00c3f015800035d202405068006000030243c014350018000740d030030143e60007211c050683b00180003403015d106800600072030030180500180003003015d00d40060000d010030141a0018000300e0141a0d4006
  | 6, 4, 11 => 0xd00c095d41a00180003003018080680060000d03003015d700180003003014350014c60000d03005069d65018000340c024050681960000c00c0521c350018000340c015670681660000d030bb0143a00180000c3c0143b0d40060000d1bc09014080018000340c00c057540060000d03043014740018000340c00c05001d460000d03005069d30018000340312405090006
  | 6, 4, 12 => 0xd0300e0141a0018000350900c1a0d00060000d5e403024050018000340c00c050580a6000720340903c1a0018000340c00c3c1f00060000d00c1a0d017001800030031f41a0003860000d030057681a00180003003024060140060000d734030141a0018000347002405068166001d92bc030141a001800035be00c050680060000c068340e8350018000340c00c1a760006
  | 6, 4, 13 => 0xd0308f0143a001800034030243c0140060000d030220146900180007472030470141a60000c00c060143b0018000740d158030141a60000d03003015d00018000740c00c060140060000d1c0050683b0598000348c038050680060000d2bc0e0141a0018000348c00c051a44260000d00c8d0a01a0018000340c00ddc0d00060000c00c05069db00180c00c0507824000167
  | 6, 4, 14 => 0x11103003090340018000304410c050680060000d0301000c05001800030032d8340d4006000b503003014350018000354b00c940140060000d00c090f00800180003003015520d40060000d0300377c050018000340c00c050681960000d030053343a00180000c090147d0680060000c00c051d03500180003003578050682060000d03008069de001800030030141a774006
  | 6, 4, 15 => 0x1d034030241a0d18000346f00c0505c0060000d00c3c0203b0018000340c00c0521c0060000d00c0508c3900180000c051f41a0ec0060000d03003015e0001800034030f0050ec0060001d030030f0050d58002180c00c05090006
  | 7, 0, 0 => 0x620340c0141a0e80070340c2bc03014080680080004a0340c00c5e0680070000d0310b00c050680070000d7840c00c0506800700077030030141a0d40070000c1c0030141a0d40070000d030030201a0003870000d030031f0050680070000d030030141a000387000000340c068340e8006000b70340c00c1a0d00070000d00da20141a0ec0070000d03003014281a40070000d030030f051014007000000340c00c050014c6
  | 7, 0, 1 => 0x343100c050680060000c00c052d81a0d40070000d2040c00c3c014007000720340c0141a0e80070000d00c090141a05c0070000d00c09015490680070000d2300c00c5f0680070000d031e300c050680070000d00c050201a0ec007000000740d030030f0056000002d40d030030140060001d0353a030030141a70000d03003015e20680070000d1dc0c024050680070000d00c09014080680070017d0340c00c05068007
  | 7, 0, 2 => 0xd030030141a0d4007000000304400c050680060000d6180c00c050680070000c00c050683a0d40070000d030090141a0001670000d03003014d80680070000d030030141a7900070000c1c003118050680070000d030ff00c050680070000d6100c00c050680070000d0300311c1a0d00070000d1dc0c00c050680070000d0307000c050680070000d00c055241a0ec0070000c00c0506835000167000b00340c00c3c014007
  | 7, 0, 3 => 0xd030030141a0001670001d0340c00c055241a70000d03003014b60680070000003003068340d40060000d030050683a0ec0070000d030030141a3440070340c00c050781a0001680000d030030141a3880070001d0340c0141a0e80070000d030030f0050a00070004a030030141a000207001e50340c00c050680070000d0300301423068007000000340c00cbb0140060000d030090141a0e80070001d0340c00c050201a7
  | 7, 0, 4 => 0xd03003118050680070004a03403024050680070000d030030143e0003870000d030050683a0004270000d030530141a0e80070000d031e600c050680070000d03003014080003d7000000340c00c8f0140060000d030030141a0e80070000d030032340506800700062030030141a0d4007000860340c00c050680070000d0300323c05078007001110340c00c1a0d00070000d5040c00c050680070000d030050683a69c007
  | 7, 0, 5 => 0xd030034a4050680070000d030030141a3580070000d00c090141a001397000000340c00c1a0d00060000d030400141a0e800700072030030141a0d4007000002c0af00c050680060000d030030f01a0d00070004a034030141a0ec0070000d03003014690003870000d030030781a0d00070340c00c0506800080388001460340c00c050680070004a0340c00c051a80070000d79c0c00c050680070000d0300301424000207
  | 7, 0, 6 => 0xc2bc030141a0002070001d1280d030030141a7000000340c00c320680060000c00c090141a0d4007000000347e00c05068006000000000c00c06014005000000340c1bc0301400600000030030f0060140060000d0300310c05068007000620340c00c050680070000d7a00c00c050680070000d030030141a000d07000720340c02405068007000b70340c0141a0e80070000d2040c00c280680070000d030030f094014007
  | 7, 0, 7 => 0xd030030141a2480070000d03003014b20680070000d00d1f02405068007000000340901408068006001c10340c0141a0e8007001ea0340c00c050680070000d030470141a000167000001880c00c1e0680060000d030030141a684007000000340c00c343080060000d030037a4050680070000d1dc0c00c051a40070000c00c050683b0d4007000720340c00c050680070000d0307000c051a40070001d030030141a0d4007
  | 7, 0, 8 => 0xd030032f4050a00070000d23003024050680070000d2bc03024050680070000d03003024050680070000d030030141a2e40070000d030030141a4800070004a0340c00c050003d70004a0340c088050680070340c00c090141e0680080000c00c05068350004270000c14c030141a0d40070000d030470141a0e80070000d03003014690d4007001010340c00c050680070000d030f500c050680070000d00c0938c05068007
  | 7, 0, 9 => 0xb7030030141a0d40070000d031ec00c050680070000d0316200c3c0140070000d03003014690e80070000d030030141a69c0070000d230030141a0ec0070000d7ac0c00c050680070000d2bc030141a0ec0070000c00c400141a0d40070000d030030141a0ec0070000d030030141b068007001bd0340c00c050680070001d0340c00c050680070000d0300301469000167000000345400c050680060000d030030f005000387
  | 7, 0, 10 => 0x340c00c690d00060000d03003068340002070000d03003014080900070000d03005068340e80070000d0305300c080680070000d03003260050680070000d230030141a0004270000d2bc030141a0004270000d030030141a0004270000d0305300c0506800700000034030141a05c0060000d030030141a3800070000d030050683a61c0070000d41c0c00c050680070000d0301c00c0506800700000030050683a0d4006
  | 7, 0, 11 => 0xc00c05068353c40070000d03003015150680070000d030030141a19c007000000340c0141a0e80060000d0303c0141a0e8007000000740d00c090141a6000620340c00c051a40070000d030050781a0e8007000720340c11c050680070000d03003100050680070001d0348c030030141a70000d1dc0c00c3c0140070001d0340c2bc030141a70000d0307000c3c0140070000003003014b60d40060000d158030141a0e8007
  | 7, 0, 12 => 0xd204030141a0ec007000e403403024050680070000d0300301413068007000720340c00c051a00070001d0340c00cf20141a7001650340c00c050680070000d0314e00c050680070000d2300c00c05068427000b003403024050680070000c00c470141a0d40070000d00c050683b1800070000d204030240506800700000030030141e090006000000340c00c2e014006000000740d00c050683b60000d030030f0050d4007
  | 7, 0, 13 => 0xd0304001413068007001c10340c00c050680070000d030030f0050e800700000034030143b0003d6000b50740d030030141a70000d030030a01a0003870000d030030143e0680070000003403024050003d60000d030030f005000167000000340c00c40068386000000340c00c052d8006000b0034030141a0ec007000720340c00c051a40070000d2300c00c050003d70000d030af00c050003d70000d7b40c00c05068007
  | 7, 0, 14 => 0xd03003014690ec0070000d030030141a6d80070001d2c00d030030141a70001d0340c00c051a40070000c00c05068340d40070001d03481030030141a70000d00c050a01a0ec0070000d4e80c00c1a0d00070000d030032ec050200070000c00d2e0141a0d40070000d03003024051a40070000d0300311c050680070000d030030147d068007000000340c10c050680060000d00c09014280680070000d030030141a3c4007
  | 7, 0, 15 => 0xd0100c00c050680070000d0319900c050680070000d03003014690004270000d0305300c051a400700000030030141a0d40060000c00c3c0141a0d40070000d4c80c00c1a0d00070000d00c050a01a000427000000740d030030143d60000c00c050781a0d4007000620340c00c3c014007000000344b00c050680060000003403124050680060004a0340c00c050900070000d7b80c00c05068007000000340c00c3c0d0006
  | 7, 1, 0 => 0xd030050683a0002070000d1bc03024050680070000d0311a00c05068007000720300311c050680070000d03003100051a40070000d030030201a0d0007000720340c00c3c0140070000d0316400c050680070000d030030141a0d0007001110340c00c050680070001d0340c00c050a01a70000d030030141a000197000b00340c00c050003d70000d030034b8050680070000d2040c00c050003d70000d030030141a61c007
  | 7, 1, 1 => 0xd03003068346340070000d030050683a7000070000d03003014320680070000d030030243c014007001f10340c00c050680070000d031f000c05068007000000340c14c080680060000d03003014280003d70000003003118050680060000d030030f0080680070000d03003078080680070000d031d200c050680070000d030035241a0d00070000d030030141e068007000000340c014690e80060000d030030141a7bc007
  | 7, 1, 2 => 0xd00c090141a0003870000d030030f0050004270000d0305300c3c014007001f20340c00c050680070000003403024050900060000d2300c00c050900070000d030af00c05090007000720340c00c0f0680070000d4e80c5880301400700062030030141e0680070000d0307000c05068167000e10340c00c050680070000d030030f0050ec0070000d03003014343080070001d0340c00c3c01400700000034560141a0e8006
  | 7, 1, 3 => 0x34030141a1800060000d030030f0400140070000d42c030141a0ec0070000d4d00c00c050680070000d5880302405068007001f40340c00c05068007000ac0740d030030141a70000d030030141a0000a70000d00c050683b0003870000d2300c00c051d0007000000340c01413068006001160740d030030141a70000003403014240ec0060000d030030141a0019670000d030037cc1a0d00070000d0300311c051a4007
  | 7, 1, 4 => 0x740d030030142460000d03003428050680070000d03003015670680070000d2040c038050680070000d0303100c050680070000003003014690d4006000000340c0f0050e80060000c00c05068350002070000d00c057881a0ec007000b70340c00c3c0140070004a0340c00c1a0d00070004a0340c00c050682070000d588030141a0ec0070000d4e80c0141a0e80070000d03003014000809a70000c00c400147d068007
  | 7, 1, 5 => 0x340c00c3f014006001080340c00c050680070000d0300358405068007000000340c00c050f8006000b00340c00c050900070000d030050201a0001670000d2040c00c050900070000d1dc030141a0ec0070000d1c0030141a0ec0070004a0347e00c050680070008c0304400c050680070001d0340c00c050683870000d03003014690d0007000000340c00c053f80060000d1dc03024050680070000d1c00302405068007
  | 7, 1, 6 => 0xb00340c00c055480070000d00c090141a0001670000d030030141a7d80070000d03003014000e03d70000d0300311c3c0140070000d030030155b0680070000d03003068344c40070000d00c050683b0d40070000d030032f4050680070000d030050201a0e80070000d030030141a000207000002d41d0340c00c0560000d03003015f50680070000d030030141e1a40070001d0340c588030141a70000d00c090141a0d4007
  | 7, 1, 7 => 0x13a030030141a0d40070000c00c05069bb0d40070000d0300301571068007000001c80c11c050680060000d7dc0c00c05068007000000345600c050680060001d03477030030141a70001d0340c1c0030141a70000d00c090141a0e80070000d00c050683b0001670000d03003014280900070000d030030141a0017370000d030030141a7000070000d03003100050683870000d00c05068d10ec0070000d030055241a0e8007
  | 7, 1, 8 => 0xd0313300c050680070000003403068340ec0060000d030030f0050d00070000d031fa00c050680070000d1dc0c00c050003d70000d0307000c050003d70000d03003015f90680070000d00c400142306800700000034030241a0d00060001d0340c00c050683570000d2300c00c1a0d000700000030030f0050d40060000d030af00c1a0d0007000b0030af00c050680070000d030030141a7e00070000d00c050683a0ec007
  | 7, 1, 9 => 0xd03003100050e40070000d010030141a0003870000d030030f0050780070001d0340c00c050683a7000000346f00c090140060000d030030141a6ec0070000d03003014350003d700062034030141a0ec0070000d00c050683b000d070000d030030141a5fc0070000d030030141a001fc70000d030030141a001fb70000d0307e00c05068007000000340c1c0050681660001d0340c00c05068167000620340302405068007
  | 7, 1, 10 => 0xd030030141a6080070000d00c050683b6840070000d03003015fd06800700072034030141a0ec007000000740d030030683460000c00c055241a0d40070000d4c80c00c050680070000d03009014080680070000d03003014000583d70000d03003688050680070004a0340c0141a0e8007000720340302405068007000000340c00c3c02000600000030030147d0680060000c00c050201a0d4007000000340c00c3c014006
  | 7, 1, 11 => 0x1d03403024050680070000d03053014080680070000d0320000c050680070000d03003014080680070000d030030141a0001470000d030eb00c1a0d00070000d0305400c050680070000d0307000c05184007000b00340c00c1a0d00070000d0300301469000207001ff0340c00c050680070001d1880d030030141a70005c0340c00c050680070000d2040c00c1a0d00070000d030030143a0003d70000d03003015fe068007
  | 7, 1, 12 => 0x340c00c5f068006000620340c00c050003d70000d07003024050680070000d03003014240003870000d030030141a05c0070000d03005069d60e80070001d034030141a0ec0070001d1c80d030030141a7000000340c00c050000a60000d030030f0050000a7000000347702405068006000000340c00c0f068006000000340c00c340003d60000d2040c00c1e0680070000d00c090141a0ec0070000d00c090141b068007
  | 7, 1, 13 => 0x720340c00c050003d700000034090141a0001660001d0340c00c090141a70000d00c050683b0004270000d14c030141a0ec0070000d030034283c0140070000d00c050683b3800070000d030030141a6340070000d030030141a3f40070000d030031001a000387002020340c00c050680070000d00c090141a0004270000d14c0302405068007002010340c00c050680070000d030030a01a0d00070000d52c0c00c05068007
  | 7, 1, 14 => 0xd030050683a001407001550340c00c050680070000d1dc0c00c050900070000d0307000c050900070000d0300306834000d570000d03003016030680070000d03003015f306800700000034030142306800600000034090141a0e80060000d00c400141a0ec007000b703403024050680070001d0340c00c050683b70000d2300c0141a0e80070000d030af0141a0e80070004a030030141a0d40070000d00c0910005068007
  | 7, 1, 15 => 0x1d90340c00c05068007000000340c00c5e0680060000d030030141a0020570000d03003014240d40070000d030030141a000aa70001d0340c00c050684270001d0340c14c030141a70000d0300301805068007000000340c00cbd0140060000d03003024050003d70000c00c470141a0002070000d030030f0050002070001d03507030030141a700000034050683a0ec0060000d8100c00c05068007000b7034030141a0ec007
  | 7, 2, 0 => 0xd0305300c050003d7000000740d030050683a60000d00c47024050680070000d030030142b0680070001d2dc0d030030141a7000001280c00c050682060000d030030141a0013970000d03003088050680070000d03003014240001670000c00c05068354940070000d2300c10c050680070001d0340c00c400141a70000c00c0506835001ba70004a0340c00c050680070000d030030143b0003d70001d0340c00c050003d7
  | 7, 2, 1 => 0xd030030141a0012f70000d03003100050003d70000d0304b00c05068007000b00340c0141a0e8007000001c80d02405068006001650740d030030141a70000d2040c0141a0e80070000d00c470141a0ec007000000348100c280680060000d03003124050680070000d03003014240e80070000d03003014081a40070000c00c05068353dc0070001d0340c00c054541a70000d03003015940680070000d03003014001083d7
  | 7, 2, 2 => 0xc050683b0d40060000d4e80c00c3c0140070000d03003068340003870000d030030141a4940070000c00c050781a0002070000000c090141a0d4006000000340c0143a0003d6000000340c00c240d00060000d030030141a7580070000d030030141a4c40070008c030030141a0d40070000d0313300c3c0140070000c2bc030141a0d40070000d4c00c00c050680070000d030030141a3640070000d030030141a001ba7
  | 7, 2, 3 => 0xd00c090141e0680070000d2300c00c050680070000d030af00c050680070000d03003818050680070000d00c05068340ec0070000d030030141a288007000720340c00c050681970000d030030781a0003870000d0316200c1a0d00070001d0340c00c470141a70000d0300338c050680070000d030050a01a0e80070000d0300347c050680070000d00c090141a0d0007000620340c00c050900070000d030030141a3dc007
  | 7, 2, 4 => 0xd030030141a21c00700000034030141a0ec0060000d030030141a002077000000740c00c050683560000d1580c0141a0e80070000d1dc0c00c1a0d00070000d0300311c050003d70000d0307000c1a0d00070000d00c3c0141a0ec0070000d030030141a0014070000d0304400c050680070000d00c050781a0ec007000000340302405068006000720340c00c050900070000d030030141a63c0070000d00c090f005068007
  | 7, 2, 5 => 0xd03003038050680070000d030030f0055240070001d0340c590030141a70000d03003024050900070001d0340c00c050683470000d03003068340d40070000d030030141a35c007000b0030030141a0d400700081030030141a0d40070004a0340c00c051a40070000d030033c8050680070000d03003144050680070000d030058241a0e80070000d030030f0050200070000d03003014710680070000d030030141a002087
  | 7, 2, 6 => 0xd03003014340003d70000d030030141a180007000000740d030030141a60001d0340c00c3c0141a70000d03003068340001670000d030030141a0801670000d0307000c320680070001d0340c00c050781a7000b50340c00c050680070000003003014350003d60000d030030141a0c00070000d03003014240ec0070001d0340c00c050900070000d52c0c00c3c0140070000d030030141a778007000e1034030141a0ec007
  | 7, 2, 7 => 0xd030030145f068007000e40340c00c050680070000d030030141a8280070000d030eb00c05068007000b0034af00c05068007000b00340c00c050680070000d2048c00c050680070000d204af00c05068007000b50740d030030140070000d2040c00c050680070000d03003534050680070000d03003014240004270000d0305300c050900070000d03003068340e80070000c00c050a01a0d40070000d030030140f068007
  | 7, 2, 8 => 0xd030030141a568007000620340c00c1a0d00070000d030050683a000387000000340c00c060140060000d82c0c00c05068007000000340c014240e80060000d030030f0060140070000d030032ec050680070000d03003068d60d0007000650340c00c050680070000d0300310005090007000000340c08805068006001550340c00c3c014007000620340c00c053340070000d030030141e0003d7000000348c00c05068426
  | 7, 2, 9 => 0xd0320c00c05068007000f8030030141a0d40070000003403014690ec006000720340c00c1a0d00070000d00c050683b0002070000d0300323c05068007000620340c00c1e0680070000003403024051a40060000d031620141a0e80070000d00c090141a0002070000d2300c00c051a40070000d030af00c051a40070000d14c3100c050680070004a0340c00c3c0140070000d0307c0141a0e80070000d0300301428068007
  | 7, 2, 10 => 0xd030030141a48c0070000d1dc0c0141a0e80070000d030700141a0e80070000d0300311c050900070000d030030141a0021070000d030030141a000d570000d03003068342480070000d83c0c00c050680070000d03003016090680070000d030030145e0680070000d1580c00c050680070000d030030141a0020e70000d030700141a0001670020d0340c00c050680070000c694030141a0d40070000d030030141a001667
  | 7, 2, 11 => 0xd20403014280680070000d031a500c050680070000003003018050680060000d0306f00c050680070000d3e00c00c050680070000c00c3c018050680070000d0316d00c05068007000000740d030030146960000d03003068340ec0070001d0340c00c1a0d00070001d0340c00c050682070000d030050683a0d4007001080740d030030141a70000d030030241a0d00070000d0300325005068007000000340400c05068006
  | 7, 2, 12 => 0xd8480c00c050680070000d03003068340004270000d0305300c1a0d00070000d03003014b60d4007000ac0340c00c050680070000d030030141a20c0070000d030050683a0001670000d03003578050680070000d0306f00c09014007000b00340c00c051a40070000c00c0506835000387000960340c00c05068007001160340c00c050680070000d2040c00c051a40070000003003014240d40060000d030030141a844007
  | 7, 2, 13 => 0xd030030141e0900070000d030030f00521c00700000034030f0050ec0060000d030031001a0d0007000720345400c050680070000d4e8030141a0ec007000000340c00c0506819600000034030243c0140060000c588030141a0d40070000d03003014000803d70000d03003014240d00070000d2300c00c3c0140070000d4e80302405068007000000340c038050680060000d030af00c3c0140070000d5884b00c05068007
  | 7, 2, 14 => 0xd1c00312405068007000000340c00c0521c006
  | 8, 0, 0 => 0x340c00c0506800109c0d0305300c050680070340c00c050683b001c1d0340c00c050680070340c00c090141a001c720340c00c050680071880d030030141a001c000340c00c1a0d00060340c00c050683a001c0d030030141a0001670340c00c0506835001c0d1dc0c00c050680070340c1c0030141a001c0d0316200c050680070340c00c05068000e1c000340c00c05090006
  | 8, 0, 1 => 0x1280d030030141a001c0d03003015490680070340c00c050201a001c000340c00c3c0140060353a030030141a001c000340c00c051a40060340c00c0506800081c000340c00c050680060340c00c3c0141a001c0d030030141e0680070340c00c0506834001c00030030141a0d40060340c00c470141a001c000340c0141a0e80062dc0d030030141a001c0d0300310005068007
  | 8, 0, 2 => 0xd03003014280680070000d03003014000f58b00340c00c0506800703481030030141a001c000740d030030141a60000d00c050683b00180003403024050680060348c030030141a001c0d030af00c05068007
  | 9, 0, 0 => 0x340c00c05068006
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
  | 0, 0 => 0xffffff98003fc0000019fff0000f00f07bdbcf83f83dff00fc1c01f0783e3fc000001e000fc00000007bd803fffffe000000
  | 0, 1 => 0x7bdbcc000001e0f0ffff00007fffc0383f801ff00fc000000003c3cc03f73e00000000000078003f000000000f0f3
  | 0, 2 => 0xffffff87ffc0c7007c000000000fdcc87803c383f83c0000001c01f0003c3cc03c03c0000000000007fffc00000001f9cd00
  | 0, 3 => 0x667f7cc0000001ef6000000007fffffc03c03dfef6ff00000000003c003373399cdcaff01f0000000000000180f800
  | 0, 4 => 0x7fc03f07007c00000001c01f007bd80000000199cd00e0fe0007803c07007c1e0f80000f00f07bdbcffc0000000000
  | 0, 5 => 0x603e00003f73e1ef6f31c01f0603e00000000000000000f00007bc3cc03f73e00000000000007bd80003c0001e00f0
  | 0, 6 => 0x7fffc00000001e000ff00ffff80003fffc3fc3e1090c000000667f40003c03c00f0f300f0007f803f3ffffffff0f0c
  | 0, 7 => 0xf00f67fffcc03f73f99cdca00cdcc800000003f73f9ffffb1f01ff803fc0f8ff83e1f070000cdcc863130803c03c000000
  | 0, 8 => 0x1c0000783e003fc0001e0f800e301f007c1ffffc0001ff00001c01f078003f383f80000000000ffff87c1ffffffffe1ef6f3
  | 0, 9 => 0xe30e00807c7cc03f83fffffffe0fe0067c03e07ff80000fffc00cc007e403f3ffffffffff00e0fe0078003f3ffffff9fff00
  | 0, 10 => 0xe0ffcf80000038ff83fff07fcfffffff842433800001ff00fc1cf1ff7fbfbfc0000019fcd000001c0603e3effc0001e00000
  | 0, 11 => 0xf00f07803c003c03c1ef6001cfdff8000003fc0001fffff3ff000000003ff83f801fffffc00000067c0000000700000000
  | 0, 12 => 0xe3ffff87c1ffffc0001ffff0000ffffffffffc7007c180f8fb00f00007bdbcfffc03dfffff300cdcce0323287007c000f803
  | 0, 13 => 0xcdccfe737fb83f8019f00001cf1ff7f83833fc3fc21ef6f3fffffff8427fc03373399cd00ff3233198c8d400070199cdca
  | 0, 14 => 0xfcfff07ffe3ff8007ffff000300000067c00000337339900c8e00e0f787d83ffc07c1ffffff00c00c063d3cfffffffe0f8ff
  | 0, 15 => 0xe0fe00003fc0f83f801ff0000ff000007bd8038ff83e1ff7f31c01f07ffffffffffc0000000000000603200073f83fe0f800
  | 1, 0 => 0xff02301800013fc07c1ffff0000fdcfe03e3ec7fc7c21e09f000f00f06313087c07ffff00fce0fe0f7ffdbfffffffe1fff03
  | 1, 1 => 0xcdcce7fff2803f73f9f00f8e0fe0f07bdbcfffffffff00fce3fe0ff83e3fc00000000f0f3e0fe007fc03f07007c01f0700
  | 1, 2 => 0x1c01f0003c0038ff83fffffffff0ff0980003003f0019f00f8ff0000003c0007007c1e0080c00f00f6673400033733f9cdfe
  | 1, 3 => 0xf00f784243003f73fffffffe3fe0f87c1ffff3ffc01ff80300000078000000000000000001c01f07800003ffc03c1ef6f3
  | 1, 4 => 0xf00f78003f0003fc21ef60c0001c067fffec0337339ffffb0001c0783e3ffffffffe109ff1c01f0783e3ffffc03de109f3
  | 1, 5 => 0xe000007fc0000033733f9cdceff0fff807fc0c7007c1ffffff00fc007fc03f073c7fc00000003000ff801ff003ffffffff00
  | 1, 6 => 0xffcdccfffff2803ffff99cdff00cdccffffffc7c07ffe1ff0f00cdcce6737fc0000001e00001f01f0803fc0ffff801fffffc
  | 1, 7 => 0xcdccfe7372803373219050000fdcce7f37ebff37f200000000cdcce67f7ef8ff83fff00fcff0ffff87fc3f83f801ff00fc
  | 1, 8 => 0xfdcc80000007007c1e0f8f3e3fe007fc1ff383f801ff07fc00f00f003c00000370381090800cdcce67ff2f8ff83e1f0000
  | 1, 9 => 0xe0cc007fc03f003c03c1ef6ff00c00c667370803373399cdfa00cc0ce6734007c07c000ff03ff0ff0f8400300337338000c8
  | 1, 10 => 0x1ff800000fffffffe1090cff0ff0800000003ffffffffff1f01ff803d80c03f7339ffdfbffffff803fc0c7c07fe000000
  | 1, 11 => 0x7f803f07c07fe1fff0300cdccfe7f7fc03c03c0000f000ffff803ffff83f801ff00f000fe0f8000003fffffe1e00f0
  | 1, 12 => 0xcdcce6737287c07c1e0ffff00fdcfffffffffc0001fffffc0000007800000003fc200000cff01ffffffc0c7c000000ff00
  | 1, 13 => 0xfdcce6737287007c1e0ffff00fe0078003f0033733e000fcff0ff0f87e7fffc0001fff80000ffcce6737f803c03c1ef6f0
  | 1, 14 => 0xfe0000003f003f83e1ef6f3ffffffffc000003f73f99cdfb0000007fffc00000001e0f8ff00f00f00003cffc07c1e1090c
  | 1, 15 => 0x1cf1ff783e3fffc00006632001c01f0603232bfc08c1ffffff0001f078003fc03373200000000cdcc867340b83ffffff00ff
  | 2, 0 => 0x7fffc0003f73f99fdfbfff1ff0000000033733ffcdfe00f00f063d3cffc0001ffcd00fff00f7fffc0383f801fe00fc
  | 2, 1 => 0xcdccfe7f7fffcc8cc60003500cdcce7fffec03c03c1ec4f21f01fff83ffffffffff9ffffbe00e0078403f3fc0001ffffff
  | 2, 2 => 0xff3233018c80403c03dffffff00000007bdbcf83f801ff00fc0000007fffffc03f733ffcdfeff0ff0ffffc30000001990000
  | 2, 3 => 0xfffffff8003f003373399fdca00fe0f07bdbfc033733ffffca0000000631000700001fefe0000ffffe7ffffc000001ff00fc
  | 2, 4 => 0xff3200198c8d00000019fcd000001f000003fc03373f99ffcb1fffff803fffc0337f399cdff00000f07bd80c00000000ff03
  | 2, 5 => 0x3fffe1ef6ffe0fe007e403f3800001ffff00e0fe007fc032003c03c0000001cf1ff07bdbcffc08c1ffff04
  | 2, 6 => 0xcdcce67372bfc0001ffff001f01ff803ffff800001fff6001cfdfffffffffffffc3ff09fce00e007840033f007c1fff8ff
  | 2, 7 => 0xf00f07fdfcc03373200cd021c01ff003f80c0337320000ca00cdcc800000383ff33ffcdfe000000000000383f83c1f0600
  | 2, 8 => 0xff00007fffc33fc3fc3ffffff000dc0800000003c03c1ef6f300fdcf80003ec03373399cdcafffe007fc03f38ff83e000000
  | 2, 9 => 0xcdcc80000007007c1fefeff1c0000783e3cffcc8cc000000e0ffcfffffffc7007c1e0f8fcffffffe6737287fc7fe00ff03
  | 2, 10 => 0xff00007e7f400033733810908fffdcffffffec0337339fcdcae000007fc000003300199cdc800f00f07bdb087007c1e0f8ff
  | 2, 11 => 0xfdcce7fffebffffffe0f80000fdcfe7fff2bfcc00c66323100f00c07b13c80c003e000700ff32331980810700001e0f8ff
  | 2, 12 => 0xffffff803c3cff3ffc0000000e0fe007fffffc000001ff00fc00f00f07bffcc7337f3f9fdff0001c078323f8700001ffff00
  | 2, 13 => 0xe3fe0f87c1c0003fffe0000f31cf1f07fbe3fc03f73f9fcfca1c01fc803f40f803801ff000ce3fe0f878180003c0001e00f0
  | 2, 14 => 0xff33ff81bfc0c7ffffe00ff0300f00f07bdbcc03fffe000000fff00f000000003c0019fcdf0ffffff87bd803fc00c0663235
  | 2, 15 => 0x784243383f801ff09fcfffff07fffffc03ff3f99cdcaff323319800d003f73f9fcdfa0000007e737f383f8000000f0
  | 3, 0 => 0xe0fe0007c0003f3ffc1ff00fc00cdcc803c3cf83f801fff0ff00ffffe6737280000000000ff1f01ff803fc0383f801ff00ff
  | 3, 1 => 0x1f01f0800240383f83fff00fcff00007842403fc08c066323500cdffe67372ffc08cc60320500f00f0780003fc3fc3ff0f0c
  | 3, 2 => 0x1c01f078323fbfff800000000fff00f1fbdbcc0300301ef6c2e0fe007fc03f000000199cdc800cffce67373bfc0001ffff00
  | 3, 3 => 0xff0ff0f8427fffc0001fefe00ffffff87c3c03fc00019fff00e0000078003f3fcc8cc603035ff01f0783e3fc00000199fd00
  | 3, 4 => 0xf00f0781803803801ff00fc1cfffff83e3fc7c07fe00f803ff00007fffc0c7fc7fe1efff300000f003d80c0000000000f0
  | 3, 5 => 0xfdcfe7ffc0000073399cd02ff3233198c80000370399cd08e3fe00ffc07f3fffffe0000001c01f0783c3fc7007c1e0f8ff
  | 3, 6 => 0x1c01f0787e7fc0000001f0700e3fe037fc0bf003f0019ffff8ff0230784243383c001ff00fcff00000000003fc3fc3e1ff0f
  | 3, 7 => 0xcdc0e64272383f83dff06fc1f01ffffffffc0337321ef600ffffff80003fc03fffe000000fffe0f000000383f801e00000
  | 3, 8 => 0xffff80003f3fc3fc3e109001f01f0f83e7fc000001ffffffe3fe0f87ffc0ffc0000600000fffe0fffffc038c00001f0700
  | 3, 9 => 0xff000007800000300301ef6f3e0fe0f7fc03fc00000199cdcaff00007ffd80003c03c1ef0f31c01f0783e32803c001e000fc
  | 3, 10 => 0x6673403fffffe1f070000cdcce7f3f2bfc08c0000000e3fe0fffc3c33f3ffc1e0f8ffe0fe00078000003fffe0000ff
  | 3, 11 => 0xfff23f07bdbcf8c380201010000ffff80003fc00370381c9ca00fffff8427fc7007c00000f0fffe007fffc03fc3fc3e0080c
  | 3, 12 => 0xfcfe007ffe3f3fffffff9fdffffffccffffff80000006632351c00007e7f4007f37ff99ffcbfcffff7fffbfffcc8cc063231
  | 3, 13 => 0x1f0033000c807ffffffffcdfee000007ff3403fffffffefeffe0f00f7ffdbcfffc001fffff01c01c0783e32b833733ffcdca
  | 3, 14 => 0xe0fe007ffdbf383f8019900c800f00007bdbc3fffffffffffcffcffcfe7373bffc7fdffffffffcdfcfffffff833001ff00c8
  | 3, 15 => 0xfffe0f7fffffc00000000f0001ccdfce67372b83ff320000001c00000000000733733f9fdcaffcdcce67372800c8cc000035
  | 4, 0 => 0xffcdcc8000000700001e0f8fc00f0000000003f00001fff800e0ffcce67372bfffffffffffffffffffffff2873c03dfefef3
  | 4, 1 => 0xfffffffffdbfc7337f2000000fffffffffffcf83c001ff00f0fffffffffe3ff8cc80c060200e3ffcfe7f3f2b800000000000
  | 4, 2 => 0x3f3fff3fffdffff00006673400000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9056f510002bdbea42bbfff504af05f2fbdbcfebfbfdfff6ff9c57f57abe3fe615bd5eaf0ff6fa90aefffd43ffffff55afaf
  | 0, 1 => 0x4af05f2fbdbce615bd5eaf0ffffa90affffd43c3fa81ff50fc9856f57abc3fdbff77f15afab9056a07a943f0214154aaf0f3
  | 0, 2 => 0x6fa95f856bc0e715fd540a8af65fdcceff77ebebfbfd55a6af9c57f57abe3fdbfe57f15afa3ffa90affffd42d62423fbdd50
  | 0, 3 => 0x2dd95deeff7cd2a8028bef6500000002a941436bdbfdfef6ff0050002a943c097373399cdcaffffffd56bebdbea42bbfff50
  | 0, 4 => 0xf0fea07fd43f3ffffff55afafdef7ff7fbfbfc96242399cd40f0fea07fd43f2715fd5eaf8ff6ff95feffffcffea42b55af00
  | 0, 5 => 0xc01006abe141bff77fbffffb9c57f57abe3fdbea42b15af0048f0552fbc3cfffffff55afaf4af05f2fbdbcd03c000be50f0
  | 0, 6 => 0x6fa90aefffd42415bd5ea50ff0056f500002bed43e8341090c6fa90aefffd412bc17cbef6f3d0f6a07f943f3debeab550f0c
  | 0, 7 => 0x6ff95feffffcdbff77f9defeb25cdccc463629bff77fbffffb0f015f802bc0d8ea02a15070025cdcce6737292bc17c14a6a3
  | 0, 8 => 0x9c01007abe143fea42bffff5063feff8541ebffea42bffff509c57f57abe3ffc3fa815500ac0056f500002bfffffffffffff
  | 0, 9 => 0x295855aafc7cc000000aa5050f0fea07fd43f03d5eaa00afacb0dea07ed43f3fffffffffffff0fea07fd43f3ffffffffffff
  | 0, 10 => 0xffffffd56bebfcffaabff57fcb50fa0d042433c3fa81ff50fcdef7ff7fbfbfdbea42bbfff500c55d56abe3effea42bffff50
  | 0, 11 => 0x4af05f2fbdbcd2bc17cbef6f3ffffffd56bebfffe57ffffff3ffa90ad56bc03fffeabfffffc60a8006fd4140973733118d8a
  | 0, 12 => 0x63feff8541ebfffe57ffffff30056f52a943fe715fd5eaf8ff4af05f2fbdbcfffe57ffffff325cdcce67372830055400a803
  | 0, 13 => 0xb5dfecfef77fbc3fa81ff50fcd6a7aa5503832d43e83eb595c9056f510002bc97373399cdcada3233198c8d497373399cdca
  | 0, 14 => 0xfcfff57ffe3ffc2a155ff50536fa90aefffd4097373399cdcaba0eff506983fffffffffffff08d05d2ebd3cfffffffffffff
  | 0, 15 => 0xf0fea055402b3c3fa81ff50fcffa90affffd41afe17ebff7f3fffffffffffffffffff55afaf258908e673502700401eaf850
  | 1, 0 => 0x9002201000013ffffffffffff6ffddfeffffed17c402be59f04af05f2739b8c3c057eaaff53fafeff7ffdbfd9ea42a150f00
  | 1, 1 => 0x6fedceeffff69bff77fbffffbfafeff7ffdbffffffffffffff63a80aafd5d412bc17cbef6f3ffffaaffffff2715fd540a8af
  | 1, 2 => 0x9c57f57abe3fd8ea02abf57509006a0100003183f201bf50f8ffa90affffd42501e8140080c6ff95fe77bf8ef77ff7fbfdff
  | 1, 3 => 0x4af05f0529a8fffffffffffff63a80a8541c01b2a55415a8039056a07a943f0962423118d009c57f57abe3ffffe57ffffff3
  | 1, 4 => 0xdaf6ff7fbdbfd2a9aa8bef65c6ffddfeffffedbff77fbffffb9c57f57abe3fed57fd74109afffffffffffffed565574109a3
  | 1, 5 => 0xf0a8007fd414097373399cdca2f095f806bc0e715fd5eaf8fff0fea07fd43f37bdffd54aeaf9356aafa95ff0015bd4aa50ff
  | 1, 6 => 0xffedcefffff68977ff799cdef25cdcceef77683c057e00af0325cdcce673729028000be50500501008002403fffeabfffffc
  | 1, 7 => 0xb5cdccfef7768973733118d8a65fdcceff77ebffffff55afaf2dddddeeff7efcffaabff57fcbf0fffd06bc3fc3fa81ff50fc
  | 1, 8 => 0x65fdccc5636aa715fd5eaf8fff3feaaffd5ff3c3fa81ff50fc4af05f2fbdbcc94360301090825cdcce6737298ea02a150700
  | 1, 9 => 0xf0fea07fd43f12bc17cbef6f325c94ce673708977733bbddfa258908e6735003c057e00af03b50fa0d04243097373399cdca
  | 1, 10 => 0x55000000fffffff55afafb50fa0d042430977ff7bbddff0f015f802bc0db7f777bffdfbffffffd56bebc3c057e00af03
  | 1, 11 => 0xd0f6a07f943f03c057e00af0325cdcceef77692bc17cbef6f30056f500002bfc3fa81ff50fc0000000000003ffffffffffff
  | 1, 12 => 0xb5dfecf6737ba7d5fffeaffff6ffddfeffffeffffeabfffffc9000007a94140001a8000000cffa95fffffd4c3c042a00af00
  | 1, 13 => 0x65fdcce7737aa715fd5eaf8ff9056a07a943f2d77fb3fbddfebd5ff5fafe7fffea42bffff5025dfece6737b92bc17cbef6f3
  | 1, 14 => 0x56a000002b12bc17cbef6f3ffffffffffffc97777799cdeb258908eef7540000000aa5050005055000028ed43e8341090c
  | 1, 15 => 0xdef7ff7fbfbff6880086632109c57f5723a3be400880ea50549056f57a943fed77fb3518dae25894c846340bc3fbd5ff50ff
  | 2, 0 => 0x2a94141bff77fbffffbffffffd56bebc973733bbddda4af05f2fbdbcffea42bffff50fff95ffffffcfc3fa81ff50fc
  | 2, 1 => 0xbddffdfeff7fe4048c440002525cdcceef77692bc17cbef6f39f57fffabffffffffffffffffb05ea07ad43f3fea42bffff50
  | 2, 2 => 0x4a201301088052bc17cbef6f30000002a94143ebfaa9fff6fc258908eef7543d7ffb3ffddfeffafaaffffd7096242399cd40
  | 2, 3 => 0xffffffffffffcb73733bbfdda4af6ff2fbdbfc973733bbddda258908e6735037a8429fefe506fffffefffffe415a81ea50fc
  | 2, 4 => 0xda3222198c8d196a423bfdd500056f500002bcbf377f99efcb0f57ff802bebc977ff799cdef4aa05f2fbd94c000000000000
  | 2, 5 => 0x85055002828d2bdbfcbef6fff0fea07fd43f3fea42bffff50f0fea07fd43f36bdbfd54a6afdef7ff7fbfbfffeacabffff54
  | 2, 6 => 0x6fedcee77bf2bfffeabfffffc0f015f802bc0feaa029fff650fffffffffffffd7fe83ff59fcb00ea05040033f3ffd5fff8ff
  | 2, 7 => 0x4af05f2fbdbcc973733118d8a0e015f002b80c973733118d8a6fedcec56be2bd7ffb3ffddfe9056a050002b18aa028150600
  | 2, 8 => 0xffa90affffd42d43e83eb595c250d80c0424212bc17cbef6f30054d500002acb7777799edebffffaaffffff18ea02a150700
  | 2, 9 => 0x2dddddc46b6af7bdffdfefeff9c51557abe3cf68c8cc442225ffffffffffffe715fd5eaf8fffffffff77bfbd3fc57e14afa3
  | 2, 10 => 0xffa90affffd40973733118d8afffddffffffed97b733bfdddaf0fea07fd43f097362399cdc84af05f2fbdbce715fd5eaf8ff
  | 2, 11 => 0x6ffdceeffffebffffffffffff6ffddfeffffef68c04c66323140f04c2fb53c80c002a000700d222221100812715fd5eaf8ff
  | 2, 12 => 0xffffffffffffff3ffd555a8aff0fea07fd43f0000000aa50504af05f2fbdbcef77ff7fbfdff9457e47ab63fbfea42bffff50
  | 2, 13 => 0x63a80a8541c00015bd40000afdcf7f57fbe3fd9fb73b9dcfca0d015d802b40fc2ba81ff505c63a80a8541c0343da81fe50fc
  | 2, 14 => 0x4f215f812bc0c3c057e00af03daf6ff7fbdbfc977ff7118daffff95fd56be8d97e423bfddf0fffffffffffff68c8cc663235
  | 2, 15 => 0x3c3fa81ff50fcffffffffffffc97373399cdcada3233198c8d5bff77fbffffbb5dfa8fef77f3c3fa81ff50fc
  | 3, 0 => 0x60a8000540003f3ffd5fff8ff2dddddeeff7efe3fbd5fff0ff25dffde6737bc0000000000000f015f802bc0fc3fa81ff50fc
  | 3, 1 => 0x501008002403c3fa81ff50fcb50900d04240240088062101425cddde67372e6808cc4022054af05f2fbdbced43e8341090c
  | 3, 2 => 0x9c57f57abe3fffffeab55afacdaf05f3fbdbcd2b8138bef6d2f8fef57ffc3fc97362399cdc825cfece67373bfea42bffff50
  | 3, 3 => 0xb50fa0d042433fea42bffff5067a90a8543c03fea42bffff50f0fea07fd43f368c8cc663235ffffffffffffcb62423bbfd50
  | 3, 4 => 0x42a00a0501802c03a81eb505c9c57f57abe3fc3c057e00af03ffa90affffd413fc57ebefff30a005f002980e415a81ea50fc
  | 3, 5 => 0x6ffddfeffffec96253399cd42da3233198c8d496362399cd48f1fea0ffd47f3ffffff55afaf9c57f57abe3ff7bdffdfefeff
  | 3, 6 => 0x9c57f57abe3fc000000000000f2fea27fd4bf1bff62bbffff89002201000013c3fa81ff50fcda20021108802d43e8341090c
  | 3, 7 => 0x25cd80e652723cbfaa9ff56fc0f015faabfd4dbfb73bbfffdaffffffd56bebc015bd40000afffffffd56bebfc3fa81ff50fc
  | 3, 8 => 0x56f500002bed43e8341090c9d57f5fabe7fc000000aa505063a80a8541c02400000400000ffa90affffd418ea02a150700
  | 3, 9 => 0xffa90affffd412bc17cbef6f3f0fef57fd43fc96242399cd40ffa90affffd412bc17cbef6f39c57f57abe3ff43da81fe50fc
  | 3, 10 => 0x6fa90ae77bd03ffffff55afaf25cdcce67372a40088040000463a80a8541c03f3ffd5fff8fff0fea07fd43f0977ff7118daf
  | 3, 11 => 0xdaf27f3fbdbdc8420020101000056f500002bc95371389c9ca0056f500002be715fd5eaf8ffffffaaffffff2d43e8341090c
  | 3, 12 => 0xfcffa07ffe3f3ffffffffffffffffeeffffff8000000221010bd8908feff540bf377f99efcbfeffff7fffbff68c8cc663235
  | 3, 13 => 0xa00130008807fffffffffffff5a908fff7543fffffffffffffaf85f7ffdbcfffe42bfffff09c45c47abe36bd7b733ffddda
  | 3, 14 => 0xfafeaa7ffdbf3c3fa81dd40ec4af00a2fbdbc3ffffffffffffb5cfecf67373bfffffffffffffffffffffffffc3b201ff50d8
  | 3, 15 => 0xffffffffffffc200000aaf050bddffdf67b7bfd7ffb3558dae9c0100502a002f73733fbfddaffedcef77bf280048c4000025
  | 4, 0 => 0xffedced56be2a715e81eaf8fc40f0000500283f2a401fff850f5ffecf7737bbfffffffffffffffffffffffff7bc57dfefef3
  | 4, 1 => 0xffffffffffffef77ff751adaffffffffffffffc3e001ff50f0ffffffffffffd08800804020067edcee773f2bc2a001550000
  | 4, 2 => 0x3f7fff7fffdffffa90af77bd012a802814a600
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 531 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 531 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 531 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 531 then wireAt i else 0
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
  | 5 => 3
  | 6 => 180
  | 7 => 153
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdfc0f82fc3557888af545670
  | 6, 0 => 0x5ed54a5b5ebc9a965b9286915548aee354c47c19549050575400fd6552f4c2e451a343644f3e79534dfa09174cc57cfd4c26b8294b4ae3804b3018514a57339c48c6e59e488ef4d548496737481a6ab5467c6dee43cf73df43c44d2d431e3bb8431cf3b9403457703cf7e42b3af902df3ac1232839cdd02635a0112f3041e845300602c32f2d86492f0c72f42dd847892bb0dd5b2b1c58de2adad7442a91b45b297bd6b4233fbac721426b55205897a01bf6e47d1af4975a1a1f546919b761931877335113db5ac411e2d63e11ccc2350e53edc40c0c0be20ba175330ace55e0087858d107095dab06d6224f06381e05055be6bc041ad10900801e3f00036e50
  | 6, 1 => 0xbfcb28acbeda8ed8be193f55b7b9446db75a4d25b55f7cfeb439c4edb37edee2a42acc9ca36c82a6a2a32ab8a1735eb8a0d45d679f7364629f0d008d9e5110449d1644c09c72aa449c3c45df97dfa5f796d6920496a4588294a006b6941aa3599274dee1923e7a7c92263c098fb8f0368f828bd18d3cb058849696d083d3314b80de744d7dacd9be7c41fc3b7c11cded7b599e377a98cb6d7a4e55d67a1e2e1f799a149077dcdcc27773e10e76fd8b3876c2c74b7373bd037325ee4e719c2cef7049a8fe6cd6168e6cc4fbe86c0bc6936b8fccd76b537dc56ac9a0146a090d3d69db50af697eb2c2679f422c65670bb264e2f223647d0e3a633f1bc460d528e8
  | 6, 2 => 0xfe16532efcae8785fa99f3e6fa6a8375fa15da57f9b2c5b9f6470184f5e09760f4f5115ff46f7170f3ef82caf21d5fb3f1790bf9f16d60a1f0c56ec5f09c2883f0180ef4efbb3833ef63ae9cee0e3d00ede039d8ed7bd9c2ed5c2049ebb3215dea5777b5e9f1b767e9dcbec8e9cf4f17e87169f6e77c9ba2e7746d00e735c8bce57b0ba5e544a740e18fdf17e02859f5df0605d7dec80774d4cce91cd2f55908d245414bd1bae366ce2d337fcd9ef831cd0eb38acb1180a7cad2f963ca6dd2d8c4e83d42c0d52e00c0c6bb49c015c6af
  | 7, 0 => 0x6e9734406c3d62636b8fccd76237e4036158986e60d528e860128e285e6360a25dbcaf685899568b5639d7715490505752439cf94db619184d18717a4b992bdd49fe200c486f17d848162d04465ab11545634a5d44af196a43cdcf09418bafcc41600f224042d75a3f93e2033c149d0e3ab14e07397c1ef637f55f5c34a25ea631dc96bc301c74862ca8ecb52a91b45b287b75b527c82ae42748436a26730b352630013825f99cd32335010222ba1db9227ca2761ec8bef21d0f26af1af4975a1a00f7961937359f188433c317df43a7167b46f411bbc5fe0ea25c1e0e53edc40c79c2e70ae4364a0858044206d6224f06381e0505e26ce30410101900801e3f
  | 7, 1 => 0xcb1180a7ca018d11c61f4c9cc43353a3c3f8c224c22797cdc1dbd4e9c19369e0bfbc8cbbbf90d5a9bf1e7a2ebde3c01fbd6f92d9bbfa8f1fbbe62fe1b7de0986b5221adbb37edee2b199eab7af7c3136ade89a7bad493005acf257f6ac3ff49aa874a1b3a5f907d3a58d623aa422d9b2a3443e13a2b93b3ba0ad7f65a097e2039f909f199d8aec769a5356d498fdd2c694f7694f938d211390d1326890717f2f8fe17c3b8f7fbbff8e0218ce8dcd670d8db77acb87ff24d784574ada841349d283d3314b83944a52816b31018048d7967f0203f57dacd9be7cea3efe7c11cded7beb353a7a82c5b978344e507779127676aee369760fbadb72e6ee546edd27e5
  | 7, 2 => 0xffbd837ffe693546fa1244b6f8c72963f756560bf68b80a2f41c5357f3e5eef2f3cd93e8ee0e3d00ecb0e873ec8db53feac77145e9d1c694e8f0e5ade8e0e979e6934dd7e1f8dbbee136a523df0605d7de436b17d88b95bfd4c2746ed4247024ce6c705e
  | 8, 0 => 0xce6c705eacf257f68dcd670d8048d7964b992bdd2748436a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x121000a1008410002100061000e10000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8
  | 6, 0 => 0x3ce76124a4691082592c9289
  | 6, 1 => 0x2dfa410493aad4900c261319
  | 6, 2 => 0x86138a549e8547128da6b649
  | 6, 3 => 0x869509259f0c1f8dc5d8da79
  | 6, 4 => 0xa293a124d91935527407938b
  | 6, 5 => 0x2fae5717a13ec59
  | 7, 0 => 0x25924b279251389a09319279
  | 7, 1 => 0x3096492692612493c9461c69
  | 7, 2 => 0x3c93a925984928924924928b
  | 7, 3 => 0x38ae79249256a4b249249289
  | 7, 4 => 0x13a5e49271a4c249249
  | 8, 0 => 0x9249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 313 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 313 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1274 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1274 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264)))))))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 738 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 738 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 24, 28)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340276828475929382186022358776813715456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110763__k11_aux

theorem PEqualNP.Outside.V_meta_110763__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475929382186022358776813715456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475929382186022358776813715456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110763__k11_aux.upper, PEqualNP.Outside.V_meta_110763__k11_aux.lower⟩
