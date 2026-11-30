import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110665__k11_aux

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
def goal_122 : Nat := 0xff00ff00cc000000ff00000000000000ff00ff00cc000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0fff0f0f00000ff00000000000000fff0fff0f0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xf0f0f0f0f0f000008080000000000000f0f0f0f0f0f000008080000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0fff0fcf00000ff00000000000000fff0fff0fcf00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff0fff0fcf00000ff80000000000000fff0fff0fcf00000ff80000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 56), (26, 58), (26, 90), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (50, 58), (72, 104), (74, 90), (74, 106), (82, 90), (88, 90), (88, 120), (96, 104), (98, 106), (112, 120), (114, 122)]
def r1sG : List Nat := [24, 26, 26, 40, 40, 42, 42, 48, 50, 72, 74, 74, 82, 88, 88, 96, 98, 112, 114]
def r2sG : List Nat := [56, 58, 90, 56, 104, 58, 106, 56, 58, 104, 90, 106, 90, 90, 120, 104, 106, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [46292404955192, 81544691202152]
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
  | 0, 0 => 0x781f8ce30e1b9fe8eb37fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7cbfbceb5fffffe9eb37fe54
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 84), (68, 100), (72, 104), (76, 92), (76, 108), (80, 84), (88, 92), (88, 120), (96, 100), (96, 104), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 36, 40, 40, 44, 44, 48, 52, 52, 68, 68, 72, 76, 76, 80, 88, 88, 96, 96, 112, 112]
def r2sG : List Nat := [84, 56, 60, 92, 100, 56, 104, 60, 108, 56, 60, 116, 84, 100, 104, 92, 108, 84, 92, 120, 100, 104, 116, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [48500052350008, 83683887560788]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff0ce0e0f0dc1ee01bd9dfff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf96ff6ce9eafadc7ee57bd9dfff959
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (51, 55), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 84), (81, 85), (82, 86), (83, 87), (96, 100), (97, 101), (98, 102), (99, 103), (112, 116), (113, 117), (114, 118), (115, 119)]
def r1sG : List Nat := [20, 21, 22, 23, 23, 36, 37, 38, 39, 39, 51, 52, 53, 53, 54, 54, 68, 68, 69, 69, 70, 70, 71, 71, 80, 81, 82, 83, 96, 97, 98, 99, 112, 113, 114, 115]
def r2sG : List Nat := [84, 85, 86, 55, 87, 100, 101, 102, 55, 103, 55, 116, 55, 117, 55, 118, 84, 100, 85, 101, 86, 102, 87, 103, 84, 85, 86, 87, 100, 101, 102, 103, 116, 117, 118, 119]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [78164767761492, 78233218798692]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0b9dfc4
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0880088008800880088008800880088ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xcccf0c79caaacc375aff000ffe0f0f00fc1f000fffbff888c00718fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcccf0d79caaacc775aff0aaffe8f0f55fd1ffffffffff888c05718fffffaaf7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (52, 60), (52, 116), (54, 62), (54, 118), (68, 84), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 90), (88, 90), (88, 92), (88, 120), (96, 100), (96, 104), (98, 102), (98, 106), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 24, 26, 26, 28, 28, 30, 30, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 68, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 88, 88, 88, 96, 96, 98, 98, 112, 112, 114, 114]
def r2sG : List Nat := [84, 86, 56, 58, 90, 60, 92, 62, 94, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 58, 60, 116, 62, 118, 84, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 84, 86, 90, 90, 92, 120, 100, 104, 102, 106, 116, 120, 118, 122]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [50707698444344, 125680814930020, 125474086074458, 48500086036024, 85891534305364]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7c9c242
  | 6, 0 => 0xfb022fceef1d8f74ade52d5477c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154015401540154015402222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401100110015401540110011002828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015556aaaaaaaa22222222aaaaaaaa222222200000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4315b064615a06943610636158067436156
  | 7, 0, 0 => 0x4361506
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
  | 0, 0 => 0x7fffffc038fe007f9fccc1b36659966bfc0001fffe00f0fc007e007fc000cc007f9980003c7f9e1f8ffffffe000000
  | 0, 1 => 0xff1c07fe0180c3c0ffe07fe00ff1b367fffe6803fffe0001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2eaa2b2abcfe0bff9fccc3b36659966bfe0ab5fffeacf0fd52feaa7feaacee0bff9bc554fc7f9e1f8fffffff455753
  | 0, 1 => 0x550c07d00180c3c0ab4055600ffbbbf7fffef801f54a000153
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9c9dcc0d1b75da4bba2731a4e83f0f7ea47cb63083134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x9b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (51, 55), (51, 59), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (112, 116), (112, 120), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123)]
def r1sG : List Nat := [20, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 51, 52, 52, 53, 53, 53, 54, 54, 54, 68, 68, 69, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 98, 98, 99, 99, 112, 112, 113, 113, 114, 114, 115, 115]
def r2sG : List Nat := [84, 85, 86, 55, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 100, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 58, 55, 59, 60, 116, 55, 61, 117, 55, 62, 118, 84, 100, 85, 101, 86, 102, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 90, 87, 91, 90, 92, 120, 91, 93, 121, 100, 104, 101, 105, 102, 106, 103, 107, 116, 120, 117, 121, 118, 122, 119, 123]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [87063808063592, 58769536603191, 126646596417640, 86995355067476, 125474069363034, 98059730310200, 126578479872055, 58408759343159, 50707715287352, 125680833090916, 86995357939802, 86995220522068, 98351348922458, 48500102879032, 126577892669530, 49603909671480, 46292489557304, 47396296612920, 86995357939796, 58613944301668, 97990571676762, 85891551148372]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 31
  | 6 => 588
  | 7 => 1991
  | 8 => 1027
  | 9 => 57
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3bc06b91
  | 5, 0 => 0xedeb8a68e09b7ce0d12440c1cbdf5650b1319c70ab8e0290a0f597a193293ab57594ea73695978fe6412582d56abd6825316a1c0516c8db45166ec114b72fd9e48df79964692ebda439a8f253f4f99433a317e63388d6ae33531698532bb39bd31126dbc2a95fb4b1b8b14fe1b6e01e0146304a409850ba50868c39a
  | 6, 0 => 0x1585ec131516d1ed14d380b114b1784314993e861454941c13cce6dc13810d0912f62ab612b62a7c1273cb6611cc76e7114a7ff91136291810c8355c0f8c32a00f7a6dde0f16fb550ec930df0e3ef57c0dd5866d0db140450d78eb260d2a02ee0d02f5cb0d02421b0cfb0c270c3e09770afe86b20a2f024c09f6570c09d210e409a901a90984466e08e7c17508e67ca2083bae3407dc9dab078ae0c1072e118306851cce05b635310549c76d0548e5cc0516426104e9cd9004e98572047c4d100453b61d043f70d203fd8a5d03eb20ac03d0530a0370393602c804d902afa11d01c6b55201b1e65201954e92017a876f012ce92c010185fd003fdc58001c3259
  | 6, 1 => 0x3252ec23324a02a8319eea1e317399a1316b9a3931677e73312380623101187d303a79092ff112752fdecf212d6a87432cebedb02bfff2522abb6952297fb650284c12b32839668027feca57266a5817263c34b825a086ef259e45c2259bcdca259638ff24dfea8924cd6e6e24c741592490ac85242868b7241ae3c023d20f75239b2187232f8d6f2281a701227dd52f220fa3fb21fe232b21bc9e692180cd6b20acc3ff205506d31fed9b801fc407ce1fb82d731e16f1201d07eda61c0e6c1f1bf153be1ba1e3591a7343021a47a9771a27e8a81a22a6d019dbbd35188d9ff3185d500c184f683a184ee5ed17f6bf5a17d1e8d617a4ec2916c44f9916363569
  | 6, 2 => 0x4ec45ac74e99625d4e0507784a219f004a1895214a0a3a07491731a948e7f2804878206e480f9dc2473dd5be47114a0d46d9b8fa466b1ff946667cb5464a36c445ea4ce4459642d4445d76cc4418f5f243e71562432de64f42d9cfd442bda79f42a05edc4283636c41f8eb4d4118978c40f7fddb40d44b24408f186f4067eae4401f490f3fd00c863fafe1663f54a44e3f45516a3eefdd4e3df2c24f3daf0b163d34d7703d18ce7a3c0e5eb43c08f4103bdfca733bda709f3b6168e43b5d79373add65343aa2a7b539e07eda38c22a6b384c915637fb2b2d37c30aa63701c371366fd6a2364602ee35f76c9c35a40757350d72e83502832d33f29f7432994a4c
  | 6, 3 => 0x6a823c776a311b716a01ee9269ea25df68fe834168c9e918686ad0dc68197aee67d056d0674df78066f16155669f3f02665c70b6654fd4b064fb8abb64f8f5bb6489f5e16476afec6434e2a1638b1476635d993c628b6c5f6244c95c60a487fd5fcc97555fc9eb835f923f9e5ea46c3d5d5d4f485d3febd55d3d6f455bd298605bb3103d5b5bddee5b0be0ed5a84da6e5a56ee935a50880e5970f9a45960bc74594311d45912f1fe591270ca58b976ee58a5b39b57f368ff57e91b0f5716337856e38e9556da7b7856bd98f55597e4b152109a1b51d1490751cdd38151cabb7c51a00bb950ee2d9b5097999e505ff6074fe1595f4fdcc65c4f77209e4f409316
  | 6, 4 => 0x808fc40d8086f01480311839801fd85b7fd71a307fa6af497f9c865d7f8eaca07f54d1e87eccb92a7eb02e2f7e7140697e59e26a7cbf41307c3838047c1d81f77c0ea33f7a82e5ef79c5099c799b9cfb78f50fda78c24ec9789afcba78635a2677d76b2e7768f9a17767aed1776571aa76cae02d76b6160c76372dc875c8eaa1756cf2637557dab875548abc74e9776774e070bf744938a873e36f6073dafe6073887f707307307472e2861572c552a77261553f72507ff0723a3698720cd94571addb4c7198337a71712b9b711f757f707c0f73701c89ad701126487009635a6f3694be6e6b4eb56dbed2d46dbbdc706daebf836d98f4416d0915d56c7f1843
  | 6, 5 => 0x9e2590ec9d6182269d588c439d32eb259cb5ef6e9c7e2a929ba615049b8d484a9b52a0209b40a8cf9acd71129ab1c06a9a706eee993439e697ef8ab29796fbc1977e74529773a2c0966fbb0e96566d4b961a4d9894105b5193d4a30f9381b5be930080e792c7fbc092a8168991b32a88918796dd915a94a690eb8a8f90b49cb990afb8a690842cdb8f9fde3c8f59985e8ec247828ea2c6d78dfce7db8d2e94bb8d2d49eb8d13aa078cf978fa8cdf4d178cdb9e198be0f9628b5b8a4c8a0ff7cc890e09fe88f181d88862de5888441cf48773766687242ec28625db0d85db53d285a3c81a85331189848f052283846dee82b6536b81a75b4c817bac6580e95cc4
  | 6, 6 => 0xb820e00db74318d0b70fdd23b6f7ec62b6815e4fb667e2cfb65ab9e9b56b23e4b5210f05b4ec3902b4ce64eeb40aa391b4064413b37d4853b33afe0ab21a17efb1c02771b1375680b1183b3ab0acc47ab01c7196aea0a298ae4b25beadf4fb33adb525ccad970ceaad7fdfb5ad56a50dacfd1881ac3c6165abf1edd8abe40478abdfe8b2abd13238ab90a10eab5caeeeaa924d59aa548321a970daf8a959a536a8f82a4ba8b1c270a74b81dea67553c0a5af0ee7a5657956a39e86e1a2c654b6a225edf4a1a827b2a19111bca1905331a15ff497a0fbc724a0f495aaa0951ecfa05a1352a02b8d43a016b001a00ebe809f90a9f59f0916c49f08c9d49ee26c30
  | 6, 7 => 0xdd386a9edc2d213adb32b517d8f9859ed8d8de04d721a469d5e8cc24d4faac52d482d852d39d8cf9d2b7980ad2a58994d229d03ad1fcf940d1ec5201d1dae6fcd15bf8d4d12d4ba0d06efc84cc6d90d2cc4325bbcb6697daca177b52c893e799c8541d43c8453d60c80af92dc7870dcfc6f9422dc54cbe6ac53009ffc4dc3a0fc405e489c4009e3ec3e0a4aac3744c4fc30365e9c2f08aadc2bb316cc1f91b77c19ddb00c1813e13c15c094fc14d4ac5c11ed75ac0ffd72bc0442bcdbfad1b1bbf5f408abf446e33bf191d62bf06ea5fbf00a3b5bedce13abd523a13bbdce0baba97b34eba78e074ba3e9c41ba278a0dba1a5619b9ed4653b968478db96108cf
  | 6, 8 => 0xfb6d40aafb2a693efb029a42fa1040bff99e1443f91d864df8342c27f74b0d6af735710df67c7166f67313e6f5e7ea8ff5d8101ff5d78a13f59d915ff490ecd5f4497d07f3e2f5eef3d42023f3b5db85f3365544f284d521f1b23549f1802e07f1434a6cf0af9807f0ae4d37f02ccc3af0071012ef834ab2ef243276eecc2cb8ee90cbeeed3dbce6ec261583ec1baf67ebe40677ebb4ec55eb450315eaf479b2ea3528abe9ecb04be8dffbfae8115e80e705713ae704dad0e6e12b12e6a28b07e569f858e531c4f3e4c531f4e44672fae4061119e3e5d85de34217c4e169cb94e1039e56dfa743e8df4548b4df026578df026020decb4b77de986f54de17a98b
  | 6, 9 => 0xff3698dffecbb897fec072e2fe6ae497fe1534b5fdcb68d2fd4ad619fcf08f62fced076bfc8ff7dbfc48e837fc1fc58b
  | 7, 0 => 0x72f7f9a072b8fbc0703f3cf06e6a5af06da9beb06d0221406cb4f9006c0046706af3e7e069ee05906931115067ddc87067b72fa06702c4b061fa53005f64e7405da0f7805d95f5205b0d54a059368410585680905674f4a05566afd0538722e0531292b050ec96f04cf7e7604c274a2047e33be045ad5920453a71604532787037b89870378c96603747a5c036d905c03652a72034829b8031d5df90313334203037fac030285c302f6ee5302f1115b02d6b59702c3a51a02af43b60268c7ad024a6857021f21580218019b01f2ab5901d9bbc601574ffd0139acb001337034010131ed00e3454100df4cef00bd337000957acb0056996900296a2e00086ca6
  | 7, 1 => 0xfc21ad20f69f3ba0f14147b0f00e8f20eda3acc0e977a600e46261f0e34febe0e1b05030e18e35e0e150fb00e0908ff0dffa8a60df55ab60d65691d0d1898a10d16ba5e0cefce3c0cd3c1610c451f2e0c33e2950c1a8ae60bfb55720bee46010be626c50bda75390bb16cc90b4e86960b37ca880b2abbb60b1c73410aef37990a91bd830a8a9ccb0a8682730a61ec200a5779500a3f68350a35e04f0a15f3e709e8b8d709e815d909abf82b09ab03ee09a901a9098f4acd098a78780959526e092ba0000929abb7090b87f80909518d0908571508ff05a508b20ca8089a90f10891d3ec0854b3340846faa1083f91a8083bae3407fc343f07dca6b807b3f6a5
  | 7, 2 => 0x185335d2182d10ee181c0ca31815c0da180bc521179f56e0175e0d31173fb09717219a4d16ff47ca16c0768316658c1a166030cc165ad6cc163d2d17163044fe15ef054815e1007b158ea45c157ca56d153fddbe14e9bf2214dc0db014a271321479277d14550642143cdd4213dda92213db80c413cca60e13b0aa6913870ab21385109f137d159a13608136134c178f134094ce1333ac3613208772130fd46b1295148f1250a6cc12456c1d12373fbc122f385d122b4304120d0f3e12047e7411ded80711dcad8f11ca90d311bc74d3116c38d11129b4bb110fb50c1101aadf10ffcc9c10fe772e10c2f505109319551090d49310820ec210048b0e0fd4a575
  | 7, 3 => 0x20b904b820ae5540208cfc2520843979206a9523205b4efb2014f6c6200418631fb9757b1f83d1e61f5c86281f3b29621f0ebbb21edc11f81e8a09ba1e54eed61e40051e1e22fe391e16f1201df8bd821dcbec641dc56f2a1dc012fd1d3650a61cfaceec1cf746f51cf51ab41cda30641cd19f961cbc460c1caf01861ca7503e1c71e4881c3ecf361c1b4f211c0c404f1bf5e1041be5404a1be0f1111bbca6341bb75dc71bad57cd1baa94c31b61e0a31b5a390f1b248dd21b1e071b1ae187861ad7126d1abab8251a8af6b41a3cd7d11a27e8a81a10a4a219fe0bd519edad7f19c4bac919864850191b9f8b19011df918b6bc6618a97400188ddd571874ded0
  | 7, 4 => 0x28ccdb7c28c747de28b5ac2028a985ec289969d02891e9e2284d8d9527ef95a927e6dd3527a47321279117b5278b7ca527780b052763609f274327e326c7b76426c41248268e3f46267a268c265d7657261946f32608a2b82604191425b64e9e259602d125305469252081eb24dc2bde24a7126b24974fb82457c9732449b05c23e7ab3f23e0a01d23daaaca23d7913623d41cd623d20f7523d0c4a523b7fcdb23abb3e7238fa2e9233bb58923283cb8231151c22304fb0d22fe1ce922fa8dcb22ee679722e8322522c9928a227764612273fc40221de1df2203a0be21f97daf21af3d4421aef5ac2174f911216f511921665c9f20d44a1520cdc9e520cc7845
  | 7, 5 => 0x32385ea93204fa4d31d426d331d1db693164e7e8313979af30f8a76830ea050630e893b330cdbf4d30c1874830be633530b1484b30a4d5ff3083e3a1308333002fa77c282f81dc8a2f4f3ae72f3605002f24dae12f1cdf502f0fa6db2ee83a8a2ea2529b2e5488252e50538c2e30869a2de1a7bd2dcef4e22d475e712d0d35552d054bb12cc663a72c4f87552c46766c2c3280dc2c0bc31d2bf82b272ba205482b9e37bc2b895bc02b87e9732b5f5dba2b41ce8e2b30777a2b2ee6b12ae907422ae2ad042abb391d2aba6c822aacedf72a974a332a6230c02a23f4e02a1bc42929ffda8d29e348752992d30e293bf0c229018c1128fb3b4428f0bc2c28e73446
  | 7, 6 => 0x3bc6ce883bc32dcc3bac22e33b8dcaae3af7f12a3ad32eb03a6dfa2b3a6769953a36cbd73a14a5ed3a12801f3a0ea20039fd135939db5d6439c4b5a9399419c339886664395d73d23918c5e2390150a338b4604b3878e26b37ccf3823786d8fd377d3bda37754f5e3734ec33372418d336c2c61036bd191836a54b32367e9fd23652973f364a855436269e4a3615600935e429ae35c8ed5935bce913359441ce3582d56735687935352a87163511e8b534ffb5ba34ee810e349c32e3346fc1b13442dad0343e582e3403f10633a88a1d33a2557d3397d085338cd1a733754981336bcf103315346132c06a0632c021e832bdc41632988ce5328181fc327dfa05
  | 7, 7 => 0x43dcf02d43beafb743b0f56d43a9c22543442cca430dda2242eea78f42aed54d428bfec1428814b94286ca784283636c427d6d00425cbab84207394041f4a30541ee1c4e41d04df241a38352416c2cd94128b85840f7fddb40bf425e40b0f8cf4089a6054080d43740777f62406732c9405f465d3fd7371e3f66c3a93f61959f3f5a3a443f4384b93f1495483f0ca2f23f0028873ed3e4373ecf1afe3e9e3d9f3e5784fc3e1573a43e0eeced3df1af803dc122773dbcd7213d6d90453d6696e63d45f12b3d41f7523d3b064c3d306db33d18ce7a3ca71c6e3c766e513c57cc1b3c338dad3c24b81e3c1464d73c08f4103be97a793bdc04213bd1a9983bcbb196
  | 7, 8 => 0x4c83a5fa4c7868a14c37c6724c30b8a94c0a31dc4c04f3214bf7bf074ba9c4c84b71dfa84b526d134b4d97c54b4b224f4b1f58a54b1ddb444b1db7e34b0f9b704b01ae4b4afd6da54afb74aa4af7ca634ae07b7b4abd17144ab3b23d4a80849f49dd75b7496e2537496638ed494dc8ea49489e2a491384b748e36a4a48be5a614891a86948871e5a485aadf0484b38dc48471d16483e998a481ce81547fe851e47bbb5f447b23817479ddf184793b53d4767001747554273472c79c2471a17ac46a7880d464306104634331745b5c21a45a8854c459003fa45553f8844c5664a44b67073449aec0f449786b1449028304474265b446036eb4458a0864434ab20
  | 7, 9 => 0x5503964854edeb3854d16d1a54c5c3a15497707f54907275547a41505462dc1653fe502253b74a9a53b5266e538e8c5d5302960f52e892b352dc176d525f7f1352351872522f72ed51faa84251d60f31518a81b5517d032a5175d9c35171bdfd5149e0dc5143c95d510e3f3a510ba27b50ffbcde508aa8df505711a45044b8935025c54b50163bdf50145d9c4f9b58fd4f9ad1f84f2366ae4eeebebe4ec45ac74ebfaadc4eb01f0b4e53b6504e50438c4e0b11554e04f6154dd8066a4dd37e114dd2f6ac4dc1855d4dab52544d9eef3e4d9dd3c94d9b1f0e4d4045134d3320ad4cfe34a34cc975b84cbe08404cafc42b4ca055284c9e3ebe4c9b77ea4c87408b
  | 7, 10 => 0x5bbbe13e5b3fd6e45b2f385c5b255c2c5b043a625b0364165af9d14a5af582115ae63bb05adb56825abeb49d5a9addfb5a9ace705a9269665a7d058d5a7aa1765a5d21cb5a5679105a44c58d5a3f1ea55a25d20559cac03a59b96e77599be48f595eac2659571cb4593f69f95922bc1f59193b285843081a57e3f66c57c7afeb57ba3e1f57b3b7685760a783575a3980572a366257105f8756fee7b256cf2e8f56bd98f556b5173b56b3e7e056b1351956996fef5688b657566de42456650c9956522feb56515fdf5644c5d0563011c7562838e4561afe2755eca32755e5f96d55d15a3455ae46e155a41e6f558beff55578dbed556ef3b35542dcad5517ad0b
  | 7, 11 => 0x6489f5e1648545f6645d12ab6403b6576401096263d7187c63686534635751e363481620630f399962f5311d62f2ad8e62e40f5e62d1bbfe62750143622ef63a61e3510b61c4ca0961b5560761824b9e6176ff936148733a614187b8610e0eaf6105ed1760da198d60c2b5c860b4ef9f60b0a0666090e5c3602988995fe8db155fd12aa25f57bf115f508c135f4173ee5f02e4255efa1cd85ef0a4835ecd89fe5ea905645e5e39bd5e4d2a625e2af37d5e0501665ded0e415dbf7c615d85382e5d774cf85d637a325d448e255d378f395cbb1baa5c8b7c2c5c6f06355c5e68305c13339a5c09abb45bf9ce315bf34b495beec3b25be1c1aa5bcef71f5bc1c96e
  | 7, 12 => 0x6cfe579d6cf638bd6cf2899a6cec92016cc13a4b6c99e6ea6c8a5b1b6c895a616c7422766c5f0b096c30ddd46c1d2efc6b93c19d6b828e3b6b7f01cc6b34f9f16aef6af06ac5e3956ac05b686a9942516a5d6d8d6a38353a69fc764669f047d169df908669d17f0b69b666e969944ca7698375266931d89668c8312968b04f7268825ff8686eb7e96849dfc2683442a46810f87c67f8662167f50e0767cdcc3e67ba188f67a33ad967886c83676ab943675ce0b8675cdf6967501ccf674db0906747949567429e44673f4c2866fc8cd366c92d0466c3e85266b9042166028f3c65f834e665d8a34865cb6ba365a3f96a6599a71c6566451d653df48664e4a61b
  | 7, 13 => 0x76382ba37635c756761b003276163cae75b65fd375b2caa275ae762f75a999bc75a5dada756f97c5751a0d7c74ffc07c74fe44c974e94e5574d11cd374a825d4748714507480cfe8743ee0ce73ec8ea573d834ca7387e253737b8eb1736e5d0673405c56732faf9d7318b35072e6cfca72cc7d5d72b1571272395a8871d4fb067199e6aa718fe5f4713c407e71168137710571fe70f86d2570ec57cc70eaf74670e66c6970abd6ca708c04e07060791570426b72703e3a6a6f41c2ea6edb41df6ed9ebf36ece9a516e93a4626e6c0d696e623f736e3170506e295eb96e144d456e1286a16e1219f96e0f47026e0351376df255666dc51f236d8d4b056d01e508
  | 7, 14 => 0x7eb5b3787e9994d17e6a77537e1641fe7e0913087e01dd267df9ddbe7deab6337dd0fff87d814a4c7d4e079d7d475ee27d2cd0197d2177ed7d172f8c7d0d2faf7cfd474b7cea88a37c6b15987c5a822b7c049b887bf5e21c7bf58cb67be6b32d7bbd82d77b6994847b57b72e7b57b2a27b4e4f277b4e07a07b34023b7b2246947b205a2c7b1a1ca07a8977857a68497c7a5ea1907a2dbd7279a8248379a21aeb798b3f5379700894796f7775795538f87911f3f078d5104f78c7fc7178c3b67878975718787729be786ac26e776d562d775abe127747599877353d2377210dc97713c9a176f2570576edce1f76a18abe767f722f76547652764a4c7b76497d33
  | 7, 15 => 0x8882b637884a06e787ef607b87e2d2c08768387b8761a369875bae16872c744a86fba0df86cc72ee8687d549867f20358645f255861c2e0f860e2510860575f985c0b9b685ad787d8561294c8550838c852758b684b0128484a63bd98496e31e8494356b848f9194847892e484554d6183f759d683e9d2f583af0ef98395fa1283631c42834dc4028327345183085bea82f8317e82ee477482a18ab2827399558266625e82649a208215a0808211b84281e2ca1681e18a5581ab1ba081a8115581a4018581673100815e45788159c9f08142ead8812d36fe80c18dc380b0623380980f6f80761e00806297bd8028538a7f9565377f6643967f61f45d7ebd748f
  | 7, 16 => 0x913362cd9113a2ba9110daea90faa97290e33b3890dcb83e90c20f4b90864efd9079741d90243caa901b65d28ff2cada8fee5acd8fd751e68f978ba18f7be49c8f5dd3288f338dec8f0e14ce8ee289038ec594d28ec322f78e7b24738e51afca8e3dd48c8e24fbd48de891008dac16758da56d178da333cb8d93fd858d5841f38d4c72af8d44168d8d32f1478d30e9e78d20592c8d1c1ad58cd964bb8cc120bc8cafb00e8c36d43f8c0fcc978bafc4db8ba786738b8c1a448b41456d8b25766d8adaba358ac96ee18a4cadd08a45159489b4ce2489a4f14a8972a068895177728943d5b089253d2989005f2788f0527d88de689b88da089388b0944588856b3a
  | 7, 17 => 0x99f4be9d99d39a8b99a96ef6999572f69971b2cb996a544a99599e19993a6305991a769d98dce24798dcbe0e98d1cf549886f9ef983f724e981e022997be88cd97bb0c7997aebae5979d4292979656a2974c7aef97332a1496ffd3bf96ec295d96d51fb796cecf1f96c8486896c5f82596673857965f42d8965daa8996416d5295faf2c595f68762957ad50394e1a58794d7cd7594c26a9994b35c5a93fa080b93dbdd1893da54a193d1fa3b93cbe0d2937bc7e49346e5669305119f92ec62f192cf923192cbdb9a92c9a7e9929de29c926e7697926ace639267466c9248a434924010ff9221ab1091d10b0191c827d091bb27d0917a4b4e9162ab0991519451
  | 7, 18 => 0xa1d567b1a1d49452a1c664f7a1bba7cca1b19ad6a17419bfa1237ddaa0c97d86a0c6f477a010f3e09fe3b1b99f8d96e79f73db939f2cd1209f25729f9ef5815a9ee672889ee33ce79ebae6bd9ea443139e9a6f8f9e7462ac9e4b06549e2701e89e1e2fe69e176ecb9e0b91d79dede79d9dbd96649d56dcac9d45d37e9d39eba59d1992669d12b76f9cf785229cbc98229c8f7fe39c89ed749c83ed149c8253ef9c780b329c5450049c05d7fc9bec60869b956f4a9b8d484a9b8654d09b7673659b7335b09b680f909b14c1819b0e5f319abc16a09ab5ef7f9ab2a5309a9081629a8db0ae9a8d30b19a552cae9a3e72399a383f6a9a1ae87b9a06c13999ffa31e
  | 7, 19 => 0xa9efc862a9e05fcaa9d234e8a9be5ca7a999d69aa9979555a966df96a959a536a954f54ba93f929ca92d13a9a8d2b317a8c8c70fa8b2df49a8564541a830697da82e5aaba816a15ca7f529a7a7df69cca7dcc229a7c51076a7a34756a76bb016a7504c7ea710465ba6d67604a664adcfa6572f44a641fffca638dc61a610798ba60bcf3aa5df2d46a5ae07a4a596f8baa54b9c4ea52e01a8a4d3afe8a476667ba44f2b4aa401d783a40160d4a3f43a8ba39e86e1a399d6f6a38b0130a37e9414a378b4b9a359989fa3597091a31ddd0da3120dc9a2d4b0bba2c013dda2b19b44a2754b28a23c6f93a235a56da23591f7a2332987a209c314a20981f4a1d88848
  | 7, 20 => 0xb25cfa5ab2050e1db1ea7882b15b0a64b12eba5eb125cd7db11c225ab0b93c27b061f5bdb03d9177b0040d53afff8846aff5525cafdf39f1afb28417afaa1dc6afa095e0af7c2f46af750a15af5fa4cfaf5c0aa0af52cb6aaf36190aaf311aadaf2ac814af153b88aeb1f0d4ae34a141ae25113bae1cc239adc0bf04adbefb81ad97e07ead8ac0eaad49e388ad3a037dad17eb54ad121609acef2883acc4bd5cacadb6c1aca355a0ac9d4b7eac8c4250ac65e7a8ac5c4aceac5bd2c7ac2d1129ac1fcc24ac1622fbac124d99abcaee65aba17a17ab739c09ab3d98d1ab064891aaf39326aadd1ef4aabb13fbaa9420a4aa8805b3aa5056b2aa1d5a1ca9f41e6d
  | 7, 21 => 0xbabe8c3ababbfff4baa095d9ba7e2584ba6651f4ba3e9c41ba1a5619b9c5edefb9509c4ab94cd0e8b9375b9fb908a40ab8d73c9cb8c5fb2db89a4bd5b88b3d03b87a7b33b876b4d8b86da8c8b846c6edb7f81430b7e080c4b7c8b347b7a1f54db739b4d9b720f2d4b710088cb6d3c395b6a0808bb5f18713b5d6b45db5d52153b5cf45d4b5c516d5b5baa69bb57b861fb56e394bb55bb435b5582c3eb54488cab5422f97b530286ab52b7830b51290e2b50de9bfb50cda0bb50a61c8b4f05d68b4ccb289b4ac0da2b45b3c1bb41d8dc3b41304f0b4098ec8b3dd09e5b3c3bd06b374fb76b30ac071b2e488ceb2df2d80b2d23b4ab2b65ccfb298a124b25f9167
  | 7, 22 => 0xc244f79fc22a08b0c2279907c21db6f2c1ef4465c1df61dcc1dcdf04c1af5cdcc19019f2c18604b2c1609695c1384c06c1275bc5c0f75b16c0e47d7ec0c99b53c0b3447cc0ad224fc05b6139c057779fc047c27ec042572fc041c7febf96f89dbf83f7c1bf7ad17dbf5f408abf332672bedce13abeb67797be86551cbe5ac951be555a6cbe47eddbbdde2517bdd6c696bdbd99c6bda6d551bd816734bd7c0a4ebd767ab2bd67066dbd4bc386bd339cbebd3034d4bd166e26bd0e6ebebcf52ed7bc62989dbc48b831bc42ac35bc21c0afbbe8989fbbc864ccbbc40b66bbb0548ebba7e2a8bb4add57bb3b416bbb34bab4bb1884c3bae4bf4cbace1b3bbac6341e
  | 7, 23 => 0xc9e741a6c9e5c2adc9bb2ccdc97b1a82c963e4c0c94af57dc945605bc93cc506c91b24fdc9173a43c8c84686c8c49cb4c8af9a56c8a1028ac8a0bafdc861f688c813aa97c80af92dc8064942c7adb006c77d6521c7560acdc72cc71fc71ad989c6e5d93ac6e1bd74c6db6c58c6c25750c6b2796bc67ed741c64ed787c646d81fc61e73d1c5fce653c5fba838c5c6048cc5baed76c5b4b80ac56fb8e0c56630fac55a2346c5469705c5464492c537b917c53154c8c5186684c4852277c4843f77c48290e4c465a25dc43be9b6c42598aac40e01fdc3e25d53c3a8c66bc33afd29c3378b52c3376a2fc3246cf4c2d8d9ffc2d18c7bc2c98d13c2c02331c2b02354
  | 7, 24 => 0xd130158dd10e4e51d0e8f49cd0d19668d0cfb8d0d0c93758d0a536ebd083f994d0563805d02fd559d02833bad008803ed001ffc4cfe00e55cfcce651cf8fac33cf6442f3cf38cdaacf007eb0cefcf6b9ced644e2ceb75b5dce860bb7ce80a2d6ce6cd0a9ce30afc8ce2061b1ce143b7dce135fd6ce0eb41bcda85886cd679067cd3d5fe9cd3421fbcd2dcdf1cd2b7e07ccf1fc32ccb0237dcca9240dcc88d239cc6737a0cc56b154cc493475cc478247cc34ea2ccbfc2d62cbedf5bbcbd7cb9acbc5e90bcb9fec7acb82671bcb7e32e3cb761153cb735301cb4a570dcb214f4fcb1e4658cad384d9cad1201bcac3a190ca961a2eca413250ca0183f6c9f7080b
  | 7, 25 => 0xd73385e9d72631afd7244ef1d70bc4e8d6ecf6dfd6cf9d79d68ad725d682427ad670a0d3d65b3f0fd654ba97d64c5e49d633f60ad61e9a62d6076318d600ba5dd5fe0f03d5e8cc24d5db0910d5998810d5723b89d5669d3bd52c3a82d52267b9d511be73d4f3ebffd4da488ed4bd2fccd48eb43cd486754ad46da0e1d46bfa92d46a1c4fd44bf036d43ee6d4d42cda16d40d082cd400d373d3e17c61d3dcf19fd3d6489fd3bf3db6d39c51fed34c6c91d33c15ccd2f06e18d2d081b0d2c617f7d28a48fcd275bea4d25b7666d240b5b8d227c0c0d204e39ed202a09cd1f00881d1b12bfdd1ad1defd1a91410d1833311d17678aed16d7dc2d14c61b5d140a754
  | 7, 26 => 0xdf12aa53df0df2f6df0dc7fedf026020deea97d0deb3187cdeaa51e0de50faa1de096a95ddf25f6fdde397fcdddfbb85ddbba01fddb4c4c7dda7b50cdd87a3d8dd749ccbdd5f9754dd5c091fdd5737c6dd455094dd3a5e15dd008727dcae06e2dc9f5b07dc8abbcedc773f0edc7605b3dc61a627dc475d5cdc3e8f5edc3a1f75dc198727dc185a64dbef145fdbc2816ddbbbd8b2db8b9fa6db78bcafdb33a2eadb2d59dedb2d4183db2135bedae8fa02dad3b4f7daa84752da9ae5d0da7580f9d9ec8cf9d9c529f5d9b69e25d969bdaed95954fbd92f797bd8c02ba6d8b3a6c1d8ab8c6dd8726130d8540ed5d84cc917d82b1f97d81694bbd8034276d74b9fcc
  | 7, 27 => 0xe73c13c8e734feb3e7125129e69d1a69e668c321e6686c9ce65905a8e6422b07e603d098e6036a68e5d3c32de5c79adee5abbc3ae592816be575d4bfe563cd62e520ea3ce519b546e4e67999e4d821d4e4d3fea7e4ae3a4ae49d734ee485ba91e457fac5e43e99c8e41e57c3e3fe676ce3e840e8e3e5fccbe3e02e5be3d9d697e3c85480e37f4679e36fac04e31ab5a9e2acace3e29b2344e26e299fe2443485e23cc773e2326e0de21090ece1fd57a2e1e899f6e18d4dece182e072e17ae10ae14ef3e7e13de105e1366727e0f8803fe0e9f8b1e0cf0ae9e0a2eb0ae08e32fbe0560425e02ea024e01c9ac7e0119ff1dfc005fcdf7e4a35df4da885df358e02
  | 7, 28 => 0xee0f2c2aedc8dd90edc161b4edbdd211edb5ee6dedb1d2a7eda63b9ded970bf3ed8889f2ed853575ed828e9eed6113afed4a3ecaecdf4bdaecd6a87fecb0f16cec953893ec951fcaec8630b2ec4e636dec48cf8fec26a709ec25c5f2ec1a5c24ec1a55b1ec0c0acfeba62559eb8a2c20eb7c9501eb477ce2eb0ec2d4eab89a10eaa59ab9ea5ac554e9f30323e9d6bf0ce9d2a346e9c6fc6ce9a35f3de99c96b3e988f496e984d8d0e8f75c4ae8bdf12de8b96856e8a85c02e8a59ddce84f7ceae8438673e8314373e82947f4e81538b7e7f9ecdfe7f61a17e7ed8c62e7e1bd1ee7d97a98e7c77049e7ab29c5e7911db5e776ca17e776c717e74ea068e744fa7d
  | 7, 29 => 0xf75b0221f7481018f7107282f70d37abf6fc0241f6c7e8b2f6be1b59f62ab9b9f60ee08cf5ef30d3f55daa45f55cc17ef53c2b1cf4d3bca8f4cee2faf4c93604f4b04334f494a606f48dc47df47a0e00f47418e3f44aa8f3f4264e6df4216b0bf3e65ab9f3c09ea2f3a93316f3a53ff6f3a0b23af39be306f38df48bf3667e36f3643e79f342bbfbf2f19ae5f2cf9289f2cf0fadf264f621f2536c16f25056e8f2467e6df21c923ff1ff58a8f1ee5b8bf1e2f5d1f1e1c55ef19ff405f14bf770f0b3f493f0a15c78f08ea6edf06f9b64f05a6807f042d506efeb3a30efd58197efcfb7edef9277bbef57b508ef189e53ef08c131eeaa9cb3ee6744aaee573222
  | 7, 30 => 0xfdf39789fdacc1effd9c6aa0fd8d0b63fd5aec58fd0886c5fcead502fcd36892fc9fed1afc792c06fc6db308fc6ba056fc699d43fc67ec09fc5978d2fc4a3acdfc09642efbaa49f4fb9fd784fb44f4a7fb3c0fc5fb3a3182fb2d709bfb1aa348fb0291e7faa06856fa7ade33fa73d564fa6d2ca9fa0434e2f9deadd5f9dc8960f9d2d0b7f9b12052f99d1572f97bbcf7f9573119f946cffaf90d2aacf906bdb1f8e4b3acf8d869e2f89ec72ff88a6de2f87247fdf86e9ce7f8652d4af8633169f860be5ef85763bff8534844f84907b6f8452433f83ca36cf7bb82e7f7b43823f7aedcd5f7ae3510f79fce03f78595cbf783f96ff77d9447f766e720f75ce064
  | 7, 31 => 0xffba6adbffb18372ff8e117aff3a73d5ff237150ff07581cfe204b9f
  | 8, 0 => 0x1398ef5013741cbf136e7e0313172ba712afea60127e084312621fea120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10cf47f7100673930fd78a7a0ebf39420e6e27760dc84fe20dadfa5a0d7d6c860c96cc030c5d09e50c51f0e90c3965cf0bfe0a830b907baf0b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d109362f25090539cd07d6e69c07a8ecb8078e7200072f7f9a072b44210703f3cf06e1b52404f8aa7204e2615e0430c5bf03c5ab72039fa6b50335e21d030b9f2e030285c302c61e3b029f3d0302211b0c021425eb0207384501dbcf0801203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x237cdf7523511c7e224ab55921fceae321b1134021973671216a7a5e213adaef211ed87820e98c7920e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f1de2f31e7a9e281da0ad9c1d6cc1251d29cf891cf51ab41ca7503e1c726da01bfa5e071bcad3701b7a5e6c1b5611741b37b0251b2c93f61afe2ed51ac0a6871a8a871e1a69146e19d9378519cec22119adf713191da05119056fde18f6971718d249fc188644d0182316f117d0b1b817beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c63814d8760714a557e0149d5878143b447a13f1825713e03d4013d5d67113b9b29913b0aa6913a62290139e092c
  | 8, 2 => 0x326090e23229cf8a321af5983209bee431e4c1ee316461b030f8a76830ef0df930be6335304d10ac2fb4642a2efa42272ee480802ecb0af82e8161812e5e87332e5ad0f42e33970b2de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d8ab2772d85324f2d5db3a82d3767d92d0125432cfa0dc62c54b4db2c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929ea602029cf964b299e18fb292cd5a028e43b1e28d33cda28c93b4a285ea28a27fb74ab27b71d742770017726c7b764263c19f42629e4ba2617efd52603f20d25c7729b25050bbd24b7414724adcced24582c8423d66c0123d4433c23c3d3e6
  | 8, 3 => 0x41a5e610416b83fa41579f7d412b806d4129e34b411db98440c24e1740bb7374404bf199403b100f3fa2db913f6bf1183f565a033f4c73e93f3c68383f22939f3ee651823ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583e26646d3d4090303ceb48163c5548163bef7fd43b860e3b3b772aa23b6409d33acd677c3ac240543ab9038339fd135939def1f939c157c7394fb8b4392c4c5d3918c5e238bf936638b598033878e26b379bce5137933a5537839df33758d8c13740a3f836c21e2336703f8936650291360b263135d682b235a63ddb351f28e73517af4534f2412834ee810e3415ef49340a2dc333fa8a6f33c660013380ffa7333debc032624d2e
  | 8, 4 => 0x5288adbf5259d3f6520cb61851e8ca4851b693ab4ff417044fd860234fb656414f47666b4f402cf04f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974d8b8bdc4d4d1ae64d1f0d0a4c976bcf4c3413564c197ce34beff0934bc1e32f4bb054c54b7de2204b4f885c4b1a6c944ad6c4c94a80849f4a3e12424982a83a48f2133348c49ed048812873485d335648262bfc47fe851e47aa8650479eb2bf479b573f4750e8494747e7a84729fcca4719203d46a7880d46a00c7e467d24f3462e36a1460f7327454ab35b451c491b44cc331244a1f9124464ac9d44542e9c4424224d43ce3f7143b590c34328eb01431145a44273a13c423aaae84210a9cf41bedf38
  | 8, 5 => 0x619d587e6176ff93616e6cfb615cecf961437d3a60de9ed75ffebdc45fe8db155f42f66a5ed814615ec4e5225e9179445e76f40d5e46c38d5e2929975e10b92b5df314645d85382e5d2be6265d2578a05d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5e68305c13339a5c09abb45be9bf4c5bc117205bbbe13e5b75e7395b104e755b03cc9f5abc8ed05aaf22835a85d80d5a659f515a3189ca59e3bf5458afec955843cc14583fe4dd5759a0dd5709eed656e4d51856cab36256bc14ea568219115627727b55b5695755b0691a55802c59555817c955432b30551bf51d54faa4b654b439e85497707f53af9a6d536d36bc52f4ce4052c74340
  | 8, 6 => 0x6f18262b6efb5b9c6ece9a516ecdba586e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16d0443e06ccba2d86caaddd26ca5b7746c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bd100ab6ba28d866b6945db6aef6af06ad2bbe86aad1ab56a9ca6ba6a08f33d69f4777369df908669a020e96990f250698745fb694327da6905f1de68cac957689a8b936810f87c67c3833566a83bea66a00faf668492776633c4bb65ac0cb865a3f96a65a07173659bd6d46589e6d0655ad61765386bc5650d018564f452d7648b31c7640b0b2163e72fb76388f31c62e4a824629d57ab6256236e623d59bb61da8d7c61c4ca0961aab76f
  | 8, 7 => 0x7be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47adff66a7a915ed17a8977857a7d51517a72d5957a5260d57a4f05177a4a86af7a32246e79fcbc3979eed83c79eac4a479925e63796de2c778bbf1df789c2ad678684b4e781bbe8877666fac7761408c771805597703944876f5200b768099a47656ba3b763302ef7610422375ae762f75a5dada75a3384475846a7275799391756a51b37546e97a74755ecb744b2fc67433b9e77432ac4a742490e173f2d57473effae773d6544573c806ee739aba4d72f0848b72de8bd97265fc27724be98d723112c271e3484c712eded371246430710a5196709f29e0709007b36ffb47d66fefbffa
  | 8, 8 => 0x8aebb8cd8abc432d8a80765f8a59084f8a4cadd08a31c0758a2c30a9898adeb0896c6154896abc1d891d8b7389162207890870db88f3d1a288d9bf08887fc3178836d176878f7c00873abcfc873a7812869920c38679d8ee863e8dca862c0e7885e9baae85a5fba684a4eb098494356b846c584a845f52cd84554d618379858d834f78638338b34d8335bccb8319792382bdd06b82912c5381825f1681609163814eb24380f8674380bf2f2980761e00805cdfa18059a2528028538a7fc58d287f4e6f717eb1fcf27e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387cc8d37b7cc55b347c6b15987c35fc257c29ac4f7bf5a68f7be7163e7be22436
  | 8, 9 => 0x9953801d98ede31198a02c339856c76d980b9786976cea5a973ed5bb971b78fa971b0b0c971576b396c7ac3d96bfd52d969dce7696598bf096207c3895dafd759579d74f95244d06943c37c09430861d93ef512a93bd7363936e5d7d92e0a5cc92b76c1d9292db56925f47ca92586433924c0e4492251e7692239134916cbbed913ca0a89117501e90f3b9b090bff9e990bb5efa90a7af9c904481bd9016997d8fd5b8278f9deae28f7e85b78f532f108f15c2b78f0439188e8a72468e51afca8d9f7cfb8d8d8c8c8d7050208d3fc2168d217f1f8cf9d90f8cf5db518ca426748ca131358ca08ee28bfe1f158bf9ac1f8bd5dd3d8b46ae338b313f378af104c3
  | 8, 10 => 0xa9a9ef92a9167427a90a9eb1a8d2b317a8b166afa8adeb37a87d0737a7b45779a7a52599a7a34756a7451c10a7325707a69ea38aa6762c30a6132c8fa5e1048ba5979a20a4bc5e18a44f8f04a408e3d7a3bc95ada381d7eaa2dc573ea2856c09a230c1eda22ad984a1f93924a1b7ccb9a1798e48a1227608a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9fb759849fabd1cf9f7083209e7fde839e57715f9ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79d1eedb49cf9dcd99cf57c319c702a6a9c5450049b2729919af4a6149ac5a49b9a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d899563c29
  | 8, 11 => 0xba6412eaba5dd02cba193071ba0fad65b9a9397fb9a197a3b94a71c2b917cd8fb8fca74cb8a6039ab89cf869b7f3667ab777c4cfb7304f88b6e81122b6d8d75bb6b87180b6ad522db54ee1f2b4c678f3b428e0a8b4005fd8b3a73663b398956eb36f1e86b34acaf8b3294770b30751c1b2eae545b2b08fa7b288bb04b2846bcbb2716118b270e6dfb1c7f7b8b1b9b89cb1902a73b1835a13b12b8a76b0def860b0ba412eafe6373aaf3dcd76ae42d19aadeac070ade478c5adb40031ada8e087ac928002ac857047ac6a2aeaac4113c9ac0707d9abb93d63aba938e9aba72f48ab8d39dcab5143c1aaab0016aa8f5ebaaa83b7faaa3c91dea9dcb0daa9c4022c
  | 8, 12 => 0xcb078035caada87dcaa8a944ca6f605dca247a61c9dc7472c9a9074bc9819739c963e4c0c95ae30ec954b4f9c949d226c93813c2c88e04d1c8755623c8056c20c78ef939c74fc98cc749d4ecc6b13515c665ab70c6160ec4c5c05a0ac5abd254c57e8c6bc56e85b2c520b378c50d2899c4fea445c4c3a943c4852277c4724e40c3a8c66bc397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc249bed2c2054b3fc1d0a481c1c7c6d9c1905420c1162fb5c0b1d38bc01f313fbea0b357be9151c1be47eddbbe3cff8dbdadf2e6bd678d02bd29a123bd0b56b6bcfc50b1bceb6dddbca76cc7bc99bf6dbc61b383baf6b536ba841ad7ba7e2584
  | 8, 13 => 0xdd2676c2dcdb46dbdcae7700dc400327db9cc1d4db78bcafdb22e5a3db17a115db1011a3dadfddefda67937eda3bba91d9d02d79d980a4dad9572f2ed92f797bd8bf007fd8a058a1d76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d5a17579d56e1b5dd56a2110d553ab03d54d50f2d513ef94d4f91132d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3261dd9d303e22ad2ef3c3dd2e7ae7fd220727dd1bae1c4d18f0176d170931fd134612bd1300d07d0a58c92cfa4cb5dcf7e006acf1e1ca8cee4c0d7ce791111cdfdc547cdd866edcd94c6eecd75390ecd3d5fe9cb9ed109cb56f0a8cb510693cb4a5d35cb10881bcb0bf4d2
  | 8, 14 => 0xef8f5aa1ef56e089ef463ff4eee682d4ee9ef714ee5db8d9ee573222ee43f5cfee40ed3bee18f3a5ed6113afed4cb68cec49cb77ec02065ceb9a0147eb94363ceb6e52dfeb693e5bea5ac554e9b0e5b2e955a311e92179cde81538b7e7b46f4be7ab06f8e7a23e5ee7919837e6c9add1e6b6c017e65117a9e646e807e642a797e60659a2e605e7c2e5e6e061e5b3348ae548998ee5439b84e5427ecae4fa4eb6e4ee52bee48b24f7e43e99c8e3e7eb29e3db6be9e2699555e24d3f82e231d891e1e9a166e19a597ce0119ff1dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026
  | 8, 15 => 0xfeb4916afea82cddfe9888c1fe1aa226fe02d276fdf39789fde618fefdcbb131fdae81a5fd95197efd6648a9fcfd74c7fcd07d12fc519ce6fc481500fc1715cdfbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2fb2d709bfb28c0b0faea3f8cfa7fc083fa3b72c5fa0434e2f9eda84ff98187cef889789af8213c27f7e6f7f4f7705476f6775773f5fca222f5d284e5f589f083f54c801ef52ca743f50052a3f4ea3e47f4e5aef1f4a87c20f498f3c6f43ab31cf406f4ecf2d80fa1f2cdd8a2f29d48ebf2355aabf2301733f1b3c92ff1585dc2f1551f9cf1009c85f0fa02bdf0f93e04f0ca0198f0c94cbff0af7675f09d6ea6f09436cef06e3af4efbf048e
  | 8, 16 => 0xff8781e4ff6babe3ff59cf87
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779a11191f490a7af9c904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fcccfcccfcccfcccf888f888f888f888fff0fff0fcf0fcf0fff0fff0fcf0fcf0ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0fff0fcf0fcf0ff80ff80cc80cc80ffffffffffffffff0000000000000000
  | 0, 1 => 0xfcf0fcf0fcf0fcf0cc80cc80cc80cc80fc88fc88fc88fc88fc88fc88fc88fc88ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffff00000000000000000000ff80ff80cc80cc80ff80ff80cc80cc80f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xffff0000ffff00000000000000000000ff88ff8800000000ff88ff8800000000cccccccccccc88888888888888888888fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf00000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffaa000000000000ccccccccccccccccccccccccccccccccffffffff000000000000000000000000
  | 0, 3 => 0xfcf0fcf0fcf0fcf08880888088808880ffccffccffccffccffccffccffccffccfcf0fcf0fcf0fcf0eca0eca0eca0eca0ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffaa000000000000ffaa000000000000ffffffff00000000ffff000000000000cccc8888cccc88888888888888888888
  | 0, 4 => 0xf0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0ffffffffcccccccc0000000000000000ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0f0f0f0f08080808080808080ff88ff88cc88cc88ff88ff88cc88cc880077007700770077007700770077007700000000ffffffff00000000ffffffffcccccccccccccccc8888888888888888
  | 0, 5 => 0xffffffff00000000ffa0ffa000000000ff00ff00aa00aa00ff00ff00aa00aa0000000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff00000000000000000000ffffffffffffffff030f030f030f030f030f030f030f030fffffffff00000000ffaa000000000000
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffaa0000ffaa0000cccc0000cccc0000cccc0000cccc0000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff00000088880000cccccccc88880000cccccccccccccccccccccccccc88cc88cc88cc88
  | 0, 7 => 0xff00ff00ff00ff00ff00aa00ff00aa00ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33cc888888cc888888cc888888cc888888ffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f00000f0f0f0f0f0f000008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
  | 0, 8 => 0xcccccccccccc0000cccccccccccc0000cc880000cc880000cc880000cc880000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f00000000033333333333333337777777777777777cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 9 => 0x33333333333333333333333333333333ffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000ff880000ff880000ffffffff00000000ffaaffaa00000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff00000088888888888888888888888888888888f0f0f0f0f0f0f0f000a000a000a000a0
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fff0fff000000000fff0fff000000000f0f00000f0f00000f0f00000f0f00000ffffffff00000000ffffaaaa00000000f0f0f0f0f0f0f0f08080000080800000ccccccccccccccccc0c0c0c0c0c0c0c0fff0fff0f0f0f0f0aaa0aaa0a0a0a0a000000000ffffffff0000ffffffffffff
  | 0, 11 => 0x88888888cccccccc88888888ccccccccf0f0f0f0f0f0f0f0f0f0f0f000000000fff0fff000000000ffa0ffa000000000cc88cc88cc00cc00cc88cc88cc00cc00ffffffffffff0000aaaaaaaaaaaa0000ffff0000fcfc0000ffff0000fcfc0000ffccffccccccccccffccffccccccccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 0, 12 => 0xffffffffffffffff8888000088880000ffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccccccccc8888000088880000cccccccccccccccc0088008800880088ccccffffccccffffccccffffccccfffffff00000fff00000ffa00000ffa00000
  | 0, 13 => 0xccccffffccccffff8888ffff8888ffffcc88cc00cc88cc00cc88cc00cc88cc00ffffffffffffffff8888888888888888cccccccccccccccc0000000000000000ff00ff0000ff00ffff00ff0000ff00ffcccc0000cccc00008888000088880000fcccfcccfcccfccca888a888a888a888ffffffffcccc0000ffffffffcccc0000
  | 0, 14 => 0xfffff0f0fffff0f0fffff0f0fffff0f000ff00ff33ff33ff00ff00ff33ff33ffffaaffaacc88cc88cc88cc88cc88cc88ffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00000000000000000aaaaaaaa00000000aaaaaaaa00000000ff80ff80ff80ff80ff80ff80ff80ff800f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f
  | 0, 15 => 0xcccccccccccccccc8080808080808080ffffffff00000000ffaaff0000000000ffff0000ffff0000aaaa0000aaaa0000cc80cc80cc80cc80cc80cc80cc80cc80aaaaaaaaaaaaaaaaaaaaaaaa00000000cc88ffffcc88ffffcc88ffffcc88ffffff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f00000
  | 1, 0 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f088888888cccccccc8888888888888888f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffafffa00000000ffaaffaa00000000fff0fff0fff0fff0ff00ff00ff00ff00ffffffffff00ff00ffaaffaaff00ff008c8c8c8c8c8c8c8c8888888888888888ff00ff00ff00ff00aa00aa00aa00aa00
  | 1, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a000000000ffffffffffffffffffaa0000ffaa0000ffaaffaaffaaffaa0000000000000000ffff0000ffff00000000ffff0000ffffcc88cc88cc88cc888888888888888888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fff00000fff00000fff00000fff00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 2 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ccccccccccccccccdddddddddddddddd33773377337733773377337733773377ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 1, 3 => 0xffff0000ffff0055ffff0055ffffffffffffffff0000ffffffffffff0000fcf0fcf0fcf0fcf0a8a0a8a0a8a0a8a0aaaa0000aaaa0000aaaa0000aaaa0000cc88ffaacc88ffaacc88ffaacc88ffaa88888888cccc888888888888cccc8888fff0fff0fff0fff00000000000000000fcf0fcf0fcf0fcf0ccc0ccc0ccc0ccc0
  | 1, 4 => 0xfffa0000fffa0000ffaa0000ffaa0000ffffffff00000000cccccccc00000000fffffffffffffffff0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc0055555555555555555555555555555555ccc8ccc8ccc8ccc8cc88cc88cc88cc88ffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa00000000
  | 1, 5 => 0xffaa0000ffff0000ffaa0000ffff0000f0f0f0f0f0f0f0f0a0a00000a0a00000ffffffffffffffffffaaffaa00000000ffff0000ffff0000ffaa0000ff000000fffffffffcfcfcfc0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0f000f000f000f000f000f000f000f000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 6 => 0x337700003377000033770000337700008c888c888c888c888c888c888c888c88ffffffffffffffffffff0000ffff0000cccccccccccccccc888888880000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e033330000333300007777000077770000
  | 1, 7 => 0xffaaffaa00000000ffaaffaa00000000cccccccccccccccc88888888ccccccccff00ff00ff00ff00ff00ff00aa00aa0033330000333300003333000033330000ffffffffffffffffffffffff0000000088888888ffffffff88888888ffffffff00000000cccccccc00000000ccccccccffffffffcccccccccccccccccccccccc
  | 1, 8 => 0x7777777777777777ccccffffccccffff8888aaaa8888aaaaffffffffffffffffaaaaaaaaaaaaaaaa0000ffffffff00000000ffffffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffaaffff00000000ffaaffff00000000aa88aa88aa88aa88aa88aa88aa88aa88ffffffff00000000ff88ff8800000000
  | 1, 9 => 0xcccc3333cccc3333cccc3333cccc3333ffccffccccccccccaa88aa888888888888888888000000008888888800000000cccc0000cccc0000cc880000cc880000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffccffccccccccccff88ff888888888880808080808080808080808080808080ffffffffcccccccc8888888888888888
  | 1, 10 => 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0fcfcfcfcfcfcfcfc8888888888888888cccccccccccccccccccc0000cccc00003333ffff3333ffff3333ffff3333ffffffffffffcc88cc88cc88cc88cc88cc88ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccccccccc00cc00cccccccccc00cc00aaaa0000aaaa0000aaaa000000000000
  | 1, 11 => 0xfcfcfcfcfcfcfcfc0000000000000000ff00ff00cc000000ff00ff00cc0000008888000088880000888800008888000080808080cccccccc80808080ccccccccffffffffffffaaaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffafffafffafffa0000000000000000fffafffa00000000fffafffa00000000
  | 1, 12 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a73737373737373737373737373737373ffff0000ffff0000ffaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a033333333333333332222222222222222fc00fc00fc00fc00fc00fc00fc00fc00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 13 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffff00000000ffaaaaaa00000000fcf8fcf8fcf8fcf8cc88cc88cc88cc88fca8fca8fca8fca8cc88cc88cc88cc88cccccccccccccccccccc8888cccc8888cccc0000cccc0000cccc000000000000aaaa000000000000aaaa00000000000088888888cc88cc8888888888cc88cc88
  | 1, 14 => 0x5f5f5f5f5f5f5f5fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccccc0c0ccccc0c0cccc8080cccc8080cccccccccccccccc8888cccc8888ccccf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fffa0000fffa0000fffa0000fffa0000ffffffffffff0000ffff000000000000cc88cc88cccccccccc88cc88cccccccc
  | 1, 15 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0c080c080c080c0808c8c00008c8c00008c8c00008c8c00000000ffff0000ffffffffffffffffffffcccccccccccccccc3333333333333333ffffccccffffccccffffccccffffccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 2, 0 => 0xcccccccc33333333cccccccc33333333f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0ffff0000ffff0000ffa00000ffa00000aaaaaaaa00000000aaaa00000000000000000000ffffffff00550055ffffffff0000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffff
  | 2, 1 => 0xcccccccccccccccccccccccc88888888ff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcc88cccccc88cccccc88cccccc88cccccc00cc00cc00cc00cc88cc88cc88cc88ccccccccccccccccc8c8c8c8c8c8c8c877777777333333337777777733333333ccc8ccc8ccc8ccc88888888888888888
  | 2, 2 => 0xff0000ffff0000ffff0000ffff0000ffcccccc00cccccc00cccccc00cccccc00aaaaaaaaaaaaaaaa8888888888888888ffffffffff00ff00aaaaaaaaaa00aa00cccc8888cccc8888cccc8888cccc8888aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffff0000000000000000ffffffff8888ffff8888ffff8888ffff8888ffff
  | 2, 3 => 0x88880000cccc000088880000cccc0000ff00ff00cc00cc00ff00ff00000000000000ffff0000ffffffff0000ffff0000ccc0ccc0ccc0ccc0cc80cc80cc80cc808c8c88888c8c88888c8c88888c8c8888fff0fff0f0f0f0f0ffa0ffa0a0a0a0a0ff00ff00cc00cc00ff00ff0088008800aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 2, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffff8888ffff8888888888888888888800000000000000000055005500550055a0a00000a0a00000a0a00000a0a00000a0a0a0a0ffffffffa0a0a0a0ffffffffaaaaffff00000000aaaaffff00000000ffffff00ffffff00ffaaff00ffaaff00
  | 2, 5 => 0xfffffafafffffafaaaaaaaaaaaaaaaaacccccccccc88cc88cccccccccc88cc8800000000000000005555555555555555ffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8cfcfcfcfcccccccccfcfcfcfcccccccc
  | 2, 6 => 0xccccffccccccffccccccffccccccffcca0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffcc00cc00ffffffffcc00cc0000aa00aa00aa00aa00aa00aa00aa00aaaaaaffffaaaaffffaaaaffffaaaaffff
  | 2, 7 => 0xffaaffaaffaaffaacc88cc88cc88cc888888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaacccccccccccc0000cccc0000cccc000033333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 8 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffaaffaaffaaffaabbbb0000bbbb0000bbbb0000bbbb0000a0a0a0a000000000a0a0a0a00000000055505550555055505550555055505550ccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffffaaaa00000000aaaaaaaa00000000
  | 2, 9 => 0x55555555000000005555555500000000ffffffffffffffff000000000000ffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaaffff0000cccc0000cccc0000cccc000050505050505050505050505050505050f0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00550055005500550055005500550055faaafaaafaaafaaafaaafaaafaaafaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0bbbbbbbb00000000bbbbbbbb00000000ddddddddccccccccddddddddcccccccc
  | 2, 11 => 0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffa00000ffa00000ffa00000ffa00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000ffaaffaaff00ff00ffaaffaaff00ff000000cccc0000cccc0000cccc0000cccc
  | 2, 12 => 0xaaaaaaaaaaaaaaaaff880000ff880000ff880000ff880000aaaaaaaa88888888aaaaaaaa88888888fcfcf0f0fcfcf0f0cccc0000cccc0000fafafafafafafafaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000ffffffffffffffffaaaaaaaa00000000
  | 2, 13 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaa03030303030303033333333333333333ffaaffaaffffffffffaaffaaffffffffffffcc88ffffcc88ffffcc88ffffcc88aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ffffff0000000000000000000000000055555555ffffffffff00ff00ff00ff00ff55ff55ff55ff55
  | 2, 14 => 0xafafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333ccddccddccddccddccddccddccddccddfffafffafffafffaffaaffaaffaaffaa33003300330033003300330033003300000f000fffffffff000f000ffffffffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 2, 15 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888ffaaaaaaff000000ffaaaaaaff000000ffffffff00000000a0a0a0a00000000055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffccffccffccffccff88ff88ff88ff88
  | 3, 0 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaa00000aaa00000aaa00000aaa000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff000005555000055550000555500005555000033333030333330303333303033333030ff88ff8888888888ff88ff888888888855550000000000005555000000000000
  | 3, 1 => 0xfcfcfcfcfcfcfcfccccccccccccccccc000000000000000000ff00ff00ff00ffff00ff00ff00ff00ffaaffaaffaaffaaaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a03333333333333333303030303030303055555555505050505555555550505050fffffffffffffffffaaafaaafaaafaaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 3, 2 => 0xaaaaffffffffffffaaaaffffffffffffffff0000ffff0000aaaa00000000000000ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff00008888000088880000ffff0000ffff0000a0a00000a0a00000fff0ff00fff0ff00fff0ff00fff0ff00ccc00000ccc00000ccc00000ccc00000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 3, 3 => 0xffffffffffffffffcc88cc88cc88cc88fca8fca8fca8fca8fca8fca8fca8fca8ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaffffaaaa0000000000000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa55555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaa
  | 3, 4 => 0xffffffaaffffffaaffffffaaffffffaa00005555000055555555555555555555babababababababababababababababa030303030303030303030303030303038888cccc8888cccc8888cccc8888ccccffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555
  | 3, 5 => 0xfcccf000fcccf000fcccf000fcccf00000550055ffffffff00550055ffffffffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fccc0000fccc0000fccc0000fccc0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 3, 6 => 0xccccccccccffccffccccccccccffccffffaaffaaff00ff00aaaaaaaa00000000ffff0000fff00000ffff0000fff00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccccfcfcccccfcfcccccfcfcccccfcffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 3, 7 => 0xccffccffccffccffcccccccccccccccc00000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaaff88ff88ff88ff88888888888888888800000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 8 => 0xffffffffffffffff000f000f000f000f00003333000033330000333300003333ffaaff00ffaaff00ffaaff00ffaaff00ffeeffeeffeeffeeffeeffeeffeeffeeccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000
  | 3, 9 => 0xffff0000ffff0000ffff0000ccccffffccccccccccccffffcccccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaafff0fff0fff0fff0f0f0f0f0f0f0f0f000555555005555550055555500555555fcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f00000ffff0000aaaa0000aaaa0000aaaa0000
  | 3, 10 => 0xafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcaaaaafafaaaaafafaaaaafafaaaaafafffffaaaaffffaaaaffffaaaaffffaaaaccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fffc0000fffc0000fffc0000fffc000033333300333333003333330033333300
  | 3, 11 => 0xfcccfcccfcccfcccfcccfcccfcccfcccffffffff000f000fffffffff000f000ffff0fff0fff0fff0ffa0ffa0ffa0ffa0ffaaffaa00000000aaaaaaaa00000000aaa0aaa000000000aaa0aaa000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfc
  | 3, 12 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff0000ffff0000ffff0000ffffffffffffffffffffffaaffaaff00ff00ffffffffffffffff4444444444444444ffeeffeeffeeffeeffaaffaaffaaffaa00000000000000003333333333333333aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0000f000f000f000f00ff00ff00ff00ff
  | 3, 13 => 0xcccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffaaffaaffaa0000ffaaffaaffaa0000aaaaaaaa0000aaaaaaaaaaaa0000aaaa55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000
  | 3, 14 => 0xffffffffffffffffffffffffaaaaaaaaffffffff00000000fff0fff000000000fff0fff0bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0
  | 3, 15 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffa0ffa000000000ffa0ffa000000000ffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffafafafafafafafafafafafafafafafaff50ff50ff50ff50ff50ff50ff50ff50aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 4, 0 => 0x333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaa55555555555500005555555555550000ffffffffffffffffffaaaaaaffaaaaaafffffffffffffffff0a0f0a0f0a0f0a0ffffffffccccccccffccffcccccccccc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0
  | 4, 1 => 0xffaaffaaffaaffaaffffffaaffffffaaffaaffaaffaaffaaafafafaf00000000afafafaf00000000a0a0ffffa0a0ffffa0a0ffffa0a0ffffaaaa0000ffffffffaaaa0000ffffffff333322223333222233332222333322220000fff00000fff00000fff00000fff000330033333333330033003333333333
  | 4, 2 => 0xffffffffcc88cc88ffffffffcc88cc88ffaa0000ffaa0000aaaa0000aaaa000000ff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00fff0fff0ff00ff00fff0fff0ccccccccfcfcfcfcccccccccfcfcfcfc
  | 4, 3 => 0xffff0000ffff0000ff000000ff000000ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaaaafaaafaaafaaafaaafaaafaaafaaafffffffffffffaaaa0000000000000000005500ff005500ff005500ff005500ff33223322332233223322332233223322
  | 4, 4 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffaaff0000000000ffaaff0000000000ccccccccccccccccffffffffffffffffffffffffccccccccaaaaaaaa88888888b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
  | 4, 5 => 0xf0f0f0f0f0f0f0f0c0c00000c0c000000f0f0f0f0f0f0f0f00000000000000000055ffff0055ffff0055ffff0055fffffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaaffffffffffffffaaffaaffaaffaaffaaffaaaaaaffff0000ffffaaaaffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 4, 6 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000ff44ff44ff44ff44ff44ff44ff44ff44333333333300330033333333330033000055005500ff00ff0055005500ff00fffffffffffff0fff00000000000000000ff88ff00ff88ff00ff88ff00ff88ff0000000000000000005555555500000000
  | 4, 7 => 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffffffff0f0f0f0ffffffffa0a0a0a0ffffaaaaffff0000aaaaaaaa00000000000f000f000f000fffffffffffffffffaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ffffffffffffffff5050505050505050
  | 4, 8 => 0xffffffffffffffff5555000055550000000f000f0f0f0f0f000f000f0f0f0f0faaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffffffffff00000000ff00ff0000000000aaaa0000ffff0000aaaa0000ffff00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000
  | 4, 9 => 0xffffffff000000008888888800000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffff000fffff000fffff000fffff000f00000000333333330000000033333333ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffcfffc00000000fffcfffc00000000
  | 4, 10 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ccccccccccccccccffccffccffccffccafaaafaaafaaafaaafaaafaaafaaafaaffccffcc00000000ffccffcc00000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 4, 11 => 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffffffffffffaaffaaaaaaaaaafcfcfcfcfcfcfcfcecececececececec5544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccddddffffffffccccccccffffffff000000000000000000000000fff0fff0fff0fff0
  | 4, 12 => 0xff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000ffffffffffffffff00aa00aa00aa00aafffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 4, 13 => 0xcc00cc00cc00cc00cccccccccccccccc88888888aaaaaaaa88888888aaaaaaaaffffffff00000000ffffcccc0000000000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffaaff00ffaaff00aaaa0000aaaa0000fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
  | 4, 14 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000faa88aa8888888888aa88aa8888888888ff00ff00ff00ff00ff00ff00ffffffff
  | 4, 15 => 0xffffffffffffffff0055005500550055ff55ff00ff55ff00ff55ff00ff55ff00ffffffffffffffffff88ff88ff88ff88ffffffffffffffffffa0ffa0ffa0ffa000000000000000005555000055550000aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffffffffffff00000000fff0fff000000000
  | 5, 0 => 0xffff0000ffff0000ffcc0000ffcc0000ffaa0000ff000000ffaa0000ff000000ff55ff55ff00ff00ff55ff55ff00ff00fffff0f0fffff0f0ffffa0a0ffffa0a0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa00005555555555555555555555550000000000550055555555550055005555555555
  | 5, 1 => 0xfffcfffcfffcfffc0000000000000000ffff0000cccc0000ffff0000cccc0000ffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafa
  | 5, 2 => 0xffffffff00000000aaaa000000000000545454545454545454545454545454543333333333333333333333330000000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fcccc0000cccc0000ccccccccccccccccffaaaaaa00000000ffaaaaaa00000000ffccffccffccffccaa88aa88aa88aa88
  | 5, 3 => 0xccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffccccffffccccffff8888ffff8888ffcc0000cccc0000ffcc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 5, 4 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffffffffffffccccccccffffffff888888880000000000ff00ff0000000000ff00ffababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555ffffaaaaaaaa888888888888888888888888
  | 5, 5 => 0xffffffffffffffffffaaff00ffaaff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfccccccccccccccccc00000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffff
  | 5, 6 => 0xcccfcccfcccfcccfcccfcccfcccfcccfcccccc88cccccc88cccccc88cccccc88ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0fefefefefefefefeaaaaaaaaaaaaaaaaffff000000000000aaaa00000000000033303330333033303330333033303330fffafffafffafffafffafffafffafffaffffffffffffcccc0000000000000000
  | 5, 7 => 0xffccff00cccc0000ffccff00cccc0000ff888888ff888888ff888888ff888888ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0333333333333333300000000000000000000000000000000ffffffffffff0000ffffccccccccccccccccccccccccccccff00ff00ff33ff33ff00ff00ff33ff33005f005f005f005f005f005f005f005f
  | 5, 8 => 0xffffffffcccc0000cccc0000cccc0000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffaaffaacc88cc88ffaaffaacc88cc88ffffffffaaaaaaaa0000000000000000ffffffffffffffffeeaaeeaaeeaaeeaac0c0c0c0ccccccccc0c0c0c0cccccccc
  | 5, 9 => 0xffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaabbaabbaabbaabbaabbaabbaabbaabbaa
  | 5, 10 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000ff00ff0000000000ff00ff00000000ffffffff888888888888888888888888ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff
  | 5, 11 => 0x333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000ffccffccff00ff00ffccffccff00ff0000000000555555550000000055555555ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000
  | 5, 12 => 0xffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffccccccffccccccffccccccffccccccffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000
  | 5, 13 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000
  | 5, 14 => 0xffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff000000000000000000ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 5, 15 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa0000000000ff000000ff000000ff000000ff0000fffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00
  | 6, 0 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fffffffffafafafafffffffffafafafaffffff00ffffff0000000000000000000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fcfcccccfcfcccccfcfcccccfcfccccc
  | 6, 1 => 0xfcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00ffffcccc00000000ffffcccc00000000
  | 6, 2 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f00000005555000055550000555500005555
  | 6, 3 => 0xffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 6, 4 => 0xf000f000f000f000f000f000f000f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 6, 5 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f000000000000000000f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000cc00cc00cc00cc00cc00cc00cc00cc
  | 6, 6 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0xc020301f0014190301106c17500c020781d00141c0301106c1050680c020110294190300806017500c020581400140d030080540a500c04050130014120300804410500c020300f001403008070380050340c0200b0294030080902000500c0201c0600140300805010005
  | 5, 0, 1 => 0x2a00c0201014500c02010290014190300802c1750700c0200b041428030080441750340c0442702940d030080800a50340c0441b0294030080c09026500c02094240014030080508c0050640c0202005d40300814088005008040502100141c03008080105
  | 6, 0, 0 => 0x3104400442c05d80000c020fc080800060003e0080c0f41b00180000c020203c0b000600003030080ec1300180000c3a0303904400600003008380dc3600180000c35030080d00060001c0cc080442c04180003432020110b00a600002030080c4210018000a8030080c020306000020bc0c0201100180000c020b80802c0060002d0700c020110b180000c2b0300802c006
  | 6, 0, 1 => 0xd030080442c0298000704e03008044106000031340c020110018000080c06c20084006000021300c0201100180000c4b1280808000600003030141241300180000c0204436120006000030080c0741100180000c020304706c006000030480c020110018000a8030080c020466000450080c110200018000a8030301106c136000030080c06c430018000700c020420b0106
  | 6, 0, 2 => 0x31680c020490018000640c0202c13c176000191380c0201105d80000c0216458020006000020441b0d821001800070080442c0d8106000030080c15c0b0018001584a154110b0006000540080c0202000180000c020303414c0060002a00c02030200dd80000c020305206c006000030080c04451001800030080442c140176000020301b13c210018000700c0202c13c106
  | 6, 0, 3 => 0x30080c0206900186800c020300819c007000031280804466001800194021901106c006000020300818c2100180000c0202036188006000030080c1841b00180000c600301106c00600019020110b03605d8000a80303008080136000020205f0d82100180000833178110b0106000021740c0441b0018000080c15c110840060002a00c02030081718000340c0201116c006
  | 6, 0, 4 => 0x3030081a81300180000808080360840060001c03008044720418000f80300871020006000030080c0d01b0018000f8030080c09000600002030111c0210018000a8030080c0e037600003030081bc130018000080c0206e084006000030080c1b4241b18000086b020110b0006000030700c0441b00180000c02020430d8006000030d40c0441b00180000c020306a0dc006
  | 6, 0, 5 => 0x2a0080c0441b0858000700c020111ec10600002030080ec21001800194021900808000600003030081e8130018000340c020470b00a6000030080c0904f00180000c791e0110b0006000030080c0802400180000c770305508000600003008111d0361cd80000c02020491d800600019030080447205d80000c020300b0dc006000030080c0207500180000c020307413c736
  | 6, 0, 6 => 0x220864020110018000a8020300817c216000030080c2043700180000c020940802c00600002030141242100180000c350300813c006000030700c0202000180000c02044240d8006000030d4080448000180000c02030741fc7360000300804050080018000087e03008044006000030d40c0202000180000c3f020111f400600003008081f03600180000c0c0200b04c006
  | 6, 0, 7 => 0x21580c0441b00180000c02020180d80060004c0d40c0201100180000c020948a0b0006000030080c228200018000a80203008080216000032240c0441b0018000700c0201122010600003008870302000180000c02030570c00060000203008218210018000a8030080c02043600054030080447d00180000c020308508000600002210830201100180000c35020110d8006
  | 6, 0, 8 => 0x30089115c112418000080c0206a0840060002a00c02030081f180000c020303423c006000032380c0201105d80000c02030570448d6000030080c1081b00180000c0c020110b08c60000d030080d02c0298000640c02011220176000030080c1f0001cd80000c020305e08000600003008330441b0018000084c030080d00060002a00c020300822d8000a8030080802c366
  | 6, 0, 9 => 0x21580c0202000180000c4a154110b0996000030080c2602c00180000c021040802c0060002a00c350300804580000c8903008080006000020301125c2100180000c020308a0b026600003008070109600180000c020301b13c006000030080c2549400180000c020301b080006000030080c24c1b00180000c02020920d80060002a00c020301109180000c02094490dc006
  | 6, 0, 10 => 0x30080c06c7f00180000c020205f0d8006000030080c118370018002840c0201128000600003008040940800180000c0c0201127c0060000300833020200018002780d0300802c006000030080c0449d0018000080c0200b0840060001c030080449c04180000c250204904c006000030081106c3600180000c0c0209b04c006000030080c0c0370018000080c0209a084006
  | 6, 0, 11 => 0x3008080803600180000c02030aa04473600003008072a4200018000080c2a0110b000600003030081181300180000ca720c08044006000021300c0441b00180000825020a60b0006000030080c294201cd8000a8030080c02018600019030080449c05d8000a80300804020a460000d03008044a302980000c0220c0828800600003008081b4361b180000c0c0203004c006
  | 6, 0, 12 => 0x21300c0202000180000c02030082c00060002a00c020301106d80000c0c0205c04c006000af03008044210018000700c02011124106000030080c0506d00180000c0c0803704c0060002a00c020300824980000c0220c08080006000030080c0d0ae001800008ad03008044106000032b00c0201100180000c020305c0dc006000030080c020492ad80000c021640c06c006
  | 6, 0, 13 => 0x30080c23c4f0018000a8030080c0205f6000030080c020b700180000c02030b60dc00600003008080e03600180000cb50300806017600003008082d0360018000340c0202c13c0a6000b30080c020110b18000344e030080440a600003008b20442c00180000c02030b108000600003008081fc360018000084c0300813c0060000213008044800018000640c02011124176
  | 6, 0, 14 => 0x2a00c020300808180000c0209408304006000023000c02011001800008bf030080440a600002030082f8210018000700c0442c0dc10600003008bd0441b00180000c020301b2f0006000bb0080c0441b0418000082502049084006000030081123c360018000080c020ba2e400600003030380dc13001800034080442c0d80a60001c030082e02c0418000084c020110d8006
  | 6, 0, 15 => 0x30080c1fc001cd80000c02030081bc0060000d03008044720298000700c0201130c106000032d40c0441b05d8000080c020460840060000c0441b04c210018003080c0201104c00600019030110b03705d8000080c17c37084006000030080c0e4200018002781a03008044006000030080c0200b02980000c020308f2d000600002030080c02100180000c020301106c996
  | 6, 1, 0 => 0x30080b0dc360018000a8021300c0201160001c03008044c504180000c02030570d000600002030200dc210018000a8030080c02038600003008bd02020001800030080442c3100060002a00c02030082d18000a8030080c0207f6000030083406c3600180000c350305704400600003008320200b0018002ec02030080801060000c0205f04c2100180000c02030430dc006
  | 6, 1, 1 => 0xd030390442c0298000a8030080c0448f6000030d40c020cc00180000c02030cb06c00600003008ca030080018000080c0205c084006000030080c0207a001800008190301106c006000030080c2b84f00180000c020308b0dc0060000300825020c900180000c0203008080996000030080c020c800180000c020300831c6c6000030300810c1300180000c0c020c604c006
  | 6, 1, 2 => 0x2030380dc2100180000c0c0447404c736000030080c0d0700018000700c02011340106000030080c1f03700180000c0c0208b04c006000030300833c2c00180000c0203008338006000030ac0c0441b00180000c0802c3604c00600003008112b83600180000c020304002c006000032d40c0202005d8000640c020113141760000c0202004c2100180000c0209408334006
  | 6, 1, 3 => 0xd030080448802980000c02030da044d9600003030110901300180000c02030080540a6000023600c0200b00180000c020301135c736000030080c020d6001800114020304402c00600019030083542c05d80000c020301b35000600003030081f01300180000c020300834c006000030d40c04437001800034320e4110b000600003008d21389600180000c02030d106c006
  | 6, 1, 4 => 0x19104080442c05d80000c02030a4090006000030e80c0201102980000c02030081b4df60002a00c020300b0dd80000c02030180dc00600003008042903700180000c0237808374006000030ac0c0202000180000caf030080440060000000c02010140014000a8030080c0d01b60000203008370210018000081903008080006000030080c018080018000340c0201136c0a6
  | 6, 1, 5 => 0x30081b13c3600180000c02030b806c006000030081b0803600180000c020301b38c006000030080c0200b36580000c02244080c09060000300805094490018000a8030300802c1360002a00c02030112b980000c02010e202000600003030e10442c00180000c0c0201804c006000e0030080442c00180000c04020a404c00600003008250206d0018000700c02011280006
  | 6, 1, 6 => 0x30080c398370018000080c0208b08400600003030082481300180000ce503008044006000020200b0d82100180000c020305713c006000030080c090001b180000c020300e020006000030080c15c2000180000c02030e4080006000030080c0209b00180000c02058082900060000d030080449c029800158892a4110b0006000020300810c2100180000c02030920dc006
  | 6, 1, 7 => 0x3008250441b0018000080c0207c0840060001c030083a82c0418000340c020113a40a6000030080c1c04f0018000080c020e8084006000030080c0807000180000c0c0441b04c006000030080818c3600180000c020306d0dc6c6000031dc0c1540b00180000c020302039c006000030080c17c370018000080c0447408473600003008570443600180000c02030081b4266
  | 6, 1, 8 => 0x1903008044ef05d800008ee03008044006000030080c020ed0018000640c020111f40060000d030080444902980000c0c0206d04c6c6000030080c020ec00180000c02044700d8006000030080c3ac1b00180000c0c0205f04c006000030700c0200b0018000084c0305704400600003008230940800180000c350300802c00600003008081b8360018000080c04424084006
  | 6, 1, 9 => 0x2a0080c0200b08580000c02030f506c00600002030080602100180000c0c020f404c0060000201008290210018000a8030081106c366000030080c3cc2000180000c0c0202004c006000033c80c0200b0018003c40c020110b0106000020cc08044a00018000a8030080c06c4f600002030083c0210018000a8030080c06c206000030080c080370018000d40c02011084006
  | 6, 1, 10 => 0x30080c0202c3e980000cf90303406c0060002a00c020300818d8000084c030110dc006000030080c1780b00180000c020301b1a8006000030080c2d03700180000c02030f80b00060002a00c020305704580000c02030113dc736000030080c1fc3700180000c02030d506c006000030080c3d81b00180000c02020a408800600003008250202000180000c020300b228006
  | 6, 1, 11 => 0x2a00c02020200d980000c02030fe06c6c600003008410441b00180000c020300b3f4006000030080c02c1b0018001300c0201104c0060002a00c02030111c180000c02030490a400600002030082482100180000c0c0203804c0060002a00c02030081b980000c02030fc0dc00600003030082d0130018003ec19030080442c600003030081fc130018000340c0442c0dc0a6
  | 6, 1, 12 => 0x19030080442c05d800030080442c4081060000c020110b10102980000c02030ae18c0060002a00c02030080ed8000080c0205f08400600003008330200b0018004000d030080442c6000021580c0200b0018002780d0301106c006000020301106c2100180000c0c0448f04c0060001c030080442c041800008c203008044006000032240c0200b00180000c02020110b0ff6
  | 6, 1, 13 => 0x20300841c2c00180000c892a4110b0996000030080c020c600180000c0c0450604c00600003008640205c00180000c02030a502c7360002a00c020301412580000c0c1841b04c006000034140c0201100180000c35030080c000600003008081a8360018000640c0201141017600019030400442c05d8000340c020113140a60000203008045030018000080c0206d0846c6
  | 6, 1, 14 => 0x21300c0200b00180000c02030110b10d6000021740c0201100180000c3524408044906000030300b0dc1300180000c0220c0802c0060000303008430130018000a8030080c0210b6000030303406c130018002780d0300808000600002030080802100180000c020310a06c00600002030084242100180000c020300842099600002158a90442c26580000c0210408080006
  | 6, 1, 15 => 0x300805030490018000082803008044006000030080c43c1b00180000c020303006c006000020301123c210018000a8030080c0206a6000030d40c020110018000088403008044006000022f408044a00018000080c0203808400600002030082d02100180000c6003008044006000030090e0204900180000c0c044ae04c00600002030081fc2100180000ca10301106c006
  | 6, 2, 0 => 0x3008320441b00180000c020940845400600003104080447d0018000086402011450006000030080c44c1b00180000c022441106c9060000d030080451202980000c020303902c006000030080c0441b23580000ca10300808000600002030080442c44580000c02030da0449960002a00c020300802d80000c0c02034440006000022fc0c0e41100180000c020301106c0a6
  | 6, 2, 1 => 0x3009190202000180000c020300802c99600019030080d02c05d80000c02190081f0006000030080c0202002980000c02020300d8006000030301b13c130018000080c02c37084006000030301b0801300180000c0201ce212400600019030080451805d8002ec020300802c106000020303406c2100180000d17020110b00060001c030080d02c04180000c020311606c006
  | 6, 2, 2 => 0x329c0c0201100180000c020306e0dc006000021300c0203000180000c023780812400600003008320202000180000c0c15c1104c00600003008910202024180000c020311b0dc006000032d40c0200b05d8000300802c1308400600002030112b82100180000c02030630dc006000030091a0301100180000c02020460d8006000030441b0d81300180000c0208c0c020006
  | 6, 2, 3 => 0x20300847c2100180000c0c0447004c00600003008081703600180000c4b1281106c00600003030081b81300180000c02030341d073600019030080442c0298000700c0201128c10600003008200dc3600180000c020301109c0a6000030083f0441b00180000c0c0206304c006000030091e0204900180000d1d030080442c6000030080c4701b0018000700c178110b0106
  | 6, 2, 4 => 0x540080c0441b00180000c020303409000600002130910201124180000d2012808044006000030080c0ec3700180000c02078a406c0060002b2fc0c0201100180000c080803604c006000030080c100200018000640c0201128c1760002a00c0209408125800008190300802c006
  | 7, 0, 0 => 0xa80300887030110b1c030080c02011494007194021900804488001c030084e0300808000700c02020420b036001c030080c0201149000700c020201148c36001c030080c020612200070080c19008044a0001c030080c2942c13c73700c0203008080001cdcbb0700c020110b010700c021380c294111cdc030080c0201148800700c020100804436001c030080c02011484007
  | 7, 0, 1 => 0xa8030080c0448a0b1c4500c020300802c00700c02030114a837001c030080c4a40808000700c02030110b0e7001c2a00c0c0201127013700c022fc0c0200b001cbb0080c020340b010700c02031280b037001c030084e0300813c00700c02031130b037001c03008590300828c00700c02244110b037241c03030080442c04c0a700c020201149c36001c030092603008044007
  | 7, 0, 2 => 0x30080c020b40018030080c0202c38c0070a8030080c020114c1c030080c4582c0dc00700c02030080452f001c9e00c020301106c007030081842c04c21001c030700c0201122000700c021380c0212e001c0000c02030081fc00600c02030114b437001c03008a50442c0d873700c024b00c0204f001c03008320442c0dc00700c0c020114ac13001c030084a020110b0997
  | 7, 0, 3 => 0xc020202c13c36001c03030080453604c00700c02030082e02c001d350080c020110b0007008bf0300804421001c030080c02030314007400030080c020110b1c0000c02030080e000600c020300802c13001c0203008045340840070080c020114cc21001d3200c02030081240070a80300808044364c5c03008072a42c13c00700c020202c08036001c02030340b037084007
  | 7, 0, 4 => 0x8560300804472001c030080c020114e800700c021388302011001c030080c0210f3140070a8030080c0213913dc032d40c0201146017700c0c021130b013001c030080c020114e000700c91020110b013241c02030082704f08400700c4b1280804449001c030080c020340b0997000021300c020110018032240c020111c800700c0c021370b013001c2a00c020305e0442c7
  | 7, 0, 5 => 0x2780d0300804512001c03030080452d04c00700c02030080453f001c03030080453e04c0070080c0201144821001c03030113141b04c00700c0c0b04f0dc13001c030c8080442c04c0070080c020114f421001c031380c0443704c00700c020300802c21001c030ac0c0213c0b00070000d030080442c0298030080c0202c4ec00700c022440c02030001c03008830202c13c007
  | 7, 0, 6 => 0xc89030110b0001cdc03009460300808000700c020300804545001c032d40c020340b0177008080449c0d821001c0300808045440d8007000030080c0448f0018030080c020113140a700c020cc0804472001c030080c0201150c007030080d02c04c21001c03030084582c04c00700c02030085082c001c030080c020113dc00700941190080442c001c030080c02011500007
  | 7, 0, 7 => 0xc02030085282c001c030080c2581106c00700c02030080d149001c021384c0300804400700c0203008044c5235c03031480442c04c00700856030110b0001cdc0300864020d10b000700c020203437436001c2a00c02030110b01b700c110b0370d813001c02030080454708400700c025180c0204f001c0300946020112000070a8030080c044490ddc020301122021000737
  | 7, 0, 8 => 0xc025180804436001c030080c0211331400700c020300804551001c03008910201131490700c02030085414f001c030080c020110b14e7534030080c0441b001c2a0080c020112202170a8032240c020110b1c0300808124360006c72ec020305e0442c041c3e0080c0204908400700c770305532c2c001c030080c0454c0dc00700c02030080454b001c030088703011220007
  | 7, 0, 9 => 0x80c020113bc21001cbb0080c0201128c10700c02030c513c37001c030080c0201154c00700c020c808044c5001c9e00c02030080800070a803030080444904dc65008640201127000700c3a030080440005dc030080c314200dc0070080c0201154821001c03030962542c04c0070a8021580c020110b1c030080c0206127000700c0c020110b013001c030080703096124007
  | 7, 0, 10 => 0xa8030080403008045c030080c0442c55c00700c0c0201155813001c0300807030da0440070f8030080c020c1001c2a00c020cc080442c70080c0203431421001c0300833020111ec00700c0203008458c5001c030080c020a32f000700c020300813d55001c03008d213808044007008190300804518001c03030400442c04c00700c0203008044c3001c03031540201104c007
  | 7, 0, 11 => 0xcb5030080442c029c02030081244f08400700c02020110d955001c035680c020110b017700c0c020c508013001c2a00c02030081082c7030080453004c21001c0300811314370d800700819030080d02c001c2a00c020300804523700c025646402011001c0203008045310840070080c044a30dc21001c03030081842c56000700c0c0201153013001c030700c02011270007
  | 7, 0, 12 => 0xc0c044720dc13001c02030080451508400700c02030080442c579c030095d03008044007000030080c0d01b0018030095c03008044007009461300c02011001c6500864020d10b00070a8030080c0441b001c030080c0446d09000700c0c020c513c13001c0312c4a0442c0dc00700c020302502049001c030080c0201128c9970095b0300804421001c2a00c0203008045277
  | 7, 0, 13 => 0xb4bb0080c020110b1c032d4020300802c00703008044a304c21001c0202011124360840071140c110110b013001c2a00c02030080b02070a8030080c020a4125c03030080456504c00700c02030085902c001c030080c0203458c00700c020201158836001c030080c2589531400700d61030080d02c001c030080c0203458000700c2b030080d02c001c030080c0201157c007
  | 7, 0, 14 => 0xc020300804569001c2a00c024b00c020117000030080c02c370018bb00833020110b010700c021609102011001c0300968030080440070a8030080c0203459dc030080c2580808000700c08044c50d813001c030080c100113140070a8030080c0202c13dc0300966030080440070080c020114e421001c030081e2902c0dc00700cb503008044a305dc2a00c021380c020117
  | 7, 0, 15 => 0xc020201130436001cbb0080c020420b010700c02020111ec36001c030080c2940802c00700856030080442c265c03030080456b04c0070a803008072a4110b1d6a0080c020110b0007008560300804488001c9e0640c020110b000700c02030390b04f001c032240c020110b099700c021380c0e411001d4d00c020300808000700c890300804488001c030082502011594007
  | 7, 1, 0 => 0xf8020303d0b037001c65008640201112400700c025bc0c02011001c03078082902c04c00700c020cc0804488001c030080c0202c5b800700c020300818449001c2a0080c020112702172780d030080442c029c025b40c020110840070080c020110b021029c03008080d0a30d800700d6c0080c0200b001c2a00c02020110b036700c02030080d06d001c030088703011270007
  | 7, 1, 1 => 0xc02030080b176001c2a00c02030080d0dd70a803030110b03704dc030084e030085d400700c025d08302011001c0000c0c0200b04c006000030080c044ae001803008070300802c0070f8030080c020c9001c030080c020495cc00700c020e4110b036001c02030080442c5c800700c0c5c4110b170001c02030080452b0840070a80300883020110b1c030083a030110dc007
  | 7, 1, 2 => 0xa8030080c020491b1c030084e030082f000700c02030080457b001d7a00c02031790442c700c021640c02072001c030700c020111240072ec02030080b04f041cbb0084e0300804410700c02030403542c001c0300978030080440071140203044044c5001c030084e0300b0dc00700c02030470b037001c03008ad0300804400700c02030115dc37001c030083f02011314007
  | 7, 1, 3 => 0x8bf0300804400041c020c8080442c08400700c3a0300804413001c3e030080f42c04c0070084e030110dc21001c03008080457e0d800700c025f40c02011001c0300959030080d000700c4b12808044c5001c2a00c025180c0201170a8030080c02020001c020640c0201128c00700c02030080457c001c020300844c2c08400700891020110b021241c030080c02011280007
  | 7, 1, 4 => 0xc021380c02011265c03008080b0bc0d800700c02030080d07d001c030080c0203460c00700c4e0300802c13001c030300811c2c04c00700c02030080b182001c0300981030080440070080c021160b021001cbb008080442c0d810700c020300804580001c02030080452d0840072780d0c8080442c001c2a00c02030080457f70080c044c506c21001c020302c13c37084007
  | 7, 1, 5 => 0xa8030080c044c50ddc020442c0dc3608400700c020300802c00235c03030080458804c00700c02030080d14f001c03030080458704c00700c890300804586001c030081e020a431400700c020300802c00041c030080c0442c61400700c2b03008044a3001c030080c0d12b0dc0070f802094080f42c001c030080c0202c13c99700c02030520b037001c036100c020110b0007
  | 7, 1, 6 => 0xc02030080b18b001c032240c0201127000700c02104400442c001c032d40c0202c13c17700c020201132436001c2a00c021640c0202c700c02020110b036265c032d44e03008044177030080b04f04c21001c4e030080441308400700c0201ca90442c265c030080c020114480a70a8030080c02011555c030080c0201162800700c020318902011001c540080c02011314007
  | 7, 1, 7 => 0x80c5500804421001c030080c0214913c0070f802030080f4c5001c2a0080c0201112421700c0c044880dc13001c0300883020110b09972780d030080442c001c03030081482c04c0070080c258950b021001c03030081853e04c00700c02020110b18e241c02030080442c08400700856030080449c001c0300887030111240070a8030098d03008045c030088703011630007
  | 7, 1, 8 => 0xc89030086442c001c030080c0205502c0072ec030080c0441b001c030084e020340d800719402190110b037001c030080c0443406c00700c020300811cc5001c030080c0201164000700c020cc080449c001c032d4080442c0d81770a80303008044c504dc030080c020c510c00700c02030610b037001c030300863c2c04c007020110b03604c21001c02030400442c084007
  | 7, 1, 9 => 0xa8030080c020111edc030080c0201166400700c020300804598001c030080c0201165c00700c020201152436001c03030080456704c00700c020300804596001c03008080443665400700c020c80804512001c030080c020116500070080c020110b050001c030080c0217555400700c020300804593001c02030080454c08400700d92128080442c001c030080c020da0d0007
  | 7, 1, 10 => 0x80c044720dc21001c65190080442c04c00700c02030340b037001c2a00c02030390442c700c0203008044c566dc03030081842c04c0070080c020c513c21001c030080c0440b0dc00700c02030081c8bc001c030080c0459a0dc0070a8030080c0203428dc030080c0442c0a400700c1c030110b037001c0203008314200840072ec020300804472041c2a00c0203008044c17
  | 7, 1, 11 => 0xc026880c02011001c030080c0218f31400700808044c50d821001c03030080451804c00700c02030086842c001c030084e0300832c0070080c0201159421001c030080c0201168000700c020300867c0b001c030080c0205231400700819030080b04f001c030080c6780804400700c022fc0c02011001c030080c0219d22c007008191380c02011001d9c0080c02011280007
  | 7, 1, 12 => 0xa8030080c021a8045c03030080440b04c00700da70080c0200b001c03030080459a04c007000030080c06c4f001803008590300822000700c0203008045a6001c0312c020300802c00700c02030086944f001c3e00c02030081b400700c02030950b1a4001c0000c020301b08000600c0c0201137413001c0303008045a304c00700c020300804472265c03030080441b04c007
  | 7, 1, 13 => 0xc890300804449001c0c020111c81308400700c02190083d82c001c02030080456b08400700c02020cb0b036001c03030080d02c04c00700c02030111f41b001c030080c0216313c0070a8030080c020115f9c030080c0216013c00700c2b030080b04f001c02064080442c0d800700c2b1380c02011001c030080c0442c6a800712c4a020110b021001c030080c6a4080b0007
  | 7, 1, 14 => 0xc2b020110b036001cbb00c020300808000700c0203008184c5001c0300825020340b00070081e020a40b021001c0000c020441b0d800600c02030083f80b001c2a00c020300859c4f7008560300804449001c2a00c02030080b0bc700c02030080d0c3001c02030080442c6b000700c7703055044c5001c032d40c020111c817700c026ac080442c001cbb0080c020111ec107
  | 7, 1, 15 => 0xc020300808037001c030080c0206d13c00700c02031af0202c001c030083a0300802c00700c020cc0804449001c03030080451004c00700c0203008045ae001c030080c0206d0800070a802030110b037085c65008640201131400700c02030086b44f001c000080c0200b08400600c020201158c36001c03030112703704c00700c021380c020d1001c0300808045600d8007
  | 7, 2, 0 => 0xc0203008044ef001c030080c6c80837400700c02020d10b036001c65008bf0300804400700c1c03008044c5001c03008110dc364c40076c40c020110b1b0001c030080c045300dc00700c021380c020d4001c030d40c0201131400700c02020341c836001c2a00c020201159c3670a8030080c050110b1c030080828c4f0d8007000030080c15c110018030080c020b828c007
  | 7, 2, 1 => 0xc02030080d19d001c6500c020300802c00700ca1030080442c001c03030112282c04c0070a80c020110b013085c036d40c020110b000700c020313913c37001c030080c02034314007000030080c020630018030080c021602d000700c02020111b436001c030080c6d01106c0070083a0300804421001c030d4910300804400700c02030086cc2c001c0321c0c0442c04c007
  | 7, 2, 2 => 0xc02020113a436001c030080c020116ec00700c0c020110b1ba001c02030080458808400700c025640c0204f001c020300804587084007008190300804472001c03030080453004c0076e40c020110b1b8001c2a00c021380c02034700c02030086dc2c001c9e0340c020470b00070084e0300802c21001c020300811c2c08400700c020202c35036001c030080c020116d8007
  | 7, 2, 3 => 0xc0c178110b013001c030080d0301106c00700c0c021c30b013001dc20080c020110b000700c0203085044c5001c03009c10300804400700c2b03008045c0001c2a00c0203008045497000030080c0206e001803008086fc2c0d800700c0203008045be001c03020110d93104c00700c0203008045bd001c030084e0305704400700c0203011220901cdc030080c020116f0007
  | 7, 2, 4 => 0xc1c03008044d0001c03008581900804400700c02030081f44f001c03008590300827000700c020300860c4f001c2a00c02020340b036700c0203008045c8001cbb0080c02011220107000030080c0447000199c008bf0300804400700c02030080442c71dc03030080d02c71800700c020c8080442c029c03009c51280804400700c02030081f420001c03009c40300802c007
  | 7, 2, 5 => 0xc0203008045cb001c02030112203708400700c89030110b037001c02030081482c084007670030080c0200b001c030080c0214f13c0070f8030080c0441b001c0000c02020200d800600c025640804436001c030ac0c020111c800700c02030087282c001c030080c4ac4f0dc00700c0203008220bc001c037240c020110b000700c0c0213913c13001c030080c0456023c007
  | 7, 2, 6 => 0xc0c044490dc13001c03008114ac370d800700dcf030080442c001c03008250201128c00700c02020111f436001c0300808045830d800700c0203011228c5001c2a0080c020113142170080c0218f0b021001c021580c0442c0dc00700c02030087382c001c030080c2908a0b00070080c0201173421001c03009c5030080d000700c02031cc0442c1cdc030088703011314007
  | 7, 2, 7 => 0xc020100c04437001c030081e0300802c00700c025b40c02011001c2a00c020300832c2c700c02030080442c029c037440c020110b00070080c0201159c21001c030080c0202c74000700c020cc110b037001c2a00819030080442c70080c02049084b9001c030080c0203428000700c020201153c36001c03030110b01b04c00700c02030081240037dc030080c02011220997
  | 7, 2, 8 => 0xc0c021d80b013001c022fc0c0204404400700c3a0300815411001c030080c045d70dc00700c021600c0207c001c03009460305704400775802030080442c041c77030550442c084007030080448804c21001c030080c17811314007000030080c0203b0019d500c020300812400700c020301106c20001c030080c0201175000700dd30080c0441b001c030084e03008748007
  | 7, 2, 9 => 0xa8030080c02011581c2a00c2b030080442c700c02030083684f001c021580c0201176c0070080c020610b021001c0300841020114600071580c020110b013001c030080c020117680070002a00c020301106d8037640c020110b000700c02030420b037001c030080c020341d000700c021380813c36001c030080c0441b13c00700c021380c020b8001c032d40c02011220177
  | 7, 2, 10 => 0xa8030080c020341c9c0300841020340b000700c020340c02020001c0203008045180840070a8030080c020a313dc2a00c02031df0202c700c33020110b013001c030080c02018000177000030080c0504900186800c020300812400777802030080442c001c030080c0204402c00700c027740c02011001c2a00c020300804563700c0203008045dc001c0300896020490d8007
  | 7, 2, 11 => 0xc021380c04437001c0300808368110d80070700c020110b021001c03008080d0880d800700c021604a02011001c030080c020114a800700c020302c08037001c030080c290490dc00700c020201178436001c03008080442c78000700c040300804413001c03008082e02c0d80070080c0201137421001c030080c021280b00070080c0201106c21001c030080c0201116c007
  | 7, 2, 12 => 0xc021640c02049001c2a00c02030080446d700c0c0201149c13001c030092c030110dc0070f8030080c02020001c030080c0214513c00700c0c020420b013001c030080c020114b400700c02030113141b001c030080c0b04f0dc0070a8030080c020d10b1c02030080440b08400700c020308a0b0001b1c02030080459a08400700c0c0201148c13001c030080c0202c7886c7
  | 7, 2, 13 => 0xc0203008045e4001c03030a50442c04c73700c770080c0200b001c0369c3a0300804400700c0203008270bc001c032240c0201131400700c021600c02034001c03008910301106c0070a8030080c0202c351c0312c3a0300804400700c0278c0c02011001cbb0080c020112701070a80300808044a30d9c030080c020112500072780d030080d02c001c02030080d02c084007
  | 7, 2, 14 => 0xc02030e202049001c03030080b04f04c0070080c0203453021001c030080c0215113c00700c4e0300804413001c03009e503008044007008190300804488001c020301127037084007194021900804533001d7a0a8030080c0448872ec2b030080442c041c03030080b02004c00700c0c020a412413001c0300816030080440070085603008044c5001c03008110b0370d8007
  | 7, 2, 15 => 0x2a00c020300808182a00c025640c02011700c02094080b04f001c030080c020117a400700c02030fe2282c1b1c027a00c020110b000700c020300830c4f001c030080c0201127099700c022380c02011001c0374c020300808000700c020303437437001c034b00c0201104c00700c020cc08044c5001c0300808045e70d800700c0c020110b1e6001c030080c02049000267
  | 7, 3, 0 => 0xc020201130c36001c2a00c020300804583700c89030083d82c001c02030112282c084007030080449c04c21001c03008bf030080d000700c025180c04437001c030080c020117ac0072d419030080442c05dc030080c124370006c700887030110b021001c03020110b03604c00700c0203008108c5001c030080c045ea0dc00700c2b0300804488001c0301ca90442c04c007
  | 7, 3, 1 => 0xc02030a5044c51cdc021580c020f60b000700c020301106c0005dc0300808044200d800700c02030080454c001c03009ed030080440070a8030080c0452b0ddc0320c080442c04c00700c0c020117b013001c030080c044a006c00700c020207213c36001c0203008044ba08400700c02030082e072001c032d40c020112701770a8030080c020111f5c033e4020301106c007
  | 7, 3, 2 => 0xc02030083144f001c030080c0447406c00700c0210408044a3001c030080c0215f13c00700df2020110b1f1001c030080c020117c000700808044364c421001c030083a0300811800700c020300831420001c0312c4a021160b000700c020300824cc5001c02030087bc2c0840070a803009ee030110b1c0203008045300840070a8030080c0201153dc03030080d0dd04c007
  | 7, 3, 3 => 0x80c020117e021001c030080c044375540070080c020110b1f7041c030080c020470b00a70080c020117d821001c0300891030080800070080c020110b1f5001c02030084e44f08400700d460300804413001c2a00c021380c0204f700c0203008045f4001c03008080d09c0d800700c0c0204904c001b1c030080c0219d13c00700df3030080442c001c020305e0442c084007
  | 7, 3, 4 => 0x95a030080442c041c0300808044c50d800700c0203008045fc001c030080c021fb0b000700c020100c020001b1c03008590302c0dc0072780d03008044a3001c030080c7e80802c00700c027e40c02011001c023600c020110b000700c0201ca9044c5001cbb0080c0201112410700c02030080d147001c0000c02030081a80060a8030080c25808125c030080c0d088000737
  | 7, 3, 5 => 0x80c0442c06c21001c030700c020ea0b000700c0203008045ff001c030080c0201167c0070a8030080c020da045c03008830201131400700c0c020614c013001c2a00c02030080d08870080c044490dc21001c2a00c0203008045e170a803008080b04f0d9c2a00c02030082e02c700c027f80c02011001c2a00c021380804436700c0203008045fd001c030080c020492f0007
  | 7, 3, 6 => 0xc028080c0202c001c89030080442c08400700c020c80811c2c001c031640c0202c04c00700c025e00c02020001c030080c0201131c00700c027140c0204f001c030080c020343bc00700c021380c020d5001c030080c0201112499700c0c154110b201001c030084e030083d800700e00020110b013001c03030080455504c00700819030080449c001c03030113143704c007
  | 7, 3, 7 => 0x80c0202c17c21001c030ac0c020112700070a8030080c02011819c030080c0202000017715002030080442c001c03008040300802c0070a8030080c0442c0ddc0303008184a304c007000030080c0200b0018030080c020a008000700cf90080c02020001c030080c0201181400700c020940804472001c0300a04030080440070ac19030080442c001c030080c02203044007
  | 7, 3, 8 => 0xa8030080c0201179dc030095b030080d000700833020110b021001c03008083542c0d800700c027140804436001c03030080d13004c00700cb5030080444905dc033e44e030080d000700c02020f60b036001c030080c0202c81c0070084c03008044c5001c0c020111241308400700c02030082804f001c03008072a4f60b000700c07128550442c001c030080c0d0a30dc007
  | 7, 3, 9 => 0x80c020420b021001c030080c0201108800700c020e80c02011001c02030085305f08400700c020201128036001c030340c020111f40070084c2440c02011001c030080c0207413c0070080c0201182c21001c020100c020110840072ec02030082e02c041c030080c0202c82800700c0c020110b209001c030080c020ef06000700c02030080b208001c030080c2c411314007
  | 7, 3, 10 => 0xc02030080442c365c0300a0e0300804400700c021380c0200b001c030080c6a0110dc00700c0c0203428c13001c02030080452708400700c020203412436001c030080c020115dc00700c020301183437001c2a00c0c020110b013700c020300802c001cdc03030080460c04c00700c0c0201130413001c033e4080d02c0d8007114030080c0441b001c03030080447b04c007
  | 7, 3, 11 => 0x80c022100b021001c0300a0f0300804400700c020301106c13001c03008082204f0d80070080c294110b0211cdc2a00c02094080442c70a8030080c02011081c030080c020b822000700c0c0e4110b013001c0300808044740d80070a8030080c0207213dc03008410202c13c00700c021380c020fe1b1c1c030080442c00010700c021640c020c5001c2a00c0203008044c37
  | 7, 3, 12 => 0x92c0300804421001c030080c0441b08400700c02030080d02c029c03008083f82c0d86c700c1c030080442c041c2a00c02020111c836700c02030080453a265c9e0340c0202c13c00700c020200b0b036001c02030080b04f0840072780d1380c02011001c021380c0201108400700c020302c2f037001c02030080b0200840070080c020a412421001cbb0080c0442c0dc107
  | 7, 3, 13 => 0xc02020110b215001d4d0080c0201128000700c0c020115f813001c030080c0443d06c00700dd3030080447d001c030080c020344ac00700c02030081853e001c030080c020741fc0070640c020110b00005de1400e13030080442c700c0c021a804413001c020640c020111240070a8030080c02034271c03008580300813c00700e12030550442c001c02844080442c084007
  | 7, 3, 14 => 0xc021600804436001c030080c020110b21a70080c0201151021001c03030080b0bc04c0070a8030080c02011675c030080c020118640070080c0214c13c21001c030080c0202c8600070a8030080c02011315c9e034080442c0d80072ec0c020110b013041c02020110b03608400785c030080c0200b001c030080c0442c0dc99700c020300804616001c0201ca90442c084007
  | 7, 3, 15 => 0xc021380c0d037001c030080c0201186c00700cb5030110b03705dc031380c0206104c00700c025180c0200b001c02030080d0dd084007030110b03704c21001c0300891020340b090700c0203039044c5001c0d030080442c04017700c19030080442c05dc0220c080442c0840070ac0d030080442c001cbb0080c0201130c10700c2b0300804449001c030080c0205f084007
  | 7, 4, 0 => 0x278022fc0c02011001c0312c4a0201162000700c02030081842c001c0203008124210006c700c022fc0c0204f001c03030080442c04c99700c02030080461e001c030080c874110b000700c0c050110b013001c030080c020344b4007114030080c02020001c030080c3d82c000737870022fc0c02011001c030080c0d0c506c00700c020c8080d02c001c020201153036084007
  | 7, 4, 1 => 0xc02020114cc36001c030d40c020110b00070a8030080c020d50b1c030080c214114b40070a803009c503008045c030080c0222013c0070a8030080c020f60b1c030080c050fe0b000700c020d02c0dc36001c030080c0202004c00700c081842c0d813001e1c00c020300802c00700c020785802011001c03008250201122000700c0c87c080d02c001c025180c02011084007
  | 7, 4, 2 => 0xc02030111d0001cdc030080c0202008400700c020209c13c36001c030080c020b827000700c020300804621001c030080c1901106c00700c0203008314bc001c030700c020110b000700c4e030080d013001c030080c0215f2f000700c021040804472001c9e00c020300802c00700c020300802d55001cbb0080c0201131410700c022fc0804436001c0300808045340d8007
  | 7, 4, 3 => 0xc5a030080442c001c2a00cf9030080d02c700c020201144836001c02030440442c89800700c020300851c4f001c03008250203d0b00070a8030080c02011895c02030113143708400700c0c0201152413001c2a00c0203008044a0700c022f408044c5001c030080c2204f00073700c020322402049001c030080c0201145000700c0288c0c02011001e2200c0203008124007
  | 7, 4, 4 => 0xc0203008044c5265c020640c0442c0dc00700c0c020118a413001c021640c0202c08400700c0203014044c5001c03020340b03604c00700c02030400d02c001c030080c8a0110b000700c0201c0c63c2c001c030080c550080d000700e27030080442c001c030080c0201128c0a70a8030080c02034125c030ac0c020b80b00070080c0201155421001c9e0340c020111c8007
  | 7, 4, 5 => 0xf8030080c02115001c030ac79020110b000700c0c020118ac13001c030080c0201144000700c02030080d14c001c0300808045470d800700c02030850442c001c032d4020301106c0070a8030080c0208813dc030080c32c2c0dc00700c02044880d8001cdc0300a2a0300804400700c0c020110b102001c2a00c020300804474700c02094082542c001c0000c0209408124006
  | 7, 4, 6 => 0xa80300808044880d9c030080c2580802c00700c021600c044001cdc03008910201128c9070f8030080812436001c033c80c020110b000700c02030080462d001c2a00c02104080442c700cb503008044c505dc030080c045600dc00700c2b030110b037001c030080c020118b0007114021580c0442c001c030080c020ef13c0070a8030080c0200b0b1c0c0201131413084007
  | 7, 4, 7 => 0xc027740c0441b001c02030080447b08400700c02030080442c8c9c030300832c2c04c00700c02030341c837001c2a00c020301159c37700c028c40c02034001c030080c28c4f0dc00700c020c808044a3001c030080c020118c000700c02030348bc2c001c03030081847204c0070640c020110b013001c030080c2941106c007000030080c020300018030080c044880022e7
  | 7, 4, 8 => 0xc0201c0c0441b001c030095b0300813c00700c02030083d82c265c030080c3442c0dc00700c020300804636001c02030080d0a308400700c028d40c02011001c450080c110340b000700c02030080b234001c030080c020112e80070a89e0340c020110b1c0300808044ef0d800700c0c0213013c13001c2a0080c020110b021700c020300804633001c0203008044c1084007
  | 7, 4, 9 => 0xc02044a30dc36001c03030080456304c0070081c030080442c041c9e0340c0e4110b000700c020306402020001c03030080456004c00700c02094080449c001c02030390442c08400700c02030111b437001c030080c020114c000700c020304a0441b001c0000c020300811800600c020203431436001c0000c0c0441b04c0060a8030085803008045c03030080463704c007
  | 7, 4, 10 => 0xc020204913c36001c030084e030080c000700c02030082e049001c030080c020118f000700c0c77c080b013001e3b00c02030080442c70a802030080454c085c030ac0c0201130c0070080c020118e821001c03020114c03604c00700c020300870c2c001c03008082902c8e400700c020302c35037001c0312c4a020340b000700c020300804638001c030080c0441b4b4007
  | 7, 4, 11 => 0xa803030081842c04dc030080c0442c90400700cb50080c02020001e400080c020110b00070081903008044c5001c0300808045150d800700c02030118fc37001c03030083442c04c0070080c021a804421001c03030080463e04c00700c0203008045f6001e3d00c020301106c00700cb5030083542c05dc03030080d07204c0070a803030080456704dc030300828c4f04c007
  | 7, 4, 12 => 0xc0c0202c35013001c2a00c022fc0c02011700c020301106c00041c2a00c02030080453470a8030080c020114cdc030201128c3604c00700c020300832cc5001c030084e030081180070a8030080c0d02c0ddc020640c020110b017700c02378080d02c001c0203243020111c800700c0c020111b413001c0203008046420840070a8030080c0200b001c02030080457e084007
  | 7, 4, 13 => 0xc02030a502020001c030080c0212b13c00700c2b03008044c5001c0303008044e904c00700c020300804647001c030080c0442c9180070a8030080c0209c13dc03008410201122000700c02030080b04f029c02030080b0bc08400700c021380c02011029c03030080464504c007000030080c0803700180300959030110dc00700c02020114e436001c030080c02011910007
  | 7, 4, 14 => 0xc02020110b036029c0392802030081240070080c050110b021001c9e0340c0201122000700c020301153c37001c030080c77c0831400700c89030080442c001c0000c020300817000600c020e80c02034001c030080c924081240070a8030080c02011449c030080c0447d0dc00700c020301160c37001cbb0080c0201128000700c2b030080442c05dc029200c020110b0007
  | 7, 4, 15 => 0xc021380c02113001c0300946030080c000700c020304a02020001c03008080452b0d800700e4d030080442c001c2a00c020301122073700c02030081264c001c0000c0c0202004c00600d590300804413001c03008070300808000700cb5104080442c05dc021580c020110b000700c0292c0c02011001c2a00c02020112703670080c020110b021265c2a00c0c020340b0137
  | 7, 5, 0 => 0xc0c020111f413001c030080c0212d13c00700c0c0201160c13001c030080c3141b13c00700c020c8080b04f001c030084e0304f0dc00700c02030080464f001c030080c020204b400700c02030082906d001c030080c020934b400700c02030c506c20001c03030080464e04c0070a8030080c0201151dc020640c020d50b000700c02244080b04f241c030080c020d1314007
  | 7, 5, 1 => 0xc0c0201153c13001c030080c0214c17c0070a80300a55030080b1c030080c046540dc00700c0294c082902c001c2a0f8030080c0204970084e030080d021001c03030114ac3704c00700c02030080460b001c030080c020c535000700c4a020110b252001c030084e030084580070080c020110b251941c0300825020111240072d40c020110b02105dc030080c020aa044007
  | 7, 5, 2 => 0xc020b04f0dc36001c030080c0201196c00700c02030b80b037001c03030081848804c00700c02030089682c001c030084e044370d8007964030080c02049001c0000c02030380dc0060080c0201152421001c0300a58030080442c70080c0201195c21001c03030080452104c00700c029580c02011001c030080844c2c0d800700c4b12808044a3001c030080c0201175c007
  | 7, 5, 3 => 0xc0c2580812413001c03030080465f04c00700c025180c02011235c2a00c02030080d0c5700c4e0300813c13001c030080c02020000107008080d02c0d821001c03008084582c0d800700c029780c02011001c030080c9741106c0070a8030080c020113bdc030080c0d0880dc00700c02020114b436001c030080c02011970007278030e80c02011001c03008113141b0d8007
  | 7, 5, 4 => 0xc025189102011241c2a00c02030081244f700e610080c0441b001c030080c6c80812400700c4b0080c0441b001c0206441020110b00070a803030080453004dc030080c9801106c00700c021380c25895001c030080c15c113140070a8030080c020114c5c2a00c020301128c37700c02030e4044c5001c030080c2542c000df700c023480c2582c001c030080c020930b0007
  | 7, 5, 5 => 0xc77030550d02c001c03008910305704400700c0c0203422013001c0303008045e104c00700c02104080449c001c030202c13c3604c00700c02030400b04f001c2a00c029880c02011700887030440442c001c03030082e02c04c00700c020100c25808001c030080c5500813c00700c4e020110d813001c2a00c0256c0c02011700c021380c10011001c030080c020111c80a7
  | 7, 5, 6 => 0xc02030fe0441b001c030080c045472b800700c024800c02011001c020300832c2c08400719402190080d02c001c03008080443699400700c02030085304f001c03008962542c0d80070a8030080c02011455c021580c020115ac00700c02030080442c991c030080c020b830c00700c020300898c2c001c032240c020115ac00700c02030081b4001b1c03030083681104c007
  | 7, 5, 7 => 0xc022440804472241c030080c044c539c00700c02032680200b001c03030110b03704c00700c02030080d01b001c000080c0441b0840060001c030080442c0418030080c020550800070a8030080c020114e5c0300a67020110b000700c02100110b036001c0300a66030080440072780d030080449c001c0300835030080440070a80303008044a304dc2a00c0202011124367
  | 7, 5, 8 => 0xc020307213c37001cbb00c020300802c00700c020c80804472001c030080c044c30dc00700c02030087d04f001e6d0080c020110b00070080c0201158c21001c030080c044c51c000700c020201153036001c030080c0441b0009070080c0201158021001c2b030080442c08400700c1c030080d02c001c030080c020119b00079ac0300a6a020110b1c030080c020119a4007
  | 7, 5, 9 => 0xc020300802c37001c0300946030080440070080c020341c821001c2a0080c0201159c21700c02030112901b001c020300828c4f08400711402030440b04f001c023604e0300804400700c02020c508036001c0303008045e704c0070080c77c080b021001c450084e0304404400700c0203008314e3001c03008250442c0dc00700c020301108037001c030080c020117a8007
  | 7, 5, 10 => 0xa8030080c0226f0b1c02030080466e08400700c02030390442c029c03030081849c04c00700c4b128080b04f001c6500c020301106c00700c02044720dc36001c021300c020110b00070a8030080c020114adc02030083442c08400700019030080442c05d8030080c0207d1a8007000020300817c210018020340c0201128000700c02020c513c36001c030080c020b8314007
  | 7, 5, 11 => 0xcb503008044ef05dc02030080b0d408400700e610080c02020001c03030081c84f04c00700c022a4110b272001c0312c020300808000700c0c0201130c13001c032d40c020111f400700c020300898020001c020201128c3608400711402110110b036001c0300859030089c400700c020201159436001c030080c0d09c0dc0070080c020111b421001c0300a70020110b0007
  | 7, 5, 12 => 0x2780d03008044e9001c0300a750300804400700c020301167437001c020300804674084007000030080c0204300182a00c020300844c2c700c020301131437001c0322464020110b000700c02030084e4bc001c030080c020fe0b0df700c020300804673001c030080c0448006c00700c25020110b013001c03030080442004c00700c020300818530001c03009c5030081b8007
  | 7, 5, 13 => 0x80c022790b0b9001c03020111c83604c00700c02030082a420001c03008080456b0d80070a8030080c020114b5c0300887030340b00070a8030080c044c506dc2a00c020302c13c37700a78030080442c001c0300841020111240070a80300832020110b1c030080c020119dc00700c020300804676001c2a00c021380c04437700c020300804555001c0300883020110b0907
  | 7, 5, 14 => 0xc020300804562001c000080c02020084006009590300804421001c03008320e4110b000700c0203008184a3001d9c00c020301106c00700856030550442c001c0300891020110b099700c02030342282c001c2a0080c020340b02170080c020119e821001c030080c0441b0d800700c0c0203427013001c2a00c02030084582c700c02094083f82c001c030080c020fe080007
  | 7, 5, 15 => 0xf8021380c0203d001c03008080d0364c400700c0c128080447d001c030080c3cc1131400700c0c0201131413001c0300a7c030080440070a803008110b0370d9c0000c020200b0d800600c02030080d130001c030080c0202000090700c1c0305e0442c001c030080c020119ec0072780d0300804449001c030080c044380dc00700c020301106c001b1c65008640201128c007
  | 7, 6, 0 => 0xc020300804680001c030084e0300811c00700c1c03008044a3001c030080c020112200a70080c0452b0dc21001c030080c020119fc00700c029f80c02011001c2a00c0c0202c13c13700c020305e0d02c001c2a00c4e030080441370080c020111f421001c020300804583084007000030080c0208b0018030083a0300813c00700c029f40c02011001c03030080459d04c007
  | 7, 6, 1 => 0xa8030080c020110b1c02030080452208400700c02032830442c001c030080c0201183000700c020300804682001c0d030080442c0000a700c020780c0441b001c030080c02011a0400700c021380c02011365c0000c02030111d07360080c0201153c21001c030080c3542c0dc00700c027140c04437001c03008250201131400700c02030f60b037001c030080c0201136c0a7
  | 7, 6, 2 => 0xc021300c02011001c030080c044a00dc0070a803020110b03604dc2a00c02030400442c700c020300804466001c2a00c020315402011700e87030080442c001c0300a860300804400700c02a140c02011001c030080c020eb31400700c020e80804436001c3e008080f42c0d800700c025d00c02011001c6500c020300808000700e840080c0441b001c2a00c02030962542c7
  | 7, 6, 3 => 0xc02030080442c2adc02030960204908400700c4b1280804472001c030340c020110b00a700c020303412437001c030080c020da02c00700c020300820020001c0000c02030081f000600c020300804689001c03030081844904c00700cf9030340b037001c030080c294520b073700c021380802c36001c021380c0204f08400700c02020470b036001c030080ca201106c007
  | 7, 6, 4 => 0xc02030083f82c099c03008080442ca2c00700c02030111d037001c030080c0228a0b000700c021380c02052001c0000c020301109000600c0c020d50b013001c037140c0201104c00700c020201162036001c021584a020110b000700c0c020f60b013001c030080c0d02c06c00700c020201161c36001c2a00c02030080454c700c022440804488241c030080c020118e8007
  | 7, 6, 5 => 0xc89030080d02c001c2a00c02030083144f700c02030080442ca35c0203008045e1084007008080b04f0d821001c030084e030088600070080c020b80b021001c03008820300804400700c021380c0218f001c0213808044360840073ec032d40c020110b1c030080c020118340070a8030080c020c5081c030080c2204f0dc00700c020c80804488001c030080c02011a30007
  | 7, 6, 6 => 0xc1c0cc080442c001c0000c35030080440060f8030080c020dd001c021580c020340b000700c020300b0b037001c030080c020110b28f700c020300804642001d9c00c020300808000700c02a380c02049001c0303008044a004c00700c0201c0402011001c030080d0300802c00700c020300808036001c02030083681108400700c02030085d42c001c02030080d088084007
  | 7, 6, 7 => 0xf8030080c0200b001c2a11402030440442c700c02030080b0bc001c031dc020301106c0070a8030080c02011595c0300811220370d800700c0c0203412413001c2a00c0203008a482c700c02a440c02011001c030080c02011a4000700c02020520b036001cbb0080c020110b010700c02030fe0b0371b1c03008870301128c0070a8030080c044720ddc03008410442c0dc007
  | 7, 6, 8 => 0xa80312c4a020110b1c030080c0442ca4c73700c021380c02061001c9e0340c0442c0dc00700c020100c02034001c02030110b03708400700c77030550b04f001c030700c020420b000700c0c0208813c13001c031dc4e0305504400700c020cc080d02c001c02030080445f0840070a80300808044c50d9c03030080447404c00700c020218f0b036001c2a0080c0201128c217
  | 7, 6, 9 => 0xc02030080b295001c0203008045e708400700c0c020fe0b0131b1c2a00c0c020111c813700c41020110b013001c2a00c02030080456b700c02030080442c265c0300808045670d800700c0c0200b0b013001c030080c020d531400700c0203008044db001c65008640202c13c00700c02030083d8c5001c03008080442ca5000700c021600c04437001c030081e03008080007
  | 7, 6, 10 => 0xc020300804699001c02030115303708400700c020328802020001c030080c0201b13c00700c02032980442c001c030080c0201135c00700c020300804697001c03138350300804400700c77154110b036001c03020112203604c00700c02030083146a001c030080c020112700a700c020300851c63001c030080c0201b08000700c020300804696001c030080c02049690007
  | 7, 6, 11 => 0xc02a6c0c0202c001c033e40c0203431400700c2b030080442c029c000a8030080c0200b6030080442c04c21001c0000c020300806000600c020300811020001c030080c02011a6800700c1c030080b04f001c030080c294340b073700c02020610b036001c0221c56030110b000700c1c1380c02011001c0000c02010082900060a8030081e020a40b1c0374c020300802c007
  | 7, 6, 12 => 0xc020300804560041c032d40c100110b017700c020201106c36001c0300808045180d800700c0c1842c0dc13001c02030081c84f08400700c02030082e2a0001c0203008044c308400700c580300804413001c02030080f42c930007888030080c0229f0b1c030084e030080d00070080ca78110b29d001c032d40c020110b017700e9c0080c02020001dd60340c020110b0007
  | 7, 6, 13 => 0xc020c8080449c001c03008072a4340b000700c0203008046a1001c0c020115301308400700c020201102c36001c03008080459a0d800700c022fc0c04437001c0300891020112709070f8030080c2282c001c030080c045340dc00700e61030080447d001c030080c0201165400700c1c020110b036001c030092c030080d000700825020110b021001c020300804420084007
  | 7, 6, 14 => 0xa94030080c02020001c030080c020fe3146c700c0210408044c5001c031dc020300808000700c8903008044a3001c02020111c83608400700c020300804629001c02190080442ca9000700c020300802cc5001c03008080d02c0d800700c02030080d067001c030080c02011a8c00700c020309c13c37001c2a00c020e80c02011700c0203008046a2001c2a0f802030080f42c7
  | 7, 6, 15 => 0xa8030080c0201161dc030ac0c1e0110b000700c022440c0200b001c033c84e030080440072780c020110b101001c0300883020340b000700c0c87c080449c001c0300aa90300804400700c020cc5e0442c001c021580c0201128c00700c0c020110b2a805dc2a00c021380c0200b700c0203008046a7001c2a00c020300811c2c700c0c020110b2a6001c02030080d09c084007
  | 7, 7, 0 => 0x30080c020920018030080c1482c00073700cbf0300804413001c0203008044c508400700c020303911c2c001c2a00c0283c0c02011700c0c020114d013001c03030080453304c00700c02030080b2ab001c0300811270370d800700d460d40c02011001c0300aaa0300804400700c4b1280804488001c2a00c020300804588700c02030080462b001c03030340b03704c007
  | 7, 7, 1 => 0xc020300818472001c020640c020110b000700da20300804413001c030080c2282c13c0070a802030080b04f085c030080c020115ac99700c0c0209c13c13001c030080c045470dc00700c021380c0448a001c2a0084e0300804421700c0203008ab02c001c03008330201128c00700c020305e1082c001c02030080459d08400700c0221c0c0b04f001c9e0340c02011314007
  | 7, 7, 2 => 0xa8030080c044880ddc562240c020110b00070080d030080442c029c030080c020111240a7008190300804504001c3e00c02030490dc00700c02abc0c02011001c020640c100110b00070a8030080c020520b1c030080c0213013c00700c0c0201144813001c6500864020111c80071a0030080c020dd001c03030080442cab800700c025180c02034001c03008080442cab4007
  | 7, 7, 3 => 0xc020305e0b04f001c2a00c020300863c2c700c021380c17811001c030080c02011ad000700c020448a0b036001c2a008080442c0d821700c0c020610d02c001c030080c02011acc00700c02030080b2b2001c0300841020d50b000700c080449c0d813001c0000c020301106c00600c020300804637001c0300ab1030da04400700c020204f0d931001c030080c020110b2b07
  | 7, 7, 4 => 0x80c020d50b021001c027140c0201108400700c020300802c0005dc030080c0d0c50dc0070080c020f60b021001c030084e03008ad800700c02020114c036001c030080c02011ad400700c0c0206131413001c033e4020300802c00700c0c0201151c13001c030080c044ef0dc00700c021380c02092001c030700c020111c800700c0c0448804c001cdc030ac0c020110b0007
  | 7, 7, 5 => 0xc020302c06c20001c03008084e44f0d800700c0c045300dc13001c0000c02030081b46c600c0203008045ad001c2a00c77030550442c700c0203008ae82c001c2a00c0c0201122013700c02ae4080442c001c030089102011124907000030080c0205f0018030085e0442c0d800700c0203008046b8001c3e00c0c0204904c00700c0203008adc2c001c030080c02034554007
  | 7, 7, 6 => 0xf8030080403008001cf9030080d02c0840070a86500864020110b1c3e00c020940812400700c020302c06c4f001c0300abe0300804400700c021380c0441b001c030095b030110dc00700c02af40c02011001c030080c1244f0dc0070a8030080c020610b1c0203008044a008400700c020c80804449001c030080c7e80808000700c020300812400af1ebb00c02030080442c7
  | 7, 7, 7 => 0xc89030080b04f001c030080c020119d000700c02190080442c265c032244e030080440070a8030080c0201106dc0203008044740840070a8030080c02011461c03030080d0c504c00700c025640c0205c001c0300833020420b000700c0203008428c5001c0203008b002c0840070080c0203412421001c0303008044ef04c00700c0256c0c0203b001c0300abf030080b0007
  | 7, 7, 8 => 0xa8030080c02011669c02b18080442cb1400700c020442c06c36001c2a00c0203008046c4700c02b0c0c02011001c021584e0300804400700c02030086fc2c001c03030080453104c00700c0c044a30dc13001c2a00c1c030080442c700c02044490dc36001c030080c02011316c2700c0203008b0411001d7a00c020301122000700c1c030080447b001c02030082204f084007
  | 7, 7, 9 => 0xc02030550442c265c3e0080c020a60b000700c020301402049001c03030081244f04c00700c0203008046ca001c0300887030111c800700c02030080454705dc2a00c0203008046c9700c0203008b204f001e220a8030080c02049700c020680c02011001c021580c0202c13c0070a8030080c0201102dc0312c4a0201127000700c02030114e437001c030080c022c70b0007
  | 7, 7, 10 => 0xc0c0201145413001c0201c562a4110b000700c0203008046cc001c03008330202c13c00700808044880d821001c03224080442c0d8007000030080c0202000180300ab10300802c00700c0203008046cb001c02030083f82c0846c700c07224a90442c001c2a0080c020111c821700841020110b021001c2a00c02030080d02c70080c0200b0b021001c0356c0c0201104c007
  | 7, 7, 11 => 0xc02030080447d001c030084e0300810800700c0c020110b2d3b49c2a00c020301127037700c08044490d813001c030080c0442c0dc0a70f80294c0c0202c001c030080c02011b4400700c02030960206d001ed0b3c02030080442c700c0203008046ce001c030080c0e4340b000700856020110b036001c030080c020119380070340c020110b2cd001c03008040300813c007
  | 7, 7, 12 => 0x30080c02011b5000700ca103008044c5001c0374c3a0300804400700c0c021ce0b013001c03009460301106c007008580300804421001c03030080453904c007
  | 8, 0, 0 => 0xc020309602049001c00278030080c02011270008000650080c020110b02100200000c02030080442c002c28000030095b030080442c002000000030084e0300813c007000030080c020110b1c60020000f8030080c0201128c008000030080c258080f42c00200000c022440c020340b0008000030080c022790442c00200000c0c020114c02c04c008000030080c020110b2510020000080c020112902c084008000030080d03008044a300200000c02020110b0370d8008
  | 8, 0, 1 => 0x3031fa020110b01300200000cb50080c020110b0008000000a8030080c0201128dc000080c020110b036084008000030080c77c080442c00200000c02030080442cb54008000030080c90c080442c0020001a0030080c020340b00080000000c020300836811001c00000030080c020342200070000000c020202c13c36001c000a8030080c020112200080000000c02030082e02c001c00000030084e020110d8007000030081e030080b0001b200000c770080c02011314008
  | 8, 0, 2 => 0x30080c294080442c00200000c021380c020da044008000030080c258080449c00200000c0203008046d80b0008000030084e030086d011002000194030080c020114cc0080000300ad7030080442c002000000030080c0442c0dc007000032d402030400442c0020000080c020110b0210006c8000030080c020340b00005e00000c0c020110b0136e0008000bb00c02030080447200200067002030080442c084008000033e402030080d02c00200000c0203008046d60b0008
  | 8, 0, 3 => 0xbb00c02030080447b0020000a8030080c020110d02c8000030080c044c50b01b00200000c021380c0442c0dc008000030080d030080b04f00200000c022440c0201128c008000030080d1380c0201100200000003030080442c04c00700003b6802030080442c00200000c0201c0c020110b000800003008086d0110b03600200000c0203224020110b00080022200c02030080442c00200000c02030080442caa0008000020780c020110b021002000b64030080c020110b0008
  | 8, 0, 4 => 0x30080d020110b0360020000a8030080c020110b0378000030080c020110b000b6e0000f8030080c0202c13c008000030080c020110b2260020000f8030084e030080440080000000c02094080442c001c00000030080c020110800070000203008110110b021002000000030080c0207213c0070002a2ec030080c020110b2000278020340c020110b0008000030080c020110b12d002000000030080c0201130c007000030080c7e808044c5002000278030080c02011124008
  | 8, 0, 5 => 0x33e40203008044a300200000c02b740c020110b0008000030080c020110b0002360001dc02030080442c084008000030080c020110b00004200000c0c5c4080442c04c008000030080c020110b2dc00200000c02030080442cb4c0080003e00c02020110b03600200000c02030083f811454008000031380c020110b013002000000030080c020342700070002a00c02030080449c0020000000300808044720d800700003030080442c04c001ce00000c02030080442c0000a8
  | 8, 0, 6 => 0x30080c020115302c00200000dd3008080442c0d8008000030080c020110b2de002000114030080c020340b0008000030080c258080444900200000c02244080442c000908000030080c020110b2720020000002a00c02030080b04f7000000a8030084e03008045c0000c021380c0201113c008000030080c0201128c0005e000000030080c020116740070000374c02030080b04f00200000c02030081842c04c0080000000c0203008044c5001c0000dd30084e03008044008
  | 8, 0, 7 => 0xc02030083d82c001c0000c020340c020111c8008000030080c020c50b04f00200000c021380c02011314008000030080c020340b0130020000080c19008110110b0008000bb00c02030080448800200000c02030083142c080008002e000c02030080442c00200000c0203008044c5000738000030080c020110b2df0020005e8030080c020110b0008000000a803008080442c0d9c0000c02020110b04f0d8008000030080c020b80442c00200000c0201c0c020115ac008
  | 8, 0, 8 => 0x2a00c020300804449002000000033e40c020340b00070002a00c02030086d0110b2000000030080c0201128000700003b8802030080442c00200000c02020113142c0d8008000030080c02011b842c0020000a803b3c02030080442c80003e00c02030080447200200000c022440c0202c13c008000030084e2440c0201100200000c02030080d02c0840080009e00c02030110b037002000000030080c020d50b00070000312c02030084582c00200000003009c503008044007
  | 8, 0, 9 => 0x2140a8030080c020110b200000c02030080442c9300080000398402030080442c00200000c4b0080c020110b00080000000c02030082204f001c0000c0203008980110b0008001d600c02030080442c00200027803030080442c04c0080000000c020300804474001c0000e4a0080c020110b0008000037c80c020110b0130020000080c7e8080442c0840080000300891020110b03600200000c0203008b8c110b0008000030080c924080442c002000000030080c02034124007
  | 8, 0, 10 => 0x30080c258110b03700200000c021380c02011000178002d000c02030080442c002000000030080c020fe0b06c7000030080c294081482c0020000002a00c02030080447270000000c02104080442c001c0000c0201c64020110b0008000033e402030080b04f00200000c02030080453004c008000033e4021380c02011002000000030080c0200b0b0007000030094603008044c50020000a8030080d030080442c80000300ae4030080442c00200000da70080c020110b0008
  | 8, 0, 11 => 0x3008080442c0d80005e000000030085803008044007000030080c0201128c1300200000c0203064020340b0008000030083a030080442c00200000cf9008080442c0d8008000002780d030080442c001c00964030080c020110b0008000000080c020110b021001c0000c0201c0c154110b000800003009462440c0201100200000c02030083f8110b00080004500c0203008044a30020000a83e00c02030080442c8000030080c0202c13c0005e0000000300808044880d8007
  | 8, 0, 12 => 0x2030080442c084001ce0000a8030080c020110b04f80002a00c02030085e4110b200000c02031b2020110b0008000030089103008044720020000a80374c02030080442c8000030080c0201128c21002000114030080c110110b0008000000080c0201153021001c0000c0c258080442c04c008002e50a8030080c020110b200000cb50080c02011460008000030084e0300802c2c0020000a80300a13030080442c80009e00c0203008044c50020002ec030080c02011270008
  | 8, 0, 13 => 0x30080c020110b000b9a00000003008bf03008044007000030080d0300804488002000000030080c020114d000700002030080442c085b000200000c0221c0c020110b00080000000c02030340b037001c0000c02ac44e030080440080002a00c02030110b03700200000003030081842c04c007000030080c020110b20100200000c0203096020fe0b0008000021380c020110b02100200000c02030080442ca4c008000032d402030080d02c002000194030080c020110b0008
  | 8, 0, 14 => 0x14d00c0203008044c500200000003030080d02c04c0070000300807030080d02c0020000a80300891030080442c8000030080c020110b000ba20000a803030080442c04c008000033e402030080447200200000c0203096020113140080004500c0203008045270020000f8030080c020112200080002a00c0203008044c50b200000c02030a5020340b00080000000c02030082704f001c0000ee70080c020110b00080000300807128080442c00200000c027100c020110b0008
  | 8, 0, 15 => 0x3e00c02030080f42c002000114030080c0202c13c008000030080c87c080442c002000000030080c0201151c007000030080c020110b1f7002000114030084e03008044008000030084e2fc0c02011002000ba8030080c020110b0008000030080c0202c13cbc002000000030080c044880007370009e00cb5030080442c00200000c0220c0c020110b00080000000c020201127036001c0000c020304a020340b00080000300ae9030080442c00200000c020300804472000178
  | 8, 1, 0 => 0x30080ca20080442c00200011403008080442c0d8008000030080cbb4080442c00200000c4b0080c02011620008000030080c0202c13c1300200000c02030080442c0019b8000030084e03008044130020000002a00c02030080448870003e00c02030082542c0020000003e00c0203008124007000030081e030080442c00200000c025680c020110b0008000030080c19008044a30020002ec030080c02011124008002ec00c02030080442c00200000c0203008bac110b0008
  | 8, 1, 1 => 0x9e0080c020110b02100200000c02020110b03604c0080026b00c02030080442c0020000a8030080c020110b01780000000c02030080d0c5001c0000cb50080c0201128c008000030080c0202c13c210020000a8030080c02011314008000030084e030080442100200000c02030080442cb340080002a00cf90080c020110b200000c02030110b037bbc0080000000c0203008044ef001c0000c02030080d02c00010800003bb802030080442c00200000c028480c020110b0008
  | 8, 1, 2 => 0x3e00c02030080449c00200000c02020110f42c0d800800003030080442c04d7000200000c022440c02011220008000030080cbc0080442c00200000c02030a50201128c008000030081e030960202c002000000030095b0300804400700003008080442c0d821002000000030080c0204913c007000030084e030080449500200000c020340c020112700080000000c0c020114c013001c0000c023480c020110b00080000000c020301128c37001c0000c021380c020110f4008
  | 8, 1, 3 => 0x30080c044340b0370020001940300864020110b00080004500c02030080447200200000c0c020610442c04c008000030080cbcc080442c002000000030080c020114e4007002f200c02030080442c00200000c020304a0201128c0080000300808044950b03600200000c0203008154340b00080000000c0c0201128c13001c000000300808044490d8007000030080703008044a3002000bc4030080c020110b0008000033e402030080457e00200000c770080c020110b0008
  | 8, 1, 4 => 0x30080c020110b000bd600000c020340c020113a40080000000c02030080452b001c0000c072240c020110b0008000030080c020112200005e000278030080c02011448008000030080cbd0080442c00200000c02030080447204c008000000a8030080c02011271c0000c02030640202c13c008000033e4020300804488002000000030080c020110b00a7000030080c020114c02c00200000c4b0084a020110b0008000bb00c02030110b0370020000080c258080442c084008
  | 8, 1, 5 => 0x30080c020a90d02c0020000a84500c02030080442c8000030340c020110b00005e00000c0c020110b03704c008000030080d0300804449002000000030080c021130b00070000000c02244080442c241c0000cb50080c0202c13c008000032d4021380c020110020002ec03030080442c04c0080000303008044340b01300200000c0203008044720840080000312c02030080d02c00200000c0203008044a30001080000201c56030080442c00200000c02a380c020110b0008
  | 8, 1, 6 => 0x30080c020110b1a400200000002030080d02c0840070000300891030080449c0020000f8030080c020111240080000000c02030084582c001c000a802030080442c084008000030080c020110b1e200200000c02030080442c6e000800003008080442c0dad500200000ef60080c020110b00080000000c02030080452d001c00000030080c044c506c0070000000c020302c13c37001c000000300832020110b0007000030080c020fe0d02c002000000030084e030110dc007
  | 8, 1, 7 => 0x30080c022fb0442c002000000031380c0201104c007000030080c020110d0c500200000c0201c4e030080440080002a00c02030080442c086000be8030080c020110b00080002d00c02030080442c00200000003008110b0370d8007000030080cbe4080442c00200000c02be00c020110b0008002f700c02030080442c00200000c02030080d02c000908000030080c294080b04f0020000a8030080c020110b0138000030084e030a50201100200000cb5008080442c0d8008
  | 8, 1, 8 => 0x300807020110b036002000000030080c55008044007000030080c3f8112282c0020000a8030080c020112542c8000000a8030080c02011125c0000efc0080c020110b00080000000c02030962542c001c0000c0203008044c50dc0080006500c02030080d02c0020000a8030080c020110f42c8000030080c6c8080d02c00200000c02294080442c0d8008000030080c128080b04f0020002ec030080c020113140080000000c0c0202c13c13001c0000c0201c0c0202c13c008
  | 8, 1, 9 => 0x30080c0202c13c0004200000c02030110b0370022e8000030084e030080440004200000efe0080c020110b0008000030080c020110b2fd002000114030080c020112200080000000c02030080454c001c0000c4b0080c0201128c008000030080c020112700005e00000c02030080442c948008000030080c6d0110b0370020000080c020110b021002508000033e402030080449c00200000003020110b03604c0070000000c02030400442c001c0000c0203064020111c8008
  | 8, 1, 10 => 0x30080cc00080442c00200000c0c021b40442c04c008000030080c020fe044a300200000c024b00c020110b0008000031dc02030550442c00200000c02030080448804c008000030080c5c4080442c00200000c020340c0442c0dc0080000000c02030083144f001c0000cb50080c020111c800800003bfc02030080442c002000670030080c020340b0008000030080c020340b03600200000c021380c020110008d80000000c020300831420001c0000c0c020110b0137c4008
  | 8, 1, 11 => 0x30080c294080447200200000c0203008044a30009080000000c020201131436001c0000c0203008044880840080002a00c0203064020110b20000000203008044a30840070003e00c02030110b037002000c04030080c020110b00080000011402030440442c001c0000c02020110b0360001080000300891030080444900200000c02030080442c8e40080000000c02030111c837001c0000c0203008044c51f40080009e00c02030080442c02a00000c02030080442c6c0008
  | 8, 1, 12 => 0x2a00cb50080c020110b200000c02030110b037c0c0080003e00c0c020110b01300200000c0203008047020b0008000030080c128080447200200000003030080447204c0070000300807030080447200200000c02030081542c13c008000030084e030081541100200000c020700c020110b0008000030340c020110b0130020030080d01c0c020110b0009000030080c0202c13edf0020000000312c4a020110b00070000300856030080442c00200000c020780c020340b0008
  | 8, 1, 13 => 0x3e00c02094080442c00200000c02020550442c0d8008000000a8030080c0442c0ddc000000000c020300802c0060000300946030080442c00200000cf90080c02011124008000030080c0442c13c3700200000c02030086d011314008000030080c020110b000af200000c02030080442c2407380000000c02078082902c001c0000dd30080c0442c0dc008000030080c294110b0001ce00000c0203008110340b00080006500c0203008044a30020002780300832020110b0008
  | 8, 1, 14 => 0x312c021380c0201100200000dd3030080442c04c0080021c00c02030080442c002000114030080c0201127000800002030080442c0dc2100200000c0203008044a60b00080002a00c02030080469f0b200000c02030080442c4040080002a00c02030a5020110b200000c0201c0c0442c000738000bb0080c020110b0210020000f8030080c020fe0b00080030500c02030080442c0020000080c020110d02c084008000030080c020111240005e00000c02030080442c003048
  | 8, 1, 15 => 0x30080c020110b15500200000c027c80c020110b0008000000a803030080442c04dc0000c0203014020110b00080002a00c0201c0c020110b200000c0c020110b04f04c008000030080c044c50b03700200000da70084e03008044008002220a8030080c020110b2000000030083a03008044007000000f802030080f42c001c0000c0203008044a30d8008000031dc02030080d02c00200000c020340c020113140080000312c02030080b04f00200000c020300804472000108
  | 8, 2, 0 => 0x2b180c020110b02100200000c02030083f82c13c008000030080c020a90b04f00200000c021380c020fe044008000030080cc1c080442c00200000c4b008080442c0d8008000030080c023060442c00200000c022440c0442c0dc008000030080c02011270130020000f8030080c020113140080000000c021380c0200b001c00000030080c020470b0007000030080c190080448800200000c0294c0c020110b00080009e00c02030080442c0020000a8030080c128080442c8
  | 8, 2, 1 => 0x30080c0201131420002000000030080c044880dc0070002a00c02030080442c04200000dd30080c020113140080000000c02030081482c001c0000c02020fe0442c0d8008000030080c0202c13c0024200000cb50080c02011220008000030084e0e80c0201100200000c0c020110b0135600080000303008044c50b01300200000002030080b04f08400700003c2002030080442c00200000c020780c0201128c008000000084e0300804421001c0000c02030080449c084008
  | 8, 2, 2 => 0x13200c02030080442c002000534030080c020110b0008000030080c0442c0dc0005e00000c02c2c0c020110b000800003c2802030080442c002000194030080c0202c13c008000033e402030110b037002000194030084e03008044008000030080c258080442c00200000c02030a5020112200080000300b09030080442c0020000002a00c0203008044c570000000c020300863c2c001c0000c0203008044c513c00800000008080442c0d821001c0000c91030080442c04c008
  | 8, 2, 3 => 0x312c02030080447200200000c770080c0201128c0080000300889030080442c00200019403008080442c0d80080000000c02030081842c001c005e82a00c02030080442c800003009c41380c0201100200000c0201c0c020110b0998000030080c1280804488002000114030080c0201112400800003c3002030080442c00200000c02031fa020340b00080000000c77030550442c001c0000003030080448804c007000030080703008044880020000a8030080c9a8080442c8
  | 8, 2, 4 => 0xc02030080441b001c00670030080c0202c13c008000030080cc3c080442c002000670030084e03008044008000030080c190080449c00200000c02030080b04f0d800800003030080442c04c0005e00000c022440c02011314008000030080c020111241300200000f0e0080c020110b00080000300b0d030080442c00200000cf9030080442c04c0080002a00c0203008154110b20000f8030081e030080b00080000019402190080442c001c000080c021b40442c084008
  | 8, 2, 5 => 0x3c4802030080442c002000000020300804472084007000b500819030080442c00200000c0203008044880001080031100c02030080442c002000000030080c020340b00070002a00c02030080442c00200000c02030080442ca90008000020340c020110b02100200000c020300804449084008000030080c020110b31000200000c02030083f8111c80080000000c02030080440b001c00000030080c02011668007000030084e03008044001b2000000030700c020110b0007
  | 8, 2, 6 => 0x30080c02011314a000200000cf90080c020113140080009e00c020300811c2c002000000030080c0449c0dc0070002a00c4b0080c020110b200000c0201c0c258110b0008000030080c023140442c00200000c020780c0202c13c00800003008080442c0d8001b200000c020784e0300804400800003c4c02030080442c00200000cb50080c020112700080003e0080c020110b02100200000c02020110b036002e88000030080c020111c80024200067003008080442c0d8008
  | 8, 2, 7 => 0xbb0080c020110b0000420000000300887030110b0007001d30080c020110b0210020000a8030080c020fe0442c80002a00c02030082a4110b200000c021380c020340b0008002d00a8030080c020110b2000c54030080c020110b00080006500c02030080447200200000c02030081102c13c008000030084e030081101100200000c02078080442c0d8008000030080c294080449c00200000c02030080d02c000738000030080c020113140005e00000c021380c0201102c008
  | 8, 2, 8 => 0x30080c190080444900200000c770084e0300804400800003030080442c04c00b4a000000030080c020114c00070002a00c02030080442c24200000c02020440442c0d80080031700c02030080442c00200000c020304a020112700080004500c02030110b037002000000030080c0448a0b0007000000a802030080442c085c0000c02c580c020110b00080000000c0c0201127013001c000080c020110b04f0840080000300807030080449c00200000c02030080442c002508
  | 8, 2, 9 => 0x2a194030080c020110b200000c02030960201161c0080004500c0c020110b01300200000c0203008c08340b00080000000c02030084e44f001c000080c020113142c084008000030080c020110b000266000000030080c178110b0007000030080c0218f0442c00200000c0203008044720d80080002a00c0203008044a40b20000080c020110b021a74008000bb00c02030080442c04200000c02030110b03704c008000031dc02030080b04f0020000000300808044364c4007
  | 8, 2, 10 => 0x30080c02011c682c002000000030080c0442c06c007000030ac0c020110b000042000000030080c044490dc007000030080c020610442c00200000c020780c020111c800800003c6402030080442c00200000cb5030080442c000178000032d402030080444900200000891030080442c084008000030080c0443d0b03700200000c02030080449c0001080000312c02030080448800200000c77008080442c0d80080000300b18030080442c00200000c02030110b037084008
  | 8, 2, 11 => 0x30080703008044490020006e403030080442c04c0080004500c0203008044c5002000000021580c020110b0007000030080c0201122000242000278030080c020340b00080002a00c02030080442c1b200000c0c020110f42c04c008000000080c0201122021001c00000032240c020110b0007000020329e020110b0210020000a99c00c02030080442c80002a00c02030080442c0da00000c02030a50201112400800003030080442c04c2100200000c02030083f811220008
  | 8, 2, 12 => 0xc020100c02011001c000a8030081e030080442c8000030081e03008044c100200000c0203008044c504c008000030080c7e8080b04f00200000c021380c7e808044008000030080c020110b18e0020000080c020110b0210001780000000c020cc080442c001c0000f1c0080c020110b0008000f90080c020110b02100200000c02030080442c0031b8000bb00c02030080442c00200000c020304a020111240080000303008044950b01300200000003030080444904c007
  | 8, 2, 13 => 0x312c02030080449c00200000c02b180c020110b0008000020340c020110b0000420009ac2a00c02030080442c8000030080c020111240004200000c020640c020110b00080000000c02030a50442c1cdc0000c02030080443d3140080002a00c0203008110110b200000c027e8080442c0d8008000030080c0201131421002000000030080c020420b0007000030080c730080442c00200000c770080c020111c8008000030080c190110b037002000194030080c02011220008
  | 8, 2, 14 => 0xc0201ca90442c001c0000c025040c020110b0008000030080c020110b07d002000000030092c03008044007000030080c02011220360020000a8030080c0201159c008001b10080c020110b021002000000030080c0202c13c0070000303064020110b013002000000030084e0300804400700003c7402030080442c00200000c020300804495314008000032d402030110b03700200000c0203096020340b00080000000c02030080b020001c00000030080c020a4124007
  | 8, 2, 15 => 0x300807030110b03700200000c021380c0202c13c008000030080c29408045e700200000c020780c02011220008000030080c02011270002420000000300883020110b0007000030080c0202c13c001ce000278030080c0201128c008000030084e03008044001ce00000cb5030080442c04c008000000080c0201127021001c0000f1e0080c020110b00080000000c02020110b036001c0000c02030a50442c0dc0080002a00c770080c020110b200000c02030083f811270008
  | 8, 3, 0 => 0x6500c02030080449c00200011402030080442c0840080000000c025180c02011001c0000c02138080442c0d800800003c7c02030080442c002000000030080c020490006c700003008080442c0d8001ce0000a8030080c020340b0008000030080c020b80b00004200000c0c294080442c04c00800003b3c02030080442c00200000c02030640201131400800003008080442c0dafd00200000c020304a0442c0dc0080000000c02030080d0dd001c0000003030110b03704c007
  | 8, 3, 1 => 0xc020301131437001c000080c020110b021b1400800003c8002030080442c00200000c02030960201128c008000030080d030080442c00200000dd30080c021130b0008000032d402030080442c05e00000c02030110b0370001080000312c020300804449002000850030080c020110b0008000032d40203008044c50020000080c020110b013084008000030080c020113bc0005e00000c02030080442c0022e8000030304a020110b01300200000c07030080442c04c008
  | 8, 3, 2 => 0x30080c0442c0dede00200000f220080c020110b000800003030080442cb4c1300200000c02030083f81112400800002030080443d0b02100200000c02030a5020113140080000000c021640c0202c001c000a8030080c7e8080442c80006500c02030083442c0020000f8030080c020110b0008000030080c020112703600200000c025184e03008044008000030080c0202c13c00af2000c84030080c020110b00080000000c020300804555001c0000c770080c02011220008
  | 8, 3, 3 => 0x30081e030080449c002000b94030080c020110b00080000300b25030080442c00200000cb50080c020d50b00080000300a13030080442c00200000c020304a02011314008000030080c0201130c0004200000c0203008044490009080000000c0c0201131413001c0000c0203008c90110b00080021c00c021380c0201100200000c0201c0c02011314008000030080c020110b000c8e0000080c020112542c084008000000080c0201112421001c0000c0c020110b013000108
  | 8, 3, 4 => 0xc02030390442c001c0027803008080442c0d80080003e00c0203008045650020000080c022790442c0840080006500c0203008044490020000080c020110b2510840080000000c02030080d0a3001c0000c02c600c020340b00080002a00c0203008044a30020000002a00c02030080442c70009e00c02030080b04f00200000c02030080442cc0c0080009e00c021380c0201100200000c021380c02011554008000030080c020113152d00200000c0203008044c30b0008
  | 8, 3, 5 => 0x30080c020110b00037e00000c0203326020110b0008000032d402104080442c0020000a8030084e030080442c80000000c02030086a011001c0000c02030080459d0b00080000312c02030110b0370020000a8030080c020110b0738000fb00c02030080442c0020000080c190080442c084008000030080c020110b01005e00000c0201c0c020f60b00080000300961030080442c00200000c2b0080c020110b0008000030080c020113140004200000c0c020550442c04c008
  | 8, 3, 6 => 0x312c0c020110b01300200000c02020110b036c9c008000030080c3f8110b0370020002d402030080442c084008000bb00c02030080d02c002000754030080c020110b00080000000c02030080b0bc001c00000bb0080c020110b0107000030080c258080b04f0020000080c020110b0212e4008000031dc02030080449c00200000c021380c258080440080000300891030080442c00200000c770080c020cb0b0008000030080c02011124360020002ec030700c020110b0008
  | 8, 3, 7 => 0x3030083f8110b01300200000c0c020a90442c04c008000030080c044a40b037002000278030080c020111c800800002030a5020110b021002000000030080c020110b099700003008080442c0db28002000000030080c050110b00070006800c02030080442c00200000c020780c02011124008000030080ca78080442c00200000c02030110b037000908000030080c02055044c500200000c02258080442c0d8008000030080c020340b03700200000002030110b037084007
  | 8, 3, 8 => 0x312c0203008044c500200000c0203008980113140080000000c021380c02034001c000a8030080c0202c13c00800003030080442c04c002420000a8030084e030080440080000000cb5030080442c05dc000080c128080442c0840080006500c02030110b03700200000c021640c020110b000800000030080442c04c21001c0000807030080442c084008000030080c020110b00005e00000c02030080442c280008000033e402030080442c00200000c0203008ca4110b0008
  | 8, 3, 9 => 0x3cb002030080442c00200000c02030082a411314008000030080c020fe2902c00200000c02030110b0370d8008000030080c020110b000cae0000a89e00c02030080442c8000031dc0203008044490020002ec030080c178110b00080006500c0c020110b01300200000c02030110b037ca80080000000c02020340b036001c0000c02030080442c0002680002a00c02020110b03600200000c0c020112902c04c0080000000c020300804549001c0000e610080c02011314008
  | 8, 3, 10 => 0x3030080442c0d813002000000030080c020cb0b00070000000819030080442c001c0000c02cb80c020110b00080000300ab1030080442c00200000c0203008044c5000908000000080c0201131421001c002ec030080c0201128c0080009e00c02030390442c00200000c020332d020110b0008000030080c0442c0dc001b200000db10080c020110b000800002030080442c0840004200000c02030083f8113140080019c00c02030110b03700200000c0203096020111c8008
  | 8, 3, 11 => 0x32f00c02030080442c0020000080c020550442c0840080002a00c0203096020110b2000000030080c0201158c0070000300992030080442c002000000030080c020115800070000000c2b030080442c001c0000c02030080442c002d28000030304a020550442c002000194030080c0201131400800000000030080c0441b00180000c0c020110b0130006c800002030080454c0b02100200067003030080442c04c008000030081e030110b03700200000c0203008044a4314008
  | 8, 3, 12 => 0xc02030083442c001c000f8030080c020340b0008000bb00c020cc080442c002000114030080c020110b000800003008bf030080442c00200000c1e030080442c04c0080000000c02030080d072001c0000c770080c02011784008000000a8030080c0201159dc0000c02030083f82c0006c80000000c020300828c4f001c0000c0203008044c52000080002a00c02030080447200200000c02030080442c2f00080000000c02031df0202c001c0000c020340c020340b0008
  | 8, 3, 13 => 0x4b0080c020110b02100200000c0203008044c50006c8000031dc02030110b03700200000f320080c020110b00080000303008110110b013002000000030080c0202c3500070019c00c0203008044c500200000c02030080b04f5cc008000030080c020110b0130020002ec030080c020420b00080000000c020201128c36001c0000c0203008044c50d80080033100c02030080442c002000000030080c020111b40070033000c02030080442c002000278030080c02011220008
  | 8, 3, 14 => 0x30084e03008044370020000080c020fe0442c084008000031dc0c020110b01300200000f330080c020110b000800002030082a4110b0210020000000000c02030080800060000000c025640c02011001c006e4030080c020110b0008000030081e03008044c50020002ec030080c0202c13c008000000a8030080c020340b1c002ec030084e03008044008000030084e030080443400200000dd30080c020340b00080009e00c0d030080442c00200000c02030080442c084008
  | 8, 3, 15 => 0x30080c02044044c50020000080c020110b0210009080000000c02030114ac37001c002ec03008080442c0d8008000030080c020113bc2c002000000030080c020111f40070000000c020300804583001c0000c02030080b04fcd40080000300808044340b03600200000c0201c91020110b0008000030080ca2008044c5002000cd0030080c020110b0008000030080c258080448800200000c0203008044c506c008000030080c0202c13c3700200000c02030080454c084008
  | 8, 4, 0 => 0x1140300807030110b00080000000c02030080454f001c0000c02030080d0c50b0008
  | 9, 0, 0 => 0xc0203008044a40b000800c02030080442c00090800002030080442c08400700c02030083f8110b000800c02030082a4110b000800c4b0080c020110b000800c0203008154110b0008000030080c0201131400700c02030080442c00010800c020304a020110b000800003030080442c04c00700c0201c0c020110b000800c02030a5020110b0008000030080c0442c0dc00700cb50080c020110b000800c0203064020110b0008
  | 9, 0, 1 => 0x30080c0201128c007000030080c020340b00070a8030080c020110b000800c0203096020110b0008278030080c020110b000800c021380c020110b000800c02030080442c000738000030080c020110b000700c02031fa020110b000800c770080c020110b000800c0203008110110b000800c020780c020110b000800c02030080442c0006c8670030080c020110b000800c02030080442c0d8008194030080c020110b0008
  | 9, 0, 2 => 0x30080c0201122000700c022440c020110b000800c0203008044c50b00080002a00c02030080442c700c02030080442c13c00800dd30080c020110b00080f8030080c020110b0008000030080c020111c800700c020340c020110b000800c02030086d0110b000800003008080442c0d8007000030080c0202c13c007000030084e0300804400700c02030080442c0dc0082ec030080c020110b000800c0203008044340b0008
  | 9, 0, 3 => 0xc0203008044950b0008000030080c0201112400700c02030080443d0b000800c02030080442c08400800c02030080442c04c008114030080c020110b0008000030080c0201127000700c02030080442c00017800cf90080c020110b0008
  | 10, 0, 0 => 0x30080c020110b0007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 74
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
  | 0, 0 => 0xfc0fffffffc1ffffffffffe1e0079ffe780063ff031ff8600000003ffcffff07fffffffcfe0607f87fff80018ffffc7fff8ffff000000003ffffffff00001fe01ffe000007ffc00001ffffc0000003ffcff0007fffe3c3cc7fffffffffffe0000000000000
  | 0, 1 => 0xfff3fc001e1e18f0f318180061ffe600063ffc31ffe63fc0000000000fff800000000000007e07ffe00000ffff07ffe0c0c0030f0f300031e1e18f0f31ffffffe00000000000000000000000003c3cc00007fffe3c3cc00000007f81fffe0ff00fff81f
  | 0, 2 => 0xff00fff00000000000000000018180000000000063ffff000003c3c00f3030c000c606063030c00000007ff9fffe0fff0ffff9f00ff000fffffc001fffff00001fe01ffe000000e680000000003c3c00f3c3cf0e0e787873c3ce7fff8000000000000000000000
  | 0, 3 => 0xfff3fc00181818c0c31e1e1ff9ffff87073ffff9ffff00000003ffcff1c07e786bf3cd7f807ff800001fff00000000000000000ff03fc7019801acc0359800000000000e680000000003fffc00000000fff8000000000786001e606180018c0c0c60618
  | 0, 4 => 0xcc03307019801acc035fffe079e1e78000000000000000000003c3c000007fff83c3c000000007f81fe000c000c60018c0c0030f0f300031ffff8f0f307e7e01e0001fff9c0000e0001c0003ffffffff000000003fffff87801e7879e0018c0c0c60618
  | 0, 5 => 0xffff000000000701ffffa000000001c01999000003fffc1999000003fffffffffffffffffffffe66671966659839accccd6665afffffff000003ffe00000ffffe0000000000007fffffffffffffffffffc0030000f80078000307fff80000000039a0000000000
  | 0, 6 => 0xfffffff00fc0003e01fe000fc1fffe07e0007ffffc0003e0007ffc03ffc000001cd000003fffd780001e000001c1c000007879c0000fc0fffc00001fffe0000000001f80000000003fffc1fff8300000f3c3cf000c000003c3ce787801e7879e0018f0f0c78798
  | 0, 7 => 0xfc0fffc0000199980fffc1fffe079e1e787ffffffffe1e73c3c000000000e0e78787000000787801f8781e3e3f0f01f8783c0c0030c0c30003181818f0f319801fe4000000e6800001fffe8000000000000ff07f807ffc0ff87801e60798001cc0f0c60798
  | 0, 8 => 0xf0f003c000003839e1e1cf0f39800006000000006000001e1e63fffc003fc0ffffffffffffc0f8000000000001fe0ff00f800000f0ffc30f0c3ffce7e7e73f3cfe1e0079e1e787073c3c38000000003f03fff00000000003fff000000007f81fffe0000007f81f
  | 0, 9 => 0xf0ffc30f0c3c7c61e1e30f0c79999fe5fffe60e6bffff5fffebfc03ffc0000000c000003fffc7fff80000000039affffd00000ff00ffffffc03ffffffe0ffffe0001f8000000000000001fff8303000c3030c000c606063030c00000007f81fe3800000d0001a
  | 0, 10 => 0xff03fc701fe01aff0340000000000007f83ffffe00000000000000000ff0000003fc0fffff800000001fffccccd000000000000ff03fc00000000c0031e1e0079e1e787003c0039e00700000003fc0ff1c066666b300d00007fffffffe000ffffffffff
  | 0, 11 => 0xc0c003cf0f3c003181818f0f380000001fe07fff83fc03e000000000000000001c07fffe800006060000787800018f0f0c78780fffffff0000007359999acccb5fe00078000007ffc00001ffe7fc3c00f3c3cf0e0e7ffff3c3ce00007e07fff98380ffffd7fffa
  | 0, 12 => 0xffffffffffffc03000000c0c31fe01ffffff800e6b333019996bfffff03fff00ffffffffffff00000000000000000ffff000000f0f003cf0f3c003000000c0c31e1e0079e1e7800600003000063c3fc0f3fffffe0e7fffffc3ce00007e0000000380000007fffa
  | 0, 13 => 0xf0ff03cfffffc031fffffc0c318000061e1e000063c3c01e1e63ffffffffffff00c606063030c787801e7879e00000000000000000003f0003fc001fffe00003fe0000780000000600000181863c3c00f3ffcf000c666063330c7fff81e000001fffffffff879c
  | 0, 14 => 0xff00fffff03ffffffe01ffffffffffffe1e1fffffc0003e1e1ff33300c3c3cc000c787863c3cc7fffffffffffe380cc00d6601a0000000ff03fc00000000000019998000000000e6b33334000000003f03fffc00007fffe3fffc7ffffff807e01c7f33ff299fe5
  | 0, 15 => 0xf0f003cf0f3c000180018c0031fffe000000000e6bfffc000003fc03ffc000001cd000003332d0000000787980000f0f0c78798cccce32cccb307359999a0000181fe061fffff8063fffffe1e600003f0000000000000003fff00000000000001fe0000007f81f
  | 1, 0 => 0xff03fffc1fffffff03f8180079e1e78006303031818600000003fc0ffff2ff99fffcdfe66600000000039affffd000000000fc0fffffc001fffe0fffc1fffff81fff800e6bffff5fff83c3c00f303cc000c606063030c00007e07ffe00000cccc066640
  | 1, 1 => 0xff03fc7019801a00001ffffffffffff8e6800001fffeb3333fcbfffcc00000000000007f807ff800000000fffff80000c0c0030f0f30003181818c0c300000001fe07ff003c0039e00700003f0000000ff0000003ffff8000000660198380cc00d6601a
  | 1, 2 => 0xff03fc7019801aff03fe1e0079ffe7ffff3ffc3fffe7c0000003c00f0e00780073c00e787801e7ff9fe398ccc0d6661af0f003cf0f3c38fbe7e7df3f7a7e7ff9e1e19fff9c3c3ce1e19fffffffffffff0007fff83fff000007e07ffe000000000000000
  | 1, 3 => 0xff000ffffff8cbfffff0000bffffffe000007ffffffffffffc0000003ffcff1c066606b330d660071900000039a000006665ac0cc030ffff30031ffffaf0f31818007981860006303031e1e700003f03fffff000000000000000000007ff9ffc00f0f0e7879c
  | 1, 4 => 0xcc00ff200000073400000ffff5fffe000000007073c3c3800003ffffffffffffff07f807ffc0f8000000787800000f0f007878033331cd3334cf8ca666653334b8180061e1e780063c3c31e1e63fc03ffc00000fff800003332d7fff80000000039accccd00000
  | 1, 5 => 0xcc00fff00000073400000ffffe0000001fe07f8e00000019806bffffffffffff1cd7fffe800007f807ff80000039a000007ffe0ffff03cfff3fc00000000000019999fe5fffe60e03fc035fe0680000003fc0000007f8003fc0000007ff807e01fe0ff00f807e0
  | 1, 6 => 0x3f00fcf000003fce000000f0cf818006181e60006303c3181e63fffffffffffffff800003fffff87801e7879e0018c0c0c000000000fffffffffffffffff00001fffe07ffe000007ffc001fe0000000003fc0fffc07e007bf00f07807e1800001fe7000001f9e7
  | 1, 7 => 0xcccc000000000735ffffa00001e1e0079e1e78006303031e1e700003f03fff000007fff83332007807e18000003e30000007863fffffffffffffffffffff000018181ffffffff806303031ffffc00000f3c3cf0000000003c3ce7fff81e7879e1c1cf0f0e7879c
  | 1, 8 => 0x3fce7e7e73f3cfe1fe079fffff80633333581863ffffffffffff1cd66666b332d007ffff800000000ffffffffffffffe32cccb307359999acccb599fe000000000e6bffffe0000303038c3332c000c666663332c7fff800000000018ffffc00000
  | 1, 9 => 0xf00f03c0f0c3f8381e1e3f0f39e1e0079e1e780063333318186303000000000000c6060600000780001e0000000180000078798f00003cf003c3839e001cf0f39e1e0079e1e780063ffff1818600000003000c0000600063000c7fff81e7879e0018c0c0c60618
  | 1, 10 => 0xfc0ffff307019801acc035e1e0079ffe7f80630303181863c3c00f3c3cf0e0e000003c3ce07fffe1fffffe3e3fffff87863ffff030f0f300031e1e18f0f300001f81ffff87003ffff9ffff3c3c0003c3c00e0e787873c3c0660071900000039a0000000000
  | 1, 11 => 0xf0f003cfff3fc00000000000000000000000000003fffc1e1e0300000c00000000c000003030c000001e7879e0000c000c7879cfffffffcccb307359999acccb40000001fe0660e03fc035fe06b3333fcbfffff00000000000006666000000001ffafffff80000
  | 1, 12 => 0xfffffff00fc000340198000c801e1ff867e19fff8cfc3ce7e19ffc03ffc000001cd000003332d00000007f81fffe0ff00fe601a0f0ffc30f0c3c704181820c0840000001ffe000003ffc01ffe0003fc00003f00ff0007f83fc0fff800007ffffffff0000000000
  | 1, 13 => 0xffccfffcccb307359999acccb5fffe000000000e6b333340000303000c3ffcff00c787863c3cc60600187ff998018f0f0c78798f0f003cf0f3c383981818f0f39e00007800000707000000000033000000000001cd00000000006060018787980018c0c0c78798
  | 1, 14 => 0x38fe67fe533fca0000001e1e787003c3c39e1e73c0000f3c00f0e0e600063c3ce787801e7879e0018f0f0e606180000000ff03fffc19801aff03f9801fe4000007fe800001fffffffffffc00000fff8000000000606001e7879e0018f0f0c7879c
  | 1, 15 => 0xfc0fffc03ffe0001f0003ffffffffffffff073c3c39e1e700000003fc0ff000780063c00c780001e00000001c000006079800ff000fffffffffffffffffffe1e0079e1e780f8c3c3c61e18fffc3fffc3cf0ffff87873ffff8787fe1f807e1c03f00fe7807c
  | 2, 0 => 0xf0f0fc30f0c3f839e1e1c0f0c60000001fe07f8e03fc03f9806bfc03ffc000001c0000003fffd666600000000039a00000000000000fffffffff8ca00005ffffe01fe001fffff8003fffffffffc03ffffffffff0007fffffffff80000007ffffffffffffffffff
  | 2, 1 => 0xf0f003cf0f3c3839e1e1cc0c300000001ffe000003fffc1ffe000000003fc0ff00f807f8003f060780187879e0018f0f0e787980000000f0f000031e1e18f0f31e1e0079e1e787063c3039e1870fcfff0c3c30fff39f9f9c3c31e0600187879e0018c0c0c60618
  | 2, 2 => 0xfffc00003fc0000001ffffc1e000079e1e007073c3c01e1e7333338cb332cc00c606063030c7ffffe07ffe0039accccd66640f0c003cc0c30383981818f0f399999c64000000e6b333359996bfffc00000000000000003ffffe07f8187ffffe018fffffe0618
  | 2, 3 => 0xc00003c00000003000000f0f380000001e1e000003fffc00000003fc003ffffffff800003ffff80000007879e0000f0f0c78798f0c003cc0c30003981818c0f300000001fe07f8e03ffff5980680000003c3c000007fff830300666671966659839a000006665a
  | 2, 4 => 0xcccc000cc03307359999acc0340001f81980660e0330035fffebff03fff030c000c606063030c0000000000001c650000280005000000000000070000000cc0340001ffffffff8e0330035fffff33fc000000001cd7ffffc00007f807fffffe0039affff07fffa
  | 2, 5 => 0xffccfffffcbfc7359999acccb5e1e0061e1e607073c3c39e1e60000000000000e32999994ccd2e66671966659839affffd6665afffffffccff3073f99ffaccff5fe01ffe000000e7c0000199febc3c00f3ffcffffc7fe07fff0fffff81e7879e1c1ff0ffe7879c
  | 2, 6 => 0xf0f003cffffc3839ffffcf0f380198001999660e03333359806bfffc00000000ffffffffc00001818006181861c043030218184cccce00ccc8007359999accc81fffe001e1e007ffffffffe1e0333300c8000cc1cd000068000d667ff197ffffe39afffffe665a
  | 2, 7 => 0xccccff2ffff30031e1e18f0f31819806199966006333335818633333fcbfffcc1cd66666bfffd787801e000001c1c000007879c0f0ffc30000007c61e1e30f0c79999fe5fffff8e6b333359996b3f3ffcf3f3cf1fde7e7ef3f3de6667ffe67f9839accccd667fa
  | 2, 8 => 0xffffffffffffc73400000cccb5ffffffffffff8e6bffff5fffeb3c03fcc000001fd8000033f3d8000000000000380cc00d0000000001c03334cf8c0666653334be1e0079e1e787073c3c39ffffc0003f03fff00ff07ffffffff07fe600000000039accccd00000
  | 2, 9 => 0x33330000000038ca6666500001ffffffffffff80000000000003fffffffffffffffffffff332d66667fffffffe39accccd7ffffffccfffffff307359999acccb5fe0007800000707000001e1e700000000cc033e30198014cc0280000007ffffffe0fffffff81f
  | 2, 10 => 0xfffffff00fc0003e01fe0000019999c65fffe60e6bffff599968cccc03400033e328000140002e6667197fe59839affccd7fe5a0000fc0fffffc7019999acccb40000001fe07f8e0330035fe07f3f3c000000001fde7e7ec000079f981e7879e1c7df3f3ef879c
  | 2, 11 => 0xcfccff3cccb307f79999acfcf7ffffffffe07f80000000000003ffff8cb332cc1cd7fffeb332d00007e0000000380000007fffaccccff2cccb307359999affff5fffffffffffffffc00000000033333f03fff001cd7fffebfff000780007879e0000f0f0e00000
  | 2, 12 => 0x7359999acccb58001fe000000006000001fffe333300c3030c01cd66666b030c780001e7f81ffc1c000007879ccccce32ffcbfc7359999acccb5ffffc7f9997f8e6b333359996bfc0000000000fff800003fc0fffffffffffffe39accccd00000
  | 2, 13 => 0xffccfffcccb307359999affff41e1ff86001800f8c3c3c61e18f3333ffffffff1cd7fffebffffffe07fff87981ffff0f0c7ffff0000e00cccb307019999acccb5fffe000000007ffffffc000000000000000000e32999997ffff80007e07ffe01c65ffff2fffe5
  | 2, 14 => 0xffccfffcccb3073f9999accff41e1ff86001878f8c003c60018fcfcc0f7c3cf3e3ef87877c3cee6667f97ffffe39affffd7fffa0000fc00f0c000001e1e00f0c1ffffffffffff807c00001ffffc03fc003fffffff07ffffffc0f80000007f81fe000ff00f80000
  | 2, 15 => 0xe00ccc8007359999acccb59981c65818600e6b030319996b3333f00000001cd66666bfff07fff800000000380cc00d0000033301cd3030c38ca606043334a0000001fe07ffffffffffffffc000000000000ff07f807ffc0ff8787fe7fffe0018ffffc7fff8
  | 3, 0 => 0xc0c0030ccc3307319981accc340001c00000000e00000019996bffffffc03f0000f80000003f07f807ff800001fe0000007ffff33001cd0000038ca000003334a1e01f861e0078f8c3c0061e18f03000c3030c000c7fffe3030c1980000000001c650000000000
  | 3, 1 => 0xf0f003cfff3ff839e1e1cf0f380000000000007ffc0003e0007c0003f03fff001cd7fffebfffd0000000660198380ccccd6601a0f0ffc30f0c3c7c01e0030f006666600066019f194cccca66017ffffffffffff1cd7fe66bff2d660071966640039acccc06665a
  | 3, 2 => 0xccffffffffffc735fffffffffffe01ffe000000e680000000003fffc0fc000ff1cd000068000d7f807ff8000000180000060618ff00fff00000070000000cc0340001f81fff807f83fffc1ffffc000000000000e00000003c3ce7ffff197fe5fe39accccd6665a
  | 3, 3 => 0xffffffffffffc031e1e18f0f318180061ffe660e63ffc35ffe6b3333fcbfffcc1cd66666b332d7ffff19666599ffffffffe665affccfffcccb300000000000001f9f9c7df9f7e0e6b3333599968cccc700ccd00e32999994ccd07ffff1f7e7df839accccd6665a
  | 3, 4 => 0xffccfffffff33fffffffaffffe006600066699f194cccca6669733338cb3f2cf1fd67e66f3f2d8787fe1800600003000f000060c0f0030f0f3c0031e1e1cc0c3199fffe5fffff8e6bffffffffebc3c00f3c3cf0e0e7fffffc3ce1999806800067c6533332999a5
  | 3, 5 => 0xf00003cff0003839fe000fff386667fffffffff1940000bfffff3f3ffcf3f3cf1cd66666b332d00007fffffffe000000007ffff0000fc0fffffc001fffe0fffc1ffffffe00000007c03fc001f83c0000f000000e0e000003ffce66667197e7d9839afcfcd7e7da
  | 3, 6 => 0xf0f003ff0f3ff839e1e1cf0f3f9999f81fff800e6b3333400003fc03f0000000fff800003fffffe7e71f7e7df9f9efcfcf7e7def0ff03cf0ffc3839e1ffcf0f39e000079fe07ffff3fc03fffe7ffc03fffffffffff800003ffff80007ff800000000000007ffff
  | 3, 7 => 0xffff03ff0f3ff839e1e1cf0f38000039a66699f194cccca66697f3f3ffbffffc1cd66666b332d60607f87fff80018c0c0c606180000fffffffff8ca66665ffffe0000001fffff8003ffffe00003fffc003fffffffffffffc0000007f800000000000fffff80000
  | 3, 8 => 0xffffffffffffc03e0000000000001e0001e18780003c3c6000033003fcbfff001cd7fff83fffd7e7e7ff7ffff9f9efffff7fffef0ff03cffffff839e1e1cf0f39fe00000000007fffffffe0000330038c8000001cd7fff83332d666671900000039a000006665a
  | 3, 9 => 0xfff000003ffe00000fffffe1fe079e1e787073fffffe1e7000038cb332cc1c066006b332d00007e07ffffffe0ff00fff81f333300d3334cf8ca666650000be00007800000707000001e1e73fc03ffc00000fff800003fc0fff8071900000039a000006665a
  | 3, 10 => 0xfffffffccff307359999acccb5ffffffe000007fffffffe00003fffc0f3ffcfffffffffffffcfe67ff19667f9839accffd6665affccfffcccb33fff9999afffff8180061e1e787063c3c39e1e73c003ff000000ffe000003ffff87807e18786003e30f0f007863
  | 3, 11 => 0xf0f003cfff3c3839ffe1cfff39fffe07e000007fffffffe000000003f03fffff1c07fffebfffd666600000000039accccd0000000000000000007019999a000019999fe79f9e78e6b333359f9effc03ffc00000fff800003c3ce787801e7ff9ffc1cfff0ff879c
  | 3, 12 => 0xcccce32cccb307019801acc035fffe001fffff8003ffffe00003ffffffffffff1cd7fffebfff07ffffffffffffc043030218184fcfcffefffff0735ffffaffff40000000000000f8c3c3c61e18f30038cb300cc1cd66006b332d7fff81f800001fff0000f8001f
  | 3, 13 => 0xf00003cf0f3c383800000f0f380000001fe07fff83ffffffffff3333fc8000001cd7fffebfffd666600066659839accccd0000033331cd3334cf8086060430309ffffc65999660e7f33ff59996bfffffcbfffcc1cd66666b332d7fff800000001c1cffffe00000
  | 3, 14 => 0xfffffffffffffffff8e6b33335ffffc0003f03fffff000000003ffffe7e7f196665983fbcfcfde665aff00fff000003ffe00000fffc001fff81fffff8003ffffffff800000003fff000007fff8000007fff800660198380cc00d6601a
  | 3, 15 => 0xccffe32cccbfc7359999fcccb40000000000000e03ffff400003ffffffffffffe329999940000666671966659839afffffe665af0ff03cf0f3ff839e1e1ff0f399999c65ff97fffebff33fff97c0003f03fff33e307fff97fff2e66671f7e7df839accccd7e7de
  | 4, 0 => 0xf0ffc30f0c3c7c6000000f0c78180061818600e6b3333599968cccc73400000e32999994ccd2ffffffffffffe39accccd7fffaffffffffffffc701fe01aff035fffe079e1e787073ffff9e1e7003fc00003f00000007f80000000007e07ffffe000ffffffffe0
  | 4, 1 => 0x735ffffaffff5ff99ffffffe60e6bffff5fffebfffc000000001cfe67fe80000007f8007ffffe380fffffe601acc00ffffffffc73400000ffffe1e19f86181060f8c303041e18c0000003fffff0007ffffc00000787fe187861e3e30000187863
  | 4, 2 => 0xffff030f0f303fffffffff0f319801fe4000000e68000019996bfffc0f0000f0fff80007c000e7f807ff800001fffffffffffff0000000000003ffe00000ffffe0001f81fe07fff83fc03fffffc0003f03fffff0007fff83fffff87801e7ff9ffc1cf0f0e7ff9f
  | 4, 3 => 0xff00fff00000000000000fffc1ffe1fffe1e780e6b03031999680000003fc0ffff1ff87fffc3fffffff97fff99ffffffffffffaffffe3fcccb3073f9999acccb5fffffff9996600000000000000cffc034000ffe3280007c000286067e10786183820f0f107862
  | 4, 4 => 0xff00fff000003ffe00000ffffe0001ffe01f8000000000001f800000003300cc1cd66666b332d787801e7ff9fffe0ff00fff81fcc00000000000735fffe000001e1e0079e1e787ffffffffffffffffc0f3c3cf01cd66666b030c000000067819e3e0cf00de781b
  | 4, 5 => 0xff03ff80000000f0039ffffffe01f8000000000000000cffc037fffffe32fffffc0002ffff8007f81fe39accccd6601affffffffffffc735fffffcccb5fffffe5fffe60e6bffff5fffeb33fc003fffff1cd7ffffc000000000007ffffffe0ff00fff81f
  | 4, 6 => 0xccffe32fffffc7359999acccb4660001a0000071940000000014c0c3f33fff30e027fff93fff20787fe00786003e30f0f187860333303f0003ff8ca000050003ffffff81fffff800000000000030003fc3fff0000c7fff83fffc0000000000001c653333280000
  | 4, 7 => 0xfcfce3eccfb3073d99f9accfb40000001fe07f8e03fc03f9806bfffc003fc0fffffffffff300d7fe67ff80000039accccd00000ffff03f000003fffffffffffff9999fff999660e6b33335ffffc3c3c00c0000f1f180000c0001fffffffffffffc603300299805
  | 4, 8 => 0xfffffffffffff8ca000003334bffffffe01f80007c0000001f8333338cbff2ff1cd7fe67f332d007f8007fffffc65fffff999a5ffff000000000001fffe0000019801ffe000000e6800001fffffffffffc03f0000e00780003c07fff800000001fffff00f80000
  | 4, 9 => 0xffff000000000031818180000199ffc65999660e6bfffff9996bffffffc00000fff800003ffff80007e187861e0000000007863cc00ff2ff0330735fe01affff5ffe0079e1e787fffc3c39e1e73c0000f000000ffe000003ffcff878000000001ffcfffff80000
  | 4, 10 => 0xcccce32ffcbfc7359999affcbe0000001980660e03ffff59806bc3c00f3c3cf0e0e7ffff3fffe66667f9667f9839accffd667faf0f0000000003839ffffc0000001fe0000007f80000003e00003ffffffffffff000000003ffff80007fffffffe0000000000000
  | 4, 11 => 0xccfce32fcfbf0735f9f9ecccb5ffffffffffff8e6bffff59996bc3c00f3ffcfffce7e787bf3cf18180e6199a61c0433332199a433331cd3334cf8c0660053300be1e6079e7ef9f073cfcfbe1e73fffc0f3c3cf0ffffffffc00000000000000001fe0ffffffffff
  | 4, 12 => 0xfc0fffc00001ffffffffc19801c64000000e68000019996bffffffffffff1cd000068000d7f807fffffffe0000000000000f0f003cf0f3c383fe1ffcf0ff99999c65999660e6bffff5fffebfffffffffffffffe6666bffffffffffffffffff9efcfcf7e7de
  | 4, 13 => 0xf0f003839e1e1cf0f398181c65999660063030319996bfffc00000000ffff8787000001999800000001c6500002800000000fc0fffc03ffffffffffffe0000000000000003fffc1fff833003fcbfff001cd000003332d60600187ff9ffff8fff0ffff9f
  | 4, 14 => 0xcccce32fffffc7359999acccb5ff99c65999660e6b333359996b3333fcbfffcc1cd7fffe8000066667fffffffe39accccd6665acccce32cccb307f79f9fbcfcf7fffe07e00000007c000000000303000c3030c000c666663030c00007e07ffe00000ffff07ffff
  | 4, 15 => 0xfffffffffffff8ca000050000a6601f9bfff807197fffc1fff97ffffffffffff00c7fffe3fffc7fffffffffffe380ffffd7fffa00000000000038ca000003334b9801c65999660e68000019996bc3c3ffffffffe0e787873ffffffff800000001fe0fffff80000
  | 5, 0 => 0xff00fff00000383800000ffff99801f80000000e6800001fff80cccff03fff00e32ffff97fff07f807ffff81fffffcc00d7ffff0000000ff03fffc1fe01ffffffffffc64000000e680000199968cccc734ccd33e32999994000019998e6999a67c6500002999a5
  | 5, 1 => 0xf0f0ffcfffffc0000000000001fe00078000007ffc00001e1e73ffffffffff0000000000000001999806181861c653333298184ffff03f0003ffffe000000003fe1e0079ffffff073c3c39e1e733f3f8cf332cf1fde6666f332dfffffffffffffffaffccfffe5f
  | 5, 2 => 0xffff0000000007340000000000606001866619f190ccc0a666143c3ff0c3c30f1f187878c00007fff81f800001fff0000f8001f000000000000003e01fe000fc1e000078000007073c3c39e1e733330000000001cd666668000078787fe7fffe0018ccccc66658
  | 5, 3 => 0x3839e1e1cf0f380001ffffffffff83fc03fffffc0000003fc0ff000000003fc0ffff87fff879e1fffc0c0c7fffff00003c00000383800000f0f399999c65999660e6b33335ffffccc00734cc033e32998014ccd280000007f81fffe0fffffff81f
  | 5, 4 => 0xcccce32cccb3073f99ffaccff5fffe07ffffff807fffffe00003fffc0f3c3cf0fffffffff030c000001f8001fe000000000001fcfcfff3cccf30737999facccf5fe01ffffe07f8e6b3003599968000000000000e32fffffcccd2e666018606180018c0c0c60618
  | 5, 5 => 0xffffffffffffc735fffe0ffff401fe001fffff8003ffffe00003fffc0fc000fffff80007c00007fff81e7ff9ffc1cf0f0e7879c0000fc30f0c3c7c61e1e30f0c79999fe5fffe60e6800001fffeb3303fcbc3cc01cd787863fffd0000000000000000fffff80000
  | 5, 6 => 0xffff03ff0f3c383fe1e1cf0f39e180079e1e607073c3c31e1e73fc03fff300cc1c066006b300d7e7e71f7ffdfe39accccd6665aff0000000000073400000000000001f801e1878f803c3c61e18f3333fcbfffffffd7fffffffffffffffff879e00000000000000
  | 5, 7 => 0xf00003c000003839fffe0f0f398181fe181860006303031fffe33330003fc0cc1cd7fffebfc0d0787fe187861e00000000000000000000000003fffffffffffffffe0079e1e787073c3c39e1e700003f0ffff0f0007fff83fff1ffff81f800067c7f0000280005
  | 5, 8 => 0xffff03c00000383800000f0f380001ffffffff8003fffc1ffffc0003f03fff00000000003fff0660071900000039accccd6665acccc030f0f300735ffffaf0f31ffffc659996600000000000003ffffffffffff1cd7e7e6bf3ed000001e7879e1c00f000e7879c
  | 5, 9 => 0x3ffffffff00001999fc659f9e78e6b3f3f7999680000003fffff000000000000019998e6999a67c6500000199a533001cd3334038ca666603334b9999c7f9997f8e6b333359997f3330000000001cd66666b332d66667f967e79839acfcfd67e7a
  | 5, 10 => 0xf0f0ffcffffffff9fffffffffffe01ffe00000707000001e1e73fffc00000000fff80007c00007fff818606180018c0c0c60618ffffffffffffc001fffff0000001fe001fffff80000000000003fff3ffff3efc1cd66666b332d7fff800000001fffffffffffff
  | 5, 11 => 0xf0f0000000007c61e1e300001fffe00000000007c03fc000003c3c3f03fff00e0e7ffff3fff000000e6999a6600000000199a5f0f0ffcffffc00000000000001ffe1fffffff87fffffff9fffffffff8fbf3efcffffffffff3ef7ffffffffffffc1cf0f0e00000
  | 5, 12 => 0xff00fff000003ffffffe0fffffffe1fffe1e780000000000000333338cb332ccffffffffffffff8787fe7879e1c1cf0f0e7fffcfff0ffff0f3c3839e1e1cf0f39fe01ffffe0007ffffc001fffffffffffffffffe00780073c00e7ffffe0000001fffffffffffe0
  | 5, 13 => 0xf0f003c00f00003801e0000f01ffe1fffe1e787ffc00001ffffffffc003fc0ffff07f807ffc0fffffffe7fffe1ffffffffffffcff00fff000003fc000000ff03ffffff81ffffffffffffffffffffc03f0000000fff800003fff07fff81f8001fe0000000000000
  | 5, 14 => 0xfffffffcccb33fffffffffffffff99c65999667fff333359996bfffff03fff0000000000000007fffffffffffe000000007ffe0ffffffffffffc001fffe000001ffffffffffffffffffffffe07fffffffffffffffffffffffff07e7e71f7ffdffffefffcffffdf
  | 5, 15 => 0xfff0ffffff3fffffffe1ffffffff98000000007fff3333400003fc000fc00000fff800000000fff807ff800001fffff00ffffffffff000000003fc1fe01f00001fffffffe1e787fffffffffffffc3c00f3c3cf0ffe7ff87fc3ce7f807fffffe00000ffff07ffe0
  | 6, 0 => 0xfffffffffffffff9ffe1ffff3fffffffffffffff8000001fe07fffff8cbff2fffffffffffff2fff807fffffe000000000000000ff00fff00000003e0000000fc1fffffffffffff07000001e1e73fffff03fff00ffffffffc0000787801e7879e1ffcf0f0e7ff9f
  | 6, 1 => 0xf0f0000000003ff9ffe1f00001fe00000000007ffffc03e00003fc038c800000fff800003332d7fe67ffffe5fffffffccfffffffffffc0fffc00001fffe0fffc1ffffffffffffffffc3c39fffffc3c3ff3ffff00007fff83fff07ff8000000001ffff0f0e00000
  | 6, 2 => 0xffff000000003ffffffffff03ffffffffffffff073ffff9ffff3ffffffffff00ffffffffffffff8787fe7fffe1c1cf0f0e7879cff00ffff003c3fffe001cffffffe01ffffff807ffc00001ffffffffc003fc000ffffffffffc000019800199a660003333280000
  | 6, 3 => 0xff00ffff0f003fffe1e00ffffffffffffffffffffffc03fffffffc03f03fff00fffffff83fff07ff87ff800001ffff0f0e7ffffff000000000000000000000001ffffffffffff8003c3c01e1e03fc03ffffffffffffffffffffff8007fe7ffe01c1cffff07fffc
  | 6, 4 => 0x3fffc00001f0003fe1e0001fe07ffff3ffc3ffe07fffffffffffffff07fffffffffffffffffffffffe0ff00f80000ffff000ff03fc0000000000001fe00000000007ffffffc000003ffffffffffffffffffffffffffffe7fffe7df9ffffcfcf7ffff
  | 6, 5 => 0xffff000f003c3fffffffff0039e001ff800000707000001ffff3fc03ffffc0ffff07f807ffc0fff800007f81fffffff00fff81fff00fffff03fc00000000000000001f8001f80000003fc001f83ffffffffffff0007f8003fc00787801e0001e1c1c0000e0001c
  | 6, 6 => 0x3c00f1f007800c3c01ffffffffffffffffffffff879cff00fffff03ffffe00000ffffffffffffffffffffffffc1ffffffffc003fc0ffffffffffc00007ffffffff81fffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffffffe1e0df9ffe7876e3ff839ffc73ffffffffffffffffffffffffff5757fc7fff80dbfffffc7fff8ffff900aaaeabffffffff555d1fe01ffeaaa2afffd55551fffffffffffffffffffffffffffffffffffffffffff240aaaabd5517
  | 0, 1 => 0xf5f56fffff3ffdb9f5e1ffaf3fc1c0df1ffe6036f3ffc31ffe63fc0240000000fffaaaaa1557455557f47ffe00937ffff07ffe0e0e0278f0f301939e1e18f0f31ffffffffffffc902aaaaf5545fabaade3ebfc06dfffffe3d7fc2aaaa4bff81fffe8ff00fff81f
  | 0, 2 => 0xff00fff55515648000000aaa2fd5d5201555c036ffffff0aaba3c3c09f3c3cf0a4c707073838e7afab7ffff9ffffcfff0ffff9f00ff000aaaea80015555700001fe01ffeaaa2afffd55551fffffc3c09f3c3cf0e4e787873c3ce7fffc80555755240aaaab80000
  | 0, 3 => 0xf5f56fffff3fedb1d5c1feae3ff5f5ff9ffff876ffffff9ffff3d7d5bffffcfffee7f787ffbcfff807ffaaa8abfff555547ffff5555497ff03fef91dc01fee03fdc01200000003efd55550aaba3fffe402aabaaffffffffd5574786013e6869a1498c0c0c7071c
  | 0, 4 => 0x5555497ff03fef91dc01fee03fffff6f9f5ffd4902aaaaf41452aaaada3ebf0049bffff83d7f02aaaa4bff81ff6c8ea00ff501feaeab78faff01b7fffff8f5ff02a2a00e0001fc9000000e0001c0001bfd55455000000002aa8bf87813e7879e1498e0e0e7071c
  | 0, 5 => 0xffff900aaaeabffffffff555d15555e41ddd8024dffffc1bbb800001bfd554556dfaaaaa3ffffe66671966659879accccd6665afffffffffffffffffffffffffe00000000000036fd55550aaba0282a4000030000180078000307fffc80555755ffffffffaaae8
  | 0, 6 => 0xaaaab6800fc0002e01fe000fc0aaaa02e0007fdb200003e0007ffc03ffd55455fffaaaaa3fffff80013e2828a1c9c505047879caaaafe8fffc0126ffffe0fffc15555fd1fff8024dffffc1fff8300009f14145024c202023838e787813e7879e1c9cf0f0e7879c
  | 0, 7 => 0xaaaafe8fffc0126ffffe0fffc1ffff6f9f5ffd7ffffffffebff3c3c0002828a0e4e787871414452d2935f8781ea54f0f01f8783e0c0278d0d301939a1a18f0f31dc01ff4aaa223efd55551fffe9555525ffc0ffff47f807ffc0ff07013c60798049cc0f0c60798
  | 0, 8 => 0xf0f027cf0f3c3939e1e1cf0f39c0004f0a0a20327141411e1e63ffff65ffebffffffffffffd7faaaa800550155fe8ff00faa8080f0fd830f0c3d6ce3e3e31f1c7e1e04f9e1e787273c3c39e1e72aaabfa3fff0049bffff83fff02aaaa4bff81fffe8ff00fff81f
  | 0, 9 => 0xf0fd830f0c3c6c61e1e30f0c7ddddff5fffe63effffff5fffebfc03ffd55455fffaaaaa3ffffffffc80555755ffffffffaaae8ffaaffffffd57ffffffe8fffff5401fd0aaa0024dd55541fff8303008c3030c024c606063030c2aaaa4bff81ff6c8aa00fd501f
  | 0, 10 => 0x5555497ff03fffd1fe01fff03fffff201555d57fffffffeaaba1540125d54055ff42a8023fc0fffffc80555755ffffffffaaae85555497ff03fed91d401fea03fe1e04f9e1e787223c2839e1473ffff65ffebffbed77777fb92f800037faaa8aa0000000055517
  | 0, 11 => 0xc0c027cd0d34093181818e0e38aaaa92ffe07fffa3fc03ffe07ffffe402aabaaffffffffd55747070134787900c9cf0f0c78788ffffffffffffefb5ddddfeeebffe01ffeaaa2afffd55551fffffebeadf3ebff0edffffff3d7fe77777fd7fff98fbfffffd7fffa
  | 0, 12 => 0xffffffffffffedb1d5d5feae3fff55ffffffaadf6bbbb91ddd7ffffffa3fffaaffffffffffff45555480555600937ffff02aae0f0f027cf0f3c2931c1c1ce0e39e1e04f9e1e7852228283941473c3fc9f3ebffae4e7d7d7fc3ce7f807ffaaa8abfff555547ffff
  | 0, 13 => 0xf0ff27cfaffea931d5d5fe0e39c1404f1e1e203273c3c11e1e63ffffffffffffb6c75757fab8ff87813e7879e1000a0a0a50514aaaa917aaad5526ffffe0555efe0004f8a0a28526101011c1c73c3c1bf3ffcf0acc777073bb8e7fffdbe7d7ff5fffffffffaffc
  | 0, 14 => 0xff55fffff53ffffffeabfffffeaaaa92e0a07fdb200003e1407fbbbade3ebfc874e7d7d6bc3cc7ffffffffffff7c8eeaaff751f5555497ff03fe48154017aa02f9999001111441e6b3333488923ababfe3fffc06dfffffe3fffc55555b4007e0083711ff008fe0
  | 0, 15 => 0xf0f027cf0f3c2911c141ce0a39ffff201555d57fffffffeaaba3fc03ffd55455bed222223bbaff07013c787980c9cf0f0c78798cccce32cccb30f359999acccb5c1fe4f1f5ff53273ebebfe1e62aaabfa3fff0049bffff83fff02aaaa4bff81fffe8ff00fff81f
  | 1, 0 => 0xffffd97ffafffffffffffff5ff81804f9a1a68126303031c1c71555525ffc0ffff6ff88fffc5fffffc80555755ffffffffaaae8fffffffffffff6efffff7fffeffffffd1fffd57fffffffffffa383809e303cc024c607063038c55557f47ffe00112eeee077740
  | 1, 1 => 0x5555497ff03fef91dc01fee03fffffffffffffffffffffffffffbbbbfebfffcc10055554aaa897f807ffaaa8ab2400000055517e0e0278f0f300931c1c18e0e30aaaa92ffe07ffb23e803ff407ffc03ffd55455fffaaaaa3ffffa222209660198788cc00d6601a
  | 1, 2 => 0x5555497ff03fef91dc01fee03febeadffffe7ffff3ffc3fffe7d4140053c00f0e44780073c00e7afab7ffff9ff7d8eee0ff771ff0f027cf0f3c397be3e3cf1f783e3fb0e1e19fcd8c3c3ce1e19fffffffffffffdbbffffdffffbd5557f47ffe00000aaaa055500
  | 1, 3 => 0xff000aaaea80015555700001ffffffffffffffffffffffffffd7d5bffffcffbec77707fbb8fe60071922208879a444446665ae0ee278faff21939f5f5af0f3181804f9a1a68126303031c1c73ffffffffffff92055555eaa8bfafab7ffff9ffedcfaf0ffd79f
  | 1, 4 => 0xff00fff555157ffeaaaa8fffffffff201555d57b73ebebea0a23ffffffffffffff47fd57ffe8fd050134787800814f0f007878033331cd3334cf0ca666653334be1e04f9e1e787273c3c39e1e73fc03ffd55455fffaaaaa3ffffffffc805557557daeeeefa2248
  | 1, 5 => 0xee00fff555155f7eaaaa8ffffeaaaa92ffe07fdf23b803fdc07ffffffffffffffffffffffffffff807ffaaa8abfff555547ffffffffffffffffe48155557aaa2fddddff5fffe63ea3feab5ff4680001203fc0004907f8003fc002aaa934552955fe8ff00faad08
  | 1, 6 => 0x1f00d870500566c60a0a00f0cfc1c04f181e60127303c3181e63ffffffffffffffffffffffffff87813e7879e1498e0e0e7071c00006ff555155b7eaaaa8ffffe0000901fe0002483fc001fe001555525ffc0fffe47f007ff80f87806c182800ab67151500f8e3
  | 1, 7 => 0xeeee900aaae21f7fffffa555d1e1e04f9e1e78526383839c1c72aaabfa3fff0049bffff83fff007806c182800a3630505007863ffffffffffffffffffffffffff8180dffaba6a926303031d5c7c00009f141450000000002828a7fffdbe7d7ff5edcfafaff879c
  | 1, 8 => 0x124e2a2a0151c1e1fe4f9f5ffd5263ababfc1c73ffffffffffffbed77777fbbaf807fb7ffffffe000aaaabd5517fffff32eeefbafb5ddddfcccb5ddff201555d53effffffeaaba323238c3332c02cd666663332c7fffc80555755ffffffffaaae8
  | 1, 9 => 0xf00f27c5a5d6b938b4b4bf0f39f5f56f9f5ff8566bbbbb9c9d7303000020208024c6060610104780013e2828a1c9c505047879cf05027cf053c3939e0a1cf0f39f5f56f9f5ff876ffffff9ebff10100043000c0244600063000c7fffdbe7d7ff56d8eaeaff071c
  | 1, 10 => 0xeeeeffaffff30f11dd55aeea35ebeadffffe7fdb63ab83fd5c7fc3c09f3c3cf0e4e787873c3ce07ffec1d7d75e363afafb87863ffffb78faffabdb9f5f5ff0f31f5f5ff9ffff876ffffff9ffff3c3c09a3c3ca0e4e787873c3c4660071922208879a444446665a
  | 1, 11 => 0xf5f56fffff3fe48155417aaa2f55556d1f5f8024dffffc1ebf8300008c10104024c202023030c202013e6829a0488c000c7051cffffffffffffefb5ddddfeeebe8888925fe0663ea3fc035fe06bffffffffffff92055555eaa8bffffc80555755ffffffffaaae8
  | 1, 12 => 0xaaaab6800fc0002401dc000e803e3fb0e7e19fed8cfc3ce7e19ffc03ffd55455fffaaaaa3ffffaaaaa4bff81fffe8ff00fff81f0f0fd830f0c3c6841c1c30e0874140dd1ffe0024d3ffc01ffe0156a925d56b55ff42ad523fc0fff80480000001fff555542aae8
  | 1, 13 => 0xffccfffdddb76fb59999aeeebfffff201555d57fffffffeaaba3d7d5bffffcfff6e7d787febcff27237d7ff998e9cfaf0d7d79af0f027cf0f3c3939e1e1cf0f39e0004f8a0a28727141411e1e733002000000003cd2222211124606013c686980498c0c0c70718
  | 1, 14 => 0x106e22aa0115c1e1e04f9e1e787273c3c39e1e73c1409f3c14f0e4e782873c3ce787813e7879e1498e0e0e7071c5555497ff03fffd1fe01fff03ffe01ffeaaa2afffd55551fffffffffffffffffffffffffffffff07013e7879a0c9cf0f0c7879c
  | 1, 15 => 0xaaaafe8fffc0091155548aaa11fffffffffffffb73ebebff5e7d555525ffc0fff647d007fe80ff00013c20288049c405046079800ff000aaaea9b7ffffff555d1e1e04f9e1e78448e969694b5d3ffc3fffd7cf5ffffafaf3ffffad2d48a7807e1c8bf00fe7807c
  | 2, 0 => 0xf0f0483a5a297939e1e1c5a516aaaa92ffe07fdf23b803fdc07ffc03ffd55455fffaaaaa3ffffe66640044451079accccd2224800006ff55515400000000aaa2e01fe001555d50002aaaae0000003fdbfffffff00055555eaa8b8000000000000dbf555542aae8
  | 2, 1 => 0xf0f027cf0f3c3939e1e1cf0f395555fd1fff8024dffffc1fff81555525ffc0ff92bd52adea97bf07813c7879c0c9cf0f0e78798a0a0268f0f001939e1e08f0f11e1e04f9e1e787263c3839e1c70fcff60cbcb2fdb39f9f9c7c71f87813e7879e1498e0e0e7071c
  | 2, 2 => 0xaa55fe85552a926eaaab7fffc1e1404f9e1e287273c3c11e1e7333338cb332cc34c64646b230d7fffff47fff557daeeeeff7748f0c027cd0d343939a1a18f0f399999c65999661e6b333359996bfffe402aabaa92055555c0000607f9187577d4498eaeafe0618
  | 2, 3 => 0xc00027c50514093080808e0e3955556d1f5f8024dffffc1ebf8003fc002aabaa6dffffffd5574787813e7879e1c9cf0f0e7879ce0c0278c0d30093981a18c0f31ffffb2fff5ffffffffffffebfeaaaada3ebf0049bffff83d7f0666671966659879accccd6665a
  | 2, 4 => 0xccccc12cc8b30f359999acc4b5dc89ff5baa663eff75575fffebff03fff574d5b6c606063ab8f800000000000000000000000004400412440110f1088008cc0348888dffbaa6e9e2330035dd47f33fe002aabaa3cd77777d11247fd57fffffeabfffffff47ffff
  | 2, 5 => 0xffddfffffdbfefb5dd99feeebfe1e04f1e1e707273c3c39e1e6000000000000041288888044507777799777798fbfffffd6eefaeeeef7accff30f3f99ffaccff5dc01ef488a221e7d1155199febd7d5bffffcffffc7ff07fff8ffd7d5be787fe1c9ff0ffe787fc
  | 2, 6 => 0xf0fa27cfaffc3939f5f5cf0f388998825991661e23322359806bfffe402aabaaffffffffd557418180261818618043030218184cccce20ccca20f359999accc91ffff6d1f5fd57ffffffffebfa11110048000cc344000068000d667ff197777dc79aeeeefe665a
  | 2, 7 => 0xeeeeffaffff31d39f5f5afaf35819846191964126323235818633333beb776cc3cd66666bbbad787813e7879e1c9cf0f0e7879c0f0fd830f0c3c6c61e1e30f0c7ffffffffffffdf6bbbbbfddd7f3f3fecf3f3cf3fde7e7ef3f3de66673d666d9879accccd6675a
  | 2, 8 => 0xffffffffffffefb5ddddfeeebfffffffffffffffffffffffffff3c03ecd150453fda2a2a33f3da222000440110788cc00d2200833331cd3334cf0ca666653334be1e04f9e1e787273c3c39e1e73fffffa3fffaaffffffffffff47fe64804445117daccccd22248
  | 2, 9 => 0x333310022248b0ca6666511141ffffffffffffc902aaaaf5545ffffffffffffffffffffffffffe66677feeedba79accccd7775fffeefffffff76fb5ddddaeeebffe016f8a0a287b7141411e1e704444214cc033c30198014cc02aaffa4bffd7fffe8ffaafff81f
  | 2, 10 => 0xaaaab6800fc0002e01fe000fc199ddc65ddde61e6bbbbb5999684444014000338200000140002e6667597fe598fbaffccd7fe5affffffffffffefb5ddddfeeebe888892fba06e9e2330035dc07f3f3e4022a38a3fde7e7ed153479f99be797be5cfdf3f3ef8fbc
  | 2, 11 => 0xcfccfb3cdcb34ff79b9bacfcf7ffffffffffffc902aaaaf5545fffffccbbbbeefffffffff777d77007fd2aa888fbf555547fffaeeccffadddb31f7fbbbbaffff5ffffffffffffffffffffffffffbbbbfa3fff887dfffffebfff40078000505140000a0a0a00000
  | 2, 12 => 0xb348888844491d401ff0aaa2036fd55551fffe333328c3232c83cd66666b132c7aaab7fffa9ffedcfa50ffd79fddddeb7ffcbfefb5dd99feecbfbbbbc6f9997fdf6b3333f9997ffc0365d54055fffaaaaa3fd7ffffffffffffff7daeeeeff775f
  | 2, 13 => 0xffccfffdddb77fffbbbbaffffe141520000180048c143c00a183bbbbffffffdd7dfffffebfffffff07fffaf9abffff5f5c7ffffcccce32cccb30f359999acccb5ffff201555d57fffffffeaaba0000000000000412888880445055557f47ffe00937ffff07ffe0
  | 2, 14 => 0xeeccf7accdb30f3f99bbaccff41e1f20600187890c003c60018fc7c49f7c3cf3e6e787877c3ceffffffffffffffffffffffffff0a0ad800f0c002461e1e00f0c00000dfeaaa2a8000000015545d57fd25ffebffff47fd57ffc0f802a800550154000aa00b80000
  | 2, 15 => 0x8888e20ccc800b3599988ccc919981c65898621e6b131319996bbb33fa3776887dfeeeeebfff47fffc805557557c8eeaafa200833301cd3130c70ca626243334aaaaa92ffe07ffffffd57ffebfc0000000000006d42a802154047d7d7fe7fffe1dbfffffe7fffc
  | 3, 0 => 0xc4c4632ccc330f319981accc359801c64888221e69111119996aaaaada003f0000b807f8003f07f807ffaaa8abfff555547ffff33001cd1110470ca222203334a1e0bb061e0078d8c3c1461e18fabaacc3abbc06dfffffe3577c198008000000186511110088a0
  | 3, 1 => 0xf5f56fffff3ffdb9f5e1ffaf3e00000000000012200001000022aaabfa3fff006dfffffa3fff4666660966459879accccd6625a0f0fd830f0c3c6c01e1430f006666630a66499e194cccca66297ffffffffffffffd7ff77fffafe64471966648879acccc46665a
  | 3, 2 => 0xccffefffffffcf35ddddfeeebffe01ffeaaa2adf6911111ddd7d555405c000ffb6400007c000fff807ffaaa8ab6d8404047571fff00fff555156f9088008eea3fff55ffffffaafffffffd1fffffc0009f141450e4e282823c3ce7ffffdbfff7ff7daeeeeff765f
  | 3, 3 => 0xfffffffffffffdb9f5f5ffaf3fc9c8df5ffe663ef3ffc35ffe6bbbbbfebfffcc3cd77776bbbad7ffff997777ddffffffffeeefaffccfffdddb7648111112aaa2ff9f9cfdf9f7e5e6bb3b3dd9d78cccc720ccd22c32999994ccd07ffffbf7f7ffd7daeeeeff675e
  | 3, 4 => 0xffeefffffff77fffffffaffffe0066000444912094cccca222833737acf3f2cf3fd67e66f3f2d8505480000600003000f000060c0f0230e0e380931c1c1cc0c31ddffff5ffff73effffffffffebc3c09f3c3cf0e4e787873c3ce088880280006786511112888a5
  | 3, 5 => 0xf0006fcff5143b79fea08fff382222dfeaaa3bc1000000b5545f3f3fecf3f3cf3ed67676f3b2d800037faaa8aa0000000055517aaaafe8fffc0126ffffe0fffc155556d001f80005c03fc001f83c001bf155450ede2aa823ffce767673d7e7d98f9efcfcd7e7da
  | 3, 6 => 0xf0f027ff0f3d7939e1e1cf0f3fddddfd1fffc41e6bbbbb5ddd23fc03ffd55455fffaaaaa3fffffe7e73f7e7df9f9efcfcf7e7def0fa27cf0ffc3939e1f5cf0f39eaaadfffea7ffff3fd43fffe7ffc03ffd55455fffaaaaa3ffff800037faaa8aa0000000055517
  | 3, 7 => 0xf5f527ff0f3ffdb9e1e1ff0f3e000019a22208a0944444066697fbfbffbffffcbcd77777bbbaf75757fc7fff80498eaeac7571800006ff55515504a22220bbb6e00000000000000000000000003fffe402aabaaffffffffd5574007f800555754000aaaab80000
  | 3, 8 => 0xffffffffffffe48155557aaa2e001e0001418500002828600003baabfebfff447dfffffa3fffd7f7f7ff7ffff9fbffffff7fffef0ff27cfaffeb939f5f5ff0f39ffff201555d57fffffffeaaba3baabccbbbb447dfffffa3777d666671966659879accccd6665a
  | 3, 9 => 0x6ff555155b7eaaaa8fffffe1fe4f9f5ffd7273ebebfe1e7111118cb310cc3c466006b320d7fffffffffffffe8ffaafffd1f11330052224ce080444450000bea00dfeaaa2afb7141411f5e7ffc03ffd55455fffaaaaa3ffffff807992220897da444446665a
  | 3, 10 => 0xeeeef7accff30f3599ddacceb5fffffffffffffffffffffffffffffffffffffffffffffffffffe67771966779879acceed6665affccfffdddb77fffbbbbafffffe1e04f9e1e787273c3c39e1e73fc03ffd55455fffaaaaa3ffff87856c187860a3630f0f007863
  | 3, 11 => 0xf0f06fcfff3c3b79ffe1cfff39ffff201555d57fffffffeaaba3ffffffffffffffffffffffffff77748055571079aeeeed22248cccc800888a20f359999a444919999d679b9669e6b333359d96ffc03ffd55455fffaaaaa3fffff87a93e7d79f5c9cfaf0ff879c
  | 3, 12 => 0xcccce32cccb30f119911acc835ffff201555d54902aaaae00003ffffffffffffffffffffffffffffffffffffffa44bababdd597fefeffefffff3f7fffffeffffc000000000000048c141400a18331138cb310cc3cd66226b332d00000000000004880000400008
  | 3, 13 => 0xf00027c505143938a0a08f0f38aaaa92ffe07ffffffd57ffebffbbbbfebfffcc7dfffffebfffd666640044451079accccd2224833331cd3334cf088646453230bdddde6599de61e7f33ff599bebfffffebfffeebed77777fbbad7fffc80555755ffffffffaaae8
  | 3, 14 => 0x1ffffffffffffdf6bbbbbfddd7c0001bfd55455000000002aa8be7e7f9967679c7fbcfcfde6e7aff00fff555157ffeaaaa8fffff55fffd1fffd524dffffeffff8002a8002aab0000055550000007fffe897757dd7c8eeaafe601a
  | 3, 15 => 0xccdde32cccbb8f359999fcccb5dddd201555c43effffff4aaba3ffffffffffffd32dddddeeedbe66671966659879accccd6665af0f527cf0f3eb939e1e1ff0f39bbbbd6fff97fffebff33fff97eeeeffb7fff33cbbffff97fff2e66673f6e6db879accccd7675e
  | 4, 0 => 0xf0fd830f0c3c6c61e1e30f0c7818046181860166b1313189960cccc734ccd33c32999994ccd2ffffffffffffffffffffffffffffffffffffffffd1ff55fffa3fffff6f9f5ffd7ffffffffebff002a800002b000000055000000557fff47fff54937ffffbfffe0
  | 4, 1 => 0x1b7eaaaa8555d1ffddffffffeeffffffff5fffffbbba40222b883cfe67fe91174227fa097757dc788eeaafe601acc00eff555154f3488888eeebe1e19b061a1068d8c343441e18c03fc002aabaa00055555c00000282a4182801e2400000185003
  | 4, 2 => 0xffffb78faffabfffffffff5ff1dc01ff4aaa221e6911111ddd695554050000fab6400007c000e7f807ffaaa8abfff555547ffff0000000000001b7eaaaa8555d1feabffffea7ffffffd57fffffeaaabffffff5549bffff83fffbf87837ffaf9ebc9cf0f0e7d79f
  | 4, 3 => 0xff00fff5551576eeaaaa0fffefffe1fffebe7adf6b93939ddd7d555525ffc0ffff5ff82fffc3fffffffd7fffddffffffffffffacccce32cccb30f359999acccb5ffffffffffffc902aaaaf5545c4554014000bb82000005c000287076c10786183230f0f107862
  | 4, 4 => 0xff00fff555157ffeaaaa8ffffe00004d000a0000000000001401111104b300cc3cd66226b312d7afab7ffff9fffe8ffa0fffd1feeaa900aaac01f7ffffe8555d1e1e04f9e1e7876ffd7d79ebff3fffedf3ebffabed77777f93ae22a2a49e7819e7e8cf00de781b
  | 4, 5 => 0x5555497ff03ffd91f401ffa03f55556d001f80000002a800140047fc016aabbb82055555c0002ffffecbffd7ff7daeeeeff725fffffffffffffefb5ddddfeeebfffffff5ffff77fffffffffffeb33fe002aabaa3cd77777d11242aaaa4bff81fffe8ff00fff81f
  | 4, 6 => 0xccffe32eeefb8f35ddddfcccb4220000a00008c1000000000016eaebfb3fff30c9bffff93fff20787ec00786143630f0f18786011110170001de080000050002fffffffffffffc902aaaaf5545faaabfe3fff406dfffffa3fffc000000000000082511110088a0
  | 4, 7 => 0xecece7accfb30f3d99f9accfb488aa825dc0771e23b803f9806bffff65ffebffffffffffffd7fffe67ffeeedbb7daccccd7775f0000000000001b7eaaaa8555d19999dffbbb6e9e6b33335ddd7c141400c0000f12000000c0001fffffffffffffa60bbaabddd17
  | 4, 8 => 0xfffffffffffff4cb77777bbb6e00004d000a000000000000140333778cbbb2ee3cd77667f332d007f800555754825bbbbb888a0ffff900aaaeab6efffff7555c19801dfeaaa2a9e6911111ddd7eaaaada003f0000a007d0003c07fffc80555755ffffffffaaae8
  | 4, 9 => 0xffff900aaaeaadb1d5d5f4041199ffc65dddf71e6bbbbbf9996bfc03ffd55455fffaaaaa3ffff800024182800a0000000005003ee44ffaff5331f7ffeabaffff5ffe16f9e1e787fffd7d79ebff3d401bfd55455ffe2aa823ffcfffffc80555755ffffffffaaae8
  | 4, 10 => 0xcccceb7ddcb74f359999aeecbfdddda25dd5e63effffff5babebc3c09f3c3cf0edffafaf3d7fe77777bd667f9879fccffd667fafafa900aaae83b7fffffc555d000aa0000005500000002e00003ffffffffffff92055555eaa8b800037faaa8aa0000000055517
  | 4, 11 => 0xccfce32ecebb0f35d9d9ecccb5ffffffffffffffffffffffffffd7d5bffffcfffee7f787ffbcf99190e6199a6182533332199a433331cd3334cf0c0664453320be1e64f9e5ef97273cbcbbe1e73fffedf3ebffafffffffffd7fe0000000000000dbf555542aae8
  | 4, 12 => 0xaaaafe8fffc0126ffffe0fffc1dc01e64888223efd55551bbbebffffffffffffb6455557eaa8ffffffffffffff240aaaabd5517f0f027cf0f3c393fe1ebcf0ff99999c65999663eff77775bbbebfffffffffffffffffffffffffffffffffffffffdefefefff7df
  | 4, 13 => 0xa0a0268f0f001939e1e08f0f118180c65898621263030319186bfffe402aabaaffffffffd557408888000000450400000280000aaaafe8fffc01b7ffffe8fffd000000000000024dd55540aab83baabfebfff443cd777723bbad7afab7ffff9ffffcfff0ffff9f
  | 4, 14 => 0xcccce32cccb30f359999acccb5ff99e65999665f6b333359996bbbbbfebfffcc7dfffffebfffd666677feeedba79accccd7775fcccce32cccb30f779b9bacdcf40000000000000000000000000323228c3232c02cd666663132c55557f47ffe00937ffff07ffe0
  | 4, 15 => 0xffffffffffffe48155557aaa2f7755fdbfff88e5dffffc1fff97fffffffffffffffffffffffffffffffffffffffffffffffffff000000000000104a22220111419801c64888221e69111119996bc3c1bffd7cf5e4e787873ebcfffffc80555755ffffffffaaae8
  | 5, 0 => 0xff00fff555157ffeaaaa8fffffdc01fd0aaa003efd55551fffa2eeeffa3fff22cbbffff97fff07faafffffa9fffffff55ffffff5555497ff03fffd1fe01fff03fffffe65dddf75f6bbbbbf99968cccc734ccd33c32999994ccd288888668888670400000291105
  | 5, 1 => 0xffffffffffffe48155557aaa2ffe016f8a0a287ffd55551ebff3ffffffffffff92055555eaa8b99998a6191a6586533332989a455550170003fed900001f0003fe1e04f9e1e787273c3c39e1e7337378cf332cf3ed66666f332dfffffffffffffffaffeeffff5f
  | 5, 2 => 0xffff900aaaeaafb5ddddf44490626219a66619e190ccc0a666143c3f60c3c30f1b187878c3c31aaaa80b8001ff6c80000f8001f000000000000002e00aa0005c1e0004f8a0a28727141411e1e73bb32402222887dfeeeee955747d7d7fe7fffe159aeeeee7775c
  | 5, 3 => 0x1938a0a0850510aaaadfffea7fffa3fc03fff47c000125d54055000000002a80bfff87fffaf9ebffff5f5e7fffffa00b7c505143b7eaaaa8f5ff99999c65999661e6b3333599968cc44734cc433c32998894ccd2aaaaa4bff81fffe8ff00fff81f
  | 5, 4 => 0xcccce32cccb30f3f99bbaccdf401fe001555d50002aaaae00003fffedf3ebffafffffffffd7fe000000b8000aa0000000000017cecef32cccf30f37999facccf5feabffffea7fdf6bb913fddd7c00000000000041288888044506666518646590698c8c8d60618
  | 5, 5 => 0xfffffffffffffffffffffffffe01fe001555d50002aaaae00001555405c000ffb6400007c000ffffffffffffffedcfafaffd79f00004830500142460a0a00f0c7ddddff5fffe63effffff5fffebbb83febd7cc47dffafae3fffd00000000000000000000000000
  | 5, 6 => 0xf0f027cf0f3c3939e1e1cf0f39e1c04f9e1e687273c3c31e1e73fd13fff754ddbe466006bba8ffefef7ffffdff7daeeecff775fff00900000002fb488888444901e1fb061e1878d8c3c3c61e18fffffffffffffffffffffffffffffffffffffff240aaaabd5517
  | 5, 7 => 0xfaaab7cfafd43b7ffffe8f5ff9d581ff1aba6036ff57571fffe3bbbb64bfebcc7dfffffebfd7d0787ec187861e2400a0a1850030000000000001b7eaaaa8555d1ffe16f9e1e787b73c3c39e1e72aaabfaffff0549bffff83fff188888028000670400000280005
  | 5, 8 => 0xffffb7cfaffebdb9f5f5ff0f395555ffffffaaa4dffffc1fffdc0001ba155400000000002aa80660071922208879a444446665aeeeeb78faff21f7fffffaf5ff1ffffe65dddf74902aaaaf1104bfffffffffffffef7f7f7ffbefa82813e7829e1c88f000e7851c
  | 5, 9 => 0x1b7eaaaa8555d1999fc659d9e71e6b3b3b799968000000000000000000000000019998e6999a6786533332999a533221cd3334470ca666603334b9999c6f9996e9e6b333359997f3332002222883cd666669112467677d967e7987bbcfcfd67e7a
  | 5, 10 => 0xfffffffffffffffffffffffffffe01ffeaaa2afb7141411f5e7d5554000000aab6400007c00047fffd987577d56d8eaeafe0618ffffffffffffe48155557aaa2e01fe001555d50002aaaae00003fff3ffff7efdbed76767bbbafffffc80555755ffffffffaaae8
  | 5, 11 => 0xf0f9000a0c286c61e1e3050c1555520001580005c03fc000b83ebebfa3fffa0edffffff3fff400000668888220000000011105fafaffcffffc200155554aaa29fff5fffffffaffffffff9fffffffffdfbfbffeffffffffff7ff7ffffffffffffedcfafaffd79f
  | 5, 12 => 0xffaaffffffd57ffffffe8fffffffe1fffebe7ac902828295545f33338cb332cc7dfeeeeeb777d7d787fe7af9e1dbff5f5e7fffcfff0ffff5f3d7db9e1e1cfaf3ffe01ffffea2afffffd551ffffffffffffffffff647d557fea8fffffff47fff55fffffffffffe8
  | 5, 13 => 0xa0a026800f00002801e0000f01ffe1fffebe7affffd7d79fffffffff65ffebffff47fd57ffc0fffffffe7ffff5ffffffffffffcff00fff555157fd0aa008ffa3ffffffffffffffffffffffffffffc03fa155400fffaaaaa3fff42aaa80b8001ff2400000b80017
  | 5, 14 => 0xffffffffffffffffffffffffffff99e65999667fff77775bbbebfffffa3fffaa92055555eaa807ffffffffffffb77ffffbffff7fffffffffffff6efffff7fffefffffffffffffffffffffffffffffffffffffffffffffffffffffefef7ffffdffffefffcffffdf
  | 5, 15 => 0xfff5ffffff3fffffffebffffffff99201111447fff77774aaba1540005c00055b64000020000fffaafffffa9fffffff55ffffffffff900aaaeabfd1ff55f55011ffffffffffffffffffffffffffd7d49f3ebcfaffe7ff87fd7ce7fd57fffffeabb77ffff07fff7
  | 6, 0 => 0xfffffffffffffff9fff5ffff3fffffffffffffffa3feabfff47fffffedfffbfffffffffffff7fffd57fffffeab240aaaa055517aa00b6800500002e00aa000fc1fffffffffffffb73ebebff5e7ffffffa3fffaaffffffffffff47af837ffaf9ebffcf5f0e7ff9f
  | 6, 1 => 0xf5f5000aaa2abff9ffe1f55511feab201540557ffffd57eaaba3fc03cc911044fffaaaaa3777d7feefffffedfffffffddfffffffffffe8fffeab6efffff7fffc1ffffffffffffffffffffffffffebebff3ffff0c9bffffd3fffa7ff8480505141ffff5f5e2aae8
  | 6, 2 => 0xffffd97ffafffffffffffff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffd7d7fe7fffe1c9cfafae7d79cff50ffff553d7fffeaabcfffffff55ffffffaafffffffd1fffffffff603febaaffffffffffd7400198001112440002222280000
  | 6, 3 => 0xffa0ffff5f157fffebea8ffffffffffffffffffffffffffffffffeabfa3fff00fffffffa3fff47ff87fffaf9ebffff5f5e7ffffff009000000024800000000001ffffffffffffe953ebeaff5e5fffffffffffffffffffffffffffd557fe7ffea1dbfffff47fffc
  | 6, 4 => 0x55550170003fed900001f0003febea92fff47ffff3ffc3ffea7ffffffffffffffffffffffffffffffffffffffffe8ffaafffd1fffffd97ffaffe48155557aa02fff55201555807ffffffd0aaba3ffffffffffffffffffffffffffffe7fffefdfbffffdfdf7ffff
  | 6, 5 => 0xffff914faafebfffffffff55f9f401ff8aaa2876fd55551ffff3fd57ffffd4ffff47f807ffe8fffaaecbff81fffffff55fffaffff55fffff53fe48154017aaa2f55556d001f80005c03fc001f83ffffffffffffdb07fd55ffe8ba82800a0001e14880000e0001c
  | 6, 6 => 0x141520c3c00f1b007800c3c01ffffffffffffffffffffffffffff55fffff53ffffffeabffffffffffffffffffffffffffffffffffff65ffebffffffffffffd7fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 822 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 822 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 822 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 822 then wireAt i else 0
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
  | 5 => 1
  | 6 => 184
  | 7 => 1119
  | 8 => 542
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x848f0522
  | 6, 0 => 0x645d1463632470f96301468f60b6ae8860a4aaf35bfeff395b3e08ee5aecfd9b595eac2656bd67515652992e55a41e6f54eb8b3951e198755191480d4db4dc5e4cfe34a34c6012a14bf14ed24b71dfa8490f17c147bbb5f447bac00645951373454e2c0b4458a086441696c24321d0af40a34ca63c3b33d63a522b143954cf4a34e98e9f34b7c60030de5e8b2e8fb8182a01b07d29176c2428951f912715a5eb2511db3e23fac34c23d0c4a522176e541f46b44b1e4349791e2d045a1dffcd751c9378fc1beb46b71714770815996ad7154817b40dec91560bfb55720b998d4b0a595e9706d80b2b06c0046705da0f7805c5db8a050ec96f0372e31102dc334d
  | 6, 1 => 0xbd2b406cbd1f2cddbc69401eb9fc9295b97b41f6b8e01d4db75b7e8bb5d8cad9b58f98e8b4c20deab47ec022b01bc9eeaf311aadacf59652aba40e28a93b089ba76bb016a7529c7da52f0c9aa1b7bf6ea19ff5a3a105f35a9e61f20f9e473bb29da5a1ca9cf9c68b9cf63f6e9bec60869a71bd949a195d86981e0229979b956396c5216b968010aa95ae41dc9547ed5b9536f82e950ae36092ec62f18fc7b5f78f69427f8a6ef25588c41c4b8766bd13825507ea8176ef8d7f8db4117c347a3979ee7400788ea735764e86c775a5dada74f661f9738a62527264370d71b5d691711539bd6fdf1ed46f0828046dc51f236c2a9f886aebf5e66591043d64cfb342
  | 6, 2 => 0xff0aa90bfddeb004fd307a53fc5e6085fc20b5edfb5b0af8fb410be3fb2d709bfa1bb99bf71ddaa4f6ad61fff6a89aa5f6284f9ff4744f9ef2cf9289f2906145f1ff58a8f0c7e03ff0aa62f9efd3bf56ef0d5e0cedd7a1c2ed69d8bfed6113afece22efbeb842473e8438673e7112ff9e6642b5fdfc0be1cdeb3187cde7b1f4dddb4c4c7dae8244edaab8f54da9ddbccda4d9d4ad8d18655d6eb0808d638b904d5eedacbd3ff745fd3a14279d229e645d204e39ed083f994cff15572cd735e91cc56b154ca961a2ec93cc506c87d71b7c8519a10c4392063c40e01fdc20fa230
  | 7, 0 => 0xca0f5270c7697f70c51f0e90c4aed7e0c3f7a660c3bfefa0c3670f10c0222b40b9cd77b0b802fe30b6f40850b4d23150b3b2a3a0b20270b0a9c659f0a6e173a098867910975d7d209380fd4085d631f085741900854c5ae083b5b85080d9ecc07f001d107de760e07a8ecb8079798d6078e7200077c0398076ca8b5074f5184073101d606ec477606e1b524062261d5061b55f705adbcb605809f570562d82e05154b0104f27c6e04c9cdcd04bc783904b3b9c50469870f04597f0c0430c5bf0414915903ccfee4039d8bc802f837d302dd72760285c8da027d3c05025be68501c1d4af01c0a2e701b36e5000fe0bba00ddacaa00b040de008c89e7005fcfe3
  | 7, 1 => 0x1ba3207c1b37b0251aa030a61a74c35919fa848c19f6988819a37236195e111b19574436193520121931313f188644d01848586617d0b1b817c643f817bf34b4175808f017115e691707ea2216db87d516d9da46160187df15e7beba153e33c3152a4a5f14e84c7414c20e4a14a557e0149d5878146ac20b13f7d32513f1825713ecef1313b004451316358c12f79db512e1a7ed1268610c124f981e12344f221234443f122445001221086011ed677b118e29a21184775f1105c6a510e7060f10b9f68f105286ac0fd0eae90fbb6baf0fb5dcca0facef040f3ad1d20e9bbe830dcbec5d0db22c3a0d757c760d69f8b30d3721ed0cff68d80cd582ae0cbe7aec
  | 7, 2 => 0x2a9d14172a81916a2a7f57d229ea602029d8b8d129bb323d296f7d68293d672c2899f5ac287f38ec28124cda27b71d74279a93582780561127658a05275e425426bde4b626921873268b58172650a4c826360693260f2fa5253a3e04252993fe2520698c24e08d7224b2ba81244a9f272431991823f4142323d66c0123c3d3e623aa150623a126b0237cdf75236221852233433e220049b521fd997521fc0c0b21e0260021d7fe3c21d7624f21a9affa20e5525020cdd00120bf63c92095c4822086e9f0202fec441f49f7551f28eb591e7eb14c1df713c21dd37b561d6063d91d5ce7251cd9d5571cadccc41c9b82401c76082a1c234b381bcfc3bf1bcad370
  | 7, 3 => 0x36e9b4de36b1bf2b362e5c24362166ce36109341360e644d35d2ac5935179ab534fe19b3348bc674347febe23416267d341521d833f4f10c33e5cd29338ca3333347b6d532dee432328d461d327d376f32607e9c3229cf8a320b3f6d31e7888831e4291431ddb2e431d5f72f31cb1f3230885a0730166e86300dcf042ffdb8462fce003c2fc206492f97392e2f2ce4cc2eae8b412e5e87332e51cea52e2c100c2e1821642e17c79a2dc2dfc42dc2b55f2d9f33e42d9ef2452d964cd22d8fa4172d3c4e342d2583f22cdd6e902cd3970b2cc7021e2c9af34c2c76e7bc2c25ca3b2be875e42bbc8b712ba14e5f2b986fc92b6264c42b45ab802aff62512acf5be0
  | 7, 4 => 0x47d0da8747227eea471f10cd470492d1468b8dc1460260f145f9c4884567e38b4543d72d44ea75fb44a9e418449cab7f4424224d4405252043c02be143bbe51b43b590c3438fa4824345d1d141e1cfe04195e45941802cd741642d71412b806d410163bd40f80d6b4088dc53407412774062af31405830e33fd82b493fa462ac3f565a033ea6761b3e9706b43e87bd2c3e06d4c33dda2b833da1925e3d7fd1de3d79f0be3d64600a3d459d153c7351063c3132a73c01a6cb3b7ba0d23b772aa23b708dfe3ac8ab9f3a7ddcbe3a6750383a13611739c351b339c157c739b58883399a680e3926d0fb39170b0e390a1faa37e6fc043798d1393757743e37235dc3
  | 7, 5 => 0x574f017357070c4f56d2ddef567627c1566cd1dc564a2530562a450e5627727b56156b0c5613d8ca55cf124055a56d0755a2406955601229551bf51d54e28a365476faa353f4d42853e2c52953d69f4a5347aaef52f635d451fe637951b27c0b519388af517586c751588a9150e5822850c727dd50bcc399508cb8124ff417044f8d054f4f794c924f3dc68f4f2eb7bd4f29e0d14f071e7b4e6f646e4deb8f024ddd2f934dcababa4d5727714cbfb1264c76b6584c350c634c22658c4be2eb4c4bc22b444bb054c54b49022a4af6c6034ad4bf8d4ac1297b4a47ad5a4a4638e34a3fadf2498803884982a83a48eba98648e27d6448d1af4748a074f047fac98d
  | 7, 6 => 0x66afd55566882cc0667c5d7c6608295f65cee4de65a07173655ad61764f452d764e7d4c564e1c78564a7e10a64551343640f4835640b0b2163e67dd563e0daa363902cd5637f1e3c630d969562f6364962ccf2c4625000bf6212ade96200f11861fab130612b9dd161109d0b6107235260f4b70060c7496560c68db660ad96c66026668c5fe2f2035fd8f5d75fc444005fbe7b1f5f58cc9f5ef28c9d5e5e75555d8b50955d81b6995d2738d75d2251fb5cbea7345c8581a55c35b7855be9bf4c5b5bdba75b56835f5ac5551e5aa9b1995a659f515991bd9f59775ad458ff5b2158e63e3958d2fcee58909817585f81d557896fd057836091577cac465756bf36
  | 7, 7 => 0x7843119678273e627791050e775bb929772dadb27684d747764ed881763e52c0759330d2758df98c756ed0747567283f74ae44da746f70fc744b2fc67347d38f72d5e80772ce94037265fc2772434cea722f1a6071b92228719afeef717cb6c0709007b3708d871c706e7105705096566f61bd9c6f14064c6def1a866dc9ac696d9071996d25bd346d1c5fc06cf6ca2c6cf2dada6cd6c8606caaddd26c951aa06c85ab036c73f33e6c3342826c15e9156bfb4b7e6bc734426ba5a53a6b71051d6af397156a7398016a40c5b76a31dc9469da8a6469cebe9e69840b4f6971b3f86889e073684275cb679e92206770f19467690736675bbe4b6754fd5866cbbb60
  | 7, 8 => 0x868e90528676cf7185966c7e857d0f57857a9b80854bebae85325e868530b54b84c8a231846c584a846045eb842f58ea842ce8478422344c841b593183ff06fb83d5cc5e83b5fb2483b3d1098320314982dc400582bdd06b82af60f1829bc4ac827fdacf81f9df8781f16497816145a28114bdd57f7740317f34ac6f7f16c98d7ed72b9e7e7c93037e36f1407e1a41d17e09bf007ddf8e827ddc08ac7d95f3627d89fc987d6c15fc7d3698b97d2b15527cf9946c7cd451587cbaebfd7c35fc257bfd909a7bd969347b849a017b694c667b6057077b3c6fc47aa4048c7a804b167a7d51517a7bde1f79f6d08479739b36796ca7a078ea442b78d1f4b4784cd028
  | 7, 9 => 0x91bbdcff9126458f9117501e90d4b8d690c31ddf90a7af9c9085ce4d9066cae39041c92b901edd428ff1716e8fe4f7088faa386b8f9cdb348f212ce38f15c2b78f0439188ef1d9fd8eec82708ed7b53c8e2cdb3d8e1e958b8e1bccad8dafcf868da4a5348da15e9c8d9f7cfb8d6196138d5a122c8d31ab898d03730c8cd57b3f8ca089dc8c6299ca8c5bedf68c19c0bc8bd1c24b8bc23f968b313f378abe55c88a6c67b38a543bd989ba255089aeb17089a8159289791292896d434e896c9c9e8955c375893e6377890870db88f3d1a288db1f0e882df26788252de288100a5d87e64047879cb8be878099b38735070086e56b8786d79ddc86c4cffe8698f625
  | 7, 10 => 0xa13bc272a11191f4a0efc996a0d8e4b1a04414b2a00816c69fdbda659fabd1cf9fa9bde39f9ed0dc9f55cc2d9f473ef19f22ad409ef5ef599ee8402f9e9ddfd89e937c8b9e57715f9dbfc3e49d94ea5e9d8adec59d693aad9d5db0269d3f32d69d1eedb49d09b6859cf576d99cb6c4159c797e4c9c542b6c9b69b2ca9abd2e659ab3a5e79a9a9c9d9a8f70539a63a1d99a5746929a53094c9a3f8c8b9a3a2cdd9a1f044199eba47299e8769b993fbe5398ede31198df513a98d1428798cd057098b731ef98a1d40c97b68f5e97acbdb19757991a9752cf4796563e0c960e62e595fbcd0f9560f37b949f996d9430861d940676a092fd1237928f3749927a8eef
  | 7, 11 => 0xb2547671b18dea06b17be717b14d27d4b12b8a76b061e6a8b03607c1b032b5edb01f7f16b01a02feafc067caaf95b2a8af18598aaf12edf9aec2a81dae42d19aada54cd5ad9f32c6ad222919aca1dc05ac928002ac52b293ac39bebeac0fcd90abf99103abb50135ab8d39dcab658904ab5b74a9ab53afa1ab51ddd3aafa63baaae116caaad8b033aac1d3c5aaa6637baa7b3ef3aa5ff9dca9cf8fa6a9c4022ca95aa311a9430d46a93de178a8bfd6b0a89574a1a86b7947a84c7657a7a52599a70ff54ba616e4bfa6076445a5fc1a78a5b70c88a5b5c75aa56db6dba5475634a4a9a228a454e127a408e3d7a3e7e7a7a2d128c4a2b7fc6fa20951b7a17cfcbd
  | 7, 12 => 0xc03e47a5c03691f8bff9f808bfee87bcbf9f569dbf9eb5febf6e1062bebb03bdbdb64b1ebd7b3ee4bd5007a4bd482c64bd3a3532bbdc97b0bbcb0e11bbacd4a2bb8d5eefbb8b5491bb33d263badec4f6baaa81e8ba841ad7ba4f1eabba389469ba286b0cb9a197a3b99d2edcb98de3f4b966b376b9012b50b8f1c043b89f86c5b89cf869b89c9b0fb8326cf4b82f4b4cb7ae08a2b7abe818b7a087e6b78e6097b777c4cfb7599c14b6b87180b6aefbcdb690892eb678c9cab6337197b6223002b5f12616b5d55140b5c738d6b5a4d64fb5a40fa5b5a174f8b55c4863b4dfba77b4c678f3b4638db7b3fbdbf9b398956eb38c1e98b34acaf8b2de4f3db2a1d77e
  | 7, 13 => 0xd2ca58bcd1f036bad1b7081dd16c9a71d120e6c4d0ddf4f4cfd87c68cfa4cb5dcf1008b0ce229952ce1c219ecdd866edcdd53e1bcdd1fc9ccdb430fbcd97494dcd88a925cd221a8cccf611f9ccf54431cbc0b069cb89f6b2cb5a5184cb503a95cad3b8f0ca82e4d1ca6087f4c952a32ec8a1fef6c8844109c8755623c871f6cbc8677298c6b66a53c660c04bc65511a7c639282cc62dc337c5f95e5cc5c05a0ac579d2b2c5602b4ec506b13dc4d7cbf0c4b81831c47e605ac46b04dbc463f80ac45af3f8c4484cb1c439c78cc40f2df1c403ad38c3b5201bc26c7280c24e5a2fc1e6d52bc1c84de9c19d0f9bc1816788c16ce0f6c11c134cc0db97f3c07bc497
  | 7, 14 => 0xdecd7d82debbf3e3de83f0e0de6f68a2de13fccdddac1979dd8c6fafdd8a017bdd7de9dadd7500a9dd1950dedd0386cadca5f28adc8ee90edc8733d7dc53b523dc48edbadc3ecb7bdc2f9540dc1e7956dc16dd87dbdf2e83dbb82133db89aee9db8828b0db6ae912db57c61adb4e918ddb17a115db126aabdafe5c63daf1cd85dad63e3adac79d07dac1a11dda9b2f8cda7d8061da706628da69977dda208f12d9245769d8c49050d82c5dfdd7fbababd7eff94dd7c9d0fdd7a28d68d7547389d74fbb92d739dc77d7377236d72c570dd6fc854ad6cee20ad66d17e9d5dce761d5bb12bad5411c2fd53a5323d4faffb6d4a41cafd4a27a0dd409145fd3e96be5
  | 7, 15 => 0xee232b98ed7f06a7ed3c9defed10be9eec84cd3debe9a055ebbf6fd7eb81f638eb7388ebeb693e5beb5b6847eb31f22aead7139aeab87239eab6c049eaa74662ea86bbdde9f3e171e973ebefe9615dc4e892bc86e888e5d8e857d366e835be74e7da129de772088ce70d4d6fe604c103e5fdd998e5eb0704e5cf861ae5ba54d6e5665bbee55f3bdfe54a75b3e51bf545e500e72fe4cb9d88e4c54533e4b06ecde49709d2e453c108e42b15fce426e8e3e406020be3d1af63e316bd54e2d72b5fe2646d41e24db8d6e24d3f82e2269ec9e2231d5ce1ed1569e182da1be154300ae13c4d92e123dac1e0316550e0277a65df9f8c10df5e8ecfdf1f8867dedfcd84
  | 7, 16 => 0xfb1d43cffaf72a31fa98be21fa82cad5fa77f12af9ff19d6f9fde3c6f9e8ef85f9bce6f2f9a492cff905cab7f8b10098f8230059f7c7322ff76ac41ff72cb833f72a3f4ff724aca4f719cb24f6e9a8adf6d24ef4f6af56e8f6819ca5f64e45d9f5aa601df5a8419df54c801ef53ae9b1f510cbeff4d944e9f4a87c20f473714bf406f4ecf3e928d1f3cf99bdf3977d39f31cbe89f312f003f2c921e4f29d48ebf23ccafbf22a66b7f1f919cef1e4bf45f19ea0e9f16413b5f1009c85f0f93e04f0efa983f0dd1ef9f0c94cbff0af8180f0806e1df06e3af4efc8a02fefb97255eefdf988eee682d4eee42dfdee9f484bee5db8d9ee5c41c7ee587d50ee4b3756
  | 7, 17 => 0xffef333fffd52eb8ffa51c9eff6babe3fefc7330fef5b678fed01455feb05e48fe9edf05fe9888c1fe7a9e70fe41f3a9fde618fefdde9c9bfdb3b671fd5a7d4ffd576461fd0dbf9cfcef2995fcd4e632fc29c4fafbc7885bfbc1fe0ffbb3eaeffb97cd91fb7b65c8fb762a92fb531aaefb48ea22fb3647f0fb28c0b0
  | 8, 0 => 0x1cb620801c4f9d401b5837d81b23c1681aea0a4d194af0fa1795e89716bebe4f165c071915d5932113753dcd12dcf80212859ef01203cd3d11f56dd81133706110fb98ac0fccaf800fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40ce9471e0c773f860c61d3620c0d30c80a7084620a39349c0a332f5109d68ccf09cffd8209b19a3508f35af2089092cb0833f08107db97c807c4f17b074f616d074f5184069910f8068a02260611f02b05dedabf0542e9eb053879fc04d9263804c063540449746d03b7b65302aad2c5025d084f02364b0c0149a9e5012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x3c82caf53c5a87423c1a0eb13b833cf43b7a38d33a93fdb63a5d6d8d3a4ff25939b588833958a0f338e13390378e462f375cae6736b8da2f36a4a3bc3674907335758c3a353ad8eb351a71ab34fa3e95346eef69343d60ba32f7a62632ebe77731f62cad31cd2cc231caa44b31a908833157935130290db42efd20052eaf12402e4d59812e1d54c32dbc729b2d8692982d616a342c1b908a2c15bd4a2b6edaf12aa02e0c2a709c1529c1469029bd37e2298a64c92946da2728775138281f5435264ef7d7254a64ef24ebbc022406283b23c8f7f123771c992337f35b22e9472922a83ace227957f720fe59dd1f3737ef1f233dd11e6c691a1dedaf2f1cca1443
  | 8, 2 => 0x5b642e405ab1743c5aa50f235a718fc259e10fc758d9d417586cdc5d582c6ced57071c3856f6dacc5628883b55ca6f1f54e7127f54acda40547a381d53a138d552d9dbb35169f3c25146eedb4fd5168d4ea4dd984ddd2f934d654bd94d625a1e4b8bd0864b68370a498803884979bcf2493fdda948729a87475dbbe84732c7a146710d20465f838145f21165455186bb4518904744fac76444bce07c44474d2343ef3faf43baff444319324343007ac442a96605429c681a426ce24241ce8a674127055141063c8740fbaa51404f1c0b403c12c63ff68f7c3f2081f13ef803273e95daab3dd5d1c13d79f0be3d5b38783d4653de3d421e443cecc7523caadeff
  | 8, 3 => 0x73d84285735d925172973ea3722f1a6071df6540716e180b70c409cc706ee5426ff842d26fe334a96fdeeb236ecbe70b6db13d6a6d9071996ce1db266c3b3fd86be756ea6bdfc9916aa615616a49ed7c6a43e06669dfb6346992b6f7696c7d4d687be4eb686b79bd67fd978d67226952670c27f96673a3f3661c891c65b7cff065a9e554658d4dec657e3cb1653f837664fe0ced64bf703964551b2863e0daa36379968f632cf89862fdb38362df2e22628e8b8f61ef8f4561ea5a3f61acaf40615fcb716123ef47611f4c95610435b360e2837260800df6606bdc575faa0f485f0aed525f0070025efc72495e6fdd7c5dfdfb1f5d9313835c4f4d0e5c096928
  | 8, 4 => 0x93676f2d92e93b1e92271bc39222e770913f15cc90bdf7528f07ff298ed83cbc8e6174548dbd45de8dbb17a38d6196138d4cfa1f8cac0e998c564a1f8bbd1c568b44b64e8a1e349e896c9c9e87eccaff87d44ae6879cb8be878bfb7786ca8c4985618e778533b15685096e75848e7339847d64f5847427a684515c6283f51b8583a7510f838f117382d244e08245fc6c81a96b4a8166b812813494a08065600a7fd0a08c7f3218677e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c3137c5139427ba151157b9511f57b42f7367b0689127a73dcc577cb5356775fe21d769239d875835276757c98e97506df3b74c2d76b74b531aa741b9d7c73f5bfea
  | 8, 5 => 0xb6074455b5f3d32ab4bc9425b3f98d29b359fd8cb2f317fab29d1a79b1c03c6db074c118afb0ccd5af18598aaec60e88ae13f666ada2c284ad5b52d7ad2b887facd12ef0ac905a35ac03c689ab8343f3ab74272cab658904ab24231eaa57ed2baa179779a85be6eea854886da8249728a7d6ccb2a7b6a8d1a787170ba6c36e48a641cd3da595d4a4a58c2264a54897d8a445f1fca4219285a390573ea31aba40a11191f4a02f27be9f796eda9f665d639ed6f20d9ea809f79e937c8b9e6b37349e2ebeaa9d88b8ae9c2db8489c0081ff9a6fb1559980045f99601a5b988a940b96d0746a95f6170295cf9faa95a5e4029575775e9510fdda94964da393ed392e
  | 8, 6 => 0xcf3c511ccf2bfc21ce88a557cd2c68a3cd221a8ccd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbf453a8cbc2a3a1cb4cccc0caff024acaea6e3dcad798a1cacc134fc9eba3e0c8d4d1d4c7b2b977c6ff1725c6961c3bc666052ec5d12534c5b466f5c439c78cc401c7bcc3c94e1ec319c056c28895cfc2838668c23db30dc1c961a3c1a17268bffa6377bf932072bf5373f7bf203be4bf043721bee9bc69beaa9bedbe46a967be447e4cbe137c31bd803bb0bca839f7bc493651bc1bf5eebbec2fc5bbe65413bb8c1028bb73ec4ebb57e24fbb3c7291bac7e909ba304ae5b91bb9acb91526ddb8d96746b89f86c5b883a0bab87c35b6b873dd03b68da774
  | 8, 7 => 0xf284aa95f2721ab8f1714c2bf110d2ecf0fd7c3cf0cb414aefced22eedd61869ed407379ecdca221ebbf6fd7eb937f53eada512aea52f08fe9c11186e9b49d18e98d012ee90c618ae7484ecae6c5ad87e682d354e5b9d19ce4f1973be42de242e39c45fae2b31bb3e1daa23be1b418c1e18cd7c5e079795be052c65fe02ff8c6dfdc66f4dfb9ecf3df752a01df14aed6de745541ddcd5c28dd4e61d9dccf8335dbe4cf51db8df0b5dac79d07da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd6d774dfd58cc4afd5785759d4faffb6d3f402b4d3803890d3360f72d2ef6187d2cc32a8d292fa8ed12c9509d0a04b2cd037d80ccfe18f39
  | 8, 8 => 0xff4ee851ff42f187ff1600c5fdf36a02fbb07c3ffba4bd59fb97cd91fb7f6cb6fb443382fb10db2cfad91c3efa8ae9a3fa551912fa15893bf9cf5244f98822def9305a69f7965a78f76ac41ff6ba45b7f6b1a46cf65a6128f6288c93f4d53b27f4985f28f4063ffcf3f7ad9df3b5d1abf3481209f2d2750b
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x800000000000000000000000000000080000000c42024040000000000000008000000100000002000000000020081800000000000000000000000000000080000000000000020000000400000008000000000080206000000040000000000000000000000200000000000000080000000
  | 6, 1 => 0x2000000040000000000000000000000200000000002008180040103000000000000000000000000000000000080206000000000000000000000000000000200000004000000000000000000000000000000000000000000000000000000000000040000000000000010000000059200808000000016480202
  | 6, 2 => 0x1000000000010040f108090100000000000000000000000000000008000000100008206000000000000000000000000000000200000000000000000000000000802060000000000000000000000000000002000000000000000000000000000820600000000000000080000000
  | 6, 3 => 0x20000000000000008000000000000000000000000000000000000000000000000000000000000000000001000000020010040c0000000000041030000000000000000000000080000000000000000000000000000000000000000000002000000000002081800000002c90040400000004000000000000000
  | 6, 4 => 0x2592008080000000000000010000000059200808000000000000000001002040000000000000000000000100000000000000000000000000000000000000188404808b24010100000002000000020000000000000000000000000000002000000000020081800041030000000000000004000000000000000
  | 6, 5 => 0x200000004000000000000001000000000000000000000000000000000000000000000000020081800000000010020400000000000a0810000000100000000000000000000000000000000000000000000004000000000000001
  | 7, 0 => 0x4000000040000001800000030008020600000000000000080000001000a820400000008000000000000002000000000000000800000008004110200000000003004080000000000000030000000000000000000000180000000000000000000000c0000000000000020000000400000000000000000000000
  | 7, 1 => 0x2000000000000000800000010000000000300408000508100000000000000040000000c0000000000000000018020400000008000000000016102000242040000000400090810000000300004204003004080000000000000020002c204000000000000000800000000018020400018408000000080000002
  | 7, 2 => 0x8002a081000000020002820400000008000000180000002000000000000000400000010000000000000002000000040000000800000012c9004040000000c000000100000000000000060000000000000010000000000000002000000080000000000000010001c20400000000000000080000002
  | 7, 3 => 0xa820400000008000000080000000000000020000000c00000008000000100000006000184080000000800c01020000000000028408000000000000000000000000000000400020818000000100000000000000040000001800000010000000600000000000b08100000003000000000000000c000000000002102
  | 7, 4 => 0x60000000000000000000000200000002000000080000000800161020002c2040000000000000000000000000000004000000080000000800000010000000600000000000000000000000000000000015040800000010000000100000004000000000000000000000000000000200000004000000000000003
  | 7, 5 => 0x142040000000c000108100000002000000000010040c000a081000000020000000000000000000000080000000001002040000000c0000001000000000000420400404408000000080000001000000020000000800400810000000000000000000000000000000000041030000000000000004000000000000002
  | 7, 6 => 0x4000000000002102000000060002840800000010000210200000002000000000000000000000020000000200000004000b081000000030000000000000000000000080000003001002040015040800000008000000000024204000000000000001800000010002c20400008408000000180000000
  | 7, 7 => 0x4000000000000000800000000000000200000004000000080000002000000000030040800070810000000000000000000000040000001000000030000000400000000000000080000000000000000000000800050810000000000000004000184080000000800000000000000200000000000000080000001
  | 7, 8 => 0x142040000000c0000000800000000000000000000000000908100000002000000040000000400000000005410200000002000000000000001000021020000000000000000000000000014102000000040000000400000010000000200000004000000080000000800000010000000000038408000000100000001
  | 7, 9 => 0x2c20400008408000000000006102000000020001040c00000000000000100082204000584080040081000000020002c2040000000c000000000000002002022040001040c0000001800141020000000000000004000000000000002000a820400000000000b081000041030002c20400000004000000180000000
  | 7, 10 => 0x282040000000000070810000a102000000000001040c000000080000003000000040000000800000000000e1020000000400000004000000000000000000000000000000c000000180000001000142040002840b10809010000000200028204000000080003081000161020000000200058408002a08100000000
  | 7, 11 => 0x100000001000282040004840800000010000000100000000000184080000000000000000000000000000000000b081000000000000000600000008000000180006102000000000000000000000000000000000000000000284080000000800000000000000200000000000000000000000
  | 7, 12 => 0x40000000800000020018020400000008000000000000002000000000000000c00000010000000000000002000000040000001000000030001420400000000000000100000000000000060003840800000000000000200000000000000040000000000000030000000200000004000108100000000
  | 7, 13 => 0x1c20400000000000000000000001000000040000000400000018001610200000000000000000000000800000000000000600000000000000000000002000000000010040c000000100000000000000040000000000000008000000000000000000000000003081000000000000c20400058408000000080000000
  | 7, 14 => 0x4000000000000000800000020000000600000008000308100000001000000040000000400000000000000100000000000000040000001800121020000000000000000000000000080102000802060000000c0000000000c01020000000400000000000000080000000001802040000000400000008000e102
  | 7, 15 => 0x2420400000000000000180000000000000020000000c000000000016102000000020000000c000000180000001000000020000000c0000001800000000000000000000000000708100000001000000040000000000000008000000200000006000584080000000000000010000000600000000000908100000001
  | 7, 16 => 0x4000000000000000800000020000000000000008000000000000000000802060000000400000010000000000000006000284080000000000000000000000200000004006008100000000000000000000000800000000001210200000000000000000000000000000010000000600000000000000000000001
  | 7, 17 => 0x14204000000040001081000121020000000600000000000708100000001002022040000000400000010000000000000000000000080000000800061020000000000000000000000180000000000000000000000000010810000000000000000000000080000000000000030000000400018408000000000000000
  | 7, 18 => 0x1c20400008408000000000000000001802040000000000000018000000100000004000000000007081000000020000000400000000000000000000002000000040000000800000008000e10200000006000000080000000800000000000c204000000080000001000000000000000200000000000000180000003
  | 7, 19 => 0x2000000080009081000000000000000400000000000000100000000000142040000000000050810000000100000004000000000000000800000000000000000000000000000100000000000000040040440800000000000000000180204000384080000000800000020010020400000000000000000000002
  | 7, 20 => 0x484080000001000000000000000000000000000000080000002000000020003840800000010000000000000006000000040000000000000000000000000000008006008100000002000000020002840800208810000000000000002002004080000000800061020000000400000000000000080080102
  | 7, 21 => 0x800000018000000000028204000000040000000800000000000000200000000002a08100000003000000000000000000000010000000000000004000000040000001800000000018020400000008000a081000000020001420400000000002a081000000000000000200058408000000080000000
  | 7, 22 => 0x8000a08100000000000000000000000800000018000e10200000000000000000000000800000000010020400048408000000000012102000000020000000c000b081000000010002c2040000000400000010000000000000000000000040003081000801020000000200000004000000080000003
  | 7, 23 => 0x4000000000000000000000020000000200000004000308100000001000000000000000400000008000000000000004000000080001081000000000000000000300408000a0810000000100000004000484080000000800000000000000200000000000000180000002000000000000000c000908100000001
  | 7, 24 => 0x24204000484080000001800000010000000000000004000000100000003000000060000000800000018000000100000002000384080060081000000000001c2040010040c00000000000000300000000000000000000000000801020000000600000000000000000000000000000040000000800090810000a102
  | 7, 25 => 0x60000000800000018000000000000004000000080000000000000010000000400000000000000080000000000000000000000000000000000000200000000000000040000000000c0102000000020030040800000008000000000000000000000040000001000000020000000000000004000000180000002
  | 7, 26 => 0x2c204000000000000000000000000000000200000008000000080000003000000000000000400000008000000200100204001504080000000800000000001420400048408000000100000001000000020000000c000000080000003000000000000000c0000000800000020000000200000000000000000002102
  | 7, 27 => 0x2000000000000000800c0102000802060000000400000000000000100000002000000040020081800c010200000006000000000000001000000000000000200000008000000100000001000000040000000000600810000000200000000000000080020881000000010000000000000004000908100000000
  | 7, 28 => 0x8000000000000003000000060000000c000000000016102000042040000000c0060081000000010000000000000008000000080000000000000020000000c000000000000002000000000000000c00000000000000000000002000000000000000000000020000000000048408000000000000003
  | 7, 29 => 0x800000010000000000000000000000000000001000000000000840800000000000a10200000006000000000000000800000010000000000000008000000000000002000000060000000000000000000000200000002000000040000001800000020000000600000008000000080000000
  | 7, 30 => 0x1802040000000c0060081000061020000000000018408000000080000001000000020000000c00030810004110200000000000000080000000000000010018020400000000000000100000001000000000015040800000010000a10200000004000384080000000000000030000000000000000000000180000001
  | 7, 31 => 0x4000000080000003000000060000000000000010000000300000000000000000000001000000000001c204000000000000000800000010001c20400000000000000000000001000000060000000800000018000000200000000000000000020881000000000000000000000004000000080000001
  | 7, 32 => 0x4000000040000001000801020000000000000004000b0810000000000180204000284080000000800000010018020400000000006008100016102000000040005840800010810000a102000000000000000c00000000001410200000002000000040000000800000030000000400000004000000180002102
  | 7, 33 => 0x42040000000c002a081000161020000000200000004000000100000000000000000000000000000008000e10200000000000000040000001000000000000000400000000000b08100000000000000020000000c00000008000000100000000000000040000000000000000000000000000000000508100000002
  | 7, 34 => 0x40009081000000020000000400028408000000100000000000000020000000400000008001410200000006000000080000001000000000000420400000004000000100000002000000040000000000000000000000000000002000000080000000800000020000000200000008000000100000002
  | 8, 0 => 0x80000000000000020000000000000000000000080000002000000000000000800070810000a1020000000400000004000000180000002000000000000000400000008000000100004204000000080000000000000010000000200000008000000100006102
  | 8, 1 => 0x200058408000000080000001000000040000000c000000000000002000000020000000800000010000000200000006000000040000000000000030000000600000000000000100000000000000040000000800000010000e10200000000000000040000001000000000000000200000004000b08100000002
  | 8, 2 => 0x40000000c0000001000000020000000000000008000000000000003000000040004840800070810000000000000004000000040000000000000020000000000048408000000100006102000000060000000400000000000000300000002000000040000000000000020000000600000008000000080000002
  | 8, 3 => 0x6000000080000001800000000000000200018408000000080000003000000040000000c00000000000000300000004000000000000001000000020000000400000008000000100000002000000020000000c0000001000000020000000000000008000000180000000000000060000000c000000000000003
  | 8, 4 => 0x100000001000000040000000400000010000000100000000000000080000001000000030000000400300408000000000000000000000000000000800000008000e102001802040000000c0000000000000020000000200000008000000100000001000000000000000c000000000000002
  | 8, 5 => 0xc2040000000c000000180000002000000000000000c0000001000000020000000000000004000000180000002000000000000000c000508100000002000000060000000400070810000000300000002000000080000001800000030000c204000000000000001000000020000000000048408000000080000000
  | 8, 6 => 0x60000840800000018000000200000004000000000000000000000020000000400008408000000100000002000000040000000c0000000000000020000000600000004000708100000000000000040000000800000010000000100000004000484080000001000000000000000600000008000000100000000
  | 8, 7 => 0x4000000000000000000000020018020400000000000000100000000000242040000000400000010000000100000000000000080000001800000010000000000000004000000100000002000000000020040800000008000a10200000004000000040000000800000030001420400000008000000180000001
  | 8, 8 => 0x6000000000000000800000030000000600000000000000180000002000242040005840800000010000000300000004000000080000000000161020000000000000004000000100000002000000040000000c00000010000000300000000000000080000000800000030002820400000000000000000000000
  | 8, 9 => 0x800000008000000200000000000084080000000800000000000000400000008000000000000002000000040000000c0000001000000020000000000000004000000100000001000000060000000800000000000000200000006003004080000000800000010000000400000008000000100000000
  | 8, 10 => 0x2000000040000001000000030000000600000004000000000000002000000040000000c000000000000001000000020000000000000010000000100000004000000000000000000000010000000600000008000000080000001000000040000000c0000001000000000000000600000008000000000000000
  | 8, 11 => 0x4000000100000002000000060000000800000000000000200000000000000000000001000000020000000200000008000000100000002000000020000000400050810000000300000006000000080000000000000010000000000300408000b081000021020000000400000004000000080000001
  | 8, 12 => 0x2c2040003840800000008000000300000002000000080000000800c0102000000040001840800000008000000200000000000000080000000800000000000000600018408002088100000003000000000000000c000000180000001000000000000000c0000001800000020000000400000000000000080000001
  | 8, 13 => 0x2000284080000001800000020000000400000000000000100000002000000020000000000000000000000200004204000000080000000800000020000000400000004000000100000000000000000000000800000008000000100000004000000080007081000000010000000400000000000000100000000
  | 8, 14 => 0x60030040800000010000000100000004000000080000000000000020000000400000008000000100006102000000040000000800000000000000100000004000000080000000000000020000000600000008000000000000000000000040000000800000000000000200000000000000040000001000c0102
  | 8, 15 => 0x400000008000000080000002000000020000000400000008000000200000000000000080000001000000030000000000000008000000080000003000000060000000c0000000000000020000000000028408000b0810000000200000006000484080001081000000030000000400000004000908100000003
  | 8, 16 => 0x30000000200000000000000000000002000000040005840800000010010110200000000000000000000001800000030000000000000000000000180054102000000040000000c00050810000000300000004000000080000000800000020000000400000008000000000002102
  | 9, 0 => 0x80000001000000020000000400000008000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 588 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 1991 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1984 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1991 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976)))))) (range_split (range_split (range_split (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344))) (range_split (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408)) (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472))))) (range_split (range_split (range_split (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600))) (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)) (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)))) (range_split (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)) (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)))))))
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
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1027 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 1024 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1027 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496))))) (range_split (range_split (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624))) (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752)))) (range_split (range_split (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))) (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944)) (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024)))))))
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

def target (x : Fin 7 → Bool) : Bool := (340204481278690205510814432087391600640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110665__k11_aux

theorem PEqualNP.Outside.V_meta_110665__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481278690205510814432087391600640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204481278690205510814432087391600640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110665__k11_aux.upper, PEqualNP.Outside.V_meta_110665__k11_aux.lower⟩
