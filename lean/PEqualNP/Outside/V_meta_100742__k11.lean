import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100742__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffff00ff00cc00cc0000000000ffffffffff00ff00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000aaaa000000000000ffffffffaaaa0000aaaa000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffff00ff00cc88cc8800000000ffffffffff00ff00cc88cc8800000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffaaaa0000aaaa888800000000ffffffffaaaa0000aaaa888800000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffffafa0000fafa0000f0f00000fffffffffafa0000fafa0000f0f00000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaff00aaaa000000000000ffffffffffaaff00aaaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfefacc88f0f00000fefacc88f0f00000fefacc88f0f00000fefacc88f0f00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffafa0000fafa8888f0f00000fffffffffafa0000fafa8888f0f00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffaaff00eeaacc8800000000ffffffffffaaff00eeaacc8800000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffaff00fafa0000f0f00000fffffffffffaff00fafa0000f0f00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0ff00fcf0cc00f0f00000fffffffffff0ff00fcf0cc00f0f00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffaff00fefacc88f0f00000fffffffffffaff00fefacc88f0f00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 72), (64, 96), (66, 74), (66, 98)]
def r1sG : List Nat := [8, 10, 10, 32, 34, 34, 40, 40, 64, 64, 66, 66]
def r2sG : List Nat := [72, 42, 74, 96, 42, 98, 42, 104, 72, 96, 74, 98]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611290308680, 72713966864480]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

namespace S_113
def pairsG : List (Nat × Nat) := [(17, 49), (17, 81), (32, 96), (33, 49), (33, 97), (48, 49), (48, 112), (64, 96), (65, 81), (65, 97), (80, 81), (80, 112)]
def r1sG : List Nat := [17, 17, 32, 33, 33, 48, 48, 64, 65, 65, 80, 80]
def r2sG : List Nat := [49, 81, 96, 49, 97, 49, 112, 96, 81, 97, 81, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [71610280259936]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe1bac34c
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x300000003000000030000000300008000800080008000800080008000b0003000000000003000300000000800000008000000080000000800030003000300030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000a0a00000a0a, 34, 35)] (by decide +kernel) (by decide +kernel) low_106

namespace S_115
def pairsG : List (Nat × Nat) := [(3, 35), (17, 49), (17, 81), (19, 51), (19, 83), (32, 96), (33, 35), (33, 49), (33, 97), (34, 35), (34, 98), (48, 49), (48, 112), (50, 51), (50, 114), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (80, 81), (80, 112), (82, 83), (82, 114)]
def r1sG : List Nat := [3, 17, 17, 19, 19, 32, 33, 33, 33, 34, 34, 48, 48, 50, 50, 64, 65, 65, 66, 67, 67, 80, 80, 82, 82]
def r2sG : List Nat := [35, 49, 81, 51, 83, 96, 35, 49, 97, 35, 98, 49, 112, 51, 114, 96, 81, 97, 98, 83, 99, 81, 112, 83, 114]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [90375025927008, 73749440323665, 73883408490531, 36366617486129, 90242399035473, 71610313941856]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xadb150ab
  | 5, 0 => 0xd568ac5aca06959dc3829f777969229261e3c05e54d47288354af91c
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000ca0000000a0000000a0000000a0000f000c000f000c000f000c000f000ca000a000a000a000a000a000a000af000f00000000000f000f00000000f0000000f0000000f0000000f0000a0008000a0008000a0008000a0008f000f000f000f0000000000000000
  | 0, 1 => 0x500050005000500050005000500050000f0000000f0000000f0000000f0000000000000000f000f000f000f00000000f000f00000000000f000ff000f000f000f000c000c000c000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x327c05374b05a32745274905328405374605352405
  | 6, 0, 0 => 0x327405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce330c800007bf8fc3e1b01df003ff0781e07830003fff8000
  | 0, 1 => 0x1e4fe200fc3f0801ffffff003fffe619
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce332caa4a27bfafdbebb2bdfab7ff5fa5e2797255bfffd534
  | 0, 1 => 0x144d4200b43b0800ab2d520029fff77d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x19bd338a
  | 5, 0 => 0xe7e1e5fedb51fd8eaab5ee833e6b0387
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300030003000300030, 16, 20)] (by decide +kernel) (by decide +kernel) low_113

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000300030003000300, 64, 72)] (by decide +kernel) (by decide +kernel) low_113

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 35), (4, 20), (5, 21), (6, 22), (7, 23), (7, 39), (10, 42), (11, 43), (12, 28), (13, 29), (14, 30), (14, 46), (15, 31), (15, 47), (16, 20), (17, 21), (17, 49), (18, 22), (19, 23), (19, 51), (24, 28), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (33, 35), (33, 49), (34, 35), (34, 42), (36, 52), (37, 39), (37, 53), (38, 39), (38, 46), (38, 54), (40, 42), (41, 43), (41, 57), (44, 46), (44, 60), (45, 47), (45, 61), (48, 49), (48, 52), (50, 51), (50, 54), (50, 58), (56, 57), (56, 58), (56, 60)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 10, 11, 12, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 24, 25, 25, 26, 26, 27, 27, 33, 33, 34, 34, 36, 37, 37, 38, 38, 38, 40, 41, 41, 44, 44, 45, 45, 48, 48, 50, 50, 50, 56, 56, 56]
def r2sG : List Nat := [35, 20, 21, 22, 23, 39, 42, 43, 28, 29, 30, 46, 31, 47, 20, 21, 49, 22, 23, 51, 28, 29, 57, 30, 58, 31, 59, 35, 49, 35, 42, 52, 39, 53, 39, 46, 54, 42, 43, 57, 46, 60, 47, 61, 49, 52, 51, 54, 58, 57, 58, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [41975658129955, 49594241324081]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000000ff00007ffc000e0fe007f03fc000f1f80003f3e1c01c678e3cf900cc31e6db2b5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd4928e1ffa9297ffd71ef0fe847f03fc08af1f82b6ff3e5c57d6f8e3cf925cc73e6db2b5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 35), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (17, 49), (17, 81), (19, 51), (19, 83), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 35), (33, 49), (33, 97), (34, 35), (34, 42), (34, 98), (40, 42), (40, 104), (41, 43), (41, 57), (41, 105), (48, 49), (48, 112), (50, 51), (50, 58), (50, 114), (56, 57), (56, 58), (56, 120), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 98), (67, 75), (67, 83), (67, 99), (80, 81), (80, 88), (80, 112), (82, 83), (82, 90), (82, 114)]
def r1sG : List Nat := [3, 8, 9, 10, 10, 11, 11, 17, 17, 19, 19, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 33, 34, 34, 34, 40, 40, 41, 41, 41, 48, 48, 50, 50, 50, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [35, 72, 73, 42, 74, 43, 75, 49, 81, 51, 83, 88, 57, 89, 58, 90, 59, 91, 96, 35, 49, 97, 35, 42, 98, 42, 104, 43, 57, 105, 49, 112, 51, 58, 114, 57, 58, 120, 72, 96, 73, 81, 97, 74, 98, 75, 83, 99, 81, 88, 112, 83, 90, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90272464265288, 55152617794083, 45197070262321, 73783934273617, 71644807308128, 73844214358088, 55092675889194]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 35
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf7859288
  | 6, 0 => 0xfa06ffd4f3ef82cadc97f02dd81dcbfeccdeb539c2e0e9d6bc9bb3cbbc3db538b71ac66cb12d60a59add00909662dc6190df352d8f156a9d8c6510fe8aa9288d7f14f5127df718777a82c59b7373bd037084fa386aafed865461bb3d4a5a376d435caf9d4172085a3cf7e42b2117cd651e4628e61a613ac915e7169a140d0c2b12f10acf0e99a4d60006692b
  | 7, 0 => 0xdaef8eb2da6193ead717d1f4cd1a0691c8bc1351b313b80ca097e2037dacd9be7d4e94aa60128e28569c0c2d418bafcc3f074be3344d2706249a578423b408a92020335518d2c19111d9147d04401c8f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0ff0f00000f0f00000f0f00000f0f0000f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00e0e0c0c0a0a00000e0e0c0c0a0a0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c5050505050505050505050505050505c0c0c0c000000000c0c0c0c000000003030303030303030303030303030303c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0ff0f0f0f000000000c0c0c0c00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a00000a0a00000a0a00000a0a0000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0f0f0f000f000f000f000f000f000000000000000000c0c0c0c0c0c0c0c30303030000000003030303000000000000000000000000303030303030303f0f0f0f0f0f0f0f0c0c0c0c000000000000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000000000000000000f0f0f0f0f0f00000f0f00000f0f0000
  | 0, 4 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x18324e1c061033c140061060c150061060c14c061060d204064440c905061060cd38061060ce30061060cf38061060cb04061833411c0618304c1c061832c11c061060ca04060c90481c061060c50406
  | 6, 0, 1 => 0x10304830064460c904760c90501c061060c96c061033c120066860c905961180c90406444183341644418304c610334140064440c9048610304c40061032572006106589040644418354164441833c16
  | 6, 0, 2 => 0x1833c11c0644418324e61033412006
  | 7, 0, 0 => 0x11f18324101da1060c904071060c95c101c01060c938061060c904065c418378904070060c9047019d1060c904071060cf24101d11060c90407004183341019c1060c9040700418304c018010324120061060c904701c01060cf0406
  | 7, 0, 1 => 0x84418324101c48060c904070111060c905801032414006
  | 8, 0, 0 => 0x1060c90406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00000ffffff003fc003ff80e3e01c070f19e40003ffffc00000000e0f80fe1f80000701c33780039c00e0ecdf97fffc000000000
  | 0, 1 => 0xffff1c070f19e7f18ffc7c4c81a00001c07000000707f8fe3c3986ffff1c070ffffc0000701c00000e3e01c070f19e40000000033780
  | 0, 2 => 0xffff00e0ecdf94000383e03f87e00001c070f19e400038fe3c00000000e3f8f0e61bfffc701c000000000fffffffffc0ffc03ffc007f
  | 0, 3 => 0xffffff000ffe038ff0739fbf7fd039cfffffcdf978f83fffffc679039c00e0ecdf97ffffffffc000000000000000003f003fc003ff80
  | 0, 4 => 0xfc00fffffffe03ff83fc1c3fff9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dad00000ab55bf423fd013ff80f3f2debfbf19e6494bffffd52a948a5e8fa0fe1fa9d21f5bdb77a9279c25e1ecdf97fffe4a526ad56
  | 0, 1 => 0xffffdebfbfbdff618f68784c81a82405c2f2508a4707e8f4343986efed5c2f2fbdfe494b7afed4229e3e05c2f2f19e49420950133780
  | 0, 2 => 0xffffb7f5feffdf6bdfebfa7f87e00004c2b2508a4404a8f434108000002140404203ffff7afefef7f00006d6b654aa40bdc02fec007f
  | 0, 3 => 0xffffffd4dfff5b9ff1f7bfbf7fdb7defffffddfb7cfcbfffffd6f9b7deb7f5fcdf97fffffffffffff92529294900003fd6bff537ff80
  | 0, 4 => 0xff5afffffffea7ffa3fdbdbfff9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
  | 6 => 44
  | 7 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb3c217ef9e28269f6469963eff3b36de9f1b767e6379869e54fdd67e0b922a1dead62f0dd4895a6d1a44cfacb1180a7c19369e0bad819c4b87db6e8b82792ccb28ae191b1f9aa30ae29c7698b6051ec8922bc2b84574ada7de1286577dead976dc929406380833c60d528e85ebc9a964819b5bd425eb76937abcd0536a03ed135aa72672c3c2ef52712f18a26ec440125f99cd31ff75add18b9e7a611341ce707b46f6b06d6224f05aa185c012ff42d
  | 7, 0 => 0xe388f41bce6c705ec8901368acf257f69c90aff190717f2f8dcd670d8048d79660d528e85f6186d85ae762a94e9cd5044b992bdd41e4e9c03a0d165439f6e67134901c9631d42deb2a4cf9df2748436a1a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x200003000021210100002000030a10100003000000000300003801030000100000000010210100003000030e1010000000002000030000000000000020000000000511010000300002c410106101
  | 6, 1 => 0x8010100002801010000200003511010000300001000000000200002
  | 7, 0 => 0x300002000000000200001000020000300000000010000300003000010000200001000000000100000000010000100001000010000100001000010000100003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 2 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 16, 20)] (by decide +kernel) (by decide +kernel) low_121

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 16, 20), (0x55550000555500005555000055550000, 4, 20)] (by decide +kernel) (by decide +kernel) low_106

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 35), (4, 20), (5, 21), (6, 22), (7, 23), (7, 39), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 20), (17, 21), (17, 49), (17, 81), (18, 22), (19, 23), (19, 51), (19, 83), (24, 28), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 35), (33, 49), (33, 97), (34, 35), (34, 42), (34, 98), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (40, 42), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 49), (48, 52), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (56, 57), (56, 58), (56, 60), (56, 120), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 17, 18, 19, 19, 19, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 33, 33, 34, 34, 34, 36, 36, 37, 37, 37, 38, 38, 38, 38, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 48, 48, 48, 50, 50, 50, 50, 56, 56, 56, 56, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 80, 82, 82, 82, 82]
def r2sG : List Nat := [35, 20, 21, 22, 23, 39, 72, 73, 42, 74, 43, 75, 28, 76, 29, 77, 30, 46, 78, 31, 47, 79, 20, 21, 49, 81, 22, 23, 51, 83, 28, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 35, 49, 97, 35, 42, 98, 52, 100, 39, 53, 101, 39, 46, 54, 102, 42, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 49, 52, 112, 51, 54, 58, 114, 57, 58, 60, 120, 72, 96, 73, 81, 97, 74, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 81, 84, 88, 112, 83, 86, 90, 114]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [78181546071121, 55152617794083, 77026583797832, 76059998505056, 55092926570545, 41847062405930, 49594241324081, 42087765598243, 49595183882289, 78259239411784, 90276860348497, 76059832363616, 55169494750257, 77129279152992, 78182047893585, 73843626953824, 90353682303072, 78259057404512, 41847063857194, 40987127335008, 55280979363936, 41842767373098, 73783883752520, 41941298915875, 78182050960465]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 27
  | 7 => 397
  | 8 => 396
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xe4508314e106c06fdf4548b4cec634a3c405e489c001035db1c02771ac69cf24a78386f094d89adf9169d3778cdb9e198b72df238301bbaa789afcba77c4adf2730f1948674b41985e0cd01e50eb7911406b17813789c9153701c3712fc858ac1e572e2b16f47c0e0138ac99
  | 7, 0 => 0x2a6230c029e3487529872c7128a985ec2891e9e22822d25f279fd18026bde4b6267a268c2604191425c807b924ea6bf724b2ba81226d897322324d6c21f063a02115402d20ae5540208cfc251f989a2d1f83d1e61efb0e661ed15e401df8bd821d1043301cadccc41c1b4f211b1bdf05197640ee17c27b88179f56e0175808f0174d7911165248d914e9bf2214a27132137d159a133976fa13093ac9122a50761066cc860f01e3c30ef334d10ed0b87e0e51954f0e41ea2f0d783e9d0d5877940cab9a5c0bf249cf0bd989630b9faaee0b37ca880a5779500a43a2c8098f4acd09717e6809380fd4090bc3260777873806fe4481056de29300e74636008cadbf
  | 7, 1 => 0x4bc468224b4d97c54afb74aa4a43093d496638ed494dc8ea493c1125492d7257491384b748eba98648471d1647d4fca9479b849847596af5466de16745553f8844a83e89446036eb4434ab20438943f4432c711e4234e40241ee1c4e4062af31405c40e340383abf401e74e23fb540213f9b94a03f61959f3ea0d5ee3e5784fc3e0eeced3da1925e3c2e3a9439b52a9d399419c339732b5038a299ca366f70bd3652973f35fecd0834c0a9803377f21a334667003315346133007504328181fc316ec9ce31400f6730e757482fce003c2fc6405a2f3605002ea2529b2df7d7e62d13142b2c2992942c09cb8b2b87e9732b4a4e572b39d87c2a9d14172a994cca
  | 7, 2 => 0x7746b30e75ab53c274ffc07c74be2b3473b3646573a4029a71bb686170dfdc7e70d40c7e70cca952708c04e06fd435046d71e4736cf2899a6b5c883c6af397156a8e92806a31dc9468428afc67c7435b67479495669225b266019701641ece3e63a10d956368653462fa3f296214d4955f4c0a025e6694185e0501665dc52a045d9d4a655d9a97c35d36b9835d1f060f5c9bc5635c6f06355bf9ce315bc1c96e5bb5aa935b5bdba75b21f82e5b0e71645a9addfb5a25d20559b96e77577cac4656f9ffcb55e5b37355cf12405466d701533d8a49530a146a52f406805283bea751f3d5ae513260145127d9684f69438b4e3532564d974eeb4cafc42b4c37c672
  | 7, 3 => 0xa6d67604a651fbc7a5b70c88a50c7fa5a3fbf24ea2d4b0bba2cdcad7a2a366f8a26a4718a1d88848a0c97d869fe910949ef5815a9d0baa739c7cc1539c5cfa4a9c53da979b7673659a9a9c9d9a8db0ae9a552cae99f0740999d39a8b9876011e9841accc97c0d07d97bfb08e97202e2096c38503965daa89961636ea945b61159331cd6c9248a4349113a2ba9110daea909417778fe80ac78ef38f198e0bc07a8d31ab8988b9864e88afa992878a31d4875cc5a786a5779886a47f5d8496e31e848f9194847892e483fc51d980b9fb4580b062337e9f91a07e1cc0b37da77efb7d0da3e17c716c6f7c0960437bc0ecc67b3f20127b205a2c7a180f4e786ac26e
  | 7, 4 => 0xcf007eb0ceb9c2d7ce4da72fcd274301cc88d239cb97b22dcb7526edcb214f4fcae227fcc94813a0c8a88f48c6d7d67cc68757acc61e73d1c537b917c4a1cf13c45af3f8c2f8a71bc2ad4645c2aadca5c1dcdf04c18604b2c11b9b0fc0c99b53c0a0095bc07bc497bf96f89dbf87f530bf7ad17dbf6b2baebeb14a20bda6d551bc1796e1bbc864ccbb34bab4bb144307baa00935b9b1511cb966b376b89a4bd5b7ae08a2b71603e4b665f7e0b6410378b5a3bbd3b574d8fab55bb435b530286ab4dfba77b2e2f42eb2de4f3db2c32d25b2754e97afd7ac95af9c5338ad3007c6acf5c393ace5c93aacbd1471ac65e7a8ac5bd2c7a9f31830a8f11202a871e4ff
  | 7, 5 => 0xf73aca35f5c7b933f522f397f4959a9af494a606f43e127df2f00546f2a5904bf1b5788fef784caeef237065edb1d2a7ecfb6a2aecfa02cbeb7388ebeb1eb0d8eab89a10ea267ae4e9d2a346e927ea22e8bdf12de8975068e7d97a98e72f4d8be5fe8281e5d3c32de592816be3d9d697e2ecde1be2a2270fe20e9720e1db59c8e08e32fbe02ea024df0681a5dedefa8adec6529ade63314bde50faa1dd455094dc9d7196dc40dd8fdc198727dbf29a21dbef145fdbe7d667dbb721d9db4abb3edb2d59deda208f12d8b711f5d74b9fccd71006a7d6e6c563d4a27a0dd46da0e1d4550fcad40d082cd3e17c61d27dc9bcd240b5b8d2306997d18c2538cfc95142
  | 7, 6 => 0xff797c13fc6db308fc5978d2fbc6e395fb626c70fae590ccfacff10dfaa06856f9deadd5f9b12052f9973a36f874c9fbf7a0f4e2
  | 8, 0 => 0x22643afd224ab55921fceae320e76f1520d44a152073dbac201c7a391f6c42e51f598dcd1f521a9e1e9031351d48f2521cf51ab41cca14431c4f9d401c4f95081b7a5e6c1afe2ed519adf7131935d7e519056fde18d249fc168f19c11526407d13e03d4013b9b29913b0aa691398ef5013741cbf12afea60127e084312034bf411aa665d10cf47f7100673930fd78a7a0fc3b1df0f6354fd0ea2ab780dcb36fc0dadfa5a0d7d6c860d3268a60c7be21b0c773f860bfe0a830b0609310ab35a530a6e173a0a39349c0a332f510a165c0409b19a35090539cd07c4f17b07778738072f7f9a0703f3cf039fa6b502c61e3b029f3d030207384501701e9d01203cb5
  | 8, 1 => 0x47aa8650479eb2bf4747e7a84729fcca467d24f3465f838144a1f912438943f4431145a44210a9cf41a5e6104129e34b404bf1993fa2db913f2f8ff33ea9d6383e70b6583d79f0be3c5a87423bef7fd43ac240543a4adc8f394fb8b43842a06a37839df336b8da2f36650291351f28e73517af4533c6600133af252d3380ffa7326090e2316461b030f8a76830ef0df92ecb0af82e8161812e4d59812dc2dfc42d9095e52d85324f2d3e919c2d0125432cb9b1a42c54b4db2b7606152b1fd4852adb030f2a709c152a6571862a4383fa2a23fcd82a134ad929cf964b28d33cda27b71d742788a41f2770017726bb18582629e4ba2603f20d254a64ef25050bbd
  | 8, 2 => 0x74a1af3c741e585273f2d57473d65445739aba4d7340ec5072f0848b71219ea570c409cc709f29e06ff842d26fe72bac6fbcfbd86def1a866d7021b16c3fb0cc6c2af9786990f2506921447667c38335670c27f966a00faf6633c4bb65a3f96a649c97a1632cf89862e4a82461c4ca0961437d3a60de9ed75f4c0a025f2c42f95ed814615ec4e5225e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965c2d37a15bc117205b4549cd5b0107145a718fc25a3189ca5a04d7e258afec955709eed655802c595554c4da54c439e752bb119b5184b1504f3dc68f4ef8d9b44ee79c974eca5aec4b9cd3284b7de2204974c04748c49ed04881287348729a8747fa03ff
  | 8, 3 => 0x9d74f3089c702a6a9a1ae87b99f3538199e605dd98a02c339856c76d971b78fa961097e3943c37c093ef512a924c0e4491890b86916cbbed90bdf7529016997d8fd5b8278fac9e2b8f76f72b8e446f9c8d8d8c8c8bf9ac1f8af104c389e55ab8878f7c00873a781286f6d09986b12f5d869920c38679d8ee866a8faf84554d61843c7a358379858d82912c5380f8674380bf2f2980761e00805cdfa18059a2527fd0a08c7f4e6f717f07cb617ee6df907eb1fcf27d6c23487c9d6db97c5139427c35fc257be06ce07b6994847b34b1e67b0689127a7d51517a4a86af79eac4a4799058d578bbf1df789c2ad67761408c7718055976f5200b75fbfdc075a33844
  | 8, 4 => 0xcb0bf4d2caff024ac8056c20c74fc98cc665ab70c57e8c6bc4fea445c4c3a943c3b68ee5c35c2706c1c961a3c1c7c6d9bca76cc7bc25a7b5bc234ea6ba5dd02cba0d321fb917cd8fb8a6039ab7bcff6cb6e1f9a3b6c6f64cb63c66bbb574d8fab3a73663b3294770b2f97e81b2840b19b270e6dfb1835a13b148f2b8afb0ccd5aedf1bd4aea6f46eae42d19aacf5c393ac857047ac03c689aba938e9aba72f48ab8dad2dab623f55ab5143c1ab31a285aaf8f363aaab0016a990779ba8cdcb30a854886da8249728a7d6ccb2a7b45779a7325707a707e295a6ca2c42a693bdeea6132c8fa5b90342a4dddfcfa22ad984a01ea3699f7083209e3da5289e2ebeaa
  | 8, 5 => 0xf5d284e5f5cfbdb3f52ca743f4e5aef1f4d26aa8f4a87c20f43e127df3f7ad9df3c280c9f2d2750bf29d48ebf284aa95f2301733f1585dc2f1551f9cf0c94cbfef7f5168ef602a22ee573222ee4e9137ed4cb68cec49cb77ec02065ce8975068e86b9dcae7b46f4be6dd75bfe6c9add1e6b6c017e5439b84e4f1973be4ee52bee3db6be9e267e2dce052c65fdffc3c88df7e4a35deea97d0de2301cddd2676c2dc3c4b8bdbed03a1db1f1e4fdb1011a3d8bf007fd7575791d70629ebd64c5e49d5f04245d56e1b5dd4faffb6d4a43cbbd4029aa7d134612bcf7e006acf2bfc21cee4c0d7cdfdc547cd75390ecd12eb77ccf611f9cb9ed109cb64243acb4cccc0
  | 8, 6 => 0xfe1aa226fcfd74c7fc959272fbd7cab9fb443382fa3b72c5f886cad6f8213c27f81e769cf7cc7253f7705476f6b1a46c
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47e0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd7be7163e7b9511f56aa61561586cdc5d4328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe419d93785158a5a4a13753dcd120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000aaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000ffffffff00000000ccccccccccccccccccccccccccccccccffff0000ffff00000000ffff0000ffffffffffff00000000eeeecccc00000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 2 => 0xcccc3333cccc3333cccc3333cccc3333eeaacc88eeaacc88eeaacc88eeaacc88ffffffffffffffffcccccccc00000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaa55555555aaaaaaaa55555555eeeeeeeeaaaaaaaacccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff0000000000
  | 0, 3 => 0xaaaaaaaa00000000aaaaaaaa00000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaff00ff00cc88cc88cc00cc00aaaaaaaaaaaaaaaaaaaaaaaa88888888ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffffffff00000000eeeeeeee00000000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 4 => 0xffffffff00000000aaaaaaaa00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00cccccccc33333333cccccccc3333333399999999999999999999999999999999cccccccccccccccc3333333333333333ffffffffaaaaaaaacccccccc88888888
  | 0, 5 => 0xffaaff00ffaaff00ffaaff00ffaaff00ffffffffff00ff00ffaaffaaff00ff00ffffffffffffffffcccccccccccccccc555555555555555555555555555555550000ffff0000ffff0000ffff0000ffffcccccccc00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffff
  | 0, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000cccccccc88888888cccccccc888888883333333333330000333333333333000033333333ffffffff33333333ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ccccccccffffffffccccccccffffffff33333333000000003333333300000000
  | 0, 7 => 0xff33ff33ff00ff00ff33ff33ff00ff00ff00ff00ff00ff00ee00ee00ee00ee00cccccccceeeeeeeecccccccceeeeeeee0000000000000000ffffffffffffffff0000000000000000ccccccccccccccccffffffffffffffffccccccccffffffffccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 0, 8 => 0xffffffff000000003333333300000000ff00ff00ff00ff00cc00cc0000000000cccccccccccccccccccccccc00000000ffffffffffffffffffffffff00000000cc00cc00ff00ff00cc00cc00ff00ff00ffffffffffffffff333333333333333300000000000000003333333333333333ffffffffffffffffcc88cc88cc88cc88
  | 0, 9 => 0x55554444555544445555444455554444ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000f0f0fffff0f0fffff0f0fffff0f0ffff33333333333333333333333333333333
  | 0, 10 => 0xaaaa8888aaaa0000aaaa8888aaaa0000ccccccccddddddddccccccccddddddddcccccccccccc0000cccccccccccc0000eeeeeeeeeeeeeeeeccccccccccccccccffffffffccccccccffffffffccccccccffaaffaaff00ff00ffaaffaaff00ff00cc88cc88cc00cc00cc88cc88cc00cc00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 11 => 0xffffffffffffffffffffccccffffccccffff0000ffff0000cccc0000cccc0000cccccccccc00cc00cccccccccc00cc00ff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000011111111111111111111111111111111ffffffffffff0000ffff0000ffff0000
  | 0, 12 => 0xffffccccffffccccffffccccffffccccffffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaa11111111111111113333333333333333ffffcccc00000000cccccccc00000000ffffffffffffffffcccccccc88888888ffffffffffffffffeeeecccceeeeccccffffffffffffffffffffffffcccccccc
  | 0, 13 => 0xffff000000000000ffff00000000000000000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffcccccccccccccccccccccccceeeecccceeeecccceeeecccceeeecccc000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 14 => 0xff00ff00ff00ff00ff00ffcccc0000cccc0000cccc0000cccc000000003333000033330000333300003333ccccffffccccffffcccccccccccccccc00000000555555555555555555555555000000000000ffff0000ffff0000ffffffffccccffff0000cccccccc00000000ccccccccccffccffccccccccccffccff
  | 0, 15 => 0xffffccccffffccccccccccccccccccccff00ff00ff00ff00ffaaffaaffaaffaacccccccccccccccc0000000000000000eeeeeeee00000000cccccccc00000000eeeeccccaaaa0000eeeeccccaaaa0000ffffffffff00ff00cccccccccc00cc00ff00ff00ff00ff00ff00ff00cc00cc00fffffffff0f0f0f0fafafafaf0f0f0f0
  | 1, 0 => 0xffaaffaa00000000ffaaffaa0000000055555555555500005555555555550000ffffffffffffffffaaaa0000aaaa000000000000ffffffff33333333fffffffffafafafafafafafaf0f0f0f0f0f0f0f0000000000000000000000000ffffffffcc88cc88cc88cc88cc88cc88cc88cc88eeeecccc00000000eeeecccc00000000
  | 1, 1 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffff00000000ff00ff000000000000ff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffcccccccccc00cc00f0f0f0fff0f0f0fff0f0f0fff0f0f0ff3322332233223322332233223322332200003333000033333333333333333333ffaaffaaffaaffaaffaaffaa00000000
  | 1, 2 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffaaffaaffaaffaacc88cc88cc88cc88ffffffffffffffffff00ff00ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa3333333333003300333333333300330000000000000000003333333300000000
  | 1, 3 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ccccccccffffffffcccccccccccccccc005500ff005500ff005500ff005500ff00000000555555550000000055555555ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 1, 4 => 0xccccccccccccffffccccccccccccffffff00ff00ff00ff00ff00cc00ff00cc00000000000000000033333333ffffffff555555555555555555555555000000000055005500ff00ff0055005500ff00ffddddddddddddddddcccccccccccccccc00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffffffffffffffaaffaa0000000011113333111133331111333311113333ffffffffffffffff333333330000000033333333222222223333333322222222ccddccddccddccddccddccddccddccdd
  | 1, 6 => 0xffffffffffffffffeeeeeeeeeeeeeeeef0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc0000000000000000cccccccc0000000000ff00ff00ff00ff00ff00ff000000000000000033333333333333333333333300000000000000000000ffff0000ffff00000000333333330000000033333333ffffffffffff0000cccccccccccc0000
  | 1, 7 => 0xffffffffeeeeeeeeffffffffeeeeeeee0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffffffffffffffffcccccccccccc0000
  | 1, 8 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccffffccccffff0000ffffccccffff00000000000000000000ffffffff0000000055555555555555550000000000000000ffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffcc
  | 1, 9 => 0xffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcc33330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ffff0000ffff0000ffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa
  | 1, 10 => 0xff000000ff000000ff000000ffffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffff00ff00ffffffffffffffffffccffccffccffccffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 11 => 0xff00ff00ffffffffff00ff00ffffffffffffffff88888888ffffffff8888888800550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000ffffff00ffffff00ffffff00ffffff00
  | 1, 12 => 0xffaaffaaffaaffaaff00ff00ff00ff000000ffff0000ffff0000000000000000ffffffffffffff00ffffffffffffff00222222222222222222222222222222220000000000ff00ff0000000000ff00ffffffffffffffffffffffffffaaaaaaaa0000cccc0000cccc0000cccc0000ccccffffcccc00000000ffffcccc00000000
  | 1, 13 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee55555555000000005555555500000000ffffff00ff00ff00ffffff00ff00ff00eeeeeeeecccccccceeeeeeeecccccccc000000000000000000ff00ff00ff00ffffffffffffffffff88888888888888880000000000000000aaaaaaaaaaaaaaaa
  | 1, 14 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffffffff00ffffff00ffffffffcccc0000ffffffffcccc0000ffffff0000000000ffffff000000000033333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1b04030c07006000d0504030c1a6000504031918006000d04031707006000d050403160060d0504031507067000d05030814006000504030c13006000d05040312116000510030c010f6000d0503080e006000d04030c070b6000504030a07006000905030807006000504030207066000504030201006
  | 6, 0, 1 => 0x504031507276000d05040315266000504030c07256000d05240315076000504032307006000d05040322006000d0504030721600050403201f0060005041e0207006000d05031d0700600050403021c006
  | 7, 0, 0 => 0xd052f030c110070d05040315071f008000d0504033a0700700050403390728007000d0504033807007000504030c3728007000d050403362c007000d0504030735007000d040307342b0070005040333322800700050331072928007000d0504030730007000d052f032d07007000d052e030c07007000d04032d2c2b0070005032a072928007
  | 7, 0, 1 => 0xd032d07292b007003c0504032a07287003c0d0510030c077000d0510030c0100700440504030c2c0f7000d05040320070070005030c430728007003c0d0504030742700050403074128007000d0504034007007000d053f030730007000d0504032d1c007000d05033e2d07007000504033d0728007000d040302072b007003c0d04033b072b7
  | 7, 0, 2 => 0xd05044c2a07007004405040345070f7000d05030c0129007000504032d2c28007004b4a04030c07007000d05490c0729007003c050403310728700440510030c070f7000d05030c082c007000d05040301480070004030c2c2b28007000d0504490748007000d0504030747007000d0503154607007003c0d05040345077000d0504034501007
  | 7, 0, 3 => 0xd040355072b007004405030c07290f7000d0503540729007005304032a072b007000d05030c0e2900700050403073428007000d055203510700700500504031f48007000d0504030c4f007004405040307480f7000d050403312c007000d05041e2d07007000d0504030e48007000d4e04032d4d00700052f030c07280070d0504032a0706008
  | 7, 0, 4 => 0xd050403152c00700600504030207007000d5f04035e07007000d0504035d2c007000d055c032d07007000d5b040307485a700040307482b28007000d0504033259007003c0d04032d072b700050403020728007003c0504033b07287000d5804030c2c007000d0504032a57007000d04492d072b007005005030c1f29007000d0504035607007
  | 7, 0, 5 => 0xd5804030748007004e04030c4d28007000d0503310729007000d050403076400700500504030c27007000d0504036307007000d0504036207007003c0d05040336077003c0d0504030c0170005032d072928007003c0d0504490c0770d05040315074d008000d0504036107007000d5b030c07295a7000d0504033b2c00700030c07292b28007
  | 7, 0, 6 => 0xd0504032c30007000d05032c4829007000d0504036a2c007000d0504030741007000d0565040369007000d05040c0768007000d58030c0729007003c500504030c1f7000d67050308070070050050403361f0070005041e0c0728007000d032d08072b007660d0565030c4d00800440504030c010f7000d0524030c2c007003c0d0504030c0e7
  | 7, 0, 7 => 0x3c0504032d07287000d0504030c73007000d04030c0772007000d0504037107007000d0504037007007004b6f04035507007003c0d05030c08077000d0504032a0100700050403550728007000d0504030c6e6d7003c04030c072b287000d0503150729007000d0504492a07007000d05036907290070004490c072b28007006c04030c076b007
  | 7, 0, 8 => 0xd040307422b007000d0504037c07007000d0504035537007000d0504037b0700700500504032a1f007000d044c0c072b007000d0504037a0700700440504032a070f7003c0d05040331077000d0504032a0e007000d0524030748007000d0579032d07007000d0504780c07007000d05030c0777007000d0403760775007000d040374072b007
  | 7, 0, 9 => 0x440504030c0727008003c0d05040315077000d0510032d07007003c0d05040369077000d0504031207007000d040345072b007003c0d0504035d077000d05040307417d7000d5b04032a075a7000d05030c11296d70004032a072b28007000d0503073029007000d05036a0729007003c0d0504032c487000d10030c072b007000d05040311486d7
  | 7, 0, 10 => 0xd5804032a07007000d050403812c007000d0504038007007000d0503080718007000d05030c262900700054a04032a070070d0504030c274d00800050403192d0700700040331072b28007000d0504032648007000d05037f0729007003c0d057e030c077000d05040302070070005032d080728007003c0d05030c2c297000d055c030741007
  | 7, 0, 11 => 0x660587030c0700700050403074228007000d0504030c860070d0504032a0785008000d05830c0729007440d05040381070080005044c0c0728007000d05032a2c29007003c0d05040307307000d0504030784007003c0d05030748297000d050483074800700090504032d07007000504030c07820f7000d053f030c07007000d0504032d2c7d7
  | 7, 0, 12 => 0x4b6f030c0729007004404030c072b0f7000d0504032a116d7000d0504032c41007004b6f04030748007000d0504032d01007000d055c030c07007000d0524032a07007000d0504492d07007000d0552030748007000d05040307890070d058804030c07008000d040336072b0070005040345072800700660d05038107007000510030c0728007
  | 7, 0, 13 => 0x504032a0727007000d05048f0c07007003c0d67040376077000d05030c37290070004032d072b28007000d0504032a260070066058e030c07007000d030c08072b007000d0504033748007000d05032d078d00700500504032d1f007000d0504038c07007000d05048b0c07007003c0d0504032a2c7000d0504032d0e007000d050403078a007
  | 7, 0, 14 => 0xd0504832a07007000d04030c942b007000504030c9392007000d0504030791007003c4b6f04030c07700050403360728007000504030c0128007000d0504032c34007000504490c0728007000d050403079000700050331430728007000d0503074129007000d040331072b007003c0d05040381077003c0d0552030c077000d0504032d07067
  | 7, 0, 15 => 0x3c0d0504030c377000d05032d2c29007003c0d05040333327000d052f030748007000d04033b072b007000d030c2c292b00700050403540728007000d0595040315077000d040315072b007000504030c0e28007000d04035d072b007000d0504031511077000d04032c482b007003c0d05032a07297000d050403022c007003c0d0504033b2c7
  | 7, 1, 0 => 0xd050403814d007000d0503020729007000504030c1f9a007003c0d05033b0729700050403190c070070005040302071f007000d24030c072b007004b6f04032a07007000504032a0728007003c0d050403074170005030c080728007000504030c0799987005b04030c07285a7000d04970c072b007000d0552032a07007000d0504039607007
  | 7, 1, 1 => 0x3c0d0504032d2c700090504030c07007005804030c0728007000d053f030748007000504039c0728007000d0504032a37007000d050403552c007003c0d04030c2c2b700530504032a2c00700050403312a07007000d0504032d14007000d05030c079b007000d040307302b00700050403310728007000d030748292b007000d04036a072b007
  | 7, 1, 2 => 0xd4e030c4d29007000d05041e0748007000504033b0728007000d0565041e0c007000d04030c262b0070005030c2c292800700050403150728007000d059f030c0700700050403690728007000d4e04034d4800700059e04030c07007000d0503080741007000504035d0728007000d049d0c072b007003c0d052f030c077000504032c4828007
  | 7, 1, 3 => 0x3c0d030c07292b7000d05032d082c007000524030c0728007000d490c07292b007000d0504030ca4007000d05030c07a3007000d04032a2c2b007003c0d040307482b7000d0503314307007000d044907482b007003c0d05040302077000d051e0c0729007000d050403a22c007000504033107a1007000d0504030ca0007003c0d05040307347
  | 7, 1, 4 => 0xd040381072b007003c0d4e04030c4d7000504033a0728007003c0504030c2c287000d05030c078d007000d05040307a9007000504030c11286d7000d050403a8070070005040307302800700050307482928007000504036a0728007003c0d05032d07297000d050403a707007000d05a6032d07007000d052f032a07007000d05040307a5007
  | 7, 1, 5 => 0x504030c2628007000504032a07b1007000d050403b007007000d050403074241700440504030207007000d0552032d07007000d0504030caf007000d0504ae0c07007003c0d05041e0c077000504037f0728007000d05040307ad0070d05ac04030c07008000d04032d072b7d7000d05040307ab007000d05040307aa007000d0503020807007
  | 7, 1, 6 => 0xd05030c07b4007000504032a2c28007003c0504030748287000d5f05030807007000d0510030c2c007000d0504033107007000d05040307b3007000d05040315070f7000d0504032c42007000d04030c07b25a7003c0d05040355077003c530504032a077003c0d04490c072b7004b6f04032d07007000d05044c0c2c007000d032a07292b007
  | 7, 1, 7 => 0x56f04030207007000d04492a072b0070d056504030c06008000d05044c074800700670403760728007000d0504031507007000d04b60c072b00700050403312c28007000d040307412b007000d05041e2a07007000d0504032d37007003c05030c0729287000d4e04032a4d007000504830c0728007000d050403452c007003c0d050403b5077
  | 7, 1, 8 => 0xd0504bb0c07007000d0504030cba007006f04030c07b9007000d0504970c07007000d050403b807007003c0d05032d08077000d050403b718007000504032d07287d70005040381072800700530504030207007000552030c0728007000d054c0c0729007003c0d04032a072b7
  | 8, 0, 0 => 0x3c0d0504030c2c7000d0504030c2c48008000d050403bd0c07008000d0504032d072c008000d050403bc0c07008000d05048e030c0700800000d0504030c116d700000d050403073000700000d050307482900700000d0504036a0700700660504030c0728008000d0504030c077500800530d0504030c2c008000d050403310c0700800000d0524030c07007000d0504030c0799008
  | 8, 0, 1 => 0xd0503330c0729008000d0504030c07b20080005c004030c072800800bf0d0504030c07008000d0504030c112c00800000d0504037f07007000d0504032d0741008000d050403330748008000d0504030c1507008000d05650403330c008000d050403690c07008003c0d0504032a07008003c0d0504030c074d8000504030c0728007d8000d04030c072bbe00800500504030c0728008
  | 8, 0, 2 => 0xd4e0504030748008000d670504030c2c008000d0504030c079a008440d0504030c110700900530d05030c0729008000d6504030c072b008000d056f030c072900800530d0504030748008003c440d0504030c078000d0504030c076e00800000d0504030c2600700440d0504030c01008003c0d0504030c76078000d056f04030748008000d059504030c2c008000dc10504030c07008
  | 8, 0, 3 => 0x660d0595030c07008000d050403110748008000d056504030c11008000d0504030c073000800003c0d05030c07297000d0504036a0c0700800000d0504830c07007000d0504030c9307008000d4e05030c0729008000d0504032a074d008000d67050403330700800000d0504032a2c00700003c0d05040307487000d0504030c2c00c28003c0d0504030c07328000d056504032d07008
  | 8, 0, 4 => 0xdc70504030c07008000504030c072892008000d0504032d0207008000d050403b70c0700800c60d0504030c07008004b0d04030c072b008000dc50504030c07008000d0504037f0c0700800000d6704037607007000dc40504032a07008003c0d050403330c07800440d0504032a07008000d05030c110729008003c0dc30504030c078000504030c072c28008000d059504030748008
  | 8, 0, 5 => 0xd05030c0729005a8000d6705030c072900800004b6f04030c0700700ca0d0504030c07008003c530d0504030c078000d0504030748005a8000d0504030c2cc900800000d0504032d077d7004b0d0504032d07008000d670504030748008000d0504032d071f00800000d050403810700700000d0552030c07007003c0d056f04030c078000dc80504030c07008000d0504030c07b1008
  | 8, 0, 6 => 0x3c0d04030c072b00800000d0504030c3700700000d0504033332007003c0d0504030c11078000d05cc04030c07008000d050403332a07008000504030c07286b008000d5f0504032d0700800056504030c0728008000d0504030c2a2c008003c0d0504030c07488003c0d4e0504030c078000d0504030c2c28008000d05650403810700800000d05032a0729007003c0d05cb04030c078
  | 8, 0, 7 => 0xd5b0504030c2c008000d050403074828008000d0504030c07b9008003c0d670504030c078000dd10504030c07008000d0504030cd007008000d05040307482b00800000d0504030741007000d05cf04030c0700800ce0d0504030c0700800530d0504032a07008000d0504030c0782008000d0504030748cd008004b0d5b04030c07008000d056f04032a07008003c0d059504030c078
  | 8, 0, 8 => 0x4b0d0504030c3700800000d052f030c07007000d0504032d074d00800000d0504032d2c007000d059504032a0700800000d04030c2c2b00700d30d0504030c07008000d670504030c0e008000d0504032a1107008000d05d204032d07008000d05030c07292800800003c0d0504032a077004b0504030c0728008000d05030c07292b008000504030c071f28008000d4e0504032a07008
  | 8, 0, 9 => 0xd05d504030c0700800d40d0504030c07008003c0d0504030c072b8000d5b05030c0729008003c0504030c0728008000d0504030c0741008000d0504030c07be00800440d0504032d07008000d0504032d760700800000d0504030734007000d0504032a07005a8000d0504030c114d008000d5b0504030748008000d670504032a0700800440d04030c072b008000d0504030c2c000f8
  | 8, 0, 10 => 0xd0504032d0c2c008000d0504030748000f800000d05032d0729007000dd80504030c2c008000d05030c0729006d8000d0504030c07d7008000504030c07280098800000d030c07292b007000d0504032d0732008000d0504030748006d8003c0d0504030c2a07800000d040307482b007003c0d0504030c0728800d60d0504030c0700800000d050403020700700003c0d0504033b077
  | 8, 0, 11 => 0xd056f04032d07008000d0504032a072800800660d0504030c2c008003c0d5b0504030c07800530d04030c072b00800000d05041e0c07007000d0504030cda07008000d0504032a072b00800000d4e04030c4d007000d050403074830008000504030c074d2800800d90d0504030c07008000d050403332d0700800000504030c2c28007000d05030c0729000f8000d0403330c072b008
  | 8, 0, 12 => 0xd0504035507007000d0504030c07dd00800003c0d04030c072b7000d04030c07482b00800500d0504030c2c0080000530504032a07007000dd8050403074800800dc0d0504030c0700800000d04490c072b007000d0504030c0207008003c0d0504030c3b07800440504030c072800800530d0504032d07008000504030c760728008660d0504030c074d009000d05db04030c07008
  | 8, 0, 13 => 0xd0504032d1107008000d9504030c072b008000d05032d0c0729008000d04030c072be1008000d04030c11072b0080000050403074828007000de00504030c07008000d05c004030c2c008000504030c0732280080005df04030c072800800de0d0504030c0700800003c0d0504032d077000d0504032d0748008000d4e0504032d07008000d050403310728008000d0504030c2c007d8
  | 8, 0, 14 => 0x56f04030c0728008000d0504032a07006d8000d670504032d0700800000d04032a072b00700500d0504030748008000d6704030c072b00800050403330c0728008000d050403152a0700800e20d0504030c07008000d052404030c07008000d059504032d07008000d5b0504032a07008000d5f0504030c0700800660d0504030748008000d050403bd2a07008000005030c072928007
  | 8, 0, 15 => 0x440d0504030c070f8000d04030c072b00e6800003c0504030c07287000d05d204030c07008000504030c074828008004e0504030c0728008003c0d0504032d0c07800e50d0504030c07008000d0504032a07000f8004b0d0504035507008003c0dd80504030c07800530504030c072800800000d05032d080700700500d05030c0729008000d0504030748e4008000d0504030c07e3008
  | 8, 1, 0 => 0x3c0d0504030c07e88000d050403072c48008000d056504030c2c008000d04030c2a072b008003c500d0504030c07800500d0504033607008000dd80504032a07008000d0504032d072b008000d04030c072b28008000d0504030c070600800000d05044c0c0700700059504030c0728008003c660d0504030c078000504030c110728008000d05e704030c0700800500d0504030c1f008
  | 8, 1, 1 => 0xd050403eb0c0700800600d0504032d0700800000d050403450700700000504032a0728007003c0d05c004030c078000d05030c072c29008000d0504030c07ea008000504030c0728005a8000dd80565030c07008000d0504030c07e9008000dc40504030c07008000d0504032d2a07008000d05032d0c080700800670504030c0728008000d0504032d072800800000d0504030742007
  | 8, 1, 2 => 0x500d0504032a07008004b0d0504030c2c008000d5b04030c072b00800660d0565030c07008000d0504032d0718008000d0504030c07ed0080066440504030c070080000050403310728007006c0504030c0728008000dec0504030c0700800660d0504032a07008000d055204030c07008000d05df04030c07008000d054a04030c07008440d056504030c07009000d0504030c0759008
  | 8, 1, 3 => 0xd0504030c2607008000d056504030c1f008000d04030c072b000f8000df10504030c07008000504030c2a072800800660d0504035d07008000d050403074800f0800ef0d0504030c0700800000d04032d072b007000dee0504030c07008003c0d0504030c072c8000504030c072b28008000dc30504030c07008000d0504032d5e07008000d5b0504032d07008000d056504030748008
  | 8, 1, 4 => 0xd0504035407007000504030c0728a100800000d0504030c0e007000d0504032a072c008003c0d056504030c078000d580504030c07008004b0d05030c0729008000d05030c071f2900800050403310c0728008000504030c079928008003c0d0504030c2c00800000d050403360700700000d0504030c01007004b0d050403074800800000d0504490c07007000d050403071f48008
  | 8, 1, 5 => 0x3c0d05030c072900800000504032d0728007000504030c0728006d8003c0d050403074800800000d5b04030c075a7000004030c072b28007000d0504030c0727008000d04032d0c072b008000dd80504032d07008000d050403b72d07008000d052f04030c0700800f20d0504030c07008000dd804030c072b008005b0504030c07280080000500504030c1f0070000440504030c070f7
  | 8, 1, 6 => 0x500d0504032d07008000d050403540c0700800000d5804030c07007000dd85b04030c07008000d04030c072b007d8000504030c93072800800500d04030c072b00800000d050403310700700660d0504032d0700800440d0504030c2c008000d056504032a07008000d6c0504030c07008000504030c0728000f8003c4b0d0504030c078003c0d0504030c071f800660d04030c072b008
  | 8, 1, 7 => 0xdf30504030c0700800000d0504033b0700700500d0504030c1100800440d0504034507008000d05c004032d0700800000d05030c2c2900700000d0504031507007000d0504030c2ced00800000d0504036907007000d050403074d4800800000d0504035d07007000d056504030c4d00800440d0510030c07008000d058704030c07008000dc004030c072b00800000d0504032c48007
  | 8, 1, 8 => 0x440d05030c072900800600d0504030c0700800f40d0504030c07008000504032d0c0728008000d050403330c2c00800440d0504030748008000d0504030c0785008004b0d6f04030c07008004b0d0504032a07008000d0504032a071f00800d80504030c0728008000d05030c074d29008
  | 9, 0, 0 => 0x4b0d0504030c070080d0504030c071f0080d056504030c070080d0504030c072c0080d05c004030c070080d0504030c07007d8500d0504030c07008660d0504030c07008000504030c07280070d0504032d0c070080dd80504030c070080d0504030c07000f8000d0504032d070070d0504030c07006d8000d04030c072b0070d5b0504030c07008
  | 9, 0, 1 => 0xd059504030c070080d0504030c1107008003c0d0504030c0770d0504030c07480080d4e0504030c07008530d0504030c070080d056f04030c070080d050403330c07008000d05030c0729007000d05040307480070d0504030c0732008440d0504030c070080d0504030c76070080d0504030c074d008000d0504030c2c0073c0d0504030c07008
  | 9, 0, 2 => 0xd0504030c2a070080d0504030c07280080d0504030c072b008000d0504032a070070d0504030c07005a80d670504030c07008
  | 10, 0, 0 => 0xd0504030c07007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38e700071c0e0ee39ddc665afffffffe0038e070700000000003fc00000ffe0000003ffff8000000000000780ffe0001ffc03fffc000fff000007e0ff8000001ff81f000000001e000783800000000000038e39c001c7038380000000001fffffff80000000000000000000
  | 0, 1 => 0x70070000000000071ceee030c40000000fffffffffc0000000001e1f81f0078001e0e1f83c3f0f39ff000000007ffffff00001fffff800000001e0007838000000000000000000ffe003c1c0000000000000000000000000001f8003f0f00
  | 0, 2 => 0xf003f07c3c7ff0f8ffc1e007863007007000000000007fceefc3cc7fffffff0f0003c1c0000000000001c71ce0000000001c73bb80c31ff1c718c0071c0e0e1c622399a50071c7381e000783800000000003fffffff001c70383b8e7771996a0000000780ffe00000000000000
  | 0, 3 => 0x71c0e0e0000000000007ff800003fe7fc700000ffc0f800000000000000003f0007e1e0001c71ce000e381c1dc038380c3100ffffffff800000000001fffff8071c739ffc71f8f88e3111ccd2800000000f1c73f9f8000000000001c71ce0000000001c038380c31
  | 0, 4 => 0x71c0e0e00000000000071c7380038e070771ceee332d400000000000000003fffffffffe0000000780ffe0001ffc03fffc00f03f07c3c000f07003e1e0786307f03f07e1c7180c0f03e1e0f1cfc3f03e0f0fffc3e3c0f8781e18c01c71ce078001e0e1c038380c31
  | 0, 5 => 0x3c07ff0000fffddfffe000000001e03ff87077ff00ffff03fffffff0f0003c1c3f0787e1e73fe38e31fff1c7e3e238c447334a00fffffc007ffffff00001fffff800000001e000783800000000003fffffff0fe003fffc007f80007ffffffff8000000001ffffffffff
  | 0, 6 => 0x71c0e0ee39dc00000007007001e0007838700e0e030c43c00000f0fffc3e3c0f87800001ffffffff87ffe1f1ffffffffffff0ff8ff03c71cfe7eff9fdfe7de80700700000000000700e0e030c7fffffff0f0003c1c3fffffffffe0000000787ffe1f1e0000000000
  | 0, 7 => 0x3c3fff0f8fffe01fffe0000000000038e00007fc00ff3e03c3fe3fc0f0003c1c3fe7f7f9f7a00000007fffffffffffffffffff000000003c000f070fc1e1f879cfffffffe1e00078387fffffffffffff03e00f0003c1c3fffffe1e73e1f81f0078001e0e1ffffffffff
  | 0, 8 => 0x3c3fff0f8f00000000000000000000000000000000000003c3f03e00f0003c1c00000000001ffffffffffffffffe000000000000000000000000000ffe01fffe07fffffffe1fff87c781f0f03c3180000000f0fffc3e3c0f8781e18dfffffff8000000001f8383f0f31
  | 0, 9 => 0xff1c0183ff800f0701c622381847ff1c739fff8e07077ffffe332d4000000000000000038e7700000001ffe00000fc1ff0000003ff03eff000003fffffffffffffe0000000000001ffc0000000000000000003fffff001ffffffc00007ffffe1e07e0ff87ffe1f1e07c3c0f0c6
  | 0, 10 => 0xe39dc000007ffe3fc61e00078387e3f1fcfdefc0000000f0003c1c3f078000001e1ff1fe078001e0e1f83c3f0f39f0fc0f83ffffffffffc1e1f879c80000001e03ff87077ff00ffff0000000000000000003f0007e1e0001c71ce7fffffffffc73bb8ccb5
  | 0, 11 => 0xffffffffff800f070ffffff879cff8000001e00000007e0f000000000000000f0003c1c3f0007e1e000000000787ffe1f1fffc3ffffc6ffffffffff8000000ffffe000007f800000000000000000000000003c01c03f0e38c06040180806085fe000007ff0000001ffffc00000
  | 0, 12 => 0xfffc0f83ff800f070ffffff879c80000001ffffffffffff00ffff00038e39cf01ffc383bfff77fffea1e00e01f87ffe1f1e07c3c0f0c6000000003c000f07000000000007ffffffe1e0007838700e0e030c7fffffff0f0003c1c3fe7f7e1e73ffffffffffffffffff83c3f0f39
  | 0, 13 => 0x3ff8000000000000000000000001ffc71f8f88e3111ccd28038e39c00000000000000000001ffffffffff0000001ffffffffffff000000000000000ffffe00000787e07c01e00078387e0f0fc3ce7c3f03e00f0003c1c3fe7f7e1e73fe001fffff03e00ffffffc00fc1
  | 0, 14 => 0xfffffffc3f800ffff001fe0001ff80000001e00000007e0f0000000000fc1f001ffc3e3c000001e18de1fffff878001e0e1f83c3f0f39ff1c718fff8e3f1f11c622399a5007ffffe003ffffff80000fffffffc000000f0003c1c00000000001fffffff878001e0e1f83fff0f3f
  | 0, 15 => 0xfffc0f803c000f070fc1e1f879c80000001e03ff87077ffeeffffd7c3f03e0000000000000000000000000000078001e0e00000000000000000003c000f070e39dc00000000000001e00078387e000fc3c000000000f01ffc0003f0007e1e0001ffe00000ff9ff1c00003ff03e
  | 1, 0 => 0x3c07ff0e0e00000000007f800001ffc71f8f88e311000003fffffff00000000038e77000001ffffffff87ffe1f1fffffffffff00fffe70007e0ff8000001ff81f000000000000000007fffffffffc03803800000000003f0707e1e620000000078001e0e00000000000
  | 1, 1 => 0xfffffc007e0ff8000001fffff80000001e03ff800000000000003fffffff0f0003c1c00078000073fffffff878001e0e1f8003f0f0000fffffc007e0ffff00001ff81f8001c039e03ff870701f0e03c310000fc1ff0fffc3e3c0f8781e18c01c71ce780ffe1c1c0000000000
  | 1, 2 => 0xfff000007ffffff00001ff81f0071c7380000000007e0e0fc3cc7ffffffff01ffc0003ff807fff8001fffff800e381c1dc73bb8ccb5fffffffc0071c0e0effffffffff8071c73800000000071ceee332d40000000f0fffc3e3c0f8001e1800000000787ffe1f1e0000000000
  | 1, 3 => 0x3c07ff0000ffffffffff80000001e03ff87070000000000003fffff001f83fe0000007fe07dfffffff878001e0e1f83c3f0f39fffffffc3f800ffff000220001fff8e38c60000000000e3111ccd2bfffffff0000000003fffffffffffffffff80000000000000000000
  | 1, 4 => 0xf0fffffc3c000f070fc1e1fffff80000001e000000007ff00fc3c000000000f0fffc3e3ffffffffffffe38e31fff1c7e3e20000000000fffffffc3f800f1f1001fe0001ffffe3fc61e00078387e0f0fc3ce7c3f03e00000000003f0787e1e7201fffff800e381c1dc73bbfffff
  | 1, 5 => 0xe38e700071c0e0effffffffff807ff800003ffffff80000fffffc3c0fc1ff0fffc3e3c0000000001ffffffff80ffe1c1c00000000000f03f07fc3fff0f8f00602078637fffffffe1fff87c780000000000000e01cf0fffc3e3c0e07018109fff8ff187f001e3e3f83c7f0f3b
  | 1, 6 => 0xfffffffc3c71cfe7eff9fdfe7de807fffc0003f07ff800000fffcfc00000000f0003c1c00000000001fffffff87f001fffe00000000000f03f07fc3fff0f8f03e1e0786300000000003ffffff80000fffffc3c0fc1f00000000000f8781e18dfe00000078001e0e1f83c000000
  | 1, 7 => 0xf0ff8ff3fffffffffff9fdfe7de80000000003ffffff80000000000038e39c0f1c73f9fb8e7771996a0000000078e39fcfc000000000000fff07c007ffff8f00001ff87f0071ff3e003ff87c7f1ceee3f3dc03fffff000000000000007ffffffffffff878001e0e1f83c000000
  | 1, 8 => 0xfffffffffff1c0e0efffffc665aff800001fffffffff80000000003c3f03e0ffe003c1c3f0787e1e73fe000007ff001e0e1ffffc0000000000003fffffffff00000000007f8e38c600000000000000000003fff03e0ffffffc1c3fffffffff3e1f81f07f8fffe0e1fffc3ffff9
  | 1, 9 => 0xffffffffff80000000000000000787e07c1fffffffffffff0ffffe43c00000f0e00000000f87800001e1ff1fe7f8ffffcfdffffbffffd00000003ff8000000ffffe00000787e07c1fffffffff80000000003c0700600f0003c1c070080e0611ffc71ce7ffffe1c1dfffffffff5
  | 1, 10 => 0xfffffc00000ffff000000001ffffe07c1fffffffffffffffc3ce7fc00000f01ffc0003ff807fff81ffc71ce7ffffffffffffff8ccb5fffffffffffffffffffe01fffe07ffffffffe3fff8387fff0ffffe7fff03e0ffe0000003ffff800001e1ff1fe000e381c1dc73bb8ccb5
  | 1, 11 => 0xffffffffc07ff0000ffffffffff80700701ffffffffff00e0e030c7fc71c630fe003c7c4000880001401c71ce7ffffffffffffbbffff5ffffffffc07ff0e0efffddffffafffffffe1e00000007e0f0000000038e39cfffffffffc0000000001fe000007ffffe0001ffffffffc0
  | 1, 12 => 0xe38e73c07ff0000ffe01fffe0007ffffe00000000000000000003fc00000ffffffffffffffffff80000700e000e381c1c070380c084fffffffc000000000001fe0001fffffffffffffffffff1ceee332d403f03e0000003c1c000007e1e7200000007ff001e0e00000000000
  | 1, 13 => 0xfffffffffffffffffffffe000007fffc7f9fff8e7f3f7ffffff3ef40000000ffe38fc7c4000000000000000007ffffe0001ffc03fffc0f0fc0f803c71cfe7efc1e1f879c800000001fc007fff800ff0000fffffffff000000000380707018620000000000e381c1dc73bb8ccb5
  | 1, 14 => 0x7fffffffffc73b800000fffffffffffff0000ffffffffe078000001ffffffffffe0f00000000000000fffffc000000000000001e07e0f80000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x11e38e7044f1c1e1ee39ddc665affffffff337cf4fafe9accd2bb87fd24908ffe9211213ffff92a03c8849252fa0ffe4041ffc03fffc022fff001097e0ff8024a67ff81f444924a55f2dbfdbda4040481484478e39c113c70787b0c66611943fffffffc44925129324a224aac0
  | 0, 1 => 0x8892494a224928949000000000008f08710225860b0b71ceee130d62249252fffffffffd2422240a43e1f81f017824be4e5f83c3f0f39ff4924222212532329251090290c44924a57f7dfffbfa48444814862249252fffffffffd2422240a428849252d20b6e4041fc803fafc0
  | 0, 2 => 0xf04ad45cbc4924909fc1e04d06c28f287506a5969b1b7fceefd3cd7fffffffaf96dfedef69646d5fc223c71ce089e383c3dc73bb8ccb5668e38c444f1c1e1e556aaa9b35c8f9c7b85e29afd3d650c8ca3687fffffff99be7a7d7fcf7779ddea8849252fa0ffe4041b68036afc0
  | 0, 3 => 0x82084044f1c1e1e4108880210917ffc20a6ffe7fcf32d77ffd0fd129a6b5a516dce8ebf9207f5fc223c71ce089e383c3dc63b388cb188249297ffa484484490892556008f1c738cca38b454471998e662a2249252bfbefffdfd2422240a4223c71ce008a283435c43a388cb1
  | 0, 4 => 0x8892494a66f9e9f5f4108880210ccf9e7bd337cf4faff1ceee332d6224925288924a2524929992a03d996db7bfe4fff52d3ffc03fffc08791b934bc125f2724ae9697af38f703f07838e309c9f03e1e0f1cfc3f03e0586922131246c3c8b40d33e79ef57cb6ff6f7d43a3a8db1
  | 0, 5 => 0x556596b7d4fff2424fffddfffea665b6deffb7ffdfbffff44ffff87fffffffaf96dfedeff97c7f5ff3dc38e31f761c7c3c238c447334a00b6dbdc005b7bb7b00001b57f0c04804805e092f93924040481486ef6db5a0be0037f7c007f80007eeedb6d680000000016deeedfade
  | 0, 6 => 0x11c30c6044f1c1e1ee39dcc221ac87807805e092f939740e0e834c43c0d81ad0fb6836340f8780a00cfedfedfe87db41b1b6fefedfadef1ff8ff0fcf3dfe7eff9fdfe7de88700700020820909700e0e030c7dff6fed2f0497c9cbfbfdfffffe1004809687db41b1a0201000000
  | 0, 7 => 0x4c26d2dfd3fff2dadffe09fffe02212494b683df90107fe00ffbf03c7f63ec2f0497c9cbfa7d7f9f7a00000003bb6daed6cdb5ddb553f000000009c12572326c0e0d829cffffffff5f2dbfdbdff7fbffffffdff4be82f0497c9cbfbfdfebe7fe1f81f017824be4e5f97cff5f3f
  | 0, 8 => 0x8892494b63eda8dcd01008000002212494b482db90106d200dabf03c3f03e02f0497c9cb60606c1e43fffffffffffffffffb6b336afe144249294901252020fee01fffe07fffffffb1f6d46e6c9f8f93eb1800000005069201210068380a00dfffffffd6cb6f76f7fcba3faff1
  | 0, 9 => 0xee1c2183bb061e0e01c622389857ff5d739fffae2f4f7ffffe772fc450410811282010138e7710802955fff29656fe5ff92494cfff03effdb6d6bfffffffffffffedaa9fc44924a5fff6d66e6a48440000008bffef7425fdfffec9299fffffe1e07e0fe87db41b1a07c3c0f0c6
  | 0, 10 => 0x11c10c2044b0c1616e39dcc221afb7e1fc25e092f9397e3f1fcfdefc3603402f0497c9cbf078360a73e3ff1fe178a6bf4f5fc3e3f8fb9f8fe4fcbffffffffffd1e9f879ca2534d6bea7ff9f1f7ff44ffff8502902a0250494c8cbf0207e1e4333e79ef7fffffffffd73bbacdb5
  | 0, 11 => 0xfffffffffffffffffffffffffffffa492115f00020007f2f824006302d02e02f0497c9cbf0207e1e428849252fa3ffe4949ffc1ffffc6ffffffffffedacdcdfffff6fd6f7fa49211110000000492880000003801c03c0c30806040180806085ffb6dad7ffdb59b9bffffc9501e
  | 0, 12 => 0xfffd2fa3ffb6df6f6ffffffaf9fe65b6defffffffffffff44ffff85579e7bdf53ffcf8fbfff77fffea1c00e01e875940b0a03c1c0704688900902be125f2724808090290ffffffff5f2dbfdbdfd2e8fabfc7fffffffbfbefffdffff7f7fdffbffffffffffffffffffebf3faff9
  | 0, 13 => 0x88000003ffa484484490880000000000000cc830b050061110c4428478e39c00104020220844411101fedb6d6fff4908909ffffedfade77492420000000000b6f764a80f7c7f27e55f2dbfdbdfe0f0fc3ce7c7f43e83f2cb7d9dbfe7f7e9e7aaa000d69a901a006db6b3000fc1
  | 0, 14 => 0x334924200d8005696001fe0001ff82402005e00020007e0f0240060000b41700124824240000014181e1fdbfb978b6ff6f7f83c3faff9660c30859906160a01c622399a50012494a00092991900000dabf87ff64b48af8497c9cb6964240a43e7fa5f417824be4e5f83eff0f3f
  | 0, 15 => 0xfffd2fa2be125f272fe5f1f879ca212494bea7ff9b1b7ff66ffffd7c3f03e0080002010240404814010124128178a6bf4f4901012052191d10d20fcb2df676eb9dcd229ae65b6def5f2dbfdbdff240febf8510924a5f41ffc8083fd007f5f8155fff296dfffdffbecb5dfff43f
  | 1, 0 => 0x820843d4fff3e3e4908890290f70c3085dd871f0f08e3110c442bfffffff99ba6a3537cf7759d5a8eedb6d6a8349009096fefedfade33fffe71097f0ff88a6b77ffc5f000000000000000001253325407943903a0250494c8cbf0707e1e6301201201f965becec9211120521
  | 1, 1 => 0x22fff295097e0ff8024a67ffd7f444924a5f93ffd4b4a4800481402ef6db5a0b80036d6c007c000073fffffffd7cb6ff6f7fcb23fafe122fff949097e0ffdb24a67ff81f8281c83ba076d060601f0e03c310000b417507b683634068381e18cabcf3defa9ffe7c7db6b336afe1
  | 1, 2 => 0x22fff949097f7fffb24a67ffa9faaf3cf7b4a2db9d1d7f2e8febfc7ffffffffc9ffea5a7ffc47fff8023efbff889f3d3ebfc73bbceef577efbef444f1c1e1ef7fffeff7f88b0c318000000000514aaa32250300b417d0fb6836340f8201e180000000028349009080201000000
  | 1, 3 => 0x44249297d07ff2020ffe67fffef444924a5fb7ffdfbfa48444814848bffef7425fcbff249299fff5fdeffb7f697824be4e5fcbe3faff9aa9a69482b000dbdb0002200015b30618420000000000a31114c92bfffffff88924a2526dbdddbf5bceedb6d6800000000124a224aac0
  | 1, 4 => 0xf0fc9f94bc125f272fc1e1fd7fca212494be83ff90107ff00ffff0000000005069201210969b92a03ddc38e31f761c7c3c23080062340bb5965282b000c1c1001760000f7f7e3fc75f0d3f9b9fe2f0fcbde5c1b01a00000000002d0585a143023cf3de889e383c3dc73bbceef5
  | 1, 5 => 0x11e38e7044f1c1e1ee7bffcee5f917ff80084bf2ffd912533ffd4fc3c0fc1fd0fb6836340d06014181ffffffffedfff7effb6b336afe10e02f05f034d2098900602058617fffffffb1f6d46e6c9a8c92ab00240f01ed0fb6836340e07018109f5f8df117e24be7e7f83c7f0f3b
  | 1, 6 => 0xfffffffefefbfff7fffdfdff7fe917ffdc084bf2fff912533fffcfc0000000270495c8c92020240a4377b6dad05f001bfbe00330000210701b03541a48048403e1e0786300000000000929919000004814841c06c0d00000000000b8581e18dffb6dad57cb6ff6f7fcbe1b0539
  | 1, 7 => 0xf9ffcffbfffffffffff9fdfe7de804924a4002dbddbd8000048148647ce3dc3f3cf7f9fbae77759b6b01241281f9e7bfcfc921112052122fff05d097f2ff8924a67ff87f08f1ef3e227cf0f8ff1ceee3b3d400924a500000000000000495581fffffffd7cb6ff6f7fcbe3faff9
  | 1, 8 => 0xfffffffffffdedfdffffffeff7fffedb6b5fffffffffedacc481487e3f03e0ffedb7dbdbf47a7e1e73ffb25a47ff6dbededffffdb553f00000001ddb6d76b64908890290f70e38c71104140a088200108903fff6fedffffffdbdbffffffffffe9f93f2ff8fffe4e5fffc3ffff9
  | 1, 9 => 0xffffffffffedacdcddb599255607e7f6feffffffffffffff4ffffe43c04808d0e92012100f8780a00debff3feff9ffffcfdffffbffffd00000001dda4844846daee4a80f7c7f27e5fffffffffec8c4d83c8780700602e0087818070080e0611ffdf7defffffefd7dffffffffff
  | 1, 10 => 0x924948000009b5b0000000010ffffb7f5fffffffffffffffd7cfffdb6dadfc9ffc8083ffc47fff81fff7def7ffffffffffffffbddbfffffffffffffffffffff99ffff0ffffffffff3fffdbdffff8ffffe7fff4be8ffe9231313ffffdab43de3ff1fe0c9e393cbde73bbcceb5
  | 1, 11 => 0x776db6b7d07ff2020fff77fffef4c7927a5ffffffffff48e4e834c6a8618420ac00307040008800015bbefbfffffffffffffffbbffff5fffffffff6fffbf7ffffddffffaffffffff5f24964a4ff2f8b6ab6267cf3deffffffffff2c66651b43fedb6d6fffffec949ffffffffde
  | 1, 12 => 0x55e79ef7d07ff2828fff11fffe0005b6dee0024944a48000092ab03ffffffffffffffffffffffffffe020700e081c301818070380c08433492420000000000001760000f7fffffffffffffffffdeeefbbfd402d02e0000496c9c800006c1e4311201207ff6dbedec9211120521
  | 1, 13 => 0xfffffffffffffffffffffffffffffffd7f9fffbeff7f7ffffff7efe2041042eec38f878420000402019849252fffffec949ffd13fffc0f0fe0fc0fcf3dfe7efd1e9f879c8000000006c002b4b000770000fffffffff89965a6d6fc974795de200000000896182c2cc319984435
  | 1, 14 => 0x133a69ad7fffffffffd73b9a4535fffffffffffffededffffffffef7c6d26a5ffffffffffe8f46c14e62000000fffffd92912422240a001e07e0fc049241212048200a0c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 245 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 245 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 245 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 245 then wireAt i else 0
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
  | 6 => 3
  | 7 => 479
  | 8 => 602
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf05c9f768fe3bc0066c73356
  | 7, 0 => 0x1b56186d19edad7f193520121931313f185335d21776e90c1749f11a17496375166030cc165ad6cc15bdb967158a5a4a1581e1591429d1bb13cca60e13b0aa6913a9910b132f3bae1320f996130290281298268512344f2212244500121c94d1120d0f3e11ed677b11925abc1164664f10f75cf30f6354fd0f2360c70eda3acc0e6fa2b50e3a65150e150fb00cd582ae0cb1462a0c7697f70c0f1ef80a91bd830a35e04f0975d7d2091783d60894db8b0891d3ec07bd2048079d593f07689f950703f3cf06f16470060a6a3f04bc7839046c56c703b66013039ca40c0380f97502f837d302dd727601d9bbc601701e9d00ddacaa00c1f6e400a5aff2002bd691
  | 7, 1 => 0x3f0d88523d79f0be3d6d90453cdabede3ba3065a3b4f2ebc39fa21cc396956a4395d73d2390150a336b585e234fe19b3347febe23416970034135129335a973e333c9fe2327dfa05322e896b320abe71311bb38730f3381a30c1874830be63353096061d2f9746aa2f2ce4cc2e4f5a0a2e018f942dbd69052cc663a72cb9b1a42b6264c42b18875c2aff625129ada222295b615628e7344628c82b4227c49a3a2757f5d6274327e3261f058325f663cf25d19b40258993a2255e07d724a7126b23f4142323daaaca23981680233bb58922ee6797227764612239875a216d20eb214a7dcd20a9d5a32086e9f01fca32a51f5c86281caf01861c71e4881bcad370
  | 7, 2 => 0x64e7d4c564dca5dc63e67dd563e0daa36305891e627501436237f40361e357fc60c2b5c85f2c42f95ec6fa7f5de5ef405d8b50955d4d318a5d2738d75cbea7345ca815a85c539b3d5c16ec3d5bd404c65bac8a5f5b4b4ee95b4549cd5aceff9d5ab49b4a59b50b9857b3b76856bc9d1656b3e7e056875f765566d9d95554c4da548979ee53f4d428533f520a5209393551b27c0b513ee17651234980508cb8124f794c924f475a144d599d444c940c4e4c1cf3cc4bdc2bbb4b5b394b4b13c5ac49dd75b74966a7df48d1af4748a6f85547f424854640145346343317462bb237449cab7f43f68e9f428bfec1421dfd194128b8583fa462ac3f4cc78b3f2e5e1d
  | 7, 3 => 0x87ef607b877b587e876543ae875bae1686f2950e861c2e0f85325e86841c76e083fe0d728327345182649a20823aeeab81c22b928159c9f0814e4b0480ea673580b98857809a223980980f6f80756722801ede117f7740317f570ff07f16c98d7ed72b9e7ebd748f7e61588b7dd0fff87da61e0a7d8657017d6d98b07d6c15fc7d0d2faf7c35fc257b4e07a07b22469479fe75a079f6d08479d4591d799f5dd5799058d5796f77757968ade878bfda43770b5dba758401bd7567283f7520957673dba24373aed8e271f0a6017154a61b711525a3706079156e295eb96e144d456dccd9a66c27a52b6b56c2126acca3e369ea68f567ced44f679e92206770f194
  | 7, 4 => 0xa8cdcb30a89574a1a71f7285a6b6a45ca5b7b460a2d128c4a2af6169a257c8cfa1eeb564a11191f4a0d8e4b1a000b1c99fdf00ec9fa5e79f9f9ed0dc9ed032089e40d3f99dbfc3e49d40f3989d1992669d09b6859cbc98229caf28c39c8253ef9c33970f9b0e5f319a90102d99c3a88c993a630598d7655998d142879845fb43979656a29751a6df96c8486895ee74c195c5ea9c949cb6d392857c2b9127c9dc911ea9a8910866ae90411ee6901edd428ff1716e8fef2ab18fcb74758f2bb52c8e9fe9448df3f5888deb1aab8da15e9c8c5bedf68c492e8e8be79df08b7973b78b00c48f8ad8f9228a6c67b38a3541e58978ff7f887a3a62881bae0987f5ddf0
  | 7, 5 => 0xccf611f9cc9ce5a2cb64243acb4fd79bc945605bc861f688c727df38c5ba0898c56630fac55a2a10c4009111c219e298c09cab98c047c27ec00c683dbf9a88d3be4758f3be31eb63bd8f8998bd57b953bc21c0afbab069ccb96e7122b9375b9fb874fc83b7d46b43b777c4cfb745e89db6c11026b5f12616b5c738d6b5adb1c3b5582c3eb49846d8b398956eb3199e44b2df2d80b1bad7c1b17be717b0e010e0b0a89646b071a3a1b03607c1afe89d7eafe31f8eafa095e0af750a15af12edf9aedc33f9ae5f719fae42d19aadc0bf04ac9e83a4ac9d4b7eac52b293abd70eb2ab7527d1aaa477dfaa4936adaa1d5a1ca9e134e3a9c19100a9430d46a93de178
  | 7, 6 => 0xf1e5d68df0af8180ee573222ecc76811ebfa5a3aebc656c8eba62559eb6cff7feb502601eab87239ea86bbdde7f9ecdfe734feb3e6ce28c0e668c321e6663b98e5fdd998e5eb0704e4cb9d88e485ba91e243d4c0e210a2ede1d7d1d1e13de105e01c9ac7e0183b01debad3e1dda7b50cdc203b73db57c61adb126aabdaeafa2fdae8fa02dae5e63fd9ec8cf9d969bdaed944bbf7d8c49050d7734fbbd69cffafd633f60ad600bbaed5f63ab4d5f04245d5723b89d52ac7ead4faffb6d4a25d6ad43ee6d4d3e96be5d3ceed02d39c51fed28a48fcd2218c4dd1c5f9e0d02833bacfd87c68cfcce651cf1008b0cefcf6b9ce48aed4ce143b7dcd3d5fe9cd12eb77
  | 7, 7 => 0xffb2aaa9ff15231afea131e0fde20363fdc5db20fd9c6aa0fd44abd8fc821ce0fc792c06fc64b55cfb44f4a7fb2c27e1f9ff19d6f85763bff7aedcd5f78595cbf72cb833f5ef30d3f5cfbdb3f5aa601df5603df3f53ae9b1f51d45bdf4cad83af4a67251f48dc47df44a564df3d4b6c2f3c280c9f383f695f35513be
  | 8, 0 => 0x1bfa5e071b3c369e1b23c1681aea0a4d1ac0a6871a8a871e1a69146e19cec221191da05117e236e617beeb92179e9253175364fb165c071916410bfc15ecdf7b15c9f8f4143b447a13d5d67113a62290137f559c1344524f13172ba71207000811f56dd811a74fbc1134d98b1133706110fb98ac0f3fa5900f0eb80d0ebc67fb0e5a47ce0df8ccb50dd52f760cd5cba30c5d09e50c3965cf0c0d30c80a944c7d0a7c280e0a7b81a90a1fa6d609d68ccf08f35af2089092cb0833f08107db97c8074f616d069910f8068a022605dedabf053879fc03b7b6530373a7290335e21d02aad2c502364b0c02211b0c01dbcf08011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x4127055141063c8740c7e70740bb7374404f1c0b3f3c68383ef803273ebff62d3e95daab3d5b38783d4653de3d421e443ad1ad2e3ab903833a5d6d8d3958a0f338e1339038b5980338334b8d37933a55378e462f375cae673674907336703f89360b263135d682b235758c3a3415ef49340a2dc333e46e5232fc6066321af59831e4c1ee31cf51d531a9088331579351306723462fed1c872fa0f73f2f2a78582ee480802de250752dbc729b2b6edaf12b61d08529c14690299e18fb292cd5a028e43b1e28d3e30728c7ba93281f5435264ef7d724ebbc0224582c842406283b2337f35b22a83ace223364cd20d53b2f209f67771f233dd11d6cc1251c429a3b
  | 8, 2 => 0x5abc8ed05a659f515985c237586cdc5d5843cc1457071c3856cab36256bc14ea55eec6f455ca6f1f551c322b54faa4b6547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052da947052d9dbb352c743405288adbf5259d3f651e8ca485146eedb50a5f51e50a4bc874fd860234fb656414f47666b4f23b3f54f18773d4d654bd94d54562f4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b68370a4999d4f84982a83a493fdda948ecdfec485d335648262bfc4732c7a146710d20460f7327455186bb454ab35b451c491b4518904744fac76444bce07c446de8f64464ac9d43cc67174291700b4273a13c426ce24241ee0164416b83fa41579f7d
  | 8, 3 => 0x744b2fc67433b9e773f5bfea73ce2ab6723112c2716e180b712eded371246430709007b36ffad12e6fe334a96fdeeb236efb5b9c6e9f6f316deb298d6ddf9bf86db13d6a6ce1db266ccba2d86c7230226bdfc9916bc50eb06ba28d866b6945db6aad1ab569dfb63469a020e96905f1de687be4eb67fd978d6684927765a9e55465a07173658d4dec653f8376650d018564fe0ced63edca6b63e0daa362c0d36d6256236e623d59bb61ea5a3f61aab76f6182ff09615fcb71611f4c9560e283725ffebdc45fe8db155faa0f485f0070025e76f40d5e39d9dc5d9313835d7a95f95ccd19515c99a7b05c6d87de5c2fe5c95c09abb45b642e405b104e755ad63cb1
  | 8, 4 => 0x8bfe1f158bd5dd3d8b313f378af699a08af523a28abc432d8a59084f8a4c21108a31c075891d8b738900296988895147887fc317873abcfc86ca8c49863e8dca8584a56f8552cf1784a4eb09848e733984833e2e847d64f584515c6283f51b858335bccb8269d18281a96b4a81825f16817a4a4981544ac57f3218677ed6088b7e6dab6a7e66cd0b7e439ce07e29b6107df89e587dbe67387cd1c3137bf5a68f7be224367b71e4607b4f81ea7b0410d47a915ed17a72d59579eed83c796de2c778684b4e781bbe8877e7dc9d775fe21d7703944876c6f065769239d87656ba3b7610422375ae762f75835276757993917546e97a7506df3b74b531aa748f851c
  | 8, 5 => 0xa7451c10a6c36e48a69ea38aa54897d8a5131d6fa44f8f04a3bc95ada390573ea35d48d6a2dc573ea2856c09a1f93924a1227608a0cdf1f5a0580e3a9fdffdca9f665d639eb0b8559e6b37349d99e6009d88b8ae9d7dd3be9d5b548d9d4346a79cc887c49b2729919af4a6149a6fb1559a412a4699ef25fd99a889eb9980045f99563c299953801d980b9786973ed5bb971576b396f806e596d0746a96bfd52d95cf9faa95beaa3695a5e40294ba15be948ea47793ed392e92e93b1e92e0a5cc92b76c1d92251e76920cf37f9073265d904481bd8f7e85b78ed83cbc8ebcff4e8e6174548e2a5d028dbb17a38d7d2b808d6ad0bf8cf9d90f8cf5db518c564a1f
  | 8, 6 => 0xc2838668c25b793ec24a4dcbc23db30dc2054b3fc1a17268c174ce48c0b1d38bc068b8e9c05ae385c01f313fbf932072bf6ba5fcbf604b5fbf203be4bf043721be9151c1be3cff8dbdfb7090bd29a123bcfc50b1bceb6dddbca839f7bc61b383bc493651bbe65413bb73ec4ebb57e24fba7e2584b9797ea2b94a71c2b91526ddb8c5c946b87c35b6b7f3667ab7687b7fb6ec6992b6e81122b54ee1f2b5416367b36f1e86b359fd8cb2eae545b2c58594b1c03c6db1b9b89cb0ba412eb074c118afe6373aaec60e88ae9e95c5ae13f666ae0204a9ad59fbe6ad2b887fac0707d9ac040c56abb93d63ab8d39dcaae6729eaa8f5ebaa9dcb0daa9167427a87d0737
  | 8, 7 => 0xded08536de979f3fdd4e61d9dcdb46dbdc6d9039db9cc1d4db22e5a3da67937ed9ce1a0cd980a4dad92f797bd8a178c2d8a058a1d886ad6cd85ec19bd76b586dd744e4e4d6d9413cd5d1d8d7d5a17579d46d5c29d422d79ed3803890d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d220727dd1f2a976d14d2c02d12c9509d0a58c92d0a04b2ccfb0dd63cfa4cb5dcf539ec1cd087d4bccaea0ebcbf8a2e1cb82b72ccad798a1cacc134fcaada87dcaa8a944ca247a61c9c2ec3ac9a9074bc8ddcc02c88e04d1c871ab81c7bf2e41c7b2b977c77f12c8c749d4ecc5abd254c51ebd74c42f1e97c401c7bcc39c7c4bc397ce49c3951c46c31a71ffc28895cf
  | 8, 8 => 0xf4d53b27f4063ffcf4062968f3b5d1abf3a764faf3481209f2d80fa1f2721ab8f2510bcaf11ca230f110d2ecf0ed0e96f0ec9208f0cb414af0ca0198f09436cef08bbb4af023cf4bef56e089ef463ff4eeeb9debee43f5cfed407379ec06ed34eb9a0147eb9773f1eb6e52dfeb629153ea6b2033ea1cb7a9e9c11186e9b0e5b2e98d012ee955a311e90c618ae7ab06f8e7a23e5ee7919837e7484ecae682d354e6666fb2e646e807e60659a2e5e6e061e5ca1755e5b9d19ce3e7eb29e3c899bae37423f2e2b31bb3e2699555e1daa23be1b418c1e152439de05891e7e04b7191e02ff8c6dff6d8e6dfdf8bdfdfdc66f4df995cf2df752a01df632782df333469
  | 8, 9 => 0xff4ee851ff350b83fea82cddfe724f09fe02d276fdcbb131fdae81a5fd23babefc566e63fc481500fc278b8cfbb7c077fb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa15893bf9cf5244f9305a69f9073b8ff7e6f7f4f6ba45b7f65a6128f589f083f50052a3f4ea3e47
  | 9, 0 => 0xfbb07c3ff1b3c92fac905a359222e77085e9baae823aeeab6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe83d421e44343d60ba31caa44b2eaf1240227957f715d5932112859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x610c0204c033a60208601c036504300
  | 7, 0 => 0x1920b10000000000008000501c4000043402200001b28a1000000000001000000aa20200000000050001c03100000000000000000000006000000000500000070808011815480000c202c40000001041010000000001000590488000000000006000000000300000000010001a410800000000000c0000000007000000000080000000010000000000c000000000200000000018005504880000000000060000000003
  | 7, 1 => 0x14609000000041040400601824000000000000000000000100006304800002a9aa400000000000200004091000000000001c0000000006000000000200000000030018405880000071aa4000000000002000000000200000000008000000000600028022000032a821000000000000c000000000000164c02000001c0b10000000000010002a814400000000000100308849000000000000800030044000000000002
  | 7, 2 => 0x10000000000000000000020000000004000000000100006048800000102c40000000000060002c2a90000000048404000a828400004605520000230031000000a018800002ca28400006110d20000000000000000e0588000000000006004340a2000020a821000000003840400000aa2020000000005001928210000000000018000000000200265142000021a031000000000001400000000040000000001
  | 7, 3 => 0x28000000000c00000242020000055101000048210000006058800004c0aa400000000000300000070808010d0588000007208400000000000400000000028000000001000628aa40000000000000000000003800d5048800006001440000065142000002c609000000000000c000002c20200038122000001c6290000000000018000000c202003000620000180409000005935080000050244000000000003
  | 7, 4 => 0x18000000000c00071924000002904200000000000200195018800000000000800000000040000000002000c504880000000000080000000005000a82a9000010d41080000c21024000026500200000000000380000000018000002c2020000000002001800b100000c4314800000020820200000000010000000001800c1410800000b024400000000000300000090808000000001000000000040002816200
  | 7, 5 => 0x28000000000c00000000080000000000001b2821000000000001c000000000600068552000000000001000000000080000000008001641220000000000020000000000c00000000060000000000000000000080000000008000000000c006010d2000000082080800000000140000000008003010420000082201000000000000c000000000400154c9200003088a9000000000000800092084000000000003
  | 7, 6 => 0x100000000010000000000c000000000500000000008000000001000000000060006904200000000708000000000008002a982400000000000200000000010018440480000c022a400000000410100000000010009930080000648244000036504200000aa0110000000000008000000000a00610812000013280100000550388000000000008000000000200000000018001641080000000000000000000004
  | 7, 7 => 0x1a86a9000005502880000000000020003812200000000000080000000008000000000a00000000050001c051000000000001400000000040000000000000000000200000000018002aa1a4000000000002001b22a90000000000004000000820200000000030001c031000010040480000000000040000000004000000000180115450800002c828400000390d200002302a90000184058800000000000600600c5200
  | 7, 8 => 0x108080000000010006ca28400003001520000000000018001230480000000000060000000002000002a8808005904880000600aa400000000000400000000030000000001c000000000000000000040000000001800000000000000000000000000e10100000000020000204880000c018a402000000000300000000010005504880000000000060036412200000000000100000000010000000000e0000000002
  | 7, 9 => 0x200000010404000001c20000000000010000000000800d5008800000502440000000000040000000003800060088000000000008000000000200000000018000000001000000000080001812200003080b10000000000004000b0aa400000280220000000020808010d43080000caa08400000490d200000b2601000018442480000c221a40000038162000000c0110000105410800000000000a0000000004
  | 7, 10 => 0x1aa031000000000000c00030044000000000002000040b1000000000000c00000042020000000004000002a8808000000000c000a8284000046006200001302a9000000a018800002ca284000000000003000000000300000000004000000000800000021010001c82100000000384040000024202000000000400180091000000000001000000000060000006101001328a100000000000180000000008006010d200
  | 7, 11 => 0x180184454800000001c2000004904200000140b1000000000840400ca80c40000009042000000c0b1000000000000800000000060000000004000002a88080000018404000000000e003140220000000000038000000000c000000000e0000000000000328a1000000000000c0000000004003540a2000002c0910000059350800000502c400000000000100000000028000000001400000000080000000003
  | 7, 12 => 0x308080000000014000002c202004350c20000000070800000000000400000000040000104101000a82a9000000a31480000000000080000000003003084090000099400800000000000600300c1200000000000100000000004002c8244000000000002000000000100006314800000000000400310c5200000000000200000000018000000000000058d5200000000000280000000018000302c4000000000004
  | 7, 13 => 0x2c821000000000840400000000040000104101000342a900000c5058800000000000a0061101200003008a90000000000010000000000a006110d200001b28a100000d9410800000000000e00000000030000000002001804348000020880400000001210100192011000000e154800006aa0840000350d52000000000001000000000100000000006000001610100014821000000000000400000000060000000003
  | 7, 14 => 0x400000000060031504200000000000200099300800000000000e0003812200000002a88080000000008000000000c0000000006000aa011000000000000000000242020003802200000000000100000000010000000000c000000000400000000020010040480000000000080000000000001920310000115450800000002c202001641420000000000038000000000c00c018a40000600c5200
  | 8, 0 => 0x8208000000154400000000000600000c1100000004288000000354400000000000800000000070000000003800000384000000024202000000000000000000028000000001000000000080000000000000000000200000000014000000000c00000000000000000001800000000000000000006000000000200000000020000000001000002082000000000007000000908080000008400000000000a000000a100
  | 8, 1 => 0x280000154400000000000000000000010000000003000000000080000024200000000e100000000000380000410400000001c2000000000002000002a8808000000000000000242000000016100000000000100000048400000000000e00000151000000080080000000384000000102200000000000400000000020000015040000000000040000000001000000000080000000010000000000a0000000004
  | 8, 2 => 0x380000050400000000000a00000000010000007080000001544000000182200000000000400000010800000000000800000042000000000001000000000100000000014000000000e00000121000000000000800003544000000208200000000000300000000020000000000c000021a20000001001000000000002000000000000000000004000001610000000000030000000000400000000020000040100
  | 8, 3 => 0x20000000000c0000000006000010910000000070800000000001c000000000600001041000000000000000000000000000000008000000a100000000000180000000008000000000000000000010000001080000000584000000228200000005510000000000008000000000c00000000000000012100000000b080000003104000000000006000000e10000000000010000015440000000000060000000005
  | 8, 4 => 0x80000154400000000000c000000e10000000208800000000840000001802000000006100000000000180000008400000000000800000c910000000000010000000000800000000080000000004000000a880000000000000000014200000011410000000000018000000000000000000060000000003000000000100000154400000021a2000000002101000000000380000000008000000c2000000000007
  | 8, 5 => 0x70800000000000400000000080000002100000000000380000000010000000000e00000000020000000001800000000100000212200000000610100000000008000000001c000000000e0000000001000000108080000454400000019220000000000010000009080000003104000000000002000000000700000000038000000000c0000208200000011510000000010808000002840000000042000000012100
  | 8, 6 => 0x18404000000000200000161000000000000000000000180000000000000000000300000050800000001840400000000080000006100000004288000000000004000000000a00000000030000000001000000284000000004200000001210000000030800000015440000000000060000054100000000000080000000014000000000e0000101100000000308000000100400000002c2000000000002
  | 8, 7 => 0x8000030440000000000080000000003000000308000000008404000000000e000000000700000000008000000000c0000000000000000000000000010808000005840400002082000000105100000000000100000028400000000000c0000000007000000108000000324400000001c200000010c100000006288000000100404000001c202000000000500000000018000000000000000822000000000001
  | 8, 8 => 0x20000001840000000aa200000000000100000000018000025440000000000040000000006000000b0808000000001c000002c2000000015100000000000100000008404000000000a000001210000000000038000005840000002082000000000001000008088000000008400000000000800000000020000005080000000584000000000002000000610000000000010000000000400000000080000000003
  | 8, 9 => 0x3800000584000000000002000010410000000000018000000840000000000020000000002000000b0800000030440000001022000000104100000000b08080000350400000000000600000c510000000000018000000000c000000000c000000210000000600800000000000c0000000006000000610100000000010000000000000000000020000006101000008208080000000004000002c20200000c0100
  | 8, 10 => 0x100000000008000002c200000000000200000030800000000001800000000020000000001000000000180000000004000000000800000c51010000000001800000000100000000000000000000600000000030000000000400002082020000000002000000b080000000000140000000008000010410100000000018000041040000000000020000000005000008208080000018404000000000e0000000003
  | 8, 11 => 0x908000000008400000002c2020000000001000000000000000000008000000000e0000006100000002a88000000324400000000000400001041000000005080000000000180000024200000000e10000000000000000041040000000000000000016101000000000200000048400000001c20000000061000000000002800000584040000014200000000000100000868800000040040000000000000000002100
  | 8, 12 => 0x18000000001000001aa2000000000002000002a88080000058400000000000e000000000700000070808000000000400001aa2000000000001000000000180000000008000002c200000010410100000050800000000000c000002c20000000000000000082080800001544000000000006000000610000000000028000020440000000000020000104100000000000100000038400000000000e0000000002
  | 8, 13 => 0x18000000001c000022820000000000040000000001000000000140000180200000000e101000002a88000000050400000001c20000000000010000001080000000000180000000006000000000000000090800000000000400000aa200000000a1000000000001000000384000000200200000000000100000000000000005040000000000020000000004000000708000000410404000000c2000000000001
  | 8, 14 => 0x708000000000000000000000600000000000000001080000000184000000000000000000000400000000010000000000400000000040000000002000004a8800000000001c00002082000000000002000008a8800000004840000001882000000000000000000000200000154404000000000e0000016100000000000100000154404000001c202000005510000000090808000041040000000042000000000000
  | 8, 15 => 0x9080000003004000000000008000000e10000000208800000004840000000000020000012100000000000180000028400000002420000000000010000005080000004104000000000000000005510000000828800000000840000000142000000006100000008208000000154400000000000800000c91000000001080800000584000000000004000000000400000090808000001840000000802000000000000
  | 8, 16 => 0x800002044000000000002000010d100000006a08000000150400000000000a00000000040000062880000004044000000218200000005510100000820800000002840000000000040000105100000002a88080000048404000001c202000000610000000000008000043040000000aa20000000000030000000000800000384040000000002000000000100000000010000000000400000242020000109100
  | 8, 17 => 0x18000010040000000000060000000003000004a88000000018400000021a2000000000005000006a88000000000010000000000600000151000000000002000000000000000000004000000000700000010800000000000c00000242000000016100000002a8808000000000800000000080000055100000004288000000058400000001c202000000610000000000018000030440000000042000000000006
  | 8, 18 => 0x80000055100000000908080000410400000000000a0000006100000000000300000350400000018a2000000006100000006288000000038400000002420000000161000000000003800000000100000000002000000000400000000008000015440000000242000000000001000000000080000038400000000c202000000e100
  | 9, 0 => 0x4000000000200000000010000000000000000000000000000002000000000100000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 5 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 7 => checkCutEntry dom_107 roots_107 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 27 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 27 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 397 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 397 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 396 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 396 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920932414130283273934590705664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100742__k11_aux

theorem PEqualNP.Outside.V_meta_100742__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932414130283273934590705664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932414130283273934590705664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100742__k11_aux.upper, PEqualNP.Outside.V_meta_100742__k11_aux.lower⟩
