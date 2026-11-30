import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112919__k12_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_88 : Nat := 0x10101010000000001010101
def goal_88 : Nat := 0xffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000
def roots_88 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_105 : Nat := 0x303000003030000030300000303
def goal_105 : Nat := 0xffaaffaaff00ff00ff00ff0000000000ffaaffaaff00ff00ff00ff0000000000
def roots_105 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffffff00ffffff00ff000000ffffff00ffffff00ffffff00ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffccffccff00ff00ff00ff0000000000ffccffccff00ff00ff00ff0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffaaaaffff0000ffff000000000000ffffaaaaffff0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffff0000ffff000000000000ffffccccffff0000ffff000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffffc0ff000000ffffffc0ff000000ffffffc0ff000000ffffffc0ff000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xeeeeeeeea0a0a0a0c0c0c0c000000000eeeeeeeea0a0a0a0c0c0c0c000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffeeffeeff00ff00ff00ff0000000000ffeeffeeff00ff00ff00ff0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffaaffaaffa0ffa0ff00ff0000000000ffaaffaaffa0ffa0ff00ff0000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaffffff00ffffff00ff000000ffffffaaffffff00ffffff00ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffffffa0ffffffa0ff000000ff000000ffffffa0ffffffa0ff000000ff000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffccffccff00ff00ffc0ffc000000000ffccffccff00ff00ffc0ffc000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffeeeeffff0000ffff000000000000ffffeeeeffff0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffaaaaffffa0a0ffff000000000000ffffaaaaffffa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccffff0000ffffc0c000000000ffffccccffff0000ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00ffffff00ff000000ffffffccffffff00ffffff00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffeeffeeffa0ffa0ffc0ffc000000000ffeeffeeffa0ffa0ffc0ffc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffeeffffff00ffffff00ff000000ffffffeeffffff00ffffff00ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaffffffa0ffffff00ff000000ffffffaaffffffa0ffffff00ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffeeeeffffa0a0ffffc0c000000000ffffeeeeffffa0a0ffffc0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffffff00ffffffc0ff000000ffffffccffffff00ffffffc0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffeeffffffa0ffffffc0ff000000ffffffeeffffffa0ffffffc0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

def isoMv_88 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_88 : Lower dom_88 roots_88 goal_88 4 :=
  lower_iso isoMv_88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56

namespace S_105
def pairsG : List (Nat × Nat) := [(8, 40), (8, 72), (9, 41), (9, 73), (32, 40), (33, 41), (33, 97), (64, 72), (65, 73), (65, 97), (96, 97), (96, 104)]
def r1sG : List Nat := [8, 8, 9, 9, 32, 33, 33, 64, 65, 65, 96, 96]
def r2sG : List Nat := [40, 72, 41, 73, 40, 41, 97, 72, 73, 97, 97, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36323635316776, 71507470526536]
def xsM : List Nat := roots_105.map (· &&& dom_105)
def goalM : Nat := goal_105 &&& dom_105
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6a9194e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c000000030000000300000003000000030080800000808000008080000080b03000003030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 106 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7000f36cf80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe759bf76cfca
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_105 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_105 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_105 == dom_105) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_105 goalM u ys) : RunD dom_105 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_105 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_105 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_105 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_105 roots_105 goal_105 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_105 goal_105 := by
    have h0 : isConstB dom_105 goal_105 = false := by decide +kernel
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

end S_105

theorem low_105 : Lower dom_105 roots_105 goal_105 5 := S_105.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101000000000101010100000000, 8, 40)] (by decide +kernel) (by decide +kernel) low_88

def isoMv_106 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_106 : Lower dom_106 roots_106 goal_106 5 :=
  lower_iso isoMv_106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105

def isoMv_113 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_iso isoMv_113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105

def isoMv_114 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 36, 38), (0x5050505050505050, 34, 38)] (by decide +kernel) (by decide +kernel) low_56

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (37, 39), (37, 101), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (70, 71), (70, 102), (96, 97), (96, 98), (100, 101), (100, 102)]
def r1sG : List Nat := [5, 6, 7, 7, 33, 34, 34, 35, 35, 36, 37, 37, 65, 65, 66, 67, 67, 68, 70, 70, 96, 96, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 97, 38, 98, 39, 99, 38, 39, 101, 69, 97, 98, 71, 99, 69, 71, 102, 97, 98, 101, 102]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [38514102191398, 73697937401413]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000a0a00000a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_106

theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000303000003030, 65, 69)] (by decide +kernel) (by decide +kernel) low_105

namespace S_121
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (16, 24), (16, 48), (16, 80), (17, 25), (17, 49), (17, 81), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (64, 72), (64, 80), (65, 73), (65, 81), (65, 97), (96, 97), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 8, 8, 9, 9, 9, 16, 16, 16, 17, 17, 17, 32, 32, 33, 33, 33, 64, 64, 65, 65, 65, 96, 96, 96]
def r2sG : List Nat := [24, 40, 72, 25, 41, 73, 24, 48, 80, 25, 49, 81, 40, 48, 41, 49, 97, 72, 80, 73, 81, 97, 97, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18730909181976, 105627227607088, 71507200972872, 71610145450081, 105626690728016, 18004656593200, 36322826786856, 71541425969232, 105592867866664, 105592330987592, 105832577505377, 105832442763361, 105695005907041]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 12
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe730567d98d539f58b04935e854edd0b72e9183c56bb3b0a2466f6bd224c6e8221cd39ef1c17839c183c2d810e562f1a
  | 6, 0 => 0xd5ba44c891d1ebf3805f60747aa9aa216966c9c1590656825267755a45c27d023b0c626d0d96fa97
  | 7, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c000003030000030300000303000003038080808080808080000000000000003030303000000000303030300000000c0c00000c0c00000c0c00000c0c000101010101010101010101010101010100c000c000c000c000c000c000c000f030303030303030000000000000000
  | 0, 1 => 0xc0c0c000c0c0c000c0c0c000c0c0c03030303030003000303030303000300c0c0c0c0c0c0c0c0c0c0c0c00000000010001000100010001000100010001c0c08080c0c00000c0c08080c0c00030203020302030203020302030203020000000000000000c0c0c0c0c0c0c0e020202020202020202020202020202
  | 0, 2 => 0x303030303030000030303030303000000000000c0c0c0c000000000c0c0c0f030302030303020303030203030302
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x246744540480ce0501147301404404c0523c670159cd19d0060106760140458ce050248351d40920d015010e6015404188205
  | 6, 0, 0 => 0x10674015a419d0060106a3814041a02050106710148351d006910674018033a220523c6740180419c055
  | 7, 0, 0 => 0x419d005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ffffc0fc700001c1f0000007e0718c71fffff81fe0000
  | 0, 1 => 0x7fff07c0ffffe001c631c000e7e00e738fc03fffe39ce38
  | 0, 2 => 0x707ff007c1ffe39cfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x45293fbad40d8f21041e1f4928a57e4e18c71eeb5b01ff0924
  | 0, 1 => 0xcf7ffffafdbfffffb6d042180baf7ecbef79fc01edb679ce38
  | 0, 2 => 0x7d7ff6c3c16dbffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 24
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1f7c8a2b
  | 5, 0 => 0xd5ba44c8c9929708af04d412aae6fcc6805f60747d9f32d17aa9aa216966c9c161b6ef865398bc5145c27d0245232f143cc8b9943069b10529fa3bf02439a03d180baf7d0d96fa970d7b7fd30cc7e4220b1ce2e80ad4a33c0a366b2f02b93fe8
  | 6, 0 => 0xe6b79aa5d3013917420dbfcf3e89ddc72d7be47222f9c7f41579c2810f7b0862040e0671
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x48a61a5000920a3244
  | 6, 0 => 0x26a0459
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 1 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 4 => checkCutEntry dom_105 roots_105 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 8 := S_121.noCircuit

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_110 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_115 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107

def isoMv_117 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_122 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 8 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 40), (8, 72), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 40), (33, 41), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 38), (36, 44), (37, 39), (37, 45), (37, 101), (64, 72), (65, 69), (65, 73), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (68, 76), (70, 71), (70, 78), (70, 102), (96, 97), (96, 98), (96, 104), (100, 101), (100, 102), (100, 108)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 70, 70, 70, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 40, 72, 41, 73, 42, 74, 43, 75, 44, 76, 45, 77, 46, 78, 47, 79, 40, 41, 97, 38, 42, 98, 39, 43, 99, 38, 44, 39, 45, 101, 72, 69, 73, 97, 74, 98, 71, 75, 99, 69, 76, 71, 78, 102, 97, 98, 104, 101, 102, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [73826786420293, 40738944067112, 38548461930536, 37444655334694, 73732328859720, 73817859303521, 38548508395560, 110016180922440, 73732297205317, 110012422768936, 77030863743048, 40738895317544, 77117268247846]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 3
  | 6 => 33
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff70be99b89f92c63224cfee
  | 6, 0 => 0xf6403f08dffc7207d5e46428cc33f5d4c970d451c5c33eadb090f9d59bce82d49a7099868e5fe96987f61f4580de59d27cbee27372de74f771c07b1f6e24c9856d8672396cadb89e6bd49741691f10d85b2ea9d559596e355619d6d84a0926bb4701a5d141ecd2d441bf8ff0295883062721e01d1700baa211ebe7a505052e5e03679b17
  | 7, 0 => 0xebaa5577b0028674a54a46d9825c72ab8166842f7974cc85796ac1ab6bd497413eea6ff43cb3cd0b39b575da2e54f1832c92a79027bad6fd277dd4931c7fdeee1a971b4c0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0eeee0000aaaa0000cccc00000000ffff000000000000ffff00000000fff00000fff00000fff00000fff0ffaa0000ffaa0000ff000000ff00cccc0000cccc0000cccc0000ccccffff0000ffff0000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0f00000000ffff000000000000ffffffff0000ffff0000ffff00000000aaaa0000aaaa0000aaaa0000aaaaffff000000000000000000000000cccc000000000000cccc00000000aaaa0000aaaa0000000000000000
  | 0, 2 => 0xffff0000ff000000000000000000aaaa0000aaaa0000ffff0000ffff3333000033330000333300003333555500005555000000000000000055550000555500005555000055550000000000000000ffff0000ffffffcc0000ffcc0000ffcc0000ffccffaa0000ffaa0000ffaa0000ffaa
  | 0, 3 => 0xffff0000ff000000ffff0000ff00ffff0000cccc0000ffff0000ccccffff0000f0f00000f0f00000f0f0000f0000000f0000000f0000000fffcc000000000000ffcc00000000cccc0000ffff0000cccc0000ffff0033000000330000003300000033ffff0000ff000000ff000000ff00
  | 0, 4 => 0xeeee0000eeee0000eeee0000eeeeffff0000aaaa0000ffff0000aaaaffff0000f0f00000ffff0000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1031c900860041c614050040c20405
  | 6, 0, 0 => 0x440719501801c604b34060041c604051801060533c060040c704021801071894c060121071892d8010604f00860041c6240218044718b34060031c12cd0180407181340600604b3cd01801c624b340600704b38d01803071812ca6
  | 6, 0, 1 => 0x41c64d501801101c13806004087181018010704b700600404b38f018011b1c62c0600718b54d01801c605334060121c604b35801c668b34060041c62d901846071812c071071812c05dc01111c6008601610718101801031c14c06
  | 6, 0, 2 => 0x1077412c06
  | 7, 0, 0 => 0x1071a204b01e11071812c070041c604b01840c71812c078041c604b01c01c604b34060040c704b01801101c604061101c604b01d21071812c070041812cf019f1071812c070041c624b01841c604b00a70041c12ce019e1071812c07
  | 7, 0, 1 => 0x3041c604b01c01071814c06
  | 8, 0, 0 => 0x1071812c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffc38f803e00ff00f001ce07e000003f0003fff00000e3e00f803ffffc00738000ffff0039f007e3c3c3bffffc00000000
  | 0, 1 => 0xffffffffc0003c707fc1ff00ff003fff0003fffffffffffff00000001cee71b33337f0000000000000000007e0000000073800000000
  | 0, 2 => 0xfc0000000000000073bfffffffffc60ff81c3c3c7ff8c400000000ffe3118e4cccc800003ffffffff039f007e3ffff80073b9c6ffffd
  | 0, 3 => 0xfc000fffffffc3fe7c3ffff0f0effe00f803fc03c707fc1ff000000000007e0000000fffc1f8ffffffc60ff81c00007f0000000ffff0
  | 0, 4 => 0xe7fb9fefcfcffc1ceffff33337ff803fffff00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x91495524ffffc38f90be48ff00f6ebeeaff36363ff84a3fff55556f3ed7fb6fffffed7f7f597ffff94b9f02fe3c3c3bffffe124aaaa9
  | 0, 1 => 0x6eb6aadb00003c706f41b700ff001ed70002aaaa7fffffffffffff24bcee71b33337f84a2124000004a1202fe14141892f3a10488889
  | 0, 2 => 0xff5bd8492aaa8092f3bfdfddddfb460fd01c3c3c76d0c402022220db43118e4cccc800001edb55556dbdf57fefffffad7f7fdd7ffffd
  | 0, 3 => 0xff5bdfffffffdbfe7e3ffff5f5efff6afdb3fc03c304a012400000da1207fed555592ffdcbf8fafaf2420a801000007fd6f75b7ffff0
  | 0, 4 => 0x1beffbbfefcfcffebeeffff7777fffdabfffff55f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 6 => 35
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xea169355e3185a13d4bb51d0cabea4f0c03ef3ceb8d61784b0028674ad1638eda5a6347d887b28158834ac4684aa63cb8166842f75e6d6c471347ed74f1066ed49331d91468b0630459a9f6644fa0ee941f785613eea6ff43cb3cd0b3bb6c6f53506198d2c92a790277dd4931a971b4c180cbea814d568a3129ec5ba11d6fcd1027da03f01ef1ff70071c7a9
  | 7, 0 => 0xc224757b9ce3352696692c988d034d138425b93b7ef30aa0552177dd4d5615d9459ad36636d61ca9204bc7c70ff5fcaa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xca05b699309480301640609
  | 6, 1 => 0x0
  | 7, 0 => 0x48a01ba8b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 4 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 5 => checkCutEntry dom_105 roots_105 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_122

theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 65, 69)] (by decide +kernel) (by decide +kernel) low_121

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 9 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

def isoMv_126 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 9 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (16, 80), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 40), (32, 48), (33, 41), (33, 49), (33, 97), (34, 38), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (37, 101), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 76), (68, 84), (70, 71), (70, 78), (70, 86), (70, 102), (96, 97), (96, 98), (96, 104), (96, 112), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 64, 64, 65, 65, 65, 65, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 96, 96, 96, 96, 100, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 24, 40, 72, 25, 41, 73, 26, 42, 74, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 48, 80, 25, 49, 81, 26, 50, 82, 27, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 40, 48, 41, 49, 97, 38, 42, 50, 98, 39, 43, 51, 99, 38, 44, 52, 39, 45, 53, 101, 72, 80, 69, 73, 81, 97, 74, 82, 98, 71, 75, 83, 99, 69, 76, 84, 71, 78, 86, 102, 97, 98, 104, 112, 101, 102, 108, 116]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [40746743765032, 73826786420293, 110240106431841, 77064854575184, 38548460233254, 77026333890888, 20938555926552, 110102113756770, 110051077476400, 40772378696240, 105600954542152, 38582821668134, 110050572316752, 25354872825880, 37444655334694, 73732094695496, 110016717735976, 110016764201000, 110050540662864, 73817859303521, 110045906409776, 73732297205317, 16557724222744, 38581945505840, 38548508395571, 73766656943685, 110051123941424, 38564765506608, 22042362719000, 110016212576328, 110381284803880, 40833382696998, 77116394186850, 77117268247846, 110016212578376, 77254166458437, 25353816124444, 77254166456389, 24249975908632, 110011885889864, 40833382699046, 110381049922856, 110015976314920, 38548508397611, 73732328859731, 77064854575173, 110050540662808, 25354874931224, 110007590988360, 73766319495248, 38581945505872, 40746743765030, 40780968761382, 16557355123992, 16557353084456, 16558779805720, 110051123939376, 77030629578821, 73766319691873, 73817859303522, 38530539985960, 37478138976560, 110051076360216, 25387942102296, 110016716621848, 25353782372888, 38582821670960, 38547722606632, 73732094695521, 25387940062744, 110016180922392]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 11
  | 6 => 162
  | 7 => 1029
  | 8 => 1241
  | 9 => 264
  | 10 => 19
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe352aed26d9fa5525da0271d5b3010e4526954384af866d13f96f8c126da09ab1f46dcca0c702d7f009588d3
  | 6, 0 => 0x284ec17f270654c625eb636825c1664e23ab523f2279b9432128fffc204a382720424de01fcf6dd31fb16e8e1f61d60c1f51f5cc1e878d351e680d1b1c7600051c70b8f51bcaa0c91b63753b1a61993319bbdf70191ac69f18bd3d481674a5db164065301490fe231462760b13d41d5813cc3ce512d508cf12826694127c9145123192ec114bde59113e7d7f1102d24f10b98b2110654a2c0c23e4dc0be2698a0b478cc40b09b0f00ae680a20aa9a6e70a28885409c99069097dadd7094d47590949201c0818bd11079f6b06077a2a5b076f466f073a0f710716176d06be2511062588f00463db1703c1edc103820fbd038026ab02ea2146027eb4ab01135d00
  | 6, 1 => 0x6716ca89649426d562e6fa706185ac1e616e79615fdc88255f3e0d365d5cbdb75b7ca9125a0612cf59b568b25974660457c02ff857af2cad526954385267d9445169d1e04f8ccf644c62dc0a4c4413164b850b924ac3b2a54aa13a4e49426c2548923c024877c53b487742a345bda4a64420f4f243fd8e49436e44b14243ad1340e31918403fd1a83f7ce25a3f3a73523e6448483cd8929c3cc0ff2d3b77369738cba15b384fb2d138472d903672476e3526ca6033bc7a3e32dc32e031eaa79231e7a27d31ddffea31903be330748a4c2fe75a812fadb0e12eaf39092eaa82a02d96e1ff2c56bb9e2be0167f2bdba77d2b68fd6e2a7d598d29a73fab28b190a1
  | 6, 2 => 0xdf4548b4db7a88d2d7c59e6bd1238910be4b0694bd6dfbc0b4f43f81b0a4f165abff6ce3a70399c1a0202c6e9c68fb389c45f79599a5bf058cca099087b65efa87753354845ed3f9842779bf836f26ba78a7d8dc788c299372ed44c37295cff7727c8ce96fea996a6ec9c5546e3c50f36e2aaa336ccfa9656c70c8fd6adbf86e686c709867e46a97
  | 7, 0 => 0x44221920439a02f040c5122040275b203ee29bd03e859d703ad14a8038babea037118d60370e3490367dbc9034cf94f03301fd1030a3d3c02f1d75002ef53d002cd6c3e02cd3e6c02c173fa02b46e3e02b2b07102aea3b702a1a3fa0290229f028603a1027ed708027a54430277558b02766fb80260c1f80258010c02243f150223d348020280b801f652cb01f4b32101f0cec301ccc11301ca88d601c8638e01a538c601a2334d01a1dc02018a0613018192c90165591f014d86340144dbe700d6cd5c00c0e9d500b112c900aff34200acfcac00a5fcc60095962a008026de0079490000645e070042e94c00425a84003959e700200a4900177030000cc878
  | 7, 1 => 0x91364df0912fb49091199df090bc32608eb0c0e08e5f27008c6daca086b563408642742085206a008454c4a083b8f71083a35fd082150f3080d0c8307ed8f7b07e3710107e14dd307d11c1407cef79107cd317507c7b00107bfa03907a0418907981cc5076c17c307131d3e06fadb3706d10ffe06c5e94a06b9fc6d06a44f6206a3698f06a04a3f069459e30647031a062e04e30624882e0621ac21061eac7f061bdd13060a70e005f41bc905ebd5be05e1b019059daf450591e8dd058227a30576bfb90574ad97055a94d3054f435e053dd2cb0539be200515c8f9050dac2804dec94f04bcbf7d049cac28049558240491d40e0478fe6f044f3973044cdf8a
  | 7, 2 => 0xe36f3610e1f45970dd1ea4a0dcd85b90d9a0b670d8458ae0d806eac0d780f770d38ade80d33c92a0d14cfb70d0e386a0cfd9da20ce29cac0cda19d20cac2dd50ca9c62d0c90b4e10c804cc60c7269c80c38b7fe0c33d3990c3136010c1620b20c1223db0bef99190bcdde240bb9a8660b718f020b5efe8d0b470dea0b3dd2f60b37ca880af24c9f0ae562570ad09f050abd3c070a7fcfd80a65c70a0a60ffa30a5e85420a4ce4bb0a38fadf0a376ab70a2602cc0a204a410a09f98a0a06962f0a00925c09f733ac09dee84d09dd1ce309d5282d09d3d85909caa91c09c8e8ab09c5d541098f4acd0974735a09739039094304e4093aa5ff093a22cc091f150a
  | 7, 3 => 0x13d60a1a13c756dd13a1e070136f776c135e331f1317537f1314a69c12e5450b12ac21e412672d86125bce7b11ec136211d47ec011bfd7f911a9ffa6119c5fc511616cce114ad0c51149345d1145efb811364d7a10eecad510b48f0b10a360f6107c1df8107bc54a10798f91106acf591052b31b104b83df1039515a102bb336101d2c471014d1250fd47b9e0fb2b0c70fa62df80f8496f40f71a10f0f716d090f64946d0f6468250f5a5e860f4957f70f25c6c90f22a4fe0f1a036b0f15df080f10fa100f08e5ec0ee7196e0ee4a87e0ee2cf200ecee6580ec799540ec71f520e9f67dc0e9d00400e8b619a0e88d7170e7ab9df0e6c6dd50e5d49260e5a41ea
  | 7, 4 => 0x19cfc72e19b2157319612e8c194c5642194a3e78192566b6190b833d18f9ba5e18e23ceb18d9ded118c7915d189e91a01872e7ff18725c4e185cfd22181091de180df40017f1bef717b8f2e117b669dd17b16841179a8f291791bd01178fc4e817836d24176caf26172b4f641715bdc317147b47170a77011704baa816eac93016bb572016acf149168684ef167d5644166b80aa163f36ff15f51a2615e1007b15c13a2d1584ae5b156fadbd15639fe0154e8be51526412f15157cdb150aeedd150563e114e8e7f314e7b12514e2dc0014b6187514a1eb22149c6ed4149978a8148b08791473316b1455061e1449797f143c9855142ec3d71427d32413e21db1
  | 7, 5 => 0x1ffd88511febe6b61fe79cfc1fb36d5f1f95834f1f7cb4521f53d6191f33314f1f1b72971f0c11191f0041191ef623531edd99bf1ed5ab271ed15e401eb8397b1e91647b1e5a9f061e57f94f1e56130c1de6ec0d1dd7e4cb1dc157b71db797841d919cbc1d8d4b1b1d7b086c1d7950191d79082f1d6e5ea71d603b3b1d3f05351d17ee9a1d0f099a1cd6f0981cca259a1cc076511c97be461c6904a91c57b3631c53af3e1c4a71e61c40295e1c03ac0c1be0271e1bc263981bbb78861ba74b331b6bf6a91b3c86e51b226d581b1ebe351b1511151ada57491a98d2921a976b191a8b3fa41a8789181a76ba321a70c3831a5ee5211a4378841a1ec76119e7afdc
  | 7, 6 => 0x27035a9726f5ea6d26e62bf626db6b5c26b0078e2670f430266a42872650b5b826373438262201ef25e8260b25d89e1425d79fe425b64a6c25951b88257f8a9a25730f95252c6292252bc1a5249062552463d666245c2b0d244db3402426018e240a848123fffe8223fc8e7b23e0673623bf001f23a121f8237ba96c2378a2d4235d54702350b3992301ec2a22f5fd9722dae51322a8fd612296ce82227aa9c922796c3a2241e6f62230a5b421d5dd8821b7718d21aaa60d21614838215a8b132150ce4f212616c921250b40212341c12122997a20d5273f20c4b81d20b7e7b9208212d2207c585720530d5020458fef20322e37202f19a7201fbc65200a3cfc
  | 7, 7 => 0x2ed2bfb12ecd71ef2e86c0c72e82264b2e820df52e08b56c2dd38f1a2db7334b2dac39eb2d99e9732d96e1ff2d0876ff2ce9a92a2cde1b4a2ca516f52c8b9c212c31c2a32c2c7d5c2c26a83c2c056f792bb95b4b2ba6d8c12ba589fc2b83777c2b7dd2672b44669d2af99b762ae289f82ad17a1a2acb58342ac775d52aba9abd2a9e8a232a8dd3362a8185792a79463b2a6eb2e92a459d3d2a3cb1162a2392d52a13161829d305ee29c2155f29c019e8299c2e932968f3a1294c8ec7293e1807290eb7b028d86db828d756c328b2f198288e70da287c36ce286a02a2284305c72825068227ebf9f627b92dba27a8a3432791e23b277453c02765306d27236d46
  | 7, 8 => 0x37c854d0379390e2378282f7377dac0d377d06d9376bf1633759b503374779a8372f1a0b371e1a9436f0a61d36bc9910368a533736537dec36478da8363a484436357d9a36189e35360c98b43600c51235ffa64e35e5577f35d9e25435a5814c35a12c193561e88d3526fc523526394b351dd8003518a9af350ae57734b1374834675355345aa66433d7477c33c6e66333c2e153339e9403339bc06e331a7fd1330a15983309fad332e017ce328beb25327e96cc3240656d323e5a1031e7e4cd31b130da31a6ae6e314083c1310d227230c2828a30c1c72530908f933058072b2fe7a1712fcf34522fc3efaa2f847bef2f43f3242f1804272efbac882ed2de01
  | 7, 9 => 0x42f61f5842e0ee6b42bbfaa0428b4c2442662cdb421469e24202079041f58e5b41c3873241bc4403419f51ae41596acf4152df554139196f40fa6f1540f1fbf4408035d74077372e402cb4c23fc1b49c3f9bcdb03f9951973f8edfa43f13521f3f0a73173ef455df3eeda8333ecdafa53eb8a6e73e7f7e573e70e6923e7036cb3dc058523dbd65103db195103da5537e3d86bc953d79de1c3d52a2a63d2c70f83d149ccc3c5e64023c42f0b33c2e3a943bb0ed453b467fb23ae9845b3a716f373a6100dc3a589ac139d7f60739d3c14f3990694339846554397ad5c63942a66639088b1c38e7a2f538d7fbca38b3792c388fc794385c8a5e380140bd37caec1c
  | 7, 10 => 0x4de171804dd639f84dcd6b2c4dc5993f4dc349c04d33d6974d0d14c24cffe4e94cab055f4c449f474bc652d04bb2d6e24b9f5c4b4b97f06f4b6cedfa4b4603b34b432d2b4b142f434b01791c4a8ec17e4a7ae88e4a5505854a50bb654a2cee6f4a242a9449fcd1a649fa7e3249f8f5ac49da9e4849bbacd749658b0749652e4f4946d80348dfca6c48d4e04848c0329748b9e54947ffcf2647b9128a47ad7fe7479dedef47841d93474ec6fd470ae53746c98ff746c4a08746c0021e469552bb466c7a1546371e0a4628713e45c518cc45760c6d4548b3de45340d5c44d355e6449ccc024429b3b244264ff443e8e64c43c69c94434e2aa443291a7f42f8b0db
  | 7, 11 => 0x59a6c97e596927fd594311d458b7ac90583bfb33582c29bd582720d557f5388457bb2975579133bd573582b757012b0c56f7fd3756ee6bdc56e1778d5670ff13566f0864563e93ca5637a67c562f0004561c132256147a885595219d557ee32a557ddcfb556ea647556872b854e8f84054a81ef6545c06b55450d477541c8c3653c636b25383002a537fb070536caf95535b10ef530a146a52a1a7825298675d527bf73e5272377f51f3d5ae5162d14a515bae7f5156b5d051411a54510cdfe650eda2fb50bc7e4750bbfe695011fc48501016324ff114b24fa04e5a4f9597ff4f8191bd4f734c474f5a1f4e4f5379494f06b3084e9d71184e4b113c4defc4a7
  | 7, 12 => 0x6977eaa76971e32f696cd90a6923f7df690d253f68a1f4f4685f3da96825c5936812d75a672294b36713ffc666b353ca663b59d66634b6bb6571a584654af0d0652ba25b64fec8fc64fc5cca64b5d93864a8d4346487b057645c3a916459df31642dfff863c8e9d163b316d2639d19c362f4f83662ef211162ed6a02628f89c6624287f9622e5461622d37e56214667161a89b6d614536b461167c74602ce55a5fe3099a5fabc30c5f7c299d5ec7fe5f5eab72c85ea4d5365ea2df2f5dd63df95d8c8f865d69fade5d42dfff5d2fe09d5d21a0015cec663d5cd88d125c38108c5c0215915bf29a2f5bd061445b0e71645ae82d7f5a29021e59d576b559aea150
  | 7, 13 => 0x7cd127ce7c84428c7c70ba457c675d177c5a7bd77b53c7697b38e2c37b376d297b20e0a67ac6424f78e4a7e478c551ab77b4f7f5777194f677616308770e6711760c469475747bb97572a6187572a5f8755485db7509719874fefc0474944fce74453f6c73f9ca9e73abf0b2734f90627296821c7268486c7229ca6671f71637717c4a2770f68d1170d40c7e708e97077008ceb46e8dd9dd6e51a2516e2d34196de202ef6da4b6b16d639b346cf2899a6c8c37806c6245846c5fa39b6c57b67a6bf26c3b6bdbd4dd6bcffec66bbc8ddb6b8fd1106b0dcb8d6b0337776afee7bd6aeef31c6ae04da16ad8ec616a2753f26a1d961469f64cb66995df2d698b6221
  | 7, 14 => 0x9a84441c98bfcc8a9808d3d99771491d9622e8ed961f882595cbce2e95b96ef4958e47e9953da59694ebe35b9475f9ce945f0bea93c8e8469320ec9b910e3eb790ca0b8a90afff099001f5868fe372f58fd4cf248f9471b98f86600e8f0f2f598efd55cd8ecdf8a78e1b44088e0f95cd8dcc7ed88dc931fe8d19e6c38bf01a018bda0ab08a829c0f8923d63388a0fcec884c84218756bb30875463b786c210e78682ef768618a7bf85a7ea86859a8281851290ec84aaa4028467411183c10ff18367d55b8289877f81c7f524819336ab8167ef5980de562780cca1888087d4aa8041799d7ff7835e7f3d85c17e81a4587e7202217e2435927e0c42f07d338af4
  | 7, 15 => 0xdd4ccc80dce213a0db17eda7da228e91da147289d80f7d10d63f7ce8d4917f37ce42e1b1cd2dcdf1cc88d239cc7983f8cbd4bf1eca885268ca5d2b1fc7b48f45c7427486c6004f2dc40d544dbedc032dbca69870bc8e515cbc03c983b7548091b6f12767b689e007b5e862b3b3257415b3180fd9b31433afb2a726c6b1f167cab13e5b66b092afc7b0403af1b005f061aefb3662aeb8e25aadef8ec6acf4884eac4425a5ab9c15b1aa2340eba804e788a7692056a734995ea6a0fe96a6349a87a5e5c40ba47ab951a42c3976a35c7faaa31d6a7fa24c6a88a1e3deb6a0a01099a01a90269fe5ef2b9f137e679ed021819cf1dfde9c7e070c9bde07429ab53bcf
  | 7, 16 => 0xf28c6b86ebe35851e13e721bdf4548b4dd80ecc9
  | 8, 0 => 0x46c56c70448ded90436615303e2399003d7255d03ca181903c6dc5e03b150bf038352f7037b4cd503797a0c0371d870034fd8c7034e8dbb034dd2330347b701033985bf031c8f54031126b802bee3e702beadd402b967a602af43bc02a78e88029ffe8d0254d59a021c800f020b2fe501fcb17901f4609401edaa3801d9bbc601c7a855019c3c4701923ecb0187ef96017e2c4c017c1d18015a22bb01520e14013ead51012102db00f8399d00ed4a6800e7b65500d8130100d4c33e00b9ea4b00abc856009e5db2009d8c03009b586d009598cf00937bcf00912c040090786c008cadbf0077fe400067cabe005edeb8004bc68800433fa4003959e70021eb11
  | 8, 1 => 0x83f8c54083c92480835595b082ceebc0820d8fd081e128c081c8abb080f2b7a07fd99ae07d0575007c1d11407b3f6a507b04cce07af0c0b07aa357f07a43e71079fc8e6079bf50807968c15078fc788078622e707814c27075d56cf0744d8c90742937f073e208f072b6862071541100713e66007123fa407020bcc06fe94a506ed39b406ec847506e4e71c06b4c0aa06a328d30681cf710680968406662437065201770613b4b4060f84f0060c65ee05f4218605f22f5105eed4b805dd2ccd05d3e98605a8ae0f059d1bf805932095058e2daf055a94d305524238054369d1053623710531292b04e8498504dec94f04cc440804923dcd0486e268047956e3
  | 8, 2 => 0xc555e320c38dc840c25eded0c1956010c1620b20c115d1c0c0e7c7e0c0248a50bce3a5c0bc224ad0bb5e6150b985ce70b96cd0a0b8a50a60b875eca0b5cbb460b4e3eea0b37ca880b27ffce0b25606c0b197c1e0b087fb40af6d4f80af4719c0ad12d7c0abe54c90aa384860a8682730a81d1e60a7efb4e0a6d19820a5b38270a4ceae00a3cd9290a3cd51e0a3c64b50a2e511809e815d909c8311109c627d009ab836e099b60310998f671098f4acd09772274096f8b0a096a2e04095417dd094b17760940c292093c83100935178b0921e020091eb30e090bc326090860b80902714c08cf885a08cd452008cd086608c9db5408a732ec089a90f10896de45
  | 8, 3 => 0x1099d6f010853c59108258091072f5b8106467db1051fa97103e56f31034c844102d9294102d81d91026b18810048b0e0fdaf0fa0fc98d190fc3e7ae0f90e2150f7d30e70f61ffad0f25a03a0f1125f50ef3f56a0ef3b7fd0eee32610eead4580ee2c0970ee169570ebad8e80eb85b250eab57a20ea4db010e9cc7510e7970860e6e017f0e65187c0e6431210e3a65150e2af25f0e150fb00e076bdd0dfe853b0dfb42160df7b09d0df16a640da888e40da41c4b0d98fc060d8513a30d82aed10d7faa660d79f5560d641d510d2f4cb10d2010290d02254b0ce90f4b0ce28cde0ce272f50cdaa0b70cd8eb760cd04c3c0cbfa8cd0caeb7bb0c938dc00c5c3f63
  | 8, 4 => 0x1515ef10151509f2150c2bc614ff19c514faf78214f23e0714f1468b14e5f85914d78c9114c4e36414c03d2a14b6a52214ab67ff14991936148f7533148f20d414880ee214783cbf145ff95614539d5a143cdd42142d999814049fbe13e03d4013d0ab4813b9c5ac13b6805813b5c8ce13b558141394c563137d159a137990261352d95813525e14132f3bae132baf90130c3d4713002d8e12d7cefb12c6175b12c0fce612a45baf1269db5b126628b31231665712283bed1223d71311f30e4011d0e47511c9fbcf11b43e20116f3b941142352f113e889f11333a9711099ad210f1838e10d0e74110c5443010c2f50510b500ab10b1f34d10a8300310a1a156
  | 8, 5 => 0x1b6223891b4baa371b3b132c1b0218001af7d7731af1173e1ae3ae111adfdf591abab8251a9649ed1a93c00e1a75e5271a572e131a4f9ad01a1798d21a1770e51a0c953919d2c2621956fa45192b9da3190c6fc418d43daf18d425b318d2d8c618a20417188c1dac18871308185a936f185108c41841cfef1820ac0e1819e0b417f8755517de1f7a17d8d2ce17d73e8217b45a0e179f56e0178552ea176f5c75176a0d34175808f017496375172b4f6416f3113216e98c3d16e180fb16ba43501695c1921666c93e165c3347165248d9164a561e16249a9815e137f715e1007b15b9dd7815b01c7e15ad194a159c356b154b3fed153abbe8152e3375152c98be
  | 8, 6 => 0x20a9d5a3209e51802081c66b20437a6d2039438d1fe608fb1fd256d21fb8a6361faf47e91f98ec011f84bb8b1f7dc2d31f519e111f35bb351f0e06c51f0892401ef91a4b1ef431191ed307c51ed15e401ec0b9e51eb7c4051ea300ac1ea2defe1e8815161e75227f1e6239e21e4eb12c1e4492a91e3d0ace1e37bbff1e277c711e2453771e0cb1ee1e0aa8c21e0a4bf61e03a9b01de930731dab432f1d981ee01d75e7e81d6ee2941d67b59c1d56a1f81d52216d1d3e247e1d2421cb1d12bb9a1d03bba91cb5e8b51cadccc41c8bd1f21c71e4881c5603c71c476a8b1c1b4f211bfae7261bdd72051bd662461ba7e37e1ba17a531b9c564c1b99bfd41b8211b6
  | 8, 7 => 0x26fe607526e8267a26e14f4926ca4fcc26549a032634f4c42629b6d92612cd8626097fb92603f20d25fe02b425f32dae25eeeecb25c807b925b64e9e258d752725724b082525f79c251ff9a0250e6962250909c124f3d7f824cb4b5724bbb5d324a7b26524a4d6e7249d0da3246cacb82426f8e523daaaca23d3db6b23cf6cdf23ba55722369b7652347d7b62334158a22d1545222cb953822b87eed227bab03227452d5224a8ced22418e2b223d2cfd21faa37121f3c3b521d6712b21bd9baf21b5480221b3f5f5219586682194af73218d6b4e21882df2212d061d212616c9212560b42115402d210f7f85210c233a20e876f620e25f1020be731320ae5540
  | 8, 8 => 0x2d50b2192d499cc32d47b3d62cf4a41f2ce770512ce16d0d2ca904942c9961082c9067172c66eb752c63e9ea2c101ab22c0bed3c2be83dee2b88a9d62b7f48882b5899af2b2a5d812b255e482b1cab072b1ca9e02b17dd662b179ad82afa62812aee41bd2adce41a2ac9a2542ac8d3692ac1055b2ab7d9212a994cca2a7143392a5bd5022a536cd32a3d20ac2a21db2a2a1970d32a13188e29e3487529d6b46329d183d329a3c0fb299d7a712989ede729688475294a1c15294270742923648c291da7f328f99fff28bd936c289969d02874306a284f49bf283ccd2328341cc42816f93f27edd70727e7bf2127e0994727c9f28b278f49ba2781afc82774be59
  | 8, 9 => 0x333742623333f45833033c3632eae60d32e3c31f32ac6479328aac3c328181fc3273c719326c89f53217d94d32166642320321f931eb2f7731b9ebf931ac94bf318b8a273161f16631376cda30fda2ab30fc9c9530c255ef30be633530bda6f830bd60ee30ac4ed23073ff60304ea2ac3049bdac304384fa304109ee3023080430205bd13010db45300cc547300babe22ff9ab6e2fe1cf432fce003c2fab8e582f6fbe212f662cdd2f6347442f6175db2f3a2dbf2f01950c2ede1a5f2ea2529b2e85d6ed2e7a7a4b2e6bf1622e69addf2e5488252e2d98992e22e2d52e031eb72dfe7daa2df1ee122dd8a3b32db465c42d9f26362d8cf2222d72c6fd2d71e4d2
  | 8, 10 => 0x39ae7cc639a92b6a39920fad3972e2ce396724633962fc0c394026423935893a391d395e3908820a3904278738f916fd38bbd68438aebbc438921627389138e23887afc3387b266d385e0495385df510385865443815fa95380140bd378ee0b2376c2a16375a4a8d37580f59372f2ce9372a384936e2eef936d2000536cb34ab369798e53652973f36339e263620b06c35d88c4935d7f59235c41b6835bbb09b35b613643550415f3543ba2c3524f826351683d835050e3234b289e334a10bc7348ed10d347f4fab347d704f3479a5983472234734643f0b33db2e5233d7aac233c7430733bef36b33bc3b60339326b4338965eb337d9841336560ba3351db7e
  | 8, 11 => 0x4234e40241add9084137f9bb4129e34b40fdb79140fb09a140f8443e40e3684740d05e0640c821be40c02e2d40be9ec240bc82d540b58dde407842df40579ccc40444e244016ac374002d3a33ff6d58c3fcea5433f8c8f403f695c153f5d898a3f36416e3f3423303f172a5d3e941a603e7608c53e71bf583e6288483e60454c3e42ce183e3eb2953e2e27473e14c40d3e064c023d39690d3d066c343c9ec3ad3c9a846a3c6067703c3a94ba3c2e3a943be658a63bcd2cc83bb3bbcc3b8dcda23b7783583b6bf6b13b657b423b4b59773b14e4183ae448823ac4a5af3a98b1d63a90e6713a8fbe1f3a6b17233a49c2903a3594ac3a2e2c183a06e7d139bace1c
  | 8, 12 => 0x4bbdaed74bb560c84b9b40d94b7f74904b5b68c74afc215d4acb4f2b4aa4f82c4aa1671049d9feb249c3388949bdca114993e1a0498fb19d4940cb49492d7257491384b748dd460248bdf572488fb9af487c991d48471d164831244f482d0a7c4804cdc147d9b8c647b8d49847a2d04e4786ea13477fb4b8476ee763475f0fc347280f4146eb99b446e03ebf469757aa469716784693f4c84682fc08464c7f7946371e0a46350822458c1557458a3fb045873f91456f870645529def45247c6744a83e894483e74f446036eb444f9f46443ccc7e43e637ac43c418c443b6fae143ad9ed6439fe4d1439c06ff4387f5ca4360d49b434e2aa4428bfec14280c0d6
  | 8, 13 => 0x557e3f05555b23105534173054fdb57f54f6989354b726e1546d04925467d90753f79ead53d9616f5376a95553576180533bdf365339be94530a146a5300966952f001d052c605a552b2bba45283bea752581103524503d45238655251f3d5ae51ea8f515110f49150e9055650de8ccf50d053d250c92d44509cc5b9508a2d0a5079196650725b0d5057c9635013455d5009e8f64ff701b54feaa8ae4f6eb4e54f3403454f191e0a4efd9c004ed3e7264ec9c2a14e8442d54e56d3fc4e1a648f4e0fb2ca4dffff484dfb719d4de59ed04dd2c7374d9cb7bb4d89bde34d841ac94d52ae7d4d1a422f4d0beea24cdeec904c83a5fa4c6a98a84c67651c4bfc563f
  | 8, 14 => 0x6271b7cb6240373161a49db9619cf1b960cef7a060ccd9bc609ec9e0608702c26042d9935fe937fe5fd40e965f827a795f543a115f417acf5f2f0a2b5ed928705ed23b835e9ae7105e84028c5e6cdd7c5e4234375dfae6475df7f9e95ddd122b5dac18d85d5bed095d220a4f5d20b1e85d0beedc5cda15cd5cd08f805cc289245c83ddd25c539b3d5c3494e75b180a7e5b16ae4a5b0e71645aca5f935ac2acad5ab1a4e25a7f11e95a25d2055a210f265a1d4aa859fde2ca59cc6f8f59936b9e599272dd597c95fb589923715833e508582436c557f4f13757b8d59c578e612a57679a555749705357119e3056e1778d56b079c956a3da78564a42745636272f
  | 8, 15 => 0x6fbc2d1a6f9a594d6f6d097c6f68f86d6f6568216f6381166f4ed3d16ed6333a6dd276796da53aab6d6c373d6d34bf896d235a9f6cf638bd6cf2899a6c989dd76c5172926bfbc2496bfa73386beb55106bd653026b8fd1106b63bd8b6b5e63d26b5d67156b19630f6b0180456af5c3046ae44ec16abf3b746aad43f06a7cc1fb6a40920269d304c369cc6a21694ef051687bb06468134119681270456805427f67b66b9e67509cc56745840266f691bf6612ac1d66028f3c65b043c86548aba165344fff650962a0650943d864dda78b64d6d36764cbc3b7644eb68d642b990163ebcfa96397f80b636e74a6636a4f816334a95e6323a2ee631bf2076315c9e9
  | 8, 16 => 0x8951777288c8c82b8862f638885fc5ff87d7860085bcac0c85329aa5845e804a845ab41b842e884182c3965e82b097ff822ecf4281f21107800c23b17f8611af7f483c157eeff6107ed54e507ed239847ebd748f7eb2f1af7e5a9a9c7da6848d7cf574967caee35a7c8e66227ba07a077b80e3137b5fd13a7a92bdda79feb22d798cf91f797691d0793926b679340fc078af36c17886c17b78677ed17763f1237744311576a57563766dbfb27629a72375bbacd8759e143b75617b3c75611d68753db23a74f4c2db74c0b0797436679d73c21cd973c1989373aac10673a7b4d472839f707209e54371ea4cba70d40c7e709575b37083289770543f7e6ff5b97f
  | 8, 17 => 0xa2d4b0bba20222049ff42ef79fb676039f0345039e74348b9cfe4f8a9c5b88fc9b1735ec9abf154b9a7447979a52c1a09a1ae87b99f592c599f0740999ce394399576c7c993c958f98b33347986521a1985559629807584b9805792a9763f45496a972699638cb9c960ed42694d28b5b94c0cd7794a1bc98947c7cc6947c59cb93e5cbe99375af07936ed148927fe9d29256a88d9207a08491c97b43919a97cf91516695913fc5b2910866ae90bd30369070dc7e9037de9b8fe071808fd04fae8f89be728eb6fb488e4fedaf8dc931fe8c9981688c5118838c28a00a8c22ddea8b8bda428b32b87d8ab0e49f8a850e598a8467b88a829c0f897430fa896f7070
  | 8, 18 => 0xcdb75576cd77f167cd2dcdf1cc88d239cc669e25cbfd7440c9dafd59c7b7192bc731a479c570eca9c4bce7c4c428a24fc38e4394c351c0b1c305afc3c243e3c9c20e7d94c0ae9071bfd69af8bd84858abbe6e2d8bb9a0349bb2c19c9ba1c1d8eb8964ad4b87bb7ecb794a450b77b3e00b71507fdb7040d4bb6dc699eb5ff3855b5092363b3b0b7ecb39566f1b0c9be39b0c05f43b0488f2caf4941a9ae7c9fedadeaa89dadadf1bbacd2c281ac65e7a8ac5489feac46d6c1aaab5d54aa83b7faaa76d699aa7648aca9289c09a917a102a7eea130a72738d2a5ecd2b1a559ea8ba558e93da5407afaa4dddfcfa4c2c051a47572e7a3d0c700a36f4a4fa345524d
  | 8, 19 => 0xf48dfe9af44d8a09f0521c0aed518f2aec389c57eb80bd26e99af991e6f9c9b7e68fc422e6758756e52b1046e3b08f7ce20e9720e0bdc5d2dddd40a5dafe2259d7577fcad74b9fccd71e07cbd64c5e49d575757ed49f006ad0a6bfffcf904a01ce297879
  | 9, 0 => 0x1634e8be15c9f8f414f1ed4f14e4c63814d8760713e03d4013c77ffc13b9b2991398ef501363b45d13525e14127e0843126580f81212504612034bf411aa665d113f09bd1134d98b10cf47f710b71541100673930fd78a7a0f4b63b70edacd9f0d7d6c860c7be21b0c1163090b66869a0b5fc9d00b006cfe0ade4b3c0ab35a530a6e173a0a4627ff0a311e9e09ba04ca09b19a35090539cd08ef394507e8d250077fc41e07778738072f7f9a05bab0a904b659880487c30203adfa42039fa6b50383e8be0335e21d02c61e3b02b2e7c0029f3d03029dedf20207384501db85a701b0f80c018e46f8015fae670150beaa01203cb500e40cbc009a68d50085bda4
  | 9, 1 => 0x33fa8a6f32a3cb59323b40d331df732030be63352f7ff2802efb36e42ecb0af82eb4e17b2dba14ed2d5c597a2d504eb02d3767d92b61d0852afd883e2adb030f299d586a298482ee28f77bf627acf03a2770017727335ae826c574dd26bb18582603f20d25050bbd24582c84244a9f0e22cbe4a5223b11ed21fceae321f21be521da1d342158ba2d20d53b2f20d44a15209e72432073dbac206ccf5c1e1770491d8ec8941d48f2521d29cf891d1de21f1d15af381cf51ab41ca7503e1c92f1f71bf02e491b2c93f61afe2ed51a8a871e1a69146e1a30c29a1a0a50b219d9378519adf713198c707319056fde18f6971718d249fc184d87b417f479d316a9a7d6
  | 9, 2 => 0x6325c53d62d1c5196285beb2619d587e6184731e607c14dc5ffebdc45fe8db155ec4e5225e8b1fd65e10b92b5dcd6a3b5d220a4f5bbbe13e5b5f44915b104e755ad63cb158e90c7558afec955895d9fb5709eed656f672fe535bbafb52f4ce4052307e3350ee793f4fd860234f39edd34ef8d9b44eca5aec4ec859be485d3356479eb2bf4750e849454ab35b451c491b43ff70dd43a0521e41cdcf1041bf3ebf4129e34b411db98440cb005240bb73743fb6052e3e89d54b3e70b6583e56a3be3d32d4f43ccdfadc3bef7fd43b6203c23accaced3ac2405438bf936638b9dc4038b598033856a68637839df336dafc0135ca05f63517af453420a59d340a2dc3
  | 9, 3 => 0xd8b53d35d85153c2d64c5e49d303e22ac94fdf33c24a4dcbb865ba70b85770afb0b00ff3afb0ccd5aee54aa9acf5c393ab0ab3ffaa83b7faa7325707a4dddfcfa2dc573ea1227608a01ea3699a1ae87b998d22fa99563c299953801d973ed5bb971b78fa967b3d7a93ef512a904481bd8d3fc2168c9532ee8c2076f38a31c07587ccc0a2879fc4ff878f7c00873a781284c56d728335bccb82912c537ceb663d7caee35a7a915ed178bacb45781bbe887656ba3b75ae762f759d1f7e741e5852741abbac728000f871d394d57135a93b6ffb47d66fbcfbd86d7021b16c2af9786a3978db698e487f694327da67c38335673efb3466a00faf669917df65a3f96a
  | 9, 4 => 0xfc53be82f0c94cbfe7b46f4be4fa4eb6e08b28c6de2301cdddab4eafdd5b127f
  | 10, 0 => 0xc56e85b2be137c31aa83b7faa11191f4904481bd71b4935863e0daa35c19f3644328eb0130be63352efa42272a92cbe419d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffeeffffaaaaffffffccffff0000fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000ffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0ffeeffeeffaaffaaffccffccff00ff000000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xfffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00ffffccccffff0000ffffccccffff0000ffffffeeffffffaa0000000000000000ffffffffffffffffffccffccff00ff00ffeeffeeffaaffaa0000000000000000ffff0000ffff0000ffff0000ffff000000000000ffffffff00000000ffffffff
  | 0, 2 => 0x55555555555555555555555555555555ffccffccffccffccffccffccffccffcc00005555000055550000ffff0000ffffffffffffff00ff00ffffffffff00ff00ffffffccffff0000ffffffccffff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000f00110011005500550033003300ff00ff
  | 0, 3 => 0xffffffffffffffffffffffff00000000ffffccccffffccccffffccccffffccccffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa0000000000000000ffffaaaaffffaaaaffff0000ffff0000cccccccccccccccccccccccccccccccc00000f0f00000f0f00000f0f00000f0f
  | 0, 4 => 0xffffff00ffffff00ffffff00ffffff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffccffccff00ff00ffccffccff00ff00ffffaaaaffffaaaaffffaaaaffffaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffccffffff00ffffffccffffff00ffffffffffffffffffff0000ffff0000ffffffffffffffffff00ff00ff00ff00
  | 0, 5 => 0xffffeeeeffffaaaaffffeeeeffffaaaafffffffffff0fff0fff0fff0fff0fff0ffffaaaaffffaaaaffffaa00ffffaa00ffffffffff00ff00ffff0000ff00000000000000ffffffffffffffff00000000ffeeffeeffaaffaaffeeffeeffaaffaaffeeffeeaaaaaaaaffccffcc00000000ffffffcc00000000ffffffcc00000000
  | 0, 6 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0033003300ff00ff0033003300ff00fffffffffffffff0f0fffff0f0fffff0f0ffffffccff00ff00ffffffccff00ff00fff0fff0000f000ffff0fff0000f000f00ff00ff00ff00ff00ff00ff00ff00ff000033330000ffff000033330000ffff0000000000000000ffffffffffffffff
  | 0, 7 => 0xffffffaaffffffaaff00ff00ff00ff0000001111000055550000111100005555aaaaaaaaaaaaaaaaaa00aa00aa00aa00000000330000ffff000000330000ffff111111115555555533333333ffffffff33333333000000003333333300000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffeeee00000000ffffcccc00000000
  | 0, 8 => 0xeeeeeeeeaaaaaaaacccccccc00000000cccccccc00000000cccccccc00000000ffffffaaffffffaaffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00000000000000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff0000000000000000ffffffffffffffffffff0000ffffffffffff0000
  | 0, 9 => 0xffffeeeeffffaaaa0000000000000000ffffffeeffffffaaffffffeeffffffaaeeeeeeeeeeaaeeaacccccccccc00cc00ffccffccffccffccffccffccff00ff00ffffffee00000000ffffffcc00000000ffffffaaffffffaaffffff00ffffff0000550055005500550055005500550055ffaaffaaffaaffaaffaaffaa00000000
  | 0, 10 => 0xffaaffaaffaaffaaffaaffaaffaaffaaffffeeeeffffaaaaffffccccffff0000fffffff0fffffff0fffffff000000000ffffffff000000000000000000000000ccccccccccccc0c0ccccccccccccc0c0ffffffaaffffffaaffffffaaffffffaacccccccccccccccccccccccc00000000ffffffffffffffffffffccccffff0000
  | 0, 11 => 0xffffffffffffff00ff00ff00ff00ff0000330033003300330033003300330033ccccccccccccccccccc0ccc0ccc0ccc0ffffffeeffffffeeffccffccffccffccfffffffff0f0f0f0f0f0f0f0ffffffffffff3333ffff0000ffff3333ffff0000ffffffffffaaffaaffffffffff00ff00ffeeffeeffeeffeeffccffccffccffcc
  | 0, 12 => 0xffffffffffff0000ff00ff00ff000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff0000000f0000000f0000000f0000000fffeeffeeff00ff00ffccffccff00ff00ffffffffffffff00ffff0000ffff0000ffffffccffffffccffffffccffffffccccccccccc0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000000000ff00ff00ff00ff00ff00ffffffffeeffaaffaaffffffccff00ff0033333333333333333333333333333333ffeeffeeffaaffaaffeeffccffaaff00ffeeffeeffaaffaacccccccc00000000ffffeeeeffffeeeeffffccccffffccccffccffcc00000000ffccffcc00000000
  | 0, 14 => 0xfffffff0fffffff00000000000000000eeeeeeeeeeeeaaaacccccccccccc00000000111100005555000033330000ffffffeeffeeffaaffaaffeeccccffaa0000ffccffccffccffcc0033003300330033ffccffcc00330033ffccffcc00330033aaaaaaaaaaaaaaaaaaaaaaaa00000000ffaaffaaffa0ffa0ffa0ffa0ffa0ffa0
  | 0, 15 => 0xffffffeeffffaaaaffccffcc00000000ffffffaaffffffaa0000000000000000ffff0055ffff0055ffff0055ffff0055ff00ff55ff00ff55ff00ff55ff00ff55ffffffeeffffffaacccccccc00000000aaaaaaaaaaaaaaaaaaaa8888aaaa0000005500550055005500ff00ff00ff00ffffffffff00000000fffffff000000000
  | 1, 0 => 0xffffeeeeffffeeeeccccccccccccccccffffaaaaffffaaaa000000000000000000000055000000550000005500000055ccccccccffffffffccccccccffffffffcccccccccccccccccfcfcfcfcfcfcfcfffffffeeffffffaaffffffccffffff00ffff000fffff000fffff000fffff000fff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 1 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0aaaaaaaaaaaaaaaaffeeffeeffeeffeeffffccccffffccccffffccccffff0000ffffff0000000000ffffff0000000000000000000000ffff000000000000ffffaaaaaaaaaaaaaaaa8888888888888888fffffff0f0f0f0f0fffffff0f0f0f0f0ffccffccff88ff88ffccffccff88ff88
  | 1, 2 => 0xffffffff00000000fff0fff000000000fffffffffffff0f0fff0fff0fff0f0f0fffffff0ffff0000fffffff0ffff000033333333333300003333333333330000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaa0000000000000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0
  | 1, 3 => 0xfff0fff0fff0fff00000000000000000ffffccccffffffffffffccccfffffffffffffffff0f0f0f0fffffffff0f0f0f0fffff0f000000000fffff0f00000000000003333000033330000333300003333f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f055555555555555550000000000000000fffffffffff0fff0fffffffffff0fff0
  | 1, 4 => 0x55555555555555555500550055005500f0f0f0f0f0f5f0f5f0f0f0f0f0f5f0f5ccccccccccccccccccccccccffffffffcccccccc88888888cccccccc88888888ccccccccccccccccccccc0c0ccccc0c000005555000055550000555500000000ffffccccffffccffffffccccffffccfffffffffffffffffffff0fff0fff0fff0
  | 1, 5 => 0xff000000ff000000ff000000ffc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0ffffffffffaaffaaffffffffffaaffaaffaaffaa00000000ffaaffaa00000000ffffffff00000000ffff000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffffaaaa00000000ccccccccffffffffcccccccccccccccc
  | 1, 6 => 0xfff0fff0fff0fff0ffffffffffffffff0000000000000000fff0fff0fff0fff0ffffffffffffccccffffffffffffccccffffcccc00000000ffffcccc00000000ffffffffffffaaaaffffffffffffaaaaffffffaa00000000ffffffaa00000000ffeeffeeffeeffeeccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaa
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f00fffffffffffff0f0fffffffffffff0f0ff55ff55ff55ff55ff00ff00ff00ff00ffff5555ffff5555ffff0000ffff0000cccccccccccc8888cccccccccccc8888ff33ff33ff33ff33ff33ff33ff00ff00f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1cccccccccccccc00cccccccccccccc00
  | 1, 8 => 0xffffffffffffff00ffffff00ffffff0055555555555555555555000055550000ffeef0e0ffeef0e0ffeef0e0ffeef0e0fffff0f0fffff0f0ffccf0c0ffccf0c00055005500550055ffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0033003300000000003300330000000055555555555055505555555555505550
  | 1, 9 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0cccccccccc00cc00cccccccccc00cc00ccccccccccccccccffffffffffffffff0000000000000000ffffccccffffccccaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 10 => 0xcccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffaaffaaffaaffaaffffffffffaaffaa0000000000000000ffffaaaaffffaaaa00110011001100110033003300330033ffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeee000000000000000055555555555555555550555055505550
  | 1, 11 => 0xffffffffffffffffffffaaaaffffaaaafffffff0ffffaaa0fffffff0ffffaaa0ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffeeffeeaaaaaaaaffeeffeeaaaaaaaaf0f5f0f5f0f5f0f5f0f0f0f0f0f0f0f0
  | 1, 12 => 0xccccccccffffffffcccccccceeeeeeeeffffaaaaffffaaaafffffffffffffffff0f0f1f1f0f0f1f1f0f0f1f1f0f0f1f1fffffffffffffff0fff0fff0fff0fff000005555000055550000555500005555a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffffffffffffffff00ffffff00aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
  | 1, 13 => 0x3300ff00ff0000003300ff00ffccccccccccccffffccccccccccccffffcccccccccfcfcfcfcccccccccfcfcfcfffffffffccccccccffffffffccccccccccccccccccc0ccc0ccc0ccc0ccc0ccc0ffccffccff00ff00ffccffccffccffccffffffff00000000ff00ff0000000000fffafffafffafffafffafffafffafffa
  | 1, 14 => 0xffffffeeffffffee0000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaaff00aa00ff00aa00ffccffccffccffccffccffcc00000000ffccffccffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaaaaaaaaaffff0000ffff0000ffffffffffaaffaaffffffff00000000
  | 1, 15 => 0xfff3fff3fff0fff0fff3fff3fff0fff0ff33ff33ff00ff00ff33ff33ff00ff00fffffffffffffff00000000000000000ffffffeeffffffeeccccccccccccccccffffffccffffffcc0000000000000000ffff0000ffff0000ffff0000ff000000fffff0f0aaaaa0a0fffff0f0aaaaa0a0ccccccccccccccc0ccccccccccccccc0
  | 2, 0 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a33333333333333003333333333333300aaaaaaaaffffffaaaaaaaaaaffffffaaa0a0a0a0a0a0a0a0a0f0a0f0a0f0a0f055555555555555554444444444444444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000fffff0f0fffff0f0aaa0aaa0aaa0aaa0fff0fff0fff0fff0
  | 2, 1 => 0xffffaaaa00000000ffffaaaa00000000eee0eee0eee0eee0eee0eee0eee0eee0ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaaaaaaffffaaaaffffcccccccccc88cc88cccccccccc88cc88555555555555555555555555000000000f0f0f0f0f0f0f0f0f0f0f0f00000000fff5fff5fff5fff5fff0fff0fff0fff0
  | 2, 2 => 0xaaaaaaaaaaaaaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaafff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0eeeeeeeeaaaaaaaaeeeeccccaaaa0000ffffffee00000000ffffffee0000000033333333333333333333333300000000ffffffaafffff0a0ffffffaafffff0a0ffffffffaaaaaaaaffffffffaaaaaaaa
  | 2, 3 => 0xff0fff0fff00ff00ff0fff0fff00ff00ffffffffffffffffffccffccffccffccffccffccffccffcc000000000000000000000000000000000000ffff0000ffffffffccccffffccccffffccccffffffffaaaaaaaaaaaaaaaafffffffffafafafaffffffff00000000ffffffcc000000000000000000000000ffffffffaaaaaaaa
  | 2, 4 => 0xccccccccccc0ccc0ccccccccccc0ccc033333333332233223333333333223322ccc0ccc0fff0fff0ccc0ccc0fff0fff0ffffffffff00ff00ffffff00ff00ff00ffffccccff00cc00ffffccccff00cc0000330033ffffffff00330033ffffffffaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaa0a0aaaaa0a0fffff0f0fffff0f0
  | 2, 5 => 0xffffccccffffcccc000000000000000000000000000000ff00000000ffffffffffffa0a0ffffa0a0fffff0f0fffff0f0ffffeeee00000000ffffeeee0000000033333333222222223333333322222222ffffccccffff8888ffffccccffff8888fff0fff0fff0fff0fff0fff0ff00ff00ffffffaaffffffaaffccff88ffccff88
  | 2, 6 => 0xffffaaaaf0f0a0a0ffffaaaaf0f0a0a000ff00ff00ff00ff00ff00ff00ff0000ffffffffffff00000000000000000000ffffffaaffffffaaffffffaaffff0000aaaaaaaaaaaaafafaaaaaaaaaaaaafaf00000033000000330000003300000033ffffffffffffffffffffccccffffccccaaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 2, 7 => 0xffffffffffccffccffffffffffccffccaaaaaaaaaaaaaaaa00000000fffffffffffffff0fffffff0fffffff0ffffff00fffffffff0f0f0f0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f00000000000000000ffff0000ffff0000ffff0000ffff00ff
  | 2, 8 => 0xf0f0f0f0f0f0f0f0fffffff0fffffff0ffffaaaaffffaaaa00000000ffffaaaa00000000fffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3ffffaaaaffffaaaaffff8888ffff8888aaaaaaaaa0a0a0a0fffffffff0f0f0f0ccccccccccccccccccccccccddddddddccccccccffeeffeeccccccccffeeffee
  | 2, 9 => 0xffffffffffffffffffffffffffff000033333333333333333333333333003300ffff0055ffff0055ffff0000ffff00000000000000000000000f000f000f000ffffffffffffff0f0f0f0f0f0f0f0f0f055555555555555555555555544444444cccccccccccccfcfcccccccccccccfcfffccffccffccff00ffccffccffccff00
  | 2, 10 => 0xffffccccffffcc00ffffccccffffcc00fffffffffffffffffffffff0fffffff0ffffffffffffff00ffffffffffffff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0f0f0f0f0f0f0f5f5f0f0f0f0f0f0f5f5aaaaaaaaaaaaaaaaafafafafafafafafffffffeeffffffeeffffccccffffccccffffffeeaaaaaaaaffffffeeaaaaaaaa
  | 2, 11 => 0xffff3333ffff3333ffff0000ffff0000ffffffff00000000f0f0f0f000000000ffffff33ffffff00ffffff33ffffff00ffaaffaaffaaffaaffffffffffffffff0000000000000000ffaaffaaffaaffaafffffffcfffffffcfffffffcfffffffcffccf0c0ffccf0c0ffccf0c0ffccf0c0fffff0f0fffff0f0fffff0f000000000
  | 2, 12 => 0xfffffff000000000fffffff000000000ffff0033ffff0033ffff0033ffff00330000555500005555000055000000550000003333000000000000333300000000aaaaaaaaaaaaaaaa00000000aaaaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffff00ff00fff0fff0ff00ff00ffffaaaaffffaaaaffffaa88ffffaa88
  | 2, 13 => 0xccccccccccffccffccccccccccffccfffffff0f0fffff0f0fffff0f0ffff0000ffeeffee00000000cccccccc00000000aaaaaaaa00000000ffffffff00000000aaaaaaaaaaaaaaaafffafffafffafffaffffccccf0f0c0c0ffffccccf0f0c0c0ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffffffffffffff0fffffff0fffffff0
  | 2, 14 => 0xaa00aa00aa00aa00ff00ff00ff00fffffffffff0f0f0f0fffff0f0f0f0f0f0ffccffccffffffffccccccccccccccccffffff00ffffff000000000000000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0cccccccccccccccccccccccccfcfcfcfffffffeeffaaffaaffffffeeffaaffaaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 2, 15 => 0xff00ff00ff00ff00ff00ff00ff000000aaaaaaaaaaaaaaaaaabbaabbaabbaabb0000555500005555fffffffffffffffffffffff0ff00ff00fffffff0ff00ff00ffffccccffffffffffffccccffffcccc33333333330033003333333333003300aaaaaaaaaaaaaaaa00ff00ff00ff00ffcccccccc00000000cccccccccccccccc
  | 3, 0 => 0xffffc0c0fffff0f0ffffc0c0fffff0f0eeeee0e0eeeee0e0eeeee0e0eeeee0e000003333ffffffff00003333ffffffff0000000000000f0f00000f0f00000f0fffff5555ffff0000ffff5555ffff0000ffaaffaaffaaffaaffaa0000ffaa0000ffffccccaaaa8888ffffccccaaaa8888ff55ff55ff55ff55ff55ff00ff55ff00
  | 3, 1 => 0xffccffccffccffccf0c0f0c0f0c0f0c0f0f3f0f3f0f0f0f0f0f3f0f3f0f0f0f0ffccffccffffffffffccffccffffffffff55ff55ff55ff55ff44ff44ff44ff44ffccffccffccffccffccf0c0ffccf0c0ffffeeeeaaaaaaaaffffcccc00000000f3f3f3f3f3f3f0f0f3f3f3f3f3f3f0f0f0f1f0f1f0f1f0f1f0f1f0f1f0f1f0f1
  | 3, 2 => 0xf0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0ffffffff00000000ffffff000000000000000000000000000000333300003333ffaaffaaffaaffaaffaaffaaff00ff000011001100110011333333333333333300000000000000000000555500005555f0f0f0f0f0f0f0a0f0f0f0f0f0f0f0a0fffffffff0f0f0f0fff0fff0f0f0f0f0
  | 3, 3 => 0xffaaffaaffaaffaaffaaf0a0ffaaf0a0ffff0f0fffff0f0fffff0f0fffff0000ffffeeeeffffeeee0000000000000000ffaaffaaffaaffaacc88cc88cc88cc88fffffffffffffffff0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0ffaaffaaffaaffaaffaacc88ffaacc8800000f0f00000f0f00000f0f00000000
  | 3, 4 => 0xaaaaaaaaaaaaaaaaffffffff00000000cccccccccccfcccfcccccccccccfcccfccccccccccccccffccccccccccccccffffffffffff00ff000000000000000000aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffffffffaaffffffaaff00ff33ff00ff33ff00ff33ff00ff33fffffffffff0fff0fffff0f0fff0f0f0
  | 3, 5 => 0xffffffaaffffffaaffffffaa00000000ffffffccfff0ffc0ffffffccfff0ffc055555555555555550000000055555555ffffffccffffffcccccccccccccccccc00000033000000ff00000033000000ffffffffaaffffffaaffffffaaffffff00ffffccccffffccccffffffffffffffffffffffffffffffffffffcccc00000000
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffeeffffffeeffffffeeffffffeeffaacc88ffaacc88ffaacc88ffaacc88ffffffccffffff88ffffffccffffff88ccccccccffffffccccccccccffffffcc00005555000055550000000000000000ccccccccccccccccccccccc0ccccccc0fffff0f0fffff0f0fffff0f0ffffffff
  | 3, 7 => 0x55555555555555555555444455554444f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0e0eeeeeeeeffffffffccccccccccccccccffeeffe0ffeeffe0ffeeffe0ffeeffe0fffffff0fffffff0fffffff0ff00ff00aaaaaaaaaaaaaaaaaaaaaa88aaaaaa88ffffffffffffffaaffffffffffffffaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff
  | 3, 8 => 0xcccccccccccccccccccccccccccc0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffccffccffccffccffccffccff00ff00ff00ff00ffffffffff00ff000000333300003333000000000000000000000000fff0fff000000000fff0fff0fffffffffffffffffffffffff0f0f0f0ffffffaaffffffaaaaaaaaaaaaaaaaaa
  | 3, 9 => 0xffffffffffffaaaaffffffff0000000000000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffffffaaaaaaaaffffffffffeeffeeffffffffffeeffeefffffcfcfffffcfcfffffcfcfffffcfcff00ff00ffffffffff00ff00ffffffff11111111111111111111111111111111ffff0000ffffffffffff0000ffffffff
  | 3, 10 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffffeeffeeffeeffeeffeeffeeffeeffee00000000ffffffff00000000ffff0000fffff0f0fffff0f0fffffffffffffffffffffffffff0fff0ffffffff00000000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffffccffffffffffffffccfff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 3, 11 => 0xffffffffffffffffffffffffccccccccff00ff00ff00ff00ffffffffffffffff000000000000000000ff00ff00ff00fffffffffffffafffafffffffffffafffaffaaffaaffaaffaaffaaff00ffaaff00f0f0f0f0f0f0f0f0fffffffff0f0f0f0000000000000000000550055005500550000000000000000ffffff00ffffff00
  | 3, 12 => 0xffffffff00000000fffff0f000000000fff0fff000000000fff0fff000000000ffffffffffffffff0000000000ff00ffffccffccffccffccffffffffffffffffffffffccffffffccff00ff00ff00ff00ffffffffffff0000ffffccccffff0000fffffffafffffffafffffffafffffffa00000000000000003333333333333333
  | 3, 13 => 0xffffffffffffffffffffff000000000000000000000000000000000000ff00fffffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000ffffffffffffffffffffffffaaaaaaaa0000000000000000fffffffff0f0f0f00000000000000000ffffffffffffcccc00000000000000000000000000ff00ff0000000000ff00ff
  | 3, 14 => 0x55550000000000005555fffffffffffff0f0ffff0000ffff0000f0f0f0f0ffffffff00000000000000000000000000000000ffffffffff00ff00eeeeeeee00000000eeeeeeee00000000ffffffffffccffccffffffff00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 15 => 0x5555555555555555000000000f0f0f0f000000000f0f0f0fffffffffeeeeeeeeffffffffeeeeeeee0000000000000f0f0000000000000f0fff00ff00ffffffffff00ff00ff00ff0000110011001100110011001100110011ffffffffffffffffffffffffff00ff00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 4, 0 => 0xffffffff00000000aaaaaaaa0000000000000000555555550000000055555555fffffffffffff0f00000000000000000ffffffff00000000cccccccc00000000fffffffffff0fff0f0f0f0f0f0f0f0f0ffeeffeeff00ff00ffeeffeeff00ff00fffffafafffffafafffffafafffffafaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00
  | 4, 1 => 0xffffffffffffffffffffffccffffffcc000000000000ffff0000ffff0000ffffffffffffffffffffffffffffeeeeeeeeccccccccddddddddccccccccddddddddffffffff00000000ffffcccc00000000ffffffffffff0000ffffff00ffff0000fffffffffffcfffcfffffffffffcfffcffaaffaaffffffffffaaffaaffffffff
  | 4, 2 => 0xfffffffffffffffffffcfffcfffcfffc000000000000000000000f0f00000f0fffffffffcccccccc000000000000000000000000ffffffff00000000f0f0f0f0fffffffffffffff0fffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffffffff0000000000000000ffffffffffffffffffffffffffffff00
  | 4, 3 => 0xffaaffaa00000000ffaaffaaff00ff00ff00ff00ff00ffffff00ffffffffffaaffff0000ffffffaaffff0000fffffffffffffffffffffafafffffafaffffffffffffaaaaffffaaaaffffaaaaffffffffffffff00ffffffff00000000ffffffffffffeeeeffffffffffffeeeeaaaaaaaaffffffffaaaaaaaaffffffff
  | 4, 4 => 0xffffffff55555555ffffffff00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c000000000003300330000000000330033fffffffffffffffffffffffffff0fff0ffffffffffffffffffffffffffffccccffffffaaaaaaaaaaffffffaaaaaaaaaaff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffeeeeffffeeee
  | 4, 5 => 0xffffffffffffccccffff0000ffff0000ffffccccffffccccffffcccc00000000ffffffffffffff000000000000000000ffffffffffffffffffffffffffaaffaaffffffffffaaffaa000000000000000000000f0f00000f0f000000000000000000001111000011110000111100001111ccccccccccccccccccccffffccccffff
  | 4, 6 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaccccccccffffffff0000000000000000aaaaaaaaffffffff0000000000000000cccccccccccccccccccccccc88888888f0f0f0f0f0f0f0f0f0f0f0f0f000f000fffefffefffefffefffefffefffefffe00005555000000000000555500000000fffff0f0fffffffffffff0f0ffffffff
  | 4, 7 => 0x5500550000000000550055ffeeffeeffeeffee00000000000000000000000000000000000000000f0f0f0fffffffffffffffffffccffcc00000000ffccffccf0c0f0c0ffccffccf0c0f0c000000000333333330000000033333333fffffff0fffffff0f0f0f0f0f0f0f0f000000000000000ff00000000000000ff
  | 4, 8 => 0xffffffffcccccccccccccccccccccccc000000000000000000000000333333330000000000000000ffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x403c090080050500f04c12001404024020440050100900c10001404024030080050100f0340e0014040180d0140c50100900c0b02940900c02020005010070180500140400c02004005
  | 6, 0, 0 => 0x402403008250018000180506415020006000040342d0141c00180007c270b01c0641260002b0141c06412005800010030a82500400600004018090a4050018000900900c250200060a0270240509812001c0000c25048010200060001f0901d0141908d80001022084200701260001f0781d0141c06d8000680506418020006000060340505c080018000100605805054006
  | 6, 0, 1 => 0x40d03902403001800010060e01a014006000370c0040180d01581f0100900805070007000040240305c3600180007c350901d014196000040d00900c170018000100f014120c40060000409c090081c0018000243301419048006000040680900c250018000c00403c1a01419600004018120c8310018000ac240240507019600030010060bc0d015800010090b80e064006
  | 6, 0, 2 => 0x300100900c0511d80001006068460c80060000409c450801c065800024161101c04843600009014420641210580007c1e07403014126000400e01a0141c001800010090fc19044006000040180d0143e00180001006034050f400600004088090381c00180001006014120f0006000040180900805001800010050703b00400600004024030383a0018000100f024250001b6
  | 6, 0, 3 => 0x403819044010018000c004024290141c60000900c2a0940800180001050024050704f600004138060340500180001006024051340060001f0901d058050718000141c11c010200060000901426064121058000100d0141c054006000040340505c1800180007c09130440701260004b128090141c00180007c091101c0644960001f024481101c065800024050701905c416
  | 6, 0, 4 => 0x1f058440701200580403c27084201181270003001006068051198000105a06805070006000300100900c2505d80016404024031600060000915c05070191058000c0060340504808600004158090141c00180007c1d06805070196000550240506412151800010060680514c0060501f024050704d001c000100f14809094006000090141c144121058000180901419048416
  | 6, 0, 5 => 0x4024640381c00180007c2418c050701960001f1881d0141c0498000100518460004006000040341a00c0500180007c090585f0701261001f0240507047001c000100606805178006000370100900c250018000c0040d00900c12600004024030385d0018000100900c5c0fc006000090145b064121058000c004024020141c60000907019048321058000100d15c05060006
  | 6, 0, 6 => 0x41b4090141c0018000100f0240e1b0006000040246b0141c00180007c1e07405098126000040141c1a8010018000100f1a41a014006000040181a1a0050018041482719c1c06400700009014660641210580007c1e0740507017600004024250141c03180007c1e07405108126000040d0090381c0018000100f0240511c006000040240e0646500180001006024470c8006
  | 6, 0, 7 => 0x2b02403014190498000100900c0211c006000091c8050701200180001006034051c40060000909412044080018000100f0d009048006000130180504808001800010091c005184006000090141c118121058000c0040180d0141b6000090141c0646f10580007c0915c1c0646e6010270240518460001c0007c0915c44070516000000100900c020014001001403c62048006
  | 6, 0, 8 => 0x40341a0703200180001805048310200060102809c210801c049c00010020141c0040060000409c0d0381c0018400506209c1c0001b700004024030143b00180001009070760c8006000040240507075001800010091d0050700060000f0680506408001800010030386c00400600006068190c80800180007c06034050485460000402405070121cd8000c004024250381c6
  | 6, 0, 9 => 0x100f09c6706412001c000108202405070006000040240511c110018000108120019048006000040247f0141c0018000100f084050647e6000041f47c070190018000101c11c3200400601027024050707b001c0001006034051e80060001e02403038080018000100900c461e400600004024250440006d800024050641208c41600004024030fc460018001e00901419048776
  | 6, 0, 10 => 0x90141c064121058000c0090141c11c086
  | 7, 0, 0 => 0x140240e070190200070000423409070120c80070008c0141c0641222c0070001f0141c11812004547000300100f188090141270003001006024050648a70003001089024050641270000409c090801c0647e70000900c0521017020007000300100922005070127000090141c21c080008670106209c0901426048008000040240507019214007000300100507084048017000041540901419048007000040180901483048007
  | 7, 0, 1 => 0x40149a064010009970001a024050706c020007000980249701419048007000040181a0141900054700004078090708a0c8007010092580519c19048008000042541e00c050480070000402405070940001b700006024050649302000700004024920141c1b09170000402405210120440070000403c0901419240007000040241923c120c8007000370c0040240507084700030010092380507019700009070840c8080001b7
  | 7, 0, 2 => 0x4088090801c04800700037010090141c1780070000401809014a30001b700030010091600e0141c700004024050701928800700004284090141c048007000620240507017020007000040244c0141c05c00707c04084090141c1181b80000407809280050489f7000300102402405070847000042780915c050700070009d2700915c0506400700004024050481126c007000090141908c08000867000370c004024050709b7
  | 7, 0, 3 => 0x42a4090141c1b0007000300100900c0506486700006024052a0120200070000403421080050701270000403c0602425048007000040d41e07405048007000041f4090141c118007000090141c064a70200070000402457014a60640070000402405070a50001b70003002405198190480870003002405070a40480870003002405070191c40870001f090090141c1185470000402403038190200070000900c0506408000997
  | 7, 0, 4 => 0x4024050703d26c0070003001003014460480170000407809014260480070000406805070192bc00700005210ae048010200070001f024160141c1c4547000ad024ac0141c1180070000415c050703a0040070000915c0507084020007000040240203805070007000092ac050701904843705004188270241c0001b8000300100900c05064aa700004024161101c05c007000040242e014190001b70001f034090141c048547
  | 7, 0, 5 => 0x9d27009064120c80070000402416014b9048007000091f005070190200070000409c091301c0480070000403c09014b80480070003001006024050485e7000b7010092d805064127000302d4b402405070127000b32c8090141c06400700004024570141c20c0070000409c210941c048007000300100915c05070b170001a0241c064320200070000915c050709b020007000090141c064b0020867000040240509819124007
  | 7, 0, 6 => 0x30010090141c048c170000402403014193000070004007c270801c0641270003001024024030144670000402405064122fc007000be27009064120c8007000042f40507019004007000040247c070192140070002402405210ae020007000042f0090141c118007000060240505c6c0200070000409009070bb0c800700004024ba0141c04800700004024050703a000917000370c004024030144670000427809070120c8007
  | 7, 0, 7 => 0x4024250801c0f400700030010091a005070177000300100d02403014127000090708404832020007000041a005070010001b70000402416310050480070101a024440141c064008000300780900c0504808700030024160141208c0870003001005070171b0017000040241611026048007000c30101e02405070007000300102407405070197000042a409070190c80070000402416014123080070000900c0517412020007
  | 7, 0, 8 => 0x303200402405070467000040245717c1c0640070001f074090141c1181270000400c050648a004007000400100507019054007000040240505c6c04400700009070120c89b0200070001f02405064120605470001f31c090141c0641270000402405070122500070000401809014a32400070000402403014193180070100f09c210144604800800004070120e83200400700004024c515c05064007010270244409819048008
  | 7, 0, 9 => 0x402405070a5048007000060241905c3202000700037010d402405070197000300100907019228327000040240e0141c34c007000040141c34812004d1700004024030141934000700030010620240504823700004024051981905c007000cf3380900c050641270000414809014cd064007000040241c20c120c80070003001005070cc048017000cb010ca024050701270000915c05070a8020007000040240507019324007
  | 7, 0, 10 => 0x4078090141c36c007000040180901419368007000300102402405070cc700004364680141c004007000040240536019124007000040b4090141c1b0007000300101c064170c8017000040242e01419048007000052101208c010200071001f02405070d70001b80000402405118180001b7000040780900c053580070003035404024050701970000909405070170200070000007c1e07405070126000000100900c3f064006
  | 7, 0, 11 => 0x9070a804832020007000300580507012004087000040180912005064007000043640507019004007000090141c1184902000700004024030143a0001b700037010053881900400700004384090941c048007000040780900c053800070000437c090141c1188670000437809014190480071000409c05070190007e8000040241c35c170c80070001e0240507012374dc700004090090141c348d170000f0240506417020007
  | 7, 0, 12 => 0x40242e0146104800700030010093a8050701270000402405070511240070001f01809014e906412700004018690680506400700004024e800c2504800700004024480141c144007000090141c39c12020007000e60240507019020007000000c004024050704760003002405070460201b70000409009014e506400700004024e40141904800700024024052102302000700030024050701938c0870000409009070870c8007
  | 7, 0, 13 => 0x4024053d01c11800700004090093cc0507000700004024f20142604800700030010093c4050701970000404c270141c0480073c004114090141c0640080000402405070123bc0070000402405070ee05c007000370c0090580507008700004088090141c0001b70003701009064230c800700030010090141c3b4127000ec2d00900c050480070000409c210801c0641b7000040242e014eb048007000270242507012020007
  | 7, 0, 14 => 0x370c004188090141c700004024d90141c3480070001f0901d0141c06454700004038050704600400700037010050706c00400700004188090141c3ec1b7000040180905844048007010fa014e907019048008000043e40915c050640070003001039024050701970003009009058050700870000403c09014f804800700004188090141c048f77000040241c3d8190c800700004090bc0141c064007000090141c064f5020007
  | 7, 0, 15 => 0x37010094000506400700034024050701202000700004024ff3f8050480070000402416070121b80070000403c0901419048fd700004148090141c2ec00700009014190486502000700004148090141c3f00070001f0901d0141c0641270000407809248050709170000405805108120040070000409c090a82507000700000010060681601400600004024050708400086700004148091101c0640070000402405070461e4007
  | 7, 1, 0 => 0x4024570141941c00700004024050701241800700004024fe0141c05c007000040340903805070007000040900905805108007000300101a024160141c7000090141c06505020007000300100900c05064d670003002405070191bc0870000403c27034050480070000402405064f5410007000090141c2941210c5470001e0240e0141c020007000040141c06503004007001020110102405064127000300102402405334197
  | 7, 1, 1 => 0x40241c064da0c800700004024200141c11c007000300108d02405070127010090b005070192a800800004024050710b12400700004234090141c1c400700004018090141942800700004024050641242400700004018450141c064007000040840900c0e064007000040e41e0240301400700009014190482310c5470003001006024680141270000437c090141c0647e7000370101c06432004007000040250801419000997
  | 7, 1, 2 => 0x11043c09070190c80070001f01809014191501b700004024050705e000997000300101e024050708a700004148090141c0e800700006024250141202000700004078090150e048007000040240519851048007000040241c0650d0c80070000402403014462a800700004088090141c048007000040181a014d20640070000402403014460008670003002405070840201b700004024050650c08c007000040240507051428007
  | 7, 1, 3 => 0x4024160149a000997000370c0040180906432700005108190480102000700006024570146c02000700004024050701744800700004018090143d1b00070000402403014a50480070000409c1a0141c1b0007000040580509812004007000000181a014190200060000402405108191bc0070000409c093f81c04800700004444090141c064007000090141c178080001b7000090141c04836020007000040240301487048007
  | 7, 1, 4 => 0x370c00403c09014197000040900905805098007000040141908c4900400700005070190480110c547000040901d0141c11800700078018090141904800700004078090141704400700004084090141c45000700030010570141c1b001700113090090141c06400700004148090141c21c00700004018090a825014007000040240e01419060007000000100f02425048006000370c004024250141c7001130780915c05070007
  | 7, 1, 5 => 0x1003038190040060000446c090141c04800700030468040240507019700062464090141c048007000300102402405070bb7000040245701466064007000302749c02405064127000040341d0141c04800700000010090141c1d8006000374600402405070197000370101e0240508c0070003045c0402405070197000040240507019458007000040780915c0545400700024024051081902000700030068090141c064087
  | 7, 1, 6 => 0x40141c0492200400700004188090141c4840070001f0901d0141c064007000370c0044800901419700030010a902405070197000040240347c1904800700006024050483a0200070000915c44070190200070000447805070120051d7000302f89c0240506412700004014260646000400700006024121b03202000700024024050701910c547000000100900c191e40060000402403094120200070000409c20070190491c7
  | 7, 1, 7 => 0x370c0040241c1b03270000409009478050711d700005098190480102000700030010b4024570141c70001f234090141c048547000300100900c0549c12700004024570141c4980070000f024050486c020007000090141949412020007000040704605c320040070003001005070120e80170102749009070190480080001401006068050640070000448c090141c05c007000300240507084048087000300101c0486c0c8017
  | 7, 1, 8 => 0x1f024030141905c547000370100900c05064007000090141c064124b800700004018093f805048007000370c0044b409014197000090149a064080009970000402466064120c800700030018090141905c08700004024050483a044007001104b01e024050700070000401809014124ac007000370c004024050703a70012a024050701202000700030010094a405064127000040241c0650a0c800700004025280141c064007
  | 7, 1, 9 => 0x44d0090141c0640070000401419044010001b7000300100900c051b01b70000402405070194cc00700040050270701905c0070000403409070170c80070003701006024160140070000d08405070120200070001f010240740507019700024024050981902000700030010090141c049327000044c4090141c4c12f7000400501c064122bc00700004024570141c3b8007000000100900c580380060003001024024050703a7
  | 7, 1, 10 => 0x300100900c051441270003701009058053880070000402403014511c4007000044e0050701904800700004024050706c054007000044dc09058050700070001d02405070190484370003002403014460480870000404c090141c0001b7000040241c064124d80070003002405070a804808700030010b40241c0483270000915c050703a02000700004078090141c3680070001f024570141c06535700030010090141905c117
  | 7, 1, 11 => 0x3002405070171b00870001f2a4090141c0645470000402405070194f8007000050706c004080001b7000044f40901419048007000092f4050701902000700004068090142606400700004024570141c4ac0070113c09c0901419048008000040141c1b0010009970001f0240507019048417000300102d02405070197000040241c3b8120c80070003001009058054ec127000300101e02457014237000044e80915c05065397
  | 7, 1, 12 => 0x40251f064120440070000402405071410480070003002405070cc0480870000402405070511bc0070000900c050648a0200070000915c0507140020007000400101a00c05064007000040241c06432054007000040241905c3206000700009070120e8320200070013f1a005070120040070001f0241c064120c93570000404c0936405070007000040240301446358007000040885202405070007000041482708420070197
  | 7, 1, 13 => 0x300114702405064127000090141c064085180070000402403014711b000700004024250141c00086700030010f9024050641270014507c0900c050641270000401809014840001b700004024250801c05c007000090580504818020007000040240551019048007000300101e0241208c3270000450c09058050700070003701809014190200070003050804024050701970000507051048010200070001f0252901419048547
  | 7, 1, 14 => 0x37024053881902000700004018450141900091700004090090141c064f77000040240302c250480070000402405064125309f7000240240507051020007000040243f0141908c00700004024570141c4480071001f0240552c19048008000040181a05805064007000040240507019528007000300241c064170c808700004024250141c2a80070000401809015490480070003001009520050701270001c06432004080001b7
  | 7, 1, 15 => 0x4540090580507000700030188090141c0480870014f05027070190480070001a02405070460200070001f024030145104854700004024050706f1b0007000304410f024050701970000402405070a412400700004024050701253800700004534090141c064007000000105602405070006000300101e024050709170001f0141904823004547000040184501419048007000300240301484048087000041380909405070007
  | 7, 2, 0 => 0x1550a0090141c048007000040780955005048007010270740507046048008000090580510812020007000370c00407809070327000042a4090141c118007000000100d06805070006000040241c1b03200086700037024050706c02000700004068090141c144007000040240554c1904800700004544090141c0480070001f090090141908c54700004018090141954800700030010280240507012700004544090141c000917
  | 7, 2, 1 => 0x40241c210320001b700004024030141726c0070000409c05070120c4007000300101e024030141b700004078630141c0480070500409c21070190001b800004024030148405c007000045600915c050640070000409c210801c0643d7000041880901442048007000090141c06503020007000040d0090801c0480070000455c210141c048007000c80100900c05064007000045580901419048777000040241c0646f0c8007
  | 7, 2, 2 => 0x9d0155e064120040070001f0740901419048237000000101a014190600060102702405098191800080003001009014121b011700030010090141c0650a700004034090141c1e80070000402426064170c800700000010060340505c0060004005027070121b0007000040241601426180007000040241c0c89b0001b7000b343c090141c1b000700004574090141c0480070015c0100956c05070197000045680956405048007
  | 7, 2, 3 => 0x30078090141c05c08700009058050981202000700004018090580500099700004015620641200400700004025610581c0480070000403c06034050480070000458009058050700070000456009064120c80070000402403014d20492f70003001809064120c80870001f0240507019124547000040795f0141c048007000300100901466064127000040240511817044007000090141c2a012374dc7000303200402405064237
  | 7, 2, 4 => 0x30010090a8250141c7001660240507012020007000040900901562064007000090141908c4902000700004188090142604800700004024050701959400700030010160141c0041b7000040241c065520c80070000409c670701904800700004024570141c5900070003003c0901419048087000040b4090141c1180070009d090090155e064007000fa0141c0641202000700004024570141c21000700006024050640858c007
  | 7, 2, 5 => 0x100f09c09014460001b8000090704605c320200070003002405070120e80870000403c09014193800070015c0c0040141c064017000300116a0240507012700004018095a40506400700004024570141c2a0007000040241c048325900071001f02405098190480080000947805070120211d7000040241c210120c80070116809c0901419048008000040780900c051c4007000be59c09014190480070000409c090941c0001b7
  | 7, 2, 6 => 0x300141c064010201b70000409d6e0141904800707c04024250141c0001b800004158090141c11c0070000409009170050700070001f02405198190485470000507019124010200070001f0100603405048007000040241c144170c80070001f024050701942854700004024570141c5b400700004078090141c1bc007000040141c05c5e004007000304416c0240507019700030010095ac050701970000402405064650001b7
  | 7, 2, 7 => 0x401809094050001b7000045c434024050700070001f0d41d0240506412700004078090142605c00700004138220240507000700004024160141c3ec1b70000901419044080001b700009070190c80858c00700004024160141c2191d700004024570157006400700004024050716f0001b7000040241c2a0120c8007000370100d02405070007000040240301487000867000040580507071004007000cf0240507019048dd7
  | 7, 2, 8 => 0x4024160142338c00700004024050641219400700004078090141c5480070000402405070195dc00700030010090141c049127000045d80905805048007000042200507012004007000090141c1b0080009970001f0780900c05048547000090141c5d412020007000300100900c05064717000210141c0641202174700004024fe015730480070000402405070193d4007000040240507172048007000040680900c051b0007
  | 7, 2, 9 => 0x40242e0141905c007000040d01e0240304800700004018091b0320001b7000040240507046428007000040141c0497a00400700005070191c4010200070000401809014a305c00700030010090141c0646f70000402405198191bc007000041600e0141c004007000040901d0141908c00700030010570141c1180170000402405070195e4007000300101e02405048117000040240507017250007000300102402405071787
  | 7, 2, 10 => 0x401426064010001b700004090090141c5e80070003001123024050701270000403c090146c0001b7000045f0090581c0480070003001009070192a83270001f058050701200454700030010090141c2101b75540409c210801c0641280003001009070190c886700004024050704926c007000060244604832020007000300101e024050703d70106209c1d0141c048008000045ec090141c048007000040240519846048007
  | 7, 2, 11 => 0x9d024160155e04800700004034210141c0001b700004168050701226c007000b3010090141c21c0070001f0257f07019048547000160141208c010200070003001158024050641270000403c09014510480070001f090090580507054700030010095ac03014197000980100900c0e0640070000f024051181202000705004148270841c06400800004024160141c5f80070017d02405070190200070000401809144120c8007
  | 7, 2, 12 => 0x3001009608050701970001f02405070191bc547000ec2d00915c05070007000090fc0507019020007000cf338090701904832700004024050706c214007000040701922832004007000e60100900c05064007000300100900c051181b7000046040900c0504800700004025800141c064007000300100900c05064e37000301001409c1c064127000040180915c0542c00700006024570148402000700119024160141c048007
  | 7, 2, 13 => 0x100f09c1d0141904800800030024050704605c0870001f07409058050701270000001005070470040060000507046004080001b7000040142606412004007000040141c118010009970102707444070190480080000402403014170e800700004148270242507000700030010090141c2101270000402586064120c80070000402403014126140070000402405064126100070000460c050701938c007000042f00905805070007
  | 7, 2, 14 => 0x118a0240507000600004034090141c0009970000002403094120200060000901562064120200070001f5600901419048547000040880900c250480070003001081024050641270000402405624122500070000402405620190480070000402416014180001b70000461c0901484048007000ec2d009070120c8007000040141c144010001b700004088090141c05c0070003001009064120c81870102702405070460007e8
  | 7, 2, 15 => 0x4024570141c21c0070000400c05064d6004007000000ac090141c064126000040141c63c1200400700004024160158e04800700030024160141c0201b7000060258d01412020007000040258c0141c0640070003002405070190216370000403c09014124c80070100901467070460480080000402403014461c40070000d02405070080001b7000040180962c0504800700004024570141c0e8007000041480901419194007
  | 7, 3, 0 => 0x105231c090141c064008000090141c05c5e02000700030010095a405070197000040241c118aa0c8007000040180905805228007000240240507019374dc70000414809015910640070015c0c0090141c06408700030024050708405c087000040340507012470007000300100964005064127000040241c0483a0c80070000400c05064e00040070003001062024050701b700004024160154b048007000300105202405070467
  | 7, 3, 1 => 0x90141c0647902000700004024030144638c0070000402405070126552f700004024440701912400700004188090141c1c40070000402405048234c80070000407809650050700070001f024570144206454700004024570141c64c007000090580507071020007000040240507019648867000042d00915c0508c00700004114090141c1b0007000090141208c9b0200070005a02405070120200070000402403014120c4007
  | 7, 3, 2 => 0x90141c064431501b7000044a4050641200400700030010090141c064c67000040901d0580507000700000010090141c0ec0060000402405064126600070000403c28024050480070001f02442064120c85470000f18809014120200070102702405098190001b81000409c20070d70480080001e0240565c12020007000042d009048230c80070000402416014260001b709d9602405070460480080000403c52024051b0007
  | 7, 3, 3 => 0x402419049090c80070000415c05454190040070000915c05070b1020007000044dc090159b06400700030010090141c0e81b700009014a866812020007000040d40915c050640070000407809664050700070000900c05064aa020007000040180d014b00480070001f0241c064170c85470001f0245701426064547000042d0090141c000917000980100900c2504800700004024a001419380007000040245701419424007
  | 7, 3, 4 => 0x409c090141c11c0070014507c0915c050701970000403c09014a4048007000046780901419048007010270240509819048008000044c4090141c0499d700004078090141c6700070001f188090141c048547000040241c144710c80070001f02426064120c85470000905805070e30200070000402403014d2048d17010270d41d0141904800800030010096500507019700030010090141c064857000040bc5002405070007
  | 7, 3, 5 => 0x1f09c1d0141c064127000e60c004024160141c700030010090141c0483a70001f01009094200701270014507c090701904832700004688090141c0647e7000090701922832020007000400101a070190c800700062024050482302000700004025a10141c05c007000046800901419048007000090141c0641210c547000040d409064120c80070000401809014194cc007000040180967c05064007000040240e0141c26c007
  | 7, 3, 6 => 0x4024250141c0000a70000405844070120040070000402405071a504800700030010090b8050641270000401809118320001b70001f03c0901419048547000045a0090141904800700030010090141c2941270001f0241c144120c85470001f078090141c05c5470001f078090141c049a470001f01809064120c85470001f18c090141c064127000300241c210120c80870003001062148090141c700030010090141c065a37
  | 7, 3, 7 => 0x4025940141c11800700004024050705e000867000040240507046214007000040240301419430007000250141c04801020007000370c004024680141c70000402405071a60480070001e024050708a0200070a02702405070120005480000900c050641210c5470009d270090580504800700004024570141c3492f7000300116c024053881970003001019048230c801700040010270941c0480070000403c09014460001b7
  | 7, 3, 8 => 0x40240506417194007000040e5a80240507000700030011a702405070197000000100900c250001b6000a902405070190200070001f024440141c064177000300104a024050701970003001022024050701270002402405070bb020007000042d009014120440070003001009014190490970001f0242e01419048547000370c004070190c80170001f0244401442064127000570141c1b001020007000060241601417020007
  | 7, 3, 9 => 0x4148090141c064f77000370c00402403014197000090141c6b0120200070003702405064230200070001f024050641242454700037010160141c0040070000403c090148404800700004024050646f08c0070000900c051b0080001b70000402405070126ac0070000402405070a51bc0070000401809210120c8007000046a8090141c0640070001f0244401426064127000400500f09c19048007001a9010ca02405070127
  | 7, 3, 10 => 0x90141c0650d02000700052024050706c020007000090141c064da02000700030010090141c05c9b70001f02405070190486e7000046b8090141c0480070000403c09014171b00070000403c520240511800700030010090141c065ad7000044c40900c050492f700040050270641208c0070001f024440141c144127000040180905c6c0c80070003032004024050701970001f0180911005064127000042040506412194007
  | 7, 3, 11 => 0x4024160141c05400700030024680141c04808700037010090141c2100070001f0240519c1c0641270003002419048230c80870002706805070190200070000402419048c20c8007000370c00402405064117000370c009014e2064087000090141c0641210454700004188090141c214007000140101e0240e07000700004024b9064120c8007000046bc090141c0640070000409c210801c118127000000100901461180006
  | 7, 3, 12 => 0x4188090141c0007e700004018090483a0c800700030024056dc19048087000046d8096d405070007000046d0090141c048007000090141c06412104007000090141c6cc120200070000464005064120040070000410819048320040070001f0ac090141c064127000040240301419001b270000437c0900c0506486700004024160a4050700070000403c09015b1048007000300701904832004087000046c00901419048007
  | 7, 3, 13 => 0x4188520240508c007000046ec090141904800700004188090141c6e8007000040705104832004007001b92c8090141c0640070001c118120c80102000700009014260641210c547000040240507084000997000090141c11808000917000041882708420070127000090141c0641710c54700037010620240507000700009014420641210c54700004024056e0190480070000409819048320040070000403c09014120e8007
  | 7, 3, 14 => 0x30024052101208c0870000901446048110200070000402405070196fc007000040882f02405070007000040242a09420070007000090141c064121044370000409009058056f8007000090141c1441210c547000090141c6f41202000700004025bc014190480070000403c2202405048007000300240506412044087001450240507019048437000000100900c0511c00600117010090141c064007000042d00900c0505c007
  | 7, 3, 15 => 0x4148090141c290007000090141c065c00200070003002405098190480870500403c270841904800800004070460c8010001b70001f070190483200454700009014660641210c547000300240510819048087000370c0090141c210087000040240519819048007000040240507019428007000400100f1880504800700004024050703a0009970000402403014f606400700004018090145305c0070000f02405064080001b7
  | 7, 4, 0 => 0x4070171b0320040070001f010090141c11c0070001f07409070190483270000002405070190484160003032004024050706c7
  | 8, 0, 0 => 0xbe0100900c05064120020000501f024050705104800800040010090141c210120020000c0140101e0240507012800004024050701226c0070e0000100d02405070b004800800004024160141c048004be000024050701904808708008000000241c118120c808001c000c155010090141c0641280000403c0900c050486c00200070404090090141c064008000044e8060240506490002000011b6024160141c04800800000010090141c06485001c004fc04024160141c0001b8
  | 8, 0, 1 => 0x300100905805070b004a0002cc0402405071c606400800004148092b00507019002000000040141c0485e00400700004188090141c0485e00200001009714160141c0480080001f01009080050641208e000000ec2d0090141c048007001c4010090141c0641200200007c0401419048230040080009d010060241601412002000010092ac570141c064008000370c0090141c06412022000084090141c064aa02000800004078090141208c08002000000300100901419048187
  | 8, 0, 2 => 0x1f0101e024050700006e0000c004078ca02405070128001c8024570141c0640800200001024024030141900086800040010090141c71c1200200007c04024030145104800800014010090141c33017002000078090800507012020008000040d406024050641200200001021024570141908c008000be01006024160141200200001024024200141c11800800030090090141c0641202200053c04024050701905c0080009d010520240507019002000000040241c144120c8007
  | 8, 0, 3 => 0x10090141c34812475c000c0040580507012004008000090141c064127380800200000004090090141c17800700040050090141c118120020000100602457014121b0008001cd010090141c1181200200073004024570141c0640080000472c06024570141900200007c04090090141908c008001100100602405118120020000100911005070460480080003001009478050701904a000100097280507019048008000040340908005070120020000100907019049c90c8008
  | 8, 0, 4 => 0x40900900dd0014190020400100908005070d7048009000093a0570141c064080020000c0090141904823020008000370c004024160141c0020000000407809014260480070000402420014f40701900200073c040240507019048008000040141c064170040015200000004024570141c42c007000040141c06412004006920000000915c0507084020007000040781d0141c048001520000c004078090141c0492f800030010090141c064e3002000024050701904818020008
  | 8, 0, 5 => 0x42f0090141c0640026600074c040240507019048008000b3011d2024050701900200007c0911005070190480080003001024024160141c0020000102102419048230c80080000403c2702405064170020000500409c09070cc0480080003001006024570141c066000010ce01809014190480080000402405064b00481800200001052384090141c0640080001407c090141c0486c002000100040240301446048008001d101009058050701200200001024024160141c38c008
  | 8, 0, 6 => 0x9758050701904808002000000040e41e02405070007000090141c06412020004be000010090141c0641275400800004024160141c06400266000750300100602405064128000044e80915c050701900200026004024a00141904800800004090090141c064006920007200907019048320200080000401809058050480800200007c040800507019048018000ec01006024050640006e0000115a078090141c04800800004024160141c048430020000100915c0507019214008
  | 8, 0, 7 => 0x905805070190200006e00001009478160141208c00800004024571101c064120020001000409c050641208c00800004148090141c064080020000c1da010090141c06412800004024570141c065d900200007c0402403014121b00080009d0180901419048080020000c004760090141c0641280001e0240575c1c048080020000003001009014420641270000472c0602419048320020000c1100101e024050701280005209c090141c064080020006e4040240507019048008
  | 8, 0, 8 => 0x41400d024050701200200000004024050704600086700030274040141c064120060001001f0240301419048008000be01809014190480800200001021024680141c048008000000241c210120c808001c00010090141c0651c0001b8000040142606412004001520001000402405070171b00080000001062148090141c001c000c0090141c064b0048088000040242001419048180020002b40402405070cc04800800000010090141c065a3001c0001021024200141c0486c8
  | 8, 0, 9 => 0x1f01021024050704604a00000004024050708704800700004024160141c0480021a0000106202405070190001b8001dc0100900c05064120020000000415c050642300400700004084090141c0640024600001021025db0141c0640080000900c053481904808002014010e109c090701904800900000010090141c118aa001c00000040240507012250007001100100915c050704600200007c0409009080050701980000403dcb0240506412002000010090141c0485e000548
  | 8, 0, 10 => 0x300141c06412004080020000000402405070a50480070001f010090141c064490020000100507019049e00040080000404c09058050701200200007c04024480141c06400800000010091a00504823001c0001009058050981c048008001df0100900c050641200200027404024050641204400800040010090141c33012002000000040240507019670007000370c09d010090141c0660000c0040180907019048328000045f0090141c06412002000778040241c06412774008
  | 8, 0, 11 => 0x415c0566c1c064010020000c00403c090141c06412800004078090141c049dd0020000c01f010090141c0641b800000010090b80506412001c00010ce024570141c064008000044c4090141c0489b00200007c040244c0141c04800801027024050981c06412002400011e20240507019048008000040240507046048e3002000011e102403014190480080003027404090090141c0660000113a0241c064120c800800030024200141c06412022000010240240509819000548
  | 8, 0, 12 => 0x4090090141c065e0002014010090141c0641279400900004024680159b0701200200079004024160141c04800800004024160141c0488b0020000c00407809058050701280000409c090141904865002000090090141c064e302000800004024160141c048003ee0000100978c0507019048008000140240507019048dd0020000101e02403014120009f800004090090142606412002000100040241c064170c8008000370c0090141c0640800200005004188270241c048008
  | 8, 0, 13 => 0x409c090801c0640006e0000101d024050701905c0080000900c0506412021c200200000030010090142606412700145010050701904801002000000040641208c32004007000090141c0641202043002000011e1148090141c0640080009d024570141c064080020000111e058050701200400800000010060240506449001c000c024024050701902000800110010090704604832002000260090141c0641202000800040338090141c0641200200001021024160141c05c008
  | 8, 0, 14 => 0x11e7084090141c06412002400000040780900c0505c0070014f010090141c144120020000100901419048232bc008000040240301419048dd00200000004114090141c0640070013f0240507019048080020000500401809014cc048008000000c004018090141906dc1f010090800507019048549000000258d0141c04808001c000100f025e60141904800800009058680141c04808002000024050641208c08000dc800040024160141c04808002000010060249215c05064008
  | 8, 0, 15 => 0x402403014190489b00200051404090090141c0640080000466c1c064120c8010020003b004024030141905c008000304400402405070a404a000010240251e05805070008000043380907019048320020000101e0240507012001e98000000101e0241c0c80006dc000101e02405070127240080003001027024050704604a00000004024050701970000700004024030148406412002000010050715e064120040080000402420014420641200200007c090141c064127a0008
  | 8, 1, 0 => 0x300101a02405070190020000c004090090141c06408800004024570141908c001520007b004024570141c064008000090141c064120200021a0003b0040241c064320001b800000010090141c064001f9c000100900c0506412001eb800004024050641204408002000000040240566c19049ea7000b50101e024570141c0020000001f0240510819048547000370c0040240507019022000000041a0050701200400700004188091a005070120020000c009015d707019048088
  | 8, 1, 1 => 0x155010090141c1181200200000037010090141c0640070000007c090141c06412691c0007c0402405070194280080000001024024680141c001c00398300102402405070198000000100f1480901419001c00011d2024570141c064008000ad010060245701419002000010060240506412001ea800004025ed00c050640006e14f010092ac05070190480090000407409014260641200200027409070190483202000800004090090141c57819002000010e102405070190f4008
  | 8, 1, 2 => 0x21024050701905c080020000100602405065f004800800005070190480102000372000000047bc090141c06412700000010090141c1b049001c0053c04024570141c064008010c709c090141c064120024000c01f010090141c0641280001f010090146606412002000010090141c064127b80080004007c090141c35c1200200007c0402405070a40480080000001009058050708a001c000000402405118120600070000007c090141c06417151c40010270141c06412001359
  | 8, 1, 3 => 0x10160141c05c01001c000112c090090141c06400800004188090580507017002000010b4024030141c04800800030010090141c210120020002d40407809070120c8008001f20100905805070120020000115a0780900c050480080002402405070460480800200001009248570141c1b0008001d30100900c050641200200001006024570141912400800004078090141c7c412002000024200141c06412020dc80001f084092ac050701904a000010270240507019228008
  | 8, 1, 4 => 0x15507c090141c064120020000500403c270241904800800040050090141c33012002000000300240507046048087000040242001426064120020000102402405070510480080000402419048230c80015200000004024050641242400700030010090141c0489b0020000c00402403014190489f800004024a000c05064170020007b0040241c064120c8008000000100900c050483a001c00778090141c06412020008000000c004024050706c06dc00010210240507019430008
  | 8, 1, 5 => 0x4024570141c064001fa0006e404148090141c064008000090141c06412020007d601f0101d0240507019048009000307d004024050701904a00000030010090141c1441270000402403015f306412002000010570141c06401000548000060240506412374080020000000402405070511c40070000007c090142606412151c0000004088090141c048007000047480907019048320020000000409c210801c06412700030010060240506417002000090090141c06408000dc8
  | 8, 1, 6 => 0x300100f024030141904a00001009015f80701904800800040010090940507012002000010090141c064127dc008000ad0100915c050706c0020000100f02405064120007780001f0101e02403014120020000100905805070170011d800004024570141c064007aa000011f602405070190480080011002403014190480800200053c040241c064120c800800006024052101904808002000000300100900c050641770000415c0507019004002460000000400c05064010001b7
  | 8, 1, 7 => 0x40240507019048dd10e000010624c4090141c048008000ad0100915c050710b0020000100915c050706c124008000040141c064121780100200001062078090141208c00800040010090141c2ec120020000c004024ab0141c06412800000024050701922808001c00000400101a0141c0640070000472c1e024570141c0020000100915c05070197c0008000040141c3481905c010020000c0040240301446048008000370100915c050701900200001024024050706c000548
  | 8, 1, 8 => 0x30720090141c06412022000704090141c0641202000800000010090141c1c46c001c0000004148090141908c007000005141f0240507019049c000c014010090141c1181280003001021024050641208e000000050701905c01020007000040240507019049fa002000010050701904801000d18001f902405070190480800200002405070462c01202000800004018097b416014120020000101c064120c80100054800004384090141c06521002000010090141c0650c470008
  | 8, 1, 9 => 0xec0101e024050700006e000010090141c21012000dc8000045580f02405064120020000101e2d0090141c05c00800004018090580566c1200200001005071c634812004008001fd0100900c05064120020000100602405064127f000800030011cb018090141904a0000c0040180915c050641280000915c050701937408002000090090141c2101202000800004090090141c0645e00200001009080050706c0001b8000043381e0240507012002000025fb0141c06412020008
  | 8, 1, 10 => 0x4148090159b0701900200007c0402405070460001b80000402405070cc049e80020000003002405070840480870000472c1e0241c04832002000010090141c718191240080000402403014190491c00200001009070197c0120c80080001f010160141c04801002000010090141c3481217800800009080050704604808002000024570141c21019020008000370100907019048320020000c004338090141c0641b800004090090141c06400346000011e60141c06412004008
  | 8, 1, 11 => 0x1009070a404832001c000101d024570141c064008000040900979805070190020000102402405071c634800800000024050701217808001c000100900c05064001501b80001f024050641208c080020000001f018090141904854700004024200141c144120020000c01407c090141c064128000040240566c19049fe0020001000402405070120e80080001407c090141c06471002000100040241c0486c0c80080009d078090141c0480800200032c040240301419048008
  | 8, 1, 12 => 0x1f010090141c066000020000c01f0100900c0506412800040010090141c048940020000241c064120c8dd020008000040240301419049ff00200409c0901426064120005490000459c0900c0506412002000000370100900c05064007000040258d05805070120020000000402405098460480070000402405070190200021a0000c0040241c064170c80080003027404024160141c04a00007c04090090580507000800014010090141c0648a0020000001f0240507051048547
  | 8, 1, 13 => 0x300100915c05070121b20000c110010090141c118128000370c004084090141c06600044004025d60580507000800004024160141c049e0002000010098080507019048008000040240301419049fe0020000241c21019048320200080003010004024050701905e0000100507046048010200080000480406024050486c00200001062148090141c0640080001f010095fc1c06412002000012010180915c05064008050040240507019001a406e4000000401809014460001b7
  | 8, 1, 14 => 0x40240301419048004d6000000040240580c19048007000000dc30010090141908dc000100602416014120011d8000060240566c190480800200007c0402405070191bc008000040740907019048320020000102102405070190484380000402405070a506412002000010240240507046020008000b3010090580507012002000000c8010090141c064007000090141c210b00480800200000030010050641208c0170000401809015d706412002000010920141c06412004008
  | 8, 1, 15 => 0x4018090141904800816000010050701981012004008000090800507084048080020000100900c0534819228008000be010090141904818002000000300102402405064237000040900924805070190020003b0040240507019124008000045d82102405064120020000c004338090141c06412800000570040240507019001c00000300101e024050701b70000402405070194301200200000004024050708405c0070000007c0915c0507019151c0007c050701904801020008
  | 8, 2, 0 => 0x4018090580504800152000824040240301419048008000cb0c0040141c064120060000000915c050642302000700009820570141c0640800200409c090141c57819048009000060240301419048080020000100928003014121b0008000ad0100507019048010020000c09d02405070190480880001f090090141c06408002000010090141c1181277400800000010270240e07019001c0001006024050641281c00800004024030141904a060020000113102405070194c0008
  | 8, 2, 1 => 0x40840507019048af00200007c04560090141904800800004025d60141c0485e002000010680141c06412004008001100100602405718190020000105202405070190005480000007c090701904832151c000240507019049e00200080000402457015d7070190020000100627009064120c80080000407809070190c80006e00482c2102405070190480090003001006024050486c00200482809080050701904800900004090090141c066040020000dc045b0090141c064008
  | 8, 2, 2 => 0x371000402405070190020000dc04078090141c0480080000407809280050701200200000004024030144605c0070000409c05070190488b00200032c30010240240507019800000010050641204401001c00834040240507019048008000210241c064120c80800200001009058050705e0001b8000040141c2101200408002000000300100900c050486c7000370c004024030141c0660000c0b50101e0240507012800000010090141c83012001c002b404090090141c064008
  | 8, 2, 3 => 0x110010090141c0485e002000440044a8090141c048008000300100602419048320020007e409014e9070190480080000403c0900c0511812002000000040240566c1904939700009478160141c04808002000100270141c064120200080000415c05070d206401002000010240240507019124008000040780900c057181200200007c04068090141c06400800009058050701202000372000000040241c118320001b700004078090141c7c01200200001027084050701905c008
  | 8, 2, 4 => 0x4058050701905c01002000078090141c048dd020008001cf010090141c0640021a0000c0040249215c050701980000015c050701900408001c00000040141c0643d0040070000409c090141c2e0120020000101e024200141c0001b800004025d707019048320020000c004078090141c05c00800004024050701904a0e0020000c004024250141c04800800004024680141c348120020000100915c050701981c008000000101e0240507071001c00000040900901419044007
  | 8, 2, 5 => 0x1e024050701226c0800200010014024050641208c00800000024050701902000245c000120f078090141c048008000090141c0641210c0015200001006024050641219400800000010090141c33017001c0001009110050641208c008000040242e11005064120020000c004024570141c1b000800000024680141c04808001c00078090141c210120200080001f010090141c210120020000c00403c09014190480080000443c09058050701200200000005070121b001020007
  | 8, 2, 6 => 0x13f010090141c0485e0020000c0040141c064120045480004001009016120641200200007c092ac050701904800800000090090141c1b008001c0002405070190480800211800000024050701904808001c0084004024050701904800800004070d2064120c8010020000c004230090141c06412800000010096840507012001c00000040180903805064007000040180915c05118120020000101e2d00915c0507000800004084090141c06521002000018090141904808000548
  | 8, 2, 7 => 0x402405070192c04900200002405070190480885000800004384090141c0641700200084c040240507019048008000040240506412044001520000c00403c2702405064128001f901021024050701904a0000001c064120c8010200070001407c090141c118120020000100947805070120011d80000405805071c60480100200007c04024050705105c00800004024160141c3481700200007c097280507019048008000040241c0641281c32002000011d20780900c05048008
  | 8, 2, 8 => 0x1f0100900c05118120020000c0040780915c05070128000be01006024050640006e000010090141c06412858008000040900905805071c600200007c04024570144206400800030010090141c0483a0020000c0043380900c0506412800000024160141c05c08001c003b0040780900c05048008000300102402405070191520000c0040241c0486c0c800800004024160141c048003460000240507019048af02000800000010090141c21c00219c000100915c0507019002158
  | 8, 2, 9 => 0x2190101e024050701200200000030010090141c064717000047200915c0507019002000024570141c06408000548001550100f02405064120020001001f024051081904800800000010620240507017001c00734040141c0641200400800006024050661804808002000000402300507019048007000300100900c057181904a00000004068090141c1b00070000408409080050704604a0000100985c160141c04800800004024570141c064004e600009c090141c06417020008
  | 8, 2, 10 => 0x4024050641208de80020000121c090090141c0640080003001024350090141c06600040830010050701904801800004758570141c0640100200073404090090141c064008000000100915c0507084001c000100f188090141c0480080001f010090141c05c6c0020000c0090141c064123740880000486c090141c0641200200053c1f02405070190485480021a010090141c064120020000c004024200141c0641b80000915c0507019020002460000000900c05064080001b7
  | 8, 2, 11 => 0x3001021024160141c04a00002405070190485e020008000000102f034090141c001c003b004058050701200400800004025d61a00507012002000010090141c064430001b80001f010090141c330120020007b0300100900c0506412800005071c6064120040800200002405070d206417020008000000101a0241c06432001c000101e024a000c05048008010e109c090141c11812002400010df02403014190480080004007c090141c0641700200007c0402442064120c8008
  | 8, 2, 12 => 0x2402405071c6064080020004400415c050701900400800014010270841c0641200200007c040241c064170c800800004148df02405070190020000101e0240575c1c04800800004018092b00506412002000010090141c06412794008000300101d024050701904a000010090fc0507019048008000046d8090141c064120020004fc0402405070190001b800000010060240505c6c001c0077c04024050701905c00800004024161a0050700006e000011d20900905805070008
  | 8, 2, 13 => 0x40141c06412005e80020000100602416014d20480080001f090090141c064121520000000401809064170c80070000409c210141c0486c00200007c09058050701202000800004018090141c0485e0020000c0ec0100900c05064128000090141c718d2048080020000c00409c09014190482380014f010095fc1c06412002000000040241c210120c80070003001201018090141904a0003b00409009058050700080000915c050701986008002000000300101e02403014127
  | 8, 2, 14 => 0x40010090141c0640026600074404024050701904800800000018090580504808001c00010090141c0641726c008000000100f0240506417001c0055404024050641208c0080003001006270090141904a0001881e02405070120200080001f0106202405070120020000105202405070d2064008000040261e0141c06412002000010090580507204048008000048740915c05070190020000101e024050701912400800004024200141c06471002000050043e80507019048008
  | 8, 2, 15 => 0x100901419048c2001c0000030010090141c1181b70003001062024160141c04a000010090141c0641210c0080004002405070190200006e00053c04024050704604800800000148090141c06408001c000101e02403014b004800800014024050701905c0800200000004024052e419048007001d2090090141c0640800200084c04024030141904800800000010090141c11849001c004fc04024680141c048008000ec0141c06412004080020000100917c0507019048008
  | 8, 3, 0 => 0x10090141c05c3a001c0002405070190480887c0080000001009070171b032001c0007c04024570141c144008000040141c118120040015200001013024680141c0480080003001009015d70701904a00001009070190c8080001b80000007c091100507019049c0007c1d0240507019048548000000c0040900905805071c00000040240507012614007000370c00409c090141c0660000000402405070193d4007000000c0090141904823021c00024920141c06412020008
  | 8, 3, 1 => 0x2702405070121b00800200000004888090141c06400700004018090580504818002000010160141c2c01200400800004090090141c118001520000100988405070190480080003001005070d20641200600001220024050701904800800000010090141904865001c00010b4024160141c048008000ad0100915c0507046002000010e102405070121b00080000403c2702405118120020000100900c0506412060008000045680f02405064120020000c0c8010090141c064128
  | 8, 3, 2 => 0x2405070d704808001c000c004090090141c348198000090141c06412124080020000c01401009014190482380001f010090705104832002000000300141c064120040870001f0101e02405070170020000c00900c0507019048088000040240534819048110020000100d02405070120005480001f024200141c0641215200088c04078090141c0480080001f01006024190483200200007c050701904801000548000cb0c0090141c06412022000000040780903805070007
  | 8, 3, 3 => 0x9d0100915c0566c19002000100040241c118120c80080014f010090141c71c120020000000402405070120d800700098010090159b0641200200001052025d60141c0640080004007c0915c0507019002000011b6148090141c064008000000c0240240507019021c0007c240240507019000548000300100900c05064b004a0000100908005070460001b800224010090141c0641200200001009080050701938c0080001f0100f02405064120020000000402405070461c4007
  | 8, 3, 4 => 0x110010520240507019002000010090141c064174700080001f01024024050701915200001809014190481802000800004024050701904a250020000141c064b004801020008000370c00402403014190020000101e024576d4050700080000431c090141c0641200200044004018090580504800800014018090141904808002000000090141c0643d02000700000010051081904801001c04024200146707019048009001df0100915c0507019002000000000100606805064006
  | 8, 3, 5 => 0x4090090141c210120020000c0044c41e02405070128000041281a02405070190020000c0090141c06412020548001020c004024160141c04a000090090141c064b00200080009d0100966c19048320020000241c348190483202000800004188090141c064170020007c804024050701904800800004024030141904843002000000040781d0141c048007000000c004068090141c065c00010050641208c010200080003007c04024051081904a00007c0402405070120e8008
  | 8, 3, 6 => 0x40240301426064120020000106202405071c6048008000000c004024050701226dc000001f02405070460485470009d010090141c064490020000113107809016260480080000402403014190480021a00000030010090141c2101270000407809080050703d0020000c01f010090141c0641780001f01005070190040006e00001024024050642302000800030320040240507019002000024160141c7181202000800004078090141c0200006e0000100915c0507019374008
  | 8, 3, 7 => 0x40840900c05064170020000c0090141c064080001b80011001005070a4048010020000c0040780900c05064128000044e8060241904832002000010090701904832374008001cd024050701904808002000010090141c8a01904800800000010090149a06400265c000117c018090141904800800131024050701904808002000050090141c0486c02000800227010090141c0640026600000004024160141c2a800700000010050981904801001c00050090141c0641222c008
  | 8, 3, 8 => 0x5004084090141c118120024000c00402405070190201b801196024200141c0641200240001052090090141c118008000ec024160141c048080020001000409c05070190001b80003044004090090141c06600044004090090141c290008002240100900c0506412002000010090141c210b00480080000002405210ae04808001c0000004024570141c0e80070000403d3a02405064120020000dc30440040240507019800004078090141c04a290020003b0040241c064170c8008
  | 8, 3, 9 => 0x1f0100901419049090020000000402405070d2048d17000302f804024050701904a0000100915c05070190022b800004018097181904832002000000040241c0483a0c8007000300100908005070190f600001009080050701226c00800030010160141c064120060000102402405070cc048008000000c00402405070171b1c003b004188090141c04800800110024570141c06408002000000040141c1b0010001b7000040240506412060008aa00000004024bd0141c064007
  | 8, 3, 10 => 0x122e0240507012001c000113a01809014a304800800000011370240507019001c0002405070190200006cdc80003007c04024050705104a00007c0402405070511c4008010270240507019048008b640000004070190c8010001b7001c10100900c050641200200044004025d60141c064008000300240507019048080020008b00402405070190480080003001024024160141c0660000102402403014190009f80000403c09015c60641200200409c090141c11812000549
  | 8, 3, 11 => 0xec010060241904832002000778300102402405070198000000101a0240507046001c000101e0240507012374008000040780903805070190020000c0270240507019048088000cb0100915c0507019002000010090141c0486c47000800014010090141c064aa0020000123001809014190480080001f0100901612064120020000122f0240507019048008000000dc040240538819001c007f404024570141c06400800030010e1024050701904a000010090141c064af0001b8
  | 8, 3, 12 => 0x3002405070d20641202200001027024051081904800800004024a0014190480027e0000100900c0506417000548000040263200c050641200200032c040241c064120c800800004024570141c065fe0020003b00403c09014190480080001f010090141c118170020000c01f010090141c0486c8001fd0100907019048320020000101e024050701259000800030010ce024050701905e0000100915c05070197fc008000ec0101e02405070170020000102402405070198c4008
  | 8, 3, 13 => 0xc00401809064120c9c000180915c0507019020008000b50101e02405048230020007e404024058cc19048008000040241c064120c9fe002000078090141c048080012f80009d01024024160141c0020000102102403014121b0008000041882702405048230020000100907019049ff0c800800004188090141c2c0120020000106202405070124c8008001df010090141c0647100200000004024050701940c00700030274040240566c1904a000024160141c2c012020008
  | 8, 3, 14 => 0x4024160141c0640021a0000c0ec010090141c064178000000c00403c0901419049c00010160141c04801020008001100100d024050701200200001027024050981904800800030010090141c2101904a0000000401809058050001b7000090141c064120200027e0007e40402405070190f4008010270740507019048001524000c00900c0506412020008000040900915c050706c0020000102402405070bb048008000000c004024250141c049c000c0040240507019048dd8
  | 8, 3, 15 => 0x40180901419048008aa00007c090141c064080001b8000090141c064123740037200077c1f024050701904854800000010094780507012475c00010090159b0701912400800000010090142606460001c000100915c0507019860008001450100900c05064120020000100908005070460f400800004024051981c0641200200053c04024050641208c008000040910f0241c0643200200000004024050642312400700000024050701904843151c002cc040240301419048008
  | 8, 4, 0 => 0x106209c090141c0480015240001027024050705104800800000010b40240301412001c000101e02405070127fc008000400100915c0506423002000010620a0090141c0480080001401005070cc0480100200009c090141c118120200080000409c090141c1b00006e000010e102405070460480080001f01027084050701904a00000030010090141c0483a7000044c4090141c0648a002000078090580507012020008001fd0101e024050701200200010004148270141c064008
  | 8, 4, 1 => 0x4fc091a00507012001c00010570141c06449004008000ad010090141c064002460000c1fd010090141c06412800000024050706c0200006dc000240507019049dd0200080001401006024050640006e0000c0090141c06412020438000090141c06412020008da000010090580506412060008000090141c06412020008d6000010090141c2c0120e800800030010ce02405070121b201407c0402405070190001b900004078090141c049fe002000734040240507234048008
  | 8, 4, 2 => 0x100f09c09014190480015240010004024160141c05c008000000100f0240511812001c000113102405070190001b80000007c090141904823151c0005004024050706c0001b800004024050701905c430020000101e02405070120440080003007c0402405070191c6000000370c00402405070197000000241c064320200006dc0001009014420641210c008000090141c06637048080020000c004188090141c0641280000437c090141c0486c0020000100900c053481905c008
  | 8, 4, 3 => 0x10090156206412001c000c004024050701986012800004024050701226d64002000010090a8250141c04800800030010d4024050701904a0000840908005070190480880000403c09014190486500200007c0900c0507019048548000300101e024050701905e00001006025d601419048008000040580566c1c0480100200000004090090580508c00700030010570141c064120060000100900c051181202000800004024050701904a380020000102702405070124c8008
  | 8, 4, 4 => 0xdc040240507046001c002740401809064120c8008000040241c064120c8004be00000030320040240507019700004188090141c048080020000102809c090141c048008000040900905805070004760001882702405070120200080000402405070510484300200001009070190483206000800000010090163906412001c0001062384090141c0480080000414827024050706c002000000370c0040240301419700000078090141c0200006dc007e4040240510819048008
  | 8, 4, 5 => 0x1009014f407019001c00010090159b0708404800800004078090141c0012f06e0000dc300116c0240507019800110010090141c718d20020000c0040701904832004008001de01006024050641200200000030010090141c06499700004084090141c71c12002000000040240507019001b2700000010090148404823001c000100602457014190200080009d0100f024050641200200001024024160141c000548001f9010270241c0641200200007c0402405070461c4008
  | 8, 4, 6 => 0x414a0102405070190020000c118010090141c064128000040242607019048320020007e40401809014190480080001f010090141c8d01200200072c1e0240507012020008001020c004024030141904a00001024024570141c11800800004024030141c21012002000514300240507019048088000000c0040240507178049c000c004148090141c064128000040241c064120c843002000000040263b0141c048007000046885202405070190020000c004024050701904a3a8
  | 8, 4, 7 => 0x101c064170c801001c0000004024a0014190489f700014010090141c2901200200000004024680141c05c0070000409c090141c1180006e0000c004024050701905c0880001f09c090141c0641215200010009070190483202000800004024050701904a3d0020000100905a3c0141c048008000042700900c05064120020000c0090141c06417020008000000c0090141c06412021c00010522c8090141c0640080000002405070a404808001c000501f084090141c064128
  | 8, 4, 8 => 0x40240519819048430020000100915c05070190023e80001f010091a0050701200201407c090141c06412001a49000000c00900c0506412021c0007c0900c050641200054800000010090141c3b412001c00024a000c0506412020008000040900905805070d200200000000010090141c11c00600000010090142606412001c00000160141c0480102000700000010090141c11800265c00010090141c064172bc008001c101009070190483200200007c045b80901419048008
  | 8, 4, 9 => 0x409c1d0141c06412002000010090141c210d20480080001f024050701904843152000011b609009058050700080000403c6202405064120020002d404024570141c0640080000409c090141c210120020002cc0402405070121b000800000010090141923c12001c00000090141c210080001b7000400500409c1c06412002000000090141c06412374dc7000040242e0141c0641200200007c04070190483200400800004024570141c0663f00200007c040240507019048008
  | 8, 4, 10 => 0x40242e01419048001520000c240010090141c06412800004071c6064120c8010020000100900c05064127240080000403c090141904811002000010090141c0646f10c008000270840507019048080020000000402405064170440070000403c0901419048001520002f8040180901446048008000040240507019048850020000102702405070171b000800000010090150e06412001c000105209c090141c1180080000401809064120c8001520000100915c05070b1064008
  | 8, 4, 11 => 0x403c09014d206412002000025d6058050701202000800000010090146606412001c00000040240507019428007000000dc30010090141c1b1c0001006024d2064120c8008001df024050701904808002000100040241c064320001b8000ec0101c064120c801002000000620240507012020007000ec010090141c06400246000010090141c064129040080001f0100901419048110020000dc3007c04024050701982740409c090159b064120024007041f0240507019048548
  | 8, 4, 12 => 0x40240507019048650020000840900c050641202000800000011580240506412001c0000004024050981905c0070003007c090141c064120220000102209c090141c048008000040240519c1c064120020001001402405070121b0008000000c0090141c06417021c0001009015c6064120440080000007c090141c06412151c000dc30010ce024050701980000401809064120c818002000010060244401419048008000300240507019048083720000102702405070120e8008
  | 8, 4, 13 => 0x40740911005070190480090003002405071c60641202200000004148090141c118007000040242e01426064120020000000420409014190480070001f01009014260641200200001009014190482310c008001df010090141c0648a0020000c0c8010ce02405070198
  | 9, 0, 0 => 0x1006024050701904800152400010090141c06412001eb80000402405070190489b0020000102102405070190001b8000ec010090141c064170020000000403c090141904800700004024050708406412002014010090141c348190480090c004024200141c0641200240000004078090141c05c007000044e806024050641200200000004024250141c048007000040240507019048dd0020000000401809064120c800700004025d605805070120020044c41e0240507019048009
  | 9, 0, 1 => 0xc004024050701905dc00000040141c064010001b70c004078090141c064120024402740402405070190480090000402405071f30641200200001009014e9070190480084400402405070d2064120024004fc04024160141c0480080000401809015c6064120020000000402405070120e80070000001009070121b032001c000100900c050641202000807c0402405071c60641200251001027024050701904800900110010090580507012002000050090141c06412020008
  | 9, 0, 2 => 0x1021024570141c0641200240032c0402405070190480080000402405070190491c002014440040240507019048009000090580507019048080020007f4040240507019048008000b30102402405070190020003b004018090141904800800004024570141c718190020000c00402405070460480083b01f010090141c0641200254f07c04024050701904800901009478200141c0641200240007c04078090141c0480082f840010090141c06412002400440090141c06412020008
  | 9, 0, 3 => 0x409c090801c06412002000010090141c064120011d84fc14010090141c06412002400010090141c064127f8008000ec0100915c05070190020000c01f010090141c064128000000101e024570141c001c00010090141c064127fc0080001f010090141c0647100200001006024160141c048008000000dc040240507019001c0001009080050701905c00807c04090090141c06412002400010090141c064001501b800004188090141c0641200200001009071c6064120c8008
  | 9, 0, 4 => 0x7c04024200141c0641200240001024024570141c06400800004078090141c06417002000010090141c0641200091800006024050701904808002000010097b4030141904800801009758160141c06412002400010090141c0641200054800004024050701904a060020000102443c090141c064008000ec010090701904832002000010090141c348192280080000415c050701904801002000010210240301419048008000000101e0241c04832001c00000300100602405064127
  | 9, 0, 5 => 0x7e414010090141c0641200253f01009058050701904800900102010090141c064120020000003001009070190483270100915c050701904800152400010090141c9081904800805004018090141c06412002430274040240507019048009011d202405071c60641200240000004024050704605c00700004024050701904811002110010090580507019048009010090800507019049dd00240000030010090141c0486c7000000c004024570141c065c000100900c0566c19048008
  | 9, 0, 6 => 0x50040240507019048006924000000401809014460480070000002405070190200006dc000100900c050641200054800030010090141c7181904a000010090141c348190001b8100040240566c1c0641200240007c04024050704604800800030010ce024050701904a0000100908005070121b000800040010090141904823002030010090141c064120200090000409c090141c0640006e000000040900900c0506400700004024570141c064b000200000004024160141c0001b7
  | 9, 0, 7 => 0x4084090141c064aa00200001009058050701217800801052024570141c06412002440010090141c0641200054900000024050701904808001c04024200141c7181904800900014010090141c0640006e0000c0ec010090141c064128000040180901419048004e6000000300101e02405070127010090141c06412020003724ec010240240507019048009000040780915c05070190020007b030010090141c06412800004024030141904811002000010df0240507019048008
  | 9, 0, 8 => 0x10091100507019048001524000100900c053481904800800030010090141c064b004a0000100905805070190001b80000414827024050701900200001009758050701904800800004024e815c05070190020b34400402405070190480090003001009014190482300209d07c0402405070190480090000915c0507019048080020ec01009080050701904800900004078090800507012002000010090141c064170200083b00402405070192c0120024000dc30010090141c064128
  | 9, 0, 9 => 0x402405070121b0080020000100915c05070190200080009d0100907019048320020000100901426070190480080100908005070192c0120025df07c04024050701904800900004024161a0050701200200010004024160141c0480080000402405070190484300200027404024570141c06400800030010240240507019002000260040240507019048008000370c004024050701900201f010090141c06412020009000300100507019048010020300100900c0507019048009
  | 9, 0, 10 => 0x402405098190480015200007c04024200141c0641280001f01005070190480100201f0100900c050701904800900004024050701905c0015203001027024050701904800900000010090141c0485e001c0007c04024050641208c0080009d0101e024050701200200403c0900c0507019048009001c1010090141c06412002004078090800507019048009001f9010090141c06412002000010090141c118b004800810014010090141c06412002400778040240507019048008
  | 9, 0, 11 => 0xc014010090141c064120024044e8090159b0701904800900000010091a00507012001c00010090141c5781904800873510010090141c0641200241f010090141c0641200054900145010090141c064120020000000402419048230c8007000b3010090141c064120021df3b0040240507019048009000040840907019048320021550102702405070190480090003002405070190480800200000004024570141908c007000040180900c05064120020000c09d010090141c064128
  | 9, 0, 12 => 0x10520240507019001c0001062078090141c0480080101e02405070190480800241f01027024050701904800900004025e60141c06412002000010090141c718d2048008000040241c064120c800152000010090141c3481905c0080c110010090141c0641200240403c27024050701904800900004024570141c0640015200001027024050701905c008010e1024200141c06412002400010090141c064122bc008010090141c064b004808002400000040701904832004007
  | 9, 0, 13 => 0x7c04024050701904843002400100140240507019048008001cd010090141c064120020000100911005070190480080102702405071c6064120024000c0040240507019048548000040241c3481904832002000000040240506412044007000000dc30010090141c065c0032c30010090141c06412801009280030141c064120024000c0040240566c1c064128000040240507019048005d200000030010090141904823707c0402405070d206412002400010090141c11812020008
  | 9, 0, 14 => 0x403c090141c06412002000010060241c064120c80080003005004024050701904a000000300240507019048087010df02405070192c012002400010090141c06412000dc80001f02405070190480015200033c30010090141c06412800155010090141c064120021c107c0402405070190480090003001027024050701904a0000c0040240507019048008001100100915c05070190020000100602416014190480083b00409c090141c0641200240040830010090141c064128
  | 9, 0, 15 => 0x106209c090141c064120024000000402405070460001b70000007c090141c06412151c0001027024050641208c0080000403c2702405064120020000100901419048230005482740409c090141c0641200240007c0402403014190480080000403c0900c0506412002000010090141c06412724008000000100900c0506417001c00000090141c1181202000701024024160141c0641200240007c0402405070190480080003044004024050701904a000000040240509819048007
  | 9, 1, 0 => 0x9d010090159b064120020000000402405070171b00070001f010090141c0641700200007c04024051081904800801027024050701904800152400010090141c0641281c0087049d010090141c06412002414010210240507019048009
  | 10, 0, 0 => 0x4024050701905c0070c00402405070190480080000402403014190480070000402405070190480070000402405070190001b7010090580507019048008000090141c06412020007010090141c34819048008010270240507019048008010090141c0641200054800004090090141c064007000040141c064120040070100900c0507019048008010090159b0701904800800004024050641208c007010210240507019048008
  | 10, 0, 1 => 0x3b0040240507019048008010090141c7181904800807c040240507019048008
  | 11, 0, 0 => 0x40240507019048007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 94
  | 10 => 84
  | 11 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e3c01fe0ffffff0000000f0fe000fe000fffffffff000f000000000000000000ffffff0ff00000fffff0000000000000f0fe000fe000fff000fffffff0001e3c01fe0000000ffffff0ffffffffffff000000ffffffffffffff000000000000000000
  | 0, 1 => 0xf0fe000fe000fffffffffffff0001e3c00000000000ffffff0000000001fe0ffffff00000000001e3c000000000000000000fffffff01fe0000000ffffff00001e3c000000000000000000000000000000ffffff000000000fffff00000fffffffffffff
  | 0, 2 => 0xfffe1c30e1e31c71c71c71c7200f1fc001fe0fc0fc0ffffffefffe1c3fffff000000fffffffff00000fffff000000ffffff0000000001fe0ffffff00000000001e3cf1e1ce38e38e38e38d0f01fff01fff000fff0000000fffe1c3fe01fffffff000000f
  | 0, 3 => 0xffffffffffff000000000000000f1fc001fe0fffffffc0fc0eff0000000000ffffff0000000f0fe000fe000fff000fff000f0001e3c0000000000000000000001e3c00000ffffff000000000f1fc001fe0fc0fc0fc0fc0e0f01fff01fff000000000fff0
  | 0, 4 => 0xffffffffffff0fffe000fe000fff000fff000f000000001fe0000000ffffff00001e3cf1e1cffffffe38e38d0f01fff01fff000fff000fff0000000001fe0ffffffffffff0fffffff00000ffffff0000000fffffff00000000000ffffff0
  | 0, 5 => 0x1e3cf1ffcffffffe38e38dfffe000fe000fff000fffffff0001e3c00000ffffffe38e380ff0000000000000000000000000ffffffffff00000000000000001e3cf1ffce38e38ffffffd0001e3c01fe00000000000000000000001fe00000000000000
  | 0, 6 => 0x1e3cffffffffffffffffffffffffffe01fffffff000000ffffe000fe000fffffffff000f000000001fe0000000ffffff0f001ffffe000000fff0000000ffffffffffffffffff000000fffffffffe01f000000fffffff0000000ffffffffffffffffff
  | 0, 7 => 0x1e3c00000000000ffffff0fffe1c30e0030000001c71c720001e3c00000000000e38e380ffffffffe01f000000ffffffffffe1c3fe01ffffffffffffffff00000fe01f00000000000000001e3cf1ffce38e38e38e38d000000001fe00000000000000
  | 0, 8 => 0x1e3c01fe00000000000000000000001fe000000000000000001e3c00000ffffff0000000ff0000000000000000ffffff0000000000000ffffffffffffff0fe000fe0000000000000000ff0000000000fffffffffffffff00000fffffffffff0000000
  | 0, 9 => 0x1e3c0000000000000000000001e3cf1ffcffffffffffffd0001e3c01fe0000000fc0fc0000f1fc001fe0000000ffffff0000000001fe000000000000000001e3c00000ffffffffffff0fffe1c30e1e31c71c700000020001e3cf1e1c0000000000000
  | 0, 10 => 0x1e3cf1e1ce38e38ffffffd0001e3c01fe0ffffff0000000f0fe000fe0000000000000000ff0000000000000000000000000f000001fe0fc0fc0fc0000e0001e3cf1e1cffffffffffffd00f1fc001fe00000000000000fffffff01fe0ffffff0000000
  | 0, 11 => 0xff0000000000000000ffffff0ff0e03ffe01f03f03f000000100f1fc000000fc0000fc0fc0e00f1ffc01fe0fc0fc0ffffffefffe000fe000fffffffffffffff00000fe01fffffff0000000ff01e3cfffff000000ffffff000f1ffc01fe0fc0fc0ffffffe
  | 0, 12 => 0xff00000000000000000000000f0fe000fe000fffffffffffff0f01fff01fff0000000000000000000001fe0000000ffffff0ff0000000000ffffff000000000f1fc001fe0ffffffffffffe00f000000000fc0000fc0000e0000000f0000e38000e38000d
  | 0, 13 => 0x1e3cf1e1cfffffffffffff00ffffffffffffffff000000f0001e3c01fe0000000ffffff0ff0e03ffe01f03f03f03f03f10001e3c01fe0e38e38ffffff00001e3c01fe0000000000000000f1ffc01fe0fffffffc0fc0e000000001fe00000000000000
  | 0, 14 => 0xf0fe0000000000000000000000001e3c01fe0fc0fc00000000fffe1c3fe01f000000fffffff0001e3c01fe0e38e38000000000f1fc0fe01f03f03f0000001000e03f01fe003f03f00000010001e3cf1e1c00000000000000000000f0000e38000ffffffd
  | 0, 15 => 0x1e3c01fe000000000000000001e3c000000000000000000fffe1c30e1e3ffffff0000002fffe1c30e1e3000000ffffff20001e3c01fe000000000000000001e3c01e00e38e380000000fffe1c3fffffffffff000000fff00000fe0000000000000000
  | 1, 0 => 0xf1ffc01fe0fc0fc0fc0fc0e0001e3c000000000000000000fffe1c30e1e3000000000000200fffff01fe0fffffffffffff00f1fc001ffffc0ffffc0fffe0001e3c01fe0ffffffffffff00f01fff01fffffffff00000000f01fff01fff000000ffffff0
  | 1, 1 => 0xf0fe00000000fc0fc0fc0000e0001e3cf1ffcff8ff8fffffff00f1fc001fe0ffffff0000000000000000000000000000000000fffff00000000000fffffff0001e3c01e00e00e00e00e00cf0fe000fe000fff000fff000f0001e0001fe0e00e00ffffffc
  | 1, 2 => 0xff00000fe0000000000000000fffe000fe000fff000fff000ff000000fe000ffffff0000000ff00000fe01f03f03f00000000000000f1e1ce38e38e38000dffffffff1e1ce38e38ffffffd0001e3c0000000000000000000001e3cf0000e38e38e38000d
  | 1, 3 => 0xf0fe00000000000000000000000fffff01fe0ffffffffffffffffe000ffffffff000fff000ff000000fe0000000000000000ff0e03ffe01f00000003f03f1fffe1c3fe000fff000fff000ffffe1c3000000000000000000fffe000ffffffff000fffffff
  | 1, 4 => 0xfffe1c3000000000001c71c70f0fe1c3fe000fff1c7fff000f00f1fc001fe0fffffffffffff0001e0001fe0e00e00e00e00c00f1fc000000fc0fc0fc0000efffe1c30e1e3000000000000000fffff01fe0fffffffc0fc0fffffffffe000fff000fffffff
  | 1, 5 => 0xffffffffffff000000000000f00fe00000000fff000fff000fff01e3cfffffe38e38ffffffd0000000f1e1c0000000000000ff000000000000000000000000001e3c00000e38e3800000000001e3cf1e1c000000000000000fffff01fe0fc0fc0fc0fc0e
  | 1, 6 => 0xf0fe000ffffffffffffffffff0000000fe000fff000ffffffffff1fc0ffffffffffffc0fc0e000000001fe00000000000000ff01e3cfffffffffffe38e38d0000000f1e1c000000000000000f1ffc01fe0fc0fc0fc0fc0effffffff1e1ce38e38e38e38d
  | 1, 7 => 0xf01fff01fff000000000fff0fffe000ffffffffffffff000ffffe1c300000000000ffffff0fffe1c300000ffffff00000000001e0001fe0fc0fc0e00e00cff0e03ffe01f000000ffffff0fffe003fe003fff007fff007f000000001fe0fc0fc0fc0fc00
  | 1, 8 => 0xff0000000000ffffffffffff0fffe1c3000001c71c7000000000f0000f0000ff8ff8fff000ff0fe00000000fc0fc0fff000efffe1c3ffffffffffffffffff0001fff01fff000fff000fff0ff00000fe01f0000000000000fffe0000e1e31c70001c71c72
  | 1, 9 => 0xff00000ffffffffffffffffff0000000fffff0000000000000f000000fe000fff000e38000d000000001fe0000000fc0fc0000f1fc0ffffffffffffffffff000000001fe0fffffffc0fc0e0001e3cffe1fe38e38e3fe3fd0001e3cfffffe38e38e38e38d
  | 1, 10 => 0x1fe0fc0fc000000000001e3cf0000e38000e38e38d0001e3cfffffe38e38ffffffd0000000f1e1cffffffe38e38dff0e003fe01f03f03f0000001fffffff01fe0fc0fc0fc0fc0e00f1ffc000000000000000000fffe1c30e0001c70001c71c72
  | 1, 11 => 0xffffffff1e1cffffffe38e38df000000fe000ffffffe38e38dfffffff00000fffffffffffff00fffff0000000000000000000001e3cf0000e38000fff000d0001e3cffe1fe3fe3fe3fe3fd0001e3cf1ffce38e38e38e38dfffe1c3fe000fff000fff000f
  | 1, 12 => 0xfffff01fe0ff8ff8ff8ff8f0001e3cfffffffffffffffffffffe003fe003fff000fff007ffffe000fe000fff000ffffffffffe1c30e1e30000001c71c720000000fe000fff000fff000ffffffff00000ffffffffffff00000000f1e1ce38000e38e38d
  | 1, 13 => 0xffffffffe01fffffff000000f00fffff01fe0fc0fc0fffffff00f1fff01fe0fc0ffffc0fffefff1fc0ffffffc0fc0fc0fc0e00f000000000fc0000fc0fc0e000000001fe0fc0fc0ffffffeff00000000000000000000000f0ffe3cffe1cfffe38fffffff
  | 1, 14 => 0xf1ffc0000000000000000000001e3cf0000fff000e38000d0001e3cfffffffffffe38e38f0001e3c00000000000e38e38000f1fc001fe0000000000000000f000000000fc0000ffffffe0001e3c00000ffffff0000000ff01e3cfffff0000000000000
  | 1, 15 => 0xfffe000fe01ffff000fffffffff00000fe01f000000ffffff0fffe00000000000000000000000f1ffc01fe0fc0fc0fc0fc0e00f1fc00000000000000000000000000000000000000000000f000000fe000e38e38e38000d00f000001fe0fc0fc0fc0fc0e
  | 2, 0 => 0xf01e3c01fff000e38000fff0ff00000fe01f03f03f03f03f00001e3cf1e1cffffffffffffd0000000fe000fff000e38000ffffe1c3001e01c01c01c01c02f0fe000ffffffffffffffffff0000000fe000fffffffff000f0000000fe000fff000fffffff
  | 2, 1 => 0xf1e1c000000000000000f0000f0000ff8000ff8ff8f0001e3c01e00fc0fc0e00e00c0001e3cfffffe38e38fffffff0001e0001fe0e00e00fc0fc0cfffe1c30e1e300000000000000f01fff01fff0000000000000fffe1c3fe000fff000fffffff
  | 2, 2 => 0x1e3cfffffffffffe38e38d0001e3cf1e1cffffffe38e38ff000000fe000e38000fff000d0001e3c01fe0e38e3800000000000000f1ffc0000000000000ff0e03ffe01f00000000000000000000f1e1cfffffffff000dff01e3cfffffe38e38e38e38d
  | 2, 3 => 0xf0000001fff000000ffffff0fffffff01fe0fc0fc0ffffffe00f1fc00000000000000000000000000fffff000000fffffff00f1fc001fe0fffffffffffff0001e3cffffffffe38fffe38fff0000001fe000000000000000000000fffffe38e38e38e38d
  | 2, 4 => 0xf000001fe0fc0000fc0fc0eff0003cfe01f03803803f03f100fe00000000fff000fffffffff0000000000000000ffffff0000000001fe0000000fc0fc00ffffffffe01ffffffffffffff0001e3c00000e38e38e38e3800000000fe000fffffffff000f
  | 2, 5 => 0xf1fc000000000000000000000fffff00000fffffffffffff0000000fe000fffffffff000f0000000f1ffc0000000000000ff0003cfe01f03803803803810001e0001fe0ffffffe00e00cf0fe000fe000000000ffffff00001e3c01e00fc0fc0ffffffc
  | 2, 6 => 0xf1e1cfff000e38000dffffffffffffffffff0000000ff000000000000000000000000001e3cf1e1cffffff00000000001ffff1e1ce38e38e38fffdff0e03ffe01f0000000000001fffffff01fe0fffffffc0fc0e0001e3c01e00e38e38e00e00c
  | 2, 7 => 0xfff1fc0ffffffc0fc0ffffffe0001e3c00000ffffffffffffff0fe000fe000ffffffffffff0fffe000fe000fff000fff000ff0fe00000000fc0000fff000effffffffe000fffffffff000ff0fe000000000000000000000000000000000ffffff000000f
  | 2, 8 => 0xf0fe000fe000fffffffffffff0001e3c00000ffffffe38e38d00ffffffffffffffffffffffff0fe000fe000fff03ffff03ff0001e3c01e00ffffffe00e00c0000000ffffffff000fff000f00f1fc001fe0fc7fc7fc7fc7e00f1ffc01fe0ff8ff8fffffff
  | 2, 9 => 0xffffffffffffffffff0000000ff0e03ffe01f00000003f03f0fffe1c300000ffffff0000000000000001fff000fff0000000fffe000fe000fff000fff000ffffe1c30e1e31c01c01c01c0200f1fff01fe0fc0fc0fc0fffe000000001fe0fc0fc0ffffff0
  | 2, 10 => 0x1fe0fffffffc0fc00ffffffffe000fffffffffffffff00000fffffffffffffffff0f000000fe000e38000e38e38df0fe1c3fe000fff000fff1c7f0001e3cf1fffe38fffe38fffd00f1ffc01fe0fffffffc0fc0e0001e3cf1ffce38e38e38e38d
  | 2, 11 => 0xff0e03f00000ffffff0000000ff00000fe0000000000000000ff00000fe01fffffffffffff00001e3cffffffffffffffffff0000000f1e1ce38e38ffffffdf0fffc0fffe0fffffffffffff00f000000000fc0fc0fff000ef0fe000fe0000000000000000
  | 2, 12 => 0xf000000fe0000000000000000ff0e03ffe01fffffff0000001fffe1c3000000000001c71c70ff00000fe01f00000000000000001e3c00000e38e38e38e38df0fe000fe01ffff03ffff03ffff00000fe000000000ffffff00001e3c01e00ffffffe38e38c
  | 2, 13 => 0xfffff01fe0fffffffc0fc0ff0fe000fe000ffffff0000000000000001fe000000000000000000000fffff00000000000000001e3cffe1cfffe38fffffff00f000001fe0fff000fc0000e0000000f1e1ce38000fff000dfffe000fe000fffffffffffff
  | 2, 14 => 0x1e3cfffffffffff000000ffffe000fe000fff000fff000f00fffff01fe0fc0fc0fc0fc0e0000000000000000000000000fffe000fe01ffff000fff000f00f1fc001fe0fc0ffffc0fffe0001e3cf1ffce38e38ffffffdf0fe1c3fe000fff1c7fff1c7f
  | 2, 15 => 0x1e3cffe1fe3fe3fe38e38dfffe1c3fffffffffffffffffff000000fe000000000ffffff000fffff01fe0fffffffc0fc0eff00000fe01f00000003f03f00001e3cfffffffffff000000f000000001fe0fc0fc0fc0fc0e
  | 3, 0 => 0xfe00000000fffffffff000f00f0000f0000ff8ff8ff8000fffffffffe01ffffffffffffff0001fff01fff000000000fff0ff000000e1e3ffffff00000000001e3c00000e38e3800000000001e0001fe0e38e38e00e00cfffe1c3000001c71c7ffffff0
  | 3, 1 => 0xf1fc000000fc0000fff000efffe000fe01ffff000fff000f00fffff01fe0ffffffffffffffffe1c3001e01c01c0ffffff200f1fc000000fc0fc0fff000e0001e3c01fe00000000000000fffe000fe01ffff03ffff000ffffe003fe003fff007fff000f
  | 3, 2 => 0xfe00000000fff000fff000fff000000000000000000000000000000fe01f00000003f03f10001e3cf1e1c000000ffffff0ff0e003fe01f03f03f03f03f100000000e1e30000001c71c72f000000fe000fff000fff000dfffe000fe000fff000fff000f
  | 3, 3 => 0x1e3cf0000e38e38fff000d0f01fff01fffffffff000000000f1ffc0000000000000000000001e3c01e00e00e00fc0fc0cffffffffe000fff000fff000f00fe00000000fc0000fc0000e0001e3c01e00e38e38fc0fc0c0f01fff01fff0000000000000
  | 3, 4 => 0x1e3cfffff000000000000000f1fff01fe0fc0ffffc0fc0e00fffff01fe0fc0fc0fc0fc0fff000000000000000000000000001ffff1e1ce38fffe38fffdffffffff1e1cffffffffffffdff0e03ffe01f000000ffffff1fffe000fe000fff000fff000f
  | 3, 5 => 0x1e3cf1e1c000000000000000f000001fe0fff000ffffffefffe1c3000001c71c71c71c7200f1fc001fe0fc0fc0fc0fc0effffffffe01f000000000000f0001e3cf1e1cffffffffffff000f1fc0fffffffffffffffffffffffff01fe00000000000000
  | 3, 6 => 0xfe000fe000fff000fff000f00f1ffcf1ffcfffffffffffff0001e0001e00e38e38fc0fc0c0001e0001fe0ffffffffffffc00f1fc001fe0ffffffffffffefffe1c300000000000000000000f1fc000000fc0fc0fc0fc0ef0fe000fe000fffffffffffff
  | 3, 7 => 0xfffe1c3001e01c71c71c01c0200f0000f0000fff000fff000f00fffff01fe0fc0fc0fc0fc0e00f0000f0000ff8ff8ffffffff0fe000fe000000000ffffff00001e3c01e00e38e38e38e38cff01e3cfffffffffffffffffdf0fe000fe000fff000fffffff
  | 3, 8 => 0xf1fc001fe0fc0fc0000000000f1ffcf1ffcff8ff8ff8ff8ffff1fc001fe0fc0fc0ffffffe0000000fffff000000ffffff0ff0e03f00000000000000000000fe00000000fff000ffffffffffffffffffffff000fff000f0001e3cf1e1ce38e38e38e38d
  | 3, 9 => 0xff01e3cfffff0000000000000000000001fff000fff000fff0ffffffffffffe38e38e38e38dfff1ffcfffffff8ff8ffffffff0fffc0fffe0ffffffffffc0f00fffff00000fffffffffffffff0e0030e003007007007007000fffff00000fffffffffffff
  | 3, 10 => 0xf0ffffffe000fffffffffffff00f1ffcf1ffcff8ff8fffffff00fffff00000ffffff0000000f0fe000fffffffffffffffffffffe000fffff000000000000000f1ffcf1ffcffffffff8ff8ffff1fc0fffffffffffffffffe0000000f0000fff000e38e38d
  | 3, 11 => 0xfffffffffffffc0fc0fc0fc0e0000000ffffffffffffffffff0000000fffffffffff000000fffffe3cffffffffe38fffffff0001e3c00000e38e38ffffff0f0fe000ffffffff000fff000f00000000e1e31c71c70000002000000000000ffffffffffff0
  | 3, 12 => 0xff00000fe0000000000000000f000000fe0000000000000000fffffff00000ffffff000000f00f1fc0ffffffffffffffffff00f1fc000000000000ffffff0ff0000001fe0ffffff0000000f0ffe3cffe1cfffffffffffff0000000fe01f03f03f03f03f1
  | 3, 13 => 0xfffffff000000000000000000000000000000ffffff000000ff0fffc0fffe0ffffc0fffffff0000000ffffffffffffffffffff01e3c000000000000000000fffe000000000000000000000fff1fc000000000000000000000fffff00000ffffff000000f
  | 3, 14 => 0xfe1c3000000000001c71c72fffe00000000ffffff0000000f0fffff0000000000000000000000000fffff000000ffffff00000000f1ffc0000000000000fff1fc0fffff000000000000000f1ffcf1e1ce38e38e38e38dff01e3cf1e1ce38e38e38e38d
  | 3, 15 => 0xe1e31c71c71c71c720001fff00000000fff000fff0fff1ffcfffffff8ff8ff8ff8f0001fff00000000000000fff000fffff00000000000ffffff0ff0e0030e0030070070000000ffffffffffff000000ffffff0f0ffffffe000fffffffff000f
  | 4, 0 => 0xff00000f1e1c000000000000000fe1c3000001c71c71c71c72fffe000000000000000000000ff0000001fe00000000000000fffe000fe000fff000fff000f0000000f1ffc000000ffffff0f0ffe3cffe1cfffffffffe38f0001e3cf1e1c000000e38e380
  | 4, 1 => 0xfffffff01fe0ffffffffffffe00ffffffffff000000fffffffffffffffffffff8ff8ff8ff8f00fffc301fe0fc7fc7fc7fc7eff0000001fe00000000000000ff0000000000ffffff0000000fffffc0fffffffffc0fffffff00ffffff1e1cfffffffffffff
  | 4, 2 => 0xffffffffffe0ffffc0fffffff000000001fff000000000fff0fff1fc000000000000000000000fffff00000fff000fff000ffffe000fffffffffffffffffff0fe000fe000fff000000000000fffff000000000000000000ffffffffffffffffffffffff0
  | 4, 3 => 0x1e3c00000e38e38ffffffd0000000fffff000000fffffff0000000f1e1cffffff0000000fffffffffe1cfffffffffe38fff01e3cf1e1cffffffe38e38dff00000fffff0000000000000fff1ffcfffffffffffff8ff8f00ffffff1e1cfffffffffffff
  | 4, 4 => 0xfffe1c3fffff0000000000000f0fe00000000fff000fc0000e000e03f0000003f03f0000001fffffffffffffff000ffffffffffffffffffffffffffc0fc0e0001e3cf1e1ce38e38e38e38d000000000000fffffffffffffffffffff1ffcffffffff8ff8f
  | 4, 5 => 0xfff1fc000000ffffff000000000f1fc001fe00000000000000ff00000000000000000000000ffffffffffffe38e38ffffffdff01e3c0000000000000000000f01fff000000000000000000ff0e0030e003000000007007000f1fc0ffffffc0fc0fffffff
  | 4, 6 => 0xffffff1e1ce38e38e38e38d00fffff00000000000000000000fffff00000000000000000000f1fc001fe0e00e00e00e00cf0fe000fe000000000fff0000f0ffffcffffcfffff8fffffffff000000e1e30000000000000f0ffffffe000fffffffffffff
  | 4, 7 => 0xfe1c3000001c71c7000000200f1ffc000000000000000000000000000000000fff000fff0fffffff01fe0000000000000000f000001fe0fc0000fff000e000e03f0000003f03f03f03f1f0fe000fe000fff000fff000f00fffff00000000000000000f
  | 4, 8 => 0xfff1fc001fe0fc0fc0fc0fc0e00000000000003f03f03f03f10000000ffffffc0fc0fc0fc0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffdbfbefffffffffffefbefbff8fea96feaaafffffffff249f442444924445249249ffffff0ff81120fffff4924924924926f4fe64dfe665fff249fffffff77b7f7db7ff5ee9ee9fffffff77b776db7775000000db6db6ffffffff811109249249249249
  | 0, 1 => 0xfcfeedffeeeffffffffffffff5537e7da5455a69a69ffffff9aac99925bfeaffffff6c96c96fffffff811109249249249249fffffffb7ff5fedfedfffffff77b7f7d81110820820924924988488924888affffff2492490007eedf00000b6db6db6db6d9
  | 0, 2 => 0xeeec1c30e1e31c71c71c71c7266f5fc937fe5fc9fc9ffffffe66a4141367650000005965966ffa5569fffff6db6dbffffff6eec99927ffefffffff6db6db61113e3cf1e1ce38e38e38e38d0b019b20199a000db6000000088480824800a1161160000000
  | 0, 3 => 0xffffffffffffdb6db6db6db6faaf9fd25bfeafffffffc9fc9effc99b2c999affffff2492490f0fe204fe220fff000fff000f1113e3c810108208208208209995bebec989affffffa69a69922f1fc013fe0fc0fc0fc0fc0e070156901555000000000db60
  | 0, 4 => 0xcc6ccdb6cccfffffffffffff0ffff324ff330fff000fff000f66a554937fe56c96c9ffffff6995bebef9e9effffffe79e79d0f01dfb01ddf000fff000fff0eeedddb7ffefffffffffffff6fffffffc999affffffb6db6d9fffffffa5555b6db6dffffff9
  | 0, 5 => 0xbbdbfbefbffeffffffef9ef9fffff76dff775fff249fffffff995bebee9c9effffffe79e799ffa5569c999a6db6dbb6db6d0007eedf7eeefdb6db6db6db6f77b7f7df7ffdef9ef9fffffff7793f3cb7ff5ca0ca0cb2cb2fee811007ffef4924924924926
  | 0, 6 => 0x1113e3cffeffefbefbefbefbf995aab6c801a9369360000009ffffbb6ffbbafffffffff249feea55497ffef6db6dbffffff6f480892fe6654929244924926bbdbbb6dbbbadb6db6000000f553666da4015000000936936900000007eeef6db6db6db6db6
  | 0, 7 => 0xdd7feffa5455b6db6dffffff944240410400100000010610601113e3ca1414a28a28e38e389113666d800100000009249249cc6c0c36c00f35f35f35f35f0dd00020ec01f0120120120120bb93f3cfbffeebaebaeb8eb8fbb81120dbffa4924924804806
  | 0, 8 => 0x3393f3c93ff0ca0ca0ca0ca0f228110013fe04804804804806dd7feffc989affffffb6db6d9ffa5569a5555249249ffffff00000000000002492492492490f0fe204fe220db6000db6000fff81120811102492492492490ffc99b2fffffffffff6db6db6
  | 0, 9 => 0xbbdbfbe811109249248208209fffffffffffffffffffffffff33b3f7c93ff0ee0ee0fe0fe0f66f5fc937fe5fc9fc9ffffffeff81120fffff4924924924926dd7feffedcdfffffffffffff9aac81820a1a218618600000025537e7df5e5dc30c30db6db6d
  | 0, 10 => 0x5537e7df5e5de79e79ffffffdbbdbfbedbffaffffffee9ee9ffcfeedffeeefdb6db6db6db6fff8112081110000000000000022f1b8013fe0fc0fc0fc06c0edd7fefffdedfffffffffffffd22f1fc013fe0d80d80d80d80efffffffdbffafffffffedfedf
  | 0, 11 => 0xffeddfba5555b6db6dffffff0990a036c801a036036000000122f1fc013760fc0b40fc0fc0efffffffb7ff5fedfedfffffffffff324ff330fff249fff249fdd488b2ec89fffffff25b25b0ffb7f7dfffffefbefbfffffff77f7ffdb7ff5fe9fe9fffffff
  | 0, 12 => 0xffc99b2a5555b6db6d6db6db0f0fe204fe220fff249fff249f030112001110000000000000077a5569b7ff56c96c9ffffff6ffeddfbc999affffffb6db6d0eefdfdb7ffefffffffffffffe22f130013320fc0000fc0000e1113224f1210e38000e38000d
  | 0, 13 => 0x1113e3cf1e1ce79e79e79e79d005aa965aaaadb6db6000000fffb7f7dfffffefbefbfffffffdd0e03fec01f03f03f03f03f177b7f7df7ffdef9ef9fffffff77b7f7d93ff0ca0ca0da4da4fbbfbffedbffafffffffe9fe9f668110037fe54804804924926
  | 0, 14 => 0xfcfeedf80000924924924924933d3fbc93ff0fe0fe0ee0ee0f442404124005000000116116077b7f7dd3ff8ef9ef9fedfedf66f5fc94910a9129129249248668b11637fe54a44a449249271113e3cf1e1cc30c30c30c30d553766df5655e79249ffffffd
  | 0, 15 => 0xffdbfbeb7ff5da4da4cb2cb2fdd7feff810109249249249249aac89924a9aaffffff249249266a454926565249249ffffff2fffffff93ff0da4da4da4da4f1113e3cd1e18e38e38e28e28daac81825abaa5965960000006ff81120fffff4924924924926
  | 1, 0 => 0xbbfbffe93ff0fe4fe4fe0fe0f995bebe810109249248208209228010002120000000000000222fffdf13fe0fedfedfedfedf22f1fc013feffc0fdbfc0fdbefffffffffffffffffffffffff8b499b24999affffff2492490472556925555249249ffffff0
  | 1, 1 => 0xf8fea9692aa0fe4fe4fe4240f1113e3cf7efdef9ef9efbefbfaaf9fd25bfeafffffffc9fc9ecc000006cccf4924924924920003664d0000000000092492491113e3c91e10e20e20e20e20dfcfe204feeeffff492fff492f66b5f4937fe5ec9ec9ffffffe
  | 1, 2 => 0xff81120ff7754920004924926ffffbb6ff775fffb6dfff6dbffcc8892feeefffffff6db6db6dd08032ec01f03f03f01b01b01113a34f1e1ce38e38e38618dffffffff5f5df7df7dffffffd5537e7d8101082082092492491113e3cf1a18e38e38e38a28d
  | 1, 3 => 0xf4fe64d800009240009249249aafffdf5bfeafffffffedfedfffff324ffffffff492fff492ff880000feaaa4924924920006550602da40150000000360361fefe3c7fe320fff104fff104feeec1c3001001041041041040ffff76dffffffff6dbfffffff
  | 1, 4 => 0xeeec1c3041411451451c71c70f0fe286fe220fff104fff000f22f1fc013fe0fc9fc9fc9fc9e2291f0013fe0e80e80e80e80e22f1fc013ba0fc0fc0fc0b40e66a4141061610000001861862aafbfd65bfeafffffffc9fc9ffffffffff775fffb6dfffffff
  | 1, 5 => 0x339332493330000000000000f20fe20412220fed000fed000fffb7f7dfffffefbefbfffffff5501020f5e5d4104104924924ff81120c999a49249200000001113e3cc1818e38e38a28a289995bebef9e9edb6db6c30c30d22fffdf13fe0fe4fe4fe4fe4f
  | 1, 6 => 0xf4fe64dfeeeffff6dbfffffff00000007e6656db2496db6db6fff9ff2ffffffffffffdbfdbeaa811005bfea4924924804806ffdbfbefffffffffffefbefbfdd01020fdedf492492492492477f7ffd93ff0fe0fe0fe4fe4fffffffff1f1cf3cf3cf3cf3cd
  | 1, 7 => 0xf01dfb01ddf000fff000fff0ffffbb6ffffffffffffff6dbfeeec5cb2454534d34dffffff0eeec9d34898affffff34d34d022d1f8013fe0fc0fc0ec0ec0edd2e47fec45f27f27fffffff1fcfe207fe223fff007fff007f22e1dc013fe0fc0fc0fc0fc06
  | 1, 8 => 0xffeddfbedddfffffffffffff0eeec1c3081821c71c7145145070f6a94f6aa8ff9ff9fff249ff8fea96b6aa0fedfedfff249faac81827efef7df7df6db6db60000cdb00ccf000fff000fff09900020c801a0120120000000eeec1410e1e31c70c31c71c72
  | 1, 9 => 0xff81120fffff6db6db6db6db600000007eeef4924924924926f0da204fe220fff000efb000f22a154013fe06c06c0fc0fc0622f1fc07ffeffdbfdbfdbfdbe00000005aeea6db6db6c96c961113e3cf5e1de38e38e3ae3ad1113e3cffeffebaebaebaebaf
  | 1, 10 => 0x22c198013fe0fc0fc06c06c061113e3cf1614e38a28e38e38d5537e7dffeffefbefbfffffff000000078e8e6db6db659659488080024800a0160160000000fffffff93ff0fe4fe4fe4fe4f33f3ffc811109209209209209eeec1c30e1611c71451c71c72
  | 1, 11 => 0xffffffff9f9efffffff7df7ddfcdae9efeeefffffffefbefbffffffff81110b6db6db6db6d9007eedf0000092492492492495537e7df5210e79820fff924d1113e3cfde1fe3be3be3be3bd7793f3cf7ffdeb8eb8ebaebaffafe386fe320fff104fff000f
  | 1, 12 => 0x22fffdf13fe0fecfecfecfecf995bebeffeffffffffefbefbff4fe205fe221fff000fff006ffffffffff775fffb6dfffffff66a41410616100000018618621012204fe220efb000efb000ffffffffedddfffffffffffff9111362cf1e1ce38618e38e38d
  | 1, 13 => 0x115aab680010924924000000922f7fcd13fe0fc0fc0fe4fe4f22f1fdb13fe0fc0fedfc0fedefff1fe0ffffffd2fd2fd2fd2e22f174013760fc0240fc0fc0e66a554937fe56c96c9ffffff6ff81120a55550000004924920f5ffe7dffe7dfffe79fffffff
  | 1, 14 => 0xfffffff811109249249249249995bebef9210fff924e79820d1113e3cfbebeebaebae38e38f995bebea1414b6db6de79e79966f5fc937fe5d80d80db6db6e66f574937765fc9249ffffffe1113e3cc989aefbefba69a699ffb7f7dfffffcb2cb2db6db6f
  | 1, 15 => 0xfdfe66dfe67ffff25bfffffffdd24469ec45f25b25bffffff0fffffff811109249249249249fffffff93ff0fe4fe4fe4fe4feefdfdb01100924924924924888488924888affffff2492490f892a14feaaaebaebaeba208f22f1fc013fe0fc0fc0fc0fc0e
  | 2, 0 => 0xf01d7901ddf000efb000fff0dd0c03bec01f03f03f03f03f0117fefff1e1cf7df7df7df7dd1012204fa220eba000e38000feeec1c3021e01c41c41c41c42f0fe204feeeffff6dbfff6dbf00000007eaaa6db6db6db2496101260cfe665efb249efbefbf
  | 2, 1 => 0x9901020f9e9e492492410410430f264cf2664ff8248ff8ff8f995bebe91e90fe4fe4e60e60d1113e3cf7e7de38e38ebaebaf22b1f4013fe0ec0ec0fc0fc0eeeec1c30e1e318618618618620f01dfb01ddf000db6000db60fefe7cffe765fff34dfffffff
  | 2, 2 => 0x1113e3cffeffefbefbefbefbf1113e3cf1e1ce38e38e38e38df0b6204fe220efb000fff000f3393f3cd3ff8eb8eb8ea8ea8fff81120fffff4924924924926dd0e03fec01f0360360360361dd7fab6fdedffffffffff6dbdff93f3cfffffebaebaebaebaf
  | 2, 3 => 0x4f2556925ddf2496dbffffff0fffffffb7ff5fedfedfffffff66f5fc90110090090092492480000000366650000004924926aaf9fd25bfeafffffffc9fc9e1113e3cffeffefbebaefbebafff81120fffff492492492492600000007eeef69a69a69a69a6
  | 2, 4 => 0x22f174013fe0fc06c0fc0fc0edd0603dec01f03b03b03f03f120fe64d12660fed249fedfedfffa5569edddf6db6dbffffff0aaa15405bfea6db6dbfc9fc96997eeffc801ab7fb7fb6db6d91113e3ce1c1ce38e38e38e3891012a14feaaaefbefbefb249f
  | 2, 5 => 0xaaf9fd20110092492490090080012204000002492492492499985aa96feaaaffffffefb249fbb81120fbffe4924924904906dd0203cec01f03a03a03a03a1aad9f925bfeaffffffec9ec9ef4fe64dfe665fff249fffffffdd7feffb5ed5fedfedffffffd
  | 2, 6 => 0x995b224f9e9efff492e79410dbbdbbb6dbbbadb6db6000000fffc99b2811109249240000000dd7fefffdedfffffffffffffd1113e7df1e1ce38e38e38f3cd1102024800100000000000001fffffffdbffafffffffedfedf1113e3cd1e18e38e38e28e28d
  | 2, 7 => 0xfff5fe9ffffffdbfdbffffffe1113e3c81010a69a69a69a699fcfeedffeeeffffffffffffffffff324ffffffff492fff492ff0fe204b6220fed000fff000ffffffffffbbafffffffffb6dff8fea9680000924924924000988488924888affffff2492490
  | 2, 8 => 0xf0fe204feeeffff6dbfff6dbf995bebe81010b6db6da69a699007eedf7eeefffffffffffffff0fe204fe220fff009fff009f995bebed9e9affffffe69e69d1113224ffeffefb492efb492f22f1fc013fe0fc1fc1fc1fc1e22f7fdd13fe0fe9fe9fedfedf
  | 2, 9 => 0xfffffffffffffffffffffffffdd0e03fec01f03f03f03f03f1aac89924898affffff249249000000000088a0004920000000ffffbb6ff330fff924fff000feeec1c30e1e31c61c61c61c6222f1fc913fe0fc0fc0fc0fe4e66e5dc937fe5fc9fc9ffffff6
  | 2, 10 => 0xaae9dd25bfeafffffffc9fc96fffffffffffffffffffffffffffeddfbfffffffffffffffff6f49260cfe665eba208ebaebaff0fe245fe220fff000fff104f1113e3cf1edfe38efbe38efbdfffffffdbffafffffffedfedfff93f3cfffffebaebaebaebaf
  | 2, 11 => 0xdd4e8bfc889affffff26d26d1ff81120ff3304920004920006dd6ccfbeccdfffffffffffff05537e7dffeffefbefbfffffff000000074e4d6596596db6db4fefffdffffeffffffffffffff60f4a8036aa0fc9fc9fff249ef8fea96feaaadb6db6db6000f
  | 2, 12 => 0xfc80000feeef4924924924926994a8b6c889affffff249249166a41410414100000018618605500020a401500000001201201113e3c81010a28a28a28a289f0fe204fe22ffff01bfff01bfffa5569ff7756db249ffffff6995bebef9e9effffffe79e79d
  | 2, 13 => 0x22fbfd613fe0fe4fe4fc0fc0ff8fea96feaaafffffffff249f778112093ff048048048048061101020ffeff49249249249261113e3cffe7defbe79efbefbfaaf93005bfeafff492fc9480e5537224f5e5de79410fff492dfffffffffffffffffffffffff
  | 2, 14 => 0x1113a34dbabacb2cb2000000fffff324ffbbafff492fff000f66fffdf13fe0fe4fe4fe4fe4fcc6ccdb000009249249249240fdfe224fe23ffff012fff012f22f1fc013fe0fc0fc9fc0fc9effb7f7dfffffefbefbffffffff0fe2c7fe220fff145fff145f
  | 2, 15 => 0x442444924445249249ffffff01113e3cf9e1ee3ae3ae38e38d66a41417efef6db6db7df7df6fca4449feeef6db6dbffffff6aafffdf5bfeafffffffedfedfdd04029ec01f01b01b03f03f01113e3cdbabacb2cb2820820f228110013fe06c06c06c06c06
  | 3, 0 => 0xa8fea965aaaafffffffed249f30f2a94f2aa8ff8ff8ff8248f557eeffa4015b6db6db7fb7f9000044900445000000000db60eec89924e9ebffffff2cb2cb25537e7dc1818e79e79b6db6d9aa91f105bfeaebaebae88e88eeeec5cb2c5c73cf3cfffffff0
  | 3, 1 => 0x66f5fc937320fc9900fff924ef9fe224fe23afff012fff000f66fffdf37fe5fedfedfffffffeeec5cb265e53cd3cdffffff266f5fc937ba0fc9fc9fffb6debb93f3cdbffacb2cb2ca0ca0ffdfe236fe23ffff03ffff01bff8fe206fe222fff006fff000f
  | 3, 2 => 0xa0fe2045a220fff000fed000fff81120edddf492492492492000000002400500000001201205537e7df5e5de79e79ffffffd88080026c00f01f01f01b01b00000000060610000000820822f0fe204fe220fff000fff000fffff324ff775fff000fff492f
  | 3, 3 => 0x5537e7df5a18e79e79fffb6dd8f49dfb49ddfffffff249fff0bbfbffe8111092492492092095537e7d91e50e60e60fe4fe4dfffffffff330fff924fff924f20fe20412220fe4000fe4000f5537e7dd1e58e79e79fedfedd070156901555000000000db60
  | 3, 4 => 0x1113e3cffeffcb2cb2cb2cb2f22f1fd213fe0fc0fe4fc0fc0e22f3fc413fe0fc0fc0fc0fc0fffa55698111000000092492401113efff1e1ce38f7de38f7ddffffffffdfdfffffffffffffd552646da4455249249ffffff1ffff76dffbbafff6dbfffb6df
  | 3, 5 => 0xdd7fefffdedfdb6db6db6db6deefd7497ffeffff6dbffffffeeeec1c3001001451451451450eefdfdb13fe0fe4fe4fe4fe4e1112224800100000000000009dd7fefffdedfffffffffffffdaaf9fd27ffeffffffffdbfdbefffffffdbffadb6db6da4da4f
  | 3, 6 => 0x7e2047e220fff000fff000ffffffffffffffffffffffffff0031e5051e48e79e79fc9fc9ceefdfdb7ffefffffffffffffe22fdfdb13fe0fedfedfedfede66a414100100000000104104022f1fc013fe0fc0fc0fc0fc0ef8fea96feaaafffffffff249f
  | 3, 7 => 0xeeec1c30a1e21c71c71c51c52f0fe204fe220fff000fff000f33fffff93ff0fe4fe4fe4fe4f74f6eddf6eedff9ff9ffffffffcfeedffeeeffffffffffffff1113e3cf1e1ce38e38e38e38dffffffffffffffffffffffffff0fe204fe220fff000fff000f
  | 3, 8 => 0x22f1fc013fe0fc0fc0fc0fc0e33f3ffcf3ffcff8ff8ff8ff8ffff5fe9b7ff5fc9fc9ffffffe44244497eeef6db6dbffffff6550602d800100000000240241007e64d00000b6d249b6db6d9fffffffffffffffdb6fffdb6fdd7fefff1e1cf3cf3cf3cf3cd
  | 3, 9 => 0xffdbfbefffffdb6db6cb2cb2f000000000ccf0006db0006db0fffffffffffffbefbefbefbeffff7ffdfffffffbffbffffffffafffd6fffeaffffffffffc9f447eedf24445b6db6dffffff9cc0c0030c0030070070070070887eedf4888affffffb6db6d9
  | 3, 10 => 0xf0feedffe220fffb6dfffb6df77f7ffdf7ffdff9ff9fffffff007eedf00000b6db6db6db6d9f8fea96feeeffffffffff6dbfffff76dfffffdb6492db6db6fbbfbffefbffeffffffff9ff9ffffdffbfffffffffffffffffe905a60cf8604fff249e79e79d
  | 3, 11 => 0xffffffffffffff6ff6ff6ff6f44244497eeef6db6dbffffff600000005aaaa4924920000006fffff7dffffffffefbfffffff5537e7de5c5de79e79ffffff9f0fe204feeeffff492fff492f00000000a0a2082082000000200000006cccf6db6db6db6db0
  | 3, 12 => 0xff81120ffbba4924924920006f480000fe6654920004924926fffffff81110924924924924966f5fc97ffeffdbfdbffffffeeefdfdb25545b6db6dffffff8ffc99b2dbffaffffff6c96c96fdffeffffefffffffffffffff00000006c00f01b01b01b01b0
  | 3, 13 => 0xfffffffedddfdb6db6db6db690000000000000000000000000f6fffcdfffe5ffffc9fffffff88488927eeefffffff6db6db6ff93f3c811108208208208209ffff324811109240009240009fff9ff2811109249249009008005aa96000009249240000009
  | 3, 14 => 0x24041000000000001041040ffffbb6c999affffffb6d2499f0feedf80000924924924924900000007eeef6db6db6db6db63381120f3ffc4904904904906fff5fe9fffffd92d92db6db6ebbfbffef1f1cf3cf3cf38f38dff93f3cf1f1ce38e38e38e38d
  | 3, 15 => 0xe0e30c30c30c30c320000cdb00000000b6d000b6d0fff3ffcfffffffaffaffaffaf0000449000000000000009240447eedf24445b6db6dffffff98808002080020060060000000ffffffffffffffffffffffffff0fea96fe220fff924fff000f
  | 4, 0 => 0xff81120f1f1c4104104104104006c0c3000001451451451450ffffbb6811109249249240009ff8112093ff04804804804806ffff76dff330fff000fff924f77a5569f7ffd6d96d9ffffff6f9ffebeffebefffffffffe79f1113e3cf1e1ce38e38e38e38d
  | 4, 1 => 0xfffffffffffffffffffffffff003664d36665000000db6db6fffffffffffffffeffeffeffef22fdfc313fe0fc5fc5fc5fc5eff81120dbffa4924924804806ffc99b2edddfffffff6db6db0fffffedfffffffffdbfffffff557fefff5e5df7df7dffffffd
  | 4, 2 => 0xfffffffffff5ffffedfffffff0000000004450000000004920fff1fe0811109009009009008007eedf00000b6d924b6d9249ffffffffffffffffffffffffff0fe204fe220fff000fff000f887eedf000009249249249249fffffffffffffffffffffffff
  | 4, 3 => 0x36e5d00000a69a69b6db6d9442444936665249249ffffff6dd498b2fdedfffffff6db6db4ffffffffffbeffffffffff7dfffdbfbef9f9effffffe79e79dffeddfbfffffdb6db6db6db66fffbffefffffffffffffbffbf117fefff1e1cf7df7df7df7dd
  | 4, 4 => 0xffed1e3fffff5965965965966f0fe204da220fff000fed000f000a016000000240240000001ffffffffffffffffffffffffffffffffffffffffffffffffffdd13e3cfdedfebaebaebaebad442444924445249249ffffff0ffffffffbffeffffffffdffdf
  | 4, 5 => 0xfff9ff2c999affffffb49b498aaf9fd25bfeadb6db6d80d80effeddfb811109249249249240fffffffffffffffffffffffffffb7f7d8111082082092492490701569011100000000009240440400104001000000006006022f1fc037fe5fc0fc0fd2fd2e
  | 4, 6 => 0x117fefff1e1cf3cf3cf3cf3cd22fffdf011009249249249249117feff81010924924924924922f1fc013fe0f80f80f80f80ef0fe204fe220fff000fff000ff7ffffdffffdfffff9fffffff6680100061610000000820822f8feedffeaaafffffffffb6df
  | 4, 7 => 0x4808200000104104000000077f7ffd8111092092092492490000000000000002490002490fffffffb7ff5da4da4db6db6f66f530037fe5fc9480fff492e000e01f0000002d02d02d02d1fcfeedffe220fff924fff924f0012204000000000000000009
  | 4, 8 => 0xfff1fe093ff0fc0fc0fc0fc0e000000000000009009009009000000007eeef6d26d26d26d26
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 579 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 579 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 579 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 579 then wireAt i else 0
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
  | 5 => 4
  | 6 => 144
  | 7 => 2339
  | 8 => 3488
  | 9 => 605
  | 10 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7691af4f147f18a1133de599076530b3
  | 6, 0 => 0x30a16dea3011ef422d3e34c22cc3c3942c981b1d2c68a28328f1cc122660540f254b76f4231b839222654153222aab58215d31c22138ec7d20ddea8c1fd0d4671fc0d95c1df6df241ce4823d1ccd1ed01c6f8d031c0d47591bbf9fb81ba5e7671a8f19d21a61a2ca17abfea01796c62c165cddc315de5b6015713113147dda31144c793f142b23f6125361c510e3ff1f106662550e27b1eb0de38f920d22bdbd0d19ea7a0c7be8130c357fdb0aa1950509766ed807b8674707aadd5e0711a5f606b55c3d06ab1ddb065b728b04f78d7c04bbeb14049b3cff043b97d303de26e903700104034319db01fdb76201b4281a01aa9bc800953fc1007b2815005dd5ea
  | 6, 1 => 0x9673c92593b9a890902fd07288ecea02850de82c83bd94217d1f622679c18fac79047e98770329ec74c4cdf472d10b3e7190b7ad7036c368702c655c6c92bf166bacf61965bff72b656b68ec61b8604460edb0fe6071c2c26051c99d5e4251f15debc7495b3e1d32594311d456bdbfcb566f086453b960e95338d8435331cd03528b3c5a527a012450f92e6b4d2f20ea4bfc563f4bcdd6684bbe2b724ba9bb9d4a6b45fd441468cd43d07c144360c5694301539542ff984640df17fc40dbff4f401319833f7397af3e4f3d7e3da0e8f03b5af9623a1c791d3807828237c9ab7037a9a2f537a4c9613640b0183464642f34380cda32c1fcd031ae87d931865cc6
  | 6, 2 => 0xfbe59e82f603babddfb711b6b6a3736db1efa80aadd67607a85837a4a6f8fb97a5407afaa3a508cba1582a56a1487b6c9fdb50519dc4f9569ab8316a989fa4d8
  | 7, 0 => 0x2365633020e2953020bceb2020b635a020693c202062a23020481e401ebcbee01e3532a01d2866401ba136e01b7002201aa972901a834d501a7df9401a5e5680196397e018e46f8017415430172928c016a4dba0169bee40165f32f015d74740150beaa014e4cfb0142d20101348b580122461c0121693801208808011a508f010dbf500106f74a0104198300f7f11000f4b1c700e9310e00e40cbc00e211b000def03f00d524ea00c6f1f200c5e40100b2308a00ac734600a1ebe0009f20bc0099c770008f75d9008f2a47008cadbf008903d900824bd10081dd5800729c5b006a2bc50052bdcc0051a32900326ece0026efe00021d792001502ac0013345e
  | 7, 1 => 0x42475a50420383803f85fa603f721e303f029dd03ecec8e03e880a003de4c1c03db243a03cfe0ec0397bbd803967f1803945a1803930e74039092ff037f87aa0379badf0379a0cc03585e74035165bf03393a39032fedb90322013e0316b8b20313dd7103017dbc030112bf02f1115b02e24d9402dc275202d729f402d2fb6302cfde9302c43a2e02c18c3402bf88cd02b8883e02b03b5502b034eb02b002f202ab8a7b02a917e2029dedf2029af8270296e84b028ba52a028939420286d047028126d7027e1d3a027c35dd0275f1ea02759352026ef91002685ebb026759ff0263a49d0262cf3f024a68570247ab310243697b0240685b023b299f0238faa0
  | 7, 2 => 0x669d58a06549a8e0650fe88064e2871063ad7b20627bcbf0623bc8f0620e1a0061c711b061bb2070609d74506036b8e0602bbad05f0326705ed586e05e8f73505e8338405e053a005df75f005d8e88b05c89b4105b2958e05a8e0e10591ae1d0588d7d005880a55058162ae0575b402056e276b05680da3056262760551c1ed054b5b54054585240514c0b90506ab2c04fabaef04f5a7ca04e3833c04e2c56304e01c7b04d8818a04d4649e04c4b18304b7d9c304af3ca904a0e9290493023a048b09aa048a80070481648f047e33be047313b8047172b3046a3b36046368de0457cfec04529c9e0442e9fd043a632804334585042f9fab042e2ca80427e9a9
  | 7, 3 => 0x884f9660874210b086b53400868d31f0860d57508574190084c6fd7084aaad50844c575083e10c3081ec2f208131f61081267640810fd2907db3e1007da2bb707d518a507c8955a07c54bc707b3f6a507b28a3407a9108f079c6dbe079bf50807898233078633c3078505bb07778738076be00e075d9020075b52c5075b0a0b0756cd7d074351c9073a66750737e12307348ef507335960072ffabc072f7f9a06ff68f506fda36806f518d206f4e8bb06f3f1a906f16fa406e844fd06d06cbf06ccc2c806c7f1fe06c5bff306b74b7306a3c81106a3564106905343067ff439067ef852067e4382067de1ac0677f0a0067617ac0675396906737dd60670c8d5
  | 7, 4 => 0xb75716f0b6c7e5f0b6b51a20b68546f0b61c2210b6188cc0b57fcaf0b536d720b5318780b4ead670b30e7e70b2d68090b2163d10b20270b0afd695f0aeada9c0ae6d2350ae37c7a0ad0f4b90aca46300aca1fc30ac444160abe8db70ab84d1c0ab6cd3e0aacee100aabf2290a8682730a82b44d0a790cec0a6e173a0a5100a70a4627ff0a3cd9290a33851c0a336c9d0a2d31870a2d28090a26803c0a15b3ff0a0c7d1109f7e77e09edd24509e8b8d709e1add809d8befa09d722c209aa40d409a5bef809a2d9e5099d7f1009993b77098810420985c757097a410809717e68095b37280940c2920926532508fc0dc608f5586a08d2d79108be8d860898c72f
  | 7, 5 => 0xdd1f82d0dcf7f9f0dc117110dbee6a00dbc0c1b0db307ba0daa43830da73adf0da5aa500d9cb26f0d8223ef0d7726100d75ab420d7460c10d6e9f000d6cacb90d58cae50d5245200d4f39090d3ebe640d3c51100d3bfd930d3bb0f20d2c0cc70d1839a60d0bca870cfe701e0cfd4a570cf584ca0cf35f880ced39880ceb19110ce886f70cbe1c5e0cbda1ef0cb037270ca5d8040c8cb61b0c81eb3e0c7fb08e0c6c547e0c6b0a9a0c4848030c482f130c40c0010c39e4e50c22fbe10c0f468b0c03dab80bcbc8620bbde72e0bb44e150bb03df60ba876c30ba018d70b9faaee0b9b19940b994f010b94ac720b918e6c0b83fead0b807aa40b7d4aee0b7b2f25
  | 7, 6 => 0xfda57880fd86fa10fd0d2540fcf806e0fcc58000fcbdbb20fc77b570fc0a19f0faed0db0fa117500fa0dfe80f9e229a0f9b97dc0f8abbbe0f8a715a0f827c360f7658920f5ba84b0f58ba180f547e9d0f4c529b0f45630b0f2ca1f70f2660320f1eed950f151f010f126c940f0b6f2f0ef3b7fd0ee9cb8e0ee4c1d20ee2c0970edf0da00edd34960ec3d2070ebad8e80eb315640eb251810e9dab8d0e9ae28d0e9465590e9033250e8856530e884fd30e80baa90e7d1c240e73a5820e706e1b0e675da10e6164ec0e6066740e5fe1c30e5ab0bb0e5872af0e3a65150e23615d0e1a193c0e15bbfd0e04a8240dff7c860df317250deea08a0de351c10ddfb5e1
  | 7, 7 => 0x12c7ea7e12c77af112b7151112b2820412aa840f12a578e812a19e391299d20a12731bc4126d8c8c1267223212543b58123990ec12378cc51226c64011ed677b11cfd24a11ce3e7511b5f24511a8fb9d119defb1119af0ae118e57cb118a9fb31185c71b1177d17f116a4a00115dfbf91143ff4911427068113be4dc11353e7311333a9710fdf09910eb5fa010d6d14b10d4e0e410c7adb510c2f50510bcc1f810b1f34d10ab664810a69af2109a63f7108603a1107dab57107992bc107919451076b06310657e5c105f6ba4105150d810455f041034ae92102ed7491024ac1a101c1df810138453101329a210048b0e0ffeeafd0fe207da0fde12820fdd37cd
  | 7, 8 => 0x1507e89c1504ce091503cb2214ec79c614e7dad914e250e614dadcfe14d0214f14ccdf3414c95ba314c16c2c14b2fd7814ad7ad914aafd4914a6dd16148d973c14701a0f146fd139145ab66114539d5a143fccc614392da9142ec49f14278c2a1426b44814177cb41412aec3140bbf6813f41b8113f0181213e7fd3b13cdb70013cd7c2413cd2ae013c9224613c86f7313c77ffc13a43dc313a35269138934671385109f137d159a13707142136eecf1136dbe9c136561d813643d1d135be2841357b6461353899313525e14134eae84133de337132f3bae132d7f12131e5a361311bba9130c3d471304e1e013024cf812f1b46312ead07812dc27bf12d1ff7e
  | 7, 9 => 0x17f4ef4317f479d317ea0e9a17d67e6717d6511817bbf6e517b2481f179f56e0178cec3717830b681780836a176960a3176232961749637517472de31745371d173a7ee617308c54171d444a170bc88916fa02d716f7334216f4097116e7e13616df7bdb16d2be5a16cc31d216af83b916a9a7d616a5effb16a0fdd5168c8d0c167cce1e1667971d165248d916441a471643c17f163e723d163c8bd4162afa45162ac9d515f9d0c415ec287515e3166415ce5cd615c9321815c8710915af37d915aeba9b15942ce5158b13571589966f1589016715886426156e39d9154b3fed15432df7153016621528c16e1525a55a151caf57151b6d36150c346715091797
  | 7, 10 => 0x1a4dca101a443cd31a3503e11a26a7d31a160b061a0eb0f41a07f2da19f4e0f119ee925719e61fe719d173c119b5c4f719b55dfd19a5ed62199f81171996a456198d4cbd198a986d197ec8dc1964c91d195949ad195091a9194e58ee194522c4193a64a019392e3e1936116e19287d331925afe3191fcbb0191f1b30191700d9190f4abd1907d6d518fd1b2618e9c7bd18e76e0118e2ee6418d6462618c8163c18b00d6918af50b018a3bb6e189e69931896b7f4188ddd5718887d6b187e5b221872b9d0186cc69d186b6fde18687a221866c2e0185b0070185048a71839da5f1838b93f182d3cfb1828aae118268abc181ff6ac1819b1531809049517f512ec
  | 7, 11 => 0x1d2b85a31cf51ab41cf27c6e1ce02b2c1cd8e9bf1cc770b21cbfd8fd1ca7503e1c9cab531c908d221c8e919d1c8d8d181c80f1cd1c71e4881c7055001c6d59a51c623cd41c600df71c58dc561c530fd81c437cc61c3fc2a21c3ad4831c3971ee1c2014001c1e60391c1e045b1c164fa51c154e301c0d115d1c0bd07e1c0580611bef3a821be5ba251bc5d07c1bbe21ee1bacfda51ba746ca1ba2968c1b9d14bc1b99689e1b94702c1b9408ad1b8db17d1b6c20e51b59a4d51b4c344d1b4ad03f1b33317c1b32aae81b29159f1b175d071afd24b91af4fc581ad86c5d1ad3dac31ad0d3741ac710971aaa92a11aa69c111a72713d1a6d79a11a65d55a1a63818e
  | 7, 12 => 0x1fc102841fb8a6361fb749ed1fabc7161fa281b31f945ffc1f7f97221f7c74001f6e517e1f6b941f1f5c8a321f5c1afd1f36d6a61f23be1c1ef248681ee566d91ed7f2a91ed49db31ec486291ec2d7371ea9a5871e9a73781e90049d1e8a10501e897b881e7f42401e79f9051e78aa331e73b00e1e6a6f051e66f8051e60de3a1e483a121e4589b31e3d31d51e3982621e2dd8251e2734621e1863881e1677371e0f05b11e0ec1fa1e0190c41dfd471d1df5d4f91de9ea831de7556d1de267a71dd843c31dd37b561db051c21dabc2b31d7e01041d73a4101d7148051d6350b71d5f105d1d53cde01d48f2521d44c50f1d3f2e701d3b2fda1d370db21d314eb7
  | 7, 13 => 0x221095f7220fee78220dcdf521fe0f6521fc0c0b21fb47b321f21be521e995fa21dd4b9921d19ff721c518c021bbeba821b671e221b266b6219e475821947a17218910c92187b2fe21811b9d217ae3ba2170c8b4216b1a8c2147a002213c23002132bd5c213029072129bf43212723e621204d072115402d210a8de820e29ead20e146cd20dff5fc20d44a1520cf7d1520c97ba220b6215a20b346fc20b2b41320ae554020aac45f20a26de32098b091208ff87e2088221f207b4f61207648282072892a20722f2d20718d432066e39a205b1ff3204ef5012042480720420f2a2022ac272009479c20018b241ffd05d11fe3d4171fd68f111fd2bd2f1fc16a03
  | 7, 14 => 0x2525f79c251ff9a024ff7c6824ff081924eb63ee24daa55a24b25d47249b65c2247eb298246cacb8246a6a46246937fc2465d0bd245541ef244302142431463d24265b6723f63acb23e9c84e23e9a5e223da7c7423d962ec23d429b223d2b7bd23bedb4123bcb33723b53aac23b036582398109323917072235008f523489bcd232f0e252327a167231cb6a62314d423230de7242309b27923047a7e22f4153222f35bae22ee04ba22d2658b22cbbd5722c8174c22c3b92722c338bc22ad363322a6bd1122a67efc229f99ed229b49812294496f228d49a2228c8ba2228ab622226bf969226383e4225e991e224e6f16223b11ed2237bc562227560f2224a684
  | 7, 15 => 0x28faa00928f77bf628deab8c28d4abdc28d3ae0328c575b728a51b4528a19b0a289d480628933325288a12f12864718728620314285c040e28396439282e80a5282aaa3b2822d25f2804d2362801238927e9298a279c60052787dfd32781b82e277f66a4276f1dc12713fcf927057f862704e4b826eff47e26ef6b6926cf67d326c3089d26bcf8c926ae69f126a3cb0526902204268b92f52683358326489785263428a3262d64ec2619d34d260a805225fe02b425f32dae25f2129725ea1fa725c807b925c721ca25c2ce3525b9bd1125b64e9e25a0d087259806bc2592ed692584a25125804d1c257ef9c3257461a225667b0225472f0e252fe792252aec07
  | 7, 16 => 0x2c7ed9b02c6325db2c4d8f8d2c2eb0d92c033f432bf483d42bebc0ac2be5b74c2bc59ea72bacb35d2ba04d212b95a60d2b84a86c2b5904b42b5039dd2b4de4002b4bc9ab2b47a1b52b3fe37b2b23bdbf2b0073e52afb970c2afad22b2af337f42ac8351c2abd1bdb2ab794262a994cca2a8b51fd2a7898922a6812ae2a4bae472a443e772a360cae2a2747162a2216b72a2208fb2a11507b2a04c16929f81f6229eed4c229ea60ef29e3487529e0412c29da7e5029d849dd29d720f829b6f00e29a447c4299ae8112993173e2988e2b4298482ee297a588429744069296953a829491c7b29460327293aff0229397632293123cf292f1a4a2923f5262917391d
  | 7, 17 => 0x2ff709f22fcfc4c02faddd092fa4934f2f9d8b772f9d48222f8cd8d72f868b1c2f85fe8b2f830aff2f7d33b42f7af9172f66a1d62f6347442f5bcce52f5a829f2f54d4522f29f6512f26748d2f2409da2f1f12dc2f1a9dba2efec9582eee9ea32ee48dfd2ed265222ed18db52ec0862f2ebd6fd52ebc772b2e9946fb2e8f919d2e8f29302e81e5732e78a81e2e52b15e2e39d8b72e22ba062e1722632e1286732e0cfc422e073d782dcef4e22dc3eeea2dbfe75d2dba14ed2db7793e2da1ebaf2d9cbff82d5c14212d42fe282d3be6242d32e8062d13dfa72d0182eb2d00a7da2cde1e0e2cdbfce82cce43022cbb9a032ca3e3e12c9f20b92c949bbf2c80f23a
  | 7, 18 => 0x33b1835633adc7a033a943f2339a4e17338a0753337d48fb33715dcd33711537336560ba3356f028334c685b334797913343c6ec332b55703313e5fc3313698632e9fa8d32d7dd6f32ce613e32c8cd3f32a2159e3264aeeb325667653255d553323e976b31ed000931e5474031db9e1631d77dae31c651eb31c22ead31be7bce31b4b9d931968c933180be87317742363160a851315bd80631408eae31338b90312c9dc7312bddd3311c5d6d3112488c310f7848310ee42b3109285830fd65a230f3c53030e9e0c930c1874830be633530bd05e730b8c08930b8b98a30ac5e6e309e6f33308f15213073ff6030682633304ea2ac3047097a300cc54730096256
  | 7, 19 => 0x386c8df6382358ab38046d6537fad4b837fa946637e22cab37d11fa737b7012a37a06595378a1a81377457da375867523754e4a5370446ec37019c9e36e6fc2836ba76da36a0e631369c0b5e3652973f364f41063649de9e3649d2e536455d6e3642f06c362822cd3607e32135f68b1435d9cc0b35d06ccd35c572bc35c41b6835babc1335aca84735a6a90635869d9e35786ebe357312a435637705355d6625353db382353bde02353190ad3524f82634ff117934e2366534d8d2f134d6e72334d2f49134919d6b348e3658348db545346620e9346478ae34600e92344e7a26341c78a7341491b4340c98c633f4f70c33d1bb6933cfb13a33c58a5033b384f3
  | 7, 20 => 0x3c668b293c56e22f3c5052823c39b9d03c2840da3c25875a3c04ddb43c03e44a3c0373123bf27a563bd3bc8a3bcb909b3bb7adb13ba28cac3b8446063b6f0fcc3b6e0c763b3763343b2807e13b198eb03b1570cb3b105e2c3afca77f3ac517823aaa80653aa2c2a83a6dfcc33a5e3f863a52722a3a41def93a3e5e0c3a1bc96d3a1b8c533a1669173a0bae1539ded1b239d2ef5239c53de939c3cbce39be63f739bbf6a339b0dbf839af9c2e39a9e357398dde2f396aad59396a86c03961d1193946984b3941749f393501ae3915a40f390ddb2c3905ccc83904278739013a7f38fd889238f1c3f838dd193a38c0547738bfccfb38a028b5388a02e238897f93
  | 7, 21 => 0x41753543414c9d78411d016440fad77d40f8443e40e38e7f40bb6be44094deac4091166e40673c4b4064b28a40610b79405f91dd403ccee8403cbb0040306ce9402a63463fd1a9b73fcf86833fbcbe4f3f9967fe3f7e6f1d3f6f43213f6bfa4d3f1704ed3f0eb3963f0bea383eda89373ed122df3eca7d5b3e9973663e7fea6c3e7f9dd33e67e9dd3e66f10a3e47b8153e365d9a3e1da6093e165efa3e0316a23dfcc0cd3dfa0c6a3dda8bb63dd615ad3dc961283dc6bea33dc2b2613d9a81353d98cf043d7fa5a03d55fc8a3d498e013d45f12b3d36fff93d1bc2fc3d159da03d12d2de3d0b30453cf9203b3ce3863b3cdba6723cc753433ca3b2493c98e646
  | 7, 22 => 0x45599901455697a4454941b9450066be44e8dcec44e8c22f44e81fb544e4adf644bcbebb44b838de44aa291744a83e89449073754483ccc94481dc0d446eeff14461f44144457f484425431a4410d9a14403e56c43fe965b43f4e93443e9063643d7a6cf43cae2fe43bb553643b03bd643ad9ed6439e1584439c3cf8439284354387f5ca436786c94363b13e435102e6433f607e4323fa14430dc9ef42fec6f442f5edd442ccefd842c642f442af84ab42aa9fd84294e3b4428bfec1427afdc54273487842702f3842618a4f425552ac4244b0d14239c0ad4234e402422b96c9420a0e79420794b841f7f6f541f64caf41f4417c41ee1df441e41eff418b8aed
  | 7, 23 => 0x4ac0568e4abcd7684aa167104a988fab4a5662f74a1902734a0f2f8a4a03330249fa5e164958d74c493a93cc49331833492d7257491c8b42490d32ab490c9c3748edb10548d790d048c80efb48bb7bea4893818b48748c64486989204861bbf44856e9e948471d164838501748278c4947f7a6ae47f7571e47df113547d6f5fb47bf8f79477d641f476d907a476697a0475f0fc3475bf50d47596af5473f53c6472b46ac471a17ac46eb99b446d7e03c4693df684673a907466c80f6464ff02d464e702b46418a2c463f834146227c9e460256e545e24c5145de13ea45dd5cbf45d4f97245c28b3d45b7e74145a5226d45998a7045805797457f31ea457cac01
  | 7, 24 => 0x4e951da04e7466324e5de8f74e3752824e18b89d4e019e924df4e76e4df3ac564de23fd74de149344ddd2f934dca76214dc411c04db191404da7714e4da562e14d9ff29a4d7dee514d71aa1a4d5c00de4d5210394d4ddccb4d48a5ce4d3128624d1de9dc4d1c84ee4d1930c34ce6892d4cccc7e04cb5515b4c9eac094c9ea6e64c8213a24c7dd2534c765c304c54c5574c4e13ef4c38c4014c30e6d14c30175a4c27986a4c1a61644c1a1c384c1758c24bf0a8fb4beb90394be17b674bc369274bc11ef94b956f484b94ddc64b7104354b6b1c664b64f74c4b5537d84b4c391e4b4874344b45c7014b2ed4ba4b1479d24ae5561d4ad7f2304ad0871b4ac7dcbf
  | 7, 25 => 0x53a026d0535bbafb53529cfb531c292a5311b7cc52ed180952e64b1a52e63f1a52e579dc52ad0a7f52a64b03528afafb528434c4526f3912523c5c0e5233efa05225c1895215ed9c51e0ada751ce9fac51ac87be5193e496518dcbb3518af8f2518454ab5181b0f25181578b516fbfb4514fd467512ff80c512d4c76512349805116436a50f4195e50e184cb50d9da6b50d4e78250a9d9bf50989d085081bf2e50491975503b932e5000f2d74fefaf184feaa9364fe9ebc64fc893494fc160ec4f975a354f8e771d4f7833d64f72ab894f5ce14a4f45cc454f4222b24f30aef84f27a3954f10d4544f0d9ab14f0841804eed00a14ed2ab284ecbfcf34ec9c2a1
  | 7, 26 => 0x58498eb7582c58f0580340f357cb292c57bf890e578f26785783a798577120f2576bb1705767a198571f05e9571e64d0571382cc571273b357119e3056f535ac56e87b4456e29c7e56e0951856d479e156d0077456859e2456745ca25661e890565851b3564b73e65640acd056242ee8561f080155f6080355df037655ac7189559744d1558d615e55697bde556512dc5560f4f5554b749f551ed9c2550e61c4550a798154f9369b54d6fdee54d1aa6654d00e3154bd870054aa2a6c54a6775c548cb3fe5485646b5484449d547a1ac65460daa65432e6f254155f9a5414f77f53eec35453e53f4753e3e8fb53e3412353d25b6c53b92f6c53b67c2253a92116
  | 7, 27 => 0x5ed23b835eca488e5e8dbf245e8236fd5e45f77e5e1d6c9f5e1ad3475e1298ba5df21fe05ddf0c915d7f00055d6ee9b45d4bbdea5cecb17c5cc49e985ca274f65c9232595c8359a95c7b85a65c68b2a15c642f4c5c36335a5c35be015c1c8c885c19f3645bd71bb65bc6fc745bbf47b75bbbe13e5bb280415b89a4ae5b8011075b7e7b7c5b7d71d65b38d7dc5b24ebfc5b1bfebd5b02d40e5b00d91d5af545955af295ec5ae6b7db5a9e6c835a8c5ca35a7ee72e5a60c54d5a477aea5a30d4775a1e3b3a5a01db8d59a29bd9599fd0a459936b9e598ba0ea5978be345958efd25937abeb59276e94591303db5907dfc958db6ebd585a7ece585791c058524bbc
  | 7, 28 => 0x636e12b2635b9f1c634235c66334d06563312aaa632d337463233383631355f062f6740762ec7c1562e10bfb62c7af1962c5844e62b8714b62ad7a9462992c036287fa8d6285beb26281841e627fca5162501260624483916234334b621607096211570f620b238b61e31c9861d7c9bc61c7d50761b26bf961ab5a6c61a49db96188549061697d2e61521b43614c4bfb61400038613999d1611c211a6110570b61036f0e6088a20c60733097606935356042f772603eea2460073d3360043d925fe8db155fe7efda5fc85b925fc46c3d5fbc45d95fad0ade5f8845215f871a2a5f8634c05f714d3e5f6cbfdb5f543a115f3211ec5f2e7e875f272db65f1196d1
  | 7, 29 => 0x6b2c8d1f6afffd3b6ae0ce4e6ac239906aad43f06a94aee46a7272f06a0628a26a010a8369f4812269e8b8fb69cf2a4d69958223698375266949e3a26944511468fa4fd668ef8c5968eb5cbc68a877a0686ffcb5686483be6863c8af683abc4b67ed17ba67ebe7c367d3c76e677b2756676724536735800067181ec967172a6366d3db7f66ba3d8566953fb9668ba9c3667786346632511566028f3c65c11a3265c0593165a3f96a655389b0653c6bce651fce486508cc9164d7eb0e64bb248f64b763e764ad769c648a1516645ff38b644f15356448dd796422ef2c64169976640b582563f83e8b63f6989a63e0daa363d8f84e6393e3cb639328366392fdf8
  | 7, 30 => 0x74095c0473e68f5273af5fbb738382e7735d463d735972ed72f5c0bd72bb8d7a7294951a7280f8b0724b653b7249ad2f7245046d7233fb48722cee7d721be5d9721802f971b3c6d671adbc0a71363a7870edb00570ec0eae70dbfc4c70cf20ce70c92dfb70bdf93e708cbe8e701dbb17701b79006fda00a56fad29726fa6d84f6f8ccb306f6568216f4ed3d16f44767b6eeaccec6eda251f6e9bfd2d6e89b40c6e4b230f6e26209d6e103d886dd475796da35cd26d9702ee6d620b456d180e7b6ce8201a6ce66e556c917d956c5d993e6c54bd196c438cbd6c0bc8fc6bfa73386bc042b96b95833a6b8cfe6c6b7f2ad66b5b424a6b561ee06b5068916b470151
  | 7, 31 => 0x7ea451df7e89b94e7e790b0a7e38e8957e01db327df91aec7df8d90f7de61fa47dbdfb517d71ccc17d3e47d07d32e9717ceb663d7caee35a7c846ee87c4755be7c35fc257c24beba7c1c3f357c16ffc87ba7cde47b49ecc17b3cfa317b3b5c157b029ed17a8fbfdd7a68e48279e30ade79e0474d79d2048c798cf91f795d253f78b08c6478a9a048788f66c67850e1d57813764177b2c6267783297b77415983773cb64376f68d5076d3a6d176a8962176367a3475f1d50075c33d3a75b5bd7f75ae762f751805c974fcd84174f9e87f74d7b46b74c0b07974bc0a7e74bbb5ee74b641bf74a11fd0743fee8674201ea4741abbac7414988174135284740cdaf6
  | 7, 32 => 0x8aa425488a9ab97c8a8a0eb68a5fba708a450d848a3a09348a1014348a00656589f98abd89c38c96895e106a89377ed48905afeb88bd5c3f885deb6b8846a78f87ad54ea87a4862a8760b1d487453ec387237e4487134a1d86b1a9c88695d76f860a520a85d51869852758b68507fc2a84e7c6d084d1f14f84b352ac84a9c25a8480ef32840e118083e65ac183c65b5783a908c183a40913839111f6832c26a182fe579a82d85036826d2e5f825da33f81dba9af81b50037818ec21281360f4b80b8ad1b80b48e36808a22c78059e7cb8056881d8054c6ca804261c07fbcb6127f8174bf7f659b537f2f98317f29413b7efcd22d7ee751e57ebd748f7eae8504
  | 7, 33 => 0x9984528e9948d23f9909065698c3325098b7b93f985e5038981d32009793350a97773c4797713e02976147739726fb0a96f3fa0396b2f50c96a3547f963396e995cfbed49563f1ca955a09d394fcd26794b8ff7c942f2d8c941f0a819409583793f1479793e5cbe993e49f31938352b49297912a928f3749922a046092277dd191b36503919cef3c919a97cf913fc5b2913e982a910866ae90cb57b0909b494a8f89be728ed13d298e82bd548e5e30e68e4a69888dee99d68ded7b7c8d6a9af58d3a4d368d141a8a8cf6d0d78c5710df8c49810f8c2912c78bc93be18b9cb4e58b96962f8b6f78978b66170f8b59fe0f8b119b2a8adda0e38ab7325a8ab0e49f
  | 7, 34 => 0xacf5c393acd6fdb8ac669998ac65e7a8ab517491ab2a953cab1e1c14ab069e6faa5e96dcaa58e54aa9baada6a9adfe84a994c005a8738a25a7eea130a7892fcea72bc10ea70da599a6ca158ba6a2b287a6988a60a57b5970a55beb48a4dddfcfa4a1a8e5a47572e7a3f535b8a3c44df5a3af5978a382c3dea2cdcad7a2b9f918a2022204a1d49452a0f80f08a0a40d16a02c1f6aa011d1ee9fd2315b9fb676039f712dea9f2b25919f08659c9ec050739e5aafeb9e57715f9e2828039da220039d99fc0c9d8f8b779d71fed59cfc556e9ce314099c3b78c19c1f03919bc85c059b5f65ce9b2932d39b02dd1a9a9fd1709a80b8779a1ae87b99ce083699b35adf
  | 7, 35 => 0xd25a4ef0d22019b9d1cce919cfec79cdcf1fde24cc669e25c91f6b86c7e19bf0c570eca9c514db23c4e2facec4c634c0c4a1cf13c41dffb1c32bce6bc2dfd697c28fcb0cc111fc5bbfc91f36bf9c65aabf427eb3bf2fdc40bf068e9cbe9952a8bdabe886bc9a0f8fbbee2be0baf1feaab9d03277b9a4f0a3b95eb2c5b8f7de43b8b22234b816d973b800ac7cb7fa23d3b7aee422b7257a16b71603e4b6179d2eb610ce1fb5e11368b50cda0bb4eb49b9b4a067a8b47f6662b36da669b2b322e4b18d0cdfb1223ac1b0a86970affdc3f6afe89d7eafaa3db2af7f015eaf7c2f46af0bf4dcaee54aa9ae42d19aadbda73aadadf1bbada54cd5ad9133acad5d5f10
  | 7, 36 => 0xfd7879cffd01491af0c94cbff09808fbf0521c0aedeffa8cec389c57e9ce02cfe84457bce76c5a4fe74f91e2e50080d2e468f63be3b08f7ce2fb8b59e20e9720e1c61833e0095305ddae6fd3dcd74f92dbce144cdb1fd1b8db179a91dafe2259d95e28d0d95db95bd85153c2d74b9fccd64c5e49d5465bb1d4f14258d469c835d33a5da1d2c811f3d288d83b
  | 8, 0 => 0x1ac1492019f562a019f2b0c0193b8d501898a600183224b0177f7380174ccf701717367016ddcfc016daa62015fae67015d2f05015c71f90150beaa01496275013e528e013b14de0137dda6012b3b1c0123a8f101203cb5011ae94c010a6db00106104e00fe93ad00fc7cfc00f377db00c9ab8c00c9253900c8859a00c5d39700b32e0a00aa0da100a62dc000a4d56e00a42344009a68d500957acb008cde570088bcc000860891008507ad007355290071fbf9006d0942005e8839005cb2ce00548c2b004b87ba0046f3ef0045d36d0040317b0035960e00349a63002cf9b000274461002483ea00243183001c5a73001be826001a0048001694a80014b089
  | 8, 1 => 0x2dd727602d90edb02d6b59702d40b5802d3c0f602d371e602d0812102cd653e02c3ede102c3709702bdf6fc02b6fcc802b540cf02b2e7c002b2c16f02b0056302af43b602a8f3dc02a66cb802a6235d02a5da0702a5b7d302a2a010029dedf20293834f0291cc43028cc319028997c70284157c0281b1f502816eca027c34d5027aa30e0272f4780268ef390268b7730267442702636ed6026100ef02602eab025f40740258bf970258b80e025314cc024b6b6702369055023009f6022f5b96022950330228a1aa021e25b3020bceb2020738450200cd3f02007f4801f0725701edfb6e01eab2f601de3e2901dde64a01dad73401d7c72701cb665201b0b45a
  | 8, 2 => 0x47a8c3d046e032c046a446b04512b5a0446fa1f04464989043ba610043a36f90438f99c04372344043430f60431094e042eaeb504285a16042616250424c0210404e53603f6a3ba03f534c103e7cdfa03e71a2803e545a503e28af403d11d6d03cf0c9e03cc369b03c3c50503bf021403bd6c4403bb1cdc03b5535603a63d9a039fa6b5039662c10385785e038164bb037db9d7037c98a0037b8987037b56d90369d1050361a3e203605a48035ef12e035da93803590c42034dc1d503466ca603428b23033f21f20335e21d0326d951031e7c5f0311b857030f2c54030c78830304ebd102f837d302f01e2502ed9a7d02ec731402e8aec302e5c68f02e0528b
  | 8, 3 => 0x5eabfca05d23b5c05cdfb7005ccafb005c58fa505bebc2205bab0a905b7f33205b57e3e05a6571005a3a6d205a02b0805908468058a3d8e0581234b057d9fd9057aa48b05779b83056efd2a056a421705683058055d22fe0557269905568e550550a2c80550737905466fc7054627fa0544d94c05440d2b0543fdf00542e9eb05429127053f77e7053e2f97053e164d053350d305241f5005230f67051ddc18051364d005069cbd0500b6b204e370c804d82b3504d02ba804ca271d04c274a204bcb8c004b8d24704b7237504b4fadc049d9043049b8f7c04962504049622a604914bfd048e98b5048e6b16048dfe6c048716510481feb9048080dd047f6615
  | 8, 4 => 0x7b7d6e207b1f6d207ab214507a9477a079707b9078d9acd078b43f0077d59610778be510777873807761d66076ca8b507689f950760cf7e075531b2075131f7074f616d0740234c073af61f0735fb6807326880071b588e071019a10704131e07029afe06f5ff1506f3a38b06ee16d706dd620906d96f4f06b7d9d3069fcbed069a7698069a3fdd069910f8069683b70694423106939bf5069068ad068fe193068ba411068a2a5e067b72fa066b8ade066920d30668cb1306671ccc0665481b0663910706624be70657b5ca0656d7b706534c380650a42c064cfa5f06393a5d0627448c061f62090607d10b06054b58060429c90602f05505f4f4dc05f4b6be
  | 8, 5 => 0x965e720096328b0096053870953256b0950be82094fb51d09380fd409366b2a09362f250934b16d0917ec37091661080910be52090539cd08ff05a508f9bc3b08ea2b8d08e5cc1e08e36ef708d7ef4008d13d7108cce1a808cc934c08c2e2a908b7b49f08b4621708b1ffc408b19d4508ab49760891d3ec089092cb088c83d1088bea6808818e8608757328086fd40a0868d31f085dbe65085b0747085a870a085741900855db1d085381b608514d17084fca46084f070c084bc9bd084bb711084913cf08450ac3083cac2308188a680815f9680810a33b080ff3ef080d3d9b0803cc0f07e8d25007e0926907de5fce07dcfb6c07dc63c907d9609507c16104
  | 8, 6 => 0xb2b6c140b1f45b30b13e2080b0fdbe20b0c13be0b0943af0b01edf40b006cfe0af94dec0aed9e860aec1de60ae903210ad4eeb20ad2efe50ac79bc80ac739b40abbdf4d0ab8085f0ab35a530ab192a40aa030730a98d4b20a9508fd0a885b390a7a5b670a79ceff0a6e173a0a60a58b0a5be26a0a4bccb70a39349c0a38c10a0a35e04f0a3518ee0a332f510a31d95e0a2e86990a23dc700a1fa6d60a1b57940a19d1db0a1241630a114cba0a0e6ec40a0c40cc0a08eab109e37f1e09df583c09d63bc409d350e709ca4fe409c8d0a809c203e709b2bce309a383c109961218099062db098b792c098abd56097a41080976130309717e68096df24c0966ab64
  | 8, 7 => 0xc93dc330c902a490c807b8d0c8041e10c7be5920c7be21b0c768bbb0c7658fa0c760da60c75fe880c745d3b0c6477820c5f27920c51f0e90c3cedc60c35f2670c2cb7830c2ae6720c23e44c0c1a278b0c19f0ca0c196e4e0c1578280c0d18850c08f9fe0c0850af0c00f11c0bfff8f70bfe0a830bf9b96f0bf2cb5a0befce550bee5adb0bea5d480be99cf70be79ba80be5c3260be1f14f0bd58bb90bd10d9f0bcdf8c50bcbc8620bbf481e0bbaf3ce0bb3e9850bb326a60bae1a290bad35800b9d7ebf0b9ccd1e0b8b7a900b8785a90b7ab4970b73633d0b71932c0b7126ef0b5f16690b5d66570b55be6a0b44c34c0b35a9900b340ec60b2e7c980b2d3123
  | 8, 8 => 0xe9737c00e7ab16f0e6e218a0e622c530e4ac3080e490c8c0e3a2fa80e35280f0e30b5350e3094ea0e2ff1300e2a78f80e25f83c0e1b81cd0e1992180e0d9b540e0582770e0311b50dfe547d0dfc9f9b0df4c9e10df4ba580de6ad920de4d43d0dd932e30dd4528a0dd1027d0dc6364b0dc218250dbe6dc40db846fe0db01a9d0dadfa5a0dac57240dabca860dab51630da83d830da73adf0da0a32f0d9fcfca0d85ec200d75b4520d5f593e0d5397e60d499b390d37ca1b0d34a2090d2ca49d0d2a5ca90d297a2b0d2026450d1ddef90d0d0f390d09914a0d0416360cf119bd0ce15bee0cca27f70cc86ef30cc13f960cba6e830cb88f180ca328a80ca05761
  | 8, 9 => 0x10765da91062ec3e105fae6e105dfc3310479b69103c19761034997b103117df102c72bd101ff38e101d9987101631ce1006739310049303100264280ff804530ff23be90febe2800fe4afc30fe0207d0fd7ab140fd6ec0a0fd29f420fd1f35d0fd07ca90fc52a140faf87bd0fa77a880f950e8e0f8d3d1d0f8c000c0f86ee970f86dd0f0f7d3e3f0f6354fd0f5129ce0f4d1b020f4b63b70f4a6ad40f3fa5900f3bcac20f3311d50f2a234b0f24775f0f1febdd0f181a410f0ad3720efd72a20eeea2010ee3782c0ed7f6af0ecd42220ecca95b0ec832820ec0c3eb0ebf39420ebedab20ebe30660ebbf1ec0eb938c90eadddf90ea578830ea4b72a0e9c67ca
  | 8, 10 => 0x123b413312313604122f0f4d121a21dc12133409121250461211372f120d0f3e1207dae2120555711202089612000f1711f9d1ad11f4384f11f2fca411f1a56411eb326a11e8c3c211e70fd411d84ff611d5ebdf11cba5da11c8191411c5699311bd060a11a83f7a11a581a2119491301181b2f711811c6e117f81a41177082411735f6a1171b40d116f07da116b27f911651d6c1164664f1163f90711592d331156b167114a01e61147a98b113da6af113900e31136f6321134d98b113351f8112cc4f7112a82ff111f01641110dcbf110b62bd10ecfb3110e39c5110d63e7810ce7e8f10bc117910a82d021099bed010999fb21097e0b3107ed0121078c428
  | 8, 11 => 0x13d619ef13cbfe0713c951d413c5934413b9828713b61b6b13b3772d13b2937413aa7fa113a793eb1399eb751398ef5013975fce1376361913753dcd13741cbf136bb811136b26b913679a491364a060135cda2913594d6813571c9c134f8914134e95b2133d8e20133becf31334b56613333e731321082f130c32b11307d4c81302fdba1301be9e1300b68012ff0c9b12ecfbb912dfe41c12dc3f8412d96c7a12c3d85012c39fdf12bc1b3612b7261012acdeed12a6e24c12a22d2f129ed2ae1297dbf81292ae78128797741285a62c1272f96d126f94501266de0512658db91257e62812562b95124b489e1247cf641246b4031246311812418619123cf171
  | 8, 12 => 0x15604bcf155eb105154f4d27153cb91e15385c94152e9f231523f53315192c5f151859781515c2a91513cd8a150b18f61503b48e14fbdc7614e87cc014e48f7514e3466814d3ba3014d1023514cc444a14cc385d14cc0ab814bd4e8014bb07d914b914ad14b0c712149fd88e149c0fbe149617a6148f1252148c2dec148b8f7214875a5914828340147e84f6147a77301477969b14759c35146fce6b146edd03146cc9ad146b4a371468949a14675938146754aa1466b3971462a0c5145fb46d1445b275143b447a14385b3c143540511425703a141d96a6141050331407814f13ffcb9c13f6a8cf13f20a7713f0101913ebe40013e2b36513e2976213e200ec
  | 8, 13 => 0x170b110c170784571702840917018fb716fc9b8716f8e98e16d95d3516d8f28216cd170f16c949f616c713a716c3edbc16beb7f216b9b9e116b91fc916b91e5316b3c54116b15c2b16af847a16aec41a16a9a7d616a81986169cbe57168c1e4616880dc5167f3364167cf0111674c5381670882e166fd91b16644b80166259e6166030cc165abcdf164c7908163063e9162c3c55162a77ff162253b0161cbb8f161ae8d8161a70941613cc8116106565160d6be21607a93615f2636a15efb7d015ecdf7b15d10ff215cf9bc515c0d9f915a5d9e615a17f96159f758a1598aa301593801a158d9c87158ae07b15863de6157ccaf41564eace15638d1f1562e84a
  | 8, 14 => 0x18e3949718e1b04218d9c1e618d8803818d084c118cd792518c523f018b9cf8818b5ac1718acf46d18a412c5189b6d391898440e18958e7118927066187e1b941874ded018701b7e186c5e1c18695918186805321866737f1859cbee18539cf4184fe0c3184f3a5e1836a291182e121e182d7068181c0ca3180ced51180131e317ffa5d917f7f52617ef104917c4581e17c0f2c917bf34b417b37a9617ad048c17a55ba6179e089917984acf1798432b1795a2f31773765917726926176973cd1764c6261761af3d175e89ef175d1aeb175c56921751eb4017421c43173526841733f5dd1733160817322679172d7aa417268e44171ca9cc17108577170b8a95
  | 8, 15 => 0x1aa432631aa4298d1aa2e8041aa0a9181a9c44221a95e5751a9309b31a8ed1bd1a83ce1a1a7f192a1a69146e1a661f081a6563481a5225441a4af83b1a3f09cb1a35bdaa1a2d06671a28b14c1a283d2d1a1ea2181a0dc4901a0dac3c1a0bfe2c19fc959c19dc352c19d9378519d1c33819c5f13e19b5341c19ac5366199ff5191991dbe1198e6ab6198c707319874f1c1979615619795c501974f461196e201819658a96195c3b81195bd87e19564e12194af0fa193f3be61931cffb1931313f192fee69191da05119157697190e53f0190e1cc9190d521b1904f5fc19043a681902638019011df918fa936918f7cbde18f7057518efce8d18ea485718e59379
  | 8, 16 => 0x1ce6c95f1ce270c21cde68871cdb43331ccba3cc1cc62f611caf01861ca7503e1c9477a61c943d6b1c93ded31c9145451c8f6e981c7dfc941c726da01c6c2fc51c6309171c5b842a1c53bbe11c4f9d401c4d5a531c2cf98e1c24eefd1c1891401c175e281c15c1e41c0bd0931bf5b0b71bf2ba631befc4701be89fd21be59f541b99ef001b8cba6a1b7c610c1b737aba1b6e66521b6293361b5f00c01b5e108d1b5837d81b53b91e1b51253b1b49a3a31b492da01b30b44a1b25e74a1b0e0fc11b0732201b0628461afe9a501afada881af16a911ae6b3b81ae424221ae1538f1ae0c7ee1ae0bf181adcdb0c1ac3af9d1ac0a6871ab9235b1ab73ee11ab6bd15
  | 8, 17 => 0x1f13b79c1f03501e1f006c451efbdddb1ee7f0bf1ee3b6ec1eda634a1ecb5e7b1ec8eb421ec7d0811ec652da1ebff2f01ebccc671eb9b4911eb279041eab67381ea42c081e9c7ba21e801d291e755a8c1e71a8221e661a8d1e62fd7b1e58041c1e4b67051e4ad60b1e477c541e42aa4b1e3f93701e3a32ef1e29f2981e12c5d81e10f2a21df4b2581dde14ec1dda2c481dc578d21dbb648d1db580121db0efb71da907421da656271d98e2c91d976a941d8b96251d8a0a031d8245191d6e062b1d6859bb1d6822e11d66d9821d60b0171d59d6661d5524821d2cf3d91d135e451d0e8e2c1d0d1e451cfae2601cf9b02b1cf8aeb71cf51ab41cf4f1851ceb9f25
  | 8, 18 => 0x21811b9d216b66d62157c0af21517fac2147d5742147bc62214584a3214385b3212d08252125a875211ed878211e3c062118a27a210d411c2100d35420e76f1520d96c2020d53b2f20d44a1520d38b8320c39f7e20b465e620b12cd120ac359320a6c427209be6432094b751208cd4ce20899cbd2084cfd92083a315207ec16720763e8f2073dbac207271d8206f0764204abf4e20458b172014f6c6200a3b811ff036351fee754d1fd704a91fd0f8631fcb2d161fbbfa2b1fbbe7d51fb44a701faef4a91fa87ef51f9cf0e81f8f8d0d1f80ec251f7f4b4a1f7e1f121f72d8321f6636511f5abd111f53b08a1f38cc0b1f2a07251f25edc61f233dd11f1de2f3
  | 8, 19 => 0x2336a0ff231d4a9823141bd023067f8d2302f0df2302751723003b6c22facea622f6303d22f0b73c22ef014b22eabf8822ccd52822bf7ff922b9ae3b22b7915722ac2ebc22a7f7b122a71c5222a6f70822a46a1f229800c522900e2e227c9cbb227a6aa6227950df227764612274ab242271ac23226dd27f226da117225ee0e522592c92224c639a2246f047224616a7223513de22344983222cddad222b0607221f8f83220eda36220ca08e220288e021fc0c0b21f73b0e21f38c7a21f219b121d82d4821d731bc21ca0f5e21c729e421c1ffbb21c0453221beed9821b58c1321b55d6821b2c2e821a98f26219f22bb219d7f90219b38b1218f833b218a62d2
  | 8, 20 => 0x254a64ef25497140254730b32542d959252fc8e3252a4d5a2525c328251603b1250e83ff25077d4b24fabdcd24e9720524d903d024d1ae5b24b92adf24b4e1a824af327324a7126b24a6cdfd249662b12490f636248dcd9c248be8cb2466bcd5245cd2da2459c27d24533a7c2451e9de244e85832446032224246e4f242138e2241c84b4241a677c2417fa062414834d240e2d1023fc212323f8431623e7776823e4a4ca23d50e5023d4635e23d2b7bd23c0983023af1ed623a5c82c239fab71239db1a9239c7769239ae94623972703238a1d592385eaf7237c7c6e2375b5b72374e4992370527a236b3c04235fd2db2358ed46234d27bf2342d5472337e229
  | 8, 21 => 0x277b9ea02770017727553f2c274f2814274e0519274327e327410d6d2737f3f227335ae8272b5a072712d13f26f7751626edfa3c26e2607426e19d0326dd38d026d9289326d548c226c85f7126c75a6c26c6bf1826c0d19d26bde4b626bc66ae26bb185826baa9c626ba7a4226aa1e3a26a602b1269acc5626978f392696c0b82692beaf2690fc07268a97ff26897c5b268864952686266926634ac9265d76572657ced7264fe52d2621278c261b693626180758260f742a2600122625fbf88525eed11a25d5ea8a25d233fd25cc1c9225c4919a25be38c925b457ef25a5bb97259400f7258d5dd025857518258237c92569af1d2568cc97255e9ba0254dd485
  | 8, 22 => 0x2956c4c72951bf10295175882948aee129460327293d89ae2937aff32932bdad2931f1682931c029292cd5a02922a96b290d1326290c2b05290ab9d52905058929004cab28f77bf628f6495828e7344628e171ee28dcd32028d33cda28cfb5ae28cf6f6f28cb5cab28cab89828bcd0a528a985ec289f0a3028978ae7289062e1288af79628871187288221242880d8792866c8a9285e3fd3285801d82856dfbd2847b24b2841b6d22840a05b28326e9128303484282f6e7b282ac0c52822d25f280dae4727f67f2527f09dc127d226b127d1300527bf85b727b3c54327acf03a27a27ad6279bd784279b2ef3279a1762279984d3278efcce278d41f9278a12dd
  | 8, 23 => 0x2b9560442b902a8a2b8a8f692b88c2372b820dd52b7cc7022b7bb74e2b7530822b64e1bb2b6264c42b61d0852b5545fe2b547c9f2b53a7a72b48c8532b2807ac2b244c1f2b1094462b0695662b03cfe62b0242992afd883e2aef4deb2adc6b1e2adbcf102adb030f2ad6870e2ad105442ab5e6c62ab129b72a9dccf82a9d14172a99a9a32a94b1242a92cbe42a89a7d42a814c922a72b4fb2a727eea2a712aca2a709c152a702b682a5677f52a481e262a45dc922a3b70dc2a2b3e482a23fcd82a2355f52a1f4e492a0bfd142a02e24229f770b329f4615c29cf964b29bf0e4c29b75d2829a5aae62990ac12298fe0be297a82c8296d5f0529697d8929689b07
  | 8, 24 => 0x2df66b9c2df118fa2defeedd2dd66be52dd52d342dc27bdb2dba14ed2db886d52db0072e2dacc51f2da1c63a2d999d292d92863e2d764a9b2d6add1a2d5eedfb2d5e4d022d3c4e342d2d46822d274a572d25d3642d25d3532d20c9a52d1917952cf1a18c2cf15d482cdc46562cccdc062cc502d42cc272a82cbcfe9c2cbb2ebb2cbb19562cb8522e2ca95ed72ca4de942c9415832c8797da2c76f7452c7557e52c68a2cb2c58d2d22c54b4db2c4bcc742c4346842c2af7f32c2a5feb2c2916912c24d2f32c1d97982c134c252c1080e12c06cf112bfb91d52bf013192be82d332be793f12be00bae2bcdbb972bbaa56b2bba18682ba6d3112ba3fa312ba04d21
  | 8, 25 => 0x2fe010492fd0aec22fd0a3982fcc9ff42fc230b62fb896fc2fb706152fae93b12fa8b1252f92cb772f91f1822f915dea2f8cbdb42f72a18f2f60c93b2f5c45ad2f390ba12f387b872f3605002f344ad92f2ce4cc2f2619892f224df42f1ae24d2efa42272ef429ff2eeaef342ee01ebb2ed235ae2ece0d3e2ecd17d72ecb0af82eca1b752eb4e17b2eb4b9f72eb0efaf2ea8473d2ea39bd82ea0b1022e9e1b522e9b62492e92b48b2e8915132e89143c2e8840012e7ed7252e7c58322e7ae1102e6b717c2e5b298b2e5a9aab2e51cea52e48a4392e38b95b2e2983f72e268d4d2e2521922e1d49592e1cbced2e1c0d732dfcd5272dfab8e92df86cee2df7d7e6
  | 8, 26 => 0x324ff734322e5907321af5983215f457320b0aeb3208ddab3200c8de31ea8a1731d385aa31ca339331c0177c31bdc86531b1162f31a864c2318e94d331864250316bd38c315793513146cffa3145adbe31449290313912be31332400312f1c9131250b05311e0916311bf6c031122b6e310f3ebd310bac1031058ad030f0d95d30ef0df930eb7e7f30e35e3630e2251e30dffabf30d7d7c330c7f0cd30c3a85930c1874830b4e4a530b496b730a65a32309f9d5a3085433630821db4307effd73078c95a30651db13064e3b130571f213055812d3053c34f3050c300304a14c43049c2233022e3d33019bffd300a812a300092462ff5191b2ff2a1812fe159eb
  | 8, 27 => 0x34d6e72334d3841d34cb5ca434a952063496c44a34881a82347febe2347b9daa347797b2346e690d34687a183462c372345b8790345a966f34584313342ac6d8341f438d341a6896340a2dc33400042233b2efda33a256903390d60c338ca333338b18793380ffa7336c168b336bf14133649ae833621b093361d324335929dd33436b2c333b9e65331e1da433126b2a331136cb330fd5ca33068864330566c632fb591532f9491b32e7a79e32d3d54832ca1e9532c1eafe32b3390032b0ce5b32a9999032a7403c32a3cb5932a36d4732a2d6bb329d27813296864e3294913f32876de6326ad67e3267a4f332676f6232607e9c325d8eb032579ae632557c94
  | 8, 28 => 0x37497ddb3746408c3737adf237275ca4371f9f583707075437008e5536fb888c36f90eee36f10e4436eb02ba36d89c4036cef36c36c50c5f36b585e236acbb6636abf7b236a5a1a3368f9ef536898bd3367807bd3675ac1536747dba36703f89366e7ae2363b2320360f9dd6360b263135f7e46c35f30cea35f0d1e835ecc3a935ead06135eaafd135e7437335e37a7035d3705735d06b5335bb5d2a35b9940535b0d85c35a0d6df3585e8e9357f6c9f357b370535718c673563b33b355c5cd4355b3e1f35596d7d355528273551f3783548bf91353a40eb351f1596351d24df3517af453505b6393503e38a3500545934fdccff34ea2a1a34db201f34d7d74b
  | 8, 29 => 0x3a0be2683a0ad4cb39ffd97739fd59de39fcd07239f2e42d39defed139d73c5239bf63b839b0ebc339a49cbb39a02f6f399a680e3990b83e398475d33978cc51396101813956d6ab394533c53943550a393e592c393e2975392c4c5d3922ce3b390fcfdc390d5ddc38e3fd2038decd2538c41c5538bf744d38b5980338aef1d4389ff052389913e13888816738850a5a388096af387a5040386bca8c3855b09a384cabc4384aaf333846ce6d384454ca37f1468837e7038e37da095837d40c9537cd43b437c235c637c199e837bde22637bba0f437b1473437a98dbf37a1dd83378aa3473785e04c37839df33782deef377f747b37740b833768a8b43755f640
  | 8, 30 => 0x3cbfba833cbd7ce23cb839353cad816b3cad4e063caa63ce3c993ef13c8da8ef3c5c5bd23c3cef783c2112363c15c0263c0990d83c05bdc93c0186423bf0f2823bef7fd43be74c3e3be15f083bde36a83bd8e42e3bb7bdcc3ba96f373b83e3913b7d7eb53b7d18353b6fe7bf3b6409d33b63b8133b5fb5253b579c423b4de8633b4760ae3b2d838c3b2882633ae7c3353adf86e43adf07bc3ad843343accc37d3accaced3ac8b21f3abd248a3abaf80c3ab86f953aa90e6b3a99f3c93a8ec5fc3a8bb1503a85280a3a7944eb3a745feb3a69c2e63a52722a3a4a32303a42e96a3a414d883a3649853a2d7eae3a2bf10f3a286d903a1e3d1d3a19bd803a13115a
  | 8, 31 => 0x3fd7cb803fb6052e3fafec013f95d1553f7400f13f6dee8a3f6bf1183f465bba3f460b483f437de33f2b4c063f2081f13f1c227d3f0e9b543f00cdbd3eea2bed3ed0feb33ecc601d3ecaee313ecaa0a33ec0d0de3eb030493ea6761b3e9c09173e95daab3e81ae293e7453573e70b6583e6ee4033e50f4063e4c13bb3e4ba09d3e4196383e3cab9d3e16fa483e0f8e883e0c67653e00c2013dff27373df659613df382ae3df14f543dd8d2c63dcb20263dc566003daaba523da32bc63da1925e3d8a9f7c3d8057a43d7cb2723d7778783d6d90453d57fbb23d5561dc3d38dac53d28761b3d270d773d1042123cdef4923cdbebab3cdb11d33cceef993cc0bd3b
  | 8, 32 => 0x41c7526f41c4966341c196ce41b8956141a3321741946ae1418abe894182dde24175bf0e414475e74142e3a9412f42924128b8584127b44a41114279411034dc4110188d410f14b9410cda67410bf54441035ffb4102d51040f1f70d40e3a0b840e38e7f40cdead140cb005240c7e70740c7ddb340c4610040bf0ff140bb737440ba413440acadca40a58f8040862031407bbb95407989344077840e4069e94f4066996e4064184a4062af31406118d5405f1fd440591bf84056825d404e3b65404afe164039b3044039281a4035c6824033f1ed40331cc040268da4401dec59400e680b4003a2943ffd75c03ff37de53ff36bd13feeae4d3fdf89573fdb0686
  | 8, 33 => 0x452c1090451c491b4517dd244512c0b144f8e2bf44ec09c844d0849044cda6c344c8de1144a2f284448c92e44489f8854475cfbf446a42f84460ebc444542e9c4443f83e44416be44410508a440934a743e9c36843e2a33743e11cda43dedee643d8bd6b43c02be143a6cecd439d577e438729ea4381354a436fc26a4328eb01431d89ff430f9210430c874043022f0842f998c842edcfbb42edcab542dd2a2042c9f1f642c38ebe42b2025e42ab9d0b429d4fbb4293721442709c734267da7942571c23424f315b4248eeeb42408b50421ea2f7421b85c5420c42fc4205ef9a4204855441ef20c941e8c18d41e467cd41e332b241d7cd8f41cdcf1041cbbfcd
  | 8, 34 => 0x47807f2c477f8713477e857a4767bfc3475f6bbe475dbbe84750e84947505e27474f63a9474662d5473662a8472c59a8472be6e0471e0b2f47138287470a4a74470582d446ff885846fbff2c46f580c146e84a9946e508db46e2518646e11ee446defc3546da44cb46b166d546b0592c46ac361146ac1dfa467d24f3466ebc0146605aa5465f8381465bdabf4647ccd94635f11e462fe98e462236bd4620df3b46117476460904e446068e9146029ff745fb33ad45f9afb145d0b55d45c14a1c45c0508845bf6f3245a8c90d45997a71458999a04587507a4579b368456f7420456e4c3f455756a845553f884547ad954541ab4e454129cf453c753a4531a7c7
  | 8, 35 => 0x4aaff7444a6f63944a5505054a46f2944a3dc68a4a3525a54a2e3ff74a2d9ab64a24fb774a21e30949f9eae549ea8fd749df39ba49d2581549952ed349938c4e49865663496fc1ac49535e2c49521d8349446422493de8194928922f4926744d4920daaf48fca59148f5e23848f1497548eba98648e6014948daada948d32f2148bfacc84892161b48818ff84881287348803320487af73b48729a87486d8b50486c25534868e034485d33564857b335484b5b044836c0824832285048262bfc481e9544481178e447f7571e47e411a447e1996647e118b647d8f6f247c84ade47b99dda47b517e247aea55a47acdf5f47a5a16e47a1f78f479eb2bf478193cb
  | 8, 36 => 0x4e6590dc4e5fe7a84e5c30d54e3e932b4e306a204e0980844e0452534dec69534dd821d44dd5efd54d9291fe4d8ff10f4d8627314d72a31f4d6e87144d5e94d14d47e6334d447a964d44706f4d0b69714d0841cb4d0348a84cfa62304cf155bc4ce532fe4cd7ab8a4cd61f6c4cd3cf454ccfea794cc3228d4cb52f924ca5a4164c868eb24c7ebb604c7afcd84c705ce14c6993604c3266284c16b64b4c0fa0f94c00be3a4bd066794bca2d664bc7e6684bc61a9b4babf8084baa08594ba64f7d4b8f85844b635c7f4b4d6d844b4b224f4b2de7014b2c95774b2125724b1acb824afb4a3c4af68b274af6824f4af62fea4aed29604ad626ea4ac401b74ac045f2
  | 8, 37 => 0x5207de4751f5e70651e6282e51d1d4a051bedaf851bceae651b27c0b51b02b49518d87f0515aed87514c022e5137ff5c5133c2d851088bd950f5c82950ee1d7d50ea69ea50e7646950d7f78050c59eb3508ba497507b25e45079d938504dfd1150409af7502706ca50211fec5014440550054e3c5004592a500278644ff64a134fecdbf84fe462844fe0a1b14fdf589a4fd88c8e4fd860234fd0a8f74fc2f4f84fb9e57f4fb7190f4fad403e4fa63a444fa36d4d4f92f7744f78f8db4f65fdb34f5787544f3f3caf4f3b42884f3736ea4f34c0b54f31ddbe4effbd3f4ef8d9b44ef172394eddeff44edb1dae4ed6d3494e9606cc4e94e0034e86f3dc4e67ced2
  | 8, 38 => 0x55eec1fe55c6e18d55b91b1755b34ba65596958a558e861b558b67c45566d9d95556c0f155423dc35532449255284dcc551d7c9e550680565504aabb54f660dd54f0e9b754a1b9a354664a04545d04a7545bbe7f544fce415443168d5442c47554399cd5542c1e9a542af3fa5426a915540ed0015401ef5653e86ffb53af9a6d53a814db53985d52538eb1f9538beec35382a41c537e628e536f711e5362cc0a534c7b4953496736533fdb2a532c56bb531d96cc531c165c5310a19a530f55725304aa3e5300750052f5a79152f4ce4052ed9ce852d7e4e852c7434052c11d7152a186c552909931527dd90652758f835256f7ce5254de14522e72a052157d89
  | 8, 39 => 0x5a2ffb245a2f7e0e59fb65da59f643b959f4705959f28e5759c131e959a532635989972b5985c2375969550059650d7d595dd72059519ad559407d24592130395912a739590d974f58f5944b58e90c7558c00c0d58b365cf58afec9558ab15bd58934d25589044d2585478b9584ed10e5837d685582b0d8b58233e315821e31b580d95a057ee8aa857ce9ea557c60bde57bb3e6f57979cf15788482b5781f693577cac465750aad7574ea07f5725221f5711c06c5709eed656ff797256f0be4656f00c9056deae6456d465f956d2984d56cc60e756c2e34a56b3e7e056b00cce56a93bd25699ab24565e8f6c5650cbc35646533c5634d81e562f846955fb1405
  | 8, 40 => 0x5d9d4a655d9b7fe45d8fcd165d8a0ef65d7828d85d7184865d6d76fb5d67af3c5d5c4e825d5432e35d4edf4f5d461a465d0f99f25cf63f015ce489445ce064ac5ccac4635cc45fe35cb090ca5caf93815caa8bfe5ca4974f5c9cfa365c9c23f95c54f39b5c4ee66a5c2fe73f5c277cf75c1c324d5c19f3645c132a395c0253005be9b45b5be034cc5bce67d75bcb13d25bc1c96e5bc0e8865bb8211a5badce065b9daf205b9a87e05b9190b75b7e0c835b6cf1335b6a94c75b4d38335b317eab5b1dc0e55b1319f45b104e755b07e5945af4311d5ae1fd255ad9f5405ad63cb15abdc3fc5a76727c5a6b151e5a5a86da5a5a622b5a49174e5a477d375a3b8fe4
  | 8, 41 => 0x62b846cf6299d26762983dcb6285beb262836c94627e486562515f65622f785761dc636b61d9e40961ca0b1161bb06bf61b542e461ab4a4261aa12fb619effe1619d587e61863d23617dc16d617b84806170f05d616d3c496160c1c0615a4c7c614f68d6613f0a9f6136955d6131af1460fc2f4a60e4f349609184476068478260647cc06056096e6047d9d6603ae65e602bc49f601f4b876016cafd601049f8600f8cc85ffebdc45ffb61ae5fa130ab5f8f45455f737ce45f447db95f2f6fc85f1e09435f0ce2a55f02a7085f0070025edb99525ec4e5225e9c005b5e90800d5e8144375e717ff45e6886e85e5d57865e5cd7e95e126bd55e0268a75df8b7b0
  | 8, 42 => 0x678286006770f194676e8fb767597aec6755c1ed6728dbe7672836776723c01e66fc8cd3669fba10668edc2a665ed78266566bc66624424e661fac086618b4b96614f26f6606aeac65f871e465f1d3da65ea562b65e4760865deb58d65be3f1a65a49a46659a3620657e3cb165547c65653ef8306533e949652729fe64e4a61b64e28eea64dad4ed64b95b7064a1bb3664a0b8c8649e6c17649c8103649030d2647e4f74646a76c2643b2e7c64346b57643345bf642db4f8641f4cd563e76ee963e0daa363d58f7763adfcfc63801c7b637ff5af63765d2363716d64637163da635a9c0b6355fc3f634d5da963308ddb6315629762fb681962ee207562e4a824
  | 8, 43 => 0x6e94ff426e8d2e266e884aa26e35ab7e6e31254e6df22b9e6dccec846daf1daa6d7021b16d306bbc6d2505ed6cf766f56cd428b76c93bfde6c8fe63f6c81cf0e6c72de026c1b004e6bf3a6846be5b1306bdbbe3f6bce2a0d6bcd3d4c6bc5909a6b8e40e76b7f01cc6b7487376b48e55d6b429f856b23dfa36b14f0976acc8f846ab5dc376a6a2b836a5014066a4241e96a3999a66a100ebf6a043e4969fffd3769dcee486970d8e36965b1de695ab76669529c8a694327da690d47cf690b40da6900a5a468ef28a368e8230068d842a168c9207468ae51e268a93c4368852cf168812bd5687be4eb68632e76683ff1d0683f2026682e3f8f681c4d6a680bba60
  | 8, 44 => 0x741e4cde741abbac741985a173f756c873e56b27739ae5ff7395b9e2739357a4738e7c67737d0b187377b21f73632d58733bdd8273331215731ebec37318b35072efddde72dcb33c72b66a12729991b7728000f8727ebe78727b6d6c72312b04722e18b0722bbfb9722acb2571f582b971b4935871a6fb88719075c771885ba1718300f5714bfcfb712f0d7e7113994670f50aa070f4ec0c70eb488d70d5439770c6a71370c0b9b57081860d705b523370597767705255ab702f0dfb6ffad12e6ff747536fea429c6fe6c9f46fc818bb6fb4d95b6f8ab5b66f6acd7d6f4f3d356f3384266f2e38cc6f0f6fff6f0101fa6eeadc7a6ecb52996ebaab946eb555eb
  | 8, 45 => 0x7a4dbe1a7a496acf7a3ca1d87a2856e079cc980079b2b32179b1e11b79a0b40c7995fdd27983e8df795c391e794eff007934d52579318004792b36e57920372579041021790144f778e14f1b78dfc08178975718788b1ee0784565cb78377896781bbe88780f2b1778086cb877d70f0077c28c4377b6cd147755d71d7746baeb7727bc4276eb15b376dd6f9776d9f0b8767cb5a1766a3ef4766876f975f3fd2275e64f5475e4b2df75df99a275ae762f75973bea7592a6a6757c98e9757444b8755e3d29755a8fc97559d8a87546e97a751d55c574d6867a74ce187274b4554474957f9b7473c86474649f9d744fe62d74475ca87438db52742ebf50741e5852
  | 8, 46 => 0x8269c8a08260bfae8260534b824d006c82449360821e737981e7a4aa81d2b06381c9789f81428c0f8133193680f26ddd80ee9b8480c26a0880a0118a80985c99804b9bde80240004801d871d7ffe6f487ffd495f7fa8a9a87f9ff2d57f7d21497f6095c67f16c98d7f04ccac7ea5b6247e9c3b4b7e82c5c37e77a68b7e60e2a57e3e98a37e36b6c17e29734e7e0913087d97c9c07d66d25c7d335b237d1637df7ced47947cd1c3137c7a00bc7c50e0867c4cbfed7c254f9e7bf9df4d7bf5e21c7bf0ad7e7be224367bdac5917bc691fc7bb98a487ba0766c7b8c0d1d7b873d857b63854e7b5e08937b51f31e7b20273e7ac3db3e7a915ed17a8e77d97a581df2
  | 8, 47 => 0x88a8b025889128c1886d52ce8861f30a885ac1148851a3ba8837c8b88836d176881153f487cf8a4d87be7d5987b1826e87ae263587a8f0e7878f7c0087799ae9873d698f873a781286f6b90386f6180f86eabab186d19da086cc8d3c86cc1ae186941813866c493f866375c386577b1386318f4b8627fa54860e1e5d85d6b27a85c719f385c6a54d85c2e0fc85838c2c857184d8856042b48552cf17852d470584f1229684d74cfd84bbf83884637ef284515c6284390b6a8421b7e8841b593183eef8c883d235e583a47ede8335bccb832a1d848320b9748304348482fd649982d8a9c482d15bbc82ce9d6a82c7909582b7c6f1829a23bf82823e0c82730398
  | 8, 48 => 0x9072a4d8906305b3904aea1f904481bd902585918ff1716e8fef2aba8f94934a8f92e3cf8f7116658f6dbff98f3c62d48f245da38f0ae0638f05c9408e7304298e6fa84b8e49b0a48e4841488e2dfe9e8e29e6828e089b8f8dfb607c8d62ad818d32f90a8d2c73ce8d25fef08d21fd6d8d0917748d0212968ca10e6e8c9813f08c7705a38c5d81108c4b3ba08c4777378c46b47c8c41641f8bfdc4768bdd26458bd5dd3d8bcef2fe8ba964388ba73a9f8ba112e18b8339b88b7826018b2b86ac8b05feb98ad982638a940d868a8527058a4f5c608a4ef6df8a3c912f8a37483f8a31c0758a187ea989d060f2896ff6ca892be2cd88f7d1a288e4460688da41c7
  | 8, 49 => 0x98d7ff0d989126fb988ffbe29853caa898515bc39845362d982bb392982a55529806f40297f89afe97dad28297a99be19781d7ac974aa4f9974608a8973ed5bb973c14b5971b78fa9718f7e196e9d11696b6798896a538ed9698e499968b54f796239bb796159c5495b6ec7f954a75c4952df77595206fd79517747795026e2694e4db9d94db4c4794d1b5c8949d80d994904209946c81cb942d521e93ef512a93e6063793df692593a7519693a0094093399a4892b7599292895ae692581d02922cc4d7921783b49205127c91ed7060919273e9917d77d0917149829165b531910531ce90faa97290f85cca90f0b7b590cddce490b4804890aa7f5c90918920
  | 8, 50 => 0xa56435fea514bd33a4b936b7a422b8aaa4226d76a3e04809a3c316f7a3b9f2d3a36abb46a2f5a91ba2e7c0c8a29fe44ba23db8d6a21e2f51a165c5cda11191f4a0fbc2f0a0f172faa0b61ff8a0b55e07a01ea3699ff18abe9fb0670f9f6e110c9f38aa4e9f2f56139f21b1449f0c4dd99edb6ec09ecb776e9eb7c3659e8fad4a9e6e78879e57715f9e1774cd9dbbe5829db81b2c9d9d75709d5bd5769d5b548d9d56c5379d4c523a9d2f75159d26c4379d0c9b8d9d0706a39cab3c0a9bf59c739bcb0ecc9bb49ad39b6bc70d9b4147349a9a9c9d9a57950f9a4abe589a3a571a9a1dbcc599e605dd99c635e29981e93299563c299953801d9942c28a993a6305
  | 8, 51 => 0xb476cb75b46c89c0b357a407b33107d2b2d688fab276d7adb255e5d7b1a167e1b197fc09b18c0597b14f0fa3b142b23fb101a911b1015e51b0b3a976b0b00ff3b0418e21b03b00daafe89d7eafd64a4aaf8b844eaf61ca13af2eab72ae574caaae5378fcae42d19aae1c224cadc0bf04ad8ab178acf5c393acd2979fac9d4b7eac633b83ab353e44ab1f3b4dab105349aa8f5ebaaa5a889daa2bea6baa1c2a5eaa19b0d3aa0aa254aa00dab4a9f3d2f9a99e4570a99152fba8f359efa8dae501a88b4434a854886da81c7b73a7325707a72fcdbca71bcb9aa70051b8a6c1a9a1a6958aa0a647cd5ca60d3942a5fb2576a5efcd55a5b9ee98a581913da56f1725
  | 8, 52 => 0xc3eb26d0c2dc0d6bc2ca8aeec28c4786c24a4dcbc246d385c1712c83c1366b46c0c94c12c0759acbbff5db5abf88e24dbf7c8a10bf26f465befb7c92bec07dafbeb4e3e6beb12901beb0f102be9ec431be9478e7be59d6b3be137c31bdaf4e8cbd8a7ebebd6fe41abd5f14a8bd55dc7ebcfdbe1bbcb86040bc493651bc3cbe22bc2ac8dfbbe2b443bbce3507bb86eb93bb745431ba74623aba48cc8eba43262bba1dfc0bba17610cb9c93f8eb9a5efd1b95ee487b927d393b909e034b8cf3a4cb85770afb848a0c0b7d7ff38b787ccc1b771b577b73ae9d3b732e50ab71603e4b70bea62b6ca6a82b6863ccbb61c4b85b5e9ea1cb4f6f3c4b4b636c1b4b2806b
  | 8, 53 => 0xe00d0e8fdfc0a50cdf8e5baedf79065cdeefd8d8de2301cddd425e54dd1c7f5fdb8828b0daa5aa59da508549d9fbaf26d9e97b40d93214a0d92a0cd6d79c4043d68f22c7d684376ed671b94bd5b6357ed5877a9ad584e665d4a27a0dd4462e04d3d5da95d3ca16d9d26cfd76d26a416ad21db2c2d168923cd0136aafcfab4e32cf7f3661cf16afcacef2f04bcebad0b4cdbb7b35ccaea0ebcc4396ddcbfda394cac2a941c960adc2c95ae30ec94fdf33c88e8500c88e04d1c803ed76c7d37953c76277c6c6ef98c9c6df79e8c655b117c610048cc59ae5cfc56e85b2c55e62ecc541960cc52c738ac52add9dc4d7f1fbc4c634c0c4c5c8ffc4a1cf13c41369c1
  | 8, 54 => 0xff10815dfa1a7c98f88a12edf8497669f82d40e4f7b07b5ff5ad5f46f4f3523df3f01d26eefdf988ee492cbcedb01fa9ed8d5f61ece18426ebfa30d9ea7c265fea1d863ae92d25d2e90df6f4e7b46f4be68e23f0e5798c3ae4fa4eb6e482e438e40e9a0ae2ca680de2bad37ce2734d4ee1e34ce4e16c7e56e1068b0ae08b28c6
  | 9, 0 => 0xa7b81a90a79ceff0a616f0f0a39e9750a39349c0a2c15650a1fa6d609e36e6309dadc4209d68ccf099b0cec098434f40968008108f35af208a4095e089092cb085b85c80833f0810816e3da07c4f17b075bdb93072dabad071ea43a06f8520306e1b52406c2fbc3069910f8068a0226067efe5e0642e700060e483705dedabf05d273320576d5110542e9eb053879fc04f8aa7204d9263804d682d404abe7cb04a8654f048b09aa044a390703f40f8503b7b65303976f44038f5dbf034b3afc033360f9031a46c502e8416a02bdf6fc0275b6fd025d084f01dbcf0801c16855019055c0011ae94c00ddf2a300d5075b00784d73004d5d9c0028e6e600274461
  | 9, 1 => 0x1480c309147223331471159614675938143d7d1d143b447a13ab5aa213753dcd13741cbf13172ba712afea6012859ef01277236c12621fea1247a9f0121dabb8120d0f3e1201c57111f9607711f56dd811f2fca4118e5e7910fb98ac102bab530fc3b1df0f9b2f460f3fa5900f3ad1d20f0eb80d0ebf39420e65393f0e5a47ce0e5596ce0e4252850e3257d80e1e05440e0fad290e0815b50df7229e0dcb36fc0dc9d7940d35e4690d25b9880d0d0f390cf079e20cdb76c20cd5cba30c7bb71d0c6477820c5d09e50c51f0e90c2409300c0d30c80c0824a90c0377fc0bfe0a830bbf9b690ba542880b2d4dd00b0609310afc833e0abeb7b10a944c7d0a7c280e
  | 9, 2 => 0x2485daa4247c3e7f245f8e492406283b240101dd23a94bd6238643e12374e49923013e4f22a83ace22800a9a227957f72227758f2152b306214fc1dc214de56121467f8a205957a51ff5d5fc1fbbfa2b1fa127401f8b13d91f521a9e1f233dd11f1ecd9e1e7441cd1e68924f1e0d69d71dfcd0841dedaf2f1de811f31d6cc1251d4925861d2ad1231cca14431ca348d61c8a2ea21c726da01c4f9d401b840dc81b7555841b23c1681ad4e0f81ab270b81a3a788b19efd7ff19cec221194ad9ae1915790f18b8376218a4f3601859c37917beeb9217a4d8f81795e897168f19c11674c538160a2e8115f71aa615ecdf7b15d5932115847400152eeb8e1487308f
  | 9, 3 => 0x35758c3a34fa3e9534f2412834ea46493464a5e43380ffa7330fd5ca3261d37b322fe9df321af59831e4c1ee31aa4f8031a69105318d6ed73157935130f8a76830eda8cc30c8194d30c34cd8304d10ac2f6adf782efa42272ee480802eada9342e96285a2e4d59812e33970b2dc2dfc42dbc729b2d9c2f0a2d5200f02cd39c3a2c82af0a2c6d94d32c54b4db2c3f58a52b7b79682b4e1fdd2a92cbe42a8bda8b2a709c152a03bd0c29c14690299e18fb2946da27292cd5a028e43b1e28cb332a28c7ba93281f54352812935527b71d742788a41f2768b492273b1ed926eccf7d26a5cc4626737094262904c125f5452f25ebc9f8254a64ef24ebbc0224b74147
  | 9, 4 => 0x43d559634328eb0142a966054299077f426ce2424253599641bedf3841a5e610416d3a76416b83fa40fbaa5140c6068640967786404f1c0b404bf19940350971402b00353fd8e4e73f96d4a93f465bba3f3c68383f2081f13ee9460a3e95daab3e5686343e1db4ca3d9880a53d8758e13d6e44253d4653de3d442b193d421e443d08ab7c3d01460f3c82caf53c73fa773c5a87423bba9d363ba34caa3b975d6c3b8d1b9e3b22e05c3aaac2cc3a74c38c3a6348c13a4adc8f3958a0f33956327f38e1339038d28ff338a9fcac38929860388fdf09386684993861ef5537ea860537599ab23720d79136b8da2f36703f893644442c360eea82360b2631357b3705
  | 9, 5 => 0x5995922d5985c2375974a30359287c475913172258d4d8b1586cdc5d57b36da457071c385677e95655e31dcd55ca6f1f554859df5531749d5457cbee53bac46c536d36bc5341743e52c743405219998250cb1e2150b08bd550a4bc874fb656414f23b3f54f1cdfd54edcff114eaf31d84e7655754ddd2f934d38e2494d1f0d0a4cf43aa64c976bcf4c197ce34c13b3364be66abd4b8bd0864b1a6c944982a83a495d046448f2133348dac7554881287348729a8748262bfc481b4452475dbbe84732c7a14719203d470c16e746f9354b46f51a2c46b54ddb4677043046710d20463cde9f460f732745e5bcaf45af408245759638455186bb4495d6d844542e9c
  | 9, 6 => 0x709007b36fefbffa6ddf9bf86dc9ac696dbc6b376d24b2e96cb8407e6c9c95426c259e326c17de8e6b6945db6b5baa416a629c2a6a2305c36a0a2c0869ccab8169a020e969982383698745fb691c354e68f2e2c168eb74dc687be4eb686b79bd683a42c96820446d668492776673a3f36591c777658d4dec6589e6d06517d37065042af064a6687d64092e5d63e43bc363e0daa363794d07631487cc62e4a8246288b71761ef8f4561cbcfb8615cecf9610e9a9c610539fb6087bb9c6065e91a5faa0f485f41db0e5f0070025d3c4ef45c7870785c4f4d0e5c19f3645b79572b5b642e405b5de9415b15cded5b0107145ab1743c5aa27c365a45f78f5a04d7e2
  | 9, 7 => 0x9087ed368fb699908fac9e2b8e00993f8cc56b798bf8ef468bd5dd3d8af699a089aa20d6892ce3b5890870db875b116a866a8faf85c35f4885629b128538b802848e733984515c628407030682bdd06b82bd2cd3826bd2848262ca9e810451b47f2f86cc7e29b6107e22d36f7e1902957e0c7f7e7df89e587db75c1f7cd1c3137cb16c777cabf9857c5139427c35fc257be224367b66e2947b06891279fcbc3979eed83c79a5093b78f08c7777fa70a877e6dbea77a9c1b9775fe21d7703944876104223759d19207530fefd74e40e3c741349ff740bd91373c806ee73c163027380a7b373424b767247a0e37241933371e3484c71b4935871747ada71653589
  | 9, 8 => 0xc401c7bcc3cac511c0c6d0afc097c0f1c077ca72c03a141fbe137c31bddcf81dbd1587e2bccd30b3bc493651baf6b536ba6412eab681ee9cb60fdbd3b4a5a064b2f317fab24d61c8b04c4683af807fc0ae42d19aadd2a1dcaca2e0ceac905a35ac0707d9aae29b29aa8f5ebaa8eb66f7a8c924b6a8554d26a854886da7f8b90fa7ac2611a79a44dfa64c1e71a523e742a2f22a65a2b7b4c4a1f93924a1905d76a1482c59a11191f4a0ae2d00a0588d7c9fe9c0cb9fc5eb309f0c4dd99e57715f9e2ebeaa9dac62129d5b548d9ced26b39cc2dcc39c9f83d09c9227ce9a24df7599e605dd9953237f98542f14971576b3960d559695f65e1193ed392e9222e770
  | 9, 9 => 0xfb9dadddfb14a5fdf995f551f333378cf23c1a87ec72f9aee9cc8198e9c11186e92b4938e4f29f09e499b796e2a438f4de94ef80dd9f0674d9379031d871b4d9d76b586dd6d9413cd37d19fcce295b06ccaea0ebcba8c04dcb016cf9c88e04d1c87dfbd2c56e85b2c541960cc4fea445c4a18a62
  | 10, 0 => 0xb2f317faac905a359222e7705c4f4d0e586cdc5d475dbbe83f2081f13d421e44227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6c98a0a185b24d9140c08006a804404d932414302000000000500000000018008a08241a00058c0200001aaa010100000000024000701840000344062020012a601000000000000fb28202860400000000056c99228182800d00588173a8202860a000000000f0000000007000d55008153242820608000000000c0022a0a1028014d30480800c01aa4059d41014302000000000080041134800002a980400002540c200
  | 1 => 0x3e7540140c08000000001a00644852040021a0510280000000020008a1024000053406202429320a185e34c9050c0800649a240a00430122020000000002000d1140808000008221a00314d1205c602a0918680000000044006a81c404992141430b0000005080001050308033aa00a060a00058d1202eca080a182e34c9140c15b2648a0605c01651430400212061000011420483400688044040034450205
  | 2 => 0x280281010001a314848000901441600068502050018a09105800c9018814004882440400204152040018a0a101000c90508080000000004000388120d000000a085800d1300800008001c40800544502020018003100000c5354809928202860400000000100029a62901000550308000068814404d93241430500000200850010d324808006a82840a00534502020002a841000008121482d8a6c8206080031416204
  | 3 => 0x30a609028000205882c00c012240400604c920400280071058019005880800c22a240400068c520400182429020001630481000c6902424005440220400320031028000e04081000a018a40a00038122040000000005800d920484800648a0404000180e2050001c05102000c500882c006282840a00610d1202000200710580189314810000d19240400058062050001c281028000000000000a8992404005001620b
  | 4 => 0x20a0110100104304808008200440a000008c10d00000000090018504884800c082c404002440e20000132a8101000000084000009004400004300a20d00004281028001230484800c2992424000654c2040010262902000020288000042824416004540a20200300a89010009005880800628a8404002040620d000346290280016314808000b10241a00364812040018a0510200000048434000b00440a0000051100
  | 5 => 0xb28a1020001601881000000000260004406202001b28a10100099040813b2a00a060a000008110d001920b101000c502882c00c282840a004649420b0020a0310100016254810000b024408004100e2050019201101000c502884800c202240a00000000150031a429090008d50082c000701441a0026514205000000308680081048810000900c400000080e205001a8209000000042443400070a04040060115204
  | 6 => 0x140910271499050c4800c81024080050050205002000510200006028800000b10240800600952050029809100000c5048808008c182408006010d204000140a1058018c454814002c9a840a000080e2040010a071020005905882c00a08284040030450202003008a90280000000058008a814408006014d2050010a01105800d9040810008aa28424000005010d001026810680016314814008681441a0040410200
  | 7 => 0x346290100115038808000902840a00054c420d00102071020005954082c00ca920424000494020b001820510280055050814006021a400003645020200182011020001205080800409a241a002441620b0018228102800c5540808000001c21a00000d1100002a203101001183048480009182404006008520b000040310000012144800000b1a240a000488120b00130209010000021441000a000c404000480a204
  | 8 => 0x24629028018104881000090a0404003241220500132801020011505082c000018020000640c5202000300910100151540814006a902400006014d20b001aa0a10100181058848000501c408005455020200102071058000e04882c008202840a0006416202001a26810000118314808000a01c42400058d52050020a0a102800c5040810000910a41600500122050002c0510580002028810002c8244240013412200
  | 9 => 0x300489028001224482c0062a8040a003041620b00182091058001105882c002c9a840400048502050018a481028005904881400c082c40a000008110000182081058001204480800c222a4040025441200002820910680151028814006281440a00604c920b0018242905800c504881400a688241a00064162050029a08102000050588080028a0840400650c1202003020b1058018015480800a8982404000580e204
  | 10 => 0xb20910100181140814000b02040a003041220400000088800009815481400a090a41a0064085204000000508680016050814000882040a00530412000002442909000850488100001014404004548120000014071058001600881000c00aa40a0000006100001820310280006050808006292a40a00048c9204001aa209068019430481400c22a240a00068c1205003088a9028001a304808000b0144240036414202
  | 11 => 0x182031010004d048834008280440a0036514205002a2a81058008105082c0000000028005441220200082489068008530482c00000a020a0020412200000328610580181314809b2628206080045416202002b042909000c502880800c022a40400600d12040012a09101000120288080008814416004551420200082609028000e01880800a002c40a003250420200320629028001235481400820244040020416204
  | 12 => 0x30a0910280190018808008c004408002041620b0000428101000d101880000ac182416000140e205002124810280012500814008aa2840800601452050010a6090200012204800004098a41600068c120b0002464902800c120481000c2202404001641620500000090800001905882c00a002440400614122020008205100000910488140008820404000480a2050028046900000c154481000820284040006881212
  | 13 => 0x102031000008503882c0042a8041600058022020002442902000c9500814002801440400058122050018a6090100016140814000902c41600354022050002c4290580085008813a0c0992608000580e202003026490900012058810000901441a002041220b0018a0810100151204800008218240a000290c20d000220310000012314808000908241a002440620d00122481028001603881400c800440800058c1205
  | 14 => 0x1302a901000c9140814000b0a040400314162020002c8a902001154508140060814404001040e20d0002c649028001203882c0062814400006211520500014091058018854481400c2992416000080e20b003226290200012018834000a01440a000580a2020002c081020001504883400c02a2416000280e202000140b10580015028810000901c40400304122020000403101000122048378aca18262400058d5202
  | 15 => 0xe0b20429890019400882c006282240a0031414204000246290580194008808000700c41a000180e20b00000208800011935080800c810a42400464d420500000248868001a050814000881c41600048c5204001922090280019350808004098a4240004402205001922a10280012324808000b01c41600500c9200000246090580151008814006c90a408000180a202001920a1058019053481400428244240053450205
  | 16 => 0x3206290900189314808006a814408001548120000308689028001a20481000c202240400000d010d0002c60901001593408080003004404002440a205001320a10580016028810008090240000008122020002408102000c1354808000010a21a00640c52040032809105800d1340808000101c400000580220b0001c0a1058001a2148100040a1a400003641420b002a28a10280016050808002c82c4240065002205
  | 17 => 0x908580051038814000302840a003141620b00328409058014d204834000b1024240050006205001820b1020000603883400a01a240000560c12020021a0a10280000038400004c82c404002140e2120000c071000011820481000a001c404006045020200192031010015102882c00829924059c304553040018205109000c1414814000101c404000381420200180051000000e434834000102c40a0006412204
  | 18 => 0x10a0a1058001a20482c000502c4080062514205002b0011010000a03881400c2992404000010c10d0002c6490100158008814006a80c4040002816212001a2011000001a304848000912241a006510d2020022a0a1010000e02880000ca18a41600048c1205003006a9028000205881000c02a24080005806202001a20910000016054810000701442400204162120018a011010014d01881400209224000003854202
  | 19 => 0x18209109000c5354814002c9a040a00264c520b00024071020000a0488480003018400000588120b00230031028000a008808004081c4000003812212000820710000085040810000002c204000004c10d0030a649020015830481400c498240a0005885204000b2091020001604882c006c82840a00204122120028aa210280000030400008202c40a0040500205000140110280151304814000b1924240004806202
  | 20 => 0xa01101000813448000009102424000480e20d001b20510100014028808000901c400001400a2050018a0b10900149250808000702c40a000481420b000040310280140038814002c8044080005841200001326a1028000e008808008482441a001050d20d00024011058015930481000802a240800048c020000004051058015141080800088a0404003041620500122481010000a040810000b102400000381220d
  | 21 => 0x21a09100000d102880000c4aa040a0004816205003004a90580141214800006a08241a0004940202000002688680016028814000b024424000480220200180071000000e43480000001a020400000491000010a0b102001150388480062824424000480a212003108a901000c905081400a682441a0014416205001826890280016048808008c10a42400354d4202002280710100012314848008c1aa404004340620d
  | 22 => 0x1c0510580184058810006082440a001440a20000102269068000e02881400091024080031402204000006a88280195304810006082a40800068c92050009a0510680012030800004a81c409c016550304001aa0b1028015820482c004c9a040a000180a20b0028062901001804248100060814408002400e20200192011028018425481400a0828408002141620b0018a8a10280140434800006881440a00314c9205
  | 23 => 0xc091068008134482c00ca99240400068142020002a071000018132481400ca8244080006504205000aa09102800813548100000014216005140e202000b2a010280041048834008c18a40a000490d20d0030a469020010004881000c898240a00000c510b000320b109000c102882c0086828416000010c1000000407109000c5204848006c8044040041450205001aa6a102800c9354808006c9024160031402205
  | 24 => 0xeca080a1890000e344800004682440000234c0200003286090580000424400002a8284040000104100001920110580000434434000501c424003548120d00024031058001254484800091aa404000584120d00182011010001a30481000688824000035412204001328a101000120548100086a1841a0061414202000820510680015038834000301c4040015454202001a2061000015943082c008682441a0041002202
  | 25 => 0x1b203102800002144000086818400002340c200000342a90200149008810000902240a000081220400192a8102800123448000020824404006508121200000460800000a45084800a082c404005000a20b001b2a41020001a21484800a00244160056481204001300b1010000e0588080040a28424000384d20d00192089028001a14080800c898a40a005010d20b0021a6010000012018814008201c4040003904205
  | 26 => 0x2c6490200012058848000018821a00650d1202002a226100000c14108140000024204000010510d0002c60909000c5244808006ca0840a00038112000021a071000000a048808004881c40bd9500503120020a281010000602883400c882c41600300d120000000070820014103880000c202441600000d01000028228101000c5410814004282241600534812000001c0510100000058410000b200408000591520b
  | 27 => 0x14071068000214084800002a2216000000e10b00000608810000042442c00001022080000081112000006088200151040810000001c204000181621200000488828000005842c00001a220a002145521200000050890000002841400001922040025414212001a207106800c9028814008c1aa40a00068c520b0002207100000d9018808000d10a416000010110000132a8102800c105880800a880c40a003440a20b
  | 28 => 0x428858000035442c00001aa20800214d1204000002a881000002444340000122204000008110b00000010828000000840800000a020400001141050019209102000005144140000014208000000210b00308a8905800003144100000182224000001010400000a688580000048410006482c40a000001110b00000070828018520481000000042080000006102000004a88280000018414000018221600000d5102
  | 29 => 0x4a8810000042042c00001aa22400000c1105000006288100141018814008a80441600504c1205000000a0810019005882c0042aa2424004241420b0012a09102000c9254808000018a20a00464c120200000480820005105880800002002080026412212000004888580000058448000011a200000000e112000006488280081038834000002820a0000114104001820310580000324410000002c20a000000a102
  | 30 => 0x468868000045441400002a020400001401050002a0710280091058848004080c42400001511020000064889000c5014814000020220800058502120000062889000004144080000202216000581420b0018a0110900055048848004c8a04240002816205000008008100000048414000008220a000585520400024031020000204882c000022a204000585520b0010a0a1090000005041000000222040031414212
  | 31 => 0x2c0a109000c50588140009004424000014110b001920910100006028848004c82440a000015011200034289058001205084800091a240a00000951040000ca81090019400884800000a221a000008511200000468858000605882c000019221600604c920200000a888280000044414006088242400214152120000028882800d504882c000022822400058022120031a409058000603881000001222000000012112
  | 32 => 0x8a0858008505481000408a042400001481040010a6290580000250414006482442400054122120000c091028008101881000002a0216003155120b0001c0b1058000645081000001a020a000014910b00000820828000045040800c298242400314552040001c0a1090004103880800030144080010412205000004888200000414414002c82441600038142050018a0a1058009504881400000822040035412205
  | 33 => 0xa881000002404480003024408006141620b001922a9028000034444800002802160000010105000004a8858008145482c000502c40400001501050001c8a102000c11548080000020200000080a2120018a0a90580002048800000702440a00650c9202000008208100051038810000010a20a00000c110000000a68890000604882c000b22840a001540e202000008a8858000045441000828284240001812202
  | 34 => 0x4a8890000005441000001202000000049102002080a10900000134414000020a20000000d11040002a0510580000434400006480c41600000d11020002c0a9028000015041400002a22080000914202000008088100000324400006080c40800654c9205002824090580000540410000018a21a000091420b00000028828005502881000090a0424004540a20500000a48820018d20481000c818240800644c1204
  | 35 => 0x409109000811448100000212208002145120b0000086085800c50488100064a2840400000d410b000006a0890000050040800608aa40800000d4105002a028102800c554082c000b22842400304112020010a0110900000034414000021a21600644c5212003002a9090001625480800c012a42400654c520b000002a0810000053441000429824240000055105001820310900000144408000b00c4240065412202
  | 36 => 0x18aa89028008101882c008a8284240000090105002b0609020008104482c000012020400214d1212001aa0a10580012540810000b02a416000009010d00000a48828000020441400c091a4240015414212000aa0910100000344434000029a204006501221200282281028000050441400c022a416000004c10000000a2081000d9050848000c82c4080003816204003024290580115018810006c82440a002051420b
  | 37 => 0x182281090009103884800ac18a40a00304512020023260909000002044080084804416003440a204000004a08100055008814000301c424003241220b001aa011090000004441000001222240001812212001a203105800125448140064828424001440a20b000246890900000434408006082c42400000151050000c011090000a14084800408a24160054050212001322890580181234810004a80441600264c5204
  | 38 => 0x868828001625482c00ca90a40800048d120b00000680820001205880800ca824424001040a212001aa05101000005444480000020216000641220500102209090000e1408480082804424000440a21200192081020014d01884800c29024240004406212000040b1090000a450814002882c41600214d52040010260902000c1244810000b00c4160001816204001b2281090019001884800609224240000115112
  | 39 => 0x220b1020000e45080800c22a2424006541220b0019201102000d904882c00648044240001802205000b28a105800d9048810008a80442400414c5212000822a909000c945480800c498242400214512040000a0b1090019531481000c498240400414552040000080882800c1204848002881442400454022020010a0b10900006050848002a824416004341421200102071090019421481000648a240a0031411212
  | 40 => 0x4688200000008448000000c216000005510b000000a8858000014442c00000a0224000001411200000688858000014444800000a2208000001111200000208890000015444800000aa2080000006104002280a10580002018848008a81c40a000008d112002b0289058014014084800a8aa0424004551420b0002c0a9090001254082c000b0aa424002440620400024011020011820484800092a2416004540a212
  | 41 => 0x688000000054448000000a2240000006112
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x600800800
  | 6, 0 => 0x3c0740e01b0340640180803005c0b00302a050058130240440800f01c0340600b0100280480800e01802804
  | 6, 1 => 0x620c00482f05c0b416024056048150290500581382604a0101201a04600c1102102a0080402000607c0401c
  | 6, 2 => 0x210c210410800fc1f03d0220f01d81f0740481c80807006c1b81a06c0d404034036030198130640b012808
  | 6, 3 => 0x340202781b09c1341301100609c26001024130190440960340e0010941242400c08e1040d84601011408044
  | 6, 4 => 0x4a00c2900302206c018010a206c1284f01a0b828027
  | 7, 0 => 0xd21a0338490cc1283283f0c80f4318620c206c3005f0660582f05d0b816c2d04c0b21602b8560aa1500d853
  | 7, 1 => 0x10a2104188210202c4007f0741f83e87c0f61e83c8780ee1d83a8740e61c8388700de1b83683d0d81ac0906a
  | 7, 2 => 0x102704d89a1320204c0970340203289612a0404a0930202484889011e2384684911822c4508911021c4300c
  | 7, 3 => 0x342cc590b11602bc0b0ae15a2b0558aa0c42a4540a714c2942b0a40c828c340a21422802889f0361684f09d
  | 7, 4 => 0x17a320638c618a310618c21820e8088c00102b05f82c17c2f4378bc1762e81e8b11722e0078b716c2d40d0b4
  | 7, 5 => 0x1ba3706d8da1b21bc498d81ae358658d510826c2a0d401034c0187b1a4344680cf19c3286680519832c650c9
  | 7, 6 => 0x1e4058788f01de3b87685d1d83ac7501a010180090e91d039c7300b006394560e41c6388708e014a37c0d0de
  | 7, 7 => 0x20c41482103036408808122003fc7f0fd1f83ec7d0f90100207c0121ee0e87b00c1ea1587a06f01017c378f3
  | 7, 8 => 0xe02b08f11d23846c8d1190be2b08c11722c1c84c915228188899122224408790e05c4348610b21442484107
  | 7, 9 => 0x10c4b80901a25a2c02a0ac2581609592a1fa0cc949280a049c2b8bd24c0b892924246174719220f04849011f
  | 7, 10 => 0x284504a013f0100209f13d0443fc9e0f40c40480d8650aa4ec1f93a2724e09b93626a4d01e9332644c49812f
  | 7, 11 => 0x2454ca909a25a544a814f01006c5e81218c0300414e29a434a614b294524a414728c1e4a29442860f417138
  | 7, 12 => 0x6647cb015f0c4048af15d01006c220122b8020ad8ad2b42148e9592b00200d1571d820466073034558aa954
  | 7, 13 => 0x360488696e1225b40916c2d65a8b48080de16cb401a2ce598a296516e4e0b20bf0de2b80416328c588b0840
  | 7, 14 => 0x34368090620d0190629791420687f9782ee2e0bb0122ea06cba1732e404886171184124b803f2de0f403939
  | 7, 15 => 0xa43f4c498830e618c284c0365a8c218307e608c086f3002bcbf97e2dc5f4be0cc0105ec3117a00606819812
  | 7, 16 => 0x3340680d8cf1fe664cc19732c6540d81a21a650c99920346444c99031e5a0c70822c2330c698c0f062cc5033
  | 7, 17 => 0x350188d39751585a0d31a504a4c4c21a4346068d10640743b4d083f34000c0d99f33c6748119c0743280919b
  | 7, 18 => 0x2c6020da86f2be6d0d99b23626c0059af2f26b81f8b135a020568120c46b06583d3560685489b1586a8d4918
  | 7, 19 => 0x282698e080b1587007001237e1505b17f18606c091be37a29cde1bb26a2d4978643106e8091b93700e8db9b6
  | 7, 20 => 0x2d0698e71cd01036c0583f0de730e58080207101d093024688041ca3920fce403a38e718e29c428070ce1109
  | 7, 21 => 0x2006c9a1d73ac06cea9d4010070081b63a6748bb06221c1a49a0e40aa4d0040823a22c08c19c03a740e7881
  | 7, 22 => 0x3bc788091e126c21cb40103c077c18833018778ee9dc17a490091db3b45343f00807a688ec8620c47606980f
  | 7, 23 => 0x3d47a4cc9e8280500941b00061bcc40953ae06cf39950c47980f89b02462c589da3ca328018a8232790f1810
  | 7, 24 => 0x200f40400b3e87ccf91f10247c0439d63ba7bc101243dc0ccf69bf22c0402f9ec0345e4e59a50aa448f58d8
  | 7, 25 => 0x14e768261ff3fc55cfe8123c47e8fe0bd0d0048041ea0987eced1fa1587e40d8083f07dc310620246c0fb1f5
  | 7, 26 => 0x98330d820621a069028082f606cb82041fa7d05402e36a2fc090962da68027a034041b44ca010c48006f9df
  | 7, 27 => 0x42a8510980b4244a05321115c128ec06942083d0701a24406c19a0d30283097a0b150059051b64123e904207
  | 7, 28 => 0x7e130c398b0100491089b074141100ac43e8780913843a8701710d1fe0cd0da1a15c864c5a1842e1950b172
  | 7, 29 => 0x34449178f41588b916a2c0c406cf114d0368acdda2a32a04914a281e889d1306f44a48d1222301088870a02
  | 7, 30 => 0x368e8041794722940d98b0208e00b1190348dd1b2350103291a0bd2d0021199bd4648c4b98032747791801a
  | 7, 31 => 0x40437d218a11ee909208080364e10781917a020700554808fc0d23e0060201e8631588f51e23b0741dc5a833
  | 7, 32 => 0x2c93cfd24e49a9300419b31492cb414301692924a0649016d23a3c4785e41002e48c914ec9460109106286f
  | 7, 33 => 0x36328060624369612ba5615a9551381b0ee43cd019e4a818d2981b3da8f52901a2da5047780822494528062
  | 7, 34 => 0x18328d3990010984cf8164c00683125f4bc2192e8634b89500601b4b60f4ef25a07a0152c9f21f63f40618a
  | 7, 35 => 0x4b89b12c0082c60302a99c29e9acd126a232474ef2690c49a13389b33499932a230c699106a630c400d31092
  | 7, 36 => 0x45c891338574d29ccd9a720104d00d99f33e4291026e1a00f5389ae1509b4312703bc9bc7f8160ac9b87926d
  | 7, 37 => 0x1f89f13d81b2d0140ba06016a9e8742794f00fc19a664ee3b53b01a21663c0581007a06d3a8553440213a1bc
  | 7, 38 => 0x50e068790820dea18e52855084282aa383b43d141a822226c8e92810de9b14001b4fe9f89627d13297c2e9c7
  | 7, 39 => 0x51aa300412f1f6611459681fa3d0f38ac268834b520031e1781d01a4fa09c0da8a456a254408d3ec31063243
  | 7, 40 => 0x10020c596821806ceb8ef3020494b01a284a5409294010a4cce012066a0d49291520189478bd1f65fc8928e
  | 7, 41 => 0x5421315029f38a1894f03553a258ed1b2538a6cd283a214a3c028ca4361894d29918826404065530a5cec883
  | 7, 42 => 0x34188650ff2844440d80825895ce314c3a2aa0e683a54e0ad10016338475530ca54a1541d2a45465e551119
  | 7, 43 => 0x52402149008388abd571950104080da201702b156aac2ca5314d8620de06d55a561d247c0d1fe01806d552a9
  | 7, 44 => 0x186d95c069280828652b73ac0715b0e94e4a815a855486ad15998856463c0401b0106fc170b60240f558ab0
  | 7, 45 => 0x55e1dd2182e40e06ce52bf57c1a0db008018af52d81a2449205ea345786b0090cc576ae80806f2d0ae5558ca
  | 7, 46 => 0x59ab304808e596b2964a72276b201f9401feb1d632c50de0216225c50cb0c48ac22be8956089b41006819ac0
  | 7, 47 => 0x5aa020dc1201fa758652d40c481d69870392ad5691241747dd689bd19606d682cf2f26e167154058ab00d2c0
  | 7, 48 => 0x102bc4b9250360cc092e15c08196f8b75940216f2dd0f6b716dada0343516c8935b03696b8080c4a1ce82d6
  | 7, 49 => 0x3aba88085d5d2ba00d90b54c77819ae70664647481b02a06816ae60f8b957201b5c6b8925a66074b504d9de
  | 7, 50 => 0xcaba977aee0dabb40d9250247780d277360b652180329c7e9718085d852d5e12d10604029aeb46a02074965
  | 7, 51 => 0x48c9808c80c1d804c328815e43700daf10200486821511ebc0caa350100f52292d0102f4b421717a2650d06f
  | 7, 52 => 0x316be97ca06036be0b31c810cbdc0400c0244600d9e758a0597b01a0c40497a81221a0457a120024068fbaf3
  | 7, 53 => 0x60a1118203a6062f5812d96022f40d30016cbfc4d0d20105597f0082ae0205e8625e2bf52cafc5f6ad4ac8d0
  | 7, 54 => 0x10c280430917a06c2b05b17a8905e9220e06e5840102c62ec0d3074b64444891e486b254803d21ec04af306
  | 7, 55 => 0x18c40dcae001048837a02024020e401b010b9d2289b066c3d8730d36e6840da5606606c4385553a00d8630b
  | 7, 56 => 0x15ec24de8e13fc67c1c0c662e9603106262c8690981b62a05819979024c2d8a31307a021892eb010c452da01
  | 7, 57 => 0x63cc74578086380ccaa03a636c698cb1814252c0d1100207748c2691883644daaa0206d8e51e80aa18c0d8dc
  | 7, 58 => 0x36c887a325302c9009093610715458da19806d23a66024c8c0fb22010c854a01b0362099003363e67c1e997
  | 7, 59 => 0x1060206c0f43bacb99681b036020a032c588cac588036542d46383f016ca48f81a036ca10ab273f43ed74326
  | 7, 60 => 0x62ac105f81a194a015300866a524040102eabf03cb346669bd99022662564528b70107280512c1b4cc197879
  | 7, 61 => 0x1061559d91e036021758c71620203400867447c3133929a53837a696709683433766cb50042b948a188c5934
  | 7, 62 => 0x2495cc381b21ecf40016002c42c0183d6783b4f281256a0e8090ec25e778262ab0360683106842ec38c50bf
  | 7, 63 => 0x36cd18313260102c14880968a28049b44686d080918b0de83c5eb410c8d01888f43920699101b67ecf89280c
  | 7, 64 => 0x69c15402b4d496d316383f2bcd2da51cc034d248109b0100492f99426a3d9a429907a021a385532626c62b43
  | 7, 65 => 0x394030898204b64a02aa815a80204ca2707ad41622693ea175a783f1987515b2320243299881b010c18198bd
  | 7, 66 => 0x370511a101a1363b5349b2024931aa8bc6a8b50dc01261cd4da90ff0108d45a8086a25fc629680240689603f
  | 7, 67 => 0x58a0580d1596b4808093590100414e821036bc40d812222d607d35700684cb73566944911a8ed56626cea0c5
  | 7, 68 => 0x52c0f40401b3cc0214c99b0100200901a59c26c378100101a4e900b41a06c320a702029d82b5b2306b832a99
  | 7, 69 => 0x5dc6040801b592068dc2ab098565af8146820b9531c90aab1d5335e226655ae8a8006049ae00802406d851b0
  | 7, 70 => 0xf8d942ab645220491f8c5010d8db101001006957361616d811281a07a0cd278623948183786f0101bc09145
  | 7, 71 => 0x206993791133a0498481a1ac0400409b4d406db38623a2d991aa0d56a9ac0420e03472c858791944756729c
  | 7, 72 => 0x7e3318fad444a189b59da3020206516817e00c7d00863e0b9b526f6d2068418db16206cda81b010b1585b68
  | 7, 73 => 0x85466102
  | 8, 0 => 0x6fadf0d937b6f4de5bc3776ecdd5b40776e814d5e3736e4479a10e26e2dc0063426dedb9222710aadb56bb6c
  | 8, 1 => 0x7107e9c3b861c4dedc2af5024e11293830aae083781b01006cfbb814e206d1fb0e6eae0150b7f528de10837e
  | 8, 2 => 0x34155bc01a4b0e55ca02e17a3c80db935aee49c8b9071e06cb738e47e189c238d066e31c596f6b2e2871389
  | 8, 3 => 0xdedd5d039f0361bdcf0530aa7ddbab731ece740d01a298e7035b9b7024d5cd36d732e0dcc39172ee01b6b96
  | 8, 4 => 0x6b2a2c313aa3fcbb04139b684ea5bd81b750e9dd31f736ae95d23050de0e1d1ba27421550d01b714d7836b7b
  | 8, 5 => 0x72eed5aca546daed0a93b317aa51d90807621bdd83af036d2db1b95024329cc2ec074eb9d6b910aaeb1d5b80
  | 8, 6 => 0x776d65d03bd6f8ef1d43bb020ee9c8bb9034581c536f136ee0ee81274a041ac9f776eed8ca8554409c404359
  | 8, 7 => 0x73e031b6ba174ef19acb8d136f142aa726eef10bf89b020389e18827840fdc88ac4e2869e0bc017ad65dfbbe
  | 8, 8 => 0x796de1a58086f6e65cabca7920213881b104ba1ddb4b7300cdc1b6d778188260621f6f21ac86f78ee95d3b4b
  | 8, 9 => 0x7a2df05136d292e05a138d7a01bc3106272aeb44081070af3de73a9024771d105579ae95333814643b1e6082
  | 8, 10 => 0x730de4378086e4e093593470af61bba3f7ae461cb385700f59d23bb72af55de3d47a6f489a342136068403c5
  | 8, 11 => 0x7c2db5f02af47ef7dc53de0aaedc712e8018f75ee372794f6dca89c46ee11763da098f65c1bb1776dd437b8e
  | 8, 12 => 0x2ae069c60550a6f99acba70dec69b9be57020f5c8be4020f6046a32258f8c0d8087c4e9db7b981dadf00d09b
  | 8, 13 => 0x7edb5f60a70200fc05beb6eafa9bda3d7d2fa1f3b6f4bce09c50161dae317b03d034041a13a02f28c9c29e1
  | 8, 14 => 0x78a4b05e9f774ee8458b910dee053dbf202cca40d3d047e7ddf8975402c49d0bf02aefbdf73ed080f28043df
  | 8, 15 => 0xde2e164b726b2dc9fc055700fddfb01003626dc3934036e45e509b7eae1004138034fd1f9b5647e0f5a138e
  | 8, 16 => 0xde155ca0626eebd40d37c2ea26c29b7b17ae14c00702d88fc082327a6189fdbea7f45d5e4bf9136f80abb7c
  | 8, 17 => 0x70e00e0086514c3b4714002dc26def01b7fe5d4198121f4069ff2c75a8e11f38337c0189fe810074ff09414c
  | 8, 18 => 0x755024082b46dafaa0406f80e8ec313957c062e030b811a06dc2ba180b0107109b7302f5ecb9d8061545ec02
  | 8, 19 => 0x81e6fc0840e0f806d9f3e10def920681047ef4e0640b0aa1bc37b3203455c0605b0de5e5d3808268d220538a
  | 8, 20 => 0x6b2e51c107780c1560b0d0020db801c1575aa5db934274ee560a413697049d53845af0442aba8762e544dc10
  | 8, 21 => 0x70a2e20c8dd704e90e437574aea52c394010cb84d9f7034189c5418034c38fbbbc024f4c15bb778292a0bb33
  | 8, 22 => 0x7d4d65de41d464155dd81a2ff07008391836329193c60aad94fabab7428c1c182e6f2629c104c834db841b77
  | 8, 23 => 0x848e51c103d1a0dd5c289b06604211c2272204819b726964f1b715784206dd4420358131bc8626f107e0f38c
  | 8, 24 => 0x6da0ccc50dd4190a04d8bd19ee39cc03373206e13bca018f81c709b794bb11f8080c50980d83f84a26db68e2
  | 8, 25 => 0x4bb0b4e88a7222e6a0e17585862c1fb82370e5a15a1a308069ec375844189de3655b00ae1515b852ef0cf9de
  | 8, 26 => 0x464ef9a5c327bee1e18816136e45c2b7b6e4e7dc3b977550c0d63c576e0201d0e2278048091956f70be1714c
  | 8, 27 => 0xc406c0db82010de08f40e0deddc710ed6e2ac61a01a778530c580c7430cdde0ca6840f40daec7a603046862
  | 8, 28 => 0x8746b1d382b7630e5d43d37142351930e71c5d48606f742530eeb4b4041bdf83d30aa29a1c43770f0da1abbb
  | 8, 29 => 0x2f3105d38d30348c86536d8800221fbc1106bd5db81b316e0e1f43d73f0f1dba878760adca95b822e586381a
  | 8, 30 => 0x776a121c4436f2b993a06272af096bb956de62db789b8840421598b6f00485d112066e804d89b464961c3bfe
  | 8, 31 => 0x418e9d9739441a4d19a03d70b121f038c0249bd57c47321118060330c4e35c22e70ba1920708d7791140dc44
  | 8, 32 => 0x898fec2ab8e77f12c0d00c13712a00a2a0aa0f624b750dedddb936e4e2ac5cf3c07a6e1c080080dee9462385
  | 8, 33 => 0x6da33ddd9f7654f25cba71514f750844e1dae31cc0ac89aea85c3420de068e9a442aee04ab86f036db9a5af5
  | 8, 34 => 0x218048043595ae6880db778a22b8bc8e276257d1fbdd6f6e0ddeb9614edb8092c47c1140ed055020dc80944f
  | 8, 35 => 0x41b155bb8c58a84082db7c6e4049e50312eaeedddc530668fc7109b1702e1c8b161f5149f037177e06d973a5
  | 8, 36 => 0x703055c73a56b2505d52680a6049ddba08b026dc003d010601bbc575ccba200ba584c0681d0558acd882a89b
  | 8, 37 => 0x66e146fbb1588ec5c2193430e042a9f5034fba2d86f616ea93881a7940681ec5a136e9d183aa0ab1642d38a
  | 8, 38 => 0x488e95de237136405bd8ec0ab11db7ba1684fb40db814c0e95b686f02ce45c2924020ef5d3c5c158eedcbb59
  | 8, 39 => 0x5c06a3345a0ea209bbb7e74e156329758c8dec47c638c4e29c2c618c117c2ac5e07f175be0084e2e81f6ba8
  | 8, 40 => 0x365e4060d67191a63400847eea5f006f754e88fc3aa8ce5100d1340aa06c7698b0200205338c0100401981a
  | 8, 41 => 0x71406c0d0be05602004033010d442a810636e05c6c6d8d80f5068ac794558e5b5d7431ae1a86571af4e353e7
  | 8, 42 => 0x8c8e146b09b81c5051fbaa71a069ef01a8a2e89d1853010dc5f5c5c02c9c50fc718a91c10fc6f0671b8ca975
  | 8, 43 => 0x276d080d3757a4d66270558bcf723a8fb0988fd704748c40c609b718e6e65c2ba46fb1c91e8bf6eae81c2a27
  | 8, 44 => 0x171de1a0336dd1d9d0bca7cb0f4093ca6e21bc0da3f314f713303323c0200dc0e74e0cc1fa744e2fec09062
  | 8, 45 => 0x734de4fbc79750e9dcab4b704e95c513c636ef11f9d36f6e284d8ed71c06a3c1797f6f94fbb726f88941f975
  | 8, 46 => 0x808dc42a8828f8ea84d390714e44fb83d2ea1559f01055e3b5fa01a7289fe3dc7a794e8127882714dc8fc09b
  | 8, 47 => 0x194e803120b0ab041bb81a748d09d089b1da431bb89b3700f5a138114ee800939414ee763eb820f4f2871391
  | 8, 48 => 0x9032000401a7e31fcc586f6c42b1d0c7e68503c4dbf06969e5dfb8e0aa06dd0b908ced09de39f2ac0490238d
  | 8, 49 => 0x80c049f937b812f81d081b71c9782ab427152141e8109081bdbd98b7549c9ca2137a920c0db88701209c2062
  | 8, 50 => 0x1710686286f036d09fa3d05ead91d7c0f1da00dcc01b248dc9b8833024dc44dbab1dae424306f0e0e41bcb85
  | 8, 51 => 0x112221fbb736ad09eab055922e8c584407a041bab1690ee05c136e70a20c19c200dee055ba067448fdacb72
  | 8, 52 => 0xdeeaa078103ca3124481b4e2dc4353a176e0f5c90087210fdc438a098e9d7633e0de0cc5d3381d9039e411e
  | 8, 53 => 0x25606da58ed91c5fc661b521f236463f0868d2db748b0281544d48a70af80a34396b2154093e5680e7dc7435
  | 8, 54 => 0x1e9238a923f0160ce493d36f2db40901074018a488081f6069c200875435a4801b91ece1bab590de0205eba0
  | 8, 55 => 0x718e59d6a4a6f8e61a5bd74e21cc0d36f684f05ba8a2136155a12d72f2e964985572ce85bba970108c81f862
  | 8, 56 => 0x47e2b05401b93229a4c1a10c4c580dc977224088b39f25f25a4ab974d6e200dba0714e5019c947140cd3f810
  | 8, 57 => 0x8f6e40ba81b8c927d1949e872e0615b2e93adb8abaec6550f9d2c9c0368ca4dbe0036e45dfbaa80c389e4c9a
  | 8, 58 => 0x72ee552e8539485d5b9368947040c2152218e9c0dbca9450e81ebbc9432808f0551dad09c537774ac586e377
  | 8, 59 => 0x3eefc1190a76bcdec29b6d6b2f244b3f0066114314a794cec40900c0181561f1571702580d81b708195d54a5
  | 8, 60 => 0x5d700d664396f6155bac9c6f63b476c4d2dc069c500883e3e9dbb956e20f52fb7774ebb1d0ba87125ecb4ba7
  | 8, 61 => 0x7b2a8310fa7bee61c2b4b952ddc7103d07a26c0db8e684df1d24a8420dedcdb6f0662e01e8556847ddc601b
  | 8, 62 => 0x70204a57ba995c72c9c36e7e0e043937977cd2e3238a95a5fd1f81a6b30c1a401b7312702a81b9588f5dbcab
  | 8, 63 => 0x10068093f42f65104d8103c23302a86f6f72c1f28d0074e9cbaa6a4d0bc82abde136961b93a14760224f3c6
  | 8, 64 => 0x808eedf00f48207ddc22c98951bda13de7943b9cc11872c0e839342730e31fd883710dee3203d79ab1db6be0
  | 8, 65 => 0x24049e53966eed08bab9518ce1448bed47e1bd193e0036db5be4060672c9f814f1c4031d0833104049bacb1
  | 8, 66 => 0xdf2ccff3724be6453d2ff010e81cc37b066e300d97584c0fc0d979778e840801b6f61bdfe1325a4bbe15bd7
  | 8, 67 => 0x36f95cd89b7c0dd605beb62cd2c6380c742e617ab757c000db6808034389193aa2681bc0b3a00365d65a06f
  | 8, 68 => 0x74ef08db0330105b83781b17ae45b69f50669a43128b7428ec5301b6dc1bcdaa5846ed65e537196adf5c03e0
  | 8, 69 => 0x1a6069c0b856fa26daca100def29c6055418d940d81a0661bdbd8120ac049c60125ead64d081a0decd037833
  | 8, 70 => 0x54d2a419b752f21bdc5382970e79388ac96ee5cbcba173e3b1f038a4640cdc10126de8fccfcb6108dc51f855
  | 8, 71 => 0x24e79cf86279e06c71010036e941701b7104d1cbb6f0de834d80780112e5bdbaa62a0f5a106f684f51d381b
  | 8, 72 => 0x6dafa9e5a08136e081e8b16841bd48010826ded3a3b747ea09ebb751d8e60768120349a1b74bc034e2a5dcba
  | 8, 73 => 0x35080083ad9501893fc0e05c43a5f03197a1561a3ab1588fc0d18a7aa7783101b96f114080080de2f611b8a
  | 8, 74 => 0x982f494993a0df300080822f68605e9223171508cb8a0340f506cbf2b606c083c5732189c8b6f796810e2422
  | 8, 75 => 0x6dae282bbb187229c37a6f98c2982ab82036e9da14c56841540dcc407ae7a61b6d3df3084d97913700556883
  | 8, 76 => 0x7141885ebfb6170e66637b73062d38b839963b5c601a15932a05cc00101bd1fbaa993321be055720d9663a32
  | 8, 77 => 0x6b2155acba899c510d78ed134dd4093b1036e7e0a9751360682986f73a020c88966f2ec437ccd0241540834b
  | 8, 78 => 0x71a48d6c3428386bc37b8b70a5d6683621bae91cb808748e28378bf0108fc1e8963d2f2a678d02a4db51ba32
  | 8, 79 => 0x22221c2a8550101566b3916b21be6acd46f8d666983d9a4cb9be3c5136ad5ef3852eadf668bb7034d95f0096
  | 8, 80 => 0x962721de4d76e4dddc08836304740606f97eadc0dbca7a0dddd50ed2a80200801b7045280414c036dc81fba1
  | 8, 81 => 0x34ce00db9649656e6c4a0742d09b6bd00361bdc423c0351880d4c36dedc9c540e07ade41f85d7040cc6503f
  | 8, 82 => 0x77ae942a89c5d707e6d01a76206dc3ad7710d080dc0e036e21acb8a75b1621d4c00213641d3a96e43681f857
  | 8, 83 => 0x1026e6eb959b8999ca38a7065c8043ed74e26c4db6f7f0e81d0979718eedc381202536c0431601026c4db6f
  | 8, 84 => 0x136e7dc83c568538476b98136e5c0dce09bef28044de0668fdc519f754f940936e722785f0b8a47e0400db72
  | 8, 85 => 0x1041bdd0b9f3b538db90121da06839cc0024999be42872cef1bf055785388c8bed6e8eec2a8ac70319cbcba8
  | 8, 86 => 0x631399ac81271406c170cc74e0f40410d96503837ce5034bac2605376f0e4650550360cdba95b75e0ba72466
  | 8, 87 => 0x48c1567423c03626c37b7781d38c0806f2a4e8273b857c489cbd8ac136aac9a1d188a0422a3b11e826c3136e
  | 8, 88 => 0x17ae842acec010bb1f3bd00dedbc7681b72a0f5c60330241bdc0ceb6f93a9a11790aaa51efbfc5cc78e74c8e
  | 8, 89 => 0x388dedc8b8a010f4c3f3bb036d21ba8339973bcc5ba87bc26c299017773b80dbb19db2dc0dba8136fd9b93c9
  | 8, 90 => 0x6e414c0d83f2b60200d0e23160fc0dbaa72ce584d95b9869a8a606f316021d0b8a0dedd5f00109e0ef40423f
  | 8, 91 => 0xde5d4bcb3835f0880d99f26abd437bbc84681da5b42024e206f83a3160f41fcf17548fd1038507e72c76b76
  | 8, 92 => 0x47f3d84dbe06bcf70c5b42742d0891bde710e09c2a327209c4064f50f33d0bab97396f01b94f39e4dc992a71
  | 8, 93 => 0x2444839b487230e4bfcf82ece6053cc970a4642ab8c0de0427bbe00df150ee3777281bde28ff12cdc89a01b
  | 8, 94 => 0x2b8e15ba3ca714dd419cfb2d01880db90067271d206219421dc501a71426e7d4227c0f801d38574f0427c812
  | 8, 95 => 0x20e44413b17f0dec0406f9aa56de08bd136dca288fb2eb039191810100212292c5d00488ccfc07f2c23301b
  | 8, 96 => 0x2f2d641f81b0dee7dc5398754e8975012762e7debbb18bc23c760080673000dba1754048093590253f5bd8e2
  | 8, 97 => 0x88afb4043421d8e45c1372034f280909b8a8068baa696160227f8657313f8084c472a0f44b3b11d89bc0d003
  | 8, 98 => 0x18ae880d3d5a02f800da71222721d3812714ea14c862a00ea056387742e820e1fe036f81a13f28228fc3e03d
  | 8, 99 => 0x8ca8c83121d6f27448f503034d643bb8a05626c0d01a311151a145b720f141e8b62b2021fb03d873409b68a7
  | 8, 100 => 0x1026cbc8127440e80d3a862cd200d03f10462e0ac5871453037a84714490bcb160368fcabd0403406a2f096
  | 8, 101 => 0x2a629cb81b1da3f4b45050a61be142180fc26c09033036dede83aa4e20cca62150370ddd386f12ce80e501b
  | 8, 102 => 0x367d4564280200fe834560240411038c7d6021ffba114cd09b93421350f5c500841a62c0415b0aabe4bc81a
  | 8, 103 => 0x715359c28967770041e93b45d4200436d6263140d36d0243b01e81b6db29ce250762a1bc77b960108fdf6b75
  | 8, 104 => 0x316e42853eb2b68343789b47e0f6848826e406deb80878b0a1c280807ed09e2a3f3428c80199e6b20c48889b
  | 8, 105 => 0xde244378087ca9997450ca163b5190086ded09d081b01048c312946901bc19b757da06c37be06840204d812
  | 8, 106 => 0x7ef25f290b87a26c37a068032384db6d0348fe860823166ba11b72984dbc37aeb70b0c41fa0d137435b901b
  | 8, 107 => 0x67cf091f81a010e909603f0c40200d372105300080f203606a03012a1eb1dc550e4640480d81b8c48c8044c0
  | 8, 108 => 0x10928314c0010e8401c1517e26c4d0557cae160fbad62c2c4094226ea14e6038a7aead42a8080100204b40e
  | 9, 0 => 0x7db4482a8330de1bc3105596418837855136dddfa5117e0155f0ba77300cc083f09628fe88033794e61cbb6f
  | 9, 1 => 0x560404d86f720189ac8030aa26df5b9fa2a0ce8a06f7361bdc703373e26dd58620ab44da5b911c4ddc1989b
  | 9, 2 => 0x6fa1bdc45167ae26df806f020fc019bd3021160310120200f44d89b0de155eba3f7821bdd0810066edc37810
  | 9, 3 => 0x964e344d810020f81be8336e4189c1055a24ef1a4371020eadc086f13745c2abbd066e283783369626dd238c
  | 9, 4 => 0x8a911c19bf00aae61a14376da26c19d180663b4080557101541e89b75026c37b875d81540dbaa066188083f4
  | 9, 5 => 0x7cee05fa51095038a2f01067c26c0809b3ef4501d3a11941568a89b0def95c6055744e90379798be26d76055
  | 9, 6 => 0x734041d08108b101c2ac54714edda58101368c82aaeca320cc0906f0de56c37b6d7e1445c50336e4e2819855
  | 9, 7 => 0x660cc4db815aee84198336f6e5c084a84e31282a810a2a26dcd89b7e01bc310330de0cdde06f0660f41f83d
  | 9, 8 => 0x7f4444dcb106746db91f77bc04a8d8331361bc2ab997200f5de3a70aa1542ad1a0a6e29c83e00660cdd53b7
  | 9, 9 => 0x241bc19810020df40806f6f20f44dd157c0d2c378e26fad0a8c0100201bd3889b0208fc0d0550c41bdf6855
  | 9, 10 => 0x73eea0310bd0c5441cc06207ae61f8387714e85d209b0df4768e38a0df0e80d86f034189cc01003626c2abbc
  | 9, 11 => 0xc41bc0dbc5748e88198100def9c378338a826c1e86f0aa0f4768086e6e7837b960c4f25d536d80e0cc0d2f5
  | 9, 12 => 0x80ef828980306626c19b727ca1568c05547e389ca062a3ce39c545e8440cc19810a20048379750aa26c0d06f
  | 9, 13 => 0xaa1bc1e89b066dee00b730c40cdb7342a361880451f6ea26c4dcc06f2e901989ba360cc31033020e142a83d
  | 9, 14 => 0xa2d44dc806f4e206c19855020e8a1a3c5a394482a8626de1bc378108c40204dbaa07af5e58be56f015688808
  | 9, 15 => 0xde8fdc64d671c0f5d503d0201bc4dd1a0df08c084c0a3c0ce8b06f6e6069bc81a776154313788bc0cc19b42
  | 9, 16 => 0x10e7c3137b1d80228ed21a2a0cc37b9975626c3789b066049b73eaa22f244d89b47e1bdd3d20036ea837833
  | 9, 17 => 0x69618871055710fb419d230de0f44dba01360ce9100c0662084dc150df46c0809b12ce50085167e8e39a1342
  | 9, 18 => 0x9b01108a6009b7140228f50c0240f419810736155f283d066e201989b0c40cd1fc0e0de14c3786f
  | 10, 0 => 0x331360cc310331361bc2a89b0660cc2a855
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 8 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 5 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 7 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 9 => checkCutEntry dom_105 roots_105 5 s ws hint
  | 10 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 11 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 12 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 13 => checkCutEntry dom_121 roots_121 8 s ws hint
  | 14 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 15 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 16 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 17 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 18 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 19 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 20 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 21 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 22 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 162 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 162 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1029 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1029 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1241 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1232 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1241 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 (range_split z8_352 z8_368))) (range_split (range_split z8_384 z8_400) (range_split z8_416 (range_split z8_432 z8_448)))) (range_split (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))) (range_split (range_split z8_544 z8_560) (range_split z8_576 (range_split z8_592 z8_608)))))) (range_split (range_split (range_split (range_split (range_split z8_624 z8_640) (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752)))) (range_split (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832))) (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))))) (range_split (range_split (range_split (range_split z8_928 z8_944) (range_split z8_960 (range_split z8_976 z8_992))) (range_split (range_split z8_1008 z8_1024) (range_split z8_1040 (range_split z8_1056 z8_1072)))) (range_split (range_split (range_split z8_1088 z8_1104) (range_split z8_1120 (range_split z8_1136 z8_1152))) (range_split (range_split z8_1168 z8_1184) (range_split z8_1200 (range_split z8_1216 z8_1232)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 144 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_144 : ∀ i, 144 ≤ i → i < 160 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_160 : ∀ i, 160 ≤ i → i < 176 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_176 : ∀ i, 176 ≤ i → i < 192 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_192 : ∀ i, 192 ≤ i → i < 208 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_208 : ∀ i, 208 ≤ i → i < 224 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_224 : ∀ i, 224 ≤ i → i < 240 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_240 : ∀ i, 240 ≤ i → i < 256 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_256 : ∀ i, 256 ≤ i → i < 264 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 256 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 264 → Z 9 i = true := (range_split (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48)) (range_split (range_split z9_64 z9_80) (range_split z9_96 z9_112))) (range_split (range_split (range_split z9_128 z9_144) (range_split z9_160 z9_176)) (range_split (range_split z9_192 z9_208) (range_split z9_224 (range_split z9_240 z9_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_16 : ∀ i, 16 ≤ i → i < 19 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 3 16 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 19 → Z 10 i = true := (range_split z10_0 z10_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282365574059698968440181068513935360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_112919__k12_aux

theorem PEqualNP.Outside.V_meta_112919__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059698968440181068513935360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059698968440181068513935360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112919__k12_aux.upper, PEqualNP.Outside.V_meta_112919__k12_aux.lower⟩
