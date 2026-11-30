import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112295__k12_aux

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

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_84 : Nat := 0x1100110000000000110011
def goal_84 : Nat := 0xfffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000
def roots_84 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_88 : Nat := 0x10101010000000001010101
def goal_88 : Nat := 0xffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000
def roots_88 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_100 : Nat := 0x11000000110000001100000011
def goal_100 : Nat := 0xfffffffff0f0f0f0f0f0f0f000000000fffffffff0f0f0f0f0f0f0f000000000
def roots_100 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_104 : Nat := 0x101000001010000010100000101
def goal_104 : Nat := 0xffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000
def roots_104 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0fff00000fffffff0fff00000fffffff0fff00000fffffff0fff00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffffffff0f0fffff0f0f0f00000fffffffffffff0f0fffff0f0f0f00000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_92 : Nat := 0x111111110000000011111111
def goal_92 : Nat := 0xfffffff0fffffff0fff00000fff00000fffffff0fffffff0fff00000fff00000
def roots_92 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffffff0fff0fff0fff000000000fffffffffff0fff0fff0fff000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffffff00ff000000ffffffffffffff00ffffff00ff000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfff08000fff08000fff08000fff08000fff08000fff08000fff08000fff08000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffffff0fffffff0fff00000fffffffffffffff0fffffff0fff00000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfff0fff080008000fff0fff080008000fff0fff080008000fff0fff080008000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xfff0fff0fff0fff08000800080008000fff0fff0fff0fff08000800080008000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffff0fff08000fffffff0fff08000fffffff0fff08000fffffff0fff08000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffffff0fffffff0fff08000fff08000fffffff0fffffff0fff08000fff08000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffff0fff0fff0fff080008000fffffffffff0fff0fff0fff080008000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffff0fffffff0fff08000fffffffffffffff0fffffff0fff08000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_52
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (16, 20), (16, 48), (32, 36), (32, 48)]
def r1sG : List Nat := [4, 4, 16, 16, 32, 32]
def r2sG : List Nat := [20, 36, 20, 48, 36, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17609905939476]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4400440000000220000002200010001000100010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_52 == dom_52) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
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

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 4 := S_52.noCircuit

def isoMv_56 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

def isoMv_84 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_84 : Lower dom_84 roots_84 goal_84 4 :=
  lower_iso isoMv_84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

def isoMv_88 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_88 : Lower dom_88 roots_88 goal_88 4 :=
  lower_iso isoMv_88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

def isoMv_100 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_100 : Lower dom_100 roots_100 goal_100 4 :=
  lower_iso isoMv_100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

def isoMv_104 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_104 : Lower dom_104 roots_104 goal_104 4 :=
  lower_iso isoMv_104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

def isoMv_112 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_112 : Lower dom_112 roots_112 goal_112 4 :=
  lower_iso isoMv_112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 16, 20)] (by decide +kernel) (by decide +kernel) low_56

namespace S_116
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (4, 68), (16, 20), (16, 48), (16, 80), (32, 36), (32, 48), (32, 96), (64, 68), (64, 80), (64, 96)]
def r1sG : List Nat := [4, 4, 4, 16, 16, 16, 32, 32, 32, 64, 64, 64]
def r2sG : List Nat := [20, 36, 68, 20, 48, 80, 36, 48, 96, 68, 80, 96]
def mpG : Nat := 0xfff
def pool6G : List Nat := [35202632008740, 17609905939476, 35254171619376, 70437535224912, 70506254705760, 70386197730372]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6d4ccf
  | 4, 0 => 0x23794aa5213c810e1115602909816463
  | 5, 0 => 0xaa8f48d2327780462091eca70883907f
  | 6, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800880080008000800084000400040004000400040004000400002200000022000000220000002200000001100110000000000110011880088008800000088008800880004400440040004000440044004000422002000220020002200200022002110011001100110000000000000000
  | 0, 1 => 0x4400440000000000440044000000022002200220022002200000022000110000001100000011000000110000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0xa18705a19605a98765065404
  | 5, 0, 0 => 0xa86042a86053a86050a6504
  | 6, 0, 0 => 0xa8604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe07007fc7e3f1f81c703fe00
  | 0, 1 => 0x1c0e38038
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf6f24fb4662ddfbbdf6fff24
  | 0, 1 => 0x9d2fbd4b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 3
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d22a671be30883907f
  | 5, 0 => 0xbe28a53439ff89bf2f29fb441aed2ccf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0xe3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_100 roots_100 4 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 3 => checkCutEntry dom_84 roots_84 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_100 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_84 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 7 := S_116.noCircuit

def isoMv_92 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_92 : Lower dom_92 roots_92 goal_92 5 :=
  lower_iso isoMv_92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_108 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_108 : Lower dom_108 roots_108 goal_108 5 :=
  lower_iso isoMv_108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

def isoMv_120 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_120 : Lower dom_120 roots_120 goal_120 7 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (6, 22), (7, 15), (7, 23), (8, 24), (9, 25), (10, 26), (11, 15), (11, 27), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (16, 20), (16, 24), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 16, 16, 17, 17, 18, 18, 19, 19]
def r2sG : List Nat := [20, 21, 22, 15, 23, 24, 25, 26, 15, 27, 28, 15, 29, 15, 30, 20, 24, 21, 25, 22, 26, 23, 27]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [20920971237396, 20938083996696]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x910466a4
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccaaaaaaaaffff0000ff00ff00f0f0f0f088888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5aff000001ff8003e0fe00318
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5affadef55ffa157e8fe02b18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 16, 20)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_79 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_iso isoMv_79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 20), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [20, 36, 21, 37, 22, 38, 15, 23, 39, 24, 40, 25, 41, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 20, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 36, 40, 48, 37, 41, 49, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [38564631155760, 18747718569748, 38530473531432, 38538859979816, 12125013021711, 37443710429476, 20921376056340, 38513293661220, 20946673931288, 20938555926552, 36339905662756, 19851524380948, 19851929265428, 14341217719311, 14324306290703, 14324037851151]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 15
  | 6 => 35
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb86f72d1b54597bfad623ebdac8d7b00a16083dc964678908942a8eb6f6a6a3d6ebff2e44ba17bc32e9f23f52a247d211fdf7e57142451010891d367
  | 6, 0 => 0xcc50e78abe1564d1aa1cad71a97a192b8fe4167e847c0b65847522a478af8ae86ca96ae46855adb567d73bec65e2ad6a60c081b75d322de454d8e4183bcc4b8e34bd92e32c6e01d628bf9ca726fabff02019f95b1e794b881e135a8d1daf03d91c4cec3a1ae55435181674c711c4020c10a22a380bacb27f088c5ef607006879063283a704c03267013252b3
  | 7, 0 => 0xd43a869fbe1564d1bc1d1430b03b1c5fa42346309990e40977cbd18269904ec969742fbe49134c5c3e51fe3b242a74e0154a7685
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffffff8888ffff88880f0f0f0f0f0f0f0fffffffff88008800ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0
  | 0, 1 => 0x77777777ffffff00ffffff00fff0fff0fff0fff08888888888888888777777777777777700000000ffffffffffffccccaaaa8888ffffffff88888888
  | 0, 2 => 0xffffffffcccccccca0a0a0a0a0a0a0a0ffffffffffff000000ff00ff00ff00ffffffccccffff88888080808080808080ffffffffffff8888cccc8888cccc8888
  | 0, 3 => 0x33333333c0c0c0c0c0c0c0c0ffffccccffffccccffffffffff00ff00ccccccccccccccccaaaaaaaaaaaaaaaaffffffffaaaaaaaacc00cc00cc00cc00
  | 0, 4 => 0xffffffffffffaaaaffffaaaaffffaaaaffffa0a0ffffa0a05555555555555555ffffaa00ffffaa003333333333333333aa00aa00aa00aa00aaaa8888aaaa8888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x543081012600308c15450034c2040500304048750110c2040500204040a500100c1ca500304c147500308100f50ce08d00c60020402ca500324204050080c1007500318204550040c20405
  | 6, 0, 0 => 0x374204081800dd080694600308101a7d8008101e68a600204068c29805c3081685600305b6851d8074204068a60000c2040414054308100c654308101b59c070308100c670308d01b69c064308101860000c100c1d405c30810166
  | 6, 0, 1 => 0xc608101409c308101b60190dd08101800c608100c600398204031800e508101b600374204091950c204061a70000c204049400c26da15460038c20406d800c608101b60020406a229800406da1ca60020406e129800030813055
  | 6, 0, 2 => 0xc234100c60000c2040314000308100b5
  | 7, 0, 0 => 0xc205b68560000c204031550c20406da70030406da1d833820406da700308101e698308d0406da700308101b69800c20406cc60039820406d800c20406e460e608101b69c00c204061a6
  | 8, 0, 0 => 0xc20406da6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fffffff803ffc0381c0ffffff00ff803ffc000038000fff0000000000003ffc000000000000ffff800000003fc01ff
  | 0, 1 => 0x1ffff1f8fc003ffffffe00000000fffffff8038000381c01ff1ffff1f8fc003ffffffffffc0e3800e0703fff8000381c0
  | 0, 2 => 0xffffc0e0f87c00000007001ccffffff0000003fffffc0001fffc0fff00e07000000000001c0ffffff00e0703803f000381c0
  | 0, 3 => 0x3f1f0783c0000038001f0fc0fffe0f87c3ffc003fffe00fc0fc0e0f87c38e38e07399ccfffe381ce673000000383e000
  | 0, 4 => 0xffffff1ce67338e3ffc7399cc000fff1c0073071c71f8c6633000fff1ce60000fc0fc7c1e0f0000001ce60038038e00381c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db000b6b55abc93ffdb7abd5db6db600df803fff492dbd56afff92492954aa493ffd252a95492492ffff900924927fc81ff
  | 0, 1 => 0xdb490a8576dbffffffed56db6dbfffffff8038009381c01ff1ffdb1f8fc001b6db5aad5fe4f3cacf2793fffc92dbd5ea
  | 0, 2 => 0xffffe4f6fd7e8820820f081ccffffffdbdfefedb6db40001bffe4fffedfafd48008009081c0fffffffffffffc03f0193a1d0
  | 0, 3 => 0x1b09028149009039081f0fe4fffedfafd7fff6dbffff6afc0fc0e4f87c38e38e0f399ccffff3cbef77b920120393e040
  | 0, 4 => 0xfffffffffffffcf3ffdf7bbddb2cfff7d6af7471c71f0c6633d34fff7deeb540fc0fc6c1e0f4104103ce61038838e0b389c4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 4 => 1
  | 5 => 35
  | 6 => 60
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x80b73554
  | 5, 0 => 0xd3e9e843d08ce540be1564d1aa1cad71a97a192ba4445f8f879591027272ea7c6cea03e465e2ad6a650ed3f2639fa95b5ffa50725db727454a8e191f45bcb0ae36839604336fc08928bf9ca719fc11da180afcfb14c6e54714be35e611f88d4611c4020c0eaf9e020dea4c8d0b5069db09343956053b3f1b04c03267034c277903230c58015eb19e011278da
  | 6, 0 => 0xd43a869fb0b62913b03b1c5facd99b969990e4098c0b847c8517b6ea81704e2675cd0a457316fbd66e85e98a6e52937b6dee3cc76ddc1e196b03d22569904ec969742fbe64da14d45e8da989557b785e53a5b30e49134c5c47a4f90747210f8943cfd02241420d9740ddb6e33f39563c3efea07a3e51fe3b3d7b1e3a3a842e2238d4e1af36252ae830fc503b2f5de1ce2616df2125b2886d23a42b1a21fbdc2d21f40ce01c4478291b8debae1b0fe5d81acafc5218c0d66d17802805154a7685152e577a149e7b5a1295c3281141785710ea986709213d8506d97359063f5ebf05ddc317043b1bdf03d6c52b0295a90b
  | 7, 0 => 0xc68acfd0ba47a1388f8b65ae8302b3d64e31041e44efaef6448b58423d084ce73ba45360196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x610408000080003000060000c0001c01040000200002008200000000060000e008200000000020000c00000000180208104080001c0104000020000c0000401028020400006008100003
  | 5, 1 => 0x40102
  | 6, 0 => 0x20000c00010000300006000100001800040000200004000180003000000000e0082000000000700408000100003000060000c000000003000020000c0001800000000200000000000003
  | 6, 1 => 0x100002000060000c0001800010000200008000000003000070040a008100002000060000c00008000300006000080001c0102000020000c000180001
  | 7, 0 => 0x600000000180004000060000c0000000010000600008000100002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_95 : Lower dom_95 roots_95 goal_95 9 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def isoMv_111 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_111 : Lower dom_111 roots_111 goal_111 9 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (4, 68), (5, 21), (5, 37), (5, 69), (6, 22), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 24), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 26), (10, 42), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 15), (13, 29), (13, 45), (13, 77), (14, 15), (14, 30), (14, 46), (14, 78), (16, 20), (16, 24), (16, 48), (16, 80), (17, 21), (17, 25), (17, 49), (17, 81), (18, 22), (18, 26), (18, 50), (18, 82), (19, 23), (19, 27), (19, 51), (19, 83), (32, 36), (32, 40), (32, 48), (32, 96), (33, 37), (33, 41), (33, 49), (33, 97), (34, 38), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (64, 68), (64, 72), (64, 80), (64, 96), (65, 69), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99)]
def r1sG : List Nat := [4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 16, 16, 16, 16, 17, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 19, 32, 32, 32, 32, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 64, 64, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67]
def r2sG : List Nat := [20, 36, 68, 21, 37, 69, 22, 38, 70, 15, 23, 39, 71, 24, 40, 72, 25, 41, 73, 26, 42, 74, 15, 27, 43, 75, 28, 44, 76, 15, 29, 45, 77, 15, 30, 46, 78, 20, 24, 48, 80, 21, 25, 49, 81, 22, 26, 50, 82, 23, 27, 51, 83, 36, 40, 48, 96, 37, 41, 49, 97, 38, 42, 50, 98, 39, 43, 51, 99, 68, 72, 80, 96, 69, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99]
def mpG : Nat := 0x1fffffffffffffffffffff
def pool6G : List Nat := [20938555926552, 71524279848772, 36339838291752, 73817926938720, 12125013219087, 37443710429476, 73727527044168, 20921915032596, 38564630307888, 73749072713808, 38531281995816, 73697937335364, 19851457271064, 20951036008468, 73714847717448, 38513293661220, 12125282509839, 36339903834660, 12125821486095, 38565641736240, 71610111764064, 73749476946000, 20947149005844, 20950968898608, 38538927089760, 38530473531432, 73697667847236, 38539871929380, 19851929199636, 37443643319592, 38543154947120, 73715117205576, 38543154947168, 71541392349008, 73723299186768, 20939095951384, 20947684837400, 38564698527792, 15441536762895, 20947685885976, 20946741041232, 73723703994440, 38538927089712, 14324037851151, 20947149006872, 73727527044192, 72628082526532, 38539870881832, 38539065562148, 14324306290703, 15441537811471, 73697934189636, 73723435553860, 20946741041200, 20921379203092, 20938559071256, 38513295758372, 18747651198744, 36357018162992, 38539065563176, 20939095950360, 38514101078052, 73727527044176, 20921916082196, 73817792194656, 14341219816463, 15423551576079, 73723299186784, 38513293661199, 38531280946216, 72713918293344, 20938083996752, 20921375469588, 14341489304591, 20921915032591, 73714847717391, 20939094902799, 20921376056335, 73697937335311, 73697937335368, 73715117205519, 38514102125583, 14341217719311, 20921916081172, 38513293662244, 73697667854404, 73715117207624, 20921379202068, 73715114058820, 73715114059848, 38514102125608, 73723232076872, 20946741041172, 37460824626480, 14342025135119, 38530473531407, 38564631352368, 73697667847183, 15441000932367, 20938555926543, 20947685884948, 20921379205140, 20939095953432, 20921915033620, 73697937338436, 73714847723592, 38531281995791, 14324845266959, 20921915032600, 20938559072280, 38530475628584, 73697665750084, 38513293661224, 73697667848260, 20921916084244, 20938559074328, 73697667847240, 20921376057364]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 225
  | 7 => 872
  | 8 => 695
  | 9 => 134
  | 10 => 16
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x41c4bc283ace01193990e48c32b939b6298718141ab2fe1b04ddda99
  | 6, 0 => 0x1857cdfb184056a01786ace71754479316e969ef16bcf931157eaf6c1522317e14b3a41a1469f3fe13ce106313a11ed312c45f98128f765f11f4b6a31177d675113c2b72110338b710eaa166107e49db0fd7ae8c0f883fd30f5269060edc20100ecf9f6a0ecf97720d7a22a80c624f190c4eb7a80c0310c40b63ac720b4aa16d0b450c370acde8cb0a44fe0d0a381c400a1eb5ce0a0864220994af2a09544264094b2b8608f63c3008c46bdf07a1399507571faf073e838f073cd0fe05bb710e058f83180523799b050e820d03e0974a03b5153a02d5d46502d5a17c02ba425d02505f2b023ddbd30236366301b9446401163a2a00ec1d0e0077237100519260
  | 6, 1 => 0x3cdb8da03a2d6e023996084438ce8def38b649bb383236c93809fe5f36fc41a73687aad935e1f3b5358217273508f816337a54c932ac4956328c59543204963730d0c871307ea9b7301ee4b32f520a3d2f30f1d42edb40922e458e522cb69c942c77fb212b8835fb2b82aa7e2b11592d2abe19eb286f2f6727629fc4269dbff725e3d093230385da22f9445622ce23ac2225ef6821971cf320fdd0781fd6bb5b1fcb39f31fb1b58f1f7e8f321f55f7831f430c991f3040721f2c61081f0e8c991ee2c6841ed22f201d1926931cb0d6b71c819aef1c4f5a371b49cc661a717d381a6721ac1a25125319fe5a9c19890601195c3d28192331e118acfaf918792057
  | 6, 2 => 0x715dad676f3b057c6e3669426dea8e246d3df2276c93dc206bfe72f36abf40846a53e35d699c21ad6717c223666596e26626608b65340231651d31396509d214647df5db62819e2b62681b0a620e1fe060ec09795ddb3f755da14b585d4246635b5474ab5a983cfc5a53308a59756a6257e62d03568aa110562f612e54129fb753bb5fe45279c524526dce76525e2a3f51ea478d514de1a0511f9bf95115406d50a51b19505586ee4f7a71924e8c9e304d027c574b1d0a3e4a989109498070604915f25248d17fdb4883a2d34756bd164737b89b471d332d46c91e0b45aa990c442f0fd843ee883242ef5abf42015e5341b9ee3f409d5fc8405d0ce03e306d59
  | 6, 3 => 0xcdb41ba8c9d0a8eebb701ed4b3a28f40b1a3cd16ab1ddf1fa6844b4ba2acab449df5e6419d3982c69b86104698c8b44c97f0bef7915d1fe390ec623990c419468e49a4cc8c0ae48a891d90ee884a62a0855566897fa2ec7f7e53a65b7c4522fc7b16898f7a8c6d347718cbbc765c22b1761fad177525c3fb737f66dd73667da272522a15
  | 7, 0 => 0x55e60980524fd1a0511248c04fb632a04e591e804d9e3fc04d25ce504cd5fe004997a7d0481d951046d30610462300b0462266c045e90e2045c3dd8044f42d70430576b042adf030403b71d03ec60ac03e981af03c5eff703c098bb037f7fdb037a85150377987b03695b5e033ae1f2032d508b0317fa1d02f4624f02e7af780289c11d028910bc026b7b4d0265877a024f24f20229d7b0020ea867020ca4c501fa305201f962db01b2291e0196b29e018e054a018b556601882957018430a60163f0a90151876a0143cf9a012535e101203b1b010ef7100104a0e500dd874800d61b9600cceb0d00bd0e6f00b80f0700ab627e0083ffca006a12ee0055863c
  | 7, 1 => 0x9f04e9209caa91c09c785e309b50e2109b2f43209ac140b0991cabb098bb96a0988add20979c38e096d22c209687b1a0953c0a30936cdfe090db48809010f6608c3ce3508ae227108a083e9089f9ee50881237a0878ae36086ec672085dd9a1085baade08497707084308f4082aa492082a1c770810018007e2d1ec07d11c1407ce8f8b07ca68dc07bbfe42079e6ba70784151d077de99a077ad9db076e98ea076b1d690755d9d107472c5507451fe30735520d07316f700718735a07168ffd06d1862906cccbe906c77a5b06882d7f06756663064aac130634b823062e57ce062039f106045de605de803605c9b50705b6114b05a2b927058451600579a152
  | 7, 2 => 0xf4957f70f3466040edd02090ecf5c340eb7e78f0e9e912c0e9406ef0e8ef2d20e5d49260e44ab290e277c910e1025f10e02d0a70dd1ab660dcdced10db7ed1a0da38c470d8216820d783c770d75615e0d2fbac70d2ee34c0d10b64c0cfe06590cfc14a50cd478fd0cc5c1f30cc57f290cc38fb50cb452400cb448790cb43fe60cac16390c5dcf720c44e48f0c14deca0c0a462a0bfbbcdb0be23b240bc93eb50bb4e0580ba674150b9b98d20b9552c50b7e8ec40b7bdd890b78daba0b43c4e20b4230260b19d9ff0b003a9b0ae6eabe0ab075370a7aefb70a66fa7a0a58c95e0a4169800a376ab70a2d7a350a260aed0a0a612c0a0802e30a03578f09f40e9a
  | 7, 3 => 0x164ff89815f24dbe15cd556915cd3ce71581403b15783d551568c32f1506b28e150467bc14d790531488cd5314822b88146f6548144f25441448b0701439a0ba1420ee1314182434140a025413d1aba013a863f51388638d1385a73d1383d0bb1379d2e113730b6f1351d1cc134ef472132a17c31329fef21307d8881306ec9612f5eec212d3873512c364dc12b20e8b12a619e1128f765f127d0e3512084f1d11fc72791195203c1184aafa1180d0ce1172e7e81163238d113ef383113ae45c10cc056210b16318109161fd108b9017107207601062cecd104e9538104162b0102d8233102bb336102598e6100299bb0fe025610fc3a2820f79cde30f565e9f
  | 7, 4 => 0x1ce550e91cc076511cbacd071c9dac561c8aa63c1c84131a1c5aae971c4c6e5b1be0271e1bc9f9001b99390a1b66ecbb1b49cc661b39b96b1b2573441aa4786d1a8cff3e1a89cd511a87854d1a305a971a10275219fe61a019e24c6a19b864b919ad56c419a9b3e6199289aa19788bdc195f9221195e40fd19439a4a193eef1018d24e3e18bcf17418b88fe61893314d18276be31817af5218154454180ddb91180a091417ef9d6b17ee566d17e29b8417d8a87417d454bb17c47cd817b34d6517ad0263178bb3211774f1c51755921c174a6511171e41e2170c11661705482716dd23af16c8828d16c490eb16bcf93116b580a316788c881676a66f16664bda
  | 7, 5 => 0x2300d77822f7b46f22c3a17322c0766e22be713422af8c8722ae5f4422a1a7f02296014022901dd222785d5b224ee25b224c7c452244a0d72243aaa02219802d2216e1c321e5615321d6a67321bb49bc21b7718d21b65560219f7cd6219347cc218ed9cf218440222180068221613282214ecaab214d1d99210d26cc20c1e75e207af74c20492cf9203caa8e203457ed2031ea80202fe90e20141d871fdeb8061fdb5fc11fd689d81fcce8fb1f9044361f461c1c1f3f5ea81efd12101eb2e85b1e8e691a1e84df981e7b9cf31e75b88b1e7048b41e4893711e4391341e2e23051e2875cd1e1d8ba11e0969d91dc6c33b1db9d38d1d5fa0a21d3f05351cefd7b1
  | 7, 6 => 0x2bfac1902bc1682e2ae2cfc52ad3927c2a8de1d22a35851a2a3500622a2eea0b2a09766c2a08592a2a035f0f29edafd929decaa929c7f09e29c5931129c2155f299ecad82970b4732944af38293bed8928f9eb0b28cdab7928c6fe2e28b30c962872691d285f03cb284b0a65280dbe6227f0773427ba8be827b1fea427aba23027679400274de403274428fb273b64ec272f38fa270eb83d26df768c26d17c7826c039ca26bd39ad263537c6261d02c62608cddd25ca4d2625bdad402562e71225392d2f251a3c3a24d2c37d248a095124509d072441163a241ebcd2240e67d6240316682381e190237d8834237a490923699d932367cef623607d9f233defa8
  | 7, 7 => 0x36763b823666359035a468c5359485c6354d046c3522a7c8350d3ac134e142c434dae00534d758ee34a02f8d34502358342c0771340cf19433f3051733815a1933688d56335008013332c71d32e7565032b55f6f3249c89b3244f16b323dd13b3216b5cf31fe04cb31f2e29931e3e9ef31e3aeff31d9775f31b857cf31b753963106279630aebc653046743330343d04301c24f22f8849112f6c2f062f50a0ac2f2122ea2f158ba32f0239d42eeb77ff2ee62fe02ee22eaf2ec334cc2eb56e162e86c0c72e71011a2e2e989c2e22b3652dc97f6c2db8db792db4d3212d9466282d405aef2cf93df62cee43b22ce668072c8186dd2c5c186f2c2be6f42bfdf18d
  | 7, 8 => 0x3eb283983e64ba693e19c9103e0386813daa4c973d8f8fb43d7ba7833d759f6d3d27c6053cb5ca8d3cacca423c95cd0d3c8521c53c4fd5613c2a8aa83c079e363c07459a3bff808f3ba27ce13b5f77b73b0713133ac3b1033a7e24c73a6e1a1a3a5d0ae63a2ad7cb3a02c3bf39f3868e39e725c639e230a739ad20a939975e30398338f2397324da3946b9a63942a666392b8de4391f78e039052dbd38e164c538a476e1389787e83894a687388662ec387acfb9385885c9384cabf83833fbe13832494b382bdd1b3824bdfe3812e62638024b813801a63c37d5d4c037c854d03787694e376645db3744c19137023ea236d54f2436c2e3a736a56d1a36843995
  | 7, 9 => 0x49a59f7b495d2506494d9dba4931cdc3488316d44850936d48431f5d4822608d47f0d7f647e1713b478fe322478c6b6c47726aa14756c7a3467c28cb46687579463432d64628713e462136bf45c41cb1454c62bb45093b51449cf5d14418c061440e2a4044034a6a43d63f4343d2772243c2abaf4380c9b943795a5b4376b76c432c37ed430c070443009e3842f0672342e08b2b42738b31426fad60423a03bf41ff797741fb15fb41b4b699415805e44146647a40f7188840d8acd640ca4210406e1e4340656ae5402cf2453fec44873fe1cc553fba30613f9144663f69db5d3f68ddda3f5416c53f38e8653f30bc983f00e44b3efea91c3ee5b2273ed05880
  | 7, 10 => 0x58b6bd60588d1cdc586668a25757ed555752d6c157449db656c2371056b9131956aa438756aa14385673514655ca697254f0bd8d549c08a85494cd2f54351f4b5427e86253fb733b53d46422537130a453487ee85329d0b8514cddfc50f90ae050db5fa7508778e850288e2c4fe5abe74fdb90e44fd5c8364facec814f6d10974f453c5a4f06b3084ed77aa94ec097554ead56a44e9a221b4e8ec5b14e43a0064e2e87ab4e01b1e94deab1de4dc80e474d9783d74d71da264d6fa7014d4e29a14d4c29b94d4789c14d3bae8a4d27acc44d21dcb34d13765c4cf8ddc24ce11ba04c2f5efc4ba653c24ac9aa3a4a274fca4a0eebaf49fe46ee49f7afa949c7b485
  | 7, 11 => 0x6caa5f7e6c08d8106bb1c2926ba9439d6b637e1d6b5c696f6b30088d6afc18146ab305746970a9cf6931395868d085ae689c3af367858e01674477266702281166f423a066eeb06f666f971a65cf368865abae286518921e64faa39f64c068f8645d0a2b6438ea0263cc186d62e60ffc62dcf75e62cfe5d562c38af362939d0462681b0a624b5c0161e6329060d8de8b6090a736607ddaca607afe0e60369c105fcd041e5fbc50145ecb48e55ec30d4a5e2186f75df3b91c5d1e6cd25bed621a5bb2503e5b69dac15b3f39075b3e4aa45b2b066f5afc794b5a4af1355a1fae435a0e47c3599e8d0b596e952f590b88a85909538f58fe2ce158ecabe258e16033
  | 7, 12 => 0x89055fda88ea568a880d937187838e21874878078712f774861b482985d799998577d467850f8c9f84719239841dc5c28372395382d6169381b9e7e181b497398179c42d809339058075ec178043bc8a801959b7801436787f78d6877f4afc4c7e3f81ac7de972907da870257c2782127a9d91d97a75bc147a5d0d66797c50a778b4666a77a1cef1777194f6776131f4773778c977072e0576fb65f776ed8fd37646dec0763db4507572a193756b09987536c18774712b0d7455743473abbdef7306fbb872fcc4b972eb1540726819ce71fb238671bdf3077150a18f70a117266f0c762c6efacab96ebbdae96dfac5da6dd642d76d8d6b506d82e3496d007cbf
  | 7, 13 => 0xfe1c5166ec4bc01dc68e2827c56be532c26c113dbf2ddf7abeb624c1b8607384b131f11eaf04b209acb1e1e6ab926108aa44998daa282456a6b6c3a4a694bc6da5ad4808a58515dda49a1f9aa3ff18a6a377ce0aa2912c7da09bbb739dcbc69c9d3982c69bde07429b0e5ef09a5921db9948d7f996a19e809537801e94dccca3940ea30093ede32f9234017b90cbe9c88f25d9be8d5831068c394c8689fdb06e
  | 8, 0 => 0x715c55d0715411007123fa406e4e71c0681cf710681929a064d355e0645d30a062182470617843905fff4af05f60d8505f0612105e6d01005e0f69f05d6871105cd0c7905baca0605a2db0b0599db13057162e8052028fc0509310f04fc4ce604f632b004e02bd404cf7e76049e409404841417047956e3043661530430e60a037b4cd503688d6502f9c64302a78e88029c5872029be8b602553d4c024cbe57023dde9a02337f46022ee106022df53001fcb17901f4609401efe9cd01d3834701c0909e015a22bb0152a732014ad048012102db00fce6ac00fba37f00ec8b3300e7463600abc85600a9b432009b586d0077fe40005edeb80024c47f001129ac
  | 8, 1 => 0xd361b4a0d310b490d302e450d08c4380cf9ad0b0cf1af510cea597a0ce28cde0c8712ea0c7544410c5c95930c495abd0c38dc840c30d7e00c25eded0c10d0b50c0eec360c0e7c7e0c0d30870befe3130bc6899d0b9041100b8a50a60b68b60c0b2abbb60b25606c0b03acfb0ace13880ac3c2f00abe54c90aa5ddb90a9a37150a973e6b0a8a9ccb0a7efb4e0a708a310a3b35350a3169f209af827c09ab125209a425df099de71f098753b5096f8b0a093c8310091edf72091c589008f9a1e308eba10608cbec6308c0e62f089a90f1088a7777087bcc41084c6959083cf471082ceebc0821da9d07e608db07d43d1807af0c0b07637b09074491e0073c2e47
  | 8, 2 => 0x1414f1311407855c13fc2c5113e2c21c13c4181f13b9c5ac13a6be13134c178f134b066a133976fa1333ac36132e4b4d132087721306c08012dca20312c66c7612bc64e512b61a1312881e7e12757444125e64191258e74f12365c3b1212a1f61207a70c11f6d4c911925abc1181a7f2117344df116795581103d71e1101aadf10e83dec10c61fff10b3665610a1ffd6109bab8d10825809107ee145106f59aa106e64c91066cc861064ceab0ff491300fc36dc60f9c8acf0f90e2150f4c232e0f1125f50eadb0dc0e8dba300e5da48e0e5b9b570e150fb00e04d67c0df241750de9edad0dc590c80dc23cc90dbace4d0d9a904f0d8714960d7faa660d7c32a8
  | 8, 3 => 0x1bf0ceec1b5f839e1b3b5ae71b21a55c1af1173e1aeaab491ae5f0fe1a99a8c11a8faf721a39bae119a7c30b19a3a3f719a005c81975985d193f4ae4193264b5192b9da3191b9f8b18d6351a18d6110818b203f1187aa23a186c319a1861f38c185a936f18498f5618357459180bc5211809d75217d42e0b17bf934f17ac0ee3179cca2717991e61178cead5174d7911171f355b1712adf816e98c3d16e7374416cbc81716b91bbf1696f9fd169659c31695c192166a87741660bc311651f184161e6219161bbaa415baec59159b5519159a4f2c1591710e1562840b155fddf514f23e0714eab87f14c2488b14aa3e92148ced4a14880ee21477876a145910c4
  | 8, 4 => 0x259e8626258db6d225796218255fcaf0254439f4250909c124ed5e0124bbb5d324ae439324468d18241a47dc23e27c1623daaaca23c4164c23a4888e239e6b4b237f44d62376c8752330b7e82310597122ba3ec222b87eed228fbdaf227452d522493bd9223ef55a21dbb76721ceb8382191daa72169cc522140529d213c928e2123624f20be443b205b29aa202ec633201acc35200734c41fe522c41fe3246d1fb81d021fa90f6a1f989a2d1f9366421f84bb8b1f6981191f5a46621f4d682e1f1b09e41f0aba111ef445181ec618a51ec0b9e51e38a7131e2708db1e1a4d711df6e5311db78e311d8eedb51d7e3b121cfaceec1cf31e341c7b14531c1b4f21
  | 8, 5 => 0x327e239e325632be3131f056311700373103b45030bda6f830b0e69b30205bd13010db45300babe22fb52d412f43de7c2f41b4ad2f008b712edc79862ea2529b2e9bfd2d2e99020d2e44e5cd2d6d0ff02d6c142e2d33f52d2cb0f75e2c5d904e2bea9bd32bdafad82bd6007f2bba257a2b7a8e1e2b255e482b193c6f2b0cc4af2afb91772af18fcf2aee41bd2ab7d9212a994cca2a6efb352a6c56e02a3deb262a02ed9129d6b46329cfa81d297bb685295335962901201628f20b2728cc5b9a2888e27428538302283ccd23282935fc27daf619279e83ee277a185c275e02f4270f125c26fd19a02686edaf266632432634f4c4261dbf1b25cc7d7025c95478
  | 8, 6 => 0x3c9096193c6067703c27ac833c24b81e3c1976d83bc54a583bad94c13bac22e33baa6ba73b657b423b4132bd3b14e4183acb81373ab4eb963a8e26883a53e6de3a3c49a63a06c1783966426b3912ee543900f7a438ce957338c53095389216273887afc3387b266d385aa19c384b30113842163f3839dd6237e0030837ccf38237247716370ed81a36d2fc1136acc581369798e53686a0c83660cfb736535f4e363a718b35fecd0835bbb09b35ac65f43579536634dbcbf634c91a5234b92a0c34b07cb8349acc0b348654ff34814fee345e18153423615233e0fde4338be23d336a32ab3368f4ac32eae60d32dc0e7f32b5b44c329f8347328aac3c328181fc
  | 8, 7 => 0x4a78098a4a21e5c04a20ce7848eb39d44891edbb48471d164831244f47c39e7f47a2d04e476d6eff472c79c2471e300446d55b3946719d71466ebb0545f9341045e7f5f645b1edcd459577ef45840bdb456f8706455909f0453069e9450228bc44f5879f448e9ce844705b8a43236302430ab45442e96ef042611d0e423bc3a44208250f41e155bd41c0192441af860141854283417fc09440bcf13f40b354f7409d18124077b8d4406f19b0401e8c13400a7c663fc37c3e3fafe96d3fab3c513f8c8f403f7bf80a3f4b7d5a3f2c9eac3ec585cf3eac5b143e663c503e5663293e42ce183df663cb3df048173dcf90133d757d083d3fa6333d3f0d3c3ced208a
  | 8, 8 => 0x59f28576591af7ba59131a6058ed0b29587df46f58794b8a58555d50580856495736d34c57258dd656f1972b56cf2e8f56b553855660671655d15a3455b7115055ae512a55a95c47559e62a254c440855485d6e5545fe28b541a4f2f5376a9555333da6a5300966952f4068052cbf5af52b158195247f95852422c8951af33f9516d784f514aed3b511e4df050f2e49350a521fe506528c04ff701b54feaa8ae4fe0e3de4fbb027c4f94ddbc4f315fd74ef849024ecbc9e14e95a8a94e4ad8044e4464c74e3e19f54e3af70c4dffff484dc50b7b4d32f97f4d31655e4cd56d114c7964684b83b91b4b5df5504b5aa97c4b46c0a44b1919a14ae3e16d4aa16710
  | 8, 9 => 0x7d3cec197cea3d227ccb367f7bdc248f7b2f27d97a9ac9937991b5a675617b3c7555acf57328fdbe72dd79e871ea4cba718cdb506fbc8ff26fb9dfd06f0e4a7f6d14a0866b2da1566a26fd1a68e4072a68e0413a68d9138c6869fb9b6759176e66d2cd9166ab5bb866981c916674f27666418a146609cdbe65f629da65c26d14654792bb646632236368eba162b5d12e6236703462152e156204a61d6201d598600436e85ead7d015e97572a5de2fdad5d7a89c35d5161795d36b7295cea680c5cd073865c7a9c315c5c0e495c4ebb1c5c3494e75bde2c915bd775cb5ba21d905b299e9d5b10efef5ac9cbeb5a744f4e5a705b715a51b0685a357b065a332cc0
  | 8, 10 => 0xfc160255de2fe626c8d177dbc5034389c13bc4bdb98ec9afb7656218b0a46ceeabc14e19ab792030ab733573aa7ff31da7c1c2cca62e7c5da33ca2d2a093613b9f01545b9b70da9a9aded1d49a16eac299ce394397ee10ad94c42b24947bf3cf93b5676893a79cad932bd14991e3c20591991a5090ac8c09909417778fe071808fc2e59b8f2f01b68f1653088dd51f808d33527f8c977c688b9c89898b6e03108a27bb618a19383c89ccbaf5884a06e787b60a5b868654cf861532c784efd02382bd95d48130d5018127801181242957810d294c80aa65e07dce8cf5
  | 9, 0 => 0x3158e5f730ba657c2eeb9d9e2ecb0af82dba14ed2d32151f2d137bb42cfa0dc62b57d14a2adb030f29f9383f29ea602029a94a6628e371b928cac30b26c574dd25eb3ab6247054db24582c8423d8dc0a233af72222643afd21da1d3420d44a15206ccf5c1f62a8161d6b14241d29cf891cf51ab41c92f1f71ab0bdc01a69146e17f479d31634e8be15b7a10e155b231b14e4c63813e066d313c22d4213b9b299139e092c139cb6f4126580f811afeca81147512f10cf47f71023c85f0f4b63b70ea2ab780ca807f80ca67d530b66869a0b0c56a20b006cfe0ade4b3c0a6e173a05133d1404e2615e04da411702dfb56302c61e3b018e46f80085bda400672439
  | 9, 1 => 0x8379858d7dbe67387b6994847b4f81ea7718055975ae762f739aba4d7135a93b6ffad4406ec6e9996d2938e665a3f96a6597e38462d1c5196256236e60de9ed75fe8db155e8c5ad65e10b92b5dcd6a3b5c851c6a5c5e68305a10bfd658e90c7558afec95546fb41b53945c0352da947052307e3351b2884750ee793f4fd860234ef8d9b44d2c78994b9d19a84b846afa4a09aeb2497468f247af64b847aa8650476eb6fa4729fcca454ab35b43b590c340bb7374401c24793fa2db913d6725923c47a3c83c151f9339a40a0838b9dc403842a06a382406ff379bce5135ca05f635becfe03577b4ba351f28e734a6bbf3348ca959346d47b6330faf9232d3b478
  | 9, 2 => 0xe227e5b4c4c3a943c21e08d8b865ba70ae3c991b903a07b5
  | 10, 0 => 0xe227e5b4a11191f49983301d63e0daa35e7a48b83dd5d1c12efa42272a92cbe41acd78dd158a5a4a14675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff8080ffffffffffff8080ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff7777ffff7777ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000777700007777
  | 0, 1 => 0xffffffffffff8888ffffffffffff8888ffffffffff00ff00ffffffffff00ff00ffffffffffffffff0000000000000000ffffffffffff0000ffffffffffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffff8888ffff8888fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffff00ff00ff00ff00
  | 0, 2 => 0x88888888888888888888888888888888ffffffffffffaaaaffffffffffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ffff0000000000000000000077ff77ff77ff77ffffffffffffff8800ffffffffffff8800ffffffffffffffffffffffff80808080ffffffffffffffffffff8080ffff8080
  | 0, 3 => 0x7777ffffff00ffffff00ffffff00ffffff00ffffffff00000000ffffffff33333333aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000033333333ffffffffffffffffffffffff880088000000ffff0000ffff0000ffff0000ffffffffffffffffff00ffffffffffffff00
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff8888888888888888000055550000777700005555000077770000000000000000ffffffffffffffff00000000000000007f7f7f7f7f7f7f7f000000007f7f7f7f000000007f7f7f7fffffffffffffffffffffffffffffccccff00ff00ff00ff00ff00ff00ff00aa00
  | 0, 5 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffa0a0cccc8080ffffa0a0cccc80807777777777777777777777777777777700000000ffffffff00000000ffffffffffffffffffffffffffffaa00ffffaa00ccccccccccccccccccccccccccccccccffffffffffffc0c0ffffffffffffc0c0ffffffffaa00aa00cccccccc88008800
  | 0, 6 => 0x7f7f00007f7f00007f7f00007f7fffffffffffffffffffff8800ffff8800ffffffffffffffff880088008800880000000000000055550000333300007777ffff8080ffff8080ffff8080ffff8080ffffffff88888888ffffffff888888888888888f8888888f8888888f8888888ffffffffffffff0f0fffffffffffff0f0
  | 0, 7 => 0xff00ff00ff00ff00ff00ff00ff00cc00fffffffffffff0f0ffff8888ffff8080ffffffffffffffffffffffffff00ff0000000000777777770000000077777777fffffff0fffffff0fffffff0fffffff0ffffffffffffffffffffff00ffffff00000077ff000077ff000077ff000077ff00000000000000000000777700007777
  | 0, 8 => 0x3333000077770000333300007777ffff8800ffff8800ffff8800ffff8800fffffffff0f0f0f0fffffffff0f0f0f000000f0f00000f0f00000f0f00000f0fffffffffffffffff8080808080808080000000000000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f08080ffffffffffffffffffffaaaaffffaaaa
  | 0, 9 => 0xffff8888ffff8888ffff8888ffff88880000000077ff77ff0000000077ff77ff00000000000077770000000000007777ffffffffffffffffffffcc00ffffcc00888888888f8f8f8f888888888f8f8f8ffff0fff088808880fff0fff088808880ffffffffffffaaaaffffccccffff888800ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 10 => 0xffffc0c0ffffc0c0aaaa8080aaaa8080ffffffff88008800ffffffff88008800ffffffffffffaaaaffffffffffff8888ffffffff80808080ffffffff80808080ffffffffffffffffffffffff88888888ffffffffffffccccffffffffaa008800ffffffffffffffffffffffffccccccccfffffffffffffffffffffffff0f0f0f0
  | 0, 11 => 0xffff0000ffffffffffffffffffffffffffffa0a0a0a0ffffaaaaffffaaaacccc8888cccc8888ffffffffffffffffffffa0a0cccc8080ffffffffffffffffffffffffaaaaaaaacc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffffffffaaaaffff8888ffffaa00ffffaa00cccc8800cccc8800
  | 0, 12 => 0x7777000077770000777700007777000000000000000000ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0cccccccccccccccccccccccc88888888ffffffffffffaa00ffffffffffffaa00ffffffffffffccccffffffffaaaa8888000000000000ffff000000000000fffffffffffffff0fff0ffffffff88808880
  | 0, 13 => 0xffffffffffffffffffffffffffff8080ffffffffffffffffffffffffffff8888ff00ff00ff00ff00ff00ff00ff008800ffffffffffffffffffffffffcc00cc0000000000000055550000000033337777ffffffffffffffffffffffffffff0000fffffffffffffffffff0fff08880888000003333000033335555777755557777
  | 0, 14 => 0xfff08880fff08880fff08880fff08880000000000f0f0f0f000000000f0f0f0f888888888888888888ff88ff88ff88ffffffffffffffccccffffaaaaffff8888ffffccccaaaa8888ffffccccaaaa888800005555000055553333777733337777ffff0000ffff7777ffff0000ffff7777888888888888888888888f8f88888f8f
  | 0, 15 => 0xffffffffaaaaaaaacccccccc88888888ffffffffffffccccffffffffffffcccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffccccffffcccca0a08080a0a08080fffffffffffffffffff0fff0fff0fff0000000000000000000007f7f00007f7fffffcc00aaaa8800ffffcc00aaaa880000000000000000003333777733337777
  | 1, 0 => 0xfffffffffff0fff0fffffffffff0fff000000000000000000000000033337777ffffccccffffccccaa008800aa008800ffffffff88888888ff00ff0088008800ffffffffffffffffffffccccffff8888fffff0f0fffff0f08888808088888080ffffffffffffffffffffccccaa00880080808080808080808080808080808080
  | 1, 1 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffffffffffffccccffffcccc88888f8f88888f8f88888f8f88888f8f00000000000000007777777777777777aa00aa00aa00aa00aa00aa00aa00aa0000000000000000000000000077777777ffffffffccccccccaaaaaaaa8888888800000000000000000000000077ff77ff
  | 1, 2 => 0xffffffffffffffffcc00cc00cc00cc0000005555000055550000555500005555ffffffff00007777ffffffff00007777ffffffff00000000ffffffff7777777700000000000033330000000000007777888f888f888f888f888f888f888f888fffff0000ffff0000ffff0000ffff7777888888ff888888ff888888ff888888ff
  | 1, 3 => 0x5555000055550000777700007777cccccccccccc8888cccccccccccc888800000000000055550000000000005555ccccccccccffccffccccccccccffccffffffffffffffffffaaaaaaaaaaaaaaaaffffffffccccccccffffffffcccccccc55555555555555555555555555555555ffffccccffffccccffffccccffffcccc
  | 1, 4 => 0xffffaaaaffffaaaaffffaaaaffffaaaac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c088008800880088008800880088008800ffffffffffffffffcccccccccccccccc00000000555555550000000055555555fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00aaaaaaaa88888888aaaaaaaa88888888
  | 1, 5 => 0xffffffffcc00cc00ffffffffcc00cc00000055ff000055ff000055ff000055ffffffff88ffffff88ffffff88ffffff88fffffffffffffffffffff0f0fffff0f000000000555555553333333377777777fff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffffffffa0a0ffffffffffffa0a0fffff0f0fffff0f0ccccc0c0ccccc0c0
  | 1, 6 => 0xfffffffff8f8f8f8fffffffff8f8f8f8ffffffffffffccccaaaaaaaaaaaa888800000000333333330000000077777777ffffffffffffffffcccc8888cccc8888fffffffffffffffffffffffff8f8f8f8ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffccccaaaa8888
  | 1, 7 => 0x55ff55ff55ff55ffffffff00aaaaaa00ffffff00aaaaaa000000000033ff33ff0000000033ff33ffffffffffffffffffffffffffaaaa8888aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0000f000f000f000f000f000f000f000f
  | 1, 8 => 0xcccccccc88888888cccccccc88888888aaaaafafaaaaafafaaaaafafaaaaafafffffffffffffffffffffaaaaf0f0a0a00000000000ff00ff0000000000ff00ffcccccccccccccccccccccccccccc8888fffff8f8fffff8f8fffff8f8fffff8f80000000055ff55ff0000000055ff55ffaaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 1, 9 => 0xffffffffffffffffcccccccc8888888800000000000000000f0f0f0f0f0f0f0fffffffffaaaa8888ffffffffaaaa888800003333000033330000333300003333ffffffffffffffffffffc0c0ffffc0c0ffffffffffffffffffffff88ffffff88fffffffffff0aaa0fffffffffff0aaa0cccc8888cccc8888cccc8888cccc8888
  | 1, 10 => 0x3333333333333333ffffaaaacccc8888ffffaaaacccc8888cccccccccccccccccfcfcfcfcfcfcfcf000000000000000055555555555555550000000033333333000000003333333355554444555544445555444455554444ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffaaaaffff8888ffffaaaaffff8888
  | 1, 11 => 0xffffffffffffffffa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaa8888000000ff000000ff000000ff000000ff00000000000000003f3f3f3f3f3f3f3fffffffffffffffffffffffffffffaaaaffffffffffffaaaafffffffff0f0a0a0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffffffc0c0c0c0c0c0c0c0
  | 1, 12 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0aaaaaaaaaaaaaaaaaaffaaffaaffaaffcccccccccfcfcfcfcccccccccfcfcfcf00000000000000000000555500005555ffffffffffffffffaa00aa00aa00aa00fffffffffffffffffffff0f0aaaaa0a0ffffffffffffffffffffffffcccc8888
  | 1, 13 => 0x8888888888ff88ff8888888888ff88ffffffaa00ffffaa00ffffaa00ffffaa00ccccccccccccccccccffccffccffccfffffff0f0aaaaa0a0fffff0f0aaaaa0a0aaaaaaaaaaaaaaaaaaaabbbbaaaabbbbffffffffcccccccca0a0a0a080808080ffffffffffffffffaaaaaaaa88888888ffffcc00ffffcc00ffffcc00ffffcc00
  | 1, 14 => 0xccccccffccccccffccccccffccccccffaaaaaaaaaaaaaaaaaaaa8888aaaa888833333333333333332222222222222222ffffffffaa00aa00ffffffffaa00aa00ffffffffffffffff5555444455554444cccfcccfcccfcccfcccfcccfcccfcccffffffffffffff8f8fffffffffffff8f8cccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 15 => 0xffffaaaaffffaaaaffffaaaacccc8888ccccccccccccccccddddddddddddddddaaaaaaaaaaaaaaaa888888888888888800005f5f00005f5f00005f5f00005f5faaaaaaaaaaaabbbbaaaaaaaaaaaabbbbffffaaaaffffaaaaffff8888ffff888800000000000000000000000033333333000000003f3f3f3f000000003f3f3f3f
  | 2, 0 => 0x333300003333ffffffffffffffff5555555544444444fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffccccffffccccffffccccaaaa8888aaaaaaffaaaaaaffaaaaaaffaaaaaaff0000000000000000000000000f0f0f0fccccddddccccddddccccddddccccddddffffffffff88ff88ffffffffff88ff88
  | 2, 1 => 0xcccccccfcccccccfcccccccfcccccccfaaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffff0000555500005555ffffffffffffffffffffa0a0ffffa0a0ccccccccccccccccccccddddccccddddffffccccaa008800ffffccccaa008800aaaaaaaaaaaaaaaaaaaaaaaaaaffaaff33333333333333333333333333333333
  | 2, 2 => 0xffffffffccccccccffffaaaacccc88880000000000000000000000000000ffff55555555555555555555444455554444ffffffffffffff88ffffffffffffff88fffffffffffff0f0ffffffffaaaaa0a033333333333333333333333322222222ffffffffffffffffffffffffeeeeeeeeffffffffffffffffffffffffffffc0c0
  | 2, 3 => 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffffaaaaaaaaff00ff00aa00aa00ffffaaaaffffaaaaffffaaaaffff8888ffffffff00005555ffffffff0000555500000000000000000000000000003333ffffffff88888888f0f0f0f080808080ffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff8888ffff8888
  | 2, 4 => 0x5f5f5f5fffffffff00000000ffffffff00003333aaafaaafaaafaaafaaafaaafaaafaaafffffffffffffffffffffffffc0c0c0c0ffffff00ffffff00cccccc00cccccc00ffffffffffffffffffffffffaa00aa00aaaaaaaaaaaaaaaaafafafafafafafafcccccccccccccccccccc8888cccc8888
  | 2, 5 => 0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0fffffffffff0ccc0fffffffffff0ccc000000000000000003333333377777777fffffffffffff0f0ffffffffccccc0c000000000000f000f00000000000f000fffffffffff00ff00aaaaaaaaaa00aa0000000000000000005555777755557777aaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 2, 6 => 0xcccccccccccccccc88888888888888880000000000000000000000ff000000ffffffffffffffff00ffffaaaaffffaa0000000000000033330000000000003333ffffccccffffccccaaaa8888aaaa88880000000000000000000055ff000055ffffffffffffffffff0000000055555555ffffffffccccccccffffffff88888888
  | 2, 7 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffffffaaaaffffffffcccc8888ffff0000ffff3333ffff0000ffff333300000000000055ff00000000000055ff00000000333377770000000033337777ffffaaaacc008800ffffaaaacc008800fffffffffffffffffff8fff8fff8fff800000000000000005f5f5f5f5f5f5f5f
  | 2, 8 => 0xccccccccccccddddccccccccccccddddffffffffffffcc00ffffffffffffcc00ffffffffffffffffffffffffffffcc00ffff0000ffff5555ffff0000ffff5555ffffffffccccccccf0f0f0f0c0c0c0c033333333222222223333333322222222ffffccccffffccccf0f0c0c0f0f0c0c0ffffffffffffaaaacccccccccccc8888
  | 2, 9 => 0xffffffffffaaffaaffffffffffaaffaafffff0f0ccccc0c0fffff0f0ccccc0c0fffffffffafafafafffffffffafafafafffffff0fffffff0ffffccc0ffffccc0fffffffffffffff0fffffffffffffff0ffffffffffffffffffffffffffffff00aaaaaaafaaaaaaafaaaaaaafaaaaaaafffffffffffffffffcccccccccccc8888
  | 2, 10 => 0xff00ffffffffffcccc8888ffffffffcccc8888fffffffffffffffff8f8f8f8f8f8f8f8aaaaaaaaafafafafaaaaaaaaafafafaffffffffcfffffffcfffffffcfffffffcffffeeeeffffeeeeffffeeeeffffeeeefffffafafffffafafffffafafffffafaffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 11 => 0xfffffffffffafffafffffffffffafffafffffcfcfffffcfcfffffcfcfffffcfcffffffccffffffccffffffccffffffccffffffffffffeeeeffffffffffffeeeeffffffffffffffffffccffccffccffccffffffffaaaaaaaaffffffff8888888855555555555555554444444444444444ffffffffffffffffffffffffffaaffaa
  | 2, 12 => 0xffffaaaaff00aa00ffffaaaaff00aa00ccccccccddddddddccccccccddddddddffffffffffffffaaffffffffffffffaaffffffff00000000ffffffff55555555ffffffffffccffccffffffffffccffccffffffaaffffffaaffffffaaffffffaaffffffffffffffccffffffffffffffccffffffffffffffffffffffffffccffcc
  | 2, 13 => 0xfffffffffffffafafffffffffffffafafffffffffffffffffafafafafafafafaffffffffaaaaaaaaf0f0f0f0a0a0a0a0fffffffffffffffffffffafafffffafaffffffffffffffffffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffaaaa8888aaaa8888ffffffffffffffffffffffccffffffcc
  | 2, 14 => 0xffffffffffffffffffaaffaaffaaffaafffffffffcfcfcfcfffffffffcfcfcfc0000000000000000000f000f000f000fffffffffffffffffffffeeeeffffeeeefffffffffffffffffffffcfcfffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc0881404015000300c100100541e0c0702c120d6038300c05010058080b05014120860001c0c0501005400040180802005
  | 6, 0, 0 => 0x380c140405c4ec0c0702c040113035c002402050040112b000480702050040160001808140100446c00030500401110358002102050400106b0000814010043e0d6078300c1e010041ae000e85004010e06d8001a02008021906b00030040282002176000580814010541ac04058280a0901035c000402850040109b000240402808020d6
  | 6, 0, 1 => 0x900814010046ec00060106c02008358000c0201404011ab000081401004680d60009066140100458c320202c0a0801005c00040a008023106b0c018060280802177060101405010bc02e00120105c14010058000f060383c0106b0004802008b4322c60601856050100454e0c0202c120213035c00290301404010e30000802008a0320d6
  | 6, 0, 2 => 0x1808020090c32c000601404010b909818040f0245e1706b80008050a008820d60001028020080070c0002100283f00835800041f050040106b0007a040f014021760001004270c8f01ac0c070785e010b835c00041d81410010bb000180e0f05c4e0d6060187405010042ee00120102802008e58000401808023806b0001c06040042e196
  | 6, 0, 3 => 0x90300805010041ae002801016050105d80c0427850120217b8301c0b010bc2e0d7000900814010049cc00020500401268358000c0313004010e300008020092c320d60009008142500802c00120502e27240b18000424850024806b0004832020504e486000900814010048ec00050500401160358000c03118040106b00018450105c880d6
  | 6, 0, 4 => 0x70181605010042ee00060f40a020085d8001401004b02c06b00028020095c580d6000101414011041ac0012030ac14010058005502050040106b000a80602850040160881808050a00802e00120042e480c8b18000703050040106b038a6060a024020d70009064040092032c00290102802008358005102050400106b018081e0282402177
  | 6, 0, 5 => 0x1140c14048202ec45020780a080085dc000c2f01404011530001806028082e2761e9140c14010bc2ee000a00802381603580c040581412020bb8001845058084c0d600050045d138b01ac00061400a020085d800042e050040106b030b60602808025a7148300c050100438e00078300c050100581c0405850122606b80008590a008020d6
  | 6, 0, 6 => 0x18c0c050100454c0031010280213835800450313c280217b0001c1e0085cc20d6000301c3a0085c1ac0c0302c10020085dc000401004461906b00018450f0242e0d6000107605010bc2ec450202c0a080105dc640402850120800b800c0040a008020d60001016051785c90c0c0301412020085dc000423008025f06b0301c14048044c0d7
  | 6, 0, 7 => 0x1bc0814010041ac0037010286d00835800450302c0a020bb0301c14048bc2e0d7061b00c050100438e001801828021785d8d40405814042f0bb800081401004d60d6350106c14010041ae0002050d202008358001401004d02c06b000081413920ce0d6000380c140085cccc00108102802328358000c03014040132301c18060a008020d7
  | 6, 0, 8 => 0x71400c14040042ee00020500475138358005102050046506b00008740a004900d60009008730a00490c000a00802721603581c060585010010bb800dc040a0084e0d60009008710a00802c001203c081400921800040a008027006b114081e028085e177000101414139201ac00120109e141392181c060285012010bb9140c1e0a0242e0d7
  | 6, 0, 9 => 0x30103c0a0280802e0007018287b0085d800040a008027a06b00048043c85004016001a80833010041ac003511428021785d8006a2a050040106b1a822040a008020d70005004013c0b01ac0c0305012080085dc006a0207810010bb0000802009d4320d6228100a14048202ee000a1dc0401160358000c058082e7606b03c18450f008020d7
  | 6, 0, 10 => 0xcc0a02008b01ac450213c280904035c000441850040106b0003c05040042e2c6000500401410b01ac000211804013083580004009fc901906b0380c1e0a0bc02177000110214010041ac4529818280801005c000c03014040140300028012419c580d600010287f139201ac7e060180a02009f5c000e0313c280800b0002802009f0580d6
  | 6, 0, 11 => 0x102889139201ac00120500401338b1800241901004270cb00018870f0042e0d60005004013a8b01ac00010046a1916035818871d808021706b800081401005100d6000102801241341ac0c2f0180a02008a9c00870305010010bb0000814010050c0d6000282801240b01ac000a0080285160358000401210021906b000484f0a004902c6
  | 6, 0, 12 => 0x9008140100524c00022442802008358d40c2282c041706b80048040a00802906000300c05010051ec002b050040130835818064701404013eb800081400a34900d600050028c240b01ac000200512480c8358185103014040145b8001c060f014021760009008140092078c0f06114280901035c0c0408014280200b800081400921140d6
  | 6, 0, 13 => 0x912a040a00802c00060180a02008b581e0c0202c120206b801280401004320d607830081e048041ae001200802800c8b1800040a008029306b000083301004be0d6001b80814010041ac000207810010b97d8002407810280213b1a88a060a0085e177190101614048201ae0035010286d00835800240611416020bb0300c0b048082e0d7
  | 6, 0, 14 => 0x8a14010bc2e426
  | 7, 0, 0 => 0x351b0081401004380d8000900814010042ea37000906404058500401700010040151070320d700010040150870320d700010280200a80be0d7000600814040042e0d728818081404820021c8000000814010053e0d600010280200a793a0d700010280200a71360d70009134040100532197030113014048085e1c8000102802008b4840d700010280200a5d2c0d7000109e1401004780d7
  | 7, 0, 1 => 0x20e80a14010bc02178000000814012304e0d6000300c02008a8385f70003c08ad0a008020d7000c808ac0a008020d700000081401005560d606114280901290380d8000901614010042e2c70018808980a008020d70001028aa01005360d7002a4080501004540d700050040154070580d7000914e1401004b42c70b0300805010054c0d8350100a14010054a0d8000580814012904e0d7
  | 7, 0, 2 => 0x18081401054380d7228103c05048a8380d8000142808010042e2c700000280200ad0580d6002cc64040a008020d7002c80c0200870320d7588100a1404820022a8000114e1401005440d7000114e1401005420d70000128040a008020d60000008b00a008020d6000c808050a020040170005818af0a008020d7002b028020085c580d70009008140100454ae7190100a1404808020d8
  | 7, 0, 3 => 0x300c8e02808021c70009008140100438bd7002f008980a008020d7000100401152ec320d70009162045d050040170000064040109c320d600268081401005720d7000900814010042eb870003d6e040a008020d7001f80814010056c0d70014c080200870320d700010280200a6d6a0d700090fc040a00438487060107609010042e0d80c0103c14048042e0d8000000814011fc4e0d6
  | 7, 0, 4 => 0x4808460a008020d700010280200899880d70014c08a70a008020d7000a40c1401004380d7001a8081401005860d700030081e048042e0d7000102802008992c0d706010800501004b40d8002c80ca70a008020d700011844f0a004900d70000028020099c580d6000302802008a9820d7000111c1401005800d700000041713864580d6000113014010057e0d7000117c1401005480d7
  | 7, 0, 5 => 0x21c0c14010bc541c74d010160504008021c8061142809010a9360d800324081401004540d7000000814010056c0d6060183c09008a8380d80000802a43e864580d7000109e1401005880d7000902c040a00802c8700010141401004700d7000c8080217804320d700030a00b010a8380d7000916204010058e1970000802970e064580d700010280200a918c0d7000118a1401004540d7
  | 7, 0, 6 => 0x334081401005980d70015808050a008020d7001440802009f4320d7180300c14010042e0d8001a95e1401004380d700010280200a91760d70021c080b0a0082e0d7000901e0c02050040172881808050a008028b80009134040a00802bb70000018540a008020d60001196400a008020d700010280901005180d7000085e010b864580d700011940a0a008020d7000300c1e04004541c7
  | 7, 0, 7 => 0x10280901004fe0d700050021c24330580d7000901e040a008022a7001a88a14010042e0d700018084f0a0085e017001f8180468808020d700010b2d00a008020d70029c280200a5c580d7002e80a0200870580d70001028010b920880d7022380a14048085e1c8002c4080200b3c320d719010161404008020d80001028010bb38900d700000180419808020d60001106050a008020d7
  | 7, 0, 8 => 0x268081401005b20d700010280200b61460d700050040145b5c580d700084081401005320d70009008d60a008021c7000c8080901004320d70716c0c14010bc022a8020ec0a7b01004541c80001028021509d3a0d70001028016a870900d700010280200b51a60d7000111c14010051e0d7000000802009fc320d6001f8081401005a40d7350308a0b010a8380d83f0308a1e01004380d8
  | 7, 0, 9 => 0x10800a0a008020d7001140c14178a838487000103c053d804541c700010280200870700d700268081401004ba0d70009018040a0082e27700038081401004ce0d700000081400920780d6000300c4002808022a70003808020b89c320d700030080b010bc2e0d700048ac040a008020d7000901e3202050040170036c088e0a008020d700368081401004540d70002404010b864580d7
  | 7, 0, 10 => 0x14c64040a004900d7000100a14010042e667001f8081401005be0d700030081401005bc0d700010e81401004540d70001028090085dba0d70009008730a008022a700114080b0a05c900d700008021c13064580d7001b0b6040a008020d7181140814048082e0d8000107614040042e0d707010160504004541c8000301c0b010042e0d70001808140100438dc700010141401005180d7
  | 7, 0, 11 => 0x90081401005c81c70026808400a004900d70005004011538c580d700030080b048082e0d700114083b0a0082e0d70003008050100454e27002c408140135c4e0d700011c21401004540d7000902802008a92c2c7030111c050a008027d8000f4081e0a0042e0d700380081401005680d70001808980a00802df7000600814010044c0d7020e82809040042e0d800010281c13921a60d7
  | 7, 0, 12 => 0x80200ba4320d60039c0c980a008020d70016c08e80a008020d70c0380814048042e0d800011301400b50900d70039c081401005ae0d70003028020085c840d700000ac0401004320d600011cc1401005480d700050040115394580d7000102802008a9c4427060181609010a8380d8000310e14010042e0d7021000a14048085e2a800018081401194540d70029c280200898580d7
  | 7, 0, 13 => 0x2c4081401004ce0d7002c408050a00802d87000900814010042ed37000180814010042e5f70001828020085cec0d700000141401004580d600090184505808541c7061143c08008a8380d8060115805010042e0d8000004804010054a196319a8081401004540d80003008050085c900d700000484f0a008022c60009134040a0704e487000842c040a008020d700000081401004000d6
  | 7, 0, 14 => 0x61140a09010a8380d8003c464040a008020d700050040178070580d7000102802008a9be5f700000081401005de0d6000308aac010a8380d700011dc02008a8be0d7000102802768704e0d700010280200a913a0d700010021c24065a60d70009008ec0a008022a7000111c1401005d60d700018080b0280802177001a8080b010bc541c70001028010b920840d700000081401005d40d6
  | 7, 0, 15 => 0x60100a0904004541c8000c01e040a008020d7000114e1400921a60d700050f6020085c580d70001808050a00802f6700010801401005ea0d700011301401005820d7000103c050105c4e0d7000c808143d808020d7000906404010042e197003d0081401005980d700044a8040a008020d7000308a140085c900d7002c4080200b5c320d700011301401005e60d7002c4081401005e40d7
  | 7, 1, 0 => 0x102802008a9f60d700140080b0a0082e0d70009018045d008021c700001f41401004580d6000600c0501004541c700091340400870901970016c081401005f20d70001004010e065f00d70001028027b8704e0d70013c280200a6c580d7000111c050a00802df7000000814010049a0d60014408d00a008020d7000111cee02808020d7000301c0b048a8380d700011301400921460d7
  | 7, 1, 1 => 0x14c08980a008020d7000102802009693a0d700090081401006021c700038080a0a008020d7000111c1401005bc0d700018081e0a02002177000380c050a008021770003e00040a008020d7000180802008b4320d70003008141f804380d70001808ff0a008020d70001004017f26c320d700010161400898900d700010280200bf4c20d7030103c14048042e0d800010280200a91f80d7
  | 7, 1, 2 => 0x61141608010a8380d800011301482808020d70001808330a008020d7070114e14048bc540d80003008020085dba0d700090c6040a008022a70001809040a008020d754830080501004540d80001028021540c4e0d7351140c14010bc541c8000107614010044c0d70009134045385002487000114e1401005f00d70001028020085e040d7001140c980a0085e1c700010040176870320d7
  | 7, 1, 3 => 0x81401004260d60009008a70a008029e700000090a0a008020d60001028014d921a60d70001074140105c4e0d7002dca6040a008020d7000380c14010bc02177070107614048042e0d8000102802008aa120d70009008c22785004017000114e1401005da0d70009008140100610a3700000aa040a008020d60005004010e41c580d7002c408cb0a008020d7002680814010060c0d7
  | 7, 1, 4 => 0x148300c1401004380d80036c081401194540d70003c18060a008020d7000180814048085e177001a8081401054380d70009008140100454c174d0103c05010bc021c8070181614010042e0d80007828020b89c580d7000307a14010042e0d700010280200c2d360d7000000814012244e0d60001004010e064780d7000c8081e0a0084e0d7000103c08008a8385f700058180474008020d7
  | 7, 1, 5 => 0x71400c14010042e0d8030101614048082e0d8004302802008a8580d700268080200b7c320d7000103c8e02820021c700010280200a6df00d7000114e1401004780d7020791c0504804380d8288180814048085e1c800050040151070580d7190103c14010bc020d800090280200871982c7000900814008a890a37000900814010042e44700030a014010042e0d70016c081401005fc0d7
  | 7, 1, 6 => 0x10280200c3c380d700090fc040a008030e7002680814010061a0d7350308a14010042e0d8000301c0115071ba0d70014008140085c900d7000102802009f5f20d70026808050a00802e270000048040a008023c6001f952040a008020d7020e81605010042e0d800260280200898580d700010801401005a60d700084081400870900d700000084602808020d60000048540205004016
  | 7, 1, 7 => 0x1a8081401005000d700444081401004fe0d7000908a0405850041770301196050a008021c8588100a14048085e2a800440081401004380d700000081401005240d6000111c141f804380d7280180814048082e0d8000103c1401004fe0d7002c4080200990320d7228103c14040042e0d800050040115318580d700030bc1401004540d7001a808e801004380d7000300c140105c4e0d7
  | 7, 1, 8 => 0x111c400a0084e0d700114b6060a0085e2a70001808140b89c900d7000113014010062a0d70045064040a008020d70001808050a00802a570044c081401004540d70016c081401006240d700238280200bf4580d700000080200a24320d6000900814010704ed37000100401151fc320d700090081482808022a700010280901005120d700050040153258580d700260280200b88580d7
  | 7, 1, 9 => 0x1845058082e0d600050040187330580d7000300805010053c0d700464280200870580d700091a21401004542c700012301401005a80d7001a8081e010042e0d70016c08021509c320d7000114f170a008020d700038080b0a0242e0d702078800504804540d8000380c14048bc541c70001028020085e2c0d743810287b010042e0d80002c0a02178a8382c700030080501005b01c7
  | 7, 1, 10 => 0x10280801004780d70014408020085c320d74d0100a1404820021c80009238040a008022a700010280200872360d7001a9e81401004540d70011408021785c320d700000081401006340d6003a0280200a6c580d7000910e040a008021770000802a40b864580d7000300c140400802177070181614048a8380d8060182809010042e0d800090fc040a008027d7000180802008a9c4197
  | 7, 1, 11 => 0x11408090105c320d7070101605010bc541c8000909e1401004542c7228101614040082e0d80001808010b920320d700010051e008a8320d70009018450a00802177000008c1401004580d60001016141785c900d70001012080085c320d7001a80814010052e1c700144091d0a008020d700010280200ba5a60d700260280200b00580d7000100a02008a9f80d70009008980a0704e487
  | 7, 1, 12 => 0x1a81c1e008a8380d70048808050a008022a7000301c14048042e0d7350f40814010042e0d800268081401006420d7022b01614048082e0d80003008cb01004380d7000380c4f0a008020d7000004804010058e19600038081401005180d7000908a040a0042e4870003c081401004ce0d7000100a143d8080217700000280200c80580d60009008980a00802a37002680814010063e0d7
  | 7, 1, 13 => 0x61143c02178a8380d8002c4082a13920320d7000004814010054a2c600091620474050040170018c0c1401004540d7228194e1404808540d8000001e040a0084e0d60c0300c0501004541c806012180501004540d80049008050a008021c7351400814010042e0d8000900814010042e6170001004014cb5c320d700050040191870580d7000300814010049a0d70005004012e870580d7
  | 7, 1, 14 => 0x1f82c040a0084e0d70015418040a008020d7060380a0217804541c8000500401153f0580d70000008730a0084e0d635178081401004540d8061142808010042e0d80001028025209d2c0d700260280200bd8580d70003808140085dba0d700058081401005680d7000c80814010049a0d70017808980a008020d70003c0814010bc020d7000300c050100438177030114e1404820022a8
  | 7, 1, 15 => 0x10040115494320d700030a6060a008020d7000101414010984e0d700014280200a00580d70016c080200968320d700010e614010bc020d70003c081404808020d7000900814010058ea37000c00805010042e0d7003a00a0200870580d700238280200a2c580d700074280200871f20d7002c408145209c900d7002c4081401005180d73f0308a1404808380d80001098400a008020d7
  | 7, 2, 0 => 0x102802008aa4e0d7000182808008a838c470009008140100590967350180814040080217800144a6040a008020d7061b00c1401004380d80036c0814010042e0d700091301401005322c70001028020b89cbe0d700498081401004380d70001004010e370320d700100280200b20580d7000440c040a008020d70001004013e865a60d70001028090085d880d70011408143d8082e0d7
  | 7, 2, 1 => 0x2c4081e02820022a7000780a020085c580d7000300c05010045499700010280115484900d7002c80c050a008021c70014c0c040a004900d700009481c13864580d7001140c0b0a0082e0d700010280200b21c60d700011301401006520d7228183c0501004541c800018080200ca0320d7000901e04278500401700010280200bf60e0d70001808d102808022a7002c4088e0a0084e0d7
  | 7, 2, 2 => 0x61142809040a8380d8000ac2802008a8580d7002c8080200a6c320d70029c28025209c580d735030081401005000d8000004804010045a19600090081e0a0240217700091340401004fa197001f8081401005760d70014408020e09c320d70039c088e0a008020d700010280200a924a0d7002c4080152120320d7000c8081401005140d7060103c0900a90380d80003c080a0a008020d7
  | 7, 2, 3 => 0x8549b13864580d7000a4081401005360d70005004011540c580d7000100401154a8320d7000600814048042e0d70000008d60a004900d6000102808010042e5f7000142802178042e2c700000040140064580d60009064040a008023c7000c808050a0085e0170000024040a008020d60014408a70a0084e0d700010801401005120d71e8180814048042e0d8000103c1401005120d7
  | 7, 2, 4 => 0x202c287b048082e0d800050040115230580d70001004010bb50320d7001f8081401005a80d70001014050a004900d7350380c1404004541c800010281c6b89c900d7000901e040a0080217700188081401004380d7000380c980a020021c70001028020085e560d7000600c1404004541c707019301404804380d8000303c0115071880d735030081e010042e0d8000840814010061c0d7
  | 7, 2, 5 => 0x4b8081401004380d7001140c140085c900d700011740200870be0d7000100a02178a8384470009004011522c322c700050040152174580d70001028020085df20d7000000814010065a0d6000102802008a9c60d700010280200b5d460d758810160504808540d80001004010b864ec0d7000914e1401005902c7000e828020085c580d7004b0081401004380d70001808a70a00802d87
  | 7, 2, 6 => 0x30081400898900d700011301401006420d70001004010b865460d7060381602008a9360d800010021c6b920320d70001828020085cc20d700084081401004fa0d707010287b048042e0d8000115814048082e0d7004c008400a008020d7002c4081497808020d7001b808050a008020d700010161401005180d70009018040a00802807070100a14010bc02178001f808140e09c900d7
  | 7, 2, 7 => 0x238801401004580d700074080200870320d70009018f40a008022a70000008100a008020d60009134046805004017001a80814010051e0d700091ce040100454197318300c1401004540d8000c8081404820020d7000102802008aa640d700011301401006620d70000048040a05c4e4860003c18040a0084e0d700000a6040a0084e0d6002c4084c0a008020d7000902c040a00802177
  | 7, 2, 8 => 0x9008140100516cc70000048040085c90196070100a14048bc541c8000919a044c05004017000c8081401005980d707830081404808020d80039c2802008a8c20d7180300805010042e0d8001a8081401005ec0d722811301404820380d8000a4080501004380d700010280200a82680d7000900814010054ca3700011dc02008a8c20d7002c4081401006660d7000300c0b010bc541c7
  | 7, 2, 9 => 0x103c140085d880d700090180e0f004541c70003808080085c320d700050040160330580d7001b0080200870320d7070194e14010bc022a80001028020085e6c0d7000900814010042edd700091301400870902c70013c28020099c580d70005004010bb30580d700090fc040a008028f70005004014cb5c580d700050042a13a58580d70001808050a008022d7000126a1401004540d7
  | 7, 2, 10 => 0xc8081401004ce0d7000102939010044c0d700260280200b48580d700268080200ca0320d700268081401006700d70001028020e09df20d700450084f0a008020d70001004016cb5c320d70036c0814010066e0d7000009e140109c580d606019580501004541c80000028021309c580d6060107405010042e0d8001b8080a0a008020d7000300c05008a838487001142802178a838427
  | 7, 2, 11 => 0x438102809040042e0d80026808a70a09c900d700010282a6a09c900d7000102802008aa780d7002c4081401005500d700260280200b7c580d700058081401004fe0d700000081401006760d600050040152258580d700144081401054380d7000114e1401005c80d70036c0814008a8900d70005004010b99c580d70004818040a008020d7001b8081401004380d700000093a0a008020d6
  | 7, 2, 12 => 0x180802008a9be197002680814010067e0d7000114e1401005f20d7000913404010042e197000c8081401004be0d700090081401005e41c7004f8081401004ba0d707010161404a90380d800018080b0a0085e177000300c1401005000d735011961401004380d800030084c01004380d70001004017f350320d7000127a0200872680d700091e8044c05004017000300ce801004380d7
  | 7, 2, 13 => 0x8830a008020d60018c081401005480d700058081401006800d7000c8080a0a008020d7000c8081e0a020020d7000902c040a00803087228183c1404004541c800010040184065460d7070101614048a9360d80009064042785004017000100a1401004780d700014280200bd8580d700010022a6a120320d7000301c3b008a8380d7000001c060a020021760005004012d258580d7
  | 7, 2, 14 => 0x1e8102809040042e0d8000c80814048085e0d7000111c1401006500d70001028020085c9a0d70003c18450a008020d70026808014d920320d700188081401006660d7060f40c14010042e0d8000902c040a00454487000180814178042e4870001004010bb38320d7000114e1401005fc0d70009162040a0080342714830080501004380d8000500401a0870580d7228180a1404808541c8
  | 7, 2, 15 => 0x100a140100438dc700085b6040a008020d7000913014010061c2c700000480401005401960003008ac010042e0d70001004014dbd4320d7000004832020500248602079580504004541c8000840814010051e0d7001140814048202e0d7000111c140e09c900d70009018040a008028f70001004013eb5c320d7000c8081401005700d7002bc081401005a80d700000081401006800d6
  | 7, 3, 0 => 0xc00c0501004541c7000300c0501004547d7000103c020085cbe0d7060101608010042e0d83f0301c0b01004380d80011408010b920320d700010040115364320d7000900814010042e3c700010280200a00be0d7001a808d101004540d7003d0081401005ae0d70009008140100576d37000102808010042e427000900898398500401700014280200a94580d7001f8081401006660d7
  | 7, 3, 1 => 0x84081401005bc0d70001028020085dc60d700090082a0e09c9019700011741401005460d700238280200a64580d70003808140085ccc0d7000315e1401005360d7000102802178042e5f70009009440a008022a7001140814048084c0d700018084f0a004900d7000380c1e0a0042e0d7000c808400a008020d7000114e1401006860d700144084f0a008020d700114084f0a0085e0d7
  | 7, 3, 2 => 0x101605010a838ce70036c0814010054c0d7000300c0b010042e0d7000914e14010042e2c700000081401004460d6588103c14048bc540d8228183c14010bc541c8003089e1401004580d70000008143b808020d60009004010e05c322c700010280200a66680d70001808cb0a008021c703010287b0480802178000300c05010054c1c7000001806028080217600010280200899980d7
  | 7, 3, 3 => 0x11408140105d700d700010040153350320d700000c4040a008020d6000908a04010042e197000380c14040a8382770001028080085d700d70011428020085c840d7000928c040a008021c700090040115264322c700268080200a24320d7002c4081401004ba0d7001a80814010045a0d700060080504004541c70003c18040f008020d700514081401004380d7000c80814010059c0d7
  | 7, 3, 4 => 0xdc040a008020d600090022a0e120322c7000300814010984e0d7000914e1401006102c700000080a0a004900d6001a808140085c900d7000916e320205004017000600c14010042e0d70001028010e122680d70014c0c040a020040170001004014da24320d70001808ee02808022a7000902c040a00802a670001028020b89dba0d70011428020085cc20d7000f4a6040a008020d7
  | 7, 3, 5 => 0x52c0814010042e0d7005280814010042e0d7000c8081417804900d70005004014dccc580d70000064040a09c900d6060180a0901004541c8000102802008aa920d7001a8080a0a008020d700030081401006900d700010280200a00c20d7001a8081401006500d700010280200ca1f20d700144b6040a004900d700010280200d1d3a0d707018160501004541c80001028021785cec0d7
  | 7, 3, 6 => 0x1b8d4040a008020d7001b80814010042e0d70000048020085c322c600010549b13920320d700012981401004380d7000900401151f4322c700114081e0a0242e0d7001b864040a008020d7
  | 8, 0, 0 => 0x808010042e1906b8000c040a020042a0e09e00045021002802008a81b00000000280200bf4580d6000180802150704e1906c001340402850100200872000000601016020085c1ae0058810280200a90fe0d800000080200a91321906b80060040a024042a0e03613404028501202008701b2001203808980a008021c80009030040a008022a0e4000a0045385004011503600004028501202178a8390004d011581401004380d8
  | 8, 0, 1 => 0x1808a70a008542706c00000046b050040115035c0024a6ac4081401004550004c050100200870580d80000000140085c902c06b000009a0200838270c835c00004c0500401870b01ae0000000080200a80320d600144081400a90384806c00000db02050040115035c000c0302c0401150701b000000180814010061c0d7000914e1401004541c164000d4040a008022a4c8360000420014280217804550000000064040a004900d6
  | 8, 0, 2 => 0x94e0a008021c06b800080a0285004011503601c04028501201150701b20003011301401005160d80001074400a008022a06c0011c1401005481c160360009a020085e010e0641b000030100a1401004547d800001340453850042706b80000044705004010b835c000002050042a6a09c1ae0000010280200aeda60d7000103c1404805481c06c0002802008a83844160360001401004541c670b01b0000001130730a008020d7
  | 8, 0, 3 => 0x4d010161404008021c06c8000c0404008022a0e06600004a9a602802008701b0000b012a41401004540d8000100a14150704e4806c002a2a70a008022a160360000c228140401150701b000288111c1401004380d800541340401004381906c000000402850040190035cd4060205004011522c1b200070100a1404004541c80005808a70a00802c806c000000c0705004010b835c0024a7ac4081401004550000016c0814010042e0d7
  | 8, 0, 4 => 0x100a140100454a306c000081404004541c5c0360000003010280200a001ae00000102802008aaa80d7280102809010bc541c06c802a09a0229c28020083600016350102802008a81b0004d010120200870320d800030081e010a8382706c00000980a008027d16035c007e0601028020e09c1b00022850040115070840d80009162044c05004010e4001340453850042f00836000000205004010b8f01ae002896c081401004380d8
  | 8, 0, 5 => 0x26808a70a024040106c00000040100454d40c835c00240202c28011507091000020501202008a9a80d8000103c140100438d706c000081e0a024022a4d836000b1022393014010041b00000002ac040a008020d6020ec287b01004541c06c80000040a00aaa0113035c004502260280200a6c1b000030114e1404008022a8000908a0401004541c0cc000a6320205004010b83600c04538501202008a81b200021002802008a9c60d8
  | 8, 0, 6 => 0x7010161404004541c06c800088e0a008021c660360000c020500401150981b000002c4081401005980d70000134040a009362706b800081e0a1ec022a0e0360000456050022a0e1201b0000205004011522cbe0d800000081401004553806b8000802008a838d70c8360000402808022a0e1841b000020ec1614010042e0d8000000814010a84ea306b8008a040a008541c5c0360005b588113014010041b00c02078042f008a8380d9
  | 8, 0, 7 => 0x380809008a8381906c0000814010bc022a5183600000023b80a02008a81ae000202c280901290380d8000142802008702e2c06c01158050a02004011507240000025102802008a81ae0053850040115258580d80000000240205004016430000c040285004015307200000030100a14010042ee0000010280200a2da60d700090083b0a008022a0e400064040285004010e036000044c05004010e1981b000020addc1401004540d8
  | 8, 0, 8 => 0x102802150704edd06c000fc040a008021c69836000007a0182802008a81ae000001028020085d880d7000111c050a008028b06c0000004150704e480c835c000002238280200bd81ae0022850040115070c20d80003008140100454e206c00000040a00802174b035c0051030100a14010043900092010280200b60380d80000048047405004010e39f818040a02404010e036400045385004011535c1b000000100a140100454df7
  | 8, 0, 9 => 0x2c4081e02808022a06c00000240b0102802008a9c000e020501201520701b000000180814010bc02177000002c040a00802c706b800082f008a838480c8360000002008022a0ca8c1ae00000114e141509c900d700058081401005481c06c00000140100438d716035c00040a02404011528c1b0000009134040a008028b7000000c040a00802970e38000c0401004b41c0c836000060a008022a0e3101b000a8268081401005360d8
  | 8, 0, 10 => 0xa564040a008021c06c000080b0a024042a4d8360007e020500401520701b000030101614010042e0d80000008a70a008025d06b800487e4d01028020087200000120103c14010042ee00000300814010054a0d7001440c040a0085e010e40000c045385004012d0360000002051481c139201ae0000268080200a6c320d700000081401004388c06b80134040a02404014d836000042029c28020085c1b000000902802008a8fa2c7
  | 8, 0, 11 => 0x1016143d808541c06c00048980a008022a0e0b2000000205004015228c1ae001e8180814010042e0d800000640401004381906b800081401004541cab83608a04538501002008a81b200000102802008aa7e0d700000081401004b4d406b80000040a008027f0e035c000006010280200cdc1ae004d010280200a6da80d80000048040100454170cb8002c0c02050022a2403600004538505e01151201b0004d010287b01004380d8
  | 8, 0, 12 => 0x640453850040106b8002c040a008022a4d83600004158142802008a81b00c020501208008a8380d900000088e0a008382706b80000047d050040152035c00000c01028020085c1ae00578100a1401004380d8001f808980a004384806c001620402850042f008aa000500301028020085c1b0041d8141202008a8380d90000004010e05c322c06b8000a1401004549916036001580205004011526c1b00010818081401004380d8
  | 8, 0, 13 => 0x101602008a8385f06c0000000120c80814010058000c020500401523f41b0000001002a40e120320d7350380c1401004541c06c80018040f008022a4d83600000020780a08008a838e000029c28020085c580d7001f818040a008029b06c0001c064c05004010e0360600c070500401150701b200020780a09008a8380d8000600c1401004541c06c0001c040a008021c6b8360000e0205012011526c1b000003b82802008a8580d7
  | 8, 0, 14 => 0x102802008a8389d06c00000040100537080c835cd404560500401150701b2000b010280801004540d818030081404808541c06c80000240a00802a60e0b1c00b1020e82802008a81b000000004814010042e2c6001a80814008a8384806c000081401005481c6e8360007e0205004011526c1b0000001004014dcdc320d7001780c040a008022a06c00008400a008029b0b8360000e02050f601150701b00000010280200a92b20d7
  | 8, 0, 15 => 0x8400a008542706b80000040a00802a069835c0004470501202008701b0004d0103c14010704e0d800012ba980a008382706c00008050a008022a0e33a00024060102802008702f00002260280200a6d980d800010168e02808021c06c001b60c02050040115036000000229c2801521201ae00ae058081401004540d8001440814ad808021c06c000081401005481c83836000000205004012d28c1ae0000568081401005480d7
  | 8, 1, 0 => 0x10160504808541c06c00000244d010280200a81c015f588102802008a81b000030102802008a92c0d800012bc980a004384806c002b89a0205004010e036000002281004010b8641ae00020e82809008a8380d8000102802008a936dd06c000001401005361716035d34040f050042f008701b20058810280200871ae0d80000008011526c901906b80000af02008021c0c835c0000a30102802008701ae0000008022a4c864580d7
  | 8, 1, 1 => 0x83b0a008021706b80000510205004014c835c001658810280200a781b00058810280904004540d800038081e0a0a8382706c018083a02850040115072400045602c28020085c1b0003f268081401004fa0d8000782809008a8382c06c000003202050100200835c00000a00802a44c8b01ae0022818280801004541c8000102802178a8387606c000000405850021724035c004503008022a0e0641b000002bc08a70a008020d7
  | 8, 1, 2 => 0x268084053850040106c000a206020500401940360007e060100a02008701b000020782802008a9a80d800000084f0a008022606b800081404808541c3b0360000e2d8182802008a81b0001203008140100454998350100a1401004b41c06c800088e0a00802a47e83600000030109e14010041ae0058810161401005480d800010801404808022a06c001340401004381969836001604d0102802008701b00000010292f01004380d7
  | 8, 1, 3 => 0x1fac6040a008021c06c000a2040a00802a43e83600000122c40814010042ee00588102802008a9980d800268080200a90381906c0001614010bc541c160360004502050042a0e3381b000020142802008a83842800030081401005b01c06c000088e4c05004014c8360009a025894e14010041b00000010981401004380d7000004804010a838270cb801340453850040169836001613f0102802008701b00000010280200c052c0d7
  | 8, 1, 4 => 0x16d62040a00802a606c000002402260280200a2dc000b0a024042a0e0b01b000000c808980a008020d700000081401006109606b8013404538500401520360000c02014042f008a83900000010280200872660d700014280200872102c06c000000c5905004010e035c00000205004014cb301ae00061143c02008a8380d800000480453850042a13b80000af0205004014d835c0006020142802008a82f000000580814010054c0d7
  | 8, 1, 5 => 0x30083a01004541c06c001340401004549b0c836000050a004541c240b01b000121f808980a008021c800000081401006cc1c06b802229a0205004014d83600000021002802009681ae00b2ac4081401004540d800002c8040a008022a06b8002802008a838d716036000165881028021509c1b000120101202008a83819800038081e0a005481c06c0000814010bc022a0e10a000004c05004010b8b01ae001205818040a008022a8
  | 8, 1, 6 => 0xc0300c1401004541c06c800426a0205004010e036000045385010021509c1b000913d0081401004540d800010280200a9054a306c000080b0a008021c6b836000000205004010e2241ae00438102808008a8380d8000101002150704e1906c00000b719010280200835c00240229c28090100455000000102801151212c0d700000002402050040140300008980a1ec04010e036000042029c280200c201b00e0202c2802178a8380d9
  | 8, 1, 7 => 0x6038280217804541c06c800002402008025a0e065c00000201428020b89c1ae003516c081401004540d8000300c1401004381706c00294040a008022a0e036000002d8113014010041ae004c05004010e330580d8000301c14010a8382706c00009684c05004010e03610e040f0501201150701b20010a68081401004380d80000162040a00802d806b8001c040f050022a4d836000000259c2802008a81ae0000008021c84064580d7
  | 8, 1, 8 => 0x48045385004012d3800a6060205004010b836000240257930140100439000a3030081401004380d800030080b01005481c06c000088e2005004010e036000b10202c0a02008a81b00002238280200da8380d80014008050a008022a0e400162040a008022a2f8360014b020500401150701b00002238280200a91160d80000008980a008036906b802c69a02050041c138360003d020142802008a83900000004541c24064580d7
  | 8, 1, 9 => 0xa2040a004384806b80000000205004015a035800040285012020085c1b000228103c14010042e0d80057008980a008021c06c0000c0402850042a0e09e000300b0102802008a81b000588102802008a9a80d80000008ac0a008021706b800001400a90384816035c005b02008022a0e0641b0007a0100a1401004540d80014c0814010044c1706c00000a70a004544816035c0004b5a9c2802008a81b00000010280200aa0380d7
  | 8, 1, 10 => 0x30080501004548b06c000008e0a008021c16035c00002d810280200b1c1ae000026808d10a008020d70000000040a008026706b00162040f05010011503600000000100417138641ac00060182802008a9320d8000102802150704ec406c000096c53850040115036001634d01004010e0641b0000b2c4081401004b40d8001f808980a008027d06c21c080b0a024042a0e03648a060f0500401150701b2000005004014dc20580d7
  | 8, 1, 11 => 0x20ec280904004541c06c80048040f050042a0e09e00c04028501202008a839200002680814010044c0d700260280217804382c06c00162040a008022a4e836000000205004010e06c1ae0000050022a4d920580d7001a8081401004547d06c0001c040f014022a0e03600000060102802008b41ae0002588801401004540d800010741e0a008021706c002c69a0229c28020083600000588113014009201ae000001004014b870320d7
  | 8, 1, 12 => 0x600814010a8382706c000002459010280200871c0004b605004011526c1b000588102809010bc540d800000081401006da2a06b8007a040a02004010b836000000202404010b8641ae000003c081401004380d70001004011507032c406c00000a902050040115035c009a020e82802008701b0000b0300814010054c0d8001f8081401004393406c00000f402008022a0c835c00040585010020085c1b0000001028010e121980d7
  | 8, 1, 13 => 0xfc040a008028b06b800081401004548b30836000040a00802a40e3101b000060102802008982e0d80058d34040a008029b06c000002402050040115259c00007a010280200a901ae003f2680814010042e0d8000114e140100454c406c00000040a008021c9a035c0045020782809150701b0000001004010e098320d700038088e0a008021c06c00162040a008022a5c0360000e0226028020e09c1b00c438501202008a8380d9
  | 8, 1, 14 => 0x100a1417804541c2440000000020282802008358009a0205004014da241b0004d0102802b7005360d8000102809010a8384406c0004804b129c2802008aa000040513c2802008701b000030100a1401004b41c80053d62040a008542706c000080a0a008021c130360006a288102802008701b00035010280200a98380d800000d4040a008021706b8001c041d050022a0e0360081e560140401150701b20002050042f15070880d8
  | 8, 1, 15 => 0x47d050040106b0f41c040a024022a0e0364005b022602802008a81b000060111c0501004380d800001301401005362c06b800002401004541c0c8b1c000602260280200a641b0000001004015326c320d70008408980a008021c06c000081401004549b6203600000020500401780701ae00588111c1401004380d8000102802008a9369606c00008140100438172f8360016f588102802008a81b0003f2680814010051e0d8
  | 8, 2, 0 => 0x1808143d808022a0e40000a1401004547d160360007e025782802008701b00002050040115264be0d80000018040a0042e4806b80000b1020500401b3035c000c22850042f150701b000439140814010042e0d80016c0c040a008021706c00001240205004010e035c000c020781001150701b000025c11c1401004380d80053562040a00802a406c00018060a008021c840360009a0205004010e3301b000000914e1401004542c7
  | 8, 2, 1 => 0x1f934040a008382706c00000040f050041713835c00003f010280200a801ae00022380a1401005320d8000901c0453850040115400018450a024042a0e036000a70a008022a4d8b01b00022810282f15070900d800000a25b02050040106b80008400285004010b83600004b8a382802008701b06a020780a02008a8380d9000300c14008a8384806c000bc040a008022a6f8360000e02260280200a6c1b000120380802008a838198
  | 8, 2, 2 => 0x108014015b8022a06c00162044c05004014d836000000285004010b8b01ae0000268080200a2c320d700010761401005481c06c000081401004541cb9036000040a008541c139981b00047050040115070580d8350100a14010bc022a0e48001c1401004541c3083600000020500401508701ae000202c280152070900d80029c280801004542c06c0002c040a0085e0115036000040a020022a0e3741b000030114e1401005900d8
  | 8, 2, 3 => 0x2c408140100454ce06c000003202050042f00835c00000b010280200a901ae004d010280200870be0d800030081401004393406c000080b0a004549b240360005b588100401150641b0000205004014d871980d8001140802008a9361906c00000044705004017e835c0173288102802008701b000000102802008a9760d735010741401004541c06c80000044c050040171035c000001004547d0c8b01ae0002850040153070580d8
  | 8, 2, 4 => 0x11408980a0085e1c06c000d4040a008022a0b8360001401004541c4b0b01b000000c8081404808020d70009060040a008022a0e400000000205004013f8358009a0205004010e3501b000070100a14010042e0d8350300814010054c1c06c800d40c0205004010b836000300202c28020085c1b00000144081401004fa0d7000000814010061ccc06b8000024023442802008a9c00b1020500401151101b000020ec2802008a9360d8
  | 8, 2, 5 => 0x26808140100438b806c0000814008a838482f83600000000900814010054ac00588100a14010042e0d800268084002850040106c00000002b01028020083580000020500401918701ae004c05004011526c580d80011408980a024041c06c0001c060a008541c13836000060226028010e1201b000022602802b7005360d8000103c14048bc541c06c000000002118280200835800160205004011528c1b00000011301401005800d7
  | 8, 2, 6 => 0x21c081404808021706c000fc0c0705004010e0360007e022382802008701b00012114081404808541c800030081401005361706c00000040a008021c7c035c0000228102802008981ae00022380a1400870900d800084a2040a008021c06c00000241901028020085dc00041d8140401150701b0000005004015326c580d7000111c140100438d706c00000040a008022a7e035c0045020500401152581b00006050040115070ec0d8
  | 8, 2, 7 => 0x9134045385004010e4000081401004381730836000b102014280200c201b000000102809040042e0d7000114e143d808022a06c000004502050042f0b835c00045385004010e34c1b00002260280200870ec0d80000000040a008028906b000d4040a0200401150720300c020140401150701b200030103c0501004541c800002ac0453850040106b914081e0a008022a4d8364003b0a008022a0e0b01b0000285004011505c580d8
  | 8, 2, 8 => 0x1a88a1401004541c06c0010e0405850042a0e0360000401006d4a40e0641b00000010280200a912c0d700000081401004552506b800081401004547d2f836000240205004011507171018020782809008a8380d9002c4081417804544806c00030040a020022a0e03600006020501208008a83900006010280152070900d800000084f0a008026706b80000040a008021766035c00b1020142801151201b000001140814048082e0d7
  | 8, 2, 9 => 0x81e0a020021706b83008ac02808022a0e03640000120109e14010042ee000001028020085cec0d70021c1c040a008021706c00018870a008022a0e036000060229c28020085c1b0000000802a40e064580d7000f4081e0a004541c06c00000b102238280200835c00040a00802a60e17c1b0000001028020085cbe0d700000080a27850040106b800000405050040113035c0000000900814010045ac0002260280200871a60d8
  | 8, 2, 10 => 0x90081401004541c30c000080904004541c0c836000044701428020085c1b000588100a14010054c0d8001140802178a8381906c000081401004541c8b0360009a0201428010e1201b000020500401520a92c0d80058408980a008021c06c000000f06010280200835c00000205004010bae01ae0002050022a0e120c20d80000048e70205004011538001c06028500401150720001401004549b6a0b01b000000101414010042e0d7
  | 8, 2, 11 => 0xc03014040115071c0000000102817139201ac00121f818040a008021c80016c0c0401004541906c00008ac4705004010e036000db020500401150701b00000000a8040a008020d6
  | 9, 0, 0 => 0x10280200a9038d706c00000040a00802d80e035c000002008022a458641ae6a030102802008a8380d90000008a70a00802c806b8000c044c05004010e0360600c020500401150701b2000009008140100454997000100a1401004548b06c000080b0a008022a4d8360000058810280200a981ae000009008140100438177000102802008a838cc06c00000044c05004014c835c088e4c0500401150701b20058811301401004540d8
  | 9, 0, 1 => 0x8980a004384806b800081e0a020022a0e0360000000010280200b1c1ac000009134040a008021c7000102802008a8387606c00134045385004010e03600004470142802008701b00002050040115071a80d800030081401004541706c21c1c040a008022a0e03640c04538500401150701b20000010280200871a60d700010160501004541c06c000081401004541c2f836000000205004015222c1ae000b0114e1401004540d8
  | 9, 0, 2 => 0x26808980a008021c06c01808980a008022a0e0364000c02050042a0e09c1b00002549301401004380d80000000040a008022d06b0001c040a020022a0e03607a0e020500401150701b200000900814008a83848707010161401004541c06c802e69a0205004010e0360009a020501002008701b00002050040115071700d80000048040a008021c8438000814048085e2a0e0360009a0205004014d8701b00005850040115070580d8
  | 9, 0, 3 => 0x2c40814010bc022a06c00000e702050040115035c00005881028021509c1ae0012268081401004541c80000048044c05004010e38111c050a008022a0e036400b1020142802008a81b00002052e802008a9360d8000002802008a9162c06b80008400a008022a0e036018040a0240401150701b200000102802008a9be0d7000000814010044c1706b8000c040a00802a60e036000000301028020085c1ae0c02050042f008a8380d9
  | 9, 0, 4 => 0x2c408140100454a306c010287b04008022a0e03640004a8a9c2802008a81b016588102802008a8380d9000111c1401005481c06c00000b102050040152035c00040a008022a0e1101b00002260280801004380d80000000040a0042e4806b00000044c050040187035c00240229c2802008a839000002c40802008a8320d7002c4081404808022a06c00000000205004017e835800044c05004014d8701b00006010280200968380d8
  | 9, 0, 5 => 0xf4081401004541c06c00162040f0500401150360000012010280200a9838e000000048040a008021760000008a70a008021706b800000477050040115035c000002008021c0b8641ae00020142802008a9320d800000fc040a008021c06b80048044c0500401150720004502050022a0e1201b000002680814010042e0d70021c081401004541c06c00008050a008021c0b8360000c020140401150701b000002c4081401004b40d7
  | 9, 0, 6 => 0x814150704e4806b81158050a008022a0e0364000402850022a0e1201b018020782802008a8380d900001340453850040106b80000040a008022a6a035c009a020501202008701b00003010280801004541c8000180802008a8381906c000009a02050041c13835c00000205010020085c1ae00020782809008a8380d80011408980a008021c06c0111c1401005482a0e0364083b0a0240401150701b200280102802008a8380d8
  | 9, 0, 7 => 0x101002008a8381906c000081404008541c13836000001201004011507032e0012010280901004541c800268081401005481c06c000002402050042a0e09dc009a02008022a0e0641b006020782802008a8380d9000008a040a008021706b80000af0205004010e035c0000022382802008701ae0000010022a0e120320d70000064040a008021c06b8115814010bc022a0e036400040a0bc022a0e1201b0003f0102802008a8380d8
  | 9, 0, 8 => 0x1028020085c1ac00350102802008a8380d80000000040a008028006b114081e0a008022a0e03640000000c80814010041ac00000102809010042e0d7
  | 10, 0, 0 => 0x814010042e0d6000102802008a9320d7000102802008702e0d7000102802008a8380d7000102802008a9160d7588102802008a8380d8020500401520a8380d8020782802008a8380d800010280200968380d700010280200a90380d7000114e1401004540d700010040115070320d7020501202008a8380d802050042f008a8380d8000102802150704e0d7020142802008a8380d8
  | 11, 0, 0 => 0x102802008a8380d7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 85
  | 10 => 76
  | 11 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000f007fffffff80000000000003fffc0003fffc0000000000001fffe000000000000000000fffffffffe1ff0ff8000000000007fffff8000000000000003ff8003ffffffe1ffe0001ffc3fe1ff
  | 0, 1 => 0xf000ffffffff001e00f0000007fff80007fffff8003fffc000000000000000000001fffffffe00000000000000000ffffffe000ffffffff8007fff800f007800000000000003ffffffffffffe00000001fffffe000
  | 0, 2 => 0xf000f000f000001e00f0078787fffffff878f1c78e0000000000003c00003f8000000001fffe0000000000000ffffffffffe1fffff80007fffffff800f000003fffffffc0000000003c01fffe0001fffe000001e00
  | 0, 3 => 0xffe1ff0ff800000007fffffffff80000003fffc03fc3f80fc07fe1e1e1e1e1e01e3c71e38ffff000000ff0fe03f01fffffffff8000000f000003fffffffc0003ffffffffe0001fffffffffffffe000
  | 0, 4 => 0xffffffffffff001fff0007ffff8007800000f0078003ffc3c3c0003ff87fc3fe0001fffffffffffffffff0000ffffffffffffff0ffffff80007fffffffff87ffffffffffffffc07f03f800000000000001e3c70000
  | 0, 5 => 0xffff00000000ffe000fff800000007f8000000078003ffc3ffc3fffff87fc3fffffe0001fffffffffffffffff0000ffff0f1e380007f807f807f80780fe07f000003ffffffffc00003f800001fe000000003c00000
  | 0, 6 => 0xffffffff0000ffffff0ffffff80007fff800f000003fffc000000000078000001e1e01fe0001ffc3fe1ff00000000ffff000000f0078007ffff800000f007803ffffffffc000007803c000001ffffffffffc001fff
  | 0, 7 => 0xf01fc0000000078007fff8000007803fffffffc0003fffffc0001ffe00001fffffc3fe1ff00000000fffffffffffffffff80007fffffffff8003fffffffc0003ff87ffffe00001ffe0001ffc3fe1ff
  | 0, 8 => 0xfff00ff0000ffe1ff0ff800000007fff800f0000000003fffc0003ff8003ffffffffffe0000003ffe000ffff00000000000000f00000000007ffffffffffffc000000000000000003c01ffffe1e1fffe1e3c71e38
  | 0, 9 => 0xf000f000ffff001e00f007fff80007ffffff0fffffc3ffc00000003ff87fc3fffffe0001ffffe03f80000fffff000ffff001ffff00000000000000000f007803c3c3fc03fffc007803c01fffffffffffe000001fff
  | 0, 10 => 0xf0f0000000f0000007fff8000000f000003c3c3fffffffc007803c000001fffe0000000001e00fffffffff000001e00f007f807fff8000000f000003fffffffffc03c07f03f81fffffffe0001ffc001fff
  | 0, 11 => 0xffff0000fffffffffffffffff800007800078e3c3c3c003fc00007803c01fffe0001fe00000001e00fffffffff0f00f1e38f1c000000000000780fe00003ffffc3c3fffc007803c0000000001fe00003c00000
  | 0, 12 => 0xfff0fff0000ffe1ff0ff80007fffffff8000007ffc0000000000003c0003c71fe01fe01e000003c01e000000ffffffff0f1e380007f807ffff878000f007803fffc00000003ffffffffe0001fffe0000003c01e00
  | 0, 13 => 0xffffffffffff000000f007fffffffffff800f007800000000000000007800001fffffffe0001e03f800000f0f000000ffffe1ff0ffffffffffffff8000000003fffc00000000007803c0001fe1ffe1e1fffc3fe1ff
  | 0, 14 => 0x1e00f007fff80007fff800fff8003c003fffffffc007803ffffe01e1e1fffe003c01e00f000ff00f0f0001e00f00078787ff807ffff0ff87fc3ffc0003ffffff87fc3ffe001ffffe000003fffe00
  | 0, 15 => 0xf0f0ff00f000001e00f007f807ffffffff80fe07f000000000000003c0003c71fe0000000000000001e00ffff00000000fffffffff80007fff80007fffff87fc00000003c3c000780000000001ffe01ffffc3fe1ff
  | 1, 0 => 0xffff0000fffffffff80000000007ffff0ff87fffc0000000000007800001e00000000000003c00000ffffff00ffff001e00f000000000078000000007803fffffc000000007800000000000000000000001e00
  | 1, 1 => 0xf000f0f0f0f0001e00f007fffff807ffff80fe07f03ffffffffc000007fffc0000001ffe1fffffc3fe1ff0000000000000f1e380000000000007fffff0ff87fffc03c3c3c000007803c0000000001ffffffc3fffff
  | 1, 2 => 0xffff00000000f01fc00000787878780007870e3871c3ffffffc0003ff87fc3fe0001fffe1fffffc3fe1ff00ff00000000ffe1ff0ffffffffffffff800f00780000000003ffffff87fc3ffffffffffe000003c01fff
  | 1, 3 => 0xf0f0fff0000ffe1ff0fff8007f807f80000f0078003c3c00000003c3871c38ffffffe01ffffe03f81ffffffff0f0f0f00f1e38f1c7f807fffff80780fe07f003c3c3c3c3c3fc3871c38ffe01fe01ffffe03f81fc0
  | 1, 4 => 0xf0f0f0f0ffff0f1e38f1c0000000000007800007f00000000000000007800001fffffe01fe01e03f81fc00f0f00000f0ff0e1c70e3800000000000780fe07f000003fc000003c07f00001e001e1e1e000003c01e00
  | 1, 5 => 0xffff0000f01fc00007fffffff80007870e3ffffc003c003ffffffffffc01fffe0001ffffffc001fff0f0f00ff0fffffe1ff0ff800000000000780fe07f000003fffffffc3c0003c7000000001fe01e00001fc0
  | 1, 6 => 0xf000fffff000fffe00fffff8078787878000f00780003fc00003fffff87fc3ffffffe001fe00003c01e00fffffffff000fffe00fff80007fff80007800007f03c3c3ffffc3c03c78e3c71fffffe01e1e0003c01e00
  | 1, 7 => 0xfffffffff0e1c7fff800000007878078f1c0003fffc0003fffc3f80fffffffffffffe1e0003c01e00f0fff0f0f0ff0ffe3ff1f800000007ffff800007f03c3c0000000003c0003c71fffffffffffe000000000
  | 1, 8 => 0xf000ff00f000001e00f007ffffffff878078ffff8e3ffffc3c000003c0003c71fffe0001fffe000001fffff00ff00ff00001e00f00780078007fffffff007ffffffc0003ffffc3871ffffe1ffe1ffe1e01ffc7fe3f
  | 1, 9 => 0xffffff00f000001e00f0000007fffffff800fff8003c003ffffc3c0007803c0001fe01fe00001fc07e03fffff0000fffff00000fe07ffff8007ffffffffff8000003fffc00003c78e3c71e001e001fe00003c01e00
  | 1, 10 => 0xff00ff0fe03f01ff80078787f80000f007803fc03ffffffffc07ffff8000001e1e1e1fe1c38e1c700ff000000ff0fe03f01f878007800787f800e0070000000003fffc3c0003c71e001e1e1fffe003c01e00
  | 1, 11 => 0xffff000000000f0000f1c787878787878000f007803fffffffc0000000003ffe0001fffffffe1ffffe03fffffffffffff0f1e38f1c78787fff800007800078e3c3c3c3ffc3fc3ff8ffc7ffffe00000001e00001fc0
  | 1, 12 => 0xffff00000f0000f1c00007878000007800078e3c3c3fffffffc3c78e3ffffffffe01ffffe03ffffc000000f0f0000f0e1c70e3ffff80000000078f1c0003fffc0003c3c03c0003c71fffffffffe00003c01e00
  | 1, 13 => 0xfffff000ffff001e00fff800000007fff878f1c0003fc03ffffffffc07f03ffe00000001e1e01e0001e38f0f0f0fff0f00ffe3ff1fff80000000000000007803ffffc3c3c000007803c0000000001ffffe03f80000
  | 1, 14 => 0xffffffffff00f01fc0ffff87878007878000f00780003fc03c003c03c00e00700001fffe00001e3c70000ffff0f000f0ff001c00e07ffffffffffff80fe07f03c003fffffffffff803ffffffffffffe01e03ffffc0
  | 1, 15 => 0xf0f0f0f0ff00001e00f007f807f87ff87f87fe3ff1fc3c3c003c000007803c01fffffffe0001e1fffe1c7f0fff0f0f0f00ffe3ff1ff87878007fff800f0078000000000003fc3f80fc07ffffe0001fffe1ffffe03f
  | 2, 0 => 0xff00000fe03f01fffff878787807800e007000000000000003c78e3c71fe01fe01e1e0003c01e00fffffffff0f00f1e38fff800000007fff800fff8003fc3ffc3ffc03c3ff1ff8fe001ffffe001ffffffe00
  | 2, 1 => 0xffffffffff00f01fc0fe0780078007878000f007803fffc3c3c0003c3871c38ffffe0001fffe1e0001e38ff00ff0fff00f0ffc7fe380007f800000000f000003c3c3c3c3fffc3c78e3ffe01fe01fe01fe1fc07e03f
  | 2, 2 => 0xff00f0f0ff00001e00f000000000000007ffffffffc3c3c3c003c3fc00700381e001ffffffffffffffe000000fffff0f00f0000f1c007f807f807807801c00e3ffffffffffc3fc7fe3ff1ffffffffffffe00001fc0
  | 2, 3 => 0xf0f00f0000f1c787800000000078f1c0003c3c3c3c3fffc007803c001e1ffffe0001e1c38e1c70000000000000fe03f01ff800000000000000007800000003fffffc3f80fc07ffe01e001fffe003c01e00
  | 2, 4 => 0xfffff0ffff0e380007fff800007f01f80fffffffffffffc3c78e3c71fffffffe0001e00001fc000000000ff00f01fc00007fffffff8000078f1c0003c3c3fffffffc3c7fffc71fe01e001fe00003c01e00
  | 2, 5 => 0xf01fc0fe000007fff8000780fe07f00000003fc3fffff87fc3fe0001fffffe01e00001fc0ffff0000ffff000000000000078780000078f1c000000003ffc3c3fff87fc3ffe1e1e1e1e000003c01e00
  | 2, 6 => 0xff00f000f000001e00f0000007fff80000000007ffc0003c3c3fffc3c78e000001fe000000001fc07e03fff00f000f0f0001e00f0000007fff80007870e3fffffffc00003c3fc3871c38ffe01ffffe000003c01e00
  | 2, 7 => 0xf1e38f1c78787fffff80000f00780003fc0003fffc3f80fc07ffffe00000001e1c38ffff0fff000000ffffe1ff0ff800078780000000f000003ffffc003c003ffffffffe0001ffffffffe1fffe1c7
  | 2, 8 => 0xff0fff00ff00f0ffc7fe380007ffffffff80fe00003ffffffffffffc07f000001e1e0001ffffe1c38e1c7ff0000000000f00000fe00078007f807807801c00e3fc0000000003c00003f81e1e1fe01fe00003c01e00
  | 2, 9 => 0xf0f0fffff0f0fffffff1c000000007f807800007f03c3c3ffffc3c3fff8e3ffe00000001ffffe03f81fc00000fffffffffffffffffffffffffffffffffff8003ffffffffc3c03c78e3c71fffffe01fe00003c01e00
  | 2, 10 => 0xffff000000ffff8007fffff80000f007803ffffc003c003fff803fffffffe1e1fffe1e3fffe38ff00ff00ffffffffffffffff87ff87fffff8ffc7fe3c3c3c3c3fffffff8e3fffffe1ffffffe1fe3ff1ff8
  | 2, 11 => 0xf0f0fffff0f0fffffffffff807f807fffffffe07ffffc03fc03fffffffffff81ffe1fffffffffe3ff1ff8ffffff00ff00fffffffe078787ffff800000f0078003c3c3c003c03c00700381ffffffffe1e1ffffffe38
  | 2, 12 => 0xf0f000000f1e380007f87ff807f87f87fe3ff1fc3c3ffffffffffffffc700001fffe1e1fe1c38e1c7ff00ffffff00fffffffe0787878787ffffffffff8e3fc03fffffffffffffff81fffffffffe01fffffffc0
  | 2, 13 => 0xf0f0fffffffffffe38ffffffff87878787fff1c7fffc3c0000000003c0003c71ffffe1e1fffffffc71ffffffff0f0fffffffffff1c7ffffff87ff87f8ffc7fe3ffffc003c3c0007803c01fffffe01fffffffffffc0
  | 2, 14 => 0x1ffffe1e1e1e1ffffffe38ff00ffffff00ffffc0fff80007fffffff8000000003ffffffc3fffffc7fe3ff1fffffe01ffffffff81fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdcccffffffff776edbf6dffffffffe666666cdb66dbffff3333fffeaad5b6adb1111fffe888888912489244444777ffff6664db26d9111111111117fffff8800444444444447ff8803fffffff1777111199a36d1b6
  | 0, 1 => 0xfcccffffffff777edbf6dd5557fffb3337fffffaa4bfffe222222222244922499999fffffffeccd9b6cdb55555555ffffffe649ffffffffe667fffdddfb6fdb4cccccccccccffffffffffffff55555555ffffff324
  | 0, 2 => 0xf000f000f000111e00f007e7e7fffffffbfbf7dfbec444444444447ff8803ffe88888889fffe4448924490000577757776660db66df6667fffffffbbbf6dbb6fffffffff7333776edbf6dffffb999ffff776edbf6d
  | 0, 3 => 0x333333337fffffffff99262223fffd11dd19a26d137e1e1e1e1e1e03e3c71e38ffff888888bb8ab12d896fffffffff6666eefdb6edaeeeeeeec0003776edb76dddddfffffffffffffeedb
  | 0, 4 => 0xeeeeeeeeeeee001dff0007ffffc447c444ccf927c902cec2c2c000323069834c0000eeeeeeeeeeddb6edb000067776777666cdb06db3bb800055ddd55ab685b7ffffffffffffffffffffe444444444445fffffe200
  | 0, 5 => 0xffff99999999fff324fffaa002a2a7fa21a832079403ffc3ffc3fffbb87fc3feeeee00017777776edb76dffffececffffbfbf7dbb6ff807f807f80788fe07f037733ffffffffddbb6ffb75151ff10c800b23d40a80
  | 0, 6 => 0xabbbabbb0000ccd9b60db7ffff6667fffdddfb6ddb7fffea222a222667c9264806060066000109822c11654445444ffff332649f24fc447ffffa222aaf497a4be223e223c000447803c01bbbbffffffffffddb7fff
  | 0, 7 => 0x222222222222ffffff1006eeefe667fffddd724fdb7ffffffffbbbbffffff76c0eee000017775542da16d77777777ffffffffffffffffff7777fffffffffddb66eee6eec00033306db36c000006660000888124092
  | 0, 8 => 0x3bb00bb00008cc13609b322232227fff999f2499266667fffd5557ffaa4bfff55555554000000336c000ffff98889888999324f920000000019999993249924444444444447ff8803ffffffff9f9ffff7f7efbf7d
  | 0, 9 => 0xf444f444ffff333e49f24abbb80004dddd550b6d5b40ccc00000002220490249ffffdd99fffff77fdb76df666f000faaa111f6df001800199998002aaf497a4bf3f3ff33fffdecfba7dd3bbbbbbbbbbba000001dff
  | 0, 10 => 0x55445040f8f8930608f8454447fffb2222aaf492a4bf3f3fffffffdfdfbefdf73111fffea888aa9525e92fffffffffcccdddfb6fdb7fe67ffff6766bafcd6e4bffffffffff33f77fdbfedffffffffbbbbfff76dfff
  | 0, 11 => 0x33330000554a925497fffffffee6e6feddb7efbd3d3d203fe20e47983cc1ffffb9b9ff997b2ec9f74fffffffffcfcdfdfbefdf110011001100788fe00803fffff3f3fffefefdf7efac8c8c801ff10723cc0640
  | 0, 12 => 0xbbb0bbb0000ccc1b60db00002aaaaaaa800000336c444444444447ff8803ffffe01fe01f801a23f01f80ececffffffff7f7efb76dffe67ffffe7e6bafcd7e68cccc00000002664c926497777fffee889bbbf6dfb6
  | 0, 13 => 0xffffffffffffffffffffffffffffffffffffffffffc88888888888bfffffc401ffffffffdd99fbbfedbb603030000003382a10d086fffffffffffff77efff7fffffeeeeee223777edbf6c01760f7e0e0ed9c1ee0f7
  | 0, 14 => 0x300030003333333e49f24b33300005555000ab68003c003d557d554447803db7ff99f9f9ffff6e7eb3f59f840ff44f4f4531e88f44058585bf803be370cf867d1ddd1113fffeaa95b4adbe001e445e000223d25e00
  | 0, 15 => 0xf8f8ff88f480591ea0f507fe67ffffffffbbfedff6c4040404040407c0803c71fe8930013131262601f08ffffbbbbbbbbfffffffff800011998000222449024981019913d3d14c7a20c10000006ee00ee8cc13609b
  | 1, 0 => 0xbbbbffff7777fffffffff8000000000198110048027fd12a002a2a24c7c22601f11155554000aabd25200ffffffccfffffbbfedff6aaaaa8007c444cc3007c93ffffff33b3b36e7eb3748200020002000220401e00
  | 1, 1 => 0xf0c0f0f0f0f0171e18f0c7fffffe67ffffddff6ffb7eaabeaabc000447edbc0000000eee0eeeccc1b60db2020202020201f1e381000000000001999110248127fe23e3e3e102547c43e20000000002666444092449
  | 1, 2 => 0xffffaa88aa88f99fe49920585858580006060c3061a2eeffffd11133326d936d1111fffe8eeeccd1b68db0033000000000880240127e667e667e66088f00780111111113fffc889124893f333f333e000223c01fb6
  | 1, 3 => 0xb0b0b3b0000c4c1960cb7e007f807f80388f607b000c0c00000002020410209feabfe01ff33e23f81fedfffff8f8f8f89f9f3cf9e7fc47fffffa27aafe97f483c3c3c3c3c3f83871c38ffe89fe89ffffe67f93fc9
  | 1, 4 => 0xf4f4f4f4ffff3f3e79f3c8880088008807881007f00800080008000447800401ffffff11ff11f33fc9fe4070700000b0ba0a1450a29999998019807ccff27f92aaabfe219803e67f91501e101e1e1e0802a3c21e10
  | 1, 5 => 0xaa88ffff6644f55fd25494dcdcdcd80006060c366dbd99bd99bffffffffffc93ffffbbbbffffffeedbfff070700770b7fa6e15f0af9980199999807aafe97f4b7373fffffffdfdbb6fdf6aaaaaa01ff11f30c81fe4
  | 1, 6 => 0xf999fffff555fffe92fffffe67c7c7c7c4b8f8c7c6001dc00000eecaa81b40dbfffff911ff11733ec9f64fffffffffdddffffb6fffccc47fffaaa27aa5497f4be3e3ffffd3d17d7aebd75ffffff99f9f9b73f59fac
  | 1, 7 => 0x575757576060c366db03033337a7a2faf5d182155dc000266ec2a80b6adbfffffffff9f9bfbf7dfbef0f7f0f0f0fb1fbe3df1eaaa22aa27ffff99324ff27d3d242426664fcc883cf3999999999998000000000
  | 1, 8 => 0xf800ff00f400511e80f407d7d7d7d78780f8fdf78e3fffff3f37776feecd3efaaaaa0001333200000156dff00ff00ff00f11fc0fe07aaafaaaffffffff24fffd5d5c00026e6e828516adbe1f7e1f7e1e03fbc7de3e
  | 1, 9 => 0xffffff88fc88d99fa4fd200003333333300066d8003e323ffffd3d15d7a6bd3401760176000019806c036ffffddccfffffbb76dff6ffffff777ffffffffffdb6e2e3fffdddddfdfbefdf7e801e801fe00623c81e40
  | 1, 10 => 0x77007706601b00dfa407a7a7fa21a8f287943fc03fd9bfd9bc47f6ff8000000e0e0e0ec0c1860c30077000000bb0aa02d016878207820787f010e0870551515153fffcfc9927cf3e989e9e9fffe6e7cb3e59
  | 1, 11 => 0xffff989898989f9324f9e7878787878780f8f1c78e266666664000000000336c0000cceeccee0cd9b601bffffffffffffffffffffffe7e7fffeeeebfbd597befc3c3c3dfc3dc7df8efc77ffff33113311f32649fe4
  | 1, 12 => 0x9898ffff54545f4a92f5d48487a7a2aaa9f950879e7c3c3d7d7d7d47c78e3df7fecdfe01ff55e23fdbfc00000030300004040820417fffd45454544fcf9e4c93ffff7777f3f37f5cb3f7dffffffffff99fbbfedff6
  | 1, 13 => 0xf555f000f999111e00fb6b23232327fff9f9f3c9927fc03fd57fd57c47f03fb6a0a0aaabe9e8be8c11ebaf0f0f0f3f0f01f5e3af1d7fc44c4c4c004a89807c43ffffe3e3e322767cd3e68cc88cc89ffffe67f92649
  | 1, 14 => 0xff99ff99ff00f11fc0ffb7878786078780d8f1478a003fc03e003e03a00f00795151fffec8c8bebd74a92ffff8f8c8f8fe8b1e58f2ffe67fe67fe6788fe07f03f777fffffffffffb6ffffff55ff55fe01e23fedfc0
  | 1, 15 => 0xf4f4f4f4ffcc3d1e70f387f807f83ff83f8bfe1ff0fc3c3c203c200647883c4157575756000181b36c186f0f3f0f0f0f01f9e3cf1e7a7a7a627fff9d9f34f9a40000000000cc088024012ccee00015576156ada02d
  | 2, 0 => 0x3300000440120097fffc7c7c7c67468f34798c0c0ccccc0c17d7aebd75fe89fe89f9f9a63f11f88f9f9f9f9f0f01f1e38fdf0000000011110002248003fc2ffc2ffc03c77f1bf8df555ffffeccdffffffe92
  | 2, 1 => 0xff88ff88ff00f11fc0fe0782078207878098f047823fffe2e2e222323469a34dffffb9b9ffff7f6edbf7dff00ff03ff00f15fc2fe154007fa23232298f442a03c3c3c3c3c7c47c78e3cf201fe01fe01fe1dc07e03f
  | 2, 2 => 0xff88fcfcff44b51f50fa800000000000008810008003c3c3c303c3f82871438bfdddffffffffffffffedbddddfffffcfcdfce9afdf007f807f807e07601f00fbfffffffffff3ff7ffbffdfffffffffffffffffffff
  | 2, 3 => 0x55555050f8f89f8608f9e7c7c555550502faf5d4883d3d3d3d3fffcfcf9e7cf31717fffe888989932c9960000000000000000000007c444cccc8002aa9007a49111111dffffc99916c8b7fe89f889ffff667e93f49
  | 2, 4 => 0x2323202449020c4447fffa222222449224bf3f3f3f3f3f07c78e3c71ffffffffbb99fbb76dff666666600ff88f99fe43207ffffffff6766fefdf6edbc3c3dbdbdbd87c7befc71fe01f801fe01623e81f40
  | 2, 5 => 0x330033003333f33fc9fe4ddc47fffbbbbfbbfedff6c000001dc0ddc99816c0b7bbbbffffff99fb9da5ff644440000888800000000055557c7c30304fcf9e284000001cdc1c1d91834c1a7e1e1e1e1e1803a3c61e30
  | 2, 6 => 0xff00f800f800911f00f80000008888000000000224bbbbbf3f3fffefefdf5cb2006600000000110048024ff44f840f8f8931f08f84000009898000202041224bfffe22222e2ea2c5962cbff11fffff889aabf25f92
  | 2, 7 => 0x3333303030309f9f3cf9e7e7e7fffffe63eaf797bc911dd1113fffcaa91b48da2626000000010102091240377000000bb8aa12d096d0407a7a33221a8f282843ffffeeefeeefffffffffe0000cecececec0d9b60c3
  | 2, 8 => 0xff03ff00ff00f19fc4fe277667ffffffffbbfedbb6fffffffffffffffffffffe8e8e8889ffff454a9a54dff8899999900f55300fe9007c007f807a07201d00ebfd1264026667cccc03f93f9f9ff11ff10f23dc1ee0
  | 2, 9 => 0xfafafffff6f6fffffff5d2a802aaaffa27aa3207f4be7e7ffffd7d7fffaebffeeeeeee89fffff77fdbfedfffffffffffffffffffffffffffffffffffffffffffe3e3e3e3c3c07c78e3c71ffffff11ff11f33fc9fe4
  | 2, 10 => 0x1111000000224fe447fffffa23aaf697b4bffffe667e667fffc93fffedede1e1f5f43e3efbe38ff77ff77ffffffffffffffffa7ffa7fffff9ffcffe7d7d7d7d7fffffff9e7ffffff1ffffffe9febff5ffa
  | 2, 11 => 0xfbfbfffff7f7fffffffffffaaffaaffffffffe4fffffd9bfd9bfffffffffff93fff9fffffffffefff7ffbffffffaaffaaffffffff27c7c7ffffa622eaf597ac83c3c3c203c23820710389fffffffffdfdfffffffbe
  | 2, 12 => 0xa0a0f4f466663f3e795087f83ff807f85f8dfe2ff17fbfbffffffffffffffdf71111fffe8e8ec8d1a68d3ffaaffffff66fffffffe97b7b7b7b7ffffffffff9e7ffbbfffffffffffffffb7ffffffffffddffffffff6
  | 2, 13 => 0xfdfdfffffffffffefbffffffffcfcfcfcffff9e7fffe3e2666642417d4883d75fffffbfbfffffffefbffffffffefefffffffffffbefffffffc7ffc7fcffe7ff3ffffe323e3e26e7cb3e59ffffffddfffffffffffed
  | 2, 14 => 0x1fffff5f5f5f5fffffff3cff99ffffff55ffffd2fff8000222222220000000003fffffff3fffffefff7ffbffffffbbffffffffdbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 85 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 85 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 92
  | 6 => 1131
  | 7 => 3970
  | 8 => 3157
  | 9 => 570
  | 10 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3c9f640a3b7ff25b3b55e87a3ab71d303988f1e738f1b06137b2781e36fd224432cabc6d32401277301204d3300993992e5743102b076ca42a7e9a95295697d9290f725d27a7334f25e13a2925bcb53b25a5720724e6f20e2480f2a2230a2817221f004821f52dc221cfb91721c2e5d121562b1d211b90d01ed025ab1d5e28f61b8b9c6c1ab9fba11913160718bf26da1888fdb7170acf1016e3a9a114c2bcfa12f8fcc4126384cd1215983a11a1b7181124d9c010c3e7cf101caae10fbaa8920dde59600c0a1dfd09ac932f0907871b0742c7ca06d940bb067a505105a3ce46052d516d049baea9031cc98e02c23a2501df18be018f6e33009b203e007a7fc2
  | 5, 1 => 0xcd34a443bd7c3fabbb937195a58d23f59eb7b52592e99b3b90ca420f86ca49b58302f625763e3cf5719785cd6826e93f64df77b96430361862889a4c5fb90cfc5f4dc0d25e5ee2745c308f455b786458596b94bc58fb15015723b72b55a3474b4c02c5a94719b44146a99ecf43d03f9e
  | 6, 0 => 0x3fd561b03f61b5903f5ae4503ec60ac03dac3cd03cc7ca003c8798e03a329430399715b03957e98039296e10377987b036d5bde03695b5e03445c84034026da033325b0031a4dd0030def0f02eaa75802e9cb1e02e5c8fc02ad19e902a55d3f029c587202853847026a7d91026153e602549724024cbe57024994c30245bb21023bb6aa02325986022d22d90229d7b002109053020d96a601e61b4001d3834701bf36ac01b2fee5018272f201815f690172c96c0154e510014ad0480133b5a70130d7d90123ced5011a42eb0119e5fc00fcf28f00fb3f4e00dcb63f00d007f800bec43b00aea45300a4ae50007d374b006a04120020cb070001f78d000052b9
  | 6, 1 => 0x78a043107853b88078518910784151d077a2a5b0777a1230775d989076d3c67075f5255073cf675072ab25707293b5607251f5006d608dc06cf276e0696080c0691d1d6068efe0e0689bf1d0679d3460676ebc8065b728b064b8e860646e51d0644b5da063869a10632ace0062bcf65062423440607714405e777fd05e2699e05cc012905c4359705bcab16057e0ff2057d045c056c0e76054e2fa4053988b70521fbeb050868ae04e547b404ce7f9904cde18604c93f1404c62b4604c2a8a004bc8db404bbeb1404b3279b04a1473d049b7c23046b2a9d046337860460c51504514883043906d104334b700432a5b0042f9d5404220c8f041daba60407e6a9
  | 6, 2 => 0xbc169a20ba442af0ba297d60b908b2c0b8cf74e0b810d1d0b7672270b6bcc580b3ddbe80b3da0fc0b1b401d0b12bb4c0b10e70d0b09eb660aff4fdf0adbecc30ad931500ac2195c0a9900fc0a988cec0a87e6ca0a6d18460a68c56f0a6587cd0a3a44770a29a1ec0a23becb0a0a612c09dda14009db9fc409d73f3909d2154e09cebd0b09bd7a8709bceedb09ad99d209ab12520998f8c609969dcc0975f49e0973559f096b676e09632ef30962dc920928fb0d0912d8d409004cef08f8524208e73bb908e539ee08e4639708bbddb5088f135c0875977f08571f450852a8df0848949b080425a607f71aa307f12a9907b556ae07b0dbde07ac43210798d6be
  | 6, 3 => 0x1069321d104b33971014cc8f100baf890ffb97240ff727250ff59d770ff1ec880fdc28aa0fd33fb60fcef8910fcd6e830fc187090fb496f50fb2fca20fa5066c0fa4157d0f93cb9d0f8804a50f8260210f7f8a340f7d3b2e0f7ba4a10f733e570f68d01a0f6713290f5ab8fd0f51502e0f4990800f416ef00f34e5780f134cfa0f108b240f0b93f20ea058430e9710b40e939a7d0e2d65bd0e24bbc00e1206e00e077fad0e02acf90e01a2a90de918ef0de2b6070dbf92b50dad63ab0d97381d0d85c4c80d38a7350d1d6ac30d13d8080d0557960cb7b90b0ca082f40c8be4840c8712ea0c63aaef0c4b02dd0c2121de0bedab940be71a1e0bdd8fca0bc1acd3
  | 6, 4 => 0x14aced1514a2902a147506211462b383145cd77b145177f414345035142aef5f141a59e314153b4d1409ab5613f1720813a10e761391e2e61382c45e13459be7130f9e5d12f660f212f50b6d12ea9b10128bf1ae12874177127db51712755af8124fa0e31244594512441d8b1241d533123f6d2c12389d3a12340efd122e317b122caf0211fe91b111fa315911d7852811c1262e11ae7af31183da0e11769801117678851172e7e81171703f114f002f11496d85113ae45c11246440112218d81115a4db110cfa9910fb86c310f1fd8c10ea722010cc056210c62cf610c17d7f10ba7b3210ba6e3410aea47110a545a210a42af910944fa51085f6c21071227c
  | 6, 5 => 0x190a3ad618fc7b8718d38a2918d19c0318bfd774189af613188eab571886890f187125f71861f38c18514f08184c4a5d183a412d1827311a180c246f17f2bdf317a5e59317991e61177ed0ed17634b7717600271174bf13f171dafda171815071717e928170b69e8170790ee17001ec116ce42bf16ac2f2c16a73ae8169cf808168741a51668d5a216562b911650f58f1641b7381635af88161f6c821616c1a915e9247915d3baf115c792a715b8542e15b8491315b7a10e15ae492c15801bf515764a3215673b191560eecf154db8c0153b5e25152e5cac152d5634150f5379150dbd2e1508c9af15027e5214e6478b14d3525d14d13a5814c6634914b758d6
  | 6, 6 => 0x1f55a37b1f4a94f41f388ef41f342b841f182fd71f1540511ef738f61ee227591ed9aca71ec003981ea8440e1e91b52f1e87e9651e5ffa651e2b81901e2ab18b1de9d3df1de216d81dcde2481dbb44d21d8739ce1d7dcc8a1d7173fe1d5a525e1d29a8021cf8fce11cf3d1b61cedfc4b1cc2da251c35df3c1c3394e81c102c3e1be92b141bbdcc911bba24731baf35a31ba739e71b8097821b78adde1b45e5d41b3f76ca1b35b6271b3544981b30338a1b2187201b1f870c1b0f34d61ab8bf1e1ab3bc1f1a9ca9d21a8eda2e1a342d601a05582219f840ca19ef6e8a19ea4c7519bad2d319b0fcf819a773e119a670df1979435619748fac196870691962d4fe
  | 6, 7 => 0x252c96aa251d60e42516833a250b17cb24e2634224d9a54324c6b99a2498d2e724839c2424810fac2475f40924484b71243c6b352439e6732433dc2823fcc1c623f3127723e3172e23c426eb23c1104223acf11d23969bab2381e1902380197923776bb023697964231c7e942317831722fd94fe22d24b6222b0c0e122906f5a2283faba2259c07922558498225522ba21e0219d21dd3d4421d0d5bb21b11b4a21ac1ab521869e34217bc549215d31c221409fe82133cc332115ef7420f195d320ef9d9120daa54b208d89da207fa8142079f82c2066ed51204d81e420469a832032b360202d52af202b22e71fce2e091fb07cb41fa6f68d1fa33c5a1f6306b5
  | 6, 8 => 0x2aada4a92a92f2502a770b2d2a3b53e82a3aa13b2a369c552a3252822a2272952a0c0f6129f756ae29e962f329c1e8182993ab7d296414012946dc3d293bc665292a12a5291163f728da739528d7332128c5630728b2dba728a1f45a2899f400288e8022288a6ffd286bdf36284b14bf282d14d2281c72102807704d280701c027c7f8bd27c4b0c627c42ccb27c3eeaa27c1528e27a07cba2746bda4273f8cf8272fc73b271dab8727198c3527149b4926fb197f26b3dcdb26b097f2269814d92676a6e0266e2c672660fe502650b70a263ae9f52609fcc525c5ce5025c52f8925b9dd2725b0ed9f258658482580390b2572cc1f256b9b092539d15e25317071
  | 6, 9 => 0x30f5eafd30d5e73730ba14493097eb9a306133f1305a8eaa3058fb85302f81a5300993992ff8fdba2fdefcdb2fce54662fa62d6b2f85bc522f7c3c272f7a4dca2f6c2f062f4def962f48c1682ecfc43c2eb633c32ea79f272e9de80a2e95a0132e6974be2e2df73b2e17b6432e0a81fd2d85f6362d6b80ad2d66b4502d51ac3a2d509d562d405aef2d3fa5cc2d3dace52d22b3ba2d1691f42d084c452d068ffb2d01dbf92cfb85a82cc4ec832cb0a5cc2ca1f68c2c9cef772c68a2832c5f8a102c5c186f2c5bbd4e2c51c5e42c4ca6192c46b65c2c38a8cd2bc733072bc5d8952b98d4422b7a8e1e2b6532e52b3b52f42b3556992b205aae2b0dbce62af9c8a1
  | 6, 10 => 0x39dce8c83994da443988441a397a2f7a390f80e73900f7a438f3d79838d44e6838c53095389dff6638892b3c3886cc2f38426c21381e2b4c380d911f37fce08537c9ab7037a06d36379ea71b3743555b370ed81a3704fdfe3704c3da36dfc0693686c54b3669a0fd3665e01c36482daf3647b78d3639c80c3617a2e035fd7b4f35f87c6735ba5af135855d3635614bc0355793ac35156f0e34e1af2f34dd3ca034743c783462fc373419f4d633dfb0a333d2d49833af72c533959df1333c11b63319b1303302d1aa32fdb5a432f1051d3253d33a324ee74c32491c6732268e16321618ee31f961ed31a61ad53199972b317a6d393150486130fc6c3b30f856d0
  | 6, 11 => 0x415897f441179f924095f069408c900c40405a14402a6b2140188d3c3ffb92c73fe5202a3fd7c2fb3fd476143fc2c4943fbf516c3f7a4eab3f4e91eb3f4c14a73f3b1b2c3f2f99ea3f0b57293f01617f3efd26f13ed07ed73ec99b133e94627b3e6739eb3e2d860f3e2118263e1b2eb33e199c8e3dd72f033dcb38523db5b4f83d8ff7a83d58ccaa3d4c46223d4426ed3d305f933d2384393d1a19213d148ff63d0e81783cd05ffe3cd03c653cc0b4993c95cd0d3c1baca53c15d5263be3b2213bcf30253ba4f6563b7b0e233b5f91a63aeb84513acc06fa3abc82f93a9ec1f13a8cb8213a8c55f13a8bbd013a7b6b873a1f96d03a1be89639ed9f4639e75d05
  | 6, 12 => 0x49060fef48fcf6d948e6a64e48b0469f489b0fa54883663d4872d898482dfd24482769d447d43f0b4756c7a3473de7ef473a2ce647342383472681c946f8136d468e4882465222474634c158460265eb45c3305c45b1edcd457a6fc14577538e4576f86d454d63b1452d1975452b4503451836b7450ffee74502959344fa5fd544f6a88d44dae53244c9e8d044c33e4244b8454644a5094744955f56448519b84448e3304436468b4423130d44164aba4410f16243d2af6343d07c1443c95bf943b750fa43b6fcbc438d232743862896431caf6b42e3fe7742b7ba4342aa0f98428da27742843b184228b6544211c7e441a185cf41708437416fa16841659622
  | 6, 13 => 0x545903ac53e2fc4f53da3f9b53c7403053b89298538bf7fb5338d84352dbee0f5276e026520689d651e147bf51b9f8a950d2c01950c5e56c509b69cc508e17495089b18550771715501ff01a5014bb8c4fe32c624fb51a6d4f9abf934f8daf494f750b4a4f45fe644f36d5094efe51a94eed99324ee430c24e6df1894e2abd3f4e18fd314de13ed64dccf72e4da2afbe4d98aa734d287ff94ce69d244c9460574c8ddd284c88dec64c8836724c5cbaa74c36734a4c0dc8c94c0aa02c4bf948554bf0b5454b846afa4b82280d4b710e6a4b6ed5c54b3084574b17a1c44b007f294ab86ccc4a9cb5834a78098a4a73bf3b4a30ba3a49ced758493440c74931cdc3
  | 6, 14 => 0x611f098c6114be366104f6f26071c2c260515c3860163132601231b35fa4b7455f4744605f2c70305f1482f95f145a7b5f04697d5ef9b4425ecd94875eab81ca5e42ac3f5e22961d5dd133905dcae4e35db6b0625d5788df5d5161795d4fc3995d41fc7e5d1c58305c55c4ec5c0428335be6463f5bde2c915bd862b65ba57aa15aeecc095abc43a75a8a4c1b5a5ff8db5a5df29759c372e6597105e859513afe59409de8584671825802103d579b1fd757940eed57834ad8577c36b05775f47a570e82a757058678569503c4565688215609bd4155d7fe0655c0c1dc5585491b5573da4e55612cbc55446d02553a61b3550e45c754dc23a754af0c0d54636038
  | 6, 15 => 0x7421be1373e2c9a173b164ea739d03ea7366e6727305e91e72cd0d6a723a3698721706a7718351d270e09a63700d949f6ee0b6926dcf987c6d5d9f1c6c38b1726c3321eb6c1016a86ba9439d6b9eaafc6b865cf66b652c296b5f58306ae71b166a70b53e69c073a569c0130269b70535697cdb3e68f506136892a1bf688d59a1688bad1168635204685eeabc6816f51767daa969677245c0676b2fab672d3fb56702281166d8bdcb6625c51066181577661740cf656b2451652c0a6864fec12f64dd959964d1ce88646805136400cc3c63bbcd836368eba162d8bfa162bc7ecf629e1424629df5736299f85b62152e1561dfd12a61c9dfff615a47ee6124c6e7
  | 6, 16 => 0x8fe976bc8e5a9b2f8e58353d8e2ce5f18d30d69f8cd6e9d68c977c688acad828895ce4318936491f88d454f988be3787889f7cda8817c52f880d937187fc946d8786115886da2ca18615a63685fdd7c985aac9668568dcb185290144850a860984a159d0847a9ee582f1e1138217d8ff8212497981ee72f381e5e339817bd3de80d07d6e8033d9a38012b18b7f77aa147f3efc217f1bd0f07efeaaca7ed5a75e7ebae05e7e15f27f7d798fe87d70f2d97cdd40747c7e899d7c7d7ed37bebfba57ba118e77b17606b7a2bed597a288aa8782101c577c2b5a8777cc3ec773d2b85771ff34b7645497075cb00967555acf57548548a751708f0747300d874533f96
  | 6, 17 => 0xe227e5b4de2fe626d0a04ec1c6a8c705c556672fc21e08d8be1619a7bd8d7a14bd24c151b7656218b6b0d5c7b412b729b151ca84aeb5c36ead9c0ea4ab6fe134aa4c7c9da9656de1a59297c3a57b0519a270ba7b9f90c0989b32aa37990048b298eba414988984aa97aa899897a054be95d13c509521a06094791c7593a60eca93861bf2938073e39305790992fdb27192f4421a92a2db8e928a492c921f48a491580a7f9126c38f90ff87bb
  | 7, 0 => 0x11212a9011179da010f3abb010c1c2f01086e0a010430680101ae5d00fad28f00f7f11000f7657d00eeaf1600ede90200ecb6e100eba75500e8f1d400e7b5a100e211b000e1d41b00def03f00da374b00d4f7ff00c918fb00c5271300c29a3e00b112c900b0eed200a9003500a2fa4a008932a600882eb90086425a007cb366007b94ab007a9af90075da530073759500735c6c0070666c00700b1a006e0b78006b376b006a0412006807b900667a8e005ba78800599725005739a4005422a3005348ec004e507400484f100044923f004410c4003f644a003e468400240f9d00227d6b0021d792001b10a60016b4d700158ff30014e1aa000b1e820006a321
  | 7, 1 => 0x2337f46022f9368022df530022adb7f021e3c1801fee12301fc564601f6f3fc01f5234701eb8c8a01e771a301e5697301e3e4d301e15b0901dd0fb701dd052301db803101d875cc01d353f301c4ed6c01c2d92001c025dc01bfbb8601bf5ad501bdf8df01bd4d2601b5e07e01b3d98b01afe03601af56ab01aee02701ad7dc101acdcda018e46f8018c0e00018b56970189bfe2018700480185147b017c8ff9017a33b80178a73f017896fd0176511b01725278017173bc016ad95f0160cef0015d7474014f447d014ad0480149ce01013bca8501385b6f0138049c0136a8cb012761f90125c0890121b406011d05cf011b63c9011a024b0119857301142ff8
  | 7, 2 => 0x370e555036093b0035df56d035a33370356c14e03561e82035387530353761f03516c7e0350ee2d034014ac03393a39032ddcaa032b7ded03289b810313daf90311ae3d0301c21202fdd93c02f2f4cc02e866aa02e5659402e171b702dfb56302df0d1c02daebbc02da8e9d02d8922202d84ca302d69ca502cef2a002c751bf02c2c6ae02c178e802bf9df502b7903102b4518102afde8b02aea3b702ae288002a58b5b029777fe0295c0e80294b58b028e72460289a6ce0288a903027e6bce027e1d3a027979fc027720ed026759ff0263a49d025a1f4102584924024cbe57024a68570247ab310243697b024113da023e3685023c26ee0238faa0023603d9
  | 7, 3 => 0x48f1cd1048d75b1048c9bb1047659cb0475b93b0474b6d10473c9f504732ea704731336046ca0d8046ae4770468ab4004505ac4044fc226044a6b21043ea08b043ac95a043a1bdd0439ba800438c6860436824e0430e60a04309eeb04297e800427f3e10425452b04229b65041e03980418c99704115a13040d5c44040c4f490408d5dc04082bcd040699ad0405f6d10401ffa803ff0fd703f961b203f456f903f2459703ea55d503e627fe03d9ebf803d8f29403d8c17f03d089e503cf2f4103cb984003ca973d03c81dec03c73d7003b9731703b8249003abdd5d03a74dc5039cc373039b284e0399da280390095a038ec2cd03773d5d0376f852037564df
  | 7, 4 => 0x58b29f00588a68d058662d30584c99f05827fa905824a45057d78e40576bfb905765dfb0574479a0570abfb056f853c056dcad6056d89ef055ef4e4055b7e52055a94d30557eccd055765c30554803105540993055273ae055238510551fde50551c271054d68790549197d05471a8a053b278f05362ebb0532969d052d153c05278f9c052595850523a7810518e3300513984d0508ced30508a1a304ffa81f04fca46104f8a1c204f6591504ec898604e8ab7e04dbd1bf04da411704ce56de04cdb0c804cc3b6704cafae904bfd16204b6072e04b3a39104b361c404b3545004b15adb04a4cfda04a2d42a049e4094049cac28049ba1670499e70b0494f45a
  | 7, 5 => 0x68113ff067f8f25067e8d70067e2ed70679ba4d0676ebc8067617ac067497d7066ec38b066994030667d86406635ac1065f7f44065f72ef065f1099065d8659065d2289065ce801065054100644cbe30644aa030643cafd06418298063bb2e9063787d806366b8c0630e900062c8e9406280c630620e1a0061eac7f061e9111061bdd13061b48d906178439060f54d8060ec061060df6cf0607c34e06036ab405fba5a605f9474505f076e605eaded805dfc18005dc6f5b05db607105d95f5205d1424c05c77d5605c6640205c2a09405c277bf05bb67d505b5f86d05b3065b05af529905ad73c505ac610e05a2e9d005a151a105a0d26d0591e8dd05913f86
  | 7, 6 => 0x78f7914078caa4f078687260786472607855f9b0783d49707834c94077917340772b245076fa7b5076bf95e076be00e076baf1a07625076075e03ab075a6a8b07599d7f0753e1480753a25c0751c6fa074a28190740f650073f4efb073e5e0b07335960072fcaa1072a85df0725f7b4072402580716e7af0716356e07145714070eb25607058e3306fd1e2406fcac9c06fb119606fadb3706f518d206ef3fe006eac14c06e81a1d06e5870e06e325ff06e26d2806d6852406d20bfd06d0366506c74f3906c21c7006bd71fb06bcccb206bc8b3006b4049806aefa3d06ad118c06a9c0a606a76ae506a3698f06a12315069d5fde0699c9c90693c90b06841949
  | 7, 7 => 0x86e6fb5086d6fe2086c3a180869066e08680d580866c741086580de08647e6408627fbe085f80a7085e5c37085da54e085c593a085b941c08539f7b085206a0084e4a43084e34c6084d265e0847daa1084236a3083f7278083f43eb083b973a0838e100083584330834b1560833fe64082fc018082f71230825947c0822ee59081ec2f2081ebb4f081c92f70815a57e0813bafd08115d81080c9f9607fe9aab07fd2b7507f71aa307f3a4d707f1e5a907efa62307eccf7a07ec97c107e91b6e07e8cf8607e2c35107e0e70407d4dc6807cc565d07c46bc907c2820207b93eab07b8249d07b5f70e07b0546007aa24f8079d06f8079c812a079bf5080798fffa
  | 7, 8 => 0x9e45d7d09dda74f09dc25c709d2ed6a09cb77f409c4d31809c1152609b92b5409b8d61f09b40e9109b2acaa09af131b09ac5da009abff7909ab1252099899b10993f00d0991310a097232360963f5d2095bca460954d369094fdb5c094d9258093cb7220938c523093852f1092db61c09245c4a09194ee50913c068091086de090adc4009088e6208ff049108fcd5a308f2e3a008e82e4b08e66f3408e5d9ee08e52af608e13e6808db50e208db1c9808d480f208c75cda08c5e18e08c4bb5a08c2386c08bdf71c08bc2d0908b25eb708af6ab008ae8b7408a93a28089c900c0896e9c2089601f00894019b088305cb087de503087a70210876940d08727b8c
  | 7, 9 => 0xae800610ae750450ae0bf2f0adefdd60adc108a0ad5ce240ad5c6810ad3ec5d0ad1dc5c0ad0d8d80ac9c3160ac1d41a0abe10b40abd26be0abcbfe50aba0ba60ab0e12a0aa61bbe0a9844ae0a938d400a86b3000a86445b0a82f0de0a790cec0a75bc630a72018a0a7035800a6e173a0a69423b0a5d949b0a5caf440a5104e30a4fd6c80a4bcb250a4bc0360a4adc020a48fbca0a44c3090a407ea40a3fb4200a371eba0a305a710a2fd5260a286a560a2602cc0a1eb3570a1d2ec50a1a357c0a19fa510a0e713a0a0d07970a0991260a081e740a07cb540a05f65d0a01dffd09fce20c09f750f209f349f409f25c4509f01b9a09edfe0909ecbc6209e6671e
  | 7, 10 => 0xc25201b0c1fc6390c0cb2f40c0246b90c0185930bfd30e00bfc68930bf979ee0bf5a4ec0bf1884e0bf0f3620be71a1e0bddb1190bda75390bda01e70bd9a4460bd7e26e0bcebe680bc8237c0bbd9d630bbcd65d0bac7e2f0b99720b0b9753fe0b918e6c0b8faecd0b8cefe40b8668a00b7d96140b7bd4250b733aa70b728fbb0b6faa7d0b6c7e5f0b6bd50b0b6596630b63837a0b60552d0b5b69e80b5a98400b56e4260b536d720b5173990b50ee480b4a4bbc0b4750970b3bfd980b350d8e0b33ebbb0b2dadf10b2caf290b28244b0b248bd70b23d1110b169ca70b0e30900b0c56a20afcf5300af662400af64adc0af5e46e0af51d290af309810aeafcce
  | 7, 11 => 0xd360afc0d3055490d2efd9e0d2e8f7b0d254e910d07c26f0cfecc410cfcdaa20cf9929a0cf67ce80cf38cb40cf090de0cedf5460cebf57e0cea597a0ce839c60ce714e00ce641da0ce506690cd2a1100cd136be0ccd00ee0cccc4c50cc6060b0cc494660cc2b5480cbdf86e0cb878890cb737b60cb3e3760cb27d340cb17a850cb037270cafb4110caefd190caa568d0ca807f80ca67d530ca60c430ca338720ca199390c976af80c96fba80c8fbb570c826d8e0c8144f80c7c666a0c6cfd310c6c4ffb0c63df0e0c6001970c5c166e0c5b91ed0c59809c0c53c72a0c4b7fac0c4a719c0c435d250c426b8d0c3d04dd0c376cff0c3136010c2ce47e0c295b8b
  | 7, 12 => 0xe3dbcc70e3a8cae0e37be630e370ba50e3627ec0e2c02190e26c2a10e250c960e15bbfd0e1419f70e1285a20e0ebdd00e0dbc420e06f0840e011f690e0108580e002fd70df27c0c0deda5810de6a3f10de1899f0ddfed1a0ddc4c4c0dd98d840dd8b0a80dd67db40dd2e50f0dd0d0240dcf58300dcc5c2d0dc7cf3c0dc4debd0dc34b730dc185980dbf91d30dbbccc90db3719e0da73adf0da402790d9de1a60d9d614d0d9a79d10d98fdde0d97d1480d90b1de0d8f85990d8e81610d8ccc440d8a2c5d0d836de50d800ce10d7460c10d6c6bf30d697ea20d6664e50d6326300d576ba70d5541660d5132f80d4cff2a0d4778480d3ef2ec0d3cceef0d3a9a2a
  | 7, 13 => 0xf6396f30f5ceea60f5b38bb0f5767d30f519a7e0f4c529b0f4c3cdf0f451ba90f41b4830f389cbb0f3556580f3338ce0f327ca20f265b5f0f25b75d0f24096a0f22ec060f1ff1d40f1f67bb0f1c71fe0f1a3ded0f165d3a0f0d20a00efd236b0efa5adf0ef778530ef76f630ef64be70eee0dcc0eede1c10eed3e280ee9cb8e0ee7fc230ee608bc0ee5ada10ee1f8590edf0da00ed0298d0ecff23c0ec023df0eb93ba60eb251810eab1fc30ea53da70ea18ace0e9ae28d0e96d5280e8ac7290e7e21920e7d1c240e7ae4040e7ad9ca0e7700080e75e5c90e7378670e73043c0e6cbaba0e6b539f0e611a250e5d86340e5c241e0e52f6330e50d54d0e4efd03
  | 7, 14 => 0x1080256a107c96521079c7c910777ef910701bbb106aa94e1069321d1065b0301064428f10619ab6105e8ec5105c1057105b2ad5105227ac104eab95104b83df104b7f5c10452285103fcb7e103e29711035914e1033bd411032f68b1030dab8102f48a4102ef486102bb5ba102b03951029d25b102985aa102750161023c85f10228119101eab2d101d89f81013845310105758100d0e0f100790cc10012d920ffc87d50ff82ba00ff6e6d10ff59d770ff32a860fe8b4270fe83ce60fe77f960fe207da0fddb04c0fd82aa60fd7d11b0fccc2e80fca9b900fbf0c0c0fbe8fa30fb9f7e50faed0db0fadcbb60fa77d180f97230e0f92f5550f8c5ddf0f6ffa9f
  | 7, 15 => 0x11ab880411ab490111ab0fc811a8fb9d11a1d285119f03d0119cbd2b119a85a911972bc1117b0da2117aaa4911780b8311742bc8116db0c21169a3c711699de01164d6e7115980721152b78e1151350311506c58114a29d21147e0871145bd3b114270681141a952113e4ea2113bef121137efee1129facb1128137a1125e3c1111e915e1118bb7b1113f92e110f3f4f10fdf09910f9d77410eb5fa010e6f1d010d9fee910d9595910d7c80b10d11ae710d065f710d04f6310cb555110c71f0010c61fff10c570b910bd0f1f10b9f26210b766a510b6ff4b10ac8be210ab7f8a10a558ea10a3cfd4109bab8d109a63f7109801061097ffff108e1522108535ca
  | 7, 16 => 0x12dc27bf12d7a66f12d0059b12cb1d0512ba27b312b62a7c12b21e6e12b1c89812af3a3812ae07c712a8306b12a4174a129eb84c129dfb6c129b7e61129968b11296dc3c1295cc561294518b128b24b21286bd13127e93661279ba0e127979f51271df1412710d51126e688f126df29e126be41312623b4512612a98125e64191253e24d124fa0e3124eeabf1247b026123520d61234b0ef122674361224a6dd121e9f70121ad54d121a4f3b1217b2cf120796f711ec638a11eb353511e6e72611e4649811e428cd11e1814211da156211d6897311d49a7111c7fe8d11c7b0c211c30d1111bfa18011bc617011b4984311afeca811ac4cbb11ac2a2511ac11b7
  | 7, 17 => 0x147994f0146e7e23145b3ba314539d5a144cd65f1449b4d8144841d31443ce8314415da4143d22131439a43a1436b0c11434062a142ce9d9142684c11426129f141f1ad8141d0aa214065bb1140145f313f42cec13f3501b13e9f2f013db22b913d9206113cd7c2413bbcebb13b6757d13b328e713b0f41e13abe01413a93bf813a8e99d13a6d0b613a43dc313a0c52e139cd475139bb7751376526f137416e7136280d3135be284134da33c1349be5b13486a62133f0dfd133b7aa11338ef311337318f1333ac361330cf5c132dffc71328b0ec131ddd1e1319966c1317537f1314de111314d8b61314104f1310a8ca1309fb5012f364f612eca5af12eca3e7
  | 7, 18 => 0x15f9b17e15f5aae715f5935215e5f81d15d9c98215d7ddf015d7206e15d3baf115d333f015cd80d015c950de15be833315b7a10e15aeba9b159795da15936279158e56f5158d13b9158b6332158849c11579fb291578a92d1572a841156c3f15156496e2155fe5fc155b231b15542630154d6cb215464127153ef378153adee7153968d215352be01525b1e415253f5715217a3c151223c614fdc21a14fa65ea14f5c85b14f3b60b14e80e1e14e7dad914ce3c9f14ce074c14cc406614caee7214ca8d4e14bce93c14bb6e8f14b76fdd14b2fd7814ae436814a6dd16149dc723149d587814999d371496303b1494e91c14833b6d14818ff5147fd6ad1479b73b
  | 7, 19 => 0x17836d24178196a4178015eb177abfd5177920bc1773fae71767e46d17676ca017657fe7174d05b91744c0721734ee2217308c54172f4a1d1725cff21723ead41722d6cf1720678517148268170f691b170f093416fc8a8c16eabae116e44e9716e2274f16e1816516d8ec8c16d4d5d516ce5d9d16c9418016c91f3516bb572016ba51a616b8bd6a16b7bc3d16b62c4516a2e8a516a10a92169b05691697ceec16974dc016949ee4168e25c2167ec450167cb70a1675c869167177b91667971d1660773f165f24d716539569164daa681643a12616413b55164040bd1635a63416321164163094af1626b58c162142a2161b3916160ebae5160bf25d15fa8064
  | 7, 20 => 0x18bb53b918ba7ce618b2c24818abf52f18a30dca189e69931897ef8f1894a3ba18834eea18806bb4187a757518792c7c1876d61a1876a481187505fe186ee35418698c511861d332186141ad1859a0c418548b0c184c1c63184328f4183ff2b9183f91e0183ab25518305e00182a9b11181ed171181de43e1810b4db180d8af7180abf3818047c641800fbee17ff6b3d17feb53817fb496a17f9e87817f796c817f479d317f2159b17f0ac9e17e06c5d17df1b2817d8068517d7ef2817d4509e17c4660217c29da117c116be17b2e66617ad6f6517ac0ee317a60e2917a1e0b6179a232517991e611795e8ae17930e431792aa14178c8c4917859dae1783a0a0
  | 7, 21 => 0x1a46793a1a3e59c21a36b2a71a3456ab1a2cd4571a28df6e1a1e4ca71a16ab4f1a0c69461a0574401a03af391a012e661a00f5a91a00da2519fed26a19fdf19619f851c519ee925719e992ef19e8065319e2b78c19d9bee219d9309719d4c09419d1e77f19ce7d7019bc2e6e19ba28a919b477f919a832da19a51145199c78791991335a199030f8198ca9e1198b143c1978b743195df1d4195bc1dd195b7b9f195949ad1951d7a219510be3194bedb4193264b5192ebb061929268019178609191700d919092d211907f20718ffee1e18fe746b18fd1b2618fabf3518f2614618e8906f18e86fbc18e8259418e7c7ef18e0242618de1db618d86c9d18bd0b23
  | 7, 22 => 0x1bbe2c8b1bbc16ad1bb97fa01bae00c31bad92851ba25f9e1ba1e3591ba17f9e1b99bf8d1b96dd661b7c1c871b7618a71b7173e81b6a1b071b518caf1b455a9b1b420b7f1b3b7a441b299ce01b289c121b1ebe351b1ab2281b14b0421b1356da1b1044341b0c5be81b0136111afe3bad1afaf0c31af9380b1af685c31aef8ae01ae674d51ae3db291ae3ac381ade76a81acd78dd1ac61b851ac18bc01ac14f3b1abe65251ab961101ab58efc1ab3bc1f1aacda391aacc4921aab39031aa7be491aa557331aa406e61aa2940d1a94c5841a92bf4e1a8de76e1a84704b1a80d9191a7e1d461a7939981a76a9e51a733c961a6ea1ea1a6a6af41a59d70f1a48fcf6
  | 7, 23 => 0x1d4e2c981d38c0521d36ef8a1d3530601d314eb71d314a341d23d8e21d18c1631d168e951d15050a1d12827f1d102bdb1cffdec71cf66bf81cf51ab41cf27dc41ceae0de1cd9f22e1cd395151cc883831cc4ac7b1cbe6c701cbd3f061cb839911cae23c01ca260fb1c95d17f1c9427881c7dd8e91c7c26ce1c76aa731c735d451c6904a91c600df71c5b35c81c56ac3d1c56203d1c5348501c529bbf1c5256b51c5165d71c4bac9d1c46e5fb1c3b7b9d1c37c06b1c304b0a1c2f85d21c2f0a8e1c2d60251c0fb1db1c0819121c04cd9b1c02188c1bfa6d021beea1511be9decd1bdcbaa51bd6a3c51bd600a31bcfc3bf1bce6cea1bcaabb21bc8ecdf1bc61f48
  | 7, 24 => 0x1eb7f7181eaf69061eacda831eab4ecf1eaa38dc1ea9a5871e9f194b1e931bd11e8dffad1e897b881e7ce76a1e75610c1e7418df1e6633421e5f19b81e5e591f1e5d727a1e5c5f741e537b9a1e4f68b81e483a121e4295771e3da52b1e2eed261e2a23cd1e2849d61e256af81e2529dc1e1f01a11e1a38371e19f1e81e19a1ad1e177b311e0d75bb1e0718e51e06b73e1dfef0701dfd471d1dfbd6821df6a2f71df689e71df1d2641dedc60d1dec0ce21de889731de5b9661de4ccb11ddfec871dced4a31dccbca81dcc8cc41dcba6cc1dcb50b71dbf2ab41dbb07b81db820311da0e00c1d89a0c31d852c5e1d83a2bf1d73af151d6ad5aa1d68c7431d6622f9
  | 7, 25 => 0x20258ea62009b6c4200950012004f50e1fffd8fe1ffb21f81ff426db1feb91641fd36d2d1fd2de601fcf00161fc51ab61fbfe95c1fba93f01fb90feb1faf2f531fac87da1fa7a99b1fa6f68d1fa667611f971bb51f96df3e1f93c8ef1f92a0d91f9068cf1f822ccf1f800b5d1f7c74001f77b06d1f711d0a1f6c4aea1f6962fe1f5f57b71f581cb11f563d4d1f50a5de1f4b4f4d1f47c8361f42f7941f413dd01f3ad2481f35dbee1f2912871f1bc9951f1ba7aa1f1b25231f13316e1f12a1041f01ba471efc69181ef28bfe1eec5af71eeb02041ee493051edc76bf1ed95d7e1ed5ab271ecaba5c1ecaa2271ec8a58b1ec7c7161ec53c611ec44b761eb8397b
  | 7, 26 => 0x21c716e521b3160921b14ded21a957f621a2123021a1c917219a83a7219687b5218e6eda2186bada21813d9d2166dd20215f8e00215f093a215d0cf1215cef18214c5ccc2139d50621364f16212f831f212b7e1e2121d3c121202e82211eb4c6211c323c21190ee1211283752103445220fb49bf20f8ba4720f49c7420f3490b20edbf6520ed85b020ea2fc320d60d7a20d44a1520d0dfc420cbf43820cb77a420c721ca20b9895320b7bf6a20b346fc20adab692098a7732092e346208bc69b207c5857207c3a8820796914206f8185206c1bdb205c1d4720578da12048e2c9204003602038bb56203819d120363e022034ab0120340b942033f662202b7321
  | 7, 27 => 0x23915b8e238b37f3237e7aad237a8eea237933f0236cd5f92369276123670183235440f3234c5ddb233af722232e52a22324eae02322f2ac231fad47231abef7230f3a49230bc87423048e0623047a7e22ff617b22fc171922f884d122f4153222e5603922c467a722b904a422b4ae7422b0a47722aba8dd22a95ea922a370e6228fec10228c8ba2228b52f62282cb1f227518eb226fa06c2262b5c022629b6e225f6b552255318e224c059c223e524422357b7c2232630f22259cb1221ef5d4221a8fca2211b11b2211a7fe220fee78220a502b22091c0e220469652202b9b6220168f521f7710921e7202621e2ed2721dd4b9921dbb76721d7f53521d4fc7e
  | 7, 28 => 0x2550a1b7254b4777254802482532badf253161fa252aec07251f758f250844982501eb1c24ff2ee324fe15e924fde42724faffb224fa011e24f8e84a24e5ae9b24e4998024e31f1124e0a4a024d2d26324c232f724bf7db224bd1e3924b9d36224b9bdcd24b09beb24adbbd524a87f0024a625e424a4de7024984e762495901b2486c886247c64eb247beed8246a875b246937fc2468b6ce245a37a02450a70c244d3ad5244701912431dadb24265b4c241325c3240352ba23f9879c23f7f15123f6fe5e23f3cf1723f1a0e123f1404023e3942223e27c1623d94d2b23ccf9be23c13eb823c0aec023bfff5d23b5961e23acb72123a962d823a8367623998491
  | 7, 29 => 0x26f7941526f02f7326ef399326e9a37126e7c57726e44d4726e051a326dff88f26db145f26d9c47126d39cfa26cb1baf26c6d08a26ac642e26aaabce26a69ea526a339a02690bff9268cba1a267a268c2671d96326700d752663a7a7266356a32652f98c264eb3e326489785264225352637a27a263601f92631d257262eb4562628ef7b2626f4be26243a1d261718ab26111ef925fb156d25fa2c2e25f8bc8325f8804c25f75fc925f5159525f0a2f225e6a60425ce1d3325cd14fa25cae08b25c06b7025b14ad825b0ed9f25aa116f259dbd96258de13a2587628c258506ca2580390b2570624c256deb21255ed800255e65832557634f255701fb2553d983
  | 7, 30 => 0x289d4189288c250b288389e3287707f1287064ac2866b92e285d72ed285506452851ad652843eceb283e51b5283d3e37282d14f6282a87d62828a3e1281f99162812409b280c59612801c41e27ffda7e27fec4dd27fc38ab27fb4c2f27fb0eee27f2ac6227e5508127e043bd27dbc39227db7d6a27d28b1f27c89a5827c8263627c6388627c0c24427b6d0f727b4430227b25a7527b0f9d627ac824027a8a34327a72098279887da27978e8d279357d6279307c227918f96278d060f277da41f277b37562766dee727632f75275c21572751d7e0274b69f227466be82739341427381e91272d50412728f0dc2721f01227164d0027081a1827045d4926f7c25b
  | 7, 31 => 0x2a5425092a52975e2a4fa3912a4ec7842a47972a2a3ad1c92a358dba2a23f4e02a1d5e462a1ca8582a1adce22a09229e29f121c229f0333029ea602029e4c7e929da08ad29d9920d29d225b729d1f55d29c7f63929acc5af29ac7bf029a94a6629a707d529a4404329a27dec29a117b129953f9d29927c8a298937c1297e3f92297bd423297634f529709e0c2964ad8529551ef0294ee13b293c59a8293bc0b02931afda292ecf12292dc3e6292c43ae292b118b29298cc12918f6bd2911b80928fa3d6828e4279c28d1d86728d0208c28cd73a228cc302928cac30b28c71f5628c2c35e28c1994028bf87e228bbb52328b9001028a2899628a13698289fedb7
  | 7, 32 => 0x2c9c6bd62c9a840d2c96d57b2c8b52132c83ddb32c716df12c6c9a1f2c51a3ad2c4597012c3547a32c2991bd2c25ae002c05cdd22bfc77072bfc3b3a2bf2a1342bf1cb3e2bea4f912be5d5622bd1ffa62bba590b2bb703902bb4e8272bb43ea92bb3dd312bb16ccb2ba92b352ba229f62b9d22652b8813ce2b87e9732b83eb1c2b80c9602b80c55d2b8045982b71e9822b6e05b82b6c692d2b57d14a2b4bc9ab2b3b2b212b33c1852b2b80a12b2a75c62b1b6c892b18d4792b1442022b0508192b0421482afad22b2ad896ae2acd91662ac11ce02abd1bdb2ab2371d2aa8ec522a93c3d22a9333f32a8bb73e2a7a42302a6f88d22a59f4eb2a580f222a57c80c
  | 7, 33 => 0x2e550c1b2e52b15e2e40108f2e372a612e37233e2e1b003f2df98bb02deaf00b2de0a6f62dd28f5f2dcef4e22dcd38f02dcaedd92dca9bd02dbcf91e2dbb2e9f2dba14ed2db8eaa12da4a4bd2d9eca082d940d1c2d8e28f82d8cf95e2d8b01cc2d8a011c2d83448b2d80f6342d80176a2d6f3ac42d6a91d12d6a61732d6949a12d5c73402d5c14212d4fcd6d2d4731be2d4704b22d44739d2d42fe282d3d39ce2d35a4a52d2af0fa2d1c7ab62d1722e02d1084912d0f4ee52d0c6ec62d0245492d00a7da2cfe01c72cf7359b2cf517122cf299272cefa0d32ce9a92a2ce5ffd22ce365b22cdef6742cd1edf22cd011ce2ccf8d042ccb93232cba78b92cabcd69
  | 7, 34 => 0x2fa593cb2fa458062f9f59fc2f9ea8a12f9653c22f90f6802f815c502f7f0bd52f7efb2d2f7d33b42f792aea2f77c36b2f67f1d62f5fa54b2f565cf12f5152352f4fbbb02f4d55b32f4b65e72f4a11362f43f3242f43331a2f42236c2f40a3eb2f3d51282f395de72f30f1502f2bfe132f29555d2f1f332d2f1d3a832f0ef0f62effff8c2eff760d2efa1f9d2ef6b2f12ef2b6a72eeb9d9e2ee7c3222eddf03a2edac0df2ed0ab562ecbb7eb2eca18b62ec8d9892ec0862f2ebf70112eb3a1c52eb065712eaddbcc2ea998e62ea255462ea0938a2e9e54e22e9be8ad2e9467d32e912ab02e8fb3902e8f1c8c2e7e349a2e7849432e7439b22e680ef22e664004
  | 7, 35 => 0x30fe530f30faabaf30ef6d9330eaa7b230e1194330e06a9030d9b6b130d6566530cfc0f130bb1d2d30ba657c30b7f1f830b7f1f030b0e69b30ab4a2330a2da5f3098fa3530983b1d30907bde308e41df308970493088fb5230844b4130754828307156a5306eae55306d2d31306d264a306ad54a3065ec3a305d65ae305bcebb30577e9c30565b50304603d93040942b303eb7d33037286e3032a4f9302af5ff3022b4693017a0df3012e661300ef3023009e5d93008c11e2fff788d2ffef7bd2ffe92542ff55d762fef68de2fef15012fecc22b2fe3f06d2fe28aaa2fc440f32fc2c70d2fc26b952fbdb9dd2fbd5b242fb2de282faed67a2faa7b562faa2e59
  | 7, 36 => 0x32b5ee2032b5b44c32b543b732a8251a32a68f88329bb6223295f594329342613281fc48327d8443327d10d93268715932662904326347703261fe08325fd35d325cd57b324e2e2b324bc2a23245056c322c041f322200de32150c8532100882320c1f9c31fd01b231e9145931e7816331dff23831ddb2e431dbbe1031d77dae31ce0d1b31cbb78531c89afe31c84bb731c5f55731c3c3ba31c329ca31c22ead31bfc45c31be2a8831bde52b31bda05e31a40be031a24f3b319af5043199cdb33196c89d3186480d317fb52c317c2aa23179f89d316f6a0f316b0bea31677e7331577273314c36ad314ba45d31470944313b47173130a7f7312304283107c552
  | 7, 37 => 0x34b9c06d34b660fc34ad78fa34a6bbf3349123493490f925348db545348b35d534898c7e347697f4346d47b6346c73f0346ae9e63469f2a534646c6734624e6234620a3f345955203449509534459c943441ec2f343afc26341c2e31341994d034163f76340dfc6033fe130433f6c80433f6599433dfd38f33d76f2133c14a3033bcc06233b1e37e33ae58b833aaa62733a95f7633a07ec0339d0d2d3397e9263388e44a338802a0337b4dbb3373cbc63346ff0a33390c713332be63332c164b332ba388332b5570331bbd78331b209c3310aa3433017ee032fbfce832f7d16032f5883a32f4f6e532ef260332d82b6a32c85c2b32c5752432bd7bba32bc9414
  | 7, 38 => 0x36b3d5fa36a86d1d36a0e6313694d5063692e682368fd34c368f7bea368b11bc36878b96367ac26c366523c736608e5436589ffe36500198364702d63639113b36357d9a3631b6393630f1c73630667d360cfeb3360b89823603e68d35facf4f35f5f20135e6925035e3694835e258db35d4609b35cf95d935cb916435ca967435c719f935becfe035bc7de035b2263135ae3497359add22359606bb3579f01b357879793577b4ba3571d55c35637705355e2e18355271ce35504bf8354e20733547842d353f7032353bde02353307c1352f7a5635274d5b350892ae34fe160534f6719534f4ca8c34e957b434d9fbaf34d2ebce34d225f434d0d25534ba279a
  | 7, 39 => 0x387e04ec387df945387da8f53875ef19386f0c003866ba7a3857a4d43848682c383c59bc383712993832ca2838276853382406ff3817564538161503380737b537f98aaa37f8ef9037f7661337f60fc537f56ed737e8a2b437e8574137e22cab37d4ce4837c546b437c09fda37b84ca737b6a59c379eb70c379e07b93799e4663796e963377ce2c3377bf07a37732fe83772bd28375bd6f53750eb45374b696f374a081c3736ab183733ab4f3730aaf5372c93c237295b1e372699ff371f82163712b8b3370ed81a370d64b836fce0f736fa059436f75d4b36f6c20a36ea039c36dd719f36dbde2d36d1c0d436cd6aba36cae8e936bc132f36b76b4136b52cbf
  | 7, 40 => 0x3a8df7c83a82b9533a7c17ae3a7b55613a7792e33a6dee403a5a6a823a569afe3a4e00b53a496efa3a4539c73a42f3923a41def93a3def873a399e853a38de0e3a2657b53a2559783a1d1dd13a15661f3a1296a13a06c1783a0584363a03426a39fd644d39f2399e39d8ac5339c53de939bef94039bba19039b4494439b0910839a5b85b39a4014b39a3421e3994273939922d58398c5a9f39776f7c39753257396aad59396a86c039600ad4394e46d3394ab9f8392d527539230c2839216110391e97bd390de76c39088b1c3904d84038fd076138f331fb38efd13e38ef0fcc38ee789738e4091838d2205d38a7d49b38a539f1388fc794388f7e193884aa92
  | 7, 41 => 0x3ce2839d3cdba6723cca2f423cc363513cc0f0093cc0b46e3cbfce1d3cabf4f73ca3b2493c9b9a373c6b27843c5d92a43c5564253c528c903c3eb8473c3901a73c3680553c33ef553c32b7c83c326d733c1bb2533c19edd93c0886e03c0854aa3c01541b3bf6599d3bf512703befebd33be667163be0998e3bbe8f3c3bbde0e83bb3ef9d3ba6a1143b9ce78f3b92cef63b8db6173b8999d33b7517133b7164043b653b383b64f60e3b5f871a3b5f73093b4fb01a3b4e62b63b4b04ba3b3c40b53b319adb3b263cef3b1992113b10c7133b0599563b04aef93afa86ea3aec0b743ad64dd33ac66aa43ab8d0703aab11d73aaa184a3aa99e693a985e973a9633cf
  | 7, 42 => 0x3f254e0e3f1f0e8b3f14c1083f1023023f019b223ef020e83ee5abe43ed134e53ebdbdbb3ea88bf03e9b1e203e9a6b233e99ba103e96235a3e91b2083e8ef3b23e5718a73e56b3aa3e5663293e4ad0d43e4a9c6e3e484c503e3f22023e39140f3e36e7773e3008b33e2060383e112ba33e0eeced3e05f5b13dfca3443df663cb3df400133df37ba83def1a363de6356e3de57b113dc6bea33dc395213db0fe173dabd8dc3da07e413d94873d3d863f983d7cdde83d6725923d6455273d642f3a3d590cd43d566cca3d4c195a3d473b183d4287a33d3c0e233d35416a3d2d95c43d256cd63d1883b73d156d623d044dff3d03d1c13cf995223cf4b6203ce328df
  | 7, 43 => 0x41554c224141b61041409c1141250142412135c5411a960c410c5c4b40f6a4ea40d40e0c40ce42be40ccd9d340b6b37d4098afe6406fa1bc406f6278406e03f1406dcd78406b759d4069649240593ad8405390c0404c5650404ad9334041b38740409a4e403d50b640364f7640343751402d218a4029c762402518c44021b71340194ba8400ed1ea400cf57e3ff63be23fee462e3fe5d6553fe3443f3fdadf0f3fd33e563fc3efb63fc3ead43fbe60bf3fab686b3fa7a1a63fa69cd03f9cbfb93f9b96d13f9967fe3f8e3b323f7e89e23f7d82f03f7a0dae3f6faca93f6798703f5f1c333f5cd8583f5b0dd63f5a526e3f4904683f3966fd3f370e6b3f26de0d
  | 7, 44 => 0x43d9fd5443d85ed843cfe60a43b7652a43b750fa43b665e743b590c343a206b143929960438c18e1438943f44381a30c4378282f4371e8ae436a8441435578b24349f08a432710c84325271542f5edd442f05fbf42efe5f142d3a20c42c1c47542a8286a42a4291942a353cd42a0e0174298c9a942924f98428ce2c1427e1646426d6bf44263e65e42601f27425e002a424dcb394240401a4231803a422fcea4422b9d004227d3de4222e1bd421faba5420811b341ea34b341d7c7eb41d588a541d2bb0041cc8a6141c51c0941bc5fb641a3a10a419e50d3419a7bf2418713704183af57418128074180d18d4174f44b4172f164416ec64f41648ec14163a21d
  | 7, 45 => 0x4686bb584682dd79467fae69466b5fb34665f821465db49f4653e11b46529a07464af887463fb5184633893146307064460cd75446007caf45fc38f145fbe04d45f5310045e7411445e0890145d495dc45d2417945cc835745c6179545bedd9545b25b5845b1edcd45aaf88d45a5fc2b45920f5a4582d06f457ee048457ea5b9457e25034564907b4561e49a4547cf5145368eb245333d7f4521091f44dfd55f44ccaa4e44c2dcdf44bfd14844b6d06644b3f7b344a48c1d4497c05e44936cf244807e36447be8f24476a184446783654461f9794459319e4454ee0c44311526442727604424224d4412c5b5441236fc44119b1b440ba55343f32c3943e1f0e0
  | 7, 46 => 0x497468f2497461a6496d9ab5496959d74954e7f9495088ff493bb82d4939d1024931f874491670fd49159c264913e5844910970748f2384f48f21bec48dc16e348d5291a48c57a0a48a31a1f486ec5bc4857a34e48517ef44822086a48187891480f0bb34805f6dd480370cd47f8a4d147eaecf947e9fa8047df028f47d4b0a747af64b847ae65f447a42ab6479d9b08479688e5479530ba4790d8ac477852254772ed37476eb6fa476c52b2476a54074761b75e4759333f47557d0b474aeccd4735e8f24712fd8e470b060d47094ef547011dbf46fdd8b346fc12b246e9113046e6a70946dae16b46c3f02046b71bfd46b042cc46af7cfa46a17edc468fa783
  | 7, 47 => 0x4c77288b4c67f2734c5e5e604c5b1f4b4c56457f4c41143b4c39fd774c38c4014c3871da4c378d804c201ca54c13c9804c06e10a4c0224904bf632604bf50e0b4bdc61b74bca1c804bbbe0fa4ba9eaf74ba0f4ca4b9d19a84b8c4b224b88a4a94b846afa4b83240f4b77172e4b5a9a144b4ffd8e4b4b59394b3deec44b3dec8b4b18b10b4b135bfa4b12c5f14b11c8384b05b8f14afc3de94af8fd2d4af87b7b4acb47a04abbb7024ab86ccc4aa3dc0d4a892ee54a78098a4a766f114a60eedb4a5142784a1dbd244a1955cc4a0cce734a09aeb24a04effe49fad32849fa4fda49f9b3c549f1a28b49e3405c49c72ef749c71861498bdcf4498589444981728e
  | 7, 48 => 0x4f0f77ea4f0a31434f00fef94ef050a24edbf5564ed9407b4ed8a2364ed18f524ec3120d4ebcfb7c4eb77cb84eb10a814eab186f4e9ce4514e98dbdb4e9146284e8672a64e7a14874e75cad84e744ce24e5de8f74e5c42a04e5068444e46aa184e38f5b34e24d7f34e1ef2324e1cccc34e18fd314e0d89fd4dfb17504de2a80e4dd7c8844dc381ca4dbe0dd94db2965f4d8d74954d78b2a24d6e108e4d60386f4d5281e04d4a2a2b4d351d144d32f97f4d3237324d2d88f64d2d77274d25315f4d214a984d1d55eb4d1cd5b34d1a10184d17ba324d139cda4d05b82c4cee1b454ce1513b4cda3b6b4cd32ed54cc9eb4f4cb8f2a14cac082e4c993e844c8be1b7
  | 7, 49 => 0x51e7646851e41aed51e1e9f351e0c41d51bce256517cf6dd51646eb351634d425159d3fd51535131514a11a85143b140513bff505117e88651158f775113fa315112ea775107333f510707e451036e6250f2adb750e0b1a350cb6c3050b52ef650af971e50a422625091bfd6508e39ff50889a64507a29ff50787f9e5077f834506fb364506c731d506a2e4b50692160505b931b5059d58b50563a52504dd9ff503d4ea9503a9937503871044fffbb294fff3af04fd5fae94fc762dc4fc6b3ba4fb250684facc0e04f9e9e3c4f9c5c754f91352a4f8793eb4f80248c4f70b5fc4f60105c4f4ad07d4f4aa4134f4485784f34c11e4f2925f64f1a91ac4f1513b5
  | 7, 50 => 0x551b2eb15517c72f550e61c4550a798154f9369b54f74a6f54de0e3f54d7e68654cce90d54b7ed8d54b0999954aa449d5498250a5488a0bb54873941547e3062546fb41b545c32745458c82b544c9efc543d7823543398e0541ae495540fb31a5406397453ee8db553eb6d7953dac3b253da11bc53bb6e1653b92f6c53945c03538379eb537992c35370d33c5354a5a5534e353a534105815336d8085330eb61532cf87b5329f041530cd63252e1862252c8f11c52bcc73552bb119b52b45b2b52b41f6c52b01b3b529d2466528434c4525a91e45258c4285247a3195231510f5227241b521f1426521b6a165219f1dc5214cec5520ab77551fcf38851f1b81e
  | 7, 51 => 0x583f2081583be9a05839bdd358352ac05833980a582c3212580b8a0458024acf57fb2ee857fa48b257f3529157d92e1957d53e5957cd20e657c7d036579ed82d57844579577d14be57797d4e576ee44f5765b405575a4b005754c5fd572a2438572442125709489756fcd0d256faac9756f5b4bc56e7dcee56e3dbc156c00c81569d0a795699a9265698f23a56832365567e3618567dca84567781ef565f49275657f58a56526a13564a253056483d5a561fe4b8561e2ed95616190a55d3b33555c6d31455c4df5c55adf65155ac0720559757345574379e556d3cc0556af1ab556949fd5561f2b35561c7a9555d627155577aca5536927c5535bbbc552d24f5
  | 7, 52 => 0x5cf3d7775cea680c5ccf0f875cbec1e25cba85915caa6f925ca487a95c851c6a5c7698485c6c8f645c62f6635c5f0a6c5c5e68305c4b88ea5c0fb5b25c0c85005bf43a965bde2c915bd923995bd247b35bca46e95bc8b5ab5bc218705bb8c4c95b8c4be05b84c3605b6b97455b6485765b6207c35b437de45b40a47a5b1738255b11fdd55afd12a75aef155b5aec9bee5ae666185ae276815ade8a005adb7c0c5ad1cf0e5acd52135a9e1d955a919e555a77972b5a6d6fe85a10fe4559ce109959bfedb359be23cb596ccb5f596a768559697a79596478cb595f11e8595e160f593f7d3758f7aa1458e3e33158dc2bc258b57f4d58ad9c9c589ca477586a4b2d
  | 7, 53 => 0x6151bad5614fab826143112261317a7b6112006a610b621b6108400261034c706101de8d60f9f25360f00fde60ead83960b18af36099a855608143a660621d3a60489df360292b0c6027147560223c7e601dfd16600959db5ffd757e5ff52b075fe8db155fe8cb0b5fe044e95fd6785e5fc9d6ca5fba55135f8845215f5320c65f5202185f4084b05f37ba825f1dd6675f1a83135f0b54b75efaf17e5ef770db5edc08ed5ed0411a5eca9f9f5eabfa1a5ea7249f5e974a175e7a48b85e6d49df5e6113295e50d2335e1012145e03f2dd5df12b4c5dc3fb005dc2ab225d9ee7745d94d62e5d7d2dc95d7661b75d52eb1d5d41fc7e5d3033d35d2eade75d27df97
  | 7, 54 => 0x6597e384659031536566f78465649ebe65578afe654da50e653df4866528d7af64f355c464f20fea64e7660664c430a664c3d63064c1abb0649ce4a76493b58d6487cee46444481e641c08f4641ace3e640b36f26409b58b63fd745363fa3f9b63e0daa363b00b98639578c4635a207e635a05c96355735763531b2063319a5a632a1ece631c6255631644f062fba16562f4146d62e37f3562d8423d62d47ba562be3d8562baa14c62aa29d76299f85b62997c9a628e3999627e65dd62718d4a6243c0b76239f4446226a95c621c959c62164b436215a4bf620f8ff461e970a561c7d507619ed203619d404c619bc0a8618e54fb616bebcc616af134615c7af4
  | 7, 55 => 0x6a98af4d6a62b76b6a6225c56a58b33e6a48817e69ea568869ca2ce569b55df069b54c4569a90b37697420d86973bed96965f9b669591b7d69433766692f6de269285b3a691ccaf8690df9f968ce6bc5689bf79a68712af66865a77a6862bf80685086fb684bcd106848080368331d9c6825691d682211c26816928e680fc0d467fe436467eac54767d8ca6c67cdcc3e67ca041b67c87f9d67a7e60d679d86d6678bf7af677394cb676e79f06765f2576748732666fc534966f1ffc866e1f09666dc4ed166d0612666c68fa466ba3d8566961b21667f98ee6676e945665a701c660a266565f8c00965f54e4565bb725765a9cce665a98c2265a6c67365a3f96a
  | 7, 56 => 0x704ee371703ff22b7025cadf7011fe7f7004a0677002b88b6ffad4406febc2136fd07cad6fbc4e8d6fa8d6316f847f646f5b05336f48ce046f4112696f34b6c06f25ad7e6f04afb76eea9d1d6ec6e9996ec1744d6eb325c76ea7310a6e91c4b46e5534eb6e2ab16b6e180e996e0ac0eb6de976d76d670e7e6d3252516d2a84526d2938e66d1b026e6d03f9466ce2449a6cdc73e66cbff9756cb289b76c9e921c6c9e3d336c9ca6e86c7d6b7d6c77ea016c6471d26c62a5936c27eaca6c02fb316c02d4b26bf6604c6bd3a9fe6bd09f0e6ba9796d6b95833a6b90048c6b8b6d936b7c3c3f6b6a0c8f6b1846da6b105ed16b014bc76aec20b56ae0c9cb6ab5e9e5
  | 7, 57 => 0x7664f9cb765128ee761d3a8e76116f2a76114dbd75d1c48d75b6ce7e759d4fff7583b846755e5f4975579d147555acf57554d93275508300754d9d3874d37cba74ba4e4874a11fd0749f02ec748363567472969c747216f3744b4bea74323fa97410534073b3a733739d3c76739265957382d68e7381b244732f845972d3684a72c2c8597292eede728dfd257274a5d7722b1215722406b6721d6b757218b793720ac22871ec6f2d71cc31c871c09c9b71a4de5871750fae716e0710716684d0714d9c45714cf476714b9fda7146a1a77142d50370ec0eae70cec89670c11bca70b943cd70b1d35770b010a770a1465270933a997091b99870893ec2708921e1
  | 7, 58 => 0x7e9708a67e5d9fb97e1df6287e03410c7de309057ddcbe1f7dca29267db9a91f7db2be397da8c4d27d8524857d7057237d688a6c7d4974597d3e3a9e7d355de77ce310947cbc4f5a7c95fc407c90317c7c8c6a617c5dafef7c17ea377c158c567bea6d2e7bb647337b9ee78a7b6994847b66fdbe7b5289187b286e4b7b2867667b24f1767b1ec1d17b02092c7af469647a9f452e7a8de18a7a4e674c7a2bdb7b7a1dd7db7a1b69b07a165e9f79c093d579bc33b479a554e77943070a79402bef78ec460478daa87b78b76c177884c5e0784d4af177ad1be7779ec23a77723dbf776c946c7765990b77615bc27735557777120aac76d2d51876cc067d76866428
  | 7, 59 => 0x88a6c37f886ae78187fe4d5287fd839b87b6efdd879ddcbc87857a638748ebf787420d5d8704a2df86de896d86353ae985ed1cea85903c44857f591d8563e1588552664a85381c5685290144850fdd1b84be482184b1bb7d84a956f8847e417484660ed88462b508845d311384412042842f0043841507378401e2db83fb710383eab1e383853aa883841cf28310c79182f70be5826f65278269a731825da33f821593b0820b59c08204775581fd568a81d65575817ed1328134a58e812fb9d4812fa2728124295780aaa5dc80a1693280720fee805d393a80452b8580190d6e7ff89ef17fe3fe447fde4d627f0465a27ed5a75e7eb23ee67ea710797ea6d8d1
  | 7, 60 => 0x97f99f9697df8cfc9796fbc19791fc0b9778db0c96dd65bb95b30d9c95a67ac8959cccf09459edb393e5a3f1934891a49326d44a92df72ce92c51b2292a5b9139236dff9922ddf7b9202234891fbcf0f91ad6a9b919e27ad911ae6e190cb2a2290c6a5b99064e048903a07b59017f3a38fd128718f8991c78f6c77068f2213248f1589a08e84a01f8e54c4bf8ded7b7c8ddeccea8d52c6298d33527f8ceb1b2a8c60bab98c16c4088c0d415c8be007178b728c288b64c9e78b63ddae8b383cad8b006d158afb9ddc8ac76f348a9e0b8d8a706e328a5cf6a18a2e86e28a1c2f5489e29e8c89d5ee5a899549fb89819d1e897e0a3189528213894463f2894058fd
  | 7, 61 => 0xe227e5b4ddc2ccc9dc83ec08dbf7542ad756ae80d4304dafd2679965cab454edca83fb01c963e4c0c6e439f2c662b35fc600a8ebc5461816c21e08d8c1a94a35b29b2857b1f69d32b16f35efb0ce1891b0b1f8fcb09c87a5ae3c991bada7eef5ad271eeaacca702cabef8247aba87394ab9f3bb2ab4862b1ab26e6ebab1051f0a97ee80aa92281d7a9124524a8855f42a60ab61ea5af47d0a59297c3a2b5030fa1c3092ca191357ba18e2473a0eca4b9a0c9e3ab9ff1026a9fb647389f01545b9eecfdf39e1f285d9d9db9f49d9cd1259caac9149c444d279bf248599b2957389ac16d2e99f4c6ba998be1649983301d995eda82990048b29819cd7398013ce2
  | 7, 62 => 0xe75bbf6ee64a82fe
  | 8, 0 => 0x10a6db00106c90b0106104e010437e400fd113600f377db00f35c0d00e7b65500df4cef00ddacaa00d8376400d4c33e00d29cc400cd339c00c9282200c8859a00c659e600c3c6cc00bcae8200b950ce00b3acb000b2dd9500aa0da100a4776300a2595b00a19157009598cf00911c3e0090786c00869ed00086089100837da200833f6c007fe7e7007d728a007848d4007355290071fbf9006a0412006663f20061072c00600568005e8839005d1049005cb2ce005a07ef005778460056ba45004afebe0046f3ef0045ec570040317b00349a630028cf7e00274461002483ea00202305001be826001b745200173993001694a80012cd5d0011245000020b94
  | 8, 1 => 0x28319de0281d61c0281b1f50278b8ac0273faf4026b6e4a025c1252025a1f410257115e025314cc024e0e17024a797b0241e296023920500236f3a3023690550232abbd022eb5f6022c06ac0229885a0221c148021e25b30217f6ea020c792f020738450204513001f838ed01f7fa3d01f0725701d93f4c01d2025d01cce11e01bdbd0601b3d98b01a7b42401a67e04019f2b0c019c3c47018444850181dfca017fb1110171736701701e9d016daa62016a31eb015fd5e8015c71f9015713d701520e1401516d57014fb9eb01464464013b14de013590c1013409b20132ea0f012f56370127920301203cb5011882d90116eb9301152f650114522d010b2347
  | 8, 2 => 0x36d905c036b7f860361a3e203617e620361130503605a48035f3d49035ef12e035ecdc703590c4203555ffb034dc1d5034ba3c103490a2403428b23033ffac2033d52d80320e637031e10c6031c8f54031478680311b857030f2c54030e74a7030df6aa030a8e070306204d0304ebd10300b2c6030015ef02f75c8c02f3ef2a02f3a8aa02f23e9c02ed9a7d02ed087102eca52b02ec8ea302eb3e9802e8aec302e5ac3b02e19b0002e0528b02dd727602d6e57702d6b59702d0812102cf51d102cd06ea02c9a57b02c54e0902bc9fa102b6fcc802b5072002b1162102af43b602ad76f102a66cb802a2a010029867730293834f0291cc430290859b0285c8da
  | 8, 3 => 0x5018f9104f8da8204f0315504eaaff504e8498504e370c804d82b3504cc5c6404c274a204b914eb04b838b304b7829f049e4de70499c56704891c4a0486e268048598db047f76b5047f6615047a8c3d0470c2e704617f9104512b5a04400e85043a976b043a36f9043a29770439f04504393750043389460431094e042cf4ee04285a1604261625041916d30416a997040a6a59040417450403539d0400f19104009ac803fe0ea903ee415103e9481203e71a2803e62a9203d7180a03d1c10603cc369b03c43c3803b4bbf203b4ae7b03ae498c03a9a62303a01ac1039e4184039d3957039ba8fc039249ef0385785e03840a09037fc31303782d950373415a
  | 8, 4 => 0x66624370665481b06646c9906624be70662417e065db98f065d6dbd0658a1880657b5ca0656621f0653c13a064faf3606477c68063bee6206361725062b545c062a64c90627399f0623b7c4061efdb00613cbb3060dd0a70608d7680607344e05ff7ebe05f4b6be05f4218605ef35bf05e577ee05d23b5c05c58fa505bebc2205b6822d05af60dc05a3e1ae05a3a6d2059f774605966cf505936841059320950581c80d0581234b057ca47b05781810056a421705568e55055242380551fde5054ab87c0547645505403478053e2f97053e164d05388b8e05362371053350d3052a076e05230f67052055e4051a443f0516b66305167a63050ec96f0503420a
  | 8, 5 => 0x7dd483907dcfb6c07d9609507c1d11407b2d3c707ab214507a67d4e07a43e71079d593f079c812a079a279707968c15078f0232078c19dc078b43f00787ff73077d5961077afcf5076b1da60767d6910764968407605a6107538b61075131f7074f7bec074e8b360744f9ef0742937f0741760d0740234c073e208f073dff16073cc6cf0735fb68072f35a5072b44210724d1ac071b588e07107e560703f3cf06fd5be106fb2e7606fab42906f9f2cc06f2e13406e3244a06df7cd606da590406d2628106d0221406cdf86906c85f1f06c6ce2806c4fe5d06c24e7906b7d9d306b7d86706ad0bbd069fcbed069ee059069910f8069778980680efab0675189e
  | 8, 6 => 0x943614c0941f4b40941b729093f9fca093c198d09384a0f09366b2a0935b8ef0932707e092700e109252c5a0910be520909518d0908571509001c6709000e7908ff799f08fb66bd08f745c808e5d1c108e504b508e41f1e08d919dc08d2f15208d13d7108cf885a08c7817008c604af08b36e7d08b1ffc408a637a408a22c0608a05a7308a013600896de450891d3ec0887f86508808d16087998590878cb860874330908659491085dbe65085a870a085928f70858f83a08551f94084ce13f0844fbda08355d2f08350ed108314331081a88b20819df0f080ce64608094a9008083b180803cc0f0800b09a07f12be707ef106607ea172f07e64fbd07e24643
  | 8, 7 => 0xa9fe1a80a9836e90a8c1d6b0a79ceff0a797a7b0a793c700a78e3cf0a71132e0a6810fd0a6782040a66469f0a596c3c0a4ba3c20a452a260a44ae240a40b7300a3f59a20a3cfc260a36f3e60a35e04f0a3596fc0a26a4960a25559b0a23dc700a1fa6d60a1e5f130a1ce84e0a1a357c0a18e69e0a165c040a114cba0a0278af09fc3dab09f8c39109ee67b309ebed4b09e8454e09e724d509e16c7a09df834109d5ec9409d500d609d350e709d2ed6a09ca4fe409bf359a09b4c84309b4938009a4f02109a383c1099f6d8a099062db098b792c098abd5609784a480976130309700b8f0965e7200962ca5209605387095ced4b0953256b094fb51d09451ef7
  | 8, 8 => 0xc4096fa0c3cedc60c38109d0c26ade30c23e44c0c1fd4070c1f8aee0c197f940c18f2de0c1578280bfff8f70bff36ba0bfa0cca0bf61b9b0bf2cb5a0beeb3c30bed305d0be711500be5c3260be3593b0be0bf440bdca2d30bc3da140bb3e9850b8d47330b875eca0b82cd0b0b7bd4250b79ea380b720afa0b5f16690b55be6a0b51ad3b0b50ef3a0b4f5a420b4e3eea0b419fce0b2e7c980b29e0b70b26de100b22d3c80b137ffd0b0fdbe20b054a7f0b044ce10b03e0330b032c7d0af94dec0af48aa50aec1de60ae9daa00ae799f30ae66ab50ae1000a0ad53d130ad388ea0acd886a0ac739b40ac40c3e0ab946e20ab8085f0ab15de10ab151050aa1499a
  | 8, 9 => 0xe048de30e02eb100e023b5e0dfe93330de33dce0dde3f760dd932e30dd501a00dce8b570dcdfa770dc995860dc6364b0db01a9d0dafdf0a0dac57240dab51630da888e40da83d830da127300d98fc060d7cf08c0d75b4520d732b570d6741650d65691d0d5877940d53ee0d0d3e64fa0d3721ed0d2ca49d0d297a2b0d28a6e40d262bab0d2026450d0d0f390d0ba7db0d0ab6ef0d02254b0cf119bd0cefce3c0ce5a85b0ce16c750cdb238b0cca3e1c0cba6e830cb3b6360caefd880caeb7bb0ca328a80ca057610c902a490c9011720c85d2160c807b8d0c8064230c7658fa0c5af3e30c58a22a0c51f0e90c5040a10c4fdd9a0c48c5de0c47a4500c4795b5
  | 8, 10 => 0xf86ee970f86dd0f0f8278350f8256b10f7e344d0f7d3e3f0f7660160f7282f30f6d8cbe0f6cabd80f67981e0f60a8dd0f4b63b70f29138c0f2739020f2202050f181f690f1480ce0f0ad3720efd72a20ef259ea0ee9151b0ed8f85b0ed5e1ab0ed5b0fc0ed1cef50ed0b87e0ecd92220ecd42220ecb89f60ec058710ebf39420eb3df6d0ea4db010ea2ab780ea099e90ea00bde0e9c67ca0e9810f20e9737c00e8b8cce0e8b482e0e83c8600e79d4e80e79ab550e76533c0e6f44860e63033e0e623ed40e577b910e5320ae0e4f5e4f0e495c810e33d1f60e33adfc0e30b5350e2a78f80e25981f0e25958b0e20a83b0e08f9ca0e07ff940e07e7d70e076bdd
  | 8, 11 => 0x110bc9c910f770f710f0fe3810d0e74110ce7e8f10ccc84110be32f610bb9ff310bac02a10baae8410b46cf910a9efa910a5f1f010a1a15610967d6510913d61108fc7f210864d90107884e210764223106c2987106467db1062ec3e105c008a10550d8210531dc4104b6eaa10486912103a42811034c8441034997b10316ddd10315fad102eaf761028f8e110265a3310232f5210215d4f101d9987100bec13100493030fff61a80ffb712a0ff2c9fb0ff134040fecaf7d0febe2800fd6ec0a0fd5aaaf0fd29f420fd094f30fd045160fca442a0fc52a140fbc91e10fba38d20fb3c6fe0facbc6b0fa224820f9bb3750f99684d0f951dac0f950e8e0f879240
  | 8, 12 => 0x126be413126723f71266de051259e44c125859a71256c5121250a6cc124be2cb124b489e124851bf1247cf6412418619123cee971238006812366da012344f2212313604122f0f4d122cd95712283bed12155bfe121334091211372f120d0f3e11fcecaf11fa37a411f9b05111f30e4011f2fca411ecd31011e70fd411e258a111d5ebdf11cf99b711cba5da11c9fbcf11c4c78511a9bba411a88aba11a83f7a11a2e8ee119f5a6b119eda24119a690e11854aa011811c6e117f81a4117976e7116f07da116db93511651d6c1164664f115ce38811592d331157a173114a48361142352f113f174e1136f6321134d98b1130462f112ebfc41114911e1110dcbf
  | 8, 13 => 0x142965f51425703a1423eb671416aabb14105033140ea8891403770413ffa31513f6a8cf13f5c8a013f398c813eecc5113ecef1313e5ca0b13db0ddc13d9910e13c951d413c8032f13c4865113c22d4213b9828713b61b6b13aa05851399eb751399172413951159138406c5138206c3137e2912137d159a136b26b91363ae4d135ae37613571c9c1353fb9f13502a15134f891413393620132f3bae130e5d2b130ccf881306e7ff130674d81302fdba13002d8e12fe0b2d12f02af412ecfbb912ebeeb812eba4d412e9d68112c8cc3c12c3d85012b9071012adf9cc12acdeed129ed2ae129ca6ce128de7e812841f11127d9c55127d794c127699421272f96d
  | 8, 14 => 0x159e8f7a159b276e15992e601593801a1592fc40158a5a4a1585e0cc157a957a15755a261571bc5615638d1f15604bcf155eb105155da41f15595261155880a21555120d1552370d154a2bd51539492915385c94153361c7152e9f23152c46ae15230a39151509f215057cfc1502828314fd576514d7e64f14d589e314cc444a14c9bf2514c589bd14bdef2514bb07d914b0c712149a620514991936149703f3148f7533148683bf148283401482167f1480a864148035f71476422d1472dab014683036146759381466b397146496221463e2dc1462a0c5145bb56c14500153144c3f8c144961521445b2751442a08f143ca7d114380b36143746c114354051
  | 8, 15 => 0x178dbd7f178c9c02178c4ffe178bf6e01783eafc178002ed1775d36e176c175d1764c62617643bc31761c8fc175e329a175d1aeb17566e3b1749bf531742d23c1737ffdf17352684172c600c17268e4417252f951710857716ffe5f216f6858416e6bfa016c8693316c6c02e16ba435016aec41a16a876b0169ec45c169c19ab1696d4431690215416880dc51670882e166fd91b1666cf1b166030cc1652a297163063e9162a77ff161547e0161492b916106565160d6be2160d0fce160045af15fe5e9815fc2c4415f51bd915f2636a15ed0e3c15ecdf7b15e137f715d5a4b315cf38f815cb96f615c2153615c0d9f915b9dd7815b7a10e15b4f30415b1835c
  | 8, 16 => 0x194dd039194af0fa1942bc80193bb1251931cffb191dbaf2191da051191786091902c9631900326418f6745818f495ff18f48eb818e628d518e3e84518e26f7418d23a2418cd792518c949bb18c80ebc18c72bb618b6bc6618b5ac1718af5a3118a30a4218964ed71892be9a18927fb51876221718701b7e186ca01518695918185f76201855712d185335d2184b098c1847fc5d18462878183a5e921831decd18301b7418239d3818110f5d1809386c1807978518048239180379b417fcfabc17f4511017f3785a17f3591717f1b28717ec921d17ea28fb17dd446217cb3d1117c33d9e17bd26eb17b37a9617ad048c179bc39c179a8b2e1798432b178e88c9
  | 8, 17 => 0x1afada881af6e5841af16a911ae76d701ae42b181ae0bf181adbe2c01ad932df1ad540731ad27afd1acfe4291acd78dd1ac842e61ac4360a1abe4abf1abab8251ab7357b1aaf71851aacffe91a985a1c1a95e5751a93ecb51a90a8381a7bc0ad1a7715001a72b9ad1a6b8b5c1a60640f1a572e131a516f351a464d441a35bdaa1a2d06671a283d2d1a17a63a1a1770e51a0dc4901a0cddb81a0bfe2c1a0a012b1a05dbac1a05d6de19fed26a19fc162b19faa0cf19ef291319e9717719d2c26219d0ef0919d0ecac19ca3db419c319a219b8687c19b5a2d919a7173419a54838199ff519199f280d1991dbe1198f3edf196d02dc196c2e6d195bd87e19589b78
  | 8, 18 => 0x1c6c2fc51c63ebba1c6309171c569a5c1c55ac721c4d5a531c476a8b1c37015a1c24eefd1c205dd91c1b48fb1c15c1e41c103f461c0c404f1c0bd0931c05890a1c013c871bffe7321bf5e1041bf5b0b71befc4701be8790e1be746821be0f1111bdd8d7d1bd662461bcdfd331bca071e1bc525291bbca6341baeadfd1ba25f9e1ba0e8441b9ddd0d1b9c564c1b99bfd41b948ab01b90f4d01b7c610c1b736a3a1b726b871b6e66521b6db82a1b697d621b5bc85a1b58aa091b5778881b556d811b49a3a31b49a0901b449e0d1b35b3cf1b3431c41b30b44a1b30787b1b25e74a1b25e3651b21fb451b1cc1b31b0e0fc11b0d24b91b063d711afe9a501afb4963
  | 8, 19 => 0x1e2bde741e2b7a9e1e2849d61e2820901e277c711e19196b1e17f8ef1e144e8a1e1268ca1e0fa7f71e0e52ae1e0e28711e0cf6411e0a4bf61e06a6211df6a0461df3b04b1df23a1b1de930731dde14ec1dd03cdf1dc4c0e11db580121dafb77b1dad68741d8ffdc91d8cade91d8949381d8565ee1d8040211d7a80521d6bade61d6859bb1d6822e11d58d23c1d56c4c51d5524821d3115e71d2b93181d2496581d247aec1d22b7941d21a54f1d2062f51d1978af1d18c2e81d16d4641d12c5821cff62de1cf9eef31ceaf2321cea87951ce660241ce07cb21cde68871cd90b9a1cd2298b1ccefdee1ccba3cc1cc6f7611cc2501b1cbd9c101cb5e8b51c93ded3
  | 8, 20 => 0x1fc24f3f1fbe2bd81fb210901f9a4ca61f98ec011f97217c1f891b9f1f8854491f876c161f822fc71f74b72f1f73bf5a1f56b7ed1f5058701f466eee1f4033c81f39f1401f26d71c1f2265f31f1df1641f1b40f71f19a1581f0e06c51f03fee41f03501e1ef7046e1ef19a991eeec1591eed6b371eeae19e1edf54e81edd86831edd72701ecef2561ecb5e7b1ec7d0811ec652da1ec35e6b1ea772471e9f988d1e9f194b1e9b19dd1e7eb14c1e7de7211e7592f51e755a8c1e724a1f1e71776e1e68224b1e661a8d1e63db451e6293a01e5e17451e5b4cc31e59f8241e58041c1e516d2c1e5139f31e5013b11e48f5261e477c541e46dfda1e3fb7891e3f9370
  | 8, 21 => 0x21a8706a21a4c77d21a45bd62194af732191c27a218cb4502180d7fd217e25ab2163ae1821607633215ee2f22156379a214d3cad21436b59213c10fd2139ea662139357621391ee221355dca2125a8752116b07b211645ad2110a859210d411c210c61a420febfd520fe124e20f8844320f6f66b20ed85b020e406d720dcc3b120d53b2f20d2bae020cffa9b20c3733e20be1bd320abc54120907bac208cbf232084cfd92084a8cb2081c66b20796914207739ff205f567a205e5feb205b4efb204c8415204abf4e203e49432036b605201cd53c2014f6c62012479d200be5ed1ffd368b1fefda3a1fe232d01fd7ed681fd0f8631fcb2d161fca25501fc26cdb
  | 8, 22 => 0x23a5c82c239d881d239c03ec2396864e239255ae238cd02b238a1d59237cdfce236cd5f9236c32ab236af25323610b45236039bc23468ca12342d547233af72223370dab232c4edd232195c823198ee9231943502314a50f23141bd023139ad02312923d2302751723003b6c22fbbb1c22f6303d22d7916e22d5ac9322d1545222ccd52822c76c8722c01b5d22bb9cf522b79157228df1ac227bab032271ac23226d8973226b829e225c063a225bdaea22597dc322542ee7225266cc225160db2247592c2230ce0c22212e99221f0a0f220eda36220ec373220ca08e2203f03721edf0ab21ec20f121e8b36321e55fef21db0afd21cae1d021c6403221b55d68
  | 8, 23 => 0x25f3312225eeeecb25eaf4d125e1be8e25dd398e25d7e74225d5ea8a25ce221c25be38c925b9429a259c551b259210c6258d7527258d5dd0258ceff3258c16b8257471242572bcc32550b1c02545e9e225405e472536717a252fc8e3252a4d5a25282dd1252081eb251603b12509f57f25077d4b25063d2424fedf9b24f9360324f90a0d24ed466724e9720524e5ae9b24cd879424bed15324bab9d324b92adf24b570df24b4104024acb8ee24a7b2652498e6b12492a6542490f636245c3f4a245a37a0244445af2437871024324ae0243060d823f0e6b123dffc7e23d89a0723d50e5023d0769b23cf6cdf23c0983023ba850623ba557223abb3e723aab226
  | 8, 24 => 0x279a17622796d2572794243a279117b5278a12dd277b9ea027781b182777cfb42774be592772d2ed276fbca3276a58702763609f2753540727521d582744e97d27410d6d273a0a2b273578a5271cdb02271b9488271aab1a2712d13f2711d6cb27085b0227081a182701cd3c270181ee26ee22f026e3133426dda5a626d1abff26cfd2e326cd304826c85f7126c0d19d26bb83f526b77d2026b6c75826b4422c26b05ee226a2c4e3269f1c70269b937e2692c3c82690bff9268b5817268a97ff268122ff267f747326700d75266d177626634fe32651cbef264fe52d2640c4ff26311bf9262ef4952604df582600122625fb628a25fb3e9a25f874c925f6fac7
  | 8, 25 => 0x29b6284329b4c8c629b27d8c29a94a6629a36ba3298fe0be2982ed882975de822970dfbe2964790d2962a4fc295b61562937a485293681ca2932bdad2931f1682930456f2925652e290ab9d52905058928f01cd928ecd37628da5ab328d7b2d328cac30b28bd936c28ad13ef28aad9c028a985ec28a07b00289f0a30289e9fb2289015fb2884e7492880d879287f0456287a651b28788774286152fd285c93d8285801d8284dbbf82840a05b28303484282f6e7b2823bbeb281b7d0d2816f93f28149c1828136517280039e227fb74ab27f3614427f2596f27e6dd3527e01c7c27cd8c6b27c1314127bf85b727bb855127a587dc27a32ead279c0d67279b2ef3
  | 8, 26 => 0x2bf32aae2bf166a22bf101662bf099112bf013192bea56542be875e42be00bae2bde28172bdbcbf02bd1ffa62bce4bf62bb43f752bb1e0ed2ba773292ba644182ba26db42b9ee6822b9857e32b94444b2b92157d2b8289d32b7f48882b74da5f2b7426132b4164562b37dcf92b2c45fd2b1edc702b1bc8932b17dd662b17626e2b12d0cb2b03cfe62b0242992afa62812aeb983f2ae4186b2adbcf102ad765462ad105442acc7b582ac2f27f2a8d80ac2a8c93c12a8758872a7d6ddd2a7790a12a75447d2a7143392a6b02b42a4831d82a3d37c42a22e9582a11e7b32a0b936a2a06e9072a01efe629ffda8d29ffd1d629ee3a5929e3487529b65cf029b63a2e
  | 8, 27 => 0x2e22e2d52e202e892dfcd5272df1ee122de610a82dd6942e2dd52d342dd32bf62dced3862dc78d872dc391a12dbddca92dad8fbd2da205ec2da1c63a2d9fb5e62d9d87352d999d292d868ff72d81cd5d2d7aa40c2d6d228d2d6add1a2d69cf622d5f66ed2d5e4d022d5b05a02d4964e92d3c4e342d2d28a62d25d3642d23291f2d15d4c32d152e5e2d0f5a6d2d0c15f02cf59fa42cf4a41f2cf4538f2cf14a372ce16d0d2cde318d2cc272a82cbc209e2cbaee472cb8ac4c2cb008b92cad907b2c9b14692c9301a62c90d8cd2c8797da2c6fd17b2c68a2cb2c5db4bd2c58d2d22c5736ed2c527b272c49d4c52c3d0c7c2c1de1a92c1ce6562c1c553c2bf92f1b
  | 8, 28 => 0x30e2251e30de91cc30d423a030bd60ee30b918ee30a9c6a930a49446309700de3092796a30922e02309181c7307580e0306e4fec30661b213063740b3059716d30236054300a812a3008c6f2300590fa2ff9ab6e2ff1f5472fd4ee062fca65242fc3c1782fb896fc2fa8b1252f9ad1ac2f936ed62f83edcd2f81c31b2f6d5e252f665fea2f5b26ba2f4c7cd42f387b872f30353c2f1ae24d2f180b212f11eb792f10ec3b2f0a37092f014c3f2efa42272ef6b69a2eeaef342ee7bccf2eda28de2ed26be82ecd8bfc2eca1b752eb0efaf2eaf5d5e2e9944a02e9351942e7c9f5f2e7aa3482e7a7a4b2e7439b22e6edadb2e64ab392e4ddec62e4088112e2d9899
  | 8, 29 => 0x33376ef83317aae8330a110a3306ce7b330566c633033c3632ecab7532c954eb32c0a69f32c021e832b52ee332af32c132a36d4732a1e6ea329fca41329b311d328b876832870d8032756c163268aed032607e9c3255dcdc32557c9432557219325058e8323c202432353c66321af5983210f995320c1bb2320b0aeb32065f483205b5f031fa514731f613fc31ed482331e815de31ded4b831cf5dfd31ced84531ca339331b9b74b31aac46031a864c231a15c3131a1089d319c16fd317a203331565cee314a9f0431419a26313de8313121c230310e864b310b20dd310a730b3109ad9e30fe70a630fd7c3030f2eb1130f0d95d30eb7e7f30e7574830e2f8b8
  | 8, 30 => 0x36aa01b6369f69823686b5c136806cdb367a1388367807bd3673e3ec366c41d03667258f366502913636b6d736365267361f64e3361eb6a136194a9d3618c73b35e6600b35becfe0359928183578dada356a79be3551f3783540b3863536c7b63533f02a351f159634ff7c9134f6c0e434ee45df34db201f34ce7a6a34cc11a734c2f8ca34ab057234a9520634a60d8934a10bc7349cf8a9349c207a349a7932347febe2347b9daa34707ed1346afa76345ad2dd3449995d343c79b93429223f34271d58341fc98e341de75a341b1e593417f40b33fced9433e9b08b33d2304133aaa627339f38af339c65bf3395ed033390d60c338ca333338a7f27337a4fe4
  | 8, 31 => 0x3972e2ce3970b5f9394a527a39457494393e592c3938fba739213a17391d395e390d6cb5390a246d3908820a38e9f4c438e9ea5138dddf4338d968f638cd39a738b5980338ae893d38ab1dfb388b4bd438853cea387f73c038792704386b90eb385df510385c17be38553d3a384f3cc5384d2f9d384777fc3842a06a38420dc938264394381545ae37f4cfd037dfc1f337c95a2e37be18d537abcd6337a16f8e379831b33796f0b837958aa4378aa347378487de3783cc41377e72ed3777874e3776bc9f376ffdbc375c31ee374f7b4d3730aaf5372f2ce9371f9f58370610e23705f3a336fa992636ed0eab36ebaabf36e9b4de36e4d6e036c5742f36abf7b2
  | 8, 32 => 0x3c437e273c3b66723c32294e3c29f6063c1a6ee83c1570cf3c0f87a73c0287f63c0186423bfab8b43bde36a83bd8e42e3bcf2c2b3bcbb1963bbd53b73bb9c1273bb19efc3bac26a73ba6788e3ba4722b3ba170223b831b103b8130393b80d3a53b801cbc3b792eba3b6fe7bf3b6fb80a3b54e1893b3dfa9c3b38293d3b2882633b260daa3b1992113b15e0fb3b06f4f43af9792c3aeb86bc3aea14c53acc76903ac90bdd3ac70b1a3ac5d0cf3ab5928e3a9e293b3a934a2c3a833eaf3a6623c73a5235143a2e5c883a2e2c183a2523e13a04e49639f1d03739e950f139e493de39e33a9939ddd23339a4aab439a136a83995213639924644398d8acf398475d3
  | 8, 33 => 0x3fafec013f98f0883f7bca323f74c7353f45fcbf3f1dee1f3f172a5d3f0028873ef927253eea2bed3edecc023eb936f23eb2e7d43ea3c7de3e9c09173e9331a43e8d00b43e753bb03e70b6583e61e7e03e5784fc3e4ab0dc3e41cc1e3e3089d43e2e27473e16fa483e140b213e1393c23e0d74483e064c023e013bc23dffc9c63deaed953dd5d1c13dd4e5803dca1f7d3db6da3b3db4ebf43daaba523da7b3b53da32bc63da1925e3d9253f83d669bfd3d4c38393d44c08a3d38dac53d2593993d0e53283d08ee643d0801793cdabede3cd85cd23cc63f523ca38e123c9a846a3c976c1d3c849daa3c8353973c7939ae3c686ed63c5c5bd23c528c903c4be6cd
  | 8, 34 => 0x427382b74266566a4261f304425e31c442515302424f315b424a42904248d2cd42408b5042200f25421b48284210592f420e574341fcdde741fc54cb41f33a8241d04df241c4966341a82d19419aac3f41991dd94192fbcd4186baa2417819b241658e8d415a35d141556d41414e1d9b41476a89413f3aa641035ffb40e3a0b840d934f840d3487c40d0fea640cd671540cb005240c7e70740c4610040b0f8cf40ace5ed40a85eab40a16a2a409158dc407842df4035c68240291b62401dd72340160ae24011a23640106cb4400ed1ea4004c0d94001fdaf40012c273ff6d58c3fef5c503fe8a0263fe87d793fe0b5a33fe06fdc3fdd29653fd2aacb3fbe8184
  | 8, 35 => 0x460273c546000fd245e6094e45cf8def45cb833b4596d49d458a3fb045833589456803eb454ae2b5451f37d4451b37f9450bce7a44f9471a44e487ab44e4620e44e140b044d192af44d03b2444a1f91244902830448c154e44873e81447f6ae944795a584473b7c3447181b4446f60184437f6d5440b8c13440934a743f58deb43f3925543f2dd6543f2c6d143e4f54443dedee643dcf02d43d487a443c2808b43bd978a43b750fa43a6cecd439ac84e437e87c5436fc26a434fc4c843438258432fd0b7431aa30e431901e643163b94430f921042e7327e42dd2a2042dc17c042d28cd942d0432442c2937d42c27b7742bbe5ed42ae8d9542ab9d0b42954d0b
  | 8, 36 => 0x495c17e1495c081349542e92493db084493b44ca493a4d014926744d4920daaf4900642248fbb5d548d6f43248c0a11748bf6fd948bd5100489be5f0489bc74d489b101b4892161b48812873486d8b50486c25534868e0344857b335485114104843f1aa4836c08248322850481f881c47fa1b3247e2d06747e1996647bfe51347b99dda47a5451647936e35477fb4b8477f1ed3476eb6fa47598cda4732e4ae47253e22470a627b470813ec470337b74700051246f1d93946d9299546cc60ce46b7986f46b64bf346afc56346ac3611468eb2214682fc08466deff1466b23f14664c2ce463cc3854637cc21463687bd4636413d462fe98e461bec0546168c2a
  | 8, 37 => 0x4cb52f924cac131e4c9b77ea4c92e4f44c82385d4c81ebfd4c7ee0fa4c7ebb604c7dd2954c7149444c5af3454c54ddc14c4ac2b94c422b974c1f758d4c1c0bc84c1930fc4c0b794d4c03835e4bd73e384bd362c94bd066794ba299a34b9ba3ea4b8f85844b8f34f54b846afa4b7b5cae4b57cab34b4fa2284b4d6d844b3d93f44b3727814b1b076d4b109e074b099a024b02e7164af7ca634ad6ff654aa4453a4aa1d8334a871bb24a7a313b4a79d2164a7658c14a71ce384a6f63944a6bccc04a59ece34a573f2549f9923a49d9feb249d63f9749b752bc4982fc9b4981728e497fb031497a9c3e49782beb4970ab8a497041da496fc1ac49696f11495ef23b
  | 8, 38 => 0x50295e2a5022fa23501edf04501cad5e500c801450054e3c500278644ff0f7644feffdfe4fe2b4ad4fdf589a4fd88c8e4fc2f4f84faa59684f9ea8634f9e9e3c4f9221004f91352a4f72cb514f71179b4f6eb4e54f52c2784f2753654f1656e24f0fb9d04f09b3314f0922304ed285094ed009f34ec45ac74e9f04104e8e86ee4e8d2a2a4e86f3dc4e7292774e4c144e4e3c1a694e33f1b84e19aa114e0fb2ca4e08ec434e028f154dffc8704df22edb4de1d3224dddba294dc9c53c4db536bc4dabeeec4da350874d9291fe4d7df0554d563d2e4d4cd4494d3e1ed84d3a55d84d3320ad4d2640764d0eb2024d0635284cfcb9844cdea5dc4cdb59604cc9ec48
  | 8, 39 => 0x54aa2deb54941c2c5493695a5474dccf547462a1546191425441d4e35418458e540ed00153fe0e6553da419453c2093f539f979053945c03538f11ad538a41bf53827a8a5377b5855365a00f5362d5d3534c2d9c53276c7c53230def531e6c10531d96cc531c165c52e9867452cc250352c4ef4452b2285752a3de2f529a1335528384385282d631527dd906526a3fa45249a5b85243cade523facd552354771522f72ed52157d8951f7db0251cf51f151c7936251b3d54a51766a895171e02651702f715164b7ad51431378513bbe675137ff5c5110f49150ea69ea50e5c09e50de8ccf50c59eb350c2b0d75089df3750725b0d505cf6885042e3ee50382cb0
  | 8, 40 => 0x5922ea86591d602759054e9258ee9bb758db070258c00c0d58b1aae158712b435870106458210f6d580d95a057e6a97e57d3238657c4bd1f576926e9573f544b571a3c8357104413570bf59357060b9056fffe8e56ff797256f40c7756e7b5fa56e763b256c33bb556c054eb56aebe8156a3da785680bd0856769f8f565e9858565d086756483c2a563f4c16562f8469561c23d8561aac5c560cf18055fb140555f8b2a655f5e25955de8a1f55b7479a55a650bd559f13eb5595dbee558beff55569e28c55423dc3552e6a25551d7c9e54fb070454f865fb54f38ed554f0e9b754dc555054ccda9b54caf7df54cad82554c77bc354c4851654c0b15b54b11a9a
  | 8, 41 => 0x5f153dc55edc81815ec672d85eb2801e5e9cf35d5e9c005b5e99d1705e90800d5e7703d75e1f4b115e0655ef5e0501665dec06315ddaf2af5dd0fc455d9ce0895d8fcd165d8b41c45d5165dc5d1e0c965d16d8ca5d02896a5cf71a425cf4220f5ce15d685ca4974f5c662b645c5bb76e5c09c4495bf0fa2a5bde13da5bd2a85c5bce9ffe5bce7f165bcb13d25bc3e5c25bb8211a5bb1851f5ba647875b780cec5b083f525ad9f5405abdc3fc5ab1a4e25a5a86da5a55468b5a44c58d5a30249f5a2acee25a25d2055a210f265a1ccdca59f46a0f59e1a93559d2cdba59b7fcc05998372e5982e09e5975c4eb596ccb5f595dd720595057b9594638575933d2b1
  | 8, 42 => 0x642bef0e641c5bb963fc2e1f63fa3f9b63f14c3263e0daa363dd61a663c3900063c056cc6395570663902cd56380182063716d646355c3f76352eb536339aa1a6334a95e62fb681962a5a239629a1126629727dc628cdfaf6279aef96261a171624bcccb623c88466238695d622ef63a62240c35622276fa620fea4d61f70a5561f4b51861e0086f61a4e4a2619effe161863d23615467286147bfd961397dc461221f8f611ac55a611719e0610425ff60a59bea609c619f608c936a607e427160647cc060590d04603151995fe5ed375fd61a695fbc5f0e5fb6e66e5fabb4665fa476f35f9b8db95f93e55f5f8674075f447db95f4037585f22ee4c5f1c77aa
  | 8, 43 => 0x6ae1c8036ac5fe006ac17e616aac97826aa985366aa332276a95643f6a90d6886a8e35cd6a81fe2f6a469bc66a23ab946a1aae1569e1945d699b4b566995a289698bc2366983c9a76981eed16965a20f694db2fc6938dd466937ce2e692c9ef26900a5a468ec390568e3348068a91fdc68919ede6889f7aa68632e76685eff93681b22e5680bba6067f50e0767947419676e8fb76768140267509cc567502861673ef01567355c0466c2cdef669e58b3669cbfb4669afce2667ac98f666787f4663da2ed661fac0865fdc9f065f1d3da65b52f0065ae5702658ff218657e3cb1654e7b8d650b8bc764f20fea64c7305b649c81036487ae196444892e642db4f8
  | 8, 44 => 0x724fe038724e456e724d3479721539b47184995b714bfcfb70c0b9b570b4f6ab70b1b6f870543f7e7047e44470302ad97004ff106ffad4406ff5963e6feceb0e6fe6876c6fd04ef36fce157f6fc629b76fc0dfd26f916cda6f5bb43b6f58f7c36f54e4e16f4e71fc6f11eb216ecdba586ebb4cc16e84cab96e5b81f66e47a7ec6e20c5d16defa2b16dd705cc6dd67fbc6d8cb8586d6ae8cc6d65ac4d6d5138c16d4c707f6d3e23cb6d28df9a6cf2899a6cd5166f6ca9cd3b6c3dbb556c29589f6c2856986c1225276bee2b116bea76b46be5b1306bddf7356bd4c10e6bd100ab6bad7bab6ba8144b6ba691ad6b82165d6b7d33cb6b78dcaa6b105ed16ae448e8
  | 8, 45 => 0x7b9ec2d97b5a27e37b22aca07b06eba37b018f4b7aed08d57aca498b7a92bdda7a8efa617a8ccb757a5278047a44677579c677c7799adc39793878e079340fc079120f2d790ad0b878ee77ba78be22d17839380c7837a2857800a00077c03bbb7777657a773ab2ac770bcec576d1e14e767b924b766d55cc765403917618654276002d6675d2637c75c9ba77757c98e9754a27d875414df075313ee6752cfb8a750903de74d8596b74ae3a0a748f851c745cf244743953bc7438db5274130bd274129f8273f0d1c373d80c1773d806ef73cdc43773714680735d9d23733bdd82733598eb732c82c87318b35072bdf13e72a9d8df729052dd72735d36726b8b49
  | 8, 46 => 0x87df54e787c09ec3879ddcbc874c44de8731f97d87179b04870414b4852f748184c8a23184994089848b61e284890f1c847892e4845e804a845ab41b843e947e8425e5d08418d0d1840d430683eef8c883b6a09e83b2b57d83ae5f9e8393fbe98389f4fc83784b8c834dc402833dd44e82ee644582c32391829cbc7e827b6aac82524c14820e9f4a8204502281fec16481fe377a81fd568a813016c58130016b80b6862c80799b1880637ef57ff94f8b7fef7a057fd642d17fa744ee7f40c8d97f1ed5fb7efd7e997ebe636a7ebd748f7e90890a7e7f98ce7e71ed3b7e28e9637d4034927d3572777ce84a747cd8d37e7cba07c27bf873b97bce071a7ba16da9
  | 8, 47 => 0x94494199941091ed939ba5529305cfac9305042892f8cca792e6ea0f92c45fc992573a6a922ce0659227485192141fc49207a08491f8e42991d44855917d77d09148494d91391be69113a2ba90f2d9f090ccaa01903a07b58fa43def8f884d1f8f6135848ef38f198e8b61ef8e88bf3f8e1b98308e1194518dfb607c8da573d08d84a9798d7425378d3009928d1bab228cec40758cd964bb8cd53edd8c98b8bb8c778f158c4f20c68c4c822f8c3957ce8c36d43f8b9f9e938b1cc0208ac6ffa48ab007928aa5ebc28a4a830d8a21fb5d8977fe13896c9c9e8965c2f089626c59894d144288cdd0f988b6131388a10f0c888f8b9c88892b54887ce9ea87e217fd
  | 8, 48 => 0xba36f9dbba1b7ca3b9388b3db8eca03eb79d3d90b79c3501b77c38f2b63a59f8b522cf4cb47c2f66b3394c39b04bfde4af80b665af507ff8aefb186cae3c991bacf61d51abf39abfab60f873a9f8620ea7f53314a6cd4d15a6ab0b86a535c912a455726fa11191f4a0c063089f99ef6f9f82db349f074d239e74348b9d577f529d1992669cfe4f8a9c5474e89bc55e359bb3cc369b15c0b59b0d9c679ae7cc279a89a54c9a7d11299a52c1a09a37395a998be1649985e9cc9983301d993c958f98df452e97bb0c7997a9dec797826af9970eb225966738579638cb9c9619c3c695916ad0958b308f956ef62c95026e2694d624d294c54dec94a76d719494a27d
  | 8, 49 => 0xee092ebfe227e5b4d2bc6351d18057cbd14d1923c81d0e0fc783e54ac71ad989c6397325c5ddd76bc49d066ac476306ec28ddbacc21e08d8c1ef4465bf426830bf1d2429bd55dc7ebbc362bfbacbb856bac9d606
  | 9, 0 => 0x99b0cec098434f4096800810958a757093852f1091c8009090539cd08f35af208ef394508a4095e085b85c8083550080833f08107db97c807c4f17b074f5184072f7f9a072dabad072b4421071ea43a06eb5efe069910f8068a0226067efe5e0642e70006313f6305dedabf05d273320576d5110542e9eb053879fc04d9263804d682d404b6598804abe7cb04a8654f0487c30204782a160430c5bf03f40f8503b7b653039fa6b503976f44038f5dbf0383e8be034b3afc0335e21d02e8416a029f3d030225911701dbcf0801db85a701b3d98b01b0f80c019055c00164f91b0163536b0149a9e5011ae94c00ddf2a300d5075b0079ee1b0028e6e600274461
  | 9, 1 => 0x1148f4dd113f09bd1130462f10fb98ac10bf018910b715411082a12f1069f281102bab53100673930fed338f0fd78a7a0fc3b1df0f597a970f3ad1d20f0eb80d0ebf39420ea43b7c0e8b8cce0e5596ce0e4252850e3257d80e1e05440e0fad290e0815b50df8ccb50d1f0d050d0d0f390cf079e20cdb76c20cd5cba30c96cc030c8c6ab90c7bb71d0c773f860c5d09e50c51f0e90c2409300c1163090c0f84510c0377fc0bfe0a830bbf9b690ba542880b7bd4250b5fc9d00b15f2c70b0609310afc833e0aefa66c0ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a616f0f0a39e9750a39349c0a311e9e0a1fa6d60a165c0409dadc4209cffd8209ba04ca
  | 9, 2 => 0x1b840dc81b7555841b3c369e1b2c93f61b23c1681acd78dd1a80a4a91a3eff681a19358c19d9378519cec221198c70731935d7e51915790f19056fde18f6971718b8376218a4f360188416221859c37917beeb9217a4d8f8179e92531783eafc175364fb1737156216bebe4f168f19c115ecdf7b15d59321158a5a4a15847400158378621566e6f2149d58781487308f1480c3091472a59a146bfc3014675938144d75e4143d7d1d1416aabb13e03d4013d5d67113b6b7da13ab5aa213a62290137c4e3813753dcd136fccfe133beb4813172ba712859ef0127e08431277236c121dabb8120d0f3e12034bf411f9607711f56dd811f2fca411aa665d118e5e79
  | 9, 3 => 0x281f54352812935527fb74ab27dc96a0279654aa2795f4ba278bc274278082fa277001772768b49227561ea926e769e8267370942629e4ba256c840d252c39f925050bbd24ebbc022485daa4245f8e492406283b240101dd23d4433c238643e1237cdf7523771c992374e4992337f35b23013e4f22800a9a227957f7222e065121fceae32192b39b217a73ff2161c5512152b306213adaef20fe59dd20ed85b020e98c79207f553120413c611ff5d5fc1fa127401f714bb31f598dcd1f3737ef1f1ecd9e1e4a28f41e1770491e0d69d71dfcd0841dedaf2f1de811f31da0ad9c1d6cc1251d1de21f1d15af381d12c60c1d0757211cca14431c4f9d401bf02e49
  | 9, 4 => 0x38d28ff338bbdbcc38b59803386f3fd63856a686375cae673739210536dafc0136b8da2f367039433644442c360b263135758c3a351f4ba534ea464934ac1e7b343d60ba32ebe7773281b02f326090e23242a89b321af59831aa4f80316461b0315b8c3831086d2130f8a7682fa4cdee2f7ff2802efa42272ee480802ed6cecf2eaf12402e96285a2e4d59812ddbcebc2dbc729b2d9c2f0a2d8692982d3e919c2c6d94d32c6412602c54b4db2c3f58a52c1b908a2b7606152b61d0852b3df0042af013f42ad765462a92cbe42a8c93c12a8bda8b2a7f57d22a6571862a134ad929c1469029a87ee229a733f6299d586a2993b03c298a64c92948805528e43b1e
  | 9, 5 => 0x46ab6fb4460f732745af40824575963844618ebc44474d2343ff70dd43d5596343ce3f7143cc671743baff444387ae15437784f04328eb0143193243431541694299077f4273a13c4247033641f4466341ce8a6741a5e6104157e95441579f7d413f3aa64127055141082a1640fbaa5140cb0052404f1c0b40350971402b00354004bb263f5b22933f236fb03f2081f13ea9d6383e70b6583e56a3be3e1d5bad3dd5d1c13d48c3e73d4653de3d442b193d421e443d2f19f03d0801793d01460f3ce4cc763caadeff3c82caf53c72e43a3c5548163bef7fd43b8d1b9e3ae53f653aaac2cc3a74c38c3a6348c139d18c6139b9f0063958a0f33956327f38e13390
  | 9, 6 => 0x5d2251fb5d16d8ca5ccd19515c4f4d0e5c2d37a15aa362225aa27c365a85d80d5a718fc25a659f5159f2f1e859edaa74598c0c565974a303595bcad8586cdc5d5863acf85829b97a57b36da457071c3856f672fe56d70d6f56be7b5a5677e95655dc0d5c53580fea5341743e533d683053294e915288adbf51e4efb55148bef5512cdc4150f88b6650361d054fb656414f8c4ec84f47666b4f23b3f54efbd6594e7655754ddd2f934ccc08244c976bcf4c439c554b8bd0864b77e89b4b4f885c4a225d6049d0dfe649b3ae9c498946894982a83a495d046449179347490f85aa4827f46a4824f9f14795521e47311ff74719203d470c16e746b54ddb46ae7979
  | 9, 7 => 0x8059a2527edfe1557df89e587d8efbe07c5b23ec7bcd98a97b5706cb7a72d59579d4c5a27979534176ccd57276104223759d1f7e74e40e3c741349ff7380a7b37374bfbf72e473be7289c442725b97fd724d3479710a5196707317f8701382ee6ffb47d66fc605806ecdba586e9f6f316e6463096ddf9bf86d5aa46c6d097f346ce1db266c259e326c17de8e6bdfc9916bd100ab6b6945db6af684036a971b2969ccab81698745fb691c354e689a8b93669917df6656b49665bf9eef6589e6d064bf7039645167ba63e0daa3637cf86f6379968f61da8d7c616e6cfb610539fb607c14dc6035215e5faa0f485f4e23435e7a48b85e39d9dc5d3c4ef45d296075
  | 9, 8 => 0xf0c94cbfdcc13441d8a058a1d79c86cad2ef6187cb3bf18ac16ff612be46a967be137c31bc2f8825b6b87180b3550becb2f317fab021488aadb40031acf61d51ac011ed9aa0ea173a9c29e40a7da70eca11191f4a0c063089fc5eb309c9227ce9bff42339af4a6149a89a54c9983301d9953801d980b97869767c512973ed5bb94a40e899315d877927494e291f1a28891b43b4190ccaa01904481bd903cbd4f8e2c693f8d4cfa1f8c39ef2c8bd8affb89aa20d689a80555896c9c9e88d9bf08875b116a86c211448487b30c843c7a358418d0d18389f4fc835f72f382af41db826bd28481fd568a
  | 10, 0 => 0xbe137c31b2f317fa904481bd5c4f4d0e586cdc5d4328eb013f2081f13d421e44343d60ba2eaf1240227957f719d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa25440305000c50140d301001d524440302000c9244d1303001d1534403040004d324493000015d4344030500115028403020011d5244030500000000000000010d564403020018910151302001195444030200085014093010000000085100001d5344403040000000000000000910384030200119100c93050009854440304000404240a305000000000000600000024c92000015d234403050010d028403040000020485201000000004d10000159100c930200000000000090011943440304001d5344403040000a35440302
  | 5, 1 => 0x912350d303000400494d302000405340a30400119354403020018d10115305000851348d30000151048403028211d6544040200091344c93030000e24440305000852040530000000000000000015160105304000411240930000109654403020000000000007001d954440302000003048d2000000000000008000000000000700119100c9302000400494d302001c4605513020001a54440302000400590d3050008d03409300000164244030200000000000080010d56440305000d1424c93030015924440304000851348d301
  | 5, 2 => 0x4d124c9301000000000000600159354403020000000000001000000000000100000000000010008d2040d3010011954440302000163444030200095100163040015160105302000851348d3000000000000006000d1424c93030000000000000000c9244d13030011561141302000403541630200000000000060011d32440302000914348d303000c9314493010008d244d13030000000000006000000000000a000991014d3040014d64440305001cd24440305
  | 6, 0 => 0x380a20300000000000000000001802201000000000000b000d804840302001cd25440302000000280e201001910384030200000000000010019c144c0305000000000e100001c014416302000000140e201001d95444030400000038122030001a65440305001d126040305000000000a100001d1254403040018002855302001d1600843050000000049100000000000000b000000000000e000000000000b00000000811000000a058403020014d5644030400000000000010001e6544030400000000c4100000000008c101
  | 6, 1 => 0x8d65440305000001300a201000000080e201000166101130500000058052030019c05451302000000000000b000000381220300016048403040001205840304001cd254403050001e65404304000000480e203001d8504513050000000000001000000004910100000000851000000000000000000000280620000000000000070009d344403040001e65440302000000084d2000000e644403050000a03840304000000480a203001d546404305001c0644c4302000000000000c001c01541230500119544403020000032481201
  | 6, 2 => 0x280d201000001340d200000000000a10300119254403020001e56440305001d954440305000000008510000000000000040005c564c0304000000000000b0001e46404302000000000000e000000004d10100000008062010008d058403050000000000000000000000e101000004341620200000000000030000003802201000001048520000000038062000000032491203000000008d101000001014d2040001a04840302001c0644843020000000002101000000000000b00180454c430400180644553040019c35440304
  | 6, 3 => 0x1c4564c03050000000000006000000008d100001c064455305000000000000f001d56444030200115601453020004063509302000004240e20200000000000010000000000001000000004d1000015161101304000001044d2010001e60051302001d954440305000000389120300000000000030000000085100000003240a2010011d06840305000000000000200119354403040001225440302000dd654403050000a04840305000000000000b000000280e20000195011053040014d644403040004002951302000000000000e
  | 6, 4 => 0x9101001c9654403040019d038403050011d600c430200016464043020000000000000000002040d20000000000000010011d3604030400000000491010000000000005000000000000100000344402020001236040305000000008d100000000000e1000000d1044d3010000000000007000000004d1010000d2048d3010000003802201000001240e20000000000000000011d1000a30400000000000100000000000000000000380a203000000008d10100000000000030000a654403040000000002100000000000000b
  | 6, 5 => 0x1c4054123050019d03840302000000000000200000104492010000000000001000000008d1010000000000001001cc655013040000a03840304000000000000b000000080e20000000000841010000a60145305000000000a101000000080e20000000304c9201000000004d1010010d100c9302001800488430200000000d1103000000008c100001c40440e3040015d2604030500000000c0100001d8300513040001260055302000000000000100012600553040000e424403020000000000010000000008d1010001603840302
  | 6, 6 => 0x85101000001014d2040011d06840302000000000000b0000032409201000000000000100000124812010000000000006000002144120100000000061010004d124c9301000000000000b0001606840305000000000000100000000000100011d25440304001050680430400000000000000015932440304000000080a2010000000000001000003240d201000000000000b000161000a3020000405812302000000004d1000000000002101000004540a202000000280e203001d851480305000000000000e0000002895202
  | 6, 7 => 0x12068403020015d61011302000000000e1010000042440204000000000000b0011d600553050000000000001000dd2444030200000000000010019501105302000000088d2010001205840302001d851411304000000000000b00000000000010015d644403040015932440304000404248d30200000000491000001501012304001c0644553050000004949204000000004d101000000000000800049104093010019d02840304000000004d1010000000041101000000000d101000003100a20000000000021000000003881201
  | 6, 8 => 0xc934491303000000000a10000000024492010000025411204001c934440304000d1325093030000021405201000c9564403050000005909204000040581230200119544403040000e2444030200000000481010001e464403050000000000006000000008d101000000000000700000000491010000000041101000000000e10100000200062010001206055305000000280e20300000214c5201001d1564403020000003806200000000008d1010000a254403020019c154113050015d61011302000000004d101000000008d101
  | 6, 9 => 0xc000000000000100000000000110000000000010000002140220100040039493020019502840304000001044d20100000038062010000000085101000000000000e00000000000010000000000001000000000000100016068403050015d644403050011d60084304001c46441530400000404d52020000045440202000c904840305000000004d10000000000c510000000000000090001802851304001d1524403050000000000003000000000e1000008d0584030500000000000100000031441201000000480a203
  | 6, 10 => 0x1910384030500000124c92000001610012304001d13544030500180454c43020019c25440304000000008510000000344912030000000000001001d8310113050000000000011001891015130200000000000030009805840305000406250d3040000032509203000000000000a0018404815304000000008d100000001014d202001d85141130200000000c91010000a544403040000000000001000000000000000016434403020015d1000e302000000000610100000000c910000000000491000000000000004
  | 6, 11 => 0x9d6544030500098058403020001205840305000580381530500000000000000000000000000000000000000100040058c9304001cd644403020001a058403040011d160c03040015910109305000000004d1010001e3604030200000244d1203000000180e2010000e4244030200119058403020000000000001001c9344403020000000000000000c5214c9300000005055120400000000000030001e011453050000e06840305000002100e200000000180a2010000000041101001d851480304000150101230200000000c5100
  | 6, 12 => 0x1d13544030200040038c93050000024440202000000000000e0001e644403040018465411304000000000e1010000a0584030400000314052010000032002201001c934440305000002040e200001c4605153040000000002101000000380a20100000000c5101001d8310113020000031115202000000180e201001d9544403020000003405201000000000e1010015904840304000000000000000000000000010000000000000000000000a101000003444020200000000000010000000002101000000000000400000008c1201
  | 6, 13 => 0x84d201000000000000b000000000000e000810348d300000005150d205000000000000000085314c9301000000000000100009104493010015d260403040000002806201000000080e2010001e6101530500000414d5204000000000000b001c0644c4304000001340d201001c04141630200000204c92010011924440304000000180a201000000000000e00000000000020015160084305001911014930200000000c91010010d0584030400000000811010000000000010001192544030400000000000010000000002100
  | 6, 14 => 0x314052010015d360403020001a54440302001846541130500000414d52020008d2144d3000015d360403020000020151204000000000000300180058513050011560084304000004341620200000000000010001646404302000000000e1000000000049101000000080e201000000008c1000001201145305000000084d2010000000000001000003448d203001cc56440305001d1600843050005c4041630400000000c11010019c32440305000403448d302000000080a200001c45040a3020010905840302000003240d201
  | 6, 15 => 0x80015d610113020008d214c53000000000000003000000000000a000d1038403040019c14415302000001248120100000000000060011d3604030500000000c110100016644403020000002909202000000000000300000000000000015d600843020010d65440302000000000000700000000c5101000000010910300000454402020001e610113040001260055305000000008510100000000851000011935440302000000380a200000000000000a000000008110100000000000000000000000007000406254d305
  | 6, 16 => 0x1e3604030500000234c12010005c30016305000400381230200000344912030011d60055305000002340220000040434c93020001e65440302000004248d203000000284d2000001624440302001910384030200000000851010000000040101001cd544403020000000000001000000000000400000424402040000000000000000000000000e0001802851302000000008510100000000c91010000012409201000980584030500012060553020005c300123040000000000000000000180a20000000230062010000052411205
  | 6, 17 => 0x1d543440302000000488d203000004554520400000424c92030019c2544030500000355412040000000000003000001240e2010000e65440304000000008c101000d132509303000000008d1000011d61015305000001340d20100000000c910100000000c51000000021115204000005444020400000104492000001254440302000000000000100000000c5100000000000000700000454402020001660051304000000000e1010001e0605530200000234122030001c5648430400016354403050001e6005130500115600c4302
  | 6, 18 => 0x1a45440304000161001230400000059092050000003806200001c0414163020000000000000000000000000600000000c51000000032406200000000380a20000000000000000000003405201000000000e1030001e65440302000003540e2020000000000000000002440e2030000000000000000c93449130300016068403040000000000000000000000e101000000000000e000000000e1010008d2040d3010009805840302000000380620100000009512020005c504123040000000049100000000000000b0000025545202
  | 6, 19 => 0x4d1010015d160c03040000000000003000000384d200000410344d3000000000000003001594244030500016644403020000000000000001c846545304001590484030500000414d5205000000004c1010001e6444030500000000c5101000000000000a00000000491010000000000005000000004d1010000e04840302000003440a20300000000000010000000000000000000000e10000000000000090000e06840305000000000a10100012028403050000000000007001090584030200012260403050001e64440304
  | 6, 20 => 0x2000000000000100040534c93040005c564803020000032412203000003450920300016344403040001e01012304000000000000100000314412010019c40455302001d851411304000125644030200040048c9302000000008d1010001a04840304000000000a1010011d2604030200040254163040000000000000000002140520100151600843050001803855305000000000000100000344c920300000000c11010000000000000000000000000500000028062010000025541202000000000a1010004004816302
  | 6, 21 => 0x180e2010000025440205000000000000d000000000000b000000000a1000000a06840302000000000000c0018d101153050000a03840302000000000a1010000000006101000400581230400000244d1203000000000000e00016038403040000000000000000004340e2040000000000001000d132509303001d8514113050001e654043020001e26040304000000000000300000008c92010000000000009000003440a2030001a05440305000000080a201000001010d2020011d160153020000000000001001d564440302
  | 6, 22 => 0x355452040000000049101001196005530200149048403050018045484302000000380a2030000000000000000000008d100000000000000e0011935440304000000008410100016464403020000000085100001190384030400000000000030000000000004000000000000e00000535412050000d1044d301000000000000600000000851010001e6005130400000000000000000d2048d3000019c35440304000000000e10000000000000030001e06055302000c9048403050001e644403050000000000000000d51000a305
  | 6, 23 => 0x159254403040000045440204001c04140a302000000004910100000000000000010d05840304000000000000b0000a03840305000166101130400000324122030000e454403040000000081101000002340220100191068403050000e654403020000000049101000000000a101000000008d1000000a544403050011d600c43050019502840304000400580e3040000001849201000002140e20000000424402040000a06840305001c450412305000000000000e0000000000010001513604030400000120022000000001409200
  | 6, 24 => 0x400280e302000000000a1030000000000009000000000000e0015904840304000000180a2000001604840302000000080e2000001210109304000c9244d13030000000006101000001240520000016600843020001a04840304000004340a202000000008d10000000000000030019c405453040008d4344030400000038802010000002806201001d804545304000000080e2030000a04840304000000280e203001196005530500000008122030011d36040302000004540e202000005441620400000008062000000000000001
  | 6, 25 => 0x911030000a038403020011d600843020000000009101000003440a203000000280e203000000000000b0000000006101000000000000e000000008d10100000545052020011d610153020000012409201000000000e101000000000000b001d5044403050000000006100000000004d100000000008510000012011453050000e65440302000000188d2000000000000002001d954440302000000000000a000000000e101000851348d3010000000041101000000000000000000000841010000000085101
  | 6, 26 => 0x1d160055302000000000000e0011560145304000000000000e000001014d2050000000000001000000000610000180454843040000000000001000001348d201000000380620100000000411010001101016304000000280e201000c91010930200000000000000001c65451304000000480e2030018405811302000000000000b000000000000b000000000000000000000061010000000000001000000281220300151611013020001260055302000000008d1010000000000003000000000000700000000000030000000109103
  | 6, 27 => 0x480e20300000024062010001c145413050015d6010530200000324492010000e24440304000000000000200000000000010000000000003000003140a2010011905840304001c0615153020001e3604030200000000c9101000400280e3040001e464043050001a05840302000000000000100195028403020001e260403020000000000010000000000000b001d1564403040000000000001000d80584030500000038852000000000000001000005354520500085314c9301000000000510100000059492020000000000000
  | 6, 28 => 0x40001602840302000000000000100000000021010000060515202000002445520400000000000000008d2144d30100000000d110300000124c92010015d600513040000e434403020001e61011302000000000a10000000000c910000000000000100000000000011000000004d100001cd654403040000e0484030400000304c9201000000080e201000000000000900191610153050015d0605130200000000c910000000000000010008d53440305000000004910100000000c410100000000121030000000000001
  | 6, 29 => 0x11d600c430200000000491010000000085101000004340a2020001e464403040000000000000000000000000100000204c92000000a160113040001501012304001c465411305000000380a203000002350d20300000124812010011905840302000000004d101000001348d20000000000000010000000085101000000000000d0000000000001000000000a1000001e360403020000003849201001c40440e3040011d601453050000000000001000000000510000040424c93040019c154113020000000085100001c4464c0304
  | 6, 30 => 0x1000000000000000000000000050015925440305001c06550530400000124c920000040534c930500000000000060000000000010000000000a1010011d61141302001cc64541302000000480a203001d841480305000000180e20000000038842010000000085101000000000000a0000e058403050001e6544030400000018c0201000163604030200000000851000000000000009000d1325093030015d600843040001a05840305000d80584030400149100c9305000000080a201000000000a1000000000000007
  | 6, 31 => 0xb000000000e101000dd65440305000000480e20300012610153050000000000006001c8464403050000002812203000000000000300000000000000001c65451305001910384030200000000851000001601012302000000000000c0000010402200000161000e302000000080a2010001610012304000001040d2000001e61015305001805448430200000000000000000000000007000000000e1010000a564403020000000006100000000004d10000000000000010000000000001000000344d2010019c40455302
  | 6, 32 => 0x8d214c530000000000000110000003806201000000004d101000d11000a30400000000000000001e610113020000000000000000000000000b00000000c5101000000000e1010000e644403020001203840304000002144d2000005c2001230200191058403050010d46440304000491348d3010000e25440302001c015412305000000008d101000005340a20500040524c93020015942440305000000000000c0000000002101000000188c201001d81441530200000039492020000023481200000000000a1010000000000000
  | 6, 33 => 0xe06840304000000180e20000000415512040015904840302000123544030200016644403050001a05840302000403448d304000000000000b0000003891203000001300a2000019103840302000000080e2010001e56440305001d850451304000001044d20100180454c4302000000000e1000011954440302000000000000c0000000000001000000004910100000000000010001664440302000126544030400000000061000015d068403050000003806201000000010910300000000000010001226040304000000000a100
  | 6, 34 => 0x61515204001d106840302000000008c101000d1325093030001e644403020019c32440304000c9244d130300000000000030000e244403020019c3244030500000008c12010000a0584030200000000000000019c3244030400000000c510100016610113020000000000000000404248d305000166005130200000000000060001261141302001d8414153020000000000009000000000000100000314c120100000000000100001205840304000000180e201000000480a2030019c154113050001e56440304000002040e201
  | 6, 35 => 0x30000a0384030500000000000030001635440302000000000e10100000000000030001e644403050000000000001000000000000e0001e260403040000000000003
  | 7, 0 => 0x464c420200000654842020000003806200000150101230200000654042040011d6005530400000000021010000000000003000000000e1010000026040204000000000a10000000000481010000001802201000000008d10300000054c420400000454842040000000000000000000000000e0011d26040305000000000610100000000491010000000006100000000000000e00000038062000000006095205000000000a101000000000610000000414802050000000009101000000000000100000000411010000006051202
  | 7, 1 => 0x304c52010000004804202000000000000000000160152020000000000001000000000000300000008122030000042440205000004340a204000000008d1010000000000000000000000000b00000610152020000032509202000000000a10300000644042020000000000000000000000a1010000001816202000000000000b000000004d100000000004d10100000000c1101000006008420200000344122040000006840205000000000e100000000480e2030000051406205000000380a20000000534402020000003806205
  | 7, 2 => 0x16101204000000180220200000000000010000065480202000004644020500000000c510100000601452020000000000001000000000e10100000000121030000000000001000000000a101000000584020200000654402040000a0584030500000000811010000000812202000000000000b000001001620500000000061000000000000000000000000e1030000465505304000c965440302000000000000b000000008d103000000000000e000000008d10000000000c8101000000000a10100000000051010000000000001
  | 7, 3 => 0x605152020000000002101000004544020200000060c9204000000000e1030000060105202000006301120200000000d11030000003812203000000004910100000564402040000004440202000006444020200000100122040000000000001000000000a101000000000000300000324402020000060055202000000008d103000000000000100000000c5100000000000a10100000154c9205000000000210000000000c5101000000000e101000002605120200000564c4202000000004910000000000851010000021015204
  | 7, 4 => 0xe1010000034440204000000484020400000000d1103001d5101013020000065404202000000000000900000000c110100000100c920400000000c9101000000000000b00000000000030000052440202000000004d10000000000121030000000000003000000000a101001d8404553020000061015205000004340a202000000088d20000000044c42020000000000000000000101220400000058c920400000634512050000000002101000000000e10100000000c110100000000c510000000000000030000000000007
  | 7, 5 => 0xa1000000000000001001594244030400000044402020000000048100000000000e10000000048402020000036451202000002550520200000018162020000005840202000000000e1000000061015204000000000a10000000415512040000064440202000002048d2010000000006100000000180e201000000008d1010000000006101000000101620400000000c9100000000008d10100000654842050000000085100000002101220400000038402020000000000008000000000e101
  | 7, 6 => 0x1d841415304000000008d10100000054062020000000000001000005140e204000000008d100000000001210300000100c9204000002544020500000360402020000000000004000000000000b0000000002101000000000000000000011452050000000006101000000008d10000000048402020000000000000000001040a20100000000000010000000006101000000008d1010000000006100000000000e103000000640a20200000010022040000014404204000000000e10000000360402040000001802201000000000a103
  | 7, 7 => 0x61011204000006540620500000654c0202000000280e203000000000000100000000021000000000002101000000008510000000010122020000000000008000002040e20100000000911030009804840304000000004d1010000065440202000006305120400040068c9304000000004d101000000000a1000000000049100000001008d205000006101120200000000000010000016402202000000004c100000005141220400000008912030000000049101000000440a202000006005520400000011512020000006840205
  | 7, 8 => 0x654042020000021002205000000000000000000000c91010000000806201000000000000100000464802050000064440204000000000e10300000610112050000006840205000000000a103000000000e103000000000e1000000005884204000000008510000000000000030000005880202000d8058403040000000000001000000000000b00000000000000000000049101000005244020400000000051010000000002101000000380620000000064062040000045416204000000000a100000000000001000000504d1204
  | 7, 9 => 0x8000000000a10100000000000030000000006101000000685120200000260402040000004802202000000000610000000000000000000060145204000000000e1010000000012103000000000000100000454402020000e058403020000000000007000002545120400000525452050000000085101000000000000000000214812010019102840302000000004c100000000090520200000600552020000005840202000000000a101000001348d2000000000000000000002601120200000211012040000061011202
  | 7, 10 => 0x634112040000a04840302000000009110300000000d110300000000000010000000002100000004648420500000000051010000000091103000000000000000000464802040000002806203000000685120500000000d1103000000008d10100000000000030000000002101000000000a10000000000c1101000003449120300000000000010000002806201000000640e20400000068512050000000000001000004540420400000544802050000000002101000000000a100000002140e2000000004416205000000000e101
  | 7, 11 => 0x10000040545204000000000000500000000000100000000000003000000000000300000038022010000000000000000000008d1010000005840204000000000e1000000012441201000000004d100000000000000e0019c1441530200000000091000015904840305000000000e1030000052440204000000000000000000068c020200000010152040000000049101000000004d101000000004d101000001000a2020000000000000000000000e101000000000000b000000609520200000058512040000040404205
  | 7, 12 => 0x244d12030000056440205000000000e100000000584020500000000000050000000000000000000004810100000000000000001e6444030500000028402050000000000001000000000000a000000180a2000000000840202000006444020400000038402040000000049101000000000a1000019103840302000000480a2030000061015205000000000e1010000a04840305000000000a10300000000021010000006880204000002440e20400000124812010000000006100000000000a10300000000000010000000012103
  | 7, 13 => 0x15412202000000000000100000264512050000e048403020019503840305000000180220300000610152050000000006100000000000610000000000000010000006804205000000000000c00000038512040015960051305000003440620300180454c4302000000008d10100000000000110000026040202000000004910100000000c1101000000000a101000005141120200000000121030000053451205000000000000100000000d1103000160484030500000060c9204001c96444030200000101412050000000002101
  | 7, 14 => 0x188d20000000068402040000046440205000000000a103000000280e20300000064062050000000000001001c0154123050000006811204000000000e103000000081620500000300122050000000000001000000000a10300000000d11030000003840205000000480a203000000000a101000000004d101000000000000b0000021002205000000000a10300000610d1205000000010d103000004040620400000000000070000000000000000000000a101000000380620000000058402020000060451204000000180a201
  | 7, 15 => 0x30000040416202000000084920000000100c920500000000000010000000000000000006005520200016600513040000000000001000000000001000000058c4205000000480e203000000000610100000601452050000000000007000000281220300000000000000000e058403050000061011205000000004d1000000065440205000000284d200000006101520200000000000010000000085101000000000000100000068552050000000012103000000000000100000000c5101000000488d2030000000000000
  | 7, 16 => 0x60055202000006544020500000060c92040000000000010000002350d202000000000e1030000000006101000000001210300000564c0204000000000000100000038402050000000000001000000004110100000544402020000000000001000000000000000000454802020000006840204000000004910100000054c920500000164022020000000000005000000280620100000018402020000024541205000000008d101000000000000b00000000851000000005880202000000284020400000000000030000000049100
  | 7, 17 => 0x980484030200000564c420500012600553020000000000003000000000000100000000801010000031015202000000004910100000028402050000045440205000000004d101000000000d10100000068402050000000012103000001601120400000630512050000006055202000000000000c0000025440202000006005120500000610152040000000000000000000080e201000000008c101000000000a1000000060055205000000000000100000414162020000000000010000000085520500000000021010000060055202
  | 7, 18 => 0x160c9205000000000e1010000000091103000001614d20500000000c41010000024440202000000000e103000000000000100000564402020000034455204000000000610000000000000010000003806200001916005530200000048c02040000000000000000000000000300000600512020000000002101000000685120500000000121030000053440205000001640e20200000600c42050000000000000000000000e100000000000000100000000c1101000000000000000000018122050000000000007000000000e100
  | 7, 19 => 0x35440204000000000a103000000000000300000564c020400000610152040000010115205000000000000e0000046480204000002441220200000000d1103001c93544030400000000000000000000000006000004248d2050000000084100000000000000300000464c020200000414412030000065440204000400380a305000000101220400000000000010019c154113020000000000000000000000000800000260112020000036455204000000580220400000000000000000010012205001c065451304000000000d101
  | 7, 20 => 0xc5101000005440a20200000464402040000000081101000000000000100000514112020000000000009000000000000e00000048c4202000004340a20300000048402020000040455202000000000000100000058402020011d61015304000000381220300000644402040000e048403020000000049100000000080620300000404c920200000000c910300000064062020000046480202000000000000300000610152040000000000000000000000000b00000068402050000046440205000000000000000000000d1103
  | 7, 21 => 0x1210300000000851000000000012103000000000000000000000481010015d1001230500000414022040000000049101000003241220300000068402020000000002100000000000000100000028022010000000000001000000000e10100000000000010000026040205000000000e1010000013441201000000000a10000000000d1103000000000000100000000121030000003811204000006141120400000010122050000000009101000001015120200000360402020000060055205000000000a1030000016141205
  | 7, 22 => 0x610920200000000021010000001145204000000000000c000000688420500000048c0202000000284020400000048402050000000002101001c965440304000000000000b00000000021010000031011202000000008d1000000045480204000000000410f000000181620400000654402020000000000000000000000000300000000061010000005884204000000000e103000000000610100000000061010000000000000000005244020200000038062030000000006101000000180e20000000634402040000006406205
  | 7, 23 => 0x100000000000000000000000003000000000a101000000010c103000000000000100000144152050000064440204000000000a10300000354402040000000000001000006548420500000038122030000000806202000000681120200000464402040000005804204000006101120200000000c510100000000000010000000109103000002148120100000000c4101000160101230500000010162040000061141204000000380a20300000424402040000064440202000000000e103000000000000e0011d60055302
  | 7, 24 => 0x3548d20400000038402020000002855202000000000e1030000000000007000000180e20200000000801000000001012202000000000000e00000154c02040000000000000000006544020500000000000010000006905202000000181620500000600c4204000000000000a000000000000100000048402020000000000003000003001220500000000021010000020016205000000088d20300000604512050000006905204000005141120200000124c92010000061011204000000280620300000048152020000035440204
  | 7, 25 => 0x1000000348d200000000000e10300000000c81000000060055202000000000000100000000d11030000000000001000000081620200000000000000011d6101530200000164022020000000000003000000000e100000000000000000000254c9202000000000000300000000061010000000000000000000008d1000000032440202000000000000a0000060051204000000010d10300000514022050000000009100000000010c1030000004884202000000000a10300000000911030000000000001000000004d101
  | 7, 26 => 0xe000000000a1010000030051204000000000a10300000000000030000061011204000000001210300000154c0204000002540e202000000288d20500000000d1103000000000a1030001a61015305000004041620200000464402050000000000006000000004010100000600512040000000006101000000000000200000000d1103000000000e1000000034440202000000004d1010000000091103000000000e1030000034440202000000000a103000005154d20400000000c91000000001812205000000008c100
  | 7, 27 => 0xe1010015d61011305000000000000e0000000000010000000614d20500000058c92020001e344403040000000000001000000284020400000154c92050000000000007000000000000f000000008d101000000380a2030000000000003000004348d205000000004d10100000301052020000054440204000000000e1010000065404204000000380a203000000000e1030000004840205000000000000e000000008d100000980584030400000000000000000000006101000000000a1010000000005100000000494d202
  | 7, 28 => 0x10151202000400380a304000166101130200000214022000001e65440304000000000a100000000000e10100000000491010000006811202000000101220200000260402050000000000001000000000000b00000000000010000054440204000000004d1000000000000001000005050d20400000000000030000013441201000000004d1010000000000003000000000000000000038052010000000000001000003040a200000000180a201000000000a101000000000000e00000000c91030000005804205000000344d200
  | 7, 29 => 0x4d1010000000000001000000000a103000004644020200000000000000000000000003000000000e103000000000000000000344c92020000056440202000000284020200000058c4205000401541230500000564402050000e04840305000000000000a00000038162040000000002100000000001210300000000c91000000000000007000000004d10100000038062030000036055202000001011520500000234402020001e35440304000000004d1000000000012103000000188120100000000000010000030055202
  | 7, 30 => 0x464c02020000054440204000000000e1000000061015204000000180220100000234d12030000000000008000000380220100000000000000000000000000000000000a1010000005840205000000280e2010000003812203000006444020500000000000000000040416202000000000000000000464022020011d3604030200000000c91000000064480202000000000001000000644402040000001802203000000000e101000006101120200000028c92000000035440202000006444020200040069153050000000012103
  | 7, 31 => 0x34440204000000000000b0000000012103000002040e20100000000000030000046440204000000008d10000000000491010000000000000000000000e1010000016002205000004348d2030000000000001000000580e205000000000a101000000000a1000001601012304000000000e100000000004d10100000564402040000000000001000000000a10100000000811010000001105202000000091520500000058402020000000012103000002001620200000000851000000060055202000000004d1010000000000000
  | 7, 32 => 0x411010000000000001000000008d1010000000000003000000001210300000000411010000000806200000000004d1000000000041101000000009110300000068552020000000000010001d56101130200000000851000000000000003000000000610000000260402040000064440205000000008d10100000000091010000006055204000000000610000000038122030000000000000000000000000b00000000021010001261015304000006110120200000018022040009804840304001c4044163040000000006100
  | 7, 33 => 0x6406205000000000210100000314c920000000000000000000000006101000000480420500000464062040000000000000000000000e103000000000000100000000c1100000000000e100000000004d1010000000000000000000281220400000000811000000061015205000000004d1010000031011202000003605520200000068402050000010101205000000000e101000004140a204000001008d20500000000000040000004840202000000000000700000414c0202000000000610000000048402040000060055202
  | 7, 34 => 0x2005120400000000000010000000090103000000000000900095038403020000064440205000000000000a00000000491010000000012103000000000e10100000300162020011d360403040000000000003000000000210000000000851000000000005100000005444020400000101152050000000041101000000188d201000000008d1010000000049101000000000e1000000000000000000000000a1010000000006101000000480e2030000000000001000005054d205000000180a20300000564c420400000544c0205
  | 7, 35 => 0xc91000000000000003000000000a1000000000000004000000000000e000000004d1010000041480204000000000000300000048952020000003840204000001640220500000000811010000056440204000000000210100000234812010000000002101000000384920100000000000010000000000000000000000e1030000006406202000000000410d000000000d10100000000061010000061011205000000088d20100000000121030000000851205000000010d103000000000a100000000000a10300000044c9202
  | 7, 36 => 0x9000000684020400000000c8101000000000e101000000000a1000000000000001000000008d1010000032481201000004040a20400000000000000000000000010000000000000e00000414802020000064440204000006548020400000000000000000000006101000000000000100000058042040000000049101000000084d201000003244020400000038162020000000000004000006101520400000008c12010000000000001000000000000300000000000010019c154113040000005840204000000008d100
  | 7, 37 => 0x654842040000012481201000000000a10000000611012020000e04840304000c964440305000000000210100000260402020000000006100000000000e103000000000610000000000c510000000610112020000003806201000000000000f000000280620100000200552040011d35440305000000000a100000000000000100000160c0204000000000000100000018022050000005402204000000008d10300000454402050000003816204000000001210300000654042040000000000001000000008510000000000d1103
  | 7, 38 => 0x300000000c91010000061015204000000000610100000000051010000004804202000006101520400000000c910300000214c9200000000008d100000000000610100000000000080011d26040302001d564440302000000008d100000004540a204000000180a203000000004d10000000204492000000005841203000000584020400000048402040000006095205000000000e101000000000000d000000004d10100000010162050000003806201000000000e1030000034406203000000004d101000000280e200
  | 7, 39 => 0x4c100000000000000900000160c9204000000000610000000048c0204000003444020500000000d1103000002048d200000000001210300000605512050000000002100000003244020400000000021010000000006100000002450120200000214c5200000000004c100000000008d103000000008d103000001001220500000000061000000000000003000000000a10300000000000060000061011202000000605520400000001091030000035440205000000004d100000003044d201000000004d101000000000e100
  | 7, 40 => 0x46440202000006444020200000000000000001a61011302000000000a1010000024440204000000000000c000000000a103000000180e20200000000851010000000000001000006544020200000000000100000000000012000000000000100000464c0202000000000000000000000000000000045404202000000101520200000000000010000000000003000000000e100000004144020400000000000100000005840204001d564440305000000004d1010000061011205000000000a10300000000000010000005404205
  | 7, 41 => 0x6101000000008110100000000000000000000006100000000000a103000000000000c0011d610153040000000000001000004644020200000008c42020000003840202000000000a101000000000610000000000121030000006840205000000280e200000000000000a000004644020500000564842040000000000003000000008d1010000000000001000000008d1000000000000000000000000000100000000c810300000000c9100000000004d101000000000000100000504c420500000000851010000036040204
  | 7, 42 => 0x564802050000000049101000000000a101000000004010f0000000012103000000000e100000000000000100000610d12050000000000000000000080e2050000060145204000000000000000000060552040000016011205000003111520400000310162050000000816202000000004d101000000000e100000000000e103000000000e100000000380220100000000121030000000000003000000000a1030000000000001000000000e10300000234c120100000000851010000034505204000000000a1010000001012204
  | 7, 43 => 0x300000000061000000000000003000003244020200000234c1201000000000000300000144c9205000000000610100000000c110000000000000000000000000001000000004910100000100122040000000000001000000588020200000000000010000000006100000000000000b000000008d10300000454c42020000000000001000000384020400000000c110000000210122040000000000001001d56444030200000048402020000000000000000000004d101000000448420400000000061000000000000006
  | 7, 44 => 0xa10100000000000030000060055202000000000000e0000000000003000000480420500000068c4204000000488020500000000021010000000000001000000280e20300000000000000000000000001000000004d100000006540620500000000c510000000100512020000000000000000000384020400000244d1203000000000a10100000100c92020000000000003000000000a100000001548d2020000000000001001d851411302000000380a2030000000000000000000000e101000000000000100000314c9200
  | 7, 45 => 0x1802204000001640220500000038062010000064440202000000000a1010000002840202000000000a1000000060055205000000000000b000000000e101000000008d100000000580420200000210152040000025440205000000344d200000001010d20400000600512040000046440202000000080a20100000000061010000004816204000000009110300000000c9103000001000a2050000014404204000000004910100000644402040000024440204000000004d10000000000000010000060055204000000004d101
  | 7, 46 => 0x589120400000009512020000000000000000000000000300000000c01010000000012103000000000000000000034092010000052416205000000008d10000000210112050000000006101000000000000300000058842050000010012204000002101120400000000c51010000000012103000000008d100000000000000700000000c1100000000000e101000000605520500000360402020000000000001000000000000100000000401010000001804204000000000000e000000000a1030000060055204000005040a204
  | 7, 47 => 0x654c020200000434402050000000000001000000000d101000000609520200000144162040000060055202000000000e103000000004110100000000c91030000002840202000000000a1030000000006100000000000a103000000181620400000029012020000052440205000000000e101000000000a1010000021405201000000009110300000505452040000000000001000004040a20400000028552020000064404204000000584020400000000000010001e644403040001a0584030500000464402020000032481201
  | 7, 48 => 0xa1030000046480205000000000000800000534402020000000006101000000380a2030000041440204000000000e10000000654402040000010141202000003604020500000060c9205000001014120500000654c42020000000002100000000000a103000006101520200000000000010000020449200000000004d1010000000049100000000008c10100000000d1103000000000a1000001a0584030200000611092020000021012205000000004d1010000010012204000000004d1000000000000001000001000a202
  | 7, 49 => 0x61011204000000081220300000048042020000036040205000000004d101000000000000e0000002840204000000690520200000000c4100000000080a20300000000091010000003840202000000380620100000000000000000006851202000000000e10000000000000100000000006101000004141620500000048802020000000000002000002344920100000464802050000016015202000000000000e00000144c02040000051480205000000000000a00000000c9103000000000a10100000000000030000000000010
  | 7, 50 => 0xa1010000000000000000000000000100000464c4205000002444020200000048c42020000000002101000000004d10100000000d11030000000000000000000000e1030000000000000000000000a1000000000000001000000004d1000000002806201000000004d101000001000a205000001640e2020000000049100000000000e1010000000000010000000008d100000001000a202000000004810000000000c9103000000000000000000614152040000000000003000004648420400000254402020000003806200
  | 7, 51 => 0x534402050000000048101000000000e1010009804840302000000000000e000000000a1000000030016204000000610520400000068512050000000855202000000004c1010000000002100000004344020200000124412010000046404202000000000000300000464402050000021441201000000000000100000464c0204000006005120500000000121030000000084100000000140a203000006444020500000314492010000001016204000004340a2050000004440205000004548020400000000000070000000816204
  | 7, 52 => 0x81220300000000000010000000081101000000000a1030000003816202000003544020200000000c110100000464c020500000600842040000056404202000000000e10100000000000030011d360403020000060084202000000000a103000000000000b0000060451204000000000000300000068402020000000006101000000000000b0000046402202000000000a103000000385520500000564c4202000000008d1030000000000001000004544020200000068152020000060145205000000181120500000054c9202
  | 7, 53 => 0x100000454402040000046404202000000000000100000048c42020000030012204000000004d10100000000c9103000000080e204000000000000c000005041220400000000061000000000891203000000000000000000068402020000040416204000000000000b000006005120400000434c92050000000091103000004154d202000000000e101000000681520500000000d11030015d36040302000000000000b000000000e10000000000c5100000000004d101000001041220300000000000010001205840302
  | 7, 54 => 0xa101000001610d202000000000e100000000000610100000100c9205000000000a1030000000000007000000390520400000038402050001e65440305000001010120200000414162020000030051202000000000d10000000600512050000026040205000000008d100000004344020200000425052050000002891202000000585120200000654c0202000000000a103000000000a100000d8058403020000000090103000000000000000000029452050000003851204000000115120200000000000010000026040204
  | 7, 55 => 0x5640420200000028402040000002812205000000000000b00000204052000000001816202000006544020500000000051010000045404204000000008510000000068402050001e644403040000025440204000000000000000000464c420200000464402020000000000001000000008d101000000480a2030000000816202000002101520400000000021010000006840204000000000000100000414802020000000006100000000000e1010001a04840304000000080620100000068402020000065404204000000000e100
  | 7, 56 => 0x1011520500000024052010000003816202000000480a203000000614520200000000021000000004840202000000000000300000000c110100000354402040000060051202000000000e10100000038112050000036040202000001011520400000000000030000000000001000002344020400000454802050011d610153020000004840202000000004d100000000000000000000000d11030000000000000001c014416302000000004d100000000008d1010000006406204000000000e10100000544c42050000001802200
  | 7, 57 => 0x300000424c92030000000000001000000000e10300000068042050000000000005000000000000300000000000000001a60055302000000008d103000000000610000000000c91000000061109202000005141120500000404052030000003840205000001344120100000544c420400000424c92030000056440204000001540a2020000001141202000001440e20200000260402040000026040204000000001210300000000000010000000006100000000000000000000000d110300000000000000000000000001
  | 7, 58 => 0x68112020000036055202000002148120100000600842050000062101205001d8414153040000000006100000000000000700000524402040000000945202000003550520400000045452040000001016204000000000e103000000584020200000000c510000000610d12050000000002101000000000a101000000000a10300000654512040000006840204000006544020400000000000010000000006100000005040a20500000069012050000000012103000000000e103000000000000400000000000010000060051202
  | 7, 59 => 0x60055204000000000000900000000000000000056440202000000000000a0000061109202000000008d1000010d05840302000000000000e00000000000030000040404202000000000a1030000000006101000000008c10100000564c0205000000000000e00000300162050000000816202000000600620500000000000030000000000010000003604020500000000d1103000003554520500000000000010000000000001000000000e101000000000a100000004140220500000564c4202000000000e1030000000000000
  | 7, 60 => 0x300000000000100000054440204000000000000a001d165440302000000000000e0000030012205000004540e20500000514c0204000000000e10100000144c9205000005040e202000000000000600000000c9101000000000e100000000000000300000060512050000032440205000000000a100000000381520500000200552040000010109205000005444020500000000c5100000001000a202000000000e10100000039052040000010016202000004045520400000058c02040000020012204000000000a103
  | 7, 61 => 0xe1010000061015202000006444020500000464402020000000002101000006110920400000000000110000000048101000003244020200000314852000000000000001000002141220300000000000010000000085100000000000000e00000000000010011905840304000000008410000000068402050000002806201000000010d103000000000000100000000000010000000006100000000480a2030000054440202000006114120500000000851010000000006101000000000e101001d165440302000005340a205
  | 7, 62 => 0x491010000006815202000000000000e0000000000001000000000000000000018022010000004840205000000280e2030000000012103001d56444030400000000061010000032440204000000000e101000000000000e0000036040202000004644020500000068402020000000012103000000000000000000544c420200000100162040000061551204000001000a2040000000000000000000000a10300000000061010000000000001000000605520400000028122030000006884205000000000000300000000c8100
  | 7, 63 => 0x70015904840305000000000e100000000281520500000454842020000005841203000006005120500000000000010001e64440304000004140e205000000000e1000000000049101000006014520200000000d11030000006880205000000000000b000006444020200000000d11030000046404205001956005130200000610152050000002802201000000000e100000006544020200000000000000000000049100000000000000b000001000a2050000000000007000000000e100000000000000e0000000006101
  | 7, 64 => 0xa10000000300552020001a0484030500000000d110300000404c4202000000000610000000048c0202000000080e2010011d36040305000003101120400000504122050000001840202000160484030500000260402020000064440205000000480a20300000038402050000000006101000000000000000000000000010000056404204000000580e204000000000000000000000000000000006406205000003254d20200000564402050000000000009000000281520200000000c9101000d1325093030000002840204
  | 7, 65 => 0x851010000000806201000000480e203000000000a1000000000000000000000380a20300000000000030000000000006000000000000b00000058122050000001816204000006101520500000654802050000000000001000005244020400000264152040000003840204000003641520400000000d11030000040484202000000000e10000000000d110300000058802040000016402205000000000e101000000610d2020000000002101000000000610100000234d1203000000000000100000544022040000034440202
  | 7, 66 => 0x65440205000000280e205000000000000a0000026055205000000004910000000000000000000023406200000000004110000000000000030000000012103000000000a10000000000c91030000000049101000000008d10300000000c51000000030105202000000280e20200000000851000000065451202000001040e2010000035440205000000480a20300000028122040019503840304000000000000100000019012020000000000000000002048d20100000000061010000000000002000002344d2000000010012205
  | 7, 67 => 0xe100000000080620200000058402020019503840305000000000e10100000244552050001a058403040000000000000000000000e10100000324402020000000000001000000000a1030000000091103000000008510100000000000000000000085100000000580e2020001661011302000000001210300000464802020000064440202000000380a203000000000a10300000000021010000060055205000000494d205000005344020400000504c4205000000000a103000000010910300000160c0205000000004d101
  | 7, 68 => 0xe0584030500000048c0202000000000000300000000000100000036040204000000580a2040000000000001000000000000600000000c11010000000002101000000000e103000000004c1010000026040205000000080a20200000060552040000000000003001c0154123050000006811204000004244020500000000491010000004804202000000000a103000000000000b00000000d11030000016015202000000180a203000000008d100000003544020400000000c5101000000085120400000000491000000013441200
  | 7, 69 => 0x300109654403050000005840204000000004010f00000000091010000000000003000000000001000000600c42040000000085101000000580e20200000254402040001a01145304000000000000100000000051000000054440205000000008d103000000014d10400000010162040000052440202000000484020400000029012040011d654403020000032440205000000181220300000000000010000001804202000006540220400000048c4204000000000a101000000000610100000000000010000021115204
  | 7, 70 => 0x15904840302000000004910000000054c920500000068112040009805840304000000000000000000000000000000000006101000006101520400000000c910100000048402040000000002100000000494120500000038162040000046404204001d536040305000000000910100000000000080000000012103001d564440302000000000e103000003244020200000454402040000046480202000000000e1000001e6444030200000424402020000a354403040000000000007000000008d101000003140a2010000000049101
  | 7, 71 => 0xe00000000000010011d654403050000002806203000000000e1010000000012103000000000a1010000406811304000001044d2010000000002101000004648020200000048402040000003840204000001454120400000524c92050000000085100000000008d103000000000a10000000464402020000004404204000000000e1030015106840302000000000610100000000021010000061141204000000000000300109058403050000003840202000000008d1000000061101204000000000a1000000000006100
  | 7, 72 => 0x85101000005054d204000003011520400000018152020000000000001000000000e1010000000000002000000180a20100000354402020000002840202000000008d100000000000000100000000000000000061015204000000000000e000000008510000000000000020000031011204000000000210100000654c42050000005412204000000000610100000000c91030000005804205000000000000100000000121030000060051202000000004d10100000100952020000000012103000000000a103000000000a101
  | 7, 73 => 0xe103000006005120500000000061010000000084101000000088120100000160c0202000000000a103000000440a20200000000851000000000006100000000000a103000000001210300000000000010000006855205000000000000000000000000000000000000003001d12604030200000000000110000004806204000005141220200000604552040000000000000000000000a103000000584020200000154112020000003802203000000000e100000005450120400000028022050000021481201000000580e202
  | 7, 74 => 0x610152020000065440202000000004110100000058c020200000160c020400000600c42040000000049100000000004c10100000058402040000000085100000950384030400000000d1103000000000a1010000065440202000002005120500000048402020000000000000000000000000d000000004d1010001e64440302000000009110300000610152040000026040202000000000e100000000000000000000304c5200000000010d103000000000000100000000000010005c3001230500000000000000000000049100
  | 7, 75 => 0x2100000002040520100000001511020000003811202000000000a101000000008d10000000000061010000000000001000006008420400000000000100000060055204000000000a1010000000000001000000000000b0000016141204000000000000700000464802020000061415205000000000a100000000000a10100000414152050000005840202000000000a10300000000d110300000000000010000000000003000000000000000000000851010000000091103000000384020500000049492050000010151205
  | 7, 76 => 0x4d1010000003840204000000009110300000048c92020000042440205000000000000f000000000001000000101512020014d0484030400000018402020000000000000000000000e101000000000a103000000084d200000000000610000000000000030000065440204000000008c100000000004810000000160c020200000564c02040000064440202000000000e1010000043440202000003604020400000564c020200000424c920300000000000000000003840205000004648420200000000851000000000000000
  | 7, 77 => 0x434402020000006851205000001001220200000028062000000000012103001d165440305000000000a1000000000000010000000000a101000000008d101000006005520500000254c92050000035440202000000000000b000001540e20200000254122040000000049101000000000000000000000061000000005880202000000000610100000544802050000000000000000000000000b00000644402020000000000000000000000e10100000000121030000003816204000000008d1030000032481201
  | 7, 78 => 0x610000000001091030000052440205000000000000000000000000000000006855202000000000510100000000c9103000002544020200000000c8101000000000d1010000004804202000000000610100000610952050000001012204001196544030200000564512050000061011205000001001220200000610152020000002812203000006114120200000544c420200000324d120300000000091010000015412204000001008d2050000045440202000000000000b000006005120400000038052010000000000001
  | 7, 79 => 0x38402020015904840302000000000000000000000000000000000002101000000000000a00000100122050000000000008000000000e10100000160c920400000060d12050000000000001000000285520400000000c910300000000c9103000000194120200000454c42040000000855202000000000e1010000000000001000002340220100000100c92050015904840302000000480a202000000008d101000000004d101000000000000300000018c1201000000000000100000000000110000000000000000000000e103
  | 7, 80 => 0x100000001091030000000005101000002440e2050000000000001000000584020200000058042050000000000007000000580e2020000002895205000000000e100000000000e10000000000811010000032451202000000000a103000000001210300000600512040000000006100000000000001200000505092040000003811204000000000001000000000c9103001c061515304000000000000300000000000030000000006101000001440e205001d12604030200000254112040000000040101000000008d103
  | 7, 81 => 0x1000a202000000590520200000000000010000004840204000000000210100000304c52000000000085101000000004d10100000564402040000000002101000005045120200000654512020000002851205000000010910300000000000010000000049100000000000e1030000054480204000000000000b000000001210300000000000010000015412202000001008d2050000000000001000000584020400000654c02020019c5045130500000000000040000060051204000000000000e00000000000030000000041101
  | 7, 82 => 0x234c12010001e64440305000001000a204000000000e1010000003406203000000000a10300000464552040000053440205000400280e30500000244d1203000006544020200000360402020001e654403020011d6101530500000000911030001a058403020000000000000000000008c10000000000000030000005840202000000180e201000000000000000000544c02020000000002100000000000a1010000003405201001d95444030500000011512020000000000009000000000e101000001000a205000000004d101
  | 7, 83 => 0x18c0204000000494d204000000000e100000000000e1030000000000001000006101120500000600512040000000000003000000000a10100000001091030000006840204000005140e202000000684020500000068402040005c30012304000000008c1030000021016205001d5610113040000000002100000000000e10300000000c910300000000000100000061015205000000000e10100000654402020000003840202000000000000e0000000002100000005040e202000000000210100000454c42020000000009101
  | 7, 84 => 0x10000061551205000004045520200000654c420400000000000080000041416202000000384020200000424d12030000000000000000000004d1010000002811202000000000000a00000454842050000031016204000000008d1000000054440205000002101220500000000000010000060055202000400380a302000001001620200000008c4202000000004d1010000000000003000000380a201000000000d10100000000000000000000000005000000000e1010000005909202000000101220500000048c4202
  | 7, 85 => 0x4006949305000000480a20300000464c4204000000000a10300000000000010000000006100000006548020400000000000010000000006101000000684020400000160c9205000000000e101000000000a10100000160d52050000061015204000002144d20100000000c41010004002915305000000008d103000000000001100000060c92020000002806201000000000000e00000000061000000010109202000006101520200000000c510100000018c12010000001951204000000000000000000424402040000000049101
  | 7, 86 => 0xa10300000048402020000000000008000000281220200000524402050000060051204000000008d1010000000000001000000000a1030000000000005000000101220200000414c02020000053440204000000384020400000000811000000002802200000004350920300000000000030000000006101000000008110100000000c510100000404d5204000000588420200000000c9103000000004d1010000000049101000000605520400000434402050000006095204000000000000100000000c8101000000480a204
  | 7, 87 => 0xa103000006005520400000000000030000000006101000000000a1010000051412202000005248d2020000000000001000000008d1000011d3604030400000234c12010015d60051305000000484020200000000000010000006884205000000000000b00000464c02020000000000001000000000000e00000008c420500000544402020000010016202000000004d1000000000000003000000440e2020000065440205000000000210100000000000010000000081101000000008d10100000008062010000046545204
  | 7, 88 => 0x3000000180e201000005045120500000028062020000065451202000000000e10000000028162050000006145204000000640620400000000000000000062011204000000480a20300000001091030000000000001000000000e1030005c3001230200000000061010000006880202000000000000000000534c92020000054484204000000000e103000000000a1010000000006100000004040a204000000614d205000000640e2040000032440205000000000e10100000325492020001660051304
  | 7, 89 => 0xb0000000000001000000000000000000018022010000000000003000000000e10000000018042040000000000008000006045520400000000000000000006855202000003448d2030000000040112000000000000a0000000000000000005140a205000006444020200000000000000000000000001000000280e203000005644020200000058402020000000006100000000000e1000000035440202000001540a2040000000000001000000009110300000000c9103000006101120200000000000110000000000001
  | 7, 90 => 0x2840204000000000910100000100c920500000000491010000031012205000001440a204000000000000000000600552050000000000001000000008510100000464c020500000160c92020000056440204000000000000b000000008110100000048c92040000000081100000000000210100000124c9201000000000a10100000028402020011d36040304000000000a1000000000000000000000000a1030000020016204000001001220200000610952020000026455205000004644020400000000061000000000002101
  | 7, 91 => 0x60051205000002440e20300000000491010000000000000000000000a10300000310122020000000009101000000000e103000001008d20200000000c91030000001145204000006005520500000000000100000000006101000000010d103000000580e2020000000000001000000380620000000008512040000006851202000000000d101000001044d201000000000e100000000004d100000000000000a00000464402050000000000010000400280e3020000036040204000005040a20400000000000000000065440205
  | 7, 92 => 0x580420200000434402050000000000003000000000a1000000002812205000000000000100000404c42050000025440204000000000a101000004140a20200000000c9103000000381220300000000000010000051440204000000004d10000000000000000000025440204000000000a103000000004010100000000000000000010012202000000000000e000003604020200000000000030000000000000000006005120500000000c81000000000000010000000480a203000002544020400000000121030000000000003
  | 7, 93 => 0x58c020200000324112040000032481201000000000a1000000000000000001d8514113020001e6444030200000038062000011d60055305000000004d101000000580420400000000000030000004855205000000008d10100000000000010000000085101000000000a100000000004d100000000000e1010011d260403020000006840204000000540a2040000001055204000000000000200000000000010000002806200000000004910100000000000010000004816205000000181620400000424402050000000000001
  | 7, 94 => 0x61141205000000004110000000000000030000000000003000000000610100000000000100000045480205000000001210300000101012040000000012103000000000000300000048022050000006055202000004644020400000000061010000065411204000000000a100000000000a10300000001091050000001012202000004348d203000000008d100000000000a10100000038402050000002815205000003244020400000601452020000000000000000000684020500000000000000000046402204
  | 7, 95 => 0xc5100000000008d1000000000000003000000000a101000000004010f000000000000000000000c01010000000000003000000684020400000464402020000000000001000000008d100000000000e1000000000000001000000000000600000414152050000060051205000000004910000000255452020000000000000000000480e203000002101620400000000c9103000000008d1010000003840205000002040e20100000000c9103000000000e1000000005840204000000000000300000504122040000000000008
  | 7, 96 => 0x5851205000000000000a000000548d20400000000c810100000000c8100000000000e10100000000000010000003806200000000000001000000000000010000036455205000001640220400000000000030000046440202000000000e1000000065411204000000000000e0000000012103000006540420200000454802040000006840205000000000e1010000000049101000000640e20400000000411010000000000003000000110520200000000000010000006840202000000000d1010000000000009000000004d100
  | 7, 97 => 0x300000000121030000000000001000005150d20200000404842050000001941202000000000a10300000600c42020000000002101000000000a10300000000c5101000000000000c000000008d100000000000000100000000000010000000005101000166005130200000654402050000061011205000000000d101000001640a204000000080e201000000004d10000000654c0205000002148d2010000065404204000000004d10100000564842040000060145204000000584020500000000000010001a60051302
  | 7, 98 => 0x68152050000006855202000000010c103000000000a10300000000000000000000006100000000284020200000000c9103000000004d101000000000000100000068552020000000012103000000000000100000000000030000000002101000000010d10300000000411010000004941205000000684020500000000021000000004840202000000000e1000000060105202000000000a100000000380a204000006005520200000161412040000064404205000000000e101000000000000100000100122020000065404202
  | 7, 99 => 0x588d20200000101092020000042440202000000000000e000004648420200000144022040000000012103000000015110400000100512050000030412203000000281220300000058402020000001812204000000605520200000060552020000040455205000000001210300000068402020000000000003000003140a20100000038062000000026040205000001000a2020001e64440304000005141220500000000c51000000000000003000000004d101000000004d101000004644020400000000000010000000000001
  | 7, 100 => 0x4484204000000004d1010001260055304000001610120200000000000080000000085101000000000a1010000000000000000000480220200000611012050000a0584030200000028022040000064440202000003005520200000008552020000054440204000000004d10100000000000030000000006100000000000000200000000000010000045440205000001040a201000000000000800119654403020000052440205000000000000300000028402050000030051202000166444030500000000000000000046404204
  | 7, 101 => 0x38122040000056404205000000380a20200000058512040000015412202000000000001000000654402040011d01145302000000480a202000002140e20100000000d110300000058042020000000000009000000000a103000000000e1010000000006100000000380a2040000061101202000000684020400000000c81010000000000003000000480a2030000004440204000000004d100000000000000100000044042040000046484204000000000a1010000006851205000000380a20200000000000050000003840205
  | 7, 102 => 0x210100000600552050000006840205000000004d101000000184d201000000000000100000301512020000002405200000000000e10300016600513050000000816205000000000a10000000000000030000006880204000005448020200000000000030000065404202000000008d100000004340a202000000000a10300000000061000000001880204000000584020400000324812010000005840204000000008d100000004644020200000000061000000000006100000000000e10100000234c12010000000000004
  | 7, 103 => 0x30051202000000004910000040434c9302000000000000900000058402020000000049100000000000000100000145412050000000000012000000000e1030005c30012302000000008d10000000001091030000000006101000000000000a000c9058403040000000000008000000080e20100000068402040001664440305000000000e10100000018512050000035440202000000008d100000000000000700000324122030000000000003000000004d100000000008d10000000404552020000004804204000000004d101
  | 7, 104 => 0x1812205000000000000f00000454802040000060055202000000384020200000000121030000000000001000000000a10000000000000010000000012103000000114520500000038402050000000005101000000000a10100000160112050000000000000000003244020500000038552040000000000001000006440420200000000000010000000000001000000000a101000000000000e000000000000e000000000e1030000040416204000005140a20400000600c4204000000684020400000008122040000000000000
  | 7, 105 => 0x3855202000000000000e000000684020400000068402050000020016202000000000e10000000644802040000002905202000000008d1010000000091103000000280e2000000000000000000000080e20500000000000010000003840205000000000910100000000121030000060055204001d54244030500000000c110100000068402020000000000000000000004d100000000000a100000000000d10100000544c42050000a0584030200000000000100000010149202000006548020500000000000040000000000010
  | 7, 106 => 0x1261015304000001000a204000000000000100000000000030000056440205000000000a10000000104c12030000041416202000006155120200000160c0204000000000e1030000000049100000000000e10100000048552040000000000003000000004010100000134c120100000000c9103000000008d100000000000000000000048162020000046440202000000000e100000000000000100000454c02020000035440204000005444020200000544842020000000000000000000000a103000000080e200000000000a100
  | 7, 107 => 0x58512020000000005101000000000e100000000000e100000000480a203000000180e2010000000000003000000000a10300000000000000000000085101000006444020400191038403020000062455204000006244020200000000000090000000000005000000000e101000000004910100000000021010000000000001000000000e10000000028402040000064455202000000000000b000000380a2020000000012103000000000a10000000000000010000006840205000000000a1030000000000003001d160055304
  | 7, 108 => 0xc9101000000000000100000000c5100000000000000100000600552040001604840305000000480a20300000544c42020000000000003000000000a1000000000000000000000000e10300000464c4202000000000e10000000048402050000000000000000000000000100000000091010001e65440305000000000e10100000000091000000005884204000000685520500000344c9203000000014d102000000080e2050000000000000000000004d100000000000e100000000000000000000000000010000000006100
  | 7, 109 => 0x46440202000000000610000000000021010001e64440305000000000000e000166101130400000544802040000a0484030500000048402020000000000003000000004010100000654042040000030012204000000004d101000000000000300000344152020000051402204000001010920500000000000010000010016202000000008d1010000000804204000000000000300000000021010000000000002000000000000200000008512030000001115204000000444020200000504512020000010115202000000000000b
  | 7, 110 => 0x38162020011d260403040000060055205000000488d205000001640220400000564402050000000085100000001640220400000058c02040000000009101000000000000000000000d1103000000004d10100000000000000000005840204000000000e100000006005120400000000c810000000000851010000001812202000000000a1000000052440205000000008d1010000046480205001d126040302000000000e100000000000000a0000000049101000000000e101000000008510000000414022050000003816202
  | 7, 111 => 0xc5101000000004d1010000000040112000002641120500000610112050000024440202000000004d10100000038402020000000000000000002544020200000028402040000000012103000000000000300000068152040000026040202000000000510100000000000000000003840205000000000000300000048402020000005840202000000004c10100000000000030000001012205000000000a1000000000000001000000008d1000000054480205000000000e1000000056451205000000000a1030000a35440302
  | 7, 112 => 0x5140a20200000000000040000000000001000000000000e000000000000000000354402040000000006100000000000000100000544402040000000000003000000001210300000600c42040000000000003000000000e1010000000000000000000581220500000000021010019503840305001d56444030500000000000020000000085100000000000e101000005641120500000000000030000003806201000001000a205000000000610100000058842040001a0484030200000610112040000005812204000000004d100
  | 7, 113 => 0x100000564c020400000000c9100000000004910000000504512020000060051205000004244020200000644402020000000000003000000000a1030000000041101000000004d101000000000a101000000000000100000000491000011d36040305000002040d2010000024440202000000004910100000464c42020015d6005130400000354402020000000000003000000380a202000000180220300000068402040000000855202000000008d100000000294d2040000006811202000000000a1010000035440202
  | 7, 114 => 0x688420200000214c9200000001001620500000000000030000021012205000c90584030200000600842050000006055202000000684020400000504842050001e6544030400000000021010000000000004000000000e1000000000006101000000380a203000005245120500000000061000000064415205000005140e2020000040416202000000380a20200000000c1101000000000e1010000006055204000000000a103000000480a20300000000000000000000006100000000610520400000254402020000000085101
  | 7, 115 => 0x491010000000000000000000180a2010000000041101000001340e201000000000000000000000d11030000000000010000000008d10000000058402050000036040202000006101520400000610112050000010012205000000390d20500000000401000000000091103000000000000500000655012040000000012103000000000d101000000000000000000100c92050000061101202000000180a203000001544020500000100162020000003806201000000008d100000000004d101000000000a1000000001105202
  | 7, 116 => 0x4248d202000000000000e00000601052020000003840202000000480e2040001564440305000000000210100000000d11030000000006100000003604020400000038402050000064440205000004141620200000654062020000000000003000000009110300000644402020000065440204000000540e20400000068152050000000006100000000000000e000000008d10000000154c02050000000000000000000004d1010000060051205000000000000a00000615152040000060109204000000000000e0000005840205
  | 7, 117 => 0x210100000534402020000000006100000000004d10000000414162020011905840302000003011520400000464c0202000000000000900000058512040000e0484030200000000000010000060515204000000488d203000000004d10000000000000030000046440204001910384030200000161412050000001115205000000000000b0000065451204000000000000c0001660051302000000000e100000000000000200000654c420400000008162020000000002101000000484020200000000000000000000000000
  | 7, 118 => 0x400380a30400000000000010000015411205000000000000100000000000030000000006100000000580a2020001e654403050000064440204000003544020200000630152040000000002100000000294d2020001a011053040000005840205000000000a1010000006840202000005040620200000000000000000000000010001193544030400000000000010000042440202000000000e101000002101220400000028402050000000000001000000000000000000018c02040000035440204000000000000e
  | 7, 119 => 0xe000002440e20300184654113050000010109205001d841541304000000384020400000100122050000000049101000000605120400000000091000000000000001000000000000e00000038062000015d360403040000032440205000000000000e000000581220400000000c9100000000000000100000068402040000056440204000000000000100000000000030000003855202000000084d200000006101120400000000061010009805840304000000000e100000000000000100000000000010019c15411302
  | 7, 120 => 0x53440202000000000000000000544402050000004816202000000000e10300000600512020000065440202000004344020500000000061010000064440205001c935440302000003244020400000000000030000006840204000000000a1000000064440205000006101120500000000000010000054440204000000581220400000000000100000000000001000000010d1030000056411204000000000610000000028122030001604840305000000000e1030000000000000000005151520200000000000010000e04840304
  | 7, 121 => 0x45404202000000008d10100000011452050000000002101000000000210100000610112020000000000001000000684020400000058402020000000000001000d1325093030000000000003000002040e200000000000e10000000600512020000054440204000000000e10100000048402050000005840202000004644020200000534c9202000001000a202000004644020500000544402040000000000000000000581220400000324402020000000000001000001610d20200000000000030000060055202000000008d101
  | 7, 122 => 0x11d054403020000000000010000006548420200000000c910300000404c420500000000021010000000000003000006055120500000454402040000004440205000000000610000000000c910300000000000090000016011204000000000d1010000000004112000000000610000000434402050000065440204000000000a103000000004110000000000000000000000091103000000008d1030000003806201000001001220500000000000010000000000003000004240e202000000000000000000000000090000000000001
  | 7, 123 => 0x300000000000030000000002101000000000000600000000000100000001812204000000000000300000464402020000006840202000005040e2020008d214c5301000000000000e0000000002101000002350d20400000260402050000000812204000006005120200000404d520400000011052050000000040112000004045520200000000021000000006840204000000000000c00000000000100000000000003000000000000e0000056440204000000584020400000000000010000040416205000000000a101
  | 7, 124 => 0x65440204
  | 8, 0 => 0x300000000000000000000081101000000000000100000000411030000001816204000000000000100000000000010000000000003000000014d104000000581220200000000000000000000109102000000000000100000000091010000000000003000000000d10100000000021050000000000001000000010d102000000000000e00000000000030000000002101000000000a10200000000c1103000000014d1040000000141104000000000000300000000d51020000000084102000000000a1030000004440204
  | 8, 1 => 0x685120400000000c910200000000061000000042440202000000000e1000000002806201000000004910000000000161050000000004105000000000000300000000000000000002851204000000000000000000000000010000036040202000000000210400000000c01050000000105102000000000000400000000c11030000000006100000000000001000000000061020000000040105000000014d10500000000491000000006851205000000000000300000000c910400000000911030000000012104000000010d104
  | 8, 2 => 0x9000000008410400000068152050000000000000000000000e102000000008d10300000000121040000000149105000000000000100000000061050000000000004000000000000100000000c9104000000085520200000000061020000000040102000000000000400000000c110100000000000000000000000003000004540620400000000021040000000000003000000000000000000654512040000000000000000000000000400000000801050000000000003000000000000000000000851010000000000006
  | 8, 3 => 0x564842050000000000001000000014d10200000000c510000000001091050000000000003000000004d10000000000000000000000040105000002140e20300000011052020000000091103000000000410200000354402020000000000001000000014510200000000000010000003811202000000008d100000000000a101000000685520200000000021000000000101102000000000000000000000000040000000000001000000008d102000000000e103000000010110500000000061000000000109102000000000a104
  | 8, 4 => 0x4d1050000000000001000000000000400000000000030000000012103000000000000b000000001210300000000161050000000000000000000000000b000000001110400000000000030000006840202000000000a1050000065505204000000000000100000000c41040000000015105000006005120200000200162020000000109102000000000a100000000000000300000000021010000000004102000000180a203000000004d10100000000000030000000081100000000009510200000054122050000000000003
  | 8, 5 => 0x300000000000010000000049101000006005120500000000c91020000000000000000000000000e0000000006104000000004010500000000c910200000000c4102000000000a10100000000000000000000000001000000480e203000006448020200000000d1103000000000000300000001051020000000105105000001440a2020000000000000000000000a102000000000000300000000000000000000000000000000000000100000000161020000065440205000000000000b00000000021050000000084105
  | 8, 6 => 0x300000000000000000000000000000000000e1030000000040105000001540a20500000001451040000000040104000000000000000000000d110300000000151020000000000003000000000e100000000000e10100000000d11030000000000001000000000e1000000000000004000000000210400000000000030000000040102000000004010200000000041040000000000003000000004110100000000801040000000055102000000000000100000000c4102000000008d10100000000841040000000105104
  | 8, 7 => 0x551040000000091103000000000000100000210122050000035412205000000000000300000000000050000000000001000000000e105000000000a10000000000000030000000015104000000000a10500000068512020000000015102000000681120500000000000010000003851202000000010d1040000000002102000000000a1010000000000003000000580e20400000000000030000000000001000001440e2030000000095104000000000410200000000021010000000000000000000000d1010000000015102
  | 8, 8 => 0x300512020000000091103000000000000000000000c0102000000008d1010000000000001000000580a2050000002840202000000181120400000000d11040000000000010000000000e101000000000000e00000000000110000000000003000000005510200000038552050000000000001000000380a204000000010910500000000401050000000812204000000000a1030000000080105000000000610100000000491000000003915204000000005510200000000000030000000000003000000000a103
  | 8, 9 => 0xa10300000000021030000000000003000000008010400000000000030000000000004000000000a10300000000951020000001016204000000000000400000000d5105000000000a100000000000e10300000000491010000000011103000000000a103000000005510400000000061030000006855202000000004010d0000000015105000000110520500000000511020000000085100000000000a10300000000c910000000000d1103000000008d100000000685120400000000c9102000000000e103
  | 8, 10 => 0x21050000000049101000000009510500000000801050000000000001000000000e10000000654c42020000000000004000000000a10000000000c910000000000401050000000040104000000000000100000210152020000000084105000000001610400000054402040000000000003000000000000000000000000030000000040105000000008d1010000000000001000000580a2020000006840204000000010d103000000000e101000000000e1030000000002102000003001620500000001011020000003815205
  | 8, 11 => 0x161040000000000001000000000d10100000000511040000000004104000000004d10100000000000010000000049100000000000a1050000064440205000000000000100000144162050000006815204000000000000100000000161040000000012104000000000000100000000811010000000000003000000010d10300000000000010000000000000000000000a1030000000000002000000004010200000000000000000021011205000005341120500000000000030000000851205000000000e1040000000055105
  | 8, 12 => 0x10000000000000000000004d1000000000012105000000004d1000000000000003000000008d1030000000040105000005150520200000000000050000000006102000000000000100000000000000000000000000000000000000300000000021000000041416202000000000000100000000c910500000000000030000000085100000000000a10300000000c010200000000c410500000000000000000000000001000000000000100000000401020000025440202000000000000300000001011020000050491205
  | 8, 13 => 0x109102000000000000b000000008d1010000000015102000000000001000000000000100000000115102000000000000e000000000000300000654112040000000002104000000000000e00000000000030000000012103000000000000100000000000030000000151105000000008010200000000111040000010151202000000008d1010000000084102000000000000300000434c92040000000105105000000008d10300000100c920200000000121030000000855204000000009510200000000411010000000040102
  | 8, 14 => 0x464c020200000000841020000000145105000000000001000000000811010000000012103000000008d10100000028152020000000080105000000010910500000000c910000000000000030000003841203000001541220500000000000000000002816204000000001210300000000000040000000000003000000280220300000000c910200000000021010000000040104000000000a1010000000000001000000004d1010000000000001000000000a1010000000055102000000484120300000000851010000000000000
  | 8, 15 => 0xe10300000000000010000021015205000000000000200000000000030000000105102000000000610300000214c5201000000000a104000000000000000000000000030000000012105000000000a105000001010120200000000c4104000000000410200000000c9105000000004910100000000000000000000006101000002101620200000000000010000000000001000002440e203000000000e104000000000a101000000584020200000000000000000000040104000000000210500000001091020000045440202
  | 8, 16 => 0xa103000003101520500000000911030000005812205000006101520400000000021040000000105102000000000000300000100c92020000000041101000000000210100000000551040000000080105000000008410500000068152020000003812204000000000000b00000000111050000000000001000004244020400000000c410500000654402020000000000000000000000410400000000000010000000002101000000001510200000000041020000000006102000000284120300000001051020000000002104
  | 8, 17 => 0x3000000000e1020000000000003000000000e104000000001210200000000c4102000000000a103000004045520500000000000000000000002104000000000000000000000000010000065480205000000000d101000000000210500000000401040000000000001000000000000100000000c910200000000c1101000000004d1010000000012103000000001510400000000000070000000004105000000001610500000000401020000000040104000000000000300000068512020000000006101000000580a204
  | 8, 18 => 0x654402040000000000002000000000a10200000000411030000000000003000000000e10000000000111020000000000000000000000000100000001151040000065440202000000000610100000000000010000000011105000000004010200000000491000000000006101000000000610200000000000010000000000001000006544020400000000061030000000151104000000000000000000000000000000001145202000000000000100000000000010000060051205000003444020400000000401040000000055102
  | 8, 19 => 0x121020000000000003000000008510000000000000000000064404202000000000a103000000000a101000000000000300000000000000000000049100000000000e1010000000000002000000000210100000000841020000000000005000000000000100000044162050000000000003000000010510200000000c91040000000040102000000000000100000000000030000065480204000000000e1010000000012105000006444020200000000c9105000000000a103000000380a2030000001812202000000000a103
  | 8, 20 => 0x3000000000a1040000000006105000000000000100000000c41020000052412202000000000a103000000000e102000000004010500000654512040000000000001000000000000300000000c0105000000000a10000000000c010200000000c91030000000000003000000000e10100000000121030000000004104000000000000b000000014510500000000000010000002851204000000000e1030000000080105000000000000000000000511020000000000001000000000610000000000021050000000016104
  | 8, 21 => 0xe103000000000e101000000008d1010000000109105000000000a101000000380a20500000000000000000005440202000000000000400000000000030000000051102000000000000000000000111020000000000001000000004d10100000000000000000000000001000000001110200000000511020000000000001000000000e101000000008d101000000000000000000000c410200000000c1101000000000a101000000000000300000000000030000000016102000000001610500000000000010000000095102
  | 8, 22 => 0x6103000000000000100000000c410400000000c0102000000001210400000000c0102000000000000100000000c5100000000000000100000325092030000000105102000000000a101000000005510500000000c910500000000000030000000006101000000008d100000000000000e00000000491030000000009100000000004010400000000000060000003855202000000000e1050000000000000000000000a104000000000000100000000000010000000000003000000000e10400000000000030000000000001
  | 8, 23 => 0xd11030000006811202000000008d1000000000000005000000014d102000000000e10300000610112050000000040102000000000a10300000000c91010000000000003000000000e10300000000000030000000016104000000004010500000000c91030000000000003000000000e10100000000041050000000000001000000384020500000000121030000000002101000000000000100000010162050000000004105000000000000300000000c41040000000080104000006545120500000000411010000061011204
  | 8, 24 => 0x1200000000d1103000000000a10300000044162040000000000001000000000a10000000000000110000000051105000000000000300000011452050000000000000000002440e203000000000000000000000121030000001812202000000001210300000000061020000000006101000000010510200000000000000000000040104000000181220500000244c9204000000000000b0000004416205000000000a101000004141620400000000000050000000000003000000000000100000310112020000005812204
  | 8, 25 => 0x951050000000095102000000008410500000300122050000006815204000000000000100000000000010000000006102000000000410500000000000070000002406203000000004910100000544c0205000000010510500000000000030000000000001000001040a2010000035440202000000000e10400000000000030000000006102000000000a1020000000000002000000000e10100000414152020000000000003000000004d10000000000c9105000000000000000000069412050000000040104
  | 8, 26 => 0x41415205000000000a102000000000000100000000000030000000006104000000480a203000000000000500000000411010000000000003000000004d101000000000e1010000000101102000000001110500000000000030000000000003000000000a1010000000000000000000000a1030000000055105000000000a103000000000610200000600512020000000000000000002040520300000000021040000000000000000000000000000000001151040000000006101000000001110400000000411010000000016102
  | 8, 27 => 0x91103000000001210200000000121020000000040104000000001610500000058c42050000000000001000000000e10500000038022030000000040102000000009110300000000061000000000000003000000001210300000000c410500000210152040000000006102000000000000100000000551020000000055102000000000a10300000000061000000000000001000000014510400000010162020000000000001000000000000300000000000030000000149105000000000210400000044162040000000015105
  | 8, 28 => 0x1491050000060051202000000000410500000058412030000002802203000000000210400000000d510400000000000000000000115104000000010510200000000000030000000000001000000001210300000210152020000000000003000000000a10100000000c0102000000000000200000000000040000000080104000000000000d00000001151040000000080104000000000610500000000511040000000000001000000000000e00000000000010000064440202000000000000300000000801040000000000001
  | 8, 29 => 0x841050000000000010000000101220500000000121030000000855205000000000000500000000401050000000002103000000000d1010000000109104000000001210300000048062030000003812202000000001210300000464842020000056451205000000004010400000000000010000000000003000000000000300000038122050000031016202000000004d1010000065440205000000000000100000614112040000001012202000000000a10100000000c510000000000000010000000081101000000000e102
  | 8, 30 => 0x4104000000008110100000000121030000000000001000000000000e000000000e103000000000a101000000000e1010000000000000000000000e1020000000002104000000000000300000000000000000000006105000000000510000000000000000000062415205000000000e1030000001016205000000000e102000000000e103000000000a105000000380a20400000000c0105000002005120200000000000020000000000001000000000e105000000685120500000000041040000000000000000000008d103
  | 8, 31 => 0xc9104000000000000300000000000000000000000000000000001110200000000000030000000000001000000000000000000000161020000000000003000000685520500000464c020500000000021020000000000000000000000e1040000000081101000000000000100000000000010000000000001000000000e1020000000000003000000580a204000000000e103000000384020200000000c91020000000000000000000000610100000000111040000000051104000000004910000000000491010000000000001
  | 8, 32 => 0x65440205000000000e1030000000000005000000000210400000000000030000000000003000000000000000000000c9101000003101620400000000121040000061011202000000000210100000000511050000000000000000000014510500000000000010000004416202000000444020500000000c9105000000000000100000000000030000060055204000000014510400000000c910300000000021010000001812204000000480a2050000000000001000000000e1040000000040104000000000a1030000000012103
  | 8, 33 => 0x15104000000000210100000038022010000003840204000000000210100000000000030000000000002000000000a100000000004010400000001451040000000000003000006005120400000000000000000000091103000000008d10300000000911020000000009103000000000a1010000000000005000000004d10100000000c41050000000000000000000000000300000000401020000000004105000000000000100000000000030000000000000000000000a1030000000095102000000000a104000000480a202
  | 8, 34 => 0x44062030000000000003000000000000f0000001811204000000281120500000000c11010000000006101000000010d1040000000000000000000000e101000000000e101000000000000100000000000010000052440205000000000000100000000000090000000000003000006544020200000000401020000000005101000000000001000000000c1101000000000000100000000000010000002951202000000008d101000000000e102000000000001000000000000000000000080102000000014d1020000031441203
  | 8, 35 => 0xa1020000006815202000000000e10500000000000070000000000000000000000e1020000000000001000000000000100000654402020000000000000000000008410200000000c4102000000000001000000000121030000000002103000000000e10300000000401020000004455204000000000410200000000000010000000000001000000101620400000000061000000000000000000000009510500000000401020000000049101000000000d101000000000a103000006448420400000000000000000000000003
  | 8, 36 => 0x5510400000000d11030000003812204000000004d100000000000000b00000000000010000000000000000000000a10200000000000010000000095102000000000e1000000061015205000000000510000000144c02020000000002103000000005510200000018d120300000000551020000000000000000000000a1030000010101202000000000000100000000061000000000009101000000380a2040000000000003000000001210300000000061000000000000003000000008110100000000061050000000000001
  | 8, 37 => 0xe00000000811010000002851205000000000000100000000000000000000000003000000000a1050000000049101000000180e203000000000e100000000000a10300000000000030000061015205000000000a10000000000061010000000000000000000000a10100000000c510300000000121040000000000003000000000a1020000000115104000000010910500000000121030000000084104000000014d10400000000551020000000000000000000000e103000000000a103000000000000c0000002840202
  | 8, 38 => 0x95102000004648020500000000d1103000000000a10200000564c42020000000011103000000000000300000000121020000000000003000000014510400000000c410400000000c010200000000000030000000000000000001540a202000000000000300000200122040000000000000000000000e10000000000c01040000000084104000000000e10200000000000010000000000003000002540e205000000581220400000454402040000000084104000000005110500000001491040000000812202
  | 8, 39 => 0x8010400000000000010000000000000000000000000300000048c920400000000121030000000000001000000000d1010000000000010000002544020200000000c0102000000000000b00000000000010000000851204000000001210300000038112040000000149104000000000a103000000000a1030000000002104000000000e1030000000011103000000000610400000000551020000000000001000000000000300000000061000000000000001000000000e100000000000d101000001548020200000464c4202
  | 8, 40 => 0x9510200000000000010000001812204000000290d205000000001210200000000021030000000000011000004244020200000028402040000020012204000000000000300000000000030000000000003000000000000100000000000030000000145104000000111520400000000000010000000000007000000000d101000000010110500000564c42050000000002102000000008d1010000000101102000000000000100000000911030000030012205000000001610500000654512050000000006101000000000d100
  | 8, 41 => 0x100000000000000000061011205000000000a103000000014d1050000000145104000000000000100000000841020000000091103000000000210100000000d510200000000000030000000049100000000000e10100000000d110300000000c9101000000000000300000000c4102000000004010200000000911030000000000000000000385520400000000511040000000041103000000088520300000000000030000000049101000000000000100000000951040000000000000000000001510200000000c9103
  | 8, 42 => 0x500000000061010000000049100000000000a1030000000002101000000000a101000000009110300000000c410200000000c1101000000000000300000044c9204000000000a1030000015480204000000004110300000000000030000000006101000000000000300000000121020000000091103000000000410500000464c0202000000000e1010000000091103000000011510200000000801020000000009101000000001110400000610152040000000002100000000015110500000001511050000000095102
  | 8, 43 => 0x300000154c9204000000000a103000000000e104000000000e1030000000000001000003005120200000000401050000000051104000000000000100000000491010000000101102000000000a10400000100c920200000000051010000000040105000000008d10100000000d110300000260402020000001811204000000009110300000001151040000000006100000000000a1050000025440204000000000000c000000004010400000000411030000000015102000000008410500000000c41040000000105102
  | 8, 44 => 0x5510200000464552020000002815202000000004110100000000061020000004880202000000000e104000000000e1000000000055102000000000000b00000000021030000000081101000000285520500000000000010000000101102000000000000000000000c0105000000010d10300000000c910400000000061000000000005102000000000d1010000000002101000000000000100000414152020000000004104000000000410500000000000000000000105103000000000000000000000c01050000000000002
  | 8, 45 => 0x280220300000000401020000021016205000000000a10300000310152020000001016202000000000000000000000d1103000000001210300000000121030000000000000000000000000f000000000000100000000000010000000000003000000000000300000001051020000000000001000006545120400000000c010400000000000030000000005100000000010110500000000000030000000004102000000000a1050000000000003000006544020200000000c910200000001491050000000000000000000000e100
  | 8, 46 => 0x610100000011052020000000000002000000000e100000000008d100000000014510400000000c01040000000101105000000000000f00000464c020500000000c0102000000000000d000000000000c0000000049101000000001210200000654842040000004840204000000000000000000000c010200000624112020000064440202000000004d10000000000111040000000000003000000004910100000000841020000000006100000000000e1010000000149104000000001210300000000000030000000000003
  | 8, 47 => 0x40104000000000000f0000000105102000000000000300000000000010000000049100000000010d10200000000000010000003816202000000000e1030000000000000000000001210300000000121040000000000000000000000000900000000061000000000091103000000004110100000000000020000000000003000000011510200000000000010000000006101000000000000c000000014510200000001411040000000002102000000000e103000002440e202000000008d10000000154c02040000001012202
  | 8, 48 => 0x100000210112040000000012105000000000000400000000000030000000000001000000008510000000000841050000000000000000000004010400000300552050000000004105000000005110500000000121030000000000001000000000a1000000000000000000000004010500000360402050000000000001000000008d10000000000000000000000000005000000000000400000001011020000000000000000000000e1030000000002103000001001220400000000c010500000654402040000000012103
  | 8, 49 => 0x280620100000000051000000000084102000000000410500000000000010000000012102000006341520200000000021050000000091103000000000000300000000000010000000000001000000000e103000000000000100000054c9204000000000000300000000491010000000000001000000000a103000000000000300000000841020000000000000000000000000300000000000010000000012104000000000e100000000004010400000000000010000030016202000000000000300000000000000000006811204
  | 8, 50 => 0x61020000000149105000000000000300000000000000000000049101000000000000100000654402040000000000001000000001610200000000551050000000000003000000010d1020000000000003000000000a10300000454c42020000000006100000005141220500000000d110300000000000050000000004105000000004d10100000000c010400000000151020000000000000000000000a100000000000000e000000000a1040000060455202000000000a10300000048022030000000051102000000000000a
  | 8, 51 => 0x6104000005245120500000654402050000000040105000002350d203000000000e101000000000000000000000841020000000002100000000001210300000000111040000000000005000000000000100000000c9103000000000a103000000000610200000000061010000064440202000000000e103000000000e104000000008d10100000068402050000000000001000000008d10000000000401040000000012105000000000000100000000021010000000012104000000008010500000000061000000051412202
  | 8, 52 => 0x30000000011104000000000210100000000d110300000000511040000000000003000000000210100000000000010000000006102000000000e10000000000c410500000044402050000000004102000000000a10300000008122050000000000003000000000000100000000000000000000000001000000000210500000000000030000045440204000000008d10100000000c9103000002101220200000000c4104000000000a10000000000000030000004840202000000000e10400000000000000000000000003
  | 8, 53 => 0x8d1030000000000003000000000000000000000c510100000000161020000000040105000000000e103000000001210300000000c110000000000000000000000000001000000000000e000000000000000000034412030000000000003000000000e100000000010110400000000000040000000055102000000000000000000000c010200000000c9103000000004d100000000004d10000000000d1103000000004010200000000000020000010012204000000281520200000000000020000000011105000000000a101
  | 8, 54 => 0x514112020000000006101000000001610400000000121040000000000000000000014d104000000001610400000464c02040000000000005000000000a103000000090d2030000005840202000000001210300000000121030000000000003000000000a105000000000e1010000000006101000000005110300000008122020000000006101000000001610200000000000000000000101104000000000000300000001051040000000000000000000008d1010000000041103000000004010400000000000000000003855205
  | 8, 55 => 0x151105000000380a203000000085120500000564c020500000000c410500000008062030000015480204000000000e10100000610112040000000040102000000000410400000000000050000060051205000000000000000000000111020000021015204000000001210300000044402040000000000000000000001210400000000c91030000000000001000000000000b00000464c4202000000480a203000000004d101000000000e10300000000000030000000000007000000000e10100000000c9100
  | 8, 56 => 0x1110400000000401050000000041101000000000000300000000021040000001812202000000000000000000000000000000004416202000000004d10100000058402040000000055102000000000000100000000811010000064484204000000004d1010000000085100000000001210300000000000010000000000003000000000a1030000000000000000004244020200000000401050000000000003000000005110400000000000030000000145105000000000a10400000000c410400000000411000000000006100
  | 8, 57 => 0x20000000004104000000000000300000000061000000000000000000000000000100000000c01050000060051202000000000000100000000c9103000000000000000000000c0104000000000000000000000000010000000000000000000015110500000000000010000001816205000000008510100000000021050000000016104000003444020200000000111040000045440204000000000000300000000121030000003851204000000000000300000000000000000000000000000000004d1010000000011105
  | 8, 58 => 0x6101000000001210300000000000010000000000002000000001210300000000000010000065404205000002101220400000001151040000000000000000000000e10400000001011020000000000000000000000000000000100c9204000000000e10300000000c4102000000004d10100000000000000000021015205000000001210300000000000020000035440202000000004010400000058c0205000000001210300000000000010000000015102000000000a105000000580a20400000000551020000000000004
  | 8, 59 => 0xc11010000000000000000000008010500000000000030000000000001000000004d1000000001105205000000008110300000000c410500000000000030000000040105000000000e103000000000000c000000005510200000000d11030000000000001000000000a1030000000000012000000004010400000000121050000000000003000000000a103000000000210000000000000000000000000000000000000e101000000000610100000000021020000000000001000000008d101000000008d1010000041545204
  | 8, 60 => 0x1110500000000c110100000018162040000000006100000000000a100000000000000000000000c910000000464552040000000002102000000010d104000000385120400000000c0104000000000000300000000061040000000000003000002101120400000000401020000000012104000000685520200000000161040000000145105000000000610200000038162050000000006101000000000e100000000004010500000001011020000005440202000000014910200000000000000000000000000000000004d100
  | 8, 61 => 0xe0000001105202000000000000e00000000000000000000101104000000000000400000000401020000056480205000000000000100000000061050000000015104000000000000000000000000010000000012103000000004d100000004544020200000000000000000000000000000000000000000000000000000000051412205000000000210200000000000030000046484202000000000210400000000000040000000000001000000000a1030000000006101000000000a10100000010162040000035440202
  | 8, 62 => 0x10d10200000000121030000000016104000000000000300000000041050000000000000000000000a1030000030051202000000000000000000000061010000000040102000000000a1010000000000001000000000a102000000000a10400000000c9103000000681520200000610112050000000000000000000008010500000610112040000000115104000000005510200000000c4105000000000610100000000401050000000040102000000004d1010000000000003000000014d10400000000411010000000012105
  | 8, 63 => 0x6100000000008010400000000000030000000002105000000000000e00000001411050000000141105000000380a20300000000000030000030012205000000000e10300000000000000000000000002000000000610100000000021010000000000000000000000a1050000004880202000000000000100000000401050000000006100000000000000e0000000040104000000000000100000000121050000000000001000000004010500000000151020000000109103000000004910100000000551020000000000002
  | 8, 64 => 0x61000000000000003000001548020200000000000020000021015204000000000e101000000000000300000654c42020000000000001000000000000100000000c1101000000009110300000000c0104000000000510100000000000010000000006100000000000000000000100c920500000000d1103000000000610100000000061000000000000001000000000a103000000000000000000000401020000000002101000000000000100000000851010000000000001000000000000200000000c41020000000000001
  | 8, 65 => 0x3000000000a10300000000c110100000154c920200000654c02020000000002104000000004010400000000000000000000006104000000008d10300000000151020000000816205000000000000300000000061010000000095102000000000a10300000000000010000000000003000000000e10000000000c410400000000000030000000049101000000000000100000000c41050000000012103000000000a10300000000000010000000011104000000000910100000000000030000000000001000000380a205
  | 8, 66 => 0x28152040000000000004000006101120200000100122040000065484204000000008d1010000000002102000000001210400000001451020000000012102000000681520500000000000030000000004102000000000000300000000000040000000000001000000000000e00000514112050000000105102000000014510400000000401040000000000000000000000e103000000000e10300000058c020200000000000020000000000004000000000d1020000000011102000000001610200000000000030000000012103
  | 8, 67 => 0xa105000000000610000000000c5101000000000e10300000644402020000000000003000000000000f00000000021010000000000000000000000a103000001008d20200000454402040000000000003000000000000300000001151020000000000001000000000000800000000000010000000016102000000000000300000000121030000001145202000000000000100000000000060000000101104000000088d203000000000000300000068552050000000000003000000004d10000000000000030000000000003
  | 8, 68 => 0x1000000000e10300000000401040000000040102000000001610200000000021050000000000008000000000610500000000000030000000004102000000000e1010000002840204000000001210400000000121030000000012103000000000a1030000000109103000000000210000000000121030000004840202000000014d10400000000111040000021012205000000000a103000000000410500000000911030000001012205000000000e104000000000a103000000004910100000000000000000000000000
  | 8, 69 => 0x20000000015102000000000e10300000000000050000000040102000000000000a00000000c1103000000000a10300000000c910500000654c42040000061015205000000000000100000000000010000003802201000000008510400000000000000000000004105000000000a10400000000c4104000000000000e000000000000300000000000060000000040105000000000e10300000564c02040000000000003000000000000300000000000000000001145204000000004010200000000000030000003812205
  | 8, 70 => 0x40105000000000e1010000000012103000000000000300000000c910500000000000010000000000003000000000000300000000000010000000000003000001440a205000000480220300000000c4105000002140e20300000000000010000000000000000000000e103000000004010200000310152050000000000000000000000000100000000121030000003802201000000004010400000000111040000000006101000000000000100000310162020000000000001000000001510200000038112050000064404202
  | 8, 71 => 0x911030000000000003000000000a104000000000210400000000801040000034440204000000004d1000000000000003000000000000100000000000010000000004105000000005510400000000c0104000000001610500000000801040000000000003000000000a102000000000000300000000000030000000006102000000000e105000000000000000000000d1104000000181220300000000c910400000000111040000000095104000000000000100000000c91050000000012103000000000e1030000000145104
  | 8, 72 => 0x2101000000008d1040000000000003000000001210400000524402050000000105102000001440a2020000000000000000000000000000000600512020000000040105000000000a10000000000c9104000000000a104000006448420500000000121020000060051202000000000000100000000000000000000000003000000009110300000000121050000000000000000000000a103000000004910000000000c4102000000380620100000000121030000000000000000000000210000000000000000000000000003
  | 8, 73 => 0x8110000000000121030000005841203000000000000300000000d11030000001115204000000000a105000000381220400000000c410400000000021030000000109105000000008010400000210112040000004441203000000000610000000000000010000000000005000000000e101000000000e1020000000006102000000188d20300000000511050000000011105000000000610100000000000000000000002102000000000000f000000000610000000000c0104000000000d101000000000a101000000000e100
  | 8, 74 => 0x12103000000008d101000002140e20000000154802020000000012103000000000a10000000000c4102000000008d104000000004d101000000000a10100000000d510200000000000000000000015104000000008d10100000001451020000021441203000000440a2030000000055102000000010510200000001011040000000000000000000004910000000000000060000000000003000000008510000000000000000000000040102000000000410500000000000100000000041101000000004d1000000000049101
  | 8, 75 => 0xd110300000048c9205000006101520200000000c910400000000c01020000000000000000000000000000000000111020000065411204000000004d10000000000121040000000080104000006544020500000000000030000000091103000000004110100000000000000000000000001000000004010500000000000000000000000010000000000000300000000000030000000000001000000000e103000000000e101000000004010500000000000010000000006104000000000001000000000051010000000115104
  | 8, 76 => 0xa100000000000000000000000021010000000011104000000004910000000000551020000000000000000000000000100000001011020000000000003000000008d101000000000a10200000000491000000000006102000000000000100000464c0202000000000000000000024062010000000040102000000000000300000000c11010000000000004000004244020500000000801040000004440202000000008010400000000000030000000000003000000004010200000000000030000000000001
  | 8, 77 => 0x500000000401040000000000003000000004110100000000801020000000000001000000000a10100000000000010000000000003000000005510500000000121030000000000003000000000e101000000004d101000000004010400000068402050000000109104000006005120400000000401020000000004102000000000a10000000000841050000000145104000000181220300000038022000000000009101000000000000100000100c920200000000000010000000000000000000000e1010000000000003
  | 8, 78 => 0xa1010000000000003000000000610200000000c4102000000000e10000000000c4104000000005510500000000000010000000002101000000000a101000000000e1000000000004102000000008d103000000000000b00000000000010000000080102000000004910000000000161040000000004102000003604020400000000061020000000002105000000000210500000000000000000002811204000000000a1050000000015102000000000000100000000511050000000004102000000004d1010000000000004
  | 8, 79 => 0x1000000000000000000000401040000001802203000000085120400000000c4104000000004d100000000480a202000000000a10500000000000000000000004105000000000610100000000000000000000040105000000004d1010000000000001000000008d1000000000040104000000000000000000000c91020000000004102000002604020200000000000000000000009100000000000e101000000000a101000000000e10000000000021010000000000001000000000e101000000000a1030000000091103
  | 8, 80 => 0x6100000000000000b00000414152020000000012103000000000000400000404162020000000040105000000000a1010000000000001000000000a1020000000000001000000000a1010000000016104000000008110100000001091040000000000001000000008d10300000000d51020000000040105000000000000b00000654c02020000000000005000000000000100000000000010000000000003000000000e10100000000911030000003806200000000011510200000000000030000000000002000000008d103
  | 8, 81 => 0x610112040000000091103000000008d10100000001451040000000011105000000000000100000000000030000000000000000002040620300000000811000000000000001000000685120200000000d11030000000085100000000001110400000000000010000000145102000000004010400000000c5104000000004010200000000c11010000000002102000000010510500000000c4104000000000210100000000000000000000000003000006444020500000000151050000000012105000000000e1000000000000001
  | 8, 82 => 0x8162020000000084105000000084d200000000000000100000154112040000000000003000001001620400000000c910300000000000010000000000002000000000610200000038062000000000002101000000004910000000610152020000000000001000000000a105000000001210300000000000000000000000003000000000000300000000000010000000000003000006444020200000000000030000000105102000000084d20100000000000010000015412204000000000a1030000000040105000000000e103
  | 8, 83 => 0x1000000000410400000000061020000021016205000000000e1020000000049101000001001620500000000c9101000000004010500000000000010000000000003000000000e10000000000000080000000000001000006544020500000000000000000000000004000000000e100000000004d1010000065480205000000000a102000000000a1040000000000001000000000e104000006444020200000000121030000064440202000000000000300000000d110300000000c010400000001151020000000015105
  | 8, 84 => 0xc010400000000111020000000000003000000000e1040000000002100000000010d102000000004010500000000061000000000000000000000014d105000000000a10200000000401050000000002102000000000610100000000000010000000000008000000004d10100000144c02040000000000003000000001210500000000c910300000100122040000000016102000000000a10100000144052030000000049101000000000a1030000000000003000000000000b00000000c010500000001051040000000000001
  | 8, 85 => 0xc1100000000005110400000000000010000000002100000004054d20200000000000020000000141105000000001610400000000000010000000000001000006101520400000260402040000000012103000000008d1030000000000003000000114520400000008162040000000000002000000000e10200000000841020000000115104000000000e1000000000000005000000000000000000000000010000000115104000000000001000000011452050000000040102000000384020500000000401020000010016202
  | 8, 86 => 0xa0000000091103000000000e101000000000000100000000161020000000000001000000000e10000000000c01050000000000001000000000000300000000091050000000000001000000000d10000000000041020000000009104000000000d10000000048802020000000006102000000014510500000000000000000000000003000000004110300000000c0102000000000e1020000000055102000000000210300000000000030000000006103000000000a1010000000015105000000004d1000000000012102
  | 8, 87 => 0x801020000000000001000000001210300000000411030000000084104000000000000100000610112020000000004104000000008d103000000014d104000000000000000000000041020000000000000000000001210400000000000000000000000001000000008d103000000080e2010000035451204000000014d1020000000012102000003001620400000000c51010000000002102000000000000500000001091020000000040105000000000000100000000000040000000000003000000000e1020000000000001
  | 8, 88 => 0x110000000081101000000000000b000000000a10300000000000030000000081101000000000e102000000010910200000000121050000000006101000000000e1010000000016104000006444020200000001451020000045440204000000681120400000000000000000000000003000000004d1010000000000001000000000000d0000000080102000000004010400000000801020000000004105000000001110200000000401040000000012103000000000a1020000000000000000000000e1010000052440202
  | 8, 89 => 0x12103000000001210200000000000030000000040104000000000210100000000161020000000002101000000000000100000008162020000000000003000000000e101000000000000100000000c11010000000040104000000480a20300000000061050000001812203000000000000300000000000010000000000001000000290d20400000000041050000000011104000000008410500000000000030000000000001000000000510100000000801040000000000000000000005110400000000000030000000000000
  | 8, 90 => 0x144c0204000000000000100000000c1103000000000a10400000001151020000000145104000000011510400000000c910500000564c42050000000012103000000000000d000000000210200000000511050000000101104000000004d10100000010122050000006941204000000001610200000000061010000003806201000000000001000000514122020000000000003000000000210500000000c01050000000012103000000000a1020000000000003000000000000300000000c0104000000000a1010000000040102
  | 8, 91 => 0x144162020000000084105000000000210100000018122030000000000001000000000210100000000000030000000091103000000004110400000000121030000000000001000000000000000000000121030000003816204000001540a2040000000012103000000000000300000000000010000000000003000000000000100000000000030000064440202000000001110200000001511020000000000000000000000000e000000000e1020000000000000000003001620200000044402050000000091105000000000a103
  | 8, 92 => 0x6840202000000010510400000464552040000000000001000000000001000000000c0105000000000a102000000004010500000260402020000000000012000000000610300000000000000000000149104000000000e102000000014510400000000c1101000000004110300000068512040000000055102000000000a10400000000000010000000040105000000004d100000000005510500000000000000000000002104000000010510300000000121030000000002105000000444020400000001491050000000812205
  | 8, 93 => 0x100000001511040000000000000000003544020400000000000030000000145104000000001510400000000551020000000000003000003604020500000000401050000000000001000000001210400000000c910400000000121030000000000001000000000000100000000061040000000055105000000000000d000000000000100000000041040000061011205000000180220300000000401040000000105104000000001510400000001091040000000105102000000685520200000000511030000000002101
  | 8, 94 => 0x3000000000000900000000000000000000000001000000000e1010000000004102000000685120200000000000100000000040104000000380a20500000564512040000061015202000000000000400000000000030000000080105000000000a100000000000000100000000051010000000000005000000000e10300000000021050000000084102000000004010200000000401020000000012103000000000e100000000000a1050000000000010000000000e10400000000411010000045440202
  | 8, 95 => 0x100000000002101000000000e1040000000040105000000001210300000000000010000004841203000001001620500000644802040000000040102000000004010500000514122050000003812205000000000210100000000000000000000002101000000004d100000000001610400000000161020000000012103000000004010200000000000010000000000003000000000a10300000000000010000000000004000000008d100000000000e1000000006811204000000005110400000000000020000000105102
  | 8, 96 => 0x2101000000010d10400000100c9204000000000d10000000000401050000000040105000000000e10000000000000000000000000003000000000a1030000000816205000000004010500000000000010000000055104000000000410200000001411050000000000001000000000e10000000000121030000000006102000000000000100000000000040000000016104000000008d1000000000000005000000000210100000000511040000000002101000000384020200000564c020500000000000000000000000000
  | 8, 97 => 0xe1020000001802203000000000410200000000c11010000000081100000000000000300000000000010000000000003000000000000300000654c02020000000040104000000000000300000000000000000000051102000000180220300000000401040000000000001000006444020200000000000010000000012103000000000910100000000000030000000000001000000004010200000000000010000000002105000000004010200000000801020000000006104000000000000100000008162040000000000001
  | 8, 98 => 0x10000000040105000001340a201000000000210100000000000010000000000001000000000000300000000000050000000009100000000000a1050000006840204000000001210300000000041040000000000003000000000210100000000411030000000151105000000000a104000000000000100000615152040000000000001
  | 9, 0 => 0x100000000d1103000000014d105000000010510200000000000000000000000001000000000000100000000000000000000000001000000000000400000000000020000000105103000000010910400000000111030000000000005000000004d1010000000000003000000000000300000000000020000000000000000000000000100000000000050000000081101000000000000300000000111020000000004105000000000e10300000000021030000000000003000000000000300000000021020000000002101
  | 9, 1 => 0x11510200000000411030000000000004000000000000100000000000010000000000003000000000000400000000000030000000000003000000000000100000000000000000000000003000000000000300000000000010000000000005000000000000300000000000000000000000001000000008010500000000c51030000000000001000000000a10300000000061030000000041103000000000000300000000000030000000000001000000010d1050000000000001000000000000400000000000030000000000003
  | 9, 2 => 0x100000000951040000000016102000000000000100000000000010000000000002000000000000400000000000030000000041101000000001610500000001411050000000105102000000000000300000000000000000000051102000000000000200000000000020000000000000000000000000400000000000020000000000002000000000610100000000000020000000000001000000000000500000000000030000000051105000000000a1000000000000003000000000000000000000000030000000000004
  | 9, 3 => 0x3000000004d1000000000000003000000000000400000000000030000000000004000000000000300000000000030000000000005000000000a10000000000000040000000000003000000000000300000000000030000000000003000000000000200000000000050000000084105000000004010500000000d1103000000000000300000000000030000000000001000000010d1040000000000004000000000000100000000c010200000000000010000000000002000000008d10300000000000010000000000000
  | 9, 4 => 0xc01040000000000003000000000000300000000d5102000000000000300000000c01040000000040102000000000000200000000000040000000000002000000004010400000000000050000000000002000000008d10300000000d1103000000000000100000000000030000000000005000000000000300000000000030000000000001000000000000200000000000000000000055104000000010d1020000000000002000000000000000000000000020000000000003000000000000100000000061030000000000004
  | 9, 5 => 0xd51020000000091105000000000000500000000000000000000000001000000000000300000000000040000000000004000000001110500000000000040000000000002000000001110400000000000050000000141105000000000000000000000000030000000000001000000000000100000000000010000000000001000000001210500000000c910500000000000050000000011102000000000000000000000000000000000000003000000000e102000000000e101000000000000300000000000050000000000001
  | 9, 6 => 0x3000000008410200000000401020000000000004000000000000300000000801020000000000001000000000000500000000c41050000000000001000000000d103000000000000300000000000030000000000000000000000000300000000851030000000000003000000009510500000000c910400000000c110100000000000010000000081103000000000000300000000000050000000000003000000000001100000000c01020000000000002000000000210500000000121030000000000005
  | 9, 7 => 0x20000000000010000000000410500000000000040000000000003000000000000300000000000010000000000001000000001210300000000000030000000000001000000005110200000000951040000000000000000000011510200000000000000000000000000000000000000300000001051020000000105103000000000a10400000001411020000000000000000000000000300000000000030000000000001000000000000200000000000030000000041101000000000000200000000000020000000115104
  | 9, 8 => 0x100000000000030000000000003000000008d1030000000000003000000000000100000000041040000000055104000000000000200000000c0105000000001610200000000000020000000101104000000000000000000000000050000000000003000000000000100000000000010000000000002000000004010200000000000020000000000003000000005510400000000000020000000012104000000000000300000000c9104000000014d1050000000000003000000000000300000000000010000000000000
  | 9, 9 => 0x10000000091103000000000a10500000000000030000000000004000000000000300000000000030000000000000000000000210400000000000010000000000003000000000000500000000000030000000011102000000000000300000000000050000000000003000000014110400000000c4104000000000e102000000000000300000000021020000000141102000000000000000000000000000000000109104000000000000200000001151050000000105103000000000000500000000000010000000000003
  | 9, 10 => 0x40000000000003000000000000300000000000050000000000005000000001210500000000c910500000000411030000000000004000000000000300000000000030000000085103000000000000000000000000000000000051102000000001110300000000000020000000000003000000000000100000000000040000000000003000000000000500000001151020000000040104000000000000300000000000030000000000001000000000000400000000c0105000000000000000000000091000000000000003
  | 9, 11 => 0x200000000000010000000000002000000014510500000000000010000000000001000000000000500000000551040000000000003000000000000300000000000030000000141105000000004010500000000000030000000000003000000000000100000000000020000000002104000000010d1040000000000001000000000410200000000000040000000084102000000000000200000000401020000000000002000000000000300000000000010000000011105000000000a10300000000411030000000000004
  | 9, 12 => 0xc91020000000000001000000014d102000000000210200000000841020000000006103000000000000100000000000000000000000004000000000000300000000000000000000000002000000008d103000000000a102000000000000300000000000030000000000003000000011510500000000000020000000000003000000000000100000000000010000000040105000000000000300000000401020000000000001000000000000100000000c41050000000002103000000001110300000000491010000000055104
  | 9, 13 => 0x30000000000001000000000e1040000000000003000000000000500000000511020000000000001000000000000300000000151020000000000005000000004d10000000000000030000000091103000000000000400000000000040000000000003000000005110400000000c910200000000000020000000000003000000010d1050000000000003000000008410500000001051020000000000004000000000000400000000000040000000091105000000004d101000000000a10200000000000030000000000001
  | 9, 14 => 0x41103000000000000300000000000010000000080102000000000a102000000000000200000000511020000000000002000000000a10500000001151020000000000001000000014110400000000d5102000000005110400000000000000000000000003000000000000100000000000020000000000001000000000000300000000000050000000015102000000004110300000000000040000000000000000000000210200000000000120000000000003000000000000100000000000030000000084102
  | 9, 15 => 0x30000000000004000000000000300000000000030000000000003000000008110300000001011050000000000000000000000000100000000000030000000000001000000000e10200000000000050000000000002000000005110200000000000010000000051104000000000000000000000000020000000000002000000000000300000000c9102000000008d103000000000000100000000000040000000000003000000008010400000000161040000000000000000000000000100000000000030000000000003
  | 9, 16 => 0x100000000000030000000000004000000000e1010000000000001000000000000500000000000010000000000004000000000000200000000000030000000000003000000004010200000000000050000000000001000000000000300000000000030000000000000000000000000000000000000020000000095102000000000000300000000000010000000000004000000000000100000000000030000000000005000000000000300000000401040000000000000000000000000300000000000100000000000000
  | 9, 17 => 0x30000000000001000000000210100000000411030000000000003000000000000600000000000000000000002103000000000000300000000c4104000000000000100000000c910400000000000030000000095104000000000a1040000000000001000000000000300000000111040000000005103000000005110400000000000030000000040102000000000000100000000000010000000000000000000000e104
  | 10, 0 => 0x3000000000000300000000000050000000000001000000000000300000000000000000000000005000000000000000000000000030000000000001000000000000200000000000040000000000003000000000000500000000000020000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 8 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 6 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 7 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 8 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 9 => checkCutEntry dom_84 roots_84 4 s ws hint
  | 10 => checkCutEntry dom_100 roots_100 4 s ws hint
  | 11 => checkCutEntry dom_92 roots_92 5 s ws hint
  | 12 => checkCutEntry dom_88 roots_88 4 s ws hint
  | 13 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 14 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 15 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 16 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 17 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 18 => checkCutEntry dom_79 roots_79 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_84 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_100 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 225 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 225 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 872 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_688 : ∀ i, 688 ≤ i → i < 695 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 688 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 695 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))) (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))))))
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
private theorem z9_128 : ∀ i, 128 ≤ i → i < 134 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 128 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 134 → Z 9 i = true := (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48)) (range_split (range_split z9_64 z9_80) (range_split z9_96 (range_split z9_112 z9_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 16 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 16 0 = true)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938463186673446261699411968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_112295__k12_aux

theorem PEqualNP.Outside.V_meta_112295__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463186673446261699411968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463186673446261699411968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112295__k12_aux.upper, PEqualNP.Outside.V_meta_112295__k12_aux.lower⟩
