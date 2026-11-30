import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111687__k12_aux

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

def dom_75 : Nat := 0xf0f0000000000000f0f
def goal_75 : Nat := 0xee88ee88ee88ee880000000000000000ee88ee88ee88ee880000000000000000
def roots_75 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_89 : Nat := 0x30303030000000003030303
def goal_89 : Nat := 0xffffaa00ffffaa00ff000000ff000000ffffaa00ffffaa00ff000000ff000000
def roots_89 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_99 : Nat := 0xf0000000f0000000f0000000f
def goal_99 : Nat := 0xffffffff888888888888888800000000ffffffff888888888888888800000000
def roots_99 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffcc00ffffcc00ff000000ff000000ffffcc00ffffcc00ff000000ff000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffee88ffffee88ff000000ff000000ffffee88ffffee88ff000000ff000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfffffaf0fffffaf0ff000000ff000000fffffaf0fffffaf0ff000000ff000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffee88ee888888888800000000ffffffffee88ee888888888800000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffffff88888888888800000000ffffffffffff88888888888800000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00ff000000ff000000ffffffffffffaa00ff000000ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffcc00ff000000ff000000ffffffffffffcc00ff000000ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffee88ff888888ff000000ffffffffffffee88ff888888ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffef8fff8f8f8ff000000fffffffffffffef8fff8f8f8ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_75
def pairsG : List (Nat × Nat) := [(3, 67), (9, 73), (10, 74), (11, 75), (65, 67), (65, 73), (66, 67), (66, 74), (72, 73), (72, 74)]
def r1sG : List Nat := [3, 9, 10, 11, 65, 65, 66, 66, 72, 72]
def r2sG : List Nat := [67, 73, 74, 75, 67, 73, 67, 74, 73, 74]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [72848153135427]
def xsM : List Nat := roots_75.map (· &&& dom_75)
def goalM : Nat := goal_75 &&& dom_75
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6d637f2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000000f00c0c0000000000000c0ca0a0000000000000a0af0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 76 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_75 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_75 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_75 == dom_75) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_75 goalM u ys) : RunD dom_75 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_75 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_75 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_75 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_75 roots_75 goal_75 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_75 goal_75 := by
    have h0 : isConstB dom_75 goal_75 = false := by decide +kernel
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

end S_75

theorem low_75 : Lower dom_75 roots_75 goal_75 5 := S_75.noCircuit

namespace S_89
def pairsG : List (Nat × Nat) := [(8, 24), (9, 25), (9, 73), (16, 24), (16, 80), (17, 25), (17, 81), (64, 80), (65, 73), (65, 81), (72, 73), (72, 88)]
def r1sG : List Nat := [8, 9, 9, 16, 16, 17, 17, 64, 65, 65, 72, 72]
def r2sG : List Nat := [24, 25, 73, 24, 80, 25, 81, 80, 73, 81, 73, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18731447701528, 71541426034768]
def xsM : List Nat := roots_89.map (· &&& dom_89)
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x840898a8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c000300030000000000030003008080808000000000808080b0303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 90 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_89 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_89 == dom_89) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_89 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_89 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_89 roots_89 goal_89 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_89 goal_89 := by
    have h0 : isConstB dom_89 goal_89 = false := by decide +kernel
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

end S_89

theorem low_89 : Lower dom_89 roots_89 goal_89 5 := S_89.noCircuit

namespace S_99
def pairsG : List (Nat × Nat) := [(3, 35), (3, 67), (32, 96), (33, 35), (33, 97), (34, 35), (34, 98), (64, 96), (65, 67), (65, 97), (66, 67), (66, 98)]
def r1sG : List Nat := [3, 3, 32, 33, 33, 34, 34, 64, 65, 65, 66, 66]
def r2sG : List Nat := [35, 67, 96, 35, 97, 35, 98, 96, 67, 97, 67, 98]
def mpG : Nat := 0xfff
def pool6G : List Nat := [71610044457824]
def xsM : List Nat := roots_99.map (· &&& dom_99)
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x40a92038
  | 4, 0 => 0xbc45cff8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c0000000c0000000ca0000000a0000000a0000000af000000000000000f000000008000000080000000800000008f0000000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 100 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_99 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_99 == dom_99) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_99 goalM u ys) : RunD dom_99 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_99 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_99 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_99 roots_99 goal_99 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_99 goal_99 := by
    have h0 : isConstB dom_99 goal_99 = false := by decide +kernel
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

end S_99

theorem low_99 : Lower dom_99 roots_99 goal_99 5 := S_99.noCircuit

def isoMv_90 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_90 : Lower dom_90 roots_90 goal_90 5 :=
  lower_iso isoMv_90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89

namespace S_91
def pairsG : List (Nat × Nat) := [(3, 67), (8, 24), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (64, 80), (65, 67), (65, 73), (65, 81), (66, 67), (66, 74), (66, 82), (72, 73), (72, 74), (72, 88)]
def r1sG : List Nat := [3, 8, 9, 9, 10, 10, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 64, 65, 65, 65, 66, 66, 66, 72, 72, 72]
def r2sG : List Nat := [67, 24, 25, 73, 26, 74, 27, 75, 24, 80, 25, 81, 26, 82, 27, 83, 80, 67, 73, 81, 67, 74, 82, 73, 74, 88]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [72848153135427, 71550049523792, 20939077734424, 20939060891672, 71515824461897]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 26
  | 6 => 17
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7f9137ff
  | 4, 0 => 0x8d0be20207032e87
  | 5, 0 => 0xf9fcb1ddec6409c8eb979b41c5d08e30abea0f1e9ce6cb8b890cfb6588039ff97b9b3cfa778682b76d99fa225cbae56858be294155a53472542ab6e7520297e24b346cba4abce66947d2ed113f4b7a742e603e4429531e752556624e23484f2e146b261e0b832a8b
  | 6, 0 => 0xcd94f62bc6c26e50aed40876ad39e6e6a7ba4ec37e8536527083f37a6d99fa22614ad6c8531df35550918ce64abce669314a379c2bacd5d117551f76141e2c2a0512b9e5
  | 7, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0a0a000000000f0f0000f0f0f0f0000000000000000f0f0000000000000f0f0000f0f0c0c0000000000000000a0a0a0a0000000000000000f0f0c0c000000000f0f0000f000f00000000000f000f00f0f0a0a0000000000000000
  | 0, 1 => 0xf0f0000000000000f0fa0a0a0a000000000a0a0a0a00f000f00000000000f000fc0c0c0c00000000000000000000000000000000f0f0f0fc0c0c0c000000000c0c0c0c50505050000000005050505f0f0c0c000000000f0f0c0c
  | 0, 2 => 0xf0f0f0f000000000f000f00f000f000000000000000000c0c0c0c000000000f0f0f0f5050505000000000000000000005050000000000000505f0f0a0a000000000f0f0a0af000f00000000000f00000030303030000000003030303
  | 0, 3 => 0xf0f0f0f000000000f0f0000f0a0f0a000000000f0a0f0af0f0f0f000000000c0c0c0ce0e0e0e000000000e0e0e0ef0f0f00000000000f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x41c264284834
  | 5, 0, 0 => 0x2a9cd32aca150d561539eb2284cc52c54e32942e3114a18186ab2854e55954e6a85497994aa4b4ca50998350b9e66288a17194ae6998ab285495
  | 5, 0, 1 => 0xa14c0ca5ba9d65a942e32d5650b9645534ca50a8d455c8a152942a99954e6bccb2286065
  | 6, 0, 0 => 0x2dc2a719812285465e142a7199650a9c660054e7994050a9c650154e6994bb0a9c662854e3598a1d29c6602ca15394050a92652872a7198050b8cc59142a719b050a9c66
  | 6, 0, 1 => 0xa1539a66
  | 7, 0, 0 => 0x50a9c65
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3bfc03ff0000003fc00700000038000070ff00e0003f80e0000
  | 0, 1 => 0xffc03fc0ecccd1fffc04700000003fffc70f0f1fc4ccc870fff1
  | 0, 2 => 0xffc03fb8000001c3fffff10000fc400c80effcde0000038f0f0e
  | 0, 3 => 0x3ffff00e3b33fffff0f11fbf3f780fffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7fff7fffaaa9927fd5b7baaa127a22277bfff7e9157fadfaa89
  | 0, 1 => 0x6d802a49ecccd16ea80572a0a1001555972f0f1d84cccb7bfff7
  | 0, 2 => 0xfffffffa400a85cbd7df6122204800082dfffdfe9157fa8d0f0e
  | 0, 3 => 0x3ffffffefb77fffffaf97fbf3f7edfffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 21
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdb2a943cd5dcdfd0d007dc9ecd575030bcd54b4eaed40876948e6b9f7e85365278cd32137083f37a50bc34ff3a8f449e3938552f314a379c1d4d5e7d1bf2f5b117551f7612ceb3041184e7bb0b48a35d0897d89d
  | 6, 0 => 0xe0ceefca586e0e36414702f93f3ad6d12aa75ee7252e1fa6188d6bc4034cd161
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6546000652
  | 6, 0 => 0x5122
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 1 => checkCutEntry dom_75 roots_75 5 s ws hint
  | 2 => checkCutEntry dom_89 roots_89 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_75 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 17 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 8 := S_91.noCircuit

theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000030303030, 64, 68)] (by decide +kernel) (by decide +kernel) low_89

namespace S_107
def pairsG : List (Nat × Nat) := [(3, 35), (3, 67), (9, 73), (10, 74), (11, 43), (11, 75), (32, 96), (33, 35), (33, 97), (34, 35), (34, 98), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (64, 96), (65, 67), (65, 73), (65, 97), (66, 67), (66, 74), (66, 98), (72, 73), (72, 74), (72, 104)]
def r1sG : List Nat := [3, 3, 9, 10, 11, 11, 32, 33, 33, 34, 34, 40, 41, 41, 42, 42, 64, 65, 65, 65, 66, 66, 66, 72, 72, 72]
def r2sG : List Nat := [35, 67, 73, 74, 43, 75, 96, 35, 97, 35, 98, 104, 43, 105, 43, 106, 96, 67, 73, 97, 67, 74, 98, 73, 74, 104]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [79341119808352, 72848153135427, 46227844718627, 79212772024394, 79212788801609, 45128316313635, 71644538872672, 72744050041696, 71644538807136, 46356794853667, 71516190629955]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 26
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x22811c56
  | 5, 0 => 0xff9c1769f3878c28f17256fee7f7a6c3e24d2ccf9322301b87a976e085f72ab6835d4fb07fa02a1f7d0b423e7d064f1978c659f777cd6a4b6d93d4246ba73b2569f09cc4678ab63358ce69de4b9d991f46e39acb4058ff3e2fae2b5d1fe0a7cd177f3a680f75eda7
  | 6, 0 => 0xf0847dc3e7f7a6c3e55dcbbde43a3b2cd9cde658b5a0fc5baa66b14d9e4f9ba39c087aac7ab32558797fb67577cd6a4b717669b44aa4a973429d7f573c491d853645642032c82054
  | 7, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f00a0a00000a0a00000a0a00000a0a30300000303000003030000030300000000f0f0000000000000f0ff0f0000000000000f0f00000000e0000000e0000000e0000000e00808000008080000080800000808f0f00000f0f0000000000000000
  | 0, 1 => 0x505000005050000050500000505f0000000f000000000000000000e0e00000e0e00000e0e00000e0ea0800000a0800000a0800000a08c0c00000c0c0000080800000808c0c00000c0c00000c0c00000c0c0000000000f000000000000000ff0f00000f0000000f0f00000f00
  | 0, 2 => 0xf0f00000f0f00000c0c00000c0cc0c00000c0c000000000000000000f0000000f0000000f0000000ff0800000f0800000f0800000f08f0f00000f00000000000000000000f0000000f0000000000000000a0a00000a0a00000a0a000000000000000000000000f0f00000f0f
  | 0, 3 => 0xf0f00000f0f00000a0a00000a0af0f00000f0f00000f0000000f00a0a00000a0a0000000000000000f0f00000f0f00000f0f00000000f0c00000f0c00000f0c00000f0cf0f00000c0c00000f0f00000c0cf0000000f0000000f0f00000f0ff0f00000f0000000f0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x19ee6b2a8d52014677940a3398a051d146028d4604d46a3024a33aa20580d46728d4f0394676840a33a980519ccb028d464815033140a7314805
  | 5, 0, 1 => 0x3301a8cb01a8d55c8d4602c067519546201cb81a8c058206a32c0673154662d40b03a8c45
  | 6, 0, 0 => 0xd46a8146757cc0600cea30146751820680cea30187e3a8c0619d46075b833a8c060206a301403398a0501d462014035180e519d4628187b3a8c06d0cea3018676a8c06
  | 6, 0, 1 => 0x40cea30181019d465
  | 7, 0, 0 => 0x33a8c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03e0f00e31b7e3ce713ff003f003ff0000f03c00000cfff0000
  | 0, 1 => 0xfc739238000001fbdefc0030371c000cc70c63b1fc000f80fffc
  | 0, 2 => 0xfff18ec7000001fc1f0f80f83fe0000007f0000038c60000ffff
  | 0, 3 => 0xffcc6dffff83c0380003ffffc0fc3f8fc70fffbe03ffff80ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe93e0f09e73b7a34a511b6002e927ff45a4f03c0494acfffad6e
  | 0, 1 => 0xd863123a4a82c7fbdefc9672b75cb5aed72d6bb048000bedfffd
  | 0, 2 => 0xffffffd72842a16c1f0fb6fabffb6b5b05b0542279cedc005291
  | 0, 3 => 0xffffffffffd7e278849bfffffffdbfaff7bfffbe93eaf7edfffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 32 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 32 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 32 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x88c194c0
  | 5, 0 => 0xe55dcbbdd9cde658be3d18b4a43aa5cb9873181f89a2269783b8aa4f797fb675717669b451b80deb4d7ab9ab4cb754344aa4a973421483123ca72a5e27bb51a1112839d10e65a1df
  | 6, 0 => 0xd163c0f6c1a970c17de4eecd6eb661d95c62930b4a18e2a8260829e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40004100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x565a95669
  | 6, 0 => 0x1699
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 1 => checkCutEntry dom_75 roots_75 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_75 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 8 := S_107.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000000f0000000f0000, 64, 80)] (by decide +kernel) (by decide +kernel) low_99

def isoMv_121 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

def isoMv_122 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 35), (3, 67), (8, 24), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 51), (19, 83), (32, 96), (33, 35), (33, 97), (34, 35), (34, 98), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 58), (42, 106), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (64, 80), (64, 96), (65, 67), (65, 73), (65, 81), (65, 97), (66, 67), (66, 74), (66, 82), (66, 98), (72, 73), (72, 74), (72, 88), (72, 104)]
def r1sG : List Nat := [3, 3, 8, 9, 9, 10, 10, 11, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 19, 32, 33, 33, 34, 34, 40, 40, 41, 41, 41, 42, 42, 42, 48, 48, 49, 49, 49, 50, 50, 50, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 72, 72, 72, 72]
def r2sG : List Nat := [35, 67, 24, 25, 73, 26, 74, 27, 43, 75, 24, 80, 25, 81, 26, 82, 27, 51, 83, 96, 35, 97, 35, 98, 56, 104, 43, 57, 105, 43, 58, 106, 56, 112, 51, 57, 113, 51, 58, 114, 80, 96, 67, 73, 81, 97, 67, 74, 82, 98, 73, 74, 88, 104]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [79341119808352, 55157082181656, 72848153135427, 71645176797257, 72782836879458, 79345916010570, 72615721575235, 46227945775139, 53958769074211, 79247553744920, 71550049130576, 52949452671256, 71679403366481, 71515823609929, 71550684581955, 46227844718627, 71644538872672, 79444851234889, 79341251940456, 79341637820489, 72748345008992, 79449129424970, 72615336089674, 45128434212899, 71644536850784, 72649561217106, 46356794853667, 79212923015241]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 69
  | 6 => 779
  | 7 => 1801
  | 8 => 489
  | 9 => 24
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29d038a6
  | 5, 0 => 0xc988e578c383a60ec10a39b3ac1c1772ab90987daa6f9527a94e305ba5187662a44bfabfa1709a8da1577bc29eaa11959e31db1a9d6e05229c5bf8b796e73ff29527d0b0901d50aa8ca059558aeeb3f58838f2df8751ff9a86b3ff647feaa9c17d2ac26e76a5d00b7661fdc96fb535e06cc03aa26c4e044d6b60d4a46a3d2fe5653210d161630941606b671a57d518925472db1d53812d924d76e75c4a03ed274099b138408e73ec3ff6b7143fa27d5b3d4a32c039e605e335bd9a5935a4b1f82aea46822744b51a21d34189210677ec20e6faa1207281ea1a8ea3cb18e258d417d576261639652f148ca0770f1774c90ee3f9bd0d25b300041400bf016cae59
  | 5, 1 => 0xfcaefca7f45baa2eed2f6399e342d60cd86f7c0e
  | 6, 0 => 0xe8983c00e4787230de309330dab94580d8432740d748e0d0d73c20d0cf5651c0cec722c0cdcd02d0cb108e20c4709700b9881450b47177d0ad7b45f0ad148c60ac527fd0ac07dbe09d497a109ac0bac094c141409470dce093e5b760922285c091527db08d94c2408bddadf08b787ed085984950811458407bfe91b07ac8ed60738c7ec0711edb60708496006e819620631e0f206117f45059fb07d059d97bc04a3602a049a9d03048032140388ff28038667110382035702f799b902e9362b0285c347025e9064020decb501dcf71001c523d90114a67a00e18ffe00df2a3b00d37d63009f3420004cd863004061c40031872d002e206c0019acd600138dc9
  | 6, 1 => 0x1bfed5081bef0ad41bc910231b97c0521b611c0f1af86a3e1af3821b1a3353ba19c69dce19a5a3681976bdbc1942a85f18b86f4318b3e2c61883fdc718661f2817e4138417ae7f30174a549017279a0517051cd616ea3d8f16df85bd161a212c15d19e00159ee8f7159aa19515964ca815901192158a9fd0157dfd8d15726657154fa99914d0cf43148b7daa13df0c1313dc672613ce884813c15fe013a88e0a13937101138b70851368dce41310909c12f3f3de12b7eb2812af77ae1270ebd4125b0746123894a811e5166211c0ccc711437de71129a38410bad397108014cc103d472110039dd00ffe07990fbb0b210f8d81130f29f21e0ee808610e94a786
  | 6, 2 => 0x2768787f275b77272745ce7c26e7b8c026e1bb1f26bd365e26b97dfd265a85ea261e7356261a299e26160c4c26022cde25958bb5253ecf0a2532851224f4698e24d9353524ad9973249cf5b52494e6672472c88c2412e99c23ea237b23e99e8c239f2ace23555e492300c4b5224b443b22011dc121c6b28821ac4a9321a0bddd2177c0a02131e23720fec621207281ea2046c4612034c6821fc3bc8b1f9cb45a1f886b331f7f6ae01f7485e71f632fc71f3e88961f09ebfe1ef059da1ed076d31e47c5711e41d7571e1828ce1e07a5031da0bc631d507d4e1d44512f1d1444271cd06a351ca650271c9a859d1c8a1ea11c5cba871c49b73a1c1840e91c0d4257
  | 6, 3 => 0x35137daa34ea262434b8626a34aa5b3c3435fd3c3423713a33fc2a0033a6dee0334bc0db33364c26330b874f32d5fd1832bfdc5b32b483e532591c0c31f2e14e3180b2cf317eeb37315191a230e5842330df868230c23319309f132a303d1dea2f3050752f2d86492f2213152ed9457d2ed612702ed511072e6fca872dfd01792da876722ce94f632c7d4ba42c2120fb2c08ae402bedecce2bcd61122b9e89402b8b11292b1c16632ad13cbe2ac0117a2a542e612a5016142a26894b2a14aa8129d5fbef29c187ee29aed905299690d829297695291eba46290a475528cf997d28baee5e28a32ffc2828a3a6281fff5127f25d8f27a85846276b08ce27697e76
  | 6, 4 => 0x46feafb246dd3825467676554670b3f74666c5a74663afc94601276b45db2c9f45cf5e0d451a14b444f0c47144b6456f4471a4fb4421226a441dc8c94413d51c435a84cb43429cfe433fb3c34331297f4308f78e42e0baa242d9ddb442bfddc542af07b441c2800541af48b64144214b410d329840f15ce940baa6953ff6b7143fe298393fd739c93fa2ff683e56fc4d3dc52d8e3d9d8a8d3cec02c03cdedcf03cb501123c68fa443c269d883bb4bfc33b3b6a323b3a848c3b1638af3b0026e13a805b5c3a43e4a73a10c269399fa6993919de48386a52d738250ba837b303e6370f673536b8402e36846fa935da8bdc35cb2c753599fcb73570367e35536ca8
  | 6, 5 => 0x59aa51fd58fa69e558dc3425587dbce458568aba57adbb0f572726295723080256c431c55648bbe055fb43b855ef62ef55d4b248556d936654a78a3a544b979153e015c053d9aa2753c1794b5322827252f9436852f7386852a2dd4b528c7e12526b8fc9520e2ce9520381eb51e6c88251bfe94e51312a9750e6c980507441b850606b57505e59e05045ebc14fd9e5874fcd29704e9564e64e62d1044e569c0d4e1d6dff4e1b942c4dca4b8e4dbe5e5f4dbb0c024d78d07e4d4068614d3f76764bd960ec4badc3464b5447a44b2372634ac790a74a92fbee4a04f5e749e78b9c494684a74939e88e48dcea3948a4c02b4877e61d4805b68847c2f8f14736590a
  | 6, 6 => 0x6adbf2a86ab0ee876a90a1c26a50815469d2568769a3d752697761306928abc468d7cac468ceb4256890cc946886c39c68259c16681567a367fb6ac267b8a2c867b009ad67079e3066ded18f66b57adc669525df65cd774d65670bb2652523fe650cba4764f166936478da51645420d6640a53dc63997354636a9b24633bb51b62f46beb62e70afd62bcdcf361637e236148d485611577ed60c751f25ff29ef05fe3f6145f7995cd5f1ce5dc5e9eae095e94a5115e4cf2855dbf44ae5db23e4a5d51bd135c2e08f35c243a455c0e740f5bbdb4b15bb7d90f5b945a925b80519a5b39b13e5b2deef75acf7f805acd35625ac615df5ab849d85a3346c959adaa9f
  | 6, 7 => 0x7f9a5f177f89baee7ed38dd67ec3c4557ea9a9677e1891a97dffde9d7d83ff2c7d7c8f7a7d7a888a7d2bd29b7bd9cc0a7bd32c8f7ba025517b9e8fc87ae442ec7ab934cd7a63e6ee7a5bd3c579ede584797cea9c797a3af07963f60d78514a4077e2ddf6778e665e77729d39775527f977548280768179c4761ed840760021687583391f75509e3374d9be0b745e7a51740b734273a663f0736bf9be72c9e94f72766eb67223677971e48e2671a0c465716e06197147dc0e70f5f78770a9f5e07071dfd76f95b7206f22ef616e52ee016e22564d6da5c86c6d94afb06d6104be6d39807e6d380a496cf16fdd6cbdaa216bd42d8c6b87884f6b6c4bec6b293ce3
  | 6, 8 => 0x948130e5944a4e0f9407078d93180d0692c491f792abc02192a0131d9296a3189278aafb92398d89920f345e91d1a3ed91b502ff915d291190d14d2c9062a381900946da8ff22f848f7a05d08f5e77d98efd85208de0e0ca8d10637f8c6b45668c49def18bc1b38f8bb245378b0e76fc8ab97bff8a5582ff8a4c82ac8a1593f98a08d6ac89a7007c898bbd3c89369cea88c18fb888b394e0888d0b4b887adf98885d865d884b3e29883bc226881168fb87e94893876c4c9086d170b286518d62860b7b7785adcfcb85a6d89885a5ba04856c9b2a8525e15484b922568301890e82b4c02682a528238289b27c815d55c581495e12807e356d7fb9702f7fb4e1f1
  | 6, 9 => 0xac38050aabf55d5dabda4a64ab90987dab22c379aaed7368aacdfdbdaa7d02c1aa64dfe6aa51c1b6a97ce242a9753e6ba901707ca7abf4bca73543c4a6edb8afa632843ea5cb305da5a90dcca46ff23aa424b160a423d91aa2a6aa41a288b9faa23a39a7a1205cada0f0668ba0d40122a01d8b8f9f03a5199ef089069ee808c19edd13a99ea9cebd9e9bc4719e9856dd9dc3c8e09d0c8edb9cc57d019c72aa449bff99c99bac9e4e9b64c9269a7a6db09a683dbe9a57f50a9a4afb0a9a347ac09a2b6f9399fd6841997044c39954238898a8dede986aae079716456d966ba10c9606659795fd8f7d95f21fe29527d0b094f3a11794ca94cc948e9fba948560af
  | 6, 10 => 0xd1abe95bd136443cd0767f5dd02c41bfcfb653a1ce664650ce35f3d3ce1eb038cd575fa6cc6974a2cbfcb6d3cbf287bccb97fdd8ca77fd89c961bcddc95fd44fc94200dec89d398fc88c5c7ac808e54cc7d901e9c796336bc68bb845c631bc24c5cef6a8c50ab9e3c43c4d8ec2efd677c2d15401c0544f93c008c811c00424f2bf97e2d0bf08e423befe195abe20901cbe0b19e9bdfa97d6bde0c82ebc8792aebc631729bbee215cbb68e188ba809dc7b97d61e6b80d802db7f3a079b77e2c6fb74fdb61b6cc1c3cb5130541b3ca3ef7b3a7ab73b37aada5b33a8d37b2964f9fb29010bdb24fdb4eb1f4be0eb1afe803af7d7f9dae38576fad3ff38eac7d4ac5
  | 6, 11 => 0xf719ac2ef6dc170ff662313af649e719f38ea784f30da711f25d25c2f1aeaaabf1a7a1b2f16d60a1f127e7a5f11e14c0f060d72bf040be42f03986ffef58df21ed56ca48eb4a39b5eb396557eae2db4fe8fb9b69e851fc05e827a06ae73443e6e6af7155e6630bc8e62d8fbce5ac743ee53d1793e4f6646ae4431e26e2897139e1d071fce1888d50e187488de10c4920e0e05ef6e0d77c0be0bd886be0663b31e05050ebdf841bb3df524759deb51837de18df4add11c83ddc803b6cdbb349d9dba9b4bedb135f69da227eecd9f0072dd9eb0fe2d888d6a2d86411b3d7d72675d717d1f4d70e7dbdd65ace66d44478fcd2ce1e05d27d2179d27b72a1d2121ea4
  | 6, 12 => 0xff79a9d6fedb80c1fe55b1bffd4ba728fd45c2c7fbe0be6dfbcfaa17fac7efc1fab1419ffa99f3e6f7e77301
  | 7, 0 => 0x59fb07d0599f577057ce959056b939d056a1c53055be6bc054d67bb054af8a00545fcc30542b06f050467ce04f6e95504d2443b04d05fc004c01a4104ae54ca04a588ee049a714e04622433045061da0444c1da041010190400a3b803f8e1b103f373ac03e3e6f403d2e19003cb7bdd03c9de9103aef6fe036afead0352a6e8034952da0331864f02f704ec02cabdde02a7ba0a02a3a2f1028dd2e8025afe030247dbf00240a62c023e05d30216303a020e889501f0beef01ed7213016aa824016363380162aaa3012ff42d00fa9a5e00deb69000ab198f0078cc7800771e5f0074ebba006d596d0068568d004cd86300456e2b004186710019228a00042d34
  | 7, 1 => 0xb53859c0b3234670b23cb230b1aacb90ae4364a0ad439c20a9624300a92c1ec0a72c2fc0a67bdb50a6621f00a58f0b00a46e25c0a41875f0a3097630a1ff2e90a0e26cc09cfca1f09be171509b81f4509988a5a098b368d097716e409600a7d094cad2d094b84a709492a79093e5b7608eb404008db7d8608d7ebbc08cb910108bddadf08a65d12089d1ff5089a3c420858a13b08482bdb0840387b083acbf9080b184607fe9f0f07f3aae907e1fb0307d6cb6807c3869007bf4e1307bd359107ba31130792626b07778291074e6b45070f467e06f3eaf606cd07b006c1c35b066fb522064e6255063b8f5e062a40f9062278730602082f05fb125705bd6e06
  | 7, 2 => 0x107d422b106fe249105c68b81052b556104c98b510396f9a102043d6101f080b0fef47630fe6d5b60fe6d20d0f909ad20f891bbc0f7a105d0f6f14630f4cb96d0f407bd20f3c40c50f30fd6a0f27295b0f1ed8830efe18e40efe027c0ee12a780ebc17fc0e8cd03f0e877cb20e5c846e0e58e81d0e34c8980e31fe6c0e2e572c0e0bfe4b0dfe8bc80dfe6f1b0de850d90ddb33250d7339910d718a730d6fd83d0d471e3d0d1f18640d1618340d1544dc0d0123850cf29bb10cee1b5c0cdc797b0cdb6c9a0cd480940cbee0020cb1ac660ca16e540c881d6c0c79c2e70c725b500c4709700c202bae0c079cd50c025a910be16e2d0b7ad9950b7489e10b5749eb
  | 7, 3 => 0x15e82b8515de379315ddf00015d3482515d19e00159eda39155ce7de1557a1ce15355220152f6d7d15247bda14f8c80014e9118a14e266e6148fa237148f8bcf1482ab431480c79d14695b07145d81ad14427248143e137414259625141f1c4e140a814713de880313d1f90413bbe278137bc2471360c551134623491331248713269b4412d358fd12a5dac412a01a74127ee6ac127db4b512783804124e7641124a623f1245033a1243b1601227252c12104cb811ead67411dfc66611de697c11b09f4c1193e878119186b41173aac01144c6af110a8dd71102731f10f5082b10f0bd9810ecd6cf10cec0f810cd8a8e10c5c4d2109f3b3d1095ffe0108acfb7
  | 7, 4 => 0x1c7e6d261c7728c91c71b7fd1c3601ef1bf6e47d1bcc8b521baea90d1b91b3db1b8625fc1b73ece81b65c94b1b4292121b2a07261b20f1991b174e9b1b06a7491aff70ad1ae884901ac3ec721a8bdfce1a63d8951a04109019f451c719e0949919d8479c19c69dce199133611986e71f198070dc1977dbc01959ad04194af92c1918b73d190dbfd31901946618fbe44718fbcddf18eeed7518cd0c3e18c6094f18aa71b218a50d5d189a203e18996b8f18936549188100fe1848cd1c182e6d6717e9b54917c1371d17a1c2931781e04b174e619717409afe1725ca3e170195bc16eba68c16e9f58c16dcdd7c16da8b0f16da44de167a7575167567ce1619a1b4
  | 7, 5 => 0x22f19c5822d8230e22ba1db9229dd40d229130ac226fcffa22684ebc2247d636221ef3172219358a21d0e76321bafd06219bf733219b7a57218ed29821755d8c213b7346211f11e8210fea2a20fc9d7020ebd3b320e7c0ef2067443e2048a54120423af92040cc69203278b7202bac4e20170cbb200e7d35200e6c581fdccb911fd4867e1fc3bc8b1fa6f4711f675d871f5d98951f4db4941f475c2c1f3917361f0fdf741f09ebfe1f0606b71ec8bef21ebbc7fe1ea443601e7d99191e4258fa1e3e87d91e1828ce1e0ca08a1e07a5031e00a9811decb1ab1debf8a11dae6b0f1d78461b1d546f201d1d1f011d0918b01cecd0131ce286491cdf0ec61ca3a627
  | 7, 6 => 0x2a2b09422a1e145229c3557a29c187ee29b4708229ab765e29a4bfd429a033f72995e7fc297a544929648ed52939932f292ab7f02929769528f13c1b28d03ca128bffa3e287b75b5283f6cc8283c533c28346b8d2829036d2800684227523a832734d72226dd7b782695931e2695162b268a74202682d3f5267755f0265f27b92642dcd92630013826022cde25ddcb0025d2ec0d25c0393525b2048c25ad3e7025a8c64c259ad2a5256d6678253c3683252fb5182522201a250325742501c7f524ed3562246f2592246c7075245210eb24398da5239850c2238efec4238b5f97237e3c3f237898392348c48f23350102232bced523192b59230c5eb22308548b
  | 7, 7 => 0x2eeb00c52ed612702ec3112d2ebd4ce32ea09a0c2e559c4f2e2d1e2d2e2832522e20b2922e18ea6e2e0de8cf2e0da4712dfbe7782de23ead2ddc7a292dd847892dd169a02dcfd9aa2da87fd52d9cf0d32d9944ac2d868cec2d73ff3e2d63eef12d5f2fe62d4041092d29400a2d1e96542d0b49e42cfbac752cd51ef12cbcb1e92ca8ecb52c6401352c3779672c348ff52c29db0f2c21155b2beb70762bd5b3522bd164362bcd0f552bc4407a2bb0dd5b2ba5f8902ba1ae2e2b9d690a2b99399e2b8615322b6852182b6357d72b4088852b118e6c2b0de0e42b09af422afd023b2ae3af212ac5bd592abfc48f2aa3910d2a7f648f2a55c45f2a4789132a3e1fc1
  | 7, 8 => 0x3551249034f91e6a34c59fa2348a40793428d4a53426126d3417443e340f78fe340f18aa340569f633f0fb8933d950b233d362fb33ce378933b23be533aa400033a775a9336709503361aa0b3357891433535dd1333b0a0c32ddb8b232cf444232bec7703263f1a832591c0c325705ea3241f896323d382b323498b4320c5f6031ee49c831e59c3531b3fdce317eeb37317254f9315ec17c3158c7c9314b8274313c1ff331317acd310f3a2530f29ab830f1fa2f30df219e30cfd7fa30cdec1b30cc4a7430c7fe0130b2216b30a3df32308fbec8302b40e02ff85f3b2ff821772fe95bfa2fe16f662fab09d32f72e5e62f4773b62f3cb4512f2d86492ef7a126
  | 7, 9 => 0x3b6b38163b4f81cb3b4c38983b2104a63b208b423b1fd4e23b164a263b15833e3ae4a3733adcd5103ad8292a3ac71e6e3ac06ea53a8d34f93a8abfba3a83c1ce3a7076ab3a4896d83a349e183a32207a3a18ef3b3a07bf6739fa2fba39ca8e0239b3fdf3399aa5eb396d8198392cc274392392e23915ed7438ffc05338c64c2738817289387e8d6b38515968383d172f3837d88a383269f13808f66537de581f37c9b75d37b91a3b379b9d483771caa136f5cea436e9324536e652d836c41ce336c404c036c3f23c36a7edc1368a7d89368878b0363276d5362b9e4c362a0836360200df35f55bfe35efcf7b35d690f035d37eb535cd1ca43561233a3556fb82
  | 7, 10 => 0x427f3dec4250692d423c76d741f9884d417d61ea417121794129ed2c41224f00410bf71840f15ce940ee9bd440e42d1340e0674c40d5f838407069ee4055bbee4036faf440289ee64027f92140138c833ffcf2cd3fef30603fe76af33fc6276b3fc55fec3fb3a1b53fa50a9b3f9661bf3f73217a3f6a786f3f392bd53f33211e3f25de723f15e1283f13277f3f0c9cf73f074be33efea1403e92addc3e5ce5b83e4d0e623de099023dd678933dc35ac73da8d08c3da03fc03d8445413d74e3503d3804993cf7e42b3ceebd913cd60bc63c35496b3c30468b3c1d3b543c04abc93c04834f3bc940933bc0a95d3bbbb7113badcfaa3b968f4f3b76700f3b70205c
  | 7, 11 => 0x4861626d481c899b4819b5bd47bd10fa47bb25fa47b039664762ce4447571afd474a2f44471b1415470a968a46ebbb2146eae6c946d4d87d46bb767f46b36328466b203b463bfdfe462e11ee462c6ec64602921e45fad72045c03b4545ae05e4459f39dd4585555345836ce145831352457a24cb456957444532a47e44f3387644e3ef1244d4b94e449deba9449b79c5449aabf7443df4bb4432697b442d0c9c441243a244058aca43ddebf5437e5fba436b4cfb436890fc434abc0b433ab8da433a13f7432a8dd74326ae1d4324154b43211620431acbac4306fd6142fd8bb642d8f5cf42d6c80142d54bc7429a14dd4292cdb9429187f24284ba79428464e5
  | 7, 12 => 0x4f6722a74f61a73e4f43f0bf4f38b5a94f303d294f20bfc74f139a2f4ed83abb4ecac66c4ec810d74ea2011b4e9a04524e8bf47e4e535a014e45a4b34e13a8744e092b724dcf1bd14d7d6e944d78d07e4d4d233b4d053ef04cea75f44cc8c3fb4cb8b9314cb13ad54ca952e54c957a8c4c8f53554c7fd6944c5b08494c542e194c44a7504c00a8bb4bdc38ba4bc426b94b65de274b27b88f4b0de6434b051d7a4ae6c8814ade32af4ac464614ac37faa4ab5b0884a9bae974a9979704a90eda14a6719304a5891404a1018984a007a3a49ce9ba849c17be649808694496843d24928295e48fbc30f48d2752d48c63b1748a7a8c748a231e34896f09648734d5f
  | 7, 13 => 0x57cf48f857c2eefc57a7f8cc57a5970857950f58578c706f575b689f57568e9e574c23055706ee2b56fd314356f28a0356e8e1ab56ce974756b68494561f2a3c56139d45560da68855dce1f555cc577f55ca20615569a47a555d8b4d553b7251552bbfbb54f767db54bb7b7554837ddb547c8259546a7d515410bd1a536e835153370b64532b9fc15328d8785300d65e52fe997b52f772ff52d4266e52b9b94a52b8ab8252b3db1f5294bbf9526ad62c523cbd1251cf8a2351c63c4051bd15a651a5dffe51a30c22517712da517056a7515430d0515216395124d7dc510ca5d250df4a6f508d0af550792ad45075dafa503e78e0501a52ba4fd25adc4fabd147
  | 7, 14 => 0x5fdfb10e5fdd0f1c5fdaad585fc4036b5fbb23555f78c6145f7052ed5f6d00655f47ab185f4185755edc48695edba9865ecca5195eb1997b5e9459855e85f8fe5e7130fc5e35a7955e0366a75dc9b1415dae218a5d5954505d34d6c75c7700f75c7383615c51eb645c2ddd645c05c6275bfeec5e5be6efba5bdefcb95bd66d335ba93e8f5ba7c1f75b8a19ec5b7dc9675b69659c5b5f17965b51a1285b30c2cd5ac476be5a607e2b5a48e5e15a1477c159e0f6ef59d11b5259c61d8359bed01d59b75d9659ac7ea7599e6141596eccec5941bc2258df582258ced45758baf844588c22dd5888d34e587aa6b558568aba58313c8657de3fa157db304057d78549
  | 7, 15 => 0x65e4bb1d65cd774d65ac078865958694658b45786586ce8765670bb26547008a650c070c64f1e03864f1669364df821764c4cea164c2e42364c2422164a40b2a6490aaa164897d496465f4d3645f39e3645a5546644af373642f415164205a706418c9ab640a53dc63f0a5e963dd468063d7dcff63c3e8e663ac7f9563ab40476399bbdd638aeb1f63574fc7635254f862da0e2462a25820629c9561628f488062896dd5627af1d962672bd1622168a76211554862042f4061fb27e661e6d7ca61a5c42f61a2819f6169c10660fd5aa160c95c326093b5346082f537608038b4605a03a2605962e860407c896036ce2d60198e376018255a6011c4cd5fe53edd
  | 7, 16 => 0x6e63c0366e5409c06e51e6666e4b592b6e2e19356e1fbeb46dd2ef006dc879e36da90baa6d7bedcc6d74d1d66d2114bf6d1c11686d1b97e26d0fb58e6ce558ed6cc7d3c86c9760256c943a726c869da06c6ba0186c66527c6c5fe90c6c25b2f66c206ee76bbbd56b6bb1f7ce6b9cef5c6b7015bc6b429f166af352cf6ac9a0146ab6bd5a6a8142ce6a7b77836a5adb146a57cf056a546d766a103cf46a04832b69f0225069e2e22869ab55d66974a61c69617e9a6916de9668df152f68d7cac4682688b4682621246821ac0c6805223f6803342f67fca6a267f5519667ee2dd167c2b4556763f0486748234c66f0acea66d368e966cf1f316692c0936673b088
  | 7, 17 => 0x7631a16b7623810c7620e37375fe47f275dcb03375d68eb37504882b7503dc6d74f11e3274ba5f8974b19ba974b11f9374abde5274a5ca6b748e3c257488fba5744601e7741bfee3740b734273bd1f7573936ad67380660b7367540e7301972272fc393172df369172c9e94f72c0c2b572ad21357261e9ea72526d87724602e87233b342721917a071ebf93471b8d2cb71989d177135686e712dd5657108a72a70d707aa70ccf8c170adf9527093de5c707d16fd706095cf7054edc27038ab69701ec4a27018106c7005f2db6fe202946fe060046fc24adb6f8499ea6f7b992b6f722ffe6f09d26f6ef03f646edd27e56ec29a046ec0af866eb1f70c6e749113
  | 7, 18 => 0x7e062f9c7df57cf57dce01037dc4cfe97dbfb55f7d3136067cf6afd97cc389137cae32587c41fc3b7c29debc7c2515ef7bf08f8c7bc73c6a7b71fbd57b4d7de07b4a59f77b45998c7b3bdf997b19b0817b06728d7add1a5a7abc5f2f7a7ae2607a76dc157a6c13ba7a65120b7a50dbf47a1e2e1f7a0d939e79ced3db79bfbea879a4cdd47996a4847979648e7955f3a6791b4509790d60ca78f1c90678e0c89178cb86e778a0f369789a7c36788a8f37786e905c786d6a2b78589bab7809523877f85e3877bfe0d477a8663977a1986077951ba277729d397760af3e7748ab60773f731c7736f60a772913f37719634576e26ed1765dbea37651f419763c622d
  | 7, 19 => 0x89a31f638954045889399a678915133988c295af88865a6c8828d0eb87f3485887f2e5df87dc6ed887bee35287b3a5458777e522876547198708ca1b86f6dd0086ca281c865ecba78627aa1f860fa9de85a5ba04859fa3a88571a84e84cf32d984797e0784574ada8453feeb844ea7578444f38c842abcc583f4a95683cd025883c8fc1383b2814983933f408367380a8343cc91830b2c2d82d6e121822bf44381f4594281e66deb81c432bd81a75caa81a1c587819f63c38140da6d812e01458126df5680d34e20805a002e8057f4fb802a05ce7ff795f77fe914b87fdd1d2f7fc4d9df7f89baee7ed57e057ecd943a7eaccdf97e9aad4e7e6e33237e0ad022
  | 7, 20 => 0x92e91bd59296a3189274dee19270a533924e605f9247a6e0923917aa921f524f9216033a91d4085891b101dd917baec0913c14c79106957e906b2fa59060c6da9043a0a2900c9d358f9d6f0b8f9c56108f79deab8f73819c8f36734f8eeaad088ecd58a38eb440498e8db6b48e4b540b8e3b05df8e2dc6118e2646ec8e16eba18e16c7318e15dc5b8e0c3f968e0218ce8dc0f7bf8db79a478d910aa38d6d9e278d6b2b518d5245e68d4448e88d43a5668d26178f8d0ffddc8d090a838cafffce8c95abba8c73ae5c8c62db5b8c5bea648c32ef388c29bfa68c2977818bc1fe208ba2763e8b9ad7d08b879f4d8b827acd8b4812458b00a5a78a5c8b148a2f6e6c
  | 7, 21 => 0x9dfe3fb99dc5a3519dbf4fb89cd92fd89cbdad259ca1d0c59c72aa449c6ccea29c3e7a069c1a2bc09befb2af9bc40b5f9babfd9d9b8c0ad19b1573be9af972f99ab527699aab6d839aa438679a782a8b9a78219f9a1ef60e99f661f399dbd36a99ce08a399b8fa8d99b81891999104a398edca5e98d3acd398950cfc983c817b981e5a77976ca1fa974d4aef97418968974170c9972a17f096bcfcd99688a26d9662dc61966117b59659b5c79658e7f495dbd17195a041a1959b3ec1956b209a94fe710a94f4b49f94d8c95294b4c12494950b53948e9fba9471d7a0940d7edb940d088d93e6941093ccc5c29393a6e7937caaa2936f7a9193096b0892fbb26a
  | 7, 22 => 0xab21a343ab10798caa5b7b63aa4b52b2aa4a24ffaa127bb2a9e9a19da9e0fe9ca9cea9f6a9695674a94b5f32a945c227a943a3a2a93cc1d4a8e05925a8a69ab4a81deacba8126261a7fd008aa7e34c58a701a823a6de4315a6d674bca64c28c5a5c1afdaa5903068a53de6f6a4dece94a4c9ee97a494e859a44dd40ea3f0aaaea3dc2220a3a9617ea381cebda36f3048a35176b9a33993dea31338fda2eb95c1a2ea77f6a2ccfec8a2a3b4e3a2837e68a23ee26da1bbcb80a1830816a14c584ea1399de7a0a79483a0a09681a0a04332a09e1027a094a6a1a0866dd0a04a67029fb264b99f92b76e9f7e8ee19f3c85e49f1c86e09e7f53b19e26b1fb9e0ad3f0
  | 7, 23 => 0xb58e8c81b55156ddb53430fcb4ffd9ffb47097f2b45ff7cbb45592e8b449357cb4355b9eb4131b53b3fa0cedb3f3a121b3dc2607b3c6ee4db37edee2b3675dc4b358c020b33a8d37b338592cb336761eb327bf8fb321457fb307631ab2bc4422b28089b0b22fe610b1f7b401b1f69611b1ca32fcb16d6fc6b158f332b13791ebb1370f70b126d56ab120476fb10f9177b0f46c99b0f093c2b0c91081b0921fceb064d1e9b03ee299af72907caf52e2a9af2f440caeff8147aecf3926aec875a2aec07c68ae9f87a7ae852b10ae721bd1ae4b9f71ae3864c7ae2c7c86adee7611ada4eccbada26393ad672ca9ad5c6feead4c55b8ad061b83ac8149cbac009b67
  | 7, 24 => 0xc3e2e3b8c3b6a3b4c3b67ea1c3b2e189c3570ac8c347be81c31596cec2ef8734c2a55059c2598600c229d306c226bba5c21e4f16c2037825c1dbd4e9c1b85fa4c1a620bfc1839c60c0cef37cc0c5440ec0c31cd1c0b1a7b8c09212c2c0814930c0302783c02f132abf36875ebf1f3bdcbf1c2cdcbefef636be6b6b94bde0c82ebd990e79bd8bd2a0bd6f92d9bd082f38bc9696cbbc7023eebc1ce55abc02e451bbd5d0b8bb260436ba629d4cb96860c7b90dae55b8eda769b8ea48bbb8e1b8c5b8be47cbb82792ccb7fdeb0fb7cb50e2b7cb3d4ab7a2b82eb78ecbccb76c9638b764f80cb71249f5b6e1a07fb6b54ba0b69275e5b5f4d05bb5ab4a7bb5917c2d
  | 7, 25 => 0xd6553734d58a9b0bd5842e81d524e6d1d4f28fb9d4e50f83d4def32cd49b89a3d423c9b4d419f27bd3259ac6d30283bfd2b9aa03d2949470d258862fd221a5c5d2121ea4d1eb401fd190f99cd1804fe5d14db994d0fbd29dd0da5350d0bdb525d0a72517cfbda7eecf406a46cf1308c6ced6aa56ceb6099ace392a82ce1a2e55cdefc06fcd28a3efcce16c3fcc3c94e0cc1c1a79cc15fc27cbe74c1ecad2d86ecaca898ccaabf2c8ca626ce8ca489e9aca3a1831c9551f0ec94200dec8ec7e0bc8558852c823da62c7ff0fc3c7c916e0c796d9dcc7641583c69c33e4c5d99924c5bfdc8bc5196b1ec5098f8cc4ce9d8ac4b6deb7c463a19fc461b324c41ee630
  | 7, 26 => 0xe608f765e54d3aeee547fa2ce53a418ee51fd0f1e4e8fa57e4948f72e463bc50e4467c5ae397f9d7e353e0c7e30f2558e2ad4588e2382724e1dc3b19e1958f81e129fe68e0ff3d32e0e984fbe0a9c7ffe08194dae06c5535e01ea986df92093cdf82bcd9df5aeddfde7efb5eddd51a17dda3268bdd8d4a0ddcf23277dcb48f5cdbced117dbc0d8dfdbbfca18db22058edb0777addae1234cdaad77d0da96c40fda7f9c96da4a61e9da10da00d9d6ea3bd98fb1d0d98dc752d95ab1d4d930b8e0d910d429d8762376d85cf7bad8382379d7fee0eed7fc5ea3d7de6fb6d7ccbd19d7b576bfd79e9a4ad72c09ebd6fdbf55d6f513bad6ee2a37d695d9fed6940daf
  | 7, 27 => 0xfa99f3e6fa72a3bafa6a86d7fa0e84eaf9d6f35ef99d2f7af9892691f954db85f9312e6cf87ff0f8f803dd47f8023ca0f7de5314f766629ef73b7d85f69ca93af640d911f614b07af5835670f560ea6cf48303aaf440e55ff334b824f3245b1ff2990d19f2721d64f23c91b1f16d60a1f0d8a410f0aac5e1f09c2883f06868dceff75ef2efd927fbef97aa74ef649a3def25c2baeeaf372cee7f9915ee46d43dedd843f9edbc4146edbb245bed4cb41ced2d45e3ec9eddd7ec6f9cb0ec3e3543eb631b23eafd0895e9ee4b86e9afd376e99b2bbde9929380e976e410e921223ee86c4c30e851fc05e833be92e7870835e7851d07e77c9ba2e7260b1ae6effdda
  | 7, 28 => 0xff6edd65fe75f3e3fe72fc01fe71b0a4fe1bd145fd2f7a4afcc61158fca5a483fbe0be6d
  | 8, 0 => 0x155ce7de1510fcd41503adea14d9425f1424557313f04d2b13965aab1375f10312d358fd127f4a0111b09f4c10877f10107e26f3105ac9cd0fe501130e780b9e0e31fe6c0e0bfe4b0de813b90d6fd83d0d6ee48f0cdcbfac0cca7d730cc883210cad3d7d0c79c2e70bfe43fc0ba3c4df0b5cbab70ae4364a0925262208d58d9a087f1cda087ecc6c0858044207e7ccd707db6f18079f51f4078211fe0759d20f06b4283b05e26ce3057a6665051fd22304f9368d04e220c304c3c98104779a5a0438395404101019036eb76803691b930353fb780336bb82028facb10247e62b01e62ba401e4172801c5a2d10179f97a012ff42d01217c6800d6ba39006a00f3
  | 8, 1 => 0x29cb4ed8298a5f1f29566118293a0d3f287b75b528486f2e27c82ae42748436a270cbdc02685a8aa267ec2f82630013825ad09a324bae966245ea0c3243480492335010222f2cfd922f16de922ba1db921bafd06215a7d2b20fec7bd2020335520170cbb1fbdd2c71f5d98951f5895b51f1129fb1ec8bef21ebbc7fe1d70e6021d10bfce1d0f26af1be3e2341b06a7491afaa2751ac3ec721ab247cd1aad6d551a244d051a1e1dce1a00f796195b830e195ac5ff1937359f191d0a1b19181ea518c764ff1829096c18216d94174e619717019fdc16da8b0f16ab15bb163f051c161d1af316027f2315f39cdd15e7169a15e5177a157f551415722362156b2f3f
  | 8, 2 => 0x4b992bdd4b27b88f4ad6911d4a1ee81249fe200c49ba7415492b5f464819b5bd4724aab547165bf3469df62346025d4e45ab659e45855553454f66e1441ff44043f9de01435caf9d43312ce9427b9ebf41e4e9c041a6d04341600f2241224f003f074be33eff68a83efebc5d3e44b1233d3da9b63d0c2e843cf7e42b3c0b5a8d3aeb3e263a8556583a681662397c1ef6391985a438c886c43808f66537e3d04537abcd0536f5cea4363ea0bf357ec32a34ce2f28344d27063409203233d950b2338e58b7338a8c4632daab08321d41d7316df3dd2fbdc9b62d29bd502cf6ead22ca8ecb52ca0230e2c45fc142aa341192a64c9092a4789132a43c4c42a140a4b
  | 8, 3 => 0x6d8f4ba66cd4179d6c5cacf26bff8a086bf57e186b99920d69933cb869402f006792710b670afc8566f6418b6666fa1f663b4cdc660880e863e97d4d63e3779e631eceea62ce2b1d622a531f6145652b60128e285fcba7575fae67615eb59f145e6360a25dcdce5a5ce8cf6a5bdefcb959e9502659e0d6e959cd143859aa4741598d074b597afee25820fc0757b68b4f5745380456ce974756c458f755d9716d5550c0f25422a64c53505ef052ec8284529a7f2852439cf951ff9bf151bf836a519a985b515430d0513237be5124d7dc509acfff4fbc899c4eba28aa4e0146364df4b7874d73d5954d4fd14e4d3291584d30ec254d18717a4be729fa4bbd0f55
  | 8, 4 => 0x8a83b8f08a314f0088071dbe87ff24d7878a3e07875dfc90868bb62a8662fb7786542f70863862748614157f858589c684574ada83ebb99883cfc13f83b2814983944a5283467d85831f807982e0e51182050837816e372b816b3101806a5614805a002e7ffcd2ad7f139c577f0203f57ee88a457eca04fe7e6092157d4736d57d25e6bd7c2515ef7b70822a7b422a8c7b3582247ae7160d7a2c46b979b99f8c79b4b5e67986d28e77791276766a28ed75b26d7a7556c2a674ba5f89741bfee373f7c4c9725ec27972274a8c71f11586718140077128061370ad54ce701a72f47008ae0f6fd137b76f0a91e26edd27e56ec29a046e77b9fd6e51e6666dc9574c
  | 8, 5 => 0xb1f9aa30b1b125d8b10f9177ae678cd0ae29c769ad523e53ad4c55b8ad3b9333ad061b83ac78f873a9cbd429a85d0da1a70491b7a655a643a4ffe906a3443e13a33532b4a2baaa65a2b93b3ba2577732a194dc72a0d4ae6ca09a3470a09204afa08fa2eb9eaafaf39dd7bb019d79396c9c34116f9a5356d49a3a991f99f6b1b599ac9e579954de4698fdd2c6980b843197bbc60f9691d7889662dc61962fb24494388398942378e492fbb26a925d38439233e44891b101dd9145db07911c05a69060c6da8ff8e6528faee46f8f084f948eefecf48ed2acfe8e2dc6118e0218ce8dcd670d8d93f40c8d4448e88d0ffddc8d0acc4d8c6510fe8c4d631c8b9af312
  | 8, 6 => 0xd704e92ad6f17c4bd6e7a934d6553734d4e50f83d49b89a3d481bb55d456d064d4247024d3259ac6d1202538d06bf7f4d04eb7fecf873cf3cf42ac47ceeffb72ce710784ce5802ebce2d60b2cdefc06fcd28a3efccdeb539ccde6d14cc92a2bbcc66092fcc576bd1cc3c94e0cbf7ef16c9313d8dc85731aac81a3cacc7f97891c75e9bc7c6b8cd23c5b391a7c39c4f31c2e0e9d6c1dbd4e9c1492106c12f2195bf8a7398bf2b61c9be82f696bde62b99bd6f92d9bc0ee3d7bbff4f8abb920fedba27c788b96860c7b8be47cbb8b3c364b8a857b9b893b6e5b82792ccb7de0986b6e696feb55abffeb3801646b37edee2b36216c8b29a5c2eb27d1c38b2511d4c
  | 8, 7 => 0xff9a0727feae7526fdeee025fdc4f7fdfa1244b6f87ff0f8f81160b4f785d0d7f766629ef73e782af5b45176f3cd93e8f184d398ef8795a5ee9cd90bee7f9915ed961becebceac3ceb631b23eabab195ea799dfaea4a1355e92a5759e924f7ace698f3c7e395eec5e369d59be237fda9e1ee937ae1051651e0e7d65be07970d3e073db88e0163a23e00bf631df042a6cdcfcfd8fdb606316da2cf3f2d9e07f9dd717d1f4
  | 9, 0 => 0xdaef8eb2d717d1f4cd1a0691c8bc1351b313b80c90717f2f8dcd670d60d528e860128e28569c0c2d4b992bdd41e4e9c03f074be3344d27062a4cf9df2748436a23b408a9202033551a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e41728
  | 10, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf000f000f000f00000f000f000f000f0000f0f00000f0f00000f0f00000f0ff000f000f000f000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f00000000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0000000f000000e000e000e000e000e000e000e000e008080808080808080808080808080808f0f0f0f0f0f0f0f0000000000000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f005050505050505050505050505050505c0c0c0c0c0c0c0c0303030303030303
  | 0, 2 => 0xe000e000e000e000f000f000f000f00f0f0f0f000000000c0c0c0c000000009090909090909090909090909090909c030c030c030c030c030c030c030c0300000000f0f0f0f000000000f0f0f0f7070606070706060707060607070606f0f0f0f0f0f00000f0f0f0f0f0f0000a0a0a0a0a0a0a0a0a0a0a0a00000000
  | 0, 3 => 0x6060606060606060606060606060606f0f0f0f0f0f0f0f0f0f0f0f00000000c080c080c080c080c080c080c080c08a050a050a050a050a050a050a050a05a0a0a0a0a0a0a0a05050505050505055050505050505050a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f0000000000000000f0f0f0f0f0f0f0f
  | 0, 4 => 0x90909090909090908080808080808083030303030303030303030303030303f000a000f000a000f000a000f000a003070307030703070307030703070307f000e000f000e000f0000000f000000f0f00000f0f00000f0f000f0f0f000ff000e000f000e000f000e000f000e00a0a0a0a0a0a0a0a0808080808080808
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f000e000f000e000f000a000f000a00a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b30c030c030c030c030c030c030c030c3030303030303030c0c0c0c0c0c0c0cf0f0f0f0e000e000f0f0f0f0000000050a050a050a050a050a050a050a050a00f000f000f000f0f000f000f000f00
  | 0, 6 => 0xf0f0e000f0f0e000f0f00000f0f00007070707070707070707070707070707c0c0c0c0c0c0c0c08080808080808089080908090809080908090809080908f0f0c0c0f0f0c0c0000000000000000a0a0a0a0a0a0a0a0b0b0b0b0b0b0b0bf000f000f000e000f000f000f000e00f0f0f0f0f000f000f0f00000f000000
  | 0, 7 => 0xf0f0f0f0f0f0e0e0000000000000000f0f0f0f0f0f0a0a000000000000000080809090808090908080909080809098080808090909090808080809090909f0f0f0f0f0f0f0f0f0f00000f0f0000f0f00000f0f00000f0a00000f0a0000a000a000a000a000a000a000a000a00f0f0f0f000000000f0f0f0f05050505
  | 0, 8 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0a0a0f0f0a0a0f0f00000f0f0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0ae0e0e0e0e0e0e0e0e000e000e000e0000f010f000f010f000f010f000f010fe080e080e080e080808080808080808
  | 0, 9 => 0x3000300030003000300030003000300a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0000000000000000a0a0a0a0a0a0a0ac080c080c080c080c0c0c0c0c0c0c0c0000000000000000707070707070707c0c0c0c0c0c0c0c000000000000000000f000f000f000f000f0000000f0000a080a080a080a080a080a080a080a08
  | 0, 10 => 0x3030303030303030000000000000000f000f000f000f000f000c000f000c00a0a0a0a0a0a0a0a0a0a08080a0a08080000000000000000303030303030303f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f000000000a0a0a0a00000000f0f0f0f000000000f0f0f0f03030303f030f030f030f030f030f030f030f03
  | 0, 11 => 0x2020202020202020202020202020202f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cc000c000c000c000c000c000c000c00a0a0a0a0a0a0a0a0a080a080a080a08c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0df0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c0c0c0c0c0c0c0000a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f
  | 0, 12 => 0xf0f00000f0f00000f0f00000f000000c0c0c0c0c0c0c0c0c0c0c0c0c000c000000000000000000505050505050505e0e0e0e0e0e0e0e0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a3030303030203020303030303020302a0a0a0a0a0a0a0a0000000000000000b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
  | 0, 13 => 0xc0c0c080c0c0c080c0c0c080c0c0c08f0f0a000f0f0a000f0f00000f0f0000f080f080f080f080f080f080f080f080000f0f00000f0f00000f0a00000f0a10f010f010f010f010f010f010f010fc0c0c0c0c080c080c0c0c0c0c080c08a0a0a0a0a000a000a0a0a0a0a000a00c0c08080c0c08080c0c08080c0c0808
  | 0, 14 => 0x30f030f030f030f030f030f030f030fc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fa0a0a0a0a0a0a0a0a0a0a0a0b0b0b0bc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0ff000c000f000c000f000c000f000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0000f000f000f000f000f000a000f000a005050505050505050707070707070707
  | 0, 15 => 0x5040504050405040504050405040504a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0fe0e0e0e0e0e0e0e0f0f0f0f0f0f0f0ff000f000f000f000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000f000f000f000f00f000f000f000f000000000000000000007070000070700000f0f00000f0ff0f0f0f000000000f0f0f0f0f0f0f0f
  | 1, 0 => 0xf0f0f0f000000000a0a0a0ae0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c0d0d0d0d0d0d0d0d30203020302030203020302030203020000000050505050000000005050505000000000000000000f000f000f000ff0f0f0f0f000f0000000000000000000000101000001010000010100000101
  | 1, 1 => 0xf000f000f0000000f000f000f000000c0c0c0c0c0c0c0c0c080c080c080c08f0f0f0f0c0c0c0c0000000000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0030003000300030003000300030003f0f0f0f000000000f0f0a0a000000001010101010101010101010101010101f000f000f000f000000000000000000
  | 1, 2 => 0xf0f00000f0f00000f0c00000f0c0000f0f0f0f0f0f0f0f0808080808080808c0c0c0c0c0c0c0c0c0c08080c0c08085070507050705070507050705070507f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ca080a080a080a080a080a080a000a005050505050505050505050500000000f0f00080f0f00080f0f00080f0f0008
  | 1, 3 => 0xc0c0c0c0c0c0c0ca0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00a000a000a000a000a000a000a000af0f0f000f0f0f000000000000000000a0a0a0a0a0a0a0a0a000a000a000a00f0f0f0f0f0f0f0f0303030303030303f0f0f0f0f0f0f0c0000000000000000c080c080c080c080808080808080808
  | 1, 4 => 0x5000500050005000500050005000500f000f000f000f000f000f000f00000000f000f000f000f000f000c000f000c303030303030303030303030f0f0f0ff000f000f000f000f000f0f0f000f0ff0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c5050505050505050505050505000500f0f0f0f000000000808080800000000
  | 1, 5 => 0xc0d0c0d0c0d0c0d0d0d0d0d0d0d0d0df0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a1010101010101010f0f0f0f0f0f0f0ff000f000f000f000f000f030f000f03f080f080f080f08000000000000000050505040505050405050504050505040000000000000000f000f000f000f00f050f050f050f050f050f050f050f05
  | 1, 6 => 0xf0f0f0f0c000c000f0f0f0f00000000f0f0f0f0f000f000f0f0f0f0f000000f0f08080f0f08080f0f00000f0f0000f080c080f080c080f080c080f080c0800000000f0f0f0f000000000f0c0f0cf0f0f0f000000000e0e0e0e00000000a0a0a0a0a0a0a0a0a0a0a0a08080808f0f0f0f010101010f0f0f0f01010101
  | 1, 7 => 0x5050505050505050404040404040404c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0050005000500050005000500050005f0f0a0a0f0f0a0a080808080808080800f000f000f000f0f0f0f0f0f0f0f0ff0f0f0f000000000f0c0f0c000000003030303030303030303030303030000a0a0a0a0a0a0a0a0a0a0a0a0a000a00
  | 1, 8 => 0x50505050505050500000000000000000000f0f00000f0f00000f0000000f00f0f0f0f0a000a000f0f0f0f00000000f0f0f0f0f000f000f0f0f0f00000000f000f000e000e000f000f000e000e00f0f0f0f050505050f0f0f0f0505050550f050f050f050f050f050f050f050f0000000000003030303030303030303
  | 1, 9 => 0x3030303030303030303020203030202e0c0e0c0e0c0e0c0000000000000000a0a0a0a0a0a0a0a0a0a0b0b0a0a0b0be0c0e0c0e0c0e0c0a000a000a000a003030303030303030f0f0f0f0f0f0f0ff0f0f0f0e0e0e0e0000000000000000f010f010f010f010f000f000f000f00f0f0f0f0f0f0f0f0505050505050505
  | 1, 10 => 0xa0a0a0b0a0a0a0b0a0a0a0b0a0a0a0bf0f00000f0f00000f0f0f0f0f0f0f0fa080a080a080a080808080808080808f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f040004000f0f0f0f0400040000c000c000c000c000c000c000c000cf0c0a080f0c0a080f0c0a080f0c0a08
  | 1, 11 => 0xf0f0f0f0c0c0c0c0f0f0f0f00000000f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a00000000f0f0f0f000000000c0c0c0cd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d4040404040404040404040404040404e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00f000f000f000f000f000f000f0000f0f00000f0f00000f0f00000f0f000f
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0cf000f000f000f000c000c000c000c00f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0ef0f0f0f0c000c000f0f0f0f0c000c00f080f080f080f080f000f000f000f00f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f0f000f0f0f000f0f00000f0f00003030303030303030202020202020202
  | 1, 13 => 0xc0c0c0c0c0d0c0d0c0c0c0c0c0d0c0dd0d0d0d0d0d0c0c0d0d0d0d0d0d0c0cf0f0f0f000000000f0f0c0c00000000d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0ce0a0e0a0e0a0e0a0000000000000000f0f0c0c0f0f0c0c0f0f00000f0f0000e0e0e0e0e000e000e0e0e0e0e000e003030303030303030707070707070707
  | 1, 14 => 0xf0f08080f0f08080f0f08080f0f0808000000000000f0f0000000000000f0ff0f0f0f0f0f0f000f000f000f000f00f0f0f0f000000000f0a0f0a00000000a0a0a0a0a080a080a0a0a0a0a080a08f0c0f0c0f0c0f0c000000000000000000f000f000f000f000f0f0f000f0f0ff000f000f000f000f000f000f000f0f
  | 1, 15 => 0xf0f05050f0f05050f0f05050f0f0505f0f0f0f000000000f0f0f0f00050005f0f0f0f0e0e0e0e0f0f0f0f00000000f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0ab0b0b0b0b0b0b0b0b0b0b0b0b0b0b0bf0f0f0f0a0a0a0a0000000000000000c080c080c080c080c0808080c0808081050105010501050505050505050505
  | 2, 0 => 0xf040f040f040f040f040f040f040f040000f0f00000f0f00000f0f00000f001050105010501050105010501050105e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0cc0d0c0d0c0d0c0d0c0c0c0c0c0c0c0cf0f0e0e0f0f0e0e0f0f0a0a0f0f0a0af0f000f0f0f000f0f0000000f000000a0a0a0a0a0a0a0a0a0a00000a0a0000
  | 2, 1 => 0xa0a0a080a0a0a080a0a0a080a0a0a08e000e000e000e000c000c000c000c00c0c0c0c0c0c0c0c0c0c0c0c0c0f0c0f00000000000000f000f000f000f000f00005050000050500000505000005055050505050505050f0f0f0f0f0f0f0ff0f0f0f0f0f0e0e0f0f0f0f0f0f0e0e00000000f0f0f0f000000000e0e0e0e
  | 2, 2 => 0xf0f0f0f0e000e000f0f0f0f0e000e000000000010101010000000001010101f0000000f0000000f000f000f000f00c0c0c0c0c0c0c0c0c0d0c0d0c0d0c0d00000000000000000000f0f00000f0ff0f0f0f0f0f0c0c0000000000000000e080e080e080e080e080e080e080e08f0f00000f0f00000f0f00030f0f0003
  | 2, 3 => 0xf0f0e000f0f0e000f0f0e000f0f0e000000000000f000f00000000000f000f007000700070007000f000f000f000ff0f0e0e0f0f0e0e0f0f00000f0f0000000000000000000000000000f0f0f0ff0f0f0f0f0f0f0f0202020202020202e0e0e0e0e0e0e0e0e0e00000e0e0000f0f0f0f080808080f0f0f0f00000000
  | 2, 4 => 0xf000f0f0f0f0f0f0f0f0ff0f0f0f000000000f0f0f0f07070707f0f0f0f050505050a0a0a0a00000000f0a0e0a0f0a0e0a0f0a0e0a0f0a0e0af0f0f0f000000000f0f0f0f000003035050505050505050505050504040404f0f01010f0f01010f0f01010f0f010100000000f0f0f0f000000000f0f0a0a
  | 2, 5 => 0xf0f0f0f0f0f0f000000000000000000f0f0f0f0f0f08080f0f0f0f0000000000700070007000700070007000700075040504050405040404040404040404f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0af0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c30302020303020203030202030302021010101010101010505050505050505
  | 2, 6 => 0x505000005050f0f0f0f0f0f0f0f50505050505000005050505050500003030303030303030302030203020302f0f0f0f0f0f0f000f0f00000f0f0000505050505050505050505050f0f0f0fe0c0e0c0e0c0e0c0c0c0c0c0c0c0c0ce0e0e0e0e0e0e0e0e0e0e0e0000000000f000e000f000e000f000e000f000e
  | 2, 7 => 0xf000f000f0000000f000f000f00001010101010101010000000000000000e0e0e0e0e0e0e0e0808080808080808f0f0f080f0f0f080f000f000f000f000000303000003030000030300000303c0c0c0c0c0c0c0c0c0c00000c0c0000f0f0f0f000000000f0f0f0f0101010100000000f0f0f0f0000000008080808
  | 2, 8 => 0xf0f08080f0f08080000000000000000e000e000e000e000000000000000000e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff000f010f000f010f000f010f000f011000100010001000100010001000100e0e0e000e0e0e000e0e0e000e0e0e00f0f0e0e0f0f0e0e0000000000000000f0f000f0f0f000f0f0f000f0f0f000f
  | 2, 9 => 0xf0c0f0c0f0c0f0c0f0f0f0f0f0f0f0ff000f000f000f000a000a000a000a00f0f0f0f0f0f0f0a0f0f0f0f0f0f0f0af0f0f0f0f0a0f0a0f0f0f0f00000000000000f0000000f0000000f0000000ff0f0c000f0f0c000f0f0c000f0f0c00f0f00000f0f00000f0f00000f0f0f0ff080f080f080f080808080808080808
  | 2, 10 => 0xf0c0f0c0f0c0f0c0f000f000f000f00a000a000a000a000a0a0a0a0a0a0a0af0a0f0a0f0a0f0a0a0a0a0a0a0a0a0af0c0f0c0f0c0f0c0c0c0c0c0c0c0c0cf0f0f000f0f0f000f0f0f000f0f0f00f0a0f0a0f0a0f0a0f000f000f000f00f0f0f0f0f0f0f0f0300030003000300c0c0c0c0c0c0c0c0c000c000c000c00
  | 2, 11 => 0xf0c0f0c0f0c0f0cf0f0f0f0f0f0f0f0500050005000500e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0af0f0f0c0f0f0f0c0f0f0f0c0f0f0f0cf0f0c0c0f0f0c0c0f000c000f000c00c0c0c0c0c0c0c0c000c000c000c000cf0f0f0f080808080f0f0f0f08080808f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a
  | 2, 12 => 0x30303030303030303030000030300008080808080808080000000000000000f0f03030f0f03030000000000000000f0a0f0a0f0a0f0a0000000000000000f030f030f030f030000000000000000f000f000f000f000f000f0000000000e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c
  | 2, 13 => 0xa000a000a000a00f0f0f0f0a0a0a0a0f0f0f0f00000000f0f0f0f000f000f0f0f0f0f000f000ff0f0f0f0f0f0a0a0f0f0f0f00000000f0f0c0c0f0f0c0c0f0f0c0c00000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0ca0a0a0a0a0a0a0a0e0e0e0e0e0e0e0ef0f0f0f0e0a0e0a0f0f0f0f0e0a0e0a
  | 2, 14 => 0xf0f0f0f0f0f0f0f0a0a0a0a08080808f0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f000f0f0f000f000000000000000000f000c000f000c000f000c000f000cc0c0c0c000000000c0c0c0c0c0c0c0c8080808080808080c0c0c0c0c0c0c0cf0f03030f0f03030f0f03030f0f0303f0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a
  | 2, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0ca000a000a000a000000000000000000f0f0f0f0f0f0f0f0f000c000f000c00f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0cf0f00000f0f000f0f0f00000f0f000ff0e0f0e0f0e0f0e0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f000f0f0f00
  | 3, 0 => 0xf0f0f0f040404040f0f0f0f04040404f0f0f0f000f000f0f0f0f0f00000000a0a08080a0a08080a0a08080a0a0808f0f0f0f0f0f0f0f0a000a000a000a00f0c0f0c0f0c0f000f0c0f0c0f0c0f00f010f010f010f010f010f010f010f01d000d000d000d000d000d000d000d00000000000000000030f030f030f030f
  | 3, 1 => 0xf0a0f0a0e0a0e0a0f0a0f0a0e0a0e0af0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f5050404050504040505040405050404f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0af0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0f0f0f0f000a000f0f0f0f0f000a00f030f030f030f030f000f000f000f00f0f02020f0f02020f0f02020f0f0202
  | 3, 2 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0000f0f0f0f0a000a000f0f0f0f0a000a00c000c000c000c000f0f0f0f0f0f0f0ff0f0a0a0f0f08080f0f0a0a0f0f0808f000f000f000f000f0a0f0a0f0a0f0af0f0f0f030303030f0f0f0f03030303f0f0f0f0f0f0f000f0f0f0f00000000c0c0c0c0c000c000c0c0c0c0c000c00
  | 3, 3 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0af0f0f0f0f0f0f000f0f0f0f0f0f0f0000300030003000303030303030303030030003000300030f0f0f0f0f0f0f0f00000000000000f000000000000000ff0a0f0a0f0a0f0a0e0a0e0a0e0a0e0a3030303030303030303030300000000e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c
  | 3, 4 => 0xf0f0f0f030303030000000000000000a0a000a0a0a000a0a0a000a0a0a000ac0c0c0c080808080c0c0c0c08080808f0f00000f0f00000f0f0a0a0f0f0a0af0f0f0f0f0f0f0f00000000000f000ff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0af0f0f0f0f0f0c0c0f0f0f0f0f0f0000f0f0f0f0f0f0f0f0f0f0f0a0f0f0f0a
  | 3, 5 => 0xf0f0f0f0f0c0f0c0f000f000f000f00b0b0b0b0b0b0b0b0000000000000000f0f0f0f000000000f0f0f0f0f000f003030303030003000303030303000300f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cf0f0f0f000300030f0f0f0f00030003f0f000a0f0f000a0f0f000a0f0f000af0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f
  | 3, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0000f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0fc0c0c000c0c0c000c0c0c000c0c0c000000000000000000000000005050505f000f000f000f000f050f050f050f05e0a0e0a0e0a0e0a0a0a0a0a0a0a0a0af0f0a080f0f0a080f0f0a080f0f0a08c0f0c0f0c0f0c0f0000000000000000
  | 3, 7 => 0x3030303030303030300030003000300f0f00030f0f00030f0f00030f0f0003f0c0f0c0f0c0f0c0f0c0f0c0f000f00f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f2020202020202020000000000000000f0c0f0c0f0c0f0c0f080f080f080f08f0f0f0f0f0f0f0f0a080a080a080a08f0f0f0f000a000a0f0f0f0f000a000a
  | 3, 8 => 0xf0f04040f0f04040f0f04040f0f0404f0f0a0a0f0f0a0a0f0f08080f0f0808f000f00000000000f000f000f000f00f0f0f0f0f0f0f0f0e0a0e0a0e0a0e0af0f0f0f0f0f0f0f0c000c000c000c0000f000f000a000a000f000f000a000a0000000030303030000000003030303f0f0f0f0f0f0f0f0f000f000a000a00
  | 3, 9 => 0xa000a000a000a000f000f000f000f00f0f0a000f0f0a000f0f0a000f0f0a00f0f00000f0f00000f0f0f000f0f0f0000f000f000f000f000c000c000c000cf0f0f0f0f0f0f0f0c0c08080c0c08082000200020002000200020002000200f0f0f0f050005000f0f0f0f05000500f0f0a0a0f0f0a000f0f0a0a0f0f0a00
  | 3, 10 => 0x3000300030003e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c00f000f000f000f000f000f00000000f0f0f0f0f0f0f0f0f0f0f0f0a000a000000000000000000f0f0f0f0f000f000000000000000000f0f0f000f0f0f005050500050505000505050005050500f0003000f0003000f0003000f000300
  | 3, 11 => 0xf0f0c0c0f0f0c0c0a0a08080a0a0808f0f0f0f030003000f0f0f0f03000300c0c0c0c000c000c0c0c0c0c000c000cf0f0f0f0f000f000f0f0f0f0c000c00f0f0f0a0f0f0f0a0f0f00000f0f0000a0a0a0a0a0a0a0a0202020202020202f0c0f0c0f0c0f0c0f0c0f000f0c0f0000000000000000000000000000f000f
  | 3, 12 => 0xf000f000f000f000f000f000f0f0f0fa0a0a000a0a0a000a0a0a000a0a0a000000303000003030000000000000000e0e0e0e0e0e0a0a0e0e0e0e0e0e0a0af0f0f0f0f0f0f0f0f000f000f000000f0f00000f0f00000f0f05050f0f0505e0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0000000000000000f0f0a0a0f0f0a0a
  | 3, 13 => 0xf0f0f0f0f000f000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0003000300030003c0c0c0c0c0c0c0c0f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f000c000c000c000cf0f0f0a0f0f0f0a0f000f000f000f00a0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a080808080a0a0a0a08080808f0f0f0f000f000f0000000000000000
  | 3, 14 => 0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ef0c0f080f0c0f080f0c0f080f0c0f08f0f000f0f0f000f0f0f00000f0f0000f0f0f0f0f0f00000f0f0f0f0f0f0f0ff000f000c000c000f000f000c000c000000005000000050000000500000005f0f0f0e0f0f0f0e0f0f0f0e0f0f0f0ef050f050f050f050000000000000000
  | 3, 15 => 0xb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0ae0e0e0e0e0c0e0c0e0e0e0e0e0c0e0c3000300030003000000000000000000f0f0a0a0f0f0a0a0f0f0a000f0f0a00f0f0f000f0f0f000f0f0f0f0f0f0f0f00e000e000e000e000e000e000e000e5050505050005000505050505000500f0a0f0a0f0a0f0a0f0a00000f0a0000
  | 4, 0 => 0xe0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0800080008000800f0f0f0f0f0f0a0a0f0f00000f0f0000c0c0c0c0c0c00000c0c0c0c0c0c00008080808080808080f0f0f0f0f0f0f0f0000000000000000f0f0f0f0a0a0a0aa0a0b0b0a0a0b0b0a0a0b0b0a0a0b0bf0f0f0f0f0c0f0c0f0f0f0f0c0c0c0c
  | 4, 1 => 0xa0a0a0a0a0f0a0f0a0a0a0a0a0f0a0fc0c0c0c0c0c0c0c0e0e0e0e0e0e0e0ee0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c00000000003000300000000000300035050505040404040505050504040404f0f0f0c0f0f0f0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0a000f0f0f0f0f0f0a00e0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a
  | 4, 2 => 0x30f030f030f030f0000000000000000800080008000800080008000800080000003030000030300000f0f00000f0fc0c0c0c040404040c0c0c0c0404040480a080a080a080a080a080a080a080a000000f0000000f0000000000000000f0f0f0f0f0a0f0a0000000000000000f0f0f0f000000000f0f0f0f000f000f
  | 4, 3 => 0xa0a00000a0a00000a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f08080808a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0af0a0f0a0f080f080f0a0f0a0f080f08f000f000f000f000500050005000500f0f0c0c0f0f0c0c0f0f0c0c0f0f0000f000f000f000f000f0c0f0c0f0c0f0c00a000a000a000a0000000000000000
  | 4, 4 => 0xf0f03030f0f03030f0f00000f0f0000f0c0f0c0f0c0f0c0f0c0f0c000000000000000000000000000000f0000000ff0f0f0f000000000f0f0f0f0c0c0c0ca0f0a0f0a0f0a0f0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000f0ff0f0f0f0f0f0f0f0000030300000303f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f
  | 4, 5 => 0x5000500050005000f000f000f000ff0e0f0e0f0e0f0e0f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f0f0e0f0e0f0e0f0e0010001000100010001000100010001f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0000000000000000808080808080808f0f0f0f0f0a0f0a0f0f0f0f0f000f00f000f050f000f050f000f050f000f05
  | 4, 6 => 0xf0f05000f0f05000f0f05000f0f0500f0f0f0f0f0f0f0f04040404040404040000303000003030f0f0f0f0f0f0f0fc0c04040c0c04040c0c04040c0c0404f0f0f0f0f0f0f000f0f0f0f0f0f0000f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0af0f0f0f0f080f080f0f0f0f0f080f080000707000007070000070700000707
  | 4, 7 => 0x5050505050505050500050005000500f0f0f0f0f0f0f0f0f0f0c000f0f0c000000000000f000f000000000f0f0f0ff0f0f0a0f0f0f0a0f0f0a0a0f0f0a0ac0c0c0c0c0c0c0c0c0f0c0f0c0f0c0ff0f0f0f0f0f0f0f0e000e000e000e00f0f0f0f0e0e0e0e0a0a0a0a0a0a0a0af0f0f0c0f0f0f0c0000000000000000
  | 4, 8 => 0xf0f0f0f0e0e0e0e0f0f0f0f0c0c0c0cf0f0f0f000005050f0f0f0f00000505f0f0f0f0f0f0f0f0c0c0c0c0c000c00f0f0f0a0f0f0f0a0f0f0f000f0f0f00f0f0a0a0f000a000f0f0a0a0f000a000000000000000000000000000000f0f0030003000300030000000000000000f0f0f0f030303030f0f0f0f00000000
  | 4, 9 => 0xc0c0c0c0c0c0c0c0c0c0f0f0c0c0f0ff0a0f0a0f0a0a0a0f0a0f0a0f0a0a0af0f0f0f0f0f0f0f0f080f080f080f08c0c0c0c0c0c0c0c0c0c0c0c08080808f0f0f0f0f0f0f0f0f0f08080f0f080800000000303030300000000000000007070707070707070000000000000000d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c
  | 4, 10 => 0xf0c0f0c0f0c0f0c0a080a080a080a080000000000003030000000000000303f0e0f0e0f0e0f0e0000000000000000c040c040c040c040c040c040c040c040080008000800080008000800080008f0f0f0f0f0f0f0f0101010101010101f0f0f0f0f0f0f0f0a0a0a000a0a0a00f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a
  | 4, 11 => 0xf0e0f0e0f0e0f0e0e0e0e0e0e0e0e0ef0f0f0f0f000f000c0c0c0c0c000c00f0e0f0e0f0e0f0e0f000f000f000f0000000000000000000000505000005050000000000000000f0f0f0f0f0f0000f000f00030003000f000f0003000300f0f0f0f0f0f08080f0f0f0f0f0f0808f0f0f0f050505050f0f0f0f00000000
  | 4, 12 => 0xf0f0000000000000000f0f0f0f0f0e0f0e0f0f0f0f0f0e0f0e0000000000000000101010101010101f0f0f080f0f0f080f0f0f080f0f0f080000000000f000f0000000000000000f000f000a000a000f000f000a000a00f0f0f0f0f0f0f0f0f0f0e0e0f0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x78030180100140702c1d0700c50600702c0a05540702c0606c19501c0b0181a06540702c140040c50600702c1703540b0281600408501c0a0540403140b0500104c0c501c0b0281203141100c060400c502c0a0081000140703c0e0340c501c0b0280902140701801014045
  | 5, 0, 1 => 0x1c0b074290314070181c0100c501c0b0a00109940702c0a09c0c501c0b004260154070280102004501c0b0942403140702c230340c501c220180101540b0840d04c0c501c0b0280606d41801c0b0281f501c0b0500903140702c0a08008502c0a0181b04d4070281f0100c5
  | 5, 0, 2 => 0x1c0b0180101540702c0a0d00c501c0b0541903140b0180101413502c0a058200cd40703c0600405501c0b0283202140702c310340c50600702c250754110c02f01801501c0b0b80d03140702c140b40c501c0b0242c03140702c0a0ac0950600702c0607142a02c0a0340c5
  | 5, 0, 3 => 0x1c0b0283d03140702c0a0f00c50600702c210354070280606804501c0b0281503140702c1f0640c50600702c060a543b0280200400501c0b05c0d0314070e81d0e40c502c0a0541303143802c0a0181b501c370280d03140702c210d80c501c0b0281a0d540b0a006004135
  | 5, 0, 4 => 0xb0941d04c0c501c0b0344103140702c0a1000c501c0b0280d0fd40702c0a0d43e5
  | 6, 0, 0 => 0xb00c01098130318000600702c0a13001600022028060041303180002c0a008010300060001801c0b0281d0e580001c0b0280112c4a60000b01801124130318000600702c061201960000701820064040318000600702c0a0402660000702c0a0183203180001c471180a0340c6000180440b0280604180001c0b028450d44460000710c0b0d41903180001c0b028420340c6
  | 6, 0, 1 => 0x702c5e1745c03180001c0b16c010640c6000070285a080041298000000702c250740c50000702c590041903180001c0b028480d40c60000702c0a0185803180001c0b028200305760000702c0a0082003180001c0b158061540c600007028011500412980014c0703c010980c60000a004520d4040318001440b028060c80c6000071400113c040318001380702806134046
  | 6, 0, 2 => 0x710c0b1b45d03180001c0a018011b00c60000702c0a0346b03180001c0b0286a1a40c60001801c0b0080106580001c0b084680040c60001801c0b0281d00580001c67028660040c60000b02806148651858000600702c0a0346460001802c0a018160058000600718c060e40460000702c0a004620318000280f0042604c0c60000a018451480418580001c0b0286017c0c6
  | 6, 0, 3 => 0x702c0a1c82603180001c3a028010980c60000702c0a0180106d80001c0b1c4010d40c60001802c0a004520d580001c0b18c5a0e44a60000702c061c0190318000600702c500044f6000071b4060e40403180001c0b1bc010640c60440702c0a0340c191c0001c22028060040c60000a018480101303180001c0b0286a0240c60001801c6e028060058000600702c06080196
  | 6, 0, 4 => 0x702c060247b1e980001c0a018011e40c60000702c710184518580001c0b00c590040c60000702c0a018651118001e00b028020040c60001801c0b178011dd80001c0b028761200c60000702c061941918580001c0b028350800c60001e02c0a0181000180001c0b028061d40c60000b0282004c0c1298001d00702c0a0800c60000701845064041858000600702c5e1cc016
  | 6, 0, 5 => 0x1801c0b0280615580010c0b0283504c0c60000702c060048220580002c0a1143504c6160000702c0a0348003180002c090981904c0c60000b0285a058010cd80001c0b0285a1c04a60000702c0a1680d19180001c0b028591c80c60000702c061fc1903180001c0b028061f80c60007d01c0b0280d03180001c0b028021146160001810c0b028061498001f00703c060040c6
  | 6, 0, 6 => 0x702c0a0548903180001c5e174480100c6000070bc060240422180002c0a0043521c0c60000702c86034190318000600702c6d0183960000b028520242603180001c0b0288511461600007028061200403180001c0a004840100c60000b028160240c1298000600b028061201360000702c0a00408151800028060800404c0c60000702c0a0d48303180002c0a14835030616
  | 6, 0, 7 => 0x702c0a1682023580001c0b028022440c60000b0285b0041303180002806058090100c60000b028061148718580001c90018010640c60005302c8f0180903180006006004190101360000702c0a0800c12980001c0b238010640c60000702c0a0045423580001c8c02c0a0d80c60000702c5d0248b03180001c0b084010340c60008a02c060041903180001c06040190100c6
  | 6, 0, 8 => 0x702c012601903180001c970285a0044a60000702c0a1143518580001c0b024260640c60000702c0a0d40c11180001c0b028960244a600018028060045201180001c0b254010640c60000702c062501903180024c0702c200640c60000702c350640c18580001c0b028022480c600007028060b40403180002c210180104c0c6000070281d024040318000e00b028010d40c6
  | 6, 0, 9 => 0xb0189e2741303180001c0b0bc010989c60001102c0a198010318000000702c140040c50003802c0a0184518580001c0b0281d26c0c60000702806080040318000600702c0a0048460001802c0a0182004d80006007028090980460007401c0b028012698000440700c010980c60000702c300bc0600580001c4302c0a0d40c60000b168010641312980001c0b02806004996
  | 6, 0, 10 => 0x702c0a040a403180001c67028060240c60000b28c060041303180001c0b028a20240c60000702c0a018a10318002280b00c060040c60004702c0a0582003180001c0b16c090640c60000a01845010131858001440b028010980c60000702c0a0840d03180002c06004a00640c60007401c0b27c010658001f00702c060047b60001801c0b1785d12180001c0a214010100c6
  | 6, 0, 11 => 0x702c0a018aa03180002c03018011480c60007c02ca90180104d800028060040421c0c600007028012900403180001c3a0288e0040c60000f0180104c0c2218000600702c0a0182d60000702ca829c2603180001c0b298010980c60001801c0b0281d02580001c0b0285b0040c60001802c0a0181602580001c0b018012940c60000a018520100c18580002c0a0186504c616
  | 6, 0, 12 => 0xf01801064130318000600702c0a018206000b001c0b0280d03180001c0b00c090980c60000702c5a0041912980001c22028060240c60000702c5e0042c03180001c0b028af0040c60000702cae0189b22180001c0b00c950040c6000ad01c0b0280d03180002c0a0187f04c0c60000702c060244903180001c0b2b0060040c60000702c2f018012ad8000600702c71018016
  | 6, 0, 13 => 0x702c0a1682b0058000600b2e80a0180160000702c0a004b903180001c0b028b80980c6000070ec0a01809001800060b702c0a0180160003802806004040318000600702c0a214016000112d8030180103180001c0b298590040c6000072d4060041903180001c0a03c8e0040c60000702cb40280103180002c0a018012cc0c60001802c0a2c80600580001c0b028b10980c6
  | 6, 0, 14 => 0x702c730048b0318001f00702ca9018016000c201c0b028350318000600b028060048760001801c0b0280129180001c0b18c1d3040c60000702c0a004c003180002c0a018162fc0c60001802c0a0185218580001c0b02806194616000070280f0242603180001c0b028be0240c60000702ca30180103180001c0b074392f40c60000702c0a018bc0318002ec0702c2f004266
  | 6, 0, 15 => 0x702c0a0340c32980001c0b324060040c60000702c031680112980001c0a018c8010c760000702c5e1747f0318000600702806004c66000c502c0a0042603180001c0b0047722c0c6000c401c0f0180103180001c0b028c30340c60000001c0b0182903140002c16004260640c60000702c0a0249a15d80001c0b0bc061708860000702c0a0187f03180002c0a018160c80c6
  | 6, 1, 0 => 0x702c6d0380d03180001c0a03c5a0044a60000702c0a004cf03180001c220bc060048860000702c630942603180001c0b0280d030ce60000702c0a018cd03180001c0b028321504a60000702806244040318001d00b0289f0041360000710c0b0941d0318000600702c0a0c8266000180e00b0280600580001c0a168010108d60000702c63018cc03180032c0702c0a0800c6
  | 6, 1, 1 => 0x702c0a354260318000000702c0a0181a5000070bc0f0042622180001c0600482010886000d401c0a0340403180001c0b1785d2500c6000070bc0600404205800060072300b0280d60000702c0a1749403180034c07028350100c60000702c0a1204f0318003480b028060240c60001801c0b1d80134580001c4302c0a0900c600007028020240403180001c0b3405d0040c6
  | 6, 1, 2 => 0x702c210180903180001c0a368360100c60000b0bc010981322180001c0b198010640c60000702c06004d903180001cd8028060040c60000702c0a16c0903180001c0b0280635c0c60000702c730184803180001c0b0bc060040560000702c250181d03180006007018090640460001801c0b028062458001d00702c0a27c016000d60600700c060058000000702c0a0181b5
  | 6, 1, 3 => 0x73840b0bc0109980001c0b004e00640c600007028350240403180037c0702c0a0800c60001834c0702c0a0d580001cde02c0a0340c60000702c5a0241912980001c0b0280e0d80c60000702801090040318001440b018010640c60000b02801098dd03180032c0702c5a0041960000702c0a0040803180001c4702c0a1700c600007028dc36c0403180001c0b028362240c6
  | 6, 1, 4 => 0x702c062c41903180001c0b28c060240c60000702c060040522180001c0b1742d22c0c60000001c0b0840d03140001c0b0289b0d40c60000702c213680d03180001c0b120260640c60000702c0a3940d1918000440b028100980c6000e402c0a0181003180001c0b0286f0240c60000702ca80189e03180001ce3018010100c6000183500702c0a03580001c0b3880e0340c6
  | 6, 1, 5 => 0xed02c560180103180001c0b028ec36c0c60000702c0a018453ad80001c433842f0180160001801c0b028010918003a80b028160040c60000702c0a3a40d0318001f00702ca90180960000b18c1d0e4130318000600702c0a370db60000703c060240c22180001c0b028e80240c60000702c2f0a00600580001c0b0bc010988860001801c0b028da0d980001c0b39ce60044a6
  | 6, 1, 6 => 0x71b80a0042603180001c0b080260640c600007028063cc0403180001c0b028960804a60000702ce7174013c98000600702c06004f16000180e00b0280602580001c0b3c0060040c60000702c0a3bc0103180001c0b0285a2c44a60001801c0b38c060058000440b008010640c60000718c390980403180001c0b028ee0240c60000703c06024190318000600702c0a0d4096
  | 6, 1, 7 => 0x73dc030180103180001c67028020040c60000702c0a2540903180001c4602c0a0d40c60000702c630743903180002c2f0180104c9c60000711c0b028961858001381802c0a0185260000702c0a0085803180001c03018013d80c600018028060240404d8001380702c0a1342660001801c0b3d40600580001c0b0288e0240c60000b3d0060041903180001c0a03c660040c6
  | 6, 1, 8 => 0x702cfb17c1903180001c0b0505d0040c60000702c2f00c0109985301c0b0280d0306470001801c0b18c3909980010c0b028520980c60000b028013801303180001c0b02835030fa60000702c060500103180002cda0341904c0c60000b168160041912980001c0b028cc0340c60000b028451482618580002c0a1680904c4a60000702c033e40103180001c0b028063e00c6
  | 6, 1, 9 => 0x702c0a1142611180001c0b404060040c60000702c0a4003503180001cff02c0a0740c6000fe02c0a01801031800060ed02c0a0180160001114c3b0bc0600580001c0b1b4390980c60000702c2f0743903180001c0a0380d0100c6000fd01c0b0280d03180002c0a1202604c0c60001801c4702c0a12180001c0b018fc0640c60001801c0b028063cd80001c0a034890100c6
  | 6, 1, 10 => 0x1801c0b0280d22580002c0a008013d80c60001801c0a3680d01180002c06004193740c60000702c0a0350503180001c0b028013800c60000702cda0341903180001c0a4100d0100c60001e02c0a0042600180001c0b0285a0244a6000bb02c2f0180104d80001c0b029030040c60005102c0a018010318000600708806004196000074080b0280d031800004260640404c0c6
  | 6, 1, 11 => 0x7028062fc0403180002c0a0185242c0c60000702c2f0049822180001c0b0bc090988860000b07401064130318004280702c0a1143560001801c0b0280e0358004240702c0a0340c60000702c0a1202603180002c0a018014200c60000b02820098130318000600711c0b028206000071740122c0403180002c2f018011488860000702d07018a703180001c0a018014180c6
  | 6, 1, 12 => 0x702c710042603180002c630940604c0c60001801c0b029040358000445300c060040c60000702c0a198b803180001c0b0946f0040c60000702c0a4380d03180001c0b028060040560001802c010981904d80001c0b2b81d0e40c60000702c0a4340103180001c0a004960104a6000070e80a0180903180001c0b018014300c60000702c100981903180001c4702c0a1c00c6
  | 6, 1, 13 => 0x1801c0a0740101180002c5e1740904c0c60001801c0b028062fd8000605302c8f0180160000702c1d0041903180001c0b034190306460000703c060040c20580001c0b028200980c6000074400a018010318000600702c5d0048b600007028061600403180001c0a0185c0100c60001801c0b0280643d8000443b028020040c60000702c033680d03180001c0b0181c2f40c6
  | 6, 1, 14 => 0x10a01c0b0280619580001c4302c210340c60000702c0a4500103180002c0a0042621c0c60000702c0a004150318000440b028012900c60010a01c0a0184501180002c01148350640c600007028060051300180001c0b0285a0051260001801c0b0042606580001c0b18c5d1200c60000702c630083903180001c0a03cda0340c60002f03c060041322180001c0b029110340c6
  | 6, 1, 15 => 0x702c030740103180001c0b1785d0240c60003802c0a004260318004600a018010100c60000702c0a2584a1858000600719c0a0180160001801c0b028a200580001c22018012088860004302c06148190318003840b0bc060041360000702801098c603180045c0702c0a0340c60000702c5a0801912980001c0b0280d4580c60001801c0b028061718001f00702d15018016
  | 6, 2, 0 => 0x7028200100c12980001c0b158010980c60000702c060040520980002c0a018013740c6000740600702c0a08180001c0a03c1d0040c60000702c06114191118000600702c030042660000702c630e43503180001c0b028093800c60001801c22028060058000600702c060044960000b0281d0e41303180032c0702c0a1680960000702c0a0184506d80001c97028061200c6
  | 6, 2, 1 => 0x702c0a0051a15d80001c97028060800c60000702c0a4640d0318001f41801c0b0280d6000184600b028060058001f01801c0f0180160001801c0a03c0109980001c0a008100100c60000b0280d04c0c19180001c0b028010204a600063018390101303180001801148190100c60007c01c0b00c060058001e01802c0a0080160001e02c060041900180001c0b0285a1544a6
  | 6, 2, 2 => 0x1801c0b0282012980001c0b0bc010988160000702c2f1980122180001c0b028590400c60000702c060051d0318000e00b028061946160440700c060040d031c0001d1c02c0a0340c6000072300b0840d03180001cff02c0a0d40c60000702c0a0d46518580002c71018011480c60000b028060051b00180002c060801904c0c600007024260640403180001c0b028910980c6
  | 6, 2, 3 => 0x1801c0a008010118000600702c09098196000074840b0280d03180002c0a018014800c60000b028160040c0cd80001c0b028700304a60000b0bc030180104d80001c0b0280d0306460001801c0b028020418000600b18c060e41360001802c060045206580001d1f02c0a0340c60000b23c060051e03180001c0b004262088860000702c0a1684812980002c06058090640c6
  | 6, 2, 4 => 0x702c630181c03180002c06148190306160000b028061141311180001c0b0288e11461600007028061c0040318004980b028060040c60000702c0a0192503180001c0b214010640c60001801c0a0182001180001c0b4900a0340c60012302c0a018010318000000702c060040550000b2c8060041903180001c0b028064880c60000702c060801903180001c0b028dc3ec0c6
  | 6, 2, 5 => 0x702cf50042603180001c0b0292a0340c60000702c0a3ed2903180001c0b00c020040c60007c01ca90180101180001c0b028060680c60001801c0b084060058000600702c630183960000702c01098f103180001c0b004a40640c60001801c0b0285900580001c0b028012583360000702c0a03528031800044073842f018016000071b40f0180103180049c0702c2f018016
  | 6, 2, 6 => 0x1e0ec0a0180100180001c0b018012089c6000070280f0182003180002c0a058200980c60000702c0a0192c03180001c0a03c020040c60001801c0b028061c18004ac0702c0a0d40c60000702886034040318000000702c280180150000b3d02f0180122180001c0b02845098fa60000702c0301820031800028090980404c0c60000701801064c603180001c4302c0a2600c6
  | 6, 2, 7 => 0x1801c0b0288603580001c0b18c250740c60000702c06244190318000000702c0a0540c50000b02885004130318004b80b028060040c60000702c0a3681503180001c0b018394b40c60000702c5a004192358000600703c0600419600007028012600403180001c0b018c8064c760001802c0a0242604d80001c8c02c0d0640c60001801c0f0180122180002c710180104c0c6
  | 6, 2, 8 => 0x702c5e0247703180001c0b028be1600c60000702c0a0245412980001c0b18c6a0e40c60000a01801318130318000600702c0a0049860001801c0b028090998002ec0702c06004826000d401c0b0341903180001c0b018014c00c60000702c5e1742d03180001c0b0bcda0348860001101c2f00c0600580001c0b0281d1a40c60001801c970280600580001c0b0bc060052f6
  | 6, 2, 9 => 0x702c0a0c8260318000600a03c060041360000702c0a018010fd80001c0b029310340c60000a058010980403180001c0b028022e00c60000702806004c603180001c0b0285a0d46160008c02c0a0341303180001c0b028022c40c60000702c0a2600c1858000605301c0f0180160001802c030180104d80001c0b368360640c60000702ca6008010318000600b02806004a06
  | 6, 2, 10 => 0x1801c0a03c0600580001c0b028da07c0c60000702c063cc190318000600b028160042660000b018012081322180001c0b0bc0e0340c60000702c0a114e018580001c0b028092100c60000702c0a2389b0318000600702c0a4c80160000703c060048222180001c0b0281d42c0c6000070bc0f0180120580001c0b0bc1d0048860000702c630380d031800060072d40a018016
  | 6, 2, 11 => 0x73680d0640403180001c0a168090104a60000702c0a394201298004dc0702c0a018456000c202c0a0193603180001c0a198010100c60000702c0a0053503180001d3402c2f0180160000702c0a0181c03180002c0a168160804a60000702c0a4cc2603180001c0b02896034646000073840b018012098003580700c060040c60000711c0b120190318000000702c0a07c0c5
  | 6, 2, 12 => 0x1801c0b3680d0658000440b028020400c60000b028060053803180001c0b4100d0640c60000b028061480c31d80001c0b028150340c60001801c0b0286600580001c0f018014780c60001801c0b0280600580001c0a018b10100c6000180440700c0600580001c0b0380d0640c60000702c6d0743903180001c0b034890640c60000b018013c41303180001c0b01801208886
  | 6, 2, 13 => 0x702c76024d103180001c0b004960644a60000702c0a0813b0318000600702c0a018b160004e02c0a0185203180001c0b0bc060808860000702c030180120980001c0b0293a1540c600007074010640403180001c0b3881d0e40c60000702c2f0080122180001c0b1b4730040c60004702c0a120130318000600702ca60180160013902c0a0180103180001c0b0281d1200c6
  | 6, 2, 14 => 0x7088060041903180002c060047b04c7a6000070bc06004c622180001c0b029420340c60000b0280e0341303180001c4702c0a1200c60000702c0a0340c50580002c0a0348904c0c60000702c0616019031800028da0340404c0c60000703c060040c1e980001d40018014fc0c60000702c0a0d80c19180001c0b0280d0313e60000702c0a4f40d03180001c0b4f0060040c6
  | 6, 2, 15 => 0x11078030180103180001c0b029450340c60000702c0a024240318000600702c170180160011802c060041903180001c0b510060040c60000702c060040503180001c0b0280d50c0c60000b1740122c1303180001c0b0280d2240c60000702c631bc3903180001c03018010300060001802c0a3680d04d80001c3b018010640060002f018010101322180004407018013c40c6
  | 6, 3, 0 => 0x4430028060040c6000070280d0100c19180001c0b0a0060040c60000702c0a3694803180001c0b008100640c60000702c5d0048b03180001c3b00c06004006000070ec0a0180151d80001c0b028021200c60001801c0b028da03580001c0b0280d031466
  | 7, 0, 0 => 0x72300b028060340c70000702c0a168010644a70000001c0b004260640c60014c01c0b028060040c70000702c0a018450304470000b028010242604c0c70000001c0b028012584a60000702c76018090640c70000702c2f02806004f270000702cda004260640c70001e01c06004190100c70000001c0b028060c80c60000702c0a018011fc0c70000702c0a0180952c0c7000075280b028010340c7000075240b028060040c7
  | 7, 0, 1 => 0x702806554010100c70007c01c3b02c0a0180170001e02c0a018010300070000702d54018010640c70000006007028010980460000a018450040404c0c70000754c0b548060040c70000702c0a004265440c70000702c0a0181046c0c70000b02806024db04c0c70000702c5e029500040c70014f01c0b028060040c70000702c060049a0640c70000702c0a0054e0d40c70014d01c0b028060040c70000b02806004a704c0c7
  | 7, 0, 2 => 0x702c06004195680c7000d601c0b028010980c70000702c63168060e40c700007028060040446c0c70001801c0b018010646170001801c0b028060040d70015901c0a018010100c70000b028060046504c0c70015801c0b02806114617000ad01c0b028060040c70000b55c0a0180104c0c70001801c0b028060055670000702c63018090640c70014a02c0a0180104c0c70000702c0a0e4090980c70001801c0b3880a018017
  | 7, 0, 3 => 0x1c0b028061600c60000001c0b0295d0340c60000702ca8018012f40c70001801c0b02806004547000b001c0b028060040c70000001c0b028061700c60000702c0a398010980c70001801c0b02806004447000075700b1785d0040c70000702806004100100c70001801c0b0285d0040d70007c0600702ca90180170000702c0a56c060040c70001801c0b028a9004267000070ec0b0bc030180170000702c0a004262740c7
  | 7, 0, 4 => 0x711c0b0bc060048870000702c0a018090309c70000b028860180104c0c70000702c0a169500040c70000702ca3028060040c7000070ec0b028061540c70000702c0a0185d0400c70000702c0a018015200c70005301c0b028090980c7000e102c0a0180104c0c70001824c07028060040470000702c0a01845538617000e401c0a018010100c70001114c0b028060240c70000702c0a018015780c70001e01c0b028060800c7
  | 7, 0, 5 => 0x600b02806058016000075000b028060240c70000702c0a018090316470001802c0a0185d004137044070ec0a018010340c80001101c0b0bc060048870000702c0a018010316370000702c2f018090308870000702c0a588020040c70000702c0a584010980c70001801c0b0285a018207000071400a004260100c70016001c0b028060240c70000702d5f028060040c70000702c5e18c5d0040c70000001c0b028a20040c6
  | 7, 0, 6 => 0x1801c0b029690180170001801c0a018010e40470000717806174010100c70007c01c0b028a90180170000702c0a018020240c70000702c06024a70640c70000702c0a004350306170005301c3b02c2f0180170016801c0b028060040c70000702c0a0042659c0c70000702c0a004690980c7000000600702c0a074016000072b83a028060040c70001102c0a018011a40c70000702c06004190316670000702c0a00426031657
  | 7, 0, 7 => 0x16e01c0b018010640c70016d01c0b028010980c70001802c060041904c0c70000001c0b018011240c60000702c0a004090980c70000702c0a018450400c70000702c0a168061c00c70000702c0a018090305770004e0600702c0a0042670016c01c0b028060040c7000180780702c060041970000702c0a0242613c0c7000075ac0b028060040c7000075a80b028060240c7000d301c0b028062580c70000702c0a0189e0240c7
  | 7, 0, 8 => 0x1e01c0b028012900c70001814c07028060040470000001c0b00c010980c60000001c0b028064cc0c60001802c0a018450041370000711c0b0281d0040c70000702c0a0180936c0c70001801d7102c0a0180170000001c22028060040c60000702c0a019700040c70004702c0a018160040c70000702d52018010308870001801c0b028060056f70000702c5e028061fc0c70000754c0b018090640c70000702c2f018090640c7
  | 7, 0, 9 => 0x702d57028060040c70000710c0b028063ec0c7000185640702c0a0180170003b02c2f028060041370001801c0b028065cc0170001801c0b028065c80170015801c0b028060400c70000702c2f028060040c70001801c0b02806554017000004280702c0a0184560001101c0b0281d0040c70000b01801064d104c0c70000702c0a0044d0980c70000702c0a1740d030617000072b80a03c060040c7000d301c0a0180d0100c7
  | 7, 0, 10 => 0x1801c0b028060041070017601c0b028060400c70000001c3b028060040060000754c46028060040c70000702d52018010640c70000a0180101013030617000c201c0a018010100c70000702c06004190317570000702c2f028660040c70000702c0a168010e44a70000702c0a074012f40c7000780600702c0a018097000075283b028060040c70001802c0a018011480c70000702c0a018011940c70000702c06004195d00c7
  | 7, 0, 11 => 0x180440702c0a0042670001801c0b028090980c70000702c0a5f0060040c70009301c0b00c060040c7000185ec0702c0a018017000075e80b028060040c7000183900702c0a0180170000717897028060040c70001801c4702c0a004267000d301c0b028450d40c70000702c0a5e4060040c7000075e00b0bc060048870000702806320090100c70015801c0a018010100c70000702c0a018015dc0c70000702c5e0bc5d0040c7
  | 7, 0, 12 => 0x702c0a218060040c7000070285a004040304a70005301c0b0285a0044a7000070ec0b028061200c70017601c0a018010100c70000702c0a370010980c70017f01c0b028060040c7000740600702c0a1680170000702d7e00c060040c70000702c0a034090304a70000702c0a01801030ca70000b178060041904c0c70007c01c0b018012080c70000702c0a004262080c70001801c0b028060057d70000b2b80a0180104c0c7
  | 7, 0, 13 => 0x72300b028066140c70001801c0b028061740170000702806005840100c70000702c0a3700636c0c7000004600b028060040c60000702c060041944c0c70000702d83028060040c70000702d82028060040c70000001c0a03c010980c60000702cd0028060040c7000780780b028060040c70000702c0a604060240c70000702c0a018016000c70000711c0b0280122c0c70001801c0b1400a0042670000711c0b178730040c7
  | 7, 0, 14 => 0xb02806024130304a70018a01c0b028060040c7000740600702c0a27c017000bb01c0b028060240c70000702d89028010980c70000702c0a018960240c70000702c0a01801030ce70007401c0b028060240c7000076200b028010980c70000b1780a018011480c70001e01c0b028061146170001801c0b178061740170000702c0a5741d0040c70000711c0b029040040c70018701c0b028060240c70018601c0b028060040c7
  | 7, 0, 15 => 0x1c0b028012685760009301c0a03c060040c70000b168060041904c0c70001801c0b028060058570000001c0a018480100c60000702c0a0242617c0c70001801c0b018010640c70007c01c0b028060240c70000702c0a019550306170000725c0a168060040c70000b028da0042604c0c70000702c0a018350240c70000702c06024190308870000702c5e028062500c70000b0280611413030617000c201c0b028061140c7
  | 7, 1, 0 => 0x711c0b029900040c70000702d8f028060040c70018e0600702c0a0180170000b029540180104c0c70000702c06004193440c70009301c0b028011500c70000702c0a018016340c7000073a80b028010980c70005301c0b00c060040c70000702806034090100c70001801c0b018011ec1970001801c0b028061140170001834c0702c0a0180d70018c01c0b028060040c70000762c0b028060240c70000702c5e028090980c7
  | 7, 1, 1 => 0x702c63074010640c7000070ec0b1c4060040c7000076500b028060040c70001802c0a0180104c617000183080702c0a0180170000b0285a018011480c70001801c0b64c0a0180170000702c0a00426030817000116480b028060040c70000b18cf4028060040c70001801c8c02c0a0180170000711c0b028061540c700007028063ec010100c70000b18c0a0180904c0c70000702ce7018010640c70019101c0b028060040c7
  | 7, 1, 2 => 0x702c0a0180165c0c70000702c0a368960340c70000702cae028060040c70000702c060045f0640c70000702c2f018e60040c70001801d5302ca90180170000702c0a114350240c7000070ec0b028020040c70019601c0b018010640c70000001c0b028200304a60000701801064040307a70001801c0b02806320097000d401c0a018010100c7000185600702c0a0180170019501c0b028060040c7000070280109804030577
  | 7, 1, 3 => 0x1801c5e028060040470005301c0a03c060040c7000070bc0a03c060240c70000001c0b028020400c60000002c630183904c0c60000002c06004520640c60001801c0b028060054e70001801c0b0285a0044a70005301c0b0bc060240c70000b028030180104c0c7000070ec0b028060800c7000185d80702c0a0180170000702c0a168090980c70000702c0a004264a40c70000711c0b1400a0040c70000702c5e018010640c7
  | 7, 1, 4 => 0x1c0a008010100c60000001c0b028450d46160000702c030180144c0c70000001c0b024260640c60000702c0a0042642c0c70000702c0a0180166c0c70000702c0a07401031647000d301c0b028090980c70000702c0a668060040c7000070280600404030f270000702c0a018091fc0c70001e01c0b028062440c70000702c0a018016640c70000702c0a168060043370000702c0a660060040c70001801c0b02806005847
  | 7, 1, 5 => 0x702c63028065840c70000001c0a018200100c6000d301c0a018450100c70000702c0a1d8060240c70000702c0a368010980c70005301c0b548060040c70005101c0b028060040c70000711c0b028010d80c70016a02c0a018160040c70000001c4302c0a0d40c60001801c0b0289f0044a70000702c0a018450306170000702c0a018090304a70019c01c0b028060040c70000702ce70285a0044a70000b02806024a704c0c7
  | 7, 1, 6 => 0x702c5e0285a0044a70000702c63028061a40c70001e01c0b028020240c7000933100b028060040c70001801c0b00c060040c70001801c0b028060340970000702c0a0040d13c0c70016d01c0b0bc060040c70000702c63018390980c7000075700b028060240c70000b3d02f028060040c70015302c0a0180904c0c70000702c5a018010640c70001801c3b02c060041970000b0bc0a0180904c0c70000710cea028060040c7
  | 7, 1, 7 => 0x702ce2038060040c70017601c0b588060040c70000702c63028060240c70000711ce1028060040c70001801c0b028063ec0170000b018010241904c0c70000702c0a0182d22c0c7000076800b028060040c7000073780b028060040c70019f01c0b028010980c70019e01c0b028060240c70000702c0a550060040c70000702c0a018016740c70009301c0b018090640c70001801c0a168060040470000702ca8028010980c7
  | 7, 1, 8 => 0x702806694010100c70001801da402c0a0180170000006007018010640460000702d7e028060040c70000702c0a0180168c0c7000076880b028060044470001801c0b018010647a70000702c0627c010640c7000183500702c0a0180170001801c0b2a4060048870001801c0b028010985770001801c0b028060046170001101ce1028060040c70000711c0b028061200c7001a101c0b028060040c70012701c0b028060040c7
  | 7, 1, 9 => 0x702c63074010e40c70000001c0b18c060e40c60000001c0b0285b0040c60000702c0a00426031a770000754c0b018012080c70000702c21368060040c70000702c2f028010988870000702806174090100c70001801c4302c0a0184d70000702c0a018c8030c770000702c63368060e40c70000702c06005a60640c70000702c060e4090640c70000001c0b028590040c60001801c0a0189f0040470000702c0a39406004647
  | 7, 1, 10 => 0x76a40b018010640c70000702c0a0180929c0c700007028060049b0100c7000000600702c0a0080160005301c0b018090640c70019f01c0b18c060e40c7001a801c0b028060040c70001801c0b02806004f270000b028060051304c0c70000710c0b18c0a0980c70000702c5e00c060040c70001801c0b2a4060041970000702c0a168010308d70000001c0b084060040c60001801c0a03c060040c7000d601c0b018010640c7
  | 7, 1, 11 => 0x702806004044780c70000702c0a3a4060040c70000702c06584010640c7000000600702c0a0182060000702806114090100c70000702c0a004266b00c70001834c0702c0a0184570000b0280602413030887001ab01c0b028010980c7000070ec0b028061146170000702c63028da0340c7001a22280b028060040c7001aa01c0b028060040c70000001c0b168010644a6000071180b028060340c7000d301c0b0285a0044a7
  | 7, 1, 12 => 0x711c0b028020040c70000702c0600419031b0700007028da0180d0100c70000702c0a004260300070000702daf028060040c70000702c06004690640c70000702c0a018091940c70000702c0a00426031ae70000702d57028060240c70001101c3b0bc0a018017000075280b028060240c7000071180b028061146170000702c0a018fb030617000186b40702c0a0180170000702c2f028060240c70000702ce702806004f27
  | 7, 1, 13 => 0x702c06004090640c70000001c0b028061c00c60004e0600702c060041970000702c0a0180d2240c70005301c0b1785d0040c7000071780a03c060040c70000702c0a019b20040c7000c201c0a018090100c7000076c40b028060040c70000001c0b0286f0040c60000762c0b0281d0040c70000001c0b0189e2740c60000702c03168060040c7000075a80b028061540c70001801c3b02c030180170005301c0b028660040c7
  | 7, 1, 14 => 0x702c0a018010317570000b18c0a0740104c0c70009301c0b028062c40c70000702c0a004260306470001101c0b028060800c70000b2b8f4028060040c70000702801098040304a70000702c062780d0640c7000073840b028060240c70000702db3028060040c70001801c0b029620180170000702c0a018015d00c70000711c0b028060800c70000702c0a0180d030c77000740600702c0a0042670000b028060241904c0c7
  | 7, 1, 15 => 0x1801c0b028066940170000001c0b28c060040c6000075a80b0293a0040c7001590780b028060040c70000702c0a018321500c7001b701c0b028010980c7001b60600702c0a0180170000702c01034260640c70001801c0a018010240470001801c0b028066d40170000702c0a018016d00c70007c0600702c0a0042670000702c0a038060340c70000702c0a370090980c70000702c2f018010308170000001c0a01845010616
  | 7, 2, 0 => 0x710c0b004260640c70012b01c0b028060240c70000b1780a1740104c0c70000702c0a00426031bb70000702c630281d0e40c70000702dba028060040c70000b0285a058010980c70000702c0a169610044a70000702c0a018016e40c7001b801c0b018010640c70001801c0b028061740970000710c0b028060740c70000702c06004820308870000702c2f018012204a70000001c0b028061946160000702c5e548060040c7
  | 7, 2, 1 => 0x702c0a700060040c7000935b80b028060040c70001801c4702c06004197000001f00702ca90180160000718c0a004260100c70000702c0a018016fc0c70000702c0a01801031127000076f80b028060040c7000110780b028010980c7000070280f168060040c70000754c0b028da0340c70000001c0f018010308860000702c2f028da0340c7000e40780b028060040c70000702dbd028060040c7001bc01c0b028060040c7
  | 7, 2, 2 => 0x702c0a410060340c70000702c0a70c010980c70000702c06004197080c7001b701c0b028590040c70000702cda0040d0640c70000702c630bc060048870000702c0a168010244a70000702cdc018010640c70000002c0a0242604c0c60000702c06004192080c70000001c0b028061fc0c60000702c0a018097040c7000180440702c060041970001801c0b028060049b70001801c0b018090640c70000702c0a16806004f27
  | 7, 2, 3 => 0x702c0a018010312f7000070ec0b0bc0a018097000180ec0b02806004137000075c40b1780a0040c70001801c0b028060051e70000702c06024193440c70001801c0b029c5018017000075c40b0280117c0c70000001c0f018010640c60000702c0a394010980c70004e01c0b028060340c70000702c0a018090308870000702c0a018094d80c70000702c0a710060040c70001801c0b02806114097000076880b018010640c7
  | 7, 2, 4 => 0x702c0a018d50308870001814c0702ca90180170000702c061740122c0c7000075c40b004260640c70000702c0a018013300c7000c401c0b028060240c70000711c0b028012580c70001801c0b1785d0040c70000771c0b028060040c70000001c0b028860340c60019201c0b028090980c70000702c630280642c0c7000183080702c0a0180970001801c0b028060047b70001801c0b028da0180d7000077180b028060800c7
  | 7, 2, 5 => 0x702806004040307a7000535b80b028060040c70001101c0a00c060040c7001c901c0b028060040c70000702c03018010240c7000077200b028060040c70000702c630281d0040c70000702c5e018090640c714c0702c0a018010306480000702c0a018600040c70000702cae028060240c70001801c0b028010984a70000702c0a018090640c70000b368060041904c0c70000711c0b028010d40c70000702c0a004480980c7
  | 7, 2, 6 => 0x702c0a1740117c0c7000cb01c0b028060240c7000070280600404030c770000702c0a094010980c70000702c0a1d80122c0c70000702806074010100c70000b028da018011480c70000b02845004520980c70000702c0a004267280c7000075c40b0285a0040c70000702806004890100c7000070280600404030fa7000000600a018010101360000702ce71785d0040c7000070bc0a004260100c7000073a80b018010640c7
  | 7, 2, 7 => 0x702c0a740010980c70001801c0b029cf0180170001802c0a2a4060041370007401c0b028060044a7000077380b028060240c70000711c0b02806114617000d602c0a0180104c0c70001801dcd02c0a0180170000702c0a584010340c70019201c0b018010640c7000fd01c0b028060040c70000702c06004197300c70000702c0a019cb0040c70007801c0b028010980c70000702c06004190308170000702c0a3680d030887
  | 7, 2, 8 => 0x1c0b028012600c60000001c0b028090980c60000702c5a018090640c70000702c0a0185846c0c70000702c0a368090980c70001e01c0a018090100c70001801dd202c0a0180170000702c0a018097440c70000001c0b028950040c60000b028063980104c0c70000001c0b028062500c6000071180b028061140c70001101c0b028061146170000024c0702c0a0800c60000762c0b094060040c70001801c0b18c0a004267
  | 7, 2, 9 => 0x74080b028060040c70000b0bc0a018160040c70000702c06004197540c70000702ca80280629c0c70000702c0a168060040c7001d401c0b028060040c70000702c0a550060240c70001801c0b0288f0180170000702ca8028090980c70000002c0a1680104c4a60000702c0a018092680c7000070280f018010240c70016001c0b028060800c70000702c0a3680d0640c7001d301c0b028060040c70017b01c0b0285a0040c7
  | 7, 2, 10 => 0x702c0a0180175c0c7000072304702c0a0340c70001801c4602c0a018017000075a80b028060800c70000702c0a758060400c70000711c0b158060040c70001801c0b028060053b70000702c0a01845030c770000702c060041942c0c70000754c0b0281d0040c70000702c6d028010980c70000702c2f0281d0040c7000d301c0b018090640c700007028060048b0100c7000076880b00c060040c70015302c0a018160040c7
  | 7, 2, 11 => 0x1801c0b028060047a70000702c0a018014140c70005102c0a168060040c70000702c5e028480980c70000702c0a550063540c70000702c0a004267680c70004e01c0a018010100c70000702cda018010640c70000702dd9028060040c7000001d00702c0a27c0160004e0600b028060041370000702c5e1685d0040c70000702904018010100c70001824c0702c0a27c0170017601c0b028060048170000702c0a018017600c7
  | 7, 2, 12 => 0x702ca8018010640c70001801c0b02806004fa70000702c06774010640c70007c0600702c2f0180170001801d4002c060041970001801d5302c0a004267001dc01c0b028060040c70001801c0b0bc0a0042670000776c0b028060040c70000702c0a368680040c70001801c4702c0a0040d70001801c0a368060040470005301c0b018012080c70000702801098040308870000702c0a00c060240c70000702c0a288060040c7
  | 7, 2, 13 => 0x10901c0b028060040c7001de01c0b028010980c70000711c0b028060400c7000070ec0b018013c40c70001801c0b0189e0041970000014c0703c060040c60001801c0b02806004c770000702ce7018e60040c70001101c0a0180144c0c70001801c0b028060740170019f01c0b018010640c7000070280f018012080c70001801c0b02806004897000d301c0b1785d0040c70000702c06024192740c70000002c030180104c0c6
  | 7, 2, 14 => 0x1811c0b028060041370000702c0a78c060040c7000180780702c0a018097000077880b028060040c70000702c0a784060040c70000702c0a018454000c7000d601c3b028060040c70000702801098190100c70000702c0a0e40d0980c70001801c0b028a90180170004302c0a0042604c0c70001801de002c0a0180170000702c0a0180177c0c70000702806640010100c70001801c0b0280e0180170000702c06540010640c7
  | 7, 2, 15 => 0x1a202c0a0180104c0c70000702cae0bc060048870000001c0b0285a0044a60000702de7028060040c70000702c63094060040c7000076a40b028060040c70001801c0b02806004f670000702c0a3685a0044a70000702c0a005e60980c70000b028060048204c0c70000702c0a01801031e570001802c0a0180904c0c70000702c5e018e60040c70000702c0a790060040c70004e01c0b028061140c7000c401c0b0bc06004887
  | 7, 3, 0 => 0x1801c0b028060050070000702c0a01801031b070000702c0a018960800c70000702c0a0180159c0c70016d01c0b018090640c70000001cb5028060040c60000702c0a018010316570001801c0b028060048b70000702c0a074010308870000702c0a168062c40c70000702c0600419031e87000000280f0180104c0c60000b02806058010308870000710c0b18c060640c7000071400a018010100c70001801c0b02873018017
  | 7, 3, 1 => 0x702c0a074010640c70017601c67028060040c70000702deb028060040c70000b02806058010640c7000df01c0b028060240c70004e0600702c0a0180170000702c0a0180913c0c70001801c0b02806005ea70000702d52028060240c70001801c0b029040180170001801cf702c0a0180170000711c0b0280d0306170000702c0a018fb2240c70000702c0a018480304a70001801c0b028060047770000710c0b028067a40c7
  | 7, 3, 2 => 0x1801c0b7b40a0180170005301c0b028da0340c7000ea02c0a0180104c0c70000001c0b0bc010988860000702c01098190306170000702c06004190300070000702cae0281d0040c70000702c0a2f8060040c70000702806004360100c70000702c03368060040c70000702cfb004260640c70000b1780a0180904c0c70001801c0b028010988870000702c06004197b00c70000702ce2028010980c70000702c0a0189e0340c7
  | 7, 3, 3 => 0x1801c0b028066400170000702c06004190306470009301c0a004260100c70000701801064040304a7000077c40b028060040c70000702c0a01809031f070000702c2f55006004887000bb0600702c060041970000702c0a114010986170000001c0b029320040c60000b028e5018011480c70000702c63028061200c7001ef01c0b028060040c70000702c0a004260304470000702c0a0180944c0c70000702c0a018017b80c7
  | 7, 3, 4 => 0xb0285a0180904c0c700018044070ec0a0180170007c01c0b02806004887000077d40b018010640c70000702c0a018012080c70000710c0b0280636c0c70001801c0b028060240c70009301c0b0bc060048870000702c0a01845004647001f40600702c0a0180170001801c0b029f30180170000711c0b028860040c70000702c0a018017c80c7001b701c0b018010640c70007c0600702c060041970001801c0b02801098197
  | 7, 3, 5 => 0x718c06004190100c70000702c0a574061140c70000702c067dc010640c7000110780b018010640c7000cb0600702c0a004267000075a80b158060040c70000702c0a018011ec827000ed0ec0b028060040c70000702c060047b0307a70000702c0a3705d0040c70001801c0b1400a0180170000702ce218c060e40c7000070280f368060040c70000702df6028060040c70000002c0a058010980c60000b16806058010640c7
  | 7, 3, 6 => 0x711c0b004193440c7000070280f019500040c70005301c0a004260100c70000710c0b18c060e40c70000702ce5018010640c70000702c0a018017e40c70000702df8028060040c70016001c0b028060400c70000702c0670c010640c70000702d89028060040c70000702c6d0bc060040c70000002c060241904c0c60000b028060050b04c0c70000702c0a004264680c70000702ce7028060240c70001e01c0b004260640c7
  | 7, 3, 7 => 0x1801c0b028da0340c70000702c5e0285d0240c7000070bc06004040308870005301c0b0bc060048870011701c0b028060040c70000702c0a018010314770000702c0a018014580c70000702c0a0042646c0c70000702c06004197e80c70000702c63028020040c70000702c0a018020400c7000074d00b028060040c70001102c0a0180146c0c70000702c5e028060240c70001801c0b028060043670000710c0b084060040c7
  | 7, 3, 8 => 0x702c0a018017300c70001801c0b028060054b70000702c0a004260317d70000702c0a074010e40c70001824c0702c0a0042670000702c0a018450d46170000702c06024260640c7000113900b028060040c70000702c63028060800c70000702c06004480640c70001801d7802c0a0180170000001c0b18c1d0e40c60001801d5302c2f0180170001e01c0b028061600c70001102c0a018010400c7001fb01c0b028060040c7
  | 7, 3, 9 => 0x1b701c0b00c060040c70000711c0b0285a004337000188080702c0a018017000d301c0b028065840c70000710c0b0286f0040c70000702c0a01a010040c70020001c0b028060040c70000702c0a00426030337000070bc06004190100c70000702c0a7fc010980c70000702c0a7f8060040c70001e01c67028060040c70000702c0a00426031fd70000710c0b028060d40c700007028010984f0100c7000077f00b028060040c7
  | 7, 3, 10 => 0x78140b028060040c70000702c06810010640c70000702c0a018017540c70007806007028060040470000702c0a004960304a70004302c630280604c0c70001801c0b18c060041970020301c0b028060040c70005301c0b0281d0040c70007801c0b018010640c70000b0bc0a0180104c887000070ec0b028060048270000702c0a3945a0044a70000702806004db0100c70000702c0a168060240c70001801c3b02c0a018097
  | 7, 3, 11 => 0x702c0a004263800c70001801c0a004260100c70001814c0702c0a0042670000711c0b028012680c7000740600702c0a0040d70020901c0b028060040c70000702c061a0010640c7000180445302c0a0180170000702c0a820060040c70000702c0a81c060040c70000711c0b168010640c70000702c0a005850980c70000710c0b028450d40c70000754c0b028020040c70000702c2f028020040c70000702c0a018018180c7
  | 7, 3, 12 => 0x1801c0b0bc06004887000072300b028010980c70000702c6d018010640c70001801c0b028060049c70000702c0a16c060040c70000702c0a018018300c70000702c0a0040d0306470000711c0b029540040c70000702801034040304a70000702c0a0180982c0c70000702c0a828060040c70000754c0b028060800c70000702c2f028060800c7000000440700c060040c60000702ca8018090640c70000702c010987b0640c7
  | 7, 3, 13 => 0xc201c0b0280636c0c70001801c0b028062780170000702c0a01a0f0040c70000702d07028060040c70000702c0a018e60240c70000702c0a018451286170000702c0a838060040c70000702c0a320090980c70000702c0a3685a0340c70000702c06004200640c70000702c63028010d40c70000001c0b028660040c60001801d4002c0a018017000c201c0b028010980c70000702c0a834060040c70000001c0b0bc060049c6
  | 7, 3, 14 => 0x4e01c0b028060044d70007c0600b028060041370000702806004350100c7000473b40b028060040c70000702c0a218060800c70017601c0b028010980c70000702c06004190308d70000702c0a3ec390980c70000b0280600413030647000001440b028060040c60000702c5a018010644a7000115d80b028060040c70000b0285a018013740c70001801c0b028010984f70001801d6a02c0a0180170000702806004960100c7
  | 7, 3, 15 => 0x1801c0b02806004db70000001c0b028013800c60000702c0a005840980c70021001c0b028060040c70000702c0a019610240c7000071780a004260100c70000001c0b3680d0640c60000702c0a464060040c700007028010985f0100c70007d0600702c0a0180170000001c0b0285a0244a60001801d5302c060041970007c01c0a018010100c70010a01c0a018010100c70001801c0b0bc060041970000b018010341904c0c7
  | 7, 4, 0 => 0x74700b028060040c70000702c0a008010308870001e02c0a018013d80c7000072300b084060040c70000702c06006130640c70000702c0a018010321270000702c060041920c0c700063028060040404c0c70000702c0a01801031e870000702c060e40d0640c70004302c060041904c0c70000702c0a018010321170000001c0b2a00629c0c60000001c0b298060040c60000702c0a01801031a770001801c0b0281d0040c7
  | 7, 4, 1 => 0x702c0a004351940c70000b028e50180104c0c7000070bc0a018013180c70001101cea028060040c70001801c0b028010344a70010a01c0b028061140c70001801c0b028060061670000702c0a018018540c70000702c0a034090980c70000b0280670c0104c0c70000702c0a018200308870000702c0a01a140240c70000702845004350100c7000070ec0b004260640c70000b39c0a018160040c70000001c0b028480980c6
  | 7, 4, 2 => 0x702c0a018200640c70000702c01098190307a70000710c0b028090980c7000d401c0b028010980c70009301c0b028061200c7000070ec0a018010300070000702c2f168060048870005301c0b094060040c70000702c0a018100304a70000702c63019840e40c70000702c0a01801031ae70000b1780a018160040c70000702c0a018017b00c70000702c0a008010640c70005301c2f018010100c70000001c0b028062c40c6
  | 7, 4, 3 => 0x1801c0b028060043570001801c0b018010648870000702c0a018010306470000754c0b028061146170000702c2f028061146170000702ce2018010640c70000702c0a018db030617000bb0600702c0a0180170001801c0b028060049670001801c4702c0a0180970000001c01098190100c60000702c06004190321870000702c0a01801032177000d301c0a004260100c70000702c0a168014ec0c70003802c0a018011940c7
  | 7, 4, 4 => 0x702c63028060400c70000702c06004190304470000702e19028060040c70000710c0b028061940c70001801d8b02c0a018017000074840b028060040c70001801c0b1780a0042670002f028060040404c0c7000076880b028060240c70001801c0b028010985f70000702c0a018451946170000702c060040d0640c70007c0600702c0a0180170010a0600702c0a018017000002ec0702c2f0180160001e01c0b028020400c7
  | 7, 4, 5 => 0x702e1d028060040c70000702c0a019f70040c70001802c63028060041370000702d24028060040c70005301c0b1b4060040c70000702e1c028060040c70000702c0a1681d0040c70009301c06004190100c7000000440b028020040c60000702c0a0180986c0c70000b028250180104c0c7000078680b028060040c70001e01c0a008010100c7000077d40b028060040c70001801c0a018010340470000702c06004540640c7
  | 7, 4, 6 => 0x1801c0b028060061f70000702c0a019c30040c70000001c0b074010640c6000070880b028060040c70004702c0a1680104c0c70000702c010981922c0c70000b0185d0041904c0c7000070ec0b018011240c70012b01c0b028060340c70021e01c0b028060040c70000001c0b028200980c60000702c5a018200640c7000d301c0b028450980c7000110783b028060040c7000075c40b028090980c70000702c0a0340c128617
  | 7, 4, 7 => 0x702c0a588010980c70000702c0a018014a00c70000b1b40a0180104c0c70000711c0b39c0a0040c70001801c2f0280f018017002200600702c0a018017001b701c0b298060040c70000711c0b028013440c70001814c0702c2f0180170000702c0a394060040c70000702c011dc260640c7000003140b028060040c60001801c0b18c0a018397000070ec0b00c010980c7000073a80b028060240c7000076c40b028061200c7
  | 7, 4, 8 => 0x702c0a218010304a70000702c0a018452206170000b02806058e60040c70005301c06004190100c70009301c4302c0a0340c7000000600702c010981960001e01c0b028590040c70000702cae028010d40c7000075c40b018010640c70008a02c0a018450040c70000702801024260100c70001834c0702c0a0042670000702c0a018018840c70009301c0b028060800c70000702c0a018350306170000702c0a018017e80c7
  | 7, 4, 9 => 0x702c0688c010640c70001854c0b028060041370001802c2f028060041370000702c5e174011200c70000702c060041946c0c70000a01801010130308870000702c2f018010248870000702c6d028060e40c70015901c0b018010640c70000702c0a019b91200c70022201c0b028060040c70001801c4302c0a0184570001e01c0b18c060e40c70000702c0a174011200c70000702c0a238450040c70001801c0b0289f004267
  | 7, 4, 10 => 0x1101c0b004260640c70000702c0a0049b0980c7000186780702c0a0180170017b01c0b018010640c70001824c0702c06004197000d60600702c0a0042670000711c0b004260640c7000180780702c0a0080170000702806004650100c70000702c03018010340c70000702c0a4a8060040c70000755c0a018010100c70000002c0a3680d04c0c60000702c06004100640c70000001c0b18c250180c60000002c0a168160044a6
  | 7, 4, 11 => 0x1801c0b57c0a0180170000702886018010100c70003b02c0a0042604c0c70000702e26028060040c70000702c0a074010240c70000702c0a004264780c70005301c0b028060800c70001102c0a018014780c70000702c0a018018940c70000001c0b028fb17c0c60000a018010640404c0c70001801c0b18c0a018017000188900702c0a0180170000702c0a254450040c70000702c06004194fc0c70000702c0a11435030617
  | 7, 4, 12 => 0x1801c0b028010242670000702c2f028060051370000702c6d028060040c70000001c2f03c060048860000702d07028060240c7000070280f018010340c70000702e28028060040c70000789c0b028010980c7000d61f00702c0a0180170000001c0b1785d0240c60000702c0a004261ec0c7000070ec0b0280670c0170000702c2f018012088870001801c0b018010e4197000113080b028060240c70019f01c0b028061a40c7
  | 7, 4, 13 => 0xb01801064130306170001801c0b0bc0a0180170000701801064d10100c7000072300b018010640c70001801c0b028011342670001802c0a0180104c8870000b3880a0180104c0c700000028010980404c0c60000702dbd028020040c70001801c0b02806004a770000702806004047040c7000d301c0b0180d0640c70001801c06004190100c70001814c0702c060041970000711c0b0289f0040c70022901c0b028060040c7
  | 7, 4, 14 => 0x1801ce102c0a0180170000702c5a004190304a70001802c0a018010641370017601c0b018010640c70000002c0a018013740c6000c401c0a018010100c70001801c0b028020040c70000b02806004130304470001801c0b028060062a70000001c0b028da0340c60000702c06320090640c70001801c0b55c0a0180170015801c0b018010640c70001801d4a02c0a0180170000002c2f0180104c8860000702c0a004390d40c7
  | 7, 4, 15 => 0x702e2d028060040c70000a018010e40404c0c70000702c5e028060b40c70000702c0a024260306170000002c0a0740104c0c6000780601e02c0a0180170000702c0a018018b00c70001801c0b028860180170022b01c0b028060040c70000702c0a168450044a70000702c0a168061200c70000001ce102c2f0180160000b0285a0182004c0c70000702c0a23c010980c7000072b80a018010100c70001801c0b028060800c7
  | 7, 5, 0 => 0x702e2e028060040c70000702c0a004262240c70000702c0a018650306170000716806004190100c70000702c0a00426030fa7000000600b02801098136000075000b004260640c70001801c0b02806005c1700007028da004260100c70000702c0a0045f0305770000702c0a004260307a70000001c0b0281d0e40c60000702c2f588060040c70000702806024040304a70000001c0b028100980c60000702c0a018014b40c7
  | 7, 5, 1 => 0x702c0a0040d0303370000702c01098190305770000702c0a01a340240c70000702c06004190306170023301c0b028060040c70000702e32028060040c70001801c0b01801064d170023101c0b028060040c70000702c2f368060048870000702c0a018018c00c70001801c0b0280600488700007028060049a0100c70000702c0a018018bc0c70000702ce2028060040c7000070ec0b028590040c70000702dba028010d40c7
  | 7, 5, 2 => 0x1801cff02c0a0180970000702c0a018018d80c7000183100702c0a018017001950600702c0a0180170001801c0a018010106170004702c0a0042604c0c70001e01c0b028090980c70001801c0b029150180170000702d52028061146170007c01c0b2a4060040c70000702c0a2a4010980c7000d401c0b018010640c70000702c0a038010980c70000001c0b0bc060048860023501c0b028060040c7000070ec0b18c060e40c7
  | 7, 5, 3 => 0x78dc0b028060240c70000001c0b0280d0306460000001c63018390100c60000702c0a0042622c0c70000710c0b1785d0040c70000702c2f018014780c70000702c0a3681d0040c70000702c0600419030f270000b028b2168060040c70000702c0a3680d0306470000702c0a168060800c70000702c0a1cc010980c70000702c2f019500048870001801c0b2b80a0180170000702c0a004263d80c70001801c0b02806004197
  | 7, 5, 4 => 0x1801c0b028060244a70019f01c0b0281d0040c70000b2e80a168060040c7000d601c0b0bc0a0180170000001c6e028060040c60000001c0b018200640c6000d301c0b018450640c70000702c0a005ea0980c70000702806004040316670000702c0a410010980c7000073dc0b028010980c7000073fc0a0180142c0c70000702c630286a0040c70000702c0a005000980c70000001c0b008010640c60000001c0b0281d0040c6
  | 7, 5, 5 => 0x8c02c0a0180104c0c70000702c0a8ec060040c70000702c0a8e8060040c70000002c0a004520d40c60001801c0b028060049a70017601c0a03c060040c7000070ec0b28c060040c70016e01c0a018010100c7000000600702c0a0042660000b018011ec1904c0c70001801c0b1680600419700018028060040404c0c70000702c0a01a390040c70001801c0b028da0042670001807807028060040470000702c0a01801032387
  | 7, 5, 6 => 0x702c5e028061146170001101c3b028010980c70000711c0b0285a0240c70000001c0b178011dc0c60000702c06174090640c70005301c0b0bc060048170000702c63410060e40c70000702c0a4c4060040c70001801c0b0189f0041970000710c0b18c0a0740c70000702c06694010640c70000702c03018010306170000701801024190100c7000078f00b028060040c70000702c0a01a230040c70000702c0a394da0340c7
  | 7, 5, 7 => 0x24001c0b028010980c70000702c0a018098fc0c7000075700b0280643c0c70000001c0b0bc030180160000702c0a008010240c7000d60600702c06004197000000600702c630183960000010c0b028061480c6000078f80b028060040c70016e01c0b028061140c70001801c0b028030180170000702c63038060040c70000702c0a004262f40c70000702c0a168010d40c70000702c0a019ff0040c70000702c0a018018f40c7
  | 7, 5, 8 => 0x754c0b0bc010980c70000001c0b1b4060e40c6000c201c0b018090640c70000702c0a574010980c70000702c2f018010307a70000702c0a018013800c7000185b80702c0a0180170001101c0b18c060e40c70001e01c0b00c060040c70003b02c060041904c0c70000702c0a018010324170001101c0b028590040c7000070280f018010306170000702c06114090640c70007401c0b0289f0040c70001801c0b02806005667
  | 7, 5, 9 => 0x702c6d028da0340c70000001c0b028061144460000790c0b028060040c70000702c0a018019080c70000702c2f038060040c7000185b40702c060041970000b01801064130307a70001801c0b018010241970000702c76004260640c70000b02801098130305770003b02c0a018011480c70000702806004d10100c70000702c01098190304a70000702c63018392f40c7000075e00b028010980c70001801c0b02806024657
  | 7, 5, 10 => 0x702c0a004350240c70000702c30028060040c70000702cae0280626c0c70000754c0b0280643c0c70000002806004520100c60000702c0a01a450040c70000b0280600413030f270017601c0b028660040c7000000780b028060040060000702c0a114013800c70001e01c0a03c060040c7000070ec0b028090980c7000079100b028060040c70000702c56168060040c70000718c0a074010100c700000018010640404c0c6
  | 7, 5, 11 => 0x3b02c030180104c0c70000702c0a004260316470009301c0b028063cc0c70000702c0a018012088870016001c0b028010980c70000702c0a02426030c770000702c0a920060240c70024701c0b028060040c7000d301c0b028065540c70024601c0b028060040c70000702c0a024262240c70000002c0a0182004c0c60000702c0a168060400c70000001c0a024260100c60000702c2f028060048170001801c0b01801064827
  | 7, 5, 12 => 0x70280627c010100c70000702c0a018010324970001802c0a0189f004137000d601c0a0180144c0c70001801c0b18c0a0740170000702c06004890640c7000076900b028060040c7000000600b018010641360000a018010240404c0c70000711c0b0040d0640c70000736806004190100c70000711c0b028dc0240c70000702c06004190307a70000702c0a004260305770001801c0b02806004d170000702c0a018091500c7
  | 7, 5, 13 => 0x702c0a368020040c70000001c0b1c4060040c60000702c63018390316470000702c0a01801030f270005301c0b028063cc0c70000702c0a018010324a70005301c0b018011ec0c70000702ce2028da0340c700007028060e4090100c70000702c0a01801030ab70004702c0a168160040c70000002c0a018160240c60000b028061740904c0c70000702c0600419030c770000702c5e174010306170000710c0b0280d0980c7
  | 7, 5, 14 => 0x76880b02806114617000000600702c0a0242660000702e4e028060040c70000b028061140904c0c70000702e4d028060040c70000b028da2c8060040c7000075c40b028060240c70000702c0a368060800c70000702c6d0281d0040c70000702c06004193d80c70015801c0b02a4c0040c70000702c2f028061700c70001801c0a2a4060040470000792c0b028060040c7000d60600b02806004137000072d40b028060040c7
  | 7, 5, 15 => 0x702c0a018092440c70000b028060047b04c0c70000702c06005000640c70000702c0a93c060040c70000719c2f028060040c70001e01c0b028660040c70004e01c0b028061940c70004702c0a018011480c70000702c060041922c0c7001ad01c0b028060040c70000702ce3028060040c70000710c0b028da0340c70000702c0a019550240c70001874c0702c0a0180170000001c0b028060800c60000702c63004390980c7
  | 7, 6, 0 => 0x1801c0b0280627c017000000600702c06004196000070ec0b018010647a70000702c2f0180152c0c70000702cf5028060040c70001802c0a018010241370025001c0b028060040c70004e06007028060040470001801c0b368060041970001101c0b028090980c70017b01c0b028060240c7000e401c0b028060240c70007401c0b028010980c70004e01c0b018010640c70000702d04018010640c7000073dc0b018010640c7
  | 7, 6, 1 => 0x702806004820100c70001114c0b0bc060040c70000702c0a018450240c70001e01c0b028062c40c70000702c0a0d8090980c70001101c3b018010640c70000702c0a018019440c7000d6060070ec0a0180170000702c0a0040d4ec0c70000702c2f018010348870001801c0b028060e40970000702c0a0185d0240c70001e01c0b298060040c70000002c0a018520306160000702c0a168017040c7000070882f028060040c7
  | 7, 6, 2 => 0x711c0b0285a0044a70000702c06004360640c70000b02806058011500c70000702c060041994c0c70000702c03018014000c70000702c0a018010313e70000789c0b028060040c70005301c0b2a4060040c7000075000b0bc060040c7001b701c0b028020040c70000702ce20281d0040c70000711c0b1b40a0040c70000702c2f018010309c70000702c0a004c10980c70000702c0a018019480c70000001c0a018013180c6
  | 7, 6, 3 => 0x702c0a018010314170000b0280600413030c77000000600702c030180160000702c0a01a540240c70000b0285a018160800c7000075e00b018010640c7000110780b028020040c70000b028060048904c0c70014002c060041904c0c70004702c0a0040d04c0c7000185b40702c0a0180170000702c0a168090304a70000a368060040404c0c70000b02806004130307a70001801c0b02806004097000078680b028020040c7
  | 7, 6, 4 => 0x702c0a368065540c7000070285a018090100c70001101c3b00c060040c70000b028e52c8060040c70001801c0b028060048270000702c0a394060800c70000001c8c02c0a0340c6000072300b028da0340c70000702806004040308170000711c0b028390340c70000b028a90180104c0c7001ef0600702c0a0180170000b0280e0180104c0c70000702c06004191240c70000702c0a1cc010340c70000b0189e0041904c0c7
  | 7, 6, 5 => 0x702c0a01801030c770000702c0a018012240c70007c01c0b0bc060040c70000702c0a018010307a70001802c0a368060041370000702c0a0044f17c0c7000bb01c0b0bc060040c70000702c0a018010325570000001c0b028062440c60004e02c0a0180104c0c70000b029040180104c0c7000f702c0a0180104c0c70001114c0b018010640c70000001c0b0285a0048d600000060070280f0180160000b028060048b04c0c7
  | 7, 6, 6 => 0x1c0b018012088860000702c0a0180195c0c7000070ec0a018013d80c7000003500702c0a0340c60005301c67028060040c70000702c0a018019580c70000702c630286f0040c7000d401c0b028da0340c70000001c0b0bc060048160001801c0b02806004817000077800b028060040c70019f01c0a018010100c7000075e00b00c060040c7000070ec0b298060040c70000702c0a018320040c7001fb0600702c0a018017
  | 7, 6, 7 => 0x1801c0b028da0180170000702c0a168060804a70001801c0b02a070180170000702c01034190304a7000073dc3b028060040c70004e01c0b028060040c70000702c0a370090304a70000702c0a410060040c7000b601c0b00c060040c70000702c0a1740122c0c70000702c0a0180122c0c70000702c0a018011504a7002030600702c0a018017000780600702c060041970017601c0b0bc060048870001801c0b0285a018097
  | 7, 6, 8 => 0x1867c0702c0a0180170000702c06004960640c70001896c0702c0a018017000113100b028060040c70017802c0a0180104c0c70000702c0a968010980c700007028fb004260100c70000b02806004962800c70015302c2f0180104c0c70025901c0b028060040c70025801c0b028060040c70000001c0b028da0d80c60000b0285a058010304a7000070ec0b028060047a70001e01c0b028da0340c70000702c0a01801320657
  | 7, 6, 9 => 0x702c0a108060040c70000001c0b38c060040c60000702ce7028061700c70000701801034190100c70007c06007028060040470000702c0a01a5e0040c70000762c0b018010640c70000702806004040306470000702e5d028060040c7001f401c0b028060040c70000702c0a018019700c70000702c010985f0640c70007c01c0b018010640c70010a01c0b018010640c70019e01c0b0bc060040c70000b028060054b04c0c7
  | 7, 6, 10 => 0xb0bc060041303088700007028e5018010100c70001101c0b298060040c7000070bc0f018010640c70000b02806004130309c70001e01c0b0bc060048870000702c0a97c060040c70000001c0b3d4060040c60001101d40018010640c70005302c0a018013d80c70000702c0a168060c80c70001801c4302c630280670000702c630288e0040c7000070bc0f018010308870000a16806058010100c70000001c0b018013c40c6
  | 7, 6, 11 => 0x19e01c0b018010640c7000186dc0702c0a0180170001e01c0b008010640c70001e01c0b0281d0040c70001801c0b01801034197000073840b0bc060040c70001801c0b028060046470015302c060041904c0c70000b0bc060041904c0c70000725c2f028060040c70000702c0a018011240c70000b028062780104c0c7000077180b028060040c70001801c0b028060040070001801c0b028fb0042670014002c0a0180104c0c7
  | 7, 6, 12 => 0x702c2f018010308870001801c0b028e50180170000702c0a984010980c70000754c0b028090980c70001114c3b028060040c70000702c2f028090980c7000079800b028060040c7000115b80b028060040c70440702c0a018010306480000001c4702c0a1200c6000180441e02c0a0180170007801c0a018010100c7000b601c0b028060040c70000001c0b028063cc0c60001101cf7028060040c70001802c0a16806058017
  | 7, 6, 13 => 0x1801c2f028060040470000a018010340404c0c70000702c0a018012000c70018b02c0a0180104c0c7000070285a018010104a70007d01c0b028060040c70000702c2f018010640c70007c02c0a0180104c0c70000b0180106413030887000c401c0b0bc060040c70016d02c0a018014780c7000bb02c0a0180104c0c70000b028060049604c0c7000071b40a018010100c70001e01c0b02806004967000070ec0b028da0340c7
  | 7, 6, 14 => 0x702c0a024260640c7000070ec0b0bc060048870000001c0b018011ec7a60002f0280f0180104c0c70000798c0b028060040c70018601c0b018010640c70000001c0b0280e0340c60000702c0a0242603088700007028060e40d0100c70000702c0a3680e0340c70000702c0a018010326270000001c0b0280d2240c60005301c2f03c060040c70000702c0a3680d2240c70000001c0a3680d0100c60019f01c0b0286a0040c7
  | 7, 6, 15 => 0x600702c0a3680d60000001c2f01801010886000c401c0b018010640c70000702c2f00c060040c70001802c0a018010341370000702c06278012740c70001801c0a01801010887000073880a018010100c7000070ec0b0bc060041970007c01c0b028060040c7000073dc0b028da0340c70000702c0a0180112c0c70000702c0a018019900c70000702c0a018012580c70007802c0a0180146c0c70001801c0b1b40a018017
  | 7, 7, 0 => 0x702ca30180144c0c70000702c0a018010326670001101d40028060040c70001101c0b028da0340c70000014c0b23c060040c60026501c0b028060040c7000070880a018012080c70001801c0a018010640470000001c0b1740122c0c6
  | 8, 0, 0 => 0x1e01c0b028020040c70001801c0b028060040d714c0702c5e028060040c8000075700b028060040c70015302c0a0180104c0c70000b0bc0a0180104c0c70000702c0a1d8060040c70000710c0b028061140c724c0702c0a168060040c80000702c0a018010304a701c0b028060040903088801cf702c0a018010340c80000001c0b004260640c601c0b028da018010304a8000d301c0b028010980c701c0b1780a018010e40c8
  | 8, 0, 1 => 0x14c0702c0a168060040c801c3b02c0a018450040c80000702c06004390640c70440702c0a018010340c867c0702c63028060040c801d5302c0a018010980c801c0b0bc0a018010980c801c4702c0a018010340c80001801c4302c0a0180170000702c63028060040c701c0b0285a018010e40c801c0b18c0a368060040c80019e01c0b028060040c701c0b02806004090640c80009301c0b018010640c701c3b02c0a0185d0040c8
  | 8, 0, 2 => 0x702c0a018011940c70000702d57028060040c7000075280b028060040c70000702c2f028060040c70600702c5e028060040c80000702806114010100c701d5302c0a368060040c80000b028060041303088701c0b0bc0a368060040c80000702c0a0180936c0c70000702c0a0180d0306170000702c0a0180129c0c70005301c0b018010640c70000702c0a004090980c70780702c0a588060040c80000702806174010100c7
  | 8, 0, 3 => 0x1801c0b018010640c714c0702c0a018010240c8060d301c0b028060040c801c3b02c0a018010306185ec1101c0b028060040c80012b01c0b028060040c75ec0711c0b028060040c814c0702c0a018011a40c80001801c0b028061740170600702c0a168060040c80000702c0a218060040c7000073840b028060040c701c0b0bc0a019500040c801c0b39c5e028060040c80000b028060041904c0c724c0702c0a018010240c8
  | 8, 0, 4 => 0x3581801c0b028060040c801c0b1780a168060040c8000070ec0b0bc0a0180170000702c06004193440c70000702c0a018010308870001801c0b028061140170440702c0a0185d0040c801c0b028da0180103088801c4702c0a0185d0040c801c4602c0a018010306180600702c0a0189f0040c80000002c0a0042604c0c60009301c0b028010340c70000702c0a018017040c701c4702c0a0180103033801c0b39c0a168060040c8
  | 8, 0, 5 => 0x1c0b0295d0185d0040c80000b028060043904c0c701c8c11c0b028060040c80000702c5e018010640c7078070ec0b028060040c80000702cae028060040c70440702c0a018450040c834c0702c5e028060040c801c4702c0a018450040c80000702c0a018010640c7000073fc0b028060240c701c0b028da018010640c8000c401c0b028060040c700007028060040403061701c4702c0a018016140c80019201c0b028010980c7
  | 8, 0, 6 => 0x1801c0b0280600461714c0702c0a0180103081824c0702c0a368060040c80000702c63028060240c70000702c0a550060040c701c0b02806004390980c80000702c0a018012680c70000001c0b028010980c60000702c5a018010640c734c0702c0a168060040c80000702c0a368010980c70001e01c0a018010100c70600702c0a018010240c80000702c0a018450306170000702c0a018090304a7000cb01c0b028060040c7
  | 8, 0, 7 => 0x1c0b0285a018010240c814c0702c0a368060040c8000180780702c0a01801701d8b10c0b028060040c80000702c0a0180929c0c701c0b028060042613c0c80000702c0a018010316670000702c0a018010e40c70440702c0a0180103061801c0b028da018010e40c801c4702c0a018010306180000001c0b18c060e40c60000702c0a00c060040c701c0b1780a018010240c801c0b02806004960340c801c0b0285a018e60040c8
  | 8, 0, 8 => 0x1c0b028060042617c0c80600702c0a368060040c801c0b18c0a018010340c801c0b38863028060040c80000702c0a0180144c0c70000b1780a0180104c0c76ac9301c0b028060040c80016d01c0b018010640c70000702c06004090640c70780711c0b028060040c867c5301c0b028060040c80000702c0a984060040c70000754c0b028060240c70000702c2f028060240c70016e01c0b028060040c70001802c0a0180104c0c7
  | 8, 0, 9 => 0x702c5e0285d0040c701d5302c0a018010340c801c0b0bc0a018010340c80000702c0a0180117c0c701c0b0285a018010980c80019601c0b028060040c70000702c630281d0040c701c0b02806114010d40c80000002c060041904c0c60000702c0a018090640c70000702c0a018013440c701c4302c63028060040c80000b0285a0180104c0c70001801c0b028060040c701c0b1780a018010980c80000702c0a01809030887
  | 8, 0, 10 => 0x1c0b028060040d03088800000060070280600404601c4702c0a018014ec0c80000702c0a0189f0040c70000001c0b018010640c601c0b02806114010304a80000b028060040904c0c70000702cda018010640c70000702c0a168060040c70780702c0a018020040c80001801c3b02c0a01801701c0b028da168060040c85801e01c0b028060040c801c4302c2f028060040c80000001c0b028090980c601c3b02c0a018014000c8
  | 8, 0, 11 => 0x702c0a018010240c70004e0600702c0a01801701c0b028da018010240c801d780ec0b028060040c80000702c0a018011a40c701c4302c0a018010640c801c0b0bc0a0185d0040c80000001c0b0285a0044a60005301c0b028060240c701c0b028060040d0640c801c4302c0a018010308880000702c0a018e60040c701c0b02806004090980c80001801c0b028a9018017000d601c0b028060040c70000702c0a018390240c7
  | 8, 0, 12 => 0x5d80702c2f028060040c80000702c0a018012080c7000180440702c0a0180170001801c0b028060240c701c0b1780a018011200c80000710c0b028010980c71e01801c0b028060040c801c0b028060040c12861801c0b02806114011940c80000001c0b00c060040c601d5302c0a018450040c801c0b0bc0a018450040c801c0b02806554010308880000702c0a0040d0980c70016d01c0b028060040c701c4702c0a1cc060040c8
  | 8, 0, 13 => 0x1c0b0bc0a018010306180000702c0a018010308170780702c63028060040c8000073a80b028060040c714c0702c0a018010340c80000702c5e028060240c701c0b02806114010308880000b028da0180104c0c701d6a0ec0b028060040c80780702c0a018010304a824c0710c0b028060040c801c0b028e5168060040c8000076880b028060040c70000702c0a368010340c701c0b18c0a018010306180000702c0a370060040c7
  | 8, 0, 14 => 0x1c0b028060040c2206180019f01c0b028060040c70000702ca8028060040c70600702c0a018010340c80000702c0a368060040c70780754c0b028060040c80780702c2f028060040c80000702c0a0180142c0c7000d301c0b028060240c701c0b02886018010306185ec9301c0b028060040c80000702c0a168060240c714c0710c0b028060040c801c0b02806114010640c80019201c0b028060040c701d5302c0a01801030618
  | 8, 0, 15 => 0x1c0b028da0180103064801c0b02806005840e40c80780702c0a018010640c801c0b0285a018010340c80000702c0a018010300070000702c0a3ec010980c701c4302c5e028060040c80780702c0a018010308880000710c0b18c0a0180c701c0b02806114010e40c801d6a11c0b028060040c80000702c2f0280600488701c0b028060041903061814c0702c0a0185d0040c80600710c0b028060040c80000702c0a019500040c7
  | 8, 1, 0 => 0x1c0b028e5368060040c80001e01c0b028010980c70000718c0a018010100c7000110780b028060040c70000710c0b018010640c734c0710c0b028060040c80000b0285a018160040c73509301c0b028060040c80600702c0a0185d0040c824c0702c0a01801030618001b701c0b028060040c70000702c060040d0640c70007c0600702c0a0180175d85301c0b028060040c80000702c0a0180103064701c3b02c63028060040c8
  | 8, 1, 1 => 0x702c0a01a040040c70001801c0b18c0a01801701c4702c0a018010304a80007801c0b028060040c701c4302c0a018010240c80000702c0a094060040c701c0b5480a0180103061801c0b1780a018450040c8000070bc0a018010100c70780702c0a018010e40c80000702c0a018011200c714c0702c0a0180103061801c0b1780a0185d0040c801c3b02c2f028060040c80000702c0a394060040c70000702c0a019c30040c7
  | 8, 1, 2 => 0xb028060040d04c0c70000702806004040308870000702c0a018010308d70000702c0a168060044a701c3b02c0a018010640c801c0b18c0a018012f40c80000702c0a018010800c70600702c0a018010306180000702c6d028060040c70440702c63028060040c86781101c0b028060040c80000702ca8028060240c701c3b02c0a0180103088801c0b0285a018450040c80000702c0a018680040c734c0702c0a0185d0040c8
  | 8, 1, 3 => 0x1c4302c0a018010980c801c0b1780a01801030f28000070ec0b028010980c70000702c0a018017980c70440702c2f028060040c814c0702c0a018014780c80601e01c0b028060040c80000702806004190100c70000702c0a018390340c70004302c0a0180104c0c701c0b1780a0180103061801c0b02806004190307a80000001c0b028da0340c6560d301c0b028060040c80001801d5302c0a0180170001801c0b0bc0a018017
  | 8, 1, 4 => 0x1801c0b028060041970009301c0a018010100c701c4302c0a368060040c80000702c0a0180103044701d7854c0b028060040c801d7802c2f028060040c80000001c0b0bc060048860000702c06004190306170000702c0a018010340c701c3b02c0a00c060040c80001801c0b028060048870000702ce2028060040c701c0b028da018010340c80000001c0a004260100c601c0b3880a368060040c824c070ec0b028060040c8
  | 8, 1, 5 => 0x711c0b028010980c701c3b02c0a0180144c0c80000702c0a018010400c70000702c0a0180146c0c70015901c0b028060040c70005301c0a018010100c7000000600702c0a004266000075c40b028060040c70440702c0a018010640c80001e01c0b018010640c70000001c0b0281d0040c601da202c0a018450040c814c070ec0b028060040c80000702c0a168060800c70780702c0a168060040c80440702c0a01801030888
  | 8, 1, 6 => 0x15801c0b028060040c70600702c0a2a4060040c80000b0280600413030617000072300b028060040c701c8c02c0a368060040c801c4702c0a018010e40c80000702c060047b0640c70001801c0a018010100c70001814c0702c0a01801701d8b02c63028060040c80780702c0a018010240c80000702c5e0185d0040c7060070ec0b028060040c80000702c0a018010317d70001101c0b028010980c70001824c0702c0a018017
  | 8, 1, 7 => 0x1c0b028020040c66780754c0b028060040c80000702c0a01801030f270601101c0b028060040c80000001c06004190100c601c0b1b40a018010340c80000702c06004190307a7000d401c0b028060040c70000702c0a004260305773500702c0a368060040c8000070ec0b018010640c71381801c0b028060040c801c0b028060042603061801d8b54c0b028060040c80017601c0b028060040c70000702c0a018c80240c7
  | 8, 1, 8 => 0x1d5302c2f028060040c80000702c0a0185d0240c70001801c0b0280627c01701c0b0280600409030c780000702c0a019a50040c701c4702c0a168060040c8000000600702c060041960000702806004090100c70000702c0a588060040c7000070ec0b00c060040c701c3b02c0a018010240c80000001c0b028060800c6000d301c0b028061140c701d5302c63028060040c801c0b18c2f028060040c80780702c0a368060040c8
  | 8, 1, 9 => 0x1c0b2b82f028060040c801c0b0bc0a018010640c80440702c0a018010240c801c0b0bc0a0180103088800000028060040404c0c60001801c0b028060040976dc1e01c0b028060040c80000702c0a004260304a70000702c0a018011ec0c701c0b18c0a018010640c80003b02c0a0180104c0c70000702c0a018014780c70000702c0a018450240c701c0b18c0a018010308880001101c0b018010640c7000d60600702c0a018017
  | 8, 1, 10 => 0x6785301c0b028060040c80000702c06278010640c701c0b028da038060040c80000702c0a01801030c770000702c0a018012240c7000000600b02806004136000075000b018010640c70000711c0b028010340c701c0b028da018012240c800007028da018010100c70000702c0a018010307a71f01801c0b028060040c85800702c0a168060040c801c0b02806004390304a80000702c0a23c060040c701c3b02c0a368060040c8
  | 8, 1, 11 => 0x14c0754c0b028060040c86dc070ec0b028060040c814c0702c2f028060040c80001801c0b028da0180170004e01c0b028060040c70000702c0a410060040c7000073dc0b028060040c70000702c0a018011dc0c70000702c0a018014000c70000702c0a0180122c0c70000702c0a018013d80c724c0754c0b028060040c824c0702c2f028060040c83100702c0a018010308880000702c0a2a4060040c70000702c0a038060040c7
  | 8, 1, 12 => 0x14c0702c0a018010640c80000702c0a0180152c0c7000075e00b028060040c70000754c0b0bc060040c70600754c0b028060040c80600702c2f028060040c814c0702c0a018010308880000702c0a018010d80c701c0b0285a018010304a80780702c0a018010340c801c0b17863028060040c824c0702c0a018010640c80001101c3b028060040c70440702c0a368060040c824c0702c0a01801030888000000600702c0a018016
  | 8, 1, 13 => 0x5d81e01c0b028060040c801c3b02c0a018010340c80000702c0a018018580c7000780600702c0a01801701c0b02806004193440c80000754c0b018010640c70000702c2f018010640c70600702c0a018010640c8000075000b028060040c70000702c2f018010308870000702c0a018010309c70600702c0a018010308880780702c0a0180146c0c80001114c0b028060040c76dc1101c0b028060040c834c0702c63028060040c8
  | 8, 1, 14 => 0x70bc0a03c060040c70005301c0b0bc060040c701c0b0bc0a018012080c80605301c0b028060040c800007028060040d0100c70007c01c0b028060040c70000702c0600419030887000bb01c0b028060040c70000702c0a018012580c7
  | 9, 0, 0 => 0x1c0b028da01801031c0002c0a0180104c0c601c0b0280600409031c0001c0b018010640c601c0b0285a01801031c1801c0b028060040c714c0702c0a01801031c0702c0a018010e40c724c0702c0a01801031c0001c0b028010980c601c0b0280600419031c0702c0a0180103088701d5302c0a01801031c0702c2f028060040c701c0b18c0a01801031c0702c0a018010304a7
  | 9, 0, 1 => 0x440702c0a01801031c000600702c0a0180160000702806004040318070ec0b028060040c70780702c0a01801031c0710c0b028060040c701c0b028060040d031c0001c0b028060040c6
  | 10, 0, 0 => 0x1c0b028060040c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffe000003c0e0e0c7c3e3f003fc03fff00ffff00fff803fff00000000000003c0e0e0c0000000f07070dcce6c0000000000000
  | 0, 1 => 0xfc0003f8000000001c0e0ffff00000000000003fc001ff003c0000ff0003fcff0f8f8f2331903c01f1f383c1c
  | 0, 2 => 0x3fc000ff0000e0e0c00000f00c0c0c3c3e1c03f1fe0383fe0fffc00001ffffc3fcfffcf0fc780003fffffff00003c1c1c300000
  | 0, 3 => 0xff3f3f3c3c1e3ffffffff80000000003801c0f8c3c3e31cc8cf9800f38f8f233193fc31c1c37339b0ffffc03fff00c000ffffffffff
  | 0, 4 => 0xf00c00001c0e0fc3f1f1f383c1c00000070000e63fffff1ff8fc1c00000000000000000ff00fffc03000003f0000fe003c0000070383
  | 0, 5 => 0xfffc03fc000ff0000001c00039800fc7c70fcfe6ffc0e01fc7c01ff0ff83831f0f8c000fffff80000f0f0738cdcc19c3ff00ff0003fc
  | 0, 6 => 0x3fc001ff003ffffffff8fc7c0f0000001c0e0fc0000030703870f00000000000003c1f1f3f3f9f000003fc000fe3c00ff00000000
  | 0, 7 => 0xff0000000000003c0000000000f00c000c3c0e1fc030000070f87fffffc001ff0000001c0007300000000070000e60000fffff8cc64
  | 0, 8 => 0xf03ff831fff8c03cff0007fc00fffc7070dcce6c03c000000000000f3fc70dffe6c3fc00fc0003f8fffffc0ffff01c0000000070383
  | 0, 9 => 0xf000007c00007003cffffffffff00007070dcce6c000e0e0c7c3e30003ffffe3f1f03c000000000000ffffc001ff000000001c07039b
  | 0, 10 => 0xf0fc0000000003c0000e00003e000f070001cce0c0001f1f383c1cf003ffffe00ff00001c1c3000000003ffffe0f073c3f1fff383ffc
  | 0, 11 => 0xf07070c0c063fc0e0ffc7c3ff00000380000f8003c001c07039b0f0f8f833f3f8ffffe0e0c7c3e30f0383831f000003c1c1c37ffff
  | 0, 12 => 0x3fc000000003c0e0e0c003e000038f8f2331903fc0000000000f0f073fcdccfffc3c1f1f38301c00f00000000003c3c1c1f37339f
  | 0, 13 => 0x383801f0f8c000ff0007fc00f00003fc1c0ffffff00ff3003fffffffc0ffff01c000e0e0c703e300007070c00e60000e00007c383
  | 0, 14 => 0xfffffc7ffff07c3ffffe0ffffe300f07070dcfe7c3c0ffffffffff00000380000f8003c1c1c373000f0000070000e63fc3fffff8fc7c
  | 0, 15 => 0xff03838f03019003c1c1c3733ff0ff3ffffffffffc00fffffffffffffffc03fff00c3ff0000000000fffc03ffe00ffc000ffffffffff
  | 1, 0 => 0xfffc00001cce6c3fce0e0c7c3e30f038f8f3f3f9fc3c1c1f30301cff0c0000033190000ff00fffc03f0000000000003c030003080004
  | 1, 1 => 0x3fc0000003c000e00703e30f0000000000003fcfffcf7fffb00fc7c00e0f000000ff1c300000f00c0c0c203013c000000000000
  | 1, 2 => 0x380001f0003fff00000703830f0380001f0e0ffffffe3f8fc640f03ffffff0f8c000001c000398ff0f8f8f200000000ff0007fc03
  | 1, 3 => 0x383831f0f8c3ffff1cffff9b00f07000dcc00fc00000000000000f00070000e63fff1f1f383c1cff0000000000000000000070383
  | 1, 4 => 0xf000038c000193c0000ff0000000ffffc031ff00fc3f1f1f3ffffff00003ffe00ffc3c0e0e0c7c3e3ff0f8f8f2001900000000000000
  | 1, 5 => 0xf0f8f8f3f3f9ffff1cff3733fff00fffffffffffc0000ff3803fcf0000000000003fc0e3e3c0cc64000003fc000ff3fc3e3ffc8cffc
  | 1, 6 => 0x3ffffe00003c00fffff800000003fc001ff00000000e00703e3fffc00001f0ffc000fcfcf0000000f07070dc0e0fc03fffff80c04
  | 1, 7 => 0xff0f83830301803c0e0e0c7ffff0f0f8c0323300003c00000703830ffffffffffffc000e0ffc00000f0fc7c7ce0f00003c1c1c300398
  | 1, 8 => 0xff0c0000000003fff00ff0003fc0003ffffe00003c00fffff80000000003fc000fe3fc3fffff8cc64ffffff8ffff19fc3f1f1f383c1c
  | 1, 9 => 0xf0fc7c70c0f0603c0000000000000f0707cfcce7c3c0001c000398f0fffffffffffc3fc0000000000f00c03fc000ff3fffe3e3c8cc64
  | 1, 10 => 0xfc7070fcce6c000ffffffffff000000001c0e0c3fcfffffff3fb00f3fffffcce6c000fffff800600f0380031f000c000e01c07c39b
  | 1, 11 => 0xf03ffffe0000003cfffc37fffbfffc00001f0f8ffc3e3e3cfcfe70f0383830301803fcfcfcf7f3fb0ffffc03fff000000ff0007fc03
  | 1, 12 => 0xffff83ff1f0fffc0000e00003e0fffff3f3dfcfec000fffff803e0f00003fc000ff3ffcfcfff7f3fff003fc001ff003c3f1c1c303018
  | 1, 13 => 0xf0f83831f3f8c3c0e3e3cfcfe30003ff83000003fc3e0e0c7c3e300f000000000003c0ff0007fc000003f3f3c00fe3c3ffffff8fc7c
  | 1, 14 => 0x3fc001ffe0ffff00000003fff00003fc000ff00001cff30000000007070dc0e6ffc000000000000fffffffffffffc0000ff0003ff
  | 1, 15 => 0xff0fff8f3ff190000fffff8cc000ff3ffffe0000003c1c1c37339bf0fc7c7cfcfe7c03c0000000000000000001c0e0ffc3e3e3c8cc64
  | 2, 0 => 0xff0383ff030ff3fff00fff803fcff0f8c0f2330103c0e0fcc7c3fb0f0f83831f0f8c3fcff1c37ff9b0ffc000000000003c1c00073000
  | 2, 1 => 0x70701cce6c00000e00003e00f0383831fff8c3ffff00fffc03ff0c038f200193fc3ffffffffff0ff3ffffffffeffff000007f3fb
  | 2, 2 => 0x3ffffe00fe3c030000000c04000003fc000ff03c0e3e0cfcfe3000003ffe00ffc3c00000000000000003f01c0fec000ff003ffc00
  | 2, 3 => 0x3fff01fffe03ff000007fc030ffffc03fff00c3fcff0007fc00000000001ffffffff1c1c3030180ff3f0001fc000000fffff80000
  | 2, 4 => 0xffffffffffffc000fffff8fc7cff0c7070c0000003c1cfc3733fb0003ffffe00073fc3e3e3c8c060f00ffc0c3ff013fff000007ff9b
  | 2, 5 => 0xf0000000000000000fffff800000ffffc03e3f003fc0e0e0c0c06000f3fffffffe6c3fce0e0c7c3e300f07c70c0f063c03e3e3c8cc64
  | 2, 6 => 0xff0ffffffffffc000e3e3c8cc00f0fc707cc0c073c00ff0007fc00ff0f8f8f3ffffc3c0e0e0c7c3e30ff3f3f3c000003fcff00f7fc03
  | 2, 7 => 0x3fc03fff003c0300000000000ff000001c0e0fc0000ff0003fcf0fc007ce000703c0e00007c0000003ffffe03013fff0000070383
  | 2, 8 => 0xffffff3ffffefc0300ff0803fcf000000c000010000fcfc07f3f80ff000000000003ffff00fffc03
  | 2, 9 => 0xff03ffffffffffc00001c000398f0f3ffffffffffc3cfffff800000ffc0003e0000c000ffe007ffe00003fc001fffffc000000070383
  | 2, 10 => 0xff0003fc000ff00001c1c37339bf0f07070dcce6ffc0e0e0c7c3e3f003fffc1ffff3c3c00ff0003fcfffc007c0000703c000e00003e0
  | 2, 11 => 0x383ff1f0ffffff00e300006400f073f0dccfeffc0ffffc7ffff0f000380000f803c0e000c7c0030003fffffc0e0ffffffffff339b
  | 2, 12 => 0xf0fc7c0000f0000000000000000f0fc0000000003c3c0000000000f0fc0000000003c0000ff0000000ff07070dcce6ffffffffffc3e3
  | 2, 13 => 0x70000e6003cfffff800000ffffffffff00c03cfffff800000f03ff83000003fffffe0c7ffe300f3f3f3dfcfec03cffffff33fb
  | 2, 14 => 0xfffc7070dc0e0fffffffff803fc0ffc00000000003c0ff00c7fc03000383831f0f8c000e0e0c7c3e3f0fffc7cfff073c3c1c1c37339b
  | 2, 15 => 0xfffffffffffff3fc0e0e0c7c3e300000000000003fff00e00003e00f03ffffffff8c3ffff0007fc03fff383831f0f8ffffffff07fffc
  | 3, 0 => 0xf03ffffe301803fffffff80000000070001cce0ffff001c000398f00383ff1f0ff3c0303ff080ffcf000038c000f90000ff1ffffc1f
  | 3, 1 => 0xf073fcdccfec03cffffffffff0f038f83033183fffffffffff9bf0f3fffcdffffc000fffff80398f0fc03fc000ff003cff1c37fc18
  | 3, 2 => 0xfffc7070dcc000000fffff803980003fffffffffc000ff1c37ff83f00073fcdccfffc3ffffff83c1cf003ffffe00000000e0e0c003e0
  | 3, 3 => 0xf0f3fffffccfffc00fffffffffc00fc7c7ce0f07003fffffffffff0ffc000000000fc3c1cfc3733fbf0fc7c7ce000003fce0fcc7c3fb
  | 3, 4 => 0xf0fc000000000003c1c00373003000383831c0e0c000ff1c37ff9bfffc00001ff00ffffff1c37ff9b0f03fffffff003fffffff37ffff
  | 3, 5 => 0xff0003fc000ff3c3f00000000000003ffffe00ff3c001f1f38001cff03ffffff0ffc03ffffff83c0000f3fc00dff00c3c0ffffffffff
  | 3, 6 => 0xfffffffffff003c3cffffffffff000383801f0f80000000000cc64f0038fff233ff003c1c1c37339b0003fc701ffe6c3ff0000000000
  | 3, 7 => 0xf0fc007c00007003fff003ffc00ff0383ff000ff03c0ffffffffff00f00000000003fc000ff0703fffffc00701c0e6c03cffffff3003
  | 3, 8 => 0xf03ff831ff18003cff0007ff83000003fc000ff3fff1cfc3733fbfffc0380000f8003cff00ff3003f0fc000000f073fff00ff000398
  | 3, 9 => 0x3fc000ff0000ff1c07ff980003fffc1ffff03ffe000c7c003ffff80001f0e0c000001c000018f003ffffe00190000ff1c37ff98
  | 3, 10 => 0x7c00e0f0003fcfcfcf7c3e30ffffc03e00003ffffffff803980003ffffe00ff0000ffff07fffcf0038f8c033193c00001f00001c
  | 3, 11 => 0xf0070001cce0fc00fffff8001c0f0383831f000fc00fffff803e0f0f3fc001ff00003c1c1c303018ff0383fc1f0ff0000000007fc03
  | 3, 12 => 0xf00003fc1ffffc0001c1c073398f0fc000000000003cfcfcf7f39bfffc03fc000000000ffe3cffc640ff3f3f3dcce6c000ff1c37ff9b
  | 3, 13 => 0xf003fffffffffffff1f00383c000f0383ff1f0ffffffe000c7c003f0f003fc000ff00001c1c37300000007070dc0e0c3ff0000000000
  | 3, 14 => 0xff3f073dfce6fc00e0ff07c3ff0ffffc001ff000000ffffffffff000003fc000f803c30000c80000fff3ffffdffffffc30000000000
  | 3, 15 => 0xf0fc7070dcce6c3c0fcfcf7c3fbf000000000000003cff1c07ff98f003fffffffffc3fcfc00f7f003f0038f8f200193c3c1c00073000
  | 4, 0 => 0x3f3f3dfcfeffff000000038000f3fc001ff000000e0e0c7c0000003fffffffffc000ffffff339bf0fc707cfcce7ffc0ffffffc3e3
  | 4, 1 => 0xffc7070dffe6c3c0fcfcf7f3fb0f03f3f31fcfec03f0000003c000f038f8f230183fc0e0e0c7c3e30003fffffffe603fcfc1c37f39b
  | 4, 2 => 0xfffc00000000000000000000380f0fc03ffe00ffc3c0e0e0c0c06000f07000dcce0c3ff0000000000f0f00000000000000fffffffc03
  | 4, 3 => 0x7070dcce6ffffffffff038300f073fcdccfffc001cff3703fff000038c0001903c0ffe0c7fc00f00383ff1f0ffc03c0000000000
  | 4, 4 => 0xf0fffc001ff003fc0e0ffc0000000000003e0000c000ffffffc3e30ffc7070dcce6c000fffff803fffffc007ce0007003cffffffffff
  | 4, 5 => 0xf0ffc03fff00fffce0ffc7c3fffffff3ffdfcffc0030300080c00ffffffffffcfec0000000070383f0f3ffffe00ff3fc300ffc803fc
  | 4, 6 => 0xf003ff8c1ff193fffe0e0c0c060f0fffffffffffc3c0e0e0c7c060f003fffffff003c3c1cff37339bf003fffffc0ffffff00fff8007c
  | 4, 7 => 0xff0c038c000193fffffe007ffe00ffc00001fffffc3cff1c37ff9b0f03ff83ffff8ffff00fc0003f80ff07070dcce6ffc00000000000
  | 4, 8 => 0xff3ffffff0f8ffc3fffff80064ffff8383000f83c3cffff07fffc0003fc70c00e6000000000003ff00fc0000000003c3ffffff80000
  | 4, 9 => 0xf0383ffff0ffc03c1cff37339bfffc03fc1c0ffc3c0e0e0c70383fffffc001ffe0fc3f0000000000fffc0000000003fc0e0e3c7c3e7
  | 4, 10 => 0xff0000701c0e6fc3f000000001cfff000000000003c0e0e0c0c3e0000000001c000ffff0303080c04fffc70701cce63fffffffff33ff
  | 4, 11 => 0xfff3f3f3dfcfefc00e0e0c003e0fff003fc000ff000000e3c800640003fffffff003c0000ff00001c0003fffffffe0ffc3fffff80000
  | 4, 12 => 0x3fff0000000000fff3ffffffcffc0000303080c04f003fffc1ffffc3ff0000000000000003fc000e63ffffffcf7fffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x888bffffe80404bc4e4e4d7c3e3f2209249480946eee00b6f80353f221276c055bf0bc4e4e4d6834311f0f0f1dcce6f3339292aca800
  | 0, 1 => 0x44476d2417f2b0c8848fc0153f8011090915c0e0ffff9292acaa524447fd241ff2b3c8849ff0157fcee0f0f0e233190bc4898984964e
  | 0, 2 => 0x322127f4055ff2222f6f6fa0101c11c9c9d7c3e1c8b352e4296be07774000017fbf9fb9dbd9a0fc7ccccffffffff6b447c3c3c762313
  | 0, 3 => 0x3ee3636283c1e3ffffffffeab53231193915d0f8c70b8a3c899b9811f145449198dbb83aeaedb99c90dded803faa00c0006d6d5355ad
  | 0, 4 => 0xc11c98997c2e0f43b1b1b283c1c502125f4055ef373b9b1ba8bc1c72212764055bf1111ff4957fcad722127f4055ff047c3434772393
  | 0, 5 => 0xffff6ffeb7fff9c8849fd0157fc11fcf8f1fcee6f74cad1bd6941fd0edd9d9eda6c6eaafffffa0351e3d1d70dd9919c377db6dadfdae
  | 0, 6 => 0x7667ff641ffbf3fbbdbdba8fc7c2f1292935e0f0f04425275707876f564a0212a90847c3d3d77379ff22127fc055ff3eaaffdbab56fc
  | 0, 7 => 0xfffe4a4ab2a94b77f9292acaa12811890997c0e0d0452424570f87ffffff6ebffbf9111ff4907fcac102020f0044e62222fffffa4525
  | 0, 8 => 0x6f57ffb75fffbd57dff5927febefffefafbfeef6d57d921024aa1255f7fdf5dffefcffcd8fca5f3fa8dded80bfaa00cccc24b45703d3
  | 0, 9 => 0xd020246c00507047c7d7d7777bf0000b0b14c46248c464e45743e3000125240150b0bc480808482420dded802baa00844c2c3c57139b
  | 0, 10 => 0xd0ec4848a0a043c8849ff0157fc11f0f0f1dcce6c000090900140cfaabffffed5ff6222bebefa0101888bffffe85437cbb5bff297ffc
  | 0, 11 => 0x10e0606080c063fccedffd7d7ff22010390050f8047c3c3c77339b2f1f9b937f2f8fffff6f6ffebf32f1393935f0f8c47c3c3c7777bf
  | 0, 12 => 0x4447fd241ff2b0bc4e4e4d7c3e300010504011090ffc9090a4a252f3f1f7fddddfff43a1b1b28341c11f0404090884b47c3d3f77379f
  | 0, 13 => 0x271393915f0f8d519ff5907febcf331b7fd5d5ffeeee00b6f80353cddedc0ffab01cac4e4e4d743e310a0f0f1cc4e64144e46457c3a3
  | 0, 14 => 0xddfefc6ffaf07cbf7f6e4ffebe311f0f0f1dcde7cbc4ededd7d7ef620127b4055fb047c3c3c77339bf22127fc055ff3b83cbcb88dc6c
  | 0, 15 => 0xee03070e03119047c3c3c77339b3ff3f7f7dfdfffc886dff5357fdfffeda4bfaa94c3779200aca802baa802dbe00546222fffffb55ad
  | 1, 0 => 0x7774000016eb68ffcf4f4f7e3f32f1397975f1f9f438191b20341c660400000331900002400520001faaa4a4aa009420020002080000
  | 1, 1 => 0xc00127fc0556b0bc4e4e4d7c3e3af9a4a4ab20909ffdfffdf7ffff00cc4800a0a002222fffffa0101c00c0c0c203013c880092000250
  | 1, 2 => 0x4447fd241ff2b3fffb6b6ffabd32f1393935f0f8fbb3d3c3a8ec64af9bffffff0f8c44c2c3c57139bee0f0f0e222101155ff4957fcaf
  | 1, 3 => 0x191914d068477fbe3cffbb9b01d0d001d8800fd99929204aa5011f060f094ce6bfff9b9bacbe5efffe4a4ab2a9488c424a45703c3
  | 1, 4 => 0xe201070c011193c8849ff0157fc0dded803faa00f43b1b1b297cbcf22127fd455ff7bf7f6f6ffebe3ee0f0f0e233192222b6b6fa0101
  | 1, 5 => 0x2f1f9f977f3f9ffffffffffffffc00dbdbd6d76b7c8849ff0157fcf330024810094bb81c3c380cc64000125b40556b3f8bcbff89dffc
  | 1, 6 => 0xaa8bffffe80d07eaafffffb57fd4557fd241ffab98c46ded5757ef7774000017fbfa222fefefa010111f0f0f1dc8e4f223fffffa0d05
  | 1, 7 => 0xee0f0b0a232180bc4e4e4d7d7ef0c0e080222200157db63477ab930ddffdb7fff6be222fffffa0101d0ec6c6ca0f07047c3c3c77339b
  | 1, 8 => 0xee0e0a0a222102eee00b6a8035298abffffe80c47eaafffffa0351b22127fc054fe3ba3fffffacd65efdfdf0ffbb19c408090900141c
  | 1, 9 => 0xd0ec6c6ca0f070fcc809084825211f0f0f1dcce6cfcc88bc8593dad0edfdfdedf6f6ffe9292aca252f22d2ffc257ff3fffd3d3acee76
  | 1, 10 => 0x11f8f0f1fcce6d111ff6d57fdad113090d15c0e4effefffffff3fb99fbfffffcce6eaa2fffffa41610d1290035a000d54ced7d57d7bf
  | 1, 11 => 0xaf9bfffffa0d0ddfdfffd77ffff7774000017abcbbc7e7e7dfcfe72e030302030180ffcfcfcf7f3fb0dded803faa00d111ff4907fcac
  | 1, 12 => 0xffffffffffffffc8840f60143f0fffffbfbffefeeaa2fffffb43e1f33127fc155ffbffcfdfff7f7fff667ff6c1ffbf343b1a1a283818
  | 1, 13 => 0x2f1793935f2f8fbc7e7e7dfcfe7888bffffe80407bc7e6e6dfcbe333f04240908949bd5ffc987feee3aa3f3f3cd4fe743b5b5b287c3c
  | 1, 14 => 0x4557fdb55ffebcccc0000000252feef6ffeb7fff2222fffffa010111b0f0f1dc4e6ffcc80928482520dded893faa40fc8849ff0157fc
  | 1, 15 => 0xee4fff2e3ff3b2222fffffa0101bffbfffffa8d4f77fbebeffbb9bd1fcfcfdfcfe7e67e9292ac2212231193915d0f8f303c34388cc24
  | 2, 0 => 0xfe2327fe075ff2eee00b6f80353cc0e0c0e223010fccecfcd7d3fb2f1f9b937f2f8dffdfffdf7ffff4ddf6d26b7f2b847c3c1827329a
  | 2, 1 => 0x1170f0f15cce6cc8840f40143f02f1393935f0f8c0442400520003aa08020a200103b83efefdbddedfffffffffffffdddd000005fafa
  | 2, 2 => 0xbaabffffed4fe50010000000c04400125b40556b0bc4e4e4d7c3e300000091400407bf79292acaa423331b3f15d4fed111ff4907fcac
  | 2, 3 => 0x7667fff41ffff0155000004a8020cced803eaa005ffdffd9a7fefe000000000552b3fff9a9aacba5a3ff3f3629fcbea266fffffe0303
  | 2, 4 => 0x555b5b55ff6be222fffffa552dee8efafbea2505cfc7dfd7777ff888bffffe80407b83c3c388c860c44ffd2c3ff2b1ddd000005fefe
  | 2, 5 => 0xfeee4a4ab2a943377fffffeab030cce4802a2a003b80c0c280c060ddfffffffffefdffdf6f4f7ebf350e46c6480f0730034343084c24
  | 2, 6 => 0xaa09b7bf6d57b7303c3c388cc24d0ec6c6ca0f073fbbffdbaffefcee0f0f0e2773b0fcce4f4d7c3f33ff3f3f3da8d4c375b600f6a803
  | 2, 7 => 0xcced803faa00700302020808003ff2d2d3de8f4fddddbff05fffe90a80048a00040bc4e4c087c2e2888bffffe81415ddd000005aad2
  | 2, 8 => 0x4556480012a808c8800900002503ffffbf3ffefefc8a49ff0957fcc000040c001010d98fcfc07f3f87ff64a4292a949377ff49fffcaf
  | 2, 9 => 0xff33b7ff5f5fffc8808be0113d8ffffffffffffffefefffffe235309980003e0000d991ffed07ffec4447fd241ff2b3ccc24b65703d3
  | 2, 10 => 0xff3327fe175ff84082c3c531399f3f0f2f9dccf6ffcce4f6d7c3f3f667fffc1ffff3cfc59ff2577fefffe6e6eb2f978bc4c0e485c3e2
  | 2, 11 => 0x1b5b54d56b7fffd3d3acee7633f1f3f1ddcfeffddffffd7ffff6f576fb617ffb8bc4a480d68243899bfffffc0e0ffffffffffbbdb
  | 2, 12 => 0xd0ec6c6ca0f0700440000040202d4ee4848b2a043cfc1092242252f2ec4a48a0a943c8849ff0003503ff2f2f3decf6ffffffffffebf3
  | 2, 13 => 0x20b004462267efffffe23138ddffffffaa40f77ffffffeab136f57ffb75aad0ffffffffffffff11f1f1f1ddceeeefeffffff73fb
  | 2, 14 => 0xfffefafbfeaf4ffffffffffffff4dde4802b2a008355b600d6a803080393934d068404464645743a3d4effd6cbff2f3efebebeff33db
  | 2, 15 => 0xfffffffffffffffccedffd7d7ff10200040000843fffdbffadfffeefdfffffffffbd155ff4907fcaefff3d3dbdf8fcffffffffaffffe
  | 3, 0 => 0xae8bffffeb0586377fffffea9030150f0b15cce2ffff9abeadbbdafe23b7ff5f5ff7c8b4bff095ffce201079c051f900002d0952140d
  | 3, 1 => 0xb3f1f7fdddcfed57dff7d77ffbf6e070f06033193ffffffffffffff7f7fffddfffff62afffffb57bdf2ed6ffca5fff1539ff5927fcbc
  | 3, 2 => 0xfffefafbfeef6e62afffffb13992201b7b54d5fb5175ff7d77ffaff221b7fd4d5ff763bfffffa3d1dfeeffffffaad44a80e4e4d343e1
  | 3, 3 => 0xfbfbfffffddffffbbfffffffffd00cc6c24a0f0300337f6d7b7dad0110000000000bcfc7cfe7773fbd0ec6c6ca0a040ffcfcfcf7f3fb
  | 3, 4 => 0xd8ee4a4aa0a0400743c0877308b091393935c0e0d111ff6d57fdadfffe4a4ab2a94bfffffffffffffefdfffffffffbffffffffffffff
  | 3, 5 => 0xffbb6ffeb75ffb47f12122c2a12888bffffed56b742a1b1b28141cffbbffffff5ffe233fffffa290145d7fd25dff2bebe6ffffffd7ef
  | 3, 6 => 0xffffffffffffffcfc7dff7777ff260393901f0f800000000004424f22127fc055ff0cfc3cbc7733db5577fdf55ffefcbf79280acaa42
  | 3, 7 => 0xd0ec6c6ca0f071133ff492ffcacff33b7ff5f5ffdbd5ffedd7ffef10e04040808043fccedffd7d7fffffefafbfeef6e276fffffe2103
  | 3, 8 => 0x6e47ff261ff3b157dff7d77ffbf800127fc0556b3ffffefefffbfbffff4bdab7afc8276b600fe20035064000000f073fffdbffadbbda
  | 3, 9 => 0x102125f4055ef1519ff7d07ffbc4447fdb41ff6b0377b600fea803ffffdbdbffafcc4080818001018ea8bffffe91595539ff7d77ffbd
  | 3, 10 => 0xffcfcfcf7e3f30dded803faa00ffffffffffbbdb0001b5b54d56b40006d6d0355ace6070f0c033193408495b0154bc
  | 3, 11 => 0x6f56fab35eef2f62afffffa151d0d1393935a040feaafffffb43f1f7f7ff6c9ffbf847c181824321aff33b7fe1f5ff80000000000000
  | 3, 12 => 0xf22127fc055ff04183c3c07339890a80048a0004077cfcfcf7f3bbffff6ffeb7fff9111ff4907fcac3ff3f3f3decf6c0006d6d5355ad
  | 3, 13 => 0xfaabffffed5ff7fff9292acaa522f13b7b75f5fbffffb692feaa53f7f76ffc97fff80303c3c7731890190f0f1dc0e0e3779292aca802
  | 3, 14 => 0x1df2f0f3dece6fdccedff57d7ff4ddffd26bff2bb333fffffffdada20127fc050f802020000880000fff7ffffdffffff8b8292888a50
  | 3, 15 => 0xd1fcf8f9fcee6cfecfcfcf7d3fbd020004800004157dff7d27ffbef667fffd5ffff4374b400f6a003ea0b0f0e211193cfc7ddb2776fe
  | 4, 0 => 0x1b1b14d46a7fff92b6adabd2ddffff6ebffaf8300e4e4d7c1a10111b5b55d5ebc0006d6d53118991f8f0f9fcce6ffeeffffffc3f3
  | 4, 1 => 0x15f4f0f1deee6cbc4ececd7d3eb3f73f3f35fcfec0110000002800ae0b0f0e230183fddf6f6d7ebf3dceffffffffef4ffcfcfcf7f3fb
  | 4, 2 => 0xddfe484ab2a048000002401038090a800d9e00444b80e4e4d2c16101d0d091dc8e0c2660000a80002fbfa4a4ab0894a222fffffa0101
  | 4, 3 => 0x40f0b15cc627fffffffffabd311f1f5f5dddeffcec7dff7757fff221074c0119d1bd5ffedd7ffeff221b7fd4d5ff40741000242002
  | 4, 4 => 0xd4effd6cbff2f3fccedffd6835300000001400006222fffffb41a11dfef8f3feee6e222fffffa0101fffe4a4ab2a94a67effffff77bf
  | 4, 5 => 0xc0e98036a2007ffcfdfff7f7fffffffffffffffc0030200080800ffffffffffefec0002424530181fbfbfffffddfffe8a49ff8957fc
  | 4, 6 => 0xe647ff2c1ff3b3fffd2d2acea7290a9b5fded56f4b80e4c087c0e0feeffffffffff7cfc7dff7733dbfbbbfffffd5ffeeaa0092a80050
  | 4, 7 => 0xee0f0f0e233193fffffffaffffe0554000017f2bbdfdffff77ffff2f1393935f0f8ffffdafeadfbfabffafafbfecf6ffdd929284aa52
  | 4, 8 => 0xbffbffffff8fceaa2fffffa0141ffffdbdbffafcfdfdffff27fffe50a3fdf5cd5ef4000000000000000cc4800a0a00363bfffffa2911
  | 4, 9 => 0x2f1393935f0f8f47c7dff7777bffffffffffffffcbc4e4e4d783c3fffffffffffffd4190000002810feee4a4aa2a143bc4e5e7d7c7e7
  | 4, 10 => 0xff32b2fb5e4f6c4080000000010fff2424a928948b80c0e481c3e00110900158000ffff9393acae56fffefafabeef6bfffffffffffff
  | 4, 11 => 0xfff3f3fbdfcfefeaaf6f6fb43f1fff367fe97dff800000000000000001b5b54d56b740849ff00151ccddffffffffebfba3fffffa8941
  | 4, 12 => 0xccc0000000252fffbffffffdffc0000101000404f777fffd5ffffc155000004a802902127fc044e63fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 615 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 615 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 615 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 615 then wireAt i else 0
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
  | 5 => 25
  | 6 => 971
  | 7 => 2139
  | 8 => 414
  | 9 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe4e08ca8c95fd44fbf26b794b70c6e50b1246b91aff1a70aa57375a9a1205cad9f5064f8934a8b977c633032732cf70b6d29ca324f0d2cc04ac790a74aa1c2b64714d99d3fd739c9359e1d0e330b874f28d26a9423215edd19bedb5b0d653a5606e81962
  | 6, 0 => 0x9505c5109249633091e0d8109192ae2091347c2090c865308b1ac4b08af3e3908812388087033770857703a0811f00b07fa605607da2fa307cb9f5807c877ec07bd359107aa7fb7073be7b2073aefbb06bd083406b75eff068d9639064eea5005bfa71805be090d0599f577055be6bc05589453055858fc0545809f053b8f1f05250bde04f7e0af04abac710496dc23047a9fd7047955ed046f64ed046d654b038fb1330385567e031bd451031b523502e5fba902c8330602c7ffda02ae25ba02a7ba0a02a1904c02788fab0266df0302246eac01ea4fd101e74cfd01afe7dd012ff42d00f69ded00d0dd7a00cab79800868dd00078cc78007680b40017a2ca
  | 6, 1 => 0x127d842212726480126e9a6d124a623f12376b5d122a83a8121b0c60120a6ea412068d8311fce53411bc4f4a117898d31176cbb3112c9ff1111494cf10e27afa109ec9b9108a1af91082cbb2105303db10098bac0ff0f4990fee3f270fae014b0f977dd10f714d250f6f1f280f4a9ed80efc53a20ef6e7f70eee9e910edb48220eb278a20eaeaff50e9b073f0e60ab480e28cdc00e1344030dda9e7e0dbaf81c0da9974c0d81cfbe0d5da4f10d3e29a80d1f18640cd209ac0cc5fe690cbee0020cb1ac660c8b9a890c89f69a0c5e2eab0c5aa6700c16835d0c1210910baf0eca0b51de360b45dc570b1aacb90af0dc290ae65f740ace4f1b0aa37e6109c47c66
  | 6, 2 => 0x1d9aaf7b1d6bb3131d4a28c41d44f6541d210d101d0b9d411cfbf7961cde1a011c99f76d1c9152101c059b521bf6e47d1bd940e81bd87bd41bd56c931bcc8b521b965abc1b806d4b1b4c9bc21b2c98241ae9035f1add90fe1ad7e6741a286edb19b2fbb5199b7585195b25d2192072b918d4bf0118c0fc03185a302218379b57182614751823cbbd181df62f1819e30c180d0b5a17b8c37f1765463316de07a516c5f5b515f171e415ec24e115e82b8515e7169a15e2aac015c282bd1507b5db14afae2f14aedec114a22137146021ea14575506144e476414124a6014056b1e13fb5fba13b19e371343013d133579c612bc32ee12a3975612984980127ee6ac
  | 6, 3 => 0x2b99062f2b9484fe2b7ac5c32a9e88322a7879ec2a23a0a32a069d6c29d6a6762938846e29262ae628e41e4828e09174283c533c27d67e0327aa6659279f9ce8277009b1270a370a26e1a61526df316e2696cd192682d3f5267a12fc26655ebc2630013825f1512625bf307525ba09c225b78d572587b699256d06e82522201a2516f88a251471832510a190247e902e246c70752426c46023f54c262370537622eb840022a147af222ae47a2201574f21f0216b21d43c0d2193f29a218baf18211027102065b63a205df0cd202ef17b2028bde8202033551feb9c9e1fa107671f10b2af1eea31691ead79921e4916161e3e87d91e1bb2421e0336811ddecc8b
  | 6, 4 => 0x34049af833b204ef337548c733434018332c93d832ffa23932fee7de32f6a1ac32e2d3cf32e1118d32de5cd732bec770329922df32923a4e325ecdeb31f72d0531cb669431a31aed31878ca2318678c1315d7294313d9ecf30f29ab830ee3aa030888e8e306a9c40305c44d8300dbe782ffb5c4a2ff24ba02fd7d1af2fc513c22f9770d32f94b36b2f77b87e2f61802e2f5697822f0db4fc2e96c0172e77f2272e6d16ee2e5cc5d52e3bc4742dd847892da33f072d9a42282d9169df2d50f19a2d22e2a12d0ce7d32ce6f9642cc42dc72cb7294d2c6401352c2c09852c21b72f2c19e99f2bdc6bb32bcd0f552bbc3f432bb88b212bb4831d2bb0dd5b2b9f2952
  | 6, 5 => 0x3f885f2b3ef0cd6b3ec0ae013e8dc8e33e69804a3e5fff7f3e2cd3fd3e0e5c4d3de099023d9da47c3d7c84db3d3804993cf7e42b3c99abaa3c04834f3bfaf88a3bd2a44e3bc159773bc0a95d3ba4300f3ba3f87d3b968f4f3b800c9b3b780c043b5576f23abcca7a3a8f6fcb3a85b26e3a61fa083a3cdaea3a0fd8d83a04d80039e60bd039e0ee1539c51cb6396b74a339633e7c3933074838f2a1b238cb927d38b10bfd387985ce38577750381d48c137d1049c37af974a37abcd053769347c376502873714d04c36fd4a823644bd753609ab3635f55bfe35beccfc357856083560835c3559e03835565c16352e85c6350f4c2d34bc1e20340f18aa340aa30b
  | 6, 6 => 0x4ab48e7f4a7e9cb04a62e10f4a58fd3f4a4f99d64a0c602749c17be649b1529e497f4bc74920c894491af83a48fe86ef48f96d0548f0784248c6e59e48af503648ae0bb3485f1ad2485b8384484e909f4830839d482ee7794819b5bd47b8940a4779401e474446ba474145b9470a8a534608557445fa7632457aac26453f0592450dc3b844fa30dd44d5bfbd448ef41c4455c3e543f14ada43d2d87f43b0e24e43797ccf435caf9d433ab8da42df1e03424d505c4233b06841e4e9c041d68cc541a50d56419b7f0541913f2f413efdac413b83634123cb7840e5f5de40dd1a2640938e20407fcb79405e7a2740428fd5403754eb403070c63f9e047f3f96b0cf
  | 6, 7 => 0x55df089f55c0e06b55b220205593fbea55850e565576bb5a55201a6754d710ab54c4c2395496d9ae54837ddb546b630d546a674b545bb3445458b894544bedc554273b79541106b45405b82853eec0d553ee047353ea6f5953ea6bdb5377d06e535239fc52ff57d252f9d5f352c9d5c65280530a525a3d68521de45f521d411751c63c40518984e9515969d6510a643650e4e3d750c67a4e50abedcf50302d284fbfc0604f4300284f3cd4db4eef8a124ec810d74e8422ec4e7666c34e5a16ca4df273a64d73d5954d4ff8064d1487344cb00cc94ca9bc834c964f614c8530e64c633e9d4c5a03754bf17ef24bd6e6e54b86bad04b58830a4b0f26544acb44b4
  | 6, 8 => 0x668ebf1e664b3478660f819565d824d665c1f84c65a5976b65a0385c656565ec64bda5556455e7ab63ee232c63d581d662dda4c9626d9f73626387336252855f622168a761eb108261e6d7ca61c8341961bf1d306136978e6122446d60dc25f660d528e860c124e06090835960656626606366dd6018255a5ff3582a5f69e9455efdf8595e88f8395e3eec6c5e1b86215d12a5f15c9a4c2e5c9602765c5426365c32f8105c10b8f75be54e015ba5ed0f5ba5ec7b5b87504c5b79aca65b5d9cfe5ac251355a447bba5a110614598afba15927fc1a58e664875899f9e05890c9b1588a5f955820265557e84bec57adf355577591b157182b3057148bc0562a58e7
  | 6, 9 => 0x75c2863075a74e8975a4cc2b75a44ff474f64e2f74b11f937484255d7402133a7397c96273936711734e3b547337edf1732eeaac730414f272f8bfc672e3016072a110d7727b9f737208df8071d14fca71ada103713f23fc711288a2710b48a370f8697d70d707aa70aaa8cf70a0dc3f70786b127048ffdb7030cf136feda5946fe74d7b6f2cf7956eb1f70c6e4c59196e3dae1a6d949a1c6d7d42966d74d1d66d3c983a6d1be1416ce353fc6cb7679d6c923ba56be2f6726ac9a0146a91f2676a8073d06a60aeee6a474ed06a2dddc76987de69694be4f66861e02d67f953bf67c99bed67a45bb167703ab667480aa667463b9f6725f05266d368e966cf1f31
  | 6, 10 => 0x88c7723488c295af889bd07987efe31487b3a545878e1977877434dd86d7bfe986b9db1586215ff885eaa95c85d2be9a85d1520985ae22a584f45ad7847c790084574ada8456281084484bc283f4a95683a1d6cd838c67ca837461e982c5c0fe823ccb9881f3f33f819aeb718057f4fb80236e5980073e0d8000bf117f7aeb4b7ee5e4ef7e80b7697dbd1e917da360eb7d7265617d4c06b77d2253697c759ebc7c5fa6e97c41fc3b7be259897b67bd9e7b44655e7b198cb47aff8e667af68f747a8aadca7a3f99e77a1e2e1f79fe5a1079f0127179ddd42f79c2773379bfbea879133ce27903bdab78c474b5775f8a627749c4c176c8988775f1b0c475c2f0b7
  | 6, 11 => 0x98df600b988b2e109877ff6d98327de797f093c897d47880979e1d4597483cea97418968966e77c89662dc61954c8d8294bfbb5694950b53948cc6ce9477a8c2944a246c93e5395d9384424a933d81af9310aa6193096b0892fbb26a92c7b19e9274dee1925a8358923d217d92109be3920667209182fcc39166fdc3912481db911a8f80911a568c910975e59108de6a90d58b4c909fff31903f0dd08f035ec28ec8f5348ebfdb028e7a44638e33d09b8e2dc6118dedddbe8d6680748d14cad48c6a9a6f8c6510fe8c29bfa68be14bc28bcdcd8f8b827acd8a5c8b148a5bee988a4c59098a436179897a915e8978b6ae896dc17989324cc088d04e4d88ca7693
  | 6, 12 => 0xb3e3e03fb37edee2b37bfe4ab2e3a1afb2b5e652b1f9aa30b126d56ab0bf382eaff0acefaf7f9683af52e2a9af3c6c9baedef80fae29c769adf6e17badee7611ad80610cab497f2eab143690aa70b826a97e2857a945c227a944f556a93cc1d4a8e2b148a85d325ba8208b8fa7dc5293a7db62e2a783424fa681b893a656f54aa5be52e4a5a22769a5966e0ca518bb7ca4f92239a3f52373a3b97319a3a9617ea2ae6650a2a36df6a1bf97aba19bec38a1958cd8a123b27ea0a79483a0213a209f9d71d49f19cc769deb332c9dcd239a9dcc0d529dc0bc1b9dab74a39d8af0f29c1292919b1af0199b0be34c9ac1d9ac9a99c57b9a782a8b99cedbaf99ad880b
  | 6, 13 => 0xd1bc3826d187bc24d1804fe5d1035ca5d0d791dad0a72517d0880312d016ed7cce2bb573ce25bb4ecd50c876ccdeb539ccc4a29acb7a633acb659d59caca898ccab71c12c9da6d4ec974b26cc9551f0ec912aaffc8169932c747332ac7000fdcc6f9ebd2c6b34617c6a0df80c69c33e4c66e085cc662cdb5c5c6a97dc3b67ea1c36a3148c35d7125c2e0e9d6c25ef515c20ce622c1c1d966c10f3d98c0916cd1bfae2598bf9586acbf91da05bf1c0253bf14df9cbd65df16bd14bcb5bb709847bb0cee80baf557a2ba73eac2ba208e23b978ba0eb96b50e9b8eda769b867062bb82792ccb812966cb7a9449fb71ac66cb6c4f31fb6ac758fb4fc9041b41f39c3
  | 6, 14 => 0xf619e797f5835670f5579e1ef3f882eef334b824f24d1591f1c34fa6f186891df0bcbb55f09c2883f0631342eee9c727eea7299aed6a6748ed299d65ec90b5cfebfa8919eb59d2bbeafc3997eae6a642ea439e93e9414feee9274039e8e5a975e8e0f64ee84fcda7e84244f3e77c9ba2e66933ade662ac11e3632cabe3428befe14ae3a4e0df26f3e05bc75bdffc25ebdf92093cdf214d70de82192ddd4895a6dd437ee7dd1be553dcb48f5cdc20e58adbc0d8dfdaf6d4b5da9ce85eda5ff6a8da4440b9d84a5a62d7ebd7e7d7660231d7481f97d6fdbf55d5899879d558ec81d547cd8ad513866cd448fc72d3d46c77d32ef7f9d313fcdad304af23d22654d5
  | 6, 15 => 0xff9e48e1fe38e458fd5ad077fc1a1620fbe7a74cfa72a3baf9757cacf94c6192f8cb295af7ab6deef737b23b
  | 7, 0 => 0x4cbb09b04c3c98104b572d704ab3d9a049d6a2c045f6d680450e81b044ebfc30438395404349b71042bbfce041c4e62041510820413b3f50409b61803fa23d703f5fd7a03f5884503ea116903e57d7e03e1ae1d03c728af03c3881d03c0f85803b933c803a04c89038c76e4038c634e0369d84c03691b93035df0a10349039c033b9fa70337f57a0336bb8202c23eef02af272d029650fe028facb102748fed026c46d602697abf025aeeba025a77150247e62b021f13e701e4172801dec88501c6a92c01c5274101c510d9017c6b6401789ae80140a341013c46f8012fe4fc01239dfc01071bb500d6ba390092f9e00076ac820060a4f10006692b0005d4af
  | 7, 1 => 0xa3a56270a0ffd7709eedb4309b7307009acfb7c098fc7e70989c129098899490982e16e096bac1e094d5005092bcec60906ba7508fe1eb108e554fe08d58d9a08c4078f08ad754708aad20808724edf086348ef08580442083f47b4082a960907d5e89d07ba224507b063e507991ec8078a0665070b160d07095dab06f64cc406f548d206ed42ea06e6881c06e652cb06df5abe06ddedb006bcca7b06b4283b06a815230698347d067f76c806784282066b2329064ecd520643779a0610a0eb0600825305f17c0005e26ce305cbba2705b89a4f05b7e7bd05ade68005a5bb8205a3d0b4058e5416056fd000055dec7e053d972a053bd81604f9368d04e9c261
  | 7, 2 => 0xe2cc4a90e1f45ec0e1e6f740e12e6370e0d0a430e073f940df6e92e0de813b90de7df710dc6c9ad0db4d9080d8d18330d8c84590d7083060d5cefbb0d558e250d4dd1ed0d43aa2b0d2c34820d284b970d1e557a0d16a8e80d06e6400d0344900cdf12190cdcbfac0cc883210cb964a30cb53fd90c95979d0c4b6a1d0c484cb80c477f390c17e5400bfe43fc0be857ba0bd57cc20bd2754a0bd0ab850bbedbc60bb301f10bb0d0370babfabf0ba3c4df0ba378bd0b7aaac70b7302610b66c0b30b5cbab70b4638590b3a125b0afa86030af8957e0ac558ea0ac061620abdbd100abb5dd20a9e2c4d0a92c1170a8e92cb0a7f3de60a6e51f00a4b9c7e0a40d3cb
  | 7, 3 => 0x12e3eec312dd8ac112894b9a12375a4a122096f41220465a1218c97b11f12e6a11dbc3f911c4eea911c4ee8411bbfa8311b0ddaa11915dc6118e11851182eb1b1147aad7112c355e10fa98b810f4042d10e3ba7110e1914410bf779a10b47de210b2d7d910a544be10877f101068ee8c10635747106254780ffa65460ff44cdb0fe501130fde95110fd7297d0fcf56780fc7dadb0fc770d10fc4f4e90fc0862b0faef1c00fa1f4d30f69f9630f45f6450f254f120f21a9440f0cb7b90ef89c440ef18f740eefcddb0ee831440edf01ea0eb1b1cb0ea747400e9ec7150e9c54db0e76202a0e6bdfdd0e61ced30e5d38cb0e4e2d3d0e3f29530e3da5240e36d4fb
  | 7, 4 => 0x1815130e18147dfe1812dedf17b8ef1d17a4838e179f3a6e179e38e11772a48b176e6b1c174fb5da172eafb5172c2641172407cd172095b717194df217019fdc170031ea16fbb22516dfc74f16c5ab0216b55c2916b337bd16adf2141668b9b21655bb1f16539cb11635b956162fd1971627f1631610b1d21606bcd415fc966e15e7169a15e5177a15d2ba2615af7d9d159fdd6e1592554c1591b07a1555b750151f7c2f151f78fa150b27d514d9ee3b1480a8b8146f7ad814696b92141af42214159d3d13f7ad5413f57a9213f04d2b13e6f01713e6720113c7fee613b5f5ad13a4c8d9137ef40713633178134b53c91337c94713360da21328463e1316f310
  | 7, 5 => 0x1ca5237d1c8b9c9f1c76f7581c48fe1f1c22a8181c21307e1c1e80f71c198a1c1c0257691bff28911bfafefe1be65b361be1de021bd4a96b1bd442ab1bc10edf1bbace8e1bb9c5e61b9221c51b8dab901b8b490d1b7bb9eb1b73515e1b4b5c7c1b39c9621b23f4831b1cd72c1b067b251af8a1531af21be71ac9bd5d1ac75a091ac09ce91a9d2fce1a92e2401a31fc9a1a1e1dce1a130a481a00f79619d52e9319b494b019a3f21b1994426319727254195ac5ff19544a221951f78019375d561937359f1918bac019181ea519144b0e19041caf18de810c18b1543618a803fc18a376aa188a68a418804926186253e91842b94c18379b571829a3ea18216d94
  | 7, 6 => 0x219f9da72191cf742182ee702151a329212ec943211626582101a9d720fec7bd20f3253220d09e1920cef46620cd391b20bf3c2220b9f61620a3a2db209ed985206a245e204345d1203fa7e420203355200aa8091fe27d4c1fde52301fdc15a41fcab46c1fa304b91f90f1a61f9009b41f49e3841f34c01d1f2cfaf31f1d445d1f01b0d51efbf8341ef016a51eafb8b61eac91451ea8068a1ea201171e72da981e4fbd3e1e44d2481e301b241e077b601df0d2f21dea96461dc17c081da95fef1d9ee7641d9242d41d8f0e291d70e6021d6727a41d2acb721d15043d1d0f26af1d0f19bc1d0b4ec11d0353171d01a1091cf592001cce6d5a1cac7bbf1ca7574a
  | 7, 7 => 0x27d6ed9627c82ae427c538be27b6326b27a8a63a277e130f276a71ed2768311a2748436a271d750e271c976527121e2626ca6ecb26bb198b26abc301269086152674c2bb267379b1266ff40526512dce261b9ba92614408d25ce6c8325beda4225bb1dd625ad57dd25ad09a325883e882580cd6f2566391a253702132533b6c2252e8eb7251afeeb24e43e6e24de6e0024bc5f2824373e23241b1f0b23ee686423b408a923b32a2b23a7b2c323a37ef0239ed24f2395c816236adeff23617bab235fa415234433722342d7d3232e820b232d3e9b232b74a7232a99fe22dbe5df22da8ef322d52ae022bdce1722af54bb227ca27622752825226bc0962250c0bc
  | 7, 8 => 0x2dad0e252d9de9fc2d9c69b22d8ecd472d710a9d2d4b70ba2d3e218c2d148ec32cf6ead22cd9b1422cccc54f2ccbfdb12c9f21a72c5fb9eb2c4d2ee32c4cfec22c408b8a2c33952f2c23a3672c140ffa2c0584042bf3d0d12bcf51412bafa4672ba53df42ba0f3182b47c66f2b3a88602b0936012af12f4c2ad877c52ad59f302ac7d43f2abf90472aa341192a8cabca2a8598662a64c9092a56ffdb2a4cf9df2a4977b92a43c4c42a140a4b29dc1d9329abad98299184592983003f297ed8b02965c4b429566118294e5460293695fb2925c8e72925249a290d791728dff69828c2774228af4c3f28a16db128442d33282b0d8a2815f2f2280366e627f29f08
  | 7, 9 => 0x330d6a2c32fb02e432de6daa32c88f9f32bcc85032934c97327d3b2a3278de5732778e443231f8c13228d8ed31ee236d31d42deb31a2d929319cb0003194aa44315d585831593f56315658e8314f4320313918f23127cc5431245bb9311d8932311ac2d03110858230e0eeb930dd5bda30be741c30b816e330af3cad30a7316e309e298530921ed8307c79af3061abf93044cdfd30437d212fee27e32fe3fc572fbdc9b62fbb9f992fac95dc2f953dbe2f8724ca2f6859d72f5293a02f491bde2f43023b2f2ab1562f286eb12f0ec0392efe630c2ed4d1b22ec7fafb2eb344eb2eb0c5532ea4e7a22e8f6a092e6a0a942e42a6e32e2cc3d72e11789b2dbc96dd
  | 7, 10 => 0x384236a8382ede2838279c7e3817ed5937f4880237abcd0537a56133377f58bd377aa7cc377a1f0237743cef376b04e1373b76ea3732f874372cee5c36fd4a8236a9a599369c393036727896366cfdc63661119e365f75a436529cc43644a9d2363ea0bf3632aa15362a2dbe35e99f9035e161d935c1866b355b366f355ac548354b4c1a35485a84354608453543dbd935423809353e14f834fcc6f834d4293834cf043b34ce2f2834c84d8234c7116434bfbb0834ae2a9734ad7563349f25ef3490eaa1348294743479955d347847cb345f1a55344d270634153a4e340aa0aa33cbba9f33b10f1b338a20133354fc32334491f13337336133305c2a332be626
  | 7, 11 => 0x3dab9c823d8f26a03d8ce9023d68fc933d6502e13d61a57a3d3659583ceb8dfa3ce21d813ccf0bb33cbe06593c999f173c8553543c70f12a3c6d54d83c21945a3c1564c53bebeed03be9f7843bac121c3ba7277c3b8789f03b84421b3b550f443b3ffbcc3b3b81b13b34d91b3b31b3793b1937203b1695283aeb3e263ae5b55c3adb5dff3acd987f3acae0913ac268ad3abcca7a3aa914363a9ce0943a86413c3a858ef03a3cdaea3a200bd83a0d165439fdcbd639e6d78539e5b12439cdd02639ab963639a61e30397c1ef6394e5012393fcfe439360c0839234abd391d004938e0a06838de045d38d7806438c886c438b5f23338a8c81d387db0df38428204
  | 7, 12 => 0x43ff9dff43fa96b043ea171e43e9740a43c1f85b435caf9d4347a4db430677084300e0c842df54bf42dc540e42a96cfa427b9ebf426a8ae642464096423aceb0423316fb422bef7e41e90d8d41e4e9c041c56a0841ba447f41ae0d3f41836b3c41600f22415b7baa41557c804144b816413e9648413b8363412198904107521740fd498c40f5e03b40dc5bf040c698fe40c00826409bae0d408ad8b2407147b040694dcd406124cb400db3093febc1633fea7baa3fc503513f6c38873f54534c3f31b1a63f28775f3f25e09f3f08533f3efebc5d3ed9baa83ed2bc743ec82e433ea0447b3e9d6e3c3e9393d93e7581fc3e35fb1d3e0aaa533de75e833de01c39
  | 7, 13 => 0x4b4a4cd64b11841f4accaadb4aca655c4abb1c964a3d9c574a270a834a16053549fe200c497928ae494ff2fe494a956c4945f056491a27b64913dfcb490ce06e48c6e59e489d8738488cc60948131f21480a803e47a7b406479a8a074793c835478666af477af1ef4776baf7476cc7654766c7f64762ef7b47362a9b472eb0b14724aab5471b759a46f91b0346eb2b1a46e4af1546bb9a7446b87b4f467b5f714678393a465c2677465ab115462f47c0460a6b2746025d4e45fa763245a3afe6458ba5fe4560332d454f66e1454ad1c44527e55344e9dd5744da564444af196a44acfaef449fdbba44758b154472c206444f062344473513442c75ab441ff440
  | 7, 14 => 0x513c75c1513237be512052fd510dd24950af5ad950aad5285097dce2507e86d950634ae44fbc899c4faeb3444f93f77d4f92806c4f65d14a4f480d014f47735e4f41e2274ee6da714ed41b884ed1ae8e4ebc637c4eb0a34f4eabdec14e9cd5044e8438f44e83dfeb4e7cdb524e3371234dfd3cf64dfac3d74df223c24df154574de1a8564ddd412a4dd411fc4dc54bda4db83a234d9526ca4d7b82cc4d73d5954d6665094d395ccf4d18717a4cfa094e4cf2c4994cef99024cccdad34cabaa6f4c9d4d4d4c9cf5464c8446b24c681f904c37d9f04c2f0cc14c0033854bf337164bf1ba0e4be729fa4be569cb4bd613e24b992bdd4b7782784b7127e44b590651
  | 7, 15 => 0x57794e2f57659a2c57559b8e574f9ae1574e29205735260a571f7bb35706d07c57064b9b56ff8f3e56e4c72a56dbda36569c0c2d5666c5125653cfcc5630cf9755da922b55d9716d55b5b53355a0379a5595f31a556f35025566188455564fdd5519e77e54fdc6a354e1a77554a0e093548d460a5443a093544273bc5436476d542a43e7541327c053fcb3a453f6af2c53f547eb53ea6f5953d4c6c953a4834253678f945356522953283f5d52ff57d252f3515d52f11c4952d001f352b34657529a7f28527e91b8526a04875251e93352439cf95240cfd7521cd300520807e951e9bbc451d8a1d051bf836a519ec23a51976bde51770c395167cd6c515a454a
  | 7, 16 => 0x5e6360a25e5e55825e588aba5e27dd905e1c1d375dcf1e455db0ed295d9083a35d8f38465d48f8865cfe1f645cc854d15cb322c35c6b92d95c6171ac5c3532c65c280a675c2083635bf6d6e55be708045bd8853c5bb2ed195bb2e1e65baa6d4a5b93131b5b9286915b75927c5b394c9d5b2902775ae1b6b45ab11b825a67b2d65a21f2a15a02fa1959f4e0e059cd143859cb9d2759aeb43259aa5ae359954d26598d1fbc597afee259714fed59440f28592c219e58ee4c5558da58f358b4e8b458950e6258912909583b84ca582a91b3581667bb581389e55812ce7d58123e8857f1366457e6708d57d3156957ce438557b68b4f57a9d6f25788fedd577c9f68
  | 7, 17 => 0x63e3779e63d2b5b763caae8063c3398263b575c163a7d8d6638e102d637e226963051e5e62fd95c562f3917f62e64efb62d08c9862ce2b1d62899977623eb073623afb336237e403622a531f621a4eae6216ed4561f3f64061e8b9bf61bc615d61bbb2e461b523dc6186ca40618593ac6175a208616eeba9616075526158986e6146a013613fbe83613e6808613cae5a61240f88610416fe60feb82a60f4fe9b60d528e860c443bd60804ddd6048e5e6602f6f5a602acc9b60128e28601271915fecd9535fdc51f75fd61b5f5fcdc28a5fc0c2745fba13f85fae2f245fa6db005f6b6eee5f6186d85f2db2fe5f2ccb145ebfd7cf5eabcdab5eab6a675e68d616
  | 7, 18 => 0x6a1dd00f6a16fdd869ed415769dd4347696f98c269675d9169446877692b7e61690ee5af6909b33a690662fb690254d768f9f14668eadead68b3d61168add199688b8bf5687d31ba687bb3f96859a69f6858194b6854a41a68452df26825a5be67b5089f6792710b6791eaaf679111ae678e984f678d7b6c67886af96765b37d6761e164675b01a5674bc2ac66ed631b66ec9bbe66db7b3c66d5d0e266b6a61866943ea9666bb50c6666fa1f664e7ed3662727d36625ff2c661600836611ffac65e294a165c4f4b66584bdd365749cc66570f5b66546c8ae650789f264d175276493217f6482ca7764657e3964602f2964563e5d640555e463fab76d63f7cd66
  | 7, 19 => 0x72274a8c721ef6f671dd82f171d27ec5718140077170bbd57154ff54713e143671348ec0711e545371090dd170ad54ce7098d1f37063bb527049a8fe6fffdad96fb6da2d6f9ac9cd6f98d9216f98c8676f7d241c6f626c926f4bfea26f20e88f6f1b4dcf6f0f77296f0a91e26e93e6a26e8cc3d46e82258b6e598eb06e37b2866e33c1886e20ac256e19e2416dff45916dcfea216dc760c16d9ab5c66d8ce73b6d737ddb6d623d2e6d5fb6816d473d606d3ff5bb6d3f9f846cf952ac6ce784436cdcea766c3c7bd66c339fd66c2ef67a6c1489eb6be1f2246bb5a3ff6baddcdd6babec556b9edf6b6b99920d6b532a906aae12ef6aa710896a8feaf96a2897fe
  | 7, 20 => 0x78595e037836370f78344e507830d0127828ba8b7808575c77f1d7ba77e8a28877e6586e77e1e3ef77e1d2ff77bacb0c779d716877791276777102b7773ee01c7732144677214bcf7709df9a76a7136f76a34dfd7665d0d9765435fc764682ed763f6fbf7633b8ec76072a2775e212a375648f9a755a6662751263e67511f3e274d889f174c8e73a74b9908b749ce1eb7494ff7a749004da747c107c7462a747743e4c2d742aafb97427755a7426a97773cf657b73c4b1a97397c962737d8532735e0c76735d11e47331b8b7731d7c3172f905e472f4407d72ecca0272e6ee5472e47ef472d51e6c72b15e99729755757260071e725ec2797254d141724ac2de
  | 7, 21 => 0x7f1d6abc7f14f5127f0203f57e9468087e63c6d27e6092157e41b60c7e3049447e1df2267e061b6d7e007b527dc6081c7d9e07687d8de0ee7d688ac37d64fba17d4e94aa7d443f977d2eca8c7d15fcf47d102bdc7d0ef61e7cfe3b2d7ccc5cb97c9592347c3937ae7c1b12b57c0a6c857bf5722d7bc7b0847bb60da67b937e2a7b8d4fea7b859c8b7b717b277b6317ac7b44655e7b422a8c7b396ef27ae7160d7acb21697abda3957aa1aaa67a9729717a94603e7a7a12497a69ebce7a68f3867a608bc97a2cf1627a2cbd1a7a106e0e79f1f96479d2595079c0784479c02af979b4b5e679295c8a791fd12378f9dc7578e663be78e5013778a7c856785a4542
  | 7, 22 => 0x87ff24d787fa7cb887f63b4c87db1dd58760fd4e874887258739d29086cc405d86976bd28662fb7786542f708645d53f8621d4f78615ebda860a19dd85bfc99785b49dde854ff460852166c1851f31b3849bf81d847de3e584664b3d8460d260842a887d840acdba83dbcedd83db0f1f83d53cc683cfc13f83994c9383944a5283498f4c83467d85833ae36e831f807982f8af3382e80c8e82e3a8ca82e0e51182c7c7f2829bae198255d9a182495677822dd8c48226170c8225b8c6820622bf81f9fbbe816b3101814b344681002e1c80f7a75680dc90b880c35e868094f9278048d7968038c7978031844f7fb2ae997f89e8597f6bfaf97f54e9ca7f4223f1
  | 7, 23 => 0x8f5411898f084f948f0455ef8ef9dbf38ef93fa18ef429148ec4b60b8eb8ce618ea719558e4a08e68df060688deaebb88de0873c8de0006a8dd267768dcd670d8dba20288db0fee28d88d2d18d82a9548d69f0838d49b85a8d0dec2b8cfb599e8cba24018cb6cc4e8c7f53fe8c6510fe8c58bacd8c35c4f78c33fecf8c0ea99b8bf695898befae1c8be2867a8bbfd9428ba7a6c58b8028368b51c9688b4ea1f78b3304678b31979c8af8837d8ad396748a92c48a8a86538f8a01a3d689f456a289ea5c2989e771e589e344fb89af2d1f89a0d6188987e4dc89600978894c977e894b6334892697cf89134b0388f5265d88d6e33888463ec3881bbd8988071dbe
  | 7, 24 => 0x9868b0bd982a87449828fbd1980e2ee6980b395897f657d697bbc60f97a6c90e97a2d23f9782254b97722ffc976ee10a96db9a6c96cc5be096918a8c9680dd9d966910469666110e965686309648f17d963a03e9962fb244961b0e1795c0d992959ec521954ce9679548d71794f7694f94bccfb694a9355f94a3b668945f2fa6942378e494092ed59405164393ccc62893750c9a9351ff9993401cb19311166692e76bb192e30abe92d48f6192b420cb923e7a7c91f1e74c91d9cb1291c55d9491b8886891a5e899919bbbdc91849b29915f80389141da87910345f590717f2f901a3a199015f7a190017c648fc4a3a28fbd94fa8f94a08c8f813a1d8f549ae5
  | 7, 25 => 0xa09204afa08fa2eba07a6db7a031936aa02775679fc1564c9fbee5f59f87f0059ef5ec719ee609f09ea7fd979ea680ee9e7f96719e7360879e6db3eb9e42e1d79e1a38639e18837b9dde97de9dddba3c9db2d1869d7db67e9d79396c9d523aaf9d32ef099d2847559d20886c9d07ae819d07944f9cf65a959c98f7e99c93a0139c67e2ac9c409d4d9c3c45df9c1292919bf173859bba7bfa9bac353e9b852eaf9b1bbdba9ac6cc4b9a95ec829a7f6d9a9a623afd9a5dd07d9a5356d49a3a991f99f6b1b599f5867d99b9e4eb99ac9e57998cf1fd9986dc7e998424d9995573e0993bc87b9936c202990b2158990a3cbf98fdd2c698fc15f998cba29c98880afc
  | 7, 26 => 0xa9cbd429a99fd440a93dabf0a929fd84a928fa0da90a0c12a8fecdd0a8f5ffb5a8ed1c94a8e50942a8c35daba8b6fd8ca8b5ec65a86ad086a8460741a82bf3e6a82533e7a816d6f7a7c08d75a7b09ce9a79a2d2ba77b03dea7103755a6c0669da6790b95a616a2a5a60fd731a60d7f92a5ef3ee8a5c53d3fa5bc2528a53a0f58a5062b02a4ffe906a4f7bd95a4b2ceaba4871451a3c16784a3bd4194a38e1db4a3443e13a33532b4a32fcb44a3187cc6a3027678a2b93b3ba2b3dadba29215f5a27d0a47a2577732a2207661a1e0c116a1dfe5c9a1dec961a1d73a00a1a73337a18c7017a1468afea0ea3ae6a0d0b69ca0a643fea09d1e43a09a3470a099a8e7
  | 7, 27 => 0xb3f7482cb3e3e03fb3cff42eb3ad0edeb3a71b35b36a9f04b36216c8b313b80cb31139ecb2f92ec5b2c7fc60b277a1dab1f9aa30b1d349e6b1c632cfb1ac2a02b1ab872bb196a7c2b194448ab12d60a5b11fc46bb1080b03b0c093c4b0526d1fb04fbf60b03c511cb03219afb0141d11afffbc4aafe43f91afbdf502afb2ab53afac67f3af751e2caf3fd551af20ad69aed855dfaecc4b56ae9b61d8ae84dfb4ae6f3afeae5745c1ae29c769ae14ac6dade1609bad708c37ad3b9333ad35ef2dad2eee74ad135862ace809d2acda8703acc25bc5acad7a43ac42a1eeac204f96ac0be3f1abbbed13abb40ac0ab439a06aad2c5a2aaa731d3aa217eaeaa075033
  | 7, 28 => 0xbde11ff1bdd49b32bdd29142bd771567bcf820f2bcb603debc9d5a21bc4db5d5bc492292bc474946bc442405bc351ca1bc2f5dbebc282d58bc051403bbffb67ebbff4f8abbee6485bbd159c2bb970818bb920fedbb3de801bafe735cbae6423bbabb26bcba756dd7ba6176ebba2ca4e9ba074e63b9f4eb18b9b8b33eb99caf6eb992e905b958d995b9569a09b9286c38b8e9b10eb8cfb526b8a857b9b8a24437b8798b41b82c07a3b7de0986b7d3f120b702ef82b6fb7880b6f604dab6e696feb6abfc8eb6726473b65dbc15b6582bacb61e1af9b5b0fd33b566913cb55e4a0cb55abffeb52ec015b4f80a3fb4f590fab4edc36ab49d6c58b43abfe4b429e128
  | 7, 29 => 0xcbd7b2c6cbd51148cbd12ecacbca726dcb634e4dcb15fdb2cadace3bcacd80f0caa50a75caa3332bca94eb64ca4f7620ca1db3a9c9eeba1bc9eb5369c9e90b7dc9e74253c99cb448c97ea8dbc91c7b54c8e5ce53c8c929bbc8bc1351c80c989bc7e3b61bc7b5cc67c7abf3fdc78e3b5fc77f1ecdc77295c9c6e7087dc69e1e9dc64a8c51c5da9248c5acacedc5502f66c527032ec50ec419c5049ed8c50265d5c4df7e10c4d2da32c48117bec4799673c41b6882c386dfcdc37c5004c2887a19c24665fbc151ff3bc13775f6c12f2195c11f06a9c0d2bdb2c0d024f1c06a8ac7c04552a3bff3f08fbf8a7398bf35acfcbf18bc65be85a476be58567ebe45c73e
  | 7, 30 => 0xd7c5df5ad7865b65d765e74cd717d1f4d6550553d645e809d63abecdd623d1d1d58fe158d57e6d16d52e7ed8d4f4dc8bd4dd54c0d4a0fe8ed493520cd481bb55d4622c93d456d064d4247024d418c264d3d74eb4d3bca4fdd3b43ba1d3a2b64fd374a3a7d31a46b7d30f78ebd2b18c1ed2abd7c8d2975a5dd2944c28d263409cd1b83b88d1a89308d164f9b3d14972f0d127465bd09bc653d03cab0fcff84aa4cfc11592cf42ac47cf32ad15ceeffb72ce7cc1acce7315f2ce5802ebce10ec91cde42ee0cdbc8a7ecdbbeefccd9fd2a8cd69edf9cd1a0691cd19bd9ccd1320c5ccdeb539ccde6d14cc92a2bbcc920a32cc90c3a2cc87fbb6cc576bd1cc53e20c
  | 7, 31 => 0xe6986fd6e65fb575e640ba7de6392796e5f04f04e58fdaefe54770e0e4947d31e48e7895e45c8b4de45415a9e4130491e3d09dfce380828ae2ba7b63e27b6cf5e237fda9e1f0284ee1ee937ae1af6c4ee139f65ce0ee3ea3e0771d07e073db88dff9c8f2dfb58336dfad88d7df469c9fdf4291b9df2f83b9def1e855deee6b5edea7e74fde9cac65de82192dde388c26de35f32fdd2cf06adcfa190bdcced7c4dc85fae6dc2fa690dc2613c7dbd73fd3dbcbb8badb7a0484db4f6f8bdb1f0b43daf78676daef8eb2da9dfe85da83d142da3a7672d9af4b41d986f32bd971e8a8d9404fc3d8faa3ebd8f78d8bd89591afd87a8d0fd879ba70d83a5bc1d7d9f036
  | 7, 32 => 0xf81160b4f7e95c25f785d0d7f73a998af71f9422f5e8b091f579e33af56c46ecf55fdc56f4fa8aadf475586bf4609b32f43f5995f3cd93e8f3ab33cff3913db6f36f58fbf2fb999af2e8d555f221b88ff21f3721f1973fe8f184d398f14bef43f145c1edf11b6247f0e34746f098d230f070cf65f04ba1ccf0149ee8efff8eb3efd8c844ef489520ef2cea37eef7d491eed4c51eee9cd90bee5d92c5ee5121b5edfbcfc0ed72005ded58b03deca028d1ec855406ec12355aebceac3ceb7dfea0eb2ad298eb09a06beafc7b6feabab195eab25e6ce9d40493e9af28ffe994772de941b2f7e9299760e8f536f2e87e1557e7d22d93e7ce0b00e7743e05e74bb6dd
  | 7, 33 => 0xffb7471dff9a0727ff6ab148febc0803feae7526fe77c12afe1313effdde2e32fdbf0782fdb019eefd810182fd262bbdfd143fe0fce6493bfc788bb3fc1f83f2fc19cc6dfb45868afaebf6fefae112a9fac019d2fa2bc4e0fa1244b6f9719af1f947e7a3f92ab59af819372f
  | 8, 0 => 0x1b11017e1acea28c1ac39d38197aebee18aa7bbe183f394f1814a5fb159fdd6e158dfdcc1546a37a150fef8614ad427614501b7e1447033413a4c8d9132ed3dd13254a6212e3eec312c23f91128ab4cf120c465f11d9147d117bb4c51117386b111679bd108132401012576d100650e60fc770d10e2f29790de7df710db1da1f0d8d18330d8514720d6c19ad0c1976230bfc362d0beb4e3e0bc379b30bba34c60b59c7fd0b0380c30af5eb740a8be4f90a27f7670a00ef2d09fdea3109eedb430852cc8308081ab407feca4e07e5c9ea0652e928054c2c0905301ee004c94bf8046ecad3046a8f8d044b9a710384e74b00c7368e008030d6007075180060a4f1
  | 8, 1 => 0x38834461384236a836ebb7593697899036754e8a36535ac735c7833f3500f0fa34b7142234901c963482947433ea81f333cd81d6337b0b9e32d984f631d42deb3111932b3076fdd130243622301c74862fd3f9992fac95dc2f891af12eed909a2edc554d2eb0c5532d2e1dd62d00c6e12ce386eb2ccef7ff2bea5d1e2a56ffdb2a4cf9df2a0683f529e943ff2983003f28d957cf27be928d279b113025f99cd325561b9124d1194923b408a9234bad362312cad4227ca276225bd8a5224e2fc9224066992214d3222157c5d620c5d20d20aaff822013dd241ff75add1f541f8b1f447b241eac91451e5d82ea1e3ee4521dc6426a1cce6d5a1c9830e01b1cd72c
  | 8, 2 => 0x50c692c850ac46ce507fcdc84edcda384eabdec14e9cd5044dda3a444db83a234d949b864cee56144c9f42bb4c9d4d4d4b6fde844b3a8b024a2589cd49c0a88d49a39ac249489f3c4886d628486f17d847f8db6047346c5b46c665a146b577e646a67193465ab11545fe603a4560332d44d3904944beabab44af196a449b358844787db0441ecddf43c1af2c4368be674327b75742d6791b42aa79324293be1842487e534234a276421c7e6a41756ac4407147b0402d746b40180dbc3fdb71ed3ed2bc743ed152a23ea768d23d9f9e313d296e7a3c999f173c83865f3c3101743abcca7a3ab14e073a7deab83a0d16543991cc7c3960d7f9394a7b9438de045d
  | 8, 3 => 0x760fbadb75f297cd7574029c754802b3752ac2bd73e559f2737d853272e6ee547257cebc704ba39f703e1b7d6ffe11716f7b5e9e6e99d1846d9d57636d8fb4f46d27ef746b0cda8b69a96c9b6812979f679c17a267101d2c6705547967035e49642fc0a3642c72dd6417a3a163f7cd666303ca7362b237836237e40361885abb617084326158986e60ff5e7a60d528e860c671565f6186d85ecc6c105ec21f005e9eec185e5e55825df6438b5da359e55d155f1d5cd79dab5b80b7a55b75927c5aac846259cb9d275973c099596a951f57ce438556e4c72a569c0c2d55d9a4d754c069095440818f53df4df953c0d5b452ff57d252bd26e5519bcd985167cd6c
  | 8, 4 => 0xa0db64289fdf2c799f243ff39edcd3239dce6e739d20886c9c7706ff9c0811869aba04129ab7efac99bb1854995ede9d97ea1b9d97b65aeb9772a0e094f7694f94df8ae09207e45f90717f2f9041ec059021c4e68f89111b8ea719558e89078f8da8deda8c59c4fd8c4ba5788bf37a478b6ef329881bbd8987db1dd587a77dfd876d70e286ceabba862a456285dcdae6849e699d8497e25b8412bd0f82e80c8e81d9084e81d68e2380ad4ba48048d7967f863cd67ebc8a5c7e392b4b7e1df2267df15cf97d4e94aa7c8bf9ea7c8b89037c3937ae7b9513297a82c5b97a5b115779d1f5dc79bffee678d3687e78916a0278344e50771607317660f3d27651ce2d
  | 8, 5 => 0xdd4895a6db50e574db34632ddaef8eb2d8edf1dad59921d3d4b7f43ed25ade2cd1b83b88d0b671f7d04a94c2cf8d23cecd1a0691cc03978acb220963c9691cafc8bc1351c8b73acec8901368c8058b71c7cd78a8c6d60d19c6b3f604c4df7e10c4b40434c3b98f27c1efa774c00b90b1bff2b6c6be9103c8be73c3d2bae1b2adba756dd7b8e5c5a5b71ac66cb6fb7880b6e65878b6970836b683bf6db4277c1eb3997487b354165db313b80cb1d349e6b04fbf60b03219afaf6f7eefaeaa8260ae84dfb4adf49517adb247cbaceaeaf1abee93b5aad2c5a2aa46d2cfa9fc0e9da99fd440a8da9b51a816d6f7a69136f9a5bc7f85a517a122a4675fa9a1f400bd
  | 8, 6 => 0xfe07ed8dfb54c44ffb4bfee2fb378459f768fa74f588518df3913db6f3560b3af2e8d555f098d230f0398d48efd63770edd9117ceb1d22d1eac16df2eabc938aea063cdae9937253e800a4dfe6c5059fe6a7c5a9e60fe3e2e551129be5357f13e1480be1e136a523e12acbebe0c796b3de8c1d36de6edd40
  | 9, 0 => 0xc89013688048d7967d4e94aa5f6186d84e9cd5043a0d165434901c9631d42deb11d9147d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a24101800d1028814000501c40a00500852030012248102800c924480c000881c40a00344022030002403101800c902880c000b20040a004000a2050010a4210280012140814000301440a000441020500082201018000000001c00000000100000000006c408202181800c942080c000000000000420d02030428840981800d542080c00821a040a00000000044c082201818000000000400000000040000004102
  | 1 => 0x220810180051140814000880c40a00048112050000c481018001232480c0080a00406001440620500280289018014021481400a8014406000480e20300280289028009142080c00a01a2406003501120300024071028000e0488140003004406002040a203000a2011018005504881400288a0406000480220300200091028009102880c008402240600000000050000c091018015001881400689a040a0024490203
  | 2 => 0x244810180012008814002880440a0000040102000aa401028000603880c000301c40a00008d020300208071028009504880c0068a104060042006203000a2051028009101880c0009014406002440620500200821028014814480c0080a0040a00524122030002c821028009103880c00a41a240a0051081203001a268101800c900880c006a0a24060004500205c2102401818001632480c0040900406000080e205
  | 3 => 0x212841028014834480c000481040600410022050010a4210180114008814006082240a003549020300024031028000e140814000920840a000080a2030001c081028014804480c00488044060000850205000100710180081200814000881440a00501052030002405102801443448140003014406000000000300090011018014804880c006881c40a005101120500024629028000002841400050a040a0035091205
  | 4 => 0x2100710180000048414004280c40600540c520500192031018005534081400628a240a000280e20300082201028000004840c000101c4060010404203000240810280002018814008402440600000041000028a091028001242080c000a9a040a000489120300288689018014840480c0009102406002140a2030029848902800d5140814000300440a000080a20500014011018000001840c00091a040a0002812203
  | 5 => 0xa2091018005400881400001202060053109205001a2091018001102880c000302440a0050412205000a8089018014420481400a212240a0051011203001a8011018001204080c004899240600028022050012a681018001642080c0000004206000440220300288049018000e24080c006a82040a0054006203001aa031018001501880c000a82440a002140e203001a2011028014801480c00640044060001890205
  | 6 => 0x1468102800510488140008a0840a00000401000001c0310280104028814004a880406000380a2050018a0510280100018814000502440a005110d20500004031018011402880c002a9a04060004848203002a00510280000140414006481c40600018102050000c6810280012144814000881c40600014042030002468101800c932080c006a81440a0021402203001a8829018000042040c002881c40a0034504205
  | 7 => 0x1a8051028000e240814004881440a0042508203001a2071018000a34080c004a9a040a0003810203002a00110280091048814002080840a003440a203002a0649018001630481400a020a40a000281020300122071028014843481400a221240a0030406205002802490280091410814002a00440600000d010300022011028000604080c00488244060002810205001a2091028014801880c00091904060052041203
  | 8 => 0x208280012100814004a80440600000c110500100011018005103880c000010820600000501030018a011018000004040c000018a2060000091103000004088280000214414000018820a00000c9103000246890180084038814000020820a000005110500000010828005500880c000010a206000001010500000488828000004440c0000080206001000e20500000050818000001841400001a020a0004890205
  | 9 => 0x408818009401880c004280c40a0000080105000006408180041038814000018a20a000000810500000820818000020040c00001a220a003540a20300000070818008402880c000001c20a00000c1103001aa011028000002440c000202040a00001001050000020882800c1028814000008020a000004110300024421028000030040c0020804406000010810500128031028000034440c000012020a0001850205
  | 10 => 0x42082800c102880c00091a240a000010510500000040818000040040c000102040a002140a20500128289018000014440c004880440a002000620500292091028000a24080c00a402440a000100620300000648828001401880c006280c40a00540c1205000000208180000044414002a80440a0000890203000002408180144048814004201c406000008d105000242810180000024414000908240a00048c9205
  | 11 => 0x1020310180085008814006a804406005041220300102071028004002881400a01a240a00000051050000c281018000a240814000280c40a00050062050019203102800c1204814000020a206001000e203000242090180095018814000009a20a000488020300024629018000042440c006a80c40a002000a2050029a091018008401881400a880c40a000100620500080051018008400880c000a0144060034406203
  | 12 => 0x24201018004103880c006280840a001040a203002a00110180055028814004a082406000010d10500024609028000001440c006280440a00000c8105002a2051028000e14080c006080440a000581020500024489028000a14080c002081440a003240a2050002c62902800d101881400090a2406005440a203000a8051028014404880c000280840a00054842050002440902800c100880c000a8144060054402203
  | 13 => 0x42441400a682440a0005890203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc020081600050001201008200e06000000005020080802018080200
  | 6, 0 => 0x11084401f0f0083a040e024361a0106430000b8582a1409848180208840040f070340202
  | 6, 1 => 0x10086431020346002178105c2d068b0562a06008520d008a00427130341a04128904609
  | 6, 2 => 0x210c64310110882401f8dc283e020f4783b020e87238120681a0e1b8d86a091a0380833
  | 6, 3 => 0x7124085224144a0092393c9c4d00810984b250108a0d248087e29020249047049188a44
  | 6, 4 => 0x30980925f00978b85d2e16c1c0d2d0700c042c824040400834b0572b1541c54298389204
  | 6, 5 => 0x399c81a4a389a0a470229bc1a6e25970d06d1f9b0d620351a4d06733194a264319480262
  | 6, 6 => 0x3e0c4d00c288086a0d061a0040e009ec1c203d1382e04061a4f2043c068ee263b034ea74
  | 6, 7 => 0x62187e851021002833401018730904c6a8240a00687f2a024360d371f8120d1f1f47c0d
  | 6, 8 => 0x46968d02002230da1a45838903f06a281c22071f8180c448101c2004a201a02010101287
  | 6, 9 => 0x34948026834a541c0907251269248a40d028070100437198044068478101a7c470dc120d
  | 6, 10 => 0x6a7136524d0700499120340409049c5302006a2cd0244b811208e4b0101a01421900224
  | 6, 11 => 0x11e44c9550a80489f1f0dc040d490381a04068d0082045808940d1d8c02e2606a793a60
  | 6, 12 => 0x21808a02388041a0e078d154a902024d249062a01aa7120114ca55202448a3202886424
  | 6, 13 => 0xd190480f19010089f321a15e04570255a0d5622c4c24100901a04068c476680e2595620
  | 6, 14 => 0x7165308b021ac700d1682494b1021755c241427c400219830c42458090d0af02038d00d
  | 6, 15 => 0x24825689b0b89840b359071080918090d00208080485a380c8484a0d9a0d04c108809009
  | 6, 16 => 0x120dc04bc4f80892515d8114a09049dd74b9072e0e20d570356e24052d96a0408824bc02
  | 6, 17 => 0x613041a01060692e0201005206d5a838d22406b004001062fc76013424866685f2f4024c
  | 6, 18 => 0x25320120d068358e69198681c61480f808204c3181a4a3c090740d62b103824618bc0809
  | 6, 19 => 0x3403c126806810aed1123403a09072359e861b93c1caa069800834373399acc65b29920d
  | 6, 20 => 0x199515469279adaa6e3d8354ad44b025a673068412e3e34080123e0215060d2289801c68
  | 6, 21 => 0x1b838080d1034852c1120a56ad93400526d84b8cc861b6b8340424341a0d0206b0241857
  | 6, 22 => 0x4602412046f1a01c3222834d63e0483004101a168eedd0237198026d810227502151b468
  | 6, 23 => 0x4c090180271385540d32008ee0e180101a043b8083892049856ce020969be9e04811160e
  | 6, 24 => 0x73a5d05622010923f4810440dc458340810738081ce624b95c80d4f1581a1b3403422e3
  | 6, 25 => 0x120cd18eb7522c120906a7cba4206260206b0615848093c008c0d3048112e0d100385e68
  | 6, 26 => 0x6811300f791a1e27a4f811e03e77a15dc10008901c0e1134c20ed35825d8245b0353e98
  | 6, 27 => 0x578092e480086cc0091000812340100808f7022d0483e7b271eaf4049a1e60f0db94b85f
  | 6, 28 => 0x1f0381a2006000d0681b22c12fb020052e8b463e9b802198101af9061a9f00e0b1f81a20
  | 6, 29 => 0x8082600204817c36371d03d180f013fc120101bf8a20957ad8980100b35e6047e811f87e
  | 6, 30 => 0x90be266989840201a880d098
  | 7, 0 => 0x14220e2434024128207091d004830359d0206808086804c1608023140e04b606ab44809
  | 7, 1 => 0x879881a920243a160986892180e4f01104770242c130a02011040d342f53ce4414260668
  | 7, 2 => 0x8b004040d0742c129634005040e2045413147620a2696020241c2d122a81312888262100
  | 7, 3 => 0x34010491c02024131b014697a01121a00919120113004020261b18342081d0b8bb20c468
  | 7, 4 => 0x740808cc828101b20048363e09064201c983140a3c7007090051d56824e903834322905
  | 7, 5 => 0x4b408d06812035a719810913c6801494120d34012492306488d03800c1a420d8b0900201
  | 7, 6 => 0x314304868012f40284008340209124841a600482403028402403281200813274f1a24c04
  | 7, 7 => 0x818301a043c02402685e836565900a08d0490e4a874044c0825204698117a5e883141a24
  | 7, 8 => 0x8147c1c4881cc8d0044b4c41a0d024c4c60f341b92d3004c525e1334024512e074365b2c
  | 7, 9 => 0x99810040e011a012040681210091b034d321858312c0e022b41a01024d008d399c0c0824
  | 7, 10 => 0xb890480e310115a09459a01c0190cd8d6628b0a605358c8241209740262862049884914
  | 7, 11 => 0x8601274048103272681225812049c0a4d01d9b9dc1b0301218480d1bcce060400ca45e68
  | 7, 12 => 0x9acd41b35810247ec280c181302069a0081156c08040d9f0127b3c12418493b060927224
  | 7, 13 => 0x611a10a29610ce280d06834d10b07034d2049c1a2290284146620c120061b3f4aca0029e
  | 7, 14 => 0x81a58480937502330912091046234034480d989a0220d120055b3102188c409121a17ace
  | 7, 15 => 0x4b01255035a9a0e8689e451840934451850ba0811080d344a2066b343397b03010365609
  | 7, 16 => 0x99a4a786806ab66624a2c213c9e89c54d1038b2787e0d8c8260a0ea247c1d0398d0c1342
  | 7, 17 => 0x724c13c2406890be0e312780949a403412680e51d850d07008030734518486812190d068
  | 7, 18 => 0x48105604998100462891d0c50991090488201040694d02090a74c85a627868a5c88d14a
  | 7, 19 => 0x21a0089d0109112333a5413c76344081a0d610da9e8f83c2c5f4e4b024120481a317b39
  | 7, 20 => 0x3448812680b9a07c9e07432a204021a116688a1a008249da793c0d819ec1c09048100933
  | 7, 21 => 0x1248848683a18a7f5404d4c4804340341a68862b64c7b411ee1709068de2c821f5492e5a
  | 7, 22 => 0x288924204124cc029e99a7802683400a668206d54086885c8606821240e973c024b0480e
  | 7, 23 => 0x69b81a5999c54130b122b645022883666955b048f6688b0050b560692402090242c1201
  | 7, 24 => 0x6cdab7058f8040862ad0356918234f01b590d9995a094b5612d5781806394799c14c401
  | 7, 25 => 0x5b4427f02af259090d880381a6e0683aba0d088345e6212034c46885cac1b5c8c0910526
  | 7, 26 => 0x858093c09670350401069a15a01070252c41120912c4581010089e9a0104895120fc0804
  | 7, 27 => 0x24f0d0040200837299e488126812026161656a5848620157c04240100813563bc4c1c95
  | 7, 28 => 0x2092c0311226262bd340101a0481c144895840350868afa0892023418a420485c513c24
  | 7, 29 => 0x1a258090306c4eb4010720a07021a56c4961909a104024b2b55a2490812291486a5940bd
  | 7, 30 => 0x85ab6076304b08490931010086802010491083190d002023cd040999ab40804022595b62
  | 7, 31 => 0x4f5995a9e12209300e98af55a68999a00801074ace8028e442ca0f2f0901209442f6c809
  | 7, 32 => 0x4a6ed3024b5581c6800c8525688a8081356898052c0d4f40cd00f010901a688c1e48167
  | 7, 33 => 0x859881a82344e4d10307a101b3c85b4e0604899a013188e03632281240cd1301240c0876
  | 7, 34 => 0x6ae827100227a036b34090049e344c65601009a05eb4884180813858903a2002032d40d
  | 7, 35 => 0x6d3c020d83c0848ad12436d9038644c48190242c080c0680441018ad7cbc0d310341d03
  | 7, 36 => 0xb838d024315bc084806db8123734010d0099fcccd10db6ab505351f0cc2468008089062
  | 7, 37 => 0xba78937102009486b008340824021a667700140c1b4a344400502014fcd00d478909820
  | 7, 38 => 0x142cd1223bcf1ee018e27ae921015cc08c2998f090248b2581c0d85dc81b3c00cd0ba9e
  | 7, 39 => 0x9fa5d9c6881c14d11006ddd3d0c8198a6604bb05e66f4bac2cd02402092440483440c468
  | 7, 40 => 0x8680a0601412e0480d070401c24bc83448680203448094b4622268810d41210bc4092c09
  | 7, 41 => 0x84030485a674c40201b4834452199812337d010352ce8144081a3bbe5eef502009ec120d
  | 7, 42 => 0x56dfe1a094b27a053602026fd2156c40d00406c64b2bd02188a5288a035b303670381c0c
  | 7, 43 => 0x8289008090752c127499e04d00299cf0480d12485cd80615581abd4b42c04bd0d858080c
  | 7, 44 => 0xc32f420ce458930a0d341a27ebd04810f69e048126d84340096d313403b070dc10901b08
  | 7, 45 => 0x9b1a0d082343706f0389c0c08ad34620bf3145ccc4824068de28683b892570b06a5b0f29
  | 7, 46 => 0x7484a20d674226b8a3422e0e044f034d10831626280256810128206145de969d8113c82
  | 7, 47 => 0x245b1868121a258091202658419a9a13d2904ccc0929c5d281a240d8de0a82988901c0e
  | 7, 48 => 0x3100418625ecd41d8f4ae38080498b08086806a0a280428e342e680109204ad4f1ac0516
  | 7, 49 => 0x1018b214ba90265262020253cc2a78920668079a13d104b20848620243008243118a660e
  | 7, 50 => 0x68353c9e0e838d02600c1c12820609008824f2622c821225a163a008080556845284804
  | 7, 51 => 0x4b278d0048ac341a68310344804069a01a04941a048344b0241a24340315aac121a27682
  | 7, 52 => 0x3441c1ad3178061624025292d0395c200939814a184683142d7a24048cc1297341a01234
  | 7, 53 => 0x81c0c9809a50100404828901a688b4081a0e9225a1a96c94172310340d04809358120e24
  | 7, 54 => 0x3f2d848514b026129e8fcc207034b25a5609060781d075549003310682434964b06e160d
  | 7, 55 => 0x88090486204c0e942401034a268671a0c468c9ca52c24610912c094b128480e048340339
  | 7, 56 => 0x416526604818123e494b8055a24021a01d2121024092b4f0f81224613081cbd048263804
  | 7, 57 => 0xca0244896cb9a0510100826061c121232c1b8189185104b00b2a684b1a12d0604831840d
  | 7, 58 => 0x8e004d198340127e354f004d103881a21b4a31258480d049a048090083412c2070920668
  | 7, 59 => 0x9fc14c4010698b362994074d19a074200404610901b313441cd0ad0166412c21a4526601
  | 7, 60 => 0x4b67267139a8903a3318824d009204341251840240404049a0d0094f40e9714048125084
  | 7, 61 => 0x241a209e04c3404bd04ba04809049ac09058a0362d149fe752e093127a674f008260e09
  | 7, 62 => 0x124c4d10c9157c08689440e422d0748a440e341a0086235810d0048181012092f259d068
  | 7, 63 => 0x4e792c243402405037ba584129882f52c098a4422862340fc0804340111604310341b14
  | 7, 64 => 0x20903a011240e069e490912d149a83e0722a7c406abd064526c0204e7c484056880489e
  | 7, 65 => 0x48901268120813cbd310920e2f99813429e4b090c531340053c242648a6268316812c09
  | 7, 66 => 0x1a2290704c1c92cf7ec412c01614c4d0244f4cf44fe4f53d85054f278d696
  | 8, 0 => 0x34258094f83c08489e010921268afc58d024832580462342581321898923310344d99cad
  | 8, 1 => 0x6c8a602431558490390cc27916122b4d1093440ead3002090490395d2c1b565ed2a0509
  | 8, 2 => 0x1253e0e681244a66249fab449068809226681227a300412090d0ad8cc099c24070915b03
  | 8, 3 => 0x8909224625ecd64468009a0d135944853c68941a2171c999881a9606c2c48688a4321933
  | 8, 4 => 0x341a279308a9a0d02434030d11c3109048244b4a6780d344080862124c4d06881c2e5103
  | 8, 5 => 0x4f038120c568925624af81213083403217100080448689c9a04824342b41c24909a13c04
  | 8, 6 => 0x3440e6068020920a0dbc18a1068340921868a7a5a0509342b44809020101a963402694ad
  | 8, 7 => 0x99890d0688a010d068124663268674227f195eab4d10b014520a24881a04862049a21705
  | 8, 8 => 0x3448a2c24124624424819a22c68942f639318b092562485ca4d082344d41204121a0051c
  | 8, 9 => 0x124169468122b4d096841a0d0023401002249e440d00d009a048680147e44248aa790468
  | 8, 10 => 0x344cc4868898926a68122b448684b09256684f090131c3425a5336818912c09340244868
  | 8, 11 => 0x34090d0689c83848684b090122434090c50734090d12194004029e0100653068353e0f31
  | 8, 12 => 0x2214f8841c49054f40cc4685eca20703122f449315e9a2280c4f4d4d0248a488d114
  | 9, 0 => 0x68340904824341a0d024
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 1 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 2 => checkCutEntry dom_99 roots_99 5 s ws hint
  | 3 => checkCutEntry dom_107 roots_107 8 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 5 => checkCutEntry dom_91 roots_91 8 s ws hint
  | 6 => checkCutEntry dom_75 roots_75 5 s ws hint
  | 7 => checkCutEntry dom_89 roots_89 5 s ws hint
  | 8 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_75 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 69 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 69 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 779 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 768 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 779 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))))))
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
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1801 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 1792 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1801 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)))))) (range_split (range_split (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328))))) (range_split (range_split (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))) (range_split (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 489 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 489 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 24 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 24 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 11 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 11 := S_123.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 12 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340282366920938458611878937994656219136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [17, 16]⟩], 18⟩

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

end PEqualNP.Outside.V_meta_111687__k12_aux

theorem PEqualNP.Outside.V_meta_111687__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458611878937994656219136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458611878937994656219136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111687__k12_aux.upper, PEqualNP.Outside.V_meta_111687__k12_aux.lower⟩
