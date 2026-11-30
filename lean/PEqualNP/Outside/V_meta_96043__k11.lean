import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96043__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x153f3f7f153f3f7f153f3f7f153f3f7f153f3f7f153f3f7f153f3f7f153f3f7f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x377737773f7f3f7f377737773f7f3f7f377737773f7f3f7f377737773f7f3f7f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x373777773f3f7f7f373777773f3f7f7f373777773f3f7f7f373777773f3f7f7f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x15373777153f3f7f15373777153f3f7f15373777153f3f7f15373777153f3f7f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x151f1f5f151f1f5f153f3f7f153f3f7f151f1f5f151f1f5f153f3f7f153f3f7f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x15151555151f1f5f15373777153f3f7f15151555151f1f5f15373777153f3f7f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (7, 5), (7, 6), (14, 6), (22, 6), (25, 9), (14, 10), (15, 11), (27, 11), (14, 12), (15, 13), (29, 13), (25, 17), (22, 18), (23, 19), (27, 19), (22, 20), (23, 21), (29, 21), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [7, 7, 7, 14, 22, 25, 14, 15, 27, 14, 15, 29, 25, 22, 23, 27, 22, 23, 29, 25, 27, 30, 29, 30]
def r2sG : List Nat := [3, 5, 6, 6, 6, 9, 10, 11, 11, 12, 13, 13, 17, 18, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350781699]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xda86b9b46f8c614a5e87452b
  | 5, 0 => 0xda86b9b4c730a122599be9b21f16380d14e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc55555555c0c0c0c00000ffffffff0000ff00ff00aaaaaaaa3f3f3f3f
  | 0, 1 => 0xf0f0f0ff0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x325142514432104
  | 5, 0, 0 => 0x32514327515327195328715328765
  | 6, 0, 0 => 0x328715
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3e7dfa12258a366df0006cffff930fc9fe85edda75c9920
  | 0, 1 => 0x189120e76edf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e1ddf9225c00001c000ffffff000f80fe006dda3ffffe3
  | 0, 1 => 0x38f1e1c70e1e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (7, 6), (14, 6), (14, 10), (15, 11), (43, 11), (14, 12), (15, 13), (35, 33), (35, 34), (39, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (47, 45)]
def r1sG : List Nat := [7, 35, 7, 7, 14, 14, 15, 43, 14, 15, 35, 35, 39, 39, 46, 43, 43, 46, 46, 47]
def r2sG : List Nat := [3, 3, 5, 6, 6, 10, 11, 11, 12, 13, 33, 34, 37, 38, 38, 41, 42, 42, 44, 45]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc82fc3f0e737dfffff9becf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c731c368fb896c7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (35, 3), (7, 5), (7, 6), (14, 6), (22, 6), (25, 9), (14, 10), (15, 11), (27, 11), (43, 11), (14, 12), (15, 13), (29, 13), (25, 17), (22, 18), (23, 19), (27, 19), (51, 19), (22, 20), (23, 21), (29, 21), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28), (35, 33), (35, 34), (39, 37), (39, 38), (46, 38), (54, 38), (43, 41), (57, 41), (43, 42), (46, 42), (46, 44), (47, 45), (61, 45), (51, 49), (57, 49), (51, 50), (54, 50), (54, 52), (55, 53), (61, 53), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 35, 7, 7, 14, 22, 25, 14, 15, 27, 43, 14, 15, 29, 25, 22, 23, 27, 51, 22, 23, 29, 25, 27, 30, 29, 30, 35, 35, 39, 39, 46, 54, 43, 57, 43, 46, 46, 47, 61, 51, 57, 51, 54, 54, 55, 61, 57, 59, 62, 61, 62]
def r2sG : List Nat := [3, 3, 5, 6, 6, 6, 9, 10, 11, 11, 11, 12, 13, 13, 17, 18, 19, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28, 33, 34, 37, 38, 38, 38, 41, 41, 42, 42, 44, 45, 45, 49, 49, 50, 50, 52, 53, 53, 56, 58, 58, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 32
  | 5 => 258
  | 6 => 752
  | 7 => 447
  | 8 => 32
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8b4910ce4e1a49bbc52d72ba9ae1ba89eb0f6159df04254968a0aff9674b34a8729aff37e6fcb1a7d98eb197cdee45676c4721a74aae82170cf46fa6af5f88267d5e35663c1f7f96057cab65d9cc797517a05614fc9e5b43d14dd5533e58dff27ee3bfa24fdd1bd248b95261d1586d71b1f8c6f194073a20af5c632033e7f81
  | 5, 0 => 0x2eea7c922e590fa52e2294dc2cc8c0fd2c85acc12ad20d132aba41712aaf02162a2610ed29ce960728b88838285712b9282b6994271bf33e26108fe7251773eb2478c81e24558aa423e4979a23ab64f022fa7f5922bde31921485a0e202215df201294251ef14fef1d15426a1a077bf2195fa654189c0c3d187cf3d517ce5d19178df05a178428a116a79a4d15c93a0213a4964d127be1f011164a9510642c150fa23aab0f4dc4690e71d7630d3131ba0d213aee0ce469490ca3b5de0c5c51e40c40e9a70ba9ea2a0ae2a8f9093c1262090c4b160823e013080cf54107baa5d006a89caf04598d440442d8d903970a5302fc505700c70e5100463ebd003c7e04
  | 5, 1 => 0x686d9fcd6756611f674f1fc866d935b366b457f666604d6464d4fecf647aa25b644841bf63be2b765fc26d215f4666e55eeab7be5e3929085b7162b75a15d82559df37c55986f39e5951feef5926af8658ddacca58d9e58d57c2527f569c88fc5644f80455ed428d5386328950d6bfa450710e0a505f946d503225604fc9e5b44fb718ac4f6a4eb34db5585c4d9b5a524d4f75064adb6b804a814d5c4a16eb894878325e4757adde470cd28145e314e34525d771449df6e24260e3244072bcf9403327793cb74fcb3c9ac8103be537023b8ebc5c3a7c42b43a3606e239944739394b9e7838c9018437796d8c363416c03420ed103345b60630f07b692fca6a6a
  | 5, 2 => 0xa7b3694aa40e69e5a30a0df3a2ff1743a2c66cd6a1beb7caa0f4b9439d6059709be569529bc757079bb7b42b9afb4b25998536c097599805971fa0b3968316db954ea561951b2a669343bd6d931ec768927b444191473b868fcde6c48e5cea488e48c7be8cb23fb78bd3b57c8bcf277e8b6947678b517b9a8aa95f9a8a6d870d89988660875e654f86afb34585caabaa84a9252184904f7d8478359a83c271d882b52f98826b7bcf81e4faa580ab36a27fd9f4ef7e6fcb1a7e20caeb7d7d16847d2619c67c7518bc7b3725fb79ff7fc678edc51376720e7973fd485a73b682ec72a6494e7295fe6c6f01e04f6ed6372a6e47af736e044e256b1ff5396a0153b2
  | 5, 3 => 0xfcdad5ecfbb6158efb28b0a1fa656e17f7e85c40f0ebdb4eee46678cedab3858e73d9162e441130fe332e4e1e2ff509ee27e8d17dee61efede6a8b70de56981fddcdfa88dd1a5b1cdc3d13c4da4f7785d8468259d82dcd65d66eefbbd608822dd5a86685d454e27bd409178fd2e01ae9d249d5bed0dfe0abd095a143d077c500d02d7668cfa9328dcf573c07cf05734bce64bce3cd1e4830ca5427f0c8373744c6399bb3c03135e2c004a950bfb5fa24bdd46967bc5f28c3bbce44b8b940cc02b8f5f0a5b8e3662bb897abfcb7f49453b434601db42c8e09b262dbebb1116135b108fc38b0d834cfaf5f3beaadce5526ad0831cbac12ec11abcdc681a984dc81
  | 5, 4 => 0xfd18c22bfced1906
  | 6, 0 => 0xfb57c4d0f892d350f3c20c30f39231c0ed5b3350ed48efb0eccb7400ea563de0e615dc80da2053a0d15d59f0c86d19d0c76b2fc0bbe273a0bbbbeee0a762c270a5a9dcf0a3edfed0a07784409ea9178097f42550962d24b095641d2093f465f090c4b1608eb11d108e5298e08c07176087be6f9086615970816162107ff5697079816f4070b6e2706b6b9590604e07305a60b080573298d0567fa510555c6d005495b4e0544534b052d688b0524aa2c04fa332104a185c90438fa7d03fe10b503e84179036c1df302d338cd02ba592d02a877cd027b432e0240b0b9022760e602249c4401575cec0106a8a50104b42a00fc1f050098a35d0084b00c007eb388
  | 6, 1 => 0x201ddecc1fa3d4321f1b30f31f154dd91f002dd71eef54901ec054711e2957a11df565bf1df4c9591de8e6291de8a87b1d8947221d815c911cc1c7601c05c4e21b8989a61b4bbe1f1af2b1cc1af080381ae554351a91377019fa4fe819b22bfc199390e81932068f18a1f77718917f94185ae160184ec8a01841966d182d023217e5a7ad17b900e11763a33b175571a11747cdcf173fcca6170d28fa170095b5167b58e8153083df151b48d3148feb9a146dd678145e7f49145b541c142bd22313e889c5127be1f0126993981212edd911f9fbb611f4ba6d11e343ee1182c6e91126a86e10fafe6d10ee966510d6ef0210d22585108dfb0010886d161042be7e
  | 6, 2 => 0x3548fe143548db4e35389f973528e20634d6594234d0681d34bf9fe833eeb11b33b311e93376f89932998b1f329818b03268995b32008a2931cf9c5931b67f2131747fcf314fc4ae314ec6a03135af8d30c2e3c5302284992fa6f1122f7567432f5a09552f364e4c2f0761fb2ee197fb2e70df342d7eac952b54dee72b1b09a12a410c0329db6eef298caa252974afef296764912913cbee28c02976285712b9285367de282b699427bf8f0327a2b1ad26fcafe82678696025dcc7ce25b515bc25999f7323a8da9422ccb644227eb0232265f7442265eabe225a76ca21f40ce021d6d25821bc88db219084bb21485a0e212acd6b20b4a5ca2092f2912090380e
  | 6, 3 => 0x480017ee47ac8bfa47a969a647a3798547989971476239784668985f466028f5458feefb453591d2451d780b44e31715441e71a943d5dff243cfd022439f427d439c6158433fa33f42a5c751429c0ff2424be401421efd3341f44f354197cdb141814761415f5d80411448a14103154f40f1111b4042a65f3fef20463fd129013f6a22b13f4b285f3e8136503e26d9273d6993383d2718ad3d1009e13cc117773cbdbb513c904c443bc9815f3b7a7d2d3b3a508c3b1c0a203a9cd8653a728eb63a60712939f48b3c39f45ca439a6d15b39955ad53980deed396b594f394fcac638650d4237f4197e36948cac365cf87635f050a635b6e0963582312935660ea4
  | 6, 4 => 0x59af2fc2592a4abf58a7d9c158814a3c57be80f757aab69857719ec3571622af56f5484356d858735627d85255f891ff55e63f97557f5c91557784d6550ce69554ffc67954d7e45d54aaacd3549ad5c0547db453547ca7b2544d5c3653b9ba0953ac12f05383453b5268f4d0522cd75c50d4a95c507c18da5051ca7b4fb718ac4f8a3cb44f8953dd4ed591294ecd1a174eb232304e740dbe4e4076434e2680794df55e994de1bf624d77510a4d10920a4d1090324cdd3a234c3ac3c24be7f4694bd0eb074b2d2a544ab096b74a974fec4a8d29604a5981814a4de9fd4a19e0d64a1963c34a0e520d49e0bbd049534563494735504940b5f64935818e48ef7a5e
  | 6, 5 => 0x69bdac71698d9ae06907c70868ac380d689eda766868de5c6844759b681ddbe967a1484c67954cdf66eb74dc66e4cb6d667b89e26666b71266595b05664ccf8565f9370265db28f36539ae466452eb0d6437af456412729763877279632c3492630604cc62f341f5628562b16227385a622643676218058a61ede05661485a9361170055610f79f460cdeb92605cf992603da032602bb2d360253dbf600516d85fefafaa5fe924465f6cc4755f3c4a0f5f16df6a5f0122605ef83f6a5ecd39a25e71f8f65e1db7645df3c6e45dd275755d915def5d6eca4c5d03b9ec5ce0e9ea5c8e153c5bc25f265bc17de35ac8644a5a85e4375a306ec759cc583a59c39d85
  | 6, 6 => 0x821890c8816e5790816628e0815e51258103242c80f382ad80f1fbb880ab36a27fa1e4517f5d02fb7e6b005c7d6b27ea7c2a65757c1d2c577bbdeb377b9de4fb7acc2fde7a92b2b77a1fcd917a1a3cad797ec6d17976ef1679200ff0790058817891b1e4784a37a47846c68b781889cd77c76e4b776db15b772d50a8764d3db5760b20f275b1cd9b75346f6c742c02fe73b682ec738a45d47356bdfb7295fe6c724b230f71fe05ed719e7983719866a070863c85706fc19e701f7d8570053df86ff14a9a6f88aa5b6f06613d6e87a2866e6a04f06e4321896df384186d5d4dc16d3049b76c3a4d1c6c39e43b6ba2e3c56a962b246a3b0f486a0da57669d42390
  | 6, 7 => 0x9537b28f95225003943e93bf934f2dc49309a0c392cb97bc92b50c7c923784189216167b91d7069f918b20139180cfe59151ee569129b3919124d90191044f1790f92fdc9071b5d490409dbe8f7d1bab8f6e3ec88f6a7ab58f40cfbb8f1475508eaae5848d7ea7078d23a8f28ce6acb38c0b847c8bc2729f8b3305c98b047cde8ae435ad8a7a9db88a76646e8a303c818a16205689f2d53c89f0de6989cec5d1897d0b8e892cc57588fcfe5588f0913588ea863b88b1c34f880cdd5b87ae7cb08786dcb986709f75862eae4f8614f04785a4a1268577d885856ebf5584fccbd184c5c787849fcae684904f7d8430e6bc83a89c8883a54d4682e41c9182771924
  | 6, 8 => 0xadce3011ad2c0b55acbd3eedac85f689ac26f4baac142108ab42051eab3644beaa4ba25ea9c61456a9ae1ba8a8fc3611a8c7d6e7a898adeca87daad0a76b4f4da768b603a74f2cc8a714e07ba6e386d1a6ddc8e7a6bf7766a6768364a5941e04a4ecb92aa4bc745ba406231da3431400a296fa28a09a887ca059fd589f6861d19f67cab99f576eec9f2bfd249eeb47399e950e899d69c5889cbbf20b9c8b5c7e9c7675b69c50c0329bd345fc9b9ffdd59b5bb1f19b27dcd09b27740c9aa6da719a77817f99e91fd099d170c5998bcfd1997d93f998b5e8a798a9cde6988f9e29981307c297c8a68397c47c1b97984a6b96d79cfa95b99e2f958263799577677f
  | 6, 9 => 0xc80b3e80c6d99631c6399bb3c4596798c445d3a9c406c3f6c3ec9935c3a85e1ec3a6712dc33ab815c3248b03c1438dfbc0f3e5dac0f3a500c0aefa8cc060a091c00bab3abf7ce44dbf269c5fbddaacddbd61fb40bcf879d7bc8b9d4cbbdddb3ebb9554cdbb61a7a0bb1d24a3ba91b1d3ba45d056ba0e68efb93e8312b8e5230cb72aadcab72081edb71d2d87b6b24ed4b64a478cb5fceca5b5b59220b59895f1b54ed320b533f09fb4b1e2a8b4a95c2eb46b1603b4081b57b394af34b388245db2aa4fc4b2a179deb1aef003b0e39820b07cd920b076dfabb06b403fafa76697af5f3beaaf5aa227af52b15caecae8e0aea6d975ae5de573ae158a96adf72673
  | 6, 10 => 0xe3fc82ace3963e6de3879866e2c5c287e2923d9de268fe58e1d78511e0b13948e0b0c46fe07fd6acdfeee7a6df4068ffdefd89bbde2b8d58ddcdfa88dd580b4fdc844934dc4fb1c3dc240b61dbbb29aedb63c4b4db18e957dae5b725d9c1ea4bd971c8c6d9150decd8468259d8078597d666a11bd63d5bf9d50b80bcd4f6a572d490f3d8d47f7a3bd43a869fd403029ad3b5dda6d38a3481d2fb1f89d29d8d76d25267c8d2355385d20478bcd1ea4df1d1bb4020d000bef7cf6ae6fbce4103fecc98182ccc7d1510cc68b3bfcc40c9a7cc3dbb03cbebf870cbda0aa7cb5b9707cb4445e2ca77f1c2c9e7ea80c9ccce99c949a14ac92362f6c89b3aa8c8897092
  | 6, 11 => 0xffbdcac9ff570bc9ff2ee50eff0d80a2fe9d1e61fe365f61fdaefc54fd0daae1fc7d7b9efc02cecffbb6158efb3eb4bffad3ffe0facfb439f93770f2f914bcf6f800593af7d668baf7c56fdaf794c018f77c0b91f6b5bc52f6815d28f35752b0f3498f0ef2ab5983f1dfc445f0ffaaaef0c1c55bf0251865f018f72beeb6c0aeedf3b601ed5e15c5ed575de8ed244c9cec4e94caebed4b1aeb8c1d7feb1a9bc8ea48cde2e978fceae83107c0e5d562d3e4ca0567e46bab43e40f73dbe407548f
  | 7, 0 => 0x19728323196939d2196926bf194d07b418bc18ae18b98c20189246be184d71d417c2485d1780280516ed244d16b4e015169ad4dc168319a4159b56a6147be17a14445611141f8fdd140ddc3213ec0a3313b478a211f546a611c9fc591113b361106602d20f4dc4690edcd7070ed48efb0ecd7e060eccb7400e62c7b30e50224f0de1f81f0db6ae630d359d660d31a8270cc3448b0c56f7340bbe273a0a5133e10a4a180909c8d28f090c4b160801277907852a5a07540f0806c8af810626d891058c8cb80544cdf6046cf47e0451cc9a03a5f4b302fbbdeb02f5fddb02c7e1c602b51b88028b04db0253480f021cff9301dd076b01c0cf2f00f26ece002f4827
  | 7, 1 => 0x33ac4949333adb5732ba0bc331c32ec3315f0dca313507a630cd8a4230c2219f30b17a1b30a941483092a0e2301873802ffd69612ee5f83b2e7627092de5fa242cfda1512cf45da32ceb381e2cd93b1d2c9d909e2b5379482ad82ba32ad2a9b429db6eef2974afef292e66d928f2496d28a5bcb42698e2d32572009524f1d90e242a74e023ea46f4237a559e2315feea22ccb644225227cd2222d26421f40ce020bd10b42070a6002039fdd7201138cd1eb180c41d7d6fd81d0c61251cf1298c1cdca4e31cc9b3b41c1160c61c02e4e51bd38e271b92f38f1b6588df1af782c81ae554351ac982de1a28899f19e4b47719c2d80519b22bfc19b15e681983ef5b
  | 7, 2 => 0x50c1bb7d509f8ca3509cfade50429db54f85907a4f1c75a54eecb50d4d2885244cae6cf64c8d80f44c8364a34c1021324b36c4a04a59818148a30f48480017ee47c656fb47c09368477294e646f3f1d646e757da4621c46945d1eda1452bb7f64514c0b444efaef644aae862448b58424488eff643cfd022436b52c04323f83b42a809fe417604ab4133469f3fd89f2f3f6a22b13ef2c9303eca17bc3e51fe3b3e22f7d83d7b1e3a3d32d0403d084ce73d0508da3cc117773ca49d893c5cd0913c153f903bcc4b8e3b4067bb3aefec363a9cdd1a3a2919be3a1a9e383913ae5c386dc67538495668376a4f6936cd5a4a3661bf2535db239334d1c21a34bd92e3
  | 7, 3 => 0x764d3db5748bed8272c1bc4471e3fb2170f150466f36b6b86f014b916ee55b736e84119e6e160c566d7b8cdc6d5d4dc16bbf6b7e6afb3f026ad54276690b0d3968f8c50e688b91116874221a686021f668273a5d67fc0bdf679e3ab8679b211f6722ad0067103ec5664a2e4d65db28f3655e0be164bb1a68644d15206438425e63d8096f62a89ff761ede05661d2dd3a618d5a7e60a45f3260a42f02608a602b6014a9d06013f4555faaa4325eea3ac05db7a25f5d45da195a910ab559af2fc2592b668a58bcfd23589696e458845ced57c4634856713ef95656782a560409b2555e780a54bb1162537f76e652e1023b52c780f052b2351452652dd551646639
  | 7, 4 => 0x9a31aaa698d247e097e4107296bc0ec5967edfc895d47bb2956af0e495546bd094acc9529437159c935864a69353153f92a935379244de83924276378fe353b78f8b65ae8f0950aa8ed4acb68ec5c3078d2c30e48c0b847c8bfac0a48b9a7c8c8b3625d88b3305c98ac1d3288a361f8588c8f86088ad1ada8726336286448212861a5c81856ebf558507f4ca84fccbd184d2c17584689b4d84135e9583b31a7d83490ab082e694cb82adecd8824f20f6824ebd7680b18522809d616c8077f7197f2d59fd7db0481d7c3a52057b901b097b7c8fb07ac3e1087a5ac63379fc07f679200ff078e4f5a278ba6f2e781b8ab177cbd182773a3b4c76abcfae768e6365
  | 7, 5 => 0xc7abb727c4628c2dc2d474bfc18ac36bc11b76cfc060a091bead66f1bea1bb17be620e8cbd15572dbbaec883bab4727abaac8f56ba47a138ba2b822db8f04debb7f96484b7d2f7b7b7794bf6b749d50ab71cf227b5e0fc76b46b1603b4659c05b3954d11b34b2de9b32747c9b2c52d47b275c1e6b19e29acb0e39820b03b1c5fb0049811af99e6ccaf359018adcd7c31ab7128a0aabb0592aa6baa8ba9536d8da8fc3611a8aceb64a888922ba837e8f9a8211e54a77db8c7a768b603a6bea662a69e95f1a54349f0a4234630a3ac4ce7a37ea8d1a32013a5a304b735a0c6aa12a039bc459f33e81a9ec6680a9e950e899deb9d439c26fc249c0a3ca09b67b39d
  | 7, 6 => 0xffbdcac9fee14d72fd73a413fd1304b1fa359d84f92dd199f7f3cd67f7d668baf77c0b91f75ba0adf62f2c48f3c7c120f3498f0ef1dccc71ee82c328ec663512ec58a0dbec4ae460ebed4b1aea5d0618e9e3dfc4e9a376e3e7baf5ffe72b167be5f93c5de45de151e4386609e3963e6de268fe58e1f09bdde173acfedf1b03fdde355179dde38353dd44ebefdc21e8aedbbb29aedb27b5cbdb152e11dae5b725da9d8c78d7b87841d7a32b09d5f72ec6d53a39dcd4d37adcd4b5a9d7d43a869fd24ac501d0c9d227d0657b73cf931936cea8ef3bcdef810bcd52d7cdcbd6d1cbca2c216cc9d81675c972257ac90dcec6c8e27018c8357a45c7bf284b
  | 8, 0 => 0xf92dd199f56a71faee12c54de5f2c308dc21e8aed43a869fc0a94172ba47a138b749d50ab40748eeb03b1c5fa42346309437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec962a89ff75d017f51481af57144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf17a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000c8c8c8c8c0c0c0c0555555555555555500ff00ff00ff00fffff00000fff00000f000f000f000f000ccccccccc0c0c0c0aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00cc00ff00cc00373737373f3f3f3feaea0000eaea0000ff00ff00ff00ff00eaeaeaeaeaeaeaea8888888880808080ff000000ff000000f0f0f000f0f0f000
  | 0, 2 => 0xaaa0aaa0aaa0aaa0ee00ee00ee00ee00ffc8ffc8ffc0ffc0c800c800c000c000aaaa8888aaaa8080aaaa8888aaaa8888fa00fa00fa00fa00ff00fa00ff00f000
  | 0, 3 => 0xaaaa0000aaaa00000000ffff0000fffffafa0000fafa0000ccccccccccccccccaaaaaaaaa0a0a0a0ff88ff88ff80ff80ffffff00ffffff00c8c8c8c8c8c0c0c0
  | 0, 4 => 0xc8c8c8c8c8c8c8c8eaaaeaaaeaaaeaaaffc8ff00ffc0ff00aaaaaaaaaaaaa0a0ffccccccff000000c0c0c0c0c0c0c0c0ff00c800ff00c000ffffaaaaffffaaaa
  | 0, 5 => 0xccccccccc0c00000f0f0f0f0f0f0f0f0ccccccccccc0c0c0eeee0000eeee0000cccccccc00000000cc00cc00cc00cc00fffff0f0fffff0f00f0f0f0f0f0f0f0f
  | 0, 6 => 0xc3c3c3c3c3c3c3c3fbfbfbfbf3f3f3f38080808080808080ffccff00ffc0ff00fafafafafafafafaffffc8c8ffffc0c00505050505050505faf0faf0faf0faf0
  | 0, 7 => 0xeaeaeaeac0c0c0c0fafafafaf0f0f0f0ccc8ccc8ccc0ccc0ffffffffc0c0c0c08888888888888888f0f0f0f0f0f00000cccc3333cccc3333ffffffff00000000
  | 0, 8 => 0xc0c00000c0c00000fcccfccc00000000ffffccccffffc0c0cccc0000c0c000008888888800000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0fafaf0f0fafaf0f0
  | 0, 9 => 0xff0000ffff0000fff8f8f8f8f0f0f0f0fcfcfcfcf0f0f0f0f8f8f8f8000000005a5a5a5a5a5a5a5acccccccc44444444f0f0c0c0f0f0c0c0ffffc0c0ffffc0c0
  | 0, 10 => 0xfafafafaf2f2f2f23333333333333333fcfcccccf0f00000fffffffff0f0f0f0aaaaaaaaaaa0aaa0ffcc0000ffcc0000fffffafafffff0f0ffff0000fff00000
  | 0, 11 => 0xfa00fa00f000f000ffffccccffffcccccccc0000cccc0000cdcdcdcdcfcfcfcf050505050f0f0f0f0c0c0c0c00000000ffccffccffccffccaa88aa88aa88aa88
  | 0, 12 => 0xfcfcfcfcfcfcfcfceeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ff00ff00f000f000ffaaffaaffaaffaaaa00aa00aa00aa00fafafafac0c0c0c0fffafffafff0fff0
  | 0, 13 => 0xff80ff80ff80ff80333333333f3f3f3f030303030f0f0f0ffcfcfcfcc0c0c0c0ff00ff00fa00fa003f3f3f3f3f3f3f3fc8c80000c0c00000ffaaffaaf0a0f0a0
  | 0, 14 => 0xdddddddd55555555a5a5a5a5a5a5a5a5faf8faf8f0f0f0f0afafafafafafafaffff0fff0fff0fff0aa888888aa888888fcfcfcfc00000000eeee0000eaea0000
  | 0, 15 => 0xff00c000ff00c000aaaa5555aaaa5555040404040c0c0c0caaaaaaaa80808080cc88cc88cc88cc88cccccccccc000000fafafafafaf0f0f0151515153f3f3f3f
  | 1, 0 => 0xfac8fac8f0c0f0c05050505050505050fefefefefcfcfcfc0c0c0c0c0c0c0c0cf8f8f8f8f8f8f8f8ccccccccc4c4c4c4f3f3f3f3f3f3f3f3ff00cc00ff00c000
  | 1, 1 => 0xf0f0f0a0f0f0f0a0ffff0000fafa0000cccccc88cccccc88cccccccc80808080ffffffffa0a0a0a0fbfbfbfbf0f0f0f0ffffc000ffffc000ececececa0a0a0a0
  | 1, 2 => 0xf0f0f0f0a0a0a0a03232323230303030ffcccccc00000000dddddddd0000000099999999999999993737373737373737555555555f5f5f5ff0f00f0ff0f00f0f
  | 1, 3 => 0xf0f0f0f6666666666666666a8a8a8a8a0a0a0a0aaaaaaaaaaa0a0a0eeeeeeeeeaeaeaeaecececec000000003c3c3c3c3c3c3c3cfaeafaeaf0c0f0c0
  | 1, 4 => 0xcdcdcdcdcdcdcdcdff005500ff005500ffffffff0000f0f0aaaaaaaa00000000f0f00000f0f0000000000000aaaaaaaafafafafa00000000eaeaeaeae0e0e0e0
  | 1, 5 => 0xff00f000ff00f000eeeeeeeee0e0e0e0ffff0f0fffff0f0f0f0f00000f0f0000cccccccccc00cc00f0f0f0f0c0c0c0c0aaa8aaa8aaa8aaa80000ffcc0000ffcc
  | 1, 6 => 0xffffcccc00000000ffffffff55555555ffff0033ffff0033ffffffff44444444f0f0f0f0f0c0f0c0ffff000fffff000feeeeeeee0000000000000000ffffffff
  | 1, 7 => 0x1f1f1f1f1f1f1f1fffff5500ffff5500fffffffffff0fff0cfcfcfcfcfcfcfcfffffffff22222222fcfcccccfcfcccccffffffff333333330000000088888888
  | 1, 8 => 0xfffffffff3f3f3f3ffffccccf0f0c0c0ffffffff505050500000555500005555ffffffff77777777cfcfcfcf0000000000000000ffccffccffffaaaa00000000
  | 1, 9 => 0xffffffff11111111bbbbbbbb33333333f0c0f0c0f0c0f0c0aaaaaaaa22222222ffc0ffc0ffc0ffc0ffffffff8080808000000000fafafafa5555444455554444
  | 1, 10 => 0xfffffffff0f0c0c0ff00ffaaff00ffaaccc8ccc8ccc8ccc8ffccffcc000000000f0f0f0f00000000fffffffff0f000003333333330303030ffffffff30303030
  | 1, 11 => 0xeeeecccceeeeccccffffffff00550055aaaaaaaaaa000000000000003f3f3f3fffffffffe0e0e0e0afafafaf000000003232323232323232c000c000c000c000
  | 1, 12 => 0xf5f5f5f5f5f5f5f5ffff5555ffff55555555000055550000ffaaffaa00000000dddddddddddddddd00000000ccccccccf3f3f0f0f3f3f0f03f3f3f3f00000000
  | 1, 13 => 0xf0e0f0e0f0e0f0e030303030303030300f0f3f3f0f0f3f3faabbaabbaabbaabbfffffffff0f0a0a00000eeee0000eeeeffff8888ffff8888c8c8c8c800000000
  | 1, 14 => 0xccccccccccccc0c0fffffffffcfcfcfcf0f0f0f0f000f000000000000a0a0a0a0f0f0f0f3f3f3f3ff0f0f0f0f3f3f3f3aaaaaaaaa000a000ffffffffff00ff00
  | 1, 15 => 0x303030303030303eaeaeaea00000000fffffffff000f000ffffffff03030303ffffffffff000000f0c0c0c0f0c0c0c0ececececececececbbbbbbbb00000000
  | 2, 0 => 0xffccffccffc0ffc0ffff1111ffff1111fffffffff5f5f5f5fffffffffafafafa000000ff000000ffffffffffc0c000000000fafa0000fafacccc8888cccc8888
  | 2, 1 => 0xaaaaaaaaaaaa8888f0f0f0f0e0e0e0e0ffffffff00330033f0f0f0f0fcfcfcfcf0f0f0c0f0f0f0c0f0f0f3f3f0f0f3f3aaaa888800000000ccc0ccc0ccc0ccc0
  | 2, 2 => 0x3333000033330000ff05ff05ff05ff05f0f0f0f0fafafafa00000000fcfcfcfcd0d0d0d0d0d0d0d00000fff00000fff0e0e0c0c0e0e0c0c0ffffffff55550000
  | 2, 3 => 0xf2f2f2f2f2f2f2f2cccccccccfcfcfcfffccccccffcccccccccccc00cccccc0000000f0f00000f0fffffffffaaaaaaaa0f0f0f0f0c0c0c0cffff3333ffff3333
  | 2, 4 => 0xc0c0c0ca8a8a8a8a8a8a8a800000000ffffaaaa000000000fff0fff5f5f5f5f5f5f5f5f000000005f5f5f5fffaaaaaaff0000000f0f0c0c0f0f0c0c
  | 2, 5 => 0xcccccccc88888888ffffffff050505050a0a0a0a0a0a0a0afafaaaaaf0f000005555777755557777ffff0f0f00000000fffffffffff0f0f0ccccccccc8c8c8c8
  | 2, 6 => 0xffffffaaffffffaa00330033003300330000000000ffffff4444444444444444bbbbbbbbbbbbbbbb2222222222222222fffffffff0f0f000aaaaaa88aaaaaa88
  | 2, 7 => 0x555555550e0e0e0e0e0e0e0e00000000eeeeeeeeffffffffcccccccc11111111111111117777777777777777f1f1f1f1f1f1f1f1ffffffff33330000
  | 2, 8 => 0xaaaaaaaa8888888800cc00cc00cc00ccaaaaaaaaaaaa0000ff55ff55ff55ff55fffff000fffff000faaafaaafaaafaaaaaaaaa00aaaaaa00ffffffffffff0000
  | 2, 9 => 0xeeaaeeaaeeaaeeaa0000cccc0000ccccff88ff88ff88ff88ffccff00ffccff00fffffafafffffafa0000000000ff00ffffffffffcccc0000fefefefefefefefe
  | 2, 10 => 0xffffffff0f0f0f0fffeeffeeffeeffeeffffa0a0ffffa0a00f000f000f000f00ffffffffaaaa0000ffffffffffffff00ffffaa00ffffaa000000aaaa0000aaaa
  | 2, 11 => 0x333300003333ffffffffffffaaaa00f000f000f000f0eecceecceecceeccffffffffeeeeeeeeffffffff88888888ff33ff33ff33ff33ffaaaaaaffaaaaaa
  | 2, 12 => 0xfffffff0fffffff0fffcfffcfffcfffc0000f0f00000f0f0fcf0fcf0fcf0fcf0ffffffffffffcccc0000ff000000ff00f0f0a0a0f0f0a0a03300330033003300
  | 2, 13 => 0xffffffccffffffccfff0f0f0fff0f0f000000000333333330055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x383030004038300c174038580c0040385428004038300c13403830000e4038300c124038440c004038400c0040383c0c004038300a0e4060340c00403830160a40482002004038180a0440180802004
  | 4, 0, 1 => 0x38444e1b4038304c0640e84402004038300c004038940c004038300c2440c88c44004060001c1e4038840c004038300c054100300c1f403000081e40e844381b4038680c0040c8240c004018300c004
  | 5, 0, 0 => 0x3830162b1aa81c682e0080140e330887036a32038300c005038305c0100281c02220001140e0c0e06c62a07060c0381b503830040600281c18060007d40e0c1788800a07060b85a005060b0562200281c182a03001452070601800a070080050045
  | 5, 0, 1 => 0x228305c4400281c44002181140e0c1f07084a07060cc0241503830800100281c182e0300140e3f0e00008a07060f87a0051e01c180b1da81c182b1100140e0c1d00400a0719870360451c0305c3900283066010007947007060dc00a07060d838005
  | 5, 0, 2 => 0x60b802050f28e0182c110ed4a40c1700400a51038300c005060f80c000f2940182e008014183e0e0003ca38278b8380050393838000228309a220007940e0c2608800a3803830384b503830942202a81c1849008014900c1591c00a070611844005
  | 5, 0, 3 => 0x3830c21c00281cc05f0e0014bc0c1f17400a0706170005b50383044002d281cb20c030014182b110143ca07060b80258529030562200281c181c0301540e0c2b87000a07060f8005652a01c182700281c1855110014a8070601800a07060f838535
  | 5, 0, 4 => 0x3830440036a81c186c1100140e6b1700400a071f0700a045038309a0035281c18063480140e6817070c4a070609c001b503830ce0600281c184e330ed40e0c0300036a0003818000441c03058651da81cc82e0e14d40e0c15888b0a07318f838625
  | 5, 0, 5 => 0x60b802000f281c18011380140e111707036a0706004003150383002060028e00e0c111c940e0c130ac44a0c38888001e503830020514281c182b029a940e0c0e014b6a0c171c002005039bc562200281c184a110014182e001b83ca540e84438005
  | 5, 0, 6 => 0x1c01c181c3b281c18060001540e0c1f8700aa0c17018001e5038407c1c00281c18270300140e0c0481800a0706018001e503830ea1c2c281c1e3e0e00140e0c17004a6a0706004e8005038cc220100281c18011101540e730100400a0003830000e4
  | 5, 0, 7 => 0x1c0b858161da81c181c001f540e0c05870f8a070617c0c00503830e20035281c1800370a140e3e0887000a07318ac446251001c18060028e00e7b1118940e0c3d08800a07061e4380050383038003c281cc62e0098940e0c3b8880aa07060d800565
  | 5, 0, 8 => 0x38300c0014281c182e4101540e0c4080400a07400b8020050383066010da81c18570015940e0c03000b6a070600400285038300c0005281c182b001a94183e001583ca540609c001e503830440037281c183e0e04940e7f1588800a38060b8387e5
  | 5, 0, 9 => 0x38310e1c00295006020e00140e0c3b88800a07060040a865038300c001da81c183f0e00140e0c1989c36a07062140c00506034562200281c183e0003940e0c0080108a07060cc381b5038307c661da8000e0c0301500e0c4180400a071183044005
  | 5, 0, 10 => 0x1c0245c8d00281c183e2e00140e111700400a0706230440054581c182700281c7c160e00140e0c001a8b4a0706228005651e01c182700281c1808008015120c1588800a07061380200503830ca0100281c180b0e06d4700c2497424a070622044005
  | 5, 0, 11 => 0x38305c820028e0180d110ed40e0c1987122a380624038005038300c002b2864123e0e00140e0c1100014a540482038005018307c1c0028e0128f0e0014181c030003ca07060cc0205503844562200281c184e1380151c0c1707036a38290b854585
  | 5, 0, 12 => 0x6070005b0f281c1833001b940e0c170001ca0706250440551c01c182e49a81c183f000ed4a8070889c00a07060f80c05503830020043281c182e0084d40e0c1f0700aa3e0e000081e5038309a2202a81c184d138014a8070600124a5403830163b5
  | 5, 0, 13 => 0xc8245c0100281c183303001432231707000a07060b9360a503830661b2b281c189a110014060c1700400a38038300099503830660100281c18980e00140e0c00158b6a071705802005038312e0100281c183e0025940e950608800a0c15800d41e5
  | 5, 0, 14 => 0x38305c0102a8e00e0c1727945c01000103ca070602c0c005038309a2200281c187111015432091588800a0706088009d5038305c1c4e281c18060010540e1a1700400a07060f802005038307e002b281c180b008014060c1588800a07060b80a6e5
  | 5, 0, 15 => 0x38300c0007281c182e001b940e0c0e0001ca07061980c00503831401c00281c18330e27540e0c0010cd4a380617444125038305c0602a8640e0c0300140e0c4a08800a070609c009f51588800040f281c1801001a940e0c1f09c00a38038444e415
  | 5, 1, 0 => 0xe0c1f014aca54038304e055
  | 6, 0, 0 => 0x1c01c182e5380180007061c4440051c01c661c2081187007530b8380565281c182e0e0018700c17198583b62a01c18830e00180e0c1987148416038305c01001598181c15888001e6038307ca30e00180e0c17000aca2603831421c1100180e0c198f8380061c01c66110e10580e0c15800ac286
  | 6, 0, 1 => 0x38305cae0e0018700c33888001e61c2b4181c002b18a80706070008461c01c921c0001187019048b8380561c18c5c1c3107987007062ac440061e01c18aa0e00180e0c1f0700041603830661c0027d87007060b838a9603830921c0029180e2e15888000464581c18330e1058700c1707000a86
  | 6, 0, 2 => 0x1c01c18b30e001870b2060b838006060b9622c0e0018a807060700a866060b838050f2c18060c1707056006038309a2e0080180e0c0e000362860001c182e008014a40c1707000b061c2bc5ca30e00187007060b91a0062a01c1e2e0e00180e0c15888005661c01d541c0001180e0c408ac00566
  | 6, 0, 3 => 0x38305c1c2c2c18a80706194380060c8245c1c15801870070623c38006038305c1c0027596c07060b8380061c01c182e330ed870070620c440061c03c5c1c2e801870b5060b8380065a01c182e0e0018700706124381261c01cc62e311598700706088003b61c01c1881110018182e0e000861e6
  | 6, 0, 4 => 0x1c0b858160e00180007060b80c0051c01c1822002119720706000ac2861c01cde1c110018a8071700400046038305c1c002e18702e0e014081e60383038220006d80e0c388b8380561c1485c1c000118182e0e2900a1e62a01c18080e00180e0c17014acb065b81c18490e0018a40c1707000a46
  | 6, 0, 5 => 0x38305ca4029598700717070b00462a01c222e0e001870070609838226039cc182e0080180e0c1707000c16038305c1c521619800717070000461c01c181c002fd83207060f8380061c2f8182e0e01597a07320b8380061c01c18bc0021197607060b8380061c01c18ba1100187007060700a6a6
  | 6, 0, 6 => 0x1c01c1865000ed85c1c15800081e66381c18810e00180ea117070000461c03038001407998c07060b8380065c81c1822001598a80717070000465c81c18810015998a07060b83800603a84222e0e0018700717014ac0461c0305c1c0fb1198607060b83800603831841c000a180e0c1f0b838056
  | 6, 0, 7 => 0x1c01c5c160e0ed80e0c17001985662a01c18330e01580e0c0e004002861c01c1833008018700765808380066501c182e0e00180e0c17070361f60383038001428980e0c0e0ac006a6038305c1c0032587007060b838c86039cc182b1100187007578b838056038305c1c02a7d8400c17070561f6
  | 6, 0, 8 => 0x1c01c182e00345870070619c006a61c03038220007980e0c17004006261c031021c0007980e0c1f07000046038b856002b0118700706000ac2861c1645c2a000799a007060b8005662a0305c002b0798000c1f070001e56781c182e0e00180e0c17338005662a01c182e0e049870072cb3454006
  | 6, 0, 9 => 0x5b0305c1c028798700706088005661c01c182e6a8018700706204005661c01cc61c310a18700c0e001081e60383056220018980007060f80056503b50182e0e01580054038304e0051c178185d000a180e0c0e01450d36038303801110018700c17070ba126038303822002899a407060b800566
  | 6, 0, 10 => 0x38305c1c5210996c07060b80a5661c01cc61c1118985207060f8380061c01dac2e0e0018700706000ac8461c178185d1100180e0c1728c020062a01c1822000ed870070609c0041603830662e008018182e0e001a61e65c81c182e0e01580e0c0e01450b06038307c660e00180e2e0e00036046
  | 6, 0, 11 => 0x38307c1c0007d80e0c198ac44006039cc041c002c18a80706070008660383038a4028a197a07060b8020061c01d961c6c0019720717000ac046038305c010010580e0c6687000b061c01c1e2e001598700c32870001e62a01c182e330ed8700c170b0380566b81c182e0e00180e0c1f07054006
  | 6, 0, 12 => 0x38305c1c0037580e0c15888004161e0305c1c00079870070619400566038305c1c003719b607060b8380060383038da000a187007060b800d961c1781e2e2e801870073f870440061c01c182e0081580e0c0e08800436038305c002b34d80e0c518ac440061c01c38051401180e0c0e0880ab06
  | 6, 0, 13 => 0x1c01c181c001a980e1c15800500462a0303800140799160c17070001e61c01c38220281187007060b9be3b6038305c1c178018702e0e000081e60383038225201580e730107000a46060b8581c158018700766870000466f01c182e0e0018a8290628c380061e01c181c110158701117070001e6
  | 6, 0, 14 => 0x1c01c18e10015980e6317070c4b066901c181c000a18a807060cc020060383038220038187007060b84e0562a01c18970e0018bc0c1717400b061c01c222e001599ae070612438006038309a2e1100187807060b800566038b838010001180e0c17004009f603830162b1100180e2e0e00008a26
  | 6, 0, 15 => 0x38305c1c0027d80e0c1709dd00061c01c18e70e21996e0c17070001e61c398182e0e39580ee4060b8005662a030382200079870070638c440562a01c18002b0a191607060b800566038307c2e0300180e0c3388800b06060b838000f3898a80717058380061c01c5c002b01183207060b802006
  | 6, 1, 0 => 0x1c01c181c003b580e0c17000ace261c01c182e0915980e6317071486266901c181c110018a807060cc380061c01c182e0e3b1878070619c440061c01c1822310ed9d607060b8380060c81c182b1100194a0c17070001e61c0305c1c003a9870e9060b8381f62a01c182e003458bc0c1717400a46
  | 6, 1, 1 => 0x1c01c1e1c000a18700c06870440060398dc82e0e18987007063bc380065b81c182e001598a803060b8380065b01c181c028a18a807060cc4e006038305622001a98700706124380562a01c1822001598a8070620400566038305c2b003b980e0c170ac4405603830ce220029180e0c170ac4e006
  | 6, 1, 2 => 0x2a01c180b0e00180e0c19870564161c01c181c003cd8a207060f8380062f2dc182e2e80187007060b8006e62a064122e0e00187007063c838006038305c1c003c59e007060b8020061c03044001d87980e0c1707094056038305c01000118705e060b8ba1261c01c18aa0e0158000c17004001e5
  | 6, 1, 3 => 0x5c81c182e0e00187052060b8380561c224181c1100187007060b9ee006061345c1c0007980e0c24870560061c01c1e1c1100180e0c15888000467b01c182e008018a807063d4380065b01c181c110158000c15888001e5038305c1c003d196c0c17070001e61c0305c661d87980007060700c005
  | 6, 1, 4 => 0x1c01c221c000a18780706004440061e01c181c000a187007060b8382467e01c182e0e0019f607060b838056060b9621c0007987007063e8380065b01c182e0015980e0c19870001b603964183e0e00180e0c0e08800d361c01c18f9110018a807060b802056038305cf80015980e0c1719802006
  | 6, 1, 5 => 0x2a080182e0e07d80e0c0e001a68462a238182e0e0018a82e0e000081e603831021c002c18700c1707001016038305c011500180e0c330ac44006038307e1c1100180e0c2a8b8380061c01c19001100198007060b8380561c01c1822003fd80e0c7f070440067e8305c1c0007980e0c268b800566
  | 6, 1, 6 => 0x383044001d90d8780706070440061c0a418a30015980ee406070002868201c182e0e06d80e0c172c400566060b8382b0287980e0c508b8380562a01c181c001a98a40c17070560061c0245c1c0040da040706070440064581c181c000a197607060b8005662a01c182e0e015870070602c443b6
  | 6, 1, 7 => 0x38305c1c1596180e0c170ae10006038305c661d90d98e0706204005661c03000561407980e0c1f070001b603c1c182e0080180e0c0e00050e261c01c181c090a180e0c4087000a46038303800422c18702e0b070001e61c418182e0e00180e0c158a8440061c01c221c11001a0a07060b838056
  | 6, 1, 8 => 0x1c01c190b0e0018700706070441261c01c18001d9a980e0c27070003b66a148182e0e00180e0c0e001488461c01c5c160015987007060b84e0061c01c190a0e00180ee4060704400603830e22e1100196e070607000286038305c2b0295980e0c338f8380064581c181c1100180e0c1707025096
  | 6, 1, 9 => 0x8681c182e0e0018700706000d484603b50182e0e16180e0c860b8380060001c1801000a156e070607044006038305c1c0d81580007060ac006a50001c181c0016d4707301808380061c01c18e31100180e0c19870020061c03044002b07980e0c3287000b061c03102002b07980e0c0e08800e26
  | 6, 1, 10 => 0x1c01c182e0e43d80e0c17070007c6038305cbc1580187007060cc4e4165b01c181c000a18700706198762861c01c18490e00180e0c17070006d61c00c182e0015980e111707000b061c01c1e2e0e0498a807060b8006e603830ca1c00291870d617070001e61c01c190e0e00187007060cc38416
  | 6, 1, 11 => 0x383056226c0018a807060b8382465b01c181c110018700706198443b603831621c000a1870070602c384162a0e00e0c1380180007060cc381b5038445c1c00291a2007060b8380561c064122e0015980e0c17070940065c81c182e029598a807060b9ee006038309a1c000a1800070600444005
  | 6, 1, 12 => 0x3830382b028a1870070644c3805603b905c1c000118700c0e000d41e61c074222e0e0018700739808380562a01c182e008018700c170700a1e6038305c9b008018700c17070011260001c183f0e0014700706444380061c01c182e0e1c980e0c2687044006061c45c1c000798182e001583cb06
  | 6, 1, 13 => 0x1c01c2c1c000a18702e00158081e6038307c1c0001580e59060b802006060f85c1c0007980e0c388b800566038322a2e0e0018182e00290ac1e61c01c5c1c0901180e0c1707002056038305c1c0045180e0c170048800603831621c1100180e0c048f838006038305c1c02a8980e0c1f0700c006
  | 6, 1, 14 => 0x2a01c182e1380180e59060ac440060383044001dac1a3407060b8381b603830382b11015870af17070001e6039cc041c15801870070607001196060b838000f27d96e0717070000461c01c18003515987118060b8011761c01c182e0295980ecb060ac440061c01c182e0e161870078b0b838006
  | 6, 1, 15 => 0x1001c183e0e001870070619c44056038305c770e01580e0c1719876b0603830ce7111001870070b070440061c0245c1c8e00180e0c508b84e006038305622000d58705e060b8ba0568281c182e0e0018700c51870011b66501c181c110018700706198ca3b6038307c2e001598a80c19870001e6
  | 6, 2, 0 => 0x1c01c191f0e0018a807060cc38416038305d1e0027d8181c000a1a61e61c01e3a0c1100180e0c589943800603830ce2e0080180e0c17070f40062a01c18330015980e0c1f17c380062a01c18400e00180e0c11001483b6038305c010006d80e0c17000ac9f61c00c181c000a18780706088003b6
  | 6, 2, 1 => 0x607000280f2c180e0c17004006e62a01c18aa0e00180e0c338ac44006038305c1c0006d8700306070440062a01c18490e0018700717070f6626038305c1c0048980e0c320b80200603c84182e0e0018bc0c170acba0061c064121c000a18700706070012060383066a10e10580e0c17199483b6
  | 6, 2, 2 => 0x5c81c182e001598181c110003cb06038305c1c001b980e0c38870002862a140182e0e0018181c00290501e6038300056142c180e0c0e000d4e06038307c1c0016d80e2e0b07000b061c0a5461c000118701904870440061c01c2c650e00180e0c0015850d365c8305c1c0007987007378b838006
  | 6, 2, 3 => 0x383000a42b0a18700706088012666901c182e0e0158780c0e088001e60383038220037180e2e0b07000a46038305c1c0049580e0c17070012461c01c18330e48da0807060b802006000000e0c0300107007060700a2866381c182e0e0018a80c170700a1e61c0305c01000798701c000a0081e6
  | 6, 2, 4 => 0x383038001427d87007060ba500061c01c19130e0018700706070440561c01c18810e01587807060cc38006038305c1c0049d8a807060b80a5660001c183e0e0154060c1707000b061c07044000207980e0c38870440060607044005207980e0c11000acb06038307c1c000a180e0c40800acb06
  | 6, 2, 5 => 0x1c01c181c02a1180e0c048b802006039a0182e0e0018060c1707000a460388c182e0e00180e0c1f070440060383044005215980e0c1f070003b603831020052159832091707000b06038310a3e0e00191607060cc38006038305c1c008018700c1709c001e61e01c182200159a5207060b838006
  | 6, 2, 6 => 0x3832582e0e00180e0c171dc380060383056220001580e0c170700c00603830122b1100180e0c170700ad360c8245c1c002919b6070619438006038305c66588ed87007060ba3c0061e01c180b0e00180e0c0e088009f603831021c1580187007060b8392b69501c181c000a180e0c1700400056
  | 6, 2, 7 => 0x1e01c182e0e0158700706124005660001c1833008015720706070002861c01c192f1100187007060cc82566038303800352c1a5c07060b8380061001c182e0080180e0c17220380061c01c181c3a4b585c1c000103cb06038305c1c0024580e0c0e0ac008461c01c18650e015870070619c44006
  | 6, 2, 8 => 0x2a01c181c028a18700706004002869881c182e0e0019720706070440064581c182e0e01580e0c17071180065c81c18810e00187007060b839306038303800521a980e0c32870560061001c182b110018705206334380061c01c18aa001598780706070006a61707000a40207987007088b838056
  | 6, 2, 9 => 0x2a01c66110e0018a80706070440561c01c181c000a19a007060b838006038307c1c001598a807060704e006038305c1c6700180e0c1707001356038445c1c1580180e0c170700ae26038305c010002980e0c1707000cc62a01c181c000c587007060b9c73461c01c182e99cc980e0c268cc38006
  | 6, 2, 10 => 0x38305c01000a180007060f80c00503831422e00159870070620438006038305c2b001a980e0c17070005b62a01c182e0015980e0c17070000a61c01c18330e06d870070602c383560001c184d11001470070609c002867d81c182e001598a807060ba500068d01c182e008018a80706070e8006
  | 6, 2, 11 => 0x2a01c18671100196c07060b8380569c01c182e0015980e0c15888002861c0245c080e0018700706070008465a01c182e0e0158a85e060b8ba0061c01c1881003b98700706088760561c01c18271100187137048b8380062a01c182e8f00180e0c0e001085a60001c182e0081547007170a801366
  | 6, 2, 12 => 0x6281c182e0e01580e0c170fc38006038305c66158ed80e0c0e088007c6038305c000d9598700706194380061e01c182e0080180e0c172c438056038305622000ed80e0c198b8381b61c01c191f0015980e0c268b83805603831782b000a180e0c17004440060001c182b1101540e0c17004003b6
  | 6, 2, 13 => 0x2a01c1801110018a80706070002861c01c1822004e987007088b84e0064581c182e0e0018700706014ac2866381c182e001599f60706070002861e01c182e0e00187007064e438006038305c27002c187007060b800926038305c940e0158700706088013262a01c1801000a187007060b8163b6
  | 6, 2, 14 => 0x2a01c181c110018a80706204380061c01c181c004f980e0c17070013d61c01c18220295987007062040a5661c01c181c208c58a807060cc381b69e01c182e0080187007060b8773b60001c182e001b95f60706070440061c01c182e334e980e0c1987082b06038305c270029180e0c5087000286
  | 7, 0, 0 => 0x1c164a40c1707000e3803d10182e0e001c7143038305c1c0038e00e731707000047039cc182e0e00148e3803832842e0e001c7007060b83800a0bd00700c17070001e71001c182e0e0ac00e3803831461c11001c7019038b838003138e00e0c19870440071c01c182e0e0027eef01c01c182e00159c700c1719838000f3ae47007060b800567
  | 7, 0, 1 => 0x1c0a40e0c17000ace38038b8380002519c700c1700838000f38e00e0c17070020071c01c180b0e08800e3803964182e0e161c00380383044001db4687007060b838057820e00e0c1707000e38038305c1c00515c0000038305c010028e00e0c1719800567038305c1c0018960e38060b8382a00079c700706070440020b8e00e0c1707238007
  | 7, 0, 2 => 0x1c01c182e01000ace3803832902e0e001c0e0c198b838005838e00e0c17070014771c1780e0c170700ae38038305c000f959c7007060b838051438000e0c268b8380061c01cc60c170700ae000001c182b1100140e0c1707000a43138016c07060b8380061c0640e0c0e00050e001c01c182e330ed87007060b854002b39500e59060b838007
  | 7, 0, 3 => 0x1c01c182e0e1ec00e38038305c1c00529c7007060b8380002b8e00e0c17070760571c01c182e0e09c00e07060b8380020ac1c7020060b838000fb801fa07060b8380061c01c182e6687000e001c0a418a30e00187007060b8380018b8e0320706070440071c01c18301707000f491c01c182e0e001c7007060b838009a381c182e5187000b07
  | 7, 0, 4 => 0x1c182e0e0ac0ac5403830ce2e0e001c7007198b838000238e00e0c0e00050047038305ca30e00148e07060b8382b000a1c0e0c198b838005239500e0c17070001b7000e0181c000a03cc38038303822001a9c7007060b838740038e00e0c1707000ee71c01c66111707000e002a01c5c1c0001187007060b8382202b8e00e731700838007
  | 7, 0, 5 => 0x1c0800e0c1707000e3803830382200011c0e0c17070562200381c182e0e0ac003b7000e0181c110003cc382401c182e0e001d1607060b8380020b800700706000ac2861c01c5c1c0010408e5403830c82e0e001c0038038b82c1c00301c182e0e00148417780e00e0c0e00050e5e038305c1c15801c714b038305c1c0039500e0c17070ba007
  | 7, 0, 6 => 0x1c01c182ea787000e38038305c1c00539c7007a68305c1c0038e00e0c33070440072a0e0182e0e0003ce3803830382a000a1c0038018305c1c0030e052070607000287000e00e0c11000acc001c01c188100159870070619c5c220038e00e0c17070013270c81c182e0e00160ef01c01c181c11001c7007a60305c1c0038e00e0c3307000287
  | 7, 0, 7 => 0x2a0e00e0c17000ace3803830382a11001c7029038303822003cf07007060b8380571c164182e0e0003ce3803830041c000a1ca807060b83801003b487007060b838007000e032091707000c380c81c5c1c00011c7007060b838009d38e00e5906334380070c81c182e0e00148e380383038000f8a1c7007318245c1c003c10a807060b838007
  | 7, 0, 8 => 0x305c1c002903cc00038305c002b2c18a807060245c1c003d4c7007060b838007a90e00e0c1707000e38038305c1c0046dca807060b838000f38e0e603060b8380071c01cb20c17000ace38a881c182e0e001c7007060b838052b38e00e0c0e088001f71c01c182e0e42000e07060b83800022c1c7007060b83800a83800182e0e0003cb06
  | 7, 0, 9 => 0x1c01c181c000a2a8e387301c182e0e015c0e0c1707056002b38e0186717070001e7000e00e0c0e000d4c382f01c182e0e001c0e0c1719838005838007007060b8380561c01c182e0e2ac00e001c080182e0e07d80e0c1707000a40238e00e0c17070002872a01c182e0e0000ae001c0b83800020798700706198ca1c003ad87007060b838057
  | 7, 0, 10 => 0x2a0800e0c1707000e38aa81c182e0e001c70070620c5c1c0038e00e0c172f0380071c01c186717000ace07060b8cc1c00291c70ad03830380014381c182e0e0a800b07103000e0c1707000e38038305c1c11001c5207060b838005838e00e0c17070003b71c01c18811707000e001c01c5c002b01180007060f85c1c0030000e0c1700148566
  | 7, 0, 11 => 0x1c01c5c1c0007c08e3803d58182e0e001ca838038303800143a2c7007060b8380071c01c18e7170700ae38038305c1c02a19c70070607044d80038e00e0c5d0b8380071c0a40e2e0e00008e38039cc182e0e015c0e0c1707054005238f07007060b8380071c01c182e0e00108e002a01c18330e001a8038038b838000238000e0c17070009f6
  | 7, 0, 12 => 0x2a4680e0c1707000e00038303800142c187007658303822003950700706070440071c01c182e0e1880ae38038305c1c004b5c0e73060b8382b0038e00e0c17020380071c01cb20c0e00050e38038305c650e001c7007ac0305c1c0038000e0c0e00050d365c81c182e0e000ace389b81c182e0e001eae380383038001438e00e0c1987000417
  | 7, 0, 13 => 0x1c01c18670e00050e38038305c1c00159c0054038305c1c02b0007007060b802006038305c1c15800c4e00038303822002c18a807060b83800143d6c7007060b8380070001c181c0029050c38060b8380002879eb438038305c1c0038e00e0c0e088003571c01eb20c1707000e3803964181c11001c7007060b8380572b8017207060b838006
  | 7, 0, 14 => 0x1c01c182e0e1040ae54038305c1c11001c705e060b8385d0038e00e0c17570380072a01c182e0e00076e000383038220029187007060b80056773ad87007060b8380071c01c182e00014ace07060b8ccb10e001c7007060b838002c3800780706070440061c01c180917000ace38038305ca30e015c7007060cc5c1c02b8e00e0c17000ac1e7
  | 7, 0, 15 => 0xe00e0c1987082c38038305c22000edc0e0c17070560020b8e04007060b8005671c01c5c660b07000e072c8305c1c002c1e783803831541c0038e00e0c17000ad607038305ca30e0ac00e07060cc5c1c15801c7007060b83800afb8007007060b84e0061c01c18670e08800f5e1c01c182e0e001c7020060b838000f38e00e2e0e000095d7
  | 7, 1, 0 => 0x1c01c182e718700ae070619c5c1c002c1e3438060b838000f38007007062a8380061c0305c1c0007aa0e3803831ce2e0e001c7007060b838004338e0182e0e0003d627000e00e0c2487000c380c81c182e0e015c7007060bac21c0038000e0c170ac440061c01ce60c1707000e38039645c1c00011c7007060b8005699381cb20c1707000a47
  | 7, 1, 1 => 0x1c01c182e0e01408e002a01c182e0080180e0c338b83800523800700c170700a1e61c01c181c3a00050e001c148182e0e001870070607000051438e0182e0e000501e78d0e00e0c17000ace38038305c1c310edc3207060b8382b0038e0c60c17070001e71c01c18090e00050e38038305c1c00109ca93c038305c1c003d8c7007060b838007
  | 7, 1, 2 => 0x1c01c18331707000e38038305c660e015c7020038303800143800182e0e0ac001e6001500e0c1707000c001c01c182e029598700706070440002b8e0182e0e088001e71c0305c1c000ec3ce001c01c182e0e16187007060b800561438e00e0c0487044007780e00e0c170700ae007d81c182e0e00187007060b92e1c0039500e0c1707000567
  | 7, 1, 3 => 0x1c01c182e0587000e07060b8cc1c15801c7007060b838007fb8e0400706070440071c01c182e0e4cc00e00038305c2b0015987007060b8382a02baf47007060b8380071c01c19641707000e38038305c1c00105c7007060cc5c270038e00e0c173e4380071c01c182e11000ace38038305c001d959c7007062045c002b381c182e0e0ac00047
  | 7, 1, 4 => 0x2a01c182e0e000c4e07060b8380052015c7019038305c1c003cf0700c17070001e703830122e0e00148e541c01c18330e001c70071707000040f38e00e0c17070009f78d0e00e0c0e00050e07060b8382b15001c0e0c17070003b21b8000e0c17070001b6038305c1c0001560e07060245c1c002c1c7007060b9ea1c0039500e73060b838007
  | 7, 1, 5 => 0x1001c182e0e00148e38038303822000a1c700706070003b143d01e007060b8380071c01eb20c17000acf3c1c01c182e00159c7007060b9c61c0038e0182e0e000ac1e7000e00e0c0e01450c20038305c1c002c1c7007b30305c1c0038e00e0c17070006a78d0e00e0c0e08800e38038305c1c004edc00b9038305c002b30e00e0c1707001657
  | 7, 1, 6 => 0x1c59c0e0c1707000e54038305c1c00105dec38038305c1c0038007007060b8005661c01c181c1100076e3803830380014211c0007060b8380100301c1833508b8380072a01c182e5187000e00038305c1c002898a807060cc5c1c0038000e0c0e0ac002865c8e00e0c1707000e3803831781c000a1c003803830382202b000700c17070001e6
  | 7, 1, 7 => 0x9e0e00e0c0e00050e54038305c1c0027dc0007060b8380558301c182e0e00050b071c01c181c000a25ae001c01c18671100196c07060b8380002b8f0700706070440071c01c182e0e002d0e001c178182e2e80180e0c17070002869b9507007060b8380570001c181c1588800c38038305c660e001c7007060b8cc1c1dbaf4a807060b838007
  | 7, 1, 8 => 0xe00e0c0e00050c3803c74182e0e001c0e0c17070440052381c182e0e001483b79e0e00e0c0e08800e3c038305c1c11001c70070619c5c1c02b8e00e0c0e000ac28703830ce711707000e00038305c1c5201587007060b83800b4b81c182e0e08800b07038305c1c000ed60e07060b83800520a1c7007060b8380091b9503207060b838007
  | 7, 1, 9 => 0x1c01c18331707082e541c01c182e00801ca807060b8cc1c0038e00e0c198b800567000e00e0c0e08800c001c01c18810e001870ad038305c1c003bd8a807060b838007001500e0c17000acc000001c183e0e00140e0c338b8382b003bc0a807060b8380071c01c182e0e00206e3803830382200159c70070620438002b381cb2d4060b838007
  | 7, 1, 10 => 0x1c01c1809170700ae38038305c1c000d5c716b038305c1c003800700706194380061c01c182e0e01668e38038305c66000edc7007b50305c1c003d5c7007060b838007038305c1c0015960e38038305c1c00499c7007060b9541c0038e00e0c174cc00567002d80e0c170700ac001c01c181c0021187007060b800412b3bec7007060b838007
  | 7, 1, 11 => 0x2a01c181c11001870070607000411438000e0c1707000e261c01c182e0e4bc00e3803830661c000a1c70070619c5c1c00381c182e0e0ac00057001500e0c0e00050c004581c182e0e00187007060b838000db81c18091707056007000e00e111707000c001e01c182e0e00187019038305c002b381c182e0e00148567
  | 8, 0, 0 => 0x1c01c182e0e000c4e38039cc182e0e001c0038038305c1c0030e00e0c17070005679e0e00e0c1707000e00038305c1c1580187007060b838220038e00e0c17070003b71c1780e0c1707000e001c01c182e0e01587007060b83800143c687007060b8380071c0800e0c1707000e38038305c1c00015c7007060245c1c0038e00e0c17070001e7
  | 8, 0, 1 => 0x1c01c18671707000e00038305c1c0029180007060b838005831507007060b838007000e00e0c0e08800c001c01c181c000a187007060b8382a0038e00e0c1719838007000e00e0c17000accf01c01c182e0e001c0038060b838000f30e03207060b8380071c01c182e0e00082e38038305ca30e001c7007060cc5c1c003800a807060b838006
  | 9, 0, 0 => 0x7007060b838006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8507ffe260b3d7bfd1d9dbfa1831850888b003d01781d802fffa8507fbe260e40f087203990b3d7bfd1d9dbf5e7ce7af7774f
  | 0, 1 => 0xfc2fe87e27fd04c28402e26240fff8507ffe260fc2fe87e27fd0fffffffffffff1254a7815150ffc28407e26240e78f18739b9b0
  | 0, 2 => 0x5e2ce62f3774dfc2fe87e27fd0fffffffffffffb007a85001d905e7ce7af7774f5e7ce7af7774ffc2fe87e27fd0fc2fe87e27fd0
  | 0, 3 => 0x5e78402f762400007af8001d9ffff8507ffe260b3d7bfd9f9fbf5e7ce7a35350ffe7fefff77fdffffff87fffff0b3d7bfd9f9fbf
  | 0, 4 => 0xb3d7bfd9f9fbffe7fefff77fdffffff87fffff05e7ce7af7774ffffffffe66642a3871e51999bdfc2fe87e27fd0fffcf7ffff76f
  | 0, 5 => 0xb3d7bfd1d8422e78f1e739b9bdb3d7bfd9f9fbffff8507ffe260b3d7bf8040402b007a85821f90ffff5e7fffbfd1870e18c64642
  | 0, 6 => 0xaba75e559d9fdfffffff7dfdff020406011110dfffff87fffff0ffffffffffffffffffffffffff0000000000000ffaffe7fbfffd
  | 0, 7 => 0xffffffd1d9dbffffffff3dbdbfb3d7bfd9f9fbfffffffd1d9dbf1254a7897170fe78f1e739a020b3d01059f8220ffffff8040402
  | 0, 8 => 0xa380105198020f7dfbf8040402fffffffffffffb3d01051d80201254a780404025e7c462f7734d460c06231310dffff5e7fffbfd
  | 0, 9 => 0xfc2847fe2624ff7dfbff3dbdbff7dfbff3dbdbff7dfbf8040402b9f3f9dcecef2b3d7bfd0c8cb2e78f1e739b9bdffff5e7fffbfd
  | 0, 10 => 0xfffffff7dfdff4c28402606040f7dfbff3da422fffffff3dbdbf5e7ce7af7774ffff8507ffe260ffffffffffffffff8507ffe260
  | 0, 11 => 0xfc2fe87203d90fffffffffffffb3d01059f8220b3d7bfddfdfff0000000c242401050a18040402fffffffffffff5e7ce7af7774f
  | 0, 12 => 0xf7dfbffbfbfbffffffffffffffe78f1e739b9bdfc2fe87203d90fe7fefff77fdf5c2ce02e27740ffffffd1d9dbffffffffffffff
  | 0, 13 => 0xfe2fee7f37fdd4c28402e262400820400c24240f7dfbfd1d9dbffc2fe87e27fd05c78e1ae66642b3d01051d8020fe7feff353d9f
  | 0, 14 => 0xb3d7bfd0c8cb2460c06231310dfffffff3dbdbf5e7ce7af7774fffaffe7fbfffd5e7ce7af7774ff7dfbf8040402fff8507ffe260
  | 0, 15 => 0xfc2f487e27bd05e7b482f76ad000000008202005e7ce7815150fb257afd971f9fb3d7bfd860602fffffffffffff0000002e26240
  | 1, 0 => 0xfffffff3dbdbfa1831850888b0fffffffbfbfbf1050a18860602f7dfbffbfbfbfb3d7bfd1d9dbfefaf5e779f9fdfc2fe87e27fd0
  | 1, 1 => 0xe78f1e739b9bdfff8507ffe260b3d7bfd9f9fbfb3d7bf815150fffffffa35350ffffffff3dbdbfffff587fffbf0f7dfbfa35350f
  | 1, 2 => 0xe78f1e231310d4c28402202000ffffff8040402b3d7bf80404021254a7897170f4c28402606040a183185cacaf0e788b1f39a422
  | 1, 3 => 0xc24240edab58768e8f0565ca7a35350f5e7ce7af7774fffffffffffffff7dfbf80404025458a1aa62602fffffff3dbdbf
  | 1, 4 => 0xb3d7bfd9f9fbffc2b487e26ad0ffffff8041d9f5e7ce78040402e78810739a0200000002f3734dffffff8040402fffffff3dbdbf
  | 1, 5 => 0xfc2f487e27bd0fffffff3dbdbffff8f1fffe6621870400c64240b3d7bfd861f92e78f1e51999bd5e7ce7af7774f0007af8001d9f
  | 1, 6 => 0xffffff8040402ffffffd0c8cb2fff8507ffe260ffffffd0c8cb2e78f1e739b9bdfff851fffe262ffffff80404020000007fbfbfd
  | 1, 7 => 0x1870e18c64642fffb587ffeaf0fffffffffffffbbf7ffddfdfffffffffa646442f7dfbffbfbfbfffffffa646442000000093130d
  | 1, 8 => 0xfffffff7dfdfffffffff3dbdbfffffffd0c8cb20003080000890fffffff6cecf2bbf7ff80404020000007fbfbfdfffcf78040402
  | 1, 9 => 0xffffff80404025e7ce7a646442e78f1e739b9bd5e7ce7a646442ffaffe7fbfffdffffff815150f0000007fbfbfda1831850888b0
  | 1, 10 => 0xfffffff3dbdbffc2feffe27fdfb3d7bfd9f9fbfffffff80404021870e18040402fffffff3da4224c28402202000ffffffa242402
  | 1, 11 => 0xfffffffffffffffffff80c84225e7ce7ae666420000002e26240fffffff3dbdbf5e7ce780404024c28402606040a007085001990
  | 1, 12 => 0xe78f1e739b9bdfffb587ffeaf0a180105088020fe7fef8040402b3d7bfd9f9fbf00000059b9bbdefaf5e779f9fd5c78e18040402
  | 1, 13 => 0xe78f1e739b9bd44080022020001870e18c646425e7ce7af7774ffffffff3db52f0007af8001d9ffffcf7ffff76fb3d7bf8040402
  | 1, 14 => 0xb3d7bfd9f9fbffffffffbfbfbfe78f1e72039900000000c242401870e1ae66642e78f1e779f9fd5e7ce7a243502fffffffe67fd2
  | 1, 15 => 0x820400404040ffffff8040402fffffff243d92ffffff8444442fffffffe66642e78f1e739b9bdf7dfbffbfbfbf5e7ce78040402
  | 2, 0 => 0xffffffffffffffff8507ffe260fffffff3dbdbffffffffffffff000007800000fffffffd1d84220007af8001d9fb3d4b7d9f972f
  | 2, 1 => 0x5e7ce7af7774fe78f1e739b9bdffffff8040402e78f1e7bbbbbde78f1e739b9bde78f1e739b9bd5e7ce78040402b387be59b9fbd
  | 2, 2 => 0x4c28402606040fc2fe87e27fd0e78f1e7fbfbfd0000007bbbbbda3871e51999bd0007ae0001d9de78f1e739b9bdffffffd0c8422
  | 2, 3 => 0xefaf5e779f9fdb3d7bfddfdffffffffffffffffb3d7b859f9fb00000a18000402ffffffaf7774f1870e18860602fff8507ffe260
  | 2, 4 => 0x820200565ca7ab7370f0000007fbf36d0000000dbc26db9f3f9dcecef20000005cacaf0fe7ce7fe666421870e18c64642
  | 2, 5 => 0xb3d7bf897170fffffff80404021870e18c64642fffcf7f3da422a1831850888b0fff8f18040402fffffffffffffb3d7bfd9f9fbf
  | 2, 6 => 0xfffffffffffff000000000000000000001999bda1831850888b05e7ce7af7774f4c28402606040fffffff3dbdb25e7ce7af7774f
  | 2, 7 => 0x50888b01870e18c646420000007fbfbfdffffffd9f9fbf0000000000000edab58768e8f0e78f1e739b9bdffffffa646442
  | 2, 8 => 0x5e7ce7897170f03d01781d802f5e7ce7af76642fdaff87eafff0ffff587fffbf0fe7fefff77fdf5e7ce02f77740fffffffffe662
  | 2, 9 => 0xfe7fefff77fdf0007af8001d9ffe7fefff77fdffffff87fffff0fffffffffffff000000019802dffffffd9f8622fffffffffffff
  | 2, 10 => 0xffffff8c64642ffffffffffffffffc567fff36d1820e00c24640ffffffaf76642ffffffffffff2fffcf07fff7600004a7800150f
  | 2, 11 => 0xffffffffff76f038016019802dffffffffffffffffffffffffffffffff897170ffc2fe87e27fd0fe7ce7ff7774f
  | 2, 12 => 0xfffffe7fffffdfffffffffffff00070e000199df78fbe7bbbfbdfffffffffffff0007a80001d90e78c16739b12d4c28402606040
  | 2, 13 => 0xfffffffffffffffaf5e7fbfbfd00000026060400180100088020
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00000001c0000038f9c39d7c888b807f01f83fc03fff00007f80000c00e00600380030c19d0000038063c628377747
  | 0, 1 => 0xf801807c00780ffffe3fffffc70630000374000f80fe07c03fc0063c7e837777f0000000000000f800007c00000c70e006383800
  | 0, 2 => 0x60c620303744300de018037c0f80ffc7c03ff8000000000000006300003740000630000374703c00e606003f40f80e607c03800
  | 0, 3 => 0x630000374000000fff8003fffc7300063f400030c19d18787bb063c628303004f80fe07c03fc0ffffe07ffffc000001c0000038
  | 0, 4 => 0x1c007073b063c628377747f80fe07c03fc0063c628377004f8c19d7c0000000001c0000038f800007c00000fffc62ffff747
  | 0, 5 => 0x30c19d0000000c70e1e638383c30c19d180003836f0001b7c00030c19d00000003001801800780fffe1e7fff83c38f1e19c7c7c3
  | 0, 6 => 0x8307c8404078cf3e7ee78787c0000000000000f8cfe07c03fc0c73e7ee3f7f7ffff01c7ffc03838c1811c08080c70e7e6383f7c
  | 0, 7 => 0x63c7e8000038c73e7ee38383c30019c18007b8ffffff80000380000000070703c70e1e638000030ce62987b844ffffff8000000
  | 0, 8 => 0xf0cf9d0000000fff19d7ffc03830c00000000000000000000000063c020377004060c020303004c73e1e63f783c
  | 0, 9 => 0xf8001ffc0003fc70e1e638383cf7cf9f638383cc70e1e0000000c1327ce0f4f7b30c19d18080b8c7001c6380038fff01c7ffc038
  | 0, 10 => 0xc73e7ee38787ccf3e62e787844f7c19d6380000ffffffe38383c063c628303744f8c0007c78000fffe7effff83cfff0007f80000
  | 0, 11 => 0xc00e606003800fff19d7ffc7bb30c000187800038c19d1c7c7fb38c1811c7c7c330c1810000000f8cffd7c7bffb000c600073743
  | 0, 12 => 0xf7cf9f7bfbfbf36fdff9b7f7ff060c1e030303cf80fe06003800fe3fe2ff77fc7000c600003740c73e7e8000038ff3ffeff83ffc
  | 0, 13 => 0xf80fe07c03fc0cf3e62fffffc70830609c7c7c3f7cf9f0000038f80fe06003f40ffffe3fffffc70000000000000fe3fe2e303804
  | 0, 14 => 0xf9c39d7c888b83ecd831f0b084c70e7e638383c3efde39f7f7c7ff0ffe7f83ffc0000000070703f7cf9f000000036f0000374000
  | 0, 15 => 0xf800007c0000006339d03748b830c1811878783063c628000000300180187078330c19d1800000c73e7ee38383cf9c3817ffffc7
  | 1, 0 => 0xc00e7c6003838c1021c6080838f7fffffbfbfbf30c1811878783c70e1e63f3f3f30c19d18080b8cf3e7ee78787cf801807c00000
  | 1, 1 => 0xc70e026383804fff00063f400030c180187878330c19d0000000ffffff8303004cf3e7ee38383cfff0007ffc00036cd9f0303004
  | 1, 2 => 0xc70e1e0303004c73e62e383804f8c19d0000000f9c39d0000000c9020064f0f03ffffe3ff8f8c4f9c39d7cfcffbc701e1e3807c3
  | 1, 3 => 0x1c7c7c336fdff9b0f0fc060c020303004063c62830300436fdff837777f36cd9f0000000f7cf837bfbf87c63e7ee003838
  | 1, 4 => 0x38c19d1c787bbf803807c00880ffffff800383c063c628000000c7000063800000000000377747c73e7e8000000063c7e830303c
  | 1, 5 => 0xf80e007c0380036fdff830303cfff1e1fffc7c338f0001c7c00030c19d1800780c70e1e0000038060c620373747000ffd0003ffb
  | 1, 6 => 0xfff19d0000000fffffffc888b8fff002fffc004ffffff98080b8c70e1e6003838fff001fffc00336fdff80000000000007ffffff
  | 1, 7 => 0xf9f3e1fcfcfc3fff3807ffc880ffffffff83ffc38f1fd9c7c7fbffffff8307044f7c19d7bf87bbffffffe7878440000000070703
  | 1, 8 => 0xffffffe78787cfff19d6380038ffffffe08083800039d00008b8ffffffff8f8fc38f1fd80000000000007c7bffbfffc628000000
  | 1, 9 => 0xffffffe480800cf3e62e787844c00e1c6003838063c628307044f80ffc7c03ff8ffffff800000000000063f7f7ff9c19d7c880b8
  | 1, 10 => 0xffffffe380038f80fe2fc03fc730019c18707bbf8cffd000000038f1e18000000ffffffe380000cf3e62e383804ffffffe383804
  | 1, 11 => 0x36f19d1b7c7bbffffff8088038063c6280000000000007ffffc7ffffff830303c3efde38000000c73e62e3878440000000000000
  | 1, 12 => 0xffcf9f7f8b8bcfff39d7ffc8b8f9c0007c88000fe3fe28000000f9c39d7cf8fbb00000018787bbcf3e1e678783cffffe38000000
  | 1, 13 => 0xc60e1e630383cc70e02638380438ffe39c7ffc7073c6283f7747ffffffe383004000dff80037fffff0007ffc70300001c0000000
  | 1, 14 => 0x30c19d1878038fffffffbfbfbfc70e1e6003800000000007474338f1e1fffffc7c70e1e678787c063c628003000fffffffc03fc0
  | 1, 15 => 0x830608404040063c7e8000000ffffffe003800ffffff8404040fffffffc00000c0001c600003836cd9f1b7b7bfcf3e628000000
  | 2, 0 => 0xf8cffd7c03ff8fff2007ffc800ffffffff8b8bcffffffe3f7f7f00001f800003fffffff8000000000e7e8003f7f30c0001878703
  | 2, 1 => 0x63c628374703c70e1e030303cffffff8384004c70e1e7bfbfbfc70e1c6383838c70e7ee38387c063000000000030019c18007b8
  | 2, 2 => 0xcf30006784000f8cfe17c0bfc0c70e1e63f7f7f0000007bfbfbfc1021c6080838000ffe0003ffc06001c0300038fffffffc88000
  | 2, 3 => 0xc73e7ee38787c30c19d1c7c7fbf8c19d7c787bb30c18018787800001e180007c3ffffff837774738f1e19878783fffe62ffff844
  | 2, 4 => 0x1878783060c0203737070000007fff7470000001ffc7fff9f3fdfcfcffb0000007cfcffbfe3c62fc0000038f1811c7c783
  | 2, 5 => 0x30c19d0070703ffffff9c080800030608074743c73c62e380000f9cffffc8b8fcfff1e18000000ffffffff8383c30c19d007073b
  | 2, 6 => 0xffffe2fffffc7073002838400400000003fffff30c19d18080b8cf3e62e7f7f47063c628307044ffffffe383800063c600377743
  | 2, 7 => 0x7c888b830f1e1987c7c30000001b7f7ffffffff98787bbc902006480800ffffffff8f8fccf0e1e678383cffffffe784000
  | 2, 8 => 0x63c62807070300c01d007803b063c628374000f9cffd7c8bff8fffe007fff800c63e62e377f47063c600377740fffffffffc000
  | 2, 9 => 0x363de29b777c700019d00007bbf80fe07c73fc3f8cfe07c7bfc0fffe7efffff7f00000003fc03fffffff9878000f7fffffbfffff
  | 2, 10 => 0xffffff9c7c7c3feffffff7fffffffc027fff0043801e01c007c0ffffff8374000fffffffffffc0fffc607fff740000c628003747
  | 2, 11 => 0xe628003844ffffffffff74707001e038003c30cdfd187b7fbffffff9b7f7ffffffff8070703ff3fe2ff87fc4fe3c62ff77747
  | 2, 12 => 0xfffffe7fffffcffcfff7ffbfff000e1e000383cf70f9e7b83fbcfffffffffc7bb000fe00003fc0c70c026383004c80e606403840
  | 2, 13 => 0xfffffd7fffffbff0e1e7f8383c000000678784401c01d0088038
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 364 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 364 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 364 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 364 then wireAt i else 0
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
  | 4 => 1
  | 5 => 35
  | 6 => 231
  | 7 => 173
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x363416c0
  | 5, 0 => 0xf4c7a5f2f323ba41ebd716dde40f73dbde80e155da9d8c78c09d241ca9ae1ba8a3ffb7afa29cd20c953ebe58938c990d8afe2d8987d6888e864274c8850d7bd5837da6367bf01e4d7b9de4fb77ab928e5fbfdcfb5d54ea1955f891ff550ce6953b41f1dc3216998b27ef1b2f26287ffe2426c2c71ddf4d491b0c17560b125bfa0a070029036c1df30274adcc
  | 6, 0 => 0x344e166f340c055d33641e9c3342c8b830b17a1b2e7596672df8a9bb2cfd4cb22c05dd8b2ad82ba32a4abc0b26bcb7da22a81639228dce742039fdd72014b8841fe205301f8294af1f6b357b1ea65d111d7550671cdca4e31cb356241c0015e91bdc203c1a3d0b5f19b9c868185e1bcc184d71d41789bd0c1783d36c178028051658ec5615459a96153315f21411bdaa13b13c8e132809e3126c23b31184e4d21113b3610f97bb250f4dc4690f0a2ca10ec564b10d8687440cf7c80e0ce919930c12d1f908b3b506088b9c37078288e8076a3e3a071ebcc606a5dad805eb793805e90f630330b35302bef4f101766d8100f8abef00cc52f70012918d0010041b
  | 6, 1 => 0x6ff442ca6f9ee2de6c5e9d666ae3ca9369f194fb69904ec9693104d26886960f684ea6b86814568d67fc0bdf6684d1f36651dd8a6624a083660234196552ddc964ef0a7e62d8cb5d61d2dd3a60e1902460a45f326014a9d05f734c1e5ef5b1065d54ea195cf3f3cf5c32b0175a1ac1b159d2d77959c4be8e58e4190158d7e68458bcfd235745e0fb570000b755e2737252e1023b50fcb6f2509b8e21506d52fe4fce462c4e944b3c4ddc693a4b3060ba481af57143df8d02436b52c04323f83b417c5d4240d79020405d83e23f313b653f2ff9fb3e51fe3b3d7b1e3a3d3209773cd605ff3c394efb3c153f903bcc4b8e395f96ae36287075354550b734bd92e3
  | 6, 2 => 0xca2c216cc622b061c5627f99c463bb14c3cb5e91c2d474bfc24f6655bd15572dbce92dbfbaac8f56b749d50ab62fce1db5b4c94fb34b2de9b2ef1dc7b2c52d47b2a00218b1a7c4f6b187c3e5b03b1c5fb0167aacaebf2423aebbf6c4ad975e97aa939139a99d6bb8a22d274ca1ff3317a1745b989ed629319e1316ff988d0e0396c57ec896221b2195d47bb2952c8f2194a622e593fff13f90fb28698ec5c3078e6a85208e26e5f78e0be2db8d2c30e48bb038a88b7137ab8afe2d898a7a9a9d88ad1ada85b9a3c884689b4d8341e6cc82843189819b4b08807da9b3801be8ee7f3bfced7e12fb787dd241b97b901b0978b94480781b8ab17603a2dd74391d8f
  | 6, 3 => 0xfd93ab53fd73a413fd03f230fbcb785cfba0428cfb49ed4bfad792e2f61b6f81f5f4fc2af56a71faf515cb6ef4e07db0f49b75c0f3cbf3d1f3c7c120f1cd96d2ee12c54dedad006bed2e695fec6f887be836ca65e7e9b955e65553bee5a19da1e4db98e8e3dba162e3c4bfade1909ee4e0a41ba4dcc9e4eedc21e8aedb4cfa0fda9d8c78d464771fd03db7cacffd159fcfba4a1ccec12179cb5c9090
  | 7, 0 => 0x4864ec2d481af571479295b946d957714541e848443331984125de8a40fd5c89400015073fe16c1f3f1911403cf2ea2c3c394efb3bbd9fd83b9517d93b8c25f9399a6f8b3889bf72375c328c36c151b1358f846f3578c84e33513a6031b30d7c2dadaeb82d6782ad2aa950482880e0ed2862de56280c081525029ba324c4815c24bad1af241a19e72358f6eb22f2b3902232fccd21da3c20212bd5321ed943511dbf2e791c91f0b51b9b06e31957081117a485a0167ebc1d1658ec56161ad83314c25be7147387c8141a2b171373217a132809e3131d3b54122bc8a90f52f7e70db3a33c0b8bbf6b0ae68dfb05a02dba0499b2c10402104d0346c6ec00f8abef
  | 7, 1 => 0xacd99b96aba7945fa86c13e6a6ea9da8a3dc3944a10a5eb9a0e18795a022680c9f1f0e929cee05e09bea8a5f9bca851896f519d996221b2194ffe11f94dbd1b49492ddb29291ef9691869cbe90943691902d5b0c8ff96af68e6a85208d8425078a7a9a9d85cf5b4385a3bc0f8302b3d68284318979ff8fe975a337077547f2db71cce6397128b4976f1f7e7a6bf88c416a75398c69904ec96986998d694152886814568d6724e6de6608c4136430b85d62125aeb61b0ce8d5e4f53365e4e7aea5d017f515bcd8fcd5ab5abb159bf3e13595bb8d455e7a0d6538ed0be5310cae8526f455b51529dc44e31041e4cfebf194cf00d334c6505a34c50a0f34b550f71
  | 7, 2 => 0xff33d146fe971ab2fb1c975df56a71faf071128befb5a3deee9b0dd6ee12c54deac36ef1e8f3ed30e8dba282e836ca65e7311744e6527f1ce5f2c308e183f5d5de7c5035dc5b1b28dabcacbbda5e734ed358ca24d0e21cd5cdc8ba32cd7353edca94fea2c47d69b0c3cb5e91c3827a75c169a7a0c0c29e03c0a94172c08ae272bf3e41cdbb5f66ffba11faf3b96af156b9653685b95ca379b8e919f6b8db3bf4b7aa7e56b6e02c80b40748eeb1838f47afe37ca7
  | 8, 0 => 0xfe971ab2a0e187954e31041e46d9577119570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3884200
  | 5, 0 => 0x8400880058842000000000058842000021040210122000a2108000084100000000021040200161208000084100002104000848200840488000084100840288021002200062108021012200002104003848200840088005884200852108021101200812108000084100812108021002200842148020484200
  | 5, 1 => 0x2884200852108005884200
  | 6, 0 => 0x8000000200000008000000000000008000610000000000008410000210400000e10000210400000000200018400000000100000000008410000000004004810000120400000610000000000000000000048400000000000210400000000000000000000a100001204000012100
  | 6, 1 => 0x4000610000000000000000200000008000a100000000080012100000000080000001000000000000000000384000000002000000080002100000000080084100002104000000001000000080002100000384000000000000000080000001000000040002100000000080048100000284000000001
  | 6, 2 => 0x28400000210000000000000000000028400000a100000000000000001000000080000000000284000006100000000000000000000000000006100000000080000000002104000000001002104000002100000000040000001840088000000000000484000006100000384000000002002104000012100
  | 6, 3 => 0x8410000000008000210000000000000000000210400008410000000004008410000210400008410000210400000000100000000000000000008400000e10000210400000610000210400000a100000000080000000002104000000000852108000048100000484000084100002104000000002
  | 6, 4 => 0x8000000000018400000000000210400000210000000008001210000000000000210000210400000000000210400000000000210400000000000000008008410000000004000000100000000000210000000004008410000210400188420000028400008410000000000008410000000004000a100
  | 6, 5 => 0x8400008410000000008000000100000000000210000210400000000100000008008410000018400000000000000000000000000210400000a1000000840000841000000000000000010000000a1012200001204000000000000000080000001001204000000000000000040000000002104000002100
  | 6, 6 => 0x28400000000000000000008410000210400000000000210400000000200210400000000000210400000a100000000000000000000084000084100000184000000000000184021040200000284000084100000000000084100002104000000000002104000006100000284000000000000000005884200
  | 6, 7 => 0xa10000000000000610000000000000610000210400000a100
  | 7, 0 => 0x8000e10000000004000210000000000000000100000008000000200000004000000000008400000000000000008000000100000000000000100018400000000100000000008410000000000000000000000000000000000048400000a100000000040000000000184000000002000000000000000
  | 7, 1 => 0x48400000000000000004000000000000004000000000000000000000000000000000000000000000000000000210400000000000000004000000200000000000000100000008000a10000000000000e100000084000000000000000000000000000000000000002
  | 7, 2 => 0x8410000000000000000200000000000000000000004000a100002104000000000000000080000001000000080000001000000040000001000000000000000000000040000000000000040000000000384000000002000000000000002000000000000000002104000000000000184000000001
  | 7, 3 => 0xa100000000000000001000000080000000000000000000002000000000000000000184000002100000000040000000000000000012100000184000000000000000080000000000000000000001000000000012100000000000000001000000040000002000000000000002000084000000002
  | 7, 4 => 0x2000000080000000000000000002100002104000000001000000000000000000000000000000000000040000000002104000000002000000000000000000000080000000002104000000000000000080000000000284000000001000000000000000000284000000000
  | 7, 5 => 0x2000000000000000000000000000000000000080006100000000000000000000000000000000000000000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 258 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 258 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 752 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 447 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 447 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 32 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def isoMv_95 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_95 : Lower dom_95 roots_95 goal_95 10 :=
  lower_iso isoMv_95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000ffffffff00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_95

def target (x : Fin 7 → Bool) : Bool := (28023258817044765162713394524471639935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [13, 0]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96043__k11_aux

theorem PEqualNP.Outside.V_meta_96043__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817044765162713394524471639935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023258817044765162713394524471639935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96043__k11_aux.upper, PEqualNP.Outside.V_meta_96043__k11_aux.lower⟩
