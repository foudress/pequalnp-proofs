import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95990__k11_aux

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
def goal_31 : Nat := 0x151f153f151f153f151f153f151f153f151f153f151f153f151f153f151f153f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x111f111f153f153f111f111f153f153f111f111f153f153f111f111f153f153f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x15153f3f15153f3f1f1f3f3f1f1f3f3f15153f3f15153f3f1f1f3f3f1f1f3f3f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0x55555f5f5555ffff5f5f5f5f5f5fffff55555f5f5555ffff5f5f5f5f5f5fffff
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x111f111f151f153f111f111f151f153f111f111f151f153f111f111f151f153f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x1515153f1515153f151f153f151f153f1515153f1515153f151f153f151f153f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x11111f1f15153f3f1f1f1f1f1f1f3f3f11111f1f15153f3f1f1f1f1f1f1f3f3f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5555555f555555ff555f555f555f55ff5555555f555555ff555f555f555f55ff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1111111f1515153f111f111f151f153f1111111f1515153f111f111f151f153f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (21, 17), (25, 17), (22, 18), (23, 19), (27, 19), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (29, 28), (30, 28)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 21, 9, 11, 14, 13, 14, 21, 25, 22, 23, 27, 21, 22, 25, 27, 30, 29, 30]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 8, 10, 10, 12, 12, 17, 17, 18, 19, 19, 20, 20, 24, 26, 26, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1ffe080f92fa4f36f3dad72c7cb76bed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ffe000f80f8063063c0c70c1c0360ed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_47
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (37, 5), (9, 8), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (37, 33), (41, 33), (38, 34), (42, 34), (39, 35), (43, 35), (37, 36), (38, 36), (41, 40), (42, 40), (45, 44), (46, 44)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 37, 9, 11, 14, 42, 13, 14, 37, 41, 38, 42, 39, 43, 37, 38, 41, 42, 45, 46]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 33, 33, 34, 34, 35, 35, 36, 36, 40, 40, 44, 44]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd975ad843b576e79058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaa0000aaaaffff00000000ff000000ff00f0f00000f0f0cccc0000cccc555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd1b96346ac6885
  | 6, 0, 0 => 0x468d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x377f5734fb7ffc880f2afd273574f6abcb8faa32c12
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff03303b7ffc000f00fc033030f003c383bf33f12
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (6, 4), (7, 5), (21, 5), (21, 17), (81, 17), (22, 18), (23, 19), (83, 19), (21, 20), (22, 20), (81, 65), (70, 66), (71, 67), (83, 67), (70, 68), (71, 69), (85, 69), (81, 80), (83, 82), (86, 82), (85, 84), (86, 84)]
def r1sG : List Nat := [6, 7, 6, 7, 21, 21, 81, 22, 23, 83, 21, 22, 81, 70, 71, 83, 70, 71, 85, 81, 83, 86, 85, 86]
def r2sG : List Nat := [2, 3, 4, 5, 5, 17, 17, 18, 19, 19, 20, 20, 65, 66, 67, 67, 68, 69, 69, 80, 82, 82, 84, 84]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [25387937694210]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6385ff7a
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000aa00aa0000000000aa00aaf000f00000000000f000f0cc00cc0000000000cc00ccaa00000000000000aa0000ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc9ff05ed77ae76dbfb3eb8f5c9770fff240
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe006d37ac70c1c30e383000360fff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(21, 5), (37, 5), (21, 17), (81, 17), (21, 20), (37, 33), (37, 36), (53, 49), (113, 49), (53, 52), (81, 65), (85, 69), (101, 69), (81, 80), (85, 84), (101, 97), (113, 97), (101, 100), (113, 112), (117, 116)]
def r1sG : List Nat := [21, 37, 21, 81, 21, 37, 37, 53, 113, 53, 81, 85, 101, 81, 85, 101, 113, 101, 113, 117]
def r2sG : List Nat := [5, 5, 17, 17, 20, 33, 36, 49, 49, 52, 65, 69, 69, 80, 84, 97, 97, 100, 112, 116]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [129147334886661]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf93e2d6f9dadaf7fffffffd08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0c639ca5a5319dafffc00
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (21, 5), (37, 5), (9, 8), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (21, 17), (25, 17), (22, 18), (23, 19), (27, 19), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (37, 33), (41, 33), (38, 34), (42, 34), (39, 35), (43, 35), (37, 36), (38, 36), (41, 40), (42, 40), (45, 44), (46, 44), (53, 49), (57, 49), (54, 50), (58, 50), (55, 51), (59, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 21, 37, 9, 11, 14, 42, 13, 14, 21, 25, 22, 23, 27, 21, 22, 25, 27, 30, 58, 29, 30, 37, 41, 38, 42, 39, 43, 37, 38, 41, 42, 45, 46, 53, 57, 54, 58, 55, 59, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 18, 19, 19, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 34, 34, 35, 35, 36, 36, 40, 40, 44, 44, 49, 49, 50, 50, 51, 51, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 9
  | 6 => 38
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x27781187
  | 4, 0 => 0x50506d4436d6871d2c483839
  | 5, 0 => 0xcb8bfc9bc441f1429426bd3b662514016021f2d03c0bf83a2c4e1d73156ff3ae0278cb17
  | 6, 0 => 0xdb3264eddb2c04c2bebd2cbbbc0e880fadcd0e94a8fc3611a889de48a392fab39e2954c0860744a27e07b0f47baa367a7975568d764d3db571ca993c718001a06535248a60c081b75d319ff658bcfd23492e513d472d973443cfd0223bcc4b8e30bf5dbd2ac299d12a9b23e42668afb323a42b1a21f40ce0213fea012039fdd71a34575b12a155e40eccb7400737ed1e06e4120e0670b57b
  | 7, 0 => 0xee12c54deab44034c0a94172b749d50a9437159c8f8b65ae77cbd18262a89ff75d017f5155d9747244efaef6448b58423e51fe3b3ddfa6723ba45360358f846f196926bf
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaccccccccccccccccaaaaaaaaaaaa0000ffffffffaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00f0f0f0f0f0f0f0f0eeeeeeeeeeeecccc
  | 0, 1 => 0xfffffffff0f0f0f0f0f0f0f0f0f00000ffffffff00000000aaaaaaaaaaaaaa00fffffffff000f000ffff0000ffff0000fffffffff0f0f000fff0fff0fff0fff0
  | 0, 2 => 0x333300003333ffffffff88888888ffff5555ffff5555fffffffff0f0c0c0ffffffffffff0000eeeeeecceeeeeecceeeeeeeeeeeeeeeeaaaa8888aaaa8888
  | 0, 3 => 0x33333333333333330f0f0f0f0f0f0f0fffffcc00ffffcc00ee00ee00ee00ee00ffffffffffffccccffffff00ffffff0055555555555555558888888888888888
  | 0, 4 => 0xa0a0a0a0a0a0a0a0ffffffffaa00aa00000000000000ffff00ff00ff00ff00ff00000000ffffffffffc0ffc0ffc0ffc0ffffccccffffccccaaa0aaa0aaa0aaa0
  | 0, 5 => 0xffaaffaaffaaffaaaa00aa00aa00aa00ffffc0c0ffffc0c0faf0faf0faf0faf0fffff000fffff000ffffffccffffffccf0f0c0c0f0f0c0c0fafafafafafafafa
  | 0, 6 => 0xffffffffccccccccc0c0c0c0c0c0c0c0ffccffccffccffcccc00cc00cc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x248187408118541030404
  | 5, 0, 0 => 0x140c118754c20461d4d0c100752430461d4d0c14875343051414f0ce1875343046314b2881875
  | 6, 0, 0 => 0x34a0477e462830477e3634a081187634a88118764cd0c119963610c11df634a0c11a0634a0c77de635d0c1187634a05c18766cd0c1187635a0c1199634a0c145863430461d7658a0c118763550c11876
  | 6, 0, 1 => 0x35a0c61de64cd0c11df636b0c1187636a0c118763610c1447634306918764cf0c1187634a0e81a763430461d0634304e18763610461e4634a1877a468430461e362831877a3698a0c118763430461e56
  | 6, 0, 2 => 0x3550c1199634ac41c07634abc11ae636d0c1187634a0ec187634a0c665e6
  | 7, 0, 0 => 0x34ac430461dcd283046c07700d2830477d8d2830461e7734a0e80461dcd2880c1187734a0c11877df334a0c118770133430461d8d283046c87734a0c118761c034a0c1199600d6830461d8d2af0c1187710d2830461dcd2830461d97
  | 7, 0, 1 => 0x2830461e36
  | 8, 0, 0 => 0x34a0c11876
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0x5735734dda7edabcabcbae5c3e5735734dd8180ffffff6ddb7edf2af2afc97e49f2af2a6c93649cd5cd5d36e9f6fffffffffddbe
  | 0, 1 => 0xfffffff36f9f6cd5cd5d368180ffffff20011005735734dda7c9fffffff007940fff000fff8080fffffff36f9c0fffffffffffff
  | 0, 2 => 0x5430002341ffffff28c152cfffa8cfffd892fffffff36d9b6fffffffff9180ffffbeffffefffffffffffffff5730304dd84ac
  | 0, 3 => 0x543543451a3c132a32a2c91609fffa28fffdc88f2af2afc97e49fffffffffddbeffff2affffec9a8ca8cb22581203003008c042c
  | 0, 4 => 0x451451414a1e4ffffff6c937490000000006e7f0d50d503681b6000000dffeefffbefbefef7e7ffffabcfffdcbe5735734dda7ed
  | 0, 5 => 0xf7bf7bfddffed5225224c92649fff894fffc8b6df7df7dffeffffffc00fffe8c0ffffbeffffeffcd5894d36c8b6df7df7dffefff
  | 0, 6 => 0xffffffbae5d3e8948949264836fbefbefef7e7fa28a28b885c08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3303300d81ed03c03c38e1c0e03303300d8000ffffff00d81edf00f00fc07e00f00f000000000cc0cc0c3061f003f03f38f9c0e
  | 0, 1 => 0xffffffc3061f0cc0cc0c300000ffffff000000003303300d8000ffffffc006000fff000fff8000ffffffc306000fc0fc0ff07ff0
  | 0, 2 => 0xfc300063f1ffffff00c000cffffccffffe12ffffffc300000fffffffff800003f03c38f9c0e03f03f38f9def03303000d800c
  | 0, 3 => 0xfc3fc3c71e3f133f33f3cf9e0ffff000fff9c000000003801c00fffffffff9c0effff00ffffe00fccfccff27e1203003000c000c
  | 0, 4 => 0x1e0ffffff00000000000000007fff0ff0ff03f81ff000000ffffffff00f00fc07e00fff03cfff9c0e00000000001e0
  | 0, 5 => 0xf33f33fcdffed0000000000000fff000fff8000cc0cc0c3061f0fffc00fffe000ffff3cffffe0ecc0000c300000cf3cf3c3de1fd
  | 0, 6 => 0xffffff38e1c0e0000000000000f3cf3cfce7e0e0000003801c00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 52 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 52 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 52 then wireAt i else 0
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
  | 5 => 2
  | 6 => 23
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x71b7efbd3a054446
  | 6, 0 => 0xfb6d2ecff4720bf3f2437e1dda5beaf6cf352890c8a2587db9653685ae3841bcabb1a6e8902d5b0c776f517969904ec9419ad8b23cc117773c394efb36aa662234bd92e334641b1a32b9d0192ad82ba31f601c511ae554351658ec56
  | 7, 0 => 0xbc1d1430b03b1c5fa0e187958ff96af669904ec94e31041e46d957713ef2c93029b5cb38242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x800014200000190801840000026100000018401c20000019080484000002210000000000142000001
  | 7, 0 => 0x4000000000000800040000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 17 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 38 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 38 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_87

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 2), (7, 3), (6, 4), (7, 5), (21, 5), (37, 5), (21, 17), (81, 17), (22, 18), (23, 19), (83, 19), (21, 20), (22, 20), (37, 33), (38, 34), (39, 35), (37, 36), (38, 36), (53, 49), (113, 49), (54, 50), (114, 50), (55, 51), (115, 51), (53, 52), (54, 52), (81, 65), (70, 66), (71, 67), (83, 67), (70, 68), (71, 69), (85, 69), (101, 69), (81, 80), (83, 82), (86, 82), (114, 82), (85, 84), (86, 84), (101, 97), (113, 97), (102, 98), (114, 98), (103, 99), (115, 99), (101, 100), (102, 100), (113, 112), (114, 112), (117, 116), (118, 116)]
def r1sG : List Nat := [6, 7, 6, 7, 21, 37, 21, 81, 22, 23, 83, 21, 22, 37, 38, 39, 37, 38, 53, 113, 54, 114, 55, 115, 53, 54, 81, 70, 71, 83, 70, 71, 85, 101, 81, 83, 86, 114, 85, 86, 101, 113, 102, 114, 103, 115, 101, 102, 113, 114, 117, 118]
def r2sG : List Nat := [2, 3, 4, 5, 5, 5, 17, 17, 18, 19, 19, 20, 20, 33, 34, 35, 36, 36, 49, 49, 50, 50, 51, 51, 52, 52, 65, 66, 67, 67, 68, 69, 69, 69, 80, 82, 82, 82, 84, 84, 97, 97, 98, 98, 99, 99, 100, 100, 112, 112, 116, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 75
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x796e381
  | 5, 0 => 0xf18f5c43d987544ed32f2f77d00fa918cee64c72ce233f9dc3a4f1bdc320c865becfb25cb2ec66f380189678612ec47960793fbf567f14964b6a58db4ad35a7e37ef48041d2eef65
  | 6, 0 => 0xd59740f0d3ddc970d2e2d68ad1b30fc8cb9d15c7cb057a63c6ff8b21bc070673b91d70d1b73a2bf3b6330b8cb56abc26b209528dad0d4935aae28f8daac70fb7a8f4d29f9ee3c44e9d85a95493306701924cf0969042e3908f9d38368f4cbc8c8d9317068b6620fa85c3903d7e28771e7c9473127b0c3a3c79e044d47763797b7361db946bfe2a8468a04e1868190a0764980b295abe33c858e7260f4fb56d7a4edae85f4d8ab3d249d7b28a452daa49434140ce3e53fa0f3cd936b83b9a1fb93b0fcc9437ef480433edb38d280a682423e6a55f230dc5e221bbebb71d3cd2b51b8e7ccf1b88201e16ac5a98135bf421129ca1ab0ae6d68b09264cc00861fe9d
  | 6, 1 => 0xfee325e5fcb86c3df8ebe836f77cd722edbd8510eb787581eb775839e422cd46e1bfe3c0df952a18da8ae072
  | 7, 0 => 0xfee325e5fe93ff06fdf919b2f8ad5c21f8739231eda32f29e37a9bc3e1bfe3c0dcd4d7f1d3ddc970c5580fd0b99b7f08ae8b2317ad0d49359c3a8c3987baa2dc7ec2570e7364ddb36c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af55fbc4a4a5b2202474c026c32292c55cc23e6a55f200bb9b715eddc0214543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0ff000000ff000000f0000000f00000330033003300330033003300330033ff00ff00f0000000ff00ff00f00000ff00f000ff00f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aa
  | 0, 1 => 0x550055005500550055005500550055ff000000ff000000a0000000a00000ff00ff0000000000f000f000000000ff00ff00aa000000ff00ff00aa0000ff000000ff00000000000000000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00c000c000c000c0aa00aa00aa00aa00a000a000a000a0
  | 0, 2 => 0xaa000000aa000000aa000000aa0000ff00ff00ff00ff00000000000000000000ff000000ff000f00ff000f00ff0f000f000f000f000f000f000f000faa00aa00aa000000aa00aa00aa0000f0000000f0000000f0000000f00000ee00cc00ee00cc00ee00cc00ee00cc00000000ff00ff0000000000ff00ff
  | 0, 3 => 0xff00ff00ff00ff00f000f000f000f0ff00cc00ff00cc00ff00cc00ff00cc0000ff000000ff000000ff000000ffff00ff00ff000000ff00ff00ff0000aa00a000aa00a000aa00a000aa00a0ff00ff00ff00ff00ff000000ff0000ff00cc00ff00cc0000000000000000ff00aa0000000000ff00aa00000000
  | 0, 4 => 0xaa00aa00aa00aa0000000000000000ff00ff00ff00ff00f0000000f00000e000e000e000e000e000e000e000e00000000000000000ff00ff00ff00ffff00ff00ff00ff000000ff000000ffee00ee00ee00ee0000000000000000ff00aa00ff00aa0000000000000000f000f000f000f00000000000000000
  | 0, 5 => 0xff00ff00ff00ff00a000a000a000a00f000f000f000f0000000000000000ff00ff00ff00000000000000000000ff00f000ff00f000000000000000000000ff000000ff00ff00ff00ff00ff00000000000000000f000f000f000f0000000000000000ff000000ff0000ff00ff00ff00ff00aa00aa00aa00aa
  | 0, 6 => 0xff00aa00ff00aa00ff00aa00ff00aaff00ff00aa00aa0000000000000000ff000000aa000000ff000000aa0000fa00fa00fa00fa00fa00fa00fa00faa000a000a000a000a000a000a000a0ff000000ff000000aa000000aa0000f000f000f000f000ff00ff00ff00ffff00f000ff00f000ff00f000ff00f0
  | 0, 7 => 0xfc00fc00fc00fc00fc00fc00fc00fcff00ff00ff00ff00ff00ff00000000ee00ee00ee00ee00ee00ee00ee00eeff00ff00ff00ff00cc00cc00cc00ccff00ff00f000f000ff00ff00f000f0ff00ff00aa00aa00ff00ff00aa00aaff00ff00cc00cc00ff00ff00cc00ccee000000ee000000ee000000ee0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x286341214714101451c60532d4718524051c2481014719100b5185040414718504f51c6040394318100b51c6141214634504053060402d4728624851c614101471850045
  | 5, 0, 1 => 0x60605759471810155
  | 6, 0, 0 => 0x1ca7c10206007185040529f18101061ca7c604f61ca18100b61de18100b61c604074b61c648100b670718100b61ca1816d661ca1814d661da18100b61c614101661ca19101661ca18010b61ca1810196
  | 6, 0, 1 => 0x1ca1a60406907281014628604f41661ca94101661c6040756690a18101061df18504061ca181023690728604f61c60408dd61c600475661ca7c101461ca7c624061ca18102261ca18504061ca1810216
  | 6, 0, 2 => 0xca18101661ca1813cb61f0481016630a18101661ca7c600461ca18102f61ca04052e61ca18121661ca18102d61ca18102c62810144166ac728604061ca18102a61caa4604061ca04f51661ca181a276
  | 6, 0, 3 => 0x1ca7c604869072860406286004416690718101d629f18d04061f518101661ca18f11661ca04050b690728600461cad01cd661c60405cb61c6040c966c4728604061ca7c604061df18101d628604040b6
  | 6, 0, 4 => 0x1ca04051661c101475661c6e0101661ca18102e61f71815d6618101d41661ca08604061ca00451661ca1813d661c604f75661ca1810366
  | 7, 0, 0 => 0x1ca1bd04059c778a18101671ca18101d59c01ca18101661ca19204059c01c6040756670728604059c7286f0101671da28604059c01ca1801166ec728604059c01ca18100b61ca18101459c72860405a07e8728604059f91ca1810167
  | 7, 0, 1 => 0x1ca18101759c72b418101671f728604059c028604041661ca18103359c01ca1813d661cafc604059c090728604061f028604059c72860405a7790728604059c01ca7c604061ca181a0059c729f18101671ca18100f59fe1ca1810167
  | 7, 0, 2 => 0x7281014598728604058b7
  | 8, 0, 0 => 0x1ca1810166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2203ffe020cd5d3db57fb7ff2afd27fc1fd054347050d28f0ffff303fffb70fffffffffffffabcb8faf2d70f5734fb5cdaefa
  | 0, 1 => 0xa8cb04a325105f2afd25ec0ed0fff2203ffe020fff6f27ffeef0f2afd24a80480f2afd27fc1fd0abcb8faf2d70f5734fb5cdaefa
  | 0, 2 => 0x5224d25cc0ed0ffffffca804800d502d803e02f32a2c24a804805734f25cdaef0c00d103541b50fbefdfffedfdf000ddfc001fdf
  | 0, 3 => 0xffffffffffffffbefdfffedfdf0d502d803e02ffffff27fffff05734fb5cdaefaffffffffc1fd0fbefdfca80480f7b2203fda020
  | 0, 4 => 0x5734fb4880480ffffffffc1fd0cd5d3db57fb7f000000357fb7fffffffcabe4afffffffca80480f7bffb4a80480cd5d3d8000000
  | 0, 5 => 0xffffffdedaefa32a2c24a80480fffff24a80480ffffffca804800d502db57fb7f00000000000000000003541b50ffffffdedaefa
  | 0, 6 => 0xf7bffb7fdbffafff6fb4a80480f2a6d27fc0ed0df7dfffdfffff451439145aa7af2afd25ec0ed0cd5d3db57fb7ffffffffffffff
  | 0, 7 => 0xefdfbfbf7ff7ffffffffffe4a0fffffffffffffffffffefad78fffff3dbfffb7ffff6fb7ffeefafffbafbfff72ff2afd27fc1fd0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0003ffe000cc0c3c303183cf00fc03001800fc3c7c70f38fcfffc003fff800fc0ffc303183c03c3838f0c70303303b4cca6fa
  | 0, 1 => 0xfccfc4b335905f00fc00000000fff0003030000fff0003ffe6c0f00fc00000000f00fc03fc1fc003c383800000003303b4000038
  | 0, 2 => 0xcc06c0ffffffc0000000ff03fcffe7ff33f3c3cfce7c30330000cca6c0c00c00300180003c3838fcc7c3000fffc001fff
  | 0, 3 => 0xfffffff03183cf3cfc3bfcdfc30ff03fc03e03fffffc03ffffc00000380cc06f8ffffffffc1fc0f3cfc38000000f330003fca000
  | 0, 4 => 0x3303b4000000fffffff00180000003800000380000003ffffffffffffc03e03f03f3bbc000000f33ffb4000000cc0c3c0000000
  | 0, 5 => 0xffffffc00003833f3c3c000000ffffc00000000fc0ffc00000000ff03ffffffff0000000fce7c30000003fc1fc0ffffffccca6fa
  | 0, 6 => 0xf33ffb7fcbffafff03b4000000f000003fc06c0cf3c3f7cfbefe0000380000038f00fc00cc06c0cc0c3c3fffffffc0ffc3ff1ffc
  | 0, 7 => 0xcfcfbfbf3df3ffffffffffe00003f3bbcfce7fbffffffcf0c703fffc3c3fff83cfff03b7ffe6fafff383bffe7030003800fc07c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 64 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 64 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 64 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 21
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xda06bef4855f5599
  | 6, 0 => 0xfcf6bc6afc456964f610c9ebeda32f29d52f0985d20785f6b726badda78444039b19da838552916384eb15407ceb133966c2c4d15fce0b3554e35e654c026c3247f3807d3fd56d68235584151d7f12380e0204c6
  | 7, 0 => 0xda8dfe87b81bd132b16773e6ab989b5c92f883ab85e85c638381e5777fb5030879675eb66fad8d060e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc100c0100
  | 6, 0 => 0x10000000001000000000100000000010000000000000000000000000000010000100001000010000100000000000000000001
  | 7, 0 => 0x100000000010000000000000010000100000000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 1, 9)] (by decide +kernel) (by decide +kernel) low_117

namespace S_127
def pairsG : List (Nat × Nat) := [(9, 1), (6, 2), (7, 3), (11, 3), (6, 4), (7, 5), (13, 5), (21, 5), (37, 5), (9, 8), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (21, 17), (25, 17), (81, 17), (22, 18), (23, 19), (27, 19), (83, 19), (21, 20), (22, 20), (25, 24), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (37, 33), (41, 33), (38, 34), (42, 34), (39, 35), (43, 35), (37, 36), (38, 36), (41, 40), (42, 40), (45, 44), (46, 44), (53, 49), (57, 49), (113, 49), (54, 50), (58, 50), (114, 50), (55, 51), (59, 51), (115, 51), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60), (73, 65), (81, 65), (70, 66), (71, 67), (75, 67), (83, 67), (70, 68), (71, 69), (77, 69), (85, 69), (101, 69), (73, 72), (75, 74), (78, 74), (106, 74), (77, 76), (78, 76), (81, 80), (83, 82), (86, 82), (114, 82), (85, 84), (86, 84), (89, 88), (91, 90), (94, 90), (122, 90), (93, 92), (94, 92), (101, 97), (105, 97), (113, 97), (102, 98), (106, 98), (114, 98), (103, 99), (107, 99), (115, 99), (101, 100), (102, 100), (105, 104), (106, 104), (109, 108), (110, 108), (113, 112), (114, 112), (117, 116), (118, 116), (121, 120), (122, 120), (125, 124), (126, 124)]
def r1sG : List Nat := [9, 6, 7, 11, 6, 7, 13, 21, 37, 9, 11, 14, 42, 13, 14, 21, 25, 81, 22, 23, 27, 83, 21, 22, 25, 27, 30, 58, 29, 30, 37, 41, 38, 42, 39, 43, 37, 38, 41, 42, 45, 46, 53, 57, 113, 54, 58, 114, 55, 59, 115, 53, 54, 57, 58, 61, 62, 73, 81, 70, 71, 75, 83, 70, 71, 77, 85, 101, 73, 75, 78, 106, 77, 78, 81, 83, 86, 114, 85, 86, 89, 91, 94, 122, 93, 94, 101, 105, 113, 102, 106, 114, 103, 107, 115, 101, 102, 105, 106, 109, 110, 113, 114, 117, 118, 121, 122, 125, 126]
def r2sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 5, 5, 8, 10, 10, 10, 12, 12, 17, 17, 17, 18, 19, 19, 19, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 34, 34, 35, 35, 36, 36, 40, 40, 44, 44, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 56, 56, 60, 60, 65, 65, 66, 67, 67, 67, 68, 69, 69, 69, 69, 72, 74, 74, 74, 76, 76, 80, 82, 82, 82, 84, 84, 88, 90, 90, 90, 92, 92, 97, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 104, 104, 108, 108, 112, 112, 116, 116, 120, 120, 124, 124]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [137977921601793]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 4
  | 4 => 16
  | 5 => 66
  | 6 => 126
  | 7 => 306
  | 8 => 267
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeec59b42d815b23e2532f178034545da
  | 4, 0 => 0xf43d4409e25363b7c13d997dbb4805ffb3d11cb0a9f583d09bbad47c7bfe18867779c6c675beb2e16ae1ac024dce73704c1414cb4b991a421e6a6be90b58cf76
  | 5, 0 => 0xf4e6b831f47eb166f123c609ec634d8ee9421ae5e7f07a9be7cb0c7ee3998398e2ecafa0de0c6b36dc62bf8cda45c2f4d9c772f4d60b0bc9d0752661ccd944fdc7bebf7ac384084fbdee22e7bc8a658bbbe77336b6b43874b65be757b23597acacf9063bac61deb1a2a4ec38a26825f79e02a6539c6367959427c15e8f489cf18309a20b794059a2782760cf770f9995739f4f6d7228774c711b22906f8be0fb6acaacd46a1f7a4c67edd7735b1264b5576b90bb5330d99051078a004fd437194d9af4284d1f2be04b985d8f40491b763f337e6732ff1e6f31e096b72f5290b3292e81dc28d9ffa5259a441912a558fd102b331f0f70940c0bc6c7130ac67b47
  | 5, 1 => 0xfd126fd8fa777e15
  | 6, 0 => 0x865350fe83ae9b2383a7669781f947f6817c5bf27c3e29a17a82b92e7a7fe64275b1dc5474543afa738982f371e858096bb529446af159de6a9d620a6a5a325468dcac7063aac733621320bf6060799a5e0cd01e559e21e954ca941653f2357f4b3c61584a219f00491ff07a4709dd6046fdeeca40d90fca40977c503f6fe5c73f2626043cf57e803ad3cef8397e622e3814dc4636206156361fb472356c66c832e3f68e3131af9d303e12902d99f5832cf4780f2c2e02c82c0753bf29824f11291de2b528c300772691ba4a22d76a711b12f20917cb6086162f185d158d7ac9135437d811292d330effdda30c2447850bd1fc980722b3d3057b1dd403ff8a10
  | 6, 1 => 0xffeb1ac3fe416f19fe223b7cfd2bd20afce8976cfc6d6c85f932fd5ff844fcf5f596720af1940f50efd8ea5aef72da85eee7c58ce9b7bc30e7c18f16e45c9fa7db9eb893db8862e2d904b4d0d8b788b8d8785422d650ad23d26e3c72cd68e7afccb8713fc9d9c038c7ee2923c5f150a8c405e489c15f1bfdc010d33cc001035dbf52e6d0bba45026b928f451b8f491c0b86fd1b8b7d731d6b2df0bd4b2b15729b2770509b15a38d6b04e59a0aeff7863adf4fb33aabfc34aaa5ba131a706a404a5e8ce3ea5c36021a2c15cb5a191d73b9f0c80889c04bed999516233962e6a11947fa08a94035f6c8ff1300a8c40489f8ad198a08a8e0829
  | 7, 0 => 0x32a63d72321b92e73181d6963159e50530e893b32fee56932fe0abac2ea2529b2e93880f2e6248822df7d7e62c6d3bcb2a6042412a1f190429ad7ce729689b0728e7344628a985ec26bde4b626b2557d258e4f99254d36b02431c40d23f4142322ee6797227deb88208e22141e6e40961c5b8e121c463f541c1b4f211bf5e1041b02b2151ad303bf1acee2f11a7a4d401a37bb6719a3723618ba358317c4581e166030cc15ff762c15bdb9671396758c1246b2cf12373fbc113d029c1129b4bb103e02ad0d5bd43e0b81e4470a5033ca0a35e04f09380fd4086f3aa9080ed2800800c97f060a6a3f0536727e05023103037872b201a4701e01041983006590fa
  | 7, 1 => 0x69d59c896998238369853f8969297f9368e44eaa68b816ed684d5acb660b6b3d65977d336546fc1964c9200f647e0c1263d279b562bc94e762548e1c61a2575960504ce85c198dc45b6f40065b672ffa5a392a4459b50b9857f32f07574ee939560b7c0555c6575155a0e93451920652516f604e506a8aee5046531d4f03a7964eb1a34d4be247ec4ba1a81c499c06d448585c8b48404e5644a77520444ba4a14431718943e0e87f43af5b17439b68924384788b4211d022418fb1e94146a5ea412f3f7f40c821be3f3f760b3e37de0c3de04a3d3d3ed6b23c1464d73b56b80b3aaf21b3386c039138095fd83715035a3675ac15346bc05c33aa2ff73319ae64
  | 7, 2 => 0xa255624fa1e8076da13bc272a04185529fb6736d9fa377959ef5815a9cc06a8a9c54ffba99e4c5ee99970c36993a63059759558c9670a7c5964f252a947a651d944900c6942d891b9240c0419199fc139151415f90faa972906690158df3f5888cb286098b285dc4893753b288c0995787d213db875bae168612a8a985325e868505c93883e9a44b83d55b4e82af60f181f99a16809ab383805cd3f880174aec7fb9bcc77f7740317f576fa07e0926df7d4670c27c5fa153783dceec7819365977e9741d75fe789e75cf857974b8bc137473effc73812824729fed6871f2ce23719c77ad714b266f6f528c796eb8d1a76e13b0096df643806ce4cf136bf03881
  | 7, 3 => 0xd7f295bcd692fa7dd6724d8dd4276c00d3cd135bd29feb48d165bd89d0d7dc28d0328d07cecab364ceb9b6ddce0d0bd6cd1e72efcca3d347cc6abd50cc6544b9cb03894cca1c9b28c952a32ec6c1d49bc6af9efbc671ebdfc40971b8c3db7f2cc365276bc2dfd697c1d4f210c106b646c0e8bf35bfe3e157bf07bd26bedeba0fbedd66b6bde36e66bda6d551bd816734bd727944bb2066aab94fde4eb7ae08a2b73af671b63d5098b47ff5d5b38ec5adb2de4f3db1826e3eb108c248af476e04aec4d780ae532b4aae1ef82cad095b1dac523555ac4af598aafa63baaaab4b85a8a488f4a83b9656a728727da6c8dad4a6971700a5ecd2b1a4e76e44a3b58bc4
  | 7, 4 => 0xffd52eb8ff7ee44bfe8fcff3fd68396afb48fb2ef8d8aad7f8cf0298f8b68fc1f8a1f053f7aedcd5f78d5285f60d2fe9f50fedf3f2ec0243f22a3494f0e04bedf0b53a11f044d272ef2a0340ee369fa9ed555438ecb2d012ec4ec86aeb924926eb1c1147eafa1bbceaeccbb2ea86bbdde9819e2ce6f19e3ce651a75de5fd3d85e4cb9d88e48a0dede16874dae123dac1e02ea024df8152ffdf62b702df0f2d53de338ed7dde23ab8dda19263dcd42ee6db6756b3da1970d4d9540efed90b45acd8a0898ad87c45f7
  | 8, 0 => 0x37af9cee379bce5136b8da2f3562c8a7353ad8eb3517af453415ef4932f7a62631cd2cc230e2f8b82f34f8b32ee480802e5ad0f42e4d59812de6aff22dbc729b2d85324f2b1fd4852a709c1529c1469029bd37e2292cd5a02866c5e225ad0e8c254a64ef24ebbc0224582c842406283b22a83ace1f30158c1e9031351e3e88b51dedaf2f1c429a3b1b7a5e6c1b23c1681afe2ed51a69146e19adf7131895a000166637bb1526407d14e4c638137f559c0fd78a7a0e0815b50dcb36fc0d82bce40ab35a530a7b81a90a39349c0a332f5109d68ccf08f35af2069910f80653c13a06313f6304c063540449746d03b7b65302c61e3b029f3d03012c952500ddf2a3
  | 8, 1 => 0x748f851c7451b6ed7433b9e7739aba4d7261ed79709f29e06fe334a96def1a866ddf9bf86dc9ac696dc0f7796c3fb0cc6aad1ab569982383686b79bd67fd978d668492776673a3f3661ad9ab648b31c7640b0b2163be5309636c4ec06310ce0161c4ca09611f4c9560de9ed75f42f66a5f0070025ec4e5225df314645d9313835c09abb45b642e405abc8ed05a2a1e4752d7e4e852c743404f3dc68f4ea4dd984c8095824c197ce34a65c9ba4999d4f84982a83a4974954948c49ed0479eb2bf4747e7a84719203d46b8ecfa442689d94291700b42890576423f6bc2416b83fa41063c8740fbaa51404f1c0b404419283c7335f03c5a87423a93fdb638e13390
  | 8, 2 => 0xac040c56ab5143c1aaab0016a9dcb0daa850758ba8249728a7b45779a6132c8fa5eab8fca4219285a1f93924a0580e3a9fdffdca9fcaa3459d7dd3be9d4346a79cbba7049bda8e5b9b6fd2399aca54c59a24df7599e605dd99a889eb9980045f98a02c33988a940b971576b3956f33f794679700925f47ca924c0e4490bdf7528f7e85b78eb3789d8e6174548d8d8c8c8d7d2b808c564a1f8c18df7f8bf8ef468af104c38abc432d89b41fc0891d8b7388e8cebf86ca8c49863e8dca8552cf17848e73398404f5138315e72a82b4986e81ae02be80761e007fd0a08c7f07cb617b34b1e67b0689127a7d515179fa243b796de2c777039448757c98e975799391
  | 8, 3 => 0xf3b5d1abf2d80fa1f0c94cbff08bbb4af023cf4befced22eef8f5aa1ec02065cea52f08fe9c11186e8509b6ce815afe5e646e807e49af9b4e387b90ae1daa23be15f5fa9e0ad28e6dfbe34bfdeea97d0da3e4308d98b05fad92f797bd83ae811d744e4e4d70629ebd6d9413cd5a17579d56e1b5dd46d5c29d3360f72d0a04b2ccf539ec1cb9ed109cb4cccc0c88e04d1c78ef939c647bb61c5a4b44fc473b8cdc3cac511c35c2706c31a71ffc2838668bffa6377beaa9bedbe9151c1be33af47ba7e2584b9c254c7b917cd8fb8c5c946b7df36a2b5f3d32ab4dfba16b399e06cb1c03c6dafb0ccd5af8218c1aedf1bd4ae6d5906ae13f666ad45c27dac0707d9
  | 8, 4 => 0xff26a433fe2600bafdcbb131fc481500fb443382f9e44c09f5fca222f589f083f4d53b27f4292db4f3f7ad9d
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fddcd7784cd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faac905a35a11191f49222e77085e9baae7be7163e7b9511f55c4f4d0e586cdc5d4d8b8bdc4bb8176e475dbbe83dd5d1c130be6335120d0f3e0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccaaaaaaaaaaaaaa00aaaaaaaaaaa0aa00ffffff00aaaaaa00fff0ff00aaa0aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeecccccccceeeeeeeeccccccccffffff00ffffff00fff0ff00fff0ff00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 0, 1 => 0xffffff0000000000fff0ff0000000000fcfcfcfc00000000fcfcfcfc00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaa00000000aaaaaaaa00000000fffffff0ffffff00fff0fff0fff0ff00ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffff0f0f0f0f0fff0fff0f0f0f0f0
  | 0, 2 => 0xfffff0f0ffff0000f0f0f0f0f0f00000fffffffff0f0f000fffffffff0f0f000fffffff0fffffff0fff0fff0fff0fff0ffffffffffffff00fffffffffff0ff00ffffffffaaaaaaaaffffffffaaaaaaaaffffffffccccccccffffffffccccccccfff0fff0fff0ff00fff0fff0fff0ff00ffff0000ffff00000000000000000000
  | 0, 3 => 0xffffffff88888888ffffffff88888888eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffaa00000000fffaffaa00000000aaaaaa00aaaaaa00aaa0aa00aaa0aa00cccccccc00000000cccccccc00000000fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000f0f00000f0f00000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 4 => 0xeeeeeecceeeeeecceeeceecceeeceeccffffff00ffffff00ffa0ff00ffa0ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffc0ffffffc0fff0ffc0fff0ffc0ffffffff00000000ffffffff00000000fffffff000000000fff0fff000000000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 5 => 0xfafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffffeeeeee00eeeeee00eee0ee00eee0ee00ffff0000ffff0000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000fcfcfcfc00000000000000ff000000ff000f00ff000f00ff
  | 0, 6 => 0xffffffffaaaaaa00ffffffffaaa0aa00ffffffffffffffff0000000000000000fafafaf0fafafaf0faf0faf0faf0faf055555555555555555555555555555555ffffff00ffffff00ff30ff00ff30ff0033333333333333333333333333333333ffffff00ffffff00ffe0ff00ffe0ff00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 7 => 0xeeeeeeee00000000eeeeeeee00000000aaaaaaa0aaaaaaa0aaa0aaa0aaa0aaa088888888888888888888888888888888ccccccccccccccccccccccccc0c0c0c0f0f0f000f0f0f000f0f0f000f0f0f000ffffffffc0c0c0c0ffffffffc0c0c0c0ccccccc0ccccccc0ccc0ccc0ccc0ccc0fffff0f0ffff0000fffff0f0ffff0000
  | 0, 8 => 0xffff0000ffff0000a0a00000a0a000000000ffff0000ffff0000ffff0000ffffffffffaaffffffaafffaffaafffaffaaffffff00ffffff00ff00ff00fff0ff00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffccffffffccfffcffccfffcffcccccccc00cccccc00ccc0cc00ccc0cc00
  | 0, 9 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eeee0000eeee0000eeee0000eeee0000eeeeeeeeeeeecccceeeeeeeeeeeecccc00000000333333330000000033333333ffff0000aaaa0000ffff0000aaaa000011111111111111111111111111111111a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 10 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f0f0f0f0f00000f0f0f0f0f0f00000000000000f0f0f0f000000000f0f0f0ffff0fff0ffc0ffc0fff0fff0ffc0ffc0aaaaaaaa55555555aaaaaaaa5555555500000000777777770000000077777777f0f0f0f00f0f0f0ff0f0f0f00f0f0f0feeee0000aaaa0000eeee0000aaaa0000
  | 0, 11 => 0xffffc0c0ffffc0c0f0f0c0c0f0f0c0c0cccccccc33333333cccccccc33333333fffffffffffffffffafafafafafafafa99999999999999999999999999999999eeeeeeee88888888eeeeeeee88888888ffff0000ffff000000000000f0f000005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a00000000000000000f0f0f0f0f0f0f0f
  | 0, 12 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffff0000ffff00003030000030300000ffff0000ffff0000e0e00000e0e00000ffffffff00000000f0f0f0f00000000011111111333333331111111133333333eeeeeeeec0c0c0c0eeeeeeeec0c0c0c000000000555555550000000055555555fffffffffffffffffffffffff0f0f0f0
  | 0, 13 => 0xfffffffffffffffff0f0f0f0a0a0a0a0ffffffffffffffffc0c0c0c0c0c0c0c0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffaaaa8888ffffffffaaaa8888ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc011111111555555551111111155555555
  | 0, 14 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fff0ffc0fff0ffc0fff0ffc0fff0ffc0ffffffffffffffff3030303030303030cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0caaaa8888aaaa8888aaaa8888aaaa8888ffffffff0a0a0a0affffffff0a0a0a0affffffffffffffff000000000000ffff
  | 0, 15 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffffff11111111111111111f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffffff11111111ffffffff11111111f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffff5050ffff5050ffff5050ffff505000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505
  | 1, 0 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffffff0000ffffffffffff0000ffff1111ffff1111ffff1111ffff1111fffffffffffffffff0f0f0f000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f103030303030303030303030303030303eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ffffffff50505050ffffffff50505050
  | 1, 1 => 0xf0f0000ffff00000f0f0000fffffffffffffffffffff0f0f0f0c0c0c0c0ffffffff03030303ffffffff03030303fffffffffffffffff0f0a0a0f0f0a0a0ffffffff55555555ffffffff5555555555555555000000005555555500000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffffffffffff0f0c0c0f0f0c0c0
  | 1, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000ffff0000aaaa0000ffff0000aaaaaaaaaaaa88888888aaaaaaaa88888888fffffffff0f0c0c0fffffffff0f0c0c0fffff0f0ffffc0c0fffff0f0ffffc0c0ffff0000ffff0000ffff0f0fffff0f0fafafafaf00000000afafafaf00000000ff11ff11ff11ff11ff11ff11ff11ff11
  | 1, 3 => 0xffffffffffffffff5050505050505050f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4fffff0f0fffff0f0fffff0f0fffff0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cecececececececececececececececeff00ff00ff55ff55ff00ff00ff55ff55afafafafafafafafafafafafafafafaf
  | 1, 4 => 0xd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5dddddddd55555555dddddddd55555555cccccccccfcfcfcfcccccccccfcfcfcf0000eeee0000eeee0000eeee0000eeeef5f5f5f500000000f5f5f5f500000000ff50ff50ff50ff50ff50ff50ff50ff50ecececececececececececececececec0000ffff0000ffff0000f0f00000f0f0
  | 1, 5 => 0xffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0effffffffffffffff00000000f0f0f0f0ffffffffffff0000f0f0f0f0f0f00000000000003f3f3f3f000000003f3f3f3f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 1, 6 => 0xffffffffffffffff0000000055555555ffffffffffffffffe0e0e0e0e0e0e0e0afaf0000afaf0000afaf0000afaf0000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffffffffffff000055550000555515151515151515151515151515151515ffffffffffffffff00000f0f00000f0f
  | 1, 7 => 0x3f3f00003f3f00003f3f00003f3f33333333303030303333333330303030ffffffffffffffff0000333300003333fffffffffffffffff0f0f0f0f0f00000ffffccccffffccccf0f0c0c0f0f0c0c000000000eeeeeeee00000000eeeeeeeeffff0000ffff5555ffff0000ffff555500000000000000003f3f3f3f3f3f3f3f
  | 1, 8 => 0xffffccccffffccccffffccccffffccccfafafafaf0f0f0f0fafafafaf0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaa00000000000000005f5f5f5f5f5f5f5f
  | 1, 9 => 0xffffffffffffaaaaffffffffffffaaaafefefefefefefefefefefefefefefefe000000000000ffff000000000000ffff2222222222222222222222222222222200000f0f00000f0f00000f0f00000f0fa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a800000000aaaaaaaa00000000aaaaaaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 1, 10 => 0xffff5555ffff5555ffff5555ffff555533333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfcffff0f0fffff0f0fffff0f0fffff0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 1, 11 => 0xffffccccffff0000ffffccccffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffffffffffffffffff0f0fffff0f000000000f0f0f0f000000000f0f0f0f000005555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafafffffffffafafafafffffffffafafafa
  | 1, 12 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0fffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffeeeeffffeeeeffffeeeeffffeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a030303030303030303030303030303030ffff8888ffff8888ffff8888ffff8888
  | 1, 13 => 0xfffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb0a093080706305040330201003
  | 4, 0, 0 => 0x2210a094200b070941801190041f02041e41d04071c402011b0941a190a09418170a094161507094140807094130204034120204004110a091040f0407064020e0d0940504070c4
  | 5, 0, 0 => 0x260407092d523042c070952b1a2a0a095020e040709502290407095230709252851f020407095230204270952326070925513180419035232404070952302040706523080207095230204030951218041900522020407095
  | 5, 0, 1 => 0x370204070951f1804191e52302040a0952b110a0936523023507095230504070952b182a010052018170709523020434325233304093251801191b09523313007095040709282d5020709252d5130204070c523262f072e5
  | 5, 0, 2 => 0x23040734285230207342552326040734502043f07095230b0407095230204073e52302041e3d51821190a09523022f072e52302043c09523153b070953a0204070952302043909538182a0a09516020407095201a1907095
  | 5, 0, 3 => 0x230201070951202041b095440407092d523020443075140f0407095020407342d520022107095230230070951d0204070952302420d095180e190d0952304093228523410440095230209322552326040932523020400075
  | 5, 0, 4 => 0x234504071c5020409322d5
  | 6, 0, 0 => 0x1f2b182a041e623180419343262302040709256234102040709600230204073452b182a011b096230204074809623182f072e47618040709472d618190709252d613180419070c623020407092e623020407091c62315020407096201a0709463662b1a040a09366
  | 6, 0, 1 => 0x202b1a2a070961f18041e4e366132b18044d3662b1804004c3662302041e07096134b180403366231804190a096232a0407092861f2b18044a36623022a07092562302040709286002302040932523020407093d62345020407096232b1807493662b18040100366
  | 6, 0, 2 => 0x231a041907096202b5407093662b182a210a0963a180419070962b18040753366022a0407092d63818040a0936623020407400962b18041e523662b18510709366231804170709623020407093261f2b181e30366121804005036623020407094f61223020407096
  | 6, 0, 3 => 0x2302070925523020f0407096231804074734612180400463662318190734256122b1800253661804193f070962b1a070955366230204070d096231804191e3d6230204071b09623020407092d6202302040709623182f19072e6202b110709366231804193c096
  | 6, 0, 4 => 0x2318041943076202b1a093236618041907342d620182119070962b18560a0936623181930070961318040346366231842190d096132b1803253662318040947326202b1a073436623181909322562038182a070962b180e2a0d09623180419000760023040709285
  | 6, 0, 5 => 0x23025d0407096232b18045c3662302043b07096122b182a040062b18041e5b366180407092d5a618041909322d613230204070962318011907096232b180759366121804191b0962302040709586142302040709623260407092e6232b18570936600020407092d5
  | 6, 0, 6 => 0x231804093266623183065070962302046407096132b1804633662b18046209366132b182a0403623022a040932623022f0407096230204070934623180419030962b1804036136660230204070962318045f0709623022a04073462b18045e093662302042107096
  | 6, 0, 7 => 0x2302420407096180e04190709623260407096b618290419070966a2b18041e3662369041907096122b180468366230267040709623020407090c6202b1a0a093661f180419070961f18041e4636623180709472561f2b181e25366
  | 7, 0, 0 => 0x3a2b182a0407097232b18046f07097232b18076e09257132b180403073672318093225463672b18041e3d2d3671f232b18041e367202b18210a0936723184e070925367232b18046d6c367232b69041e093672318041907093272b180e040734367232b69040734367231804000746367232b1843072e367
  | 7, 0, 1 => 0x2b18041e3f3d367232b18430725367232b182f2a072e72b1804210a09367232b182a043c097232b18740973367232b1a2a04070972318300709463672b180734252d3672b180e040932367232b18041e72367182a041907092d7712b180709253672318420d0946367231804076e09467232b18040709707
  | 7, 0, 2 => 0x2b180932252d3671218041b0946367132b18040c32367237a180407343672b1804070979367232b18072e78367232b182a041e3d7232b18770709367122b181b0925367231804070958467231804430746367232b76040709367232b18040932757134b1804070c36718040734462d367201821070946367
  | 7, 0, 3 => 0x232b180407097e7232b1807097d36723180419071b097232b182a07342572b18420d092d3672b1804076e092d72318041907092d718040932462d3677c2b18040709367232b185d04074f7232b18043d4a36718044e07092d3672b182a043f07097233818070925367202318041907097232b187b0709367
  | 7, 0, 4 => 0x2b18040709582d7232b188307093672b180443072d36718043f4e0709367232b18030925367232b54040709367232b180d0982367232b18040a34367232b182a0400077232b180481070972318041e4e3d36723182a0407344672b183007092d367802b1804070936723180419070d097232b18047f07097
  | 7, 0, 5 => 0x2b18040a090c367232b18422a0d09723851804070936723182a0409324672038180407093672b183f3007093672b180e040d09367002318190709256232b11040709367232b182a0932257132b1a040709367231804030946367232b18048407347232b181e303d367202b18010709367001f2b18041e366
  | 7, 0, 6 => 0x1f2b18070925367202b18040309367232b1804076b347232b18048c07097232b182a04430778b2b1804078a36723891807092536700202b1a0709366232b180484093272b182a0407342d7202b182a2107097234b18070925367232b182a3007097232b18048807097132b18040787367862b18040a09367
  | 7, 0, 7 => 0x712b18040709367232b183007093672338182a04070973a2b18041e09367232b900407093670018041907092d62b182a0409322d71f18040709463673a2b1804073436723184e30070936723180407098f367232b18048e070978d2b18040709367232b182a0107097122b182a041b09712132b18041e367
  | 7, 0, 8 => 0x942b180407093674b180407092d36713231804190709723180407092e477180e040709463676a2b18040709367236904070946367239318040709367802b180407343672392182a04070972318041907095872b180e070925367232b1a040734367232b1804096b327232b690709253672b1807910925367
  | 7, 0, 9 => 0x232b9904070936723182a041907347232b18079897367232b182f2e32367231804070996367232b1a040932367132b18040795367232b180409633672b18043f0734367132b18070c2536723180421190709723185d041907097232b182a040309789180407092d367232b18040768367232b18433007367
  | 7, 0, 10 => 0x23182f04190709723182a040709a072b18043f0932367232b180407099f72b690407092d3672b1821070955367231804190709347232b189e0709367232b18049d34367122b18040009367239c189b07093670023022a040709660231804190709718070925462d367232b189a0925367131804070c46367
  | 7, 0, 11 => 0x23182a0709254672b18a3040734367232b18420d34367232b1804076e3471f2b182a0407097232ba20407093672318043432463672318044e0734367232b18a10d09367239218040709587231804641907097232b183432253672389182a040709723182a041909327202b18560709367133818040709367
  | 7, 0, 12 => 0x232b18840709257232b18041e953672b180e2a04070972b18292a04070972318040a0946367232b692a0407097202b18210734367232b182f3007367232b1804a707367132b18040309367232b1804a607367232b18300734367232b180a0925367232b1804a5093672318040709a4367862b18040007367
  | 7, 0, 13 => 0x132b182a04070c72318420419070972b180434322d367202b18210932367232b1804ab070972b18040709aa367232b18300932367122b18041b34367232b182f07a93672318670419070972318048407094672318041907090c72b1804070c61367232b18040734587232b1804a8070972318044e0932367
  | 7, 0, 14 => 0x2b18040a092d3672318041907092e7af2b180709ae367182a040709462d7232b1807096b2572b18420e0d09367232b1804093258723180407096b477602b18046407097232b180709ad3672b18040709523672b182a0709252d72b18043f0d093672318040050073672b180407092dac7233818040734367
  | 7, 0, 15 => 0x231807b509253673a1804070946367239c1856070936723180419074809700122b180400366232b180403343672338180409323673a2b180709253672b1804011b09367232b180407349f7232b18b407b3367232b18040709b27232b180407b1367232b1804070975723180407096b467232b18040709b07
  | 7, 1, 0 => 0x23b91804070936723182f072e463672b18041b094c367232b18040709b87232b18044d09367231a04070946367232b18b63007097000023020407095232b18049a09367232ba2040734367232b18040709b77232b18670448097232b1a070925367002318041907346232b182a0434327232b1804b607097
  | 7, 1, 1 => 0x23182a190709257232b1804bc07097232b182f076b2e7238918040734367232b1804bb070970023180419093262b180407096b2d72b183f0709253672318041907093d72318041e3d46367237a180407093672b18040709ba367234b18040734367232b182a040a097232b181e3d25367231804190709257
  | 7, 1, 2 => 0x2318041907094f7122318041907097232b18000725367234b180409323672318040709bf367232b180409be3671f2b18041e09367231807342546367202b1a040709367231804191e070971f2b18040734367232b18040709bd7232b18040709ac700132b18040336618043f070946367238918041e09367
  | 7, 1, 3 => 0x2b182f072e2d367232b18040709c07
  | 8, 0, 0 => 0x132b180407092d36823182f04070946368232b1804073432368232b1804000709368232b180430070936823c42b180407343682318040709344636800232b1804840709712232b18041e09368232b182f070925368232b1842040d09368232b1804c30709368232b18040709c236812232b18040734368232b18c1040709368232b1807093425368
  | 8, 0, 1 => 0xaf232b18070925368232b18c804070936823c42b18040932368232b180401070936823c72b180407343689c2b180407092d368232b1804070961368002b182a0407092d7232b18040709a936812232b18040932368232b1804070955368232b18c6040709368c5232b18040709368202b1804210709368232b18041e0932368232b1804079809368
  | 8, 0, 2 => 0x23c72b18040932368232b180407094c3682b180407092dc936823180407090c46368232b18044307093682b182f0407092d368003a2b1804070936713232b182a04070982b18040709342d368232b180407099536886232b18070925368232b1807090c25368232b18049b0709368232b182a04070958823c72b18041e0936800232b180407096b7
  | 8, 0, 3 => 0x60232b182a0407098232b18040709cb368232b1804071b34368239c2b182a0407098232b18040709ca368232b180407342d3682318420407094636800232b182f072e367232b180407099736800232b1a040709367232b182a04210709820232b18040734368232b1842070925368232b180407346c368232b185d2a0407098232b18b4040734368
  | 8, 0, 4 => 0x232b18040709cd368232b18070925733680023182a041907097232b182f2a040709886202b18040709368002b18043f0709367202b180407090c36820232b18040932368232b18040709cc368232b187407092536823180407092e46368232b182a040709348232b18041e0d0936800232b18041e3d367232b1807092e25368232b1804070d34368
  | 8, 0, 5 => 0x232b18093225367232b1807093d2536823180407092546368132b180421070936800232b180400073672b18420407092d36800231804073446367232b1804070978368232b180407096b2e8232b18ce040709368862b1804071b09368232b18046d070936800232b18073425367232b182a046407098862b180407092d368232b180409322d368
  | 8, 0, 6 => 0x232b181e070925368232b18040709d2368232b18672a040709823382b1804070936800232b18420d0936786232b182a0407098232b182a0407090c800232b1804076e0970023180409324636723180407093d46368d1232b18040709368232b18d00407093682b180407092e2d368cf232b18040709368232b1804070982368232b18040709c9368
  | 8, 0, 7 => 0x23d72b1804070936800232b1804070958723c42b180709253681223180407094636800232b18044307367232b18040932d6368232b1804560709368002b180407342d36712232b1807092536800202b18210709367232b18422a04070982318041e07094636823d52b1804070936800232b1830070936723d42b18070925368232b1804d30709368
  | 8, 0, 8 => 0x232b1804210734368232b182a04074809813234b1804070936886239c1804070936800233818040709367002b180409322d3672b180407093d2d3681f232b180407093682318040709324636813232b1804073436800122b18041b09367232b182a0407092e82b18040709252d368d8232b18040709368af232b18040709368232b1807093225368
  | 8, 0, 9 => 0x232b18040709db36886132b18040709368132b180407090c36813232b1804093236823da2b18040709368232b180407097236820122b1804070936820232b18040a093682b18041e07092d368239c2b18040734368232b18070d092e36823d92b1804070936800232b182a0407347232b18046d073436823c72b180709253688b232b18040709368
  | 8, 0, 10 => 0x2b18041e3f07093680000231804190709600232b182a0409327232b182a0407093d820232b180709253682b18040709322d368232b18040709b3368232b182f040734368c42b180407092d368232b1804740709368232b180421093236800232b18040309367232b182a04070925823892b18040709368122b180407092d368232b18040932cc368
  | 8, 0, 11 => 0x23e02b1804070936823df2b18040709368c72b180407092d368231804070d094636823de2b18040709368232b1804093432368231804071b09463682318040709462d368232b182a041e07098232b18070d0925368232b18071b0925368232b180709252d3682023180407094636823dd2b182a04070982b180407092ddc368239c2b18040932368
  | 8, 0, 12 => 0x2318070925463672318041e4e070936886232b18040734368232b1804070c34368001f2b18040709367232b1807980925368232b182a04070932823c42b182a040709823d72b18040734368232b180407094a36800238918040709367232b1804030709368232b182a0407094f8232b18040709e136812232b182a0407098232b182f040932368
  | 8, 0, 13 => 0x232b1804072e3436886232b18040932368232b1804090c323682b1804070d092d368232b18070925ae368002b180e04070936723c72b182a040709800232b69040709367232b181e30070936823e32b18040709368232b18420407343688b232b1804073436823d42b18040709368232b18040709e2368202b180407092d368232b1804a10709368
  | 8, 0, 14 => 0x232b182a04071b09813232b18041e07368232b182a0407092d80018040709462d367232b180709259736820232b182a0407098002b180709252d36712132b18040709368e6232b1804070936800132b1804070c367232b18040734b3368232b18420409323682b180407092de5368232b18e4040709368232b182f04072e368232b18040709dc368
  | 8, 0, 15 => 0x232b18041e093d368e8232b1804070936800232b18043432367232b18b4040709368232b1804073d34368232b18210709253683a232b1804070936813231804070946368232b182f07092e368232b18040734253682b18420e040709368e7232b1804070936813232b18070925368239cc718040709368232b182a04070d098232b1804092e32368
  | 8, 1, 0 => 0x232b182f041e0736800232b18040a09367232b18040932e1368232b1804093225368232b18041e07343680023182a040709467239c2b1807092536823180421070946368232b180407098736800232b182a0709257232b180407348a368
  | 9, 0, 0 => 0x232b180407093d368232b180407092536800232b18040734367232b180407092e368232b184204070936886232b18040709368232b180407090c368232b182f040709368232b1804070934368239c2b1804070936800232b182a0407097232b180421070936813232b18040709368002b180407092d3670023180407094636700232b18070925367
  | 9, 0, 1 => 0x232b1804070d09368232b1804071b09368232b180407092d36820232b1804070936823c72b18040709368232b180407093236823c42b1804070936812232b18040709368232b18041e070936800232b18040932367
  | 10, 0, 0 => 0x232b18040709367
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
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
  | 0, 0 => 0xaaabf175d70fcabf157975e2e1f2aabc74d34f99abc75734dee9f27ffcdb36db6ccfffff9536f76d939999274d34f9999273574cce9f6ffffff75d74fcfffffff75e2e9f7ff9b6ffffd99fffff2afffffb2733324c9249333324e6ac918926dfffffdb6dbf77ffffffdb7bb7ed
  | 0, 1 => 0xfff36c4104000ffffe5440008007777f9208220077f9efd20004402222244924833222444a4918906caaaf1c0000800af1d5cc0000100fffffffffff33ffffffffffffe4d555f8b2cb06655f8abcb23160d9555e3a69a7eed5e3ab9a6f74fdbffffffcf3cf99fffffffcccf9f6
  | 0, 2 => 0xffcedbffe0622cedb9aba7740c07ffffff3cf3807fffffff333e703fffffffffffffffffffffffffffffffffffffe67ffffffffffffc9fffffedb6dfbbffffffedbddbf6ffffffbaeba7e7ffffffbaf174fbf3f6dffa7fc47f6dfffffbbff93fe0493ffc044404900000220000
  | 0, 3 => 0xfffffe51454b8ffffffe51c0a967fffffffffffffffffffffffffffffdfb90411003ffffbd90002200aaa61934d3666af1d48937ba6c9aaabf04104000abf157840008007e7edbfc0fe88fedbffffc45fd27fc0927ff8088b3b680069dd0101e1e24bf03f223e24bcabf117e49
  | 0, 4 => 0xfffbfdffffbfffffff7dfffff7ffff9b6ffffd99fbf7f2afdeffb24cccdb165960cccdb19516662c13fff7fbffff7ffffffefbffffefffffffe4104400ffffffe40008807fffff20822007ffffff200044033332480001003324e6a80000201ffffffcf3cf99fffffffcccf9f6
  | 0, 5 => 0xdddf9fbefbfffdf9fbefbfff7ffa2224141043c4224145141228790000006fbeeffc0000006fffddffffe6dbffff667ffffcabffffec9ff0249ffe0222fffe001fffc0407ffffffffffffe76dcd5d3bba7dbfffff90411003bfef7e90002200001924000099800003540000136
  | 0, 6 => 0xfffffedb6df33ffffffedbddbe4fffffffffffff812400000880003777e7efbeffff7e7efbefffdfff5550e2cb2c08950e2a32c845812fff36dffffb33f76fe55fb9ff64aaaa074514781aa07543450e8f07ffcdb7fffeccfffff957ffffd939999274d34f9999273574cce9f6
  | 0, 7 => 0xfffffe4104400ffffffe40008802aabc74d34fddabc75734dee9fb4000e0041042e00e0018047008595557e2ebae1f957e2af2cac5836ccc001a69a300cc93801a6674607fffffb2cb2667ffffffb23164daaaafc5d75c3f2afc55e5d78b87dff9db7ffc0c45ffff357fff8180
  | 0, 8 => 0xff0249ffe022246ca0008354040007edb000feee8000fff0001fdffffdfbfffffeefffffbdffffffdbffe6dbffff667e6dbcabffffec9dddf9fbefbfffdf9fbefbfff7fff777f9fbefbfe77f9efdfbf3f7fbffeff7fffefffffffdf7ffffdff5546c2ebae06157e28a2ebc5c08
  | 0, 9 => 0x55578e9a69fbb468a8a283550f27f8124fff01117fff000fffe0203ffffffffddbfbffffffffffbb7c00000114516060000001143a2c1ff0248db60222fffe000dbdc040000000000000000000000000000199938b0c31e21938b2cb09163c95557e2ebae1f915a22524ac4836
  | 0, 10 => 0x99989d2cb28cf989d32d2c7a51be66649d3403006649cd5d332060000000061860cc00000006660c13f9fb6ff93fbbbfb6fffff9d7f7f55578f2492444578eae72422489000000d75d5a38000000d71fab4f33324861870cf324e6a86660e13fe0491b6c0445fffc001b7b8080
  | 0, 11 => 0xff8ad9fff22eecedb129a77645b5555f86596581d5f8abc650ecb07fffffffffffff7f7efbefffdffe000700208217007000c0238042cfffffe51454b8ffffffe51c0a967f8124fff01110124000d3ba0202666c74f3ce1de6c74d34f6e9c3600000000000006248ca8b111609
  | 0, 12 => 0xfffffffffffffeffbdfbf7f7eff7f8124fff01112325000418a0203fc0927ff8088b3b680069dd0101fffffc82088019db735400001000000008a28b0300000008a1d160ffffffb2cb2667ffffffb23164d8000004924811000000049089025ffffffffffffffffffffceef9f6
  | 0, 13 => 0xfffffffffffffcedb9aa83550f27ffffffffffffc56c89492b920daaaafc5d75c3f2afc55e5d78b87d5550e2cb2c08950e2a32c845812fffffffffffff46ca8a283550f27fffff6db2b5d7ffffff6dee56b3e3e6d7f27e777e6d7df7f3afcfe000002492408800000024844812
  | 0, 14 => 0xcccc93a6926cccc939aba6664db7e7cdaff4fdeefedbfbeff77fbffffffffffffffd192a20a0c543817777fafbef1ff77faefafbf5e3f222360514503023604505180a042a81c44d3095d2bc70304dee12b3fffff965970cfffffff96662e13ffffffffffffe04900000226e7f
  | 0, 15 => 0xfffffedb6dfbbcedb9aa83550f27ffffffffffff812400000880000cccdb165960cccdb19516662c13fffffc8208801ffffffc8001100cccc93a69a7cccc939aba6674fb7fc52cfff91337fff884ffff2248000006db6cff00000006df9d9fc4440c0820800040c08208001000
  | 1, 0 => 0x55578e9a60622578eae69bdc0c07ffffffff23117fffffffffe4603fc0927ff8088bfff8007fff0101fffffffffffff9db73540220100cccc93a69a7cccc939aba6674fb08880604104018806102040c0807fffffffffffff3b6e6ae9ddd3edfffffecb2c889ffffffec845912
  | 1, 1 => 0x3124001f9dd00006540003f3ffffffffffffffe76dcd592b924dbfffff9249300fffffff92062603fffffffffffff9db51474eea1e4ffffff6596444fffffff6422c8955543820820005438a8c20004003fe2b67ffc8bbbfffc4a7fff916dfffffffffffff9db62534eec8b6
  | 1, 2 => 0x11130c1861833130c2441998304807edb0006ecc8000fff0000ddb5555e3841052e15e3ab984700a59ffffffcf2cd99fffffffcccd9b6ffcedbfff26eeffff9abfffe4db7f8124fff01117fff32afffe5a25dddfb90411001dfbbbd90002201e1e24bf03f223e24bcabf117e49
  | 1, 3 => 0xfffffffffffff8a591092532409666649d34d3e66649cd5d333a7daaaa3c59658332a3c54e5918b06dff9db7fff4fddffff357fffe9f6cc8891a6922cccc93129a66645b5dddfebefbc7fddfebbebefd78ffc3c497f27e557c497957f2afcb6eeefddb6dbf76efdddedb7bb7ed
  | 1, 4 => 0xaaa8f165960cca8f15396462c1b5555f8b2cb02255f8abcb211604aaaafc5f7de3feafc55e5f7ebc7e01fb6c003fbba0003ffc0007f7feeecf24104400ecf3dba40008807c7c9afe4fcaafc9afaefe55f96fbbbfcfdf7dff3bfcf7efdf9fbfc01fb6c003fbba00033540006976
  | 1, 5 => 0xfffffe5965c33ffffffe5998b849999b6208200019b632a20004000cccdb165960cccdb19516662c13ffffffffffffe04900034eee8f6ffffffffe4622cedb9aba7740c00000004d34d9980000004dce9b26eeedf5f7de1deedf5d75f6ebc37feaf9fffd3f779db51474eea1e4
  | 1, 6 => 0xfffffffffffff024800125324097ffffffffffffe76dcd5d3bba7d9dc09236d80889dfb80036f70101ddd9e7cf3cf99d9e7b77cccf9f68888112492044881110924224097ffffffffffff8124a8c00896048888181041000081810410002001ffffffffffffe0490ca80221609
  | 1, 7 => 0x7526000dd110000ed60001ba4aaaa0741043802a0754341028703ffffffffffffc0922a180444683fffffffffffff9db73574ee8180ffabf9fff72fecedb129a77645b000000df7ddff8000000dfffbbfffc0927ffc899bfff8007fff91240000000000000ea4ddadb51b7c9
  | 1, 8 => 0xffabf9fff72feffff579fffee5f6eefcfd34d3e66fcfdf7d333a7dbffffffffffffffffffffffffffffeaf9fffd3f77fffd5cffffa7edcccc928208788cc939aa82450f2002a030004680800054300008d07777e7a69a7eef7e7efba6f74fda0000000000001726aebaf955e1b
  | 1, 9 => 0xffffffffedfbbffffffffffdbf6fffffffffffffffffffffffffffc000000006e7740000000000dcfeaaa81d1451e06a81d50d143a3c1003124000581100006540000b04a223c14924bdc23c147149e297b000000269a6eec00000026f74ddb999f276db6ff99f273d76fcedfe
  | 1, 10 => 0xffaa79fff6266ffff519fffec492aaa0700002002a0754300000403ffbfeffffdffbffff7efffffbfdfe66dbffcb467fffccabfff9689cc4483a688788cc928a3a6650f22aabc741043c42bc757341228793ffffffffddbfbffffffffffbb7ddddfe6ebae9f9dfe7bf6ebc5d3e
  | 1, 11 => 0xffabf9ffe4222ffff579fffc8407fa365fff43d57fff451fffe8793ffffffffffffffffe6affffd3ec0000034d3479800000034cce8f600a830001604400015180002c097fabe7fff03117fff573fffe0603ff7f7fffefffffffefbffffdffffffffffffffffffffffffffffff
  | 1, 12 => 0xfffffec30c788ffffffec2458f27ffffffbefbfe7fffffffbf3f7f8000004d34c3f00000004d78987ddddfe7cf3cf99dfe7bf7cccf9f6fffffffffffffffffffffffffffaaa3454d343d52bc74514dee879111100a0821c01100a20a0814381fe0793ffc2575fffc0c3fff84ac
  | 1, 13 => 0x1fffffffffcfddfffffffffff9f6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f071c703c03f007871e0e070001c7000000001c703300000003ffc0000000003f00780000000019998030c30f8198033030c061f00003fe71c703c03fe07e71e0e077ff800ffffc007e00f00ff01f8033330000000003300660000000000007fc0000f7607fc0fc03b81ed
  | 0, 1 => 0xfff0000000000fc01e0000000006667f8000000067f8cfc0000000000000000000000000000000000000071c0000000071c0cc0000000fffc01ffff800fc01f81fe03f000001f8000000001f803c00000000000e380001eec0e3819807703dbfff8030c30f81f803f030c061f0
  | 0, 2 => 0xffcc01ffe0000cc0198186000007fffffc30c0007ffffffc3018003fff007fffff03f007e07f80ffe1ffffffffff001ffffffffc07e00fffffe00007bbffffffe01dc0f6ffffff38e381e7ffffff38f0703bf3f007f87e003f007e07f80fc01fe0003ffc000000000000000000
  | 0, 3 => 0xfffffe0000038ffffffe01c00060001ff38e3bdf81ff03f38fe77bfffce380000003fe3f99800000000000000000000000000000000000003f0000000003f007800000007e7e00fc0fc007e00fc0fc01f803fc0007ff8000330000061800001e1e003f03f001e003c03f007e00
  | 0, 4 => 0x3f071c703c03f007871e0e077ff800ffffc007800f00fc01f800cccff9e79e0fccff99f9e7f3c1fffe003ffff001f803c03fc07e00fffffe0000000ffffffe00000007ffe0000000007e00fc000000003333000000000330066000000001ffffff0c30f81fffffff0c061f0
  | 0, 5 => 0xcccf8f86187fbcf8f9e787df0fe80000000003c0000000000000780000007ffffffc0000007ffffffe000000e38e0000000000e001c00ff0001ffe0000fffe001fffc0007ffffffffffffe600cc0c30187c3fffff800000033fc67e00000000001ffc0000ffe07fc3fc03f81ff
  | 0, 6 => 0xfffffe0000000ffffffe00000007ffffffffffff8000000000000033330061861f033006606180c3e1fff8e3ffff089f8e3f33fc47e12fff001ffff800fc01e01fe03f007ffe07c71c7e1fe07fc3c70f8fc7ffc007fffe003c007807e00fc000000000000f00000000000001e0
  | 0, 7 => 0x3fe000000003fe07e000000000000000003c0000000000000780000e0000000e00e0018007000180007e0e38e07807e00f00000000ccc0018618000cc0180186030007fffff00000007ffffff00000000000001c71c0000000001c003801ff9803ffc0001ffff303fff8000
  | 0, 8 => 0xff0001ffe000000000000000000007fff000ffff8000fff0001ffffffce3fffffeeffe3f99fff7ffdbffe003ffff001e003c03fc07e0000038e00007bb038e06601dc0f6e667f8fbefbfe67f8cfcfbf1f7fbffcfc7fffe0f3ffc79e7ff8fc1c000000e38e0000000000e001c00
  | 0, 9 => 0x38e00007bb000000000000f000000038e000001ff00038fe0000000ff9c71c0f00ff81f9c7f381c0000031c71f8600000031c3e3f1ff00000000000fffe00001dc0007ffe00c71c4207e00fc0c7018840ccc1c1e79fe10c1c1861e083fc40007e0e38e07800000000000000
  | 0, 10 => 0x33300e0820803300e606081c100e66600c3000006600cc0c3000000000001e79e0fc0000001e7f3c1ff9f803f03f001f803f03f007e0000038fffff844038e067fe23f09000000fffffe38000000ff1fffcf333001e79e0ff3006601e7f3c1e000000000000007fc00003b8000
  | 0, 11 => 0xff0001ffe0000cc0000186000000001f8c71c7e181f803cc70f8fc7fffffffffffff3e3e79e1f7c3fbffff031c710f1ff03fc31f8621c0003fe000003803fe07e01c00067f8000fff00000000000c3000003333e3e18601ef3e3e79e1f7c03a000000000000067fccfcf3f9e0f
  | 0, 12 => 0xfffffffffffffcff19f9f7e3eff7f8000fff00006600000c3000003fc0007ff8000000000000000001fffffc000000198033000000000fffc018e38fc3fc01f818e1f1f88001ff000000001ff03f00000000000007fffe1100000007f88fc25ffffffffffffffffffff0c061f0
  | 0, 13 => 0xfffffffffffffcc0198000000f07ffffffffffff800000000000003ffffc7fffe1f3ffc7fe7ff8fc3c0000e0e38e00800e0030e041c02fffffffffffff000000000000f07fffff000001c7ffffff00ee0033c3c007e07e003c007807e00fc01fff803ffff089f803f03fc47e12
  | 0, 14 => 0xcccc018600000cc0198186000007e7800ff0fc007e00f00ff01f803fffffffffffff3006606180c3e06667fcf3cf07e67fccfcf3f9e0f0003f071c703c03f007871e0e070001c0000001c01c703000ee0033fffff800000efffffff8077001bffffffffffffe00000000007fff
  | 0, 15 => 0xfffffe00007bbcc0198000000f07fffffffffffffe00fc0c7018843fffffffffe1fffffffffffffc3fffffff1c71081fffffff1c06210cccc000000780cc0198000000f07fe600fffc0207fffcc0ffff8040000007df7dff00000007df8fbfc6660e0f3cf00860e0c30f041e02
  | 1, 0 => 0x38e0000000038e06601dc0007ffffffff00007fffffffffe0003fff007ffe2103ffffe07fffc421fffffffffffff98033000000000fffc018e38fc0fc01f818e031f819980704104019807303040e0804000ff9c71defc000000000003c1ffffff0c30081fffffff0c06010
  | 1, 1 => 0x33fe001ffff000067e0003ffffffffffffffffe600cc000000003fffff8208200fffffff82070403fffffffffffff98000030c001e0ffffffffff844ffffffffe23f097ffe3800000007e38fcc00000003fc0007ff80003fff8007fff0001fffffffffffff98000030c00000
  | 1, 2 => 0x38e000003b038e06601dc006807fff00003dd8000fff000007b4000e3800000e00e381980700019ffffff0c00001fffffff0c00000ffcc01ffe0000ffff981fffc0007f8000fff00007fff33ffffe783ccccff80000000cff99f80000001fff803fc7f081f803f03fc07e10
  | 1, 3 => 0xfffffffffffffcc019818603008660000c3003c06600000c30007800001c1c71c01001c0061c083805ff9803fff0f81ffff303fffe1f0cc00018600000cc0000186000000001ff38e381f81ff03f38fe703fc3c007fffe113c007807f88fc246667fcf3cff7e67fccfcf3f9fef
  | 1, 4 => 0xfffc71ffff844fc71f99fe23f097ffff8ffffc227ff8ffcff11f848000fc1e79e0fc0fc01e1e7f3c1e0007fc000ef7e00000fc0001deffffc700000000fc71f9800000007e7e00ff0fc207e00fc0ff01f840000fc1c71def00fc01e1c783bdc01fffc003fffe000330000061f0
  | 1, 5 => 0xfffffe79e783fffffffe79fcf079999ff000000019ff33f00000000000ff9c71c0fc0ff81f9c7f381fffffffffffffe00000030c061f0ffffffffe0000cc019818600000000000fffffff8000000fffffffffffffffffe1fffffffffffffc3ffe071fffc0f7798000030c001e0
  | 1, 6 => 0xfffffffffffff0000001fe23f097ffffffffffff800000000000780cc0001e780000cff8001e7f0001fff8e3fffff89f8e3f33fc47ff2cccc018618040cc0198186030087ffffffffffff8000fcc0001f84bfff1c7fffe113f1c7e67f88fc25ffffffffffffe0000cfc0001e0f
  | 1, 7 => 0xfffe001ffff0001ffe0003ffffffe07c30c3e07e07fc3c30187c3ffffffffffffc0007e18000c7e3fffffffffffff98033030c00000ff03f1ffe703ccc00001860000000000038e3bdf800000038fe77bffc0007fffe113fff8007ffffc240000000000001ffffffffffffff
  | 1, 8 => 0xff03f1ffe703cfffe079fffce076667c7c30c3e067c7cf3c30187c3fffff9c71deffffffff9c7f3bdffe071fffc0f77fffc0cffff81edcccc000000780cc0198000000f0007e07000c7e18000fc300018fc7333e380001eef3e3e79807703da0000000000001fffffffffffe1f
  | 1, 9 => 0xffffffffe07bbffffffffffc0f6e667fffbefbffe7ffcfffbfff7fc000000007fffc0000000000fffe00001c0000f06001c00c00381e10033fe000783f000067e0000f078001c000003dc01c003000e007b00000000001eec000000007703db999f030c30ff19f033c30f861fc
  | 1, 10 => 0xfffc71ffff844fffff99fffff097ffe0700000007e07fc300000003ff3fc7fffdff3fffe7e7ffffbfdfe67ffffcf07ffffccfffff9e0fcc00018600780cc0000186000f00001c700003c001c703300000783ffffffff9c0f3ffffffffff381d999fe0e38e0799fe33f0e3c1c0e
  | 1, 11 => 0xff03f1ffe0000fffe079fffc0007f8000fff03c07fff000fffe0783ffffffffffffffffe607fffc3e00000030c30f8000000030c061f000fc70001f8440001f980003f097f81c7fff00007fff033fffe0003ff3e3fffe1feffffe79ffffc3fbffffff0c30ff7fffffff0fbe1fd
  | 1, 12 => 0xfffffe0000780ffffffe00000f07ffffffbefbfe7fffffffbf1f7f8000001c71c0f00000001c78381d999fe30c30f819fe33f30c061f0ff03ffffe77bffffe07ffffcef780000000003c001c700000ee07833330061861f033006606180c3e1fe0703ffc0071fffc0c3fff800c
  | 1, 13 => 0x1fffffffff0f81ffffffffffe1f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 233 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 233 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 233 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 233 then wireAt i else 0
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
  | 5 => 6
  | 6 => 69
  | 7 => 490
  | 8 => 536
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe787155bdde23ab8d1ed12a277c5d7eb3fa1dd400fd84a2e
  | 6, 0 => 0xeff06421efe612f4efabfa65ec17092eeac2349ddea556c7d7993320d4b50e25d3cd135bcdacf359cd2e3193cb83f1d5c66a4520c0ab6e7fbc4f0119b8fb3d43b7a1d593b4673238b3644ef8aaa32b30a8c1f62ca0dd4b7e9f45a0689d33b5239bda8e5b9809d44b97e28ecd94dd90168baebd9a889dc7df880fe6dd823267d67c3bf7107a57f0df78ba06fa72ca965a6b98aaeb6b53a0606af1c80f64315593604392e05a3cd1334cedef534885a35a44aa0959447736194146a5ea3f2933523d2998a1308a1cbf2ca22fd82763fd872736397e254ace53251b6822240822cc2312db8f1c34855519ea2e351935ecbf138f25b40f3093780c1daa730b77fa18
  | 6, 1 => 0xf9285029f8f88f59f8f0f69ef372bbccf0e04bed
  | 7, 0 => 0x213bbbe820c741f4202f497a2022f7f51fb56d7a1f9bf2161f6a44f01ebb6f221e777df81dc91a061cc2cd331c546f011c4c62de1c2f00e41becb5601a8af6b419dea58d1935201218de9e0718cfe43318c6294d17fd77fe17bead3c1795eb411720c06616cc685e15c72b3c14ea12141451c209142b739813eb55f313a9910b12a9864312705f9c121f2a6d120d0f3e103c9300102a1e84102468680f8e5a3f0e8af2cc0e150fb00d0c48db0c51f0e90c3b881a0bf9b96f0b7620ce0ab98f270a6f002f09deaf7b08af03340894833f08479907082dc8af0796f16d03bff9d403bc5759031902ed02a25cfc0289ad8502134aed01645279013d396300f0e024
  | 7, 1 => 0x428bfec142890576418a98c241736a694105cb9d40f555e24062af313fde6dec3f710af23ef440913dab0aa53da1925e3d6ff4f33d3c9da33b3fc5323acbca7e398facfd386bbf533857c83f36aca720363a7e9735e31a0d35dc32e0356cfdb3347febe2347c9b2f341521d833ad430233a194f2328181fc325efb9031800fbb30be6335305d900f301357392fa440a72f817f762edb727b2dd03e132d576a722d1f897c2cc663a72cbd13f22c6d3d172c5edd722bb7946e2b4d2cc72a9d14172a4397b82a11350a29cea10f2953de4f28e2a5cc2890f6602866c5e22728d3aa265dc7ae25d0c4c525ab56a8249b1c8a23daaaca2312db8f2179cdc22174f911
  | 7, 2 => 0x633afe7f6281a6b66261d50e624cbc8961c56d4a615ac555601628c45fbcb2695f722f0b5e9093a95e66253d5e5213895e0928005de76d3c5dce195b5b4309005ab68dc75a730baf5a25d20559eaab665921029258d65031589b469758267925576a844c5759423b5636afb155e5f96d54ac58c253fa6de353ec005e531b31dc52d7e4e851c3dcbe51bceae6519e6ea150833f63502cb63a4f81ceb84e8b8b504e3b135b4dcf46d94dc6c8ac4d7b36354d6ce5bb4d50de364cafc42b4bb8176e4b9545f649ecb05c4994005249432ed848471d1647dfcd5947c017e04766f00446e590394676af4644e7afdf44d23ec1448f6a41446036eb43d4887243c02be1
  | 7, 3 => 0x8323c8358278ac3381ae02be814a67858108878c80b06233806bf2228055bef78035a62e7faf7b4c7f4494717e2965a07d6d98b07d5f779a7c55630c7bfdb00e7b92d5907b229eb97a744ac779f6d0847943f62f78273e62781e80ad7787a42876c7c4a2754dee38753bd1fc74ad0fdc74175eca735dacb97318b350728c1df77261ed7971f9328571d572e171b92bee70dfada66fea429c6fc0e0e16f2c316e6ebbd1db6e295eb96cbd90f76c3714726c2c8a2c69745b9668e379ff686e0eae6810395f67828600677801c76763c30066a8c5f8669e9dec66448b1d65723de96522b22b64e7d4c564b7501c644ae03863ede77363e0daa363b7f3d363ac942d
  | 7, 4 => 0xa872fa8ea6802427a66ecf14a658f42ca5b70c88a49e2640a454e127a44f2b4aa363877ba2d4b0bba29fc919a28f9fb3a11191f4a0a34c3f9ffe549f9f2ea13a9d68ba619d65f69e9d2e6ea19d1992669c542b6c9bb3f8da9b7a22639b3f56e29af5a81a9a9a9c9d9a4fd7269a3f7dfe988b170a97ad9c0c961fefa2956f33f794fedead94791ddb91c827d091c34b28911123ba9107ae2d90f82cd79058e3418ff1716e8fe67b148f5f692e8ee7d42a8edc8e0a8e1c48c58d4fec4b8b96d4848abfe65b8aa6c8a889c1a6978952466988db1f0e8794cdf686e9e24986c4b7a3868e905285ad787d85853f94856ed5b2856b7e6684408b868415ca2184068842
  | 7, 5 => 0xc94815a8c7e8a119c7699c7ac647bb61c639282cc61e73d1c5f8d7a5c56630fac49de94bc406e644c37f223bc36caec7c2abebf9c219a844c18604b2c1609695c07bc497c00c683dbf2e94b3be8e421abe31eb63bd9f1e12bd2f0dafbd043bb3bc346a2ebc1a0e58bbe874b5bbc03f4dbadaec23ba3d9ccfb950e592b89a4bd5b808e0acb7df36a2b7a1f54db6a7b82db607aaf9b5cdbc0bb55bb435b4e29900b40f1e9bb3e0c9f6b398956eb3540f91b2df2d80b2c888ccb28eac9cb18c4c43b0b8af4db0616476b0129db6afac493fafa095e0af8218c1acb3c95eac8b5535ac484c9dac3b427cac31101aac013418abe58abcaa1c7d99a9c5a68da8aaf6fe
  | 7, 6 => 0xead95065eabfdbbdeaa37c78ea8b4611ea288372e9d2a346e9061e23e8c4a2f7e89fd68fe84c7022e80056d4e7dad2e7e69c1567e3d9d697e3b0db78e1fac2f2e15cfaa1e14cbadce0487021dfc005fcdedfcd84de12c691dd1942aedcd3cf97dc7fb8ebdbbe72bfd969bdaed8c02ba6d7fdefecd7ca9971d74b9fccd7444a92d72631afd713c291d6cc1a5dd5e0cc62d5c56ca8d544ecead49e0ef7d47f1002d40d082cd3a4f701d39d0fdcd33149ccd2f4a8c9d1a9d52cd15acd80d1379ea7d1203baad1154594d0ecd712d02833bace8babface6f782fce143b7dcdf13a2ecdd53e1bcdb5eb8acd679067cb214f4fcaf43ea8caec9673cab28e00c9d9b65d
  | 7, 7 => 0xff61ac34ff39d38cfecbb93dfe3e28e3fe2600bafe0f0de1fdc0814afda31b0afd3aee6dfd0886c5fc6a6238fc5978d2fbac7233faa106b5fa6aafb5fa61d661f9fe96e8f97b01bbf95ca7baf90d0fe3f7e7fcb5f7acb604f637def2f5aa601df4bd585bf494a606f43c3181f3c280c9f3bf6d37f394ac6bf2c19cc1f0ee59f1f002aa0befed1a32ef717887ef27f59bef1f004cef06bc65ee5af4e4ed3cfb38ecb0f16ceb0a8804
  | 8, 0 => 0x179e92531795e89716864f0b165c071915ecdf7b15dc6f641493256d145fd9fd143b447a1430f74d13f2b34813d5d67113172ba712afea60127e0843126a08af1203cd3d12034bf411f56dd811aa665d11337061104e869c100673930fccaf800fc3b1df0f0eb80d0dd52f760dadfa5a0c5d09e50bfe0a830bec28f30b0609310ab4a1890a944c7d0a6e173a0a5094c20a318f150a1fa6d609b19a35098434f4089092cb0833f08107a18770074f616d072f7f9a06f173f906d230d8068a0226056d361b0540d19f04dcbd2404d926380442b318039fa6b50335e21d02aad2c502364b0c0207384501dbcf0801203cb5011ae94c00e490f20028e6e600274461
  | 8, 1 => 0x3c419e953c1a0eb13ac240543ab90383394fb8b438b5980337839df33674907336703f893665029135c8138a351f28e734f24128344f0f2933c8c07d3376bc34321af598316461b031604e1430f8a7682f8cd9a62ecb0af82e8161812b7606152b327e202b0027cc2adb030f2a4c6ab92a4383fa2a134ad929fa6670299e18fb29961c032946da2728c93b4a281f543527b71d74277001772617efd525195b0f25050bbd2337f35b224ab559224177ba21aa93f920e76f15209f67771f6c42e51f598dcd1f1de2f31e995aee1cf51ab41cca14431c4f9d401c149d851bfa5e071b5837d81aea0a4d1ac0a6871a23b76719cec22119056fde18d249fc17beeb92
  | 8, 2 => 0x5e76f40d5d220a4f5c435a695b104e755af5aeb05ab1743c5a3189ca58f33c3358afec95586cdc5d5709eed657071c3856cab36255ca6f1f54faa4b65497707f53a138d553064a7252f4ce405288adbf527d522c51e8ca4850eb917450a5f51e4fd860234fb656414f76e66f4f47666b4f23b3f54d1f0d0a4c976bcf4beff0934b8bd0864b7de2204b68370a4a3e12424a13c5714a0491af498e8082493fdda948729a8747aa86504751ba5d4729fcca46be8d73460f7327454ab35b4518904744a1f9124464ac9d4273a13c426ce2424210a9cf41a5e6104127055140c7e70740bb737440883beb404bf199402ec04940240f463ff68f7c3e70b6583dcb64ed
  | 8, 3 => 0x77e7dc9d77b1e1af7761408c76f5200b75f7a9a875f5267075d9148e75ae762f7546e97a7506df3b74b531aa73f5bfea73f2d57473d3da2d73c806ee723112c2716e180b70c409cc6ffad12e6ff842d26fdeeb236efb5b9c6ecbe70b6db13d6a6c9dac1a6c78d0ac6c7230226c2af9786be59fe46bdfc9916b7a3fad6b6945db6ad4c2396a2305c369be7ce669a020e96990f250698745fb6905f1de687be4eb67c383356633c4bb65a3f96a658d4dec652ae403650d018564fe0ced6472047463edca6b63e0daa3632cf89862e4a82462c0d36d623d59bb61fde9e961aab76f615fcb7161586c7561437d3a5fe8db155fbbd8765faa0f485f8fb3395f69d42d
  | 8, 4 => 0x9a1ae87b99563c299894b557976d57a6971b78fa96c7da3295cf9faa95beaa3695af21c395a5e40293ed392e92e93b1e92e0a5cc92271bc391eed444916cbbed90651c6d8fd5b8278ed83cbc8d7050208cf9d90f8ca08ee28c32cbff8bfe1f158bf9ac1f8af1f70b890870db878f7c00873abcfc869920c38679d8ee84ea278a84e6542c84554d6183f51b8583eba4b283a44de08379858d81a96b4a81825f16815d8ac980f8674380bf2f29805cdfa18059a2527f4e6f717eb7bd647eb1fcf27e66cd0b7e439ce07df89e587dbe67387d7af2fe7d502ff17c5139427ba151157b6dd1c67b6994847b0410d47a72d5957a4a86af7a27f81c79eed83c79eac4a4
  | 8, 5 => 0xb7f3667ab7304f88b6e81122b6c6f64cb6ad522db5416367b3a73663b392267eb36f1e86b2eae545b2d1f2bab2840b19b27fe60fb270e6dfb169cd1db0dd3f83b0ba412eafe6373aafc8a233af9765d9aec60e88adb40031ad2b887fad236b49ac905a35ac03c689aba72f48ab8343f3ab623f55aacf6c60aaaa1b96aa15d0baa9e83c70a995736ea94347eaa920f00ca9167427a7ed7759a7d6ccb2a787170ba7451c10a7325707a6c36e48a6802427a64c4c6fa5b90342a54897d8a390573ea2dc573ea29f25d4a22ad984a1e83e69a1227608a02f27bea0191daa9f7083209f4f019a9ea809f79e2ebeaa9d88b8ae9d5b548d9c702a6a9af4a6149a6fb155
  | 8, 6 => 0xdcae7700dbbbba2cdb9cc1d4db9571fcda67937eda3bba91d980a4dad85ec19bd76b586dd7575791d7202886d5888b67d4950c5cd3803890d303e22ad2ef6187d220727dd170931fd12c9509cf7e006acf2bfc21cee4c0d7cdfdc547cd75390ecd087d4bcb56f0a8caea6e3dcad798a1c95ae30ec93813c2c9317ce4c8056c20c749d4ecc665ab70c5abd254c4fea445c4c3a943c4339b28c401c7bcc3c94e1ec397ce49c28895cfc24a4dcbc23db30dc1c961a3c1c7c6d9c1a239bcc1a17268c1162fb5c07263b9c036677ec01f313fbe46a967bceb6dddbc493651bbe65413baf6b536bab74564ba6412eaba5dd02cb94a71c2b8d96746b87c35b6b873dd03
  | 8, 7 => 0xf5c31063f5b77c00f50052a3f4ea3e47f4a87c20f4062968f3481209f2d2750bf2721ab8f19e7e90f1551f9cf11ca230f09436cef026b321ef56e089ef463ff4ef3c85c6ed4cb68ced407379ed1a26b6ec49cb77ec3b263ceb9a0147eb6e52dfe9d0a27fe98519f3e955a311e93f53c7e8a00d74e87f2d23e7b46f4be7919837e7484ecae6c9add1e6b6c017e682d354e5b9d19ce5b3348ae548998ee5439b84e4f1973be4ee52bee48b24f7e3e7eb29e39c45fae2b31bb3e2699555e1b418c1e145aa89e052c65fe04b7191dffc3c88dff6d8e6df995cf2df853e77df632782df333469df23b7b0ded08536dd5ce516dd4e61d9dd2676c2dcdb46dbdcc17b12
  | 8, 8 => 0xff8781e4ff3f6627ff1600c5fea82cddfe0f0de1fdaccfecfd6c77f0fcfd74c7fbf0e057fbd7cab9fbb7c077fb8c9ad2fb7f6cb6fae06f9dfad91c3efa5cdbbbfa3b72c5f9cf5244f9ca396ff9305a69f8213c27f7e6f7f4f7705476f6ba45b7
  | 9, 0 => 0xf4ea3e47dec9a6b6d54d50f2d292fa8ecd3d5fe9c2f82f95b777c4cfaa83b7faaa179779a31aba40904481bd6aa615616992b6f763e0daa347b59cdb4328eb013f2081f13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe4227957f71bc284e219d9378515d5932113753dcd12859ef012462f1e11f2fca40ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc28031880a00800063609530120abac020a8018871149545002926eb10a8a00185c054541400
  | 6, 0 => 0x2022ca00602000000000001000a8b02a2180000000000610200302a2a886000062149544c00000000000001000000000a10200000000042040050459500c0000aeb10829800015d60105300000006c12a4020040459400c04000000000002800063609530100302a2a886000036012254c04006c0044a9808018141504301001b08092a6020070151504c00008e88020980801c45255130000000000000040060505410c04000000000001000dd62151300001b84a88260200524d9520c00006e12a051808000000006102
  | 6, 1 => 0x2420400000d8254804008e880209808000000000002003808288260000000000000080000000000010010116500301000000000000a004018c404c0400a08b2a0180000000000a102000000000000800524d9520c00006c0244a9808011d100413010030282a086020017580544c0000031b04a9808015d10041300002822ca806000036002254c0400808b2801808000000000004001b00112a6020000000000008006e12a051808011d1004130100302a2a88600000000004840800ae880209800018141504301
  | 6, 2 => 0x15d1004130000390c2aa26000000000008408006eb10829800000000000003
  | 7, 0 => 0x6000008521080400000000000300000038022010000000000006000000e0188040000000000010000000000002000006c12a402000000e028804000002ca0900000000380a201000008c90840200001844248040000232201008000060544200000000500c40200001844248040000000000000000000000003000000000000000000190288040000000000028000000000000000000000000400000d921080400001b04a900800004140620000000ca90040200000020288000000302821008000000000002
  | 7, 1 => 0xac8804000000181210804000008020900800004140a2000000000000006000000042040000002a2a21000000000000002000000000000600001510588000000000050800000000812201000000d2a24000000109420804000010a421000000000000000000008c10a40200000000284080000232421000000000000002000002080440200000981048040000000000010000052551200000000000000600000802048040000000000010000000000005000000000000600000000000140000014031000000000000005
  | 7, 2 => 0x5024402000000000000000001b28410080000560852000000000000004000001201880400001b242100000000080a201000000000000a000000a048804000000000001000004040220100000000000020000000008408000000c20900800004010120100000c0908400000000000000000002020510000000000000020000082a084020000000000014000000000002800000000a102000008c08240200000020588000000292a41000000000000000000000901440000000000000080000130209000000054416200
  | 7, 3 => 0x502c400000000000000c00001b04a9008000000002102000000701440200000000000000000280a09000000002806201000000000000400000064048040000000000018000000012102000008c81440000000d82548040000004051000000000000003000008ca90400000000000001c000002c031000000060504201000008c908402000018554480000000000000100000000000020000000004204000018c4048040000000000028000000000002000008c908400000000e048804000028aa21000000000000003
  | 7, 4 => 0xa000000204880400003088490080000425082010000000000006000000000000c0000000000028000000000003000008082c40000000d8254804000000c051000000003895201000004c08240200000595008000000000030810000000000000000000002420400000d82548040000232011000000000000000000000902c4000000085210804000012a05100800000000000200000ca90840200000000000080000310a89000000000895201000008282c400000000201880400000b2801008000000000005
  | 7, 5 => 0xa000011950080000002008090080000000000030000000000000000018041480000000000000000000000000010000001212400000018141080400001b04a9008000041504201000000000000600000d9210804000000000000000004140a200000000000000a000000042040000000040310000000655082010000000000000000001210480000000000000100000068952010000084aa240000000062548040000302421008000000012102000000901440000000000184080000000000020000002841200
  | 7, 6 => 0xa0000109018800000032a40100800001640a2000000000000004000000000001400002b2201000000000000003000006c12a402000000000840800000044a9008000036095201000000912a4020000000000014000001c051008000000000000000000000000400001845248000000000000028000046484200000006c12a402000000000000800002322010080000038122010000000000006000000000840800000000000180000048062010000000000006000000000000400002a2a09000000036095201
  | 7, 7 => 0x2008240000000000000140000000000018000000000002000008c8804000000000018408000001c4a900800004654420000000c09084020000105058800000000c4a9008000056085200000000000000a000014100880000001b2421000000046484201000000000000200000d82548040000000000010000000000005000002ca00402000000000001400000000000280000058412000000000000008000019521080400001b04a90080000460852010000000000006000000a0588000000000050810000000000005
  | 7, 8 => 0x8c81440000000000000000000004a89000000056484200000000502c400000000002840000000000000100000000000050000020082402000000650480000000344a9008000050141200000000000000c0000002544800000001c0910080000000000030000000000006000000000000c000001c2090080000560412000000000000002000000a048804000032a841008000046402200000004010240200000000000000000000000010000064141200000008020240200000000000140000000000018000002841201
  | 7, 9 => 0x9082402000000002840000003028210080000460412000000020082400000000000001400000000508100000544062000000000000006000000e00880400001b04a90080000000000050000007004402000015101880000000000000200000008062010000007202402000000000000c00002b205100000000080a2010000040102400000011910080400000000000100000605042010000000000006000000000000c00001b04a9008000036548200000000000000a000000a4048040000230209008000000000003
  | 7, 10 => 0x60000000000014000010a42100800006548420100000c2292400000000e254804000001c03100800004140220000000200824020000000000008000001c031008000050141200000000101440000000000000140000000000028000036484201000000c8144000000098104800000012a051008000000000005000000500c4020000000000014000000005081000006110920100000000000020000012028800000023205100000000000000500000ac082400000011821480400001b2841008000000806200
  | 7, 11 => 0x1a254804000020a0310000000000000030000000004204000000000000c0000302421008000002806200000000000000a00000000000080000000000018000025441201000000000000a00000000000140000004091008000042508201000000000c2040000000000008000000000001000004040220000000000000060000195200804000013020900800000281220100000c0a884000000012404804000000001081000000000000200000802024020000118104804000020a849000000004802200
  | 7, 12 => 0xa4a9040000001012548040000232421008000000000006000000700440200000d94208040000004031008000004895201000000900c40200000000000080000000000010000000000003000004c0824000000119008800000000000000000000000000500000000242040000101018800000000000001000000000a10200000000000040000000018408000020a82100800000000000200000000000020000000000014000010a421000000004806200000000000000400000160288000000212051000000060151200
  | 7, 13 => 0x4010240000000401048040000302a2100000000000000200000caa10402000001601880000000b28010080000365482000000005282400000000e01880400000000000000000104022000000000000002000014551080000000040510000000611092010000040102402000009810480400002b24210000000000000030000000000006000000000000c0000212841008000000000000000000112a40200001812108000000000050810000000006102000004a814402000001a41480000000040b1000000036041201
  | 7, 14 => 0x912a4020000000048408000000000000000000000000300000ac0824000000006104800000000000001000000000000200000052a240000000000000080000004051008000062105200000000500c40000000000000140000000000000000000012102000002008240000000000000080000000000000000041441200000006c12a4020000118104804000020a011000000000000002000006c12a402000011952080000002120b1000000001895201000000928240000000000000140000000000000000046548200
  | 7, 15 => 0x18000000000005000002ca80400000000000000000000000000280000000000000000000000006000000e0088040000000000000000002951200
  | 8, 0 => 0x10220200000000000080000000010800000000000002000000000000a00000000484040000000000018000000084101000000000000a000000001840400000004a8808000000000005000000000c20200000000000140000000010808000000040101000000021220000000004104040000000208800000000000005000000000000400000000484040000000000000000000000005000000000000a000000000000c000000000001000000001610000000000242020000000000004000000001081000000000a101
  | 8, 1 => 0x1400000004a88080000000000020000000014200000000000000c0000000090808000000000003000000000000600000002044000000000a88800000000000002000000001420200000000184080000000010808000000095101000000001420000000003144040000000030800000000041101000000000000200000000084000000000090808000000000005000000000420000000000000080000000000000000000144100000000010a20200000000584000000000848800000000000002
  | 8, 2 => 0x400000000000080000000000010000000000002000000000000400000001044000000000420800000000095101000000000c202000000000001400000000308000000000000000000000202202000000000000c00000000308080000000000030000000182202000000000000c00000004a88080000000061000000000004200000000010040000000004a8808000000002100000000001420200000000000040000000820808000000141100000000000000400000004144040000000070808000000012100
  | 8, 3 => 0x420200000000000040000000208808000000000000000000002420400000000284000000000090808000000000000000000002c20000000000184000000000208808000000101100000000000000600000002144040000000a88800000000140100000000000420400000003144040000000648808000000000002000000012a202000000051440000000000308000000000c110100000002102020000000254404000000080880000000010d10100000000822000000000000008000000080080800000000e101
  | 8, 4 => 0x1420400000000484040000000000028000000084101000000000000600000002004000000000808808000000000005000000000000600000000084000000000000028000000105100000000001420000000002044000000000848808000000000005000000000c20400000000000000000000010808000000000002000000020a202000000000000c0000000000028000000002100000000021220200000002004040000000030810000000000000000000010220200000000000040000000090800000000085100
  | 8, 5 => 0xc2000000000058400000000000002800000014910000000000142020000000000004000000003080000000000210000000000242000000000008404000000001080000000000000500000000000040000000000014000000003080800000000000000000000000040000000008404000000005080000000000a102000000012a20200000000000080000000a88800000000002100000000029220000000000084040000000010808000000084101000000000420200000004104040000000000010000000002100
  | 8, 6 => 0x802000000000204404000000042880800000000e101000000000c2000000000028400000000000001800000000000000000000042020000000058400000000007080800000000610100000000000060000000210400000000000001000000000a1000000000080202000000000000400000000308000000001441000000000000006000000001840400000000308080000000061010000000000002000000010040400000000b080000000000a101000000021a20200000000084080000000000010000000100101
  | 8, 7 => 0xa000000000000000000000b080000000001210200000001002020000000104400000000082880000000000a10000000000000000000000000004000000000002800000000000500000000042020000000414404000000005081000000000610200000000042020000000000008000000001080800000001210200000000000060000000008404000000000001800000000000000000002a22000000000104404000000000001000000000210000000000000040000000008404000000003080000000000a102
  | 8, 8 => 0x420200000000484040000000030808000000041101000000020220000000000384040000000000008000000006101000000000000000000000000080000000090800000000000003000000000420200000000484040000000000010000000006100000000000c2020000000214400000000001080000000000a101000000000000a00000005144000000000010800000000000002000000000c20200000000484000000000050800000000002101000000000c20200000003044040000000000010000000101101
  | 8, 9 => 0x2c20000000000000000000000070808000000006101000000021a20200000001004040000000000028000000000001000000020a20000000000000140000000000028000000000005000000000c20200000000000000000000000010000000101101000000001420200000000484080000000030800000000000003000000000c202000000000000c0000000628808000000000002000000000000400000000000080000000000010000000141100000000001420000000004144000000000030808000000006100
  | 8, 10 => 0x40000000524400000000082880800000000000200000000000040000000410404000000001080800000000a10000000000000060000000504400000000001080000000000a100000000002420200000005004000000000000008000000000005000000019220200000002544040000000090808000000041101000000019220200000000000040000000848808000000016100000000012a20200000000000140000000000018000000000005000000001420400000000484000000000840808000000000001
  | 8, 11 => 0x21220000000000284000000000848800000000000003000000021020200000000000080000000000018000000084100000000001c20200000000284000000000828800000000100101000000012a20200000000484040000000a208000000000061010000000290200000000020440400000000b08000000000c11010000000000004000000002840400000000108080000000000030000000014202000000000840400000000b0800000000000001000000008020000000000000080000000000000000000084101
  | 8, 12 => 0x24200000000000000c000000040880000000000610000000002a22000000000028400000000007080800000000a10100000000242020000000000014000000005080000000000610000000000042000000000048408000000062880800000001210000000000000000000000038404000000000002800000000e10100000000142020000000048400000000000000000000000a100000000001420200000000284040000000050808000000006101000000000c20000000000000040000000030808000000000003
  | 8, 13 => 0x14202000000004840400000000b080000000000000100000000000060000000028404000000042880800000000000000000000142000000000058400000000005080800000010910100000000000000000000000014000000005080800000000210100000000242020000000000008000000000002800000010d1010000000200202000000000000c00000000b0800000000002100000000000c20200000000000080000000050810000000000001000000029020000000000000000000000808808000000012100
  | 8, 14 => 0x4204000000000000c00000000b0800000000000005000000010020200000000284040000000000000000000151100000000028020000000000384040000000050808000000000000000000000000200000000484040000000070808000000000001000000010020000000000584000000000010810000000006100000000001c20200000000000000000000420808000000012101000000001420200000000484040000000090808000000104101000000000000000000000484000000000070808000000000002
  | 8, 15 => 0x2102020000000504400000000003080800000000e10100000000042020000000000014000000000002800000000610200000000042040000000414400000000007080800000000000500000000000040000000028404000000009081000000008510000000000000020000000048400000000000002800000009510100000000000060000000404404000000005080800000000e101000000000000600000002004040000000408808000000101100000000002c2000000000000014000000001080000000000a100
  | 8, 16 => 0x21220200000005204000000000050800000000012101000000000000000000002544040000000848808000000145100000000019220200000000584000000000000010000000012101000000010020000000000000140000000000028000000095101000000000c200000000000001400000004a8808000000000001000000000000400000000484040000000090808000000000001
  | 9, 0 => 0x10000000000001000000000000000000000000080000000000010000000000000000000000000200000000000000000000000008000000000001000000000000200000000000000000000000008000000000001000000000000200000000000040000000000000000000000001000000000000200000000000080000000000000000000000000000000000000200000000000000000000000008000000000001000000000000200000000000000000000000000000000000001
  | 9, 1 => 0x80000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 66 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 126 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 126 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 306 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 306 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 267 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 267 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (22685492238499634911176305175756215615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95990__k11_aux

theorem PEqualNP.Outside.V_meta_95990__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634911176305175756215615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492238499634911176305175756215615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95990__k11_aux.upper, PEqualNP.Outside.V_meta_95990__k11_aux.lower⟩
