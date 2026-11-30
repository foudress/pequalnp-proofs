import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102113__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f0f0ff00f000f000000000000000fff0f0f0ff00f000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffafafaff00f000f000000000000000fffafafaff00f000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefafaff00f000fccc000000000000fffefafaff00f000fccc000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (24, 88), (28, 60), (28, 92), (36, 100), (44, 60), (44, 108), (52, 60), (52, 116), (56, 60), (56, 120), (68, 76), (68, 100), (72, 76), (72, 88), (80, 88), (84, 92), (84, 116), (96, 100), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 36, 44, 44, 52, 52, 56, 56, 68, 68, 72, 72, 80, 84, 84, 96, 104, 104, 112, 112]
def r2sG : List Nat := [76, 88, 60, 92, 100, 60, 108, 60, 116, 60, 120, 76, 100, 76, 88, 88, 92, 116, 100, 108, 120, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [114470210522200, 57296279587900, 74956649282636, 61763380333628, 114470411851852]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x965ff8fb883076ed6946ba645f149de40db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888804400440044004400440044004400460202020000000002020202000000001111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x1111000011110000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x421805743215431605321505432105
  | 6, 0, 0 => 0x432105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff9e6640000f87c07f0c70f1c6199bc18cfefff800
  | 0, 1 => 0x1c7871
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x548984441709fa7e17f4e78f5d67bbbd79dfefffd5b
  | 0, 1 => 0xc3851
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 100), (37, 101), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 88), (73, 77), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 97), (96, 100), (104, 105), (104, 108), (104, 120), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 24, 25, 28, 28, 29, 29, 33, 36, 37, 41, 44, 44, 45, 45, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 68, 68, 69, 69, 72, 72, 73, 73, 73, 80, 81, 81, 84, 84, 85, 85, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [76, 77, 88, 89, 60, 92, 61, 93, 97, 100, 101, 105, 60, 108, 61, 109, 113, 60, 116, 61, 117, 60, 120, 61, 121, 97, 76, 100, 77, 101, 76, 88, 77, 89, 105, 88, 89, 113, 92, 116, 93, 117, 97, 100, 105, 108, 120, 113, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [80389661805656, 58400102960188, 123339536097636, 62797947948092, 93704194646360, 93652252383329, 114711872165964, 80458582612044, 49603808417852, 114470227370328, 93652252380260, 93583935562828, 62866666835004, 123511606168676, 62901681674300, 93703791987809, 76060472654924, 80579313885516, 80509920895320, 114470428694860, 92480129032524, 58468620323900, 62866868161596, 123270749512024, 62867186928700, 114539148173668, 57296294863164, 80631306475596]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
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
  | 3, 0 => 0xe14302a6
  | 4, 0 => 0xf2910848e5dc0c39e4aaeea5dfddddbcd7ab101dd475aeeccff54c20cd22a4efca032cd8c4475a55c2faefb2c216c709bf596fc6bd485ff1b8f0c757b86e13a49c3848a88ebe8b1a7d459117795180d07616a6aa6ca895146c380a7f648c29cd5421c121468d6580460c65453ea179713e816a0739da00fa37fba5e72ae3d72c28b0a5b51b5769ea18dd86c814d71daf0ab5d6fa05e09458008fc91f
  | 5, 0 => 0x33f7589d334eba2232eea1ae31c26528314382ff303c30133022f40b2fd152752fb4de902c51ebfc2b5c8c662b35bdab29f3237c29854305280feaa72636521125c87777252c1e0b24c8956f24948cab22214f4322027f7f206911261fd2bda61f513a3a1e0a48a61e010a8b1de0a5301b8db1341abed3221a579ded1a20048f19a93b7c18dd86c816e6954216e3af3c15df742715c7eef2151d958f13ec77fb132cbf7b11e1560311a54e7510dfeeaf10b60a61109fc8c31056f5b5102193120e3729b90bf1cfa40bd601f50aafafef0a2fad1e09e0014f0942346508ded3b80830f0e4081b537d0809c9f506ec997305bc8afd02e2ee0b02d71fec01d246e6
  | 5, 1 => 0x69698bfc691b8a5068a245096831d3906419d779633940856310a28b617157ad5fcd16145e2f88145db4b0825d6edcba5d1169da5cb22bb75ad272a05a77886c5a719ee25a4543fd5851d2e6563ee41755643ee8554ff89954a4522f53eb1be053504e1e5257758e51d4567351383a645019fa224fe415e74f66db5d4e5c69274e1c80564de9cd8d4db8c5f14bf622be4b23526249b47a5c49a9c1fc4981a3d0485385ec481f101e44b76b05449981a8445802904343d66842d73946428292933fe3f7383e2fbe0d3d333eb23d27071e3bcfed703b9d99ec3ae1d3fc3a698f383a13f41c3974af61384a40d236f70ce5360eab7e3599a79c352d555933f97393
  | 5, 2 => 0x9b2bcb2999ee4cad987712549793d506978c8624961b69689573391e94e914f094152e9794097aac9325520392e4089491651a7b9105c6bd8eb3ed048d5420b48ce73bf78aa784e88874caf187de606187d8993686bacabd869975568677205285ea4603859952b785919a4184a7bfd683375f2781e3472a81b7f18180f002b27f212b887eb614167e880ede7ce3c73e7c462c0d7bf7f0fa7bcfde867adc98bc7a93fe977a63bafd7a601ab178d7df747846243675ceeed6751de95a7506630b74341f7271c355b97115998a6ff0b99b6f9b616b6f6cf6996f58e3596e5058b46deb12db6da5a59e6d7a88466cd54aac6caaca116c490eb96b70499b6a83ba53
  | 5, 3 => 0xd5ba34b9d1ea4ba5d159fb05d12ea97ad0482f24cde966a4cb79d1fecb62f871caddbc63c82350a9c7f17c7bc7caa1b1c78b491cc78aa548c6fc6334c63872cec614b93dc57dd0e5c43d6d79c30a4f9fc2088698bfd34849becf6fd3be1a0c1ebe1647b7bdfe0329bd6c7710bc819702bba8cca1bacc9cf1b9b0916bb8fd1ee2b8ce39beb63a3e03b5c17d3db4271fe2b15768c3b0c5bfb5affe100daf85a9b8ae9b5e4fae2661cfac871a6dab958909a85712fea83c2d86a71e5f0da6c1582ba695e0c5a60795b8a5c88a0ea5bd8240a590e2f3a24ba89ea2277773a1f53875a19931fca050dcb3a03cb01d9fa581d49db677ce9d7ac66f9be8b3919b851cd0
  | 5, 4 => 0xff8f85b5fe3b8725fde88340fbfeb102fb7bbfe9fb602dd7fa8bcfbffa1a8dd6f7821e5cf75cd7c7f602e8acf5e96c10f5bb2591f5ae4a0ff37c83c6f350a658f2ed8acff2c74250f0c629a9f0be8848f08dd778f030fdceef678a5aee89ed94ee6fa9b6ea4e6ca3ea4c9501e8cc441ae8575623e83250ade7ec1c26e7eaab39e7af9cfae742f9bee71e8a00e6e1ce0ce6b780f9e653ee02e5e16535e58d53a6e58d3230e3b3014ae36e56eae35fa79ce2da241ae2cdbface21a77e3e1a30f8fe0687ddbdd819a06dcca67eadb31f16cda43fa50d98c5c77d85e06d6d7162915d5e41b3a
  | 6, 0 => 0xd45de2a0d344d6b0d187fbc0d0b2a9e0cc3eebe0cb436470c95797a0c3fbd0b0bae137e0b89de6a0b722ae50b62fd990b3895e80b2865290b227f160b04c8690afa19400af5f1e70acd5a730a89ffb00a35061a09c633fb098b3803097209b008ba025108acc538085788d00849637a0844e452084403340805bff007e7170e074f7ae70718082c066cc1830657b26b06578a29062260c705c30ab904fbbe0f04adbb6504958a0f046e297404463b0e040579be03dee49703c590ed03abb6a4037d00ab0312bcf702ed71710290684f028d2e650266483301def5d40186750c00fada9500cc62f900c781f900bd8c7700b1c9cf006bf579004714f30014a7e1
  | 6, 1 => 0x18fb23bd18da5eae18b9b3221870fe6b1860588f185448341829130918262d0317e10d0e172da57c1721f1ee16f9e33516ce824b16c7717c168483141670487a166c148116601356161aa18d160ee3d515ec728c15e7603a15a80ca2155867581546ff56153c33cc1522ee8b14f001ee14d4225a14c265201452616214262e0113e69be5138bdb8b12c34a9b12ba7a7112b1cc8b127cb59911fbdd2811f8882811d8452111b16f1a11b15b5a11af851a11700d37116b8bad1112a03710e498e510dfa76710ddb2a710537bea1018761310080ab20ff3f7720f34237f0ea035e60e640d340e3ddf2e0e3729b90e1be2c40dfdf65d0df2f08f0de129ef0ddae158
  | 6, 2 => 0x244c592024305e3c2405df3d240040b523f4c84423d54b902383d0bb235bd7082302251322fba56322f4a5a522f2189222e6de2722c17ea4228f280a2253daa8224a5d8021bea44d213df3e02130fb36212adc8120f4f2b02070f16620691126202a40051fbc3fa11fafab8d1f51282f1f2322f71f08cc771e65967e1e0a48a61ddca5bb1db1330c1d2c4ac31cf2dfe11ce1ef931cbbe71d1c7c7e761c6af29f1c1167041c0150e91bfd19721be9c0ca1b963fe41b49abd21b1cf6611aebb9431a915e731a7134701a5af9fc1a50db831a39cb671a3567fb1a20048f1a0ec6761a077cdf198e1e571979d10c196210e61955072f19431a261938ec42192b3174
  | 6, 3 => 0x2f8f0a242f635ad62f4f011d2f4e6ca02f3a59602f32b4202ecab8c62e93448b2e1c3bea2e1001832dc0b6b12dbe8e8f2d990c412d7d107b2d3a61f52cf50cb62c8c40182c780f5c2c6ef4622c3086152c2104852c0f3ff22c07dfb32b81cb0b2b8029dc2b786d1a2b6341f12b5143a22b1639652b06bc332aa166702a6d3a272a312c812962489f29605de0294d7c9328efc82128831312283878fb27e829772778cfd8275669df2734896f272bf8902711d30426b5f58d263466d026289f012573773c2568ff7025616b6a2544720225386802252af566252a8831251607302501f3f024fcaee724db7190249ae8e02484b33a2482e91b247572652473a6a4
  | 6, 4 => 0x3bd44b3e3bbe54363bb1548d3ba42db73b94300c3b92454d3b6588a43b542a573b42634e3b3a36273b2e0b8e3ac095ca3ab88df83aad16a53a33150c3a319b5f39d9a45639b62d5439ab4ac4395b41613936a9f938fde45b38e1e0e238d4e8383869fc5b37f2c65237c673aa375cdcd33753988f3747ee9d36efbb3d36c3f77836b799d4367eb3ed3609838035c4c5b835515e4a353bf15a350838c534ca3c1f34aa969a3485c215345f24ad34311f75341efa4133fecc8f33dc6fcd33b6f4a3337fb783337f74df32eea1ae328cd7d53266bc243261817532311ff131a24dc431a02f363178ef1d3113d03c3100ea3130f5696d3065eaf830423de7300ab21e
  | 6, 5 => 0x485d1a1148226076481f101e4809d7fa47c3654147b1187f4769d7fc46fc238c46e939d64697573c467aeb5d4674f028466991da46639e27466306e24647a03546281e9845fb889a45b094f745881f9e457ac8be4575710c4553b8dd4545b848452c5f424520fd7d451d981244bac97d44b6c0df445cfd9b4454b0854419b70d440860c843e5b03c43e3b03443dfca8d43d88ceb43aad68a432eb4c8432a2a7a42f5245242ad636b40e8ff0140be235c40b35792406b388d3f987f0b3f5ee3ae3f4ec6513f02a18f3eea48413ee9db9c3e978a1d3e6984e53e39c7203db9550b3d1b6feb3ccae8533cb2c10f3c9ec9153c8d11103c4285ed3c0f3ac53bf04622
  | 6, 6 => 0x56e0dae2565c91565638bad755e3d27d559723e455193fa0546da7615423a980540a1ec553f7d84b53e43b3e53ded49b5399f35553796477535f22be5330817a53265a27531cd02b530e537352f8175952cec991527fe7b251fd1cd851d1fc2f51d0e77c51bfba7a5162d899512d8711511967a45085eed2503db5814fc0850e4faa9a7c4fa756d14f0794064ef5177b4e95630b4e5c69274e3f38da4dedc5e64d7a614d4d744abb4d4293e14d1a0d4b4ca746b34c58ee7f4be9abac4be5f8d74bcb5e334b99e7954b6993ca4b4d74724b0efe334aebbd024aaf3f1e4a7edd9a4a6609294a393d7f4a36b72149e66a6e49cc69fc49618de548edf4b748b461a9
  | 6, 7 => 0x64559daa64532052644aa59763fcdb8163703aad63125313630d80cc62d86fdf62d10ea362791a1662023805619d711a6183ca44609630d46091484760850c55605a1425601122ea5fc8f07f5fa184b15f3dd8dd5f1326395f01b9675efbcce75ef72e495eae44575e745d0f5e53e7a15e4aedb75e078b295de53e1d5d6a85535d46b8e35d195e0e5cd04c445cac0bfa5c9c38425c43e0ba5c1f7d795c0382955bd3650e5b9375525b719aa55b4354265b127f735ae695735ac291115aa8717f5a624c635a0e5af35a02f09759e2ffec59ae2c8a5912e9a15911183959041f8f58d1ba9858af96195851d2e657ba070b57884c365782cfe6578161de56f32ecf
  | 6, 8 => 0x705d0b57703eb69d6fd08d8f6f92d67b6f76f3476e678a306e369c026e333f776dfd62e16df0733f6da382126d68cfab6d1900f76d187ce06cb314ba6c5d85156c2d1f216b9bc54d6b7e3f236b78d07c6b6a8dd46b333ae06b030fc06af3fe6c6a7899306a4f947e69b7e1bd69859d4e6973538f6959ce44694e1f9d68f4085c68e9c14068c0d0b7689f5db1688c9094686013be68390f516831d390682ffa586825b96167e025356778b0986753f92766d7d9d0663b838f6638963b65f79fea65d99dd265aa0015657faceb6577d369655977cd655034d4654ccf6965403ae0653b469e651e88ea6503fc9c64f5045c64ec8ecc64e5f83664723b286462c2fa
  | 6, 9 => 0x7d4895657d3ad75f7d3a6ec17d33b5df7d1bc06b7d00abc77cff839b7ce86f7c7cd13d1c7cc408837c6ec3d77c19acdc7bf98aac7ba382d57b973b527b8a42a87b67a2bc7b1cdc297a8aa4c07a6994607a64dbb87a520e83799dcde979885db1797951e878eb4b5278beddf0774f77107726ebc9769b3182768d071e7660672176525a2c7621a74e75e989ea75df244a75a2f344756ba05074ef7b8d74c8234974565ee37451e5eb7451403e742122b773c31cb573bf584e735a33987355c1b673401a5d73274eb0731587a77305d38072b527827270213b726d47af7258175171b247f5719e2e8b715ed5e27151dd38714e42f370e3433d70dddf3270c58e6b
  | 6, 10 => 0x884ac7e68825f89d87d657ed87d3fe3887d2f28287c9e20e87b99e1987a97dd887a7e7ef879651f3876c1b4f8764437087222be9870641a286e4d97a86cf42a9869f228f868327ab867c794e86530a24861f268485f13fbb85b6ef3485ad5f0c85a13eca85476f148479dcee843b74ca842c12d8841b211083fc029683e0a10a83bab3198390bd4f838939208375ffde83634661833cb823833861968337a850830b5f9682fa6f48820274fc81e3472a81c111388172d3e581650abf808dae428086ccfa801ff7f17f60ea597f5b83787f5381db7ea5a0927e89a5ae7e3323437e2e02ce7df7bdbe7dd3cf6e7d9df27d7d9c75417d9a8d127d5e09ac7d4ded17
  | 6, 11 => 0x9940b9bc98e3073998c475ba9848c0be980aee2e97c72956975de72f972d7bfd972d186f96cded5096cbb194966368ee965639aa959baac093f2f8a593c0977e93b9560693ac843e93495601933392e19316787f92e588ff92c0c92b92a678ee92522be191e17f4c914eaf98911ed68690fe6af690b2e10390578bf49029a52b8ff66acb8fcc747f8f8c47828f659d4c8f0abdcf8dcc63fb8db278e28d9fa0bb8d83114c8d5420b48d42f0e78d15b1b68cbf39ac8c52f3308bd3ce848bcafca48bb6f8028b72b3e08b6345508b4cae698b4133b68b3247178b04360a8ae7a91a8ac3b0f78abf326a8a0ba9dc89e4e99289b911c28986cd538920de288887303f
  | 6, 12 => 0xa6886633a6852223a681d2caa61f0577a5c2db3ca5a05872a5226513a51a43caa418ba4da38004c0a374cc6da35ae504a309b4fba2f8d69fa2dbafc3a21b6005a1f53875a1d58c88a1a8a934a17f2de4a11e6ab9a0bce599a0237f6b9ff5a5989ff036639fdfbe1a9fceb87e9f85a6b49f6624c79f4d6ada9f249dd29ed69b3e9eae7fef9e9a6caf9e7a96f59e3e7fc79e2f2ae89e0611689da6f3c69d952cbd9d8fc4c19d4af7c29d452bcc9d23f1969d09e0d29cec0a559ce5274e9cdb358b9cc79a979c6e48f09c39e7b09c28c2039c1475029bec53679b96da139b8c32349b8a75cc9b851cd09b3ba99b9b2d26229ab270019aacfc5699e2cf7599b9901b
  | 6, 13 => 0xb292f138b292871db28456e1b264ef53b230c141b2278d05b2117c60b1f3d490b1be531cb1b2ee5eb188d600b1841550b14ec0e5b12e09e5b0f8afcbb0f209ceb0ab80f7b0397de1aff5ccfdafb00836af68df96af662be6af3439aeaf31f091af18c23eaf07b6a3aef98204ae62b4deae511fbdadf79d6cadc99834adb86a30adb248a3ad1c6d51ac8fa91dac6e0978ac255094abc91955abc02b29ab927ca7ab8fcd42ab643628ab2ed134ab1167dcaaed163baa2e0b08a9fc6950a9f283b3a9ecf39ca99a88b2a93c01f5a8b66796a803d5f2a7f7abd2a7e08cb2a7d85e8ca7cd922da7c83a7ba77f28b1a71da247a71410d1a7000007a6dba818a6b235f1
  | 6, 14 => 0xbeaee51cbe9c7b0bbe96cf12be79174cbe1cfd2cbe1647b7bdf5765abdc46414bdbfcc80bd961d95bd8b39bcbd8a5df3bd7bbb92bd764ab3bd746323bd5abfd7bd58f54dbd53adfebc7cc6b4bc612462bb5c5d79bb00ecb8bae0d50abac8316bba86b5bbba691daeba4800e1ba03b14cb9f666ddb9bf4d07b8ccf3b1b84a3ffeb7d9a0d0b781a95bb777fd29b7725b7bb67a8840b60709fbb6017ec5b5dafeacb5cae217b5b1ec2db59c9b98b4dadc0db4d3b0fdb4927a90b47ce1e4b4767facb467a265b4466225b441e830b3e497bcb3dfcb22b3a4aeebb3a2f320b399a91db35b474cb33ac715b322de04b3078de9b2f00082b2df969db2d9644ab29308fc
  | 6, 15 => 0xcda5a28ecda56bc7cd5581c0cd3e92e2ccd37b70ccbf08bdccbc4fc5cca57638cc8fa5d9cc3b28b5cc2527f6cc18950fcb9a4bc7cb8884becb3dbe2bcb3d961fcb3c8aafcafc560dcac7a9bdca1c2af3c9ed45e0c99f9645c99a33eac96bbf53c92fd603c92ab910c898d120c84f6df9c7fcc984c7ca9cd8c7bb4aa5c7b36451c6f48217c6d5dd93c6bcaf40c6384eb4c600064cc5ecabfdc5395228c47c3676c460b438c38a1c5bc36d0657c34b045fc32b805fc2d0337ec2bc635cc299986fc288a821c271cf20c26e75aec2652badc22591eac1e650a6c1d4b4a3c0d59b27c0a6a3d1c01b2d0bbff79411bfd11adbbfa1fdd9bf15e36bbef208acbeb426d7
  | 6, 16 => 0xda148bf9d9ed5eb2d9c0268bd93f7bded8c08433d8a50eb1d8750118d85ab872d858a6dcd7e2a30fd7ca5fdad79b8113d77db6dcd7269901d6c80b49d6ae0f89d6ac9954d6a9bf97d6738e25d65fe863d61d8e6ad61221bdd5c0ea2ed5bb927cd5ba34b9d576cd18d576239bd572f9ded57280b2d556ef97d50a1364d4e613ddd4e111eed4d26c49d4b6dcb0d486cea4d3b6ba11d3a04d5dd39dc06ad36beef8d3508ae5d30ecdf4d30a1ecbd2f825b7d2e77768d2e0db7ad2d40f77d2c0acc5d23969edd232f8a6d20d0ab0d1de9718d193b5e7d18e7747d08a610bd0730c99d0386bbcd02a9b3cd013f2b5cffd1430cf23c354cebbdde9ce9ed5edce189fc0
  | 6, 17 => 0xe7f40839e7b7dfb7e70514eae6ec9396e6ebe697e65dd1ebe6103f74e5cf97d1e5c23275e5b83893e5827252e5030693e4a95a1de4871affe4656865e435547fe41ca1e1e4103d73e3e09fcfe3a5442ee39c3daee35cf5aae2cbb305e2b3d96fe27b6a00e202c54ae1c017f5e1bc99dae1aafba2e1a2c25de0c62526e0ba8f5ee0a34986e04a872de01ae506dffc6d86dffa863cdfd3fc4edf8b6435df36b69adef78aafdef0839bde7b1dddde066094ddfafd5fdde28092dd6fa598dd18aad9dcf9eb0fdceda546dcecda05dcd1545edca24469dbe97831dbe6fdb1dba75637db867817db515c65db10dd18db0fc552da71a606da2c9523da239ad4da151e22
  | 6, 18 => 0xf43c1b99f3e5f168f3c55aa0f38aeab3f37ce588f36db31bf341653af32d1fe5f2f54b87f2a9964ff29951b7f291412bf23c4207f217ca37f211f65df18ab180f124f906f0e368e0f09378dbf06ba186efe572b0efb5a6deef878d91ef315d48ef2857f8eeb7946fee09c171edea2bd3edd4a31eedb99b76ed8c200bed5b9574ed57d10decae0066eca24e0cec991230ec84fef0ec47cc66ec451d60ec21a3ebec075da5ebde462debbe667bebb7bc15eba1dab8eb90ea6aeb897596eb77d344eb6ccd76eaea55f7ea547c63ea44d615ea2ce969e9ec69ede9ae97a8e96f1c0ae969064ee94daab6e8f21ac1e8b182d2e87ea550e8505ed1e8438fd2e8244bd3
  | 6, 19 => 0xff89b87aff870de8ff52d293ff39a440fedf7f81feafda52fdbb9490fdac7df3fd8e730afd74e6a7fd4118e1fd3e7219fcc042acfcb9e16dfc74a777fc4a3ffffc2cbdc7fbfaaf3cfbe9fb57fbe22fadfbb42a75fb98de3cfb77962dfb5989f7fb2faa8afae4fdf2faa712fefa8f7870fa6cbcc8fa5bcc7afa1f45b9f9a8d446f92fe2b0f91e7b03f91caec3f8880436f8360871f80f6eadf7cab86af790367df78e61aff7456673f73e4144f73305d1f6cc2e9ef6c02032f60eaf83f603aa48f5f02185f5e96c10f5d0a2fef5bdf4d9f5706f09f5673d9cf4e35683f4ce0389f4b71c33f49bd009
  | 7, 0 => 0x18b9b32218ab0c9917f7c4d017f6334517d917ed17c4e74e17c1540016d6ef7a16849e031568abc81511212714d0852813fcf8381344dcd812ba7a7112a49be6123dccb81130180710e5719d10381215101876130f4321730e3ddf2e0e3729b90df7630e0dd00b7a0d68bb470d3c86b50d3a29250d2286620cf041f30cc2a0790c33af110a9a2e0e0a89ffb00a514ea80a2338b60921466b089344dd08822e42083e9018079a3032062260c705944d0f0567ecaf04fbbe0f04f667ef04ee346b04b7acf104958a0f040579be03c590ed03ba8b1f03a250de03090392029385fc0250574a020ab34901cda44e01ae73400140455e00cc62f900a5407c00352aeb
  | 7, 1 => 0x3086ddfd306a1fcd304ef99b3033b5573012a4f72f2d898b2f27c4da2e7adc7c2d51bdb92cd722012ccffc602cafd34f2ca630a72ca26dcb2c9d045f2c6628232c2e18562c07dfb32ba31bcc2b929a812b73aa482b5f4e662acd28b42a6238e22a4888e829605de0292d2cac285450cb283dd1f726f5d5a52686efc9262edfa5252af56625160730250ca84925084a652501f3f024d67a6324616aa324349659242801fc23d79c1323938af52342180122b07b8222af3c7122aef98622ad81822253daa8220aa0652204f54921fb98ce2159538d213f522f1fd502311e355da81d2bb5291d0bd9b11b72e91a1b04a8791a987be01a3d0cf519fc30e919107778
  | 7, 2 => 0x419e3b6b418b1a75414804d0412ef61b4129dbd7412064d34097f3e7407ad23340645cb33ec7a5aa3e51f3523e2b6a163dc481ee3d78b30f3d6dee8a3d3b11083d2967b93d0cca893cff10213cc3300e3c7cb3ee3c5a03943c4285ed3c07932d3b8fb4ae3b7592d33b7419263b42634e3b3748fe3afe52303a4b0a6739ef598b39a8e24b38084f44378aecd036d3393f3691043d367c16073630ac2e35cafff135230ddc34e0e0f334ca3c1f345f24ad34546a1f34311f7533ecff2b33b9e97f3387a5103308732532e9bff032ddb05532bffb4032b59e9832709336324367f83178ef1d312a586c3127b7293114a8f430fc5b9330cc167830917ee4308eb735
  | 7, 3 => 0x5588ceb1556ce2415549ffc45472ff41542237a65410a2e253dd725753bdf21d539acc0d53725a68533f9a9f530e537352b3627752aa725952a23f3251e9d4fe5176a22250c6227e508e6499507e30f250684bc05039929b4fd7e0d24fc50ef64faa9a7c4ef1d2ea4ee9cfaa4ee25a684ec8a5d24eaa13d34e8437c64db7816a4cb638f64bcd93aa4b57c6664b1d8fee4a819d574a77c03f4962669d49618de549592d4e487ba0cb47b1187f476a9c5f473051794730324846f312be46cbb1dc46637b44459f7b6245972e4c45881f9e456ebd22453bdfa0452d4e2244bcb20b446ca841445cfd9b4406d36a43d6c214437574924361447e42448c64421a6640
  | 7, 4 => 0x69da875b699571c56972781f68cbee9b67c202b967bab61e67ba8cf767aa7e8b66fae93366f7d17c668cf68366467a63663b838f65a0be52659fbbe9653f594864f5045c647dbc0564138c6a63bb97dd632e031062fbb36862ecfa2a62c6480b62c57de8628f42a76287f45a6235f7ab620cf5f061a0d872614d8407614ba05e6148c222605d774d5fc134215f81ac735f0c2edd5eb15bd05de85f745d899d495d17dacd5be6e2555bcfeda75b944e0a5b719aa55ac354615aa0b1305a8e725d5a53b4c65a45f7895a21705759d819a25957ac195948480c5943020458f5e1b058e28932583be0e9581f3b1257fd923b57d162cf5666cad455f77ee355cced1d
  | 7, 5 => 0x7db1419e7d9df27d7d9a8d127d33b5df7caa20837c5e3cbb7bfa46d37bac0ae07baad96b7b948c4a7b7bc0b97afdd6087ae4a4077967f08e7929b8e9788a667c786b1840779ea36776ae1e17765548d2763d05bb7631f954761137b4751ee1977451403e74349ffe742122b773bf584e731587a77304540b72e0ac5272d1768972b00a0c726799d37225d74b715ed5e27151dd38713036ec7099ceb2706a28d47037e4656fd08d8f6fbb84b66f4922f36f40ec786e8678806df095d96da002dc6cfde3586cfade616cd7a97c6cc0bcea6c77def66c7613506c75b8a76c6e9d9c6c5cf9416c367c336bb7d9ef6b6a8dd46b16476a6ab0d4ae6a6f94e469fa174e
  | 7, 6 => 0x97a5e6b59684802995ae0e1f959baac09596530e956f3f3295552ea0953079c494ac03789408c73493a40df69394a9a892c034ee9274f75a919be1909189ed91917a8e49914146d5910b9fe390c9060990b8d5e9907b4c5b9078ed188ff8c5c68e8bd9858e853fec8e582f7d8e1f30568e01b7738d9570f78d7fbf248d36f7c78c062ebe8bd6bc658b750c598b6345508b457ec18b2767598b1f34328987a60b89810c4c894b72e888d5f55288a6c13786f96cfb866aabea85f13fbb85c4bad085757f11847b967e8457beb8844ddd5d83a055fe832aeabf82fe925782a7888681c11138814c560f80c0ff2e80a566a48086ccfa7e9240707e7732c07df7bdbe
  | 7, 7 => 0xacd24b09acb5e131ac7ce752ac714efbab927ca7ab643628aa2f3cf5a9cc2e16a9ab1db6a916c3b2a8f12e09a8e47793a863200fa7ea8f00a7c0dacea761833ea71d10eaa71b8175a6fa8b67a6f7c949a63c8972a5b10dd8a5a4b668a56d0f4da52b1340a4e90765a418ba4da3ef6674a3e92315a3933c6aa38004c0a34183a0a2eabd56a2a39e80a28e3183a22aad33a0bf115ea0b63a23a040bc8d9ff5a5989f80fd8e9f6dd69c9ebd35459e38162b9e1db3529e1592759daedcb79d952cbd9d56f2c99d511b9f9cc79a979c79d0819c51f1ce9c27200d9b8d29699b8a75cc9b78a8689af6320b9af13b599acf3ecd9a3d2acf99ca7907998b3e85986f9636
  | 7, 8 => 0xc58935a8c4a94bc9c4335effc406f144c3dc1636c357c13dc328f539c328ce6dc323d1c5c2fadf5cc2887bd5c1e573dbc19c1e81c16e9b20c11280d8c104253fbf6de64abf37f421bdf27411bdc46414bda258a2bd0ded51bcf88b7ebc4e2508bbd9c03abb48ab1fbae570a2ba478b82b9e7005eb98cbdc5b974083bb9521accb90aa342b8f7ecd6b8c42722b87262dbb8614c40b85a2725b80cf6ebb7e4a98fb7bd0607b5cae217b5c523d7b58465f7b5000b69b47d44dcb4767facb474ddb6b44a0bb0b3e497bcb34f2922b2f56c25b27087acb24b16b9b1b5501bb0fb8ceaae218885ade548a6add226e4adcba1daadaa8fd5ad65ed55ad3a7fcfad211a3f
  | 7, 9 => 0xdb9de7d6db800338db71b87fdb53a211db3e6c64db1f9cc1db14a7f9da76c2d9da733c72d9ec177fd92520d6d90f5d3bd8bc3bfed8895e7cd813e0e6d80a8910d7ca5fdad7767ee9d7221608d70367f5d6db3336d6168a69d61221bdd5c220ccd5a261cad3aa1b22d398b8aad2dc12e9d28f9980d1e9be63d1700e36d11059c6d0245b7ecf61a3ebcf2a72ebcf214770cf1d97a7ce189fc0cdd223a0cda41de8cccb0285cc8fa5d9cc7709d7cc42d07ecc342d97cc231cf8cbde24f9cbddb754cb8884becb4473a0cb3dbe2bca7d32f1c9ee85acc9db4ee7c8f5e218c886fbbac82ad981c7dabe12c7cda8d5c7cb7863c77acc7bc766d1a2c730f0eec600064c
  | 7, 10 => 0xf315a581f30983a0f2eedfbaf2cd2f47f2905f2af23c4207f23743fbf233fbf9f1ef91bdf1da8f89f1a922a5f0d71c25f0619e8feef77d40edfd2574ed57d10ded51842eed3dd7f7ece4587feccbf35debbe500aebb7bc15eb5c8b9deaeeef9eea28c15be9a5ec47e93c0320e9306eb1e90e7425e872f7aae7b0e42be7af6194e6fab65ae6ec9396e666f252e5f1db91e5b86cffe3b87bd8e3630c99e347c2abe30c4f85e269e89ce264675ae2211ff3e1d6bd60e17f3be9e15305b6e0d06799e0904a3be086cfcbe04a872de0040b0ddff1c2f5df905aa3df793e45df48de5bdefce9f2de546924de13d225ddd5fee4dd147859dc5f0624dc5df6a7dbc91fa7
  | 7, 11 => 0xff6c283fff636637ff52d293ff39a440feeefbbafe17b37ffe053963fd9acb12fd6f3b8efd28d5c0fd1dcaecfcfce5f2fc970b16fc736476fbe9fb57fbaf3a8ffb39d4abfb0f8195fa9a03fffa0dd59ef9c9c480f941849bf8e25a5ef8e11f9bf795aff7f5fdf40cf582319ef57e9960f578a7cdf53e36f2f5269f2ff474e2d0f456b53af36265a2
  | 8, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eaed23dd2ab927ca7a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d459f7b623d78b30f328aca9e3012a4f72b929a811a9e14f319fc30e913fcf838040579be
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccc0c0ccccc0c000000000000000000000000000000003333333333333333cc000000cc000000cc000000cc0000032323232000000003232323200000000c000c000c000c000c000c000c000c0033003000330030003300000033000000c8c8c8c800000000c0c0c0c0000000033333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00c000c000c000c0032323232303030300000000000000000cccccccc00000000cccccccc000000032323232323232323030303030303030c0c0c0c000000000c0c0c0c0000000022222222000000002222222200000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300
  | 0, 2 => 0xc8c88888c8c88888c0c00000c0c000000333333003333330033333300333333ccc8ccc8cc00cc0000000000000000033303030333030303330303033303030c0000000c0000000c0000000c00000022222222222222222222222222222222cccccccccc00cc0000000000000000001010101333333330101010133333333
  | 0, 3 => 0xc0c0c0c0c000c000c0c0c0c0000000033003000330030003300300033003000c0c00000c0c00000c0c00000c0c000033003300330033003300330000000000c8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c33333333000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33303330330033003030303000000000
  | 0, 4 => 0xccc80000cc000000ccc80000cc0000033300000333000003330000033300000c0c0c000c0c0c000c0c0c000c0c0c0003330333033303330333033303330333cc00cc00cc00cc0000000000000000032223222300030003222322230003000ccc8c8c800000000ccc8c8c8000000033222222000000003322222200000000
  | 0, 5 => 0xccccc0c0ccccc0c0cccc0000cccc00033330000333300003030000030300000c0c0c0c0c000c000c0c0c0c0c000c0033003300330033003200320000000000c8c8c8c80000000000000000000000033003000330030003000300030003000c8c8c8c8c8c8c8c800000000000000032323232000000003200320000000000
  | 0, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0003333000033330000333300003333c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb0303030030303033030303003030303c8c80000c8c80000c8c80000c8c800033333232333332320000000000000000ccc8c8c8ccc8c8c800000000000000032003200000000003200320000000000
  | 0, 7 => 0xcccc0000cccc0000cc000000cc0000000330033003300333333333333333333cccccccccc00cc00cccccccccc00cc011111111111111111111111111111111888888888888888880808080808080830303030303030300000000000000000888888888888888888008800880088033333333000000003300330000000000
  | 0, 8 => 0xcccccccccc00cc00cccccccc0000000333333003333330033333300333333000000000000cc00cccccccccccccccccc0330033003300330033003300330033888888888800880000000000000000033333333000000003030303000000000c0c0c0c0c0c0c0c0c000c000c000c0033003300000000003300330000000000
  | 0, 9 => 0xcccccccccccccccccccc0000cccc00032323232303030303232323230303030c0c0c0c0c0c0c0c0c0c00000c0c00003333000033330000000000000000000000cc00cc00cc00cccc00cc00cc00cc033220000332200003322000033220000c8c8c8c8c8c8c8c8888888888888888a2222222222222220000000000000000
  | 0, 10 => 0xcc00cc00cc00cc00c000c000000000033000000330030003300000033003000cccccccc00000000cccc0000000000033333030333330303333303033333030ccccccccccccccccc8c8c8c8000000033333333303030303030303030303030ccc80000ccc80000ccc80000ccc800030033003300330033003300330033003
  | 0, 11 => 0xc0c0c0c0c0c0c0c00c0c0c0c0c0c0c0f3333333333333000000000000000000cc0000cccc0000cccc0000cccc0000cc0000000333333330000000033333333c0c0c0c0c0c0c0c0c0c0c0c0000000033003300330033003300000000000000c0c0c0c0c0c0c0c080808080808080832323232000000003222322200000000
  | 0, 12 => 0xcccc0000cc000000cccc0000cc0000033330033333300333333003333330033ccc8ccc8cc00cc00ccc8ccc8cc00cc033303030333030303300000033000000cc888888cc888888cc888888cc88888b33300003333000033330000000000000000cc000000cc000000cc000000cc032323232323232323200320032003200
  | 0, 13 => 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc1010101010101010101010101010101ccccc8c8cccc0000cccc0000cccc00003033030030330300303303003033030cccccccc0000000000000000ccccccce222222222222222222222220000000000cc00cccc00cc0000cc00cccc00cc033323332333233320000000000000000
  | 0, 14 => 0xc0c0c0c0c0c0c000c0c0c0c0c0c0c0033330000333300000000333300003333ccccccccccccccccc0c0c0c0c0c0c0c33323332330033003300330033003300cccccccccccccccccc00cc00cc00cc003030303333333330303030333333333c8c8c8c800000000cccccccc000000000330033333333330033003333333333
  | 0, 15 => 0x888888888800880088888888880088033003300330033003300000033000000cc00c800cc00c800cc00c800cc00c8033333333300030003333333300000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00000000333333333333333333333333cccccccc00000000cc000000000000032323232320032003232323232003200
  | 1, 0 => 0xc080c080c080c080c080c080c080c0803000300030003000300030003000300cccc0000cccc0000c8c80000000000032323232322232223232323232223222cccc0000cccc0000c8c80000c8c80003333303033333030303030303030303000cccc0000cccc0000cccc0000cccc001010101333333330303030333333333
  | 1, 1 => 0x40404040c0c0c0c040404040c0c0c0c0003333333300000000333333330000cc00cc00cc00cc00c800c800c800c8032323232000000003232222200000000c0c0c0c0c000c000c000c000c000c00330033003300330000330033003300330000cccc0000cccccccc0000cccc00000000000333333330033003333333333
  | 1, 2 => 0xccccc8c8cccc0000ccccc8c8cccc000323200000000000032320000000000000c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c3200320032003200320032003200320000000000cccccccccccccccc000000032323232222222223232323222222222ccccccccc000c000ccccccccc000c0022222222000000002200220000000000
  | 1, 3 => 0xc0c0c0c0ccc0ccc0c0c0c0c0ccc0ccf3000000330000003300000000000000c8c8c8c8c0c0c0c088888888000000033330000000033333333000000003333888888880000000000000000000000033333333303030303333333330303030c8c8c8c800000000c8c80000000000033303330333033300000000000000000
  | 1, 4 => 0xcc0ccc00cc0ccc00cccccc00cccccf3223222332232223322222233222222cccccccccccccccccccccccc0000000003300330033003300330033333333330c0c0c0cc0c0c0c00c0c0c0cc0c0c0c03300330033003300330033003300330888888888888888888880000888800033333333000000003000300000000000
  | 1, 5 => 0xc0c0c0c0ccccc0c0c0c0c0c0ccccc0c0003000300030003000300030003000388888888c8c8c8c888888888c8c8c8cb3003300330033003300333333003333c0c00c0cc0c00c0cc0c00c0cc0c00c0f3323232333232323332323233323232c8c8c8c8c8c8c8c8c8c80000c8c800033003300003300333300330000330033
  | 1, 6 => 0x88888888cccccccc88888888ccccccce22222220000222222222222000022228888888888888888cccccccccccccccc0033333000333330003333300033333c0c0c0c0c0c0c0c0c0c00000000000033333333000000003333330000000000ccc0c0c0ccc0c0c0c0c0c0c0c0c0c0c00000000303030300000000030303030
  | 1, 7 => 0x444444444444444444004400440044000000303000003030000333300003333c0c0c0c0c0c0c0c0c0c0c0c0808080832223222322232222222222222222222cccc0000cccccccccccc0000cccccccc0000000333300000000000033330000044404440444044404440444044404473330000330000003333000000000000
  | 1, 8 => 0xcccc0000cccc0000cccc0000cc0000022222222202020202222222220202020444444440000000044444444000000022222222222222223232323232323232c8c88888c8c88888c8c88888c8c888880330033003300330033000000330000cccc000000000000cccc0000000000000000000030303030000000003030303
  | 1, 9 => 0x4444444444004400444444444400440333300003333000033330000222200000000000000000000cccccccccc00cc033000000330000003333000033330000888888888888888888888888cccccccf300330033003300330333033303330388888888cccc888888888888cccc888b2223222322232223000300030003000
  | 1, 10 => 0xcccc00cccccc0000cccc00cccccc0003303000033030000330300003303000000000000cccccccc00000000cc00cc022222222222222220000000022222222c0c0ccccc0c0ccccc0c0ccccc0c0cccc0003030000030300000303000003030c8c8c8c8c8c8c8c8c8c8c8c88888888b3333333333300003333333333330000
  | 1, 11 => 0xcccccccccccc0000000000000000000222222222222000022222222222200000000000000cc00cc0000000000cc00cc0330033003300330333033303330333ccccccccccccccccc0c00000c0c000030303030303030303000000030000000cccc0000cccc00cccccc0000cccc00cf3330033333300333333000033330000
  | 1, 12 => 0xc8c8c888c8c8c888c8c8c888c8c8c8881010101010101010303030303030303cccccccccc00cc00cc00cc00cc00cc03222322232223222322232223222322288888888cccccccc888888888888888b2222222322222223222222232222222cccc0000cccc0000c0c00000000000033000000330000003000000030000000
  | 1, 13 => 0xcccccccccccccccccc00cc00000000003030303030303033333333333333333444444444444444444444444000000003030303030303030333033303330333cc88888888888888cc8888888888888a2222222222233332222222222223333444444440000000000000000000000022222222000000002222222222222222
  | 1, 14 => 0xcccc0000cccc0000cc000000cc000003333000033330000303000003030cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f3003333330033003300333333003300cccc0000cccc0000ccc00000ccc0000010101010101010133333333333333330000cccc0000cccc00cccccc00cccccf3332222333322223333222233332222
  | 1, 15 => 0xcc00cc00cc00cc00cc00cc00cc000002222222222222222232323232323232388888888000000008080808000000000101010100000000010101010000000000cc00cc00cc00cc00cc00cc000000022022202220222022202220222022202c8c8c8c8c8c8c8c8c8c8c8c8000000000330000003300000033000000330000
  | 2, 0 => 0xcc0ccc00cc0ccc00cc0ccc00cc0ccd1111111111111111010101010101010cc00cc00cc00cc00cc008800cc0088033300000333000003300000033000000c8c8c8c8c8c8c8c8cccccccccccccccf3333333333333333300000033000000cc000000cc00000000000000000000000000033000000330000003300000033
  | 2, 1 => 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc0003330000033300000333000003330c0c0c0c0c0c0c0c0c000c000000000002020202020202020202020202020202ccc0ccc0cc00cc00ccc0ccc0cc00cc0333333330303030333333333030303030c0c0c0c0c0c0c0c0c0c0c0c000000033333333333333333000300030003000
  | 2, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c000c0032323232000000002222222200000000c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000003030303030303030cccccc00cccccc000000000000000003232323232323232322232223222322288888888cccccccc00000000cccccccf0300000000000003030000000000000
  | 2, 3 => 0xc0c0c0c0c0c0c0c0c0ccc0ccc0ccc0cf3333333333333333333000000000000cccc0044cccc0044cccc0044cccc00473303330333033303300330033003300c8c8c8c8ccccccccc8c8c8c8cccccccf3333333000000003232323200000000cc00cc00cc00cc00cc00c000cc00c0033222222332222220000000000000000
  | 2, 4 => 0x88888888cc88cc8888888888cc88cc8b32233223322332233223322332233228888888888888888cccc8888cccc888b3000000000000003300000000000000040404040404040400000000000000003030303000000000303030300000000cccccccc00000000cccccccc0000cccc3030303030303030303030333333333
  | 2, 5 => 0xcccccccc0000cccccccccccf3333333330000003333333300000000cccccccc00000000cccccccc0c0c0c0c0111111001111110011111100111111cc88c888cc88c888cc88c888cc88c8883030303030303030300030003000300cccc0c0ccccc0c0ccccc0c0ccccc0c0c3030000030300000303000003030000
  | 2, 6 => 0xcccccccccc88cc8800000000000000033330003333300033333000333330003cccccccc00000000cccc8888000000033003300330033003333333333333333ccc0ccc0cc00cc00cc00cc00cc00cc033303300333033003330330033303300ccc8ccc8ccc8ccc8ccc8ccc8ccc8cccb1313131303030303131313130303030
  | 2, 7 => 0xc0c0c0c0c0c0c0c00000000000000011111111111111111111000011110000c0c0c0c00000c0c0c0c0c0c00000c0c111111111111111100000000000000000000cccc0000cccc0000cccccccccccf300330033003300330033002200220088c888c888c888c888c888c888c888cb0303030302030203030303030203020
  | 2, 8 => 0xcccc00000c0c0000cccc00000c0c00033330000333300003300000000000000cccccccc00000000ccccc0c00000000333300003333000033333333333333330000000000000000cccc0000cccc00022222222222222223322332233223322cc888888cc888888888888888888888b3333333333333330303030303030303
  | 2, 9 => 0xcccc0000cccc0000cccc0000c0c000000003333333333330000333333333333cccc0000cc000000cc000000cc0000033333333333333333030303000000000cc00cc00cc00cc00cc00cc00c000c00333333333333333300000000003300330c0c0c0c0c0c0c0c0c0c00000c0c00033003300300030003300330030003000
  | 2, 10 => 0x88888888888888888800000088000000033003300330033000000000000000000000000cc00cc0000000000cc00cc033333333000000003330333000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c00003333323200000000333332320000000000000000c8c8c8c800000000c8c8c8cb2223222322232220000000000000000
  | 2, 11 => 0xcc00cc00cc00cf3333333010101013333333301010101cc888888cc888888cc000000cc000003333000033330000333300333333003300000000cccccccc0c0c0c0ccccccccc0000000000000000303030303030303cccccccc00000000c0c00000000000033333333333333333232323232323232
  | 2, 12 => 0xcccc000000000000cccc000000033300000333000003030000030300000ccccc000ccccc000cccc0000cccc00000330030003300300033003000330030888888888c8c8c8c888888888c8c8c8f2323232222222223030303000000000cccccccc00000000cccccccc00cc00cf3323332000000003332333200000000
  | 2, 13 => 0xc0c0c0c0c0c0c0c0c0c0c0c0ccccccce2222222333333330000000000000000ccccc000ccccc000ccccc000ccccc00333333333333000033333333000000000000cccc0000cccccccccccccccccccf03030302020202030303030202020200c0c0c0c0c000c000c0c0c0c0c000c033333333000033333333333300003333
  | 2, 14 => 0xcccccccccccccc00cccccccccccccc033333030000000003333303000000000c8c8c8c8c8c80000c8c8c8c8c8c800033003300330030003300330033003000cccccccccccccccc00000000cccccccc000000033333333000000000000000000c000c000c000c000c000c000c000c33333333333300003333000033330000
  | 2, 15 => 0xc888c88800000000c888c888000000030003000300030000000000000000000cccccc00cc00cc00cccccc00cc00cc011111111101010101111111110101010cccccc00cccccc00cc00cc00cc00cc000330033003300330033333300333333008888880088888800888888008888880003333000033000000333300003300
  | 3, 0 => 0xc8c8c8c8c8c8c8c8c8c88888c8c8888b3333300333333003333000033330000888888888888888800008888000088880000000000033330000000000003333cc008800cc008800cc008800cc008803333333300330033333333330033003388888888888888888888cccc8888cccf3333333222222223333333322222222
  | 3, 1 => 0xcccc00cccccc0000cccc00cccccf33333333300000033333333330000000000cc880000cc880000cc880000cc8a2222222000000003333333333333333cccc0000ccc00000cccc0000ccc000022222222222222220202020202020202cc888888cc000000cc888888cc0000022222222000000003333333300000000
  | 3, 2 => 0xcccc0000ccce222222200220022222222220022002288888888cccccccccccccccccccccccf3303030333030300000000000000000cccccccccccccccc888888888888888b2323232323222223232323232322222080808080808080800000000000000000330033003300330030003000300030
  | 3, 3 => 0x888888888888888888cc88cc88cc88cf23232322222222200000000000000000044cccc0044cccc0044cccc0044cccf3333232333332323333323233333232c0c0c0c0c0c0c0c0c0c08080c0c0808330033003300330022002200220022008888888888888888008800880088008a2220202222202022222020222220202
  | 3, 4 => 0xcc00cccccc00cccccc00cccccc00cccf3333333333333330033003300330033888888888800000088888888880000000000303000003030000030300000303cccc00c0cccc00c0cccc00c0cccc00c333300003333303033330000333330300c0c0c0c0c0c0c0c0c0ccccc0c0ccccf2322222323222220000000000000000
  | 3, 5 => 0xcc000000cc00cc00cc000000cc00cc033330000332200003333000033220000c888c88888888888c888c888888888881010101111111110101010111111111cc00cc00cc00cc00cc00cc00cccccccf3333030333300003333000033330000ccccccccccc0ccc000000000000000033333333303030300000000000000000
  | 3, 6 => 0x8888c8c88888c8c88888c8c88888c8cb232222200000000323222220000000000000000cccccccc00000000c0c0c0c333333330000000033333333333333330000000000000000cccccccc000000000000000000000003300330033003300040444440404444404044444040444443030000030300003333000033330000
  | 3, 7 => 0xcccc0000cccc0000cccc0c0ccccc0c0f23222222222222232322222222222220000cccc0000cccc0c0ccccc0c0ccccd1111111111100001111111111110000c0c0c0c0ccccccccc0c0c0c0ccccccce2222222020202022222222202020202cccccccccccccccc0000cccc0000cccc0003333000033330000000000000000
  | 3, 8 => 0x8888888888888888cccccccc8888888b3003300330033003000000030000000c4c4c4c4c4c4c4c4c0c0c0c0c0c0c0c33330000333300003000000030000000cccccccc00000000cc88cc880000000333033300000000033303330000000000000cccc0000cccc0000cccc000000033322222333222223332222233322222
  | 3, 9 => 0xc8c8c8c888888888888888888888888b3330000333300003333000033333333c8c88888c0c00000c8c88888c0c000000000000333333330000000033330000c0c08080c0c08080c0c08080c0c080801010101010101011111111111111111c8c88888c8c88888888888888888888b3000000333300003300000033330000
  | 3, 10 => 0x888888880000000088880000000000033300000330000003330000033000000ccccccccccccc0c00000000000000003333000033330000332200003322000000cc00cc0000000000cc00cc000000030303333303033330000333300003333ccccccccc8c8c8c8ccccccccc8c8c8cb0303030303030303030300030303000
  | 3, 11 => 0xc0c0c0c0c0c0c0c0c080c080c080c0833303330333033303030303030303030c0c0c0c0c0c0c0c0c0c0ccccc0c0cccf0303030303330333030303030333033000000000000000000000000cccccccf30033003333333333003300333333338888888888cc88cc8888888888cc88cf3333333303030303333333300000000
  | 3, 12 => 0xccccccccccccccccccccccccc0c0c0c23232323232323232323232323232323cccccccccccccccccc88cc88cc88cc8b3333333222222222222222222222222ccccccccccccccccccccc0c0ccccc0c22332233223322332233223322332233000000000000000044444444444444473003303330033033300330333003303
  | 3, 13 => 0xcccccccccc88cc88cccccccccc88cc8b3333333333322223333333333332222c0c0c0c00000000000000000000000033333333333333333333222233332222cc88cc88cc88cc8800000000000000033330000222200003333000022220000cccccccccccccccccccccccc8888888b3333333333333333333330033333300
  | 3, 14 => 0xcccc00000000000000000000000000033333333333333333330333033303330000044440000444400004444000044473330000333300002222000022220000cccccccc8888888800000000000000033333330333333303333333033333330c0c0c0c0c0c00000c0c0c0c0c0c000033332222333322222222222222222222
  | 3, 15 => 0xcc88cc88cc88cc88888888888888888b3333322333333223333332233333322cc00cc0088008800cc00cc00880088000110011001100110011001100110011cc00cc00cc000000cc00cc00cc0000033333030303030303333303030303030000000004444444400000000444444473333333333033303333333333303330
  | 4, 0 => 0xc000c00000000000c000c000000000033332222222222223333222222222222cccccccccccccccccccccccccc00cc033333333303000003333333330300000cccc8888cccc888800000000000000033003300000000000000000000000000cccc888800000000cccc8888000000033333030333300003333303033330000
  | 4, 1 => 0xcccccccc0000000088888888000000033223322000000003322332200000000ccccccccccccc0c0ccccccccccccc0c33333333333333333333333333330000cc88cc8888888888cc88cc888888888b0300000303000000000000000000000cccccc00cccc0000cccccc00cccc00033303330303030303330333030303030
  | 4, 2 => 0x33333300000000003333330000000000cccc0000c0c00000cccc0000c0c000022223333222233332222333322223333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x20014190450000141f0280040001e0101d0010000241c06c1a4014190600a0014000340805c0740000400c160010000240400c1540341404c12045400014030400040000d0240f0390000140400c0040000d0080c0010000080b028004000090200101d00001805010034
  | 4, 0, 1 => 0x200142d0010000242c0642b40000d0242a0a500d0141908c0e5000090a01908d0000241e00400400027010030010000980400c0040000501025001000014040900040340900c2303940001404064114000050880b0010000840500c004000050040300100001404064154
  | 4, 0, 2 => 0x340500c314000050102d001000024040a8004000090c019055000008040640040002f02001001000034080b80e4
  | 5, 0, 0 => 0x9020040640050141902c0a0002360000d0142d0481150f40d050130480060000d0142d0f00050000d014030002950000d0202e0ec3a5000090e0190e4235000090e0120dc23500006020040643650000d0bc080300050000d00835064005000060240806410500009020340480050000d020330643250000602408010035
  | 5, 0, 1 => 0x47014190481a5000000140400c00400046014040640050004503405064125000050101911000500009100190444350000d014350b40050000d024350a8005000091080f0483a500009020010dc005000090e0410482350000d0241903c295034050641804800600009100190f0115000080fc040640050003e02438064125
  | 5, 0, 2 => 0xd00819000485000090200414800500051020040640050000d024500480050004f020040644c5034091380300023600008010190d80050000d0204d1304850000d0244b06412500009020190400050004a020040640050000d0141902811500009100350641150000d014031240050000907019068485000090200400c005
  | 5, 0, 3 => 0xd15819048005000550204d0484c50000d0141904811500009070120dc1a5000090101903c00500008064100d80050000d1500805c00500006034050d4035000091380b11000500008010030d8005034140141904811600009020530642b5000090200304000500009064011100050000d020050643150000d0141f048005
  | 5, 0, 4 => 0x24080641802800600056064121700050000d008120dc0050000506412170115000090204e108005000090705b0481a500009168190481a500009100190444850000d0240308c2950000d02408030075000090201b10800500009020041640050000602005010195000090205810400500009064570481a50000d0142d000485
  | 5, 0, 5 => 0x660101911000500009194300640050000d190030480050000d18c050b400500062020040640050000602408064015000080101918400503405064130481160000d024600642350000d0143500c0050000d024080485f50000d0244108c4850003d08005064005000090e0190282350000d014190485e50000d17419048005
  | 5, 0, 6 => 0x380fc19048235000080140400c005000090e0190482350340513819000236000090201f02800500009020190486b50000d0240f0ec3a50000d0641205811500009070191a81a5000050d40317000500009100120dc11500009064121a4005000090200406468500006024081380b500067100190481150000801404064005
  | 5, 0, 7 => 0xd0084d0480050000d0d403058005000061c409020195000090204e02c00500009064121c01150000d0204e0b8005000050101900c005000090106f11000503409020030000e600008014190400050000d014031b80050006d020040640050003d014040640050000d024410e42350000d020121b00050000901003000235
  | 5, 0, 8 => 0x8064010d80050000d0147704800500047014190280050000d02019048765000050d40400c00500009020041d43a500008010190580050000d0141908c295000090200100c005000091d004064005000090200406415500009070190281a5000091cc04064235000090204e1c8005000090840806400500038064120d8235
  | 5, 0, 9 => 0x91f80406400500054020040740050000902004064115000091f40406400500009020580640050007c01419048005000091ec0400c005000091002d048115000090202202c005000081380b0d80050007a0241c064125000091e4190482350000d008190280050000d078350740050000d014780640050000603402064125
  | 5, 0, 10 => 0x910019028115000550781904800500008010850640050000d014840b40050000d020830642950000d0240820829500066020040640050000d0142d028005000450244006412500009010371100050000d06412204005000090201920000500006034050b412500009070190481a50000d014191fc1150007102408064005
  | 5, 0, 11 => 0xd0148b04800500009020041bc00500038014190482350000d024190488a500002064121700050000502c030280050000d2240806412500009064122202350001c064120d81a503408014190000e60000902028064005000090200421c0050000902004218005000620205b0481a500005010190002350000d00819048005
  | 5, 0, 12 => 0x910140b048005000091940400c0050000602408010375000050b412170005000090140400c005000090e019240235000080141900400500009100190481150000d014190f0115000090200b23c0050000d0140c00c00500008064122380050000d0248d0642950000902004090005000090208c1340050000d0142d048005
  | 5, 0, 13 => 0x97020960640050000d02408254125000090780406400500040064120d81150000d0249406468500093024080641250000d0202e0e8485000090200406c0050000d0244e03c0050000d0149200c0050000d014350641150002102005064005000080144e02c005000080108306400500009020042080050000d01419044435
  | 5, 0, 14 => 0x9a024080040050000d020190b8295034090201908c0e600009020990640050001c014190481a5000090208c06400500062070190481a5000090108d06400500009020040dc0050000d0240326048500006024040644450000d0b41205800500067020040640050000d0784d0480050000902004094005000051e419048235
  | 5, 0, 15 => 0x901019110005000090e035064235000090200b274005000550201904807500008010370d800500009020370400050000d014350900050000d014190444850002f02004064005000551f8190484c5000090200416c005000081082e0483a50009c020190480050000902004104005000090e0190f023500009070190689b5
  | 5, 1, 0 => 0xd0204d2844c500009064a00482350000d18c050641150000d0141227c0050000d014120dc115000400141904811500009010031100050000d0144e00c0050000d024081d40e50000d0080b0480050000d0201d01c48500065014040640050000d008191240050001c278190481a500005010940640050000d0140400c005
  | 5, 1, 1 => 0xd0142d1fc0050000902004134005000090780b02800500009064122901a50000d0983500c00500004064440d80050000d024080643150000d01435094005000090200406432500009020040b40050000d01422064005000090201228c005000090200b0000e500008010190b800500009064101100050000d02412288005
  | 5, 1, 2 => 0x92a019048005000050100304800500006024080101950000907004064005000090102c0640050000d0641229c0050000d298020640050000d0241e0300050002702004064005000090e01908c48500009100191fc11500009070190f01a5000a50240806c1a500009020010003a50000d008750483a50002602004064005
  | 5, 1, 3 => 0xd020ab04800500008014040dc0050002f0200b0280050000d008190f000500009070350641a50000d0240f0e84850000d2a80500c0050000d020a90644c50005402408004005
  | 6, 0, 0 => 0x3408014190480001dc0003408064122d00060000d024080dc6e00180003409020b30480060000902004064100018002c809020190480060000d0709e0641200180002408108120003a60000d020052c41200180003462020190480060000902019028b000180003409020af0480060000d02403048ae0018000180d0141900c12600009020192b45c001800034092b019048006
  | 6, 0, 1 => 0x6024080101900180003409020192e40060000d2e00806412001800034050d4940640060000d0fc190480008d80002408064b71700060000d02408064121a1800034090d4191100060000d020192d836001800268090200b048006000b50180d020190d9800024190f0441700060000d020050641200180003409078190004860000d19819048440018000340506403028006
  | 6, 0, 2 => 0x90200b048c0001800024082bc121700060000d02408064bf0018002d40d024080640060000d020190b83c001800034670201900048600008064121845c001800024080645c0002960000d02019048be00180026809020121c80060000d024082f41200180002408010190dc00600009154080640012180003409020192f0006000bb02019048ba0018000180d02408064a16
  | 6, 0, 3 => 0xd024730640a08d8090201902c0a0002370000d024080b4120458000340930c191100060000d02419048c20018000180d02019048166000090201910800121800034190f0440d80060000d3041e064120018000180d024191104860000d024080b43c00180003408014040640060000d13c1e0641200183d03414014190480070000d0240800c000a58001880806412170006
  | 6, 0, 4 => 0xd0247e13412001800024080301900400600097024080101900180003409020191240060000d024081d40a0e9800034080640a058006000090d4191105c001800034090204d0f00060000d0241931844001800020050641217000600000024080101900140003408064b70d800600066064121105c00180002408064c51700060000d024080648f0018000180d02408310196
  | 6, 0, 5 => 0xd330080641200180029409070190481a60000d098080643c0018000f40d014190480060000d024082a419001800034090201932c0060000d024ca0641200180d02408064180480070000d02419048a40018000347b098030480060000d02408064c900180003409020193200060000d31c0806412001800034080643600029600006024080e019049800034090d403110006
  | 6, 0, 6 => 0x9020371700012180003409020350b4006000d03040804837001800034090205b0004860000d0201931436001800034080144e0640060000d0240810400121800034090e0190482360000d02408064cf001800034ce020190480060000d020350642e0018003340d024080641260000902035010370018002d4090201917000600009020380640a0018002440d01419048006
  | 6, 0, 7 => 0xd0bc08064001218000240802c0a0003a60000d0141900c1200180002408064123540060000902019170d4001800020192dc361700060004602408010190018001140d024080641260000d020d3048d200180003435064440d800600009020040644400180029409020190281a60000d024081d43b0e98002680802c120d80060000d024080d4190c980003409020d1064006
  | 6, 0, 8 => 0xd024191b84400180003408064db0484c60000d0209e0641200180002408064491700060000d02005368120018000f4091001900048600000024080100300140003409070190f00060000d024020641200180003409020351340060000d364080641200180003409020600640060000d3601904844001800034d7020190480060000d35808048370018000180d0247b00c126
  | 6, 0, 9 => 0xd02019380120018000342602035064006000c1020190480037d8000f4050641217000600009020191fc5c0018002d40d020190d800600006034091f819049800034091ec0302800600006034540201d04980003409020031240060000d02005064de00180002408064c91700060000910019048dd00180003409078120dc0060000d02419048dc00180011c09020190481a6
  | 6, 0, 10 => 0xd020191243600180003409394190482360000d024083903700180003467020120dc0060000d02408064e3001800150090200b0280060000d024083881900180000008010190d80050000d0201938412001800034091f819028006000091540804837001800034540201d0280060000d024080640a04580003409020190040060000d020370d8001218000000902019040005
  | 6, 0, 11 => 0xd024080e4370018000340918c080dc0060000d3ac080141900180002408108120dc00600006034660201904980003409020193a8006000090201902cc60018000340902019000e960000603409020193a1800034090200c0003a60000603409048371118000141900c121700060000d0240839c1900180003409020193980060000d020050f037001800034091cc19048236
  | 6, 0, 12 => 0xd02019048f1001800034f01280806400600009020ef06412069800034050d4030480060000d024081380b0018000180d024080d4196000ee034090207504980003409020750483a60000d020190481600180003409070350640060000d020191fc3600180003409020193b40060007a294090201904980003409020123b000600006024080643c171800034730fc19048236
  | 6, 0, 13 => 0xd3d40504837001800034093d01904800600009020380641200183d03405064130480070000d0202e048000e9800034f3020190480060000d024050b41200180002408010960640060000d0240807c12001800034090201905c0060000d198080640a0018003c80d024080640060000d0141903c1200180002408010190002960000d0240a0dc4400180003409020c4064006
  | 6, 0, 14 => 0x91cc190485c08d800024350101911000600006034080643c0d980d024c1020190002970000d024083e8370018000180d01419048236000a502408064120698000200501019048006000080e03f0641200180003409020f9064006000090201938c5c00180003466064123e00060000d150090200c00180003408064123dc0060000d02019048f600180002408064a1170006
  | 6, 0, 15 => 0x902019108fd00180001809020350645c60000d014190280008d800024081d4121703a600008064120585c0018000f467100190480060000d02408064fc0018000180d02408064c660000d02419048fb001800024191105c0004860000d0240810439001800340c1064121100060000d1f8190480013180003408014350dc0060000603409020c3065800034090201b0001a6
  | 6, 1, 0 => 0xd02505064120018000340841019048006000000340506412045400034091f4190480060000d02019284360018002d40603408014196001030180d0240806580003408408190490160003d0244004837001800034091ec0304800600006034090203500d80003405064124000060000d024ff064120018000342f020120dc0060000d02408064fe001800034aa02005064006
  | 6, 1, 1 => 0xd0250b00c1200180042809020190280060000d064440d80012180003409020124240060000d02408420120e9800034090202d0004860000d0241904907001800034091f8190480060000d0203f0643c00180003473064120d82360000d150080741200180003409020190481160000d13c08064a1131800034080642e0004860000d02408065060018000f40d06412058006
  | 6, 1, 2 => 0xd02408448190018000341900c120580060000d024080651100180003454021100480060000d150080490f00180003408064124380060000d024e40644400180003467064121100060000d0240813400121800034090210d0480060000d02082074120018000180d02035064366000091541904844001800034081d4120d83a60000d0240304800261800034090dd0c110006
  | 6, 1, 3 => 0xd02463064440018000340902117048006000091ec030485c00180002419108121100060000d3d0190483600180002038064120d80060000d02408065160018000240802c0a0dc0060000d024120dc4400180003446014190f00060000930408010190018000180d024080646e60004f02408010190018004540d024084501260000d014190f0440018000340506412001136
  | 6, 1, 4 => 0xd02519064120018000247e064121700060000d024080649d00180003409070190481a6000540201d0485c0018000240806412170116000a502019048360698000247302004064006000f0024080101900180d05005064120002370000d021020641213180003409020190011860000d098080640012180003466020190480060000d02005064b70018000340906439110006
  | 6, 1, 5 => 0xd02408049200018000f409064121c000600009020194445c00180003408014193140060000d0241c064001218000347b00c120d80060000d0240847c1200180011c0d014190480060000947808064120698000351d020190480060000d0640f3801200180003409470030480060000d0240846c1900180002408468190480060000d0203f0d4190018000340801419000296
  | 6, 1, 6 => 0xd118050d4190018004280902012488006034c10141900c12001c0003409020c306400600009048371105c001800034090200c0dc00600121024080641200180d0241900c0a0002370000d024081a837001800034050d4191100060000d0245b04844001800268080140b0480060000d024410484400180003405064120002360000d014190480004580003409020190485e6
  | 6, 1, 7 => 0x94980801019001800034091d40f0483a600000034050d4030014000342f06412110006000060352502408065800024080d419170006034054901900c12001c000347e064120d800600009100190481a08d800034090201900123600066020190485c0018000344f020190f04c60000d07819074120018000180d024080283760000d020190483604580002005064b7170006
  | 6, 1, 8 => 0x8064420b8120018004b409020190480060000d0202e0483700180003409020194b00060000d0252b020190018000240846c19170006000b5034080141900180040c0d024080640060000d0240806407121800034670202d0480060000d024080492a001800024081e4190480060000d4a40804928001800034090203500c0060000d02408065270018000344f1f8190484c6
  | 6, 1, 9 => 0xd020350643600180002408064124bc0060000d0240816c6a001800020190f03617000600005064121700008d800000080140406400500006024080645c121800018d0304080641260012e0240806412001800034120dc440d80060000d128080d419001800034140201d04800600006024080d4040658000340801437000486034140200502c12001c00024550204d048006
  | 6, 1, 10 => 0x90201949c5c0018000180d0241e0641260000d024080646e0018000241902c0a1100060000d020050647f001800034094cc190480060000d4c80506412001800034d8020190480060000d02531250190018000344f020190480760000d13c080d419131800340c10201902800600009020193185c00180003409021300640060000d02005064490018000240830c19170006
  | 6, 1, 11 => 0x90205301019001800034090781902800600006034080643612180003409020190493760000d0241903c3c00180003536020190480060000d024080d45200180003408074120000760000d144080d41900180003426020120dc0060000d02408064000398000351e020190484c6000090203500c5c0018004d409020190480060000d02408248370018004d00603405064126
  | 6, 1, 12 => 0x603408014190f180003409020370013c60000d020190493b00180002035064361700060000d0253a0641200180003408064c60d80060000603409020e40658000180d19c080641260000d024194e444001800034f00203306400600000024380641208d4000340830c190d80060000d024084e0120018000180915408064126034090204e0640008dc000180d024080dd0c6
  | 6, 1, 13 => 0x9020191b85c00180003409030191100060000d024191a84400180003409020125013f60000d0bc081341200180003467020190280060000603409020190e58000180d02463020196000060240806442049800034080d4030d80060000603409020120dd80003409070120dc0060000d024080653e001800034090213d04800600009154080640a0018000f4091002d048006
  | 6, 1, 14 => 0xd02005064a100180003525024080640060000d02146064120018005140902019048006001440354302019049800024080644202800600006034095080806580003409100190481160000d0240800c6e00180003409064570480060000d0203f064001218000f40902004064006034140212406412001c000180d024190284460000d02083064120018000340902019504006
  | 6, 1, 15 => 0xd18c0801437001800024080101900c0060000d0242d0484400180003405064440004860000d0254b0641200180003409020190494a60000d0642e0484400180003409020125240060000d5200506412001800034730141904823600000024080640100140003547020120dc0060003d034050647f00180003408014e2064006000093944006412001800034090d41903c006
  | 6, 2, 0 => 0x9020191083b00180001809020120dc5c6000090205b04800069800034090203b0dc0060000d064120580008d8000180d020050d419600006034090205b049800034080646e0d80060000d020051d4120e9800034090705b0480060000d1180506400121800024080d4040640060000d00819048000e98000180d024081041260000d02408530120e98000340916819048006
  | 6, 2, 1 => 0x90200a0dc5c001800024080d419544006000550201904800131800034090205b0280060000d02408064005418000180d0bc0806412600000024081380b0014000340502c030480060000d024081040a0018000354f020190480060000d0244d0484400180034008064125380060000d0214d06412001800340c1020190480060000d024080d4590018000240806412220006
  | 6, 2, 2 => 0xa5020050641206980003426064121100060013403405064120018000342f020190280060000d0241e0641200180003405064125540060000d02492064440018000350b014190480060000955008064120018000340902153048006000090e0190480008d8000203801419048006000060f40910019049800034d60201904800600152024080d41900180029462020190481a6
  | 6, 2, 3 => 0xa5024080641a26d8000344f02019130486000091540806412001800034090201908c2960000d188080643c0018000355c0201904800600009020190495b00180003409020125683a60000d020190f06100180002408065590480060000603408048370d980003409021580642960000d0200506557001800034084f4120d80060003d024400640a0018000340506412001566
  | 6, 2, 4 => 0x9a0240802c3c001800018090201902c0a600006034090641211180003409020770480060015e024080d419001800034660643c1100060000d024085741900180011c09020190280060000d02419110004f18000347b014030480060000d024083901900180003467020190480060000d024081d4490e980003408028370d8006000090203501003001800034090204e1d4006
  | 6, 2, 5 => 0x9580080d419001800034090641257c23600009020040641d001800034080fc120dc00600009078190485c001800014190485c5540060000d1f80506412001800024080d4190400060000d02005064120458000340903c120003a60000d024630201900180002408064420480060000d0248d0641200180003409020120dc0060000902038064900018000340902019130296
  | 6, 2, 6 => 0xd014120dc4400180003409020040dc00600009020040646e00180002408100040640060000d188080d419001800034f5014190480060000d0240806563001800034090201958800600009020374305c001800034080d4191840060000806436170001218000340950808064006000080d4040643600180058409020190480060000d0203f064390018000340902078064006
  | 6, 2, 7 => 0x6034090200c06580003408065660480060007c024080641200180003409020410480060000d024190ec440018000344618c050640060000603409020191a9800020050643c1700060000d0241c0646a00180003408014190011860000d118050483700180003565020190480060000d18c0506444001800034090641259000600009020e40645c00180019c0806412170006
  | 6, 2, 8 => 0xd0bc08064120018005a0080641259c0060000d0241903c0012180003409020350646860000d0203f1041200180002408064391700060000918c080645c001800340c1020193780060009a024080d40b00180002408048371700060000d024ef0641208d80003408014350640060000d0781904836001800034090205b0480060000d198350644400180001809064121105c6
  | 6, 2, 9 => 0x4f154080641213180003408390190d80060000d128080483700180003409020355a8006034090200b0003a121c000180d020190b81260000d024080496900180003408190190480060003d034050641204580003409020191fc11600055020190483600180000009070190481a50003d0244006412001800034080dd0c0d80060003d034050643c0018000241902844170006
  | 6, 2, 10 => 0xd020190e43600180003463020190d80060000d020190b80a00180002019108120d80060000d02408064005b980003408048370d80060000d5b4050641200180003408014c30640060000d02408138370018000180d0641211036600006034090202d049800034094081904823600006034080141912180003463128080640060016c30408064120018005ac0d13c08064126
  | 6, 2, 11 => 0x15e024080646e0018005c0c10201904800600008014350645c001800024730e019048236000090205b0485c001800034541f8190480060000d024080b40a0018000344f020120dc4c600006034090204d049800268090200b31800600009020410485c00180003405064030f00060000d024085bc1200180003408014193180060000d02419430440018000340905003048006
  | 6, 2, 12 => 0xd024083783700180003408014194b00060000d024190484400180003409021750640060000d02574064120018000180d024082481960000902019049735c9800034090204d0280060000d01419048610018000bc080641217000600008014790641200180003405064125c40060000d0243500c0008d800034080143500c0060000d024082102d00180003419028440d8006
  | 6, 2, 13 => 0x9020040640008d8000340816c120d800600009020190287200180003408104120d80060000d098080640a00180002408560040640060000d02019049780018004b808014190480060000d0fc19048440018000000d008190480050000d020190b83b0018005dc0d014190480060000d01494064120018000f40d0143506400600176024080640a0018000180d09808064126
  | 6, 2, 14 => 0x90200406400131800034080643c05800600009070190480006980003408014191b800600006034090701904980003409064125e80060000d024040644400180003408014195e40060000d01435064030018000180d024080653c60000d0240806539001800034091f8192840060000d024730643c08d800034090d46f1100060000902019170005b9800020120dc36170006
  | 6, 2, 15 => 0xd188080640012180d024080640b0002970000d0204d0480013180003405064120017e600009020380643c0018000340806461000486000090200b00c0a001800024191080f0480060000d5f4050641200180003409020195f00060000d0240f048370018000357b014190480060000d0241c0640a00180002419048441700060003d100190483600180003409020750f03a6
  | 6, 3, 0 => 0xd024080b412001800034090208b0480060000d19819110001218000180d18c080141960000d0141904824001800034091cc350642360000603408014120dd80003409020196040060000d020190b8120018000000d0142d0480050000902004048370018000344a06412110006000a5024080643c06980060009020040640060000d024085fc19001800024080e019048236
  | 6, 3, 1 => 0xd024080d4750e9800034080d4190580060000d0240861c4d00180003586014190480060000d020190d9850018000342f0201d048006000080640b0283600180003419048440d80060000d02005065410018000180d024080643b60000d0244e0644400180030408064126100060009a0240802c0012180003409020190483260000d0252660c190018006080d01419048006
  | 6, 3, 2 => 0x24400641204540003408064126340060018c0180d02408065800034090200c00c0060000d62c080641200180001809020190285c60000d0247b00c3c001800034090204d0480060000d024080dd8a0018002940902004064006000090200c0645c001800024080646a1700060000d02589020190018000344f064121104c6000060358802408065800034080140a0dc006
  | 6, 3, 3 => 0xd024190499000180002408010300640060000d020190498f0018000340500c120003a6000080642e0485c00180029409020350641a60018e3040806412001800020050d4040640060000d098080641200180003409020920640060000d0247e0643c00180003409064de1100060000d150080743c001800024080e0350640060000d024080643c0458002d40603409020376
  | 6, 3, 4 => 0xd0243c0dc4400180003409498940640060000d02408065930a58000180d020190283660000d024080641110d800034090219206400600009020040640b001800244090200b04800600019048440d85c00180003408030190d80060000d020191a8360018000340902037001916000060340902019431800024080b4121700060018e0212406412001800020050645c000486
  | 6, 3, 5 => 0x6034080fc1904980002408010190d80060000d01419048dd00180003409065961100060000d0247d0d41900180003409020b70dc0060000d06412058610018000180d024080641260000d078050641200180003409070190480060003d0340506400121800034091ec3500c0060000d198080643c001800024081341217000600195034090201900180d0200506412001947
  | 6, 3, 6 => 0xd1880804837001800034090208406400600055020050641200180003409021980dc0060000d024082480300180003408014374300060000d020190499713180003408048371840060000d024080dc000a580003409020db0483a60000d0202d04836001800034091f83506400600026020190485c00180003454020350740060000d024080d4190458000240824819170006
  | 6, 3, 7 => 0xd020190499d00180003408574050640060000d0242002019001800024081381902c00600047024400641200180003408134120d80060019c0240801019001800034090219b0480060000d51c080641200180003405064126680060000d024191119900180003408014e4064006000091ec080101900180003405064030004860000d02408064000ad800034080fc19028006
  | 6, 3, 8 => 0x902019170004f1800020050644204800600006034460141904980003408014120dc0060000d13c081341213180003466048371100060000d020190597900180003409020c50dc0060000910019048000458000180d01419048446000090200406400069800034050643c00023600006034090200406580002404064121100060000d024080659f00180003409020190019e6
  | 6, 3, 9 => 0xd02408064006818000344601419028006000090205202c1200180003588024080640060000d014190284400180003454020c307400600009020b70dc5c001800034660203506400600006024080641217180003408248190d800600009070190485c001800034090d4371100060000d0247b0482400180003408014190e40060000902019280120018000346302005064006
  | 6, 3, 10 => 0xd0200510412001800035a3064121100060009a024080101900180003408064360013c6000060344a02019049800035a2020190480060000d0241e02c12001800034091cc1908c4860000d1880816c120018002d40d024080dc0060000d02408049a1001800024080d51a0640060018c03409020190018002d406034090644460000d0981900c120018000340506425048006
  | 6, 3, 11 => 0x63020050645c00180003409064126995660000d0642e03c12001800034080141969400600008014120dc5c00180000009020040dc0050000d014350640008d8000180d020190483660000d0200516c120018000341c064120d80060000d024410480008d80003409020750e84860000d0201d049a4001800034080641600048600006034090204e065800034093d412218006
  | 6, 3, 12 => 0xd024081fc37001800035aa020190480060000d02408064126a580003409021870640060000d024080d4870018000f4400141904800600009020380640012180003409020b10480060000d024080d48600180003467020191fc0060000d0240812437001800024080643b1700060000d02405064120458000240802c12001a86000090201953012069800035a706412184006
  | 6, 3, 13 => 0xd0500500c1200180003419048441840060000d02419110000a5800034053901900c0060000d0203f06412001800034096ac19048006001a2020190485c00180029409020190684860000d408050641208d8000180d02408064de60000d024192dc4400180002408070190481a60003d034630141900180015055020190480060000d13c080640a1318000f40d014120dc006
  | 6, 3, 14 => 0x80640a0d85c00180002408248040640060000d6b808064120018000180d024080f03760000d0247b00c00121800024080101964c00600009020194305c00180003409021ad0640060000d024080d46f001800034630141900c0060000d01403048370018000346206412110006000060201904836171800034080643b0d80060000d02408065ac0018000346601419048006
  | 6, 3, 15 => 0xd670080cc19001800024192dc44170006000d00240801019001800034091f8190004860000d15008074001218000342f020191240060000d024080d42400180003409020190444860000d1180506412001800034096bc190480060000915408064a10018002680902c12110006000080141902c0a00180003405064121100060000d024080101900180003409064c5110006
  | 6, 4, 0 => 0xd188080646a001800034091cc120dc236000b50340906444001800034090640f0280060000d02019430360018004d00d025b20641260003d024400647f00180003409020196c4006000080fc190485c00180003409020d116c0060000d02408284370018000342f0200b0480060000d6c00806412001800034080081904800600006034090640f0498000240806412170006
  | 6, 4, 1 => 0xd020120dc16001800034090143500c0060000d198080640012180003409020196f00060000d0243711000121800024086ec122c00060000d024086e83700180003408064126e5b860000d02408065b700180001809020040641260000d024081d4190a580003409021b60640060000902019049b5001800034091cc190e42360240802c120001a0e9c006d1b302408064126
  | 6, 4, 2 => 0xd024086f8190018000180d020050640a6000096bc190485c00180003409020352080060000d02019049bd00180003408064120d800600005064121105c001800034080140c064006000000240406444001400034091bc125c400600009020040645c00180003463020190580060000d020050646a001800024081d4420483a60000603409020350dd800340c1020190f0006
  | 6, 4, 3 => 0xd0240836812001800024080e0190e40060000d02019049c1001800024080e0120dc0060000d7002602019001800034090640f0ec0060000902004064000ad800035bf0201904800600009020042501900180003405064120682360000d13c080641213180003409064491100060000d0203520c19001800034090200400c00600046014190485c0018000342f00819048006
  | 6, 4, 4 => 0xd024087141900180003408065c40480060000d020050b412001800034050640008c4860000970c0806412001800034540781d048006000a50240804837069800034091cc41048236000091940801019001800025c2020190280060000d024080641000180002408014040640060000d1440806412001800034090647f1100060003e034091cc1904980003409078190f0006
  | 6, 4, 5 => 0xd02408065c900180002019048361700060000d020051341200180003467020190f0006000090204e0645c001800340c1020350640060000d624080141900180003408720190480060000d0247b39003001800019c70340902019600009154080643c00180d0141902c1200023700009020040cc1900180012808064121700060000d020040643600180003409065c6048006
  | 6, 4, 6 => 0xd024080489f00180003409020120dc1160000d024eb0201900180003408014920640060000603409020192dd800024081001904811600009020191083c001800024080e0410480060000d02408065ca00180013c08064121704c600006034090643c1118000342f020750483a60000d024081380300180003467020190481160000d35c1904844001800024551f819048006
  | 6, 4, 7 => 0xd0204e0643600180003409064a1110006000060340806412185800034090640f0480060000603409020190a5800428090200a0dc00600009020193785c00180002408010190003a6000a50240816c12069800034050642d0480060000d020196dc3600180003409078350640060000d0247e04837001800034090642a0480060000d024080d5cb001800268090209202c006
  | 6, 4, 8 => 0x6034090201931580003467020350640060000d02005064004f1800034080640a1840060000d02408065cf001800035ce020190480060000d0240873419001800021c80641217000600009154080d41900180002408064127300060000d024080d42500180018808064120001a600006034620201904980003462070190480060000d024194201208d8000340902022064006
  | 6, 4, 9 => 0xd024080d4370018000180d02435064446000090203c0dc5c001800034091d4121103a60000d06412058440018000189a0240802c1260000d0240816c3c00180003466020120dc0060000d024087401200180003409020410f00060000d188080640a0018000180d020050641260003d034050b412001800034090202d1fc0060000d07005064120018000180d19819048446
  | 6, 4, 10 => 0x90640f0485c0018000243806412110006000094c408010190018000f409100190f00060000d024aa0201900180054809020190480060009a0240802c0a0018000342f020190f0006000090201904951001800034660640a1100060000d020193783600180015009020040640060000602408064b7171800024080d4191080060000d1181904816001800034090d48d064006
  | 6, 4, 11 => 0xd014120dc0008d8000180d024080dc4860018202419049d300180029409064121101a60000d024080649812180002408010750640060000d024081381d00180003409021121040060000d150081341200180003420020050640060000d0252b078190018000340806412748006000b50180d0240806580074409020040640060003d0244006412045800034e501419048006
  | 6, 4, 12 => 0x1c70340902019001800034090203516c0060000d024080d44100180003409020c60dc0060000d02408064ad001800035d60201904800600006020050641217180000006024080101950000d68c080641200180003408014190ec0060000d024080641275580003409020c30dc006034090140b00c12001c0003463014190002360000d7500806412001800034080f0370d8006
  | 6, 4, 13 => 0x902019049db069800025da06412554006000060f40d014190498000180d024080647f60000d0bc080d4190018002680d0240803000600008014190285c0018000341903c120d80060015e024080641200180003409700080640060000d02408065d9001800760090200b048006000060340902019125800024080d4371700060000915408065d70018000240801003048006
  | 6, 4, 14 => 0xd025de00c1200180002408138040640060000d020750b8120e98000256002019048006000b50180902019171800034090204d2840060003e034050641200180003414020130480060000d02408064b700180003454074121100060000d02419048440458000180d330080641260000d02408774120018000f4091003506400600009020190481000180003409021dc048006
  | 6, 4, 15 => 0xd020350dc3600180003408014194300060000d020190486100180003409020190002960000d025e006412001800340c1020190004860000d0240877c120018000f40d0141902800600008010190483600180029409020191a81a6
  | 7, 0, 0 => 0xd024080d41917000700000268090200b048006000000340801419048006000000346606412110006000000340902019314006000b50180d024080640070000d30408064120d80070000d13c08064120d80070000603409020350641270018e03408014190480070000d024080641278400700006034090201900c1270000d02408064000684870000003462020190480060000d02408048370013f70018003409020120dc007
  | 7, 0, 1 => 0x3409020370004860009a0340902019000487000002d40d024080640060000d02408014350640070000d024080643c0003a70000d02419788121100070010a03409020190480070000d02408064124880070000949808064121700070000d024080d4940640070000002408064b71700060000d1cc08064120d8007000a503409020120dc00700000034090d4191100060000d3c008064120d80070000d0240806403028007
  | 7, 0, 2 => 0xd15009020190f00070000d6cc09020190480070000d02419048440004c70000d49808064120d8007000000340902019124006000a5034090205b0480070000002005064121700060000000009020040640050000d11808014190480070000d4984a020190480070000d0240802c120dc0070000d024080d4330640070000d0bc09020190480070000d02419048440002370000d0200506412110007001440340902019048007
  | 7, 0, 3 => 0x3405064030480060000d02408048370001a70000902040064120001a70000d024080641274c0070018003409064121100070000603409020400641270000d024081d4190f00070000d0247b020120dc0070000d024080641d0280070009103409020190480070000d024080d4190003a70000d78c09020190480070003d0340902019048007000060340902019074127000000f40d014190480060000d02408048370d8007
  | 7, 0, 4 => 0x34091cc190482360000d02408064124a00070009a03409020120dc0070000d024080d404064007001d103409020350640070000d025e5020190480070000d02531020350640070003d02408064121700070000d1500902035064007000a50340906412110007000d003409020190004870000d02408100190280070000d0200506413048007000000180d024080643c60000d02408064030480070000d02408065e4048007
  | 7, 0, 5 => 0x180d024080d41960000003409020750483a60000d0241902c121100070000d02408148190480070000003408064120580060000902035064121700070000d02019074120004c7000090201900c121700070000d024080641276c0070000003409064440004860000d024080645c000487000d0034c1020190480070000d02408065e60480070000d024080d4750640070000d02408064123480070000d0240830c19048007
  | 7, 0, 6 => 0xd0201900c120d80070000029409020190481a60000603409020190f00070000d024080641d0480070000d024f5020120dc0070000d024080641250000700168034090201904800703409020050640b0480080000d02419048440d800700000024080e0190480060000d02408014190004870000d024080640f0480070000d024080642e048007000a503409020191a80070000d024080d4030480070003d03408064120d8007
  | 7, 0, 7 => 0xd13c08014190480070000d024080641243c0070000d02419048440001a70000d02408064121b80070000d02408100190480070000d02419049a61100070000d0240864c120dc0070000d0247b064121100070000603409020190482370000d02455020190480070000d02035064120d80070000d02408064126900070000d0240806412001a870000d7a009020190480070000d024080643c0dc007001e70340902019048007
  | 7, 0, 8 => 0xd1cc08014190480070000d02408064db0480070000d3c00801419048007000d003409020120dc0070000d02408778190480070000d02005490190480070000d025ea020190480070000d024080641240000700000034091ec03048006001e903409020190480070000d02408064420480070000603409020190484c70000d30408014190480070000d02426020190480070000d024080640a0002370000d0240806510048007
  | 7, 0, 9 => 0x9a0340906412110007000066000d024080641270000d024080d4190dc0070000d02408064121640070000603409020350640070000d024081d4120003a70000d02408064122b80070000902019074121700070000d02419048440015670000d020190483634800700000034091f81904800600000034540201d0480060000d024080640a0004c70000003409020190481160000d02408064000e84870000d0247306412000237
  | 7, 0, 10 => 0xd024082481902c007000a503409070190480070016803408064120d800700000024080643c1700060000d11809020190f00070000d7b009020190480070000003466020190480060000d1500902019000487001b40180d024080641270000d024080643c1100070000d02408064120011370000003409048371100060000d0240806412001eb70000d02408048371700070000902040064121700070000d0240806412000df7
  | 7, 0, 11 => 0xd02408065e20480070000d024081d419000487001ee03409020190480070000d0240806412001ed70000d02463020050640070000d02408048372180070000d02408014120dc007000a503409020190280070340902019048000683a80003d03409100190480070000d02408064120010170000d49808014190480070000d02019074120d8007000000340902035064006000a502408064120001a7000062940d02408064127
  | 7, 0, 12 => 0xd024080d4191100070000d02408064120002370000d02408064120001170000003409020c3064006000090201902c120001a700006034090201902c1270000d198080641211000700000034080643c0d8006000470340902019048007000000340506412000236000000180d024080644860000d150c1020190480070000d02408560190480070000d1504f020190480070000d02040064120d8007000090203501019048007
  | 7, 0, 13 => 0xd13c09020192840070000d02408065f00480070000d02408048370003a70000d1500907819048007000d003409064121100070000603409020190483670000d02408064120004c700000034090203500c006001ef03409020190480070000d024080640b02800700000024080d4191700060000d11809020350640070000d1ec26020190480070000d024080641257c0070340930408064030480080000d0241964c12110007
  | 7, 0, 14 => 0xd02463020190480070000d02408064120013f70000d02408064127d00070000603409020190481a70000d025da020190480070000d0240806412001f3700009020190485c0002370000d3c0094980806400700000034080d4190d80060000d7c809020190480070000d02408065f10480070000d024083bc190480070009a024080640b04800700006034091ec080641270000d02408390190480070000d024080640a0d8007
  | 7, 0, 15 => 0xa503409020190480070000603409020190004870000d0240840819048007001340180d024080641270003d03408014190480070000d024080656a048007001b403409020190480070000d024080640a0001a700009020190485c0004c70000d15009020120dc0070000d02532020190480070000003409020191b80060000d024080fc190480070000d02419048445c40070000d02419048441700070000d0247b02019028007
  | 7, 1, 0 => 0xd0241900c120002370000d02408064126e40070000d0200506403048007000062680d024080641270000902075064420480070000d025f6020190480070000d11809014190480070000d024081d4120dc007000091cc080e0190480070000d02405064121100070000d0bc08064120003a70000d2ec09020190480070000d02019048360002370000d02408064370004870000d024080d4190002970000d02408064127d4007
  | 7, 1, 1 => 0x7a03409020190480070000d0244a02019048007000a502408064121700070000d024c1020190f00070000d13c09020190f000700000034090200a0dc0060000d5d809020190480070000d024080640b0480070009a03409020190280070000603409020194501270000d0240806412001f770000d02019048360004c7000000180d024080483760000d020050d419048007000097680806412170007001800240806412170007
  | 7, 1, 2 => 0x24080d4040640060000d13c09020190484c70000d02408520190480070000d02473020190482370000603409021b20641270000d02419048440003a70000d024080641259c0070003d03409020191fc0070000d02408064120d8007001f803409020190480070018003408064120d8007000bb02408064121700070000d02473020190f00070000d02408064121c80070000d0246f064121100070000d13c091f819048007
  | 7, 1, 3 => 0xd7e809020190480070000d02408064127e40070000d0240802c030480070000d02408064120001a7000090201902c12170007000a503408064120d80070000d67009020190480070000d024080641269800700006034090201964c1270000d0247b0201904800700000024080645c0004860000d118090201900048700000340c102019048006001820340906412110007001d803409020190480070000d0240806444000487
  | 7, 1, 4 => 0x902019048361700070000d02473020350640070000603409020120dc0070013403409020190480070000d02019049b90d80070000d0251e020190480070000d02408064125540070000d02408064120009870000d3c009020350640070000d0250b020190480070000d020050641d0480070000003409078190480060000d1500906412110007000063400d024080641270000d024c1020350640070000d13c0902035064007
  | 7, 1, 5 => 0x3408014190f00060000d4a409020120dc0070009a03409020190480070000003409020e4064006000000346702019048006000091ec08064121700070000d02475064121100070000d02440064120002370000d02040014190480070000002455020190480060000d0201902c120d80070000d024081d4190483a7000000340902037430006000000340806436000486000d003409020190280070000d0240806412001567
  | 7, 1, 6 => 0x603409020050641270000d025260203506400700009020190485c55400700000034090640a1100060000d0251c020190480070000d024081f8190480070000d024080640a1700070000d020190483659c007000000340918c080640060000d02408065140480070000002408064420480060000003409020120dc006000000180d0241904844600009020190485c0001a70000d0247b020030480070000603409020190485c7
  | 7, 1, 7 => 0xd11809020120dc00700000034080143506400600000034090205b0480060000003409020410480060000d02408048371100070009a02408064121700070000d02408064127f00070000d0247b064030480070000d02408014190280070000d024f5020190480070000d024086c8190480070000d02019048360001a70000d024087ec190480070000d02408064125cc0070000d1ec08064120d80070000d0240806412300007
  | 7, 1, 8 => 0xd02419048371100070000603409064121100070009a03408064120d80070003d03409020190481170000902019049731700070000603409020190483a7000d003409020190480070003d03409020190f0007000000f409100190480060000d0240860c190480070000d020750642e0480070000d0240824819048007000000342f020190480060000d150080641d0480070000d0200506412001017000000240804837170006
  | 7, 1, 9 => 0xd02408064121840070000d024730201900048700000024080640b0280060000003409064121100060000603454024080641270000d02408064125c40070000d02408064121700070000d02005064120004c7000090201964c121700070000d024c1020190004870000d13c09020190004870000d02408064030f00070000d5b409020190480070000d024080640a0003a70000003408048370d80060000d0200506412000237
  | 7, 1, 10 => 0xd0201964c120d80070000d02408064122180070000d02408065ff0480070000603409020750641270000d02408014190480070018003408014190480070000d19809064121100070000d0240834c190480070000d7f809020190480070000d15009020190280070017703409020190480070000d024087f4190480070000d02408250190480070003d03409020350640070000d0246202019048007000d00240806412170007
  | 7, 1, 11 => 0xd0257b02019048007000000180d024080640a6000a5034080141904800700000024190484417000600000034090200c0640060000d02102014190480070000d1180906412110007000d003408064120d80070000d80409020190480070000d024081d4190280070000d024080cc190480070000d024080d41900c0070000d0240806487048007000a503462020190480070000d18c08014190480070000d8000902019048007
  | 7, 1, 12 => 0xd02408064120900070000d020190483617000700000034090202d0480060000003408014190004860004f0245502019048007000060340950c08064127000ee034090201904800700000034080642e0480060000d02408064120003a7000d003409020193780070000902005064121700070000d024081d4190ec0070000d024080641d0f00070000d024081bc190480070000d02408064120017e70000d5f40902019048007
  | 7, 1, 13 => 0xd02005064120d80070000d3c009020120dc0070000d02408064120020370000d020d3064120d80070016c03409020190480070000d024c1020120dc0070000d13c09020120dc00700000034090204d0480060000d61809020190480070003d03409014190480070000d02408100190f00070000d02019048361840070018203409020190480070000d02408064120020270000d020050640b0480070000003419048440d8006
  | 7, 1, 14 => 0xd1ec08014190480070020503409020190480070000d02408208190480070020403409020190480070000d025310201904800700009020190485c0003a70000603409020190483770000d02405064030480070000d024080d4190740070000d5c009020190480070000003426020190480060000d02473020190e40070000d02408064120017270000d15009020190480070000003409020920640060000d02473020120dc007
  | 7, 1, 15 => 0xd02408078190480070000d02473020410480070000d81809020190480070003d0340902019000487000000180d024080641260000003409070190480060000003409020190013c60000d024080d4191b80070000d02408100350640070000d024081d4190480070000d02005064120001a70000d024080640a0dc0070000d0240801019048007000060340902019028007001d103409020190480070000d0240800c120003a7
  | 7, 2, 0 => 0xd024080643c0002370000003408014120dc0060000902075064121700070000d02408064126680070000d02408064030004870009a03408014190480070000d02408064120580070000d024080660704800700009020190485c0017270000d02526020120dc0070000d02408064123740070005402408064121700070000d02019048360003a70000d025c2020190480070000d0240830c190740070000d02408064000689b7
  | 7, 2, 1 => 0x24080640a1700060000d02408074120003a70000d11809020190280070010a03409020120dc0070000d02408048374880070000d024c1064121100070000d024080643c0004c70000d13c09064121100070000d024080640a1100070000001809020190485c60000d15008064120d80070000603446024080641270000d02408065cb0480070000603409020190484470000003463020050640060000d0254302019048007
  | 7, 2, 2 => 0xd02005065930480070000d024080d4190002370000d02408064120dc007000000180d020190483660000d02408064122e80070000d02408560350640070000603409020190480070000d02414020190480070000d02419048443e00070000d02075064120d80070000d02473064121100070000d3c009064121100070000d02408064126100070000d02408064250480070000d02408064374300070000d0240806508048007
  | 7, 2, 3 => 0xd02526064121100070000d025a702019048007000a503409020190f00070000d024080641d0004870003d03409020120dc0070000d02408064120000770000d02408064b71700070003d0240810019048007000d003408014190480070000d024080d4190004c70000d4a409020190480070018e03409020190480070009a034090200b0480070003d03467020190480070000d150090201d04800700000034080640a0d8006
  | 7, 2, 4 => 0x3405064121100060000d02005064121700070000003409020040640060000d024080d4120dc0070018003409020350640070000d0240800c120dc0070000d19809020190480070000d024081001900048700009020190483717000700009020190485c2e80070000d024080645b0480070000d024080641265c0070000d024083901900c0070000d024080644104800700006024080641217000700000034080fc19048006
  | 7, 2, 5 => 0xd02019048370d8007000b50180d024080641270000603408064120d8007000a503409020350640070000d02408064120020a70000002408064121700060000d1180902019048007001150180d024080641270000d02408064121100070000003446014190480060000d13c090204d0480070000d82409020190480070000d024080640b0f00070000d024750640f0480070000d024086ec190480070000d0260802019048007
  | 7, 2, 6 => 0x344f020190484c60000d024080643c0001a70000d024080d41902c0070000902019048441700070000d69c08064120d800700009021bb064121700070000003408064120d800600000034090204e0640060000d0247b020190f0007000000344a020190480060000d0260b020190480070000d02408064122c00070000d02408798120dc0070000d02408048374a00070000d024080643c0d80070000d0240506412000237
  | 7, 2, 7 => 0xd02005064120003a70003d03409064121100070000d02408074120dc0070000d13c09020190280070000d02408049400dc0070000d0240806412001b8700006034091cc0806412700006034f0024080641270000d02408064130480070020c03409020190480070000d02408064120682370000d02408064b70480070000930408064120001a7000060340930408064127000060344f02408064127000460240806412170007
  | 7, 2, 8 => 0xd0247b020350640070000d024080641283c0070000002019048361700060000d11808064120d80070000d02408100120dc0070000d0260e020190480070000d024190484474c007034090201902c120002380000d02019048440d80070000d02473020190280070000d024080640008c4870020d034090201904800700009020190485c2c00070000d02408064120002970000d024080d4190d80070000d024c102019028007
  | 7, 2, 9 => 0xd024080642d04800700000034090640f0480060000d024080e0190480070011503409020190480070000603409498080641270000d15008014190480070000d026110201904800700009020192dc121700070000d024080661004800700000034090203c0dc0060000d024080d4190001a70000d02435064121100070000d02408064001304870000d0241900c121100070000d67009020350640070009a03409020190f0007
  | 7, 2, 10 => 0xd0201904836001b870000d02408064490480070003d034090202d0480070000d02408070190480070009a0340902035064007000000180d020050641260000002408010190480060000d0240802c120003a70000d024080644d0480070000d30408064120004c70000d020051d4190480070000d13c08064120004c7000a503409020190481a70000d024080654c0480070000d02408064490003a7000b50340902019048007
  | 7, 2, 11 => 0xd02419074121100070000d150090200b048007000d0024c1020190480070000d024e5020190480070000d0240849019048007000002d406034090201960000d02408064121c00070000d02408064125680070000d02408064125380070000d0200506412058007000d003409020190f00070000d024c1020190480070000d13c0902019048007000000340801419028006000a503409020190004870000003409020350dc006
  | 7, 2, 12 => 0x4f024080641217000700000034090643c1100060000d024080643c1700070000d02408048370004c700006035b3024080641270000d024080d41964c0070000d02440064121100070000d024080640b0004870000d1cc080fc190480070000d02408048370002370016b03409020190480070000d02019840120d80070009a0340902019318007001440180d024080641270000d02408064123e00070000d0247302019048007
  | 7, 2, 13 => 0x3408064121840060000003409020190002960003d03409020190280070000d02005064120dc0070000d0246702019048007000091cc08064121700070003e03409020190480070000d8480902019048007000060340801419048007000f00240806412170007000d003409020350640070000d05008014190480070000003409020192dc006000060f40d024080641270000d0240806436000487000093040806412170007
  | 7, 2, 14 => 0xd0247b020190004870000d02408014190f0007
  | 8, 0, 0 => 0x34091ec0806412001c0d02408064120d8007034090201902c12001c0003409020190004862940d0240806412001d800340902019048007034090201904800131c0d02408064120002370000d024080d41900180003409020190f0006034090204006412001c0d024080641d048007034090203506412001c0d02408064030480070f40d0240806412001c000340801419048006
  | 8, 0, 1 => 0xd024080641200180d02408064120dc0070180d0240806412001c00034090201902800600006034090201904980d024081d419048007034540240806412001c0d02408064120003a7034090200506412001c00034090641211000603409020190485c001cd00340902019048007034090201964c12001c0003409020120dc0062680d0240806412001c0d02408064120001a7
  | 8, 0, 2 => 0xd0252602019048007034091cc0806412001c0d3c00902019048007034093040806412001c0d13c09020190480070000d02019048360018000240806412170006034460240806412001c0d0240806412110007
  | 9, 0, 0 => 0x340902019048006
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0fe0f0000000000001ffffff00000078003f00000019fff00000000003c3cc000001e000fc00000007bd803fffffe000000
  | 0, 1 => 0x1c01f0003c3cc03c03c000000ff00007fffc0003f73e1ef6f300000007bd80000000199cd00e0fe007fc03f07007c1e0f8ff
  | 0, 2 => 0xfdcc87803c3fffffe1fff031c01f0000000003c03dfef6ff00000000003c003373399cdcaff01f00000003fffffe6000ff
  | 0, 3 => 0x7bd800000001e0f0ff00f00007803c07007c1e0f80000f00f07bdbcffc000000000000f00f07bdbcc7007c01ef600
  | 0, 4 => 0x7fc03f003c001fe00fc00f00007bc3cfffffffff0f0c1c01f0000000000000199fdf30000007fffc00000001f9cd00
  | 0, 5 => 0xe0fe0f7fc03f383f8001e00f000000007bdbcc7007c180f800000000000000000000000f0f300fdcf800000000000180f800
  | 0, 6 => 0xff0ff0f8424307c07fe00ff0300fdcfe7fffec003fc21ef60c00fc0067c03e383ff3e00000000fdcf800000000000180f800
  | 0, 7 => 0xe0fe0078003f38ff83fffffffff01f07fffffffcc8cc66323500cdcc863130803c03c00000000cdcce03232bfc0001e0f800
  | 0, 8 => 0xff01f07fffc03f3ffc1fff8ff00fe0ffffffff8ff83e1f07000001c00000003fc00001ef60000f00f003c3cc700001e0f800
  | 0, 9 => 0xffffffffc03f003c03d9ffff300f00f07803c383f800000000e3fe0ff83e3fc033001f900fc00fdcfe673728033732000000
  | 0, 10 => 0x1c01f0003c000000001e000ffff00007fc000383f83dfff6ffffffffe7ffc03ffc03c1ef6f300fc007fc03f38c380201f1f3
  | 0, 11 => 0xf00f7842433ffffc000000003000ff801ff003fffe0000ff00f00f07bd8007007c1e0000000f00f063130800000199fd00
  | 0, 12 => 0xe000007fc03f38ff83fff07fc1c01f07fffffc03c03de000fc00cdccfe737fb83f801ff00001c01f0003e00c03f73f80f8fb
  | 0, 13 => 0xe3fe0f87fdfcffc08c0600004e0fe007fc03f380383de1f60fff000000003fc03373399cd00e301f007c1ffc73f7fe000000
  | 0, 14 => 0xf00007bdbcf83f80000ff03ffffff87bdbcc7007c1e0f8fffffffff83e3ffffffffe109ff0000007fffc038ffffe1f07ff
  | 0, 15 => 0x1c066737287007c1e000fc0001c0783e3fffc0001ffff001cf1ff7fbfbfc03ffffffffffff000078000000007019ffffb
  | 1, 0 => 0xc00c063d3cc7007c1e0080ce0fe0067c00000337339ffffbe0fe0067c03e383f83c1ef6f3fcfff007fe00fffffffe109ff
  | 1, 1 => 0xff0ff098000307ff80000fffc1c01f0603e3ec0000019fcd00000000003c3cc7007c01f07001f01ffffc03f003fffe1f07ff
  | 1, 2 => 0xe0fe007fffff00000019f0000ff0ff087bdbcc00070180f8fb00ffffffffc000337339fffcaff00007ffffcc00000180c800
  | 1, 3 => 0xfffffff842430000001e0000000f00f66734038007ffff00030000000000003ffc03dfffff300000067c000073c7fc000000
  | 1, 4 => 0xffffff87ffc0c033733f9cdfeffffffffffc038ff83e1f07fffff00f78427cc73c7fdfe0e0c00cdcce640323fc000000f000
  | 1, 5 => 0xfe0f07bdbff8c380201010000fdcfe6737ec7007c1e0ffff1ff1f087827c003f73fffffff00fdcfe7c03e073f83fe0f800
  | 1, 6 => 0xffffe6737fc00073399cd0200cdccffffffffc3ffe01ff0300f00f0780003fc0001fff80000f00f07bdbcc03c03c0000f3
  | 1, 7 => 0xff3233180c0d47c07c200ff0300f00f07bdb0803373399cdcae0ffffffc03fc03f8000000fcff32331980813800001ff0000
  | 1, 8 => 0xe0fe007fc03f003003199cdc2ff0000198c8000337339ffffb00fdcce7f37eb8ff83e1f0000e000007fc0000003fc200000c
  | 1, 9 => 0xff0030198c8d783f801ff00c80000007fffffc000001ff00fc00cdcce6737fc7007c1e1f9ff00ffcce6737f803373200f0f3
  | 1, 10 => 0xe3fe007fc1ff3803801e100fc00ffff80003fc0337320000ca1ff1ff87bffcc00003c00f60300fdcfe7fff2bfff801fffffc
  | 1, 11 => 0xfffe00000000003300199cdc800fe0f80000038ff83fff0f0cffffff87803c003c03c0000f0e0fe0fffc03f38ff83fff00fc
  | 1, 12 => 0xfdcce7ff7effc08c1e1090cff01f0783e3fc03373399fdfb00ffffe67372803373399cdfae0fe0007800000000000000f0
  | 1, 13 => 0xfffffff83e003fc3fc3ffffffff3233198c803fc3fc3ff0f0c00cdccfe737280337ff99cdcbff0000000000000000199cdca
  | 1, 14 => 0x1f01ff803e00c7c07fe00f603ff0ff0f87e7fc7c07c1e0ffffe0fe007f803f3fc08c1ffffff1f01ff87ffc0f83ff33ffcdfe
  | 1, 15 => 0x1c01f0783e3f0033733f9cdce0000000631003fc0000600000e3fe0f87c1c0000370381c9ca00fdcfe7ffc0383f8001f0000
  | 2, 0 => 0xffffff87c3c03fcc8cc0632311c01f078323f803c001e000fc00fdcffffffffffffffe000fc00000000000000c003e000700
  | 2, 1 => 0xff0ffff87fc3c7007fc00fe0300f00f003c0000037038109081c01f07fbfbfffc3fc3ffff0cff0ff0f842403fffffe00f0f3
  | 2, 2 => 0xf00f07bdbcc00000199cd0000f00f7fffffc0000001ef6f3fcfff0000000003f73f99fdfb00ffff80003fc0000001e0000
  | 2, 3 => 0xf00f07fdfcfffffffff0000e3fe037fc0bf073c7fde0f8ff00ffffe7ffffffc00019fff001c01f0783c3fc033732000000
  | 2, 4 => 0xcdfce6737fc7337f3f9fdff00cdccfff37f8000001e00000ff02300000003fc0001e10900ff00007fffc0ffc3fc3e109ff
  | 2, 5 => 0xffff803fffffc0001ffff00ff00007fffc33fcc8cc06320100cdccfe7f7fffc3fc3e0080cfffff0ffc27f3803801e1000c
  | 2, 6 => 0xffcdfc80000038ff803ff01fcff00007ff34007007c1ffffff1c01f0783e3fc73c7c1fef8ff1cfdfffffffffffc03c7ef6f3
  | 2, 7 => 0xff0ff08000003fcc8cc66003400000f07bd80ffcc8cc0000001f01ff803fffc7007c1e0f8ca00fdcfe7f3f280300301ef6f3
  | 2, 8 => 0xe00e007fc003383f801e00000ff00007ffd80383f801ffffff0000007fc03f0033733f9fdff00cdcce67372bffffffe1090c
  | 2, 9 => 0xe0fe007fc03c07ffffe00ffffe0000078003f3fffffe1ef6001c01f0783e3cffffffe000000ff0ff0f840030700001e0f8f3
  | 2, 10 => 0xcdcce0003238ff83e0000000001f000003fffc0001fefe0000f00f07bdbc3800001ffff0000fdcf80003ec033732000000
  | 2, 11 => 0x7c1c03fc08c1ffff0400cdccf8003f383f801ff07fc00fffff8427fc000001e1090cff00000780003ffffff9ffffb
  | 2, 12 => 0x1f0000003fc0003c0001e00f0e0fe007fc03f383f83c1f060000cffce6737380337321ef600ff00007fffc00700001ffff00
  | 2, 13 => 0xf00f07bdbfc03fffe000000e0fe007ffc3fffff801ffff001f01ffffffffc0300301ef6c2ff01f07842433fc07ffffff03
  | 2, 14 => 0xfffff07ffffff800001fff60000fc0067fffe0700001e0f8ffffffff80003fc03fffe00000000f00f0781803fff801ff00fc
  | 2, 15 => 0x667f400000000000000fc01f07ffe3fffcc00c663231fcfff0783e3ff8ff83e1fff0300cdcc86734087c07c000ff03
  | 3, 0 => 0xfdcfe7f37ebf3ffc1ff00fc00cdcc80334080007fe0000030001c078323fbfff83fffff0000cdcce67ff2fff3733ffffca
  | 3, 1 => 0x1fffff803fc0ffc0001fffffc1c01fc803f40c000001ffffffe0f0007fc03f00337338109080000007e737f0000001ffff00
  | 3, 2 => 0x3fc0c03303399cd0000ffffffffffc03c03c000000ffffffe67372803f7339ffffa000dc080000038ff83e1e0600
  | 3, 3 => 0xcdcce7f3f28033732000000ff33ff81bfc0f83ff3fffffff00f00f07b13c87007c180c8ca00cdcc86414000337039909c8
  | 3, 4 => 0x1f01fff83fffffffffe1f070000000066737207c07c2000900e0fe0f7fc1bf383f83dff00ffff0ff0f87fc3c03f732000000
  | 3, 5 => 0x1f078003ff833001ff00fc00cdcce67f72bfcc8cc6000351c01f0783e3ff83f801ff00fcfff1ff0000003ffc03c000000
  | 3, 6 => 0xcdcfe67ff2c0000019fcd0000ffff80003cffc0001ffffff0000007fffc00000001e0f8ffff0233180c817803801ff00fc
  | 3, 7 => 0xe0fe007fc27f00337339fcdca1f01fff87fc3ffcc80066323400ffff87bdbfc00370399cd08ffffff803fc0c7c07fe000000
  | 3, 8 => 0xcdccfffff287007c00000f0fff23f07bdbcf83f8000000f0ff00007e7f400700001fefe001f01ff803fc0003f733ffcdfe
  | 3, 9 => 0xcdcce67372b83f801ff00ff00f00067f37c003fffe0000fc00f00c07b13cbfc08c066323500fdcce67372803f801e000fc
  | 3, 10 => 0x6640000000001fe00fcfffe0f000000383f801f900fce3000007c1c007fc7fe00ff03fffdcffffffec03c03c1ef0f3
  | 3, 11 => 0xf00f063d3cc73c7fc1ef6f300f00f07bffcc03f83e1ef6f300000000003fc73ffffe0f8ff00ffcfe67372bffc03dffff00
  | 3, 12 => 0xfffffffffffcfff3ff3f9cdcefffffffe7f7ffff373399cdcafffffffffdbff8fff3f9fcfca000000198c8d47c07c3e0f9ff
  | 3, 13 => 0xffcdfcfffffffffff33fffffe0000000000003ffffffffcdfe1ccdfc8000003833001ff00c8fffffffffff2bfffffffff8ff
  | 3, 14 => 0xe000000000003fffffffefeff1f0033000c80783f8019900c8ffcdcc8000003f3fffdfffeff00f00007bdbc383ff3399cdca
  | 3, 15 => 0x1ccdfce67372bf3fff3fffdff1c01c0783e32b8cc80c0602001c0000783e3f383c03dfff6f300323300000d7ffc7fdffffff
  | 4, 0 => 0x3c003833733ffcdcafffffffffffffffc001fffff0e0ffcc8000000700000000000e000007ff340383f801fff6fc
  | 4, 1 => 0xff00006673400700001f9fd00fffe0f7fffffffffffffffffc1ccdccfe7f72803c000000000fcfe007ffe3f073c03dfefef3
  | 4, 2 => 0x3f00001fff800e0f0007fc03c07f37ff99ffcb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfafeff5569abc000000aa50509056a07a943f1bea42bbfff500850552abc3ce615bd5eaf0ff6fa90aefffd43ffffff55afaf
  | 0, 1 => 0x9c57f57abe3fdbfe57f15afa3ffa90affffd41bff77fbffffb4aa00a2fbd94096242399cd40f0fea07fd43f2715fd5eaf8ff
  | 0, 2 => 0x65fdcceff77e9bea57e15af03ffffffd56bebf6bdbfdfef6ff0050002a943c097373399cdcaffffffd56bebe415bd44000af
  | 0, 3 => 0x4af05f2fbdbce615bd5eaf0ff40f0002f943c2715fd5eaf8ff6ff95feffffcffea42b55af004af05f2fbdbcf7bdffdfefeff
  | 0, 4 => 0xf0fea07fd43f343da81fe50fc48f0552fbc3cfdebeab550f0c9c57f5502a2bcb76577bbfdf3ffa90affffd42d62423fbdd50
  | 0, 5 => 0xfafeff7ffdbffc3fa81ff50fc4af05f2fbdbce715fd5eaf8ff6fa90ac56bc02615bd5eaf0ff6ffddfc56beadbea42bbfff50
  | 0, 6 => 0xb50fa0d0424303c057e00af036ffddfeffffed2a9aa8bef65c60fc806fd43e3ffffff55afafffffffd56bebc300401aaf850
  | 0, 7 => 0xf0fea07fd43f18ea02abf5750fffffffffffff68c8cc66323525cdcce6737292bc17c14a6a325cdcce67372bfea42bffff50
  | 0, 8 => 0xffffffffffffff3ffd5fff8ff0000002a941418ea02a15070025cdccc46362bfea42bffff504af05f2fbdbce700401eaf850
  | 0, 9 => 0xffffffffffffdbfe57fbffff34af05f2fbdbcfc3fa815500ac63a80aafd5d42c37a81fb50fc6ffddfe77bfac973733118d8a
  | 0, 10 => 0x9c57f57abe3fe415bd5ea50ffffa90affffd43ebfbfdfff6fffffffffffffffffe57ffffff3f0fea07fd43f0a56156abf1f3
  | 0, 11 => 0x4af05f0529a8fffffff55afaf9356aafa95ff0015bd40000af4af05f2fbdbce715fd5eaf8ff4af05f2739b8dbea42bbfff50
  | 0, 12 => 0xf0fea07fd43f3cffaabff57fcfffffffffffff6bdbfdfef6ffb5dfecfef77fbc3fa81ff50fc0c0155002a00dbff77fbffffb
  | 0, 13 => 0x6bf85faffdfce400880400004ffffaaffffff2e83bfd41a60fffa90ad56bc0097373399cdca63feff8541ebfffffff55afaf
  | 0, 14 => 0x4af05f2fbdbcfc3fa815500acfffffffffffffffffffffffffffffffffffffed57fd74109af6fa90aefffd418ffbfe1507af
  | 0, 15 => 0x25cdcce67372a715fd5eaf8ff9c57f57abe3ffffe57ffffff3def7ff7fbfbfc015bd4aa50ffffa90affffd41bff77fbffffb
  | 1, 0 => 0x8d05d2ebd3ce501e8140080cf0fea07fd43f1bff77fbffffbf0fea07fd43f3ebfbfdfff6ff6ca955056a00e415bd44000af
  | 1, 1 => 0x9006a010000303d5eaa00afac9c57f57abe3fdbea42bbfff504af05f2fbdbce715fd540a8af0f015faabfd4c015bd40000af
  | 1, 2 => 0xffffaaffffff182a001bf5050b50fa0fad6570315755aaf8fb0056f52a943fdbfb73bbfffdafff95ffffffcc96242399cd40
  | 1, 3 => 0xb50fa0d042432415a81ea50fc6ff95fe77bf8fc2a155ff5053258908c463403ffe57ffffff36fa90aefffd437bdffd54aeaf
  | 1, 4 => 0x67a90a8543c02f77ff7fbfdffffffffffffffd8ea02a150700b55955d04268f5a9ea9540e0c25cdcce67372bfea42bffff50
  | 1, 5 => 0x4af6ff2fbdbfc84200201010025dddde6737ae715fd5eaf8ff45f100af967c3ffffffffffff6ffddfeffffee700401eaf850
  | 1, 6 => 0x25dffde6737bc96253399cd4225cdcceef7768bc257e01af034af05f2fbdbcffea42bffff50daf6ff7fbdbfc0141540000a3
  | 1, 7 => 0xda3233198c8d41404020009004af05f2fbdbccb7777799edebf0fef57fd43fc015a800000acd222221100813c3fa81ff50fc
  | 1, 8 => 0xf0fea07fd43f097253399cdc2da2002198c840973733bbddda65fdcceff77e98ea02a150700f0a8007fd4140001a8000000c
  | 1, 9 => 0xda3233198c8d7c3fa81ff50fc0000002a94142415a81ea50fc25cdcce67372a715fd5eaf8ff25dfece6737b8b77777bbfdfb
  | 1, 10 => 0xf3feaaffd5ff2c17a81eb50fc0056f500002bc973733118d8a4ff15fafbffcc28017c00a6036ffddfeffffeffffeabfffffc
  | 1, 11 => 0xffffaad56beb097362399cdc800000000000018ea02a150700ffffffffffffd2bc17cbef6f3f0fea07fd43f3cffaabff57fc
  | 1, 12 => 0x6dfdddefff7ee400880400004ffffffffffffcb77777bbfdfb25dffde6737bc977733bbddfaf0fea07fd43f2415a81ea50fc
  | 1, 13 => 0xffffffffffffed43e83eb595cda3233198c8d6d43e8341090cb5cdccfef776897377799cdcbda2002110880096242399cd40
  | 1, 14 => 0xf015f802bc0c3c057e00af03bd5ff5fafe7fe7d5fffeafffff0fea07fd43f2400880ea50540f015f802bc0fd7ffb3ffddfe
  | 1, 15 => 0x9c57f57abe3fc97373399cdca258908e67350240000040000063a80a8541c0095371389c9ca6ffddfeffffed82a000150000
  | 2, 0 => 0x67a90a8543c0368c8cc6632359c57f57abe3ff43da81fe50fc6ffddfeffffefffffffffffff9056a050002b00c002a000700
  | 2, 1 => 0xbf0fffd06bc3c38057c00ae034af05f2fbdbcc943603010908def7ff7fbfbfffebeabffff5cb50fa0d042433ffffffffffff
  | 2, 2 => 0x4af05f2fbdbcdbea42b9def404af05f2fbdbcc000000aa5050fcfff5556a2bdbff77fbffffb25dffdc4636bd028000be5050
  | 2, 3 => 0x4af05f2fbdbcffffffffffffff2fea27fd4bf37bdffdfefeff6fffffefffffffea42bffff509c57f57abe3fed77fb3518dae
  | 2, 4 => 0x25dffde6737bef77ff7fbfdff25cdcceef776a400001ea50509002201000012d42403410900ffa90affffd42d43e8341090c
  | 2, 5 => 0x56f500002bffffeabfffffcffa90affffd4128804c042201bddffdfeff7fed43e8341090cf5ffa0ffd67f2c03a8141000c
  | 2, 6 => 0xffffffd56bebfc7fa83ff51fcffa90affffd42715fd5eaf8ffdef7ff7fbfbff73dfd5fef8fffffffffffffff6bc17cfef6f3
  | 2, 7 => 0xb50fa0d04243368c8cc6632354aa05f2fbd94f68c8cc4422250f015f802bc0e715fd5eaf8ff67edcee773f292bc17cbef6f3
  | 2, 8 => 0xf0aea07fd4173c3fa81ff50fcffa90affffd43c3fa81ff50fc0000002a94140973733bbdddab5dfecf6737bbffffff55afaf
  | 2, 9 => 0xf0fea07fd43f03d5ffe00afaff0fea07fd43f3ffffffffffff9c57f57abe3ffffffff55afafb50fa0d042432714555eaf8f3
  | 2, 10 => 0x25cdcce6737298ea02a1507000056f500002bffea42bffff504af05f2fbdbcffea42bffff500054d500002acb7777711adab
  | 2, 11 => 0x3feacabffff54b5dfecfef77fbc3fa81ff50fc0056f500002bc000000000000ffa90affffd43ffffffffffff
  | 2, 12 => 0xf010a802bc0343da81fe50fcf8fef57ffc3fd8aa02815060025cfece673739bfb73bbfffdaffa90affffd43fea42bffff50
  | 2, 13 => 0x4af05f2fbdbcc977ff7118daff8fef57ffc3fffffeabfffffc0f015faabfd4d2b8138bef6d2b50fa0d042433fea57fffff53
  | 2, 14 => 0xfffffffffffffeaa029fff6506ffd8aeffffe2715fd5eaf8ffffffffd56bebc015bd40000af42a00a0501803fffeabfffffc
  | 2, 15 => 0x2d8908eeff54021415400a0a3fcfff57ffe3ff68c04c663231fcfff57ffe3fd8ea02a15070025894c84634083c057e00af03
  | 3, 0 => 0x6ffddfeffffeff3ffd5fff8ff25cdccc4636280001540000039457e47ab63fbfea42bffff5025cdcce67372bffb73bffffda
  | 3, 1 => 0xf015f802bc0ffffeabfffffc0d015d802b40c962423bbdd50f0fea07fd43f0973733118d8ab5dfa8fef77f0962423bbdd50
  | 3, 2 => 0x96242399cd4025dffdeef77ff6bdbfd54a6affffffff77bfbdbff73bbffffa250d80c0424218ea02a150700
  | 3, 3 => 0x25cdcce673729bfb73b15af8a4f215f812bc0fffffffffffff4af05f2fbdbce715fd5c8e8ef25cdccc4636289736039949c8
  | 3, 4 => 0x9f57fffabffffffffff55afaf25cd88e673720140402000900f2feaa7fd5bf3c3fbd5ff50ffb50fa0d04243197f733158daa
  | 3, 5 => 0x9056f57a943ffc3fa81ff50fc2dcdcceeff76a4048c44000259c57f57abe3ffebfaa9fff6fcffffffd56bebfffe57f55afa3
  | 3, 6 => 0x2fcddfe67bf2d96a423bfdd500056f500002bffea42bffff500000002a94140000000aa50509a02331008816c03a81eb505c
  | 3, 7 => 0xf0fea07fd43f197b733bfddda0f015f802bc0f68c8886632344af6ff2fbdbfc96362399cd48ffffffd56bebc3c057e00af03
  | 3, 8 => 0x25cdcceef776a715fd5eaf8ffdaf27f3fbdbdfc3fa81ff50fcffa90affffd437a8429fefe500f015f802bc0fd7ffb3ffddfe
  | 3, 9 => 0x6fedcee77bf2bc3fa81ff50fc65f908eff77c0015bd40000af40f04c2fb53ca40088062101465fdcce7737aa415a81ea50fc
  | 3, 10 => 0x258908e67350343da81fe50fcffffffd56bebfc3fa81ff50fc63a80a8541c013fc57e14afa3fffddffffffed2bc17cbef6f3
  | 3, 11 => 0x4af05f2fbdbcf7bdffdfefeff4af05f2fbdbcd2bc17cbef6f30000000000002715fd5eaf8ff25cdcce67372bffe57ffffff3
  | 3, 12 => 0xffffffffffffed73fb3d9cdcefffffffffffffffb73bddefcaffffffffffffd9fb73b9dcfca0000000884042755fd7eaf9ff
  | 3, 13 => 0xfffffffffffffffffbbfffffe4aa00a0529803ffffffffffffbddffdd46b6bfc3b201ff50d8fffffffffffffffffffffffff
  | 3, 14 => 0xf0a8005540003ffffffffffff0a00130008807c3fa81dd40ecffedced56be2bfbfffdfffeff4af00a2fbdbc3d7ffb3ddcdee
  | 3, 15 => 0xbddffdf67b7bff7fff7fffdff9c45c47abe3690880080402009c57a07abe3f3ebe17dfff6f30012310000097ffffffffffff
  | 4, 0 => 0x800002abc143d7b733ffdddafffffffffffffffe42bfffff0f5ffecd5636ba70040140a800f5a908fff7543ebfaa9fff6fc
  | 4, 1 => 0xffa90af77bd02f62423fbfd50fffffffffffffffffffffffffbdcdccfeff76903c0001400a0fcffa07ffe3f37bc57dfefef3
  | 4, 2 => 0x3f2a401fff850f0f8007fd43c0bf377f99efcb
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
  | 5, 0 => 0x8809586b620238050350b804
  | 6, 0 => 0x5eb15bd05e2abadc5e183dd65c8670005c5491135bb9c71f5a071beb55753a1a52813980510dcc9d4e3072bb4b9e0e70485aa5624809b61846e102344686cdda467c2e3645c486fd4553b98744bcb20b4406d36a435de62e4254ab704172320d3d78b30f3cc3300e3b4fe2bc37b2f0cd359d13c133fa5b9833a05d3d328aca9e304938f62e9317ff2e2099fb2cf3c1892a359b2129cec54c2699960223d79c1323bea26c233786312034d4b71c6130921bf317221a674d611a3d0cf51888d63516f83b9416244fb112d6a9d112a98a23126dcb6411b9e98910c24293108f54380e27f31f0dda10080ca1d8820c33af11083565f406facc4b041372e903ba8b1f
  | 6, 1 => 0xbf61ce7abe9c1ea4be66bb6bbe0c908ebdb1529abba489f3b90aa342b885eb7db81483f2b6360cc6b6130e91b598b56bb0833c2aaf549bceaed23dd2ae90d5b4aadc139daa2f3cf5a9f80026a889ba2da39b7a2aa0e0154c9ed08ebe9e5154bd9d821b439c79d0819780e0d5975e2425968480299596530e954d414493ea8343938ceb789368964492cebc579073636a9068eff98bfd437b8b750c598a4dd5cf88dbec3a8603971485de2e4183d0e26082fe8b5081fc11f27f4e21bd7ea157677e59f2337e53d7de7c41e68778867312765548d2746d3b2272b00a0c6f40ec786ebda9806e8678806c1e71e569f8d11b66e702de668cf68365f3be5465d45fbd
  | 6, 2 => 0xffd0ea38fa0dd59efa0b8c15f9b01c77f903ff19f7eb15a0f7438bd5f73e8449f559d17cf44773eaf27bd3f8f0111865efe7a84beef77d40edfe5a04ebffe88feb5c8b9dea05cb00e830f7b0e4eafe78e4d8347be499f0cce3f6a79de3e43b92e3d97996e36028bce269e89ce03775b3de9a9db4de76942bdcf8bdc8dbd7da04da98c74bd64e8f1fd5ff1043d5c220ccd54bd490d3fef3e9d3aa1b22d20fded4d08e2f67cfb870f4cdd9f9c8ccb3eccbcc404e90cbec8d5acb914924c95033d4c3e03a50c156b1d7c104253fc071b401
  | 7, 0 => 0x73cd11c073a9e20d7272a328714cfb16702cd9806f6b31c26cb0baf66af4774b6a3aaa5e689a6e3d67b5f9c0616f10d05c5491135b66dde157c4e2e2537aaab651929d0650560ced4fd56bf04f8a7d514f3bfa6b4cec19ca4c664e5c4babda644b98c8ea4b34a07846e1023443b258674368eb0741a9e68f4020f5e03d0fbf4d3ced43f43bd6bdb43bcef5e83b48106f3979f2f737980d69328aca9e2d1008de24066418235b0c0721e213ef212c354e2034d4b71c6130921a9e14f319e891f219830eaa17bcfd9f13941bc212a98a2311c167270fb02c820f4aa93a0ee265060b300bb509da50a1083565f40656eec8059018750151682a0122d05000fcfdf7
  | 7, 1 => 0xd7333782d5ff1043d3126545d19c27b9d0671750d04ccb5acf41a2fdccd3c6ebcc1cdf24c7de2ed9c6d76162c5845fa1c4e216eec3e03a50bf8f4a80bf61ce7abf009d3bbd43fcffb94e6a10b8fd3be8b71e4c67b598b56bb4a579f5b3126bb6b05218eeaed23dd2abdaa921a8360081a273bf4fa0eafb2a9f7461539e5154bd9e2987239dd986329d1ec7109c87305e9a7a3d5299ead6d899972713991f32b996a7afdc967a816b96300526954d41449443ae4b92be174f91f154db9041d7e28f158e358bf79fb68b38d7458948a54189000b0587b8ef6b85690eca834234f4817b45b77f48a6dc7f4288057e417bfd7dcf1e9b799f326577f41a39746d3b22
  | 7, 2 => 0xfe861f44fe062aa8fd5a369bf9ff35f9f7626ed9f5ff2f27f2c48082efceec07efa7721fedf3372aed426656ea2146efe95910f5e8f82e2ae8ca63b0e859e6d3e55ac7d8e52045c7e47895f8e3ce0f26e37c50acddb68404dbd7da04dbd48d29da9975a1
  | 8, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000a10084100021000e1001210000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40
  | 6, 0 => 0x1a13df24919634964b24c2d1
  | 6, 1 => 0x9cd301261a4cbce4692c9249
  | 6, 2 => 0x44e2434a020f449e6c5ae2d7
  | 6, 3 => 0x36e55a919c4824b2d1f5944d
  | 6, 4 => 0x1cf863149009328bfc86e2f4
  | 6, 5 => 0x3ce069a4954d071
  | 7, 0 => 0x30930927224b649a4924924f
  | 7, 1 => 0x28928a20927f269fe624b261
  | 7, 2 => 0xc4978f259259249249849351
  | 7, 3 => 0xe49a49b71261251249a49c49
  | 7, 4 => 0x124a24924c249271259
  | 8, 0 => 0x9249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 10 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 10 := S_125.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccccccccccccccccccc, 48, 50)] (by decide +kernel) (by decide +kernel) low_125

def target (x : Fin 7 → Bool) : Bool := (340277072815582746182422747470396129280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102113__k11_aux

theorem PEqualNP.Outside.V_meta_102113__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815582746182422747470396129280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277072815582746182422747470396129280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102113__k11_aux.upper, PEqualNP.Outside.V_meta_102113__k11_aux.lower⟩
