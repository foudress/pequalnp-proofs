import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110710__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xf0f0a0a0a0a0a0a0a0a0000000000000f0f0a0a0a0a0a0a0a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccccccff00cc00ff00000000000000ffccccccff00cc00ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff00000ff000000ff00000000000000fff00000ff000000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfcfcececa0a0a0a0a0a0000000000000fcfcececa0a0a0a0a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0a0a0ffa0a0a0ffa0000000000000fff0a0a0ffa0a0a0ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccff00cc00ff00000000000000fffcccccff00cc00ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcececffa0eca0ffa0000000000000fffcececffa0eca0ffa0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(5, 69), (21, 53), (21, 85), (37, 53), (37, 101), (49, 53), (52, 53), (52, 116), (65, 69), (68, 69), (81, 85), (84, 85), (84, 116), (97, 101), (100, 101), (100, 116), (112, 116), (113, 117)]
def r1sG : List Nat := [5, 21, 21, 37, 37, 49, 52, 52, 65, 68, 81, 84, 84, 97, 100, 100, 112, 113]
def r2sG : List Nat := [69, 53, 85, 53, 101, 53, 53, 116, 69, 69, 85, 85, 116, 101, 101, 116, 116, 117]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [92450051077445]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x102c7b41
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0000000330000003300000033000000330000cc00000000000000cc0000000000030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xf83e31ce6c0380dadf894ffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3eb9ceee43abffff9bdffff95
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 74), (66, 98), (72, 74), (72, 88), (80, 88), (82, 90), (82, 114), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [10, 24, 24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 66, 72, 72, 80, 82, 82, 96, 104, 104, 112, 112]
def r2sG : List Nat := [74, 56, 88, 58, 90, 98, 56, 58, 106, 56, 58, 114, 74, 98, 74, 88, 88, 90, 114, 98, 106, 120, 114, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [55088632711736, 114461587945560]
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
  | 0, 0 => 0xf80fe0c70e1e30c1df063db9fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc2feae78edeb3d7df5e7db9fff935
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (28, 60), (28, 92), (40, 56), (44, 60), (48, 56), (52, 60), (52, 116), (72, 88), (76, 92), (80, 88), (84, 92), (84, 116), (100, 116), (104, 120), (108, 124), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 24, 28, 28, 40, 44, 48, 52, 52, 72, 76, 80, 84, 84, 100, 104, 108, 112, 112]
def r2sG : List Nat := [56, 88, 60, 92, 56, 60, 56, 60, 116, 88, 92, 88, 92, 116, 116, 120, 124, 116, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [57296280639544, 92480115849304]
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
  | 0, 0 => 0x7c1f0c739e618fcbad67fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e1f5fffff67bfdbad67ff0a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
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
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (21, 53), (21, 85), (23, 55), (23, 87), (34, 98), (35, 99), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (49, 53), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (65, 69), (66, 98), (67, 71), (67, 99), (68, 69), (70, 71), (70, 102), (81, 85), (82, 114), (83, 87), (83, 115), (84, 85), (84, 116), (86, 87), (86, 118), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 116), (112, 114), (112, 116), (113, 115), (113, 117)]
def r1sG : List Nat := [5, 7, 21, 21, 23, 23, 34, 35, 37, 37, 38, 39, 39, 49, 50, 51, 51, 52, 52, 54, 54, 65, 66, 67, 67, 68, 70, 70, 81, 82, 83, 83, 84, 84, 86, 86, 96, 97, 97, 100, 100, 100, 112, 112, 113, 113]
def r2sG : List Nat := [69, 71, 53, 85, 55, 87, 98, 99, 53, 101, 102, 55, 103, 53, 114, 55, 115, 53, 116, 55, 118, 69, 98, 71, 99, 69, 71, 102, 85, 114, 87, 115, 85, 116, 87, 118, 98, 99, 101, 101, 102, 116, 114, 116, 115, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [92458674566469, 110183748821620, 59542816965941, 91427358197090, 23575934755397, 124615580075380, 59473861428533, 94790317589876, 92450080645701, 124477601309300]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 38
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1586d6d20a4f30b8
  | 4, 0 => 0xebebb191e541dee75a6c14ae56fa07003397d7682860314e
  | 5, 0 => 0xf3b5b9a2e98c2503e74b509edc0be20aca1a2d44bde4167eb90d9b74ae3f2348a5862c519bdf44dc8bc0c698750b079671ec04ee6ec5dadb6b42324466aa20b8638e34c161f0217f61a73f1c54a3508549ed6b0f4986de933e666f203ba4c44338a7bb1b37b61f2c2db6976f2d5ee1bf26b50f1525bf52e3217e1e721ea5c1f91afe5aaa17b9c1cb06ad695e03e5695a0203678d0136a487
  | 6, 0 => 0x9b19da83972d9cf296984157961680b38f4cbc8c8efd2d488b609b3d8979a59885c3903d85529163830026c58217597f7fd99f4e7d2d6acb7b7a11847af90c4c7acb145479e044d479dc52637763797b73df1426717d1f226e45840f6bfe2a846a256b2e68a04e1864980b296018f227600abbb55dac0afb5abe33c85a8077f8592cf1f952e8e5314f033ec74edae85f4e7510c549d7b28a4820998c4678287545589988444d6ecd437697bb3fd56d683fce55cb3f8c28473dc3480b3b0fcc9431dffca22bb7cfd629e84bbd23fde252238fb0ad235584151ea5c1f91d7f12381b88201e135bf42112eb7568129ca1ab1001225c0f1db71a01ab7eac0011eca8
  | 6, 1 => 0xfa3cc45cf839533bf7f725b7f5c83343f3c517bbf01b2b64ee1b7586edca253fedbd8510eda32f29ecd76c89ec4a942eeb787581e7ff289fe7e618f3e7adb4d4e76519b7e6f95c7fe6b72efbe69571d9e422cd46e359b070e1bfe3c0df952a18de988989db161116dad3e392da8ae072da2b37cdd47aabd4d3ddc970d373ae58d2e2d68ad20785f6d1b30fc8ce89bfa4cdbf7322cd5892cdcd33f6c6ccf1c942cb219187cb057a63caeb2d36c6ff8b21c3c3a895c1245bdec077cac1bba83547b91d70d1b73a2bf3b56abc26b4b8240bb3932d14b35f351cb0c8b615b0390b09acb56272a9c441f4a7844403a76764aca36351ada26530749d85a9549b61a7c3
  | 6, 2 => 0xff5746acfee325e5fcb86c3d
  | 7, 0 => 0xfee325e5fe93ff06fdf919b2f8ad5c21f8739231eda32f29e37a9bc3e1bfe3c0dcd4d7f1d3ddc970c5580fd0b99b7f08b81bd132b6e2ddb3ae8b2317ab989b5c9c3a8c3992f883ab87baa2dc7fb503087ec2570e7acb14547364ddb36c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af56018f2275fd6c4a35fbc4a4a5b2202474c026c3246782875292c55cc200bb9b715eddc0214543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0ff00ff0000000000ff00ff00000000fc00cc00fc00cc00f0000000f00000a000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000fc00cc0000000000f0000000000000aa00aa00aa00aa00aa00aa00aa00aaf000f000f000f00000000000000000
  | 0, 1 => 0xfc00fc00fc00fc0000000000000000ff00000000000000ff000000000000cc00cc00cc000000cc00cc00cc0000ff000000ff000000ff000000ff0000fc00cc0000000000fc00cc00000000f0000000f0000000f0000000f00000f000000000000000f0000000000000cc00cc0000000000cc00cc00000000
  | 0, 2 => 0xf000a000f000a000f0000000f00000f000f00000000000f000f000000000ff00ff00f000f000000000000000000000ff00ff00ff000000ff00ff00ffff00ff0000000000aa00aa00000000aa00aa00aa00aa0000000000000000330033003300330033003300330033cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 3 => 0xf00ff000f00ff000f00ff000f00ffcc00cc00cc00cc0000000000000000550055005500550055005500550055fc000000fc000000fc000000fc00000000000000000000ff00ff00ff00ffff00ff0000000000f000f000000000f000f000f000f000f000f000000000ff00ff000000000000000000000000
  | 0, 4 => 0xaa00aa00aa00aa00aa00aa00000000f000a000f000a000f000a000f000a0aa000000aa000000aa000000aa000000000000ff00ff0000000000ff00fffc00cc00fc00cc00fc00cc00fc00cc0f000f000f000f000f000f000f000ffa000000fa000000fa000000fa0000ec00ec00ec00ec00ec00ec00ec00ec
  | 0, 5 => 0xff000000ff00000000000000000000ff000000ff000000f0000000f00000500050005000500050005000500050aa00a000aa00a000aa00a000aa00a0aa00aa0000000000aa00aa00000000ff00ff00aa00aa00000000000000005f005f005f005f005f005f005f005ffc00fc0000000000fc00fc00000000
  | 0, 6 => 0xcc00cc00ff00ff00cc00cc00ff00ff0000f0000000f0000000f0000000f0af00af00af00af00af00af00af00af0000ff000000ff000000ff000000ffff00ff00ff00ff00f000f000f000f0ff000000ff00ff00ff000000ff00ffff00ff00aa00aa00ff00ff00aa00aaff00ff00ff00ff00ff000000ff0000
  | 0, 7 => 0x330033000000000033003300000000aa00aa00aa00aa00a000a000a000a00000ff00000000000000ff00000000cc00cc00cc00cc00ff00ff00ff00ffff000f00ff000f00ff000f00ff000ff000f000f000f000f0000000f00000ff00aa00ff00aa00ff000000ff0000ff00ff00ff00ff00aa00aa00aa00aa
  | 0, 8 => 0xff00ff0000000000ff000000000000ff000000ff000000ff000000000000fa00fa00fa00fa00fa00fa00fa00faff000000ff000000aa000000aa0000ff00ff00f000f000ff00ff00f000f0ff00f000ff00f000ff00f000ff00f0fc00fc00fc00fc00fc00fc00fc00fcff00ff00ff00ff00ff00ff00000000
  | 0, 9 => 0x330033003300330000000000000000aa00aa00aa00aa00aa000000aa0000aa00aa00a000a000aa00aa00a000a0ff000000f0000000ff000000f00000ff000000cc000000ff000000cc0000ff00ff00ff000000ff00ff00ff0000ff00cc0000000000ff00cc00000000ff000000aa000000ff000000aa0000
  | 0, 10 => 0xee00ee00ee00ee00ee00ee00ee00eeff00cc00ff00cc00ff00cc00ff00ccff00ff00ff00ff00cc00cc00cc00ccff00ff00cc00cc00ff00ff00cc00cca800a800a800a800a800a800a800a8f000f000a000a000f000f000a000a0f000f000f000f000a000a000a000a0ff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x104066080803
  | 4, 0, 0 => 0x182c203416282034122020340e0808340c1420340c140804
  | 5, 0, 0 => 0xc7080406a6c7071005461a2004028c324009850c5c80106a30587020d458714041a8c2c4009550e2009406a18510080d4607204c9286142020350c2480406a18504220d430c20107a8e0e340835
  | 5, 0, 1 => 0xc9882506a38388080d451008901a8712200835361851008a18385020d430c46101a86141019e50c8c50406a38401440d430a0200f286424020350c2900406a188043e0d430c0800f28e0e20e835
  | 5, 0, 2 => 0x30a20b01a8c0e415aa50c2882906a31410080d4607209cc28c2c202035
  | 6, 0, 0 => 0x186073a0cf3000c30384220d8006641c80106c00d86181c09e6001860a20101b006230390560d80000c2880406a006280e400836001860720b01b000cc039002bd80061c400a206c003075c400836001861920041b000c30390520d800e0e400a406c0030c0e416836
  | 6, 0, 1 => 0x1838a10041b000c1c8016c0d800618051033cc00d86181c81d6001860720d41b000c1c091680d80060e2480106c0030c0e402036001838a02441b000c1c804680d8006181c8011ec0060720049836001838a20101b000c30388080d800c0e052033cc0030c66400806
  | 6, 0, 2 => 0x1870720041b000c3081d440d8006721c80106c0030c0e41c126001870710041b0618400840601c00c0edc0a406c00d8618400a26001861620101b00181c81d480d80060e400b406c0030714400836001870702441b000c1c401680d801b181c80148c0030e0e402036
  | 6, 0, 3 => 0x1006072004c3000c303817e0d8006181c2033cc003072004f836001860720f81b000c1c8017a0d8006181c0803cc0030c0e802036003080144901b00181cd10020d803c0c3038106c30707200419870018e0720041b001c1c8010661800676400a206c0030c74400836
  | 6, 0, 4 => 0x6c30c0e048b000c32290080d80060e400c406c0030702d019e6006c30c0e4023000c31187020d80320e400a406c00307140419e6001918714041b000c303a0020d8043185880106c0030c0e400956001908720041b000c303904e0d8006842880106c0030c82402036
  | 6, 0, 5 => 0x3038122901b009438390020d801b0c1c80168c0000e0e200835001839002501b00181c804480d801b0c1c51002c00d86181c4016012460720041b000d20390020d80061c1c0833cc0030c0e748836001862620041b00191c390020d80068c1c80106c0030a20042036
  | 6, 0, 6 => 0x186076e041b000e28801480d800c0e200a406c0030c20d51036001860122881b000cec390020d8006181c81d06c003072075a036001861008881b000c1c5103a0d8006181c41d06c0030c0e400aa6001a58720041b000c308040601801b0c3039002c0060e0e200836
  | 6, 0, 7 => 0x18607214c1b000c28801440d800618200a206c0030e0e40e836001865220041b00786c30c0e058006144008300c0030c20068836001a80720941b00181c801480d8006181c0839ec0030c0e427036001c80168901b000c303909a0d801b0c3839002c0034c0e400836
  | 6, 0, 8 => 0x181cb08020d800618400a206c003100289a036
  | 7, 0, 0 => 0x1860720041b06181c510020dc0060e400b406d2830c0e400837001838a20041b000c30388020d830c0f5480106e1980c0e400837001860702441b000c30390080da186181c80106e18607200510370c30390020c03b10c30390020dc30c0e4008330f5030c0e400837
  | 7, 0, 1 => 0xd0860720041b86181c8010649c30c0e400ab06e0030c0e0419e6361860720041b86181cb10020dc30c0e41c0106e18607200520370c3198720041b861838390020dc30c0e4009d06e0030e0e400836801860720041b86181eb90020dc356181c80106e186072005a037
  | 7, 0, 2 => 0x618400a206c1860720041af70c3039002941b861914390020dc350181c80106e00607200520360c3039002101b800c303903a0d830c821c80106e00d86181c8016
  | 8, 0, 0 => 0x30c0e400836
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3c38787cffff0001fffc0003fb77800f000000001b3fffffff800000000001e0000c1834686eefc38f0e000000
  | 0, 1 => 0xe3fbf000003c00001fe0000033806773c3c0ff01fe03c0000007f730000f001e003c0000007800000000019dcc0
  | 0, 2 => 0x3c007800f0380001e1f00fffc380000003ffffe01fffffc00006ee03060d1a00000ffcc48988c3400cedd9dcf2
  | 0, 3 => 0xffc3ff87ff0c00cedc000003e7cb979110000fe01fc03c0000007fffffff0001e1f000e3c38787c03ff000000000
  | 0, 4 => 0xc1834686ee0000f001e1b3fc003400680f000fffe0003f003fb77f73fbc70f1e1e0c0c03f407e80f000cedd9dfff
  | 0, 5 => 0xf03fc0000003c0ff01e003c0e3c38781003000d001bb3fc1800006ee03ff0d1a00000ffffffff9300380001fdfc0
  | 0, 6 => 0x3fffe773fc3800e001f03f1c3c787effc3f00fe01fc3fffffff87cffc0fffffe03fffc346fffffffffffffe03c
  | 0, 7 => 0xffc000188c03060d1a01b3f0fc000007f0000ceddffffff1ffc7ff83f038f0e1e003cf1bfc6ff80f3fffffe1bbbf
  | 0, 8 => 0xffc0007f8003c0ff01fe000cfbf7efefeffc0ff001a03cfffc387ffffff8ffe1fff3f0e3fbf7f7ffffffffffffc0
  | 0, 9 => 0xffcc48800003060d1a1a03cc1800006eeffc0f001fe03cf033807f80c3ffff01ffffcf000007ff303c00d01fe03c
  | 0, 10 => 0xc1b3f7e7ffffc0ffddffcfeffffffe773cbffceddffff2000306066efc380001e1f3f0e3c38006cffc6ff1bffbbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaf3d7afafcffffaa95fffd4fcfff77ff7fa0c556aabb3fffffffd55baff3aa95ffdd4c3975eaeeefebcf5eb4162b
  | 0, 1 => 0xffffffd55bafe0aa01fe91454f3a56773c3e0ff01fe93cfceaa57ff752a0f501ea93ca828007aa451538a959dcd0
  | 0, 2 => 0xab3d5afaecfebca081ebf14ffffffd55bac1f55fe016ebffeaa57fff530e5d7a112abab0c48988c3553cedd9dcf2
  | 0, 3 => 0x57c2bf855b0d53cedd154e23c68a1511103e0ff01fe93c0000002aa453ffaa95fffd4af3d7afafcffffaa95556c0
  | 0, 4 => 0xc3975eaeeefeacf56bebb3fc017402ea4f000556a0002bfcfff77ff7f9430a14140c0e83f407ea4f35fdfffbffff
  | 0, 5 => 0xf83fc05500a3e0ff01fe93c2c28205010030c5d6abbb3fc382042eee53ffffff556eb7ceaa5551303ffaa95fffd4
  | 0, 6 => 0x54f7ffe773ec1c00ea01603d3d7dfafeffc1f00fe016c3ffffffffffffe0ff6bfe93ffffffffffffffffffffffff
  | 0, 7 => 0xab0800188c130e5d7abbbbf07c025005b0153ceddbfdf6f8ffc57fa7f2bcf5ebebf3ffbbfdeffeefffffffffffff
  | 0, 8 => 0xffeaa57fff53e0ff01fe93cefbf7efefeffe0ff01fe93cfffffffffffffcffebfff3ffffffffffffffffffffffff
  | 0, 9 => 0xab0c489008270e5d7abbbbfc3975eaeeeffe0ff01fe93cf83b807fa4d3ffff95ffffcfceaa57ff753e0ff01fe93c
  | 0, 10 => 0xd7f7ffeffffff3ffddffdfefffffff77befffeeddffff6c3975eaeeefebcf5ebebf3faf3d7afafcffeeff7bffbbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xce89bfa4b5311be4b2d920c8b2998fe02de9e31d
  | 6, 0 => 0xfcf6bc6af610c9ebf234e078d52f0985cbef90f1c9410d48b726baddb6e2ddb39e8b45489283a9867b769e4a6f50da2966c2c4d15fd6c4a35fce0b3554e35e654c026c32442625c743e694df253500040e0204c6
  | 7, 0 => 0xda8dfe87b16773e685e85c638381e57779675eb66fad8d06
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1bffff
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (13, 77), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (37, 53), (37, 101), (40, 56), (41, 57), (44, 60), (45, 61), (45, 109), (48, 56), (49, 53), (49, 57), (52, 53), (52, 60), (52, 116), (65, 69), (68, 69), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (80, 88), (81, 85), (81, 89), (84, 85), (84, 92), (84, 116), (97, 101), (100, 101), (100, 116), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [5, 13, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 37, 37, 40, 41, 44, 45, 45, 48, 49, 49, 52, 52, 52, 65, 68, 72, 73, 73, 76, 76, 80, 81, 81, 84, 84, 84, 97, 100, 100, 104, 105, 105, 108, 108, 112, 112, 113, 113]
def r2sG : List Nat := [69, 77, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 53, 101, 56, 57, 60, 61, 109, 56, 53, 57, 53, 60, 116, 69, 69, 88, 77, 89, 77, 92, 88, 85, 89, 85, 92, 116, 101, 101, 116, 120, 109, 121, 109, 124, 116, 120, 117, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [57296280639544, 118941409359173, 115574034479192]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdce189fc0ab927ca773bf584e33d087b3
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000003030303030303030303030303030303cccc0000cccc0000cccc0000cccc00033330000000000003333000000000000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc0000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x7321a065321906875321675316065432106
  | 7, 0, 0 => 0x7532106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc003ce473a38c0f0f00fc07e03ff3c00001f800000f803e01f3fc831b8c5c73f0fc3118c8daf33ffffffe000000
  | 0, 1 => 0x3fc0fe07f003000fff8003ffc000001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8007ffd5528a052828c0f0facfea7ef7ff3eb2001fbd554af857e2bf3fc975fad7d73f0fc7339d9daf33fffffff042aab
  | 0, 1 => 0x14c0560420030007ff8002aac000000fbd554
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x328e09ec
  | 6, 0 => 0xc3e03a50aa938d878b6345504f5118b4328aca9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x169
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 74), (14, 78), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 74), (66, 98), (70, 78), (70, 102), (72, 74), (72, 88), (76, 78), (76, 92), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [10, 14, 24, 24, 26, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 66, 70, 70, 72, 72, 76, 76, 80, 82, 82, 84, 84, 86, 86, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [74, 78, 56, 88, 58, 90, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 74, 98, 78, 102, 74, 88, 78, 92, 88, 90, 114, 92, 116, 94, 118, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [59503927253048, 118979962222708, 119118508472394, 55088700083768, 94756076664930]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf29c4c35
  | 6, 0 => 0xfb022fceef1d8f7477c76deb4900c2cb3e6da2db
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155540001555400015554000155540002aa82aa82aa82aa82aa82aa82aa82aa855555555000000005555555500000000aaa00000aaa00000aaa00000aaa0000154015401540154015401540154015402222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa0001555400015554000155540001555400000002aaaaaaa800000002aaaaaaa80000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4671b064271a06627190684627164652106
  | 7, 0, 0 => 0x4627106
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
  | 0, 0 => 0x19bc6678e2f0b80fe01fc03fc1fbc7e78fefffff0001fffc00003c007800ff07801e003f3ff003307e6dbccffffffe000000
  | 0, 1 => 0xe1ff87ff030007f01fe03fc03003fff8000ffc000001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x59bc6678e2f0bd4ff41fdb3fcdfbdfefbfefffffa815fffd54d53dd07b6cff27857eaaff3ff2af32fe6dbccfffffff524eab
  | 0, 1 => 0x61ea0554030002b00be024c030015fa8000aac000000adb154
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
  | 6, 0 => 0xd37497c9c9dcc0d1a2731a4e989b570154c670e047cb630814e06d240ed1bd00
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 74), (11, 75), (13, 77), (14, 78), (15, 79), (21, 53), (21, 85), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 53), (49, 57), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (65, 69), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 69), (70, 71), (70, 78), (70, 102), (72, 74), (72, 88), (73, 75), (73, 77), (73, 89), (76, 77), (76, 78), (76, 92), (80, 88), (81, 85), (81, 89), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (100, 116), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [5, 7, 10, 11, 13, 14, 15, 21, 21, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 37, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 54, 54, 54, 65, 66, 66, 67, 67, 67, 68, 70, 70, 70, 72, 72, 73, 73, 73, 76, 76, 76, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 96, 97, 97, 100, 100, 100, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [69, 71, 74, 75, 77, 78, 79, 53, 85, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 53, 101, 102, 55, 103, 56, 57, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 56, 53, 57, 58, 114, 55, 59, 115, 53, 60, 116, 55, 62, 118, 69, 74, 98, 71, 75, 99, 69, 71, 78, 102, 74, 88, 75, 77, 89, 77, 78, 92, 88, 85, 89, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 98, 99, 101, 101, 102, 116, 106, 120, 107, 109, 121, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [80622734828106, 59577310922037, 56209637005368, 91393468228165, 59508221166901, 124378871511128, 124477601309300, 115582658295896, 119118525315402, 124370767993400, 56278722623541, 94692056381528, 115651447502149, 115582657968216]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 16
  | 7 => 352
  | 8 => 383
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf685af05f5d78a13e17a7bc0df4548b4d7d45b0ed12d4ba09304abb98da3315b8cf978fa8cdb9e197d111a5d7009635a594311d44a219f003701c37120cd8206
  | 7, 0 => 0x29a82673296f9c5828e7344628b48a2f278b7ca5277030e4265d765726041914259602d125490c782457c97323daaaca231151c22304fb0d2290d02820ae55401fdd55ed1caf01861c71e4881c1b4f211bf5e1041be5404a1874ded01815c0da17f731ec179f56e01776e90c166030cc15e1007b13db80c413cca60e137d159a11a581a2110d86001101aadf10c2f5050f4dab8f0e18e35e0d1cb5990d1898a10b9faaee0b5267ab0b37ca880ad222a80abe48610a35e04f0a16031a0a03363809928d3a08ff05a5089a90f107b3f6a5072b8fbc06e6a5af05f3e1be05d95f520538722e0453a716044817e303652a72020acf80012c01f600e3454100bd3370
  | 7, 1 => 0x556ef3b35506e36754357bce53b74a9a52e892b350ffbcde50216f3b50163bdf4f9b58fd4e50438c4e04f6154d3320ad4c83a5fa4ba9c4c84ad8304c4ac391134abd17144a2528ee49dd75b748d96bda48d76590485aadf048471d1645553f88450872be432d4a3a43180e50428bfec1424ae69e406732c93f61959f3ec2225c3dab0aa53d3953f53b8dcaae3b6da7023af7f12a3a12801f39f0b0df377e35a036c2c6103652973f35eb4f82352a871634f5a8ff349b6d7c327dfa053204fa4d318250eb3164e7e8311bb38730ea05063056d599301b0d462fbed9f72fa77c282f996bda2f3605002ea2529b2dfeff862dcef4e22c0bc31d2b895bc02b2ee6b1
  | 7, 2 => 0x875bae168645f255847892e48266625e82649a20816a332c80b062337f6643967ebd748f7e0913087ded75287d2177ed7c4de4f57bf5e21c7be6b32d7b2246947b205a2c7897571876f2570575eb62dc75b65fd37484993f737288607318b35072fb49e77199e6aa70abd6ca6ed9ebf36eabb4126e93a4626e295eb96dbdcfcb6cf2899a6ce793366b34f9f16974e50a67f50e0767607f7d668c1d8965f834e66566451d6418a938627e365561c56d4a61a56128614187b8612176f460da198d60b4ef9f602730d05f57bf115d448e255c6f06355beaa7ec5b2f385c5af9d14a5a3f1ea55a25d20556b5173b56b3e7e056650c99563011c755e5f96d55d15a34
  | 7, 3 => 0xbbc864ccbaf17080b94cd0e8b9113bbdb89a4bd5b6fad843b6a0808bb57b861fb5582c3eb33107d2b2df2d80b25f9167b10fec96af7c2f46af2ac814adbefb81acc4bd5cac65e7a8ac5bd2c7ac2a84c5ab3d6574aa5056b2a9979555a7df69cca74de5aaa668c145a5f12649a5df2d46a458f83ba41cfef3a1ff49c0a1bba7cca14e09a6a0ba5741a03607f49f73db939ef5815a9e522e459d65f69e9aff38ec9a552cae99d39a8b993a63059907b8ee9886f9ef981c1dba97be88cd95cf48e894b35c5a949cb6d393dbdd18937bc7e492cbdb9a91d10b0190faa97290c20f4b9079741d8ff2cada8e8f31768e51afca8d32f147898eedb287ef607b87629a46
  | 7, 4 => 0xe9d2a346e8b96856e73c13c8e668c321e5d3c32de5abbc3ae411372be3fe676ce16b748fe13de105e062fcdbdfd5d471dfc005fcdf358e02de50faa1de096a95dd749ccbdd455094dc3e8f5edc198727dc185a64d9c529f5d969bdaed8c02ba6d8b3a6c1d8ab8c6dd8083958d74b9fccd72631afd42cda16d39c51fed2f06e18d2bdc401d202a09cd008803ecefcf6b9cd2dcdf1ccd5d24dccb0237dcc88d239cc478247cc3dd6abcc32499bcb82671bcb761153cb214f4fc8c84686c825cba5c5ff39a1c5ee990cc56630fac53386e3c53154c8c4a27a40c4198dc8c0c99b53c0684832bf83f7c1bda6d551bd816734bd67066dbd0ec8cabcf52ed7bc5c52a1
  | 7, 5 => 0xff719462fe3e28e3fd9c6aa0fc792c06fc5978d2fb9fd784f7c4f1aef7aedcd5f7ae3510f77d9447f766e720f75ce064f6be1b59f6650233f5c63c0bf47418e3f3643e79f33ec79ef2c866d9f264f621f25253aef25056e8f0b3f493f0771b39ee6744aaee0f2c2aec953893ec1a5c24ec1a55b1eb477ce2eae39d92ea5ac554
  | 8, 0 => 0x2c54b4db2b6276682b61d0852b1fd4852adb030f2a7f57d22a4383fa2a23fcd82a134ad929cf964b292cd5a028d33cda28c93b4a277001772603f20d24582c84242898c8224ab559216a7a5e213adaef20d53b2f2073dbac1f6c42e51f1de2f31e1f0c7f1e0615001cf51ab41bfa5e071b7a5e6c1afe2ed51a69146e19cec22119adf713191da05117beeb92179e925315ecdf7b14e4c638143b447a13e03d4013d5d67113b9b2991398ef50136e7e0312afea601134d98b10cf47f70fd78a7a0f5b4b4d0c3965cf0b0609310ab35a530a7c280e0a7b81a90a6e173a092d7b59072b44210335e21d02c61e3b029f3d030207384501dbcf0801203cb50028e6e6
  | 8, 1 => 0x5709eed656cab3625627727b55b0691a54b439e853af9a6d52ffcd5b52f4ce4052c743405214412e51e8ca484fd860234f3dc68f4c976bcf4c197ce34beff0934982a83a48c49ed048262bfc47aa8650479eb2bf4747e7a84729fcca460f7327451c491b44a1f9124464ac9d4424224d431145a441bedf38416b83fa4129e34b403b100f3e70b6583db6d5af3d6e44253ceb48163c5548163bef7fd43ab9038339def1f9394fb8b438b59803379bce513758d8c136703f89360b2631351f28e73517af4534f241283415ef49340a2dc333fa8a6f3380ffa73320e7c3321af59830f8a7682fa0f73f2ee480802ecb0af82e8161812e5ad0f42de250752d9c2f0a
  | 8, 2 => 0x796de2c778bbf1df78684b4e781bbe887761408c7703944875ae762f7433b9e77432ac4a73d6544573c806ee739aba4d723112c2712eded3712464306ecdba586e6019a66def1a866ddf9bf86dc9ac696c7230226c6fb5386c53776b6c3fb0cc6c2af9786be59fe46bd100ab6ba28d866b6945db6aad1ab56990f250698745fb6905f1de689a8b93668492776633c4bb65a07173648b31c763794d0762e1516561c4ca09619d587e61437d3a612176f460de9ed75ffebdc45f42f66a5ec4e5225e76f40d5e46c38d5df314645d220a4f5cf92bd15cd9d4965c99a7b05c9213c65c09abb45bd7019d5b104e755b03cc9f5abc8ed05a3189ca5a079d6d58afec95
  | 8, 3 => 0xa1893cd7a0996627a0580e3a9fe86e8d9fdffdca9f7083209e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4346a79c975c789c702a6a9ac5a49b9a24df759a1ae87b99563c299953801d98a02c339856c76d973ed5bb971576b39462b9ff93c5d466924c0e4490f3b9b090bff9e98fd5b8278f7e85b78f0d1f5a8e51afca8d9263128d8d8c8c8d7050208cf5db518ca08ee28bfe1f158bf9ac1f8bd5dd3d8af104c38abc432d8a31c075891d8b73890870db88f3d1a2878f7c00873abcfc869920c3863e8dca85a5fba684c7ef068338b34d8335bccb8160916380bf2f2980761e00805cdfa17e439ce07e29734e7b6994847b0410d47a915ed179eed83c
  | 8, 4 => 0xd08ef8b3cee4c0d7ce21b05acdfdc547cd75390ecc498e70cb9ed109cb56f0a8cb0bf4d2caada87dca6f605dca247a61c95ae30ec93813c2c8056c20c7bf2e41c78ef939c749d4ecc6ac745fc5abd254c4c3a943c4724e40c35c2706c31a71ffc25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5be9151c1bceb6dddbca76cc7ba7e2584ba193071b9b6b765b94a71c2b9344ae2b917cd8fb8a6039ab7f3667ab7304f88b6e81122b6b9fdb8b54ee1f2b3a73663b38388a0b2eae545b1c7f7b8b1835a13b12b8a76b0ba412eac0707d9aba72f48aaab0016aa8f5ebaa9167427a7a52599a7451c10a7325707a6132c8fa5e1048ba4bc5e18a3bc95ada2856c09
  | 8, 5 => 0xffa59132fe9888c1fe02d276fcfd74c7fcd07d12fc481500fbd7cab9fbb7c077fba678c4faea3f8cfa3b72c5f921b10ff8213c27f7c4f1aef5fca222f589f083f4e5aef1f43ab31cf2d80fa1f2cdd8a2f28e22a6f0fa02bdf0c94cbfef56e089ef463ff4ee43f5cfec49cb77ec02065cea5ac554e7b46f4be7a23e5ee6c9add1e6b6c017e6666fb2e646e807e60659a2e548998ee5439b84e4fa4eb6e4491768e3e7eb29e24d3f82dffc3c88df7e4a35deea97d0de2301cddd2676c2dba8f6f6db9cc1d4da67937ed92f797bd76b586dd7575791d744e4e4d64c5e49d4f48d21d4950c5cd3dcceafd2ef3c3dd2e7ae7fd170931fd134612bd0a58c92
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b398956eac905a35aa83b7faa11191f4904481bd85e9baae7be7163e6992b6f75c4f4d0e4d8b8bdc475dbbe83dd5d1c130be63352efa422725b09a14227957f719d93785120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000ffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcccccfcfcccccf0f00000f0f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff00000000ffffffff00000000ffffffffccccffffccccffffccccffffccccfcfc0000fcfc0000fcfc0000fcfc00000000ffffffff00000000ffffffff000000000000ffffffffffffffff00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xfcfcccccfcfccccc0000000000000000ffffffff0000000000000000ffffffff0000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0000000000000000fffffffffffffffffcfcccccfcfcccccfcfcccccfcfccccc03033333030333330303333303033333f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 3 => 0xfffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000ffffffff00000000000000000000000000000000ffffffff00000000ffffffff0000ffff0000ffffffff0000ffff0000
  | 0, 4 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffff33333333333333332222222222222222afafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f333333333333333300000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccccccc0000000000000000
  | 0, 5 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccccccccccffffffffccccccccccccccccccccccccffffffffffffffffffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000aaaaaaaaafafafafaaaaaaaaafafafaff0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 6 => 0xffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ccccccccffffccccccccccccffffcccc55555555555555555555555555555555ccccccccccccccccccccccccffffffff
  | 0, 7 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000cccccccccccccccc8888888888888888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffffffffff000000000000cccccccccccccccccccccccc00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 8 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0cccccccccccccccccccc0000cccc0000afafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffcccc00000000ffffcccc0000000000000000ffffffffffffffffffffffff
  | 0, 9 => 0x303030303030303030303030303030350505050505050505050505050505050ccccccccccccccccffffccccffffcccc3333333333333333303030303030303055555555505050505555555550505050a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f00000f0f0000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 10 => 0xffffffff00000000ffff0000fffffcfc00000000fffffcfc00000000ffffccccffffcccc0000000000000000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaaaaaaaaa00000000fcfcfcfcccccccccfcfcfcfccccccccc00000000ffffffff0000ffffffffffff
  | 0, 11 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f00000ffff000000000000ffff000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffaaaaffffaaaa0000000000000000
  | 0, 12 => 0xffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc00000000ffffcccc00000000ffffcccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaffff0000ffff0000ffff0000f0f00000fffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 13 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffffffffff0000ffffffffffff0000000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccafafafafaaaaaaaaafafafafaaaaaaaafcfcfcfc00000000fcfcfcfc00000000ffffeeeeffffeeee0000000000000000
  | 0, 14 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000f0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a033333333333333333333000033330000ffffffff00000000ffffaaaa00000000fcfcfcfcfcfcfcfccccccccccccccccc00000f0f00000f0f00000f0f00000f0f
  | 0, 15 => 0x3333ffffffff00003333fffffffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f50000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ffffff00ff00ff00ffffff00ff00ffffffffffff0000ffff0000ffff0000
  | 1, 0 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fcfcfcfcfcfcfcfc00000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f000000000ffffeeee00000000ffffeeee000000000f0f0f0f0f0f0f0f0000000000000000
  | 1, 1 => 0xff00ff33ff00ff33ff00ff33ff00ff33ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000cccccccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccdddddddddddddddd55555555555555555050505050505050
  | 1, 2 => 0x545454545454545454545454545454543333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f0000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff0000000000000000000055555555555555555555555500000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xfffff0f0fffff0f00000000000000000ababababababababababababababababffffffff00003333ffffffff0000333300000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 4 => 0x555555555555555555550000555500000f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50000ffff0000ffff0000ffff000000000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 5 => 0xccccccccffffffffccccccccffffffffaaaaffffaaaaffffaaaaffffaaaafffffffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 1, 6 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeeeffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000cccc0000cccc0000fafafafafafafafafafafafafafafafaffffffffaaaaaaaa000000000000000000003333000033330000333300003333ffffffffccccccccffffffffcccccccc
  | 1, 7 => 0xffffccccccccccccffffccccccccccccffffccccffffcccccccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaa0000000055555555000000005555555500000000000000005555555555555555
  | 1, 8 => 0xfefefefefefefefefefefefefefefefefffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000f0f00000f0f00000aaaaaaaaaaaaaaaaffffffffffffffff00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeee
  | 1, 9 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 1, 10 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffffffffffffffccccccccccccccccfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000fffff0f0ffff0000fffff0f0ffff0000
  | 1, 11 => 0xffff0000000000000000000000000000fffffffff0f00000fffffffff0f0000000005555000055550000555500005555fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 1, 12 => 0xffff0000f0f00000ffff0000f0f00000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000
  | 1, 13 => 0xfffff0f0fffff0f0ffff0000ffff0000fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000ffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfc
  | 1, 14 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x403120119006051803090807605040301001760403090807166050312011500605040308071461305040312016050403011100605031008070060f03090807006050e030d01006030908070c0060b0403090807604030a080700605030908070660504030201006
  | 7, 0, 0 => 0x2d130504030723700052c0309082b2a700050403090829007001305040328080770005030908271500700260403090807007001305040309012070005040309072500700051b030908010070005030908241500700050403072300227000504030807210070005040301001d20700050312090715007000504031f071e1d7001c1b030908071a7
  | 7, 0, 1 => 0x503350807150070005030931150020700130403090801197001c04032808071a7002d13050309071570013050403080734700050403330807007000403080119001d7000403093207190070005040331230020700050403093007007000504030907001770005032f080115007000503071e2315007002e050403090700700050309071500227
  | 7, 0, 2 => 0x4031209071900700052c030908312a700401c0403090807700030908311519007003f033e080715007001305040309073d7001305040309083c700053b030908072a7000504030924002070013050403093a0770005040339071e00700040308312319007000504030807380070004370309082b00700050336080715007001c04030908311a7
  | 7, 0, 3 => 0x5040312010060004032f080119007000403071e231900700040309071900227000437030908310070005040336070020700470504034608077001c040309071e1a700050403364507007000504033507002070005040308442300700130503080723157000503430807420070004030908241900700134104030908077001c0403093a071a7
  | 7, 0, 4 => 0x13054d0403090770005030801231500700130504033908077000503094807150070004033508071900700410403090801007000403093119002070005040309074c007003f04033e070020700052c0309071e2a7000309071e1519007002d13040309071970005040309084b00700050309084a150070005040308074900700050403480723007
  | 7, 0, 5 => 0x5604030908070070013050309071520700050309082b1500700052c03090807557000504030954070070004370309071e007001305040353090770013050403072320700051b03080723007001305040309085270005040351080100700040309080750007002d05040309310070005040308014f0070004033608071900700050403094e1e007
  | 7, 0, 6 => 0x40309084a1900700050403090207007005f030908075e007000504035d011e0070e5c03090807001a800055b0309080700700130309080715197005a0309080759007000504030123002070005040309075820700050403120801007001304030807231970005040343080100700040309080757007001c04030908521a700050403093207007
  | 7, 0, 7 => 0x50403090865007000503096407150070004030908076300700130437030908077000503080734150070004030908621900700051b03090700207000403080123190070004030948071900700050403241e2300700056103090807007001c04030908011a700050328080715007001305040309084e7000560035d070020700050309011500207
  | 7, 0, 8 => 0x50309073d15007000504032807002070005031f0807151d700050309083c15007000503093a071500700130403090719207001b030908071900700050403073d2300700040309082b19007001305040309311e700056703090807007000504033a072300700052c030908012a7000504030866230070060035d08071900700030908011519007
  | 7, 0, 9 => 0x4030908076c1a70004030907196b0070004032808071900700040309011900207001305040308242370041030908071500700050403073400207002c37030908072a700050403086a230070005040369080100700130504035d08017000504030908076870041040308072300700043703090801007002d130504030907700471305040308017
  | 7, 0, 10 => 0x403093a0719007001305040309087470005040309077300700050339080715007007204030908070070005040371080100700132e050403090770005035d080770007000504031f071d20700040308073419007001305040309086f700043b030908071a7002d05040309010070005040309086e007006d5c03090831007000504033e011e007
  | 7, 0, 11 => 0x3080723151900700785c03090807007001c03090807151a7003703090807002a700770576030908077000e3703090807007006d5c0309071e00700040309073d19007001c04030807231a70004031f0807191d700040375080119007001b03090807001a70005030723150020700040309083c190070005040309084400700050309085215007
  | 7, 0, 12 => 0x504037e080700700040339080719007001305040309011e70005030908077d0070004370308072300700057c030908070070004033e08077b007001305040309087a700050309084e1500700050403011e001d70005790908071500700051b03090807007001305040309450770005040339070020700052c030807232a700130504033e08017
  | 7, 0, 13 => 0x52c0309072a20700030907151900207002d050403072300700052c030945072a700050309311e15007002d1305040309317008104030908070070004030723190020700136d5c0309080770004030908521900700050403311e230070005040309310022700370309080715007001c040309071a207000504030801008070004030908077f007
  | 7, 0, 14 => 0x5030824231500700040309080787867002c03090807192a7000437030907002070005040308010085700043703094507007001305040308011d7006d5c030908010070005035d08011500700050e030d0907007002d05030907150070005040309241e0070005040308078400700050403094e002070005040308018300700820403090807007
  | 7, 0, 15 => 0x8d0403090807007000504035d01002070005048c0908070070005030907158b007001305030908311570005040309071100700050403098a0700700050309086f150070005040336071e0070005040335071e0070013050403083123700050403098907007000504037508010070005040309088800700040309084e1900700050403090866007
  | 7, 1, 0 => 0x4035d08011900700130504032f080170013050403071e2370013050403090722700050403090890007002d04030907190070005048f0908070070005048e090807007000504032423002070013050403090824700040309311e19007003f04033e071e0070005030908741500700050e04032f010070005040309086a00700130504031209077
  | 7, 1, 1 => 0x5040309010022700050309450715007000504031f48071d7001305040336080770005040393080700700130504033508077005c03090807009270005040309089100700050403450723007001305040309312070005033e08011500700051b03090831007000403082423190070013050309071e15700051b0328080700700054d04030907007
  | 7, 1, 2 => 0x5040309089900700050403980807007000504030908970070005040309079600700040309087419007000504030807951d7006d5c03080723007000560035d071e00700051b03093a0700700050309011e15007002d13050403090170013040309083119700133f04033e0807700040309086f190070094052c03090807700050403011e23007
  | 7, 1, 3 => 0x13040309071e19700050403283a07007001305040309084a7006d03090807a2007000503090807a12a7000504030908a00070005040309079f2070005040309089e007009d040309080700700052c033608072a700050479090807007000504033e01002070004037508079c007009b5c030908070070005040309089a00700051b0309071e007
  | 7, 1, 4 => 0x5040307343d007000504030807a5007006d5c0309070020700130560035d0807700050403a40807007001305030908011570004030945071900700050343080115007000503080115001d70005040328071e007001305040308012370004370336080700700130504030948077000503090807a30070004033e08011900700043703090807007
  | 7, 1, 5 => 0x504030d080100700050403090807ad7000503090807acab700aaa904030908077005c03090807a8007000504030908a7007002d0504030907007000503083123150070013051b0309080770047050403080100700051b0309085200700040309011e19007001305040309082b700410403090831007000504030801a60070005040307341e007
  | 8, 0, 0 => 0x560040309070020800052c0403360807008000503090807155e00800b5040309080719008000504030908b407008000503b309080715008000013050403090831700050403093e070020800130504030908010080005040309080700b2800050403090807b100800b00504030908310080005040309af08070080005030908ae071500800050403090807870080005045c03090831008
  | 8, 0, 1 => 0x50403090807b900800050403090807ac00800050309080715001d800050403090807009280013050403090807238000504030908077b008000403093e08071900800131c0504030908078006d045c0309080700800050403090807b8008001c0504030908520080005040308b707340080005045c0309071e008002d05040309080700800050403090807a100800b6050403090807008
  | 8, 0, 2 => 0x2d1305040309070080005040309b7071e008001c0504030908010080005040309b7073d00800470504030908070080005040309bc0807008000504030908bb0700800050403090807a600800050403b309070020800000504033e080100700001305040309071e700050403090831002a80005ba040309071e00800050e040309083100800600403090807190080005034309080715008
  | 8, 0, 3 => 0x1305045c030908078000504030907001d208007713050403090807800050403090807c20080005c10403090807008000005040309011e0070005040309c00807008009b050403090807008006d0503090807150080005bf0403090807008000403b3090807190080005040309be0807008000504030d090807008001305040309bd08078001305a904030908078006d050403080723008
  | 8, 0, 4 => 0x5040309083119008003f0504033e08070080005032f0908071500800c313050403090807800052c040309082b0080013050476030908078000e410403090807008000504030908311500800006d5c030908070070005ba0403390807008003f0504030908310080013b005040309080780005040309071e002a8000504032f08072300800aa050403090807008000504031f094807008
  | 8, 0, 5 => 0x504030801001d70013050309080715008006d05040309070020800b5050403350807008003f05040309083c00800b005040309080100800130504030908b707800050403090807005580005045c03090801008000403090807195900800130504030807230080005040309080770008000504030908079500800040309080719001d80013050403094608078001305ba04030908078
  | 8, 0, 6 => 0x50403083123007006d04030908071900800130504030908072a800052c04030908310080005040309071e1900800050403090807a80080013050e0403090807800050403c609080700800050403c50908070080005040309071e15008000504030908070058800001305040309080170005043b030908070080005040309c40807008003f05040309071e008000504030908076c008
  | 8, 0, 7 => 0x50403090831001a8000504ca03090807008000005040309082400700050403090801002a800050e0403090801008000504030908ae070080000050403120907007001c0504030807230080004032f09080719008001305040309070020800050309c908071500800c80504030908070080000050309083115007000503090807154200800050403c7090807008000504031f090831008
  | 8, 0, 8 => 0x504031f09071e0080013050403090807158000504030908074f008001304030908071900800050403090807cc008000504030908075e0080005cb040309080700800000504032f08010070000050403071e23007000005040309070022700133f050403090807800055c03090807002a8000503090807231500800052c040309071e00800050e5c03090807008001c050309080715008
  | 8, 0, 9 => 0x5d10403090807008003f05040309080100800050403bd080723008000403090807190086800000504033608070070005d00403090807008000005040335080700700000504030931002070000050309071e150070005040309cf0807008001305040309080719800002d130504030907700ce0504030908070080040050403090807008000504035109080700800cd050403090807008
  | 8, 0, 10 => 0x5040309072300208000004030908311900700b005040308072300800003f04033e080700700050403090807590080005040312090807008001c05040309070020800050309bd0807150080005040309d3083100800056004035d0807008000504030908011500800050403430908070080005045c030807230080005d204030908070080005040309071e001a80005040308072300808
  | 8, 0, 11 => 0x4030908072319008000504030908d50700800050403090807a200800130504031f0908078001c04030908071900800d405040309080700800001305040308072370005ba0403080723008000504031f0807001d80013052c04030908078000504030807238300800b005030908071500800050403095d071e0080005041b0309080700800055c03090807150080005040309080119008
  | 8, 0, 12 => 0x5d8040309080700800050e0403080723008000504031f0908010080005045c03090700208000005040308012300700130504030908071a800052c04030908010080005030908b707150080000040309071e19007000541040309080700800050403d70908070080005040309d6080700800001305030908071570005040308b70723008002d1305040309080780005ba0309080715008
  | 8, 0, 13 => 0x5ba040309070020800b505040309071e008000504036909080700800050309080715002a80005dc0403090807008000504db0309080700800050e03090807150080013050403095d0807800040309bd080719008000560040309083100800471305040309080780005da040309080700800000560035d0807007000005030908011500700d905040309080700800050403080723002a8
  | 8, 0, 14 => 0x1304030908071970005040309080700868001c0403090807001a800ba040309080719008001305040309d30807800aa13050403090807800050403093e071e0080005040309b70700208050e0403090807001a900b0040309080719008002c04370309080700800050403090801001a800045c030908071900800050403090807dd00800001305040309072070000051b03090807007
  | 8, 0, 15 => 0x50e2c03090807008000504030907002a2080005040308072319008000504032f09084a008003f0503090807150080004030908b7071900800000504032808070070005040309710807008000403090807199c008001c0504030908071a80005040308072315008000560040309071e00800000504030901002070005030908071500ab800de050403090807008003f050403080723008
  | 8, 1, 0 => 0x504370309080700800000504031f08071d70013050403093e0807800050403b309071e00800040309080719002a8000e0403090807190080005040309080700df8005f050309080715008000004030908011900700040375090807190080013b5050403090807800050309080715190080005040309d3080100800000504030807340070005040309c9080700800052c03090807002a8
  | 8, 1, 1 => 0x50308072315007000504031f09087400800050403090719002080005040309071e001d80000410403090807007006d05040309083100800052c03090807150080005e10403090807008000504031f0807230080013056004030908078000504030907150020800050403090807e0008005a040309080719008003f05040309070020800052c040308072300800045c03090807001a8
  | 8, 1, 2 => 0x50403080723a6008000503090807ac15008000504032f09bd070080013050403b3090807800e305040309080700800056004030908010080005e20403090807008000504032f09083100800052c04030908072a800050403080723001a8007705040309080700800040309080715190080005040309080700808003f0403090807190080005031f090807150080005a90403090807008
  | 8, 1, 3 => 0x504031f09070020800040309af08071900800000504030723002070004030908078719008001305040309083100800052c0403090700208006d05040309071e0080005040309080783008000504030908e60700800c305040309080700800052c040309450700800050476030908070080005040309e508070080005040309080700e4800050309080715001a80000050403390807007
  | 8, 1, 4 => 0x504030907001a2080004031f090807190080005040375090807008000004030807231900700050403d3080723008002c04030908071900800e805040309080700800001c04030908071a7001c051b030908070080005040309080700858000005030907150020700130504030908071d80094050403090807008000504e7030908070080005780403090807008000503095d080715008
  | 8, 1, 5 => 0x55a040309080700800040309080719001a800050e04032f090700800b50504030807230080005eb040309080700800050403090807009f800136d0504030908078001c05040328080700800050403095d07002080005040309080700ea8000005040309084e007001305040309071e0080000052c030908072a7000003090807151900700050403090807e900800050309d3080715008
  | 8, 1, 6 => 0x503093e080715008001c050403093a0700800ee05040309080700800ed050403090807008006d0504030908010080000040309071900207000560040309086f008000005040309311e007000403095d08071900800130504032f09080780005040309080700ab80004030908bb071900800b50503090807150080000043703090807007001c05040309083100800050403ec090807008
  | 8, 1, 7 => 0xb50504030907002080000050403082423007000504030908f10700800f0050403090807008000504032f0908010080005040309071e2300800040309d308071900800056003090807150080005ef0403090807008005f050403090807008001c05040309071e00800000504035d0801007006d055c0309080700800002d05040309070070005600403080723008
  | 9, 0, 0 => 0x504032f0908070086d050403090807008050403090807001d8050403b309080700805600403090807008050403093e0807008b50504030908070080004030908071900705040309d3080700800050403090700207050403095d0807008050403090807001a8000503090807150070504031f09080700800050403080723007052c0403090807008
  | 9, 0, 1 => 0x50403090807150083f050403090807008050403090807002a8050e0403090807008000504030908010070504030908b7070080013050403090807705ba0403090807008b005040309080700805045c0309080700805040309bd08070080005040309071e007050403090807230081c0504030908070080005040309083100713050403090807008
  | 9, 0, 2 => 0x5040309080719008
  | 10, 0, 0 => 0x50403090807007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 52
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
  | 0, 0 => 0xe070603987039039b365bb3333edfe0007ffe00000001ffffe00001ffffffc00000003ffffffff0000001f8001fff80001fff800007ffff8003fc00003fc000003ffe03fffc3e000007ff001df7e0000001fe01e000000000000000000cc06ccc00fa7ffffffffffffe000000000000000
  | 0, 1 => 0xfc0000003fffffffc0000000003ffe0007ffe01df7fffe3ce7fffffb800003ff800003ff800000fff0f0007ffffff800000007fffffffff8000000ffffffffffffffffc00000001c1c01fe3e1ffe01fc0f801fe0300e0e3f00e0f03f00fe07cff00fe600001c7c0077dc7c78f39f87866e
  | 0, 2 => 0xffe003be0000000000000007ffff80000000000000001ffffffc0fffc000ffffc000fffff00000fe07071f807078007f80fc1807f80c0000000000000fffffffffffffff800007ff001df7ff1e3ce7ffe1fbbffffc007ff1040070e18c000f02200f8ff800f87ff8000fc1ff8078c
  | 0, 3 => 0xffffffffffffffc03f81f3fc03f9fffff8e0ffe208e0e1c3181e1e6440e0e3f00e0f00000000000000001fffffffffffffffffffff8000000fc000fffc0000fffc000000000007ffff80000000000000000000000000003fffffffc00000000ffffffe07ffe0007fffffff800007ffff80
  | 0, 4 => 0x706000070390003365bb3003edfffff800000007fffffffe00001ffffffc707ff1040060c10c0c0c323f8f8e07f8f87e07fe6ff7e67ffdffc7c703fc7c3f03fc07e0c03fc067ffff8e0ffe208000000000000003f1f1c0ff1f0fc0e60190200cc01000001c7c0077c000000000000000
  | 0, 5 => 0x3838ffe383feffe3ff9ffffc3ff8000071f001df7ffffffffe1e19b8000038f800efbfffffffffffffffffffffffffffffff800007ffff80e0706039870390398000033333c07e0007ffe0000000000000000000381c180ff1f0fc0e6cd96eccfffbe07071f8070781f807f03e0000000
  | 0, 6 => 0xfffff00000000fffc0000000000001c1c7e01c1e07e0000001fe01e000e0e000000003f00fe07ccc00fa607071f80707800006603666007d3038f9fc038fc6fc03f9bf7fc03fb800007ffe01df71f1e3ce7fffffb87e3e7f19e3f1bf1932691333304800001c7c0077dc7c78f39fffffff
  | 0, 7 => 0xffffffc0383c0ffffffffffc03f981c1c000000007e01fc0f80000000000038f800ef80e0c1862c0c0c95c0e0c0000000007366cb766007d3ffffffffffffffffc000000000000000071f001df71f1e3ce6000000000003f0000003f00cc06cff00fa7f8f8e07f8f87e07f80fc18000000
  | 0, 8 => 0x3838fc0383c0fffffffffffffff80000000000007e01fc0f9fe01fcc000038f800efb8f800000f0f0c01f8e0c07f8e07207fe6cb7667ffdb03ffffc03fffffc03ffffffc03ff81c1c0001c1e00001fc0f800001cff000000000003ffff1e73000000000001fffffffffffffffffffffff
  | 0, 9 => 0xfc7c7001c7c01001c00600003c0001c1c7e01c1e07e00640206600080000038f800efbffff1e73fffffddffffe383ff8823800700607801911f8f9fc0383c0fc64c9a44cc00100000001c0001c01c19b0dd9981f6ff1f1c0ff1f0fc0ff0000000ff00000001c7c0077dc00780387800662
  | 0, 10 => 0xffffffff000000003ffffc07fc1c000000007fffffcfe0000003f0003fff00ef800000000000000000001c7c0077dc7c7fffff87867f00000e3e003beffe3ff9ffffc3fff038301cc381c81cd9b2dc00000000e0e38f800efbff8ffe7ff0f0cdc00001fffffffe0007fffffffffff
  | 0, 11 => 0xfffff0003ffffffffffffc00003f81fff800000000001ffffe000000000003f0000003f0000000ff00f01f800000000001fff800000000000fc000fffc0000fffc000033333c07e0007ffffffffffe00001ffffffc00003fff0000000000000fffff01f8e0dfff8e072000000000000000
  | 0, 12 => 0xfc000fffc0000fffc00003c3c3007e3e381fe3e1f81cd9b2dd9999f6f81f1c0e61f0fc0e6cdfefccccfbe000000000077dc7c78f39800006e00000fffc03be000000003fffff70000001cc381c8001980d99999f6ff0003fff00003fff00000ff00f01ff071ffff0781fffff03e7fffff3
  | 0, 13 => 0xe000003980000039b301b33333e9f038301cc381c81cdfffff9999fffffffffff00003fffffffffffff000000000000000000000007ffffff00000e3e003be000000003c3c3377e3e381cc381c81ff9bfdf9999f6c0e0e000000003ff8ffe7f0000001f8e0dfff8e77e000000000000000
  | 0, 14 => 0xfc000fffc0000fffffffffffffff80000000000007ffe00001ffffe000e0e3fffffffff00fe07cfffffffc0e0c0730e0720006603666007d3fffff1c1ffc411c1c000003c3cc07ffff800000007fff9b2dc00000000e0e3ff8e0ffb8f8f1e73f0f0cdc00f8e0000f87e00000fc1800000c
  | 0, 15 => 0x3fffffffffff000038633ffffff81c1c7e01c1e07e33fcdfbfe67fdc0fffc000ffffc000fffffffffffff8001fff80001fff800007ffffff0000003fc7c3f00000000003fc06000000000000001cd9b2dd9999f6c0fffc000ff000000fffffffff0f9ffffffff80001fff800007ffff80
  | 1, 0 => 0xfffffffffffff000000003ffffff800007fffffff80000000000000000e0e3ff8e0ff8000000000000001f8f8e0730e07207f80fc18066008fc00003fc000003fc0000003fc007ffff800000007ffffc0f80000003f1c1800000003ffffdf7f0000001f8f8e07f8f87e000000000000000
  | 1, 1 => 0x3fff0003fc410003ffe33fffc3e81fe00001fe000001fff01fffffffffffc00000003ffff1e73000000007f800007f8000007ffffffff87f00000e3e003be0003c79cc0000370000071f001df71ffe3fe7e1ff9b8000038f800efbff9f3ef3f3f3cdc3f1f3f8cf1f8df80190081980020
  | 1, 2 => 0x3838fc6383c6fc60c9844ccc0127ffff8e0ffe208e0e1c318000000000000000000000ff01f8300ff01807ffe0007fffffffffffffffffff03838fc0383c0fc03f81f3ffffffffffffffe000000000000000000007e3e7f19e3f1bf19326910000001f8e0c0730e07207366cb766667db
  | 1, 3 => 0xff838ffff83c00000000000000007e3e381ce3e1c81cf9b3dd999ff6fffffc000ff107ffffffff000002200001f8070780000000007f807f3ffffffffc0000ffffffffc0000007038301cc381c81cd9b2ddffffffc7e0e3f19e0f03f1932010333304007071f8070781f807ffffff807ff
  | 1, 4 => 0x1f8f9fc678fc6fc6400000cccc007e3e38000000001fe03f060000003f1c180ff1c0e40ff0190200ff01007071f8cf1f8df807f03e7f99ff703fff0003ffff0003ffffc00000001fffffffffff8001fffffffffffc0000000000000000fffff00000ffc0e0c0730e07207fe6ff7e67ffdf
  | 1, 5 => 0xffffffffe3e3c79cffffffff1fff81cdffff81cdfffff9999ffffe0e3fffe0ff8000000000000001ffffffffffffe0007ffff800007f03fff0003ffff0000000000000007ffff800000007ffffffffffffffc0000000000003ffffffff0000000000000007fffe00000000000007f
  | 1, 6 => 0xfffffffffffff039b365bb3333edffffff1fc39dfffffffffff9f9fffffffc0e61c0e7ffffffffccccfb7f8001fff80001c7c000007878600e3f3eff9bf3f9ff9bfe5fbff33fdfffff81cc381c80000000000000000fffc000ff1040000e18c0000023fffffc7c0077dfffffffff87866e
  | 1, 7 => 0xfc000e3e003beffffc79cfc3c3377e0007ffe01df71f1e3ce7e1e19bb81c1b8fe1ceff8fefdf7ffcfcffffffffc7c0077dc7c78f39f87866ee0706ffffffff039b365bbfffffffe3837ffe381cffff9b2ddfffff6c00003f19e3f180000000033330480000000000001f8c993489999824
  | 1, 8 => 0xe3f3efffbf3fffffbffdfffff3fffffffffffffffffcdff2fdff99fefffffff00e0f03f00fe07cff00fe7f8001fff80001f80000007f80780e070603987039fffffffffffffff800000e0ffe208000000001e1e647ffffffffffffffffcd96efffffb7fffffffffffffc7f7efbffe7e7ff
  | 1, 9 => 0xfffff00000000fc03f81f00000007fffffffe01df7fffffffffffffbbffffffff1c0e7fffffffffffffb60000000000000383870c60787991fc70603987039ffff365bb3333edfe00071f000007ffe00001e1e18000ffff8f8fffff8f8ffffff0f0cfffffffffffffffffffffffff807f3
  | 1, 10 => 0xfffffffffffffffe3ff9ffffc3ffffffffffffffffe0000001fe01e03ffffc000000038f8f1e730000001fffffff37e7f3ffffffffffe67fbfffffffffffffe3e3c79cfc3c3377fc1c7fffc1ff7fffffcffffffffff1c1800000003fffcd96e0000001ff071fff80001fffff03e7ffff80
  | 1, 11 => 0xfc000000000000000000000000007fffffe0000007fffffffffe01e000e3e4000e3f18000326910000049ff07000000001fffff03e0000000fc00003980000fffc000033333c07ff9f7ffff9fcffffff2fdfffffeffffffffffffffffffffffccccfb7fffffffffffffffff8f39fffffee
  | 1, 12 => 0xfc000fc000000fffc00003fc03c07ffff81cc381c81cd9b2dd9999f6fffffffffffffff00fe07c0000001ffffff8070780000000000000000ffffffffffffffffffffffffffc07e3837ffe39dffffffbeffffffffffffffffffffffffffe07cfffffe7f8001fff80000073000006666780
  | 1, 13 => 0xff838ffff83c0fffc00003ffffc07fffffe01c1e07fffffffe0000003ffffffffe0f03fffffffffffffe7ff071ffff0781f807f03e7f807f3ff838fc0383c0fffff81f3fc03f9ffffff1f001df0000000000000003ffffc000000000e6cd96e0000001fffffffc707fdfffffffffff87ff
  | 1, 14 => 0x3f1c1bfff1c0e40e6cd96eccccfb7ffffffffffffffffffffff87866e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0f0e2798f0f9279b365bb3333edff2507fff24004920000015555403ffffe49000893ffffffff5555501fc941fffc9001fffab5d27ffff8093fc04937fd124937ffe03fffc3e378b9fff58bdf7f65ee8efff41fb90283092228324922cc06ccc00fa7fffffffffffff24854a2dd55557f
  | 0, 1 => 0xfe4a09241b5dbfffd5ae9155557fffaf9ffffafdf7fffeffeffffffb9b8083ffa80003ffa56a24fff0f00036bedb7c944800054a2dd555500000006dbffddb6dbd5ae93ffffffa5d1e489a2f097e45fc0f8ab54a312e8f3f22e8f27f22fe07cff00fe64a2a7c7c22f7dc7c78f39f87866e
  | 0, 2 => 0x6f173ffeb17be92428514eaa82b77ffffc92001124921528b6000000006d7c0006dffc000a945b00000fe97479f9174793226d45ec552ad7300000000000006dbd5ae91555540378b9fff58bdf7ff5efcefffe1fba43a300053a10400508188000f022942c7f914286df912ba13ff8078c
  | 0, 3 => 0xffffffffffffffecbfd1fffeabffed7560e0f74208e0e1c3181e1e6452e8f3f22e8f26400a8058aa00ae7fffffffffffffffffffffffffffffe4a0fffe4800fffd5ae93ffffc07ffffc92001124921528b6000000000001b6fff76c00000000aaaaafe036be00036ffedb7fffffaaaaaff
  | 0, 4 => 0x40b0e2488b0f9248b341bb3003edfffffc92001127fffffffeaaaaa036bab0707ba1045060c10c0e0e323e9f9e4ff9f9fe4ffe6ff7e67ffdfb45c303745c36037407e0c03fc066d7560e0f74208800100101414446d170c0dd170d80d401d0300ee0184a2a7c7c22f7d04850a29d05046e
  | 0, 5 => 0x6fb7fffebb7ffffebff9ffffc3ff928a9f1f08bdf77ffeffefebebbb89454f8f845efbbfff7ff7f5f5dddffffffffffffffffffffffffffffe0f0e2798f0f9279b365bb3333edff2507fff2400492000001555540383c389ef3f3ec9e6cd96ecceefbe97479f9174793f917f03e7f807f3
  | 0, 6 => 0xfffff92400224ffffffffd55554025d1e7e45d1e4fe45fc0f9fe01fcd2e8f2d2228b27f22fe07cdd00fa697479f91747936917603e77007f34ba7dfc8ba7cffc8bf91f7fc03fb928a9f7ffafdf71f1e3ce7f5f5db87c3c7619c3c1b6193269133330484a2a7c7c22f7dc7c78f39f87866e
  | 0, 7 => 0xffffffecba3edffffffffffd57f9a5d1e480001007e45fc0f8aa00a009454f8f845efa8f0e1c73e0e0cddc1e1c4d1141d24f366cb766227d3ffffffffffffffffffffffffffff928a9f1f08bdf71f1e3ce7e1e19b92a8b3f22a8327f22de06cff00fa768b8606e8b86c06e80fc1807f80c
  | 0, 8 => 0x4ba3cfc8ba3c9fdbffaff3fd57f980000000000003644ac048aa00a009454f8f845efb8f8f1e73f0f0cdde9f1c4ff9f1f24ffe6df7667ffdb4bb7ffc8bb7fffc8bfd1fffc03ff80d0e0000d1e48001500b000001cffd7ce49000893ffff7ff7555550000000db7ffbb6db7ab5d27ffffff
  | 0, 9 => 0x9048000144800001400600003c00058186c0181806c006402066000809454f8f845efbbfff7ff7f5f5dddb5d58383dd0823810700607851911f0f1d8430304d864c9a44cc44103058713c4587c93c59b0dd9981f6ed170c0dd170d80dd01f8300ff0184a2a7c7c22f7dc5878a39f85066e
  | 0, 10 => 0x6dbffddb000000002aaaabffffffc92001127fffffffeaaaaa03fd7cffffd7efa490a1453aaaaadc4a2a7c7c22f7dc7c78f39f87866e25153e3e117beefebdf9dfd7c3777078713cc787c93cd9b2dd9999f6dbedffcf845efbffaffe7ff5f0ddc00000db7ffbb600000000555557f
  | 0, 11 => 0xfffff9241b7ffffffffffd55557f80daf800001120001528b6000000128083f2280003f2256024ff00f01fc94124800001fffab5d22aaaa80fe4a0fffe4800fffd5ae93ffffc07f2507ffffeedfffead749ffffffc00001b6f9200000000000aaaaa01fdf5dfffdf1f324844825555555b
  | 0, 12 => 0xfe4a0fffe4800fffd5ae93ffffc07a7e793fe7e7f93ed9badf99ddf7f83d3c9e63d3fc9e6cdd6fccccfbe4a2a704822f7dc7c78f39a82826e000006dbf5d9a000000002aaaab72050612cc786c9245980d99911f6ff9283fff92003fff56ba4fffff01ffd79ffffd793fffff5fe7fffff3
  | 0, 13 => 0xe0e0c2798e0c9279b325b33333e9f078713cc787c93cd9b2dd9999f6fffffffff92893fffffffffffff00000000000000000000000000000025153e3e117be82428514e8282377a7e793ec787e93ff9bfdf99bbf6dbedfe49000893ffaffe7f5550501fffffffffffff24854a2dd55557f
  | 0, 14 => 0xfe4a0fffe4800fffd5ae93ffffc0000000000000036dead748aaaaa012e8f3f6ffff6ff22fe07cffaafffc1e1c4f31e1f24d16683766447dbdaeac1c1ee8411c1c386303c3cc8fffffc92001127fffffffeaaaaa01bedffffaedfffcf8f9e7bfaf0efe002860000286c00000a01800000c
  | 0, 15 => 0xa0c6dbffddb000020022aaaabfa5d1e7e45d1e4fe57fc5f9fe23fcc06d7c0006dffc000a945b00000fffc941fffc9001fffab5d27ffff800000001345c1200000000002a806205061244506492cd992d99889f4e4ff7d24dffcd924dfffdbffff0f9ffffffffc9449fffffffffffff80
  | 1, 0 => 0xfffffffffffff9242a516eaaaabf8000036dffeed80000000155555fdbedffffaedffe490a945baaa0aff68b8606a0a06806e80fc1806e808b448003744800037402e0003fc007ffffc92001127fffffffeaaaaa03ffffe49000893ffffffff555550168b8606e8b86c04800a01805500c
  | 1, 1 => 0x93fcc4937fd534937ffe23fffc3ec9fe0249bfe89249bfff01fffe1f3ffffe49000893ffffffff555550127f80926ffa24926fffc07fff87c25153e3e117be82428514e828237128a9f1f08bdf71fbe3fe7e1eb9b89454f8f845efbaf9f3ef3f1f1cdc3e1e3b0ce1e0db08192089991024
  | 1, 2 => 0xf071d8630706d860c9844ccc0126d7560e0f74208e0e1c3181e1e644000000000000004d00b800055000036be00036ffedb7fffffaaaaaff4ba3cfc8ba3c9fc8bf81f3fc03f9fffffffff25124921528b755554007c3c7619c3c1b619326913333049fdf5d6fb1e1f36fb66cb766667db
  | 1, 3 => 0xffebcffffebc99242a0162aaaab9f87c713ce7c7c93cf9b3dd999ff6fffffe49028997ffffffff555552200000d9174392000000005500573ffffffffe4a24fffffffffffffc07078713cc787c93cd9b2dd9999f6c7c2c3619c2c0361932290333304097479f9174793f917f03e7f807f3
  | 1, 4 => 0x1f0f1d8670f06d864c9a44cccc125a2e18120001201ba03f0600aa002d16080dd160c00dd01b8200ff01097479f95f5f97f917f03e7f917f701b5f0001b7ff0002a516c00003f80dafb6dfffff8001528b755555fc0000000000000000000000000001c1e1c4f31e1f24f7e6df7666efdb
  | 1, 5 => 0x25153efffffffe3e3c79cfebebbff0faf93ccfbff93cddbaff9999fffffffffffffffe490a945baaaaafffffffffffffff24854a2dd55557f01b5f0001b7ff0002a516c00003ffffffc92001127fffffffeaaaaa000000000000001b6f56ba455555000000000036bb600000000000007f
  | 1, 6 => 0xfffffffffffffb7dbb75ffbbbbffffffffbfcfbffffffffffffbfbfffffffedf63cbf7ffffffffddddfb7fc941fffc9001e7c285107d7d700ebf3eff9bf3f9ff9bfe5fbff33fdfffffdbec797ec921528b7111156c0283000028104000080080000023fffffe7c22f7dfffffffffafaeee
  | 1, 7 => 0xff5f3f3e117beffffdffdfd7d7777faf9ffffafdf79f1e3ce7f5f5dbb97d7f9fe7dfff9fefdf7ffcfcffffffffe7c22f7de7c7cf3df87866ee0f0e6fbffdfb279b365bbbbbbffff7d77fff7c7cffffbf7ddfffff6c00001209c34080000000022220480000000000000904891400888800
  | 1, 8 => 0xeff7ffffbf7fffffbffdfffff3fffffffffffffffffedffaffffddfffffffffb2e8fb7fb2ff47fff00fe7fc941fffc9001fd92b0127fd5780e0f0e2798f0f96fbf7efbb7777ed80000060f74208000000001414447fffffffffffffffffffffffffffffffffffffffffeff7efbfff7f7ff
  | 1, 9 => 0xfffff92400224fecbfd1fd5401407ffffffffafdf7fffffffffffffbbffffffffbebf7fffffffffffffb60000000000000183830c20282880fefaeb7d8f0f9ffff7efbb7777edff25079f000007ffead749ebeba0096d7f8f86dfff8f8f9e7bf0f0cffffffffffffffffffffffffffffff
  | 1, 10 => 0xfffffffffffffffebff9ffffebfffffffffffffffff65fe8ffff55fffffffe49000893cf8f9e7b5050401fffffffb7e7fbffffffffffeeffbffffffffffffff3e3e79efebebbfffffffffffffffffffffffffffffffbeba49000083fffdfbee5555501ffd79fffc9401fffff5fe7ffff80
  | 1, 11 => 0xfe4a0924000009240000000000007ffffff6501127fffffffffeabe000414400041c18000204110000049ffd7924800401fffff5fe2aaaa80fe4a0b7d84000fffd5ae937777c07ffdf7ffffdfcffffff7fdfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 12 => 0xfe4a0feca0000fffd5ae93fd57c07ffffdbec797edbeddbaff9999f6fffffffffffffffb2ff47fffaafffffffffd9747db24854a2dd500573ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc941fffc90016fb224927777780
  | 1, 13 => 0xffebcffffebc9fffffaff3fffff9fffffff65d1f6ffffffffffeabfcffffffffffafb7fffffffffffffe7ffd79ffffd793fd97f03e7fd57f3ffebcfecba3c9fffffaff3fd57f9ffffff9f08bdf4921528b741411bbffffe49000892df6edd7f4444501fffffffd76ffffffffffffffafff
  | 1, 14 => 0x3fbebbfffbe3e6df6cd96eeeeefb7ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 242 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 242 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 242 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 242 then wireAt i else 0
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
  | 6 => 8
  | 7 => 395
  | 8 => 494
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf369523ae350f8e0adeb76be7d3f109f406b178129a8267329820c4e11cc76e7
  | 7, 0 => 0x2c76e7bc2be875e42b6264c42a593dad29e3487529689b0728a985ec28124cda2773b8db27658a0526bde4b62650a4c825b09a1425a9658c252993fe22ee679722c1d5fb2273fc4021b89a862192358f20daacc32095c4822086e9f01f2938451e61d3371df8bd821ddffadb1cadccc41bd7173a1ba3207c1b56186d193520121931313f175808f017291e9616d9da46165ad6cc16144a301557faf4153e33c314e9bf2214a2713212373fbc12244500122291eb120d0f3e1105c6a50ffd77280f16690c0e150fb00d69f8b30d3721ed0ccb350e0c51f0e90ae5072209380fd408ec05ad077c0398076ca8b504efe59204c274a204bc783904597f0c039d8bc8
  | 7, 1 => 0x5d2738d75c9213c65c8581a55c6bf9a15bd7019d5bc1c96e5ab41cee59b96e7759b2f5d358ff5b2157896fd0577cac4657105f8757070c4f566cd1dc5627727b53fe502252ffcd5b522f72ed51f7db0251b27c0b4f9dc3754f3155844f29e0d14d5727714cb89b3b4cafc42b4b5bdbda48eba98648a074f0487a7262468b8dc146250cd2446036eb43fe0828421a610e40f254fc4062af31404389864014f5ea3ea5f0a53e06d4c33df1af803da1925e3c1464d73a049dd639170b0e385310873757743e37235dc335e429ae35d2ac59347febe2331534613293c93d328181fc32607e9c30e893b330be63352f4f3ae72e51cea52e17c79a2dc2b55f2cc663a7
  | 7, 2 => 0x8f1c361b8f0d1f5a8ecc3aa18ec5d16a8e112fb38df3f5888d55ab458b02c9b08abe55c88a6c67b388cdb77d88b7e00c85ab29b3857a9b8085325e8685070f14848f91948422344c8312992882af60f1811dfcd68114bdd57fd5d1077f7740317e1641fe7e09bf007d65015a7d475ee27d0a8db37bc4c7417b92d5907b040a53786ac26e782763937567283f753cd87c74ae44da72311bb1719cff2c70e818fb708c04e07086f366705096566f32ed236d5cf94d6cf2dada6cd6c8606bc734426af397156ac05b686a7398016889e07365a0717364e7d4c563e0daa3639ff5ea6351ed8062ccf2c462a06cac610723525fc444005ef28c9d5ee901c75e050166
  | 7, 3 => 0xb5f12616b578de4eb55bb435b4b86120b4098ec8b398956eb2de4f3db1d6f7a8b096b845b03607c1b028fdf2afc067caafa095e0af6debc9aec2a81dac49ce91aafa63baaa6b152daa1f6845a9be5ca7a92d13a9a77f0b74a6daaecca696b787a5b70c88a4c3c76aa4a9a228a476667ba454e127a2d4b0bba2d128c4a249654ba20951b7a13bc272a11191f4a0aa0458a00a0aa49e9ddfd89e57715f9dbfc3e49d75008d9d54cd779d1992669cf576d99c797e4c9c7142539c5677bf9c542b6c9c16ef6f9b69b2ca9abd2e659a9a9c9d9a0a5e8b98d5e95c97bb0c7997acbdb196ec295d96c78a5793d1fa3b92f18f69928f37499113a2ba903084ac8f212ce3
  | 7, 4 => 0xdbef145fdbbbd8b2db8828b0db57c61adb125583daf1cd85dac79d07da600f6bda208f12d8c49050d7c9d0fdd6cf9d79d69e9c4fd633f60ad600ba5dd5fe0f03d4a27a0dd4a25d6ad4740a49d40d082cd10a9143d02833bacf1008b0cf007eb0cde0cba1cdb88d33cd679067cd3d5fe9c9e68fbfc9d6be69c994b0ecc952a32ec945605bc91f10f5c8b97133c8677298c7739a62c639282cc61e73d1c547502cc4e94653c47e605ac41ba014c3d239f0c18604b2c16ce0f6c1609695c11c134cc07bc497c03691f8bfee87bcbf6134c6bea24833bb8b5491bae5d9d9b9375b9fb9344ae2b9012b50b7ae08a2b7abe818b78e6097b7103733b678c9cab6783b91
  | 7, 5 => 0xfaa06856fa98be21fa6d2ca9f9ff19d6f9a492cff95093e6f905cab7f8fb96eaf8534844f6a6a6fdf5ef30d3f4c76597f494a606f256d183f24d3dedf20090f0f1ee5b8bf1cc1a80f16413b5f0efa983f0eb88a8f02e46a4efa026ddef5f6388eefdf988ee9f484bee5c41c7edb1d2a7eda1b045ed853575ed046031eb7388ebeb5b6847eab87239ea86bbddea4cc358e8bdf12de8881260e840a3c7e825346ae603d098e4cb9d88e4b06ecde42b15fce3d9d697e30562fde2a40986e24d3f82e1ed1569e1e899f6e123dac1e10370dce0d56411e02ea024e0277a65e01c9ac7dedfcd84dede61eade6f68a2dd1950dedcc2863adc9f5b07dc8abbcedc8733d7
  | 7, 6 => 0xffef333fffd52eb8ffa51c9efed01455fe9888c1fcef2995fb7b65c8fb70e3a1fb48ea22fb44f4a7fb3c0fc5
  | 8, 0 => 0x1f3737ef1f233dd11dedaf2f1cca14431c4f9d401baa89ce1b5837d81b2c93f61b23c1681a3c9bce19056fde18d249fc1795e897168f19c1165c07191526407d13ed5e2f13741cbf13172ba7127e08431203cd3d12034bf411f56dd811aa665d11984aaf100673930fc3b1df0f3fa5900f3ad1d20f0eb80d0e0815b50dcb36fc0d82bce40d7d6c860c773f860c5d09e50bfe0a830a944c7d0a39349c0a1fa6d609d68ccf09cffd8209b19a3508f35af2089092cb084ce4640833f081082f42f207c4f17b074f5184072f7f9a069910f805dedabf053879fc04d9263804c063540449746d03b7b653039fa6b502364b0c012c9525011ae94c00ddf2a300274461
  | 8, 1 => 0x426ce2424210a9cf41a5e6104127055140fbaa5140bb7374404f1c0b404bf1993ff68f7c3f6bf1183ef803273ea9d6383e95daab3d64d1663d4653de3c5a87423c1a0eb13b7a38d33ac240543a93fdb63a5d6d8d3958a0f338e1339037839df336b8da2f3674907336650291353ad8eb351a71ab34fa3e9532f7a626326090e231cd2cc2316461b0315793512e5e87332e4d59812dc2dfc42dbc729b2d8fa4172d85324f2c75d4d22b7606152b6edaf12a709c1529c14690299e18fb2946da27281f543527b71d742629e4ba256fb55b254a64ef25050bbd24ebbc022406283b23d66c0123ba19b023771c992337f35b22a83ace20fe59dd20d44a151f598dcd
  | 8, 2 => 0x65a9e55465a3f96a658d4dec650d018564fe0ced64ea79b1640b0b2163e0daa3632cf89862e4a8246256236e623d59bb61aab76f615fcb71611f4c9560e28372606bdc575fe8db155faa0f485f0aed525f0070025efc72495ed814615e10b92b5d9313835b642e405b5f44915ab1743c5a04d7e2586cdc5d5843cc14582c6ced57071c3855ca6f1f54faa4b653f2a6e153a138d55288adbf5169f3c25146eedb4fb656414f23b3f54ef8d9b44ea4dd984d654bd94c3413564b8bd0864b7de2204979bcf248812873487a726248729a87485d335647b97a1f4732c7a14719203d4674aa7a454ab35b44fac76444bce07c43ef3faf43007ac442a966054273a13c
  | 8, 3 => 0x82bdd06b82912c5381a96b4a81825f168162dfe380f867438059a2527fe33ba27fd0a08c7f4e6f717f3218677eb1fcf27e66cd0b7df89e587ddf8e827dbe67387d7af2fe7cd1c3137c5139427c29ac4f7be224367ba151157b71e4607b4f81ea7b34b1e67b0689127a7d51517a73dcc57a72d5957a4a86af79eac4a479478440789c2ad677cb535677666fac76f5200b7610422375a33844757c98e9757993917506df3b73f5bfea73f2d574736600f472973ea3716e180b70c409cc709f29e0706ee5426ff842d26fe334a96fdeeb236efb5b9c6ecbe70b6e9f6f316db13d6a6d7021b16bdfc99169a020e9687be4eb686b79bd67fd978d67c383356673a3f3
  | 8, 4 => 0xa854886da8249728a7b45779a787170ba6c36e48a69ea38aa641cd3da595d4a4a4219285a3a5a005a2dc573ea22ad984a1f93924a1798e48a1227608a02f27bea01ea3699f9d36f59f1e214a9ed6f20d9ea809f79e6b37349e2ebeaa9d99e6009c2db8489b2729919af4a6149a6fb1559a2e810c99f3538199e605dd9980045f99601a5b988a940b980b9786971d1063971b78fa95a5e40293ef512a93ed392e93bd736392271bc39176e311916cbbed90bdf752904481bd8ebfc4d98e6174548d6196138d4cfa1f8cf9d90f8c564a1f896c615488d9bf08887fc31787eccaff873e4523873a781286ca8c498679d8ee848e733984554d6184515c628379858d
  | 8, 5 => 0xc88e04d1c7b2b977c712a95cc6961c3bc665ab70c5d12534c4fea445c401c7bcc3c94e1ec397ce49c28895cfc2838668c1c961a3c1a17268c11ea7c2c0b1d38bc01f313fbffa6377bf203be4beaa9bedbe46a967be447e4cbd29a123bc493651bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cba0fad65b873dd03b6ad522db63c66bbb6074455b5f3d32ab4bc9425b428e0a8b36f1e86b359fd8cb3294770b288bb04b270e6dfb1c03c6db1b9b89cb07cfb78afe6373aafb0ccd5af18598aaec60e88ae42d19aadb40031ada8e087ad5b52d7ad2b887facd12ef0ac905a35ac857047ab8d39dcab8343f3ab24231ea9dcb0daa8b166afa87d0737
  | 8, 6 => 0xe89b55bce7919837e7484ecae6c5ad87e682d354e5b3348ae4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e079795be052c65fdff6d8e6dfdc66f4df632782df333469ded08536dd4e61d9dcdb46dbdcae7700dbe4cf51daa182e2da3e4308da3bba91d9ce1a0cd980a4dad8bf007fd85ec19bd7a55292d7202886d70629ebd6d9413cd5a17579d56e1b5dd5615f69d544fd3ed4555e61d4289873d4029aa7d3c2bc15d3770f2dd3360f72d303e22ad2ef6187d2cc32a8d220727dd12c9509d0a04b2ccfa4eee7cf7e006aceb0de56cd087d4bccf611f9ccaea0ebcbf8a2e1cb4cccc0caea6e3dcacc134fcaa8a944
  | 8, 7 => 0xff4ee851ff1600c5ff11ddb5fea82cddfe1aa226fdcbb131fb8c9ad2fb7f6cb6fb443382fad91c3ef9305a69f891dd94f7e6f7f4f7965a78f7705476f6ba45b7f5d284e5f50052a3f4ea3e47f4d53b27f4a87c20f3f7ad9df3b5d1abf39a63bcf3481209f2d2750bf2becd6af2721ab8f2301733f1551f9cf0fd7c3cf0cb414af0ca0198f07ed1b1efced22eee9ef714ee40ed3bed529dd5ed4cb68ced407379ec628b55eb9a0147eb6e52dfea52f08fe9c11186e955a311
  | 9, 0 => 0xfbb07c3ff98822ded54d50f2cd087d4bb777c4cfb2f317faaa179779a31aba409222e7707b9511f56aa6156163e0daa3586cdc5d4328eb013f2081f13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010c450804000008020600455142010000082080000c502880400000a8200000000000400310609008008025080400000242060005915201003008a9008000003840c00070244020000016103000140710080000038400008c18a402000281220100000090800000043040c000000c20000000c41000012a4a100800000000000000000007c532080301e022a8a1808000000000800c0988401c845514301
  | 1 => 0x22a0910080108200804000b00c4020045454201001aa011008000000840c000b004402004540e201003006a90080115028804000c8144020005880201001904010080185058804000100c40200364122010018a0910080118354804004000c4020026002201001aa6a10080188354804000002c2000003854201000000108000012150804000000c20600000411000022a401008000a150804006281c4020000014100
  | 2 => 0x22a0110080188454804000b0a840200058c52010019264100800d50388040040014402003540a2010002c0710080016048804000b01440200425082010031080900800021508040040024402000180e2010000c09100800c50088040042900402000180a20100328031008008015080400c29904020035480201000040710080002048804000101440200631152010002c6a900800800388040086a184020035406201
  | 3 => 0x6408080000450404000012a20200000d510100000648808000045440400002122020000094101000006a0808000020040400000a82020000015101000000b08080000304404000020a202000000e101000008608080000008404000018a20200000411010000042880800000184040000024202000000a1010022a03100800d5048804004c02a40200611152010018a86100800d515080400c21aa4020031480201
  | 4 => 0x8110100000840808000043440400000aa2020000101101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x201010403020100
  | 7, 0 => 0x21817051216150214131202021102100a0f020e0d0c050b0a09020807060205
  | 7, 1 => 0x20b29271c02120228062702260218252423222120021f1e1d1c1b181a191709
  | 7, 2 => 0x2631293012292f1908052e0b2508022d06022c020e2b20110515112a0618060c
  | 7, 3 => 0x624022405100838020602273718203536023534050818051833123229190502
  | 7, 4 => 0x3f02021f02183e183d0202023c1f06023a3b0506023a1f0502063a1806181b39
  | 7, 5 => 0x21010181f023e0202060e023a1f0e2941060927190605092d1d08400a201f0a
  | 7, 6 => 0x23a461b051d021f2424451902201d292702180b442034064342160202100202
  | 7, 7 => 0xe5150322e4f0b104e094d024c4b271d024a1d352b0b054929061d480247021b
  | 7, 8 => 0x55180d29020215333319091b460254052706181d0602052a0a023a021f530e52
  | 7, 9 => 0x125a021f1b1d511b291f06591b2558440b081d4f1825025725021056020e2002
  | 7, 10 => 0x6050e605f0b02025e090209104d5d0619440e0124151f10020a02185c5b4202
  | 7, 11 => 0x151966021802020865126420150215595e021d06254a6362021f025605610218
  | 7, 12 => 0x20b061802060202066751
  | 8, 0 => 0x26c296b15053a691806180605056a0506066a0e020605020502690502690968
  | 8, 1 => 0x61f02062906687202207170056f02052410686e026d056c02690605060e0205
  | 8, 2 => 0x66d1f760605061f0575721f0b0e7002060574050b6a060905050205021d7372
  | 8, 3 => 0x1871050502790e051f780673022005061f026c09021f3a693a06100606060677
  | 8, 4 => 0x5066a200625020e6e6e7a021f7609690670050b73050525757902061d1f066e
  | 8, 5 => 0x1f706a100620051f27107d6a6a1f0e06766802060b06777c06097b1f056e1206
  | 8, 6 => 0x107678157f7402251f056e1f1d6e06051d0b02066e0273187e6e700602026e06
  | 8, 7 => 0x5811f6a75126e050b6973056a06066805293a76730270731206051f6e6a8075
  | 8, 8 => 0x2027375820573056b020a8027736f0606066a0676767302057e066a02690670
  | 8, 9 => 0x2927120202730276256d7b6925767b1f73050502050206730573831f05811506
  | 8, 10 => 0x837a1d020676701f6f056906730884180606056876066e0268731f1f76127610
  | 8, 11 => 0x150575061502057068690506290e05707002060668027802091f681f686a7602
  | 8, 12 => 0x57568060605151b20757c73750506686e0569050220826f6a0602052702067d
  | 8, 13 => 0x76253a060568297068731f6970271f020b701f69686905706806060968066b70
  | 8, 14 => 0x691f7c6a70066e060675052705067a7002020575027f7f6d1205756870060284
  | 8, 15 => 0x50275697a05692906051f756919
  | 9, 0 => 0x5051f051f06050606061f1f061f051f1f1f1f1f1f1f061f1f1f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
private theorem z7 : ∀ i, 0 ≤ i → i < 352 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 383 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 383 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340266403159130362397434273772643287040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110710__k11_aux

theorem PEqualNP.Outside.V_meta_110710__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403159130362397434273772643287040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266403159130362397434273772643287040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110710__k11_aux.upper, PEqualNP.Outside.V_meta_110710__k11_aux.lower⟩
