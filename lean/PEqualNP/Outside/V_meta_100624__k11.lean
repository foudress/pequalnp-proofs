import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100624__k11_aux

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

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfaa0f000f0a00000fa000000f0000000faa0f000f0a00000fa000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfeecfcccf0a00000fa000000f0000000feecfcccf0a00000fa000000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (21, 29), (21, 85), (24, 28), (25, 29), (25, 57), (41, 57), (44, 60), (44, 108), (45, 61), (45, 109), (49, 57), (52, 60), (53, 61), (53, 117), (56, 57), (56, 60), (69, 85), (76, 92), (76, 108), (77, 93), (77, 109), (81, 85), (84, 85), (84, 92), (88, 92), (89, 93), (89, 121), (100, 108), (101, 109), (101, 117), (104, 108), (105, 109), (105, 121), (113, 117), (113, 121), (116, 117), (116, 124), (120, 121), (120, 124)]
def r1sG : List Nat := [12, 13, 20, 21, 21, 24, 25, 25, 41, 44, 44, 45, 45, 49, 52, 53, 53, 56, 56, 69, 76, 76, 77, 77, 81, 84, 84, 88, 89, 89, 100, 101, 101, 104, 105, 105, 113, 113, 116, 116, 120, 120]
def r2sG : List Nat := [28, 29, 28, 29, 85, 28, 29, 57, 57, 60, 108, 61, 109, 57, 60, 61, 117, 57, 60, 85, 92, 108, 93, 109, 85, 85, 92, 92, 93, 121, 108, 109, 117, 108, 109, 121, 117, 121, 117, 124, 121, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [58469091398940, 98086069549340, 98051577100572]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff001ffc03f03f07e0fcc38e3d87f8cc1c6f9de1f0f6c726e76bfffff80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff829ffe03f93f5febffebbf3dbffbed7dffdde7f5f6cf2ee76bfffff91410
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (15, 31), (20, 28), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 28), (25, 29), (25, 57), (26, 30), (27, 31), (27, 59), (34, 98), (35, 99), (38, 102), (39, 103), (41, 57), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 57), (50, 114), (51, 59), (51, 115), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (58, 59), (58, 62), (58, 122), (66, 98), (67, 99), (69, 85), (70, 102), (71, 87), (71, 103), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 85), (82, 114), (83, 87), (83, 115), (84, 85), (84, 92), (86, 87), (86, 94), (86, 118), (88, 92), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (97, 99), (100, 102), (100, 108), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (105, 107), (105, 109), (105, 121), (112, 114), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [12, 13, 14, 15, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 27, 27, 34, 35, 38, 39, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 49, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 58, 58, 58, 66, 67, 69, 70, 71, 71, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 81, 82, 83, 83, 84, 84, 86, 86, 86, 88, 89, 89, 90, 90, 91, 91, 96, 97, 100, 100, 101, 101, 101, 104, 104, 105, 105, 105, 112, 113, 113, 113, 116, 116, 116, 120, 120, 120]
def r2sG : List Nat := [28, 29, 30, 31, 28, 29, 85, 30, 31, 87, 28, 29, 57, 30, 31, 59, 98, 99, 102, 103, 57, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 57, 114, 59, 115, 60, 61, 117, 62, 118, 63, 119, 57, 60, 59, 62, 122, 98, 99, 85, 102, 87, 103, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 85, 114, 87, 115, 85, 92, 87, 94, 118, 92, 93, 121, 94, 122, 95, 123, 98, 99, 102, 108, 103, 109, 117, 106, 108, 107, 109, 121, 114, 115, 117, 121, 117, 118, 124, 121, 122, 124]
def mpG : Nat := 0x3fffffffffffffffffffffffff
def pool6G : List Nat := [98086069549340, 94795200029269, 100258754075705, 115789556489324, 48878429492508, 132325095989817, 29890446978076, 111253467044972, 94949818834005, 64009346030649, 100292760837205, 87098437409877, 58469091398940, 29890008408633, 100293230599225, 29924940928284, 98051577100572, 23422158859292, 100292576287829, 100293113158713, 100396629244188, 63971011672348]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 137
  | 7 => 874
  | 8 => 685
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6e8e3b0a5fcc8825
  | 6, 0 => 0x56654e8f5621adae5564a1e654c58acb546cde8452980e224f73008b4f443e3a4f2ac7d44e303c224de2b7a64c68bc324c55a2744c2c63fb4a2bf9a24a219f00490a39d848767313441ee5034320af3f4291294741c11710417bd81940c4e22c3ee43e873ac81409388505fe386e5ce63701c37135aeaaf63159f7342cf6029f2c0753bf2bb6cec72a22c47029bf8d372964e0a22916d33e2841108f275e69d925f06eca232246611dee77121d6c194c194644c417f6bf5a16f48f3c13ee8285133958aa13098bf11063ffc60fcc42d30e387ba30dfc236c0d2aabd60cf95e9b0c06fef40549c06c04ee6d6703eb20ac026533be01c00d5f01b1e65200edbce5
  | 6, 1 => 0xd4475166d0bda003c9439cb4c8be0ffdc520c3d7c28af29ac001035dbdeaaff3bdbdd455b3c9b527b36cc8c7b1c02771a6ff2d2ba6eaece3a5627e44a381ef8d9d0b7e099c2076fd9bda2ff19b2ed7e49aed26f79aa0f1cd9a9a8b1098945f459394e275932bef9a90f9bbb48f36f2828cfb33508cf978fa8c9b60248a3b499b89997383883e5f52878b4d0e875e0c5e82a8e2d381d02eb9805114827fbd7a777d2c3f8079c0850c789afcba756cf2637563843a74f618a672eeee7270621a3c7009635a6c3ac8b06aee0b786747b99c66ac4a075f9de9205ede95d15e0cd01e5d78d8875cb08e775bbeb9bf5ab6fbef5a69aca7594311d4591270ca58bc57a1
  | 6, 2 => 0xfed3f6a6f8beb848f332014bdf4548b4ddec45d7dd837e10db82e16ad8f61c83d5aae682
  | 7, 0 => 0xa16031a0a15f3e70a03363809ec861709e8b8d70998f671098f4acd097f32020975d7d209717e6809380fd4091783d6090bc32608ff05a5089a90f10891d3ec0863fbfc0854b334080ed28007f001d107c4f17b0777873807689f95074f5184073ebfe6072f7f9a06eb86ba06e6a5af06cb4f900689347c06702c4b0630f1ee061fa530060a6a3f05d95f5205b0d54a0562d82e053fd13904c274a20484cc9b045ad592044817e30414915903b6601303ac647f0387ae64034829b802d6b59702c3a51a02af43b6027a56cc025be6850220a75201fe7fba01d9bbc601c0a2e701261974010f314d00fe0bba00e3454100ddacaa008cadbf003debbf002bd691
  | 7, 1 => 0x1488b2a1146ac20b13f61b8c13db80c413870ab2137d159a1354f8ba130fd46b130cb9c812ba1890129de70a12373fbc12344f22122445001217d218120d0f3e11b81b06118dea88110d86001104bc0410ffcc9c10e7060f10d752561063ffc61019c3b40ffd77280fd0eae90faae4700f4dab8f0f3385cf0ec84efc0eaf14a30e6fa2b50e41ea2f0e150fb00de89fb60dcbec5d0d6cdfe80d69f8b30d3580300d16d6460d0c48db0cfefdb80cd582ae0c7135af0c51f0e90c5044100c33e2950c06fef40bda75390b9faaee0b9a2f320b802fe30b5267ab0b37ca880b1def470ab9361b0a9c659f0a7fa2dc0a6e173a0a6cb8d80a5779500a43a2c80a35e04f
  | 7, 2 => 0x2003596b1f7542f01f5c86281f53d4e01f303c131ed15e401ebb6f221ea09f651e4bb9171e2997161db97ebd1d9eec041d48f2521d3c2d0e1cf51ab41cbc460c1caf01861cadccc41c71e4881c39af881c355ec21c1b4f211be5404a1bdec9bd1b11a84e1ae869901acadce91aa4c8af1aa030a61a8af6b41a64ce491a48036e1a35a33b19f6988819edad7f19a3723619724b94195f3bea195324bb193520121931313f19011df9188bb0621874ded017f3691517e67a60179f56e017756428175e0d31175808f01720c06616fa6d0e16f48f3c16ebb48e16db87d51687892f16672ff0166030cc165ad6cc165248d9162304d015c96317158ea45c1557faf4
  | 7, 3 => 0x2a6230c02a5c92ff29e34875296ceded29018c1128e7344628c747de28b48a2f28ab0abf28a985ec289455042891e9e22822d25f278b7ca52773b8db277030e4274327e3272a958826cf67d326bde4b6268b5817267a268c265d76572604191425c807b925b8ea7e259602d125615580254d36b0250a137524b2ba8124a7126b249ed59223e7ab3f23daaaca23daa7b423ae3ad023aa15062398168023622185233bb589231151c222ee6797228d49a221f97daf21b89a8621af3d4421833ea12182218f2174f911214a7dcd21330ddb211c5a1e20e38a6120d44a1520ae554020a9d5a320a2b7402095c482208cfc252086e9f0205b4efb204a2fe52014f6c6
  | 7, 4 => 0x32f7a62632efd1de3293c93d327e91ab327dfa0532385ea931d1dc0f3181ca613104722e30f8a76830ea050630e893b330d7436830c1874830be6335307aa7fa305d900f3020404e2fe7fe902fce003c2fbed9f72fab20bf2fa77c282fa1bc442f996bda2f8cd8d72f81dc8a2f4f3ae72f45eb3b2f3605002f2ce4cc2ee22eff2ea2529b2e8511de2e2d98992df7d7e62dcef4e22db8c1c32d9ef2452d8fa4172d62ead42d3aff422cf1b2a32cee312a2cd3970b2cd197e92cc663a72c8c0ea52c76e7bc2c5edd722c5210522c46766c2bf82b272bc41b672bb7946e2b895bc02b6264c42b57f9062b4fb9e82b4a4e572b2ee6b12ae907422a9d14172a994cca
  | 7, 5 => 0x406732c94062af3140383abf3fea01423f66c3a93f61959f3f565a033f0ca2f23ec2225c3eb901ce3e9706b43e5784fc3e4b1ee13e43a00d3df1af803dbcd7213dab0aa53da1925e3d79f0be3d6d90453d53b7463d536e2e3d3953f53cabcc2d3caba7043c763adf3c2e3a943c1464d73b8dcaae3b772aa23af7f12a3a6750383a12801f39f0b0df39cae2fd39c3ebeb395d73d239529d453926d0fb39260b2a39169036390150a337235dc336e9b4de36bd6c8e368252be366f70bd3652973f3649fda2362166ce361b784d35d2ac593582d567357ec45634b1ebf2349c32e3347febe2347ab70e33fed9d133d34bc133be657933af252d335a973e33153461
  | 7, 6 => 0x4ebea1d94e04f6154deb8f024dcababa4d9dd3c94d5727714d51dbb64cbfb1264cafc42b4ca055284c68bc324c2c63fb4bdef1464bdc2bbb4bbd0f304bbb928f4b5bdbda4b04e2a14af7ca634af02cde4ad8304c4a80849f4a77870c49e1d71549dd75b74982a83a4974c047496638ed495d7fa1494dc8ea492d7257491384b748eba98648d1af4748a6f85548471d1647deb861470492d146250cd245d802204598f8e745553f8844c5664a44a83e89449cab7f446036eb4405252043ed5e4243b21e80436c9d5f4361a93f4345d1d142abbf97428bfec1425cbab8424d1e5142304abe421dfd1941af5a81413538524128b85840f555e2407c8821406ff8b6
  | 7, 7 => 0x5e2af37d5de5ef405dd449385d81b6995d3e28165d2738d75c81875f5c6f06355be9bf4c5bc1c96e5bb5aa935bac8a5f5b5bdba75a93e17d5a659f515a42c9925a3f1ea55a25d2055a0910cb59cac03a59c7dc1a598bd12758bae3485795859a57896fd05783609157105f8757070c4f5600458e55eca32755e8acb955e5f96d556ef3b35566d9d9551bf51d5511d2055506e36754ff35225497707f54907275548979ee542b245f53f4d42853e2c52953ba0d83533f520a533d8a495283bea75205269551f3d5ae51bceae6517d032a516bab82516870d551326014511e7b255105728150145d9c4fee32ef4fd4703a4f9b58fd4f3dc68f4f3155844f0792e5
  | 7, 8 => 0x722f1a60720aae97719899b970f0696570e818fb70dab2b370c409cc709007b37075e59c703d20ac6f2fc79b6f0d31046e93a4626cf2dada6cf2899a6cec92016ce793366cd6c8606bdbbe3f6bb9b00a6b7def1f6b12ba756af397156a91573a6a5b11cf6a1c891468f996fa68afb552685b549467f6d03567daed8f6782860067626fc1675cdf6967429e4466b227d965ed416b65a3f96a65a24d6f65a1aa9e655ad61764e7d4c564e4a61b64b2fce36459876963d7187c62f9466b62e9a1cf62c2cbd06297adce6236c44d61c4ca0961b8fef3612176f4610e0eaf610723526101f15c60ed95f060b4ef9f601628c45fe8db155fd8f5d75e7a70745e542e93
  | 7, 9 => 0x8a6c67b389a8159288d88a2d884a06e78822531b880cee86875bae1686d07f6f86b5689c8698f625868e90528645f25585ab29b385325e8684cdd4de848f9194847892e4846045eb83fc51d983d55b4e83c1538f839770f683420aeb832734518146080f800163fe7fefb15a7eb5b3787e36f1407e0913087dd0fff87dcbe3de7d58310d7cb06cc97c5e952b7c4de4f57bf5e21c7b6994847b4e07a07b3c6fc47b2246947a6cb7da7a1d795c79f31e18794784407911f3f0785591a8784cd0287752afe9769cd141768628ac7671f94a7635c75675e3606175b65fd375ae762f75904a587570a54974ffc07c737288607318b35072f29f0c725cb80172395a88
  | 7, 10 => 0x9e176ecb9d693aad9d66ebda9d1992669cf785229cbee8b19cbc98229c5450049c542b6c9bafd1fb9b7673659b0e5f319aff38ec9afd2e339a8f70539a5a1d339a552cae9a383f6a9a1ae87b99eba47299a96ef6991a769d98fc081598d14287979656a297332a1497047a5c96ec295d96c38503969c2ea795fee26795738f3a943f0d8693c5aa7593c53f139394e27593646bf09306621792eb22e592cbdb9a9248a4349185352091748ace913362cd9113a2ba90fd3acd90efb960901abae78ff1716e8f561c6c8f4736618f0e14ce8f0d1f5a8eec82708eb24bdd8e446f9c8e0f87228deb1aab8da15e9c8d31ab898c384a368b7973b78b4ec28a8b313f37
  | 7, 11 => 0xb787051bb7599c14b6b87180b678c9cab6783b91b5f18713b5a4d64fb51290e2b45d2689b4098ec8b3540f91b2df2d80b2050e1db1c24a7fb1bad7c1b0f0de3ab0632387b01a02b1afc067caafba3b1bafa095e0af95b2a8af6debc9aedc33f9adc0bf04ad977fb2ad5ae6cdac65e7a8ac2a84c5ac124d99abc91156aba17a17ab392a54aa7ec95eaa1d5a1ca999d69aa890d603a7a34756a67f3499a610798ba58c0be5a5131d6fa2d4b0bba243637da23c6f93a1bba7cca14e09a6a144e972a13bc272a11191f4a0ba5741a0761805a00950c0a00816c69fc25e919f96d1059ef5815a9ed902429ebf4db09e9bcccd9e9a6f8f9e937c8b9e522e459e216545
  | 7, 12 => 0xe3d48edae3c85480e2a5312be2989782e2443485e0f8803fde50faa1ddf1c139dd749ccbdc198727dba99926d9c529f5d7c9d0fdd74b9fccd6d53691d64c5e49d4faffb6d42cda16d39c51fed23315a7d0f9b3c2d0590796cfb91ec9cf1008b0ce4fd9a5ce143b7dcded8847ccf611f9cc88d239cc478247cc3dd6abc91f10f5c8f6e72fc89102e4c861f688c6db6c58c61e73d1c5688aebc56630fac53386e3c526a1a9c506b13dc4dc44d1c403ad38c362495dc1ef4465c1e6d52bc1816788c07bc497c047c27ec03691f8bffe1095bf7ad17dbe31eb63be14056cbd6609febc6620a7bc53f60abbc864ccbbc5da1cbb70eca8bb3418a8bace1b3bb8326cf4
  | 7, 13 => 0xfde618fefc6db308fb763187fa7ade33f8beb848f8b10098f75b0221f3e928d1f20a8c73f1e83668f0e6f45bf0ca90eaf0c94cbff06e3af4ef5ca711eee42dfdee587d50ee4b3756ed4a3ecaec5b0c38ec3446d8ec0c0acfebe9a055ebbf6fd7eb7388ebea86bbddea72a264e9d2a346e9a35f3de8975068e83a225fe835be74e7f9ecdfe7c77049e69c1567e5d3c32de592816be58bbf71e575d4bfe4d3fea7e43dce63e3d9d697
  | 8, 0 => 0xd82bce40d3268a60c7be21b0c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830b0609310af4c63f0ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09b19a3509362f25092d7b59090539cd08f35af2084ce464082f42f207db97c807c4f17b078c230207778738074f5184072f7f9a069910f8068a0226066678db0630f1ee05dedabf0542e9eb053879fc04c063540449746d03c5ab7203b7b653039fa6b50373a7290335e21d030b9f2e02c61e3b029f3d0302211b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1cca14431cb620801c4f9d401c429a3b1b7a5e6c1b23c1681afe2ed51aea0a4d1a8a871e1a69146e1a64ce491a3c9bce1a23b7671a017ca419d9378519cec221194af0fa191da05119056fde182316f117beeb92179e925316fa6d0e168f19c1166637bb165c071915d5932115c9f8f41526407d14e4c638143b447a13e03d4013d5d67113b9b2991398ef50137f559c13753dcd13741cbf13172ba712d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc118dea8810fb98ac10cf47f7100673930fd78a7a0fc3b1df0f5b4b4d0f0eb80d0ebf39420e5a47ce0e0eabe20e0815b50dcb36fc0dc84fe20dadfa5a
  | 8, 2 => 0x2dbc729b2d9c2f0a2d8fa4172d85324f2d5db3a82c75d4d22c54b4db2c07c3d52b7606152b6276682b61d0852b1fd4852adb030f2a92cbe42a709c152a23fcd82a134ad929c1469029bd37e2298a64c92946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba93281f543527b71d742770017726bb1858263c19f42629e4ba2617efd52603f20d25b8ea7e25b09a14254a64ef25050bbd24582c84242898c82406283b23d66c0123c8f7f122a83ace224ab559213adaef211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f233dd11f1de2f31e1f0c7f1dedaf2f1d6cc1251d48f2521d29cf891cf51ab4
  | 8, 3 => 0x3e70b6583dd5d1c13db6d5af3d79f0be3d64d1663d5b38783d421e443ceb48163c82caf53c5a87423c1a0eb13b7a38d33b772aa23b6409d33ad1ad2e3ac240543ab903833a93fdb63a5d6d8d3a4adc8f392c4c5d38e1339038b59803379bce5137839df3375cae673758d8c136b8da2f36a4a3bc36703f8936650291360b263135d682b235758c3a353ad8eb351f28e73517af45346eef693415ef49340a2dc333fa8a6f33af252d3396ca933380ffa732f7a62632624d2e326090e2321af59831f62cad31e4c1ee31caa44b31a90883316461b03157935130f8a76830be633530290db42efa42272ecb0af82eaf12402e5ad0f42e4d59812e1d54c32dc2dfc4
  | 8, 4 => 0x4ef8d9b44ee79c974eca5aec4ea4dd984d654bd94d4d1ae64d1f0d0a4d0926484c976bcf4beff0934bc1e32f4b8bd0864ad6c4c94a80849f4a46c8134a3e12424999d4f84982a83a4974c04748c49ed048812873487a726248729a87485d335648262bfc47fa03ff47b97a1f47aa8650479eb2bf4729fcca4719203d467d24f34674aa7a466ebc01462e36a1460f732745f21165455186bb454ab35b451c491b44fac76444cc331244bce07c44a1f9124464ac9d4328eb014273a13c426ce2424210a9cf41a5e61041579f7d4129e34b41063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993ff68f7c3f565a033f3c68383f2f8ff33ef803273ea9d638
  | 8, 5 => 0x60800df65ffebdc45fe8db155f42f66a5f0070025ed814615e7a70745e76f40d5e46c38d5dfdfb1f5df314645d2be6265d220a4f5cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5be9bf4c5b104e755b0107145ad971495abc8ed05aa50f235a718fc25a659f515a3189ca5a04d7e258afec95586cdc5d5843cc145709eed656bc14ea55eec6f455cccda355b56957555817c9551bf51d54faa4b654e7127f5497707f548865cf547a381d53f2a6e153af9a6d53a138d5536d36bc53064a7252f4ce4052c743405288adbf528778155259d3f65214412e51e8ca4851b693ab5184b1505146eedb50a5f51e4fb656414f47666b4f3dc68f4f23b3f54f0792e5
  | 8, 6 => 0x748f851c73ce2ab673c806ee739aba4d72f0848b722f1a60712eded37124643071219ea570c409cc709f29e0709007b36ffb47d66ffad12e6fe72bac6fe334a96fdeeb236efb5b9c6ee24f846e6019a66deb298d6de8f1dd6ddf9bf86ddf391b6d7021b16ce1db266c9dac1a6c7230226c3fb0cc6c21c35c6c0355d96bdfc9916bc50eb06ba28d866990f25068cac957687be4eb686b79bd685b549467fd978d67f6d03567c38335661c891c65ac0cb865a3f96a658d4dec6589e6d0657e3cb1655ad617653f837664fe0ced648b31c7640b0b2163e0daa3632cf89862c0d36d6256236e623d59bb61c4ca0961aab76f612176f4611f4c9560e2837260de9ed7
  | 8, 7 => 0x8e2a5d028d7d2b808d217f1f8cf9d90f8cbc55858c564a1f8bfe1f158bf9ac1f8bd5dd3d8b313f378af699a08a80765f8a59084f89e55ab8887fc31787d44ae6878f7c00873e452386ca8c4985618e7784a4eb0984833e2e84515c62838f11738379858d8335bccb82bdd06b8245fc6c81cb3c7181825f168166b81280f8674380bf2f298065600a8059a252800163fe7f4e6f717f07cb617e66cd0b7e29b6107df89e587cc8d37b7c6652a27bf5a68f7be224367b6994847b4f81ea7b34b1e67b0410d47a915ed17a73dcc57a72d5957a4a86af79eed83c79d6d6de796de2c77947844078bbf1df789c2ad678684b4e7656ba3b7610422375ae762f75a33844
  | 8, 8 => 0xa7b45779a7a34756a787170ba7451c10a5979a20a54897d8a5131d6fa3bc95ada31aba40a2dc573ea2856c09a1b7ccb9a1227608a11191f4a0580e3aa02f27bea01ea3699f7083209f665d639eb37de09eb0b8559e937c8b9e6b37349e2ebeaa9ddc40279d99e6009c5450049af4a6149a6434249a1ae87b99f3538199eba47299d191d89980045f99563c299953801d988a940b980b9786973ed5bb971b78fa96f806e596d0746a969dce76961097e395f6170295beaa369510fdda9462b9ff943c37c09403e07a92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e7690bdf75290bb5efa904481bd8f7e85b78f0d1f5a8ebcff4e8e6174548e446f9c
  | 8, 9 => 0xd0cad57cccf7257bccf611f9ccaea0ebcc498e70cbc2a3a1cb0bf4d2c9c2ec3ac83e8c00c8056c20c74fc98cc712a95cc6961c3bc5d12534c4c3a943c3de79fcc3951c46c35c2706c2f82f95c2054b3fc0b1d38bc01f313fbe46a967be137c31bceb6dddbc493651bbe65413bb3c7291b9a9397fb787051bb6e81122b6c6f64cb6b87180b68da774b5f3d32ab5416367b398956eb38bd90ab3294770b2f97e81b2eae545b288bb04b2840b19b2716118b1c7f7b8b1c03c6db0ba412eafb0ccd5aedf1bd4aec60e88ae42d19aadeac070adb40031ad3efc7bac0707d9ac040c56abb93d63aae6729eaa8f5ebaaa83b7faa9dcb0daa9167427a87d0737a8249728
  | 8, 10 => 0xfde618fefcfd74c7fb443382fa3b72c5f886cad6f50052a3f4ea3e47f4e5aef1f3b5d1abf2d80fa1f2d2750bf2721ab8f0c94cbff09436cef06e3af4f023cf4bee40ed3bebbf6fd7e955a311e8975068e7b46f4be7484ecae4a76f22e42de242e2b31bb3e11b01c6e052c65fe04b7191dff6d8e6ddcd7784ddcd5c28dcdb46dbd980a4dad8bf007fd8a058a1d7575791d64c5e49d5785759d54d50f2d544fd3ed4faffb6d4289873d2ef6187d220727dd134612b
  | 9, 0 => 0xf4ea3e47ebbf6fd7ddcd7784d54d50f2cd087d4bcbc2a3a1c2f82f95be137c31b398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd63e0daa35c4f4d0e586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a1419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa000000fa000000fa000000fa000000f0a00000f0a00000f0a00000f0a00000ffffffff00000000ffffffff00000000faa00000faa00000faa00000faa00000f000f000f000f000f000f000f000f000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ff00ff00ff000000ff00ff00ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff00000000000000000000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f00000f0f0f0f0f0f00000cccccccc00000000cccccccc00000000
  | 0, 2 => 0xffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ffff0000ffff0000ffffffff00000000aaaa000000000000aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f0f00000f0f00000f0f00000
  | 0, 3 => 0xcccccccccccccccc0000000000000000fa00fa00f000f000fa00fa00f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffffffff0f0f0f00000000000000000faaa0000faaa0000faaa0000faaa0000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 4 => 0x5ff05ff05ff05ff05ff05ff05ff05ff0ff00ff00ff00ff00ff00ff00ff00ff0ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00fff00000fff00000fff00000fff00000ffffffff00000000aaaaaaaa00000000
  | 0, 5 => 0x55aa55aa55aa55aa55aa55aa55aa55aafafa0000fafa0000fafa0000fafa00005555555555555555fffffffffffffffffa00fa00fa00fa00fa00fa00fa00fa00ffffffff00000000aa00aa000000000000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 6 => 0xf0a0f000f0a0f000f0a0f000f0a0f000aa000000aa000000aa000000aa000000ff00f000ff000000ff00f000ff0000000f0fffff0f0fffff0f0fffff0f0fffffaaaaaaaa00000000aaaaaaaa0000000033333333333333333333333333333333ffffffffaaaaaaaa000000000000000055555555555555555555555555555555
  | 0, 7 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000fffffff00000f0f00000fff00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fcfcfcfcfcfcfcfc000000000000000000ff00ff00ff00ff00ff00ff00ff00ffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f00000000000000000
  | 0, 8 => 0xff00ff00f000f000ff00ff00f000f000cccccccccccccccccccccccc00000000ffffffff000000000000000000000000cccccccc88888888cccccccc888888880000ffff0000ffff0000ffff0000fffffaa0faa0faa0faa0faa0faa0faa0faa000000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 9 => 0xfaaaf000faaaf000faaaf000faaaf000faf00000faf00000faf00000faf00000aaaa0000aaaa0000aaaa000000000000ffaa0000ffaa0000ffaa0000ffaa0000faaafaaafaaafaaafaaafaaafaaafaaafa00f000fa00f000fa00f000fa00f000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffcc00000000ffccffcc00000000
  | 0, 10 => 0x55ff55ff55ff55ff55ff55ff55ff55ff00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fcccccccc00000000000000000000000000ff0fff00ff0fff00ff0fff00ff0ffffcccfcccfcccfcccfcccfcccfcccfccc0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa0000000000
  | 0, 11 => 0xfffff0f000000000fffff0f000000000cccc3333cccc3333cccc3333cccc333300000000ffffffff55555555ffffffff0000ffffffff00000000ffffffff0000cccccccc8888888800000000000000000555ffff0555ffff0555ffff0555fffffff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaa55555555aaaaaaaa55555555
  | 0, 12 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00ff00f000f000f000ff00f000f000f000aaa00000aaa00000aaa00000aaa00000f0f00f0ff0f00f0ff0f00f0ff0f00f0f000fffff000fffff000fffff000fffff555f555f555f555f555f555f555f555f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaaaaa0000aaaaaaaa00000000
  | 0, 13 => 0xf0f0f000f0f00000f0f0f000f0f00000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff000000000000000000cccccccccccc0000cccccccccccc000055555555aaaaaaaa55555555aaaaaaaafcccfcccfcccfcccf000f000f000f0005555aaaa5555aaaa5555aaaa5555aaaaff00ff00f0000000ff00ff00f0000000
  | 0, 14 => 0x555555555555555555555555ffffffffff00ff0000000000ff00ff000000000000ffff0000ffff0000ffff0000ffff00aaaa0000aaaa00000000000000000000999999999999999999999999999999990fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333
  | 0, 15 => 0xaaaaa000aaaaa000aaaaa000aaaaa000fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffaaaaaaaaaaaaaaaaaaaaaaaa555555555555ffff555555555555ffffaaaa5555aaaa5555aaaa5555aaaa5555ffffffff0000000000000000ffffffffaaa0aa00aaa0aa00aaa0aa00aaa0aa00
  | 1, 0 => 0x33333333ffffffff33333333ffffffffffffffff00000000ff00ff0000000000ffffffffffffffffff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00000000055555555ffffffffffffffffffffffffccccccccffffffffccccccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 1, 1 => 0xcccccccccccccccc8888888888888888dddddddddddddddddddddddddddddddd4444444444444444444444444444444433333333333333332222222222222222aaaaffffaaaaffffaaaaffffaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffff0f0fffff0f0fffff0f0fffff0f033333333333333330000000000000000
  | 1, 2 => 0xfffffffff0f0f0f0fffffffff0f0f0f05555ffff5555ffff5555ffff5555ffffffffffffffffffffaaaaaaaaaaaaaaaa33333333000000003333333300000000ffffffffff00ff00ffffffffff00ff00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffff00000000ffffffff0000ffff000000000000ffffffffffffffffffff
  | 1, 3 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffffffaaaaaaaaffffffff00000000ccccccccffffffffccccccccffffffffffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 4 => 0xccccccccccccccccc0c0c0c0c0c0c0c0fff00000fff00000ff000000ff000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 1, 5 => 0x55550000555500005555000055550000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000000000ffccffcc00000000ffccffcc55505550555055505550555055505550ccccccccffffccccccccccccffffccccffccffcc00000000ff00ff0000000000ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffff
  | 1, 6 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffccffccffccffccffccffccffccffccaaaaaaaaa0a00000aaaaaaaaa0a00000ccccccccccccccccffffffffffffffffcccccccceeeeeeeecccccccceeeeeeeeffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffffff0000000fffffffff0000000
  | 1, 7 => 0xf000f000f000f000f000f000f000f0ffffffff00000000ffff000000000000ffffffffffffffffffffffff00000000ffaaffaaffaaffaaff00ff00ff00ff00ffaaff00ffaaff00ffaaff00ffaaff00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 8 => 0xfefefefe00000000fefefefe00000000fffffffff0f00000fffffffff0f00000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccf0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaa3333333333333333fffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceecccccceecccccceecccccceeccccccffaaffaaffaaffaa0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000
  | 1, 10 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffffffffaaaa00000000000000000000fffffffffffff0f00000000000000000ffff0505ffff0505ffff0505ffff0505ffffffff00000000ffffffff5555555500ffffff00ffffff00ffffff00ffffffcccccccccc00cc00cccccccccc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 11 => 0xcccccccc0c0c0c0ccccccccc0c0c0c0ccccccccc88880000cccccccc88880000ffff0000fafa0000ffff0000fafa0000ffffffffffffffffaa000000aa000000cccccccccccccccccc00cc00cc00cc00eeeecccceeeecccceeeecccceeeecccc888800008888000088880000888800000000000000000000fffffffff0f0f0f0
  | 1, 12 => 0xffffffffffff0000ffffffffffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0cccccccc00000000cc00cc0000000000ccccccccffffffff00000000fffffffffffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00fffffffff0f0f0f0ffffffff00000000f0000000f0000000f0000000f0000000
  | 1, 13 => 0x5050505050505050505050505050505fff0fff000000000fff0fff000000000aaaa8888aaaa8888aaaa8888aaaa888803330333033303330333033303330333fc00fc00fc00fc00fc00fc00fc00fc00f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ff
  | 1, 14 => 0xffaa0000ffaa0000ff000000ff000000ffffffffaaaaaaaaffffffffaaaaaaaa55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafa
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa0000aaaa8888aaaa0000ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff0000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 2, 0 => 0xffffffffffffffffaaaa0000aaaa0000ff00ff00ff00ff00ff000000ff00000000ff00ff00ffffff00ff00ff00fffffffcccccccfcccccccfcccccccfccccccccccccccccccccccc4444444444444444fe00fe00fe00fe00fe00fe00fe00fe0033333333ffffffff0000000000000000ffff5555ffff5555ffff5555ffff5555
  | 2, 1 => 0x33333333333333333030303030303030ccccccccffccffccccccccccffccffccffaaffaaffaaffaaffaaffaaffaaffaaff00ffccff00ffccff00ffccff00ffcccccccccccccccccceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaa00aa00aa00aa001111111111111111111111111111111155555555505050505555555550505050
  | 2, 2 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0fafafafafafafafafafafafafafafafaffffaaaaffff0000ffffaaaaffff0000000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000fffffffffafafafa0000000000000000aaaa0000a0a00000aaaa0000a0a00000aaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 2, 3 => 0xcccccccc00000000cccc0000000000000000ffaa0000ffaa0000ffaa0000ffaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffff0f0fffff0f0ffff0000ffff0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0faaaaaaafaaaaaaafaaaaaaafaaaaaaafff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555
  | 2, 4 => 0xff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000aaaa0000aaaa0000aa000000aa00000000ff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc
  | 2, 5 => 0xfcfcfcfcf0f0f0f00000000000000000ffff0000ffff0f0fffff0000ffff0f0fffffffffffffffff555555555555555555555555555555550000000000000000fefefefefefefefe000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000
  | 2, 6 => 0x5555555555555555ffffffffffaaffaa0000000000000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88ccccccccccccccccffccffccffccffcc
  | 2, 7 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333ececccccececccccececccccececccccffffffff00ff00ffffffffff00ff00ffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff
  | 2, 8 => 0xfffc0000fffc0000fffc0000fffc000055557777555577775555777755557777ff00ff00fc00fc00ff00ff00fc00fc00ffee0000ffee0000ffee0000ffee0000ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaa8800aaaa8800aaaa8800aaaa8800
  | 2, 9 => 0xffffffffffffffff00000000ff00ff0000000000000000003333333333333333faaafaaafaaafaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000aaaaaaaaccccccccffffffffffffffffffffffffffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc
  | 2, 10 => 0xffffffff00000000fffffffff0f0f0f0ffffffff00000000ffccffcc00000000ffffffff000000000f0f0f0f00000000fffff000fffff000fffff000fffff000ffffffffeeeeeeee0000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ccccccccffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 2, 11 => 0x55ffff0055ffff0055ffff0055ffffccccccccccccccccccffccffccffccffffffffffffffffffcccccccccccccccc0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0acccccccc000000008888888800000000ffffccccffffccccffffccccffffccccff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500
  | 2, 12 => 0xffccffccff00ff00ffccffccff00ff000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 2, 13 => 0xffffffffffff0000ffff0000ffff0000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000faf0faf0faf0faf0faf0faf0faf0faf05555555555550000555555555555000000000f0f00000f0f00000f0f00000f0ff0f0f000f0f0f000f0f00000f0f000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 2, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaafcccfcccccccccccfcccfcccccccccccffffff0000000000ffffff0000000000aaaaaa00aaaaaa00aaaa0000aaaa0000333333333333333333003300330033000000fff00000fff00000fff00000fff0f555f555f555f555f555f555f555f555
  | 2, 15 => 0xecccecccecccecccecccecccecccecccaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00ff00ffffffffff00ff00ffffffffffffffffffa0a0a0a0ffffffffa0a0a0a0fffffffffffffffff000f000f000f000ccccccccfcfcfcfcccccccccfcfcfcfc
  | 3, 0 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaaffcc0000ffcc0000ffcc0000ffcc0000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff00ff00ff00ff00ffffffffffffffffff
  | 3, 1 => 0xffffffff00ff00ff0000000000000000fffa0000fffa0000fffa0000fffa0000fafaaaaafafaaaaafafaaaaafafaaaaaffccffccccccccccffccffccccccccccffffffffffffffff000000000f0f0f0ff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000fcfc0000ffff0000fcfc0000fafafafafafafafa0000000000000000
  | 3, 2 => 0xfffff0f0ffff0000fffff0f0ffff0000fcccfccc00000000fcccfccc0000000055555f5f55555f5f55555f5f55555f5faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffff0000ffff0000ffff000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaa0000aaaa0000fffffffffff0fff00000000000000000
  | 3, 3 => 0xcccccccc00000000ffffffffffffffffffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000000ff00ff0000000000ff00ff00ffff000fffff000fffff000fffff000ffffcfffc00000000fffcfffc00000000ffffffff00000000fffff0f000000000fcccfcccf000f000fcccfcccf000f000
  | 3, 4 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00aaaaaaaaaaaaaaaaaa88aa88aa88aa880000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee0303030303030303ffffffffffffffff
  | 3, 5 => 0xcccccccc00000000cccccccc05550555055505550555055505550555000f000f000f000f000f000f000f000faaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a055555555ffffffff55555555ffffffffffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000
  | 3, 6 => 0xf0f0f0f0f0f0f0faaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00000ffff0000fffffffffffffffffffff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c055555555555555555555555500000000ffffffffaaaa0000ffffffffaaaa0000aaaa000000000000aaaa000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa
  | 3, 7 => 0xffff0000ffffffff0000ff000000ffff0000ff0000000000ffff0000ffff00ffffff00ffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f05555505055555050555550505555505033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 3, 8 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5000000000f0f0f0fffffffffffffffffffffffff00000000ff000000000000003333333300000000000000000000000000ff00ff0000000000ff00ff00000000cccccccc00cc00cccccccccc00cc00ccff00ff00fa00fa00ff00ff00fa00fa00
  | 3, 9 => 0xeecceecceecceecceecceecceecceeccaaaaaaaaaaaaaaaa8888888888888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00
  | 3, 10 => 0xffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eeeeeeee00000000eeeeeeee00000000ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 3, 11 => 0xffffffffffffffff0000ffff0000ffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ff0f0000000000000f0f0000000000000ffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 12 => 0xffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffffffff0f0f0f0fffffffff0f0f0f0ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aa00aa0000000000aa00aa0000000000
  | 3, 13 => 0xffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 3, 14 => 0xffff0000ffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00ff0000000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffff00000000333333330000000033333333
  | 3, 15 => 0x33330000333300003333000033330000f000f00000000000f000f000000000000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 4, 0 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaaaaffffaaaa0000000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222fffffffffff0fff0fffffffffff0fff0
  | 4, 1 => 0xffffffffff00ff000000000000000000ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffccffccffccffccff00ff00ff00ff00ffffffffaa00aa00ffffffffaa00aa00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 4, 2 => 0xffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaa000000000000000000000000a0a00000a0a00000a0a00000a0a00000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 4, 3 => 0xffffffff88888888ffffffff88888888ffffffff00000000cccccccc000000000000000000000000cccccccccccccccc0000ffffffffffff0000ffffffffffffffffffffffffffffffaaffaaffaaffaa0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000a0a0a0a000000000a0a0a0a000000000
  | 4, 4 => 0xffffffffffffffffffccffccffccffccffffffff00000000ffffffffffffffffffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffffffffaaaaaaaaff00ff00ffffffffff00ff00ffffffff
  | 4, 5 => 0xffff0000000000000000000000000000ffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfccccccccccccccccc
  | 4, 6 => 0xffffeeeeffffeeeeffffeeeeffffeeeef0f0f0f000000000000000000000000055555555000000005555555500000000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00
  | 4, 7 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1006014020040060000400c02004005
  | 6, 0, 0 => 0x404c0101c2600180406c06034020040070000409424004070018000101308c08088006000040840201c0007d80004c0a0342007c1160000404c1e0041d00180005c0a0580101c1c6000040281b034010018000101a06401060006000170281605407001800010130341401c006000130280d004120458000100a0400103c0060000b0380d0040703180002c0a0240801c006
  | 6, 0, 1 => 0x404c0a004390018000100a0900f0e01f60000404c3700436001800010350900101c006000040940101c3400180004c0a034330c831600004068190043000180001013034010bc006000040b82c0041d0018000b4130280d0042060000404c2c08c0100180004c0a034010ac116000210080101c2a00180004c290340101c0060000404c0200428001800010130041d09c006
  | 6, 0, 2 => 0x131200a034070ed80004c0a034400c84560001311c160040707180004c0a03446100456000130280d110330c5800010230042210c0060000404c4200801001800010130b01d0c80060004104c0a034011018000101a064070c800600004068370040700180004c0a004070fc006000040280d004070f98000103d0080101c0060000404c0a0f0070ed80004c0d004330e8316
  | 6, 0, 3 => 0x40900101c53001804028240dc0103c0070000404c230880007d8000101a1482401c006000510101a0640101d80004c0a03401140456000040284f090010018000104e0080101c006000130280d0044d1158000104c0b00d004006000040844b00801001800010210080101c00600013034011003a11580004c0a0340108011600004128240040f00180004c0a1240101c006
  | 6, 0, 4 => 0xa0340101c5c00180004c0a034330c45b6000040280d0045a0018000101a0640801c0060000404c020a0320018000101b034010e8006000041641b0080100180004c0a034011600060000404c4a0041d0018000101308c0115c006000040281b0343200180001021008010a000600051010130b001075800158130280d0040760000404c550040700180004c0a03440114546
  | 6, 0, 5 => 0x408402004300018000100a06c0d0200060000a034010cc430c58000101300801188006000480680d0040f00180004c0a004331843160005101013008010a180004c0a034011804560005f02824020070018001440409424004076000040280d1780700180002c0a0240101c0c6000510100a06c0d00580004c0a0340810045600004068190040f00180004c0a03401174116
  | 6, 0, 6 => 0xb028091b00700180001021008070c8006000130280d0046b00180004c0a034330c41f60000404c0a1a8070e18000100a034011a4006000131a00d020070018000100a1481b0340060000404c230042200180001013008080a00060000404c0200467001800010660900101c0060000404c02004650018000100a1900101c006000040942402007001800010020040718c006
  | 6, 0, 7 => 0x4084020040f0018000102100801194006000040340101c7500180004c0a0340104874600004008010a0430018000101b0b00d0040060000404c0a0347300180004c2c0041d0a80060000404c010a0720018000100a1482403c0060000404c0a1c40101d800010130280d01c706000040686f004070018000280d0044010c456000041b80d01c6d07d80001013148020a0006
  | 6, 0, 8 => 0x100a034011e8006000130280d0044011580001021004071c8006000130280d004071e580001013008011e0006000130280d004771158131d80200407114387000040845200807001804028370140103c007
  | 7, 0, 0 => 0x40280d0040710c0c70000404c0d004840e800700083010130280d0040770008204c0a0340803c007000510100a0b80d0040770000404c0a034070c41f70000404c0d118070e8007000042040d004072000070000404c0d03c3a0001f70000404c0a034300005470000404c0a034011fc0070000404c0a1f8070c83870000404c0a034011f4007000130340801c3a0a80070000404c0a034011f01170000404c0a034011ec007
  | 7, 0, 1 => 0x404c0d01c8f0e80070000404c0a0348e2340070000404c0a0340723000700051010130280d0048b70000404c0a00407228007000042240a0900801c0070000404c7e004070e8387000131200a034070c80070000404c0e004071840070000404c0a01c610008870000404c0a0346c03c0070000404c0a01c871840070001302886034070001f7000130280d00407080117000510100a0340103c4370000404c85004071846d7
  | 7, 0, 2 => 0x131200d004070e8007000130280d03c320a80070009704c0a0581501c00700051010130280d0049670000404c0a034012541170000404c0a034072500070009304c760340801c0070000404c0a03401248007000040281a0340f0c80070000404c0d01c320e8007000040286e004071840070009104c0a0340101c00700090010130280d0040770000404c0a034070e05470000404c59008070c80070000404c0a0340101c1c7
  | 7, 0, 3 => 0xa4010130280d01c007000040380d0040710c007000040280d01c43000887000041300a08c0101c007000130280d004a30a80070000404c0a034082680070000404c0a03407288007000a104c0a0340101c0070000404c0a2800101c007000040280d01c8710c007000130280d27c9e0a80070009d04c0a034010cc007000130349c01c3a0a80070000426c0a034012689970000404c0a03401260007000042140d0040710c6d7
  | 7, 0, 4 => 0x100a06c0d0040060000404c0a034012b0007000130280d2ac070a800700013028aa0340101c0070000404ca90340101c0070000404c0a0c0610001f70000404c0a034a801c007000040680d0040f0e800700004028160900103c0070000404c0a034a703c007000042040a0340103c00700051010130280d00430700004028a60340101c007000130280d004a50a80070000404c0a034440c000700004028070c86110c007
  | 7, 0, 5 => 0x510101302819004077000130280d2cc070a800700004004071843a10c007000131d80d020070e80070000404c0a12c01184007000042c80a0040f184007000b1010130287e004077000b004c0a0340101c007000040280d004962bc007000130280d004070a8317000040280d2b80103c0070000404c0a024010c0007000130280d004072b40070000404c0a00407184007000040280d22c430001f7000130340103c3a0a8007
  | 7, 0, 6 => 0x404c0a2e0b701c3b70000404c0a0340101c3b7000040280d0c0430001f7000042d81a0340103c00700051010210280d004077000042240a0900103c007000041300a034070001f700000010250900101c0060009704c0a0580101c1c7000b4010130280d01c1f70000404c0a034012d4007000040282e03401074007000b4144040280d01c437000130280d004200001170000404c0a1482401c0070000404c4a0340103c007
  | 7, 0, 7 => 0x1311c0d004070004570000404cc0004072fc0070000404c0a13c0d004007000132f80a03401268007000040284b0340110c007000bd04c0a034010c04570000404c0a034010801170009304c760340103c0070000404cbc034010880070000404cbb034010d80070000404c2c0340100011700004028b82dc0710c0070000404c0a034012e80070000404c0a2e40101c0070000404c25034010c0007000040280d0040710c007
  | 7, 0, 8 => 0xa0340122c430a80070000404c0a0344610000700013028c70340101c007000130280d004070800070000001013008010a000600051010130280d03c1f7000c604c0a0580101c007000040280d01c430e01f70000404c0a034070301f700013028010c0610a8007000040280d314073100070005104c0a0340801c2a7000040280d0200f10c00700004028c30040710c007000040280d004c210c007000c104c0a034070a8007
  | 7, 0, 9 => 0xd304c0a0340101c007000043280d004073480070009304c76034d101c0070000404c0a3400733c0070000404c0a034ce01c0070000404c0a08c010880070000404c0a034073341f7000043300a0040f1840070000404c0a32c0101c007000043281a004071840070000404c0a0340822c00700051010130280d0048470000404cc90340101c007000c804c0a0340101c00700051010130280d1180770000404c0d01c3a000547
  | 7, 0, 10 => 0x426c0a034010c09970000404c0a034400c8007000412f4130280d0040770000404c0a0340101cd670000404c85034071b41f70000a034010c0430a800700051010130280d01c8f70000404c4b0b00d00400700004034240040f0e80070000404c0d0040714c0070000404c0a03408258007010130280d0dc0103c0080000404c0a004281840070000404c0a0340101cd570000404c2c0340101c007000043500a0340101c007
  | 7, 0, 11 => 0xe104c0a0340101c457000040280d3800103c0070000404c0a024070c80070000404c0a37c071840070000404c0a034de03c0070005104c0a0349c01c2a7000043740a0340101c0070000404c0a0340101cdc70000404c0a034db0c00070005104c480280d0040770000404c0e034070001f70000404c0a034da3640070000404c0a034080c0007000d8010130280d00407700051010130280d01c3270000404cb635c07184007
  | 7, 0, 12 => 0x1302886034e501c007000130280d004070a80c70000404c0a0640801c0070000404c0a03407390007000042ec1a0340101c007000510100a0680d0040f700051010130340101c3a7000bd04c0a0344601c4570000404c0d110070e8007000040282e0340103c0070000404c0a38c0101c3870000404c0d004400e80070000404ce20340101c007000040280d0042810c007000040286e034070001f7000510101316402004077
  | 7, 0, 13 => 0x404c25034070c80070000404c0a034073b0007000510100a00407184437000040840a0340801c0070005104c0a1d80d0200770000404cb63ac0d01c007000043300a034012580070000404c0a034011340070000404c09004070e800700004028ea004073a40070008204c0a020071840070000404c0a034013a00070005104c0a0340103c2a70000404c071843a0001f7000e702c0a0340101c0c7000043980a0900101c007
  | 7, 0, 14 => 0x132140d004070a86d70000404c0a12c0d0001f70000404c0a03401140007000f604c0a034330c80070000404c0a004181840070000404c0a034013d4007000f401013028f3004077000bd04c0a034070c84570000404c0a0349c0c00070000404c470340101c0070000404c0a3c8f101c0070000404c0a3c00d0040070000404c0a0041d3bc007000133b80a0340801c0070000404c0a034ed0c80070000404c0a1b007184007
  | 7, 0, 15 => 0x40280d1b00710c00700004028f90340101c997000bd04c0d004070e84570000404c0a30c070001f7000e702c0e0340101c00700013028070c8610a8007000130380d004070a8007000130280d01c2a0008870000404c0a004073e0007000820280d0200710c00700004028f70340101c0070000404c0d004ed0e8007000130280d01c870a8007000132f80a034010c000700004034070e8430001f70000404c0a3c8070001f7
  | 7, 1, 0 => 0x42240a090012480070000404d020340101c0070000404c0a03407001017000040280d0041810c007000040840a034011940070000405c0a034010c0007000044000a034012bc0070000404c0a004073fc007000fe010130280d004fd70000a1b80d004070a80070000404c0a034082100070000404c0a034083f00070000404c0a29c07184007000043ec0a0340101c007000f604c0d004330e80070000404c0a034fa01c007
  | 7, 1, 1 => 0xa034070c8430a80070000404c0a0350b01c007000040280d0050a10c0070000404c0a0349e4240070000404c0a034014200070000404c0a0340141c1170000404c0a1480d0c00070000404d060340101c0070000404c0a1f80801c38700051010130280d01c5470000404c0a0640103c00700004028240040f0003870000404c0d004074140070000404c0a4100d01c00700013004071843a0a80070000404c0a0343040c007
  | 7, 1, 2 => 0x404c0a0340101d1270000405c0a034014440070000404c0a0900101c3b70000404c0a034d10c0007000130280d0c02a0001f70000404c0a034014400070000404c0a0340743c0070009704c470580101c0070009704c0a058070001f70000404c0a0350e01c007000040840a0340103c0070000404d063c80101c0070000404c210080101c0070000426c0a034070c89970000404d0d034220c8007000044300d0040710c007
  | 7, 1, 3 => 0x404c0a458010740070000404c590080801c007000043300a0340f0001f7000044540a0340103c00700013028f2004070a8007000130284b034010a80070000405c0a0580101c0070000404c0200422074007000131200a0340801c007000e702c0a0340101c007000040280d29c0710c00700013028b82dc070a8007000510100a034240040f70000404c0d004074506d7000130280d004070a80070000444c130280d01c007
  | 7, 1, 4 => 0xbd04c0a034071145470000404c0a0344603c0070000404c0a4680d0040070000404c0a0049a1840070000404c0e0340129400700013028760340721c0070000404c0d36c070e8007000044641a0340101c007000040280d0040f46000700013028c3004070a80070000404c0a034280001f70000404c0d08c01088007000040281a0340803c0070000404c0d020070e80070000404c0a45c0101c0070000426c0d004070e8997
  | 7, 1, 5 => 0x132f80a034070c80070005101013029200340770000405c0a03401210007000132f80a0351f01c007000931d80d0040710c007000040280d004074780070000404c0a034011e00070000404c0a0351d01c1f704c760340200407000458000510101302809004077000044700a0900101c0070000404c0a0340146c00704c0a1d80d004071143880000404c1e0340101c00700051010130280d11007700051010130280d004407
  | 7, 1, 6 => 0x12504c0a0340101c007000cc0280d0040f0a80070000404c0a03401294007000ca0680d004070a80070000404c0a03401490007000130280d2700f0a8007000510100a0340710c1f70000404c0d0040748c007000131200a0340103c0070000a2186e0340101c0070000404c0d270070e80070000404c0a2dc07488007000040280d0049a10c0070000404c0a0340f0c80070000404c0a0352101c0070000404c0a0340f23c007
  | 7, 1, 7 => 0x130280d004074a0007000513d8130280d004337000f604c0a034440cc0070000404c0a034180001f70000404d270340101c007000bd04c0a034011004570000404c0d0040f0e8007000130280d004280a80070000404c0a034ab01c007010bb0280d0900103c0080000404c590080103c00700051010130280d004ed70000405c0a034070c800700051010130940d004077000132f80d004070e80070000404c0a00407498007
  | 7, 1, 8 => 0x40280d0900803c007000040280d0040f3a40070000404c0a034010c01c70000404c591480201c0070000404c0a0340801d2f70005104c0a004071842a7000040280103c6110c007000044b80a0340101c00700013028760340803c0070000404c0a034014b52c70005f04c0a0340801c007000040282e00407184007000132d80d35c070a80070000404c0a0340101d2b70000404c0d004074a8007000044a40a0340101c007
  | 7, 1, 9 => 0x404c0a034014dc11700051010134340d0042270000404c0a0340101d367000510280d0040710c2a700004029350900103c0070000404c0a0049618400700013034070e82a0001f70000404c0a00534184007000130288630c0101c007001330280d004074c80070000404c0a0048b1840070000404c0a034302500070000404c0a034014c40070000404c0d0c0320e80070000404c52034070e80070000404d300280d01c007
  | 7, 1, 10 => 0xb401013034070e80070013b04c0a0340801c007000130280d004180a80070000404c2300407088007000042240a090070001f7000040280d0048b10c00700051010130280d36c077000040281a034010600070013a0280d004074e40070000404c0a0043018400700051010130280d0200770000404c0a0353801c0070000404c0a03415210007000e702c0a0346c01c0070000404c0a03408100007000130280d1b0070a8007
  | 7, 1, 11 => 0x404c0a034010c03b7000045080a0340101c0070000404d410340101c0070000404c0a034015000070000404c0a034af0c80070000404c0a034f1268007000044fc0a0340103c007000040280d0049610c007000040280d4f8074f40070000404c0e0340101c0c700000010210080101c0060000004c0a034010801160000402c0a0240101c0070000404c0a0240801c0070000404c0a0340f0005470000404c0a0353c03c007
  | 7, 1, 12 => 0x45100a0340101c00700051010130280d2700770000404c0d054070e80070000404c0d004af0e8007000040286e0340101c4570000404c0a034012101c70000404c0a034083b40070000404c250340801c0070000450c0a0340103c007000040840a004071840070000404cbb03401088007000c604c0a0340801c007000130280d29c070a8007000040280d0043010c0070000404c0a0349a0001f7000041300a0340101c007
  | 7, 1, 13 => 0x404c0a03401524007000130280801c610a800700051010130280d0040f7000130280d0040f048007000040280d5200710c007000042146e0340101c6d70000404c0a0340101c0c70000451c0a0340101c0070000404c0a03401518007000130280d004200c00070000404c0a034011800070000404d450340101c0070000404c660340101c00700004028190040710c007000f604c0a034080cc007000bd04c0a0340801c457
  | 7, 1, 14 => 0x130280d0049a0a800700051010130280d0c03270000404c0a034015340070005101013028520340770000404c0d004070e81c7000130280d004075300070014b010130280d01c0070000404c2c034010c00070000404c0a004841840070000404c0a0240103c0070000404d06034012680070000404c0a034920c80070000404c0a03c610001f70014a04c0a0340101c4570000404c0a034070c81c70008902824004070a8007
  | 7, 1, 15 => 0xbd04c0a0340103c457000130289c01c610a8007000130280d01c2a0015170000404c59004071c8007000131200a004071840070000404c0a03401540007000130280d004070a94f7000040280d1180710c0070000404c0e0340101c0070000404c0a034075381f70000426c0a0340801c9970000404d0d034080880070000404c0d004950e8117000040282e034070001f70000404c850340101c6d7000040280d0040f2bc007
  | 7, 2, 0 => 0x130287602007184007000130280101c61554007000040286e30c0101c007000040280d01c3210c007000045500a0900101c007000b41440404c0a034077000130280103c610a80070000404c0a034f10c00070000404c0a1bc0101c007000040280d0040f348007000040280d01c8f10c0070000404c0a0340101d5370000404c0101c610e80070000404c0a45823004007000040286e0340101c0070000404d5203401088007
  | 7, 2, 1 => 0x404c0a034013080070000426c0a0340103c99700051010130280d004af7000130280d01c200c8007000130280d01c2056c007000040340101c3a10c007000130280d01c2023c0070000a0b80d004070a80070000404c0a12c0d004007000045680a0353e0c000700004164020040710c0070000404d59034015600070015704c0a0340101c007000135580a0340101c007000480280d0040710c0070000404c47034010c0007
  | 7, 2, 2 => 0x130280d01c2a5880070000404c0a034015840070000404c0a5800101c007000131200a034d701c007000040280d0040757c0070000404c0a0355e01c0070000404c0a0355d0c01f7000130340101c200e8007000040281a034012580070000404c2c034070c80070000404c0a034db03c0070000404c0a004075700070000404c0a034070e01f70000404c0a0340803c00700004029160b80107400700051010130280d054077
  | 7, 2, 3 => 0x404c0a034010a0007000040280d01c430005470000404c0a5a40101c0070000404c47034012100070000404c0a034840001f7000040281a0640101c007000043300a0340103c007000043281a0340101c0070000404c0a0349c03c0070000404c0a004075a00070001359c760340101c007000040280d004075980070000404c0a034015940070000404d640340101c007000130280d0040758c4570000404c0a0346c01c0c7
  | 7, 2, 4 => 0x404c0a5c00d004007000131200a034070001f70000404c85034014286d70000405c0a0340103c007000045bc0a0340103c0070000404c0a5b8070e01f70016d04c0a0340101c00700051010130280101c6170000404d6c0080101c0070000404c47034070c80070000404c0a034015ac007000512900404c0a0340770000402824004075a80070000404c0a034014284570000404c23004070e8007000132f80a0340103c007
  | 7, 2, 5 => 0x404c25004071840070000404c0a5d40d01c0070017404c0a0340801c0070000402807184430001f7000130280d004840a8007000510100a0340101c437000045680d4f8070e80070000404c0a034015cc007000040280d0044010c007000130280d03c2a0001f70000404c0a034082bc0070000404c0a034075c80070000404c0d01c3a0001f7000040280d004075c40070000404c25034012480070000404c0a1480d03c007
  | 7, 2, 6 => 0xbd0280d0040710c4570000404c0a034015f80070000404c0a034082541170000404c0a0057d5f000700051010130b00d004077000130280d020075ec0070000404c0d005100e8007000040280d004ed10c0070017a04c0a034010cc0070000404c0a034014280070000404c0a5e40101c387000130280d5e0070a80070000404c0a5dc0101c007000130287e004070a838700004028090040710c0070000404c0a034015d8007
  | 7, 2, 7 => 0x404c0a034016100070000404c0a0340160c0070000405c0a0341501c0070000404c0a034016080070005101013028230040770000404c0a6040101c0070000a00407184430a80070000404c4a0340101c0070000404c0a090070e01f700180010132140d0040770000404d160041d0e80070016f02c0a0340101c007000c1010130280d0c0007000f60280d0043310c0070000404c0a0357f01c007000e702c0d004070e8007
  | 7, 2, 8 => 0x404c0d27c9e0e80070000404c0a0340f250007000040280d36c0710c0070000404c0d03c320e800700051010130280d01c1f70000404c0a0340161c007000046180a0340103c007000040280d0200710c0070000404c0a0340103c1c70000404c0a6140101c007000044340d0042210c0070000404c0a034a50c8007000041300a034010c00070000404c0a034da278007000040680d0640101c0070009304c760340101c007
  | 7, 2, 9 => 0x136300a0340801c0070000404c0d004070e83170000404c0a0340101d8b7000000101308c010880060000404d190080101c00700004068240080101c0070000404c0a008070e01f7000132f80a004071840070000404c0a6280101c0070000404c4b034010880070000404c0a024070001f7000046240a0340101c007000510115a0280d4f8077000040282e034010001170000404c0a034076201f7000041300a4580d004007
  | 7, 2, 10 => 0x5139c0b0280d004077000040280d22c3210c0070005104c0a0340101c2a7000040280d0040f10c0070000404c0a0340101d9070000404c0e034010c00070000404c0a0340101d8f7000045680a0353e3b40070000404c85034010c06d7000046380a0340101c0070000405c0a0040718400700051010134180d004077000040280d2700710c0070000404c2c0340801c007000040298d0340103c007000132180d004070e8007
  | 7, 2, 11 => 0x40340122c3a10c0070000404c0a034016500070000404c0a034014d00070000404c010c0610e80070001364c0a0340101c4570000404c0a008010a0007000e702c0a0240101c0070000404c0a0340122c0070005101013029160041d70009d04c0a0340101c457000040280d0059210c0070000404c0a3440718400700013028071842a0001f70000404c0a08c0801c0070000404c0a034016440070000404d0d08c01088007
  | 7, 2, 12 => 0x404c0a2e0b70c00070000404c0a034010c00070000a0340710c2a0001f70000404c0a0341501c1c70000404c0a6600d01c0070000465c0a0900101c0070000404c0a6580d01c007000130280d00433114117000040280d0c03210c007000130280d0042003c007000041300a034070c80070013b04c0d020070e800700004028520340710c0070000404c0a03401258007000b41440404c0a0343070000404c0a03401654007
  | 7, 2, 13 => 0x5104c0a2180d004077000040284e0340101c0070000404c85034070c86d70000466c0a0340101c0070000404d0d0340115c007000040840a0340101c0070000404c0a0340103cdc7000136680a0340101c0070000404c0a034300e01f70000404c0a0640101c00700004034010c03a10c0070000404c2c0340103c007000132f80a0340101c9970019904c0a0340101c0070000426c0a034072641f70000404d0d034220001f7
  | 7, 2, 14 => 0x405c0a034070001f7000130280d004071004570000404c0a00492184007010131d802004070003880000404c070c8610e8007000045680a0353e03c0070000404c0d01c3a0008870000404c0d01c870e8007000043281a034010c00070000404c470340103c0070019f1440404c0a034077000130280d004076799d7000132f80a034070001f7000040280d004af10c007000130280d020076700070000404c0e034070c8007
  | 7, 2, 15 => 0x40281a0340103c0070000404c0a034016940070000404c590080101c007000040280d0048b6900070000404c0d0c03a0001f7000040840a034010a00070000404c0d0040768da270000404c0a12c0d0c8007000040280d0040710c1c7000132f9060340101c007000f604c0a034010cc3170005101013028010c0617000040280d005a110c007000043281a0640101c0070000404c0a034011dc007001a0010130280d004077
  | 7, 3, 0 => 0x43300a0340f0c8007000043281a034070c80070000404c0a034016ac0070000404c470341501c007000130280d344070a8007000f604c0a034016a800700013028860340801c007000131200a2e00d01c0070000404c0a0340801c317000040680d00407001a97001a804c0a0340101c007000130280d00440000457000170280d004070a80070000404cc3004070e8007001a7010136980d0040770000404c5912c02004007
  | 7, 3, 1 => 0x1b204c0a034016c4007000040b00d0040710c0070009304c76034010c0007000130280d005b00a8007000130280d270076bc0070000404c0a034a701c3870005101013028070c861700051010130280d01c8870000a0340101c2010c0070000404c59008010a0007000040284b06c0d0040070000404c0a034016b8007000040281b0340101c0070000404c02004076b40070000404c0a034280c80070000404c0a034016b0007
  | 7, 3, 2 => 0x404c0a034013b4007000130280d004920a8007001b50109b0280d004077000040840a0080101c0070005101013028c3004077000c1010130280d03c0070000404c0a0350a0c80070000404c0a6d00101c0070000404c02004070a00070008204c0d020070e80070000404c1a0640101c0070000404c0a034011000070000404c0a034016cc0070000404c0a3c40718400700051010130280d0c01f70000404c0a034920001f7
  | 7, 3, 3 => 0x404c0a30c0801c0070000404c0e0340103c007000040280d004076f40070000404c0a034011880070000404c850340103c6d70000404c0d0049a0e80070000404c0a034016f00070000404dbb0080101c0070000404c0a034016e80070000404c0a034076e4007000136e0760340101c0070000404c0a004076dc3870000404c0a034016d80070005104c0a034010c02a7000040281b03402004007000bd04c0a0340101c457
  | 7, 3, 4 => 0x404c0d704070e80070005104c0a034070c82a7000040280d03c3210c0070000404c0a0349c01c007000130280d004070ac0070000404c0a034011940070000404c0a0246c01c0070000404c0103c610e80070000404dc00340101c007000040280d004076fc99700051010130280d1b00770000404c680340101c007000040280d0040718c007000040840a034010c0007000046f80a0340103c00700051208130280d020077
  | 7, 3, 5 => 0x1c5010130280d00407700013029c40340101c0070000404c0a034300c80070000404c0a1480d01c0070000404c0a03407001c370000404c0a06c0d0040070013b04c0d004077080070000404c0a034960c80070000404c0a03401648007000040b80d004070e80070000404c0a0340119c0070000404c0a0348b0c80070000404c0a2e0b703c0070000404c0a0340103c0070000404c0a034460c0007000040280d27c9e10c007
  | 7, 3, 6 => 0x404c0a034012bc0070000404c0a0340171c0070000404c0a7180101c00700004164210080101c0070000004c0a03401100456000040280d0048b03c007000040840a034070c80070000404c59008010c000700004028240080103c0070000404c0a1484b034007
  | 8, 0, 0 => 0x404c0a0340101c000c6000010137300a0340101c0080000404c0a0340101d3d0020002080404c0a034010c00080000404c0a2e00d02007002000010130280d2700101c008000040280d0048b01c4300200001013029cb0340101c0080000404c0a0340101d9e00200004c0a0340135c070a80080000404c0a0340101dca002000010130280d004077240080000404c0a004070c061002000011c804c0a0340101c0080000404c0b0280d00430002000010130340101c610e8008
  | 8, 0, 1 => 0x10130280d01c94001c000000404c0a034012480070000001013034070c83a001c000100a0340101c3010c0080000404c0d004072783a002000010130280d0040711411800000010130280d00407071c00010130280d3c80101c0080000404c0a1d80d00407002000010130280d004077380080000404c0a4580101c6100200001013028b8034b701c008000e7010130280d0040f002000010130280d7340101c0080009304c0a0340101c2a002000010130280d0043303c008
  | 8, 0, 2 => 0x1440404c0a034010c1c00010130280d004300c80080000404c0a035d40040700200004c0a0340101c3a0a80080000404c0a1480d00407002000010130280d74c0101c0080000404c0a035d200407002000010130280d004077080080000404c0a0341601c0007e00001013028860340101c00800004330130280d00430002000011d104c0a034070001f80000404c0a035d001c0007e000010130280d30c0101c00800000010130280d00495045c00010130280d73c0101c008
  | 8, 0, 3 => 0x404c0a034015f407002000010130280d3680101c00800051010130280d020070020001440404c0a0340101c0f80000404c0a4d40d0040f002000010137580a0340101c00800000010130280101c61001c000109b04c0a3c80101c008000130280d004070a80007e0000100a0340101c434e400801013028760340101c000e24003d8130280d004070a800800004568130280d4f807002000010130280d005d501c00800004029160340101c430020000109b04c0a0340101c008
  | 8, 0, 4 => 0x404c0a5b80d004070020000000404c0a0340101c3b70009304c0a1d80d00407002000010130280d004076fc008000132d80a0340101c2a0020007600404c0a0340101c0080000404c0a03401254300020000108904c0a034070001f8000040280d0040710da4002000010130287e0340101c0080000404c0a0340801c1d002000010130280d004220001180009704c0a0341600407002000010130280d27c070c80080000404c0a2e00d0040f002000010130280d005d701c008
  | 8, 0, 5 => 0xe704c0b0280d00407002000010130280d004074dc008000bd010130280d0044000200001013029da0340101c0080000404c0a0340101c000460001440404c0a034014f80780000404d0d0280101c61002000010134582c0340101c0080000404c0b0280d01c32002000010130281a0340101c0080000404c850280d00430002000000040280d0040710c0070000404c0a00407184000e2000011d904c0a0340101c0080000404c590280d00407002000010130349f004070e8008
  | 8, 0, 6 => 0x404c0a3000d00407002000010130280d0040777c00800082010130340101c3a0020001440404c0a0340103c008000040280d0040710c000e2000010130280d004070000c80000004c0a0340101c20001c000101302c0d004070e80080000404c0a0340101dde002000010130280d7740101c0080000404c0a0340101c22002000010130280d00407001dc800082010130280d01c32002000010130280d0040776c008000130280d0580101c2a002000144bd010130280d004078
  | 8, 0, 7 => 0x404c0a034010c0004b2000010130284b0340101c00800051010130280d0040727a00001013029e20340101c00800004330130280d01c32002000010130280d7840101c00800004568130280d00430002000010130280d004077800080000404c0a0340101c00336000224130280d004070a800800000010130b00d00407001c00010130280d01c300001f8000f6010130280d004070c6000010130280d0040f0740080000404c0a0340101c001160000100a3a80d0040710c008
  | 8, 0, 8 => 0xf4010130280d0040700200000051010130340101c3a70000404c0d004070c83a002000010130280d7980101c0080000404c590280d00428002000010130280d005e501c00800004330130340101c3a002000010130280d0200703c0080000404c0a6980d00407002000010130280d004077900080000404c0a4580d01c0007e00078c0404c0a004071840080000404c850340101c001b60000000404c0a034080c00070000404c0a0340101dad00200000051010130280d01c327
  | 8, 0, 9 => 0x404c0a034017a807002000144047a4130280d004078000000101311c0d00407001c000000404c0a034070001f7000130280d004070c02a002000010132140a034070c8008000e7010130280101c610020002d051010130280d01c0080000404c0a004070cc610020000000404c0a034f101c0070000404c0a0340101da3002000010130280d7a00101c0080000404c0a0349501c32002000010130280d2540723c008001e7010130280d00407002000010130280d00407250008
  | 8, 0, 10 => 0xe70100a0340101c430020000100a0340101c3310c0080000404c0a035ed00407002000010130280d004070a0008000042240a034240040700200004c0a4580d004070a80080000404c850340101c3a002000010130280d7b00101c0080000404c0a7ac0d00407002000010130280d02007184008000043300a0340101c0f002000000045680a0353e01c00700051010130280d27c0101e0002f40404c0a0340801c00800004550130280d004070020000101303401254070e8008
  | 8, 0, 11 => 0x404c0a7d00d00430002000010130287e034a701c00800000010134180d00407001c000115a04c0a034070c80080000404c0a0340122c43002000010134340a034070001f8000510101302c0a0340101e000010137cc0a0340101c008000047c8130280d00407002000010130280d01c000e01f8001f11440404c0a0340101e000010130280d004077c0008000047bc130280d00407002000010ca04c0a0340101c008000130280d004070a9ee0020005280404c0a0340101c008
  | 8, 0, 12 => 0x404c0a034014f80f002000010131300a0340101c0080000404c0a0340101c001b6000010130280d7d80101c00800004568130340101c3a00200001013029f50340101c0080000039c0b0280d00407001c00000130280d004070a80070000404c0a12c0d00801002000010130280d5740101c008000512080404c0a0340101e000010130280d0080101c0080000404c0a2e00101c61002000010130280d004302340080000404c760680d004070020000000404c0a0355d01c1f7
  | 8, 0, 13 => 0x404c0a7e40d00407002000010130280d004070600080000404c0a0340101df800200014404330130280d0040780000404c0a034010c02a002000010130280d0040f18400800004028b80340101c430020003f851010130280d0040780000426c130280d0049a0020000000404c0d020070e80070000404c0a2e00d004070ee0001440404df70280d0040780000001013029160041d001c002f40404c0a0340103c0080000404c0d004070e800266000010130280d0043010c008
  | 8, 0, 14 => 0x404c0a0340101c007ea000010130280101c1d1840080000404c0a0340147407002000010130280d27c0801c0080000404dbb0280d00407002000010130280d004b70c000800051010130280101c61002000010130280d004075a8008000134340a0340101c2a002000010130280d004074280080000404c0a0340101db7002000010130280d004080c00080000404c0a0340103db100200004c0a0340101c2a00038800051010130280d004070ca0001440404c0a034f3004078
  | 8, 0, 15 => 0x510100a0340101c430020003d80404c0a0340101c008000e7010130280d01c0007e0000000404c0a034012940070000404c0a034070cc0007e000010130280d0f00101c0080000404c0a0340101c3a00200025c0404c0a034012100080000404c5902802004070020000000404c0a0349f2780070000404c0a0340101dfd002000010130280d004070d000800000010130280d03c32001c00011fc04c0a0340101c0080000404c0a0340103c9e002000010137ec0a0340101c008
  | 8, 1, 0 => 0x202010130280d004070020002080404c0a0340801c0080000404c0a1b80d00407002000010130280d0040758c0080000404c0a0340101e0100200001013028d0004071840080000404c0a0340101d2d0020008000404c0a0340101c008000040280d0040707443002000010130280d01c327fc0080000404c0a035fe004070020000000404c0d0040f0e80070000404dbe0280d004070020000101302c0a0340801c0080000404c0a0340101cfd0020001440404c850280d004078
  | 8, 1, 1 => 0x404e0a0280d01c0007e0008240404c0a0340101c0080000404e080280d004070020000101302a070340101c0080000404c0a0349f0040f002000010130280d0640101c00800097010130340101c3a0020000101302a060340101c0080000404c0a0340101e05002000010ca04c0a034010600080000404c0a0340101c9a002000010130280d01c3210c0080000404c0a0340101c00812000010132d80a0340101c0080000404c0a1d80d00430002000010130280d80c0101c008
  | 8, 1, 2 => 0x404c0a0348e004070020000000404c0a00430184007000001440404c0a0340801dc0039c130280d004070a80080000404c0d004070e843002000000c1010130280d01c007000130280d004070cc2a00200069c0404c0a0340101c00800051010130280d00407266000010cc04c0a0340801c0080000404c0a2e00d01c0007e0000109b04c0a034010c00080000404c0a034070c82a00200014404568130280d0040780000404c0a00407184cf002000011d104c0a0340101c008
  | 8, 1, 3 => 0x20d010130280d004070020000115a04c0a034013b40080000404c0a0340825407002000010130280d004073bc0080000404c0a8300d004070020002080404c0a0340103c0080000404c0d0040801c3a00200001013028240080101c008000040280d0040710ce9002000010130287e034010c00080000404cb6028b803407002000010130280101c0f1840080000404c0b0280d0040f002000000040280d0048b10c0070000404c7603402004070020000101382c0a0340101c008
  | 8, 1, 4 => 0xbd010130280101c6100200004c0a2e00d004070a80080000404c0a0053e01c61002000010132140a034db01c00800093010131d80d004070020001440404c0a034070001f8000040280d3140101c430020000101302a0e0340101c0080000404c850280d020070020000100a0340101c0f10c0080000404c0a034010c000046000010130281a034010c00080000404c0d004b701c3a002000000040280d0043010c0070000404c590280d00430002000000041300a0340101c007
  | 8, 1, 5 => 0x404c0a0340101c0083e000010130280d00407258008000044344c0280d00407002000010590840a0340101c0080000404c0a3e40d0040700200000051010130280d0040f70000404c0a1d80d01c32002000010130280d0040f0c800800000010130280d00407031c000101302916034010001180000404c0d004070e9c9002000010130280d01c1d0001f80000404c0a0340122c07002000010cc04c0a0340103c00800004328130680d00407002000010130280d004220c0008
  | 8, 1, 6 => 0x404c0a0340101c450e200001013029160340101c00800000010130380d00407001c0014497010130280d0040780000404c0a0340801c00266000010130340200407088008000040280d0040718443002000010130680d004070006d80000404c0a034012540f0020000000404c850340101c6d70000426c130280d01c320020000115a04c0a0340801c008000bd0100a0340101c43002000010130280d004070c0008000040280d0053e01c43002000010130280d00430000458
  | 8, 1, 7 => 0x404c0a0340103c360020001040404c0a0340101c0080000001013004071843a001c000101302a120340101c008000130280d004070742a002000010138440a0340101c008000000100a1b80d00407001c00010130287e034070c800800051010130280d0040710e0006000404c0a0340101c0080000404c0a0340101d22002000010132140a0340103c0080005104c0a0340101c2a002000010130280d004074e40080000404c0d004070e9c20020000121004c0a0340101c008
  | 8, 1, 8 => 0x10130284b03401001c00010134340a034010880080000404c0a0340101e140020000119704c0a0340101c0080000001013028b82dc07001c000000404c0a0340101c0070000404c0a034070c800046000010130280d004076a80080000404c7e0340101c3a002000010130281a034070c8008000000100a034070c843001c00010131640a034070c8008000002d051010130280d01dc000100a0340101c9e10c0080000404c0a0340101da400200084c0404c0a0340101c008
  | 8, 1, 9 => 0x432813028190040700200001013028ea0340101c0080000404c0a034070c800116000010130280d004072000080000404c0a0340101c00856000010b204c0a0040718400800000010130280d01c3807dc00010130280d2b80101c00800000010130280d0200f001c00010ca04c0a034010c00080000404c1a0340101c3a0020000115a04c0a0340103c008000000100d004070e843001c00010130280d01c220c80080000404c590340101c3a0020000108104c0a0340101c008
  | 8, 1, 10 => 0x404c0a0340101e18002000010130280d004300006d8000040281a0340101c0f002000010130280d01c610001f800097010130280d0200700200404c0a034020040703c00900082010130280101c6100200085c0404c0a0340101c0080000404c0d004070e800116000010133000d004070e8008000e7010130280d00407032000010130280d004074c8008000040280d27c0101c43002000010138580a0340101c0080000404cb60680d00407002000010130280d008010c0008
  | 8, 1, 11 => 0x4400130280d00407002000010130280d004330001180000404c0a004071861a002000208040280d0040710c0080000404c0a03401864070020000000404c0a034010a00070000404d930280d004070020000100b0280d0040710c0080000404c0a0340801c43002000000043300a0340103c0070000404c0a034070c894002000000043281a0340101c0070000404cee0280d00407002000010135640a0340101c0080009d010130280d00407002000010130280d0240101c008
  | 8, 1, 12 => 0x404c0a0049501c610020002d051010130280d0040780000404c0a034e000407002000010130280d004300e800800004328130280d01c32002000010cc0280d0040710c0080000404c0a034070004515200004c0a0340101c610a80080000001013034070e80007dc00010130280d0061e01c00800051010130280d0061d01e000010130280d004078700080000404c0a0340101c006a60000101303424004070e8008000001440404c0a00407185c000101386c0a0340101c008
  | 8, 1, 13 => 0x40280d0049501c43002000010130280d0050703c0080000404cb60280d004300020000000404c0a03401428007000138800a0340101c2a00200087c0404c0a0340101c0080000404c0a0340201c32002000010ca04c0d004070e80080000404c0a034014b430002000010130280d0040f10c00800097010170280d00407002000010131200a0340101c00800051010130281a0340101e000000510100a0340101c43700051010131640a0340101e0000100a0340101c3210c008
  | 8, 1, 14 => 0x221010130280d004070020002080404c0a034070001f80000404c0a0348e00430002000010130340101c3a0006d80000404e0a0280d0040700200001013029350340101c0080000404c0a0340101c40002000010130280d004b703c008000042140a0340101c430020001440404c0a0340101c45800000010130280d29c07001c000101303402004070e80080000404c0a0340101c3807e000010130280d01c320006d80000404c0a034010200f0020000100a0340101c43310008
  | 8, 1, 15 => 0x404c590280d020070020000111504c0a0340101c0080000404c0a1d80d0040f002000010130280d01c320e80080000404c0a034010881d002000010130280d004073b40080000404e220280d004070020000115a0280d0040710c00800051010130280d0900101e0000009304c760340101c0070000404c0a1f80d02007002000010130840a0340101c00800093010130340101c3a002000010130280d75c0801c0080005101013029a60340101e000010130340135c070e8008
  | 8, 2, 0 => 0xe7010130280d1b00700200025c0404c0a0340101c1c80000404cb60280d01c32002000010130340101c3a0001f800004890130280d00407002000208130280d004070a80080000404c0a0340101c00622000010130340101c3a001a280000404c0a034070ca0100200088c0404c0a0340101c00800051010130280d00407002000010130280d00407460008000001440404c0a0340707dc00010130281a0340801c008000f604c0a0340101c33002000000040280d0200710c007
  | 8, 2, 1 => 0x404c590280d0040f0020000101302916034010c00080000404c0a0340101c006760002f4130280d004070004580000404c0a034d0004070020001440404c0a03402004078002261440404c0a0340101e0008940404c0a0340101c0080000404d670280d02007002000010134340d004070880080000404c0a1f80d0040f002000010130280d020070004580013b010130280d00407002000010130280d004075600080000404c0a034da0040f002000010130280d254070001f8
  | 8, 2, 2 => 0x5124c0404c0a0340101e00004c0a03401254070a80080000404c0a03629004070020000100b0280d0900101c0080000404c0a03424020070020000000404c0a034012580070000404c0a0340101ce90020003d80404c0a034010cc0080000404c0a03628004070020001440404c0a0340135c07800000010130280d0048b001c000101303416004070e80080000404c0a0680d0040f0020000005104c0a0340101c2a70000404e270280d00407002000000040280d0040f10c007
  | 8, 2, 3 => 0x40280d0040801c43002000000040840a0340101c0070000404c0a004078b86100200004c0a8b40d004070a80080000404c0a034018b007002000010130280d004078ac00800000010130281900407001c00010130280d3140101c0080000404c0a0340101c0f0020000122a04c0a0340101c0080000426c0a0340101c00266000010130280d0040f00045800004224130340101c3a0020000000404c0a034010c00070000404c0a004071842a002000010130282c0340101c008
  | 8, 2, 4 => 0x404c0a0363200407002000010130280d004076c400800000010130280d11807001c000101302a310340101c0080000404c0a1d80101c61002000010130280d004078c00080000404c0a4580d01c320020000114304c0a0340101c0080000404d0d0291603401002000010130280d0080801c0080000404c0a0340101c008be0002f40404c0a0340101c008000040280d004b701c430020004e8040280d0040710c00800051010130280d0040707e000010130280d01c300c8008
  | 8, 2, 5 => 0x10131640200407001c00010130280d0080103c0080000404c0a0057d01c61002000010130280d004072bc00800000010130280d01c32001c0025c0404c470340101c008000048d0130280d0040700200024c0404c0a0340801c0080000426c130280101c610020000000404c0a0340723c0070000404e330280d00407002000010ca04c0a0340103c0080001302c0a0340101c001160000110004c0a034010c000800051010130280d0580101e000010130280d00407424008
  | 8, 2, 6 => 0x404c0a03416020070020000123704c0a0340101c0080000404c0b0280d004070020007c40404c0a0340101c008000040281a0340101c43002000010590280d0040710c0080000404c0a0040708861002000010130280d27c0101c008000040287e0340101c43002000010130280d004070023680000404c0a004071840004600001013028520340201c0080000404c0a0340103c001b6000000040281a0340103c007000510108904c0a0340101e000010130280d004078d4008
  | 8, 2, 7 => 0x404c0a5b00d00407002000010130280d0040f36400800000010130280d00440001c00010130280d3cc0101c0080000426c130280d01c0007e000010cc04c0a0340101c0080000404c0a034011f0070020000108904c0a0340801c0080000404c850280d004071160000100a0340101c43000458000045d0130280d004070020000101302876034070001f80000404c0a0340101e390020002c40404c0a0340101c00800238010130280d004070020000000404c0a03407000547
  | 8, 2, 8 => 0x4568130280d00407002000010130280d0040f258008000040280d0080101c43002000010132e00d004070e8008000043280a0340101c43002000010130340101c3a2fc0080009b04c0a0340101c2a002000000bd04c0a0340101c4570000404c0a0340101c72002000010132140a0340101c0080000404c0a034070001f0460000000404c0a034013b40070000426c134180d00407002000010130280d0043056000800013028760340101c2a0020000116f04c0a0340101c008
  | 8, 2, 9 => 0x404c0a0340101dff0020000000404c0a1480d01c0070000404c0a03401278300020000100a0680d0900101c00800000010130280d0040f001c00010138e80a0340101c00800000010130280d27007001c002f40404c0a034010c00080000404c0a034014f83000200404c0a03402004070004590000404c0a4580d0040f00200004c0a0340101c220a800800000010130280d36c07001c0004c0a0340101c2a0001180000404c0a0340103c300020000100a0340101c430006d8
  | 8, 2, 10 => 0x404c0a034012bc0070023c010130280d00407002000010130280d27c010c0008000bd010130280d01c32002000010130280d0040741c0080000404c0a034070ca2b002000010130280d0040710c008000bd010130280d11807002000010130280d27c072780080023b010130280d00407002000010130280d01c0f0c80080000404c0a034010c0af0020000000404c0a034300c8007
  | 9, 0, 0 => 0x10130280d004070006d8000130280d004070a8007010130280d5740101c008010130280d0080101c008010ca04c0a0340101c0080000404c0a034070001f7010130280d00407000458010130280d00407088008010130280d00407000118010130281a0340101c008000040280d0040710c007010131640a0340101c008010130287e0340101c0080000404c0a004071840070109b04c0a0340101c00801013028760340101c008
  | 9, 0, 1 => 0x10130280d27c0101c0080000404c0a034070c8007010130280d004072780082f40404c0a0340101c008010130280d0053e01c008010130280d0040703c0080000404c0a034010c00071440404c0a0340101c0080000404c0a0340101c00701013029160340101c008010130280d004070c0008010132d80a0340101c008010130280d004070001f83d80404c0a0340101c008010130280d004070e8008010130280d004d701c008
  | 9, 0, 2 => 0x10130280d0040710c0080000404c0a0340103c0070115a04c0a0340101c008010132140a0340101c008010130280d004070c8008010cc04c0a0340101c0080101302c0a0340101c008
  | 10, 0, 0 => 0x404c0a0340101c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
  | 6 => 74
  | 7 => 84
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
  | 0, 0 => 0x3b9cb303732d819b7336b6da800000cc00000000000000d80000000000000000198000000d83fffff00000000ffffffff000000000330000000198000036d80000000000ff000000ff00000f000003c73bc3ef9e3bc3bf8e33fffffffffffff000000000000
  | 0, 1 => 0x380033034000019b400036d8380f80fe000000f800fff0fc001c01f007c3fcf01fc3fc300ffffffffffff0000000000000000ffc00000000003fffc0000000380f80fe00ffc0f800fff0fc0f1c01f007c000001fc3fc300fc00000000000000e78ef0ef0000
  | 0, 2 => 0xffc00007c00003fffc00000fc07007c0000000007f0ff0c00000000000703c0e39e3bc3bc0e307f07ff031f0c4e071f0e0e07cffc003fffc0003fffc0003ffc3fffff00000000066d0000000003b9cb303732d80000000000007007c01f0000007f0000003f0
  | 0, 3 => 0x3c73bc3ec00000000000000e000000ff000000ffd0000f0001c0000330d0198330200dabfffff01f0ff3c0000000000000380033034000019b400036d8380000fe000000f8000000fc001c000007c3fc001fc3fc000ffc0ee00cc0dcc80066dccd0db6a
  | 0, 4 => 0xffc7fccffc01fffffc00bc9fc3f0ffcfff000fcfff000fcfff0e00003f803fc03e003fc03f03c7000001f0000007f0000003f00001c00003fcd01983fc200dbc00e00cc00cc800000ccd0d80afc0003ffc00003ffc00003ffc3fffff00000000066dccda0000
  | 0, 5 => 0xe387c8c834cddbf9b4cca89d947e000cdfd000007fd0000dbf0fc4634cfc8cd27fffffffffffc00e00cc00ff800000ffd0d80ffffffc0000000000033340000000000ffffffff00000000ffffe03e0007fc00ffe003ffc00fc000e70cc00ccb40660ccd8db6a
  | 0, 6 => 0x3fc001983fc000dbc00000cc00000000000000d800e00003f8000003e003fc03f0038fffffe0ffffff80ffffffc0f03b9c80000000019b733680003fffff0e310f0418710f101c73ffffff303732d8000000000003f118d33f23349f99233252495
  | 0, 7 => 0xe3fe0c07c3fcf3e03c03cc0fffff000ffff00000000ffff000ffc000007c00003ffc000000fc00000001c0ff380780ff0c038f1c01f3c7fbfffc0000000000007f07f01ff003f07ff000f03f0e047c4c80b31d7f98b30a49da87007c01f0ff3c000000000000
  | 0, 8 => 0xe03e000003fc03e003ffc0003c00000f1cef0fbe78ef0ef0000fffffc0000000000000000000000000c00cc0b2e78ef0efc308003ffc0003fffc0003fffc003c00e70cc00ffb40660ffd8db6f000003fffffffffffffffffffc0ee72cc0dccb6066dccda0000
  | 0, 9 => 0x380033037fc0019b7fc036dbc70000cdf0000007f00000dbf00380033034000019b4000000038e000fe0d0000fe6d0000ff6003b9cb3037fed819b7ff6b6dbc00000cc00ff000000ff00d80f1c01f3f83c030c1fc3fc33f00380f8000000000ff8effff0000
  | 0, 10 => 0xffc7fccffccdfffffcccbc9fd400000ffffffffffffffff000003c00c003ffc0c003ffc0c003c00000000000000000000000001ffffc07fc03fc1ffc03fc0fc000000f1cefffbe78effefe38f00000000000003fffffffffffc0ee72cc0dccb60000ccd00000
  | 0, 11 => 0xffc1f000000003fffffc30000000ffff1ce0f04e78e0f10e383000003ffffffffe648cc97fffc00fffffff00000000fffffff0000003003302c8000000000003f1fff33f2fffff992ffff249ffc3ff3ffc3fff3ffc3fff3fffc0ee7233f23349066dccda2495
  | 0, 12 => 0x39c3300332d000033343602b800000000ff00f800ff00000f00000330000000198000036d8070f8301f000c307f000f303f003fffc003ffffc003ffffc003fff18f33ff334bf99f33272495e3fe0ff83c030fe03c03cff0000ee72cc0d0000066dccda0000
  | 0, 13 => 0x1c000007c000001fc3fc000fc3ff000ffff0000f8000000fc00e03e03f803ff0000000000000000000f1ce0000e78ef0efe380fc4637303732dbe648cc976da800000f1cefffb0000ff00000ffc79c8cfcb32dbe64b3368926b80f8000000000f800fff00000
  | 0, 14 => 0xfc4634cfc8cd27e648cc97ffff80f8000000000f800fff000001ffe0007ffff001fffffc00ffc0e000cc0d0000000000000000fc463708f30ec878730f2b1c67fffffffff00ffffff00fffff0e3fe0ff83c030c1fc3fc300ffc00000f1cef0fb18710f101c73
  | 0, 15 => 0x380033037300019b730036dabfffffffffffff07f0ff0c03ff03b9cb303702c819b7336b6da3fffffcc0dccb6066dccdadb6afc4634cfcbffffe648cc94927c0e18dcc0d3349066d3325db65fffffc0000000000000003fffc00e00cc00cc800660ccd0db6a
  | 1, 0 => 0xfffffffffffffc61c43c43fffffffff00000000f800fff00000ffffffffffffffe003ffc3f03c0ee720000cc34066dccda036a000000cfc8cd27ffffffffffffffffff1cef0fbffffffffe38cffc1fffffc00fffffc003fffc07f00001ff000007ff000003f0
  | 1, 1 => 0x3c73bc3ec1833032b0c23f118df3fef3fbff9ef3efe79d000000c708c1278608c0948213fffff0e310f0400610c10186203bfff3037fffc19b7ffff6dbf8ff83fe0ffffff80f00f3fc0fffc1f3fffffcf3fffffc33fffffffff0e310f04000000000000
  | 1, 2 => 0xfffffc07c3fcf3fffffffc0ffff1fff33f2fffff992ffff249ffffffffffffffc19b7336b6dabfffff0000000018710f100000fffffff803ff03fffffffff03c0e070cc0dcc34066dcc08db6afffffc00000003fffffffc003c000000000ffffffffffffffff
  | 1, 3 => 0x3b9cbf73ff3ff9fbff3ffefb800000c00cc0b2060cc0cac308ffffff303732dbfffffffc000000000ffffffffe78ef0effffffffffffffffffffffc0003ffc00ee72cc0dccb6066d0000db60ffc003fffc00000000000000000ee72fe0fccf7066dccdaff6a
  | 1, 4 => 0x3c73bc3ec1e03c0300e33f0000fff00000f8000000fc0003b9cb3034000019b7336b6d8000000f1cef0fbffffffffe38c03b9cbf837ffd819b7336bfdbffffff0e31000018710f101c70fffffc00c40013fffffffc01c07007c01f0ff0007f0ff0c03ff
  | 1, 5 => 0xfc4000cfc80003e648000092407007001f0cc3407f0cc0803fa000003ff3bffec00000003fe3ff018c33f03348f99033242495000003ffffc3ef9e3bc3bffff380f8000000000f800fff00000e03e03f8000003e0000003f00000000f1cef0fbe78ef0efffff
  | 1, 6 => 0x703c0e01e03c0300e3380f80ffcefffbff8effffff8f03b9c80000000019b733680d8000000f1cef0fbffffffffffff000003f73ff3ff9e3bc3bfefbbfff83ffff00c3ffff00f3fff0e3fe0ff83c030ffffffffffffffffff00000000ffffffff0000
  | 1, 7 => 0x1c01f007c000f01fc000300fc3fffff00000000ffff00000000fffffffffffffffffffffc00038eff2fe0dfff6f800fff0fc0fe3be03f837ff03f9b7ffc3fdbc0ee72cc0dcc80066dccdadb6a1c01f007c3fcf01fc330200fe87007cf1feffffe7feffefe3ff
  | 1, 8 => 0x1fb9f8000000039ffffffc0003fffff01f00000ffffffff03f0003fffc73bffff9e3bffff8e3c000000000f0fb0000f0ef000c1c01f007c3fcf00003fc00003c0eff2cc0dfff6066dfffadb6ffffffc38c43c13fffffffffffc7f07f01ffff3f07ffff0f03ff
  | 1, 9 => 0x3c038030f8038038f800000000fdcef0fbe78ef0effb8ce3bfcbf837ffd8000000000003ffe72ffffccb6ffffccdafffa1c01f007c3fcf01fc3fc300fc3fff80ffffffc0fffffff0ffffe03e0ff803ff0fe003ffcff03ffff8000000000ffffffff0000
  | 1, 10 => 0x3c003c3038003c3838033fffffcc0d0000000000000000fffffffffffcf0000000000003ff181ffff0041ffff0021fff0fffffc00000003fffffffc92547ffff01ffffff07ffffff03ff000003c003c3039e3bc3bf80338ff83ffcff0fbff8ff0ffff8c
  | 1, 11 => 0x3c038030f9e3bc3bf800000000c00c0000e78ef0efc300ffc00337f40003fffc00036fc3fffffffffffff00000000d800000003c73bc3ef8003c38380300e000fdcff0fbe7eff0effbec00000300300000183000030c000000000000000ffffffff03ff
  | 1, 12 => 0xfffffffffc0003ffffffffffc3ff07c01f0ff3cffffff0c03ff000000000000038003c380000000000ffffffff00000000fffffffffffffffffc1fc000000fc380f80fe00ffc0f800f0e0fc0cfffffc07c3fcf3fffffffc00000000000000000000000000000
  | 1, 13 => 0xe04604c8080107e00800849003f0ffc00000000fff0fffc0000038003303702c819b7032b6da3fffff0e310004187100101c70000003c003ff038003ff83803c70fff01f0ffff07f0ffff03ff0001f00003fcf00003fc30003ff118d33f23349ffff332f27f5
  | 1, 14 => 0xe38003f8340003e0000003f003fffffcc0dccb6ffffffffdb6afc4000cfc8c127e648c09492507007c01f0ff3cffffffffffff000000000000001fc3fc300ffc7007c01f0ff3c07f0000003f0000003c73bc3ef9e3800038e000ee72cc0dccb607fdffdedbff
  | 1, 15 => 0xe3fe0ff83c030fe03c0003f0000ee72cc0dccb6ffffffffffff0000000000000019b7336b6da80e000cc0d0000066dc0cadb60ffc003fffc0003ffc00003ffc000000f3fef3fbe78ef0efe79dffffffffffffffe0000003f003fff8fffff00cbf99f00f7fc90
  | 2, 0 => 0xfffffffffffffc19b400036d8380f80fe00ffc0f8000000fc001fc1fc07fffffc1ffc003c0ffc00000f1cef0fbe78ef0efe38c000003c73bc3ef8608c094821000e00fc00ffc0e000fff0f80ffffffffffffffc000000000003ff18dffff3349ffff3325fff5
  | 2, 1 => 0xfffffc38c43c1001c03c0001cc00000ffcefffbe78ef0efff8fe3bfcbf837ffdbf9b7ffebfdbf80f80fe00fffbf800fffffc0f000003c73bc3ef9fbff3ffefb80ee72cc0dccb60000ccd0d80afc463408c00c0060400c001047f118d01f03308f99233250095
  | 2, 2 => 0x1c01c007c3fcd01fc3fc200ffc7ee7ecdfdffbe07fdffdedbfffff9cbfffc0003ffff336bffc0000000000000007ff000f03f000000000000003fffffffc0003fffffcdfdffbe0000000000000380000000000019b400000d800ee72000d0036066dccda0360
  | 2, 3 => 0x39e380000000000ff20000fff60000fffa000f1c01f007c3fcf01e03c0300e33ff07cffffff3cffff0000fff003b9c3303732d019b733636da80ee72cc0dccb6066dccdadb6afc3e03ffc3ff03ffc3ffc3fffc0018d00003349000033250005
  | 2, 4 => 0xe03e03f803ffffe003ffc3f03f8ff83fe0f0000f80f00f3fc00ffc1f000000003ffffffbc00000e000cc0d000000000000d8001fc1f007fc00f01ffc00300fc38ff830e010000180100101c00000003c73bc3ef9e3bffff8e3c00000f1cef0fbe7feffefe3ff
  | 2, 5 => 0x1c01f007c3fcf0000000000003ff000ffff00c3ffff0000fff0ffffffffffffffe648cc949257f118d33f233490000000000001fb9fbf7fffffc0000000000007f07fffff00ff07ff000ffff0ffc003f8340003fffc0003fd8000000ffffffff00000000fff0
  | 2, 6 => 0x3e648cc949257ffffffe0dfff60000000000001f81f337f7fcf01ff7fc336ffc0ee02cc0d0082066d00d2db60ffc003fffffffffffc0003fffc00000ffff000000000000fff003b803303732c819b7336b6da800000f1cef0fbff8effffff8f
  | 2, 7 => 0xffc1c3ffff30d3ffff3023ffe800000f1ce0000e78e0000e380003ffc00003c1000003c40000c00000f1cef0fbe7eef0efe3ecfffffc07fc00fffffffffc0fc3fffff0000ffffffffffff000f003ffc000000000003fffc000000000f1fff0ffe78ef0efe3fc
  | 2, 8 => 0xfc0003fff80003fff80003ffc3f1fff33f23f4df9923f352497e03e03c003ff03e003ffc3803f8e000ffcf0000ffef0000ffe0ffc003ffff02cbffff032bffe3ff000ffff0000ffff000003f0e03e03f803fc03e003ffc3f03c0e000cc0dc080066dc0c0db68
  | 2, 9 => 0xfffffffffffffc00000003f03c000000000000018710f101c7303b9cb3037fed819b7336b6da800000ffffffff00000000db6a000003fffffffffffffffffffffffffffff0000ffffffff000003bfcf303733dc19b733ef6da8000000000f0fbe78ef0ef000c
  | 2, 10 => 0xfffffc00000003fffffffc0ffffffff00000000ff8effff0000fffffc00000003e03c03cc0003ff000ffffff00ffffff00fffffffffff73ff3fc00000000000380ff0fe00fff4fe60fff8ff6f000003fffffffc0000000000000ee72cc0dccb6066dccdac308
  | 2, 11 => 0x1c7ffc07cbfffc064bfffc027c00000f1cef0fbe7fff0efe3fcffffffffffffff9e3bc3bf8e338ef82fe0d00c2f80d00f2fc0000000000000000183303280003ff000fffff0fbfffff0effffcfc7e37ffcbff27e64bffd7f27f8018032003340f80033202405
  | 2, 12 => 0xe03e03f803ff03fe3bfffff03c00fff0000ffff0000fff0000f03b9cb303732d819b7ffff6dbf80f80fe00ffc0f800ccd0fc0a0000000000000000000003fffc00000f1cef0fb00000000e38c0381c3303730d019b400036d807007c0000ff3407f0ff0c036f
  | 2, 13 => 0xfffffffffc0003fffc0003ffc07007cf1feffff07f0ff0c03fffffffc00000003ffff3368000070e7ccdf0ffbc07f0ffdcdbfffc4634cfc80003e648cc94924000f83000000c3000000f300001c000007c3fc001fc000000fc38ff83fe0f00c3f80000f0fc00
  | 2, 14 => 0x1c01f007c3fcf01fc3fc30003c0ee72cc0d00b6066d00dadb60000003c73bc3ef9e3bffbf8e33fff8000000000fffffff0000003b8033037320019b400036d83fffff0e310f0418000f101c03003ff00003fff00003fff0003ff118d33f2ff49f992ff25249f
  | 2, 15 => 0x3c73bf3ef9e3bf3bf8e3800e70cc0cccb6066cccdadb6ae3ffcff83f33dff9bf33effda80ee02cc0d0082000d00d2d8001fc1fffffffffc1ffc003ffffffffff0000cc34ffffffff036afffffffffffffc0003fc00003c00000f1feffffe78ef0efe3ff
  | 3, 0 => 0x380033034000019b7336b6dab80000ffce0000ff8e0000ff801c000007c3fce01fc3fc300ffc0ee72cc0dccb6066dccdadb6003b9cb303732d819b733436da80fe73cc0fccb7066fccdbdb6a1c01f007c3fcf01ffffc3c0ffc7f07f01ff003fffffffffffff
  | 3, 1 => 0xfffffc07fc00fc000000000003fe000fffd0000fffd0000fff01fb9cb37f732d81ff7336b6feb80f80f1cef0fbff8effffe38cfffffffffffffc00000003f0007007c01f0ffff07f0ff0c03ffffc003c7f80003fffc00038fc07ee7ecdfdffbe000000000000
  | 3, 2 => 0xffc1f3fffc0003fffffc33ffc00000000000000e78effef0000fc7e3ccfc8cf2fe648cfdc92540ee72cc0dccb60660ccd8db6affc003fffc0003fffc000000000efffcc0dffff066dccdadb6a038003303702c819b400036d83ffffffff0fffc000000000000
  | 3, 3 => 0x3fffffffffffffffffffffffff00000000ffff000003fffffffc00000000000000000fe00ffc000000000fc0fffc00ffffc000ffffc000fffc3f0ffc00000000fffeffff0000fffffc00000003fffffc300000000000000ff00e78effef000f
  | 3, 4 => 0xe03e03f803ff03fffffffffffc0000000000000f800fff0fc0f03b9cb303732d81833336b6c2800e720000ccb60000ccda000afffffffffffffc1ffc003c0fc07f07f01ff003f00000000000003b9cb3037f3fc19b7f3ff6dbb8ff830e010000ffffffffffff
  | 3, 5 => 0x3c73bc3ec000000038e33f118d33f20049f9920025249003c00c003c000c003c000c00000ee72cc0d0000066d0000db6003b9cb303732d819b733680dabf118dfffffffff9923325fffffffe03ffffff00000000000003fffff00000000fffff0ef0000
  | 3, 6 => 0x3e03c03cff0000e0700000cc34066dcc08036a003ffc0003fffffffffffffffc7007c01f0ff3c07f0f00c03fcfc4634cfc8cd27e648cc940003fffffcc0d0000ffffffffdb600380000000000019b4000000000e000cc0dccb6066d0000db6a
  | 3, 7 => 0x3fffc003fff000fe000000ffff0000fc00003ffc0003fffc1ffffffc0ffc0ee72cc0dccb6066dccdafffffc3ff007c3fcf3ffc3fff00ffff100c33f23308f99233042495fffffc38c43c1061c43c400003ffffffe00ffc0f800fff0fc0f
  | 3, 8 => 0x3bfff30373ed819b73f6b6dac7107d01f2ff3d07f2ff0d03ff000003f83c030ffffffffffffffffff00000000f80000000000fffffc000000000000000000007f07f0000000007ff000f0000000000073800ef9e3bc3bc0e0380f80cc00ff80f800fff0d80f
  | 3, 9 => 0x3803f73bf3ef9e3bf3ffee380ee72cc0dccb6060cc0cac3081c01f0000330d01fc3fc300dab8ee72fe0dccb6fe6dccdaff6a1fb9fb303732d81ff7ff7b6da8000000000cc000000cc00000a0381c8003400d819b400280d83ffe00ffffcc80ffffccd0fffa
  | 3, 10 => 0xffffffffffffff9e3bc3bc0003f0ffcfffefffffffeffffffffffc003fffc00039e3800038e000ee72cc0dccb6e7effcffdb6a0001c00703f0f01f83f0300fb80ee7200000000e7effcff0000ffc003ffffc3effffc0003ffc00ee72fdcffcff066dccdadb6a
  | 3, 11 => 0xfffffffffffffc0003fffc003ffff8fffff33cbf99f33f7fc951c0000000000001fc00000000380f80ffcefffb000000000000000003f83c030c00000003f0007ee7e01f0ff3c07fdffde03fffffe03ffffffefffffffffffffffffffdcffcfffffffffffbee
  | 3, 12 => 0xfffffff8000003fffffffff003ffffff1cef0fbe78ef0efe38c03b9cbfffffffc19b7336bffff8ff8300000000f80f00f30000fffffff83c030ffffffffff0007007cc1fcffbe07fcffcec3ff1c01f00703c0e01fc3fc300e3000e00000000000000ccd00000
  | 3, 13 => 0xffffffffffffffffff336bffe800000cc0dccb600000000db6a03b9cb3737f2f81fb7f37b6fbbff000fffff0fbe78ef0efe38c1c0003c7f800039ff800038fc3fffffffffffff0780f00c038c00000000000003fffffffc00007000001f0f03807f0f00c03fc
  | 3, 14 => 0x3fffc0003ffc00ee72fdcfccb6e7efccdafbeae03e03f803ff03e003ffc00003f11fd33f2ff7dfff2ff2d27ffe00003ff3bc3effe3bc3bffe33ffff2fffffff6fffffffaffffffc003fffc0003fffffffffffc000000e310f04000000001c73
  | 3, 15 => 0xffc00038c4000061c4000071c000000000000000000ff000000e03e03f8000303e00003c3f003fff80ffff0000fffffff0fff0e3bfcbff3fffffffbfffffffbfff000fffff0fb0000000000001c01f3c7fbfcf39ffbfc338ffc00070c00cccb6066ccccac36a
  | 4, 0 => 0xfffffffffffffc1ff7ff7b6ffffffff01f0ff3c07f0ff0c03ff1c01f007c3fcf0198330200dabffe72ffffccb6000000000000038003f73c00039fbc0003ef83fffffffcefffbffffffffff8f03b9c83004301001843040618bffffffff0fffcffffffffffff
  | 4, 1 => 0xfffffff803ff00000000000003ffffffffffffff800fff00000fffffffffffffffffffffff03f8000000000000f80000000000e03e03ff03ffe3fe03fff3fe3f80f80ffcefffbf800fff0fc0fffffff30033203ffffffff602bf007cfff0ff3cfff0ff0cffff
  | 4, 2 => 0xfffffff803ff03fffffffc00038eff2cc0dccb6fe6dfffadb6a03b9c8000000000000000000000000000000000066000000360ffffffffffc3effffffffffff07007cf1cef0fbe7feffefe38cfffe03ffffff03e003ffc3f03fffe72cc0dccb6ffffccdadb6a
  | 4, 3 => 0xffffff003302cbffffffff0c23fffff00000000e78ef0ef0000000000000000039e3bc3bf8e3000fffffffffff0000fffffffffffffffffffffff9b7ffebfdbf8f000fe0f0000f80f0000fc00ffffffffffffff9e3800038e0000070000000000660cc080000
  | 4, 4 => 0xfffffffffffffffe3bfffffe3ffffff00000000ffffffffffffffffffffffff03ffffffffffffff000fffff038fffff00cfffcfffffc0003fc03fffffffc003fff000cc0d0000ffff0000db60ffffffffffffffffffffff6dab80f80fffffffff800fff0ffff
  | 4, 5 => 0xffc00000000000000000000003ffffffffffffff80f00f3fc001c01f3fffffffc1fc3fc33fffffffffffffffffe000f0e0e00ce03e0038003c0060003c40700fffffcfffffffcfffffffcffff1c01f00003fc001fc3fc30003c7007cf1feffffe78ef0efe38c
  | 4, 6 => 0xfff9cbfffff3fffffff3fffff87007c00000000000000000000fc463400000003e648cc940003fff80fe00ffc0fffffff0fc0fe3bfcbf803ff03f9b7ffebf03c0ee72f1cef0fbe7effcffe38cfc3ff3ffc3fff01fc3fc300ffffffffffffffff0000ccd0d80a
  | 4, 7 => 0x3fffffffffffffffffffffe38cfffffffffffcf3fffffffffffffeffefffdfffefffdfffeffff03b9cb303732d8198330200dabffffffffffffffffffffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x27b9cb317732d8b9b7336b6daac8800dea055007ab55550fdbf9501015bd554515bc15401bffffffffa90aaaebffffffff9000b721037bd55451fbd55543fffe4052856a0ff0052b0ff006dbf48ca5fc73bc3ef9e3bc3bf8e33fffffffffffff854aaaaf0240
  | 0, 1 => 0x27a10331751050b9b511436dabc8fa8fea0ffc0fab5fff0fdbf9d15f15fd7fcf15fc3fc31bffffffffffffffff854aaaaf0240ffe102a4280003fffd55424003c8fa8fea0ffc0fab5fff0fdbf9d15f15fd7fcf15fc3fc31bffd23297a10aa0ebe78ef0ef8000
  | 0, 2 => 0xffe103fffd5453fffd5543fffe7457c0100aa2857f0ff0c000048ca5fc73bc3ef9e3bc3bf8e31142c0f091f0c4e2c4f0e0e1ccffe103fffd5453fffd5543fffffffffa90aaaebaf6feeff900027b9cb317732d81122222809027457c57f5ff3c57f0ff0c6fff
  | 0, 3 => 0x48ca5fc73bc3ee142a82bc0802c8f28dea0ff807ab5ffd0fdbf0511c1115730d0198330212dabfffffffffffff854aaaaf0240b7a1037bf55451fbf55543ffffc8800fea05500fab55550fdbf9d15a15fd7fc515fc3fc01bffc9ee60cc5dcc942e6dccd0db6a
  | 0, 4 => 0x4dc35c857c01fe152800bc0901bcad4a95500fcad4500fc9240f234a3fa83fc03ead7fd43f6fe7404057f5551457f055006fff9515e15bd7fcd15bc3fc21bffc88e20cc00cc802a25ccd0d92aff2103ffd55453ffd55543fffffffffa90aaaebaf6feeff9000
  | 0, 5 => 0xd58768cbf4cddb5360cca89b56fe840dffd55147ffd5550ffffd84634ce88cd27eeddddd7f6fec8f28dea0ff807ab5ffd0fdbffffffea42aabaebdbfbbfe40000000056f55514000000006ffff23ea2a156ab53ead7ffc249009ce70cc55ccb42e65ccd8db6a
  | 0, 6 => 0x9515a15bd7fc515bc3fc01bffc88800cc0044002a254450d92af234a3fa83fc03ead7fd43f6fd8bfbfa80aaaeba80faaff900027b9ca20222288b9b7336a4002dcd680e310f0418710f101c73ffffffb57fbbfe152aaabc09036118d33a23349d19233252495
  | 0, 7 => 0x62ea0ffbfd575ea03c03cfffffff840ffff5514854a00000240ff2103ffd55453ffd55543fffe6053c57e4ff3857b0ff0c6fbfdddfffdffffffe152aaabc090037057015f003f054a000f02404553c5915f31d6198b30a52daa7457c57f5ff3c0540aa0c0240
  | 0, 8 => 0xf23ea3fa83ff03ead7ffc3f6fd23297f1cef0fbe78ef0ef8200fffffea42aabae152aaabc000123297e14ee0fbe78ef0efc308001efc0002abac0002aabc0002dcf78def5ffb47ef5ffd8ffff0000015bd55451ead55543fffc9ee72cc5dccb62e6dccda9240
  | 0, 9 => 0xb7b5a37bf7fc51fbf7fd43fffefc840dff555147ff55550ffff27a10331751050b9b511424903de840fefd5514fefd5550ffffb7bdeb7bf7fed9fbf7ff6bfffec8d28dea0ff007ab5ff50fdbf9d15f00402a8a15fc3fc300003ebfbfa90aaaebffbfffff9000
  | 0, 10 => 0xddc77ccffccdff5768ccbc9b540000056f555147ab55550924090d4ad5aabfc0d4aebfc0db6fd23297a10aa0eb850aa0af00000dcb5c057c03fc152802bc0903637bff7eefffbf7beffefefbf00000000000001ead55543f6fc9ee72cc5dccb62e6dccda9240
  | 0, 11 => 0xfff5f2a42aa8a3fffffd72400123528f1ce5a10e78e5a40e38c0000015bd5545142404401bffc007bf56f5ffff0000aaaf6fff48ca5f853b83ee142a82bc0801217bf2102aaeb8102aaaf0000ff3ff3ffd7fff3ffd7fff3fffc9ee729aa899a22e6dccdab495
  | 0, 12 => 0x2739c3315732d0b99733636dabc8d28fea0ff00fab5ff50fdbf27210331551050b99511436daa742c357f555d757f055a36fff00defc002aabac002aaabc00036318f33aa334bd19a3327249562ea0ea028030ea03c03ce40009ee72cc5dccb62e6dccda9240
  | 0, 13 => 0x9d15a15fd7fc515fc3fc01bfffff840ffff5514ffff5550fffff23ea3fa83ff020002aa80000123297f1cef0fbe78ef0efe38cd84635955d99774648cc952dab637bff7eefffbd7baffaf6fbfd858c8ce8a668b464a66289257c8fa8fea0ffc0fab5fff0fdbf
  | 0, 14 => 0xd84634ce88cd274648cc95b6ffc8fa8a800aac0fab5fff090000ddfa0057eab50152aaa8009009e840cc5d4414044800000240908c6b09b30ec8d8730f2b1c65bfad7a95f00ffad4f00ff924062ea0ea028030f4ae9568db6fd23297f1cef0fb9d3ba5bf1e33
  | 0, 15 => 0x27b18331773050b9b731436dabfffffffffffffd7faffaf6fff27b9cb317732d8b9b7336b6dabfffffed5feeffaf6feeffdb6ad84634ce88cd274648cc9492549e9cdcc5d665d2e6d6675db6afffffea42aabae152aaabdb6fc9ce60cc55cc942e65ccd0db6a
  | 1, 0 => 0xb735a17bd57c5061c43c41fffffffffa90aaaebffffffff9000fffffffffffffffffffffffffc9ee72cc5dccb62e6dccdadb6a0000004a804401ead55543f6ffffffff9cefafbfffffffff38cffe15ffffd54fffffd557ffffc37040015f0014054a00000240
  | 1, 1 => 0x48ca5fc73bc3ee9c3b83bf0c236339ff3eef3fbf79ef3efe79d484214c608c1270608c0948212dcd680e310f0408610e10186227bfff3177bbfcb9b7bbff6da98ba83a80a00c3a80f00f39000fff5f3fffffcf3fffffd73fffedcd680e310f0400400a000040
  | 1, 2 => 0xffffffffffffffffffffffffff617bf33a2bbebd192bbaf2495fffffffffffffebdbfbbff6daadcd6808000a0018710f101000fffffffeabffaffffffffff6fc9ec70cc5dcc342e6dcc58db6afffffea42aabaffffffffe400000000000000007ab55550fdbf
  | 1, 3 => 0x6ffbdff77ff3ffbfbff3ffefb802212c04cc0b2260cc0cac308ffffffb57fbbfffffffffe490123297f7fff5ffe78ef0efeffffffffffffffffffffffffffffc9ee72cc5dccb62e6dccdadb6affe103fffd54521528000009009ee72cc5dccb62e6dccdadb6a
  | 1, 4 => 0x48ca5fc73bc3ef1e2bc2bd8e33fc840fff55514fff55550ffff27b9cb317732d8b9b7336b6da923297f1cef0fbffbff5fff38c27b9cb7bf776d8b9b7336bfffedcd680e310f0418710f101c73fffffea46eabbffffffffe41027457c57f5ff3c57f0ff0c6fff
  | 1, 5 => 0xd84000ce8844034648440092567447057f5dd3457f0dd086fff0000015b91544000000001beff6018c33a03348d1903324249548ca5fdfffd7ff9e3bc3bfbfffebfbfa90aaaebffbfffff9000f23ea3fa83ff03ead7ffc3f6fd23297f1cef0fbe78ef0efefbf
  | 1, 6 => 0x800514713c0e11e03c0318e33ebfbfffeefffbffbfffffffbf27b9cb317732d8b9b7336b6da923297f1cef0fbffbff5ffffbf48ca5fd77fd3ff9e3bc3bfafbbffac3ffff55d7ffff55f3ffff62ea0ea028030feafd57cff6fffffffffaaffebfffffffffdbf
  | 1, 7 => 0xd0150055400f0150000300903fffffa90aaaebffffffff9000fffffffffffffffffffffe4903deffafefdfff6fefdfffafffff7bfa3fbf7ff53fbf7ffc3fffc9ee72cc5dccb62e6dccdadb6a9d15f15fd7fcf15fc3fc31bfff777fff7fffffff7feffefefff
  | 1, 8 => 0xfffffea42aabaffffffffe4003fffffffffffffffffffffffff48deffc73bebef9e3bebbf8e30002970000a0eb0000a0af00009d15f15fd7fcf15fc3fc31bffc9effacc5deef62e6deefadb6ab735a038c43c11ebd57d43f7fe7757f57ffff3f57faff0f6fff
  | 1, 9 => 0x40ca0e8028030e8038038e0001aba97fdcef4fbefaff4fffbaef7bfebfbf7ffda1122aaa80903ffe72ffffddb6ffffdddaffff9d15f15fd7fcf15fc3fc31bffffffe8ffffffd4fffffff0fffff23eaffa83ff0fead7ffcff6fffffffa90aaaebffffffff9000
  | 1, 10 => 0x400a03c203c3038a13c3838633fffffed5feeff854aaaaf0240fffffffffffffe152aaabc0903ff8c1ffff5555ffff5571fffffffffea42aabaffffffffed254377ff015faaff054aaaaf024048ca5fc62bc3af9e3bc3bf8631aba97f9cef0fbef8ff0fff38c
  | 1, 11 => 0x48ca5e842a83af9e3bc3be000123297e14ee0fbe78ef0efc308ffe103fffd5453fffd5543fffffffffffffffffaf6feeffdb6a48ca5fc73bc3ef9e3bc3bf8e31bfad7fddff4ffefeff4fffbee00800301310040983101030c2000000000000007ab55550fdbf
  | 1, 12 => 0xffffffffffffffffffffffffffffd7cffffff3cffffff5cffff48ca5e842a83af9e3bc3be000123297f7fff5ff850aa0af6fffffffffffffffff5febfebdbfffc8fa8fea0ffc0fab5fff0fdbffffffffffffffffffffffe49024000056a0550052b055006dbf
  | 1, 13 => 0x40420480080106000800840003fcffca900aae8fff5fffc900027a94b317712d8b9b7136b6da89c84008110004084100101040d01ea3da83ff03cad3ff83b6fe747ff57f5ffff57f0ffaf6fff0014f00002a8a00002a83000036118d33a23349d19233252495
  | 1, 14 => 0xf7a103fbf55453fbf55543fffffffffed5feeffffffffffdb6ad84214ce88c5274648c49492567457c57f5ff3c7ff5ff5cffff000000000000014ac15401b6fe7457c57f5ff3c57f0ff0c6fff48ca5fc73bc3ef9e3bc3bf8e309ee72cc5dccb67efddddaffff
  | 1, 15 => 0x62ea0ea028030ea03c03ce40009ee72cc5dccb67efddddaffff00000000000000a895114364a89ea52cc5dc4b62e6dc4dadb6affe103fffd5453fffd5543fffd23297f3eef1fbe78ef0efe79dfffffffffffffffffffffffffdaba87a90a00cba90f00f79000
  | 2, 0 => 0xfffffffffffffebdbfbbff6dabc8fa8fea0ffc0fab5fff0fdbf0dc15c057c00fc1528003c090363297f7eef5fbf7bef5efefbf48ca5fc73bc3ef162ac2bc8a13c8fa8fea0ffc0fab5fff0fdbfb735a17bd57c50010028000903ff9cdffff775dffff7775ffff
  | 2, 1 => 0xb735a038c43c1041c03c0031cd23297f7eef5fbe78ef0efefbff7bfebfbf7ffdbfbf7ffebffffc8fbffea0ffebfab5fffffdbf48ca5fc73bc3efbebfd3ffeeb89ee72cc5dccb62e6dccdadb6a90042008800c0040400c0010476118d33a23349d19233252495
  | 2, 2 => 0x9d15e15fd7fcd15fc3fc21bffefef7edffdffbe7ffdffdefffffff9cbffff76dbffff776bfffc000000000000000000000000048ca5e842a83affeffd7fe4003fffffffffffff854aaaaf024027a10331751050b9b511436da89ee72885d88b62e6dccda9240
  | 2, 3 => 0x48ca5e842a83af9e3bc3be0000007ba0000aae20000aaaa00009d15f15fd7fcf11f03e8318f33ffd7cffffff3cffffff5cffff27b9c3317732d0b9b733636daadee72defdddb67efddddaffffff3fa3ffd7ff53ffd7ffc3fffc0018d00002249000022250000
  | 2, 4 => 0xf23ea3fa83ff03ead7ffc3f6fd8ba83a80a00c3a80f00f39000fffffea42aabaffffffffe40009e840cc5d44142e6d4450db6a0dc150057c00f0152800300900888000800000008010010100048ca5fc73bc3ef9e3bc3bf8e3123297f1cef0fbf7bef5efefbf
  | 2, 5 => 0xdddfffdffffffe152aaabc0903ff840ffff5514ffff5550ffffffffffffffffff576aeebc9b576118d33a23349810222250000fffffffffffffe152aaabc090037057015f003f054a000f0240ffe103fffd5453fffd5543fffc0000056f55514000000006fff
  | 2, 6 => 0x1424044009257fffffffffffff854aaaaf0240bfb5f37ff7fcf1fff7fd73fffc9ea42cc5d44962e6d44d2db6affe103fffd5453fffd5543fffc0000056f55514000000006fff27b9cb317732d8b9b7336b6da923297f1cef0fbffbff5ffffbf
  | 2, 7 => 0xfff1c3ffff74d3ffff7563fffd23000f1ce5010e78e5040e38c0014a000002800000028000001372d7f5dff4ffe7eef4efebeefffffea57eabfffffffffe4903fffffa90aaaebffffffff9000001efc0002abac0002aabc000123297f1dff0ffe78ef0efe3cc
  | 2, 8 => 0xffe103fffd5453fffd5543ffff615ad33a23b49d1923b252495f23ea3fa83ff03ead7ffc3f6ffff840ffff5514ffff5550ffffffe94bffff56dbffff576bffffff840ffff5514ffff5550fffff23ea3fa83ff03ead7ffc3f6fc9ea40cc5dc4942e6dc4d0db6a
  | 2, 9 => 0xfffffffffffffe152aaabdbffc0000000000000183105101c33b7bdeb7bf7fed8b9b7bb6b6da80000056f55514000000004b6a48ca5fdfffd7fffeffd7fffffffffffffffffffffffffff924027bbcf317733dcb9b733ef6da923297a10aa0ebe78ef0ef8000
  | 2, 10 => 0xfffffea42aabaffffffffff6fffffffa90aaaebffffffff9000fffffea42aabaeb53eabfe4003ffd68ffffff14ffffff50fffffffffff77ffbfe152aaabc0903dcff8fef5fff4fef5fff8ffff48ca5fdfffd7fe142a82bc09009ee72cc5dccb62e6dccdad348
  | 2, 11 => 0x85efc040aabac040aaabc000123297f1cef0fbe78ef0efe38cffffffffffffff9f3bebbf8f318aa82a80800c2a80d00f2900048ca5e842a83ae9c3b83be0003ffad7fffff5fffffff5fffffffa7eb7fe8bff27eedfffd7f6ff4018832a03340d09033202495
  | 2, 12 => 0xfafefffeabffaffefffffff6fc007bf0000aaeb0000aaaf000027b9cb317732d8b9b7336b6dabc8fa8fea0ffc0fab5fff0fdbf0000000000000000000001b6fd23297f1cef0fb850aa0af638c27b1c3317730d0b9b731636daa7457c57f5ff3c57f0ff0c6fff
  | 2, 13 => 0xffffffffffffffffffffffffff777fff7ffffffd7faffaf6ffffffffea42aabaffffffffe4002fcf7cdff5ffbc7ff5ffdcffffd84634ce88cd274648cc94925400283000000c3000000a300009d15a15fd7fc515fc3fc01bffd8ba83a80a00c3a80f00f39000
  | 2, 14 => 0x9d15f15fd7fcf15fc3fc31bffc9ea52885d00b62c4d00da9240d8deffc73bebefdefbffbf8e33fffe8a90aaac0fffffff0900027b98331773250b9b733436daadcd680e310f0418710f101c73001ef00002aba00002aab00003615ad77a2ff49d3b2ff256dbf
  | 2, 15 => 0x48dadfd73bf3ef9ebbf3bfaeb89ee72cc5dccb62e6dccdadb6a67fbcfb17f33deb9bf33ef6da88aa0288080082280d00d290000dc15d5ffd54fc1528003dbffffffffed5feeffffffffffdb6affffffffffffff5febfebdbffd23297f7fff5ffe78ef0efefff
  | 3, 0 => 0x27a10331751050b9b511436dabeb800ffee5510ffbf5550ffbf9d15f15fd7fcf15fc3fc31bffc9ee72cc5dccb62e6dccdadb6a27b9cb317732d8b9b7336b6da89fe73cc5fccb72e6fccdbdb6a9d15f15fd7fcf15fc3fc31bffc37057015f003f7fff555fffff
  | 3, 1 => 0xfffffea57eabfe152aaabc0903fe840fffd5514fffd5550ffffbfb9cb7ff776d9fff7776bffffebfbff9cefafbffbffffff38cfffffffffffffe152aaabc09027457c57f5ff3c57f0ff0c6fffffe103fffd5453fffd5543fffefef7edffdffbe0548aa8e0240
  | 3, 2 => 0xfff5f3fffffcf3fffffd73ffff637bfa10aaaebf7beffef8000d84e3cce88cf2f4648ce9c92549ee72cc5dccb62e6dccdadb6affe103fffd5453fffd554249009efffcc5deeff2e6deeffdb6a27a94b317712d8b9b7136b6dabfffffffffffff854aaaaf0240
  | 3, 3 => 0x48ca5e842a83affeffd7fff6fffffffffffffff854aaaaf6fff0000015bd554500000000009000000056a05500000000006dbfffe10ffffd545ffffd554ffffffffffa90aaaebffffffff9000fffffea42aabaffffffffe4003637bff7aaffebf7beffefedbf
  | 3, 4 => 0xf23ea3fa83ff03ead7ffc3f6fc00000000000007ab55550fdbf27b9cb317732d8b9b7336b6da800632000088a20000888a0000fffffffffffffe152aaabc090037057015f003f054a000f024027bbdf3177b3fcb9b7b3ff6da888800080000007ab55550fdbf
  | 3, 5 => 0x143114040000000018e31210852102004981020025000000c00c0028000c0028000c00009ee72cc5dccb62e6dccdadb6a27b9cb317732d8b9b7336b6dab6118d77f7775dd19233256fffffffa3ffffff52152aaa800903fffffa90aaaebffffffff9000
  | 3, 6 => 0xa014014240009ec70cc5dcc342e6dcc58db6a001efc0002abadead7fffff6fe7457c57f5ff3c57f0ff0c6fffd84634ce88cd274648cc940003fffffed5feeffffffffffdb6a27a10220200000b9b5114240009e840cc5d44142e6d4450db6a
  | 3, 7 => 0x3ff840ffaa5500ffff5550fdbf001efc0002abac0002aabc00009ee72cc5dccb62e6dccdaffffff3ff3ffd7fff3ffd7fff3ffff6110c33a23308d19233042495b735a038c43c1061c43c404103fffffffaaffebfffffffffdbf
  | 3, 8 => 0x27bdeb31773ad8b9b73b6b6daa7557d57f7ff3d57f2ff0d6fff00000000000001ead55543f6fffffffa90aaaebffffffff9000b735a02000280001002800000037057010a002b054a000f000048ca5e853a83ef9e3bc3be0803c8fa8fea0ffc0fab5fff0fdbf
  | 3, 9 => 0x6afadff73bf3efbebff3ffeeb89ee72cc5dccb6264cc8cac3489d15f11557b8f15fc3fc312dabdee72fefdddb6fefddddaffffbfbdfb3577baf9fff7ff7b6da8004204400cc000220cc00492a058148017400d8112000280903ffe60ffffdd94ffffddd0ffff
  | 3, 10 => 0xffffffffffffff9f3bebbe0903fffffffffffffffffffffffffffe103fffd54539f3941038f31bfef7ed5fecffefeffcffdb6a0d11d15757f0f11f83f031afb9bfef7a90aa8ebefeffcff9000ffeb5fffffd7ffffffd7fffffdbfef7fddffcffaf6fecffdb6a
  | 3, 11 => 0xfffffffffffffe152aaabc0903ebb8fbbaa33cbf99f33f7b4959d0100040000015fc154000003ebfbfffeefffb850aaaaf020000000000000000000000000002fef7edffdffbe7ffdffdeffffffffffffffffffffffffffffffffffffddffefffffffffffbee
  | 3, 12 => 0xfffffffeabffaffffffffff6ffffffff9cefafbe7cefaefe38c27b9cb7bf776d8b9b7336bfffd8ba83a80a00c3a80f00f39000fffffea42aabaffffffffe40027677ed7fdffbe77fcffceefff9d15f14713e8e15fc3fc318e3088e20880088802a25ccd09000
  | 3, 13 => 0xfffffffffffffffffffffffffc0000044554414000000004b6a2fb9db7777f2f9bfb7f37befbbffad7fffff5ffe7cef0efe3ccddc103dffd5453dff95503bffffffffffffffffc7cafaaf63cc00000000000001ead5554240027405457f5f53c57f0f50c6fff
  | 3, 14 => 0x1ead55543f6fdbfe72fddfdcb6efefdcdafbeef23ea3fa83ff03ead7ffc24003755fd77f7ff7dd7f2ff2d6ffffaea5fffbbd7effeffd7fffeffffffafffffff6fffffffaffffffe103fffd5453fffd5543fffc0000006310504000000000c73
  | 3, 15 => 0xb7210038c4141061c4144071ce405280000aa0052b0ff000000622a02a0000302a01403c24003fffe8ffffffd4fffffff0ffffffffffffffffffffffffffffffffad7fffff5ff854aa0af0240ddd5f3dffffcf3dffbfd33bffc16672c45dccb6266ccccacb6a
  | 4, 0 => 0xfffffffffffffffffffffffffffffffffffffffd7faffaf6fff9d15f15fd7fcf01d83b8312dabffe72ffffddb6854a888a02406fe103f77d5053bfbd5143efbbfffffffeefffbffffffffffbf2731803044301021843040618bfffffffffffffffffffffffff
  | 4, 1 => 0xfffffffeabffae152aaabc0003fffffffffffffffffffff9240ffffffffffffffffffffffffffc8800a8000000fab555509000fa3ef3ff93ffe3fed7fff3feffebfbfffeefffbffbfffffffbfffffffb42bbbafffffffff64abfcd7cfff5ff3cfff5ff5cffff
  | 4, 2 => 0xfffffffeabffaffffffffe4003deffaec5deef6fefdfffadb6a27b9ca202222881122222800001404044554414066044004b6affffffffffffffffffffffffff777fff1cefafbf7feffefe38cffffa3ffffff53ffffffc3ffffffe72ed5fccb6ffffdddadb6a
  | 4, 3 => 0xffffffa53babefffffffff4c23fffffa90aaaebe7cefaef8000000000000000018a1141038630007bf56f5ffff0000aaaf6ffffffffffffffffffffffffffffd8b800a80a0000a80f00509000ffffffffffffff9f3bebbf8f3014470000088200660cc080000
  | 4, 4 => 0xfffffffffffffffffffffffffffffffa90aaaebfffffffffdbfffffffffffffffffffffffffffff854fffff53cfffff55cfffffffffffeabffaffffffffff6ffff840ed5f4414ffff5550db6affffffffffffffffffffff6dabc8fa8fef5ffd4fab5fff0ffff
  | 4, 5 => 0xffe102a4280002152800000003fffffffffffffad4faaff92409d15f15fd7fcf15fc3fc31bffffffffffffffffe7cefaefe3ccb234a038803c0060c43c4070cfffffcfffffffcfffffffcffff9d15f15e83fca15fc3fc31b6ff777fff7ffffffe7cefaefe3cc
  | 4, 6 => 0xfffbdffffff7fffffff7fffffe7457c0100aa280540aa0c0000d84634840889274648cc940003fffe8ffaaffc0fffffff0fdbff7bfebfaa3ff8bfbf7ffebf6fdbfef7f9cef8fbefeffcfff38cff3ff3ffd7fff35fc3feb1bffffffffffffffffaf6feeffdb6a
  | 4, 7 => 0x3ffffffffffffffffffffff3ccfffffffffffffffffffffffffffeffefffdfffefffdfffeffff27b9cb317732d819a332292dabfffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 102 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 102 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 573 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 573 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 573 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 573 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 7 => 80
  | 8 => 58
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x9845fb439751a6df973c8cc79066cae38c5bedf6887a3a6282bdd06b7f34ac6f7d6d98b07b694c6679f6d084740f871771b922286a77f3216a7398016770f194640b0b2163e67dd563e0daa35b2597be545d04a753877f1851b27c0b51234980508cb8124f794c924f29e0d14d599d444bf172314be2eb4c487a7262471f02be44b8afa143865724411cef863fa462ac3e06d4c33c5a874234169700341521d832607e9c30cc821c2dc2dfc42d3c4e342cb24ee02ba14e5f28d8faf32898237227b71d742616ccf425b09a1424e08d7223d66c011f88a60e1c9b824013a9910b11ed677b0c7697f70ae507220ac65b250508f76c039d8bc802dd72760285c8da
  | 7, 1 => 0xeab87239e74e6f55e11b01c6c946e21fc3de79fcba389469b601938fb398956eb34a013ab2d3af00b28eac9cb288bb04ae42d19aaaa477dfa46037bd99cf7a30
  | 8, 0 => 0xf9cf5244f4062968f11ca230dd4e61d9d3803890d2cc32a8cd087d4bcbf8a2e1c7b2b977bf932072bb57e24fb8d96746b2f317fab074c118aa179779a390573e9d88b8ae92e93b1e8d6ad0bf878bfb777e6dab6a7d7af2fe77e7dc9d73f5bfea61ea5a3f5985c23757071c3855ca6f1f4b68370a493fdda94732c7a146710d2045189047412705513f2081f13ebff62d3d4653de3cecc752378e462f343d60ba2f2a7858264ef7d723ba19b02337f35b1795e8971207000811f56dd8113370610fccaf800ebc67fb0dd52f760c0d30c8089092cb0833f081074f616d04d9263802aad2c502364b0c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 137 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 137 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 874 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 874 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_672 : ∀ i, 672 ≤ i → i < 685 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 672 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 685 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (338854420392217954675047449910602366976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100624__k11_aux

theorem PEqualNP.Outside.V_meta_100624__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338854420392217954675047449910602366976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338854420392217954675047449910602366976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100624__k11_aux.upper, PEqualNP.Outside.V_meta_100624__k11_aux.lower⟩
