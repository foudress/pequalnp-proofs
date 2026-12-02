import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129773__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x4477447744774477447744774477447744774477447744774477447744774477
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccffcc00ccff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccffccff00000000ccffccff00000000ccffccff00000000ccffccff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0f000000000fffff0f000000000fffff0f000000000fffff0f000000000ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8080777780807777808077778080777780807777808077778080777780807777
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x4400447744004477440044774400447744004477440044774400447744004477
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x44774477000000004477447700000000447744770000000044774477
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc00ccff00000000cc00ccff00000000cc00ccff00000000cc00ccff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f00000000000fff0f00000000000fff0f00000000000fff0f00000000000ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc4804477c4804477c4804477c4804477c4804477c4804477c4804477c4804477
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf0f0000080807777f0f0000080807777f0f0000080807777f0f0000080807777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44004477000000004400447700000000440044770000000044004477
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f00000cc00ccfff0f00000cc00ccfff0f00000cc00ccfff0f00000cc00ccff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0f00000c4804477f0f00000c4804477f0f00000c4804477f0f00000c4804477
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(8, 0), (3, 1), (9, 1), (3, 2), (8, 10), (11, 10)]
def r1sG : List Nat := [8, 3, 9, 3, 8, 11]
def r2sG : List Nat := [0, 1, 1, 2, 10, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca3f1d53767389af7041ed5921e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800ff0c505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x13e6ce3ac9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa8afd1ab5b95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe39e30187
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (18, 2), (8, 10), (18, 26), (24, 26)]
def r1sG : List Nat := [8, 16, 18, 8, 18, 24]
def r2sG : List Nat := [0, 0, 2, 10, 26, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19868820701184]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36a54
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e3c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (34, 2), (8, 10), (42, 10)]
def r1sG : List Nat := [8, 32, 34, 8, 42]
def r2sG : List Nat := [0, 0, 2, 10, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (20, 4), (36, 4), (20, 52), (36, 52), (48, 52)]
def r1sG : List Nat := [16, 32, 20, 36, 20, 36, 48]
def r2sG : List Nat := [0, 0, 4, 4, 52, 52, 52]
def mpG : Nat := 0x7f
def pool6G : List Nat := [22076467445760]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x62972e651b5e8d63062a899c01e72fcb
  | 4, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20002000200020000110000001180008000000004400440000000220000002200001000100010001
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x469ab0d166883
  | 4, 0, 0 => 0x8d3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e2a51aaac3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe1c3803
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 5 := by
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

theorem low_52 : Lower dom_52 roots_52 goal_52 5 := S_52.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (20, 4), (7, 5), (21, 5), (7, 6), (22, 6), (7, 23), (19, 23), (21, 23), (22, 23)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 20, 7, 21, 7, 22, 7, 19, 21, 22]
def r2sG : List Nat := [0, 1, 1, 2, 2, 4, 5, 5, 6, 6, 23, 23, 23, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa59365bc463d07ec2c7ac7757e3edc83ca2c1a838fdb5aa098cec75
  | 4, 0 => 0xb98739f58a1670c087f6a35c7ae2baa6435130c238fdb5aa2c857be2066c47c7
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x7700770000ffa000a0800080f000f0ff00008800880f000f
  | 0, 1 => 0x550055cc00ccc000c0aa00aaf00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2813237331632513214323132103
  | 4, 0, 0 => 0x23b942b90423bc428b943b9640231323b142ba94
  | 5, 0, 0 => 0x23b94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcad454a5700540df83ab5352881f
  | 0, 1 => 0x2231bd6a740773b2a0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc3fff303c00ff83c00f00001f
  | 0, 1 => 0x339fc63f00f31bc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (3, 1), (9, 1), (17, 1), (3, 2), (18, 2), (8, 10), (11, 10), (18, 26), (24, 26), (27, 26)]
def r1sG : List Nat := [8, 16, 3, 9, 17, 3, 18, 8, 11, 18, 24, 27]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 10, 10, 26, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x96e3b1fc7335ac2e
  | 4, 0 => 0xfc98ce0ff72357e0f68cf4d7f27bfa63ea7cb964d5ae1594d1d6f1dccb9141e8ae28ec0e9808bf308debeb8486753f205854dc5a53f91fdd41b4d0d721e530411b2e783a12f9078011a548be
  | 5, 0 => 0xfe59022bc60a764cc0b3abc79dfa85c57ca810b7747c911a6a5fbd6e551e2d114dec4760256ff9442543baa6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0c00f000f00c0c0c0cc000c008080808f0f0f00c080c08a0a0a0a
  | 0, 1 => 0xf0a0f0a5050505b0b0b0bf0c0f0c00f000ff0f00003030303000000f
  | 0, 2 => 0xe0e0e0e4040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x441988203
  | 4, 0, 0 => 0x515cb413ca041180945188345012b4518204118a345146b4519c94519a945308041140b4518694314084114804398a04
  | 4, 0, 1 => 0x118ae4518ad4518b04
  | 5, 0, 0 => 0x1460251468940a0518a34518a04aa8c502d4023140805140b4530c502a8c520154f3140a0518ae4
  | 6, 0, 0 => 0x518a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf52d89b64900924fdb92493c
  | 0, 1 => 0xdbd6c3dbffed276e5249b024
  | 0, 2 => 0xb7c240
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80f80fe0f80000f80f8001c
  | 0, 1 => 0xf9cfe301ffe007fe0001f07f
  | 0, 2 => 0xffcfe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 13
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfdb06b34ef76d664c4171feec1bc9e2ab64297369d277db19ad1e5af5d2c8f4b49f520c83734731c223e96a70d9cccbc06d8a0f2
  | 5, 0 => 0xe0c836d4dfc18511de06fcd59d824dfa9d277db17ce430df6a603d985ca6efbe39a061351a9db4f60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x108086101802020000400000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1069519288
  | 5, 0 => 0x49248a489
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_11

namespace S_58
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (32, 0), (18, 2), (34, 2), (8, 10), (42, 10), (18, 26), (24, 26), (58, 26)]
def r1sG : List Nat := [8, 16, 32, 18, 34, 8, 42, 18, 24, 58]
def r2sG : List Nat := [0, 0, 0, 2, 2, 10, 10, 26, 26, 26]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4d11c56b
  | 4, 0 => 0xbca3bb9d914f048687ff54451d5f388d
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a004040404040404068280000282800040404040404040400a000a000a000b41414140000000282828002828280400040004000400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x47c4578457e45634
  | 5, 0, 0 => 0x57c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd8527e2ad827a54fae40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8007e03f807c00f83e0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f783fa47a452f2d161bd657a30e37e3e90d863f3a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x21
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 0, 8)] (by decide +kernel) (by decide +kernel) low_52

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (3, 1), (9, 1), (17, 1), (3, 2), (18, 2), (12, 4), (20, 4), (7, 5), (13, 5), (21, 5), (7, 6), (22, 6), (7, 23), (8, 10), (11, 10), (12, 14), (15, 14), (15, 31), (18, 26), (19, 23), (21, 23), (22, 23), (22, 30), (24, 26), (27, 26), (27, 31), (28, 30), (29, 31)]
def r1sG : List Nat := [8, 16, 3, 9, 17, 3, 18, 12, 20, 7, 13, 21, 7, 22, 7, 8, 11, 12, 15, 15, 18, 19, 21, 22, 22, 24, 27, 27, 28, 29]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 4, 4, 5, 5, 5, 6, 6, 23, 10, 10, 14, 14, 31, 26, 23, 23, 23, 30, 26, 26, 31, 30, 31]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 82
  | 6 => 90
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x63ec75bd
  | 5, 0 => 0xc5316579c51bba08c1a9de49c15454a7bd48885cbd044252bcc62435bb751c4db637cec5b5c0b1dcb2cf89b0b19ead07a65ca39da5e43f36a106df13a0a3477b9efbf0759d4005eb9c27eafb9bc8334f970c960a94d72f748c33a7a089b67504868ff4038651d5e686022d0d847c77de7c5b3b617bd83e937b311b7676cfea4f75611ce66e3c47af6d9adabe6742293466feb18365282cab6366221c5bb0db945af3740958dbdd6457ad9d855493a54353f9558e4ac2208648868f9438dedaf232fc675630cddae52b33796e253c8d452432d5fc21394f361d85073f1c3abc151837d44a17cf0beb144dd23713db9d6b12644ccf0f66138d047c553b02440df0
  | 5, 1 => 0xffd187defd545542f9b4d14ff617c8c6f333b5c6f14c2e50eecefbb4ea4cd600e812fb56e6992cd1e3148de3de2deb8ddb2051afd3f9f4f4d3b4543acdc5d776cb4b7dc3c59abff7
  | 6, 0 => 0xa096d74e9ee863539bc8334f992a284c93cd9f949036e5af8c33a7a0887f5fa98508766b84245e13840e858a82dce69480f7dc487f95d5887f482aa17d809bfb7ce0cd1d7a04c1c1752947176f76ada56bf2120f687ad1c2678271715e2e0e305809953c573d806455e50f0853d5a2c953b9c9235193853b4c6898454ad7f59e492843f747bdfd5c4237b62b3e4f75373e49a4933414ebf130b117c62eb518e42d2c60c42c0bd98a2bf9d69a2b00d0ed27b9bfe1266f74b7251e67731e69702e1c9905711b578f6c1826968b1463a74f13195c2512b3f5a8113bf86710de97a01070a54c0ca0bf240963a5f5083a5e550752e6ef042f0bce0325436800dfd255
  | 6, 1 => 0xffd187deffae031bfd9f3052fa9d9133f53d8cc4f51082ecf18a4c6df14c2e50ec7b6f4ceba9b53be75593cbe05b7550ddf615bed96ae784d8d3f1efd36f260fba91efa4b53566ecb1ed5575b1391e7caf59c7e4af19960bae08a91fa9e72701a25fa3a0a252f922
  | 7, 0 => 0xea902df2e39fa026b98e8086b762f0afb41bdfa3aacb8ff092b4184b7f5dffb97dae4e12258c480e202fbf5614e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff1f1f1f1ccccccccaaaaaaaaffff0000ff00ff00f0f0f0f099999999
  | 0, 1 => 0xeeeeeeeef0f0f3f3f3f3f3f3555555554444444433333333ff88ff8888888888
  | 0, 2 => 0x33773377aaaa888800ff00fff2f2f2f200770077bbbbbbbbcc88cc88a2a2a2a2
  | 0, 3 => 0x1111111177777777cccccc00f4f4f4f4f5f5f5f5aaaabbbb22222222ffccffcc
  | 0, 4 => 0x55554444f0f3f0f3ff00330033223322ccddccddf0f5f0f5f0f0f5f5c4c4c4c4
  | 0, 5 => 0xffffffaa00330033cccccc8855445544f0f0f0ffffffff00aa88aa88aabbaabb
  | 0, 6 => 0xffff3333ffffffccffffccccffffaaaaffaaffaaff33ff33ffff888800005555
  | 0, 7 => 0x3333cccc8888000000ff00550055ffeeffeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xc115655420452c750c2504294234428750c11484d42045487508130a1d4308144c50c9051114308440a50813c81d4308e14450c234531430812ca52411481d430861445
  | 5, 0, 1 => 0x453151d4309b14b50c270511430452d550c205d214309b10a50c2705314334429550c26cc294308115a50c1152554308149950c130a554304f21550d805111430811175
  | 5, 0, 2 => 0xc2845114204578750c2160314308114b50c20487d4205228750c2045494308d152509b1441d4204828750c234c294324110a509b14c1d4308178a50c234521432414485
  | 5, 0, 3 => 0xc2069294308116850c20459d430a614450e504429436c511550c120a554205110750c204491430818c450db14c554234510750c2160114904510750c288511430814885
  | 5, 0, 4 => 0xc206d114308116c50442951d4308120a50c2348294309c14b50cd1445542045a4750c9048294114854750c205629430ab14450c115e556a0c144450c148a55430451135
  | 5, 0, 5 => 0xc2052294308d48a5
  | 6, 0, 0 => 0x308d14450d808114c6d03081148608114428760c2045444600204520750f3081444600324114450f20811446c430811486a83081148600308115e50c20451306bc308114460c204f14c60c204512e6
  | 6, 0, 1 => 0x304521550c20442996d430811486dc308114460c204510b60c204530b6d8308114460c20454846d0308110a6d4308115660d8cc114460c204430a6002044287500308144450c204511f6a8308110a6
  | 6, 0, 2 => 0xc234510a60c204513a60c204530a600324114850c204f14860f30811486003081156500304429550d80811696d4308110a60f908114460c90811486e030811446003081169508114430760c11442956
  | 6, 0, 3 => 0xa8308114c6cc2045107600308114b50d808110a60c204420a600308d10a5003081152500308130a5d0304511560d808114860f208110a60c114431560c204f10a600114454750030813c850f308110a6
  | 6, 0, 4 => 0x309b14c500304531550c204520a6d4308114c60c13c511560c204513b660204510760811442076dc308110a6a83cc11446d0308114c6d430451156c43081144600204530750813c510760c205210a6
  | 6, 0, 5 => 0x308148a50f308114c60c204513d60c2045f0460c908114460c2045744600309b144500308120a50c204548a60c11442156
  | 7, 0, 0 => 0x30451155d430811446d0308114460c204510c60020451075a83081144600308110a50c204510a600308114850d808114460c2045108600308114c50c204f14460f30811446
  | 8, 0, 0 => 0x30811445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f5ab73ceff8336f5c992c6d5e3cffc0a54be0f8489c739fe01e2fd3a7
  | 0, 1 => 0xb7f5f9f31ceff89cf3bfe6d392a1c3064081032428d9bf8bf5ab4c2d5224
  | 0, 2 => 0xcf4ab76ec6d5a3407c1eddb1ce7f980740a54be6fdfbf30b5489204c5e18
  | 0, 3 => 0x480a060f3d2addb36f481031de7fc0cf7bff0ec6fdebd81003063fbff6ed
  | 0, 4 => 0x4e40850b1ce7f92f80a12272428c9936f5cd9b1de7fc2c73bfe0419c7240
  | 0, 5 => 0xfffffffc040091236f5c991392a0c1c739fe93fffaddbb0b558b2c6d5f3e
  | 0, 6 => 0xffcab76fffffffffff5eddbffd7f7ef9bf7af7e4f8d9bfff5edd80028081
  | 0, 7 => 0xa1224dbd7264000148901902142fffffbf7ffd7f7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1effff9ee7f83ffffc1828e84e1cffe10003f1f8000e7b9fe028e84183
  | 0, 1 => 0xfffff9f39ee7f9fe7b9fe7d717b1e35c5ec1800000f9fffff00028e84000
  | 0, 2 => 0xfffe8e840000381ffff9ee7f9c0000fffe8e84f9fffff00028e84e1c
  | 0, 3 => 0x60d717bfffffff0003fffffe0ffffff8e8e84f9f00003873ffff060
  | 0, 4 => 0x5c5ec1839ee7f9ffc6000000000e1cffffc78f9ee7fe3e7bfff8fffff060
  | 0, 5 => 0xffff38700000f9fffff0001717b060e7b9fffffffc000a3a100028e84f9f
  | 0, 6 => 0xffe13e7fffff060ffffc183ff84e1cffff3873f1f8f9fffe10000007b1e3
  | 0, 7 => 0x3e7fff840000000fffc00031e3fffff9f3ffffe7c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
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
  | 4 => 2
  | 5 => 229
  | 6 => 247
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe58cb97c184ad234
  | 5, 0 => 0x3ace81603ac3e36d3a57398337111567363052343618d03e35a4f241344e10b531d2e23a3099c8be2e24940a2da2906d2d9b403b2ceadaff2cd202a52c50f5112bd1dff52908b53d28df191927b03e9d276293b626b54792266f74b724f7b86724d030c92467a12a212a87fb1f16380d1d0d7b201c9905711c8bfac01ae126f519d4704319837b44189576021835a7d418270b7617c271a2179116ba16c017fa14e17f6b14392a9913b7fc1e13a0a84212a81bdc11e7374210de97a00fca66900f9cda860c3ac91509d43ae409b3068008beeedb083a5e5507a0ede506a9defe0648774505b8196305b3083802caf5b802bca769022a06d2018426f000b739ce
  | 5, 1 => 0x8e60e0038c1936e0894d1d258875de6587a0cb4285b027cc857755e285078abc83f7b9de83adf59c7ffc9fb27dae4e127cb9c8f676f70c6476a966e374064f5d738b5d7d71108a346f9e87496f76ada56d155f576af6d579684073cb68201072678271716782115b663903ea65cb0eeb640f8e8a633f9436626a55e8623f7186612db62360f5265c5f7d038c5ddee13a5d4d58b9580f951e580113c7552df15f52d5ca395268777d5232e89e52019016519b05275193853b502262724f2182424f09c4514d39a74d4c8ec1674b64494549aaa81e46f650f246865ebc45ea4d3a443d534e43e29c64435be4ce42c00ffa41f0a53841d7ccde3cf96d553c3888bb
  | 5, 2 => 0xcfd428f6cedc80eece89ddcccdf71ee9cd6b09c2caef5cd6c956dd3ac9061393c9000082c730a122c6b95945c673aa77c5cf8b25c4f174fec41e0c58c40533fec305114ec2071203be151991bace5ebdba1b872dba0b219bb9cddc46b8f900b5b85db954b7ee50e9b7122a1cb41bdfa3b054c76ab037d32ab00ac050afc8a75bae8e567ca9fc5f4aa7ebf0f3a6fd97e9a69f33f1a5e59b06a5c63bfca5055762a4c16ef3a46ad70ea432dfb3a4312bada2ec10eba2082316a1a9b3a9a164670a9ff625819d8ea40f9c7cf9579a47d7a09a0787bf99efd8c2998896f59966976598b3bfd5966691b9958869749359eb6d92b4184b921527fa9036e5af8f9a5f5b
  | 5, 3 => 0xff336060ff279f43fc881907fa8c61d6fa02bde8f9adee50f72daeaaf6f65b19f695db5af435003bf39ad299f1e96a9cf18a4c6df142ad0cef42c677ed119750ec90cac8eb360815ea902df2e85e3aede75593cbe63cf5aae586979de46cd8a6e463833fe3a0fe86dfef7028db72e8f3d968ef29d9335f5dd780ba39d64de4f4d4ba30bcd469dbc3d4268c8ad2e87e7ed1da22b3
  | 6, 0 => 0x466d415d460022524523fb8544686d62445070ab431deb01428d03544188c1e541011a4f3fd137863b1e5a1b3ace8160377f2b0434b1055a346fb8d3340a509433d80d6532d3405c2e71161b2d87391b2cde55712c56ab272c50a23e2c4f21532b6dc8682a7c12ed277868ce26113fb025c8b72725bdec562515df9722f1cff8227960cb2200a8ef21c99be521c6893b205f4d0c1f16380d1e50a10f1e3bac671e2551cb1b2ce8521ac2ffc51949af151773a969162a946a15fb06b4151f252713f52d3d133b7c6411f81ee9116b79040fc43c170fbbc75d0c5ebf740ae759fb0a03e2b50953e59e090f691806271e19055409fa03732ac5019d2ee6001d64ce
  | 6, 1 => 0x8ce78f538bba093b8acd779689d7050f87cc21bc86ee8198863508a885a091e5853f8013839f2b3c838fce6c804078108033d1dc8030a31f7f5dffb97e0513487d2e058d7cfbddfb7cc1fbe47cab4ef27b72526d78a547bc778f0ba9770f4e3f764585d575ff193a736c0bfb7308fdf9716db289712a8d656f92c96d6f89a1c16ec079dc6d5a53076caf61d76ad94e7568adf97d67a584b9656abff2648bc13a63f4caac62f7203662c36fa261a8e99b6011f9b35f7d59c45c3648b85b4f406c5ab570fb59563ae458e6f25c58c26794579c512c5606e48852e5f905522a38b64f6731104e94281c4c67d2ee4c17dab44bb75dea4975830c47dfadaf472e25f7
  | 6, 2 => 0xc9ea7394c9b67325c84a286bc522e6d0c4ba6a74c459b9f3c29271f6c18f363bc13b0927bfe4b3a3bf7000e0bf431b9abd447109bcfbe880bce62531baa62ab4b9fd5ffdb9e3b15eb9ac9224b833ffb7b799c159b762f0afb6ae09a1b574651fb534a195b4e4a95bb331484eb2b1ba1eb23d38a1b1fd24d2b132508bb0ad104ab066581eade2fa2faabbcf99aa9dcc29aa4f73efaa41c2bfa99b710ca84eabcda4249164a18c6593a0d53b08a09b4a5b9ff48b659fd341cf9e13164a9d5a4f729d4bf3ff989ce8d7989598a595464249951c94f094030da793efc7929398e0249348e19492aa970792a2669991c7c61d90b3b74b9069c14a8f5b40ab8d14c11b
  | 6, 3 => 0xfed8b612fc65aecbfb03fd2ff9818a2df9777f19f7eebdabf7af5776f72b4324f62828bdf609668af5e18fc2f414f67ff414322bf29b23acf1e8a254f1063df3f071ae4cef4bcd50eea19148ee6d608cee3af611ee22fab7ed2257f0ecfb3426ec2e6aa7eba23326eb523aece9a3dbc4e9812080e6d1e1efe6a1530fe5514195e4063d6fe20eb7c4de17f42adc6c9a6ddb83a204d8f0e129d8344ba8d6950074d55cb1a2d4affca1d4201d1ed3fc1ea3d33acc35d084de56ceef2316ce52c4face39eca0cda6b123cd39c9f0cba2ea2ccb3a316acaea9644ca3a6bce
  | 7, 0 => 0xe5b85aa6e269044ad5d7a2ceceef2316c730a122c3e14ac6a78f08149dcd98c6974979bd8fd54a8762f72036599be9b2569c8b90564c935634b0cb8f2c35619124f7b86721a8620b1f16380d1e29e5df090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000280e20100104402010000002102003244020100000061010010006203000080a2010034406201001000e20100314062010024440201000080e20100324062010041081201000000a102001040a201001000a20100400c52010000006103000000000100000021030010006201000180a201000440620100344402010031440201002040220100000401030040085201c9410813010000000000
  | 1 => 0x3040220100048c9201001040e2010032481201003040a20100214022010010406201001000e203002040e20100048402030031402201000000410300324022010020406201003140a201003040620100204402010000040102002140e2010030440201000000210100000061020000000003001400220100048402010021406201001040220100104402030000806201000000e103000180e2010021440201
  | 2 => 0xc1101000000e101000008510100000c9101000000a10100000c5101000004110100000811010000040101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x5cb021654a142648883203c00e1a3000b1400480100c3860a10182
  | 5, 1 => 0x34003a42450d07068c6a2420d0111258f9e3a7018b1018d8b0668c98
  | 5, 2 => 0x544470056b00140e40193560c0231c59514525039d1aa00271898e25
  | 5, 3 => 0x46097182c08f030639916382c01f060189460bd1005c2c48b10b5421
  | 5, 4 => 0x18503983a2d71d70405800635437687d5363ed5a0910cc01c421cd2e
  | 5, 5 => 0x429c88b5c3000a782c3870cec53a462c7163ce4e94662419e4e01513
  | 5, 6 => 0x42510b3aa5a2b1cfc88d7c78a2b30b89940601e87225141a160038b
  | 5, 7 => 0x1b16b9500
  | 6, 0 => 0x80ac044162cf8c866959a56ac029390800c820c59a00005c052a949f
  | 6, 1 => 0x16694c1802c641807d49a35081c03e888033e7e2c78c28d408116203
  | 6, 2 => 0x5200fc4870000a451e2488cae390806a39c166a2a9567d5ab3e3211f
  | 6, 3 => 0x350e0003e7ce1c351e0400120d2b52a571a3e7c02952023c48b1a129
  | 6, 4 => 0x87100295d0d10c167c58b546a3ab16a4d1a802e40a071202a167e22b
  | 6, 5 => 0x348a02914a62ae8ea644556ad4c88e695c052ae3c28100fa90706245
  | 6, 6 => 0x3f1a3c7210e0008aacfa900acfab54a630084a60c4522e31a146859a
  | 6, 7 => 0xac19f882d4c4822cfc0012202b53120475cacfc4
  | 7, 0 => 0xb16a548b162d48b3e7c58b16a458b162cf8b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 82 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 82 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 90 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 2, 3), (0xcc00cc00cc00cc, 1, 3)] (by decide +kernel) (by decide +kernel) low_52

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_27

namespace S_62
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (32, 0), (18, 2), (34, 2), (12, 4), (20, 4), (36, 4), (22, 6), (38, 6), (8, 10), (42, 10), (12, 14), (46, 14), (18, 26), (20, 52), (22, 30), (22, 54), (24, 26), (58, 26), (28, 30), (28, 60), (36, 52), (38, 54), (44, 60), (46, 62), (48, 52), (50, 54), (56, 60), (58, 62)]
def r1sG : List Nat := [8, 16, 32, 18, 34, 12, 20, 36, 22, 38, 8, 42, 12, 46, 18, 20, 22, 22, 24, 58, 28, 28, 36, 38, 44, 46, 48, 50, 56, 58]
def r2sG : List Nat := [0, 0, 0, 2, 2, 4, 4, 4, 6, 6, 10, 10, 14, 14, 26, 52, 30, 54, 26, 26, 30, 60, 52, 54, 60, 62, 52, 54, 60, 62]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 18
  | 5 => 194
  | 6 => 162
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa02bef1
  | 4, 0 => 0xfee9bf52fa3a79f5e992b1d8e7342d93d6a78e43c4a7ef32af99cc3daadf25e7a89bef18a80c6d9984fda5897aabe3b8549155ad3bc2d0b82ba7b56a26a14a4d21479e830fc43a42
  | 5, 0 => 0x527af63e52277e765150b58c511f34cf5007a29d4cfa0f894c3adce8489c8e6a4825ed4446155d60444b92d3438e711f42544bec41bc2c543f6de0e93f52813e3ec4cfb53eb9a5c63bda1abf3b845ada3b71a4573a8fd3423a4662f539ca6cdc353bd040329d900931c95a62300ad86e2f9bc55b2d2a22902ce045d82c26ef6a2a65b2802a1beedf2819895c26df4947262eed192427cd1b22bddc09205a67822026d78f1f63e1541e64aafd1c593a0618fcc3c61678313615e078ee15aac36c159e65bf14dfaa3613171e1c128ba5281210bf440fcb7ece0f89da7a0d8767bb0d397a5d0af6438e07e6043e067f248f03bf3ab803289cad02e406940026d1ff
  | 5, 1 => 0xa4f1bf0ba49e0ae8a1f1117fa148004b9e03fcfb9d3e538c9d26930d9bb5cb0f9b321b9799dc415999954445995e78f19809fc8e977d8c0693343861923a559c9191446890b56da08ed942828ec57fab8e50fc608e0601ea8dd2e3aa8d6fd72a8cb56af688fb9ec385410c9f83d83d1183d12fe680e7db937f6277307e7c88e17e6759967bdf706e7b2030b67615f8a4758a50bc755237ee74b27b37743ac51a717f598771311fb06f3687ad6d5dec496d075d316bbd283b69b13dd6687fdea266963e9364f6048164ecd3c362c56240621c510c614413c86079ae8f5f7fcbca5dfae3ce5ce12e1d5beef9695ae9aed7580dd1ce57e7e429557865db53a34aa8
  | 5, 2 => 0xfc5da3f2fc1874dbfa297dfcf96939e6f8fc5876f52b592df491f4fff3746347f2952ab5f21e370cf1dddb8aeffdea40edfdc299edaef4bfec61b8f8eb34814ce7276df2e7033ddae676cd52e5c41a50e58c4a85e3bda764e3033b30e2d01916e0ce9debdfd11b56dfc3b5f8de30e144dde7048cdd06382edccf50a8d735abcdd0409687cfe11cdfcf2aca21ceca6e88ce5bb87ccc63c8decc4fce17ca8b924fca5bb5d2ca41b597c77eefeac3abbc83c39263dcc37e3a65c2fcdf25c1e8f90cc02a60fcc00db739becdaedcbe8e266fbe47c29abcecc59cbcc94de2bbc2ef0ab6ebaa23b448b408b3ef45cdb3462342b23cc9a3aed76a8caae8d77aa76d0509
  | 5, 3 => 0xfeee5d3afdd0abd8
  | 6, 0 => 0x639473e5638fae68619201265ef71a845d0ee82a5cb7dc245bf81cc458e11518581a250b55efed5e55cd69fb5520dbb951db45435120d90f4f0549ef4e0866dc4d54d3a94ce1e6e64a70dfc04a5d770a4a435da2492a593547fdffd545631431455349ac3dbbde8f3b0dd7453a8166bd389af75a36c831cd359c8dc933f5626831c95a6231adfab72e1ebf902ceb4cbb2bbf7ee42bb6e24829fd525229e206dc29186e5427dd5e9b2470867523ebb64a226651e721f73ed42078518b205a67821e20ac6f1a79709b19b565d917b655ee158aa2e8154376031434fa6712a146700fcbd32f0f0569e00b281df30ad6bee707f9df3806279a6d05ae739b01e553f3
  | 6, 1 => 0xc62e3ea9c589f2f2c483c607c16885b4c10b8632bc2edca7b8b799a6b88e7d9fb81aee53b6cffbabb2ec12a7b28a5633b26930b2afb786ceadf05bd0ad39bea2ace0a7a0ac1b3a35a9f7b89ea982ff46a8898db2a529ce3aa3a24136a25f397aa16944b89f91547c9e8d53559d54de909d29ebbd9c2af7fb9bdc36d9984e124b944c8af89409aec993787a548f166cc68c8082e88ac78e468885a9068836e7e4860a306b85d3f3cd84de9fd18495cf15838626308134bbfb80eadf43802e5d237d2307bf7d1800dc7cc9c7057b62296b7b57183c7b35d1fe7a39868477c6a6997734fd5d6db4f8616d6288286a82caa169953c53680feab66787a0be66963e93
  | 6, 2 => 0xff0f2590fb779e74fa194be3f904be89f65de482f64e657ff5fbaaeaf4d5c5ecf4230f86f2c01547f2824b78f149d6b3f124f1daec12920feb69d69bead57825eac01b0ce73ed1cce644ef07e55f6f94e4c0070be2d01916e12916b5e07a6193ddb90294dda7922edc5800a5da1f2d08d86d9421cf61b1a7cf2aca21ce0246b1c679de13c6330426
  | 7, 0 => 0xe8572463d8a06880d1229a47b88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd7d2307bf69953c535f32b75e55efed5e4a759e84482da8f13ee011901a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaab5554000000015556a802a802a802a805050505050505050888888888888888955555554000000028280000282800004400445544004455
  | 0, 1 => 0xa0a00000a0aa00000000000001540156aaaaaaaaaaaaa804444444444004400a0a00000aaaa00000154015401540156aaaaa802aaaaa804400440044004400
  | 0, 2 => 0xa0a0a0a000aa00ab5555555510011000000002a8000002a850555550000555522222222222222235554000155540002828282808888888d555555555005500
  | 0, 3 => 0xaaaa0000aaab4141414155555556828282828002800444444444455445500000000222222234141414145454546aaaaaaaa22222220505050505050505
  | 0, 4 => 0xa0a0a0a0800080000000000045544556aaaaa80222222005050505550505055a0a0aaaaa0a0aaaa1414141400000002222222aa222222ad050505000000000
  | 0, 5 => 0xaaaaaaaaaaaa00000000000154015402aa82aa8222022205555000000000000000000000000aaab41414141414000002828280028282805050500050505000
  | 0, 6 => 0xa0a0a0a08080808000000154015401542828282820202020505000005050000a0a0a0a0a0aaa0ab5555540154015402828282828282aaa9111111111001100
  | 0, 7 => 0x8888aaaa888888880000000111111110000088888888888d555555555554444aaaa00008888000111151115111511142828282828002805500555555005500
  | 0, 8 => 0xaaaa88008800880014141010141410122222200220022005050555550505050a0a0a2a2a0a0a2a355540001540000028282aaa800000000505050505050000
  | 0, 9 => 0xaaaaa0a0aaaaa0a00000444400004446aaaa2222aaaa2225555555550505050aaa0aaa0aaa0aaa15555555551515152aaaa222222222225050505055555050
  | 0, 10 => 0xaaaaaaa0aaaaaaa15555555555415542aaaaaaaaaa22aa25454545454545454000a000a000a000b4141010141410102aaaaa2a2aaaaa2a0000000055550000
  | 0, 11 => 0x1555400000002aaaaaaaaaaaa8280101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x1a0808840448b8342c084814040441540a0ca0740a2c9874041458840448291420087834042c18a40a2c4074043c18e41a0808c4160c5074120440740c142034
  | 4, 0, 1 => 0x414593404482004
  | 5, 0, 0 => 0x44918314a0890410554105464cfa920a1039b5044829344a0890508854c9208283a85400cf8752414f130ea089053c2141123a0c72902c089045044821c1ca08905306d41120a681a990448c0a5
  | 5, 0, 1 => 0x44968508ab028406ad41120aa842960424904524150130ea0890506a54b020a10fa82241018e5042492810a581120a9d48020820fa822414226500145830e848281261d41252414228224152035
  | 5, 0, 2 => 0x4242083ea08905660d413224109a8224158835200890460abc101062942033e1d728d0448208524145830ea08905026d4284067c3a82066051f5320890114a151833e1d4485020c3a90320821f5
  | 5, 0, 3 => 0x4499831ca34802020d4c8224151a902410407504482836aa4011208714c822414d2820a7819f504481b414a581120a6157ac0a109a822415188504482a036a4011210614203147c3a99044900a5
  | 5, 0, 4 => 0x44828436a40112460d41120a0dca9206605075042490830a089053c4d48020830fa82020c51f504144183ea08905346d4112082072822415b9b504e02033ea641126e294b120a103a8224101b65
  | 5, 0, 5 => 0x4482aa26a3411208314c85087c3a82241443452c0890502a0010902210802084cfa82241051b512482080ea40112022141200628fa850820f875000828b06864105307d4c82241072af04140885
  | 5, 0, 6 => 0x42490110a48288301d41230628fa90080cf875041019f5caf013b0a114112068852820a0441f5200891d10a48f03141d4b022415029904482b45200890c30a40112402148020660fa82241423a5
  | 5, 0, 7 => 0xa10f877ca0828106ad492006283a8212490085044820c1ca0890508f541054020fa900449983532082813ea08905464d4104067c729904482b55200891330a4011206d1481208303a92020c5075
  | 5, 0, 8 => 0x24140880eabd604062957820a049a90048019f5041423f3ea08903303941054620fa82241442252414f080ea08293307d4905460c3a90044808c504482131ca40101067d4c820a80fa9024109875
  | 5, 0, 9 => 0x4140832aa482a0101d4c820a10fa900448e8c50a0cc1f0ea0890526d14904061c7299041519f52008e833ea641090a05480224049a85084cf875200890436a641056e7d48022480629004481b95
  | 5, 0, 10 => 0x42560410a48293301d490506d03a8d0508203504c890410a08281267d480224749a90041019f504160833ea082843e6d41120a0e0290048c19f5200848106a0891e06294c820828fa9004490135
  | 5, 0, 11 => 0x24164030ea0892006394112540c52820a0d11f5041421f7ca34105020d429e067c3a820a8099f5051c90508a089050719413224122a82241421c55eb028410a082c4067d4112020c728224161835
  | 5, 0, 12 => 0x14924105285020cf875
  | 6, 0, 0 => 0x4142033e1d8c82124828465e08905066180020a1099f50040904061d414d0a1019f60008905022141120a1019b698089040629978224142136252c284061d8c8224ec28460008905460d4010044819859408905080d801924142075
  | 6, 0, 1 => 0x142033e1d401904482a052008492080d802f041408350424905500d80120a103be52008284067d8905080c3d065e48284061d814f241018a6044828407398002241500850008283307d401904482815044828406558002241018e5
  | 6, 0, 2 => 0x200890506618151241420360048284261d41090a1019f600641120add5782241408369a48284061d8682241420360040112400d66022414208600089052661400224141b450534905066181120a1098760040112020d41120a1099f6
  | 6, 0, 3 => 0x6411208294c829e48284600082a0067d4819044820365e08905540d88120a1018763208905086d97822415003604496040629801904482845053c905082180120a0cc0750008281067d40100448e83594641120a118905080cf876
  | 6, 0, 4 => 0x5e08905080d84920a1018762008905020da6020a1019f6004829e061d4c820a1019f60008905404d414d24150036200a792080d8109241419862008942080d8002241409350040112080d414d24140836044828406398002241421b5
  | 6, 0, 5 => 0x482a0061d6602241421360008203147d6b02241420362008905400d9782241018a6aa641120a118c822416a0460449605082180020a1019f50448284074d80120a0418750534905a40d80020a8c19f50008485020d400224141a25
  | 6, 0, 6 => 0x424905400d814f241421360009912080d401604482845320894b0a11801004482085044828407618690044820367808905080d815724142036320890506618149241420360424905020daa90044820362008954080d88022414e836
  | 6, 0, 7 => 0x9e48284061d8002124820852008904063980020a1041f500482030eb94802252c20365e08905082180120a1018750416a04067d8002240cc0a50040c8224114112080c507600bd605080d4112080c51f63248284061dac8224142036
  | 6, 0, 8 => 0x890106294c829a482846000890510614010041019f504142033f6981120a1040763208905400d81120a1041f60449605084d979004482036052c284067d80022414f0350064105087d4c82241408365e641120a118012080c5075
  | 6, 0, 9 => 0x20641120a1188029a4820365e08284067d8c822415b8360008920062941120a101ab60048284101d41095814203600641120a6140029248284504c8905080dab10044820363208905087d8905a810187678641120a118010044820c5
  | 6, 0, 10 => 0x2008904067d801004482135
  | 7, 0, 0 => 0x448284067d8002241421350534905080d80020a1019f55e08905080d801004482035044a585080d8019044828450449605080d80022414208504482d4080d8002241018a5053c905080d8002241420359808905080d8c8224142036
  | 7, 0, 1 => 0x2241500350008905020d4109241420360048284061d4802241420360008905066141120a101876
  | 8, 0, 0 => 0x224142035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdf55afc081421ccf0f0843f3b3e0aa2dac63fc82a9400ce05022c82a94
  | 0, 1 => 0xcf0528003c14afffffffea882a1000df0528cc3c3defcfff5ae2082800
  | 0, 2 => 0xf0f8f2bfc82a9403000a53fc83eb555d2539fc3fc14a0fd2db8fffc3eb5
  | 0, 3 => 0xf00fad43f7f7eb0fc0ca82a8beb5a00d2518c3f7b7e3ff2dae73c0c4c1f
  | 0, 4 => 0xf008a00037d56bfc2da4203f3b3f40fceffd7c080814ab2dae703c02280
  | 0, 5 => 0xffffaf780341421cf2cae03c080000000050843f3a3c0f031302c333b160
  | 0, 6 => 0xf0c8e000c3c3def0212073c0c400a0fcfcfabf3c3c210fcedf8557414a5
  | 0, 7 => 0xaf2dae70003410805d2539ffffebdef02d0422e8b6b1ef03030573fc3eb5
  | 0, 8 => 0xf820a003c0c481aa820a0003f3bbf40fcedf97c3c00000f00aa53c0c481e
  | 0, 9 => 0xffffcfa814014a5faffad6bffbbbf4cffeff87ffbfbfcfa2dac603f7f3ea
  | 0, 10 => 0xffffffaffffbff5fffdfef6bfbfbf8300100782b3a340ffffefe8037c14a
  | 0, 11 => 0x3c02a94ffffeff94040407
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x75fffffe2bfffccf5f003ff3b3e0aa7dfc63fe28000ffce000221d7fff
  | 0, 1 => 0xffce000000003fffffff002a9f7c00ffff0000cc283fffffff00221d7c00
  | 0, 2 => 0xff8a0fffffffc0000000ffc0003fff5582039ffffc000ff8a039fffffc00
  | 0, 3 => 0xfffffffffffffcec002a9f7fff0000039fff3b3e7fffffc6000c4c1f
  | 0, 4 => 0xffcec00000003fffffff003ff3b3ffffcefffc0000000aa7dfffffe28000
  | 0, 5 => 0xffff000001d7c00fffffc03fe280000000ffffff3800000313003ff3b000
  | 0, 6 => 0xffcecc0000003ff0031306000c4000ffcecfffffffc00ffcefffd5608000
  | 0, 7 => 0xaa7dfc6001d7f180000039ffffff18ffff0002a9f7f1f0031300333d7c00
  | 0, 8 => 0xfffff00000c4c18aa7df003ff3b3e0ffcecf9ffffc000ff8a000000c4000
  | 0, 9 => 0xffffcf8000000e7fffffc63ff3b3e0ffffff83ffffff8fffffc63ffff3e0
  | 0, 10 => 0xffffff83fffffe0fffffc63ffffff80000007fff3b300ffffffe001d4000
  | 0, 11 => 0xffffcf800000007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 91 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 91 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 91 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 91 then wireAt i else 0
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
  | 4 => 16
  | 5 => 379
  | 6 => 348
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8c3b510ca03827ac622c460c5a8b5ccb7673b80b65e33858c25286f755237ee737f20286d075d312adc95fb280180402179cc5918fcc3c6108350af03a465a8
  | 5, 0 => 0x2851e8f426fd425926d50a9d259bb13e255adc75248a768b2446d08623329561226651e721f73ed421d980ee218f103a215d3fcb2024270e200d28ae1d3e26481c3313881a3d9d911a16d6bf1a0f227719d4c67b18b887fb189b2d1118044fc917b655ee1762b3351741ba5f172f17bc165a7f64158aa2e815260ded15161f9d14d3baa8137ea3f41357f364132b623c12cd41641261e2a112391226118e0b63112fa7370f6555fb0e007c850c99170a0c7cd9000c5492520a97b53a0a625c860a5116c40a31e2a1095cf9c408e5d9ac07f9df38079ef6840774efa10765a35006279a6d0595aef7039c6b6a038ba2ac037d894601e553f301c7960d01896193
  | 5, 1 => 0x50c5a07450aab18450082d7d4fc7d2464f7e70c14f5999784efb8ecc4e45fbfc4df6dc024cfad8264cc9ac494c27f7374abed99b4a70dfc04a435da249fadd2e49811cbe48f3329548b25dcc482da8f1482203a64746b9a4468a16b846392dc6455349ac44f39bf84448953540e74bdf409a6f38405ae6fb3d7b8a1a3d6d7a4e3d66a3ce3d13d74d3ca314883bf737e93a8166bd3a202d22395b68cf37e0ff3436753d50363813183601de9b35dbcdc9359c8dc93590937d34ef84013433eadb33c97603338071d932fafaa631cca9f431adfab731903cd12f74d0462f3c72bb2def36912d2299db2ceb4cbb2c5dd6f02c23c3b82bcdc9042bb6e2482b1834f5
  | 5, 2 => 0x7e7082287cb567007c9d6a627c92530d7b57183c7a2764117a01437678e87533786825f1782751287642230f75ff0a1475f683a575ab2eef74bc42bc728d6e6271ce493f7183a066708851866d5f90896d5180bd6d1ae5d06cdb972a6c14e0cb6ac8e4b76a9e3afb6a84b37669953c5368afb2db6793c128663afbab6600b9dc65bfd438650586d9639473e5632b9ccf630e7c2b62a2628c619201266125490b60bb0bb35ee1793c5e3c7c0c5e1f5eff5de8ac975d9de44c5d6429ed5d3a2cd05d02039e5c999e755c86a4835be37f3158a2f14958563b105815664756a5e8875649fdf955efed5e55ed1f335520dbb9547f39f652ede8535120d90f5112c943
  | 5, 3 => 0xa084f572a050f84aa01a1a5ba00c0a8f9e7b792b9e77b20d9de7494e9d3f3d489cc9938b9bcf4d149a77af639a132e5798fe3563987a5e0a9719f05b95b4a2a494ea7fcf93787a5493379a4b9255111d909a3c679091a95c902ee17e8f5428478eaa20008e8f65ca8e6c59458e273e0b8df328698ddc34cd8d66023a8d51a5a78d12d7a88aa3cecc89e77204894669ab88cc07d788b3079188a55672881ee1d487de0d0b872879f78689eef6861caf5885dde95985d3f3cd85b5c5f78495cf158466b7cf83de700e83d420cf83706a1583470c2682c2b74f8226c6398142f5cf8134bbfb80eadf43802e5d237ff11fcc7fc17bb37f17c77d7f0950ca7ef3641d
  | 5, 4 => 0xcf92e45dcf61b1a7cf0d0c3bce458dc7ce0bdce1cdeca569cd07e40ccce82c15c9bf5874c9853377c88c9b9ec8494062c7ea1b9dc7cabbecc6330426c611b1d4c5ceb85ec4adee90c43220f0c20745f5c16885b4c10b8632c0c0bd6bbf8283c6bf1ccf0bbe85b9d8be350009bd512829bc7f712ab94478c8b88e7d9fb87d397fb72785cdb698f9e0b56b609fb43381eeb4256cf7b3bc4380b3662a52b2ec12a7b26930b2b21d0102b104573cb08cd1fbb0476fefaf661328ae7e4426ace1ede3ac60d47bac1077e1a9f7b89ea9c9ea3aa99000e4a982ff46a92b7524a7e84db8a73f82eba735f165a6f881bea6ad5470a5dd7ad7a528f4b8a436f851a4034985
  | 5, 5 => 0xffca5959ff911adeff328e7bfdd06afdfd163fa4fca01819fbc5984ffbc00706fb779e74fb712a51f930fab8f7be33bef73fec7af6abc7cff638c437f5fa5aacf5da26fdf54f53e9f501f312f4c1cfc7f4230f86f34e8ef2f2824b78f2648d92f1a22fe8f149d6b3f148b041f0d0b6beee7f7ce5ed2b06c7ec8fd5cdec84f775eb26ebd6e92639b5e8572463e73ed1cce661a0a4e55ec74ce471d741e275aac8e191f45ee070d86adda3614cdd2a826cdab3aecbdaa00cf9d9aa4bd8d8e0b350d8a06880d8533d85d7a5a397d7819ce1d6aae4c1d6315fa4d60b7d9ed45bb429d2f1c0b8d2cf18dcd14a9b6a
  | 6, 0 => 0x2d773d302d7228432d4f1bbe2bcc83902b3a08d429a42bec2957f7c728d6cd9d26448e612633abdd256f1b3124ff71d1244abdba23e0f2e022dd9ca420b8053b1f7c0f2b1e19899d1dec13431c9b4f711c40c5291b5608241a9e1ee91a3d9d911a38d8141943b97d18c456a2180e345517ed39a716f211d7168dd27e167ceffa1580aaa815161f9d14a9d834133c174a12ad228511c9cc3c11b6feb810c692c6106662df0f9f7bc20df60a700de22c090d603d620d4f12330cb72c2e0c99170a0b5e997d0b1203990ae763060aa3934b0838bf6e07ebfddd06c6225404ef2b3004e11b64034cc2e202587f5e02274ca801faf53b01e1f4f500ec874e0043396a
  | 6, 1 => 0x5c03f8d95b0dd50c5afa38845a69a25b582b078f561dc11655d22f78547c4b6f54687809528e11455134d6174eea6ab84eddb08a4e41b46c4ddab0974d8c69ec4d61069f4cdf4d914c93db9b4c907c9d4c8498174bd84eaf4b7e22fc4ad47ae34a8681084a7d49104a759e844968b5bc48e9f6c248cc69324853ddc1482da8f146c4536646670533464ecf0e45093d40445e367d42a4d7b04278722141c788de41add2ab41782dc640d4c2e93f2ed2b23f087e6b3ee011903ea55e613db5c4253d8f87223d28e4263af0c4b738eb2da836fc7e4e364db46034b62db43484217c3430462c339225153330c95132c1b63e2f265e2d2e6c0b082deafb612d8b32a7
  | 6, 2 => 0x915cd8779122990a90cb0ee88e6013948e2ac68d8c26b56e8c218fa68be7ff488b32a04a8b03fdee8a42ac838a2be4648a016f898895658687271ee186b9d33086541d108634cdb685d4c82284dfda798159b52980a3dd057fc17bb37deca0477dd10da07db42a847b4d420b7a74a3777800731176a859d574685c7d72aece1b725c78907194facf70ed2122709df2ce6fa947ce6e1a51bd6d738d916d4e52e86cd73de56afc8f6d6a0edb8f68cf341767f6157267ee39f267ae6a496735fba766a0421165eb5323655dc8f16505540265007d2a6304fc6862a5bcad61eb5079616ad6cd5f32b75e5f2371f15e5d17965dce554d5d17c2825c4c97225c4358d9
  | 6, 3 => 0xc0400244bea2891abe66fc16bd4a6355bcee4710bb9ba8caba459516b9f5ec8eb9d7929eb90b1695b6cb362eb6ae9b28b39f199ab29a675cb0c2758faf9bf0daaf93ea70ae1cb33dad62d83fac60d47bac1fffb2aac1ad21a9ad1fc7a97ff0a3a962e3a7a92b7524a782a651a771c3cda6ce19d9a5170262a4e5cfaca48f84a6a4310341a403bdbda292d48aa2130047a1bc92ada0d445b4a02e17639ec973069ec082bf9eb9aac29e7b792b9d73c8759cff68b49cef1a329c0899409b89bde99ac749459a43c73199ffdb2c99f2e1fe99ac438898fe356398532ea0983a311f9560467f947a475e93dd575c93cc74d89373b4d79349d9a991ff336591b556ad
  | 6, 4 => 0xed2bffb1ecbf56b1ec84f775ec570776eaeccef4ea4e3e79e96adfeae8572463e7de3c41e7d44018e797c824e718df22e707fc9ee640298ae5223ad3e3fe4f6be36f554fe35ec1b2e276f2b0e171decde0d1f76be02c2911dec720cede55da72dde55a01db726faadacb947adaa5b390da3f6721d9d1d6f1d92b8a6bd8a06880d88a11b3d7c1ea25d79d2b27d70f1a9dd6cd50bad54d5e5cd4191629d1229a47d0c273b1d0c0006bcff6be27cfaf19ffcea83d2cce2e9e1ece0bdce1ccad6bd0cb5264adcafe5b76cab08b7dca011d10c974ce88c872f5e8c79a7315c5cda1a8c492eaf1c3c15dcbc3b07b47c355d57dc2c52966c2a3927fc28d1a22c17fe893
  | 6, 5 => 0xff679edafeb5ff2afdfd34e7fd6d7d12fd4f6edffd38dddbfc761294fc0dce55fbc51578fafa2682fa9491ecf9219bcdf89ee378f70f6671f67be79df66b0519f5f6e56df58a7e75f438b0cef424b3c6f416a3faf34d38eef2da33f1f18e07f4f115197feff19a92ef945754ee3ca600
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b9f5ec8e8159b529616ad6cd4a8681082957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1840400851010003840c00851030001840c00c91030030040400021040020041000021030000000c008010100028404000000100314404000e1010002840c00c51030010040c00c11030000840400061040002841314c02010000001000401048510080c0000002852008040000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30885208431806010820
  | 5, 0 => 0x2354222d082899002d02109ee0144d62d49408e7
  | 5, 1 => 0xbb2d1456606a88f0aa885954898a518958a28885
  | 5, 2 => 0xb10e69ece0d1c42658a76372855582b2f02115d8
  | 5, 3 => 0x15a016802544f47394d126d03a01b61cf713c42
  | 5, 4 => 0x10a2151a9e08401088ec46749b8ea2405b81d82
  | 5, 5 => 0x6c15100f591040dbeb2a81c0054936d805a0b75
  | 5, 6 => 0x11c4080817acda32801b2a05416dc206a6986ac2
  | 5, 7 => 0x15c428096216444288050208090a0e110e0280b5
  | 5, 8 => 0x29e101020200a6204882848157c279158ac50845
  | 5, 9 => 0xd890528805589a2c88ee8884889e62bcea026c47
  | 5, 10 => 0x988a29b1337d6d9c08021172214c595120200a05
  | 5, 11 => 0x5e79288ef13c80130422acb33b84ab3c02
  | 6, 0 => 0x9940599670014b33ccb02f6653cf339aa7380a65
  | 6, 1 => 0x810f099608b80abccca584ed09c265988029b240
  | 6, 2 => 0x8326581550408050401885670ec162989aa01613
  | 6, 3 => 0x5280feb0b3295f012e132420f2d0508400069410
  | 6, 4 => 0x6f050602222ccb1008539ecb6115ac2cc40854a5
  | 6, 5 => 0x2c1259a44d4d200896107881328a00016909c4f0
  | 6, 6 => 0xace20841d014e002c20e2cd2811617d920203c1a
  | 6, 7 => 0x96cb62ca73d8a65994a580850294b374de29ec54
  | 6, 8 => 0x2ba139ba0584ef304ca7bc0b39432084413800a0
  | 6, 9 => 0x292652c2739826904c052c0a5808a59ce6810af3
  | 6, 10 => 0x16d09f6a59f513865c29ae13996532c202
  | 7, 0 => 0x109c2132cca5840b3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 4 => checkCutEntry dom_52 roots_52 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 194 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 194 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (32, 0), (3, 1), (9, 1), (17, 1), (33, 1), (3, 2), (18, 2), (34, 2), (12, 4), (20, 4), (36, 4), (7, 5), (13, 5), (21, 5), (37, 5), (7, 6), (22, 6), (38, 6), (7, 23), (8, 10), (11, 10), (42, 10), (12, 14), (15, 14), (46, 14), (15, 31), (18, 26), (19, 23), (20, 52), (21, 23), (21, 53), (22, 23), (22, 30), (22, 54), (24, 26), (27, 26), (58, 26), (27, 31), (28, 30), (28, 60), (29, 31), (29, 61), (36, 52), (37, 53), (38, 54), (39, 55), (44, 60), (45, 61), (46, 62), (47, 63), (48, 52), (49, 53), (50, 54), (51, 55), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [8, 16, 32, 3, 9, 17, 33, 3, 18, 34, 12, 20, 36, 7, 13, 21, 37, 7, 22, 38, 7, 8, 11, 42, 12, 15, 46, 15, 18, 19, 20, 21, 21, 22, 22, 22, 24, 27, 58, 27, 28, 28, 29, 29, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 56, 57, 58, 59]
def r2sG : List Nat := [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 23, 10, 10, 10, 14, 14, 14, 31, 26, 23, 52, 23, 53, 23, 30, 54, 26, 26, 26, 31, 30, 60, 31, 61, 52, 53, 54, 55, 60, 61, 62, 63, 52, 53, 54, 55, 60, 61, 62, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 4
  | 6 => 77
  | 7 => 167
  | 8 => 92
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6948f2b
  | 4, 0 => 0x86ec429b
  | 5, 0 => 0xd4762feb93a3d62832b9ee4501e6fd19
  | 6, 0 => 0xcfdbc66fcb150d8ec3c6e930c0296fb9bf828ea6b55a39aeb36db167b3139966b29f3db6ab42ca90a95df5b59fe727489f2ded519c1f0faa9b4233e6967aaef48eb624188d8abf088c7b87998c1e790089ca6a89875b416a8502df0175024857742ecf4c6ec072826d430a7f69b5ace16942e05a617211845ed3ceec56166e3c555d344551e648c850a899ff5095af534ee04a524e06ce15442df19b40a803553e8712893cffa39f3bb3d8343842614037cef186369e2a4b340f158333ea1fb730eac6603004ab2d2cff0cf52b5aa06b297bdf5027fa384427d54278279cdb1524ea8b5f23e9890d2072fd271e61bf821c3165e9131c96940856bd87049c5f41
  | 6, 1 => 0xfc41e048fb736c97f6326a1af32eea93ea3e5c77e71a0d54e4caf564df58ce1cde297f38de04896cdb546012da18d001d19dd96b
  | 7, 0 => 0x632994ed62f6f4f761f064815e74db855a0227a7596f84b2567afa515482823353520f635263dc485227769351efcdd75196182b4c99a52c4a0190fd49ba1ef2496eee0846440a91461299544493bcc04481eb8941e4d9173f9f919f3e0a7d053dce17503d26f6283bece9be387cecdd37d5cbb5373e9cfb373382233320760c32ba106431b93a1130eac6602f9efaf52f4659d62c680f9e29570d8627d5427826da4a5a237c6c721fff2c111f45c32c1c1f10511c08ee991b26598b19263beb1489169113117a580d76a6420c4940b50abde2210a4ebdb0098fad67095347b208dc7c7b0701b86806fc9d1904887fe70340b1c90310e3ae02725d10022ad7e0
  | 7, 1 => 0xbd2be40dbce43796bcd29b33bc44a856badccc1db9bfcdc2b78170c0b601c922ac26d4eeab605dcda9a62915a943572ea5c5f864a4b1bb1aa454fea2a3d2e0b3a342254da3242723a2cf8961a2a7db87a16dcf1d9f2ded519ef14d789da308f09d56b1149d046ab69c263e449c0d8a419b66d1379a7833039a66685f98ea1f6597cd75ab95f27fed93d24a0992a744dd916d38739120d6b690ef8d7790773f24900a326b8ed026018d561a6a8ab907f88a5f6aff8969807c88fd51d188b1146f8857cb9587ccdf0180ce917378fcbb2778ee01c2781a88b7765fa8b5752b59777321d59a7273ef4a6fae793b6b75a1bc6819f20d66c459a1646062936352a60d
  | 7, 2 => 0xfec3a5e3fe8667a8fd3e6a73fcb7e5ecfb252061f684d3e0f4d6e3c3f2433ca2f22a4136f1677ea1ef019cd4ee6a6e1aecf45b25ec16542ee90926c4e8e95758e2a93b15e1be4e46e1448323df1c9502dbb90d6cd7bcf4ebd7abe3b7d2a8a46bd1854350d12bfa76ce86c150cce4ce40cc453f00c940c14cc85fca76c6025fccc50c3dc9c49030a6c3a5ed36c03061c1be2d8987bdff8858bdb0ee5e
  | 8, 0 => 0x9fd4a8919d914bd69baf65979b9bd11298d282619840216397be03749692fe489558f1de933fa7149141d3d58bb8986c87db3611879ed05c8166f3aa810f5607804c5aa37ce874927b89f31d791712e2766bfb757296cfd07216c93c70ab03666d4d257e6cb5f6c46c05ab7869167c386764cc516346a5625d0d2eb258297c2e573dc8ce55db874250d271744ded4a684d5aa7734bfb90ec48d05110486da4f440171a6d3d5afbe43c7912313bfafa423a74ed06383b27263727e7be338ab460318c9d672b8f07522a2246d823317c97218dadf71b5222fe1735a80f11e47d9c0cc835e60874395207fe429306fc9d1906a3543f045c266a039086ce01b92974
  | 8, 1 => 0xfcc79f3cf615faa1f37d2702f376e221f1383044ecf4e02fe8c20684e448ec0fe3dfa8a3e2bad871e19e2eb7dad5f514d2ce0addd19d980dcbec4a2ac2cd7433c1eb41c3c0cff101c03061c1b97f3247b1eaab19b0f4c0c9af6e2900ad91e280a840b80da525d304a3403dbea011f7af
  | 9, 0 => 0xf7629b8ceef68c10e76204e2e1e5382cd5895178c6b92d9eb686afd0b5d66484a17d05419c2bdace972b607f8649cb3d7a3067276d0235a36106611b3fe6b3ad00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f3f3f0f0f3f3cccc3333cccc3333aaaaaaaaaaaaaaaaffffffff000000008888888888888888ffffffff88888888f0f00000f0f00000cc00ccffcc00ccff
  | 0, 1 => 0xffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0aaaabbbbaaaabbbbff0000ffff0000fff0f0f0fff0f0f0ffccccccccccccccccff00ff00ff00ff00
  | 0, 2 => 0xffffccccffffcccccccc0000cccc0000f0f000fff0f000ff000000ff000000fff0f0c0c0f0f0c0c0f0f0f3fff0f0f3ffbbbbbbbbbbbbbbbb3333333333333333
  | 0, 3 => 0xaaaaababaaaaababcc00cc00cc00cc000f0f0f0f0f0f0f0fff000000ff000000f0f0fffff0f0ffffaaaaaabbaaaaaabbffffff00ffffff0000ff00ff00ff00ff
  | 0, 4 => 0xf0f03333f0f03333f0f0f0f3f0f0f0f3aaabaaabaaabaaab0000333300003333abababababababab0f0f0f000f0f0f00ffccffccffccffcc0f0f00000f0f0000
  | 0, 5 => 0xf0f0f0c0f0f0f0c0f0f000f0f0f000f0f0f0c000f0f0c004444555544445555000033ff000033ff0f0f03030f0f030300cc00ff00cc00ff0f0f0c0c0f0f0c0c
  | 0, 6 => 0xffffcc00ffffcc00f0f0c000f0f0c00000ff000000ff0000ffffffccffffffccfffff0f0fffff0f0fffffff0fffffff0fcfcfc00fcfcfc00fff0fff0fff0fff0
  | 0, 7 => 0xff00ff33ff00ff33ff03ff03ff03ff03fffffcfcfffffcfc0003000300030003fcfcfcfcfcfcfcfcf0f0f000f0f0f000ffff0303ffff0303f0f0f0c0f0f0f0c0
  | 0, 8 => 0x30f030f030f030f000f000f000f000fccccccffccccccff0303030303030303fcf0fcf0fcf0fcf00000000f0000000ff0f0fcfcf0f0fcfcbbbbaaaabbbbaaaa
  | 0, 9 => 0xffff000fffff000ff0f0fff0f0f0fff00000030300000303fffffffcfffffffcfffcfffcfffcfffcfffffcf0fffffcf0ff33ff00ff33ff000000003300000033
  | 0, 10 => 0xff000000ff0033330000333300000000cccc0000cccccccfcccfcccfcccfff00ffccff00ffccfff0ccc0fff0ccc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x8040034
  | 5, 0, 0 => 0x8044800aa1040d0c31420b14242a84101c3055
  | 6, 0, 0 => 0x83840d12318219382848560838689186182052074c0f608705090a51820e106c4916083840a1215820e103449a608644151215820e14242986085c40d2c3182082a24294608384131231820e104848560820091203d820e1a240056
  | 6, 0, 1 => 0x8203890a3d82081a5862460838405208982081a2518f6083909e0a8180041034305508384151215820e121511860884f053a3d820e1034610608382904061821710343056083840d127d820112782946083841b2241820e10282906
  | 6, 0, 2 => 0x85c4072c15820802242ab60820485543d82011214c146083868520a58221027828f6083840520a1820e121541860804290303d820e109c48560838426121582081a182a460884d9e0a3d82080e1480f6083840d1295821b0a40c0f6
  | 6, 0, 3 => 0x8384112081820b1a2429460838409228182080e582a4608208903a3d820e10242ad608204913a3d820e426cf05608384091875820e101c2906083840d5841820e361481860838407121582080214814608383890a61820e1a251986
  | 6, 0, 4 => 0x208022488f608384011231800416344855082068c203d8208364480f60820689183d820e101c48c608384090abd8208362488f608205090a3d8208121570f60828485303d821916344856
  | 7, 0, 0 => 0x8c87081a1483841c206852091c20e106c49e0ae002081a582a4608dc7086c242b80080448530d582341c204853ae0020e104481d608cc70d0a40c3841004485203dc20e103448548e1190e1a242987086470814242b841c344853091c20e10c46890ae118081a1480f7
  | 7, 0, 1 => 0x83841b121483800820689223d80041c2068918c0020e12150186001040520747b041c20689223dc2391c206890ae0020e1028485608844090a747b84323449e0a3dc2191c2048544e002090a74c0f608d070870242b84663908d3c15c2171c2068918e1041b1214c0f7
  | 7, 0, 2 => 0x8ec6890a607b841c21d8d128dc0041c2008922c0020e10242a2608647090a74c3841c204853a51c0041c2029040c11a081a2428f7001040d22407b0008640893c1582191ce849e0ae107081a4480f7086470112782b841004485303dc20e422048540e11a1910044857
  | 7, 0, 3 => 0x85c708121543841c20d890a61c23d1c2068520e1073e10344857001041b0a407b0410ec685203dc2341c21d090ae10c8e101481d7085c7090a74c38468384011215c0041c2009120c11e8e1a242987088441b12147b841c206891891c00436242981ec107081a242bc7
  | 7, 0, 4 => 0x107213c14eb042e34485303dc2192e200890ae10c8d1214c0f70010708121543000820085203d82081a2428f28e0020e0a40e98608d070826242b841a242981e51c22110044851ee10c880224294700100890a607b041c3449e0a51c20e10286890ae10b8e101481d7
  | 7, 0, 5 => 0x85c40d0a407b841c206890b09c0041c6c48530c0021902242986086473a1214c38008220890a3d82331c2068922e0020e1036010600104011214a3041c21d090a51c2191c0448530e10708022429470839f881a242b842e384071215c21910342901ee107081214ea47
  | 7, 0, 6 => 0x8dc7081214eb841034485883dc20e10344858ee00219100429060864708741483800838407121582081a242c61ee107081b144857086470802148384663840d2241c2171c0448530e107081a251c47083908836242b84110c6890a3dc0041c2068946c104093c14e8f7
  | 7, 0, 7 => 0x8206890a3d23842e389890a61c0044234f051ec1070d1214c14708384071215238496206890a3dc20e4234f051ee0020e74242986085c70802148384943840d1215c0041a148181ec1070812782a0700107491a1483041c206890b21c20e1a148181ee0020e106c2906
  | 7, 0, 8 => 0x107131214c3041c200890a91c0041c8409e0ac1070812148207085c708261483841c206852051c2081a1480f48e10c9c1a2429470010708741483041c206890b35c24c1c206890ae1041b127828f7083840d1214a38410242903a3dc0041c0429030c107081a242ab7
  | 7, 0, 9 => 0x838413121523846034485303dc0046e200890ac10c8e127829d708204853a607b8008706890a5182371c200890ae1070d121621870820d890a407b8008384130a4182080224f051ee1075010344857093c7081a242b841c2038d1215c23710344851ee002089c2428f6
  | 7, 0, 10 => 0x41c204854061c20e10369090ae0020e102489d6083840a1214a38009446890a3d82171034b0548e107081a148467
  | 8, 0, 0 => 0x1040d12147d3700107080224f057085c7301034485800002081214e8f60011b8e10344857086473010344858001040d127828f7083840d127828f8001198e10342907001190e103448570010708121481d700107081a242a47000020e4234f05608cc72110344858001074b1034485708f470876344858
  | 8, 0, 1 => 0x10b8e102429d70011e8e103448570010708022429070000208362428f6001043b1a2428f700107301034290700107081a1485470010c8e102429d708f4b8e1034485808398081a242c68001040d121480f700107301a242987001070d1214c35700107081214e987083840d121480f8000020e10242a06
  | 8, 0, 2 => 0x1040d12147d570010c881a2428f7000020e10344916000020e101481d608cc7081a24f05808647087634485808d0b8e103448580010721102429d70010c8e1a24f057001040d1214c0f70000208022428f6000020e1214e986083840d1214c0f808d0c8e1034485808c873010344858083a5b010344858
  | 8, 0, 3 => 0x8390881a2428f8000020d1214c0f608cc7081a24290808647081a242948083843b1a242c48001070d1214c0f7000020e106c48560000219100448560010c8e10e84857001073b1a2429870010c8e100448570010b881a2428f70011a0e10344857000020e10348906085c70876344858001070802242987
  | 8, 0, 4 => 0x10c8e103429070010b8e1a24298708cc7081a2429880010c8e1a242987000020e100429060010b8e104c485700107081a242947001072110044857000020e022429860864b8e10344858083a5887634485800002081a1480f600107081a1480f700110881a2428f70010708763429070010b8e10044857
  | 8, 0, 5 => 0x1198e1a24298700118081a2428f7000021938344856000020e1a148186085c7081a242a4800107081a242c4700107081a242c6700107088634485708c8c8e103448580010708127829d70010b8e1034290700002171034b056
  | 9, 0, 0 => 0x8390881a242b8008386890a61820e10706890ae10b8e1034485708647081a242b841c206890a61c0041c200890ac002081a2428f6083840d12147b841c21d8d1215c20e103448520e107081a24b05700107081214eb041c206893c15c20e60206890ae1198e10344857
  | 9, 0, 1 => 0x20e10342906
  | 10, 0, 0 => 0x20e10344856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0fcf3ffc55cc330ee31255555aaaaca1aa53e0f8ffff0400489124488880a02a522088ffff0e02edb32cc0000f0fc0048800c0cf0e00edb32cc
  | 0, 1 => 0xff0000ffb76ddff00ffff004892200fff0fcf1ffc00aabbca1ab73f4fdf00fff0001b32cc00fff0fcf1ffecccccc0ee3ede2388f0f0ff00fe04411
  | 0, 2 => 0xffccffffedeabaacc000ee30040100000ff0fc01fbacc000f000001b32cc00ccf0fce1ea80000fff0fcf3ffeddbbbbfb1eb73fcff3333f11c121dc77
  | 0, 3 => 0xaaaaca1aa73e0fdc0c00e00ec00000ff000f030e003fff000ff00000000000fff0fcffffeddaaabca1aa53f0fcfff0fffffe4cd330f0f00ff01fbbee
  | 0, 4 => 0x33f0fc125dc5500fff0fcf1ffc44abaaca1aa53e0fe003300001215455bbaacb1aa73e0ffff000f030e00133fcfcffe3ffe6799ff000f030000122
  | 0, 5 => 0xff000f030e003bbff000f0300003eeff000f030c00122445504e15ac1705003f000013b76ddff000f0302001770c0f00e301f33ccff000f030c003aa
  | 0, 6 => 0xffc0ffffec4892200c0f0fce0488000f0000ff0048922fffcffffffeefbbfffffffff1ffd22ffffffffffffd33ccf0fefffc4cd00f0fffffcffffc11
  | 0, 7 => 0xf0f3ff00fe15455f3f0ff00fe04477fffffffffdfffaa030000000000066ccfffefffdfff8800f0f0fcf04cc00ff00ffff024897700fcf0fcf1eec00
  | 0, 8 => 0x3f00010302003ff0f00000300003eecccf0ee3edf33cc330001000200077c0fffefcfdffc000000000000002cc00fff0fcfdffe88bbaafb1ea53e8fa
  | 0, 9 => 0xff00ffff0048bee00fff0fcffffc11000000000200055fffffffffffffbbfcfffffffffff99fffffffffdffd22f3f0ff1cfe0cc33000300000011044
  | 0, 10 => 0xf00000fe044113300f11c000882200cc0000eda2288cfcc0ee3ede23eef0fcff00ffa6699f0ccfffcedea800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff8fef1ffc7fcccc5feb811fc7faaaac83a811e078ffffa09400000008888482a8100000ffffe8be8100000fffff8fe8100000c0c05f41fefffff
  | 0, 1 => 0x7efffffffffffff8100000fffff8fef1ffc00aaaac83a811fc7ff0f0ff4180ffffffffff8fef1fffffcccc5febffe0380f0f0ff41fe00000
  | 0, 2 => 0xffffffffffe0380cccc5feb8100000fffff8fe81fffff0000000000ffffffffff8fef1e0000fffff8fef1fffffbbbbe83e811fc7f3333a014001fc7f
  | 0, 3 => 0xaaaac83a811e07fc0c05f41fe00000000007010e003fff0f0ff418000000fffff8fefffffffaaaac83a811fc7fffffffffff000000f0f00be01fffff
  | 0, 4 => 0xfffff8fe811fc7ffffff8fef1ffc7faaaac83a811e07f00000000001fc7faaaac83a811e07f000007010e00000fcfcffebffe0380000007010000000
  | 0, 5 => 0x7010e003800000070100003ff000007010e00000444417c17ee1f870000000000fffff00000701000007f0c0c00aa01fffff000007010e00380
  | 0, 6 => 0xffffffffff00000fffff8fef1000000f0f00be0100000ffffffffffe0380fffffffff1ffc00ffffffffffffc00ffffffffff00000ffffffffffffc00
  | 0, 7 => 0xf0f0ff41fe1fc7ff0f0ff41fe0007ffffffffffffff8000000000000007ffffffffffffff80fffff8fef100000ffffffff810007ffffff8fef1e0000
  | 0, 8 => 0x3ff0000000000003ffcccc5febfffffff00000000000007fffffffffffffc000000000000003fffffff8fefffff80bbbbe83e811e078
  | 0, 9 => 0xffffffff81003fffffff8feffffc0000000000000007ffffffffffffff80fffffffffffff80ffffffffffffc00f3f3ff55fe0000000000000001fc7f
  | 0, 10 => 0x7e000003333a0140000000000000007ee0380cccc5febffe03fff0f0ff41fee0380ffffffffffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 86 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 86 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 86 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 22
  | 6 => 503
  | 7 => 1808
  | 8 => 842
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe9143cfbe3e8b453e3b205e3cfbb456bcc6024cac4d22e5abfa90289b71271f1b35b81bc8c14505877e6e1705bb9e9785792df6e4a1b14aa394d6d9e378fac7b37871eb8243488c5242e39a4177d668415f9a8da02474759
  | 6, 0 => 0x21400ce2202f4bad1e39b1d31e2f69281cedb5a31c4054041c1adfb51bf347ce1b953e4f1ac177701a813b7e1a67421f1a2b72d21a1a5158193a6c51191bee4d1909261818b44c1217623e7616639aef15d250cb15cd4c4f145043b31405e6cc13fbd2001378296c1354b0d8122bb67a121a8be91135532910a1a6400ecfe8000e3a771b0e2ed27e0e0a552f0e0574190dfc6ef50ced1ef90cbd14930cb49caa0c8697850c52847d0c51f9710c4940b50c1676510b0d3fb50a4ebdb0095347b209162a0e085d874a080476aa07e6f4c107926c640739fda00718811006a3543f069d8e9705ccb5a505c0f2150574148605678e47044f21fd018fc4a2008e62a5
  | 6, 1 => 0x46a686184612995444f5d96d4493bcc04422998f42649a314226dfe9419121264185774140e0dc87400d637c3f9f919f3f880f533f3de7c73ea1f1e63e47acbd3dce17503d26f6283c8262c23c7f46483ba7dea23b5fdd0b3a0c3f1639e25de539b4c6f1390c590b3889c1c5377a71c936022d3435c0df81350fd38f34dd5f57343a333d340919bf338ab46032e4105732c4c10232624d3a32345cc931b93a1131908a7c302fe2572f9efaf52f1d48b62e519d862dcd80a62cab00ae2afb762e2a2bb00e29b4304728f95fc628f8d4ba28892b1b285531432808250d277a6fba2702bcf426cf331825ec18a924fb05832378c01623317c9721f5026c217c9cc3
  | 6, 2 => 0x64696d3063e5217f63a7a86a62d2b5446259432460c95e2160a3058d609f790b5e9edfc75e8586455d94c04c5d48e2785cba4c765cb7beae5c8595b55c82f4ab5c68b24b5c1ddd4c5bf53f585be4460a5bb969de5affe55b5a976f255a8e19345a62b8115a0227a75980cada593dced45913b17b589eb2ff586a19e957fd0d30572b8178563e949c53e16e9652c7f3f552b481715227769351ce640450d8a58b50a56f375092e260506e176c50191ba050100ded4fa2e1574f3e7e714f1bbc724f156d514e54d0794e4843674e3bbd284ded4a684cc325754be3af604bac00114b6032154b5914274b16a4394a0190fd493bd36748a84c63477b0873472aeace
  | 6, 3 => 0x7fd3e3c57f7861917e8438897e1235157d8d06c87cd997b77c31a6c07bf3b3147b89f31d7b3a2e777a009b63791712e278ee01c278d59637788b215378543c8f778b84a4761bffe675ff276275967e877595f37b755ba801755558e07468832473b8b765731cc18472e56fe570fc3d5670dc53ee70c1326a70a39c377094230f704e9e9b6f9be3ad6f3c90d36ea8d27b6d8dc9f56d4979226cde3b606cba69d76cb855586c3e63be6c3110166c1e73f66c05ab786bc5bb786baf33046ac894dc6a9ab64c6a0004b9693284d969167c3868d4ff8d68a485c0688a8aa968763889674e91666720c816670de0b466a4f9d46637ed1b65cc509764ef0e9664c776af
  | 6, 4 => 0x9e876b7c9d914bd69d6f3c289d35b3f59c301a7c9c1f3cda9b5f6a089b34baff9aa292e599b11b2599799e1898d8820998771038985ff11d9812ad5297c2fd2197be03749692fe48963aab8d94d2cabc943460f6942d430893d24a099319af65930055e392a744dd924b3bb491351c149107069f90ff704990f6013590e02bc0901c69b2900a326b8f78f83b8dfdb80b8df53a918d351d4b8c8b85b98c2f83d28b5ed35e8aad396b8935b7cc88d7eb5f881216a887c26677879ed05c877620c7874964df864933a285f0ff2185efb65085ef2b4485203ed584fc2a98849b00f2846919ce846261e5841db0f583b94e0f82d6416381467b9780fcd40080a63880
  | 6, 5 => 0xc1eb41c3c17529dcc0ae2b27bfecb8f2be6aad68be6a225cbdb728b6bb941f65bb7af31cbade1710ba4b4423b9ed828db977cb18b95a5966b8d6f5c5b8d0a6a4b77d015cb66eef51b66af394b61deb66b5d66484b54b925cb527a96ab207d666b1eaab19b0fc7a58b037d178af21ea9caf074e84aecfdb9aae5f7804add99e67ad91e280acd85f64acb95060ac1fd384ab620651aa9c15daa977346ea8d65f1ba8d00ffaa7956588a7730ea8a759b526a71dcf6da67b459ea66ce533a5f43214a58e7b57a3d2e0b3a2a7db87a22b26f3a177af84a172e1e0a1227c26a0e0c26aa0524c58a051c14ca0373acea030a3ee9fe419569f9ebe7c9ee9e5df9ebc221c
  | 6, 6 => 0xe5ce41e9e5c40385e5a7d148e5302314e462e73be44f5d67e3c0c0f6e2da47a2e276fb65e270ac44e1fa2314e157812de1523744e12abd22e08b2fb2e07c7860dfe3773bdf810262debd81aadce976efdc6f9705dc26d6a2daf18fc2dad5f514da75a2feda4e7716d8b64d25d6d1e6ecd6c6d8c9d6945dd6d5f27f22d5bfd924d58177ddd52f8c6ad4625091d43c1b7ad404873ed3c5561fd3c02a4cd36c2523d364b57dd308dc66d27e1917d1b1b44bd16774ccd152db11d1462277ce31c881ce021f44cc6f005bcb7c14d2ca7853b2ca1aaa78c97a6761c7953951c6c8271ac66135a9c580e133c5314538c5284014c49bb8d0c32215d5c230db32c216a661
  | 6, 7 => 0xfff6e470ff431e32fe02fd28fdfbd84bfd7c5be0fd3e6a73fc02eb07fbc6ddb3fac303b4f9ac14d6f952b108f9159364f9093864f8dda125f8bcf245f78fe03ef75f0b83f739349bf733a6e5f6faa37ff5ced893f5737ddcf532bf5df407ba31f37d2702f376e221f2bcc7f6f2814c0af1bcae87f16aa7bff1677ea1f14bdae7eff5c2baefe40de5efc81d3def9d08d8ef89d1d0eee6b424ee62fc6eed7bc536ecf45b25ecc9e3f9ec159209ebe2bf43eb4dbe4deae5c640ead96318ea4bde65ea230564ea227a58e8f80038e8f7752ce8bc5b9be7be14c0e71f2efb
  | 7, 0 => 0x9013afc08e94ca808743952083b6674083adb6807fe429307f9bbbc07ba58170783ff7707441a08071c5d3c06f81642068ce9a4068648580683a0790664d75e0610549a060d422205efaaa0057192b1054d7f9904fd933d046becf6046705fd0434f893042ab69404128928040201b803eb857503e87620035a89b9034ccb4203488424032f0bbc031d312b0302d5d9030096a102d3543102a7b4b80297dd02028d7fe70278fe440269a966022f20ca022d3362022ae0100221c6160200d1f901fdbdd001e791b601d7e3a101bcf0b801bcc20201b1bf95018da42201726d030135f8eb010d96c100f0539000b358a700aca45b00776e28003fa85d002e01eb
  | 7, 1 => 0x12a6cce112a178d01279b49d126ed9b21246e97f122fb7741228b4f211e43d6311a9390311404ed71109129210f0ea3a10d8d86410c5e2f110c32bd510a3a20710a2a7b61091924110607fb910441b14102e9895101d4a880fd255030fa81e0c0fa5640d0f9addc50f79a0070f57d5800f5338090f33c4860f1573e00ef8f9200ef623b10e8677ed0e71adc60e68e1d60e4a42ea0e470fc20e40cae10e3a771b0dbd7f980db71a910db1ca2e0daa3f170d6d0fc20cecf4670c811a4b0c5dafb40c4ba1160c0ace360b6329f90b59cc1b0b4da98a0b19f8000abe49df0a6c9bf70a0b8f2909b86f1009b1872b099344b309491a7309324348092c9001092013a4
  | 7, 2 => 0x1adfa79b1a61f3671a4909e31a3a645d19f498b91988b9e11936e8f5192d26ab1920aa4e191e2f8e191da48218f74b9218c54c3917ec9eb617d2d85017780738176ea95a1763e2d7176286c91759f5e4174ab29e1743ea94173efb4616f13c4516d92f2b16d13fe216cf2212169a56c716992b531686000d168437231652c794163fb967162e40e1160e1f3c15e0252d15ce009e157234b01572295b154d8238152c084215008eff14f41e6a14dd65fc14d92a1714b2edb714a8fff314758cbd146ba58e143703d214358f3d142fd47f142b1d9c13f7318b13ee6bb11379219c136d45ab135b20631358f747134b206d1349eea41314d05412fada6e12ca5ad0
  | 7, 3 => 0x2424f499241b051824181ad22400c39223d25965239a5deb23886223237ca80a236ed323234a854e22b3fd142230665522294b9c21ed16ec21e2dddd219a7eaa2190d715218dadf7216d3cff2164eef321306edc20de3c4c20b4613d20a48dfb20a0c9d0209228eb20642d791fc3382e1fbc893c1fb32b5e1f8222ea1f7a36b11f521fb11f345b301f30a3931efe0bc01ee61cc01ec33d671eb6560f1e9b5fa41e7b2fa21e73db531e6b019f1e4b19101e314b761e166e5c1de052241dce62071dc6478b1dc421431dbd1c4f1da1f48c1d885c5a1d7972e71d7652491d356e891ce0b4b21cc2282d1c94c9621c8619a21bd294b41bb5af861b6815481aff926e
  | 7, 4 => 0x2d65345d2cfb673c2ce6ff5c2cd0bd6b2cbc9fca2cab00ae2c9e63792c981e982c8390072c797ad32c74e4862c73f4b02c0941f22c02f2d12bd1667b2bc8089d2b48ca822b3ad81c2b2d53362af28a962a900ce12a222e3f2a1f48e52a1a794b2a06110729f52f6329ecd1b82958b9b92932591029218d5229079c3c28f7e23c28e4761628e20e25288dc1682886b73b281a8c0b280d43a127ee536827edc85c27c6a4ee27a34de72767954f2723ba13271dedc427002c2426e0528326dd602726a0ac4e269aed712699c1fd2682138a26405011260e770b25e282f325a62e70259d97202575a722253d2c4124f4b51424eaf18424d27e19242de987242bb446
  | 7, 5 => 0x363bfdcc362c8f33361500c135f3dded357c43e735209b0834eb882e34da696334ba77fb34a8d1893445cafc33fda96533f8863d33db822d33a7f5f9338ab460338a95c0337c728e337332143305828b32fe0d6132b493be32adf21a328d14a7328aaab9326e3b5332345cc9320210f531e2ac6731d1fb81318f0b38318c9d673165859d312d31643117ffb330e888ae30dd78db30d70bc930ae729830ae44dc309b6680304b78992f6eea742f694d882f3483ed2ee16e7d2ed589272ebb52aa2ea450d92e6f2df12e5222902e3e02242e2207a12e1d590c2e01f42b2df29ebc2daa83fb2da578712da28b362da0e3fc2d9fe9b22d7b937c2d7a09912d6b837e
  | 7, 6 => 0x3fe6b3ad3fc490b63fa72fa33f4436e83e60a6713e56a7a13e3e98ce3e34ef6d3e24e19d3e229e4b3e2127433dfb65573da17aa63d2023213d1667973cf622173ce343e93cdacc003cbb73d13c8c3c633c79c48d3c7912313c748b5a3c5e0d4b3c4920a63c3ca5a73bf876a13b90129a3b662b343b07b9423af64bbc3af321403ae65d413aa8c61c3a74ed063a5366c43a47448e3a219bd53a06a7b139c98a8e39c67bc639ba55b0392bdd5c392223fc3917ca5b389dde2b3890b50c388d58c638874de5386345be383b27263828dd93381f0518381b22b537d5595737a3e491377350a237733d023763eca2372d9933370d5c5736faa3d636c3bded3689e37e
  | 7, 7 => 0x487fef144872ea8a4859df7a483f356848161c62480fd78147e2bd7147d5f00147cc915747b78b77479beaad47711ac947302050472256be471883e6470df30146d9ddcb46d8be1646c2e4a046b7a8a046a68bd74689ca454664bce2465f0d014645cc1f45de67cd45a961634563be09452ac1f544edc92f44e5249b44e497a544db4f5744bcdad944b0895944b0668a44a9683344981a264456e12e4456494644500465441b4dc543f46fa5437ccde2437ae02e4373c8be4329a13242e3b17442bde41e428dab514279f18642714d944270a07a4233662841cbf2d74175ff7f415b827f41374bfc412a1cae412226cb410e95654109eda740cd53f3409bfd2a
  | 7, 8 => 0x5225069651f16b0a51b7adcd51ab4094519bc83b517fe30d5176962951663c385151ce8050df6f1150d2717450cdea9d5090647c4ff08eca4fee2a7b4fce10d64f91ab214f6d19024f6118854f44cd924ec2b0cd4e562bbc4e5555834e549d204e4ddc384e2578474e0e72344e05b19f4ded4a684de0d0164d4c293b4ce6b8094cd38ee54cd14fad4cbca5014caa65bb4ca4ab114c49b7504c2eb89a4bf90d4b4bb9cae44b90a9444b8838d24b043d514adf0b444ad500da4aa76ad44a8d71754a85ee764a6d6b524a227bd849d17bb349c79d7c49c60b8f49c2f312495b84f44950903749421da34913d73e4906e6e1490230cc48da7b6848d05110489c1ff5
  | 7, 9 => 0x5bba84345b0b5c275afd07de5abdf96e5ab86c445a725f4c5a6e01fc5a62b9775a012c3959f6072c595e213d5934ae9a59146a3b5902c77658f1796958af5a715892ea70586afdf25850ef32584dcee85812d4b657e94cf757e3541b57cdfde557cd2801579c1b51577c768357766ff557453946573d10b7573941f756f5626e56bdd80556b1d73f567a155356413ea3562e68c0561247ff55db8742558781a6557be241552f30db551e62965503c44e550110ba54fa738154dd9c5654b7f3e554b0fd345463bde3545df86b53f5064f53cc68b653ab733153a044445381932953185a975317cf8b53162f425311058a52f5ff4052d7c1df5244edb15242af55
  | 7, 10 => 0x648ebef8643018b163a920e463751578635c3e1b631e07dc630d409b630a3fad62eaf05862c8c79a62b8d1c2628dca6a62887c9061e8160061e6531c61e003fb61cbefcb61b6b9d2618079b761349be36106611b60a378196066a95860546bb660132a27600f18ae600996b75ff125745fbc9cb25fb0de395fadf6175fa309d75f84f7045f42edbc5f26f6755f25e2c95f0adc7f5ecf8a4d5ec347775eb977365e85d90d5e525f335e3548c95e2814905e17e8905e08f0c15e0648495e02a1a05dd19e575dcc8b0c5dc84d4b5d53a8fb5d4bcca35d47866a5ce589605cbe2ecc5cb63f835cb421b35c8a6c6a5c4d507d5c2f4f445c1e09525c0307ba5bd0e347
  | 7, 11 => 0x6d0235a36cec49b36cc0b8f86cbf49fb6cbec5766cb6d62d6cb5f6c46cb4b85d6c7ec19e6c6e8ccc6bee20406bd198226bd179f16b8936416b86ac8e6b860c616b7573746b3318836b04b31c6b04926d6af0773c6aea14116abe90186a767dda6a34970269d4aea669cd2bb869bee4306988901e696d61c4695eb7e7692850b668fbbdfd68ea76f168b7332868aff11b685d126d684e65926832e6916804d274677f7e4b6776654b676f8e85674f5e836720216f671f47f1670c1aaa6707e44566be6eaf66b4810566985024668ac46f667d6d6d665d7c056629ad3e65fd636565d16b5a65cb24bf65c586486567228b6516361e64f0fc2264e3c09c64a83d08
  | 7, 12 => 0x7760b80c7712310577087aef76ff37f576cd884f7652773a763fb25f7639633e761c97c97584bd457579502975319e5875185e437516ccc874eaa35274e7f6c174cca53c74a8d3b2746a3c037448c8e57430af5b73bf068673a9b78e7370cdfa73643bc2732972c572e9dfc872c95e4472b9686c72b5bd0c72216cfc721d5c46720127aa71ed7ac771da638771b7507c70b7db5270b10b8f70ae19337037547c703392d2701cc98170130724700faf586fe073e56fd1d1596fae8cc16f8b17d96f711b5a6f612cdf6ea957856e9c6b736e9628ca6e6ddc136e545d4d6e17dcc16e0f18716debbe246dd235016dd158ec6dc8e3f56d52cc0e6d18adc96d02ed65
  | 7, 13 => 0x80477f837fd268037fced2b77fab33bc7f91988d7f8842657f5e125f7f44de617f32c0e07f18aeb27ebaa8bd7ea3ecc27e7c16927e75b4ad7e6e72bd7e364a3b7e18736b7dd654927d6a38097d583ca37d03840f7cd1d8467cbfe0a57c60a1387c3f32dd7c385bf87bfd5fe57bd22f677bafeeb17b89f31d7b6143887b5d56737b538db47b215b757b1919e97aed19b07abe34c47ab6db487aab06097a4fe6d07a2ad24d79e2a90679bf7ada79b2164379986987798cf59a796f9561796df86e796202bd78d4bbd878cad403789fd840789cbeaf78961d637892f1bb78543c8f7818985b77ca71f777b59d5e77a470d0779e39b2778014f577719d0877636cd8
  | 7, 14 => 0x897d8e7d89702c0b895f0d408958c85f894b2f6888de8d8188c2cbc68893886588233c86881865c98805a87987db361187cf518b87be15d0879ed05c877233b2873d1db08712c7af8705b41a86daa34d86cf943886ce1ef986b39746869fd634868cb118864fff548649cb3d8629e003861697d9859094138571ef1a8544fe24851a5edd8518f4ed850b341a84b93bc78491f1eb83ef7ca683e064f883ca7a9d83bf9d3083bdf8d683ba8c2283b316f183ab5cd283579a74833d806b82f5cab682ee234b82dd479282d6c66d82c8abd682b653b6829db96f82720008825e11d28231750881f9969f81d28c1681720d0c8151474f811f7aaf810f5607804c5aa3
  | 7, 15 => 0x9175a8e59141d3d5914196309125a2f49111ecf390e93cf290d030bb90c5a86190b296d390795aaf906d4561900a9ec68fc03a118fbff93f8facecf78f7abab88f4a8cc98f1feab58f19455c8f049ff18edd89158ed5d4238ec044658eb7e9d48eb296ae8e8be2818e7cad3c8e7933f28e764b578e557d538e244ec88dd8f0db8dbaefa28d8d21bc8d2a78278d2433468d0910be8cef7ca68ce099228cc3a4ca8c9aebba8c818bf68c6137e28c440ca28bfdf68f8bfdd0138bf7e0df8bf746218bae1fe28b61da328b34b8878aa029168a88e7678a4689708a28b0a88a1526d48a02514489f8cd1789e33fb089de1c8889d5295489cae75589a6fa30898d8c44
  | 7, 16 => 0x99726d0c9964935d991be07e99158c8598fb2ee398aae84f989b0b2f9866073698402163983a77639823f082981dd2579818fc73980fd74b97be03749796dfae9761daab975b95ca9738c9a3972b607f97220b1996fdabb196f75c9096e19eb29692fe48968d47c2965e1c7196333bf89631c3029602c64495cb26e395a5dfdb9578d9f29530eb21952f9bc694eb29b494d4f65d94cbe52b9460b7ed94458df79428c5b593f0cb6193f0135093ea2b7493e0fba293d2f30f9391d8c1936ad4789365b3d2933e1715932dd5ae92ed12bb92d79fed92a9857a9279056f9272fd939250a820924bb59d924b2a9192467c23922fb3d591ac9ac191817b1b917bedc6
  | 7, 17 => 0xa336e858a330cc03a2d4662ca2c8cfd9a2aa1c24a2863fc8a25adf5ca232501ea1bde2a3a17d0541a13a1999a0e761c0a0b32d7da05a6b36a050a564a0181363a011f7afa00d70d89f5ac9349f5484539f197c2e9ee9cfd39ed1c9c69e5bb0879e561f909e473d1d9dfa2d2a9de028d19dd987859dd1af9d9daf722a9d70fd509d5b6f969d37ecc49d2a38e79d045f129ce50dfa9ce12fcc9ce0992d9cdf8bd19cde83579cc820cb9c853a7d9c44a34c9c2bdace9bd5625a9bc61ad49b891da29b60e1e29b3070669b197d309b14307c9af935779ac0e5a29a8a4ce89a6ff71c9a4d065b9a3ed0789a3bcc0b9a21855f99ee7faf99e0c6f999da05f0999b9c7a
  | 7, 18 => 0xad178e4dad06780ead044792acc8b775acbbc965aca7e99cac9293ddac7d4fc5ac3bc6d4ac3170e0abcc46a4abadb2f2ab89b44cab7004dbab61788cab14c726aad9ad73aabbcdf0aaadb336aa8807e8aa73be99aa4d9d05a9e68cdca9ce1a48a9be6924a9b7c1b3a991097ca985da8fa94774daa8fbc58da8e50ba1a8ab7ef9a88e34aea88a3042a88224f8a87a6be5a8542dd5a840b80da824872ca7cb52bda7c5039ca7977658a75f2b16a7038d6ea68afacba66ce533a653adb7a64b5616a6396b57a60ee697a5a19c53a58de344a55e9b4ba540b756a4a51228a4a21b03a48eb27aa44c8d83a4295c5fa42915b8a422f439a405e777a3d7f1e4a368bb6b
  | 7, 19 => 0xb6731478b66b789eb6416465b5d66484b5c18144b5a232fdb59378dcb5561afbb52259eeb4e7baf4b4c13048b4a5a8d2b4994de8b490f725b48f4924b3b9794db34aacbbb34114bdb2f6e630b2f008ceb287ec34b25d0781b2528546b2389ef3b232e6c8b20845c7b1ffcd27b1bcbe73b1b67992b1aa589ab182cc3ab1601a30b15ce708b1471e57b13ab043b103afc4b0fd60a3b0e8fb43b0b4e149b0ac9ee0b0704e66b02dbcebb02abe4fafa50ce3af67e94eaf4e0502af4dbfbcaee0bd9eaed19246aec28149aebb1cc7aeaa67dfae95694eae5d78a4ae3fb63dae38646bae133925adfac3d4adbf847eadbe9f2fad888eb6ad62edd9ad45ce84ad2acf91
  | 7, 20 => 0xbf66ac87bf1af8b4beefc134bee15448bec317f3beafd096bea38046be8ff672be6feb27be5e0f4ebe482e5bbe45b6f3be08d566be05cd39bdf5e616bdaf7198bda0d41dbd897071bd7640ccbd3e6ae4bd04de3cbcf3bf71bced7a90bccbc0cfbc7de66fbc7664c3bc4a2129bc29645cbc273bb5bc1cb8a8bc190613bbee1552bbb7ed4ebb86b336bb5e4fcabb0b53efbb02114abafbcc69ba76a6bfba745543ba49024ab9e3c030b97c1236b960a3fab931e5ebb91362d5b8e89321b8b4a2c6b8ad659eb8a4aceeb89e3e22b88c177bb882bba2b85f46bab85b3496b7e895cdb7cbe967b7c59a46b77d8666b76f9435b73bfc96b722ae07b686afd0b67b3919
  | 7, 21 => 0xc9aae1b2c9a49cd1c982b7f1c96c9a9ec94ec4e5c9387872c89b3b9bc85bcb40c83c18f4c7e92c77c7c213fbc76fec33c76e83a5c7504573c6d3ef2bc6b92d9ec6af3317c63e37abc6315a44c61c949dc5940f86c4f42a4dc4e814ffc4e2ebb0c4841d92c47bbf15c470e4adc45a904cc41c0979c3c14891c3b673a9c3608e1ac3229adfc306b21fc2f77cdac2b6d7e7c29b8d0fc26d5d3ac26c9868c267ed43c2377d54c21d5b99c21ceb42c21a432ec1f3dc83c1ed4205c1a99d04c170ed90c15b09bfc11c308bc11705a3c1065b16c0fc5b94c0ed90d3c0ecc73cc0cb6a2ac09005aac034e671c021e8aac0151dc7bfaabf5cbfa47a7bbf8c9310bf673793
  | 7, 22 => 0xd0671417d062343ed05d6a24d05ab9c6d056d344d0357d1bd02b021ad022e87dd019ecaed0114c91cff11d58cf6a0422cf3264f8cf186fd5cf0f1ec9cef0f7e1ceef77decee25172ceb6af2fcead9ad2ce85c703ce461dfbce283e87ce1d0d64ce192d05ce166c18cdee6a01cdcec1e1cdb00842cdabf6d1cda2c50fcd956b7ecd8a071bcd6620cccd217d36cd15dacdcd071f3dccb54701ccb493d9cca16fe6cc98a1f5cc955286cc43b551cc096c69cbfc0b4fcbb340b7cbb2f1efcb83cb03cb836193cb5ee674cb5ba59ecb56eebbcb412d06cb31410ecb2bf6b4cb243f46cad8cfd7caa23a13ca9aec82ca84c866ca76f18cca49cb4fca1d13afc9abbabf
  | 7, 23 => 0xd7601162d750dc1dd743fec3d713fd92d70510fad70073bed6ea3ba9d6e85a5bd6defc7dd6b6343fd6b2884dd63ece55d63c924fd631f0eed61c7e10d5ef918dd5c67f50d5895178d56899c0d55d5457d555bad7d554cdaad525e02cd4c288b6d4bb10abd4ba9e75d4a54406d49ce975d47df277d445b550d435f714d3b7a34ed37457f7d3124bf1d30ffba6d2fcdf89d2f559ecd2e955b5d2d0ec99d2c24d20d2b76e91d2b56096d2af468dd2a95835d29f1636d25af86fd227d0dfd21df243d20b78bad1ead1c1d1e93b11d1dce080d1991136d18ecedcd174db02d1180281d1146f3ed106f1c0d0b55726d0a3806cd08de768d08aa771d085c1ecd0733588
  | 7, 24 => 0xe0ac407ee05e2a2fe05e00cee05d32a4df8a0190df32fba2df2882d4df05f1e3def60af0def2760ddeee8e37decf1f06dec423ccdeb91a25deb2374edea1f402de5ecd6fde4f8b32de48e9e6de2f0a1ede2bfd43de051a02ddfce28eddfc6436ddbae480ddb8ba2dddb2754cdda3ac1bdda35bb9dd2a57c9dd2408a8dcfe8ebadcea6871dcd10eefdcb52a83dca2c4a7dca20690dc8071b1dc3dbdffdc37c5bcdc16c2a3dbfc2e24db578565db523427db05d520da9aa442da834fdfda79c3e8d9edd82fd9be417ed99d63c4d973689ed94d8990d9417442d92316b6d91b45d5d90c85e0d8c57988d84e09fcd83a8028d7f040a9d7947346d78ffe98d782b7f3
  | 7, 25 => 0xe99dfa6ee990626fe98fd763e98088bce952a6e7e93bab65e92261bce8ff8c32e8c0d921e8590283e7cae636e7bd644fe7a330b2e76204e2e7522da3e7296a62e718baebe711facfe6f7833ee6cd54e4e6b457b2e6b31ef7e698d9d7e68f1ae3e6831565e6252838e614229de5e723c9e598a6bfe571c1b2e5643624e563cae1e51135f4e504d01be4d64d19e4a5dab0e47f41e3e468d0e1e4211166e3cf30a6e3c4cc07e36adcf2e33c8db1e2fd379ae2f5f096e2f3d9bce2c48b72e2a1b79ae2a064ade26fcb5be23dfb74e2396ecde2358c6ae2317988e230aa29e22049fce21e5bb5e21ac389e1e4f4a8e1dd772ae1accff7e16f3a10e10ea644e0f20138
  | 7, 26 => 0xf3e20731f3e17c25f3b80d82f381e217f347ed7af32d982af32aa034f2eabac5f2c2fdf9f2a24929f28ce93df278679af21ef25ff184f514f16f74a5f14295ebf1285cb6f1246e03f0a433faf067a968f05dc94ef057ae7bf047f0b2ef3b9b67ef2c747beef68c10eeef24e1eecfb5b0eeca0b42ee96c37bee90dcbeee907e9aee9051b2ee8a3988ee7c0b8aee4c1cfbee392d76ee0fcbaeee0986cdedde9266ed6362bfed1faf0ced190dc0eca81506ec6faf52ec4f88d4ec17594debc62532ebbd6d80eba221e2eb719c1beb4dbe4deb2bf3a8eb24575ceb07534ceb044666eab666dfea83e689ea606390ea49b8a0e9f961ade9eae718e9b9fb54e9b67bd8
  | 7, 27 => 0xfe786220fe71171cfe39c420fddf2910fdd4482dfd9f9ec1fd014ccffc7045fcfc561f14fc15439efbeabbd1fbe6f336fbd88f72fb7d8f25fb4ebec9fb26b427fb0f9ea8fb0335d6fadc74a8facc2ed9fa8aa873fa7e877bfa40d9cef9fe75f7f9eb7dc2f9eaf6f1f9caec9af9bd2a24f9a096b7f98f10c6f97f782cf95f3747f91e78c8f909bd6ef8d370cbf8b23a4cf855edcdf7fb39cbf7f92512f7f3739cf7cb7ce0f7bb68a7f7a4e098f78ac973f7629b8cf733ade8f6b96732f6997081f692ce10f6137700f60fbdf0f6060938f5f98e3cf5a59e60f59fddd4f596e223f57e6bfef54ce8eff5146971f5059fc1f4cca799f4a01c68f48fed65f3ede754
  | 7, 28 => 0xffeea472ffd6753cffd1be59ffa4cd63ff9e8201ff97b5a7ff920441ff3d6dcbff2d0b25ff05981efeff9804fef86276fef1c12afecaa1ecfea80b5dfe9cebe8
  | 8, 0 => 0x14e01fcb147d4bac147474a8146ba58e13a53d6b137c73cb13655972131f7df1122c844c11e4b93411855ffa117f85751147ecda10f09dc5107fec2310333ffc10124d650f2c21390ec4e3590eb8ce0b0eaa8def0d18496c0d0bcd0f0ce4034d0cd76b2b0c144c070bbdfb110b6c7c7b0b1fa5300acd14a00a9ff33e0a6f59e40a2ba6ea09c074d0099997f4095d4c1c0931741d08ebb1c00860af7e082ec85a0820b1fe08166fff07d98e7207c71ef907baa29c076b9df5076984ea074730140746432407395491061ada350588a65a050e399904eb14c404dc0cfb043e32af0419bb5603bd77c402e41be102dd7a9502cf878b02ba284d025cd087022beda2
  | 8, 1 => 0x2d33f9752d0d46bd2cacef0c2c7270a62c3f529e2c3b72f42c0a27d92c0645762b777c1a2b0e83a82a8e0ef62a7cf98a2a2e7ee62986f63b28f9a02128f93be028d6aaef28bf4743288b4b63285c4d582819a2f22817c887269fb67f262de707260e09592592e8422550a85e2448920123427a8d2215779e21652c52214e8c0c20938af6208dd8be208341591f45f88c1e52c7bc1e151ad01de052241dd9d3ac1d6150f01d0dc38c1ce304fd1c4e11bd1c2bb17b1b7d41671b4d3f551b0674a31a8610321a84e4be1a2b72d218dfd7d518c72253182f2deb1816d70717e72524176dc61a1736d9d816e693d91686000d16695b0116146e5d1533ba4b152c7417
  | 8, 2 => 0x422341ec42109b0841cbf2d741b5516f411819464034da1140108e773fe4300c3fc10d1b3f7bcc053f72752a3f57ed133e60a6713db2c03d3db235313da1af303d8e844e3cfb59403cbb73d13c93b7053c71d06c3bc112c23ba9610e3b1014283b0050263af915c23a7958593a2aa19239d4951e39b97409390c547338bfdded38948af4388d7388386ffe9837c9c3fb37c2c53c375eeb7f37341bcb36e9c6cc367e2d8c3678ce12366fe84f352a274334f5106834871feb3392d31f334360813247f56c3229bb8f32276d6f320dc10c316f6e00309e0df03083d803305fae1b3053ce71302e58b22ff5e1442f8e8f4d2f3483ed2ede44012e42e6322df1ca72
  | 8, 3 => 0x554c4e075533e305552a8527551e629654e57e975485769453dc48355362eec652f0ccb052ae6a385277639751f16b0a51b779945182bcc0514e06205136fe9350cabd5150b2e07b505e21d750570164501a72054fc063ac4e9130f54e5924bd4e3ca6024ded082e4dd2bac44dceb5854d9e35834d73fffa4cedea374cd14fad4c68960e4bdbdedc4bce76dc4bb84ac24b7151294b41f44649a72e4849a27765494e9f8248c27a36489c1ff5488997e348491b2c4829041748097d0047e0291046fa79ff46b295b0465dff8145bb74dd45b7ac42456958aa4561b8ea451f77d544b90d5e448962ae4425aaaf43a6ff96438f81704345ad80432ff053428efe9d
  | 8, 4 => 0x641eb59363fad21963bebf1763b0c5166399af826358f8d962f3cb2a62f1635a626452026213cdfb61f6d27b61bd57c261b53a8e61b406b6615360ba6148c044613f626661333fd560fd3b1f60dd09a260a9e83760a1f8ee609fdb1e607177b66069e45f5fdc9bbc5fbc9cb25f1e3b445eb04ac75ea9b2d95dd0ddaa5dd0b3515d49daa85d3dfeb75d1aa7b05ce9d39f5c9b13dc5c7785ed5c52e66b5c3988535c1ffd945b9905c75aed17a95ab09c6d5aac02b65aa991705a8553de5a6b723f5a6b63795a624b4d5a018edd59a30e0f5958886658e62cec589c7b3657a7e989579ddafa57558e4f567d201a562e68c055cd868b559bd678556b9c78556af7f0
  | 8, 5 => 0x76a17677769170427644adbc7597748e75970462755b89d5754a03a074c6474174c30bd374193d4e73bd8ac473b39f1273b2ed3b7388183c738270077259957e724c04e87203962c71d28de970eea6d070c7e10670855e68706a7b096ffe420e6fcd5ef96eb272ec6ea337256daa9d9b6d591b2f6d1c516d6d1b3e5a6cb26bb96ca0d72b6c84b6206c4220756bf5ffd26b6b37b66b41219c6af39db06a9de1476a780c2c6a62e1f769bd24c5696fe0066952dbf66901ef896893f67368597328681bd21c681a276d6802048267fe6b8d67db7a36679571d26794da4f6707e96a66b4810566a48b2d65a2733d64b7f46264b5df4c64af2ede646bfa526432ac73
  | 8, 6 => 0x87730584872939d686676df98649cb3d86454466860e11c385d609e585c9ebd58560cba68527401084f8c50f84d8724e847d8627846ad76e8304681d82b4482a828abfd28267cffd82616e18825e11d28233feca81d80f6381a61263816367b681442d798143f60e80dc6fe9809f3ad67ffd483f7fe919507fe3fef07f4cfcf37e8b31077e798a957e0b9a187dd934ea7dce62717dc93f497d78af057d5b4ecc7d43eb207ceaf6287ce1451c7cd795147c854cca7c7eab267c2945ad7bec75477bd049db7bae35bc7b5d56737afdea707afb30307ab941ba7a97eedd79bb3824796e052179606c737907f024790417ae78fcbddf77c71e6a77aabff177974a1f
  | 8, 7 => 0x9c94bc229c32e4659c2bdace9c0fa9ed9b8299199b62afc39b474f359af766289ad42e429ab0d7649a279d929a14dea9986a027798147f2097cade5a974650c5974577479715f80b96be7f7a96953ee5958a83f0956162509559afdf94fa4fe794f2c3df94d4f65d949e503e93c8e8e992e6c5f892db3fb992c354ad9244fcf89211a0f591f21f2191c4aa4691be052b91a6a90d90cc528d902fc60d8f9601818f4d25cb8eac08638e7a213f8e68d3328e3e17e68e0dc23d8dc528b18dc2da5e8d5d918f8d4481ca8cf552d48cb46a808c737fd38c041f348be0b38a8b8403d48b6c703c8b46b88b8afc93f58a786a8389f29900893a999188485bfb87cc1e63
  | 8, 8 => 0xae5f7804ae12d086ad362381ad2cf727ad1e29afad1063e5acf8079cac90fad9ac898aceac6dde63ac656233abb70c28abb0bd07ab757b7bab5bd09baac75e20aa2524c2a9d812f1a98d55bea96a2274a8db958ba890cb93a87a6be5a840e5b1a7f78d4da7167c76a70cbe18a6ce54d5a6660099a631ece7a61e0989a5a19c53a52541ada4980c50a33fa120a263a37ca2272630a1e5e695a1b6e9d2a1472901a115f252a113b3fda0c242fba0b3da36a06808d4a05d83d2a024cf9d9f74d70d9f4c9b4d9f0bfbd39effe9e79ed85f909eb21f6b9e40400b9e3f26d19e38bfc69dc5bf5b9d7c2c3d9d70fd509d0e3bc09cfd7a789ce6e84e9cc6b84c9c96a1ba
  | 8, 9 => 0xc14bd24ac0d933fbc0514c3bbf6b07b4bf557651bf4a0935bef2f018bee9174fbee785d4bd9a7622bd8fbf92bd50a77dbcead9b8bc8a2178bc46ee01bbd44f38bb8da988bb35860dbb24246aba2f7d93b9ed828db96c4a99b941d466b931e5ebb8ee932ab86d247fb866e1d6b812f2dcb700d2a3b6f5c38eb6e966d5b6e29f9bb686afd0b67b7658b5bed94cb5a232fdb59f567bb5462c80b542dd97b538d07eb4da7167b4d56c28b41e11fcb3f56587b3d702d4b39e5a20b38f9d3cb351a39eb2e6fa18b2cc7709b2b3fc0eb2ae3ab4b24c59d3b249320fb1f5493fb1a04c49b1917528b119547cb0f000fdb0d89d51b0690930b02e3511aee6ef2aaebf0656
  | 8, 10 => 0xd31e1e63d2af468dd22cdd31d1e411f9d18ecedcd18e7e7ad1509890d12e4a90d0a2edf1d0a04d44d0998ab2d08d2951d0708f40d04c9cf6d01bf624cfe750e5cf42a826cee9adf9cedbed26cec95c87ce62aaf7cdccf3f0cd90563ccd62a01fcd0e3977cce0f101cc9964e2cc9528e9cc20cb57cbde021acb3bfedecaf033bbca61fb61ca29f116ca1d13afc9420fd4c8a6336cc83842efc7a70d9ec79a7740c7916cc1c752dc9ec6eaddb1c6a29152c67d9e7dc663b264c6091504c5dade93c5d0f67dc5ce18f1c52446c0c50964ebc4f21481c47bbf15c4209fdcc39033e6c38b5d92c346d39ec2a1d1f0c29b8d0fc266d66fc1d2ca17c19b2b03c17529dc
  | 8, 11 => 0xe65f8d3ce6557e46e649d77ce6291259e60a1520e5bf2ef5e58e05efe3cb6756e3743585e31f66aae2da47a2e27ba15be1f4a98ee1864986e183165ee0027c0edfa49711df7698e7df3e3115df1f6cb6de6f094addf97ec1dde57a71ddbaa750dd891d2fdd53c111dd0ed021dcfed4a5dcf157d8dc9d17cadc77dcd8dc70d9aadc1ec7f8db90dc7bdae2c09ddae2a5ffda9e41b8da2ac12eda0e4098da0210d3d9f1bf8ed9321f3bd8ae4221d890fd71d888a2e0d83a6b14d8105caed7b780c1d7a9a9e7d7855a6cd6fe3960d6e11357d6945dd6d5ceaf9bd5c899ebd5c7ff2dd584caa1d566e6acd54d1745d4a2c0a5d449238fd4195d03d406a786d3d30a50
  | 8, 12 => 0xfcaf20ecfc026e0bfbe4de7dfbccf520fb4a6e9cfb45fd53fb2ed2c7fb0b694ff9fb775bf96bd302f94a11a8f938a25af88bd5d3f83a0ba7f82e31b0f81de6cef7e3f231f7ac190ef74ad286f733a6e5f6e84759f678a2a8f6642105f60a5262f33846a4f3182de6f2b5c4adf2b164faf27c3805f224e6e1f1f54038f1d8930bf1ca4bd1f112f692f0fafdacf0c4d02ef05b68bdf0533a38f02feff5f0269217f01a6f86efe909f5efa7ec47ee75cb34ee2bfc8fedfa156bedd6a083ed30ad92ebc455dfebb69fa1eb4dbe4deb0ad2a5eaeeebd2ea849342ea102889e98930bce8f8fe7ee88a3dc0e7cd5c9de7aa4091e6f418d4e6b45b88e6b044dde68a9263
  | 8, 13 => 0xffda6a15ffc2b8deff531865ff51aabaff0527dffe7661defe6c4d51fe264b1efd8c5022fd5b111c
  | 9, 0 => 0xfc19eb1bf261849feb4dbe4de6675ac6e5e062f9db956352d0f9f2e2c9b9d25cc2d4d0bac17b78fdb77b56a7b4c456bcb3409912b2d2a895b0754439a98d55be91b0e21c8f3271f6894c85118591cbce82654400812fa48b70706f8b64559dca5e4e04b856dc861b4d8e30d04cae33a12cab00ae246efac40617a70d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80208006510d028c0400c421a07180801884340630100192620146040000806028c0800000006408180000008062020018a620146020001914028c040000000050828001905905301001024001c6040043508310c04008c0140718080019018123010000c050246020000000008410008400c071808000005841202001320b20a602c420016325008000000000002f6480058c94020000000000007d943016435004000000003080764c8058c94020000000014201d93001630500bb28202c82a008000000006104
  | 1 => 0xaa4081c60400000c4008808002a81407181001884140e301003108280c6020016414038c08006202c64981000c5420c43010000c0501c6040025406048c040064988401810000031406206000000301c40c0000015018818000c80c0518080081200063020022a841886020000000000008004002c64981000592500e302000000101c40400610c1028c08004a81c091808000000000006000000000000000314c4048c0400ca18203181000c43500a302000006281440c0005508018c04006200407181000000280e206
  | 2 => 0x328a00c6020031002028c08000c82c64981000c100806302002180b21a60200610c9028c08004000c071810000021480205001322081c60400000c9018818006c8a809180801944140a3010021003024602000080a038c08006080c05181000060280e301000006490840c0026414038c08004c9a80118100000058c1202000aa0101c60400264d4048c04006498801181000003240a206000000009220a0016416304c08000002c64903000d80180a302001aa621006040042016434c04008401c09180800c8058c9302
  | 3 => 0x3286480c60400000d40088080060804071810000235006302001b24080c604000000021440000001aa421030018430402302000aa4001c6040000085210818000501c09180800c10280e3020000c070246020000000200414000100c07181000d945006301001926098860400604c5008c080062014071810010d42006301000b20b19260400204c4200c08000000005081800000180a206000320b10a6020042114038c04006c882051810010d4200e301003086480460400200d4018c0800001a8051030009915012301
  | 4 => 0xb1924040000105420804000018a62100800003140a202000000a80c4020000000028418000010203101000000280e201001026201c604000000032441800c21924018100149510c1302000820101c6040032480038c08008202c82980800410280e30200282a219260400204d4018c08006c90262181000810180e302001b24081c6040006416214c0800c099262181000c0058c1302001924000c604000000003840c006098801181000c42000e302003086a9026040000000000010004c82c86980800c13100a302
  | 5 => 0x1c20c00001140288040000192621010000003812201000008401c40200001080188040000000010828000015012201000006282440200000c90088080000192071008000041406201000000302440200000c1104808000019205101000002100e206000008a01c40200000950488040000192401010000042012201000002a81c40400000c53108180000014071010000005885202000008681c40200001443048080000192641010000043508201000002081c40400000c403880800001024010100000420c4201
  | 6 => 0x301c404000011521480400001aa4090100000000061030000062a10402000008103880800001a8031010000000000001000004281c4040000085038804000000001081000001040a202000004a01c40400000c1214808000010a09100800000180e201000000018a20c00000c40288080000182601010000032406201000000502440200000c10288080000192071010000043406201000008a00c402000010d028804000000c051008000031080202000000000c20c000010d4308040000004051010000035441202
  | 7 => 0x6a90a4040000105410804000012a621008000043412201000000010820c00000d402880800001a809100800003140a201000008698840200000c402880400001aa42900800002544120200000409884040000000214414000000c051010000030406202000008282440200001453048080000288649010000031480202000008281c40200000850188040000082011010000015480202000004000c4040000000214418000029082900800003040e202000000b21a4020000105028804000018262101000002000e202
  | 8 => 0x648824040000141214808000028264901000003140e206000006499040c00000c9038818000019260901000002140e206000006290240400000c1008808000019203101000002140220200000620244020000094038818000022a649008000005905201000002a01c40c00000d5200808000029260901000005210d201000004281440400000140388080000192091008000000006105000008481c402000010901880400001a80310300000454c520100000628044040000016214804000022a6210080000058c9201
  | 9 => 0xc810600000002122020000000314404000000082880800000010d10100000001902040000000310408000000084080800000010c101000000018a204000000041040400000006008100000000c1102000000000c2020000000104408000000040881000000000e10100000001922040000000324404000000062080800000008510200000001002040000000310418000000005080800000000e102000000000c2040000000048404000000042880800000000a102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1402048140c030302000040181c0c00028100601010040200
  | 6, 0 => 0x1208c3c2210880321f0f07438150d86832180b0002e100b054281309044200f07034180b
  | 6, 1 => 0x1a8a46034198886431180784e2f170885a19160643a1f158581a2a080a424051409c4c25
  | 6, 2 => 0x228f0881f21908122b208d80627200005c3f1f0f4783b0d88862051d07c72381b0dc6c2c
  | 6, 3 => 0x28f89c271a9503e532a950a60529144a0411593c9c262684898002592892482389c8c45
  | 6, 4 => 0x2b07cbc2f098f82e380c114205d098c4b8541296ca61f1e89cb4242c94050032c15cac48
  | 6, 5 => 0x351a42a68338c86e661885c1a290c194aa10101900a6331014c0610f81484323000cbe42
  | 6, 6 => 0x28b8e003160d8646f3719c066c368d8cc20360a4d6373202c54273002cd45f211146422
  | 6, 7 => 0x398746a033d9e80a70159e46c71139b0f027309dcec750782c8c033a1cce444110e0e267
  | 6, 8 => 0x4191438050e001041d1e89d020340104560d21898fe110b0acb027029f8207d20014f875
  | 6, 9 => 0x90dc32150e0f0962e1c1347c05112190a531e8e4f214420347a1013120282b270442464
  | 6, 10 => 0x291e8323b148ecda3c151e84438448c80e1e1f12cac884380c946c148d84024431281c1f
  | 6, 11 => 0x108b8d0772094cd603280bc4a5a108bc767801a30b633141986e8b36a2866611907c304a
  | 6, 12 => 0x3e0f490910d9990c31000d474391c954620519a40a08f029045e8e4691062712a96c061f
  | 6, 13 => 0x18b8444b2b124002b48a209e182f8fc8c661e8c43e154985c74883f950d0052f8a92491
  | 6, 14 => 0x32100a40030088841f409cc96811aa58e0950ca190c703b0b8641f1a8a46c64361d43e94
  | 6, 15 => 0x1cd2e81369c830683389c200e08800280f029681e3e19014ea29
  | 7, 0 => 0x1f2b558ab0aa5954a92b0ad50a753295482751a893ea1502613e9e4e825349c4da693298
  | 7, 1 => 0x389d2cbb5d06172b80c89c32054cadd349b5b09d66b55a00d66b201ac41cb057a6530ae
  | 7, 2 => 0x138a186986129582274d1d904071381d80000c89c002b0a89d56095faf84ebd13a6934bc
  | 7, 3 => 0x59a6d368263b216ac61426850c35faad8e2757aa58c196289c56c4412f530091408c2a18
  | 7, 4 => 0x6a34da4ae4daad98d11434134274b33c12b64d09c0a196733598cb59b140abb432ad94c9
  | 7, 5 => 0x6db6974b901a6db2c359a9d90bb5d2fd860015ab82a721436172ce6bb45aed654b5586cb
  | 7, 6 => 0x6f0d1c4c7412b136c65cab9c2df70209bede13b2dba0755aec0e8257361b827062918682
  | 7, 7 => 0x172b9cee65f37da2073905578e56626d36e47181d42030aa09c4bb4b0ad9ead0f8f966c5
  | 7, 8 => 0x4b3b00e985aa09d6b45d06412bd5fae90cae13ba8569674ab934e84d89d84c3672dd4e3e
  | 7, 9 => 0x7834d2cef138b94ac10481d7a036f3b83e3e413b450ce5c89d509d5a815962713b5050ba
  | 7, 10 => 0x2a8850df03a904ede78a084eda048615cf36cbc818f154af93679520241200558b974e2
  | 7, 11 => 0x7aaf12ce1562687ca56d2f0e4df562e97e285102552f475acd4698623d012ae4cb603e15
  | 7, 12 => 0x34a080e287cbe1983268025b6e904be1440062b69e22760b31787273b5d04cf5d9a5eef6
  | 7, 13 => 0x6ba853c987d3d030ae4e0ad5cdf0a81d9aa403a08fcac618ac2a0954ac534bc4b368303e
  | 7, 14 => 0x7e371d0035989db269073d9789b7b8ade0bc7db152c074b2b134a9138253ccf573140618
  | 7, 15 => 0x5702498f903a09a8b36726d8e2766af90cba30be1046163209fcfc7d8c9fa2703bd19e82
  | 7, 16 => 0x55825e7024c0ad76c30aacc4e867709c4f015d81e00ff6827df2185201de6ab5d81c12ab
  | 7, 17 => 0x7c09d369678aec56ad824147c724c26865044d8b9e6c578aae04d962c0c5003139a0121f
  | 7, 18 => 0x4d299f2277da7d9ef15fbbd86725fc2184320283986b34dbbc00b883c19f8320aa081282
  | 7, 19 => 0x5ec284e03522740ac5018c930a46dae84eb17009c0ebb1701dd2ff1f0a0d309512ec4e82
  | 7, 20 => 0x612ad58320ac3030ab523992d075ec100b0d4d26d34c186421570b6b42c4eac5d26c6420
  | 7, 21 => 0x6fbc5302715af44e828700d524c71b95dee40caf174ae700b850bf3927148c36fab8d2d5
  | 7, 22 => 0x5fa6d56b6882e9369e6509d48720ca8a1ebc61a89589a52b69fcfb840a012d054bd554bb
  | 7, 23 => 0x6fb11480e8a3a9531460a89c09b19b0e18f7433aa2600138240a9a894444ebc4f3598a76
  | 7, 24 => 0x3bf812b36681d5ca45989c2b0313a600b1515a1986b719af04ebc882b9861561ac96e9a
  | 7, 25 => 0x4b39662778b4d3ce14dacdbe27100ad04d9782e9e0ad0c2f18a2e3909e140515bad0427
  | 7, 26 => 0x5bbf1b0e261bcc66d1743c5664f78a699cea793f800c273c4da8276fafc7ce4414590482
  | 7, 27 => 0x6231432a11428540fb0480d9aa84d3396682598ad570b61a881c865ea8c40fa8ab55770a
  | 7, 28 => 0x528cd78c065a09e23e59a68328204a8552db8081c18b35a0c850c14d89d7adb13af19c86
  | 7, 29 => 0x578f94ac102801cae971aed5c8263055aa09070f9b2a45106012b701a7456fb54a59bee6
  | 7, 30 => 0x682f8321f13a8138274303800a719b85ae86562e82a9804b952d1554a7430ba13c55c6c3
  | 7, 31 => 0x6825832a45f81daaaf5e3d81c8204bf5b6a455b1c122859b0d96a31926186821f09e08bc
  | 7, 32 => 0x5db9c4ebe03a919e094345d04270c0561827430acf4b855a705c05572d5982e1f2f44ec2
  | 7, 33 => 0x7a2ed7aaa53aa5e0dd54ae5787a5d09d56ce52b0580a35d3954d0e4b015c6d86f81db318
  | 7, 34 => 0x5a87d9c076ac0e32bf2608142c854abd35074d05586eb6db20fcce01a6c3e0703a85a098
  | 7, 35 => 0x5d20956fe8189d9abb4b2a4009d5982432826789c4e825f3657ece7fbf9521859b0c4efb
  | 7, 36 => 0x172ac3227658ad66eb650f97afe6c81d36094d209e22813af4409d01bf80a275fb258627
  | 7, 37 => 0x702759c3353469b2bb7ebd98627833ed86b403bd1eca17881586c64101d688272321c82b
  | 7, 38 => 0x5e89c00fe6683a00f903aad9209779e95c9a7d80da2ad8daa5b003548adfaf1412884e3e
  | 7, 39 => 0x7f4084ea2048603ec1794084e334d09c0a964d09c062855aa933005d2644f1b343c412a4
  | 7, 40 => 0x429e2bf52b05fa186581d5c2703b7dec275f295c4bf02af552bc5a459870e6f0255286
  | 7, 41 => 0x62af200c3029a44ec9138acd2c98489c3e9a70b284ee11f309a0275d3b5f803138a10c27
  | 7, 42 => 0x812f00ace6089d9ce6413504e7e69afda6c46e3dc12a7002ad44273435a2227613421298
  | 7, 43 => 0x61341bad98e375da2b02acc506985269ce9f4341c0e270fc4c00765eb0c12e01727850c0
  | 7, 44 => 0x8b2b184e47a8559c9a3d116120c6c01c0ea17a860d2f18d30050a013af90c054c001a6e0
  | 7, 45 => 0x88bec06a37d3a93a824e87d8a09242fd7e2e88209b8f75ca8942f1732f136be6189e0e07
  | 7, 46 => 0x5dab15c9683af53a281f09c0e275e8ac50e97c446370b018258a9650b21a2a40489c1310
  | 7, 47 => 0x5db0e3a96683b5040e0c3b5530666a097ecd7d931fc280f9a44ed08343130d414001ccab
  | 7, 48 => 0x4da747c09618255c8278b0430276aae5781f5f3d552195007d82ab0489d2cbd5eab19e03
  | 7, 49 => 0x8989c0a074115a26a203b15526941014fd1153455f80362b104ea61389d040983440987a
  | 7, 50 => 0x13ab934c57289e12ab61361460e8306134cb66aed9aa984a940e077889c0b147cb84e47a
  | 7, 51 => 0x15b59d50163c1012097f37d522801aa42a964dc7986da1f0ac40826d2a61a994b2bd7000
  | 7, 52 => 0x59b55f49a4c309a09a89bc1decb4d284309d60335722e4b32d8b016facd342e6c2c44ee7
  | 7, 53 => 0x5e2cd96a06726d0c274329090a90c02412095626806ba04be05cbf6536856b96529578c1
  | 7, 54 => 0x5730d7ad97108006a415c05f427158161833672fd62a567b0d9b1f13bac12a0803584ee6
  | 7, 55 => 0x5fa698ac30fa917cc36789d0c20172f9c0f36cae1e676343380aab5b3744e1f5e26d70cb
  | 7, 56 => 0x61a19528203b9904278b3600af15e45a3627
  | 8, 0 => 0x974b40f2a414b256d513cae5428914a2522792a09b0829449c512692c92472213c845120
  | 8, 1 => 0x3c9264079a49e4a286a81d0533992680f2e98c91b009980a24409964a8512f03a090428
  | 8, 2 => 0x994be40fb144c44e2797cd26b216accd053790c905c28904ca6d2c144d66009414aa4809
  | 8, 3 => 0x94cba5f250389e412a9389e53296ac8257299b4824f2e9c4b6452704ca04f2f9bcb26b22
  | 8, 4 => 0x913ee4d3004c92533903c96452192c8c0f229c48c132490cb5aa2796caa412004cda42d8
  | 8, 5 => 0x994cd35319c8ba482895c89f73113cb25f329081c4e0703c8a592e944d6552299cac50d5
  | 8, 6 => 0x904e05d366a8240f20414b04f30143544f221449e64071420a492713b0e6f32414d24b22
  | 8, 7 => 0x1401c5c099bcb050c39648e5e279320a532d964a2653a9acbe600797cd050d5964d26a09
  | 8, 8 => 0x92b600f2c95cbe5d3593ca66f289c8a274bf904800ed5138264c2e03b6012099909e6a28
  | 8, 9 => 0x910b84f2413c86672f414ee5a28410a248826a8267139944845c09904c57f219709d8738
  | 8, 10 => 0x9ccb276d59809e452b99354132297c926b2291bee4f2d96cbe4b3413c9245386181c132d
  | 8, 11 => 0x9ccbd0428988a2629a994ea4b335fce66f229d48a4e2813825ab219c8a2752290ce01322
  | 8, 12 => 0x174b2400991cd45136900b9052e97cba693993c80133613c8d7f33984ce50bf9a4de4427
  | 8, 13 => 0x90c904ed504cea77379609d2d2d9481c132c950a26c8296c9258d5934a25f2a962fe6935
  | 8, 14 => 0x4101e452197cce7027914e25e2795a6a582761b56752c914d6568203c82622704cea6923
  | 8, 15 => 0x9248249229b2fdab3b414c24f2c1389e760792356453304cbe75314d01e44cf9c4b44f2e
  | 8, 16 => 0x4b4cd7f2794492732a9b35504bf04ce2793b1448272079da58502797ce40f309e4e01324
  | 8, 17 => 0x91cd1ccd503b3e48289009e5739984aa6882144d2473704afc4e27974ee6f2c144ce6a9a
  | 8, 18 => 0x904b45cc30381e51289dca65acf9689e5931940a00e2703c925d2013cb26d2c9a8ba40d8
  | 8, 19 => 0x9c4be78d597c8c509a6aa6a580741356492298cc27407144f1aa07944e851349c4927427
  | 8, 20 => 0x414ec0f2b9dccdaa279bc826536734865d339ca6a752a9c30db12f7dc9c0e8294cac502e
  | 8, 21 => 0x4b01e689604b624027984da6e286c4ba732091b0db02792a5a5ee6904ee5f2913824512c
  | 8, 22 => 0x13cc90428924aa4f3703a0a5f25970a25809964ae553b1430e500713cae492d13cea4e2e
  | 8, 23 => 0x99cc2552991cc80f289cb9a4920964e25723038a274286c01e5527924c1ab379833e6931
  | 8, 24 => 0x144927627144c012d504826409a13a0a5731144905c82138a25b3a9e354132f9dcc45131
  | 8, 25 => 0x9b8244f3394cee4082174b9aad890cbe4129904b84f36938a248e6988ba61376ac965f2f
  | 8, 26 => 0x2572d9935652c3920a244cf
  | 9, 0 => 0xb8502e17361b02e140a1b0d86c3605c2e143605cd86c3605cd8170b9b02e6c0b85c2e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 5 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 6 => checkCutEntry dom_59 roots_59 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 167 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 167 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 92 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 92 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17361376566810002551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129773__k11_aux

theorem PEqualNP.Outside.V_meta_129773__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376566810002551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376566810002551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129773__k11_aux.upper, PEqualNP.Outside.V_meta_129773__k11_aux.lower⟩
