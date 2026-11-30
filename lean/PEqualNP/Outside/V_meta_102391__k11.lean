import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102391__k11_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff000ff000000fffff000ff000000fffff000ff000000fffff000ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_101 : Nat := 0x33000000330000003300000033
def goal_101 : Nat := 0xfafafafafafafafaa0a0a0a000000000fafafafafafafafaa0a0a0a000000000
def roots_101 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffff0a0ff000000fffff0a0ff000000fffff0a0ff000000fffff0a0ff000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffcccff000000fffffcccff000000fffffcccff000000fffffcccff000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfefefefefafafafaecececec00000000fefefefefafafafaecececec00000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffafafffffafaffffa0a000000000fffffafafffffafaffffa0a000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfafafafafafafafaf0a0f0a000000000fafafafafafafafaf0a0f0a000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0fffff0f0fffff000ff000000fffff0f0fffff0f0fffff000ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffcecff000000fffffcecff000000fffffcecff000000fffffcecff000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfefefefefafafafafcecfcec00000000fefefefefafafafafcecfcec00000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffefefffffafaffffecec00000000fffffefefffffafaffffecec00000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeeeffffaaaaffffccccff000000ffffeeeeffffaaaaffffccccff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffafafffffafafffff0a0ff000000fffffafafffffafafffff0a0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcfcfffff0f0fffffcccff000000fffffcfcfffff0f0fffffcccff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffefefffffafafffffcecff000000fffffefefffffafafffffcecff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(8, 24), (12, 28), (12, 44), (16, 24), (16, 48), (20, 28), (20, 52), (32, 48), (36, 44), (36, 52), (40, 44), (40, 56)]
def r1sG : List Nat := [8, 12, 12, 16, 16, 20, 20, 32, 36, 36, 40, 40]
def r2sG : List Nat := [24, 28, 44, 24, 48, 28, 52, 48, 44, 52, 44, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22042379038744, 39668522162224]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80078c07366
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd4afbd2f766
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

def isoMv_101 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_101 : Lower dom_101 roots_101 goal_101 5 :=
  lower_iso isoMv_101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 36, 37)] (by decide +kernel) (by decide +kernel) low_60

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 32, 34)] (by decide +kernel) (by decide +kernel) low_60

theorem low_103 : Lower dom_103 roots_103 goal_103 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000cc000000cc, 32, 34)] (by decide +kernel) (by decide +kernel) low_101

namespace S_117
def pairsG : List (Nat × Nat) := [(1, 65), (4, 68), (5, 37), (5, 69), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (32, 48), (33, 37), (33, 49), (33, 97), (36, 37), (36, 52), (36, 100), (64, 65), (64, 68), (64, 80), (96, 97), (96, 100), (96, 112)]
def r1sG : List Nat := [1, 4, 5, 5, 16, 16, 17, 17, 20, 20, 21, 21, 32, 33, 33, 33, 36, 36, 36, 64, 64, 64, 96, 96, 96]
def r2sG : List Nat := [65, 68, 37, 69, 48, 80, 49, 81, 52, 84, 53, 85, 48, 37, 49, 97, 37, 52, 100, 65, 68, 80, 97, 100, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [39725767606565, 105643919028304, 70459549033793, 105643866669380, 105643868500048]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x90ac6d5a622582c34cf8318d0eaa03c8
  | 6, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc000000003000300030003000300030003000300000000cc00cc0000000000cc00cf30033003300330033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | 0, 1 => 0x33003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x873215731605321505432105
  | 6, 0, 0 => 0x732105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3f8007e3c3c4701ffffff0000007f801c3c3801d99bf80000
  | 0, 1 => 0x7ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3faaa5a343c4701557ffffff912ff825cbc3893d99bfc8aab
  | 0, 1 => 0x37554
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf508f0ace2b00bb0b71c3dee
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_101 roots_101 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 7 := by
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

theorem low_117 : Lower dom_117 roots_117 goal_117 7 := S_117.noCircuit

def isoMv_109 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

def isoMv_124 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 36, 37)] (by decide +kernel) (by decide +kernel) low_62

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 32, 34)] (by decide +kernel) (by decide +kernel) low_109

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 32, 34)] (by decide +kernel) (by decide +kernel) low_117

namespace S_123
def pairsG : List (Nat × Nat) := [(1, 65), (2, 34), (3, 35), (3, 67), (8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (11, 27), (11, 43), (11, 75), (16, 24), (16, 48), (16, 80), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (32, 34), (32, 48), (33, 35), (33, 49), (33, 97), (40, 42), (40, 56), (41, 43), (41, 57), (41, 105), (64, 65), (64, 80), (66, 67), (66, 82), (66, 98), (72, 73), (72, 88), (74, 75), (74, 90), (74, 106), (96, 97), (96, 98), (96, 112), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [1, 2, 3, 3, 8, 9, 9, 10, 10, 11, 11, 11, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 40, 40, 41, 41, 41, 64, 64, 66, 66, 66, 72, 72, 74, 74, 74, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [65, 34, 35, 67, 24, 25, 73, 26, 42, 27, 43, 75, 24, 48, 80, 25, 49, 81, 26, 50, 82, 27, 51, 83, 34, 48, 35, 49, 97, 42, 56, 43, 57, 105, 65, 80, 67, 82, 98, 73, 88, 75, 90, 106, 97, 98, 112, 105, 106, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [45161767901232, 81445653649488, 45162827883056]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00ffc000000000000fff000e3e0f80003fc00e7000fc0f8e0000e738e39b7fffc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe10ffd24941a45294afff2b0e3e0f80927fc12e70a5fc0f8e24a5e738e39b7fffe10924849
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(1, 65), (4, 68), (5, 37), (5, 69), (8, 24), (9, 25), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 24), (16, 48), (16, 80), (17, 25), (17, 49), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 48), (33, 37), (33, 49), (33, 97), (36, 37), (36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (41, 45), (41, 57), (41, 105), (64, 65), (64, 68), (64, 80), (72, 73), (72, 76), (72, 88), (96, 97), (96, 100), (96, 112), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [1, 4, 5, 5, 8, 9, 9, 12, 12, 12, 13, 13, 13, 16, 16, 16, 17, 17, 17, 20, 20, 20, 21, 21, 21, 32, 33, 33, 33, 36, 36, 36, 36, 40, 40, 41, 41, 41, 64, 64, 64, 72, 72, 72, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [65, 68, 37, 69, 24, 25, 73, 28, 44, 76, 29, 45, 77, 24, 48, 80, 25, 49, 81, 28, 52, 84, 29, 53, 85, 48, 37, 49, 97, 37, 44, 52, 100, 44, 56, 45, 57, 105, 65, 68, 80, 73, 76, 88, 97, 100, 112, 105, 108, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [39760261562661, 23146185633816, 36374299023408, 79221282317633, 114405734170948, 18730959253528]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 20
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc803353
  | 5, 0 => 0xbc6a19d3922185f878a917ca3e183a16
  | 6, 0 => 0xc42c8fdabdc46414bc330dddb56d26b2b39d8fa785f13fbb7df7bdbe7d9a8d127855601267216d8a5b719aa54861583d477a8ec4411262fe3661b1592e0220961fd7840e05c8751304958a0f03b98cbb
  | 7, 0 => 0xf0619e8fab927ca78b1f343282fe925773bf584e7225d74b5d899d49596020a75588ceb1159f1e9e
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888cccc8888cccc8888cccc888b0303030303030303030303030303030cccc0000cccc0000cccc0000cccc00033333333333333330000000000000000ccccc0c0ccccc0c0ccccc0c0000000033333333333333333333000033330000cc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222
  | 0, 1 => 0xcccccccc00000000cccccccc0000000000000000033003300330033ccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333000000003333333300000000cccccccccccccccccc00cc00cc00cc033333333333333333333333300000000
  | 0, 2 => 0xcccccccccccc0000cccccccccccc00000003333000033330000333300003333c0c0c0c0c0c0c0c0c0c0c0c0000000033330303333303033333030333330303000000000000000000000000cccccccc30303030303030303030303030303030000000000000000cccccccccccccccf3333030000000003333303000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x42c4102a8e2499507104ca3284045
  | 6, 0, 0 => 0x408a130194104ac46284127919450d4046550a10118a13026468a8a104990508244652ca9011a2a5942065c0a101190b28404639426791945301c466942c0119472a4c46
  | 6, 0, 1 => 0x524c0b11a2a0981662a4c0791947104c46
  | 7, 0, 0 => 0x142284c023822a284c065142603c8f751426011c0a28412233545098047514266008e052ca101190a284c0238147284c46
  | 8, 0, 0 => 0x145098046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe077fff1b40001e1f81f8e0000007ff8003ffc0000000000000780000003ffc001ffe000e38f800007fc000381dc71c6d
  | 0, 1 => 0x3f0007fffffc0001ffffe00ffc0ffffe07e380001e00000000000787fffe3bf03ffe000000ffff800007fc3fffffe000000
  | 0, 2 => 0xfc0ffffff8003fffffe001fff0000780000003fffe1fffe0710000007fffffffffe1e07e071000fffffffffc0001e0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6df2fffff3f5248be5f81f8e924522fff92c3ffe11124924bdb67fbedb6c3bfff59bfff6fbe38f90124ffc092783dc71c6d
  | 0, 1 => 0x3f0005b6dbec0000ae924004fd2ffffe97e39200be4900904db67fbffffefbf03ffe924904ffffd45b6ffefffffffb6db4f
  | 0, 2 => 0xfe4ffffffb6d1b6eb74001b4f4922f96c06c3adb749bffe4f100000012492c2db741a07e0710007bbb6db6d3601fee924904
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 6 => 19
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd7ca5fdac3e03a50959baac0869ca85c6b9208146b6a8dd46005453f44bcb20b3bdbc5ec3b42634e397ce6d22c07dfb327d1060b2516073021c645db20a538bb1a3d0cf5072cca8d00ea742b
  | 7, 0 => 0xfe062aa8f2c48082c3e03a509b78a8689041d7e27f48a6dc62c57de850560ced4962669d459f7b623979f2f7328aca9e3012a4f72b929a8119fc30e913fcf8380fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x3000000e101000020000300001d11010a100000020610100001000020000300002121015110012100d110049101
  | 7, 0 => 0x200000000000000300000000030000100000000000000100003000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 3 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 32, 34)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(1, 65), (2, 34), (3, 35), (3, 67), (4, 68), (5, 37), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (16, 80), (17, 25), (17, 49), (17, 81), (18, 26), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 34), (32, 48), (33, 35), (33, 37), (33, 49), (33, 97), (36, 37), (36, 38), (36, 44), (36, 52), (36, 100), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (41, 105), (64, 65), (64, 68), (64, 80), (66, 67), (66, 70), (66, 82), (66, 98), (72, 73), (72, 76), (72, 88), (74, 75), (74, 78), (74, 90), (74, 106), (96, 97), (96, 98), (96, 100), (96, 112), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 33, 33, 36, 36, 36, 36, 36, 40, 40, 40, 41, 41, 41, 41, 64, 64, 64, 66, 66, 66, 66, 72, 72, 72, 74, 74, 74, 74, 96, 96, 96, 96, 104, 104, 104, 104]
def r2sG : List Nat := [65, 34, 35, 67, 68, 37, 69, 38, 70, 39, 71, 24, 25, 73, 26, 42, 27, 43, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 48, 80, 25, 49, 81, 26, 50, 82, 27, 51, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 34, 48, 35, 37, 49, 97, 37, 38, 44, 52, 100, 42, 44, 56, 43, 45, 57, 105, 65, 68, 80, 67, 70, 82, 98, 73, 76, 88, 75, 78, 90, 106, 97, 98, 100, 112, 105, 106, 108, 120]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [39760259989797, 39647231219756, 45170424422960, 81411711517761, 45145647227429, 24249992228888, 81462900824144, 39682448630309, 39647231416364, 39900936487236, 39725399034149, 45179367862296, 39681456740404, 45179015534640, 20938572966936, 114449237284912, 39648088891941, 23146185633816, 36383914469925, 45180007752240, 20109644278808]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 48
  | 7 => 481
  | 8 => 411
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb5a8ce4f
  | 6, 0 => 0xfa2097edf436a0d3ef55f726e46532fbdf4548b4da4b9ce3da41faf1da3af9c1d71a0188d6d49a3ad2d34edfd12d4ba0cd9ba223c479fba7c08f8c71bd918b20b53f0a46a92f2fd7a67faa4ea04e41019ff95be18cf978fa8cdb9e1983b4255e7d5e85dd7b05df186fffcae06fbd506066816b7b660086be613ace955d1362615b50d77b52cf76e0527293184a2a617e4a219f0049c8916c3e49f4dd3701c3712a4bc482121e26e81192ac9d0f2052e30d5387380b470dea07fea5e107139289
  | 7, 0 => 0x264017842634f4c425dedf7425c807b925444ead2490f6362457c97323daaaca218f833b218f6678208cfc251fdd55ed1fb8a6361f6e3c5e1f4122561ed15e401e7f42f01e502afe1d5524821c9ac4421c1b4f211bf5e1041afada881a1e4ca7195c31c717f3691516f4d725166259e6166030cc15e1007b15b587c914415da41385109f12a578e81217d21811a83f7a10c2f5051099bed0106f59aa10042c160f5e0e0a0e9ae28d0e6baf640e150fb00b9faaee0b6c7e5f0b5e17050b37ca880970b1fc090bc3260863a52907b3f6a5076ca8b5074a0262067fba65053f4afa04c274a2045ad592030ddf90024bc4b0012a4f3300be199100b9ea4b002483ea
  | 7, 1 => 0x489aa3a848471d1647e3e39a471b7405458999a04588bb0045553f8843558a7e42f2e426428bfec1427d6d0041c9faa241c196ce417fc094417fa3d13f674cd43f66c3a93ea1ea353e43a00d3e14c40d3de670753cabcc2d3c2e3a943b5d85393adfe36939e24c3539ac2e7f396a42fd38a5bb7e389ff052389fd38f3852cac138087fa737c37a0f36c9134d36b7538a35a094a83524c51434f2d6df34dbcbf633ca805632988ce5328181fc3234815332039855318250eb316a0d302fa0901b2f6984fa2dae5fd62cc663a72bf013192bba257a2bba08b72ab129b72a994cca29e3487529d7981229413a2628c747de287b3a162856dfbd27de9f9a2686edaf
  | 7, 2 => 0x65fb578f65ccc7fc654be33f643aed9763a10d9563321ea6630f96c562e3217f62d1bbfe623591a861ecd3a161b2090b615fb1026150930960862b165f57bf115e2be11c5e0501665de5ef405cecb17c5cab04bd5ca274f65c5ebee25bbeda0e5b841a055b192a585adb568259913760596bc943593190ac58fc3f3e58a719bf5870c2c75844321257211ea655e5f96d5533c8e45525312453da5f2752b2bba452ab4345528f149e521ad36151f84f4f51f3d5ae5149e0dc4f6337d84ef1aff64eddeff44ed3e7264daf738d4d974eeb4d9065bf4d1d86654ce7ac624c83a5fa4c21b18f4b6ff3774afa8ee54adc668a4aa167104975bdff496638ed4913eded
  | 7, 3 => 0x86d2dcde86887306867f2035865b9478864f6fe98618141a85bd0555847892e48341444a8311747d82ff81df82f8a7a7822613d1817ed1328150ff1980a9088980945194809434d18038af2f7feaedc87ebd748f7eb5b3787e0913087d58310d7cdd35137c8111f27b2246947a513b9979bc33b47945febf79368b157900e4d178babb91775e60db7746b30e77265cda767e664a7664c19b7567283f74aa8db57352e4577318b350721be5d9704581566f4b27616e295eb96df680d76cf2899a6c6033e76bac40aa6b34f9f16b04a4196aeacc3e6aa1c1416a8fa54c6a58b33e6a4092026a28163869d90e1a6965fb5867cdcc3e6789532e670bb15e66366cee
  | 7, 4 => 0xa9ff5d3ea9e134e3a87a8c58a72a4aaaa6c46e54a620425ea5ecd2b1a5eb437ea5cb06cfa500c3e0a500a71da41daf15a32e70e9a2feb719a2d4b0bba1f7b27fa1c4a359a116f5d49eddb0b79e27bfa99e1e2fe69d1992669d12b76f9c1604569bdf00a19a552cae9a10188b99d39a8b99a3e2e9991dcefd991a769d98aa0e7c97fb1f5d975d6505974862259725890996c3850396bb734193f326a293917f09937c8dc692fcadb791c74ca4910866ae90fc68cc90faa97290e07a21903084ac901717e18f7116658f3b64ba8ef38f198da787ef8d8ed3618d5a4e2c8c1c911a89f98e3989d827e989b5f81089187f71881f9cfd87ef607b87afe7fa875bae16
  | 7, 5 => 0xcc88d239cb0a567aca8cb4aac94fc850c945605bc90df1b9c730266bc66424cbc639282cc5464492c50b2570c4e76da3c4d5dc71c4d19655c49fd20fc47e3942c47709d4c3c55828c3c53b65c18604b2c1609695c10ff2eac0659019bd67066dbd3adb21bd2f1e5dbcbb3ae6bcb499b3bc5c52a1bbc40b66bac357bebaa00935b8d0c4b4b89a4bd5b875425cb81963fab7d46b43b7abe818b75b6273b6ef3eafb633bef0b59f532bb48a66c7b430c5d5b33be837b30d6536b30c7f63b2df2d80b1f69d32b0e19e3dafba7b93af9c5338af7c2f46af24759caeb1f0d4ae399f34ae35aaadac65e7a8ac5bd2c7ac393ab1ab267fe8aafa63baaa994252aa0d1ace
  | 7, 6 => 0xe667405ce5d3c32de5abbc3ae5a6d24de5661d35e528b913e4d20265e4b88c32e3b08f7ce39b489ae3873068e22ab7c2e20f2807e140fea0dfc005fcde789783de50faa1de409382ddd7a408dd989cf2dd3d3700dc40dd8fdc185a64dbe64988db8828b0db85e04bdb3e52f8daa84752daa76026da656d29d9c529f5d969bdaed8233b4ed8034276d74b9fccd72631afd6655e09d62b2b33d61ff6bbd6159a45d5d00441d4f85338d4ed6f97d48e1c56d4396d42d40b140fd240b5b8d1859ce7d15ac8aad1465216d0497d0ad04278c0cf92f234cf007eb0ce6bcf8ace4ff5bace4da72fce46616dcde82ec6cdd8a037cdc1954ecd2dcdf1cd19a312cce6fea4
  | 7, 7 => 0xfff25297fee120e7fed42663fc5978d2fc01cb48fa979d7ffa3c768dfa00ed35f96bf46ef8718d19f7da1a09f7aedcd5f59fceb1f4a4a366f2bc6806f2a5904bf264f621f1f5de14f1ee5b8bf18f80e2ef189e53eea153a7ee4601d1edb1d2a7ed3063d2ec9982bdeb30eb46eaf44f31e9ceeac2e989b9d4e97db2a0e954da0ae75607c9
  | 8, 0 => 0x2629e4ba2603f20d25dedf7424582c8423d8dc0a22643afd20d44a151fbbfa2b1f6c42e51f598dcd1f1de2f31eb998df1e5362b41d29cf891c60800f1bff427b1b2c93f61a69146e1a19358c19adf713198c707318d249fc18c949bb1884162217f479d317beeb9216a9a7d61634e8be15ecdf7b152eeb8e14e4c638143b447a13e03d4013a622901398ef5013172ba7127e08431147512f10cf47f7105fae6e0f6354fd0f4b63b70e1b74d10dc9d7940d0d0f390cd5cba30b0609310b006cfe0ab35a530a7b81a90a6e173a090539cd04c06354039fa6b502b569a2018e46f801701e9d015fae67012c952501203cb500e40cbc0028e6e60027446100097612
  | 8, 1 => 0x4f23b3f54ef8d9b44ea4dd984c976bcf4beff0934b7de2204982a83a48c49ed047f169e847aa86504763d5124747e7a846a7880d460f732745c7f056454ab35b451c491b431145a441533fe14129e34b40cb005240bb73744005044c3f6bf1183ea9d6383e70b6583c44578e3b20111c3a9af68e39a40a0839a231d3394fb8b4392da8b638b59803379bce5137839df33758d8c136703f89360b263135ca05f6351f28e73517af4534f241283380ffa73314ca05330faf9232ffd8c2321af59830f8a7682ee480802eb4e17b2dba14ed2d5eedfb2d121e5d2cf9bc572c6d94d32c54b4db2c3f58a52b7606152adb030f2a23fcd82a134ad92977ee9b292cd5a0
  | 8, 2 => 0x7703944875ae762f75a3384474e40e3c7433b9e773f2d57473effae773d6544573c806ee7289c442726fb1a8712e11c77108e7e36ffb47d66f3bee466ecbe70b6def1a866dc9ac696d7021b16ccea5ed6b6945db6af68403698745fb6905f1de67fe436467c383356789331866ef426166ecf7c46633c4bb65a3f96a648b31c763457f7262fb68196256236e619d587e6145551e61437d3a5fe8db155faa0f485ec4e5225e46c38d5e10b92b5dd3a1255d220a4f5d16d8ca5cd9d4965c99a7b05b79572b5b5f44915b104e755b0a368f5abc8ed058afec955863acf8582b812f57b36da45648323b53e616ec52ffcd5b52f4ce4052307e334fd860234f3dc68f
  | 8, 3 => 0x9e5286c59d7dd3be9d74f3089d5b548d9c702a6a9af4a6149ac5a49b9a24df759a1ae87b98ef3f6a98a02c339832770f975d6505974b55c3973ed327971b78fa9625d4d493ef512a916cbbed913b183990ca03d59016997d8fd5b8278f7e85b78f7e68f48e158a828cb3aece8ca08ee28bd5dd3d8abc432d891d8b73890870db879fc4ff878f7c00874219ae873abcfc873a781285d3cf87848e7339846c584a84554d618379858d831979238108163e80bf2f29802e6610800a23d07f4e6f717e29734e7dc3de7e7dbe67387c9d6db97be06ce07b6994847b4f81ea7b0410d47a55ec897a2aab2279eed83c79eac4a4796de2c7781bbe8877a9b5ef7761408c
  | 8, 4 => 0xc2797b39c24a4dcbc1c7c6d9c15b53dbc01f313fbf45b7d7be91cc00be9151c1bd501a59bd29a123bceb6dddbcd86f7ebccc0212bca76cc7bb004d94ba7e2584ba6412eaba193071b9a197a3b917cd8fb8df7cc3b8df237ab8a6039ab7f3667ab7bcff6cb764c07bb7304f88b6e81122b6ad522db64ac61eb574d8fab4125d4eb3a73663b2fefee4b2eae545b270e6dfb1835a13b12b8a76b0ba412eafffac81afe6373aae9a4c6fae0840e0ac590283abb93d63aba938e9aba72f48a86d7689a7da70eca7451c10a7325707a6132c8fa5bb94fba53e5d47a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9f8dc5079f7083209e57715f
  | 8, 5 => 0xf0c136c1ef56e089eee682d4ee5c5056ec49cb77ec489f2bec02065cea7dd9e1e9c11186e956365ee955a311e8975068e7b46f4be7a23e5ee7489cb8e715d5c7e6c9add1e6b6c017e646e807e60659a2e5439b84e4fa4eb6e4ee52bee3db6be9e38914cee174a1bfe144e1cae08c5b21df7e4a35df333469deea97d0ded08536dd55e609dc63cb42dbfc84aadb9cc1d4db6181a4da67937ed9b0c9aad92f797bd90dbaecd8233b4ed8231e8bd7575791d64c5e49d60cd6cfd4029aa7d303e22ad289d360d134612bcf7e006acdfdc547cb29cfb9cb22ca65caa8a944ca5fb61aca0f6bfbc95ae30ec8056c20c78ef939c5abd254c5535e2bc4c3a943c2938dd3
  | 8, 6 => 0xfe2ccde8fe1aa226fe120a71fdaf2c18fd95197efbb7c077fba678c4fb615ed6fa61561cf9869c39f8213c27f7f40dc3f7e43a7df7705476f61bebd9f5fca222f5d284e5f589f083f4eb2b32f4a87c20f4a756a7f43ab31cf3efffe7f37db4a2f2d80fa1f1585dc2f0fd7c3c
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c45d8fa7c2f82f95b777c4cfad4d2290ac905a35aa83b7faa11191f4904481bd7be7163e6aa615616992b6f75c4f4d0e4f82f77d4d8b8bdc475dbbe83dd5d1c136c21e2330be63352a92cbe4227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc00000000000000000000ffff0000fffffffff0f0fffff0f0fffff0f0ffff0000ffffcccc00000000ffffcccc00000000ff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffffccccffffccccffffccccffffccccffffffffffff0000ffff0000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffff0000ffff0000ffffffffffffffffff00f000ff00f000ffffffff00000000ffffffff00000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffff00ff00ff00ff00
  | 0, 2 => 0xffffffffffffffffffff0000ffff00000000ffff0000ffffffffffffffff0000ffffffffffff000055555555555555555555555555555555ffffffffffff0000ffffffffff000000ffffaaaaffffaaaaffaaaaaaffaaaaaafffffffffffffffff0f00000f0f00000ffffffffffffffffffffffff00000000
  | 0, 3 => 0xffffffff00000000ffffffffffffffaaffffffaaff00ff00ff00ff00fffff0f0fffff0f0ff00f000ff00f000fffffff0fffffff0ff00ff00ff00ff00fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffff0f0fffff0f0fff0f0f0fff0f0f0
  | 0, 4 => 0xffff000000000000fffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffff0f0ffffffff00000000000000000000000000ff00ff00ff00ffffffaaaaffffaaaaffffaaaaffff0000
  | 0, 5 => 0xfffffafafffffafafffffafafffffafafcfcececfcfcececfcfcececfcfcececf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffff0000ff00ff00ff000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00005555000055550000555500005555fffff0f0ffff0000fffff0f0ffff0000ffffaaaaffffaaaaffffaaaa00000000
  | 0, 6 => 0xff00ff00ff000000ff00ff00ff000000fff0fff0fff0fff0ff00ff00ff00ff000000000000000000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffaaaaffffffff00000000fffff0f0fffff0f0fffff0f000000000ffffffff0000000000000000ffffffff
  | 0, 7 => 0xccccccccffffffffccccccccffffffffff00f000ff00f000ff00f000ff00f000aaaaaaaaaaaaaaaaaaaaaaaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffff00ff00ffffffffff00ff00fffffffffffffffff0f0f0f0f0f0f0f000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f00000000000000000
  | 0, 8 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff000000000000000000000000ff0fff0fff00ff00ff0fff0fff00ff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaaccccccccffffccccccccccccffffccccffffffffffff0000ffffffff00000000ffff0f0fffff0f0fffff0f0fffff0f0fccccccccccccccccccccccccffffffff
  | 0, 9 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f000000000000f0f00000f0f00000f0f00000f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 10 => 0xf0f00000f0f0000ffff0000fffffffffafafffffafa0000000000000000afafaaaaafafaaaaafafaaaaafafaaaafcfcccccfcfcccccfcfcccccfcfcccccfffffafafffffafaffffaaaaffffaaaafffff0f0fffff0f0ffff0000ffff000000003333000033330000333300003333ffff000000000000ffff000000000000
  | 0, 11 => 0xfcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccffffccccffffccccf000f000ff00ff00f000f000ff00ff00fffff0f0fffff0f00000000000000000ffff0000ffff0000ff000000ff000000ccccccccddddddddccccccccddddddddffffffaaff00ff00ffffffaaff00ff00ffffffffffffffffffff000000000000
  | 0, 12 => 0xffff000000000000ffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ffffff00ff00ff00ffff00ff00f000ff00f000ff00f000ff00f0000000000f0f0f0f00000000fffffffffafafafafafafafaaaaaaaaaaaaaaaaa000000000000ffff00000000fffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 13 => 0xfffffafafffffafaaaaaaaaaaaaaaaaa0000000000ff00ff00ff00ff00ff00ffffffffffff00ff00ff00ff00ff00ff00ccccccccccffccffccccccccccffccfffffffffffffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0f000f000f000f000ffffccccccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff
  | 0, 14 => 0xf000f000f000f00ff00ff00ff00ffaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffff00ff00ffffff00ff00ff00ffff0000ffff0000ffff0000ff000000f0f00000f0f00000f0f00000f0f0000000000f0f0f0f0f0f00000f0f0f0f0f0f
  | 0, 15 => 0xccccccccfcfcfcfcccccccccfcfcfcfcffaaffaa00000000ffaaffaa00000000fffffffff0f0f0f0ffffffff00000000ffffffff00000000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 1, 0 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f000000000000000000000ffffffffffffffff0000ffff00000000000000000000ffffccccffffccccffccccccffccccccff0fff0fff0fff0fff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00ffffccccffffffffffffccccffffffff
  | 1, 1 => 0xaaaaaaaaffffaaaaaaaaaaaaffffaaaaff00ff00ffffffffff00ff00ff00ff0000000f0f00000f0f0f0f0f0f0f0f0f0fffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaa0000000000000000000000000f0f0f0f000000000f0f0f0ffffffafafffffafaf0f0f0f0f0f0f0f0ffffffff00000000ff00ff0000000000
  | 1, 2 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffffffffffffffffffffffff00ff00cccccccccfcfcfcfcccccccccfcfcfcffffffcfcfffffcfcffffccccffffccccfffffcfc00000000fffffcfc00000000
  | 1, 3 => 0xffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffeeeeffffeeeeccccccccccccccccccccccccffffffffccccccccccccccccffffccccffffccccccccccccccccccccfcfcfcfcfcfcfcfcfcccfcccfcccfcccfffffffffffff0f0fffffffffffff0f0fffff0f000000000fffff0f00000000055555555555555555050505050505050
  | 1, 4 => 0xfffffcfcfffffcfccccccccccccccccc55555555555555555555555500000000050555550505555505055555050555550000ffff0000ffff000000000000000000005555555555550000555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaa00000000ffffaaaa00000000fafafafafafafafafafafafafafafafa
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffff00ff00ff0000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffffff0f0fffff0f0ccccccccccccffffccccccccccccfffffafafafafafafafafaaafaaafaaafaaaf0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 6 => 0xffff0000ffffffff00000000ffffffff00003333000000000000333300000000f0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaaf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 1, 7 => 0xf0f0f0f000000000f0f0f0f00000000000f000f000f000f000f000f000f000f00000000555555550000000055555555ffffff00ffffff00ffffff00ffffff00ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaa0000ffff000000000000ffff00000000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 8 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff00000000000000000f0f0f0f0f0f0f0f0ffffffaaffffffaaffffffaaffffffaa0000000000000000ffffffff00000000ffffeeeeffffeeeeffffeeeeffffeeeeaaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 9 => 0xfff0fff000000000fff0fff000000000fafafafa00000000fafafafa000000000f0f0f0f0f0f0f0f0000000000000000ffffffff00000000f0f0f0f000000000ffffffffffffffffffaaffaaffaaffaafffffffffffffffffffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff005050505050505050505050505050505
  | 1, 10 => 0xffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffffffffffffffffffffffffaaaaaaaaff00ff00ffffffffff00ff00ffffffff00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000
  | 1, 11 => 0xfffafffafffafffafffafffafffafffaffffffffffffffffffffccccffffccccfffffcfcfffffcfcfffffcfcfffffcfcffffffffffffffffffffffffffff0000ffffffffffffccccffffffffffffccccfff0fff0ff00ff00fff0fff0ff00ff00fffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030201005
  | 6, 0, 0 => 0x10090e0207066000a0d0c1c060160a0f1a08071b017000a0d090c08066001a02190601006000a0c180806016001715030207016000a02070601166000a0409020600600150302071400600130f080701006000a0c120807066000a0d08110601600100f0e0207016000a0d0c0b06016000a09080706056
  | 6, 0, 1 => 0xa280c0207066000a090c0806236000a0d0c1d06016000302070127006000a0d080601056000a02260601006002502070601006000a0c08060124600150302012300600220d0c0206016000a0d0c0601216000a0d200206006000d0c0806011f6000a090c1e07066000a0f090c08076000a0c1d0706016
  | 6, 0, 2 => 0xa0d0f0c0801600100d0e02060160032090c0207066000a310c0206016001a02070601306000a2f1a022e006000a040f020100600031a022d01006000a090c0706216000a0d0c0806146000a0f2c0701006000a1a0206012b600090c0807061f6000a0c0807062a6001503080701006002903020701006
  | 7, 0, 0 => 0xa0c1a070601217001a073f01391f007000a1a3e06012400700170a1a022d06017000a1a022d063d007000a0d1a0b0601007001a023c07061f00700153b0f020701007000a1a3a060139387000a1a37060123007000a0d1a36060100700170a0d1a080601700170a0935020706700000a090c080706600170a1a020601247000a0206233433007
  | 7, 0, 1 => 0x1a020706481f00700471a0206011f007000a1a3e070614007000a0f1a023a0138700101a022d0601467000a4102060124007000a091a062339007000a1a45070601007000a031a02012300700170a441a0207067000a1a12080706007000a0601233934007001a020743011f00700421a02060123007000a411a080601007000a1a02074001007
  | 7, 0, 2 => 0x150a02070151007004f091a024e06007000a0f091a0223007001550080706010070002070614341f007004f024e060134007000a0f02012334007000a0f1a36070100700170a0f1a0807017000a1a4d070601007000a4c07060134007000a0d1a02063d007001a020614231f007000a1a0206014b00700170a020601344a7001a024906011f007
  | 7, 0, 3 => 0xa0d1a02060156700170a091a0206237000a1a07060121007000a1a02073f14007000a1a083c07060070002070634331f007000a1a0206552300700170a02060123347000a0d1a02062a007000a0d090c0206007000a1a07063d39007001a025407011f00700100d1a020601467000a0d0c080206017000a535202070600700171a02073f011f7
  | 7, 0, 4 => 0xa0d0c0206015c7000a0c085b0706017001a060123391f00700170a09020706347000a1a0706392a007000a090c070639007000d091a02061f007000a1a02075a0100700101a070601394670a0f1a02071b01008000a59091a0706007001a370706011f007000a1a58020601237000d020601341f007000a0207060157007000a1a02071451007
  | 7, 0, 5 => 0x1a0207060161007000a0d0e02060100700100f1a02070146700150a0f020714007000a2f1a026006007000a1a08061423007000a091a02075f00700091a0706391f00700031a0207011f007000a02075f01340070007060139341f007000a2909020706007000a0d1a023f0100700170a5e1a0207017000a471a080601007001a075d06011f007
  | 7, 0, 6 => 0xa1a65070601007000a1a0854070100700170a1a3e0706017000a0d1a061439007000d0c0206011f007000a1a07060164007000a1a073f0139007000a1a0206144a007000a0807061434007000a0d0c080706017000f1a0201231f007000a1a08070601057001a0207060163007000a0f1a02072a007000a0f090c0207007000a0d1a020662007
  | 7, 0, 7 => 0xa1a6b6a0601007001702070601341f7000a091a020624007000a0d08060134007000a020601342400700150a6902070100700680207060167007000a080706343300700150a0d0f020100700171a020601231f7000a1a07066239007000a1a66060123007000f091a02071f00700170a1a0207062a700170a090c0207067000f020701341f007
  | 7, 0, 8 => 0xa091a022d06007000a0f0e020701007000a441a020623007000a1a0706016e007000a691a02071400700150a0f070139007001a58020706011f7000a022d06013400700170a0d1a6606017000a1a4d060124007000a0d0f1a0214007000a0d1a6d06010070017091a0207061f7000a0d091a0806007000a1a02076c01007000a1a18080601007
  | 7, 0, 9 => 0xa0f1a080123007000a731a070601007000a7208070601007000d027106011f007000a1a2c070601007000a0f1a07143900700170a0d1a020614700170a1a020701517000a1a02060170007000a031a080701007000a0d1a1c0601007000a1a0206233300700170a1a02073f017001a02075f011f007000a0f1a020762007000a0d1a02066f007
  | 7, 0, 10 => 0xa0f0807013400700170a1a070614397001a023f01231f007000a411a020614007000a0d0c080601007000a041a020601007000a1a1d07060100700100a090c0207067000a0d1a3e0614007000a0c02060124007000a1a07060177007001a080706141f007004f1a084e060100700170a761a0207067000a1a02750123007000a0d1a020674007
  | 7, 0, 11 => 0x91a02073f1f007000d1a0806011f007000a091a1e0706007001a020601241f0070002073f01341f00700170a0f1a6607017000a1a070614210070017150a0f0207017000a1a07067439007000a0d52020601007000a0f1a6d0701007000a091a023a06387000a0d1a4d060100700170a1a080601237000a0f091a0807007000a023a060134387
  | 7, 0, 12 => 0xa5207060139007000a1a58080706017001a022d06011f007000a090206233400700170a0f1a0207147000a7a5b070601007000a791a070614007000a531a02070600700170a0d1a0601397000a091a360706007000a1a0878060100700170a091a0807067000a360706013400700170a1a0206014a700170a08070601347001a660706011f007
  | 7, 0, 13 => 0xa591a070601007000a0d02060105007003b1a7e07060100700170a0d0f1a02017007d0d1a020601007001a020706331f007000a1a02063d23007000a0d08710601007000a411a060139007000a027106012400700441a0207061f007000a0c1a080706147000a0d1a0601210070015500207061400700101a7c020706017001a020706017b467
  | 7, 0, 14 => 0xa1a0206232a007000a090c020623007000a0f411a020100700801a0207011f00700101a02060123467001a02077f011f007001a023a06011f387000a1a3e060123007000f1a0807011f007000a0d0c1a0806017000a0207063d3400700220d1a02060100700170a691a0207017000a0f5202070100700020601344a1f0070015100f020701007
  | 7, 0, 15 => 0x10091a020706467000a090c080207067001a360706011f007000a0f1a070121007000a020706342a007000a0d1a06016400700171a080706011f70010020706013446700031a02074e01007000a1a83080701007000a1a08060124007000a471a020614007000a1a82060123007000a1a8106012300700170a0f1a0701397007d1a07060139007
  | 7, 1, 0 => 0xa091a0289060070009020706341f00700170a1a070601217003b1a8807060100700100e1a020706017007d0f1a020701007000a091a020706567001a028706011f007000a1a082d060100700170a861a020601700091a0206231f00700170a411a0206017000a1a02070601857000a0c0206012384700170a0d1a3e060170002060123341f007
  | 7, 1, 1 => 0xa080601344a007000a1a02060124007001a8e0706011f007000a1a0206018d007000a02073f013400700170a791a070601700131a08070601007000a0f0c1a08070170a0f1a08074e0100800150a0d090206007000a1a02012351007000a1a023f0123007000a8c1a0207068b7001a024e06018a007000a441a080706007000a1a02540714007
  | 7, 1, 2 => 0x1a3e0706011f007001a08073f011f007000a090e02070600700900f1a020701007001a0207068f1f007000a1a06142339007000a020706623400700150a03020701007000a0c0207062a0070017155002070601700170a0d350206017001a0207063d1f00700000a0d0c0806016000a091a02073f007000a1a37070614007000a0d02061434007
  | 7, 1, 3 => 0xa0f1a021423007000a1a6d060123007000a091a08062300700931a88070601007000a1a08071106017000a0806012334007000a1a02079201007001a810706011f007000a0d1a1d0601007001a0207062a1f00700090c0207061f007000a031a020714007000a915202070100700170a1a023c07067000a070614393400700150a0f020123007
  | 7, 1, 4 => 0xa091a6d070600700170a66070601347000a0f02071434007000a6d07060134007000a1a0207069800700170a471a0206017001a020706971f007000a0d0c020614007000a0908070634007001a0207060196957000c020706011f847000a0d1a02069400700170a1a660601237004f1a024e0614007000a0f085b070100700150a0f090207007
  | 7, 1, 5 => 0xa691a02012300700170a02070614347000a1a45060123007000a090c080706017000a1a029c0123007000a1a02067423007000d1a0206141f007000f0207011f67007001a020701511f007000a1a089b0701007000a281a020706007009a991a02060100700170a091a6607067000a801a020701007004f991a02060100700170a1a020614237
  | 7, 1, 6 => 0xa2a11a020706007000a1a0807062a007000a090c080706007001a070614391f007004f1a4e06013900700170a02070634337000a0f1a012339007000a0207067434007000a1a58020706147000a091a022e070070a291a02a00601008000a1a02079f0600700170a1a025407017001a020706621f007000a091a02079e007001a02079d011f007
  | 7, 1, 7 => 0xa1a020706a6007001a0206014a1f0070008070601341f007000a095202070600700170a1a060123397000a1a020706a500700170a0d091a0206700150f0207011f007000a0d0271061400700170a1a370706017000a0807060134a47000a0f0207012700700170a0d020601347001a080601231f007000a0d0c060139007000a1a020706a3007
  | 7, 1, 8 => 0x170a091a0706397000a1a08a9070600700170a031a0207017000a09411a020600700171a660706011f700170a07060139347000f1a0207141f007000a1a06012321007001a6d0706011f007004f0f1a024e01007000a4102060134007000a0d1a025f01007000d1a0601391f007000a1a02a80601007000a0d1a02a70100700091a0807061f007
  | 7, 1, 9 => 0xa1a0207062a007000a1a075f013900700171a020706141f700174f1a024e06017000a091a07062100700170a0f1a0201237000a0d1a080614007000aab1a0206015c7000a791a060123007000a1a0807015100700001503020701006000a1a02061424007000a1a08073f01007000a0706012134007000a1a0207aa01007000a0d0f0c0201007
  | 7, 1, 10 => 0xa1a020706af00700170a0f091a02077000aae1a070601007007d091a02070600700691a0207011f007001a02079c011f007001a020706741f00700170a0f020701347000a1a022d0614007000a0c1a080601237007d0207060134007000a1a070601ad007000d0f1a02011f00700170a0d0c0206017000a1a020601ac38700155002060123007
  | 7, 1, 11 => 0x10031a020701007000a0207060105847000a1a020706b30070052020706011f00700b2a11a02070600700150a0f080701007000f1a0701391f007000a0d02110601007000a311a020601007000a090c1a080706700170d1a0206011f7000a290f020701007000a0d0c3e0601007000a0c08070601347001a02b10601b0007000a0902070605007
  | 7, 1, 12 => 0xa1a08071b06017000a1a2d06013900700150a0f370701007000a1a020648230070032091a020706007000a911a02070100700171a070601391f7000a0f1a08071400700411a0206011f007000d1a3e06011f007000a1a06013924007000a1a0806014a007000a020614344a007000a1a020701b6007001a02070601b5007000a1a08b40601007
  | 7, 1, 13 => 0xd1a023f011f007000a0f1a022d0100700500207060127007000a691a08070100700170f1a0207011f700791a0706011f007000aae1a580706017000a0d0f1a0801007001a02070601b7007000a0f1a020124007000a0206142334007000a090c0207068b700100a0d0c0206017001a070601211f007001a02073f141f00700170a0d027106017
  | 7, 1, 14 => 0xc1a080706011f7
  | 8, 0, 0 => 0xa21a020706011f0080a02a00706013400800170a1a0207061470a1a02880706010080a1a02a00601230083b1a020706011f00800170a1a660706017000a0f1a020714007000a1a6d0706010070aab0d1a0206010080a1a02b80706010080a1a0207060196008000a0d1a0601390070a1a50020706140080a1a0706012339008000a091a080706007
  | 8, 0, 1 => 0x17100a1a0207060180a1a02a00706bb008100a1a0207063d0080a1aba020601230080a1a08020706140080a0d0c020706010080a1a0207060105008000a691a020701007000a1a02079c01007b20a091a0207060080a1a0807710601008000a0d0f1a02010070a0f1a020701230080a091a02a007060080a0207060134b9008100a0f1a020701008
  | 8, 0, 2 => 0xa091aba0207060080d1a020706011f0080a091a020706003880a1a02070601bd0080a09a11a0207060080aba0207060134008000a52020706010070a091a02076006008000a0f1a0701390070a02070601340038800170a0d1a02060170abc1a08070601008170a1a020706012380a0d091a0206010080a1a020706018a0081a02074e06011f008
  | 8, 0, 3 => 0xa1a0706bb0139008170ac21a020706018000a1a07060121007150a1a020601230080ac10f1a0207010083b0a1a0807060100800170a1a070601397000a411a0206010070a1a020706c0010080a091a070601390080a1a02070601bf0080a0d1a08020601008000a0d1a3e06010070a1a02070601be008001a080706011f0070a0d1a0206bb01008
  | 8, 0, 4 => 0x1550020706010074f0a1a020706140080a0d1a020601005c800170a0f1a0207017000a791a070601007007d1a020706010070a1a085b070601008150a091a020706008170a1a500207060180a0f091a0207010080ac31a020706010080a8c1a02070601008420a1a02070601008150a0207060134008a20a1a080706010081a02a00706011f008
  | 8, 0, 5 => 0xa0d1a08070601008170a1a020601230080a1a02070601240081aba020706011f0080a1a02070601ac0081a020706011f00388170a1a0207c4060180a0f1a08020701008170a091a0207060180a1a020706141f0084f0a1a024e0601008170a1a35020706018000a0c1a0807060170a0f1a0207bb010080a1a08074e06010080a1a0207061434008
  | 8, 0, 6 => 0xa1a02c60706010080a1a58020706010080a0d1a0206011f0080a1a020706017b008170a091a020706008c50a1a020706010080a091a0207062a0080a1a3602070601008170a1a08020706018170a02070601340089a0a0d1a0206010084f0a0d1a020601008930a1a080706010080a2f091a020706008000a1a023c07060071a020706011f67008
  | 8, 0, 7 => 0xa1ac902070614008930a1a020706010080a1a02070601c80080a02070601344a0080a1a023a0706140080a1a070601391f008000a1a02061423007151a020706011f0080a1a08a00706010080a0c1a02070614008000a1a024906010070a1a0207060127008000a1a020706480070a1a02c7070601008000a471a0206010074f0a1a07060139008
  | 8, 0, 8 => 0xa0d020601340070a0d1ac9020601008174f0a1a020706018100a091a0207060080a020706012334008100a02070601340080a0f1a0207011f0080a0d1a023a0601008000a02070634330070a1aba080706010080a0d0c1a020601008000a1a02540701007100a1a020601230084f0a0f1a020701008ca0a1a02070601008000a0207061434007
  | 8, 0, 9 => 0xa0d1a0206010046800421a020706010070a1a3a070601390080a1a0207cc06010080a1acb08070601008170a1a020706011f8000a1a060123390070a1a0207710614008b20a1a02070601008170a1a020706013480a0c1a07060139008000a0d091a0206007171a020706011f0080a091a020706230080a1a02070601b90080a441a02070601008
  | 8, 0, 10 => 0x1a020706141f007004f1a024e06010070a1a0706013900468000a0f1a0201230070a1a50020601230080a0f0c1a0207010080a1a0206012300cd80aa11a02070601008000a091a0706390070abc1a02070614008150a1a080706010080a1a02a03a0601008000a031a0207010071a020706011f00958000a07060139340070a291a02070601008
  | 8, 0, 11 => 0xd10a1a0207060100800170a1a0206012370a1acb02070601008000a0f091a02070070a091a020601230083b0a1a02070614008150a1a37070601008170a0c1a0207060180a1a02060123d0008000a0f020701340070a0f1ac90207010084f101a02070601008000a0d0c0206010070a1acf020706010080a0f1a023a07010080a1a02ce070601008
  | 8, 0, 12 => 0xa1a020711060100800170a091a02070670a1a08020601230080a1a02073f011f0080a1a02070601d300800170a02070601347170a1ac90207060180a1a0206bb01230080a0f1a02070100468000d1a0206011f0070a090207060134008d20a1a020706010081a02070601231f008170a1a023a07060183b0abc1a070601008101a020706011f008
  | 8, 0, 13 => 0x153b1a02070601008d50a1a02070601008a20a0d1a0206010080a1a02060123008480a1a6d020706010080a091a080207060080a1a02074e0614008000a1a02075f01007001a070601391f0070a0802070601340080a091a020706bb0080a0d1a020601240080a020706bb01340083b0a0d1a020601008000a1a580207060171ad4020706011f008
  | 8, 0, 14 => 0x100a1a08070601008170abc1a020706018a20a1a07060139008000f1a0207011f0070a0d1a024e06010080a1a02070601d60081a50020706011f0080a1a020706012a0080a090c02070601008100a0c1a020706018000a1a080706140070a991a02070601008170a1a020771060180a0d1a020706140080a2f1a02070601008000a0d02710601007
  | 8, 0, 15 => 0xa20a0f1a0207010081a020706011fb0008100a1a020706014680a1a02060123340080a020706013400a480a1a074e060139008d80a1a020706010084f0a1a0206012300800171a020706011f7000a0d1a080601007091a020706011f0080a1a0807060123008000a1a020601240070a1a08070601210083b0a0f1a020701008d70a1a02070601008
  | 8, 1, 0 => 0xa0f1a02074e010081a02b10706011f00817a20a1a0207060180a02070601341f0080a0d1a02a00601008000a441a0207060070ad91a020706010084f0a091a0207060081a08020706011f0080a0d1a070601390080a1a020601231f008173b0a1a0207060184f0a02070601340080a1a02a04e06010081a020706bb011f008000a1a022d0601007
  | 8, 1, 1 => 0x681a020706011f0080a0d1a020601003880a0c1a020601230080a1ad4020706010080a1a7c02070601008000a1a023a0601387170a1a02074e06018000a0f1a0807010070a1aa0070601390080a1a50080706010080a0d0f1a020701008000a020601344a0070a1aba02a007060080a1a02070601210081a020706011f008480a091a0207061f008
  | 8, 1, 2 => 0xa1ac9020601230080a1a023a070674008000a1a36070601007150a1a0207061400800170a1a0807060170a0c1a080207060180a0c02070601340080aab1a020706010083b0a1aba0706010080a091a080706010080a1a023a060123008170a0d1a0207060180a1ada020706010080a1a6b08070601008001a02073f011f0070a0d1aba020601008
  | 8, 1, 3 => 0xa091ac90207060080a1a02060123004681a02070601341f008db0a0f1a0207010080ac902070601340080a091a023a07060080a0d1a3e0706010084f1a020706011f008a2101a020706010080a1a07060139003880a023a07060134008000a091a0206230070a0f1a02a007010080ac21a020706010080a090c1a020706008000a0206012334007
  | 8, 1, 4 => 0xa2f0d1a0206010080a0e1a02070601008150a1a070601390081a02070601961f0080add0f1a0207010080a0f1aba0207010080a1a6b020706010080a091a020706004680a0f1a020701003880a1a02071b06010080a0207060134004680a1a02060123bf008170a1a02a00706018150a0d1a020601008dc0a1a02070601008000a0902070634007
  | 8, 1, 5 => 0x4f0a1a08070601008150a0f1a0207010080ac3091a0207060081a023a0706011f0080a8c091a0207060080a1a02b1070601008170a0d1a020601008001a020601231f007000a1a81070601007000a1a0207062a007000a090c0207060070c1a020706011f00800101a020706014670a0d991a020601008170a1aba0207060180abc1a02060123008
  | 8, 1, 6 => 0xa681a020706010081a020706011f00468a20a1a020601230080a471a0207060100817150a1a020706018100a1a022d06010083b0a0207060134008170a1a070601390080a1a080706011f0080a7a1a0807060100800091a0207061f0070a1a0807060134008000a0c020706018473b0a1a020601230080002070601341f0071ac9020706011f008
  | 8, 1, 7 => 0x170a0f1a0207010081a02077106011f008000a1a02070662007a20a091a0207060081a020706c0011f0080ad90d1a020601008a20a0207060134008000a0d1a0206140070a1a0207061423008000a1a020701510070a1adf02070601008000a1a02073f01007100a1a020706140080a1a02490706010083b0a091a0207060080ade0f1a020701008
  | 8, 1, 8 => 0xa1a080601230070a091a02074e06008bc1a020706011f0080a0c1a080706010080a0d1a020601230080a7a1a020706010080a02074e0601340080a091a020706008b8000a1a070614390070a1a08880706010087d0a1a02070601008100a0d1a0206010080a1a08076a06010089a0a1a020706010080a1a7e020706010080a1a023c070601008
  | 8, 1, 9 => 0xa1a0206014a007100a1a070601390080a0d091a020706008000a08070601340070a1ac9080706010080a0d02070601340080a521a0207060100815101a020706010080a1a083a07060100800150a0f020701007150a5002070601008
  | 9, 0, 0 => 0xa1a02a0070601008000a1a080706010070a0d1a020706010080a1a02074e0601008a20a1a020706010083b0a1a02070601008001a020706011f0070abc1a020706010080a1a02077106010080a1a0207060100468000a091a020706007000a02070601340070a1ac9020706010080a1a023a070601008000a1a020601230070a0c1a02070601008
  | 9, 0, 1 => 0xa1a02070601008480a1a08020706010080a1a020706bb0100800170a1a0207060170a091a02070601008000a0f1a0207010070a1a5002070601008000a1a07060139007000a0d1a0206010070a1a0207060123008100a1a02070601008000a1a02070614007170a1a02070601008150a1a020706010080a1aba020706010080a1a0207060100388
  | 9, 0, 2 => 0xa1a020706011f0080a1a02070601340084f0a1a02070601008
  | 10, 0, 0 => 0xa1a02070601007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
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
  | 0, 0 => 0x7c0fff000fff00fe001e3c00001f81f81f81f1e3800000ffffc000003fffffff80000003e07fffff80000000000000000000000000000001e1fc07f000000001ffffe00000000f00f38e38e38e39b36fffffe000000000000000000
  | 0, 1 => 0xf1e00000fffffffc0f8f1dfe00000001fffffe000000000000001f03ffffffffc03f87ffffe00007fffff80000000fffffc0000000000fff00001fe0007fffe0000000000000000000f00f3ffffff8e39b36fffffffc000000007ffff800
  | 0, 2 => 0x3fffffffffffffffffe000007fffe000001fffffffffc000ffffffffffc00000007ffffe1fe18e38e38e38c992ff0003ffff000000000000000000078079c71c71c71cd9b7fffff00003ffc00000000007fffffffff80000000000000
  | 0, 3 => 0xfffc0000ffffffffffffffe1fc07f000000001ffffe0000000000000000003ffc0000787f01fc000000007ffff800fffffc07c0000000000000000000000001fffffe0000000003fff01f00003ffc003fc0780000003e07ff8007ff807f0
  | 0, 4 => 0xfffc0000000000fffffffffffffff07fffe000001fe03c03fff00000000003ffffffffffffffc1f8000000007f80ffffffff83f000fff000ff01ffe0007fffe000000000000000000001ffffffffc00003ff800001e01e7fffff80000000
  | 0, 5 => 0x3c7fcfffffffffe6ffa01e3c00001ffff81ff1f1fb80000001f0000000000000007f8001fc0000000000000000000003f83f000fff000ff01ffffff87f8600000038e326480000001f03fffffc0000000000001e01e00000000000000
  | 0, 6 => 0xf00003f80000000000000001e1fc07f000000001ffffe0000000000003fffffc00000007fffffffff8000007fffffff000003c03c000000e38e6cdbfe0007fffe000000000000000000001f0000000000000007f800000007fffffffffffff
  | 0, 7 => 0xfffc0000fffffffffffffe0000000000000001ffe0000000000f00f00000000000000000001e01e7fff1c71c7366dfffe03ffff000000fffff001fffff80f81ffe001ffe01fc03c07f01ffffffffc00003ff800000000000000000000000
  | 0, 8 => 0x7c0fff000fff00fe1fe0000000000000000000003fff80fe0fc000003ffffc00000001e01e71c71c71c7366d00f1e00000fffffffc0f8f1dfe0007fffe00000000000003ffffffe0fffffffc003fc078078f000007fffffffffffff
  | 0, 9 => 0xff0003fffffff000fff00fe00000000f8000000000000003ffffffe0fc000003ffffc07fffffffc000000007ffff800fffffff83f000000000000000000000f80000001ffe01fc00000001f03ffc003ffc03f8000001e01e71c71c71c7366d
  | 0, 10 => 0xffffffffff000000fffffffe00000000000000000000000000000f00f38e3fff8e39b368078f000007fffe07e07c78e000003c03cffffffe38e6cda0000000001fffffe00000003fc387ffffc0000000fc1c38800000000000000000000000
  | 0, 11 => 0xf1e00000fc0fc0fc0f8f1c01e3c00001fffffff81f1e3803f8000000000003ffffc0000000000000000000000000000000000000000000000000001fff80001f8ff8ff8ff3e7bc3f80fe0f0000003ffffc007ffffe000000000000000000
  | 0, 12 => 0xffffff00000000000007f000000001ffffe003c3ffffe000000003fffffff80000003e07fffff800007f000fffc0000fffffffffffffe0000078079c71c71c71cd9b403fff00003fffffffffffff80000000007ff80071c00660
  | 0, 13 => 0x3c03ce38e38e38e6cda0003f80ffffffffe00001ffffff80fe000000003ffffc000078fe00007ffffffe07c7ffffffffffc0fff000ffffffe00000000000000001ffe0000003c7800003f03f03f03e3c7007ffe00007fffffffffffff
  | 0, 14 => 0xf01fc07ffffffff00000ffe0000078079ffffffc71cd9b403c7800003f03ffff03e3c7000000000071c00071c00660fffe03f800000000fffff0000000000000000000000000000000000003ffc00000000007ffffffc1f8007ff8007f80f
  | 0, 15 => 0xf1e00000ffffc0ffff8ffde00007f07800000000000003fc000ffffc00000000000007f80000000000000000000000000000000fffffffffffffffffffff001ffffffffffe003c3f80fe000000003ffffc0000000003e00000007ff80000
  | 1, 0 => 0x7c0fffffffff00fe00000000f81ffffffffe01fc000000ffffffffffffffffff80000000000000000000000000f1e00000fc0fc0fc0f8f1dfffffff000000001ffffe003c3f80fe000000003ffffc00007ffe00007fffffffffffff
  | 1, 1 => 0x3c03cffffffe38e6cdbe1fffff000000001ffffe003ffffffe0fc003ffc003fc07ffffffe01e7ffffff1c7366d00000000000000000000000001fff80000001ffe001fe03c0000001f03ffc003ffc03f87f8001fc0000000000000000
  | 1, 2 => 0x3c03cfffe38fffe6ffbfffff80001fffffffffffffc03fff000000000000000000000000000071c71c71c00660ffffffffff000000fffff00001fff80001f81ffff81ffe3c03c7800003fffffff03e3c700000003e000000000000000
  | 1, 3 => 0xfff000e3800cc001e3c00001f81f81f81f1e3803fff00003f03f03f03e3c70078f000007e07e07e07c78e00f1e00000fc0fc0ffff8f1dfe0007ffffffffffffe01fc00000001f0000000000000007ffffe03e00e38000e380190
  | 1, 4 => 0xf1e00000fc0fc0fc0f8f1dfffff87f8600000000000003fffff0ff0c00071c71c64c97ffffe000000000000000000fffffc3fc31c71c71c719325fe0007ffffc71c71c71cd9b400000f00f00000000000000000001e3fe7fff1c7fff37fd
  | 1, 5 => 0x3c03cfffffffffffffffffffff000000001ffffe0003c00001ffffffffc0000000000001fc1f8007ff8007f80ffffffc07c0fffffffff00fe001fff80001f81f81fffffffc00000f00f38e38e3fff9b3680000003e07fffffffffffff
  | 1, 6 => 0xfffc0000fffffffffffffffe0007fffe0000000000000003fff00003fffffffffffff800000000071c0007ff80660000003f83fe38fffe38ffcdffe0007ffffffffffc71cd9b403fff01f03fffffffffffff80000000007ff8007ff807f0
  | 1, 7 => 0xff0003f83f000000000000001e03f8007e001ffe0000003c03fff0000071c71c71c64c9787f01fc007ffffffffff800ffffffc03ce38e38e38e6cdbe1fc07f079c71c71fffff9b7fc000ffffc0000000000000000001e3fe71c71c71c7366d
  | 1, 8 => 0xffffffc7fcfffe38fffe6ffbfe00000f81ffe001ffe01fc3fff80fffffffc003ffffff800000003e07ff8007ff807f0f0fe03f83cfffffffffffcda000007fffe0000000000000003c78f00f3fffffffe3fbf7807fffe01e7fffffffffffff
  | 1, 9 => 0xf00003ffc0000000000000000000078ff800000000000003fffff0000000000000000007f800003e000000000000000fffffff83ce38e38fffffcdbffffffffffffe001ffe01fc3c3f80fff03ffc003ffffff87ffffe1c018000e38000c802
  | 1, 10 => 0xfffe03fffffffffffffff0000003f80001fffffe00001fffffffffffff8e38e38e39b36f87ffffc007fffffffffffff0f01fc07c31c71c700000325fffc07ffffc71c71fffff9b7fc000ffffffff8e3fff9bfe80000000000007ff80000000
  | 1, 11 => 0xf0fe03fffcfffe38fffffffbfffff80001fffffff81f1e3803c7801f03fffffffffe3ff7fffffffffffffff80000000fff1e3fffffffffffc0f8f1de1fc07ff80000001ffffe003c3f80fff03ffffffffffff87f8001fffffff80000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44244897c8fff000fff00fe045e3c0910bf81f81f81f1e380000036734000001249415366366cdbed7ffffffff95ff0aa81016a974924924805050de1fc07f200492493ffffe00044489f01f38e38e38e39b36ffffff021049249249242559
  | 0, 1 => 0xaaf9f16a97fffffffc9fbf1dff93264c65fffffe4925600331b366df6bffffffffcaff87fffff93197fffffdb6d7d59ffffffb520b6db6dfffafab3ff0207fffe924924924a0a9a656adf89fbffffff9e7bf36fffffffe905b6db6fffffd59
  | 0, 2 => 0x1fbdf6db6db6db7b54d109121b39b249248924a0a9bff264ffffffffffdb6ded537776ec1fc18e38e38e38c992ffc993ffffffffff6db7b54d32b56fc0f9efbefbcf3df9b7fffff81883ffe492db612acffffffffffedb6db6db6a7ff
  | 0, 3 => 0x7efc0000b6db6db6dafab3f3fd6ff2416db6dbfffff12731b366d402db6db7ffcaea87e7f6dfe805b6db6fffffd50fffffe97e8db6924db684ff31091224425fffffe49256001116ad25f2124adb524abd54e6366cdbe47ffdb6fff95ff0
  | 0, 4 => 0x366c000000000092484ab267264c944bffe000493a803e20d9b4884924924a49212ac99c99324128000000006a00fbbdbb76837000fff000ff01fffdbb7ffffb6db6db6ca1fd80000000b7d24924800001534cad5bf13f7ffffff3cf7e6d
  | 0, 5 => 0xdd7efff7fefffffffffefffa45e3c1959bffff81ff3f1fb91091225f236d80036d803f87fe4c9fe905b6db6b6dbd8004424496c179246db9247baaccd4a903b0200000030c2064b312246df6bfffffdb6cad504cad5bf13f6db6db6186266d
  | 0, 6 => 0xf0c803f9002492496db7b001e9fc97fa016da493fffff5400000048849b6db6c924ac003bdbb76ef68000006db6a7ff111226c06c000000c30c4cdbffb76fffffb6db6d965a9bbf31b366df6b6db6db6d803f87fc081021012492492495800
  | 0, 7 => 0x22fffc4885fedfedfedfffbf80d8036200492493ffe5600044489f01f30c30c30c31336888913e13e7fff1c73cf366dffff03ffff6db6dbfffff54dfffffd2fd1fff249fff09fe43c07f01bff6db6d800003ffa21224020049200049200550
  | 0, 8 => 0xcc2449b7dafff492fff00fe1ff0204084000000000000003effc0fe4dc925b6fffffc034c8913f13f75d75d71c7366d22f9f04885fedfedfc9fbf1dff9327ffffb6db6c924a0a9aef6edda8dffffffc927fc079178f02442fe4fe4fe4fdf8e
  | 0, 9 => 0xffa54bfffffff492fff50fec8800012f9092400092400a83cffc9fe494924927ffffc07fbffb7fe90124924fffffd59bbdbb76837000db6000d401e8848912b90000001b6c01fc331b3625f23ffe493ffc03f84cad5be03e79e79e71c7366d
  | 0, 10 => 0x339326d9ed000000492d455fbafdfc084124924924909566656adf81fb8e3fff8e3bf369178f02542ffffe07e4fc78edd7effe67efffffff7defefb98d9b24c25ffffff6da5754154183a55a00000000d81038c40000910924924900000000
  | 0, 11 => 0x66f5e84c85fe4fc0fe4f8fbc45e3c2d52ffb7fb7f93f7e3901f8024400924927ffebc0066366c0200492492492005508848912000b6db6d2492b00045fbf0910bf8bf8bf8bf3e7be7f80fedf9b6db6fffffd127fffff93196db6db49242559
  | 0, 12 => 0x48900000b6db6d2492b000000003f200492492db6f6003c3f9bfe400924927ffffeac86006c036d6db6db000007f0005ab40000249b6d249af012aa6cdf88f9e79c71e79cddf400d9b00000924926db6beac80000041247ff80073c80660
  | 0, 13 => 0xdd7effc47cf3cf3cf3ce6efa0001f805bfb6db6c00001ffffffc0ff480924927ffffc001178fe2442ff27f27e07c7dfffffffffe8fffb6dfffffff28848912a016da001ffe01542abc785aa5ff4bf4bf03e3c7443f7e91097fffffdb6d7d59
  | 0, 14 => 0xb01b402ff492db60000055e22244fc4fddf7df7cf3df9b6abe7c5a25ff03ffff03efc7088913403471c41071c42669ffff03ff326db6dbfffff0011091224425fffffe492560000000000803ffc000924000019eddb24128005b68007f80f
  | 0, 15 => 0x22f5e84885fedfc0fedf8fbde30007f2f8820820924a0893fe952fffff6d924b6d943fb7fc08193192492490000000000000000002492492492b001fffffffe65fffffffffff567e3f80fec49b6db6fffffc002212244be47ff8007ff807f0
  | 1, 0 => 0x446cd897c8fffb6dfff2bfe08848936fb5ffedb7ffe57fc00000036734924925b6ded53442448000049249200000000aaf9f16885fedfedfc9fbf1df7ff6ff2404936dbffffe027e3fa4fe402db6db7ffffc00557ffeb54bffffffff6fffdf
  | 1, 1 => 0x115ab7c07cf7df7de79efcdbe1fdfff2016db6dbfffff564ce4c9da0dc001b6c003fc07fffffff33f7ffffffbef7f7d995ab600209249248208489200b56800000016da0015e02775fbfa5fa3ffe493ffe13fcffc081fe9000000024928000
  | 1, 2 => 0x11366fc07cf7de38f7de6efbfffffc08416db6db6db5f56401fbf0000249249249212ac888913c03c71c71c71c53669fffffffffffffffffffffffe45f7e8910bf81fdbf81ffe3fbbf7e5ba5ffffffffb7efef774080ffefa49249249282a6
  | 1, 3 => 0x995ab68268fff924e7984cd377f7ec914bfc9fc9fc1f9f3c8bfff12217f93f93f93f3efd57cf82442ff27f27e07c78e66f5e8dd85fedfc0ffff8fbdffdbb7ffffffffffffef7fdb300006df6924924924801507776ec0bc00e38820e380190
  | 1, 4 => 0xeefdf84c85fe4fe4fe4f8fbddddbb07f0630c30c30c2064bbbb760f60c00071c61864c93bdbb702100000004924255966edd81d811451451c719325ff264fffffd75d75d75edbbe64000f89f924924904101122a9b37ebfe7fff1c7fff37fd
  | 1, 5 => 0x111227c07ce79e79e79efcdbfffffffe65fffffffffff5643c06401bff6db6d80000153000000b40b80036d8003d806ffffffb7fafffffffffafff245efd8910bf81f81fc9f9f7d54d9bf55f3df78e3fff9bbea212244be47ff924fff95ff0
  | 1, 6 => 0x887efc0000b6db6db6dafab2aa00052ad00000000240008111fbf01002db6db6db6beaca212244aa47be8007ff80770111227e87fe38efbe38ffcdfffb76fffffffffffdf7ffbbd11fbf25f23ffedb7ffebffc80122400005b68005b680550
  | 1, 7 => 0xbb810368370004920005000c160368006e001b6c0000003c01b360000051451451424887c7f49fd897ffffffffff800ffffffc47cf3cf3cf3ce6efbe3fc4ff2f9cf3cf3fffff9b5de040b77b400000124941532a8913ebfe75d71c75d736ed
  | 1, 8 => 0xffffffd7fcffff3cfffe6ffbff4a952fd1ffe001ffe01fc3fffd2fffffffdb6fffffffb00000049e436d80036d802a0f9feb7fb7efffffffffffcda000003f7be924924924a0a9aefefdfabfffffffffe7fff788bf7fe03e7befbefbef7f7d
  | 1, 9 => 0xf48003ffc849200049250540aa0007aff892482092480a92ef6ed800800024900021004ffc0814bf4249000249002a0fffffffd7cf7df7dfffffefbfffffffffffffb6dfffa9fffd3f92fff23ffc927ffffff85564c814018000e38000c802
  | 1, 10 => 0xffff93fffffffffffffff54c0001f8000124924800001567ffffffffffefbefbefbdbfff87f7ffc805b6db6fffffd590e01d8068318618600000325fffe4fffffdf7df7fffffbbffeddbffffffffaebfffdbffc4244890090007ff80015800
  | 1, 11 => 0xf5fe6ffffcfffe79fffffffbfffffedd6ffffffffdbfff7fbbf7e7ff7ffffffffffefff7ffffffffffffffffffffffffff9f3fffffffffffdbfbf5de9fc07ff90db6493ffffea83f3fb6fff6bffffffffffff87fc081fffffffa4936da82a6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 224 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 224 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 224 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 224 then wireAt i else 0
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
  | 5 => 1
  | 6 => 32
  | 7 => 731
  | 8 => 659
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9973fe9a
  | 6, 0 => 0xf87074c8ec34e42ce95b9db4d4ed6f97ccf65440ccd2b356c2ae45a8b1886d9da9b36f05a70d11849aa649b598bf5b1b8a0fc3dc8573ee2c7cf579ef7be1b56d72ff56c55f8aab70577543215075d45c4fa56ba94b9bf1a72e7e7573288459c322f58d341e59b7841860b221182bd4f815db434710cda5ad06c07d1b029b1707
  | 7, 0 => 0x167f3364165248d9163e723d162a77ff15269fc815192c5f146759381394c5631381e6ae137d159a12e3be4f12dfbd1b12663008124b489e120d0f3e11279cb410cb24df10b3a9d91019022e0ff995ac0dbeb8340d9fcfca0d69f8b30ce5b7c40cd5b7870c902a490c703de10c51f0e90c18f2de0bffd5c00bf9682a0b1f9a650aec1de60a634d600a35e04f0a15f3e70959526e08eb0f2c08d256430897378e0891d3ec080ed280080399df07778738075b23c206ec477606a082a005f4b6be05bb124b053fd13904fa5018046b669503864bf002dd727602d6b59702b569a201d9bbc601d472ab01701e9d012c01f600fc454700faa88400e34541008cadbf
  | 7, 1 => 0x2ea2529b2e8bd2fe2e36586b2d72c6fd2d62ead42d5eedfb2d121e5d2ce16d0d2cdd6e902cbc7aba2cb9b1a42a9d14172a6230c0299b366929018c1128f0c9bc28ea922228e7344628e171ee28c575b7289062e127daf61927dad956274327e32690bff926897c5b265d765726041914254d36b024a7126b23693f0e231151c2231042d722fe1ce922bfdaee22b8d011227a02d9221de1df2175bda520ae554020a9d5a3207271d8201c7a392014f6c61fbbfa2b1f545e271e99c3001db0efb71caf01861c71e4881b06643c1a8ed1bd193520121931313f19011df918c949bb18b43b3718734bb3180efdfb179f56e017737659175808f01735268416def0d5
  | 7, 2 => 0x45c7f0564519501c446036eb43c02be14387f5ca4325822443245621426a40324238d4a8420c42fc41af5a81419f939240aba38040a42f694062af313ffaff393ff1df053fe620f33f61959f3ecaee313ea0d5ee3e9e3d9f3da1925e3d6d90453ced208a3c766e513c3132a73c0990d83bdd40a63bb7bdcc3b56b80b3a3594ac39a231d3398eef70398a6ff039732b50395d73d2390fcfdc38b4604b37ffac033782deef36b585e2366f70bd3652973f35d8f8013563cfcb3516dd21347febe2346607f833a2557d331534613305f1ec32c27e4b32607e9c3249a4e73224facd30fdb59830fc9c9530c1874830be633530b393453090a2652fce003c2f360500
  | 7, 3 => 0x5bb5aa935b5bdba75b21f82e5a25d20559f643b959cbf65b59c0a23559a76ea158cf9cea5843081a57b36da456b3e7e055fa010c5566d9d955451b4a54adcdd554ab2a7e545a9bac545a7ee9536a91e2532a9c405283bea7526d246d51c3b81451bceae651b27c0b513139685127d968509bc787506bb8a34fc130dd4f82f77d4eda0c784e9d84f34e851d114deb8f024de488b34db334394d66e6e34d3e1ed84d21f0954c940c4e4c8d340f4c63f2f74c2ad3174bb054c54b49022a4b34a07349fd1e3349df62f149dd75b7494dc8ea494aa0a14935f307491384b748d1af4747be38d747abc88e479248a7478518f74763d51246a7880d468d3aa1466fb4c2
  | 7, 4 => 0x70dfdc7e70b0f993708c04e070509656700e75246fc629b76fb786d66f73b4f66e0b1d7f6c6df3a36c183ada6bc734426b7f01cc6b606f4e6b1de3326adc270e6acca3e36ab8e6676a71d7506a42d5ae69cebe9e688104866841a67f67d818ff67a26e0d6788b51967887f66678286006770f194676adaf1673ef01566ecf7c466b53a3f666162a16613f98e65a550f9655ad6176501cb2c64e4a61b6454b17d63f6989a63e0daa362fb681962fa3f2962ccf2c462c307896212ade961cd61116160c1c05fd8f5d75fc5e48b5f7f5aa35f739b2f5ed23b835ec9c80b5ec9502f5ea982ec5d7c42285cdf81185c8581a55c6f06355c6626a65c07c1b45bf9ce31
  | 7, 5 => 0x890b578787e640478739ef8786a57798868e90528676cf718639d35d85ab3a86856d995c8549889385325e8684948c63848f91948395fa1283134f62830e79c082f8317e82cc84d082649a208225cf0180fa3ff280b06233809a2239800a23d07facb9357f7740317f570ff07f16c98d7eecca007ed017b87e5bbcb07e3c94d77e36f1407df312cf7da77efb7da049527d996a0c7d1b6d1a7d16a8c67cc9d9287c40d6707c0960437b3f20127b205a2c7a64ef557a642e467a5cce3079e68c7678bfda43789757187889c58778804a337827639376cb35e87618654275969a3f758401bd743ee0ce742b6e2173dba24373a42e1672562a0c71e3825271b63866
  | 7, 6 => 0xa02c1f6a9f6208409ef5815a9ef1b5419e57715f9dfe9e7c9d693aad9d46d0fb9d0baa739ccda7509cc33aea9cc227399c6c15489c542b6c9bf35a899b0e5f319afabf3e9a9a9c9d9a93c07a9a8ac3129a3e72399a1ee6d79a091a5599f0740999e4ee7499dcb4f3995eda829958e45c993a630598c005489897e06d97cdc9ed979656a297826af99757d6ef9757991a971b8fdd966ea3a3965f42d8957fab21952955e39500aa1993745b2a92e10834928f37499250f5f591e15be491bbdcff91755c6c9013cffa9004c8ca8fe4f7088ddba2ff8da15e9c8d391bff8d2c73ce8c4d99088b41cc588b1ba26e8b00c48f8a6c67b38a11c345899439818959ec9e
  | 7, 7 => 0xb44b4698b363f10bb3296dc5b2de4f3db2b322e4b16a8b51b0f4c753b0c05a58b0593fb1b03607c1b0040d53afa095e0af4c2a63af104157af042cdbaedc951caeb34c7daeac7f4fadc0bf04ad8b5bf0ad4d2290ad3ce00bad3007c6ad2eddccacf5c393ac67b006ac590283ac52b293ac523555ac2e618dac013418ab4a57d0ab3111f6aa2b5d25a9964e59a9873909a9497ebba9430d46a8fecb86a8d6578da8be96eda85d9abca84df81ca84c7657a7e08a16a76b286fa7243d11a6971700a696b787a644a55aa5efcd55a5cb811ca5560739a53e5d47a4fe67a5a4b936b7a454e127a3d1e73ea323c780a2163fd2a20951b7a11fb591a11191f4a0c97d86
  | 7, 8 => 0xc746ecf4c71ad989c70a6876c6b48785c620ae6ec5ba0898c5a24412c56630fac45d8fa7c45af3f8c412c2bac39b3570c3781d1dc30144a4c2dee86bc2a846c5c244f79fc1ff50b4c1ef4465c1ee7b23c19d0f9bc13a6001c0e62d03c0c0a2aec03691f8bfe9d392bfa908e1bf7ad17dbef72578be8be309be505629bda6d551bd8f8998bd816734bd343ab3bc9f8d74bc667450bbf60c2fbb1f6992bae25455bac216c9bab069ccba83e1f0ba3051b9ba1050b3b9eb58bbb9a197a3b966b376b8b50851b8982ed3b83022a8b7ca9ea0b7b5fe2fb78e6097b777c4cfb71603e4b6fad843b6925245b62f0854b5f12616b5d99231b5c738d6b574d8fab55bb435
  | 7, 9 => 0xdfc27458df32c877df2f56a6dedfcd84de98d7abde3f65c5dde56c90dd9b79d4dd777b33dcd3cf97dc9f5b07dc6b6999dc203b73dbf4f892db8b2296db57c61adb2f55cddb12bdacdb126aabda889faeda208f12da0b0183d9ec8cf9d9bfef42d9916cd8d90dbaecd8c02ba6d7b0b789d58334a3d4a27a0dd49d8724d4550fcad41d58d6d411b917d40d082cd3eace02d3a10dfcd39c51fed1b7081dd140bed0d0e7caacd0e504acd0c9ffecd0298d22cfcce651cfc1de9bced9e149cdd53e1bcd7b9949cd3d5fe9cc7f974fcc57ed5fcb8031d9cb7526edcb214f4fcb20670fcb03894cc9e265edc9766bbdc952a32ec8ef08dfc8a7baefc87af868c861f688
  | 7, 10 => 0xf7af1987f7a0f4e2f6d24ef4f68d021cf6620b80f64e6eebf638aeeaf6103414f59009adf4f61812f4d3bca8f48dc47df3f424f1f3e928d1f32604acf1ff60e9f1e5d68df10f8f43f0af8180eee682d4eeaaa534ee8de4b7ee5c41c7ee42a838ee0f2c2aedc8dd90ed404841ec63bf3bebadf43beb7388ebeabc9283eab87239eaa04645ea267ae4ea11b61dea010cc7e9d2a346e9c81d94e98525dfe8b96856e8a6fa35e8975068e892bc86e7ce666ee76ae669e7151fd0e6c6efdde668c321e5fd3d0de5cf861ae592816be485ba91e444d4e2e435a3c2e2c52c49e2bad37ce23069f9e2134819e1db59c8e1a4f3d6e17f25fde123dac1e086d8d4e0183b01
  | 7, 11 => 0xffefecafffd52eb8ff8e117afe7b5380fe2ccde8fd9c6aa0fc792c06fc41842efc10bd4efbb3eaeffbb044bdfb7b65c8fb70e3a1fb48ea22fb0571d7fadceeacfa76bac0fa2ef952fa0eb0fff9fb3edcf9d59960f9b23920f9867827f905cab7f8d54773f85763bff7ea53a7
  | 8, 0 => 0x1b5837d81afe2ed51a9c5f011a8a871e1a512f1a19cec221191da05119056fde179e92531795e897168f19c11674c538165c071913d5d67113b9b29913741cbf12f6841612afea601203cd3d12034bf411aa665d11984aaf1134d98b10fb98ac100673930fd78a7a0fc3b1df0f3fa5900f3ad1d20f0eb80d0edacd9f0e0815b50d82bce40c7be21b0c773f860c6477820c5d09e50c0d30c80bfe0a830a39349c0a1fa6d608f35af2089092cb0816e3da07db97c807c4f17b077fc41e072f7f9a069910f8068a022605dedabf057b545f04d926380455b23903b7b65303976f440335e21d029f3d0302364b0c0207384501dbcf080177affb011ae94c00ddf2a3
  | 8, 1 => 0x36b8da2f36749073367039433665029135758c3a3415ef49340a2dc333af252d32f7a62632c3fab1326090e2322fe9df31e4c1ee31cd2cc2316461b0315793512ecb0af82ecb07db2e8161812e5ad0f42e4d59812de250752dbc729b2c1b908a2b6edaf12b61d0852ac29ecb2a709c152a4383fa29cf964b29c14690299e18fb298a64c9298482ee2946da2728e43b1e28d33cda28c7ba932835eea3281f5435277001772739bf7126bb1858254a64ef25050bbd247c3e7f2406283b2374e49922fecb41224ab55920d53b2f209f67772073dbac1fdf7d941f233dd11e7b260f1dedaf2f1d6cc1251d48f2521cf51ab41cca14431c4f9d401bfa5e071b7a5e6c
  | 8, 2 => 0x52c743405288adbf5259d3f651e8ca485184b1505169f3c25146eedb4fb656414f47666b4eca5aec4eaf31d84e456e254d654bd94d1f0d0a4c197ce34b8bd0864a65ae6f4974c0474881287348729a87485d335648262bfc47fa03ff479eb2bf4729fcca4719203d46710d20455186bb451cc42c44fac76444bce07c44a1f9124464ac9d440ef93743007ac442f46acb42a966054273a13c4210a9cf41bedf38416b83fa41579f7d40fbaa51404f1c0b3ff68f7c3f465bba3f3c68383f2f8ff33ef803273e95daab3e5686343d4653de3d421e443cecc7523c82caf53c1a0eb13bef7fd43b7a38d33ac240543a93fdb63a909cad3958a0f338e13390375cae67
  | 8, 3 => 0x6be59fe46bdfc9916ba28d866aad1ab569a020e96990f250687be4eb686b79bd67fd978d67887f6667372ecf670c27f966a00faf668492776673a3f365bf9eef6589e6d0653f8376650d018564fe0ced641f140363e0daa36379968f6342d33f62e4a82462df2e2261c4ca0961aab76f611f4c9560e2837260de9ed75ffebdc45f9283995f42f66a5f41db0e5f0070025ed814615e76f40d5d9313835ce185ba5ccd19515c09abb45bf1e6dd5be9bf4c5b642e405b0107145ab1743c5a9e160e5a659f515a3189ca59ad0f6d586cdc5d5843cc145709eed656f6dacc56bc14ea5566f34b5534d3d1547a381d53f686ff53af9a6d53a138d5536d36bc52d9dbb3
  | 8, 4 => 0x7d8efbe07cd1c3137c5139427c35fc257be69e977be224367bc5fc4b7ba151157b71e4607b36ec387b34b1e67b0689127a915ed17a73dcc57a72d5957a4a86af79026b76789c2ad678684b4e78668a14781b5a2d775fe21d76f5200b769239d87656ba3b765248257610422375f50447757c98e9757993917506df3b7432ac4a741e585273ff13d173f5bfea73f1f2d173e2a59b739aba4d737eae2a737e3fee730253f4728000f8723112c2718bd788716e180b712eded37124643071219ea570c409cc709007b36ff842d26fe334a96fdeeb236f7703606efb5b9c6e9f6f316e99fac66deb298d6ddf9bf86ce1db266c7230226c6fb5386c3fb0cc6c2af978
  | 8, 5 => 0x96d0746a961097e395b9b45395a5e402943c37c09380803992b76c1d924c0e449247594f92271bc392251e76909eb996904481bd903fd50c8f50254b8f36318c8f2bc7448ebcd71a8e6174548e53f6198e446f9c8e2a5d028d8d8c8c8cf5db518c9532ee8c7642ed8bfe1f158bf9ac1f8bf8ef468b313f378b0f80e88af699a08af104c38a80765f8a59084f8a4c21108a31c0758a1e349e888cc9de88895147887fc31786ca8c4986b12f5d86ae6631869920c38679d8ee863e8dca8595705b84515c628335bccb8324efd282f60cfb82912c5381a96b4a80f8674380761e008059a2527fd0a08c7f3218677e439ce07e29b6107df89e587dc5044a7da9a8a7
  | 8, 6 => 0xae42d19aadb40031ad2b887facf5c393acd12ef0ac905a35ac857047ac36fad4ac0707d9ac03c689ab8343f3aaab0016aa8f5ebaaa0ea173a9dcb0daa9b5990ba9873909a9167427a87d0737a854886da7d6ccb2a7b45779a787170ba707e295a6ca2c42a6c36e48a69ea38aa641cd3da570bcdca4df4548a4219285a41dbc29a3bc95ada2856c09a1f93924a1d9244aa02f27be9f665d639f3ab2489eb0b8559ea809f79e9534d49e7fde839e6b37349e2ebeaa9dfe9e7c9ddc40279dbed3489d99e6009d4346a79c2db8489b35b8879b27299199f3538199e605dd9980045f9958e45c99563c299953801d988a940b9856c76d980b9786973ed5bb971576b3
  | 8, 7 => 0xc6961c3bc665ab70c65c11b6c5d12534c5bc8b76c57e8c6bc50159e2c401c7bcc3fbbc62c3c94e1ec397ce49c3951c46c35c2706c31a71ffc30c1d85c28895cfc2838668c25b793ec24ca125c2054b3fc1c961a3c1a17268c1905420c1162fb5c0b1d38bbffa6377bf5373f7bf203be4bf043721beaa9bedbe46a967be3cff8dbe351768bd343ab3bca839f7bc61b383bc493651bbe65413bb73ec4ebaf6b536bac7e909ba5dd02cba0d321fb95c4acbb94a71c2b91526ddb8e99161b8aa9a25b873dd03b7687b7fb6b87180b5f3d32ab5c96880b54ee1f2b41962a2b36f1e86b359fd8cb3294770b2f97e81b295fdaab1c03c6db1b9b89cb110a28caec60e88
  | 8, 8 => 0xdf632782df3590d5df2178c2de2301cdde19c3cddde4342cdd4e61d9dd2676c2dcdb46dbdcae7700dc11c6f9db8f2f5ddb22e5a3db194a79da3e4308da3bba91d9ce1a0cd980a4dad8bf007fd8a058a1d886ad6cd85ec19bd76b586dd744e4e4d7202886d70629ebd6d9413cd56e1b5dd4e71ac7d3360f72d2ffd68cd2ef6187d2ef3c3dd2e7ae7fd2cc32a8d220727dd170931fd12c9509d0a58c92d0a04b2ccf56029bcf2bfc21cee4c0d7cd75390ecd12eb77ccf611f9ccaea0ebcbf8a2e1cbba57dbcb9ed109cb56f0a8cb0bf4d2caea6e3dcacc134fcaada87dca6bc390ca247a61c9c2ec3ac96f945ec93813c2c88e04d1c7b2b977c74fc98cc749d4ec
  | 8, 9 => 0xfa3b72c5f83aaf27f81e769cf7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4e5aef1f4d53b27f4985f28f3f7ad9df3af6996f383df66f29f9c74f29d48ebf2721ab8f1551f9cf110d2ecf0e506c5f0cb414af0c94cbfefced22eefa70086ef463ff4ee9ef714ee43f5cfedc89cd9ed4cb68cecd2ff23ec87022deb9a0147eb6e52dfeb5d2db6ea52f08fe98d012ee90c618ae7919837e7529919e7484ecae6dd75bfe682d354e62d067de5ca1755e5b9d19ce5b3348ae548998ee52a3fb8e4f1973be4c3df4fe48b24f7e2b31bb3e2699555e25122e0e1b418c1e0d994a5e0ad28e6e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df80c0bcdf752a01
  | 8, 10 => 0xff4ee851ff26a433ff175aa7ff1600c5fea82cddfe27bbcafe2600bafe02d276fdae81a5fd04dd5bfcfd74c7fc5f5fe7fc481500fbd7cab9fb8c9ad2fb7f6cb6faea3f8cfad91c3efa8ae9a3
  | 9, 0 => 0xfbb07c3ff98822dee0183b01ddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf124015d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x670d531515400
  | 6, 0 => 0x62a1a400000010c008800006a98a4a980000004350c200000000000000200000000000080000000000010000000000002001aa62a2a6000000188434800000012a861000019c315153000000000000006000000000000800609aa4a980000000490d2000000000000006000010d304800000021803100000c13549530000000000000040000000000008000021a8a900000000000000100000000000060000000000008000002c869000000000000002001aa6292a60000304d5454c00000000000001000004340a200
  | 7, 0 => 0x18220e0000000000014000000c071000000000000003000004c8a840000000022548000000000000048000005895200000000001c20e0000104414800000000c8a9000000000000000000000002c20e0000000000024000000062884000000000e108000000000000c00000c43148000000000000048000000000005000000000000c00000000000000000000050838000000016107000008a814400000005803880000000000000280000000000060000000000010000000000000c00000aa2a100000000480a200
  | 7, 1 => 0x8098a40000000120588000000000000020000000000003000006292a400000000000000800000346090000000068c5200000000000000c00000000000100000000000020000000000006000000000001000000c1038800000001c09100000000000000600000000142100000000000020000022a60900000000180e200000000722a40000001180388000000000000048000000000006000000000000c0000006304800000000000001800000180e200000000018220e000000000001800000004a8840000000000005
  | 7, 2 => 0xc000000000001400000000b083800000580e200000000000000c000000000002c00003028610000000455142000000080814400000000031442000000000000400000000161070000000000012000000000002400000004a88400000000c1108000000000000800000000000140000000608840000061115200000000000c21000000000000240000000050838000000000009000000000000a00000000000200000182071000000045416200000000000000400001804548000000000628838000000000005
  | 7, 3 => 0x70244000000000000020000000000003000000000000c000002a8a8400000000000001800000000000480000000000050000000000012000010d304800000000000004000000000a108000008681c40000000c930481c0000000000018000000000000000000000000c000000604880000000006288400000264d4200000002c01c400000001a30480000001aa609000000000012107000000002c21000000000000240000000000028000045514200000000000c21000000064348000000000000028000000000006
  | 7, 4 => 0x1200000000000180000000000030000000000002000000001c20e000000630480000000000000280000000000060000000182210000000603880000002020b1000000000000004000004c8a84000000000000028000002c4a900000000000e1080000007024400000000002841c0000000000018000000000005000000000000400000000000000000000000028000000000009000000000000000000c104880000000000b0838000003812200000000000000c000000000001800000048490000000354d4200
  | 7, 5 => 0xc000000000001400000040510000000000000000000000000004000000000001400001aa8a9000000000000005000000000001000000000000180000230629000000000000002000006098a40e000000000002800000000b084000000000000600000001822100000000000010000000000002000003040e200000000000000800000191508000000000090840000000012107000000000000200000000000100000000000048000031509200000000000000e000000030441c00000048290000000008c5200
  | 7, 6 => 0x400000000000140000000608838000000000007000002c01c400000000000002c000001c4a9000000000000003000000000000c000000000001000002028a9000000000000007000000001c20e000000000001c00000000000380000454952000000000000006000000000000c000000000003000004350c200000000000000c00000000000140000024869000000000016108000000000000e0000006254800000020a629000000000000003000000000000c0000000000018000000000003000000000a107
  | 7, 7 => 0x6a9a840000000000284200000024071000000000816200000000000000e00000000000180000000000030000000000006000000000000c000000000001400000000708400000019152000000000000008000000604880000001326a1000000000000002000000000000c000001a30480000001aa609000000000000006000000712a400000011545080000003100b10000000000000030000082814400000000000000000000006288400000265142000000062814400000000000000000001824a9000000000000007
  | 7, 8 => 0x118a40000000c50588000000000000048000000006108000000000000e000000000002400000000708380000000c91070000000000006000000000000000000000000300000000000030000000000010000000000001c000000000004800000180e2000000000000006000000000002400000006288400000000000080000000000000000000000000800000000000480000454c1200000000000000c00000123048000000000000030000000000004000000722a40000000002544200000000000048000005909200
  | 7, 9 => 0x10144000000019150800000002c051000000000000009000000000000a0000000000008000000000006000003640620000000c418a4000000000000024000012a091000000000000009000000000000c000000003842000000322a1000000000012107000000000000a00001192548000000000000040000000000004000000000000e00000d91508000000000608840000043495200000000000000e0000000000024000000007080000000590520000000000000000000000000020000000060883800000010c100
  | 7, 10 => 0x12000000000001c00001328a1000000045505200000008098240000000c50288000000312861000000046454200000006092a40000000000000080000202071000000004915200000000000000c00000580388000000000000048000003895200000000000000a0000000000010000000000003000000000000200000000000120000000000018000000007080000000689520000000032024000000188434800000000c4a9000000000000005000000019220e00000000000180000000000030000064016200
  | 7, 11 => 0x8000000001842000000000000300000008162000000000014210000000000001400000240710000000000000050000000000006000000000000c00000000708400000000000040000000000006000000004841c0000000000018000000000006000000000000c00000d525480000000000000280000000000050000000000004000010d4308000000000000038000000000006000000000000c0000000018420000000000002800000000000000000c402c400000000000000c0000000000018000000000006
  | 7, 12 => 0x420e00000000384000000000000018000000000009000002c9a8400000000000001400000326a100000006150c200000000000000800000d915080000000006088400000314162000000000000012000000000001c0000000000000000000000004000000000000c00000000000180000000000030000000000009000000000000c000000003842000000000000180000464c5200000000018a210000000000002000002306290000000000000060000000000010000000004842000000000000300000604c4200
  | 7, 13 => 0x8000000000001800000040710000000000000050000000000012000000000001c0000000000040000000000006000000b014400000000000001400000048a9000000000000002000000000000c000000005842000001b20310000000019092000000000000006000000004842000001b22a10000000620c52000000000000006000000000001800003088a9000000040412200000008a92a400000000000000800000000000180000620162000000003004400000000000000800000244a9000000000000006
  | 7, 14 => 0x6281c4000000000000008000031286100000000600e200000008c8a84000000000000000000018a8a9000000000095108000000000001000001193508000000000000030000000000000000000000000c0000018038800000000000003000004140620000000000000060000000000018000000000003800000000000600000000000060000000000018000012a07100000000080e2000000000000012000000032441c0000182849000000006895200000000000001200000000000180000004071000000003909200
  | 7, 15 => 0x119304800000022a051000000000012108000008c9a8400000000000000c000018a07100000000000000500000000000040000000018420000000000002800000180a200000006a92a400000000000000c0000000000000000046454200000000000000c00000c141480000000000108380000314c1200000000000000c0000000000018000021a86100000000600e200000000002420000000000000180000000000030000000012108000000720a40000000000384200000000000000000000000003
  | 7, 16 => 0xc0000104414800000000000004000000000000600000000000140000000000018000001c0510000000000c5107000000000000a000000000002000000000000080000000c510800000000000000000000000020000000000004800000090d200000008092a400000000000001000000000000300000000000020000060814400000000000001c000001c0510000000000121000000000000004000000000000c000032a09100000000000e10800000c09884000000000000000000000009080000000380a200
  | 7, 17 => 0x19220e0000000000014000000086880000000000000400000000000060000006008800000018a8690000000018162000000000000000000000002842000000000000400000164d4200000000000000c000000000001800000326a1000000000095108000000000000c000018543080000000000508380000000000050000000000008000000000002400000000000300000354c5200000000000001000000000000180000000000028000004909200000000000000c00000000000180000000000030000000812200
  | 7, 18 => 0x40000000000014000002405100000000600e2000000000000006000000000001800000000000480000000c1108000000000000c00000160388000000000000010000000000003000008681440000001954308000000000000018000000000007000000b1824000000016038800000000000001800000000000500000002182000000002038800000002c071000000000000005000000920a40000000c50488000000000000030000000000009000008a82c40000001804548000000000000018000000002107
  | 7, 19 => 0x1000001193508000000000000030000000000009000000000000c00000954248000000000000030000000000002000000000000c000000000001400000000000180000008952000000003014400000000000001c0000000000030000000000007000000000420e00001900588000000000000040000000000005000000002c21000000c530480000000000b0838000000000005000006498a40e0000000000018000018862900000003140e200000000000001200000000484200000000648838000000012100
  | 7, 20 => 0xa00000020488000000000000030000041105200000000b02440000001052548000000000000030000061115200000006292a40000000000484000000000000038000000000006000000019220e000001a3148000000000000030000000000006000000000000a0000000000024000002c869000000000012107000000000001000000c10288000000000000018000000000007000000000000c0000000000024000001c051000000000000002000000000000c00000000384200000000000030000000000000
  | 7, 21 => 0x62a2a4000000016038800000000000002000000080e200000000918a400000000000001800000348a9000000000000004000000000000c00001814308000000000000030000000016107000000000000c000000000841c0000000648838000000000006000000302c40000000000000180000000050840000000000009000000000000c0000000000028000000000002000000000000700000c222a400000000000001400001aa629000000000000003000000018a20e000000245480000000000b0838000000000000
  | 7, 22 => 0xc0000000090840000000000006000000018a20e0000000000024000000000003000000000000500000caa18400000005803880000000000000480000435152000000000000012000000000002400000000000400000000000050000000000008000000000001800002322a1000000000000003000000b182400000000000002800000000000480000000000050000000000012000000000000c0000000090838000000000006
  | 8, 0 => 0x12000000005840000000000b0840000000000006000000010a20000000000000000000000090800000000002100000000002420e000000000002000000000000000000000c510800000000000120000000000020000000062880000000000a100000000001c210000000002840000000000000480000000000050000000000000000000000001800000000000480000000c1108000000000000a00000000084000000000000000000000012100000000000000c00000002544200000000090800000000006108
  | 8, 1 => 0x12000000000840000000004a8800000000000005000000000000e0000000000018000000000003000000000a100000000000000a000000000000000000000000180000000c5100000000000001200000000000180000000000020000000016100000000021a200000000043040000000000000480000000c91000000000014200000000000002400000000b0800000000000007000000002420000000004044000000000000040000000000000000000000001000000000384200000000628800000000000009
  | 8, 2 => 0x100000000314400000000000004800000000000700000001a820000000000184000000000000030000000000008000000002c200000000031440000000008a8800000000012108000000012a20000000003044000000000030840000000000006000000012a2100000000054400000000000002800000000a1000000000228200000000025440000000000000380000000000090000000000012000000000001c00000000108000000000161000000000000010000000005840000000000000200000000c1100
  | 8, 3 => 0x42000000000000020000000060880000000001610000000000000100000000038400000000000002800000000a1000000000000010000000000002400000000000180000000c1107000000000000c00000000000200000000050800000000000007000000002c200000000025440000000006a0800000000006100000000000420000000000000140000000000040000000000008000000000000e000000000001400000004a8800000000012108000000002a20000000004304000000000070840000000000006
  | 8, 4 => 0xa000000025442000000000000380000000c51000000000000010000000000841c0000000848800000000000006000000020a2000000000000018000000003080000000000e108000000000000e0000000000018000000000003000000010c100000000000001000000000000240000000000030000000000000000000001420000000000000000000000000038000000000007000000000000800000000000240000000408800000000006108000000000000c000000000001c0000000010800000000000008
  | 8, 5 => 0x242000000000018400000000000003800000000e100000000012a200000000000002400000000708400000000021070000000014200000000005440000000006488380000000c5100000000000000e00000000284000000000208800000000006108000000001c20000000000584000000000000018000000012108000000000000a00000000000140000000608800000000012100000000002c20000000000184000000000000000000000000009000000018a2000000000000024000000000004000000000e100
  | 8, 6 => 0x22a200000000041040000000006288400000000121080000000000006000000015440000000000000400000000c5108000000000000e00000000184000000000648838000000000007000000000c200000000035040000000000000380000000c1100000000000000e00000003544000000000628838000000002100000000001c20000000000000100000000000038000000000005000000000000c00000000000140000000050840000000000006000000000000c0000000000020000000000003800000000a100
  | 8, 7 => 0xc000000000841c00000000000300000000c5100000000001c20e000000045040000000000000400000000000090000000000012000000003840000000004a884000000000a1080000000000006000000001840000000000000400000000c5107000000000000e000000000002000000000b0800000000000008000000018220000000000000000000000608800000000000002000000002c20000000000000200000000070800000000085100000000001c20000000000000200000000868800000000000005
  | 8, 8 => 0x24200000000000000c00000000000000000000c1108000000018220000000000384000000000000030000000105100000000018a20e0000000000004000000062080000000009510000000000042000000000000018000000000003000000000e1000000000000010000000000001c0000000090840000000000009000000000001000000000000180000000010838000000016107000000018220000000004144000000000030800000000000007000000000000c00000003104000000000070800000000002100
  | 8, 9 => 0x18220000000000584200000000010800000000000000000000000000a000000005841c0000000000038000000000006000000000000c000000032441c0000000070800000000000008000000002c200000000000001c00000000108380000000c9100000000022a200000000005840000000000000300000000c5100000000019220e000000000001c0000000090800000000000000000000000000a000000030442000000000000180000000c1100000000000001200000000184000000000000038000000000005
  | 8, 10 => 0x2420000000000000180000000000038000000000006000000000000a00000000000240000000628800000000006100000000002c20e000000000840000000006a88000000000c910700000001aa200000000042440000000000308000000000951000000000000010000000000001400000000000100000000000060000000014200000000000001c00000000708000000000121000000000004200000000004840000000000b0840000000055100000000000000e000000000002000000004a88400000000c5100
  | 8, 11 => 0x10000000045040000000004a8800000000000000000000021a200000000000001c0000000050800000000012100000000018a20e000000000001400000000000380000000c1100000000002c20000000004244000000000000030000000000006000000018a20e000000025442000000000000400000000c1100000000001c20000000002144000000000808800000000000006000000018a2000000000000018000000000003000000000e100000000020a200000000000001c0000000000018000000055100
  | 8, 12 => 0x1c200000000000001400000000308000000000c5108000000000000e000000000002400000004a88000000000c41000000000000000000000025440000000000000280000000000090000000000010000000000001c00000002a08000000000c5107000000002c20000000003144000000000000000000000000002000000002c20e00000002544000000000090800000000000008000000000000e00000000000140000000000028000000006100000000002c200000000005841c0000000000028000000104100
  | 8, 13 => 0x2841c00000000000400000000121000000000000012000000001840000000000b08000000000c1100000000008220000000000284200000000000038000000012100000000000000c000000030440000000000708000000000951000000000000010000000000001800000000b08000000000161080000000000010000000003840000000000000480000001011000000000192200000000000001000000000b0838000000000004000000000000c000000000001800000000308000000000c9107
  | 8, 14 => 0x80000000000020000000000004000000000000700000000000120000000018420000000000003800000000a107000000000000e0000000204400000000080880000000000000000000000a8200000000000001c0000000608840000000095100000000000001200000000000140000000000038000000000009000000018220e0000000000018000000062880000000000e107000000000000e000000000000c00000008488000000001151000000000000010000000000001400000004a8800000000000008
  | 8, 15 => 0x1000000000484000000000000040000000000009000000000000a0000000424400000000062884000000000e108000000000001000000000000240000000090838000000104100000000018220000000000084000000000608838000000000000000000000001000000000000180000000000030000000000005000000002c21000000000384200000000000030000000000005000000001c20e00000000000240000000000048000000000008000000000001200000000000200000000030840000000000007
  | 8, 16 => 0xa00000000000180000000000000000000012107000000000000c00000000000000000000000030000000000009000000018a20000000000284200000000090800000000000004000000000000000000000000200000000000048000000000000000000012a20000000004344000000000000030000000000004000000000001200000000000200000000000028000000000005000000000000c000000031440000000004a8800000000000005000000002420000000000000000000000000018000000000006
  | 8, 17 => 0x2420e000000030441c000000000003000000000000400000000822000000000000018000000000000000000000e100000000001c20e000000001840000000006088400000000c51080000000014200000000000000c000000003084000000000a107000000000001000000000284000000000000018000000000007000000008220000000000000000000000030800000000105100000000001420e00000000000200000000000040000000012100000000000000e00000000000200000000000030000000000008
  | 8, 18 => 0x1c20e00000001504000000000000040000000000007000000000000e000000001840000000004a88000000000021000000000102200000000000000000000004a88000000000541000000000014210000000002841c0000000000028000000095100000000002c21000000003044000000000050838000000012108000000001c200000000030441c0000000000038000000000002000000020220000000000484200000000000038000000016100000000001c20e000000000001c0000000608800000000000008
  | 8, 19 => 0x22a20000000000000240000000868800000000012100000000000000e0000000028420000000000003800000000e100000000022a200000000000002000000000000480000000000080000000182200000000031440000000006088400000000000000000000000010000000003840000000000000400000000000070000000000012000000000840000000000000480000000c1100000000002c200000000000000c00000000000280000000c1107000000001c20000000003044200000000628840000000006100
  | 8, 20 => 0x2088000000000951080000000000012000000004841c0000000000038000000000000000000000000800000000284000000000628800000000115100000000018a20000000000184000000000090800000000012107000000002c21000000000000180000000000000000000000000
  | 9, 0 => 0x80000000000010000000000000000000000000400000000000000000000000010000000000000000000000000000000000000070000000000000000000000001c0000000000000000000000007000000000001000000000000200000000000038000000000007
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_101 roots_101 5 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 8 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 9 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 10 => checkCutEntry dom_117 roots_117 7 s ws hint
  | 11 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 12 => checkCutEntry dom_124 roots_124 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_101 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 481 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 481 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 411 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 411 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282346559300673593373707794043109376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102391__k11_aux

theorem PEqualNP.Outside.V_meta_102391__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300673593373707794043109376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300673593373707794043109376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102391__k11_aux.upper, PEqualNP.Outside.V_meta_102391__k11_aux.lower⟩
