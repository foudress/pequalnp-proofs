import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109882__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfaaaf000faaaf000f0000000f0000000faaaf000faaaf000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xf0c0f000f0c0f000f0000000f0000000f0c0f000f0c0f000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffaaaa0000cccc000000000000ffffffffaaaa0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000cccc000000000000ffffffffc0c00000cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaaaa0000ff00000000000000ffffffffaaaa0000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfaeaf000faeaf000f0000000f0000000faeaf000faeaf000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffeaea0000cccc000000000000ffffffffeaea0000cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffaaaa0000ffcc000000000000ffffffffaaaa0000ffcc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaaaf000ff000000f0000000fffffffffaaaf000ff000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0c0f000ffcc0000f0000000fffffffff0c0f000ffcc0000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffaeaf000ffcc0000f0000000fffffffffaeaf000ffcc0000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (25, 29), (25, 89), (65, 81), (68, 76), (69, 77), (69, 85), (72, 76), (73, 77), (73, 89), (80, 81), (84, 85), (84, 92), (88, 89), (88, 92)]
def r1sG : List Nat := [12, 12, 13, 13, 17, 20, 21, 21, 24, 25, 25, 65, 68, 69, 69, 72, 73, 73, 80, 84, 84, 88, 88]
def r2sG : List Nat := [28, 76, 29, 77, 81, 28, 29, 85, 28, 29, 89, 81, 76, 77, 85, 76, 77, 89, 81, 85, 92, 89, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [23146741713948, 75922494528588, 27544855333916]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8fe6c3a2
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00cc0303030300000000030303030cccc000000000000cccc00030003000000000003000300088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3879870eff80fe000003c1b76e7ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbb7d9f3effc9feb46cdbd7b76e7ffc9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (20, 28), (22, 30), (22, 86), (24, 28), (26, 30), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (82, 86), (84, 86), (84, 92), (88, 92), (90, 94)]
def r1sG : List Nat := [12, 12, 14, 14, 20, 22, 22, 24, 26, 68, 70, 70, 72, 74, 82, 84, 84, 88, 90]
def r2sG : List Nat := [28, 76, 30, 78, 28, 30, 86, 28, 30, 76, 78, 86, 76, 78, 86, 86, 92, 92, 94]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [24250565413916, 77026318228556]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f0c631e639fe36b67fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c9f5e6f7fffffe76b67fe4a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(17, 81), (18, 50), (19, 51), (19, 83), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (80, 81), (80, 112), (82, 83), (82, 114)]
def r1sG : List Nat := [17, 18, 19, 19, 32, 33, 34, 34, 35, 35, 48, 48, 49, 49, 64, 65, 65, 66, 67, 67, 80, 80, 82, 82]
def r2sG : List Nat := [81, 50, 51, 83, 96, 97, 50, 98, 51, 99, 50, 112, 51, 113, 96, 81, 97, 98, 83, 99, 81, 112, 83, 114]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817927004768, 38565640757298, 73749473943633]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 50), (22, 54), (22, 86), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (48, 50), (48, 112), (52, 54), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [18, 22, 22, 32, 34, 34, 36, 38, 38, 48, 48, 52, 52, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [50, 54, 86, 96, 50, 98, 100, 54, 102, 50, 112, 54, 116, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [77129397449312, 41877111201842]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef57113a
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a8000002a8000002a8000002a8000440044004400440044004400440044aa00aa0000000000aa00aa0000000140014001400140014001400140014220000002200000022000000220000550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f039b41b7003ff18e6718c0003ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f4bbb4bb7adfff7ae6719c854bfff56c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

def isoMv_121 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115

namespace S_95
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (27, 31), (27, 91), (65, 81), (67, 83), (68, 76), (69, 77), (69, 85), (70, 78), (70, 86), (71, 79), (71, 87), (72, 76), (73, 77), (73, 89), (74, 78), (75, 79), (75, 91), (80, 81), (82, 83), (82, 86), (84, 85), (84, 86), (84, 92), (88, 89), (88, 92), (90, 91), (90, 94)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 17, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 65, 67, 68, 69, 69, 70, 70, 71, 71, 72, 73, 73, 74, 75, 75, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90]
def r2sG : List Nat := [28, 76, 29, 77, 30, 78, 31, 79, 81, 83, 28, 29, 85, 30, 86, 31, 87, 28, 29, 89, 30, 31, 91, 81, 83, 76, 77, 85, 78, 86, 79, 87, 76, 77, 89, 78, 79, 91, 81, 83, 86, 85, 86, 92, 89, 92, 91, 94]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [25354388786204, 99055289048150, 78130141273164, 24250581602588, 23146775399964, 29752502078492, 78164366466129]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2876758a
  | 6, 0 => 0xec0b32d9a70abb4d83d52acc755dd770674e85b72045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f000cccccccc00000000cccccccc0f0f0f0f000000000f0f0f0fffff000000000000ffff0000ff00ff0000000000ff00ff00f0c0f0c000000000f0c0f0c0aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xffff00000000000000000000ffccffcc00000000ffccffcc0000000000000000ffffffff00ff00ff0000000000ff00fff0f0f0f000000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x438610c704b381060a438616048619060487610604361506
  | 7, 0, 0 => 0x4386106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc1b8f171e2f0f1ff01fe0300ffc0007fff00f03f007e00ff0000f001e0ff0036cded9bccffffff800000
  | 0, 1 => 0xffc000000000f1bff17fe2ff0000007fffff0fc0ff81ff000e00fe01fcff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa81b5636acffc5b8f171e2f050e401c80300ffe4a9ffff55f83f567eacffad1bf637ecff52f6cded9bccffffffc953aa
  | 0, 1 => 0xffe4a9c95300fdbff77feeff00000036ac5507c0a9815300af1bfe37fcff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xaa396da7
  | 6, 0 => 0xfe90c564dc0183aa981c673a8babdc23818b23da2e5a382208bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x10000100000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(17, 81), (18, 50), (19, 51), (19, 83), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 81), (80, 112), (82, 83), (82, 86), (82, 114), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [17, 18, 19, 19, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 65, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [81, 50, 51, 83, 85, 54, 86, 55, 87, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 50, 112, 51, 113, 54, 116, 55, 117, 96, 81, 97, 98, 83, 99, 100, 85, 101, 86, 102, 87, 103, 81, 112, 83, 86, 114, 85, 86, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [78233220493920, 58374315466802, 92458655494742, 90328653717554, 77129411940704, 73817994376800, 78164767432785]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xecd970f4
  | 6, 0 => 0xeda32f29d3ddc9707751cc3664980b2955bc3de24c026c320803c1fa
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033003300330033003300330033ff00ff00f000f000ff00ff00f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00c000c000cc00cc00c000c0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffff00ff00aa00aa00ff00ff00aa00aa0000ff000000ff000000ff000000ffcc000000cc000000cc000000cc0000f000f000f000f000f000f000f000f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x3851d06c438516b4385064851a06438910643817066435106
  | 7, 0, 0 => 0x4385106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe30e3ff86184783f81ffffff01cf1c0079e7b800001ffffe00ff0007f8007fc03c0001e79e000cdb66659677ffffe0000000
  | 0, 1 => 0xfffff800007fc00001fffffff00cdb7ffffe7403ffe01ffe001c000000007bb83f81e1f81f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa30e3d5061847ebfdbffffff65cf1c2af9e7ba4aadbffffea6ff5497fa8a7fd63c50abe79e625cdb66659677fffff555d759
  | 0, 1 => 0x6d5490000056400000aaa28a6b7efffffffefc02ada015d6005c5082aa8a7bba3f81e1f81f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4b0630c1
  | 6, 0 => 0xfee325e5f4c54830e1bfe3c0d784c84f66c2c4d164bfc89160f6a66443da4d091c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x10000100000000000000000001000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 48, 50)] (by decide +kernel) (by decide +kernel) low_121

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 81), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 81), (80, 112), (84, 85), (84, 92), (84, 116), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 13, 13, 17, 20, 21, 21, 24, 24, 25, 25, 25, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [28, 76, 29, 77, 81, 28, 29, 85, 28, 56, 29, 57, 89, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 81, 97, 76, 100, 77, 85, 101, 76, 104, 77, 89, 105, 81, 112, 85, 92, 116, 89, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [76060466896972, 80440867240032, 27716586594360, 27682294287388, 92548378480992]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5d61221bdab927ca78b6345505c549113328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030444444444444444444444444444444473333333333333330000000000000000
  | 0, 1 => 0x8888000088880000888800008888000000033330000333300003333000033330000000000000000ccccccccccccccce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5432b065328a069543286542870654320665432106
  | 7, 0, 0 => 0x5432806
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
  | 0, 0 => 0x1f07fff80783c0039cc00000000000007ffff8003fc001fe001ff0e0f80007f87c3c701f1e1e180efff18c9999a8c8fffffe00000000
  | 0, 1 => 0x66000734003ffe01ffe00f000007fffffffc039cd99995cdc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1706bd50078240979cd111150989294afffffa803fd085feaa1ff5e8f942aff87dbd70bf1e1e185efda18c9999a8c8ffffff5555f09a
  | 0, 1 => 0x2542166220735002f7a0155e00a000002aaa83d94979cd99995cdc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcfc91526ce189fc0c3e03a5073bf584e7330ab0927f2bb88
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x13
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (14, 30), (14, 78), (18, 50), (20, 28), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (26, 30), (26, 58), (32, 96), (34, 50), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 56), (48, 112), (52, 54), (52, 60), (52, 116), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (80, 112), (82, 86), (82, 114), (84, 86), (84, 92), (84, 116), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [12, 12, 14, 14, 18, 20, 22, 22, 22, 24, 24, 26, 26, 32, 34, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 52, 52, 52, 64, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90]
def r2sG : List Nat := [28, 76, 30, 78, 50, 28, 30, 54, 86, 28, 56, 30, 58, 96, 50, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 50, 56, 112, 54, 60, 116, 96, 98, 76, 100, 78, 86, 102, 76, 104, 78, 106, 112, 86, 114, 86, 92, 116, 92, 120, 94, 122]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77129397449312, 92557725289500, 57562566647858, 77061076836438]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c9c9dcc0d14900c2cb31348069
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab11111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222000022220000222200002222000055555555555555550000000000000000
  | 0, 1 => 0x15554000155540001555400015554888888888888888888888888888888885050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5326a065432906543680675432665432106
  | 7, 0, 0 => 0x5432606
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7ffffffff06ce40666d9dc000007ffff8003ff001f8001ff0f03c001fe0783c380f9c78701efc1800000006743ffffe00000000
  | 0, 1 => 0xffe07ffe00f3e4c6fe664988fc7f063878fe10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36aa97bd70ece44e66d9dca96a5fffffd243ff041faaa5ff5f43ca25fe079bd7a5f9c7870befc3810128896753fffff2555a10a
  | 0, 1 => 0xfbe0555a00a3c4c6ec664988e85a063878f410
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fce8afe4f4e77c76deb6062228414e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x19
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 81), (18, 50), (19, 51), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 81), (65, 97), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 106), (75, 79), (75, 91), (75, 107), (80, 81), (80, 112), (82, 83), (82, 86), (82, 114), (84, 85), (84, 86), (84, 92), (84, 116), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122)]
def r1sG : List Nat := [12, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 65, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 80, 80, 82, 82, 82, 84, 84, 84, 84, 88, 88, 88, 90, 90, 90]
def r2sG : List Nat := [28, 76, 29, 77, 30, 78, 31, 79, 81, 50, 51, 83, 28, 29, 85, 30, 54, 86, 31, 55, 87, 28, 56, 29, 57, 89, 30, 58, 31, 59, 91, 96, 97, 50, 98, 51, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 96, 81, 97, 98, 83, 99, 76, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 106, 79, 91, 107, 81, 112, 83, 86, 114, 85, 86, 92, 116, 89, 92, 120, 91, 94, 122]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [78267580554316, 58374315470898, 29889941556252, 82691463656032, 78268080087116, 24388020556060, 99055289048150, 57562566647858, 92458653474902, 58390469549112, 82648513983072, 27682327973404, 77163771679072, 25492045843484, 82665693846604, 78164900208721, 57364779454748, 53993448825906, 25491827417138, 46566424925536, 99154071343456, 23146775399964, 24254877158428]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 70
  | 7 => 737
  | 8 => 555
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9a50820
  | 5, 0 => 0xe8c53e8ce3ae2dded3a623f2ca1a5b7ab7825fe9a2bb1f5f73b6b2d4728ac1596ebe549255940096287ddd3302303dcc
  | 6, 0 => 0xf484edecee521863ec9c6c0de5c28fe9de9ee946da6c9501d12d4ba0cfa5ab4acebd3c32ce1f9fa8cdebdbe4cd9adaa7c6fce4e7c6de9587c2594e0bc11ed75ac06cdab9b113a808ae7e5889a79e3c7da5ae5353a28f87e7a1888f68980b9fd99574f67193c190758cf978fa891c2c8f890e09fe83a325287c41e8807a51a89877f27dea62d6e9406290af155e7df3df5e25c8d55dbfd8925cf05e9a5999b8f651f7369e5016a4144f1f152f4d24ae034b68124b442c062e43c3d861421fec92405515b13ab933433701c37131940a9d251a72e42003b13e1db37a461cccca131a9011e41853594717f8c00a1596a9ac0b1f220d08249724069862f604ff16db
  | 6, 1 => 0xff57df3bfc607739fc2d4674fae0e4a4f690590af5d78a13
  | 7, 0 => 0x1515ef101455064213cca60e13525e14126ee6ee122b430411b2c03511212c4810e7060f10d0e741107ee1451058ad200f86a1250f69e99c0f5ad0bb0f3c9f4c0eeb83030e6fa2b50e68cf550e150fb00dd33b290d71b5260c4ff4620c451f2e0c33e2950c22cb6f0bb16cc90b86887f0b5a433f0b4e86960b37ca880b12708a0b0bcbd80ac3c2f00a899ff40a35e04f098f4acd097cf25e0969881f0935c21c08ff05a508b20ca80854b33408439c0e081f7bf406e6a5af06d8467d06795472061aca1005f64e7405b0d54a05a204e9056a0a6705566afd05356f3f046c56c704149159034829b80217f6ea01d9bbc601adefc00187ef960169a9a500e6e354
  | 7, 1 => 0x2cc663a72c76e7bc2c6869772c46766c2b895bc02adb17f52abb391d2aacedf72a6230c02a23f4e029c92c4f29af40fd290bafe228eb3d4b28e734462899f5ac28727a442839bed82831dca6282ad52b275bfc03268b5817267a268c265d7657260d67ab251ff9a024fc21ca24fb6460249ed592245a8f7723daaaca2378220f231151c222d2918721f97daf21e86689216f51192039438d1fbfa7491f4103751ebb6f221e2d3a7e1df2154f1d57e7e01caf01861cadccc41c9de1971c1b4f211c0f84c21b2429571af41d9e1a8af6b4190d62d6185335d217f3691517dd4f1617ac9467179f56e0175e0d31175808f0166030cc15d297c915c96317152e3375
  | 7, 2 => 0x425cbab841774a6941551bd74141bd0541108cbc40f0403b40d2088b4080d437406732c94019330d401444b73f8ec7693f5170263f0028873e9ab4e33e5784fc3e43a00d3dff59f23df1af803d7a46fc3cd24bcf3cabcc2d3c01a6cb3b997b553b8dcaae3b869eb03b8014423b56b80b3af7f12a3a7e856d399d831b3927368d390ca173390a1faa3878e26b381509df37ffac0337737a393734ec33370cfcf836ae2358367e6cc7365aa9d43652973f362166ce35d2ac59358a3eb3347ab70e3416267d33c743073315346132bdc416328181fc327dfa053151dea330b1fb2c305d900f2fd2803f2fcf205e2f3605002ea2529b2e2d98992cf1b2a32ceadf43
  | 7, 3 => 0x5b2e106e5b128f205a5679105a25d2055a08ae9e59fde2ca593190ac5821f3d6581f9309572a366257070c4f56522feb55e5f96d55cf124055be50ef556ef3b355672765555b6abc55170b405504e78254c5c3a1548a745e547e3fb55462dc165442c475543b92aa53b74a9a533f520a53387eaa52f73cc4527fbf775275ae0b5205269551ea0e2251bceae6517d032a507e270f502950cc4f594f494f39a49c4ec64ed34e04f6154d9dd3c94d9b1f0e4d7ce0cc4d5727714c37c6724b94d3bc4b4903c74a80849f49ba94ef4991c11b498c6bec48d02b7e48471d164794ab3d472c79c244c5664a446036eb436df6ca434e2aa442b07a5d428bfec142870bdb
  | 7, 4 => 0x746f14e673a2ad4573991b2e7347d38f7318b350730026f272011d0271f0a601713c407e70ec57cc70abd6ca708c04e0705a60a2703d20ac6f6568216f0905f06e93a4626e6c0d696de78ef06cdf75ad6c1d2efc6b7f01cc6a43689a6a40c5b769fa57be6931d89668fe19c4684c9adf67828600675cdf6967506bad67429e4466e9484066c92d0466b815de6620dbfc66028f3c65f834e664067e8a630a18df63052a89629c5761622c7885616d90ec610e0eaf6107235260fcf7895ff310fc5fd6473d5fc3ccf35f8e52905f57bf115f02e4255ef28c9d5e0501665ddd122b5dd98a345d1cc4d15cdf973d5c8581a55c6f7e7f5c6f06355c539b3d5bb27297
  | 7, 5 => 0x860495ee859514ce858ea4628550838c8530ccc1845e76be83bdb7d7836a64388327345183134f6282cf09478285c691828287ca82649a20823641d8822613d181e2ca1681bc82bc8141899c80e6c36080aa0daa805f0bad80564e057f9722d97f9565377f570ff07ea358697e7520ea7e6d32707e6409c47e0913087d6c15fc7d475ee27d13eaf27caee35a7ca9f5047c8e66227c049b887bd4fcb57b6994847b2246947ae76db0795538f878b2141b78af36c178a16cad7897571877f5cd5477e13310776d562d775bb9297747599876f2570576754d9d7671f94a76497d3375f567b075ae762f75a999bc7570a5497567283f7542640074ffc07c74f28f58
  | 7, 6 => 0x9d3bddb09d1e86679d1992669cc42ee09c5450049bd8e9f99b92527f9b86401d9b7673659b2c04f29ab5ef7f9a7afd2d9a5ec5f59a53094c9a383f6a99e6ba95999572f69966336f993a630598d13235989d3ad79886f9ef984822e496ec295d9555e7ed94f202d494a1bc98945e3438938157f192cbdb9a926ace63926503fb9254013c923af097919a97cf908c724c8fa854608f212ce38f1981a38f156fc48f0e14ce8ed7b53c8ebddac68eb24bdd8e8552348e1497698d32f1478d31ab898cafb00e8c97af848c0fcc978b4ea12b8b41456d8a4cadd08a36db3189f4e39d89e8d544883da61f883a1e28880cee8687ef607b878029b2875cc5a7875bae16
  | 7, 7 => 0xb2df2d80b2b73e45b20a6775b1d7143db11c225ab05e22f7b032edd5b00be1b8affe681aafc067caafa095e0af7c2f46af5c0aa0aecd5a69ae96cd4fae1cc239ad9295d5ace65a85ace5c96facc838f7ac5bd2c7ac523555ac124d99abb50135aba21d90aae116caa9f7b6cda975b853a964a337a92d13a9a8b2df49a830697da6d67604a67bea5ba6572f44a5ecd2b1a56f79faa55672b6a4d3afe8a4cde5cda4c2c051a401d783a3f43a8ba2d4b0bba2d128c4a2754b28a1d567b1a1c4a359a16d31e5a0801229a072a506a025aefe9f73db939f7181e09f2c1d989f07a1fc9ef5815a9ee5e36d9e176ecb9e103f359e0b91d79e0341399d4c36309d4562d0
  | 7, 8 => 0xca63322bc945605bc91b24fdc8df6f7dc87a1696c83d4718c80eac0ac7acca24c77d6521c73b7becc6e1bd74c6b2796bc68a93eac67ed741c639282cc579bcffc56630fac537b917c4b8d431c4b490a1c48ec169c45e17b7c3e25d53c3be417fc3246cf4c2c02331c27ba007c18604b2c17e92afc179a459c0f75b16c057779fbffe1095bfb67be1bf58a440bf4c849dbf198673bdd58315bda6d551bd67066dbcb84041bbc3745abb6cec2dba7e2584ba286b0cb9bf602db966b376b94cd0e8b89a4bd5b7abe818b77241e9b739b4d9b6b254fab6abc58db68289feb5e996d6b5af351fb57b861fb55bb435b5371cfab4098ec8b400a480b3dd09e5b30afdea
  | 7, 9 => 0xde50faa1de02e232dde397fcddddc3c0dd749ccbdd4c2fc8dd455094dd1950dedd17d239dc77b289dc420a23dc33cd8bdc198727dbbbd8b2db3a502fda4d867dd9c529f5d9b4fd8bd92a8695d7b762f6d7835ce7d74b9fccd723b091d682427ad66a4724d474f423d43ee6d4d4309aa7d40d082cd3e51f19d3c5372bd3ab63aad39c51fed2f117bfd2ba8ec5d275bea4d2514c02d240b5b8d202a09cd1d31f08d168923cd0f9b3c2d0af28cfd0a2f2ecd0463fbbd045cd86d0246889d01e5080cfcce651cfb91ec9cf7d6142cf5d67b2cf007eb0cefcf6b9ce860bb7cdd1fc9ccd77485ecd12cf75cc88d239cc669e25cc517cf3cbaf31f0cb214f4fcac3a190
  | 7, 10 => 0xf4c3c61ff463534cf44badfaf3d04a6df3a93316f3667ca4f30a39aef2f19ae5f2daaa8af264f621f23d4da3f1b8b942f0ba8f5eefeb3a30efd50b66ef7bc3b0eefe3d26eecfa477ee5c41c7ee163b0aedb1d2a7edab5e4fed853575ed828e9eed7f06a7ed4a3ecaec1a5c24ec0c0acfebfe8fefeba62559eb7a9e3eeb7388ebead38ce1ead1ba51e9d2a346e9a35f3de95de944e7c77049e798ba22e776c717e744fa7de64b1501e5eb0704e5d3c32de5abbc3ae592816be563cd62e552b63ce50ca3d8e500e72fe42a3de0e4205b86e3f39ebbe3e840e8e3a2571ce27107e0e243d4c0e23d0160e13de105e0e9f8b1e02fe6a6e02c7275df7e4a35de5dd1ff
  | 7, 11 => 0xffcb5020ff68985bfeae8263fe6a0aaffd9c6aa0fd8d0b63fc84f220fc6db308fc09642efbccd141fb9fd784fb0291e7fa7ee474fa6d2ca9fa06cc4ff9bdfba6f9bce6f2f95ab0a2f8b68fc1f84907b6f8029c7af7e6c98af7daad3ff7aedcd5f780c77cf77334bbf6be1b59f65f197bf64e45d9f54e4889f51b9b1bf4dc82a0f4c404da
  | 8, 0 => 0x1b7a5e6c1b5611741afe2ed51ab270b81a69146e19cec221191da05119056fde18f6971718d249fc188644d018275124182316f117beeb92179e92531783eafc174d886415ecdf7b15c9f8f414e4c63813e03d4013b9b2991398ef501363b45d13525e14134d6fbe13172ba7127e0843120d0f3e12034bf411aa665d1134d98b10cf47f7100ddd37100673930fd78a7a0ebf39420dc84fe20c5d09e50c51f0e90c3965cf0b907baf0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c156507e8d250072f7f9a06f8520304c06354048b09aa03c5ab7203adfa4202c61e3b02b2e7c0029f3d0302794b78021425eb01dbcf080163536b009a68d500672439
  | 8, 1 => 0x3918c5e238b598033878e26b379bce5137839df33758d8c13740a3f836703f89360b2631351f28e734a6bbf3348ca959346eef693415ef49340a2dc333fa8a6f3380ffa732a3cb593271372f32624d2e326090e2321af598316461b03158e5f730bd70412efb36e42eeb9d9e2ee480802ecb0af82e8161812e4ff8b42de250752d5db3a82d137bb42b7606152b61d0852adb030f2a4383fa2a23fcd82a134ad9299e18fb292cd5a028f77bf628d33cda283e12892770017727335ae82629e4ba25050bbd24582c8423d4433c22cbe4a522643afd224ab5592227758f21f21be521b1134020d53b2f20d44a151f598dcd1e7a9e281cf51ab41c8ec7671bfa5e07
  | 8, 2 => 0x551bf51d53af9a6d535bbafb52f4ce4052c7434051e8ca485193eedc4fd860234f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d4d1ae64d2c78994c976bcf4c52afd94c197ce34beff0934bda97b44bc1e32f4a80849f49e3d24e49ae78a44982a83a48812873485d335648262bfc47aa86504747e7a84729fcca460f732745c4a49d454ab35b453a4809451304ac44cc331244a1f9124464ac9d426ce2424210a9cf41bf3ebf41bedf38416b83fa41579f7d4129e34b40bb73743fb6052e3fa2db913f565a033f3c68383ed3e4373eb9d19d3ea9d6383e70b6583d6ce5633bef7fd43b860e3b3b772aa23b6203c23b20111c3ac240543ab90383
  | 8, 3 => 0x73f2d57473d6544573c806ee739aba4d737e3fee712eded3705be07b702538916fbcfbd86def1a866ddf9bf86db13d6a6ccba2d86c3fb0cc6c2af9786be59fe46bc50eb06ba28d866aad1ab56a9ca6ba698745fb67c38335679d2e7c66e9ba7566a83bea66a00faf6684927765c297b665ac0cb865a3f96a65a07173649819886388f31c62f4f7ad6256236e6252acaa61cbcfb861c4ca0961aab76f60de9ed75fe8db155fcb7c025faa0f485ed814615ec4e5225e76f40d5e46c38d5e10b92b5d85382e5d2e0ea45d2be6265d220a4f5cf92bd15c09abb45b104e755abc8ed05a3189ca58afec95583a9aa15759a0dd57273c3756bc14ea561caa3e55802c59
  | 8, 4 => 0x8d8d8c8c8d3fc2168cf5db518c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b46ae338af104c38abc432d8a4cadd08a31c075891d8b7389162207890870db88e0c85d887d9a7e878f7c00875e0a18873abcfc869920c38679d8ee863e8dca84554d6183eba4b28379858d82912c53815e91d780bf2f2980761e008059a2527ee8f9c37e439ce07e3c34dc7e29734e7e22d36f7dd906fd7dbe67387cc8d37b7caee35a7c64df8a7ba151157b71e4607b6994847b4f81ea7b0410d47a915ed17a5260d57a4a86af79eed83c79eac4a479925e63796de2c7781bbe88771805597703944876cfed2f7656ba3b75ae762f75a3384474a65cec7433b9e77432ac4a74202eff
  | 8, 5 => 0xabd1ae2fabb93d63aba938e9aba80171aba72f48aaab0016aa57ed2baa2928b5a9167427a8adeb37a8836763a7325707a6c36e48a641cd3da5131d6fa50c4a0fa4c972f6a4a1cf37a3bc95ada3a5a005a2dc573ea2bcd0bba2856c09a22ad984a12d1aaea1227608a01ea3699fdffdca9f7083209d5b9bb69d5b548d9d4346a79d1ccf2c9c8471599c702a6a9c5450049ac5a49b9a24df759a1ae87b99f3538199eba47299d191d8999d40fd98a02c33986b230f9856c76d976cea5a973ed5bb971b78fa969dce76943c37c09430861d93ef512a9315886a9258643392271bc3919acc22916cbbed90f3b9b0904481bd903fd50c9016997d8f7e85b78ea61734
  | 8, 6 => 0xcc5e2bf6cb9ed109cb61fcc4cb56f0a8cb078035caada87dcaa8a944ca6f605dca247a61c93813c2c749d4ecc5abd254c57678aac4d96a24c4c3a943c35c2706c31a71ffc2e1d632c267a10bc25b793ec2054b3fc1c7c6d9c1162fb5c0277fcec01f313fbf05185fbea0b357be91cc00be11b714bda79e73bd0b56b6bceb6dddbad1e529bac266c8ba7e2584ba5dd02cba193071b95728e1b917cd8fb8a6039ab89cf869b88be143b7f3667ab78bf1b0b7304f88b6e81122b6d8d75bb6cc9902b54ee1f2b38bd90ab3415c51b2eae545b2de2e72b2716118b1b9b89cb1aaea36b1979858b12b8a76afe6373aafb0dd90afb0ccd5af890e33ac857047ac0707d9
  | 8, 7 => 0xebba85faeb9a0147e9ece1f0e9c11186e9b0e5b2e955a311e7b46f4be7a23e5ee646e807e548998ee5439b84e4ee52bee43e99c8e3db6be9e27ec387e0ad28e6e06c94e1dffc3c88df7e4a35df333469deea97d0ded08536dec9a6b6dd2676c2dba22175db9cc1d4da117184d980a4dad953f517d92f797bd909a4cbd8bf007fd7e537bfd7db7475d76b586dd7575791d74a8cf3d744e4e4d7244ef1d702bf77d6324223d6069045d56a2110d53e2f9dd513ef94d4a2d4acd49761c3d4289873d4029aa7d303e22ad2ef3c3dd2e7ae7fd2353266d22a196ad170931fd0a58c92d051f780d040fdd5cf7e006acf2a06eacdd866edcd8669b3cd75390ecd3d5fe9
  | 8, 8 => 0xffa1947eff8781e4ff59cf87ff26a433fe1aa226fe02d276fde618fefd6c77f0fcfd74c7fc53be82fbd7cab9fbb7c077fba678c4faea3f8cfa3b72c5fa0434e2f889789af80e543ff7e6fda7f7705476f6968bb6f5fca222f5d284e5f52ca743f4ea3e47f4e5aef1f4d26aa8f4a87c20f43ab31cf2d80fa1f1714c2bf16dda4df1551f9cf0fd7c3cf0fa02bdf0c94cbfefd70c9eef56e089ef463ff4ee5c5056ee43f5cfed235708ec02065c
  | 9, 0 => 0xf4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956eac905a35aa83b7faa11191f490a7af9c904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f36451755fe34d8b8bdc4328eb013dd5d1c136c21e2330be63352efa42272a92cbe429b90324227957f7120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa0000ffffffffff00ff00ffffffffff00ff00ffee0000faea0000ffee0000faea0000ffccffccf0c0f0c0ffccffccf0c0f0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0x55555555555555555555555555555555ffccff00f0c0f000ffccff00f0c0f000ff00ff00ff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffffff00000000ff00ff00f000f000ff00ff00f000f000eeeeeeeeeaeaeaeaccccccccc0c0c0c0ffeeffeefaeafaeaffeeffeefaeafaea
  | 0, 2 => 0xffff0000f0f00000ffff0000f0f00000ccccccccccccccccccccccccccccccccfffffffffffff0f00000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffcc0000ffcc0000ffcc0000ffcc00000000000000000000ffffffffffffffff0000000000ff00ff0000000000ff00ff003300330f3f0f3f003300330f3f0f3f
  | 0, 3 => 0xfffffffff0f0f0f000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ff00ff00f000f000ccccccccc0c0c0c0ccccccccc0c0c0c0ffccffccffc0ffc0ffccffccffc0ffc0fffffffff0c0f0c0fffffffff0c0f0c0ffccffccffccffccffccffccffccffcc
  | 0, 4 => 0xffff0000aaaa0000ffff0000aaaa0000fffffffffafafafa0000000000000000ffff0000ffff0000ffff0000f0f00000aaaa0000aaaa0000ffff0000ffff0000cccc0000cccc0000cccc0000cccc000000000000ffffffff00000000ffffffffffff0000fafa0000ffff0000fafa0000ffff0000ffff00000000ffff0000ffff
  | 0, 5 => 0xffffffff00000000ffff000000000000ff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ffffffff00000000ffccffcc00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00033ffff0033ffff0033ffff0033ffffffffff00ffffff00ff00ff00ff00ff00aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 6 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8aaaaaaaaaaaa0000aaaaaaaaaaaa000000330033003300330033003300330033f0f0f0f0f0f0f0f0f0f00000f0f00000000000000f0f0f0f000000000f0f0f0fcccc0000c0c00000cccc0000c0c00000ffffffffaaaa0000ffffffff00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 7 => 0xffff0000ffff0000ff000000ff000000ffccff00ffccff00ffccff00ffccff000000ffff0000ffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffaaaa0000ffffffffaaaa0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 0, 8 => 0xffccffccffccffcc0000000000000000cccccccccccc0000cccccccccccc0000ffffffffaaaaaaaaffffffffaaaaaaaacccccccccccccccccccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ffff00f000ff00f000ff00f000ff00f000aaaaaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0ffff0000f0f00000
  | 0, 9 => 0xffffffffaaaaaaaaffffffff0000000033333333333333333333333333333333ffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffff00ff00ff0fff0fff00ff00ff0fff0fffffffffffff0000ffffffffffff0000ccccffffccccffffccccffffccccffffffffffffffffffffcccccccccccccccc
  | 0, 10 => 0xcccccc00cccccc00cccccc00cccccc00ccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffff0000000055555555000000005555555533333333333300003333333333330000ff00ff00fa00fa00ff00ff00fa00fa00aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccc8888cccc8888cccc8888cccc8888
  | 0, 11 => 0x33330000333300003333000033330000ffffffff0f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 12 => 0xcccccccccccccccccccc0000cccc0000ffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffee0000ffee0000ffee0000ffee0000f000f000f000f000ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa0000000055555555555555550000000000000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 13 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffccffccffccffccffcc0000ffcc0000
  | 0, 14 => 0x55550000555500000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0f0f0f00000f0f00005555000055550000555500005555000033333030333330303333303033333030ccccc0c0ccccc0c0ccccc0c0ccccc0c0aaaaaaaaaaaaaaaaaa00aa00aa00aa00cfcfcfcfcfcfcfcfcccccccccccccccc
  | 0, 15 => 0xff00f000ff00f000ff00f000ff00f0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffffaaaaaaaaaaaaaaaa0000aaaa0000aaaaf0f0f0f0f0f0f0f00000000000000000ffffff00f0f0f000ffffff00f0f0f00055555555555555555500550055005500
  | 1, 0 => 0xffccffffffccffffffccffffffccffffffffffffffffffffff00ff00ff00ff00cccccfcfcccccfcfcccccfcfcccccfcfaaaaaaaaaaaaaaaaaaffaaffaaffaaffff00ff00fc00fc00ff00ff00fc00fc00fffffffff0f0f000fffffffff0f0f000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000
  | 1, 1 => 0xccccfcfcccccfcfcccccfcfcccccfcfcaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300ff33ff00ff33ff00ff33ff00ff33ff00fffffffffffffffffffffffff0f0f0f0aaaa0000aaaa00000000000000000000ffffffffaaaaaaaaffffffffffffffffccccffffccccffffcccccccccccccccc
  | 1, 2 => 0xffff0000ffff0000ffff0000ff000000ffffccccffffccccffffccccffffccccaaaa0000aaaa0000ffffffffffffffff555555555555555544444444444444440f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffccffccffccffccffccffcc00000000eeeeeeeeeeeeeeee0000000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 3 => 0x5555555555550000555555555555000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 1, 4 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff0fff0fff0fff0fff00ff00ff00ff00ffffffffaaaaffffffffffffaaaaffffffffffffff00ff000000000000000000003300000033000000330000003300003333222233332222333322223333222233333333333333333333000033330000
  | 1, 5 => 0xfffffffffafafafafffffffffafafafacccccccccfcfcfcfcccccccccfcfcfcfffccf0c0ffccf0c0ffccf0c0ffccf0c0aaaaaaaaaaaaaaaafafafafafafafafa00ff00ff00f000f000ff00ff00f000f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffffffff00000000
  | 1, 6 => 0xffffffff55550000ffffffff5555000055555555555555555050505050505050ccccddddccccddddccccddddccccdddd0000000055550000000000005555000000000000555555550000000000000000aaaafafaaaaafafaaaaafafaaaaafafaffffffccffffffccffffffccffffffccaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 1, 7 => 0xfffffffff0f0f0f0fffffffff000f000ffccaa88ffccaa88ffccaa88ffccaa88aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ffffff00ffffffffffffffccffccccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888
  | 1, 8 => 0xffffffff55555555ffffffff00000000cccc0000cccc0000ccccccccccccccccffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffff55555555555555555555555500000000
  | 1, 9 => 0xf0c0f000f0c0f000f0c0f000f0c0f000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00f000f0003333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0f
  | 1, 10 => 0x5555555555555555555500005555000055555500555555005555550055555500003300ff003300ff003300ff003300ffaaaa0000aaaa0000aaaaaaaaaaaaaaaaffccffccffcc0000ffccffccffcc00003333333330303030333333333030303000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 11 => 0xfafafafafafafafafafafafafafafafa00003333000033330000333300003333ffffffffccccccccffffffffccccccccffeeffeeffeeffeeffeeffeeffeeffeefffffffff0f0f0f0fffffffff0f00000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 1, 12 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffccffccffffffffffccffcc
  | 1, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeeff00ffffff00ffffff00ffffff00ffffffffccccffffccccccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff0000000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaa
  | 1, 14 => 0xffff0000ffff0000f0f00000f0f00000000000000000000000000000ffffffffffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000fffffffffff0fff0fffffffffff0fff0ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 1, 15 => 0xffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefeff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000eeee0000eeee0000eeee0000eeee0000
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0f0000ffff0000ffff0000ffff000000000000fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ffffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333
  | 2, 1 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa
  | 2, 2 => 0xffffffff0000ffffffffffff0000fffffafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00fafafafafafafafa000000000000000000005555000055550000555500005555fffffafafffffafafffffafafffffafa
  | 2, 3 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa000011111111111111111111111111111111000000000000000000ff00ff00ff00ff
  | 2, 4 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000
  | 2, 5 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x1850260400284806050081d40a010384400a030281c2000501814020f00280c0a0e03801416020083400a0302804000c505814140900280c0a0800801406010381800a030280408005
  | 6, 0, 0 => 0x2c420a0b01c00c000a02c0a0d048018000b068742c071030001605008341e0060000c28050c01000c000581414160f8318000b09834081e0030001605070340e0060000c0a010e81c00c00018143816038018000b0282836000630000614028680e0060000c32050c01c00c00018500a010380180012018500a1803b0001617068580e156
  | 6, 0, 1 => 0x2c1a1d020a800c000a02c260d020018000b098a43a07003000161306874500060002c4e130687400c000902c0a010681d8000b02828360f00300006050c0040e0060002c0a0a0b01c4cc00058941a160387d80012058901a1d11b000160506874120060000c28180381800c00058141a0708001800030a0142607003000260d0e81044006
  | 6, 0, 2 => 0xc0a18038cc00c00058141432038018000b09834560400300016050506c08006000c40a0d0e88c00c00058041a070300181613068ac0e0016b800161705058080060000c28050c00018c00018140216038018000b068c02c07003000240b0282836076000bc5c1d0b01c5ac00028b01a2b038018000b028041a040030000003028040e005
  | 6, 0, 3 => 0xc4780d0e8585ac00058ec1a2b038018000b028041a00063000162406874460060004816130687408c00018500a18078018000b028342c071d30001605040041a006000e416130687400c000584c1a1d1c0018000b0506c0e060030001605050dc0e0060002c260d0e8d800c00018500a071a801800030584c3a040030005e0d1a0580e2d6
  | 6, 0, 4 => 0xb1707446040030001640068580e2d60002c7c3f0e81c00c00018500a3e0380180014028600e11003000163d068742c076
  | 7, 0, 0 => 0x5016050688c08007000141a230387844007000481605068742c4c70002c0a4b0b01c66007001281613068740e007000343a490381844007000481605120343a1670002c0a0d0e9200e4770002c0a0d0e9180800700048160d0e8580806700114163c068742c2d70002c0a1d2201c860070002c0a420e88c0e0070002c1a1d038d40c0070002c0a27068744600700104280b028342c007
  | 7, 0, 1 => 0x2c1a1d0b1540c0070002c0a0d0b078a800700048280b028340e4e70002c1a07270780c0070002c0a0d0e81ca60070002c0a13068ac0e007001289e05068742c007001141605290742c0070002c780d0e858a22d70002c1a1d2801c0c007000141a1d02138440070013c1605068749c007000501605068580e157001340a0d0e8580e0070011416050e88c86007000481605068ac2c077
  | 7, 0, 2 => 0x2c0a0d0d81c66007000481605069602c07700048280b028580e4370002c2c070f10c0c0070002c0a01068580e0070002c0a13068741e007000501621068580e0070002c780d0e88c0e2d7000143a160210c440070013c16050e85886007000343a23038184400700050160505058000c70000c280d0b01c0c0070002c1a1d2b81c0c0070002c0a0d0e9580e007000e416050c0343a007
  | 7, 0, 3 => 0x2c300d0e83c0c0070002c0a0d0e83cbe0070002c1a340b01c0c007001041605068742c007001781605068581e0070002c0a0d0e924080070002c0a1806874005d70002c300d1581c0c0070002cb80d2d858080070002c0a0d2d0580e1f70002c1a1d0b018a80070002c300d0e9300c0070005016050c034000c70002c0a18069640e0070002c0a180683c3c0070002c0a3e0687408007
  | 7, 0, 4 => 0x2c0a0d0e99c000c7000501605170580e0070004816050c0343a0470002c0a0d0e8580e1570004816050e858860c70002c780d0e8580e6670002c0a650e8580e0070002cc818068740e007000481605318742c0770004816050687488077000343a1626018440070002c0a0d0e910c4007000141a16078784400700050160506858006170002c1a600b01c0c007000481605068749c0c7
  | 7, 0, 5 => 0x2c1a6a0b01cd20070002c1a160381866007000480a0d0e85808227000489e0b028343a1670002c0a1d1183c86007000141a1d038d4440070000016050506c0e0060000c16050c01c3c0070002c420d0e8580e0070002c0a68068740e007000501605068580e2670000c1605098740e0070002c780d0e8581e2d70002c0a0d0e9889c007000488a0b028343a237000343a160781844007
  | 7, 0, 6 => 0x2c0a0d0b1c43c0070002c0a270e858860070002c0a0d0e9c00e0070002c0a1806874a80070002c0a40068580e0070002c0a0d0b1bc3c0070002c0a0d0e858dc007001b41605069b02c07700050160d2481c0c00700104240b028342c1e70000c16180e81c0c0070002c0a0d15858080070002c0a420e81c9c0070002c0a27068749c00700048160d0b01c3c06700048160506874d6077
  | 7, 0, 7 => 0x142c070f10c440070002cb80d2d858ec00700050160d1181c0c0070002c1a1d0b1bc0c0070002c0a0d0b01cea00700104240b068742c0670002c0a1d0397c860070002c0a0d0e88ce80070002c1a1d2301c0c0070002c0a0d0e81ce60070011416050e9388600700014302c068740e007000501605068109c0070005016050686c1e007000141a0727078440070002c0a0d0e9c81e007
  | 7, 0, 8 => 0x2c0a0d0e88cec00700014300d0e83c440070002c781d0b01c862d70002c0a0d2481c3c007000742c072181844007000141a340b01c440070002c0a0d11878000c70002c1a1d24818000c70002c0a0d0e8580e26700014300d1581c440070002c0a3e0681c3c0070002c780d0e81c9c2d7000343a0727018440070002c1a1d0b1c40c0070002c0a0d2c058080070005016050b01086007
  | 7, 0, 9 => 0x2c0a0d2c81c6a0070002c0a0d2d058087a70002c1a1d2481c0c00700050160d0b1300c0070002cb817068580e0070002cf205068580e00700048160506874460f70002c1a1d11818000c70002c0a0d0e858f00070002c0a0a0b01c660070002c0a0d0e85800777000481605068742c6270002c0a0d0e910080070002c0a0d0b1443c0070002c7c0d0e81c0c007000141a600b01c44007
  | 7, 0, 10 => 0x481605210742c077000481605138343a167000145e1d0b01c860070000c28050c0740e00700050160d0b03c0c0070002c0a1d0b01cfe0070002c0a0d0e88cfc007000501625068580e0070002c1a1d0b1440c0070004816050c0340e1e70005016053e8580e0070002c0a0d0e86c1e0070002c0a0d0e9f00e0070002c0a180681c66007000481605098343a0770002c1a1d0b018f6007
  | 7, 0, 11 => 0x2c1a16020780c007000501605418580e007001141621068742c007000481618068740e067002081605068580e0070005016050681c6a0070002c0a0d0e85800817000481605068740e5f7000141a1d0b01d0000700104160506874460070005016050508c0e007000488a0b028343a4e70005016050d81c860070002c0a1d3901c8600700048bc0b028342c077000481605068742c287
  | 7, 0, 12 => 0x2c1a2b0b01c0c0070002c1a1d0b1300c0070002c0a87068740e0070002c0a0d2c8580e007001042405068742c2270000c2805430580e007000481a1d0b01c0c22705860260d0e81c002d80002c0a0d0ea140e0070002c0a0d0b1303c0070002c0a1d0793886007000488a0b028742c4370002c0a0d0e8590800700048280b028342c047000480a0d0b01c3c22700104240b028601a1d7
  | 7, 0, 13 => 0x2cc80d0e8580e0070022c1605068580e1f70002c0a1d0d81c860070002c0a1d0b1d086007000501605050581e007001141605170742c00700050160d039380c0070002c0a0d0e88c008a70002c0a0d159200e0070002c4a0d0e8580e0070002c0a0d0e9d09c0070004816050e88c0e43700224240b028343a1670002c0a0d0e99ca20070002c1a1d4401c0c0070002c0a0d0e8d4000c7
  | 7, 0, 14 => 0xc280506858000c70002c0a0d0e95c000c700048280b02834360770002c0a0d0e88c0061700048160506874e40770002c301306874080070005016050c0341e0070002c0a0d0e81d1a0070002c0a0d27078000c7000147c0d0e81c44007000480a2f068742c0770002c1a580b01c0c0070005016160390c0c007001141605068742c2670002c0a0a0e88c0e0070002c0a8c068740e007
  | 7, 0, 15 => 0x2c0a18068ac000c700114160d0e9240c0070002c0a2e0e88c0e007000481605068741e4e70002c0a18068103c0070002c1a1d27018000c7000481690028343a1670002c0a160f10c000c70002c0a130687408007000141a1d2481c440070002c0a0d0e9d89c0070002c1a1d4781c0c007001701a5b0b01c440070002c0a0d0e9186c007000141a1d11888000c70002c0a0d0e8591c007
  | 7, 1, 0 => 0x2c0a0d30058000c70002c300d0e8100c0070002c0a92068740e0070002c1a5a0b01c0c7a70002c0a0d0e810be0070002c0a0d0e9f89c0070004816050e8581e4370002c3a1621818000c70002c0a0d1a058000c700178160506858080070002c0a0d0e858aa0070002c0a0d2d058fc7a70002c0a420e9c80e0070002c1a1d2201c0c0070002c0a0d0e9200e9170011416050688c3c007
  | 7, 1, 1 => 0x10416050e85886007000343a1602018440070013c160d0e8580c007002541605068742c0070002c0a0d0e85928007000f05e0d0e8580e2d70005016170685808007001041605068749c0070005016050501c9c0070002c0a180681d260070002c0a18068749800700114160d0e88c0c007000141a1602078440070002c0a0d0e99c1e0070013c1605068583c007000480a18068740e227
  | 7, 1, 2 => 0x2c0a0d0e859320070002c0a0d0ea600e007000481605068583c0c70002c0a0d0b0cc000c70002c0a1d11810860070002d2e0d0e8580e007001042414058141a1670002c0a0d0e88c6c007000141a2b0b01c44007000141a1d0b1304400700048280b068580e0670002c260d0e81c002d700048160506874360770002c780d0e858082d70002d2c13068740e007000481605068742c747
  | 7, 1, 3 => 0x2c0a0d0e918000c700048160d0e8580c0c70005016050686c080070002c0a0d0e9c8080070002c1a5b0b01d3c0070002c0a3e430740e007000e416050687446007000141a580b01c440070002c0a0d0e8593a0070002c1a1d249300c007000481605068742c7670004816050e81c9c4370002c0a0d0b01d380070002c0a0d0b01d360070002c0a9a068740e4770000c16050c074000c7
  | 7, 1, 4 => 0x501605069240e0070002c0a1d3381c860070002c0a0d0e95cde0070002c1a1d119300c0070002c0a0d0e81d400070005016050688c000c70002c2e0d0e858080070002c0a0d1183c3c007001141605068746a007000481605068580e1e70002c1a1d2483c0c0070002c0a0a0e81c9c0070002c0a0d0b1883c00700000161306874080060002c0a0d0e8593e0070005016051f0340e007
  | 7, 1, 5 => 0x2c0a2e0e81c9c0070002c0a27068583c00700104240b028343a16700048280b028282c077000143a1621888000c70002c1a1d1183c0c0070002c0a1d0b10c0061700048160d0e8580e0670002c1a1d0b1880c0070002c0a0d0e81d440070002c0a0d0e81d420070002c0a130681c3c007000141a1d27088000c70002c0a0d0e88c005d7000481605068742c7e70002c0a0d0e93800617
  | 7, 1, 6 => 0x48160506874460470584c1a1d0b01c002d80002cb80d2d858000c700290160d0e8580c00700048280b028601a0770000c0a0d0b01c660070002c300d038780c0070002c0a3e06874000c70002c0a0d0397c3c0070002c0a860e8580ea37001141605069383c00700014300d0e810440070002c260d0e81c0c0070013c16050c0343a007000141a5a0b01c447a70002c0a0d0b0a03c007
  | 7, 1, 7 => 0x2c0a0d0e86c08007001155005068742c0070011416050c034560070002c1a1d0397c0c0070006416050c0340e00700114160d0e9380c0070002c0a0d30058e200700178160d0b01c0c0070002c1a1d0b0a00c0070002c841d0b01c0c0070002c4e0d0e8580c0070002c0a0d0e924000c70011416050b078860070029c16a6068742c077000501605008340e0070002c0aa50b01c3c007
  | 7, 1, 8 => 0x2c0a2303878860070002c0a0d1581c6a0070002c3a490390c0c0070004816050c0343a0c70002c1a3f0e88c0e0070002c0a0d0e9240e007001141605069802c0070000c28050688c0e007000501605068589800700114161d0b10c0c007001141605068d02c0070002c0a0d550580e0070002c780d0b01c3c2d700050160d0b0100c0070002c0a0d548580e007000342c070f01844007
  | 7, 1, 9 => 0x480a0d0e858440c70002c0aad068740e007000481605068742c6170002c0a0d0e83c6a0070005016050d0340e0070002c0a0d1a058a20070002c0a0d0e88ca8007000481605050742c0770002c0a1d02138860070002c0a0d0e9c8ec00700048160506ab03a1670002c260d0e858080070002c0a0d0e858ba7a70005016050b01d5600700048160506874ce0770002c0a0d0e8d89c007
  | 7, 1, 10 => 0x2c1a1d3901c0c00700050160506938000c70002c0a0d079383c007000e416050e85886007002bc1605050580e007000bc1a1d0b01c0c007000488a0b028342c1e7000481605170742c0770002c0a0d15858000c7000e41605068749c0070002c0a01068740e0070002c303b068740e00700050160506ab80e007000145e0d0b01c3c0070002c3a230390c0c0070002c0a0d0e0580e007
  | 7, 1, 11 => 0x614028600e00600014260d0e81c440070002c0a1607878860070002c0a0d0b01d260070002c0a0d0e858980070002c0a24068742c0070002c0a0d0e938005d70002d6213068740e0070002c1a1d0b2c00c0070005016050505808007000141a1d1183c440070002c0a270c0343a0070000c2805068581e0070002c0a0d0e95c1e0070002c1a1d261380c00700050160d0d81c0c007
  | 7, 1, 12 => 0x2c0a0d1181c660070002c0a1d0b01d560070000c16050e81c6a0070002c0a18068ac1e0070002c780d0e99c0e2d70002c0a1d0b10c005d70005016050c0340800700014300d03878440070002c1a1d079380c0070002c0a18148740e0070002c3a162610c0c0070002c780d0e8585a8a70002c0a0d0ea200e007000488a0b068742c0670002c0a0d2c058000c70005016050b10c000c7
  | 7, 1, 13 => 0x481605068742c3670002c0a0d0e910000c70002c0a0d0b1d03c0070002c0a0d0eab80e0070002c0a0d0e85800b370002c7818068740e2d700048160506874084e70002c0a0d300581e007000601a1d0381844007000141a1d0397c440070002c1a1d0b2c80c0070002c3a160790c0c0070002c0a0d1a0581e0070004816050688c0e1e700048160d0e9240e06700014841d0b01c44007
  | 7, 1, 14 => 0x5016050506c0e00700114160506874920070000c28050681c9c0070002c0a0d0e88ce2007000f01a1d0b01c442d70002c1a1d0d81c0c0070002c1a1d0b1d00c0070002c0a0d0e99c0800700114165c0696c2c0070002c0a0d0e88cde0070011416051f0343a00700104240b028343a2370002c0a0d2d058f40c70002c782e0e8580e2d70004816050e8580843700048160d0e88c0e067
  | 7, 1, 15 => 0x481605068581e1e70002c1a160f018000c70002c0a0d0e938a80070002c0a0d0b03c66007000143a230390c440070002c4e0d0e96c2c007000145e18068740e0070000c16050c0ac0e007002dc1605068742c0070002c0a0d0b1d83c0070002c0a0727078860070002c0a0d0e8596c0070002c0a0d0ead40e0070002c0a0d0e8596800700048720b028343a1670002c0a1d2801c86007
  | 7, 2, 0 => 0x48160d0e8581e0670002c0a0d0b1f83c0070002c0a0d0eae40e007000481605068742cb870002c0a0d5701c660070000c28050c0580e007000500a0d0b01c220070002c0a1d0b10ca8007000488a0b028601a1d70002c1a1d0b1d80c0070002c3a072710c0c007000481605068742c5d7000145e2e0e8580e0070000c16050c0741e00700048160d0e8589806700048280b028342c0c7
  | 7, 2, 1 => 0x2c0a0a0e86c0e007001141605068ac2c007000641605068580e0070002c0a0d2c058de007001780a0d0b01c66007000501605098340e007000141a1d07938440070002c1a1d0b1f80c007000481605068740e357001041605068583c0070005016050688c1e0070002c1a16038780c0070002c0a0d0e88ca20070002c0a9a068ac0e0070002c0a0d0e9181e0070002c0aba0e8580e007
  | 7, 2, 2 => 0x4816050681c9c1e70002c0a0d0e8597a0070005016050681cbe007000e57805068742c0070002c0a3e068741e0070002c0a0d039386600700048160506874a00770002c0a1806874e80070002c0a0d0e859760070002c0a0d0e92498007000501605210580e007000143a160790c4400700104160d0e8580c00700050160a0b01c0c0070002c0a0d118103c0070002c1a1d248100c007
  | 7, 2, 3 => 0x2c0a1806878000c70004816050b01c3c4370002c0a0d0e88c98007002fc1605068580e0070002c0a1306874000c70002c0a160390c660070002c0abe068740e007001141605069602c0070002c0a0d0e9241e0072282c0a1806874002d8000480a0d0e88c0e2270002c1a1d118100c007000480614028342c07700048160506874ae0770002cb80d2d8581e0070005016180681c0c007
  | 7, 2, 4 => 0x2c0a1d2301c860070002c0a0d0e9c49c00700254240b028343a1670002c0a0d0e97c000c700048161d0b01c86067000481605068d02c0770002c760d0e8580e0070002c0a0d0e9bc9c00700178160506858000c700050163c068580e2d70002c0a0d0e8598000700104240b028343a4e70004816050c03456077000481605068742c54700048160d0e81c9c067000141a1d0b1d044007
  | 7, 2, 5 => 0x310163c068742c0770002c0a0d0e81c54007002901605068742c0070002c0a1d0b01d86007003081605068742c0070002c0a0d0eb040e0070002c1a1d3381c0c0070005016051181c86007000141a160f088000c7000481605069802c0770002c0a0d0b078006170002c0a0d3801c3c0070004816050c0343a0f700104240b028742c4370002c0a180e81c220070002c300d0e818000c7
  | 7, 2, 6 => 0x2c0a0d0b01d907a70002c0aa50e8580e0070010416050c0343a0070002c780d0e8585a0c70031c1605068742c007000480a0d0e8581e227000343a1603088000c7000481605068758c0770002c1a1d0b018006170000c16051f0740e0070002c0a0d0e8580ec57000501605290580e007000143a072710c440070002c141d0b01c0c007001141605069682c7a70002c0a18008340e007
  | 7, 2, 7 => 0x2c0a0d0e8599c007000481605068580e3370002c0a1d2481c8600705814300d1581c002d80002c0a0d0e8599a007003301617068580e0070002c0a0d658580e0070002c0a0d0e9449c00700114160d0b0780c0070002c0a1d1190c000c70002c780d0e88c08007000501605650580e0070002c0a0d0e81d920070002c5c1d0b01c0c0070002c0a0d0e8106a0070002c0a0d158581e007
  | 7, 2, 8 => 0xc280506858080070002c0a0d0e95c080070002c0a3e06b3c0e007002241605068742c0070005016050686c000c70002c0a0d021383c0070002c0a0d0e9c8000c7000501605258580e0070002c0a0d2c0581e0070005016050b03c860070002c780d1a0580e2d70002c1a49038780c007001040a0d0e8584400700048060b028603a0770002c780d0e8580e2d70005016050683c9c007
  | 7, 2, 9 => 0x2c0a18068ac080070002c0a0a0b01c001f7000480a0d0e81c9c2270002c1a1d021380c007000481605068742c7170002c0a16020788600700048280b0283446077000481605068742c6f70002c1a23038780c0070005016050681da40070002c0a0d0b0d83c0070002c1a1d0b01da22d70002c0a0d0e859a0007000481605068748c077000141a1d11810440070013c16050687446007
  | 7, 2, 10 => 0x2c1a1d0b0180081700014300d0e888000c70002c0a0d2d0581e7a70002c0a180687400617000480a1d0b01c86227000e41605068583c0070002c0a2e0e99c0e0070002c3a160210c0c0070002c0a0d1a058080070002c0a0d0e85960007000145e0d1a0580e0070002c0a0d0e9309c007000501605068583e0c70002c1a1d0b0d80c00700050160506858e80070002c0a0d0e9101e007
  | 7, 2, 11 => 0x11416050c0343c007000001605008340e0060002c0a0d0b078005d7000c40a0d0e858002d70004816050687492077000e4160d0e8580c0070002c0a17050580e0070002c1a16260780c007001141605098343a00700048165c0696c2c07700048160506874460c70182c0a180e81c002d80004816051f0343a0770002c0a1d0b130860070002d2005068742c0070002c0a0d3005808007
  | 7, 2, 12 => 0x2c0a0d0e81daa0070002c0a0d0e81da4007000481605068742cd4700048280b028342c0f70002d0e0d0e81c0c00700050160d0b018000c70002c1a16078780c007001141605210742c0070000c28050686c0e007000481605068742c5170002c0a0d0e86c000c70002c0a0d0b2e03c0070002c0ad3068740e007000141a1d0b088006170002c0a4b0e8580e0070005016050393886007
  | 7, 2, 13 => 0x2c0a1d2710c000c70000c16050c074080070002c0a0d0e8583e0c70002c1a1d0b01db4d9700048160506858081e70002c0a0d0b010660070002c0a0d0e859b00070002c1a1d0b2e00c0070002c0a0d038786a0070002c0a0d0e859ae0070002c0a0d0e859ac007001141618068740c007000145c1d0b01c440070002c1a1d0b018005d700114160506874be0070002c0a0d0e88cc4007
  | 7, 2, 14 => 0x36c1605068580e007
  | 8, 0, 0 => 0x38016050c0343a07004000000b028740e4e21801c000b02834b41d0b00019000058141adf0b01c3c008000001605068583c00063800940b028343a16020020004505814300d0e81c01000058141a1d0b01dbc0080002c7805068742c00064001ba0b028343a160780200014058141a16038cc01000058150c0d0e88c0e0080002c1a1d0b1300e060040008a0b028343a16000b60000b02b70300d0e81c010002282d2c05068742c008
  | 8, 0, 1 => 0x2c0a0d0e8580ed1004000280b02834b61603802000050c0343a1603888010007282c0a0d0e8580e0080002c0a0d2d0742c07004000160506b903a16020020000b02b8c1a1d0b01c010000002c0a0d0b01c3c0070002c7805068d02c070040001605068744607000b60000b028343a167101c0100005835be1d0b01c0c0080002c7805068742c070040000012058141a1d0b03dc0000058343a160300018e0005815c20d0e858000c8
  | 8, 0, 2 => 0x280b028601a07003800240b028343a160387a0000b028343a16038008f000058141a1d0b01c6600800049780b028343a1603c0001605068742c0774802000bc058141a1d0b18801000059700a18068740e00800000820b028343a16003800001405814141603801c000b02ba01a160387801000058150c0d0e8581e00800000160d0e8580e0600380016b1028343a16038020000b02875ce160390c010007302c0a0d0e8580e008
  | 8, 0, 3 => 0x2dd605068740e4e0040001605068749207030020000b4b0141a1d0b03c01000058141a1d2d858000c8001700a0d0e8580e22004000160d350742c07030020000b028343a1603b68010006e82c0a1d0b01c860080002c0a0d0e9202cb800400016e8068742c070300200000058141a1d1181000e000a02dd405068580e008000481605068742c04004000160d0e8580e06001ea0000b028343a1603800cd0002282c0a0d0e8580c008
  | 8, 0, 4 => 0x2c0a86068740e4e004000940b028342c070f0020000b750141a1d2b81c0100005ba80a0d0e858000c80000c1605430742c07004000160506875d807270020000b028601adf0e81c010000002c0a1806874000c70002c0a0d0e88c0e06004000da0b028343a1603802000000902c0a1d0b01c86e0005bac0a1d0b01c860080005016050687446070040000012058141a1d03939c0014058141a480b01c01000058141a1d0b03c002d8
  | 8, 0, 5 => 0x2c0a0d0e85898060040008a0b1e0141a1d0b0020000b788141a1d0b01c01000538481605068742c0780002de005068742c07004000160506875de1603802000a8058141a1d0b01c010002502c1a1d0b01c0c0080002ddc0d0e8580e060040000a0d6f8742c071100200000028343a161100018e00058141a1d768580e008000001605068742c0030b800240b028343ae70b01e0000b028343a480b00019000058143a167601c86008
  | 8, 0, 6 => 0x481605530343a1603c00016050c0343a071a802000e52282c0a0d0e858010005e02c0a0d0e858080080002c0a1d0b01c860016c0001605068742c0f030020000b4b0143a160390c010002282c0a0d2d0742c0080005016050c0342c07004000060b028343a1600032000002282c0a0d0b07800e000a02c0a0d0e8581e00800049ba0b028343a1603c0001605068740e4e000b6000f30a02c0a0d0b01c010007902c0a0d0e8580e008
  | 8, 0, 7 => 0x16050688c0e1e003800240b028342c070f00200000058343a490381800e00058141a1d0b01d3c00800015d00d0e8580e220040001605068742c07640020000b1e0141a1d1181c01000028343a1603888007a800048160506874d81603c000240b758141a1d0b01e000002282c1a1d0b01800e002282c0ae1068742c0080002c0a0d0e858081e004000160d720742c0703002000410902c0a0d0e8580f000058f00a0d0e858a2008
  | 8, 0, 8 => 0x104240b028343a16004000940b1e0343a160380200000058143a160210c00e0005815ea0d0e8580e00800000160d0e88c0e060038001605708343a230380200012058150c0d0e8580f0000902c1a1d0b01c0c0080022c280b028342c07004000240b028343a167601e0000b02834b41d1181c010000002c0a0d0e8109c0070002c0a18068742c00064000280b2e0141a16038020000b02b701a1d0b01c01000058141a1d0b01c00f48
  | 8, 0, 9 => 0x2c0a0d7d0742c07004000165c028343a160003200014058143a160390c01000000e41605068742c00700114160506874b61600400016ea028343a16378020000b028343a072701801000058141a1d0b01c00f980002c0a0d0ebe02c07004001c00b028343a16038020004a05814300d0e81c01000058141a1d7b8580e008000501605068740e4e0040001605068fc3a16038020000b028343a1603bd8010007982c0a0d0e8580e008
  | 8, 0, 10 => 0x2c1a1d0b01c0c69004000004505814300d0e801c000b02835fa1d0b01c01000058141a5a0e8581e008000001605068742c002eb80016050c035c81d0380200000058343a162601800e000a02c0a0d6f8580e00800000280b028342c00063800000b028342c0f0f001c000b028742c0721818010007e02c0a0d0e8580e008000481605068742c0716c000163c028343a16078020000b028343a1603bec010000902d2c05068742c078
  | 8, 0, 11 => 0x240b028343a160238001605068742c4c0380200000058141a1d038d400e005e02c0a0d0b01c3c008000141ae40e8580e22004000160d0e9242c070300200045058141a1d24058010004582c0a0d0e8580e00800000160d0e8581e060038001605708343a1607802000ff058141a1d0b01c0100005a580a0d0e858500080002c0a0d0e8580efe004000165c028343a1603802000dd058141a1d0b010010002282dd405068742c008
  | 8, 0, 12 => 0xa0d0e88c0e2200380000030a0141a1603801c000b02a181a1d0b01001000090141a1d0b01c440080002c0a0d0e8580f00004000000b028340e4e0f001c00120a02c0a0d0e8580f000058343a16038780c0080002c7805068740e4e004001780b068742c07030020001405815d00d0b01c0100005ba80a0d0e88c0e008000501605068580e003d40001605068742c070028e0001205814300d0e81c010002502c0a0d0e8586c008
  | 8, 0, 13 => 0xc1605068744607004000000b028601a2b03801c000b029683a160390c010000002c0a0d0e858a80070002c0a0d0e858007a064000000b068740e4e03001c000b02b841a1d03938010008102c0a0d0e8580e0080000016050b01c3c4300380016054d0601a1d038020000b028343a5b0b03c0100005814520d0e8580e008004041605068742c070040001605069683a072700200012058141a1d0b01c0d000058f00a1d0b01c86008
  | 8, 0, 14 => 0x2dd405069602c070040001605069a83a16038020000b828141a1d0b01c010002282c0a0d0e88c0e0080002c0a0d0b01c3c0082400016ea028343a160780200000058141a600b01c00e000002c0a18068741e0070002c0a0d0e858080016c0001605068742c07818020000b02835ce1603878010002282c0a18068742c0080002d2c05068742c04004000000b0e8580e4303001c0000058141a340b01c00e00578501605068580e008
  | 8, 0, 15 => 0xc1605068742c0f004000240b1e0141a1d0b01e0000b028342c070f41c010006e82c1a1d0b01c0c00800050160506b902c070040001605830343a1603802000bc05814300d0e81c010002282cb805068742c0080002c0a0d0eb9c90070040000005068742c0f11001c00dd058141a160387801000058141a1d0b01c009180002c0a0d0e8580e35004000160d0eb9c2c07030020000b028343a480b03c01000059700a0d2d8580e008
  | 8, 1, 0 => 0x2dd405068740e4e00400016eb068742c07030020010a058141a1d0b01c010000a02c0a0d0e85808008000141a1d0b01c3c22004000240b02834b41d0b01e000dd058141a1d2401c010005782c0a0d0e8580e00800000060b028603a070038001605068742c0700426000000902c0a0d0b01c3ce0005816100d0e8580e008000001605068580e3300380016eb028342c070f0020000b02834b41603800f50002502c0a0d0e858000c8
  | 8, 1, 1 => 0x2c0a0d868742c070040000014058141a2303801c000b028343b0c0b01c01000058141ae40e858000c800048280b028342c070040001605430342c070f0020000b028343a16020180100000104240b028343a1670002c0a18068ac2c07004000160506c2c3a16038020000b02bb81a1d0b01c0100000048160d0e8580e067000481605708343a1603c000160506859d8070f002000e60902c0a0d0e8580f000059700a0d0e88c0e008
  | 8, 1, 2 => 0x481605068742c000640021e0b028343a160380200000058147c0d0e81c00e00058141a1603878002d80002e1c05068742c07004000060b028343a07270020000b4b0141a160387801000000143a160390c440070002c0a1806875ce070040001686068742c07030020000b0287490160390c01000809141605068742c0080002c1a1d0b3b00e060040000005068740e4e11001c000b028601a1d0b03c010002282c0a0d6f8742c008
  | 8, 1, 3 => 0x1141605068740e4e0040008a0b02ba01a1d0b0020000b068742c07030005b0002282c0a0d0e858007a80002d2c0d0e8580e06004000280b028343a1b0380200012058141a1d2d8580f0006e82c0a18068740e008000141a1d738580e22004000165c028343a160780200000058141a1d2481c00e00368481605068742c0780002e2005068742c07004000160506b7c3a230380200000059701a5b0b01c00e000002c0a0d0e88c000c7
  | 8, 1, 4 => 0x44c1605068742c070040001605069683a16020020004a058141a1d2301c010000002c0a0d0b0103c0070004816ea028343a1603c000001205814300d0e81dc000b1e0141a1d0b01001000058141a1d0b01c011280002dd6050c0343a070040008a0b028742c07218020003c028bc1a1d0b01c010000902c0a0d0e8580e0080000c16050c0742c070040001605068742c07088020000b028343a1603c4401000000501605068581e007
  | 8, 1, 5 => 0x1605068ac2c070038021445058141a1d0b0020000b068742c0703001b30000002c0a0d0e85898007004501605068742c07004000280b028342c070f00200000090141a1d0b01c44e0005815340d0e8580e00800000160d0e85808060038001605708343a1602002000af2282c0a0d0e85801000758141a1d0b01c440080002c0a1806875d807004000240b028343a480b01e0000b02ba01a1d1181c01000790481605068742c078
  | 8, 1, 6 => 0x2c0a0d0e8583c0006400016050c0343a07000b60000b028343a490b01c0100005a580a18068740e0080002e2a05068742c07004001780b028343a16000320000b1e0343a16038005b00002a181a1d0b01c4400800000280b028340e4e003800165c028742c0721802000120182c0a0d0e8580f0000a02c1a1d0b01c0c008000141a1d0b3b00e220040001605068742c0016a2a0000b028342c070f01801000059700a0d0e81c9c008
  | 8, 1, 7 => 0x1605068749c00063800160574035be1d0b0020000b028343a1603c60010000a02c0a0d738580e008000141a1d0b01c440016c0012c05068742c07110020000b028343a5b0b01001000879141605068742c0080045c160d0e8580e06004000940b028343a230380200045058141ae40e85801000091141605068742c0780002c0a0d0e8581e003d40001605068742d160380200000058141a580b01c00e000005016050b01c86007
  | 8, 1, 8 => 0x2c0a0d0e8580f1a004000280b028283a1603802000002282c0a0d0e88c00e00058f00a0d0b01c3c008000488a0b028343a1600400016ea028343a1602002000fc0902c0a0d0e8580f003058141a1d0b01c002d90000016050c0343a04003800000b02834b416039e9c000b02b7c3a160390c010000002c0a1d0b10c000c70002c0a0d0e8580f1900400016050c04c1a1d038020001205814300d0e8580f000058141adf0e81c9c008
  | 8, 1, 9 => 0x2414058141a1603b80016050c0343a070300200000058342c070f01800e0005815d00d0e81c9c0080002c0a0d2d0742c7e004000280b758141a16038020004a058141a1d0b03c01000058f01a1d0b01c0c008000000a0d0e8580822003800004f058141a1d0b001c000b8d8141a1d0b01c010000a02c0a18068740e0080002c0a0d2d0580e1e004000240b2e0141a1d0b01e0000b028343a480b010010000a02c0a0d0b01c001f8
  | 8, 1, 10 => 0x2c0a0d720742c0f004000280b02a181a16038020000b758141a1d2801c01000058f00a0d0e8580e2d80029c1605068742c070040000a0d0e8580e06110020000b028343a1603802090000a02c0a0d0b3b00e0080002dc20d0e8580e06004000280b0285c1a160380200003058141a1d0b01001000059700a420e8580e00805814300d0e8580e0016c801ba0b028343a160003200012058141a1d1181c0100005834b41d0b01c0c008
  | 8, 1, 11 => 0x501605068580e0016c000940b028343a07270020001405a580a0d0b01c01000058141a1d0b01e0e0080002c0a18068742c04004000820b028343a16038020000b02c7c1a1d0b01c01000058f00a0d0e99c0e0080002c0aa6068742c070040001605068742c070007e0000b068742c076d018010000902c0a0d6f8742c07800000240b028343a160638023c14058141a16038020011d058141a1d0b01c0100005c700a0d0e8580e008
  | 8, 1, 12 => 0x481605740343a1603c00016ea028342c070f00200012058141a1d0b01cf50006202c0a0d0e8580e0080002c0ae30c0343a07004000000b028601a070f001c000b0285c1a1d0b01c01000058343a5b0b01c0c0080002c78050c0343a07004000000b0284c1a1d03801c004a058143a160390c010002282c0a0d0e8583c00800000160506874460f0038001605430343a160003200012058141a1d0b03c01000000481605068742c077
  | 8, 1, 13 => 0x1618068740e0600380016b1028601a1d038020000b02834901603878010001e0141a1d0b01c44008002f016050687446070040023c0b028343a160380200000058141a1d0397c00e00058141a1d0b0005a0c8000008a0b028343a4e0038001696028343a16000320000b2e0141a1d0b01001000001781605068580e0070002cb80506874e407004000000b0289c1a1d0b001c000b028601a5a0e81c01000058f00a2e0e8580e008
  | 8, 1, 14 => 0x330280b028342c07004000240b028343a072700200000058f01a1d0b01c5ae000182c0a0d0b01c3c008000001a1d0b01c0c220038000ae1068742c07110020000b028343a16038005b000058343a480b01c0c0080002c0a18068740e0023c0000a0d2d0742c0711002000002282c0a1d0b10c00e0005815c81d0b01c8600800000280b028342c040038000005068580e1e11001c000b02a181a600b01c0100005ba81a1d0b01c0c008
  | 8, 1, 15 => 0x280b02834360700380016050c0342c070f00200014058141a1d0b00019000058141a1d0b03c3c0080002c0a13068742c070040001605910343a1603802000bc058141a1d0b03c01000058141b210e8580e008001141605068580e1e0040001605068742c0700482000122502c0a0d0e8580f0000182c1a1d0b01c0c0080000016050e88c0e43003800240b028742c072180200014058141a1603818010002282c0a0d0eb9c2c008
  | 8, 2, 0 => 0x16050e8581e43003802480b028343a1603802000cc058141a1d0b01c01000058141a1d0b010007a80002c0a86068742c710040001618068742c07030020000b02836461d0b01c01000059700a0d0e858ec008000001605068741e4e00380000122282c0a0d0e859c000506874b61603888010000902c0a0d720742c0780011416eb028343a160040001605068742c07003660000b028343a1603000190002282c1a1d0b01c0c008
  | 8, 2, 1 => 0x2cb80d0e8580e060040001726028343a160380200117058141a1d0b01c010005e02c0a0d0e81c9c00800000240b028343a2303b80016eb028343a230380200014058f00a0d0b01c010002282c0a86068742c008003a80a0d0e8580e2200400000050c0343a0711001c000b2e0141a16038780100005c940a0d0e8580e008001141605068742cec0040001605068742c0703002000bc058141a1d2201c0100005814300d0e9200e008
  | 8, 2, 2 => 0x14058342c0703001c001405815c20d0b01c01000058141a1d11bb00e0080002c0a0d6f875ce16004001780b028742c07218020000b028343a169401c010000002c0a0d0e858e80070000c2805068742c070040024e0b028343a160380200014058141a5a0b01c01000028343a480b01c44008
  | 9, 0, 0 => 0x2c0a0d0e858000c7000501605068580e007059700a0d0e8580e00805814300d0e8580e0082282c0a0d0e8580e0080182c0a0d0e8580e008000141a1d0b01c44007058141a1d240580e00805ba80a0d0e8580e0080002c0a18068740e007058141a1d2d8580e0080002c1a1d0b01c0c00705815c20d0e8580e008058141a5a0e8580e0080002c0a0d0b01c3c007058f00a0d0e8580e008
  | 9, 0, 1 => 0x6e82c0a0d0e8580e008058141a1d738580e0080002c0a1d0b01c860070002c0a0d0e81c9c007058141a1d0b01c3c0085e02c0a0d0e8580e0080002c0a0d0e8581e0070002c0a0d0e88c0e0070902c0a0d0e8580e008001141605068742c007058141ae40e8580e0082502c0a0d0e8580e00805815d00d0e8580e008058141a1d0b01c007a80002c0a0d0e8580e007058141adf0e8580e008
  | 9, 0, 2 => 0x58141a1d0b01c0c0080a02c0a0d0e8580e0080002c0a0d0e85808007058141a1d0b01c002d805a580a0d0e8580e008058150c0d0e8580e008058141a1d0b3b00e008000481605068742c07705bac0a0d0e8580e008
  | 10, 0, 0 => 0x2c0a0d0e8580e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ce71cdb8e333332cb9ce36e60000ffffffe001ffffffe000003fffff8000000fff0000000fffffe00000000000071c0000000739c6d00fc01ff80003ffffffffffff0007f80000000001c700000001ce7fb400000001f800000fffff3c003f01ffffffffffff800000000000000000
  | 0, 1 => 0xfffe318e32471cccccd34631c91980000000000001fffe000007e03fff007fe0000000ffff000ffc001fe00039ce39b00000000000000000000000000003fffffffffc000000000000000000001fffe000000003fc000739ff36000f0f0f3c003f01e000039cff9b71c7ffffdf739fedff
  | 0, 2 => 0x3c00000003ffc000000000ff800701cf83f070001e1e1e79f07e3bc3fff801ffc0000000000000000000078000ffe07fffffffff801ff0fffc3800000000000000003fffc70000000000001fffffffffffffffffc0ff801ffff0000000000003ffe01ffffff03fffff8000061ffe07f00
  | 0, 3 => 0x3c0007ff00000000000000000007e1fffc007e07e01fe07fff803c000f0001ffc0fc0ff00fc0003fe1fe078000ffe00007fff800000000ff0000007e000003c3c3cf000fc0787e00ffff000001ffffe79fffe03fc000001f800ffffffffff003f01fff873fffc1c0007ffff9e7fff8eff
  | 0, 4 => 0x3ffc00000039ce368001e0e73ffec000000000000000003fff8000000fff0000000003fe00000000000007ff80000007fffff00e03800000000000000003e0fc7007fffffffffe0000000001fffffffc0f00000000fff0000000e73ffa01fffc0000000007ffffff800000ff
  | 0, 5 => 0x3ffc000000000000007e00ffc00000000000001ff800003fff800000000000000000000000000000000000007ffff9e000000000000007e000003fc03c0000fc07f81e3ffffffffffffffffe0001c7fffffffe0000000ffff000ffc001fe000380e01871c6060618739c6dc0
  | 0, 6 => 0x1c07e0c0003c3c3cf380fc67800000000001c719999965ce71b4000f180007c7fff00000c30000e200078000ffe07e00000000001ff000fc3fff800fc0000000003ff00780000000000000000000000007e00000000000000ffffffffff000000000783ff001ffe0007f81f801ff000
  | 0, 7 => 0xfffe00000000000000003ff000007e1cffc0000001fffe001fffe3bfc0007fffffffff0000000fffffe01fffffffffffff80000007fffff00fffe00000000000000003fffc70001e0003ff8007e01fe07fff803c000000000000ffffffffffe738da0000039ce01871c6666618739c6dcc
  | 0, 8 => 0xfc39fffe0e000000000000000000701c0000000001e1e1e79f07e3800000739c736ffffffffffe738db99c073e0fc1c000787879e0000000003fe007ffffffc0003ffc00fff807e000000000001fe00001ff8003fc000739c736fffffffffffffffffe078000ffe07ff8000000001ff000
  | 0, 9 => 0x1ce71cdbfffffffffc00000000fe307c0f8fffe1e1e1860f81c43c0000000000ffffffffff000001fe0003fffffff1c7fffffff39c6dfffc3fff800fc003fffc003ff007ffffff0000001fffffffffffffffc0380e7ffffff000ffffffff83f1dffffffffffff800787879e7c1f8ef0
  | 0, 10 => 0xe039f000000003c3c0003e0fc778701cf83f070001e1e1e79fffffffc0007ffffff000fffffff000001fffffc631c6480000000000c6392331fc60000003ffc3c3c30c1f038800000e700000001fffe001ce0003fc000739c736e380000000e738da01c07380e01800060606187c1f8ec0
  | 0, 11 => 0x1fc60000003ffc00000001f038807e1fffc007fffffffffffff803c00000739c736000000000000000001fffc00ffe07ffff807e07fffffff03c00000003f00000000000ff8007fffffffffff81fe01f80007fc3fc0f1801ffc7fffff00fc3003fe3fe07800000007e07f80000001ff0ff
  | 0, 12 => 0xe039f07e0e00000000003e0fc7007fff0000000000000000000000003f007fe003f000ffff03fffc001fff87000000071c00000007fffef0000000000000003fffc003ff0007f8000e738e6dc71999996400000003fff8c638c9000000000000000000078000ffe00007f80000000000ff
  | 0, 13 => 0x1ce000038e333300039ce36e67fff180701038e6060618318e48c00f0001ffc0fffffffffffffffffe00000000007e07f807e0001ff0ff0000007e000003c3c3cf3e0fc77801e0ffffffff81ffffffe007fc3fc000001ffc0000ff00fc0000001fff873fffc1c00000000007fff8e00
  | 0, 14 => 0xfffe00000000000000000000000000000038e01c719801901ce71b733f0fffe003f03f0000000ffc01e01fffc0000000e380000000c6392001fc60001f03ffc3c003001f03887f01c003f000001e001e01f07e3bc0000739c736000cccc000e7000199f87ffffc1f800787879e7c1f8ef0
  | 0, 15 => 0x3fe007ff03ffc0003f0000fff800000e738e6dc01980190000718333f000000000000ffff000ffc001ffc073e0fc1c0007fffffffc1f8eff0001ce71cd800333332c8000006601e0003ff800000000000000000000f00000000fffffff000003fe1fffffc631c6480019998000c600033
  | 1, 0 => 0xfc39ffffffc003ffffffffffc77fffffffffffe001fffe001ff8003ff80e7fff83f000f0fff3ff83f1de000039ce39b7ffe6667fff39fffcce001f000000003fffc003e00007f81e00000001fffffffffe007fc3fc0007ffffff000000000000000001ffffffffff80000000007fffff00
  | 1, 1 => 0xe039f07ffe0003ffc3ff3e0fc77f8000fff8e7fc7199ff97fce71b7307f183e0000fff0f0f00007c0e21fff8fff00007ffffff8007fe071ffffffffffffffffffffffc00ff87f80000000000000000000000000000000739c736ffffffffffffffffffc073ffffff800787879e7c1f8ef0
  | 1, 2 => 0xfffe0000003ffc0000003ff000007ffff83f071fffe1e1e79ffffffc00000000000fffffffffffffffffffffc631c6480018181860c038230fc39ff800e000003fc0f3ff007007e1cffff070001ffffe780000000380e7f9ff3e00000000000000000000039ce39b7ffe6666597fffffcc
  | 1, 3 => 0xfffe000000071cccccd34631c9000000ffc007e00001fe07e00000000000739ffffe38ccccfffe738db99f87fff000001f807f8007fe00f00fc3fff800fc00003fc003ff000007fffffffffe001ffffe79fffe3bfc000739c736e38fffffffe738dbffc073e0ffff80078787fffc1f8ef0
  | 1, 4 => 0xfffe0000003fffffffffffffffff80000000001ffe0000001fffffc03f0fffe003f000ffff000ffc001fe0003fffffffffffffffff39c6dfffc01ff800000000000000000000001e30000001ffe00000000001c4007f18380706fff0c0c08207c0e2183f8c1f03e3fff800000003e07100
  | 1, 5 => 0x3c1ce7ffdbffffffffff9cffefffe1fffff07e001e1e1e79fffe3fc3f0e001f800000ff00f00ffff1dfe00039ce39b7fc7fe67f9739ffdff03c0007ff03ffc0003ffc00ff80001e0003ff81ffffe01ffe007ffffc0f0001fffffc0ff00fff003fe1fffffc0000007fffffffff80000000
  | 1, 6 => 0xfffe0000003fffffffffc631c9007fff18c71923806600680000e40cf80e7c7f8f9000f3f3f7df83f1de7fffc00000000000000000c639200fffe318e324000000000000000000000e73ffedc71ff99fe5ce71b7fffffffff838ffffffff3cfffffffe0003fffffff1c6666659739c6dcc
  | 1, 7 => 0x3c0007ff03fffffffffc000007ffe1ce7380600019999861fffe3b300007ffffffe38cccccb2e738dbffffffffffffffffffffff800000000001ce71cdbfff3f3f3cf9fe3ee7fe00ffc0000001fffffffff8003fff0e7fff838000f0f0f3cf83f1de000039ce39b0006060618701c0cc0
  | 1, 8 => 0xfffe318e327fffffffffc0000000701c0000000001e1e1e79f07e3bc3fffffe00000000000000000000000003ffffffffffffffffffffffff03fe007ffffffc000000000fff800000fffffffffffffffffffffffff80e7ffffff000f0f0f3cf83f1dfffffc631c648e399999a680000000
  | 1, 9 => 0x3fc0000000fc07f8000e738e6dc719999965fffffffffff80038c01c7330034018c72467fffc00ffe07fffffffffffffffff03c0007ff03f03ffffffc00ff87ffe00ffc0000001fffe000000003fc7f183e07c7fff0f0f0c300000000000000000001f807f81fffe00f00
  | 1, 10 => 0xfffe318e32471c0000000631c9007fff18c000038e6666000318e48cc0f1801fffffff0000fff0000e200000000000071c6666659739c6dccfc380000000003ffffcf3fffc70001e00000f81ffe1e1e1860001c03c0000000000000fffffff000001fe00039ce39b71fe67fe5ffffc6fcc
  | 1, 11 => 0x3c1ce7ffdbfe3ff33fcb9cffeff800007c0f8e0001e1e1860000003f80e7c1f838fffffffffff83f1de1f873ffff9f71c7ffffdf7fffefff03c0007ff03fffffffffc00ff8007fffffffffe001ffffffe000003fc0007ffffff00000000000000000000039fe3fbf1c67e7e79f39c6dcf
  | 1, 12 => 0xe039fe7fcfb8e3f3f3efbfcff7fe701cf83f071ffffffffffffffffff80e7f9ff3effffffffffff3fdff9c7f3e0fffc7e07ff87fe7c1ffefffff9fffffe3f03ffffff3fffff7fffff00000000000000001f07e3803ff07ffffc0fc0fffffc0ffffe1fff873fffc1c7fffffffffffff8eff
  | 1, 13 => 0xfffffffffff8e3f3f3efbfcff7fe7e00ffffffe001fffffffff8003ffffffc1f838000f0f0f3cf83f1de1fffffffffff1c6666659739c6dccffffce71cdbfff33332cbfffffe67fffffc0001ffffffe001fffffffc00000000001c7333334d18c72467f803ffe39b71c7fffe597ffc6dff
  | 1, 14 => 0xfffe0000003f00000000000ff800000000000000000000001fffffffff000000000fff0000000ffc00001ffffe0fc1c000000000000000000ffc1fffff03ffffffffffffff87f80000000001ffffffffffffffffffffffffc736fffffffcb2fffffffffffffffffffffe6666597fffffcc
  | 1, 15 => 0xfffffffffffffffffffffff0007ffe1f18c001200e006601a318008038fe7f9fffeff8fffcffeff3ffffff803ff00007fffffffffffffffff0001ffffffc0000000000000007ffffffffffffff1ff99fe5ce7ff7ffffff39c736000000000000000001c07000000071c00000007f9fef00
  | 2, 0 => 0xfc3e00000000fc0000003ff007807fff0000001ffe000000000000003ffffc1fff8ffffff0ffcfffffffff87fff001f8000000000000000000000007fffc0000003ffc00000007ffff83f071ffffffffffffffffc3ffff39c736ffffffffffffffff9800000000007ff878786183e0710f
  | 2, 1 => 0xfffffffffffffffffffff9ce36e67fffffffffffffe1e1e79ffffffc3fffffffffffc0fff0ffcf83ffdfffffffffffffe00000000001ff00003c00000003fe000000039cffe807e00fff8e6dfffffffffffff1b7fffffffe0000000000000000000001fffffffffff1c7fffe597ffc6dff
  | 2, 2 => 0x1ffffffffffffffffc000007f81e0e73ffedc719999965ce71b733ffffffffc0ffffffffc0fffffffe07800000007fffffffff801ff000ffffff80003fffffffffffffffff81e0e73ffec0000000000000000000000c638c9000333334d00000067ffff9cfffb7ffffe67f97fffffff
  | 2, 3 => 0xffffffffffff03fffff03ffff87ff1fcf83fff1fffffffffff07ffbfffffffffffffffffffffffffffe01fffffcff9f7fffe7e7df7ffffffcfffffffffffffffc03f03fffffffffff0000001c700000001ce71b4007f180600c11c7030304100c0200600000000007ff80007ff801fff00
  | 2, 4 => 0xfffffffffffffffffffffe0fc7787fff003ff81ffe0000001fffffc03fffffffffffffffff000fffffffe078000ffe07fffffffff8000000003c1ce71cdbfe333332cb9cffee67fe0fffffedff1fffffe5fffff7fffff801ffc0fc0ff00fc0003fe1fffffc00ffe0000000000000000000
  | 2, 5 => 0x1ffff9ce39b71c6666659739c6dcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x244bce71cdb8e333332cb9ce36e60000bdedbda00155555d6000002abfffa109212fff5555514fffffeaa489508410971c2222208739c6d44ff25ffdb7b7ffffffffffff6db7ffefd4212425df6aaaaa29fffffd5766c5eff9686dbfffff3c7bff6dffffffffffffc925555575c21249aa
  | 0, 1 => 0xdbb4318e32471cccccd34631c919ecd8bddb280db7fffea28f7fedbfff407fe4940492ffff000ffc961fe48979ce39b410444445142104988922529492b7fffffffffd4a483006c80bdc9280925fffe000f792c3ff93eff9ff3ea69f8f8fbefc3f9ff1fbf7ffffbf77dfffffdf7fffffff
  | 0, 2 => 0xdbf40024803ffd5555451efffb2af05cf83f070493e1e1e79f07e3bc3ffffffffff924aaaaaeb84249355b7eaf7fff6ffffffffffbdfff6fffdb88424041b6d5555453fffdf2a80000000000db6aaaaa28f7b6d95403680092120000000000002492004c9d08034bc920000061c2004900
  | 0, 3 => 0xdbf57bfffb6492aaaabac00920555a17d68007e07e01fe07fad003c012f414bffc0fc0ff00fc0297fe1ffb7eaf7fff6edb7fffd75bdf6f0ffc0b1707e0a0927c3c3cf1e0fc3787ed8ffff2d0db7ffffe79fffedbff6ed5effdedffffffffff7bff6dfffb73fffcbc36dfffff9e7fffbeff
  | 0, 4 => 0xb66e842084bffd5555453deeb7a27ffffffffff24955555d7084926abfffa109212fff5555514fffffeaa489508410977daaaaa8a7ffdff55e0b880240409254141453e0fc72836ed6b5b6a400000000015adbe7fffffa109212fff5555514fffffeabfffd084909492000000042124900
  | 0, 5 => 0x922529492b7fffffffffd4a483007e80ffc9280925fffe001ff92c3fffffa109212924000000084249201244a529256ffffffffffa9490600499052fe501b03fc03c00a5fd87f8123bdedfdf24955555d6000106abfffffedb52db6ffff000ffedf3fe489788e11971c6262618739c6dc4
  | 0, 6 => 0xe0b9f07e0e0927c3c3cf3e0fc7781225c630c6dc719999965ce71b510091800068792400000c30000820097a0a5ffe07e07f807e014bff0ff240a84000480000000002100048060580012000492a0a0a28f07e1942d9beb5a6bfffffffffffd6b29e0097a2524916fe02ad529594bff055
  | 0, 7 => 0xfffe842484b6d95554003ffb7caafedcffdb2a0db7fffea29fffefbfc0005ef6ded6dbfffffff7bdb6dfffffffffffffffffffffffffffffffffe842484bffd5555453fffffaaa5e8297ff8123754ab5a8a5491aaad9beb5a6bffffffffffff7bade8848979ce19971c6666618739c6dcc
  | 0, 8 => 0xfdb9fffe5e0002aaaa8a21090455705cd036070493e1e1e79f07e3942d9bfbde7bffffffffffff7badf99c173e0fc1c124f87879e681b0ea002fe006dafedb40003ffc00da7807e806b49280925feaa001ff92c3fc912f39c736efbdddddb6fffbffbbb7eaf7fff6ffffffffffbdfff6ff
  | 0, 9 => 0xb66fef79effffffffffff5aca7c40fa307c0f8fb6c1e1e1860f81c43e4894a524adffffffffff52920c004897fff7fff1c777777df39c6deefd0bff9254924bfffc003ff25cffffffd6b6d7ffffffffffffffffd5782e7effdfd249fafaffff83f1df5ffffffffffdb6fd7d7fffe1fcffa
  | 0, 10 => 0xe0b9f036040927c3c1453e0fc778705cf83f070493e1e1e79f2fefbd4912fffefff820aaaaaeb842093549320210c200000000000042290331f460d01a1f6d83c3c30c1f03882fe80ffc9280925fffe001ff92c3fc912f39c736e38cccccb2e738db99c17380e818124e86869a7c1f8ed0
  | 0, 11 => 0x1f46040080b6d814140001f03882db17d6a497fffffffffffad243c02d9bfbde7bf924aaaaaeb84209311fffdadffe97ffffaafea7fffffff4bd00024803f015401400a5ff82affffffffffffc9ff55fd75affe7fd2f594bffc7fe4ff00fc3297fe3fe97a0a56da07e07f8028014bff0ff
  | 0, 12 => 0xe0b9f07e0e0927c3c3cf3e0fc7787fffd6b6d7f24955555d708492403f407fe496d492ffff02bffc961fffbf508490977daaaaa8a7fffff554900529250124bfd54001ef2587f9225e738e6dc7199999658c6136236ed0c638c910422222490004004497a0a5ffe06c07f8056014b6f0ff
  | 0, 13 => 0x244bce30c4b8e333310439ce36e66dda180701038e6262618318e48c52f414bffc0fdbff55fd47bffedfe00000000003602a8028014adb0554090507e000927c143c51e0fc37825e8bdfffdbf81ff55fd652ffc3fc00014b6dc0000aa00ac000000155fb73fffcbc36dfffff9e7fffbeff
  | 0, 14 => 0xdbb400040004100000000001000012256338e25c719889921ce71b732d0beb4003f03f00ff03fd6801e01b7680008000e388888820c6392111f460681f0b6d83c143001f03887f05c683f020493e0a1e29f07e3bc0912f39c736c30cccc8a2e728d399e97ffafc1f936f87d79ffe1f8ff0
  | 0, 15 => 0x2fe006da4adb40003f5000da7801225e738e6dc4199119454a71a733f407fe4940492ffff000ffc961ffc173e0fc1c124f87879e7c1f8ef0244bce71cda082222228a10824c425e8297ff812015401580004902ab6fd5eedb40fffffff5147bffedffb768631c648c319999248c629033
  | 1, 0 => 0xfdb9ffff7f5b6fffffffffffdf7ffffffffffffb6dffff5d7ffdbe7ff82e7e5f83d249f0faf3ff83f1de048979ce39b73ce6666db739d6fccf901fb9250124bfffc003ef2587fedfabdfffdbfffffffffef7ffdbfc912fffefff820aaaaaeb84209354dbb5ad6da9000000000056b6f9ff
  | 1, 1 => 0xe0b9f2ff7e0927ebc3ff3e0fc77d1225f7b8e7fc7199dd977ce71b7307d183e0342db60f0f00007c0e21ffe8fff25a16db7fff8007fe4f1ffffffffffffffffffffffffffffff92254210425040000000108412402d9bfbde7bffffffffffffffbffbbc173f7fefe924fd7d7fffc1f8efa
  | 1, 2 => 0xfffe842484bffd5555453fffffaafffffa3f475fffebebe79ffffffd4912a108212efb5555514fffbfeabb768631c648a299191a68c038232b429ad000e006c03fc0f35a007007edcffff2f0db7ffffe79ad6c3aab93eff9ff3e820a8a8aaa8424935048979ce39b77deeeeedb7ffdffdd
  | 1, 3 => 0xdbb4210c22471cccccd34631c9088000948005a000015405600000000912f39e7bfe38ccccefbe738db99685f5a000901f807f80a6b400f00b42fad000fc0d803fc0af5a004807fffffffffffffffffffffffffffc912f39c736e38cccccb2e738db99c173e0fe5e924f8787fffc1f8ef0
  | 1, 4 => 0xfffe842484bffd5555453fffffaa80000000000db6aaaaa28f7b6d957f4bffe497f4b6ffff02bffc973ff6cdffff7fffffffffffffbdd6feeff25ffdb7b6492aaaabae1000055012300004052480000000000104007d18380706db60d0d08207c0e21a3e8c1f03e3edb078786183e0710f
  | 1, 5 => 0xfffffffffffffffffffffffffffff25dfa3f074493e1e1e79f87e3fc3f6e35bf9506dbff55f14ffff7dfe48979ce39b77c6ee66d977bdfddd02f4006dab6db40003ffc00da30025e8297ff81f93fe01fa852ffdbfd2f414bffedfc0ff00feb297fe1ffffff5adb5fffffffffffeb5b4f00
  | 1, 6 => 0xdbb5294d2b7fffffffffd6b5cb08edda18c71923886644692108e40cf82e7c7f8f9249f2f2f7df83f1de4932000080000000000000422901149901086100000000000000100111225ef7dfedc71dd99de5ce71b7bbfffffffb7affffffff3cfffffffe4897fff7fff1c777777df39c6dee
  | 1, 7 => 0xdbf57bfffb7fffffffffdefffb7ffedce73a260db7bbbba69fffefb74912f7bcf76e38cccccb2e738dbddffffffffffffffffffffeb5b4faa244bce71cdbaeb37372cb9fe3ee6fe80ffc9280925fffe001ff92c3fffef7fffdfdb6dfafaffffc3f1df448979ce39b5146464659721c4dc8
  | 1, 8 => 0xdbb539cf3b7fffffffffd4a58311705c4012020492a0a0a29f07e3943ffffffffff924aaaaaeb842493540002f7b6f6b6dfffffffbdedb6ff02fe006dafedb40003ffc00da7801225fffdfffdf7ffffffffff7ffff82e7cbf978249f0f0f3cf83f1df5b768631c648e399999a688430222
  | 1, 9 => 0x499052b6501b03fc01400a5fd87f9225e738e6dc719999965def3f7776ed04238c01c7331134418c72467ffffffffffffffffffffffffffff4bd052fff03f03fc03f00a5ff87ffe80ffc9280925fffe001ff92c3fc7d183e07c7db60f0f0c306808214000000000000d802a80a29400600
  | 1, 10 => 0xdbb4318e32471cccccd34631c919edda18c308038e6666208318e48cc09180126af9240000aeb00008200489508410971c2222208739c6d44fdb9ad6c0e1b6fffffcf3fffdf2a8da205c0f8bb6c1e1e1860781c03c000000000000000000000000000048979ce39b71de66ee5b7bdc6fcc
  | 1, 11 => 0x6fdbdefffdbfe3ff33fcbbdffeff800005c0b8a00014141860000002bcaf7e5fcbdfffffffffffabf1de1fbf7ffffbf77dfffffdf7fffffffdbf57bfffb7fffffffffdefffb7ffffffffffff24955555d7084926a80005ef6ded000aaaaaeb0000015448979fe3fbf1c6767679f39c6dce
  | 1, 12 => 0xe4fbfe7fcfb9e7f3f3efbfcff7fe705cf83f070db7ebebe79f7fefbd7dbfffdffbfffffffffffffbfdff9d7f3e5fffc7e4fff87fe7cbffefffff9fffffe3f6fffffff3fffff7fffff42124256daa0a0a29f87f3d43ff47ffffc0fd2fffffc0ffffe1ffff7bfffefeffffffffffffffbeff
  | 1, 13 => 0xfffffffffffdf7fbfbffffcff7ff7e80ffedbda925ffff5d7ff92c3ffffffd1fa3ab6df0f0f3cfc3f9fe1fffffffffff9e777777df39e6deeffffce75cdbfff77776dbfffffeeffffffdb6a5ffffffea29fffffffc00000000000c3111110418c32423fa97ffe7bb75d7fffe597ffcfdff
  | 1, 14 => 0xfffe842484bf915401402b5ffcaa8000000000000000000005292c157fc92100000fff5555514ffdb6cabffffe8fd1d4925050514421249a0fff5fffffb7ffffffffffffffb7fc91294a495bfffffffffef7b6d957ffffffdf76fffffffdb6ffffffffffffffffffffffffffffffffffff
  | 1, 15 => 0xffffffffffffffffffffffffffffc812108001200e006601a21000803bfeffbfffeff9fffcffeff7ffffffa03ff24a036dffffa8a7fedb6ff00005292500000000000000000557ffffffffffff9ffddff7defff7ffffff39d73692488888a284249311c9f508490973caa2a28a7f9fef54
  | 2, 0 => 0xb42e84000480fc01540535a007807fff4212425ffeaaaaa29ad6d3c03ffffdbfffaffffff5ffcffffffff685f5a001f8120055015c2000900000000492b40000002bac00000007ffffebfd7fffffffffffffffffd7ffffbdf7bfffffffffffffffffba0000000000249028280001e03005
  | 2, 1 => 0xfffffffffffffffffffffdefb7f77fffffffffffffffffffffffffffffffffffffffedfffaffffd7fffffffffffffffff27fd57f5d6bff9ff6fda842484bfe15511443bdffeaaffb7fffdffffffffffffffff7fffffffffedb52924aaaa00084249355fffffffffffdf7ffff7dfffefdff
  | 2, 2 => 0x92257bdb7b7fffffffffd4a4835537edef7ffede71dd99de5ce79b7bbffffffffd2ffffffffd4ffffffffb7ea52db56ffffffffffbdfff655ffffffffffffffffffffffffffffb7edef7ffed24155115c5084926a80000c628c9000222224900000045ffffbdfffb7ffffeeffb7fffffff
  | 2, 3 => 0xffffffffffffdbfffffafffffcfffdfefdffffbfffffffffff7fffbfffffffffffffffffffffffffffffffffffcff9f7fffefefdf7ffffffdffffffffffffffffffffffffffffffff4212425e788888821ce79b5106c100600c1186030304100c020060000000000124800028a00090600
  | 2, 4 => 0xffffffffffffffffffffffafe7fd7fff6b7ffa5ffffeabfa9ffffffffffffffffffffffffffffffffffffb7eaf7fff6ffffffffffa95b46aa6fdbce75cdbfe377336cbbdffeeeffedfffffedff5fffffe5fffff7fffffb5bffd2fe4ff00fc0ad7ff3fffffdadffe94925500560421249aa
  | 2, 5 => 0x1ffff9ceb9b79e6666659739e6dcc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 297 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 297 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 297 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 297 then wireAt i else 0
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
  | 5 => 4
  | 6 => 40
  | 7 => 772
  | 8 => 693
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1bcfbf7d44ae96f7a51a8980fd59a13
  | 6, 0 => 0xf7351e87f6d4f390f463534cef4f9219ec9d2fdbe458adb7c8d94e2cc3ad75afc3998706c28603e3c140dbdeba464228b63b6327b4c259beb32bbb65abf5c3cca1d67ea18adf7fe0857196e178e77e5a7542640074676fdf6d1012355539db1b4eb9300b4de981f447fa3d78425953fe417a3d573ef57fee3a8344ec396731742b78560a281670b421b0088716fd000109a0994705e01cf00550047c001c020d
  | 7, 0 => 0x165ad6cc154ba2b41544dbfd13db80c413b5581413b0aa69137d159a130fd46b1297dbf812373fbc12344f22122445001217d2181217d09b120d0f3e116af1411090d493100754e30f3ad1d20e8f819d0e5432af0e262e370e02eb100de4d43d0d69f8b30cf472090c51f0e90c3bfefa0a91bd830a74d4000a6e173a0a4627ff09cbe13e0975d7d209380fd40891d3ec0868d31f080ed28007f001d1074f5184074862a90703f3cf06702c4b05936841052e828404c274a204bc7839048b09aa03d71d2a03ccfee403a59d550352193f0313334202f6ee5302dd727602d6b5970285c8da025be6850205049601e3fbdb0184448501701e9d00e3454100ddacaa
  | 7, 1 => 0x2763609f274327e326eae30d26bde4b62604191425fbf88525c8bcd825c10396259602d125771f2b254d36b024f5ea6824a7126b23d7e80123d66c0123bd7fd623aa1506236221852306372522ee6797227764612272cfa3223b4133222cbc9921fca9e321c04532218e6eda2141864720d44a1520ae554020a45b0a2095c482208cfc252086e9f02014f6c6200418631ff503dc1ff036351f83d1e61f061e7f1e9c7e4d1e01f7391df2033f1daf3f791cf51ab41ce915e71cdf080d1cbc460c1bf5e1041b8667f21b5765041abab8251ab40ebc19542f8a193520121931313f1930386b19011df918b8204617e62cd317bf34b417219a4d16d9da46168c0136
  | 7, 2 => 0x395d73d2393e2975392f8f263918c5e238ed7a2d3785e04c375409f437235dc336e9b4de369c324d35e71c7334a6bbf3348bc674347febe2342ef2dd33a2557d33a1d4ea338ca333335a973e330fd5ca32cecd49327d376f32607e9c3171993f3154b12130fdb59830e893b330c1874830be63353061e1e030166e862fa1bc442f4f3ae72f30353c2f2ce4cc2eeb9d9e2e2af0ab2e110d612df7d7e62dc2b55f2d8fa4172d7556fd2c9dae692c2916912b7c21eb2b7899f42b6264c42b0f830c2a9d14172a5677f52a063f6b29ffda8d29ef0c8229e3487529d8b8d129b9032429aa2f7d2931c02928d519c928a985ec2891e9e2283e128927e586f3278b7ca5
  | 7, 3 => 0x529eb81251b27c0b51755fe350d6549e505c8c794fe731ea4f3dc68f4ee0995c4deb8f024deb255e4dabed604d3882744cf7253d4cdeec904cc975b84cbfb1264cafc42b4c1affd44bda97b44b19bd6e4af7ca634ab6d73b4a50ca294a2d75e249dd75b749d14abc499192fa4982a83a494dc8ea48eba98648e36a4a48d1af47481a5d4d47fa2491477d641f471f10cd470492d1467018b645c7f056453a4809449cab7f4412fe8643c02be143ad75c14183e57e4128b8584062af313f61959f3ed3e4373ec585cf3ea6761b3e9706b43dc59a353da1925e3d6d90453d53b7463bdd40a63b9a69de3b71b4d33a7021c33a12801f39e73519399419c3396f1cf4
  | 7, 4 => 0x6ae472906ac05b686a5d6d8d6a24140c69d17f0b69cebe9e68c92074679e92206770f1946769073666f5fa0d669befb86602c52a65a3f96a65a07173655ad6176522b22b64e7d4c564e4a61b647e4f74646ba50c6464726f63e0daa363d7187c62f4f7ad62e9a1cf62d1bbfe62ccf2c462551a0361dfb50661c4ca095fe8db155fd8f5d75fd6aac35fbe7b1f5ea905645e588f0c5e2af37d5e248cf35e21f32a5dbf7c615d2738d75cc5affb5c51668c5c4423e25c19f3645c09abb45bc1c96e5b839fc65b5bdba75ae63bb05ace75935a3f1ea559a76ea1577cac4657105f8756b3e7e0551bf51d53f4d42853e2c52953d021ab53c3432c5339be9452d7e4e8
  | 7, 5 => 0x82af60f18159c9f080b06233801ee4e37ff077797fbbfeb07f7740317f16c98d7ebd748f7e36f1407de8f39d7d58310d7d31c4957d2b15527d1f84c27d0e86b97cff4c067c558fa17c23b9497c09507f7bce67de7bc7bc8f7b4e07a07af61b5379fe75a0798cf91f78ff5f56785591a877ed71b47703b2f7769a714c768628ac76689af47609b9cf75b65fd375890611754e146e744c28c073fad5ba7340ec50731dec5972b66a127261ed7972395a88722a8a6e71e9d2a170abde946fea429c6fdf32616e295eb96e0aa3406da1d0876d95e93e6d25bd346cf2dada6cf2899a6cd6c8606c85ab036c8448876be9d66b6baec7116b71051d6af397156aeb45f0
  | 7, 6 => 0x97457b0a9745669a974009a196e4dc7b9667385795e0fb979537d78c94f64d12946403759430861d93da54a193cfad2f9329b4689315886a92ce3a7a9267466c91568e019113a2ba9110daea90faa97290a7af9c8ff1716e8f7a01798ef38f198eec82708e9fe9448e9086588e112fb38deb1aab8da15e9c8d6196138ca0d3198c2801cb8bcf54e98bc0a1cf8b4205528b2c5d868afb01f28ac96ee18a9398608a6c67b389a81592890870db880948ff87e6404787af6dbb875e0a18872c744a86a6bff686a4b7d6868e9052867a87588608797c856969d585325e86851dffa6848f9194847892e484408b8683b5fb248395fa12836a57f8833909d282c79095
  | 7, 7 => 0xa75ba966a6f2a527a6eefa16a6971700a6317da9a6206683a5b7b460a5b70c88a5b5c75aa58a00bea53e5d47a4dddfcfa48c7509a454e127a4102773a3b43106a378b4b9a30fcab5a21bb82fa20951b7a1d88848a1bba7cca1805d3ea17419bfa16d9a7da13bc272a11191f4a0d8e4b1a0d5e1919fe99a059fdc26a59fd19a899f27e2609f0c4dd99e937c8b9e5494c79dede79d9dbd96649d8adec59d693aad9d5e80fc9d56dcac9cde526c9c6c5b109c542b6c9c2486ca9be8896a9bc1b33b9b69b2ca9b16581e9b06e3989ad328379abf43489a9081629a552cae9a1ae87b99eba4729995b958996999e498ede31198d14287985f992397acbdb1979656a2
  | 7, 8 => 0xbb4a70cabb3418a8bad1e529bace1b3bba80a4a1ba1b9cc9b9ec1687b9375b9fb8d73c9cb8980e8cb88be143b846c6edb7f81430b7ae08a2b7a1f54db78e6097b777c4cfb7599c14b754e947b7274f7bb68be1d9b678c9cab613cc58b5f12616b5cf45d4b5a174f8b56e394bb5582c3eb4c678f3b44b4698b415c00db3dc40a1b398956eb30c7f63b1c24a7fb17be717b12b8a76b0c4f8d0b0ac76d7b03874f0b03607c1af95b2a8af478306aef18a41ae500f21adcb1738adc0bf04ad977fb2ad87244fac9d4b7eac82173dac52b293ac013418abed989dab6b9f0daafa63baaaab4b85aa5056b2aa1d5a1ca9f54c86a9430d46a8ba78a9a84c7657a7f8d5d5
  | 7, 9 => 0xd1d9f268d14ba1afd09f043ed040fdd5d02833bacf765337cf1008b0cebd5b67ce9ae0cdce85770ace2a00c4ce143b7dcdf784aecded8847cd9d19fccd679067cd3d5fe9cd277a05cd203388cd09af41cc7f1d10cc61e840cc478247cb5a5184cb37e1d1cae3e5e9ca3cff01c9e3a425c992ca3bc861f688c7bc245cc7a5f6c4c6ecea6bc6ac3bd8c5eadf37c5d24de4c5c05a0ac57678aac56d8e55c47709d4c45af3f8c3c6c763c31792f3c2cd0c77c28f84f6c23759ecc22a08b0c1ae50e5c1a5fa8ec1609695c11c134cc0b3ed53c07bc497c047c27ec03691f8bf40bc43bdb64b1ebd816734bcb49530bc9c0c5fbc59c526bbc864ccbbbde046bb8c09ee
  | 7, 10 => 0xe84af824e6d02b6de6ac7296e69c1567e4cb9d88e485ba91e44dda14e44caa7be42b10f6e3d9d697e37f4679e2e25028e2e1055ee293de15e2443485e13c0a65e123dac1e0f8803fe03cf6cae02af850e01c9ac7dfcc4edcdf742c6fdeea97d0ddf25f6fdda7b50cdd6b91dedd29083cdc9f5b07dc71d6f2dc3d052adc185a64dbef145fdb80ec10db57c61adb126aabdaf4f444dae8fa02da7d8061da208f12d9ec8cf9d969bdaed9521e35d92f797bd925983fd8fdc39bd8efed87d8c02ba6d8196692d7ef4a94d7e537bfd72631afd7244ef1d633f60ad600ba5dd5f04245d53e2f9dd512fa53d4e71ac7d4a2d4acd4a27a0dd42cda16d28a48fcd22a196a
  | 7, 11 => 0xffa1947efee3b517fde618fefcef2995fcead502fccf5712fc792c06fc5978d2fc29c4fafbc92630fbb3eaeffb3647f0fad5b815fabe59a7faa06856fa0eb0fffa0434e2f9b12052f905cab7f8e7fe4bf8cfcea7f8b10098f8aa079bf88a04c2f86e9ce7f7d7dc52f78595cbf6d0cfe9f69b7680f6819ca5f5a8419df5788333f55976bbf54c801ef4e3d6c4f4cad83af494a606f48dc47df403192cf3e928d1f367cc98f3412ecff22a66b7f0b3f493f0b3b958f06e3af4efd70c9eef505835ee9f484bee573222ee4b3756ee1c3b25eda63b9ded8598dfecd489f7eca9b022ebe9a055ebbf6fd7eb9112ffeb693e5beb5b6847eab87239ea86bbddea5ac554
  | 7, 12 => 0xffed5e5cffdf9f6affd52eb8ffa51c9e
  | 8, 0 => 0x15d593211526407d144d75e413d5d67113753dcd13741cbf12afea6012859ef0121250461203cd3d11f56dd811f2fca410fb98ac0fc3b1df0f3fa5900f3ad1d20f0eb80d0e0815b50dcb36fc0d82bce40d35e4690c773f860c61d3620c0d30c80bfe0a830b0609310abeb7b10ab35a530a944c7d0a39349c0a1fa6d609d68ccf09b19a35091c8009090539cd08f35af20833f08107db97c807d6e69c07c4f17b076dbcc5074f5184069910f8068a0226060e483705dedabf0542e9eb053879fc052a6dd704f8aa7204d926380449746d03b7b653039fa6b5036a18610335e21d033360f9031a46c5011ae94c0109c30d00ddf2a30028e6e600274461001a2430
  | 8, 1 => 0x2dc2dfc42dbc729b2d8fa4172d85324f2cb507312c76797b2c54b4db2c15bd4a2b6edaf12b6a57012b1fd4852ad6a3842a92cbe42a709c152a03bd0c29c1469029b90324298a64c92946da2728e43b1e28c93b4a281f543527dc96a027b71d7426e82b01265163082603f20d25cf8ed225b8ea7e254a64ef24ebbc0224adcced2456a3632406283b23d66c012337f35b22a83ace227957f72272cfa321d1e5fa209f67771f5f298b1f233dd11f1de2f31e52e8751e4a28f41e4504de1dedaf2f1d6cc1251d29cf891cca14431c4f9d401c4397801c21cf931b5837d81b23c1681a8a871e1a80a4a91a512f1a19d9378519adf7131795e897168f19c1165c0719
  | 8, 2 => 0x4127055140fbaa51404f1c0b404bf199403c12c63f96d4a93f6bf1183f4c73e93f2081f13ef803273e95daab3dd5d1c13d79f0be3d5b38783d4653de3d421e443cecc7523c82caf53c72e43a3c5a87423c47a3c83c1a0eb13b833cf43b7a38d33a93fdb63a5d6d8d3a4adc8f3958a0f3394fb8b438e13390386f3fd6375cae6737599ab236c21e2336b8da2f36a4a3bc3674907336650291360eea82357b370535758c3a353ad8eb351f4ba53517af4534f24128343d60ba330fd5ca32f7a6263209bee431f62cad31e4c1ee31cd2cc231caa44b3157935130f8a76830be6335307e3de22f6adf782efd20052efa42272eaf12402eada9342e5ad0f42e4d5981
  | 8, 3 => 0x5c4f4d0e5c19f3645bc117205b75e7395b642e405ab1743c5a85d80d5a718fc25a659f51595bcad8586cdc5d5843cc1457fb0ff15709eed657071c3856f6dacc56d70d6f56cab36255ca6f1f54faa4b654e7127f548865cf547a381d546451005408293353a138d5536d36bc53580fea52d9dbb35288adbf5259d3f651755fe35169f3c25148bef55146eedb4fb656414f47666b4f402cf04ddd2f934d1f0d0a4d0926484b8bd0864b7de2204ad6c4c94a558d7648c49ed0479eb2bf475dbbe84732c7a14719203d46a00c7e46710d204601619d45f21165455186bb44fac76444bce07c4328eb0143007ac4429c681a4273a13c41cdcf1041a5e610416d3a76
  | 8, 4 => 0x6ffb47d66ff842d26fefbffa6fe334a96efb5b9c6ecbe70b6ebce14c6e9f6f316dc9ac696dbc6b376d7021b16ce1db266c6fb5386bdfc9916b6945db6aa615616a08f33d69f7689d69a020e96992b6f76990f250697b9b7e692997356905f1de68f2e2c1686b79bd6820446d67fd978d670c27f96673a3f36633c4bb65a9e554658d4dec6589e6d0653f8376650d018564fe0ced64551b28640b0b2163e0daa3632cf89862fdb38362e4a82462df2e22629d57ab623d59bb61ba2ea661acaf40619d587e615fcb7161437d3a611f4c9560e2837260b4fdac60800df65fdbcaf95f9c88fb5f0070025e9179445e6fdd7c5df314645d2251fb5cd9d4965ccd1951
  | 8, 5 => 0x85e9baae8533b156848e7339847d64f5847427a684515c62838f11738335bccb81a96b4a81825f168166b81280f867438065600a805cdfa1800163fe7fd0a08c7fc58d287fb76cb07f4e6f717f3218677eb1fcf27e66cd0b7e29b6107e1a41d17df89e587d7af2fe7d4fed507cd1c3137c5139427c35fc257bf5a68f7be7163e7be224367be06ce07b9511f57b34b1e67b0689127a7d51517a73dcc57a72d59578cb407b78bbf1df789c2ad67761408c775fe21d76f5200b769239d876104223757c98e9757993917506df3b744b2fc6742490e1740f0c9873f5bfea731551ac726882b6723112c271df6540716e180b7124643070c409cc709f29e0709007b3
  | 8, 6 => 0x9f665d639f0c4dd99ea809f79e937c8b9e80c2f39e7fde839e6b37349e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089c2db8489b2729919b2579739af4a6149a6fb1559a64342499e605dd9980045f9953801d9917c933988a940b98183d3a980b978697ac1cb997a08bf0971576b396d0746a96bfd52d9676bde996598bf095a5e4029510fdda9501a0859422854893ed392e92e0a5cc92b76c1d924c0e4492251e769222e77090bdf75290af3f8090a7af9c8e6174548dbb17a38d7050208d6196138d217f1f8cf9d90f8ca08ee28c564a1f8bfe1f158b313f378a80765f8a59084f88d05816887fc317882cc92987eccaff86df1b5f86ca8c49867a8758
  | 8, 7 => 0xbca76cc7bc61b383bc493651bc1bf5eebbe65413bb73ec4ebb314856baf6b536bac7e909ba9d028bba6412eab9a9397fb94a71c2b91526ddb893fc46b777c4cfb6b87180b68da774b64c94f2b5f3d32ab4bc9425b3a73663b398956eb36f1e86b359fd8cb3030af2b2f317fab2b08fa7b1c03c6db1835a13b0ba412eb08cb4d5ae97cbcaae42d19aadb40031ad59fbe6ad2b887fac905a35ac03c689ab8343f3aa8f5ebaaa83b7faaa179779a9dcb0daa87d0737a85be6eea854886da8249728a7d6ccb2a7b45779a787170ba7451c10a69ea38aa6132c8fa4219285a31aba40a250b03aa1f93924a1b7ccb9a11191f4a0879d3aa0580e3aa02f27be9fb75984
  | 8, 8 => 0xd4950c5cd3360f72d2ef6187d2cc32a8d292fa8ed20732cdd12c9509cfe18f39cf3c511ccf2bfc21cee4c0d7ce295b06cdfdc547cdf784aecd94c6eecd1d64afcd087d4bccf7257bccf611f9ccb1442eccaea0ebcbf8a2e1cbc2a3a1cb4cccc0cb1b126ccaea6e3dcacc134fc88e04d1c8056c20c7b2b977c78ef939c74fc98cc6ff1725c6961c3bc5d12534c5b466f5c56e85b2c541960cc520b378c4fea445c401c7bcc3fbbc62c3c94e1ec397ce49c2f82f95c2838668c24a4dcbc1c961a3c1b2fdc6c1a17268c188a4c0c0b1d38bbffa6377bf604b5fbf203be4bf043721bee9bc69beaa9bedbe9151c1be46a967be3cff8dbe137c31bdbf2075bd29a123
  | 8, 9 => 0xecdca221ec49cb77ebbf6fd7eb6e52dfeb693e5beada512aea5ac554ea52f08fe98d012ee945017fe90c618ae8518078e8083267e79942e3e7919837e7484ecae71ca81ee682d354e5b9d19ce5b3348ae591dc4ae57b7d34e4f1973be48b24f7e42de242e3e7eb29e39c45fae2b31bb3e2a438f4e2699555e1daa23be1b418c1e052c65fe02ff8c6dff6d8e6dfb16006df752a01df632782de2301cdddcd7784ddcd5c28dcdb46dbdcae7700dbadbba2db22e5a3da3e4308da3bba91d9ce1a0cd9572f2ed94d664ed8a058a1d85ec19bd85dc771d7cb2525d7202886d70629ebd6d9413cd64c5e49d5a17579d58cc4afd56e1b5dd54d50f2d4faffb6d4e71ac7
  | 8, 10 => 0xff4ee851ff1600c5fea82cddfe2600bafdf36a02fdcbb131fdae81a5fd7c02acfd3f6a72fc9a46a4fc481500fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa15893bf98822def9305a69f8213c27f7e6f7f4f7a2ccccf6b1a46cf65a6128f589f083f54c801ef50052a3f4d53b27f4873ac1f3f7ad9df3e99500f3b5d1abf3481209f2d76f2bf2d2750bf284aa95f2721ab8f2355aabf1c13b9ff1b3c92ff1585dc2f110d2ecf0cb414af0ca0198f06af465f02010b5efced22eefbf048eefa22a00ee9ef714ed4cb68ced407379
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa179779a31aba409222e7707b9511f5586cdc5d475dbbe83f2081f13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc2212401844248030884900620c5201
  | 6, 0 => 0xc2212401844248013062900b00c4200c2212401883148040000002360812026c1024040000000f0884900000000026018840119210815b040901300c4200c420a40b884148170884900230842014c18a40388414817088490061109200c2212400d820480b1062900a60c52010000000000000010000000261109200
  | 6, 1 => 0x212201883148071062900e2105205461084020000000d806210061109200
  | 7, 0 => 0x202020000001c00090810000e1000002c20a00210404000b08100000002000000040000000400030800000000400180200000000180000001000061020010a20e00300408000908000000008002082020000001000000028000a1000000000a003004140000002000000010002420200000004000000200000002
  | 7, 1 => 0x1c20a0041441400620800000000300000010000000040001080800c0100000000000003841400000010000000700000010004004040007082800000090000000800414408000000100081102001082020000000c0000004800000020000000e000000040003081000c01020020020200000020000b0810000e102
  | 7, 2 => 0x1000000000000b080000000010000001200050414000000080109100000000040000000c0000004000021020002c20a0003840000000018000610500024202000284040082882800000030020a20a002104140003081000000070018a20200028400000a080801011050028020a00000024000000280014101
  | 7, 3 => 0x12000484000060082800021020000c2020005041400000040000a1000000000800000024000308100000004000000080031040000000028000000200000000000000080084880000061050001c20a0000000800090808000a1050020a204000284080005081000121010002c20000510404008288100000007
  | 7, 4 => 0xc0000840400010810000a1010000000e004244000001081000000020000000000520401b040901000000060001c20000000018000b0810001610000014204000000180082080800000090020a20400038404000000280000005000902000005040400000030000e1050000001000000008000000180000003
  | 7, 5 => 0x1c200000000031082902800061050018a20200058408000b081000000070000000400204408004608080012101001802040003840800000028000a1000018a20200000000000000380000002002002020000841400000028000000000000012000000140009082800161000002420a0000000400000028008c101
  | 7, 6 => 0x12004244000003082800000050000c2040000002400000008000000200000004000000180000002800c51010001420200048414000b081001401010001c20a0000000c0000000000c01000000000c0004840800090800000000200000000000484000000001800021010000001200314404000000080014101
  | 7, 7 => 0x282000000001400000008000e1010020220a00008404000708100000006000000000040440000828810000e1050000c2020000000c00000008000e1020001c20a00000014000a08080104101000000060000002400808828001210000024202000000040060080000061020020820200058408000508280016102
  | 7, 8 => 0xe003004080060081000161050020a2040040040400848800014810000208202000000080000004001091000002820a000000080003082800161050000420200028408000000400000005000000060000000c00010810000000800000008000584080000001000000000000000600000018000000400000005
  | 7, 9 => 0x2122000000002000070800000a1000018820000000000000a080000000070000000a00300408000a080000161010002820200038400000000380000000000000020000841400070800000000700102204003144040000001000000010009020000000020000000400000002002122000041441400070828000a100
  | 7, 10 => 0xc2040002840800000008001410000000006000000240000003800000020000000e0005041400000028000000300004204000384040084880000000050001c2000000840400030808000000300000006000000140000000000161010000000400000008000a0828001210500000006000484080001082800c8100
  | 7, 11 => 0x4204000284140003080801041010000000a00000024000308100000005000142020000001c00000040000000600000010003004140000004801051050020220000038408000708100000003001002100000000000050828000000300000000003144040084880000000080000000e00000018000308100140100
  | 7, 12 => 0x20a204000584080060081000000020000000c0000000800600800008110200000004000000080000003800000010000c204000584040000002800c4100000142040040441400050810000000200212200000504040007081001001010001c202000484040000002800000050002420000050400008488000002102
  | 7, 13 => 0xe00050414000508080101105000000020000002400000008000000500000008000184080000002000811020020220000058400000000400000004002022000005841400000040000a1010000000a0002840800000028000000100000004000000080009080000000000000000e00038408000000100105105
  | 7, 14 => 0x2000000140000001000000040001420a0001841400600810000000200000006003104000040881000161020002c204003144040000003e20c52010000000e000000180009081000000080000000000410404000b080800161010001c204000000240062880800000000018020a00018400000000100002100
  | 7, 15 => 0x282020001840000070808000000400200202000504040000000000161020000000f844248000000000800000010000000e0000001c0001081000000030001c20a00018404000508080000007000000060000000400080808000000800000000000084140000001000000050020820200404400008208080012102
  | 7, 16 => 0xa000000040064080000021050000000e004244000005082800c41000000c20400300414008488000014100000000000000000c0001080000000080010820a000384000000001800121020000000a000084000009080800021010000000e000000240003080000000030000000a00000018000000280048100
  | 7, 17 => 0x20a20a00520400000b080800161000000420000000014000a08000000006002002020021040400000010000000900188200000084140005082800000000001420400000008000000200109100000902000003840800848800000e10200000008003004140000004000000040000000000000014006208000000001
  | 7, 18 => 0x102200000384040000001800000070000000000058408000000180000001000142040001840400628808000610100000006000404040009082801011050020220a000384040000002800c010200004204000184000000001000000030000000400018404000b080800121020000000c00000004008288100105102
  | 7, 19 => 0x8004144140007081000c41000000c20a00050404000000380012102000000120005040400000030000a10500000004003204000040881000161050002c2040000002000000040010510200024202003104000000002000c01020000000600018408000000080084105000000000000840000628808000e101
  | 7, 20 => 0x1c20a0001840800000000000000200188200000184000000000000161020002c2000002840400808800000a10100212200000000240000001800000040002c200000000040007080000161010000000a000184140000003000000020001420200000020000000000100101000242040000000c00000048000a100
  | 7, 21 => 0x10220400000008000b080000000000000c204000484018062100001011000018a202000584140062080000000070020a20a0000000c00600800000e1020001c2040000002000000000008c1010002c20a000000080000002000121010000000800058414000b080801001010000000c00058404000108280000003
  | 7, 22 => 0x20a204000000140000001800000040002420a0005840000000030000210000000000000000180005081000000090009020000000000000b0808000000300000000000000040001081000000020001c20a000504140042082800000030018020a000000080000000000000050000000400000014000708100000001
  | 7, 23 => 0x2420200008400000000100000002000000020000000c000b080800121010018020a0002840400000038000000200000000003004080009082800000060002c20a00000004000000380081102001022040003840800640800000000500180200000284040000001800c5101001802000000001c008008080014101
  | 7, 24 => 0x2420400058408000908100000002
  | 8, 0 => 0x2004044140000000800000020000000a0000001c000000280000002000000020000000800070810000a102000000040000001c0000000000000020020a20a000000140000002800000050000000e000000040082881000000030000000c000000000009082801051020000c20400008404000000300109100
  | 8, 1 => 0x4000000140000000800000010000000400058414000308080000000000282020000001c00000028000000000000000000000080000002800000020001c204000000040000002800000070018a202000584080000001000000050002420a00048404000a080000000010000000a00008414000908000000007
  | 8, 2 => 0x2000184080000002800000050000000e0000001c0000001001051050001420a0042440000000000000000100000002004044140040881000000070000000000000018000000100016102002122000040441400000038000000700000010000000040000000000000010000000600000014000708080000001
  | 8, 3 => 0xa000000080000000000000050020a20a00050414000b0808000000500000000000000040000004801091000000000000048408000a0800000e10200000000000000080000003800000000000000800000008008088000000005000282000000000c000b080800000030000000000048408000000100104101
  | 8, 4 => 0x2820a000000000001082800000020000000400058414000000100014100000000040000000800808800000210100000002000000140000001000000020018820000300414000000400000002000000000000000000000008000000100000000000000180000002800000050000000000000008000000200000002
  | 8, 5 => 0xa0000001c00070810000000500180204000504040000003000c41000000000a00000008000000380000002000000040000001c0000002800000000000000a0000000000000008000000200000006000000000000002800000070000c2040000001c0000002800000000000000200008414000000100000002
  | 8, 6 => 0xe004044000007081000021000001420a0000001000000010000a105001902000001840800070808010010100102204000000040003080800000010000000a000184140082080800000050020a2040000000800000038000000700000004000000140000000000c01020000420000314404000000280081102
  | 8, 7 => 0x4000000080000002800c41000000c20400000000000000280000002000000000000000400000010000e10500102204000084040000002800000000020220a000000240000001000061000018020a000000080005081001011000020a204000000080000000000000010000000000018414000000000000001
  | 8, 8 => 0x42040000000000000010001610500000004000000140000002800000020000420400000008000b082800000020000000a000184000080882800000020000000200000000000b0808000e102000000040000000800000010010110000000000000484080062080000000050000000800000014000000080000000
  | 8, 9 => 0x20004840800000028000000700004200000000040000000000161000000000200000008000708080000000000000080000840000050808000000200188200000000040007080000000070000c20200000004008288100000001001022040000001c0000001000000070001420400000008000000080000000
  | 8, 10 => 0x2c2000000002000000010000e10500000004000000140000000000021000010220400000004000b0828000000100000000000484140000002800000060000000e0001841400000000000000500208202000000040000002800000010000000c000000100060081000021050002420200000008000000280000000
  | 8, 11 => 0xa003004080001080800000020000000400000008006008280016101000000000001840000600828000e105000000040000000400000010001210200200202004144080000000800161020000000a0001840000000000000000200000004000000140000000000161020000420a00000014000000080000001
  | 8, 12 => 0xa000000080000001000941000000000a0000001400050828000000100000000000000080001081001051020000000a000000080000002800000010000000400300400000308000000001000000040000000c0000000000000060000000000314404000b080000000000000000e00204400000000100000001
  | 8, 13 => 0xe00000014000000280000002000000020000001800000038000000200000008000584140000000800000010000000a0005840000000000000e101000000000030040000090828000000200000002004244000000003800000010002c200004144140080880000061010000000400000000000000100000004
  | 8, 14 => 0x600000014000508000000005000000040000001c000508100000000000000020000000400000028000e1050002c20a00300408000b0810000210200000004000384140000003800000010002c200000484040003082800000020002820a000184140080080800000020020a20400028404000000000000005
  | 8, 15 => 0x2000000000000000800c01050000c20400000000000a0808000a10000000000004144140000003000c010000000008000000000000001000000000000000000300400000000100000007000000040000000400000028000e10000000000000000040000001000000050000000400000004000b08080000001
  | 8, 16 => 0x18020a000000080000003800000020000000a000504140060080000000050001c204000000080000003800121000000000200000008000508080016102000000000003840800000028000e1000000000e0000001400000010000000700180204000000080000000800061020000000000000008006288080000006
  | 8, 17 => 0x80000000800000010000000500000004000000080000002800c0102002002020002840800000008000000200000002000000080000002800000010000000a000000080000001001011050000000e00000014000000100002102000000000000001c0000001000121050002420200000014000508080000001
  | 8, 18 => 0x24204000000000007080000c5101000000040004840000000008000000500000004000384000003082800811020001420a000184080005080000000020000000800204408000000000000005000000000000000000050800000000200000004000000040000002800000020002420a00000000000000100000000
  | 8, 19 => 0x40000000400000010000e1000000000a00000014000000080000002000000000041441400000000000000600000002000000080003082800021050020a20a0000001400050810000a1000000000200000004000b0810000a10000000004000000240000000000121020000000400038414000108100000000
  | 8, 20 => 0x20000000000050810000000000024202000000140000002800000020000000000000008000a082800000020000000a004244000001081000000020000000400000014000a08280000001000000020000000800000038000000500000000000504040005080801041010020220a00000018000708280000005
  | 8, 21 => 0x50000000e000484000000002800000050000000a00028414000a0800000000100000000000000100000002800121000002c204000000080000002800000050000000a00000014000000000000001
  | 9, 0 => 0x28000000500000002000000140000000800000020000000a0000000800000010000000200000004000000040000002800000000000000a000000000000000000000010000000400000008000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 9 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 70 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 70 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 737 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 737 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 555 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 555 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919365575432624356340099186688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109882__k11_aux

theorem PEqualNP.Outside.V_meta_109882__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919365575432624356340099186688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919365575432624356340099186688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109882__k11_aux.upper, PEqualNP.Outside.V_meta_109882__k11_aux.lower⟩
