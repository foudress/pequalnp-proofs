import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131947__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x3030ffff3030ffff3030ffff3030ffff3030ffff3030ffff3030ffff3030ffff
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xf87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87ff87f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x30307f7f30307f7f30307f7f30307f7f30307f7f30307f7f30307f7f30307f7f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xcc0088ffcc0088ffcc0088ffcc0088ffcc0088ffcc0088ffcc0088ffcc0088ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfc30f0fffc30f0fffc30f0fffc30f0fffc30f0fffc30f0fffc30f0fffc30f0ff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfc30f87ffc30f87ffc30f87ffc30f87ffc30f87ffc30f87ffc30f87ffc30f87f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00fa5ff0f0f0ffff00fa5ff0f0f0ffff00fa5ff0f0f0ffff00fa5ff0f0f0ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff00fa5ffc30f87fff00fa5ffc30f87fff00fa5ffc30f87fff00fa5ffc30f87f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (22, 6), (16, 20), (22, 20)]
def r1sG : List Nat := [16, 18, 22, 16, 22]
def r2sG : List Nat := [0, 2, 6, 20, 20]
def mpG : Nat := 0x1f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (10, 2), (18, 2), (10, 26), (18, 26), (24, 26)]
def r1sG : List Nat := [8, 16, 10, 18, 10, 18, 24]
def r2sG : List Nat := [0, 0, 2, 2, 26, 26, 26]
def mpG : Nat := 0x7f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdb5482f2889112a078668e3228383a16
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280029010101808080941400028002804040000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a30d166883
  | 4, 0, 0 => 0x8b3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x154379aaaa8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x783f9c3870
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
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

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (10, 2), (7, 3), (7, 5), (7, 6), (7, 15), (8, 12), (9, 11), (9, 13), (10, 11), (10, 14)]
def r1sG : List Nat := [8, 9, 10, 7, 7, 7, 7, 8, 9, 9, 10, 10]
def r2sG : List Nat := [0, 1, 2, 3, 5, 6, 15, 12, 11, 13, 11, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 16
  | 4 => 42
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf117aa80e8c89879e85b695ce722700be34db45aab92ee7aa7be32c9a560768f7e8ab4096a6c4b134e59e5aa284913722699d0f4247457c12186c64313aece06
  | 4, 0 => 0xfceef581f85d2ae2f320d3cae722700bdca20174db2daeb8d765aba7d5ebc126d18541d9c9b5fc36b1285e5cab92ee7aa204fc809c77ee499a070b5197edad7294c51dbf94a318a488e1481481ad68237b9564e86ae31ad2612867f55d53ac4459359c2e57e3d3b056349132512186814334ab6a31fa6da82eedca3129bc830228491372247457c12001c48e1f38441616bd304915c7afe60d2c5d97094d85be06d20bb706c3aca6
  | 5, 0 => 0xdb2daeb8d5ebc126cb5d2961c43dd8e29a7ddb10612867f557e3d3b0366ccbf5365e6ce42c89b5bf2849137222bb940816bd3049129291b90fdaabe90c3cc1b207006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0f0007777f0c08888ff00f0f0a888
  | 0, 1 => 0x8800f888f8f88080f8f00f0f00fff080
  | 0, 2 => 0xaa00aaaaa8a8ccccbbbb33338880ff88
  | 0, 3 => 0xccc0aa88dddd5555ffccfcfcc0c0ffaa
  | 0, 4 => 0xa0a0eeee2222fccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8144d004f308e04c10c9304524c20ca308528c234c308b0cc328930880cc204331c60cc204530840cc20403
  | 4, 0, 0 => 0x1c65164084516408164346c2043408d043409a6564002043300204530540c94601517405458940960ca4081515408151340810d241c20434
  | 4, 0, 1 => 0xa005640020ca30817d6408151e451628940810c5405470940815c3408175c4402043408171240810ca40815034081505409470a40815164
  | 4, 0, 2 => 0x8118340810cf408188340010c930810c9409458a409a043408151c40810cc40815a14
  | 5, 0, 0 => 0x2054710205458350815165d4205458a50020540d00081516408151649470815165081194594000204330818945940054589460205459420545a3508151625426815165
  | 5, 0, 1 => 0x9458a4
  | 6, 0, 0 => 0x815164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff000f87078078f87078078
  | 0, 1 => 0x78078078078f87078078
  | 0, 2 => 0x30237a078c7c3fb383078fff
  | 0, 3 => 0xc7c37acfdc85fffc7c078fff
  | 0, 4 => 0x78f7e302c7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0ac0ab7ae0548fc0af0748
  | 0, 1 => 0x540fc8ff8040ff050f03fac0
  | 0, 2 => 0x74075a758d6c7db293540fc8
  | 0, 3 => 0xd60748ded8a5fecffc860fda
  | 0, 4 => 0x250f7e212fec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (7, 3), (19, 3), (7, 5), (7, 6), (22, 6), (16, 20), (17, 21), (22, 20), (23, 21)]
def r1sG : List Nat := [16, 17, 18, 7, 19, 7, 7, 22, 16, 17, 22, 23]
def r2sG : List Nat := [0, 1, 2, 3, 3, 5, 6, 6, 20, 21, 20, 21]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97f5e2dc73b06e0f
  | 4, 0 => 0xc5a03d88a7c90e058a1670c0435130c221d5ddca
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffc000c0aa00aaf000f0cc0088ff0000f000a0cc00cc
  | 0, 1 => 0xff00aa3300330f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0xa240424594205844057424654
  | 5, 0, 0 => 0x24054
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
  | 0, 0 => 0x68ce8a7ace8cfcf97ce8cfc
  | 0, 1 => 0xfff303317
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0c0a3afe0018f00f200dc
  | 0, 1 => 0xf3af2301f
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f587f6a35c5adfae012c857be2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_26

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (10, 2), (18, 2), (22, 6), (8, 12), (10, 14), (10, 26), (16, 20), (18, 26), (22, 20), (22, 30), (24, 26), (24, 28)]
def r1sG : List Nat := [8, 16, 10, 18, 22, 8, 10, 10, 16, 18, 22, 22, 24, 24]
def r2sG : List Nat := [0, 0, 2, 2, 6, 12, 14, 26, 20, 26, 20, 30, 26, 28]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd7fd24ddccc66dfd3935756a71b418088ce6c9a87625a8b65e3413a63a7ba1b4a25592d3f3835163b7663c038aa8b41144b960203f3aa1e
  | 5, 0 => 0xecbe9476e7827bf7c9b6fb73c84f0f715afd4e8e586372364f65886136e74ff530321bdb268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000151514142222222255555500aaaa888954015402828282844440000
  | 0, 1 => 0xaa88aa8911111000888aaaac444555522220000444444440002aaa80550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x721e421c9471a8421094721d472604721c415894721b421a9471084726544210432104
  | 5, 0, 0 => 0x715847215a57215950721a47f2155021594721505472155072104372155
  | 6, 0, 0 => 0x72154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc68e183b73fffff7b0e53040e18
  | 0, 1 => 0xfbf4edcc79cefdc40b1230394f1a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe03ff06b73fe0ff73ae0b5c1a80
  | 0, 1 => 0xebf1ac095fdaff940252301fc51f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 9
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc21c6c3e17a4c91c0d8f81bb8ae3f5e943eba5961c2f0b03bc70fa53adbffac24531d1e
  | 5, 0 => 0xe374b20ee17a4c91bc639874aeb30c78ad69f779a757d74d8f1068278908f220571d9d084f93a7ba3c68d645360efcfa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100061000210000001000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5363488
  | 5, 0 => 0x249289451
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (16, 0), (9, 1), (17, 1), (10, 2), (18, 2), (7, 3), (19, 3), (7, 5), (7, 6), (22, 6), (7, 15), (8, 12), (9, 11), (9, 13), (10, 11), (10, 14), (10, 26), (16, 20), (17, 21), (18, 26), (19, 27), (22, 20), (23, 21), (22, 30), (23, 31), (24, 26), (24, 28), (25, 27), (25, 29)]
def r1sG : List Nat := [8, 16, 9, 17, 10, 18, 7, 19, 7, 7, 22, 7, 8, 9, 9, 10, 10, 10, 16, 17, 18, 19, 22, 23, 22, 23, 24, 24, 25, 25]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 5, 6, 6, 15, 12, 11, 13, 11, 14, 26, 20, 21, 26, 27, 20, 21, 30, 31, 26, 28, 27, 29]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 4
  | 4 => 278
  | 5 => 1167
  | 6 => 1342
  | 7 => 317
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe930a9addc4e1855003268a30811b3e
  | 4, 0 => 0x3cd85d543cb015e23c3c702e3afe0ef13a0d2f333913d57438fe7ce038c46f5d388d866f3450188332e91e4431e78ca831b1359b3074f3152fcc23562fc977282eb4c3c52e9f07012d9f46362bf0f1052a175fd629e3e999285db70727fdd4b027dbee9826ae83a7261aab5425212f2b218a12511ecd9edf1e8b64351e1928441d2a6d0b1aad141a1925b90e183e78591739a46017329dab16fd959c16cc01c316c0bd1e15955c78146f35571176509e109787eb0f61614a0dcacc660cf699fc0c7153540b8edb150b48518509fa097008caf894089d232a08660e0708525339078f5e83076ae237047872c50439e8b303ac979902a8e7e2020c80ba01dbec8b
  | 4, 1 => 0x6ff283186f4772116e2b5e796cb5fb3c6cad07946b7238816abaf0f6693a756a68b87b4f64a999c263e643bf63c425af63af2e9c633acde06226a6c4619a9ded608bae255f58bf235ee4748a5e9261ad5d9717cc5b50d3fe5b19bedb5a445cf459fa14405997998257c2fb08577520e55547c7ec53e3961d536c0e7152caa5735231cfd24f47fb034e71f4434e4bf75b4dfe1c2c4ddaaa414dc5b9784dbee0c54d80aaf44d3fc0214c5b03ae4c46646c4b34a3d04b0f6f7f4b0415ed49757a95496616224932266548dbd18f48734a32472aabaa466865fe45e19b8544c3be85434c351641f3c1f9405e681a4014e53040096ce83ec585a33e4018223dfd0e1d
  | 4, 2 => 0xa3a7197da16980429f416e709f1d5f589dc7b4979dc07f859d38a17c9d27637e9ce7a3659bbaaa459b3e2512992fa3dd985b34ca9743271596a19b4a968a919994802a9092bf624892685bb49100ceb390d3d6cd90499130903619c28eb8a21c8e5326f88e218f0b8d329af28d088f758c58f4488c1613348c0c55e68bffd7748ba75e9d8b0b10a78a4fd70088f86a3c88b230a487705fbb8701597c86b7d9ed85ea246a85b7ddce84b0de3f847edbbe80e5377080984eb880820c5e7ec9eedb7e44df017cf90a9b7c8b1ff87ab3975a7a9a96d57a4606a9792ac260775e0ef97492e0d87435e644742a199273d71a9772cec2b9720e9c0871361ffd705a3b0d
  | 4, 3 => 0xeaeb04e6eae4df7eeab4db2fe9387a14e8962896e6b7510de5d25812e5d0c1c5e3d0463fe0bf1653dc1bf1ffda6d50c5d992465ad970dc09d84d663cd7eff7d4d6268550d60e14cdd5e7205ed4ea851bd4c2efafd3c7788bcd3e7124cc384f44caaaf533c9bf7e35c953c0aec8fbc768c51d8900c4f5805dc49750cdc484388bc404bb3ac3c98befc262ea19c12c700ec0926001bf7de152bf4f6474bf42bc69bf1ed045bcb4a8b8bb074196bafe107dbad82dd9b97873e0b85af560b5133313b28c9b09b0861907acd60b34acb61296acb1b5b2ac9c5d1eab8eebe5ab759795a8c6934ea89be5a1a80d0b9ea7489366a6fc601ea652d788a5cd6739a3a8b942
  | 4, 4 => 0xfe32061cfdc45ddcfd5e56b3fc857e8dfc809f09fa989b7ffa61865cf757c688f6f994adf43ea188f43934f0f3f0aed1f31fb439f30991daf22c3d20f194a139f0c84b4fefb8005def5e37f4eeeebbaeebcc80cceb80c4a4
  | 5, 0 => 0xdfe1f160df3d2f60d89a4aa0d87c9990d71b4850d44f9f00d266c810d2582e00c41ee3c0c40b4170c1af66f0c0d99e90c0203d00bea28840b7e1f7e0b682e690b18132a0b13bc1b0af395e40a884f5d0a6fa9da0a686b9d0a3c1ceb0a30ab6309e9880209e8fb0409b6ed1409987f600931ee8d08f047f80843974f0805e09907db8b4e06fa793406f4d3d4063fb1d205d12f6805d0907e05cc659005bc3f2405b7550f059e029405750e7b05397f0b052bc248051256a504e3348704d29d09044269cd0433902b040a5c61038ee03e038bc538034df866030ff7a602ff9af5028d8dc9020ee10301e6643001dd726501c11a8a00e29ead00702d24001fa517
  | 5, 1 => 0x1cc777ed1c0502271bfb51921be8bdb11be74c3e1b9c3e561b8521741b5eab331b40054f1b0bad011ab622761a6743fd1a5919d41a2e259a1a0dc21319c6353a192aa74818f609d318d04c2b18b39d32185fb67a174696b817371abf1703c90116d16f36168be3b316856817162ac87e15a60354156e96b9151722e414be4f2213f3514f13c645b613adb4ef137bf8a91371573413459e7e133ca26c13213bf51313b8e912f5078e12cb1a8d12c54f4012c492c2128fdbbb1284f6381278d2a51224fccf119d21bf1186df65117ee7441167d70f1104e54a10ff93f81089bdda1078bbb51018e5201011e1fb0ffa40a60f5efc700f5cbaae0ec952540ea2ff25
  | 5, 2 => 0x2c3977e82c315a292c3149992c07d3a02bffd1ae2be38bfc2b4eb6922b4d99e22a73f49e2a3fbb002a289bb629947c7b298772db298244c2295d109d2947897128142b2927bf995227ac7bc027a7f65f278b8cf5278ae9e92707409226bf126e268068a42672c245264e6e1b261aab54260c9f45255372ba253d3cc7252ff26324af4adf2489e7a12455d34923e90d6423aaa9c523553e5822fd432a22f8089122e700d022b824732231f1ee21b8b216215bd24721394f3621369321211ede7620e3650d202db799201160901fd0bd051f710f011f5e40811f28dd481ed1f8881e69b64d1e69997a1e469ab01e2b2bd61dbe842f1d4a49ef1d2492181cdf26bf
  | 5, 3 => 0x382d8725380ccc69380c11a438047fbc37f3cb0937f3c48637c305fe37a72ca7379aae3536d5140836af97da369013ce35eaadc135cd135435af268435814d793547be8735447f80345a1128343a82f433ef2d0733ecb4c733a02fbf33538bf2334e2334334854273318d38133124d6c32fefcb532bab93132a642273278a768326066cc325fab923248e3cb3243867830d32c3b30cddae5309d7a6b309c73783088feb3304bb50030353f512febd9d12fdc4ba52fc274d92f6911572f10695d2f06fe9c2efa55352eb4c3c52e5711b72e430fc32e2b61852db9676b2d7f33f02d77011c2d6523922d4c76d72cbecc9e2cba54f72cadab732cab07512c93106c
  | 5, 4 => 0x449d2c8144682145443d58da440b57ea43ff60bd439dde894393fe12438a69c4434b9f564325047c42cf7070422148a541f7bea04187dccd409c40f740875d0640583bc84041f0c9403f7340403dcb08402e27634014e530400d026d3f8b82f03f700eed3f6496473f5269af3ea9c6003e2b10953e1a76623e0dccde3e04ab983e047df53d623e673d2a06c73cd85d543c4efb143bf840eb3bd29e293bd186103b78a6dd3b6654733afe0ef13ae3e8ac3addee863ababb913a5871063a5739833a5378dd3a4cbe903a45eda639ee95d539c933c13986e0bf3936136f38fe7ce038ebae6038b99a46387e343b3854ddcb384de6a838488b553844b7563838c7fe
  | 5, 5 => 0x533090ee52bbb63052b981a4529736df5269e90b51cbcbcb51bccc64517e91dd516d7f5a51683dfa51441b2e513662345113f8154fecc7774fe4b54e4fadaa144f6df6504f41f03e4ef4041a4ef336bb4ec25fd24e0751904e01aa4e4dd7c33d4d3bd2c94d3204874d0457034c1254894be291444bb77c3e4b8a3b274b85d7f64b85459d4b839fb74b7a333f4b777cc24b483bcd4af2cb874aef08c84adc45314adade164a9f0dfe4a2b2c9a49ebc53249a0739f49789fcd4964a12749628b58494fe11b4853a1a14834495b480ae47047c46cc8469b7183466865fe4660bd7246586c5c4628194b45fc5ab945dd8aa145b2cfb445a7638d45996dc044e2dce1
  | 5, 6 => 0x5f04eeeb5ef9feb95ec1210a5e5852065e1bc7795e0bbb295de0076b5dcb3f6c5db6f4b05db1d9df5d99cd5e5cf12d0f5ccca5c05ca3f0565c3c683b5c1d33d35c1197105bff2f695bbf00db5b67fb8f5b2d56a45b0aa87a5af0ec455a5f68c35a5d5bb35a370d0f5a21619e5a1ef81459e72f8a59cc217759bd77f8598fdd39596e46c359390dd758fc4aed58dbdd6458c2a78d58beb45958b3b3ca58353ef0581d98fa580ab8e457e516b657c4b6fc57b6d2df57ad9d8557aa43bd57932cc557484bf1572b943957106e5656e914d156ccd8d7567b1d0e5671b52e560ad31955d0d52f556b7955556099045558f4e45493d877548b095653aee76353a7e25f
  | 5, 7 => 0x6c3f61086b8fbf7c6b538c8a6b4903836b18b8136aeffea46ad11d356abc56b66a77d15f6a6db3496a6001ca6a4f231a69d7ac2a69b5a90469b0dde16963e39969475d2968f9733e68cc07ae68c3ad7f68a6af3b68402b8c6827ab436817d5ac6816513f676b3a40674229346740625466efee176623e0ba6620900365d4683765c01d7b65a5af896598f84e65134aa164b0a15464549e746452898f641bd79b637e4ff86353ab91633acde0631d11d96313d14562b16ba06269379f6243d9e162308d8f61ff178e61ce835f618e59a36169d7d561405f1260df4fbf60cc5d9f60a75f5b606c0e5760512559600442ed5ff5f49b5ff5046c5fd741075f755c99
  | 5, 8 => 0x7b1119587b0b75897a9faaee7a6394bc7a4606a97a17eb8779b3590b7947d8ab79404e30791e9a3778f4b6c478ee2b6078de8722785e46d877ceedad77cb8ec477a618f7779a383577691326771b0def76f6b04d76c798cd76bb8696767a5f407645cbf476266bec761f320375ddbfa374e4723574807eeb72c57f8172b6cf2d7206155471ecc13071e8488271b47ce9717a67e77171e00b716d0c6471361ffd7135497f7109f43070efe5f070ba3bf570b85fc17090571e705f695e7059f76470551e0d6f9f91fb6f7be8e46f4d0c876e7275816e2289af6d9c89a66d8218fb6d13908a6cfec8766cce95706ccd8c886c98e2f26c8a89d76c5893df6c454095
  | 5, 9 => 0x8a119f2889fcd3c389f3f5b989d6806d893f970f88bcc67d88b097c987da80ab87a9cf5587940d3a87625366874b952d8741c04b86f95def869bd96485f95f5585d98b4b852d1d1b85262caa850bb2ca849d743683e83cfd83cedcb683c9052383af142a833ef0f58326da8482f69f4f82d2017682b9bac082a8d3b98265aa02825b45208256df938247a0c681bb9fae81a8eb8e8088b0ac7feefb847fa361007f95799a7f82ab1a7f68a1647f624f4c7f0a16e57eedd2ea7eac3d937e9237117e4de0267dba8bca7d50e6be7d48849c7d2a659e7d2570687d1d03df7d0fa26f7cefe0e77cbdb3e07c94d0047c7d70457c7cbb747c313ea07c0262437be53472
  | 5, 10 => 0x988a0b5198753902986c262598333a4397e9181497e03f4097de5ef697c14c96977af9d69733f612969748b59685dba7964f3cd49624311095e4c0549561bdd29511b84094f9b28594d72f7494cca055943bae2393dec93e938ce44a93618f0992334f2a92025cac91dfa938916b9886912e87f690e0f9d090c46dd690c2725690ab5b5e90aa970a9095afed903b709390289cef8fef20cd8fee56508fb55a678f5ef2998f117c868ed1f3e38ea98d3f8e7f07338e7c33e68e5402b48e3499088de4c2598d648e498d3e06688d23d42e8d14db958c59ed148c36f1728c35bc138c20d71e8bbfe3468b61d3b48b1d705c8b10bde78ad4fafd8a9a8e4e8a6a66f3
  | 5, 11 => 0xa6852db1a63a8704a6272335a559c438a5578fa1a53f610da4cf32dea46bbb23a4599ddaa3f851a0a3e94bcea3c5d8e7a3c07c4da3bea6eba38da732a358af0ba3226f0aa31f5702a2c62570a2983573a2484f6ca2410f7ca20ab875a209be2ca1dc0180a1c7dad9a1b27092a1ad9bf7a1846328a0e20198a0cbb0b9a0b1dc2ca08fd4a5a0354472a01dee6f9fe6fa179fd978499fd40bb19f4735cb9f45fea89f0591119ece30999eb332a99e1228f89dc07f859d37e1999d371d459d21b29f9c05ce629bc610b79b24efa39ac121639abfa8a09abdc0f99a7129299a66cdb59a4a99b99a433ae29a229fac99a947c799522cb29937db8f992fa3dd98b3bfd5
  | 5, 12 => 0xb3db4510b3b530fdb373dd05b33998dfb326cdcfb317803db30b2f1eb27d4dfeb254ba67b21322b6b20ce55db20b882fb1bbac41b1471b82b134a93bb131be90b09ebd34b075d209afe893a5afe6ce8baf707e67af476e5aaf1f7016af16871baf152e33af12f1a4aee57321ae3e8e2fae08cd19adfa75f3add4e9edad76c34cad6d84d3ad4faca1ad3c476fad37d693ad35e2deac91a33eac6dfa27ac3cc255ac227bfcabf02423abe023e3ab93ddadab0ae4adab020653aa97fcfaaa3c5ceea9e165dba95f349da950a7e5a8fd3e9aa8b267a1a894177da8537a75a84f7301a820554ea7a22511a75b751ea7103b7ca6ffdb41a6d3b7ada6b05434a69a4794
  | 5, 13 => 0xc4d44272c49287bec3c728aec3a5add0c382958cc3712c60c33eac37c32c3b97c32447aec2e6340bc2986c5dc1c771f0c1a9de49c191beabc149cfbdc0d7878bc0baa434c0b57810c0926001c07f9181bfd76af7bfabcc03bf28b8cbbe54bd87bdfff661bdd79aa8bd868dd9bd76effbbd4309a5bd259e69bce70b4fbcd0cb3fbc9de961bc325eacbbeec9e1bbea9734bb7c9e44bb5f54f9bb39c1bfbafc380bba8c5abbba8676c9ba7ddf56b9fc90ceb9f19d2bb9e9577ab9e153b2b9c10c18b9aac9beb95c16c2b92913eeb8403d6fb836cca8b80c2a15b7b356aeb6e32846b66d50aeb647b6fab6429437b594e031b5496d39b51edc0cb430b683b4002254
  | 5, 14 => 0xd35098fdd27c210dd209834fd1bd0fbad1b1b29cd14752a0d1363509d04aa9add024f3e9cfaf774ecfaaf9becf9cc273cf845246cf6017cccf5ce119cf4ea2d4ce85bfd4ce1c5171cdfcc61fcde2734dcd760b75cd4d47ecccfaaa32ccd149e3cca19302cca14f60cc85d3fbcc10fd9bcbaeffd1cb89990ecb4b7dc3cb4937f8cb4823fbcb3a31e6cb2025cecb1bf2eacb18dae2cae5911acaad87cacaa19528ca635867c9e7c7edc9cbd72ac92d0c3ec9137819c8e08169c8c543ccc8ab600cc7a1d0f3c786cf15c7563ae6c74e8b61c6d889d0c6b95945c6820bc3c660c235c5d6f03dc5867b09c576411cc56bcc8fc55aaca2c5316579c52ec734c51bba08
  | 5, 15 => 0xe0ba53aae0add2dbe09fba9ce09c94dde038c1a8e0286a15e0276275dfcb1700df962d3edf74d5a8df59ce98def5ee8ede83f505de61ce18dde3504cdd7617d7dd5dcdb6dd4c0c5cdd21efbcdd0f213cdcde0780dc7989dddc502a35dc081f62dc03f890dbed5fb7dbb7411fdb9ac21cdb7fee24db6e0f90db1762f2db02f02bdae00972da9b7b3cda9650f8da8d2da9da681737da39e2ffd9d29960d9c63885d9556e9bd907e324d8b12adfd85ef4b7d8215e77d7d803fed7aa5b8fd750a5cdd72a5791d6fd6636d6859b08d65fe806d614a236d5a77d7dd592a6b5d576576ad52cfc65d4f5ebe7d41a2666d3f88dc8d3993337d37aa47ad376c559d35260c3
  | 5, 16 => 0xeebf83acee0510fbedd9ab48edd6ba0dedc670d8edb5cbc5ed98721aed7b96efed632897ed4481cced41f930ed19881ded17628aecbc7a75ecb3451becac9ddeec8c0b9eec83ba42ec4b82faec3fa6b9ebdae6bcebb8df40eba443a9eb74a620eb06f364ea9d236cea1b2bb8ea13f9a1ea132764e9a88f7de998a349e9140821e8fefd24e89e87fde8089a8de7d746efe76c8fade6ff1759e6a87266e68ef1e5e625d11de5fbe830e5a805f4e538d065e4a37513e4975eb2e4251acae41c2b44e3f68882e3dc4278e3a57a31e2b110a4e2a4bb66e2965674e2776336e2630d46e21055bfe1f22e99e1637234e13a8640e10ba3aae0e0ae77e0c038a9e0bf50bb
  | 5, 17 => 0xfce31d3bfcdd774dfca53dd3fc514025fc47d0cafc2f8feefbf6a876fbbe12c4fb85b773fadfa089fa9bc0d3fa519f9cfa47c002f9fea968f9e6ce1cf9b7f1bff9b4d14ff998f2edf945dd55f8dc32f1f8c101daf8b1541af8903c78f7fd9f4bf7f5da6ff74bd5daf6f9cc9df6c8ac77f6c2218cf6aa4640f617c8c6f5fdd1eff5f9255ef58c6091f58b835ff4e8b2fef4ccfd26f42e9bc9f403eb6df3d3cb21f3210ab8f30369f1f2ff3549f2ec45d0f2c352b2f2af19f8f2502238f24a1dd1f2060a32f1d00e6cf10bb984f0ff7ce0f0f8f698f0c845dcf05e9546f0560ff9f0518b54f00d359befc1dabdef9d623def8314b0ef5e37f4ef207daeeec8ee78
  | 5, 18 => 0xffff033affdd05b0ffd51152ffc03c01ffb7171effa16badff4b55bdff30ff4efecac087fdcca693fdc2d9b0fdb31659fd91d5f7fd7adeb8fd33a548
  | 6, 0 => 0xa71277e0a60b3610a2eeead0a09a3300a06781409f7608009c96b1c09b26f1e099c886409861b9309625039086a275f086945a308677c81084ca758082f08e207f93d8a07f50af807c871890736c0620702d25007022b2806d80d0806c9f03806c2d025064797df063becaa063034fb060de89705ee31b205bc3f2405b819630582064b0566f8380532dce4049871030496729d0466e9500462b0d6044e8a8b0448283703c1d05603b86fbb03730a790360022502ff9af502f920e902f13d2002e322b202de31300292e66d01fdf04e01c0ae8f016babf0011fc8380106501600e9e49100dfd25500b2a1590080bcb500616852005ec423003509ec0025e017
  | 6, 1 => 0x1417c3721406f3c513fb74ff13f7c29313f09929137bf8a91359a3941309aa7e130995df1286439111fd47dc11f3001b11c976d111b0f68811929912118a288b116b83c6115af43c1140864a10ff93f810f82fb010e9d43d108c470f10856b7a1070a54c103d4b3a102916810fef75350fe263470fadb8550f88fa460f66138d0f14f6730f0d163e0f0bfb1b0f0a69570efe6e230ee251b70edcab7f0eb8ff550eaea8060df4d7b40ddeb0a20ddb4a700dc07dda0db1ac100d85a96a0d7a72cd0d42a7d60d02b7ca0cf0b1620c6790470c6090fb0c5fb18f0c57b3560bbee0140b82f8fa0b67b78a0b10335a0aeb08590ae759fb0ae321810addd8b70a94d57a
  | 6, 2 => 0x1e7cc9a81e33f1491dfa34e61d85073f1d6c0d851d65457d1d2492181d153ea81d0d7b201d0cb6cc1ca642361c8abcb11c401a721b8933b41b8521741b6f9ca41b4de6391b4b238a1b298c871ae7e3481ae126f51a7f94081a78f25d1a2e259a1a017b3719bd60701949af15192a05a919142d2018dce77e189da5cf18906699187bc76318363fc8180a22d317f89e0017ed04ab17e8ff8317e0175617bb3bbc1792c8a71743637d17371abf172a963d1703ba8716e3da44168eb75b167f9671163424e81632839c161ced541608e6cf15fd83de15b4877f15982d791575c387157282eb15006b8014ac77a714aa60b414731b461469b9c61434b78c14334030
  | 6, 3 => 0x2d2a35522d1a1a0d2cce0db92cc372ef2beef5472bd1dff52ba71cdc2b8bef982b6c0e742b64e8492b4eb6922b3abacf2b3724822b30505b2b1d81db2b0e199429c3318f2955628b289e87ba288ab7a8281792352806214e277d8b32270120f126abf019267c5f24263ae2272635bd9c254f218d254e2fcc2515df97249eea0a2460e841244103562436027924236c58241cb7b2240d8b882404385c239615d423838b2123458dc72316471122f10c1322de71be22bf9c7622b7764922626f8e221a68b121ed4c0f21ed36e921ba08c4215f04ed21394f36204e41f8202bc0f71fe940211fa0c2631f7108561f33bf081f0ac5081f04f4641ef2cb391ec18af9
  | 6, 4 => 0x397f991a391cb616391c7cb838c0c70e388d54ec386b81df38584ab23857a0fd38386ec03824e1f737f5029c37d092d43764d5a9375aba073758a0b83757db613707e32736ec2e6636eb607036ab94a8364724a53646b8aa36348a5035e6edc33597aa843574b175352342d834f6373f34d8e96534b51922341abc95338293e133793962335d1f833344a6163343e39a331f7a9e3315d7a832fc675632e9ee313287c02932835b7832559be53248e3cb32073c1431efdee731d2e23a31b9af6330feba5930cddae530c1036b304b6b902f9634912f7e16752f7602392f43fc842f2e109f2eb3570b2ea1a60e2e6cd8372e440af22e3dfbda2e2fcfe22d590734
  | 6, 5 => 0x460ce980460b69b6456d0ba0450fc7f544648fab4460ba4d43f9f7b943e9579a435ad26e433e56724337086042f19a6e42e8a39f42ceccd342973adb428429314213569641f7bea041ea139541d8989441ab8cfb4175495340a33cfc4070329f4058ced13ffa69e23ff7a8783fe00d1e3fd9bb9f3fd684e43fa373bf3f799fff3f04b6753ec227063eb4bd733e8a56bd3e8876823e6f051f3e59f1dc3da0d34f3d70d47d3d34f3b03d20dc433cddc8b33cb00a2f3ca4834a3c5f44973c5dcf423c15c8033c0c92a93be3665b3b89f78e3b6583fa3b3db3a93b0cbf523aef42e33acca65b3a8e12103a83da893a5739833a3a53b339e4896639cf6fc939b568b4
  | 6, 6 => 0x544d3e62542eee3e53fd9cbd53f9558e53cf60ba53bd633d53aee76353a898f1538d0378531539a8529ab2025261157c51b5d46851b00a6e50f49af950f2666250bd0fb9508b0c42500b3c2b4fe4b54e4fe315494f9e53f84f9df95b4f887b6f4f5b530e4f287df34ee958f44ec8ac524dea46804de59b464ddd9cfc4ddbe63d4d9f0dca4d89c0dc4d4d47534d39a74d4d2fc3374d23afea4d08c7c24ca8a2474c993bdb4c71d22d4bf12aa94ba11e584b6e0de54b0f47984af656f14ad7f59e4ab0d2994a7d12704a3b277149f33c6049ea496c49e6bdb949b5197148fa91e048795b6a485001e4484c4fd1482544d7470d064d466697ff465fe3ec461b49e6
  | 6, 7 => 0x60519b6860439dfb603fd900603956e36011f9b35ff03dda5fdbe46d5fa419185f77e85a5f4013645ef01b2a5ea605df5e922ff05e2e0e305dc60d095d2ee1185d0363f15cacc96f5c3746575c1197105bb39c3c5aba46d75aadc8655a6ef1c65a288e6659f6b9fb59c0120a59b5fc7e596861d959300b6558fe586858ef21d358dbdd6458d0b99f58c4057b58c15e0c588eb700586ebe6658642c15586185385808d0e857b6d2df57ad9d85578afae4577e12ac577b86cb577afaa457647bd95731a6be570257cd56bde1a756ad6a625682f346563ebc315624e56555dd411155b299f75587181b55696f28551f1e90550d7fce54ea5b3954c738b954b1cb12
  | 6, 8 => 0x6d1f6a6b6cdb4d8a6c8a89d76c4f30ed6c2d36c26c1a68426c10cd336bceff876b4d37b46b4785ac6b36c96b6b19ad756aba946b6a6259386a341b9369fbe99b69a14e6c698d0c2f697f7000693aca896921649a68dde06668d4455768c5e9e468ae632a68753722684073cb68362e23680ceac067b21269679d2b4c6789a0a267856df5678506d06742293466feb18366f5d4c366d4d2f866918b2f663248a6662bd7b865f0ca9465e0e92a653b497364a41e31645b2caa64487ef463db1430638c7753633acde0632e64f462e5620762c36fa262bef77462b16ba0623f718661e28dbb61bce03061534b9061405f126133b58e60baaac8609487d06085dbc9
  | 6, 9 => 0x790fcc1b78f1ea3878eeb37d78ee2b6078da9c7578d526dc789c38d6789162057805deee7804c98e7800911477e1c51a77ccec0c77246fcf770aa11377002b5076fde26376bafc8f762ade477577733075611ce674a22627747db293747b582a73eaa06273e5e823731d9bc07316c80a72fbbd5472f111a772e79e6272769650724fc8537234ab51721ce28471fb98f671f09f2f71e8488271e0a169716248b47136144a7130a46c712a8d657106a35070e8c16d703f56ee70038f096fc3c3416fc3bdc46f7717e56f61ff6f6f47a1236f20099f6f08bb516ed982f86eccc40e6e3b71716dfd2ce96df881726dd999856dccef076dc791a46db314ae6d58f201
  | 6, 10 => 0x8651d5e6863bde83863651fd863346628626eb7586202099860be58985bf69f6856a2932855da7438546098e84de668884a1e1b3848f2d808456025b8431b14a840e858a83ba798b83adf59c838d5573832851d282b2d6b1822488c2820981b281fabec781d69f5c81a9b625818116e28161e5368118530b7fa9ad2a7f2518197f0f2a6c7e88e8977e8156267e1dc2aa7e16f7ce7db714657d8e14df7d8a34257d6c59c47d674b5a7d12b4f97d0186337cf4a2847cd3c26c7cbd67d07cab4ef27c8f98357c055cbf7be04e037b8d4d3c7b4ee99d7b2bd1db7b1f29077af0c72d7abfcec27a776b9d7a3466c279d9cce879c4fe57797185df7958bc6b791d512a
  | 6, 11 => 0x92d1c91592a9b7a192a1d194928f46e1924fe664924c2a67923bd70691ea2d7e91c33209919ce035916b56619120ff8190c27256906ac0ad9031bdab8fc598fb8fa273728f95943d8f7719398f6a5c6f8f527b388f492dcb8f377cb78ef56faa8ee365ce8ec76cc58ea5022f8e8731c38e4314e28e3f92278e3f7ac88e15e7548db7d04c8d2d1e438cfe48f58cf300d58ce78f538cbfb1058cb4ff0c8cab0a7e8c692c978c3a915d8c33a7a08c0218078b967e3e8b8ae4e98b86dfc18b591bfa8b53ba8a8b2aefdc8ae737588adcf7268a51f6aa8a3e98948a31b18c8a2db18d89a6c70d89360db7886d910a884a57e5875217e08741c04b86b73c6386671ea8
  | 6, 12 => 0x9f5727509f18a5ac9ef1fb7d9ebbb04d9eb901629ea170819e871c919e7a7c519e2758879d735b439d4921479ce78b3c9cc58c569c8c6f529c7a78cf9c57c92e9c56ae089c2be3c29c07d0f49bf9ff8e9bac9a199b5cb17e9b383dea9aad52659a49d057997506c1995bcc949952d124993121a7992a284c98ef36a898b3bfd598b2394b98aff4a39847749f9820ffd697d2673b97ca190497c4344e97aa50c99780420497454143970f7ce196dc18d296b4274f96af805e96648c29965c5f0695e579eb95685e639564697995535ec8955267ba953c154d95337a0a94d72f7494cc4721942d19c893de5da893a3714e939c72a99387205f9302175192e46e72
  | 6, 13 => 0xace23b4dacba9654abcfe0adabb16684abb03f0aab77dc71ab6ce4caab671426ab38800dab287fcdab00695baad15876aacbd60faab593b3aa36928faa0f5366a9e39ea7a9839c6ca9700ba3a90c7985a8401494a81f03bba7b89cd3a7b112ffa7a3a5dba758e985a742fea4a6e55450a6e0e9aea671209aa63a8704a6319f7ca625a067a5f7ea26a5ec765da5764ce2a5404610a4fc6b94a4e4dd69a4ce50bca49c9a97a44ef804a3bc118aa3a7da93a386d11ca2f88c04a2ec7ba5a2b67b30a2a893caa294a35ea288ad07a23f864ca23e4350a1a77d80a1a57486a17a73a1a1251959a0d42055a08389bfa061532da034879da015c9979fed01919fa9b9c8
  | 6, 14 => 0xba67cd18ba240f09ba1b872db9f46104b9e3b15eb9b88c03b9b34a3fb9a23065b998f5d7b8c1dbc3b863e79bb8064da0b7f56531b7db8ad8b7c7080bb7ae5bedb7a870aab79cda91b7994444b7310097b70a329ab6dce9aeb6cc30d1b6ae92dcb6429437b5fd69edb5fc91deb5d59669b5c36c03b5affb01b526a223b504667db4eee7b7b4b10ff1b48a7366b3d90978b381053cb349e117b34153fdb32780e6b301c310b2d15bf1b1e50e13b1db4ce7b1da8893b19878c7b1178c07b115a250b0cb377ab07d5c4bb05d3702affbaf80afd97ec8afaef8bcafaa72e7afa53322af621250ae8e567cae4f56abae353208adf59f28ad8eaf9ead31ae37ad0cb583
  | 6, 15 => 0xc78eabacc76d40f8c757a961c6f41f6dc6b95945c66432ecc6178718c5cc6c5ac5c6ff0bc5876883c5316579c530a125c51bba08c5193d57c4d6283dc4b9c0bfc4b76331c46be923c45aeff7c3bac07ac3b9fb23c36a02e9c331089fc32f975ac30d3bdec305114ec28ce0b1c23be7adc2314303c211f321c1e14ac9c1d7ff42c1a9de49c17e9032c15b85a7c0cdf160c08a78d1c0485572c01657ebbfcbeb1bbfa6035cbf8e2810bf611c77bf5f425abf4e8096bf0c2df5beeed109bebff4acbeaa0fb8be94372fbe643ad9be0e5e4dbe04fe4bbdcc94cebdb4a4bcbd19be05bccee9c3bcc62435bc54e12cbc24949bbb7d8dedbb6022e4bb36063cbb17bb4a
  | 6, 16 => 0xd094d42dd058c2fdd04f619fd04a21a0cff4476bcfc2a36acfaaf9becfa901b3cf992822cf6e7fb8cf2cbd79cef46153ceae1260ce75bc00ce41bb0bce3c6e99ce1e91c9ce0cd204cdc2b693cdbde5aacd643b18cd5388d7cd39c9f0cc84d29acc7e3bcecc6f222fcc59c83acc31f7dccbc6b609cbba002dcba7757acb91ca09cb4b7dc3cb31a36acb0be5c2cb09835bcb025c17cafd9891caf91742caef5cd6cac3b409ca52abf7ca20d384ca10c0f8c9e17171c9cdee81c9c60297c9c21f68c982ef46c952aa70c93a6d6dc9192637c909662dc9061393c8bcfecec8bc31c7c898fee2c8597d3cc828dd53c803a936c7ca391dc79fd8e8c79b7cfbc79aa72c
  | 6, 17 => 0xdd04b75bdcfc71aadce55545dcd8aac7dc374a39dc23d574dbea9b31db772266db59c1c8db4364f7db2051afdb1c96fadb1c88f3daa1d55dda9c9c8bd9ebe09ed96e14f8d96d9faad93a6f7fd8fffa53d8e74d98d898c7efd883e43ad86f55e9d844b106d792aaead777a883d71220f7d70ce76dd7012dc0d6e870a3d6e1ad6fd6d380a8d6c47c45d6b52663d68e697bd6614fe0d64de4f4d60ecb5fd5c37277d5680bb3d54e1fabd4fae949d4dd9bdad4698a68d45627b7d444d8c0d43b20a7d3e33b88d3afd9f1d33820add33203edd32203add2ccdcd4d1d7174cd1c1fb18d1a113fed1715c1dd16476dfd0ee497bd0cac924d0bf6d1ed0aa9e98d0a06ff0
  | 6, 18 => 0xe8614f2be81e543be7bfa2fae7ad8b01e7ac4049e7a1aea2e7913939e7033271e6fd7fa4e6d18551e6a6de37e6992cd1e65eb8bde5ca819be5c16c43e5570a1be524c74fe5237dcee4d5abeee4d0ea30e4c86da3e4c3a4fae4a27a01e48154ffe46cd8a6e4407304e42cfe3fe426d6bee40a1b75e3f68882e3a57a31e392ef7ee388d664e3480617e330a9abe32781ffe3013569e2f1a3e3e2edd61be2c4984ae2a69b8fe22aea8fe167d7b7e143984ae0f07663e0de7b6ae0ba53aae059f5b9dfdd9d34df88106edf821d39df223448deee62b3dee8f9f5decda510deb3aa42de6f5347de558ff2de2deb8dddeb8beeddde5d39ddcc9b42dd48dd1edd32d779
  | 6, 19 => 0xf3ac1296f3801733f36a77b0f333b5c6f3336472f30c7d86f2cb78d8f2b40966f286007cf2662692f26200d1f1aba884f1786162f15c0ec3f137e23bf1344481f12bf51df0b704aaf0985d58f0226133efe1b7a1efe06fbaefa98263efa62eabef96ad97ef0a36a7ee8b9605ee272fdcee177980ee154bdbedbc1f66eda2a1ffed41f930ed22b38eed0f3cd2ece2f8ceecdef15aeca1f8c2ec7b6f4cec73071aec6a236fec3960c9ec2852e7ec1de212eba28eb5eb9b53f5eb7fa558eb633606eb0354bbeaf46ba7eaec09c3eaeab69eeadbca4aeacdc115ea9e0b8eea5cfdc7ea29993ae9e36613e9c8be85e9b772a8e9a9ca77e99f47b0e96583b3e8fd1528
  | 6, 20 => 0xffebb770ffd187deffc03c01ffa89875ff401c19fef4b794fe96cb13fe930854fe04bfccfdb31659fd4526d0fd3d8d31fce732a8fcab2c4ffc8dd8c7fc33a2e9fc2b0dabfc0ffafbfbb8a78bfbabfe07fb5d4ea8faf6ca9ffa8edadbfa6a6548fa5d3693fa594b03fa3008b4fa2f0ec9fa04fee6f9ec8f44f9b4d14ff901d00df8d6a98af8d29182f8b035fcf8a656a9f889a2c8f806ffa2f7eae06cf7c91738f7c23e51f785cf6ff75252fff72511e8f720aeb7f71e7678f6ab19b3f68da248f689df89f679fddaf66fec4ef63058a7f617c8c6f5c6035bf57e6e82f51d4feef517a149f499cb45f489cb05f4621271f4317bb2f42e44f7
  | 7, 0 => 0x2c5545952c4f21532c0bd98a2b7ff88c29d57b0529014be2289999ce27b9bfe1264668cd25bdec56258c480e251e67732515df97242c38c6242912722311a02022fed1a021c6893b1fe940211fc249c41e69702e1e3bac671e2551cb1d831f431c27b8bd1b578f6c1b2ce8521b25f3a91ad5fb6f19d648321949af151843313c1600da761463a74f13d00c0b13622b7013195c2512b3f5a8129dfe45116b79041070a54c1058cbbe0fb522fd0f837eb50df3a9c50b8737db0b13579c0ae759fb0ae593d509ec53e70974d4bb0963a5f5090d6eb407d6cfc00755e2560752e6ef06271e1906257e5f05ea80fa0550d33f042f0bce01d992f2010445e900dfd255
  | 7, 1 => 0x5f9423af5f84236f5f247df25e2e0e305dd68d6a5cc2a3575c5b1f095c56672d5bd2e1d65b21c40c5aa3dacd599be9b258e6f25c581c1fef5809953c5767f31d57647bd9573d806455eec41155e50f08556b85ef551e732d54b1cb1253b9c92352b9fb645192c0e74f96a2a94f6731104e9362c54e436a8b4bb0a0584ad7f59e492843f747dfadaf472264c64523fb8544686d624428d30543e767d243932059431efabb4298ab7f428d03544237b62b41fd8d204188c1e5415bb28040b192b83f63e2d23e4f753738df28253845e13f377f2b04372727c7341309da32d3405c32ab719231c1c23630b117c62f36eac22eb518e42d87391b2d3640172d2c60c4
  | 7, 2 => 0x94c2c6979398e02493788b2f932c0ffa92b4184b925b8bc491863ebb8fe463b18f5b40ab8f4050f28efce0908d14c11b8ce78f538c7d293d8c33a7a08c115cc38aaaef80887f5fa9886ab2df85d40fba858d3dba8508766b84691f6484245e13840e858a8215fd6d8140b06480f7dc4880c5dacf7f95d5887f5dffb97d809bfb7cab4ef27c8480f57a04c1c1799176c1788001d477a09d667754d6ee764585d57529471774efc037748073fd73ba35cf7308fdf9712a8d6570b86cf86f92c96d6df9f35f6da1c3b66be43cfb6b7238816aba946b6a2a836969676b8f6955366067a584b9655ea32164d175ab63f4caac62c36fa2625700df61b03f6d6011f9b3
  | 7, 3 => 0xce6c23d6cd96d6cdcd39c9f0cb3a316aca575ac7ca3a6bcec9ea7394c6e5fa4bc4ba6a74c228986bc13b0927c0049087bfe4b3a3beb7bba7bd32e713bc666fa9bbd821fbbaa62ab4ba91efa4b9e3b15eb833ffb7b7eab974b7e418d8b6e4533cb6945b02b366aacdb29d01e9b1ed5575b1734439b1419ff1b115a250b066581eaf19960bae36bc5dae051815aaecc24aa9e72701a86bf23ea690455ca4a088c4a385b72da365da49a25fa3a0a252f922a1cb2f68a096d74e9fd341cf9fcc52739ee863539ea754479e973ce39e13164a9dbf89be9d5a4f729bc8334f992a284c990f53ed981c81d1974979bd966897d695d2cc1195c46ffb959813a09515d9ac
  | 7, 4 => 0xffd187deff49be24fed8b612fe96cb13fe156072fd9f3052fd4ae12ffc65aecbfc25e303fa9d9133f9818a2df93d6d4cf7af5776f7914169f760da4af75132b1f65e095df5e18fc2f53a7fdff51082ecf414322bf3e72692f3d9f264f2946868f14c2e50f1063df3f0bec9aaf0aa9eb6eefb8f7eeea19148ee32119cee1efff2ec7b6f4ceba23326eb523aecea902df2ea290f74ea15b027e95dcf15e88e01bae7c60b1de5514195e2870527e214b9b9e201eb39e05b7550de17f42addf615bedc0e4c9ad96ae784d946d8ecd8d3f1efd8534a6bd55cb1a2d503f40fd4876499d36f260fd33acc35d1e36423d1cf2b62d160a645
  | 8, 0 => 0xea902df2e39fa026ceef2316c3e14ac6b98e8086b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb97dae4e12599be9b2569c8b90564c93562c356191258c480e1f16380d170d0f4214e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccf8880f0f0f0f0cc338877ff00ff00c3c38787ffff0000f00ff00fcccc8888
  | 0, 1 => 0x33337777fffffff0fff0fff0f000f000cccc888cffff8800ffffcc000f0f0f0f
  | 0, 2 => 0xffffaaa0cccc8880ffffe0e0fffff0f0fcfca8a8cccccccc00ff00ffffff4444
  | 0, 3 => 0xffff8080cc00cc00ffffff00ee00ee00000000fffcfcf8f8ffc0ff80cc008800
  | 0, 4 => 0xccccc0c0f0f0f0e0ffff8888cccccc00ff00f000ffffc0c0fcfcfcfcfc00f800
  | 0, 5 => 0x33333333f0f0a0a0ccccc88800000ffff0f0f0a0ccc0ccc00000555fffffa8a8
  | 0, 6 => 0xffffaa0000007777ffff888003030707fffff800f0c0f0c0ff00ff50ffffa8a0
  | 0, 7 => 0xff00ee00ff30ff30cccc999933336666c3c3c3c3aaaaaaaa0000ffffccc08880
  | 0, 8 => 0xfcccf8880f0f0f00ffffbbb0cccfcccffffff00033333777f0f0f0c0ff00aa55
  | 0, 9 => 0xcccf888a33303330ffffff80f0f0f000ff00aa00fffffcf033307770aaafaaaf
  | 0, 10 => 0xfcfcf8f0f0f0f0f5cc33cc3355555555ff33ff7700007f7f33333f3f03030303
  | 0, 11 => 0xfcf0f8f0ffccffccffff00f0ff00fa00ffffaaaaff00ff0f000077fffffffa00
  | 0, 12 => 0xc0c08080ccccccc0333f777ffaaffaafffffccc00f0f0f5f00cc00ccff33ff33
  | 0, 13 => 0x33ffcccf000088888888ccccc8c8fffff080ffff5050f0f0f0ffffccff88
  | 0, 14 => 0x777f30303030ffffaa88ffff7070333333fffffff0a0fccffccf00000f0f
  | 0, 15 => 0xffffa0a00f0f0a0a333f333fffff5500aa88aa88fffffaf030307070f0f0f080
  | 1, 0 => 0x33307770033007703335777fffff8f000005f5fffff7700ababababfffffc00
  | 1, 1 => 0xf333f777fcf0fcf0ffffee00000f000f00ff00f0ffff0f00cccc808033332220
  | 1, 2 => 0x55ffffff3300f0f0a5a5fcf0a8a0f3f3f7f7ffffccccfcfcececffffffa0
  | 1, 3 => 0xf0f0f5f5fc33fc33fc00fc00cf0f8f0f00cc0088888a888afff0aaa0ffff3030
  | 1, 4 => 0xf0c0f080ffffffc00000000f0f0f0f0accc88888030f070f03035757cccc8800
  | 1, 5 => 0x3f3fff00ff55f0f0e0e033007700cccf888ffffff0c0ffccaa88ff30ff70
  | 1, 6 => 0xccccccddffffbabafcccfcccffaaffaabb00bb003333222200ff00aaaabbaabb
  | 1, 7 => 0xc0c0c0c0bbbbbbbb00005555f3c0f3c0ffaafaaa33003300ffc0ffc0f0f0f0f3
  | 1, 8 => 0xffffbbbbbbbbbbaa0c0c0c0ceeeeeaaacccccdcdfffffcfcfffffafaa8a8a8a8
  | 1, 9 => 0xaaaaaaa0fffcaaa8ffff111100004444aaa8aaa800330033fcfcf0f0ffcceecc
  | 1, 10 => 0xffccf0c0aaaa8888ffaabbaaccccddddfffcfffcbbbfbbbffaaafaaa33323332
  | 1, 11 => 0xffffffaaf300f300fefefafaffffff88babababaf0b0f0b0fccca88888888880
  | 1, 12 => 0xeeeeeeeeaaaabbbbaaa0aaa0ccc8ccc83322332255505550bbbabbbafff0faf0
  | 1, 13 => 0xfafabababbbbbababbbb8888aaaeaaaecccccc88aabfaabf33333232fffffaaa
  | 1, 14 => 0xc0c080855554444ff008800f3f3f3f355555544003355774444444455445544
  | 1, 15 => 0xf030f030fbfbfbfbb0b0b0b088808880f000f55533333737ffff5454fffcfff8
  | 2, 0 => 0xf000f0fbbbfbbbfafafafaffffbbaaeeeeee00ffffbb00ccccc000fafafaaa
  | 2, 1 => 0x3f003fffeeffaaff44ff44440044000000ccffbbaabbaaaaaaaa88fcfcfc00
  | 2, 2 => 0xbbb0bbb0f333f333ffffffccfff0ffa0333333008b8b8b8b00000555fffffefe
  | 2, 3 => 0x5500ffffeaea3333333fccc0cc80aaaaa8a8cc88cc8800005050aaaa8880
  | 2, 4 => 0xccc0c8c00000545411111111ccccccc8ffbbffbb44554455ffffeeeefffffccc
  | 2, 5 => 0x5550ff33ff30ccccccff0f000f00f3f0f3f0ffff333333373337ffff3330
  | 2, 6 => 0xfffffffaffffb0b0bbb3bbb3abbbabbb0333033388bb88bbaaaaabab33333030
  | 2, 7 => 0xbbbb54545454fffff03000000055cccccfcf00000505fffafffaccccddcc
  | 2, 8 => 0x5555545433333330ffc0aa80555555508888bbbbfffff8f8ff0033000000cfcf
  | 2, 9 => 0x4440444000005544eeaaeeaaaaaaaabb0f0f0f0cffeeffeeaaabaaabffffabab
  | 2, 10 => 0xffccffc054505450fefefefebb88bb8833333322ffffaaaffbaafbaaffff5544
  | 2, 11 => 0xffffaabbfc30fc30aaa2aaa2888f888fa8a0a8a0333333770055005500001111
  | 2, 12 => 0xccccdcdc55545554ffffeeaacccdcccdaaaaaaafcccccccf030f030f00cf00cf
  | 2, 13 => 0xf555f30ff30fff0f4f0f4f0f03030eeeee0e0fabafaba888c888cfff08880
  | 2, 14 => 0xfff3fff3eeeeeeaafcf8fcf8fcfcfcf0ffff5550fffff300abafabafffffffee
  | 2, 15 => 0xf0f0c0c00f0c0f0cf0f0f3f3fefafefaffff00cc0c000c00fffefffeffff0c0c
  | 3, 0 => 0xffff00330000030300ee00ee00fc00fc0f0f0c0cff03ff0300110011fffff3f3
  | 3, 1 => 0xffffff3300c000c0ccfcccfc00000c0cff00ff33f0fcf0fcaaaaaaff00003333
  | 3, 2 => 0xffffcc88eee0eee0eeeaeeea00000033fff0ccc0000c000c00440044ffff0303
  | 3, 3 => 0xaaaaafaffffffffcaaeeaaeeff0cff0cff00cc00cfcccfcc00ff00cc00050005
  | 3, 4 => 0xeeeeeaeaf4f4f4f4ff11ff1101010101ffff000f000000cc00030003f0f3f0f3
  | 3, 5 => 0xf1f1f1f1
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20180e60203014c040401980802003
  | 4, 0, 0 => 0x80100c0040e8181e114030003c1b40e8183800403000301b401064081a4010640c1840a0181e1140b8182c1140a8100c0040a04c24114080100c0f40703418004010100c0b405010000840481000084
  | 4, 0, 1 => 0xe8003c0840e80030084010c40c004180100c2f40a0105c0f4020185a2c4010ac0011402018542941401042274010104c0040b8100c00412818481140708c0c004110104200401034400040f81034004
  | 4, 0, 2 => 0x10181e114010100c3d4010100c3c41101034004020ec7439401010700840e810560041b8100c0f40a0102600402018483641a8100c2a40a010560040a01000344198100c00401010263240f81034124
  | 4, 0, 3 => 0xa0100c0f40b8185411402018002c4010108e0640201800464228100c1240a010261240b8100c444128184e114218100c4240e81082004011000c1240e8fc0c004010f80c004010341838401004543a4
  | 4, 0, 4 => 0xa010262740a01000504010100c4f40b8100c4e4070100c384010100c2d4268100c004070109800401010560f40e92c0c0f40f818001140e8100c0f4250100c004020185e294010100c4940100424484
  | 4, 0, 5 => 0x2e818001140e9705c1242d8080c5540e800101142d0100c0040201800594020184e3642c0100c0040e810ae0041a8100c38401010ac00401018aa5440e94c0c0f40a000101140201800524128100c514
  | 4, 0, 6 => 0x10ec741141101800114010100c654010182c11407018001e4070103400407018001840119002124318100c384010100062401004742f40e818006140e9800c0040a010be0040e94c0c0040a17808134
  | 4, 0, 7 => 0xe8100c164350100c004021a40c0040a0100c1640f8100c0f4010100c0041b810000840103c10114020181e1b40b8185e1140a1a0081a40e9700c0040a1a00c184010100c0f401010ce3441a8100c664
  | 4, 0, 8 => 0x128100c7343901056004011c4023a402084007040e8101e08401010be00400848743940a0101e084020001046402018006f402018dc6d401010566c425818001b401010be0f40b8100c2a4358100c004
  | 4, 0, 9 => 0x110100c0f41a8100c7d43e0100c00401018aa7b43d0100c00401010343843a0100c0042e8100c0040a0101e7940e810f00040e92c0008402018547740a010007643a8100c24412810480843a0100c0f4
  | 4, 0, 10 => 0x1010be674010100c87401018308640115474084010100c854420100c00402018008340701800114410100c0f40a0100079401010768142d808083b4400100c0043f810340040a084001140a010007e4
  | 4, 0, 11 => 0x468100c00401030008c403000228b442010be004450100c004010101e0843f810341240a01034894390100c0040b8100c884140100c2740b8100c2f40b8100c38402068007040304822294410100c004
  | 4, 0, 12 => 0x10112a1240a01128124010100c4240b8100c664228100c2f40a010262f4010112679402000101b4490100c1640a068001140a01122004011a040064480100c004010111e0640a0111c00401034180f4
  | 4, 0, 13 => 0xea740c00401011380040e818009b402018dc9a40a010420043f81800114050100c0f40726418124048100c0f44c0100c004070100c0f4020180097401018701144b0100c0040a010420f401018aa6d4
  | 4, 0, 14 => 0xb8100c7d4318100c004010100ca340a010340f40101000a2402018008b40a01024a140e8100c3840300022704128100ca041a8100c0040a0100c3840712c0c0040a0113e004011a030084012780c3a4
  | 4, 0, 15 => 0xa0b800114070100c164218100c0f401068ce1141281042274012a00c0f40101034a74530100c004128100c6640201800a542d808021240e8183c0f4020b8007040101000a4445010000840e818300f4
  | 4, 1, 0 => 0xe8183067401004883a4020181e7040201800af40eab80c0040a0115a0040204c247040114c0cac4010100cab41a81854114550100c0040a2a408214010100c384012a00c0043f8100c0f40315474394
  | 4, 1, 1 => 0x1010be38407010000840e8800c0040e81800b1401018aab040e81034674
  | 5, 0, 0 => 0x101170121d28080cb017845404040300162a02020196e3a5011783c54042ad93004030bd43a5b03048c2a045a81874395012d00cb317a8c0088e030494040403060cea1d2d8183c2f501018d83a08a874b6600304943a060900022a1d2d8100cb25
  | 5, 0, 1 => 0xa16c08063628087c061d139420020204810a02020005e085012f85e0808a8400806092f5404045e01874a0202018740f52d808bc1e0428097604030bd404601d2e810a5b012e40c1e5140080c1208a85c080609231404041001800a0202018cc6d5
  | 5, 0, 2 => 0xe96c08063628080806003154445b0304822a0202019881252d808080661a808081a0919d404060003c22a02020e8fa0856116c080613a8500c1208af558202020b8d8a02020844e6d50716c0c120f28100cc0178e5404680200010a02020197e0f5
  | 5, 0, 3 => 0x10185c0008a8100c12240e5420040304998a020201854cb501018744e08a80808211d8e9404060f1b594a1d0304822bd52181192121d2808bc0600079428041704800a02640100c00563808080600296c04000404540404033185ea5b02018001b5
  | 5, 0, 4 => 0x2196c080617a9d404060904544a020902022a0202018380050b834960609289408060906d404990201824a000a01800114010100c3a6828081a0c1d1f546a0d0201854a020201854cf50e96cb80609296c3e0403001404ce0201824a5b668100c125
  | 5, 0, 5 => 0x1000740808a8003a060004508604030497ca5b010100cd4502018003a0da809a60c150e94b67f020185ea1d02018d83a5010100c0f08a808082f042f5404a9020840ca0202019a47d51a8100c12152811a206178e540431030497aa0202019863a5
  | 5, 0, 6 => 0x135c08211d2808bc060f2f542804170497aa1236820223950a0100c0007a808080619001404040304902a02020195a0050a010962e092874500403049404042381800a5b010857e11501011ac2f0428100c44370e9404d5020185ea5b01010be005
  | 5, 0, 7 => 0x1010be001d2b7c040600045404606f01874a02023740c0056e074080600287408060003d404040335074a02030481e1154b010742f0428080c126d845404046d0497ca5b01011b2065010100c666c290c08061d0bd4285b0200010a5b021a40c125
  | 5, 0, 8 => 0x10340c0008a96c08120411942e020201854a5b02018246f500050082e00207408061700140406000457aa02700105c1252d8100c2f38296c96060906d43a040309000a02020840008500008081a33a074b6040002158e020201824a370201824005
  | 5, 0, 9 => 0x1010001e04296c046803061404060939822a04030a9ca39502019c83a1ca80808065f38d43a750201824a0203049c41150e89408120428940404031b1404040006010a025a01800115010100c1270a8100c125f0e5404046d0e85ea04091ec10395
  | 5, 0, 10 => 0x10100c442a2808084c330e940404030a870a020211c0c1250104c0c1208a874b60410afd4b602340183ca02020481036574008080616a92c0c121d06d4b60410848e0a001a8100c2a40b83408060b287408001d02140421190e822a020339c00115
  | 5, 0, 11 => 0x705c080609296c0404758214040403049d4a172f0100c12501018545408a96c0404033a540404030e964a140212c0c00501018001130a96c0404031115be140201800a370201824bd5011800c6d5d285008060903d58e020201964a02020194e005
  | 5, 0, 12 => 0xa03408060028080806093b9400020303c228222d8100c005010100c6d3ea96c0406150454742f0404472a0202019da2f5740100c12162b7c3a040300142804030017aa1d02018240f501019a8115ea8080c00338454040403049d8a0234018303a5
  | 5, 0, 13 => 0x10100c12792874960617049404040311074a1d068100c005110100c241d28100c12788e540404093c010adf01010560050e8100c005ea874b64b0902140037020180085b010111cbf50a2d00806002850b6061784540404778185ea02340183c3a5
  | 5, 0, 14 => 0x10100cf617ab7004f5030494084c090e8e0a02023ac74085013d0747608a80808061d3a540404138e8a0a1402019ce0050138008060028080806093cd43ab40201800a0202018242d50e96c0c2f08a80808067580144a040304848a0203090da115
  | 5, 0, 15 => 0x10105612002808c0065f2e9404f80201800a020304822cc54016c08060928080806678bd40404031509ca142d884241150a16c08123f28749606090014040403001eea1d02019ce0052d9f0080609280808930303d428040981824a0202019962f5
  | 5, 1, 0 => 0x716c0c1208a80808061703d4082a1d02072a5b010100c4e5010100cfb092875d00403049404041f81800a000a010261240e81026060928080806580bd4b60202019f4a1d25848740857c8080806092808883a04045404062a8e994a5b010101e085
  | 5, 1, 1 => 0x10112606002808bc06000455be142581824a000a0100c0f40a16c080615280a00060904553006090e822a0206bfc742f501011fc127ea808bca903079400020211c0c80202018487b50a0100cd45ea808081a0002140404033f0faa02022f85e085
  | 5, 1, 2 => 0x11780c1e5f2808083a078214040d062f85ea022f078f608506830543a1ca8003a040303d02002020185ea1d2d8100c2a5010100ceb5ea8080cc01784552c04031b45ea142d8105c2f56f808960675a87408066a2f543a0403000cea920201a023a5
  | 5, 1, 3 => 0x10100c001a28080c122404540404033849ca02828180011582258080617ab7c044b1584940c1e1d32872a1d2581824bd52d8100d030928080c122a8e960404030497ca14020184e005010100c3a272b040404000214280403090daa020201874fa5
  | 5, 1, 4 => 0x810100c3a17ab7c04040303d40404030ac00a17010100c2f5010100d0917a80809085f8e940002020185a81d2d8183cbf52d8081a0c00285008060933140025020184880203000230750a130243a08a8080906030bd40404000218aa02020ac24bd5
  | 5, 1, 5 => 0x1264081204280004041580100404031999ea02020181ebd50201a142f1ca808080600231404040981800a5b03048228b50101042bf40a8940406178454001d2581800802023c45e0852f2740c3a1ca808084b0303d43a040304998a5b450100c125
  | 5, 1, 6 => 0x2d8dc080617aa34b6040304941c1d0201800a0230018744e50e978080600280968040303d4b6020235010a96020197c2f5010100c006528081a040303d4b6020604918a020c8100c00502019ca2f1ca8382804030015d0020201800a142f0100c005
  | 5, 1, 7 => 0x10100c0f66280952060904540453020181ea902d8100c1256f8089606002818da2f088e5404040920410a0202019ce0f501035320c092850b60447049408061d0be16a021f01824be54c0100cbe17a808bc060f3c540404030481ea5b010f80c2f5
  | 5, 1, 8 => 0x103496060028940404030a94b6040902036a04030499639501010b82e09280004062a8e90040403111caa02023507408501010000808a8740905030014050e0201800a0286818250c5010183cb065280808066a00140404030017aa142d81122125
  | 5, 1, 9 => 0x11800c3a89a808080609449404040319c1ea020201824e650a094080617a808080609445620020201800a040336c5e395012d09606002810a82f040e5404060f0ea1eae8218100c2f5010f80c3a17a8080c125f04558e020204810a02091ec10115
  | 5, 1, 10 => 0x101026060928744a04030bd408125f02072a020201800cc50b8340806152850b60410801404530201800a02024580cbe50101854e508a8100c7b178e540806092c072a0203390741158a874080600280a28040300144a04030484ea020309cda115
  | 5, 1, 11 => 0x10100c008ca80808060018540404030aa30a04030a8da39501048000808a9780c1e2a0e542e040304854a5b01011640850716c080600280808068b8bd408060900036a022f018aa3a50118008060028093204030a958e02030bc22a02020181eb25
  | 5, 1, 12 => 0x10100c1269296c1404030014125b0201800a1f0201824005010100c3a8ea80808066a2f5428a90201824a0609300223950a094082109296c04047a1d940cbe1784472a5b010100d1c5010100c278da9800c3a5d0e540404030bc6ca0202018011a5
  | 5, 1, 13 => 0x70100c001d280808f403001404680300030a5b4b0100c12502018747d1ca8080806002c94040482819d6a1d548100c12502018742f1628384a040304940002020181e9152d8100c2450a01042001d296c0404030a9404ae0304a3eb1e010100c005
  | 5, 1, 14 => 0x900100d011d280808066a33141c990201824a5b01010d8085350100c125ea80818441d23141a0c1d0bc72a1402420243a5011a00c000f28244a040304940406093c422a5b0101034bf501010be12002b040404170bd40404033949ca02020e964085
  | 5, 1, 15 => 0xa0102400042c84040600045408127882072a02021700c0052d9fc0c1208a8740806139b540412040457aa5b01010562f5010100c6d28a8100c2a7e0e5428c7020185ea04030497a1b5048100c001d28080806780bd4045e020181ea1d2d92c0c2f5
  | 5, 2, 0 => 0x2d8080806922874b69d0304943a040900010a0202018d80050148c0c1259a8080c000404543ac7020185ea02093581011500094080613a0080806910bd40404220e810a028a12c0c12501011b2060928080806093314045e0f1b410a020201800505
  | 5, 2, 1 => 0x10100c1293288c0c121d06d4045e0201800a020319874115010100c0092a80004000404503a4b030e85ea000b8100c2a40101000087ba8080806592f5400040300036802150e8101150716c9606092850b6044f849408bf1d14072a02024140c0f5
  | 5, 2, 2 => 0xbb4c0806092850b6040d001650040304874a5b010100d27501010be06002850082303001404680304830a021089c741152d81824113828087c060f0e9404a90201800a022f010260650007c0806002074b660030bd40404158e85ea0206830883a5
  | 5, 2, 3 => 0x10100c005f2874b6040319943a5b0300030a02020180107500008085f002258c006090e9429210201800a02020001e085011780c1e5828f80c121d0e542804090217aa0202018244856f80808063628080806920e94285b02018cca020201875295
  | 5, 2, 4 => 0x10100d2d36a8080806004b140404208e85ea02304ac0c3a501010250a042b7c045c0304943a5b030003ca02068100c1650ec84080600290c0404030b54285b020844ea02020e89c0850a1fc08060028740812042f540404031b17aa25950100c125
  | 5, 2, 5 => 0x8200808060928080ce51784540916030e872a0202048763a53196c080609288808060900140002023640c81402068003a500050080004207408060002140404031b660a5b02018248b5010100c1297a8082448040454052e0304874a025a0100c6c5
  | 5, 2, 6 => 0xb8100c1217a96c082e091c143a060007874a5b0101024a4501264080617a96d14040902143a23090e810a024c8100c3853e0100c125ea8080806094c542e0d020185ea021f01874ba50007408000420744a060907943a060006074a0206830744e5
  | 5, 2, 7 => 0x8d0060c24dc04040300166c04030497ca5b010100c385010100c129aa850b6040d04940404034d266a1d020844e3a50a0100c003828080806094c940404108e8a2a43020197c2f5012a40806092808d0040d0194b60202019c8a142d97808215
  | 5, 2, 8 => 0x14e4080600290cb6040300144404030497aa0203049ec11501010243a52296c080609295404041089d80a020212c00085010100c442428080821002fd412040309c74a0403049e03956f80808000428080806408bd4b6020201a70a02020481e085
  | 5, 2, 9 => 0x1018f62f08a96c042f0404540406092c022a02022384e3a52d8100c2f0da8081a04000214049d030e994a020208426bf50201875331ca808082e094e9428280208424a020336c5e115011505e0808a96cfe0403001404046d2f85ea020200010bd5
  | 5, 2, 10 => 0x8083b1d20080806708bd408065f0bc72a02030a8da11501011ce0004280044040300100404034697ca0202049cc085010497c0808a90c08066204940404030e074aa62d8100c125950100c3a9828080806221b5404b40200010ac7010100c2f5
  | 5, 2, 11 => 0x1034181200280808215faf540404032f964a0202018253f5080080c1208a80808060931964202020181ea020201a7c2f59e8100c3a17a8080c0017845404040984810a142d8b824115010100c009e280808069d9b5404041d8e8a0a0203000229b5
  | 5, 2, 12 => 0x10100c662a280808d4042f5404061d1f422a0202018180f5010100c12a229780c1e3d8e5404040303c10a020201825435940100c3a272d0828040300143b41030e85ea5b020180070502018742fa02808d0060004540017020185e8021d0bc10115
  | 5, 2, 13 => 0x10100c6d27280809068b0194285b020bceca1701018241152d8100c1257a874b6ae0304940404031b4e6a250201824705010100c12a3a850b6041782140404030ea8cadf0112c2408500008080f0420080806151ed4b602020a810a02a28100c125
  | 5, 2, 14 => 0x10100c2a71296c040d060a94bc1e1d02072a0202019dc2f55c8183c3a1ca80a94040300143a5b020bc10a1d0201800a05010100c12a4a80824f10404540806000e8e0b48010100c12501010486d0428080c2a7e045404041089ca8a02060a8748c5
  | 5, 2, 15 => 0x2d8080c1e6528080806330e9404040304a98a0202018011f50a0100c0017a8081a0c092f54285b2f0183ca04033c45e395010183c546528080806001d940406178457aa025a12c24085010100c0015281824e5088e5404040300274a0202048754b5
  | 5, 3, 0 => 0xb8340c120f2838b604090214044b0304a78a02020181e795010100d4d0028740806000bd404d34eafc74a020206800bf50e96c0c1258aa5808121d021428680201800a020204810cc5010116a060028097e3a2804543a061387874a02033585e115
  | 5, 3, 1 => 0x10100c129a28a00404030bd428041084800a0202018254f507034080600296c045e4e8194045e0200010a04030490239501012563a3b280972040300140002068300080202018254e5010100c6d89a850b6060004543a680201800a022f0183cf05
  | 5, 3, 2 => 0xa0940c1208a8080806152f541c040304800a122a020223954c018742f08a838b60d06049404210300022a02023f9fa2f5010100cbe2728080806001f94040c0912118a1d2d81800115a80080806092ba08604030b540404030a9a4a092d81024085
  | 5, 3, 3 => 0xe8940c1208a80808b5032f5404040912010a215f8e822395010100c2a6b2888b604030bd42806000e822a5b010100d535a90080806092818247b088e542804030bd7aab6010100c2f501012a20617a8742e04030494040403000f2a140208426125
  | 5, 3, 4 => 0x12808082f0428081a0c0912140806094f872a0202000112c52d808081a33a96c20040304940406090446ca5b030483c1b5810100cbe17a8740c001d04540404034285ea1d2d818381250e8100c2f5ea8340806090a5414040304800a090201824005
  | 5, 3, 5 => 0x70100c125ea838b6230304940404aa81800a1d1b8100c005010116ad90328080806aa0bd404040303d58a222d81042125218100c1216a80808061d54d41c5b0201854a174c8100c1250a01042125ea850b604170014040403049daa75010100c2f5
  | 5, 3, 6 => 0x11800c545d28240806092f540014020840081d020840c0050101042bf5f2894045e03079404040304aaca140227c24bd5608085c1208a808bc410f0e9404d30201800a0202018490950a010420600296c04067584543a23030e85eb2a0201875135
  | 5, 3, 7 => 0x10f80cbe17a80808061512142804030003ca0200848748c5010100c0f17a8080806002b14000e02018008020201a362f50155c0c1e1d296c0460032e94b6021584822a025481024085010100c127b28080c1278045428040300030a04368bc10395
  | 5, 3, 8 => 0x2d80808063ea80014040300100009020180080403110743952f0183c6d1ca80808125f02143a040313000a0202018015950a0100c121b2808d0040303d4040403150faa02020180158501011022f04280808063d8bd40406758e822a020201824b05
  | 5, 3, 9 => 0x63808082f042818543a088e5404044881800a0202019c42f52d8081a0c17a8080806000e14b6370201800a021584874115010100c6672a80808060026d428040d04800a5b010181e1150e8100c121b2808088e0300143a5b0907810a02060e85e8c5
  | 5, 3, 10 => 0xe96c080675a8081a01090e9404d31907874a00218100c2d40e895ea0609298cb604030a94088e5f8e872a1d03048001850103418125f28080c440f0e9404bb0204810a5b010100d5a5010680c0008a808089d03001404065f0bc22a142d8100ceb5
  | 5, 3, 11 => 0x2d80808bf282b04040600045404048301824a5b0101056eb50e89408061228080806ad8bd404061d03c22ae8010100c2f501011e8ff1d28080813030bd40404030e8faa023412c0c00501018001158a875820417049408be1782072a1d03048001e5
  | 5, 3, 12 => 0x6f808960617a8100c3a270e552c04031505eac20a0100c005010100c00432808080609571404047a2f8eca5b010108e06501104243a08a8d40404030a940404030eab4a1d2d8105612501011280609280808bf409414285b0204c24a1402019d63a5
  | 5, 3, 13 => 0x1019e22f08ac84040400021404040d0b800a1d2d8100c0f5af8080806092a580806092f9428040d01800a02020add63a50103408061c2808095e030e94b696020185ea020201a70bd5010100d5d17a8080806152f9408060942872a142d8100c0f5
  | 5, 3, 14 => 0x10117e3ab0a874b63f0304940014020680081d020680c005012d0960617a809320609045404060f0e89ca0202018243850e818241e5ea96d3004030bd40406002fc22a02030e85f6050a01026121d280808210303d404045a8197ca170681824115
  | 5, 3, 15 => 0x4b0100c3a17a9fc080609001582140201800a140201800895218100c1288a808080617b314001d03000308142d810422f5218100c1200280808060c03d42804030e81ea5b01019a81150e96c08410928080806b10e9404040311134a980201824be5
  | 5, 4, 0 => 0x4c0100c3a17a875820403001404041081800a020304902115000740c000f207408061d03d41c5b020185ea02020c8745050148c0cb317a80808060f03d58202020b800a020201825635010183c7b65296c0404030b540404330e810a023412c0c125
  | 5, 4, 1 => 0x31505e111cab1c040609045404044f81800a5b02018242c5010100c2a78a8080cd41d0454040d0619874a092d8100c2f512808080675a96c0404158014b604030488ca5b010122c0650e96c96060028100c126d8e5400020084874802024000c2f5
  | 5, 4, 2 => 0x10100c4817a8100c12710e548604030497aa0202130543a5020182400382808081a170494945b0201824b65010100c005940100c3a17a851320403049524170201824a02020182517506048748c1ca8080806b20e94040400020fca020f0e810ca5
  | 5, 4, 3 => 0x2d8080cb208a808082b000e943a990201824a1402130742f5010100c12b32a58c0061d0bd43aae030497aa0206810340053f8100c125ea8081a0600061404048b01874a142d8100cd450e8100c005fa8f80c3a178e540c125f04472a1d25818003a5
  | 5, 4, 4 => 0x1012d40617a8080806095a5400170304822802b40100c125010100d675ea808090a1782141c5b0213024a1d2d8100cd45010100c1250a808089f094654040d030003ca020304a7c11512ca8080617a8000404030e10045e4e8e810a04108c874395
  | 5, 4, 5 => 0x82008080617a8504a040309d408061515072a1402018001150a16c0812282808096d090e94007f020180080202019ca7d50a012d83a17a8080841120e94b604035ac24a00218100c00460808080675a8100c12ad8e54b6020201a66a0297018742f5
  | 5, 4, 6 => 0x10100ceb1d296cb40403049404040d000cea0202018554f5010100c12b7a8080c3a17db940806092f4e0a02020680c0f52d8080856092808da2f04045404040300174a02030e9641150a31c0806092850b612040454040403049e0a0e2d8100c665
  | 5, 4, 7 => 0xa16c080659280808069a8bd43a040300036a02022d40d34503049e2111ca80808127b0216e404030e85ea02570100c0052d80808065ba8095204030bd404040304ae2b70010100c0053a808bc060f28758e040304943a5b0902022a5b01018d8115
  | 5, 4, 8 => 0x80856090e9404990201800a02025d17e3a502018543a1ca808087b1782140404092c010b73010100c125000100c0038230404040303d4b65d0304822a0203110741152d808080607acd808065f0bd408f41d1d872a140304800115
  | 6, 0, 0 => 0x2d8081a4b030498b602020840c2f60101042bf1d0458040d030483c6d601018243a08a2d8b6020204810116010100c126014183a5b024140c126020487408960e5804040304874ca60101042062a0bd80404035d8243a6608080806092f580404ba818243a600008081a030014b60202019a8126
  | 6, 0, 1 => 0x8a874b604030498b6028a0100c1262d8080806150e980955030487439601048740808a31804041081824be601011fc06092f9a205b010100c1260a008082109301804040335074bd62d809684b030498280902018243a6015dc0806090e9800045a81874395010197e3a17845982025a0100c126
  | 6, 0, 2 => 0x10100c2a1d1f5804040304800116490080806093958040403078a82f62d808080609331800c1010100c005218100c121d0bd8285b02018742f6011780806093018045e020197c2f6011800806091519a60403048743966f8089606090e983a1402130243a60000808061d03d400022f0183c7b5
  | 6, 0, 3 => 0x11780c1e1d02180404090e8117a6020182454178e58054a2f0183c3a60e96c08061d0bd8057902018243a6950080c121d045af0020204874086010100c125faf59680482818243962d80808060f0bd8040410bd0742f6010100c122a1858b602300100c1260a008088e090e98040403350243a6
  | 6, 0, 4 => 0x972060f0e9405390304874116010120a065f0bd80404be018243a62d808bc040300180404034b4243a6880080806090e980404032f9662f60134c0c120f0e9af60202018243a62d80808060946980404030483cbe60101042061d0bd804047f018742f60108424bf1d0458b6020201824616
  | 6, 0, 5 => 0x1011e806091518040d090e810116010100c121d33180806090eab2396610080806091b5a400202018243a6011780806120e98000203049ca1150a16c0821090e980404090e8101b68f16c040403049804600304874ca600008bc1e1d0215240203048da116020840c12600e5804040304875306
  | 6, 0, 6 => 0x10100c1278c3181c5b02018243a62d80808f403049800024c8100c1250a00808062a0bd8040403130742f601012fa06090e9a540202018da2f6011800806090e9800020201800bf5011780841090e98b6020201824b26012d0243a040458045e020840c6d60005c1a04030494000202019e22f5
  | 6, 0, 7 => 0x4900808060946d80404031505eba6010104206093c5804d30201824cb64900808122a0218005b010100cd450139c243a040458b602024140c00601178083a0431596804030e85e39612808bc040304980404030484e546010100c441d23181a04030e85e39601010243a045f98088e0304874396
  | 6, 0, 8 => 0x10100d6c1d0bd8b602020185eba6490080806091ed8040d30018243a602019ce3a178e58040403048a8506c00080806090e98055702018243a60496c0806090e9804040304a023a60a0080806092f9804040304822bd6010100d7f1d0bd8045e02018003a60e80808062a0bd8089d0304874396
  | 6, 0, 9 => 0x1010246d178218040d0304874616010100c1240941804040304874b260a4a80806090e983a020201824be62d80808060914180404030497cba6015280c1c090e992402020857e3a6000080806092056425b0101824116010340c1e1d0bd8b602021700c1260a0080806139b580404030e85ee36
  | 6, 0, 10 => 0x8a8080841090e98000202018001150eca80806090e98b60202018246c60000824540404540404030483cf160a0097604030498004302018742f58a8080806120e98b602030481011601011e806090e98bc0403048da396300100c3a178e582802020842454601048740808985804040304875816
  | 6, 0, 11 => 0x11780c120f1b58000210afc741150118008f4030e980004031505e39501011e8121d141924020201824e660031c0404030494b6020201825256000080c123d8454005b0104810115016080806090e98005b02018241b5010340806220e981c0202018245460000808066a0e94040403048903a6
  | 6, 0, 12 => 0x20840c122a0e5804040304875616023d00c3a178e58b602548100c126015280c121d04580004030497c3950134c0832090e98040d030a874116010100c121d141812020201824546010100c121d60da420203048741169500808065f0bd80404032f9e22f6010100c44090e983a14030483c3a6
  | 6, 0, 13 => 0x30497e3a088e5828020201824f16010100d3b090e98000202018253e5010100c121d6119240206830243a66100808061d0bd800020304800115011780c123d8458005b010100cb2501018243a3b0458040403048d83a601018242a1d0458040403049ca8c6490080c3a178458285b0208c0c126
  | 6, 0, 14 => 0x12a40806090e98b60202018252c602018241e2a0e583b212d8100c1260a16cfe04030498040403048758560e8080806093c580404092f85e0862d8080806092f9a2a0202018245466096c0404030bd8860403048742c60134cbc060f0e9829212d8100c12600008243a0404540404470497e3a6
  | 6, 0, 15 => 0x1018243a089c18b602020480008601178429d030e998e020201824be60103408061d13980002021b45e085010100c121d6198045e090e810116010100c120003d83a0230018742f60000808061d2c958e5b010100c2f6011800c3a17ae9800142d810240850e96c080609021804b90304874116
  | 6, 1, 0 => 0x10100c125faf98000403049e23950e96c0c120f0e9800020304822bd50101024241d021b0e0202018243a62d80808065f8bd9240202018543a6010100c2e090018280202018cc3a6010100c121d1398001d2d810240856080808061d0bd8005b010100c6c52f0100c3a178e5804040304874736
  | 6, 1, 1 => 0xa0080821138e98040403048f6ca60a16c0806091c198e0202018742f6010340c12368458045e023d00c3a6000080c126b04540404033fc742f601178c006090e992402022d40c3a6010100c3a17b158000202018883a5010100c123686d83a0202018cc3a600008bc060f1b5400140201824005
  | 6, 1, 2 => 0x10100cbe1782180000010180011401010241e368219be5b0101024086000080806360e94040403048748b6000080c2a1d045404045a818753369b96c04040304998402025fc243a60101024001d0218001d0201824005024140c3a178e58045e0304874616950080806091518045e03078742f6
  | 6, 1, 3 => 0x2d80a72040304980404030487513601010243a042318040403070742f6318080806090e981a060907874396010100c541784580404032f85e766010100c12c48e980404090e81188600008088e5f8e94b6020212c24086010100c12736218b6020208424bf6020197c3a178e580404030317c2f6
  | 6, 1, 4 => 0x10f808061d0bd80404030497c116010100c2e092f58b602068102408601010243a043298058a0304874116015540c121d04583a02030483c5464500808121d021a425b010100c0062d80808061784580002022f85e0850101042121d31580404258185c1262d8080812042f58045e0201874506
  | 6, 1, 5 => 0x103418121d2318000202018000f56f80808121d02183a040304874706010100c321d0bd800140201824bd501010960609001a6e0202018243a62d8080806060019be0202018240062d808080600021828022f010423a601018246d08985804d303048741162d80968040902198f2a010100c126
  | 6, 1, 6 => 0x10340806090018000202018744e52d8080806094f180404090e810bd6000740806092f54040d0201824e26010182454178458005b0101000085010100c12002f5804b4828182411601018742f08b298058b02018243a60101096121d0218b6020239c2408602018243a5d0e5800222d8100c125
  | 6, 1, 7 => 0x940404090214040403049ad88601010423a17821800000a0100c00401012e806090e98043e03048742f6010840c126004583a0202048da0860101b1a121d045804040304874a56010100cbe7e8bd8040403048758c6012d00806090018b602030485e116908080806000e980002020185c005
  | 6, 1, 8 => 0x16c040410afd4040d0201854546010100c2a1d2318040403048753c66f8080806092f581c020201824e5601178080609395804b4030e85e1160000808001d02154c0202018243a6000003a04030010040d030e85e116010100c3a1786d80406090e8238e6010100ce7090018bc041081874396
  | 6, 1, 9 => 0x1010251a1d021804048b018742f62d8100c121d1c180004091b410395010100c121515180404090e8106164900808062a0bd8b602068100c2a63a808bc040304980406738e85e116010103c3a178218040403049e21160117842060f0e9804042581824bd60118008121d02180406090e85e116
  | 6, 1, 10 => 0x490080806092f9800df010100c0050e80808060933d8000202018240f50e8500c121d0458045e03048da116012d00806092f580460030e85e1162d8080806090a98b60202018253a602048742f040e58040d0201824bd6010100cd4092f58b602020183cbf6010100c120019d8b602a50100c126
  | 6, 1, 11 => 0x2d8080806a684983a5b02018242f6494a80806090e980002031505e11501011e8121d02180806090e98a396000080806002f54040403048486d60101042bf1d141804040339c24bd62d80808b503049804d30201824c0601018742f08985800020212c0c0052d80808060947d8285b02018242f6
  | 6, 1, 12 => 0x10100c121d4e982802020e85e766010100c121d2bd804040909c740860148c0806092f9800025a0100c0050016c0406178454045e02048a80860a008083a17821804b402018543a6000081a0403001404047a048747660000818121d2314bc060907874396010100c125eb318040d02018543a6
  | 6, 1, 13 => 0x808060939941c5b068100c126010100d0a1d0bd804041d0bd74086010840c122a0458040403048908c6010100c125ec65804f4030e85e1162d808bc0409021800021f018742f5000080c125f0454b6025c8100c126000080806093894040403048a87060016c040d060494040403048543a6
  | 6, 1, 14 => 0x148c08061d0bd800e8010100c125010100c1236e21800020204c0c1250a008bc060f0e98b60210818241162d8080806091f980404090e8105060201838121d0e580404090e811836020182454088e58000202019ce005c780808061d0bd8045e020857e3a6010100ce7150e983a02020e85e086
  | 6, 1, 15 => 0x490080806093c581c02020487408602018742f3b0e58045e02084643a60117808121d0218080619048743960e80808060942580404090ea4a086010100c1236b2980806060e85e39602018742f040e58285b03048741160117808060900180002030e85e1159000808b5030e98040403048da8c6
  | 6, 2, 0 => 0x37c044b0304940000010100c0f48a8080806091ed8040d0201824486010840c121d04580404032fc74ba60016c0404030a9400041d0bc103950e96c0c121d0458b602020185c2f6c80080806090e98000202019a8bd50000808060019d68425010100c126010100c12600bd800020201854545
  | 6, 2, 1 => 0xe96c6e04030498001d2d8100c2f5000080c12788454000202018486d50134c08060915180821090e8103964900808126b0218b60202018002f6070081a0c090e98005b010116a065010100c121d645804048281824006011780c3a1784581202020487408600050b604030bd4b60202048112c6
  | 6, 2, 2 => 0x10840c3a0898581a06090e822396010104206368bd80404092f8740862d809a604030498285b020840c1260a0080c122a045804062604874116010100c241d0bd80002023d074765001780c1e1d0e54b602340100c00601010246d040458b602020e85e086010100c12580e98b602025540c126
  | 6, 2, 3 => 0x1018742f08c1d804041d0bc10c560000808060933140406bf8487411600050b6041084943a5b020840c1260e8080c122a04584a0202018242f6014140c3a178458045e0201824bd68a80808121d0218869202018243a6000080806150e956806090e82239601011a206090bd8440202018742f6
  | 6, 2, 4 => 0x10131406090e98059302018243a60a16c080609079804046f018742f6010100c121d6498046002018246d600038b604030495be02024140c126010100c001d0bda540403048758860117808060935980ce7090e822396010197c3a178458040609078741b62d808bc060f0e9808120f0e810396
  | 6, 2, 5 => 0x10111c060915180404030e85e8c60e96c0806260498b6020201825596010120a06092f5800022f0100c005110080821090e981c0202018543a6010100c12369858045e02018543a60134c0806090e98b60202018255862d808084b030bd8046802018003a6010100c1e368bd9be5b010100c2f6
  | 6, 2, 6 => 0x15dc08061d0bd8b602022440c126010340806092f98b6025a0100c2f6000182454088e54b602068100c2f6010100c3a17b298b602022380c126000080806600bd4b6020300074116030487411308e581c0211818243a602018246d178e5800092d8100c1252d808080617af58040d02018a82f6
  | 6, 2, 7 => 0x10100c121d5618040425818742f62d8080806738bd80002020182448501034080615395a54020204874086010340806720e980002024140c005011780c1e5f8e980404108197c2f601011fc065f0bd804047a018246d66f80808061d0bd8b602022740c126010100c121d651804b40201824be6
  | 6, 2, 8 => 0x117842061d0458b602300100c2f6610080c121d045804040304854e56010100c12720e984a0202018243662d8080c1208ac580404030e85ebd6010100c12139b5804040339c24be60e8500806091518046002018a82f60a0080806368bd804b402019c83a62d808d00403049a2a020201824d66
  | 6, 2, 9 => 0x11780c320f0e980404030797c2f6010100c12369418b602020840c0066096c0406090458040482818251a6011800806092f980002023440c2f5638080806090bda5402030e85e11601010742f0404583a0202018da2f6010100d95090e980404031b45eba6490080812368218040d02018742f6
  | 6, 2, 10 => 0x118008061d0bd84a02020840c12600008246d040454b602020185eb2601018243a08ac5804047a018a82f62d8080806000618285b02018003a661050b604030498040403658243a60a0080821091b580806092f85e396011a00806090e980404030e85f3060e808241e1d02180025010100c2f5
  | 6, 2, 11 => 0x100c6d178e540404030e85e6169096c040409021924020201824f66010104206000e99820203048741162f018243a088e58040d0201824f160e8080806758e9804121d0bc101160e96c0806000e98b602023d00c2f62d808080600079b2e0202018243a6070080806091b58c60202018543a6
  | 6, 2, 12 => 0x101046121d0218040484018243a6020840c12368e583a02020ac243a60135c0806090e984a0202018241e601018243a628458040403000303a601034c0061d0bdb000202018742f6048080806091b582802020197c2f62d8080c125f84580002548100c125010100d1a1d0bd804047a01824be6
  | 6, 2, 13 => 0x11795204030498053902018543a66096c0404170498040447414243a601011e8061d0bda4202020182400682818243a088e580404030003c3a60101042061d329982142d8100c126000080806092f943a020201824c06010100c3a17ac98292a02018742f60e80808065f0bd80404032f85eba6
  | 6, 2, 14 => 0x10100c0c0900192c0202018742f60eb04b60403049804041081824816010100c1200021a2a0202018246d601034082a1d0218045e02018a82f60000808061539543b2a02018742f6000080806720e940c121d0460e396020487408628e58001d2d818241e59080808121d02180002020184e6d5
  | 6, 2, 15 => 0x4c00808061d0bd8045e0201824be6000080812000214045e02048f6086010100c121d6618045e020840cc06010100c125f49580404090a87408649008083a17821984020201824c0602018241e368e58b6022f0100c2f60031c0404030bd4054a0204874086010340806330e9804040309c742f6
  | 6, 3, 0 => 0x2018243a650e583a0202104243a601018742f04045804d30201824e56000100c12600e540406090e8239962d8080812041f980004032f85e3950101042f4090e98b60202019d63a6068100c122a0e58b6020227c0c12602018243a460e580404030e85e5067410c0404030498040403048cc3a6
  | 6, 3, 1 => 0xe96c0806092fd9240202018250960e96c9606090e980404030497cb36010341812150e98b602024140c2f649008bc060f0e980404108484e3a60eb040806090e9804047f018243a6b296c04040304980404a68487408601018742f3b0458280202084742f60101864121d045a404302018243a6
  | 6, 3, 2 => 0x10104206094f980404cd04874086010100c12042f580460020840c3a6010113e06090e98b60206818241e601018241e1d3298b602020680c0062d80808065f0bda42020201824bd60700808061d0bd804048281824be6010340c120f1518045e02018742f601018241e1d231800021d0bc10115
  | 6, 3, 3 => 0x80812042f56ca0202018243a600011a206090e54040403048742c6010100c125ec7d80404032cc742f60010cb60403049408121d020223960101042061d1858120202018742f601084243a04045a540202018246d68a80b3606090e9804040304874466218100c12808e9804040303024bd6
  | 6, 3, 4 => 0x80806000214b6020201824ba6250080806090e980404030e85e4e6011780806093c580404a0818742f6010100c3a17c1d9825b010100c006010100c6d178458040d02019ca2f60a16c08060904598e02020197c2f62d80808061d03d80121010100c005020840c3a178e59240202019ac2f6
  | 6, 3, 5 => 0x1178c0061d0bd800000101000084b816c0404030498c004030487439600008082a1d02140404030e85f2c6490080c122a045804d3020857e3a6010100cbf5f0bda2a0202018742f60e8080c120f1b5804d302018247b6010100c12728bd800020201818005010100c12850bd804040d018003a6
  | 6, 3, 6 => 0x10100d6b090e99820202018003a601018246d178458b6022f010420660e96c08060906d8080609468743969500808062a0bd80404108184e3a602018243a308e58b602570100c12607008084c090e9804040304960ca601178082103151808060f0e85e396000080806330e9584020201824546
  | 6, 3, 7 => 0x70080806330e980404030e85f1362d808081a030498280202048745060134c08121d0218b6024c8100c126950080806092f980404030497cf16012e40806150e98000206830543a5000080821138e94059c02018243a60016c0806091c14b6020201800bf6010100c121d43d80404cd84874086
  | 6, 3, 8 => 0xe808243a040458045a02018243a62f0100c122a0e598f2a010100c2f6010100c126d8bd80404091505e086010100cbe178458b6020201824b16012b80806090e9800020307874ca5023d00c121d0e5804040309c3c3a6b80080806090e982802090e810116010100c245f8e98280403048741b6
  | 6, 3, 9 => 0x2018243a280e58ba02030487411601010243a04565804040d018243a6012640806090e98040d02018546d602018742f5d0e58040609674741160101042bf1d0bd8040410a757e3a6140080821030498040403048f62f62d808081217821804d306830243a6014e40806720e98045e020840c3a6
  | 6, 3, 10 => 0x2d80990040304998e5b010100c126011800c121d2e98040d020e85e086010111c121d0218000202019ca2f5030487408088e58b6020201824c56000080806850bd4b60202019a83a6010100c12151b59240202018da2f62d8080806000458045e030483c546014e408061d0bd8045e0307874ca6
  | 6, 3, 11 => 0x11a008060900180806090ea4a396000487408088e543a02030487461601010243a178218040403049023a6010113a121d0218040d02018747d62d8080c2e0904583a0203078742f6010100c12000bd804b4020e85e0860101824be178458b6022f018241e60e808c006090e9804040304874b16
  | 6, 3, 12 => 0x117808123682180460020e85e0860b8081a04030498b6020304800116010134006090e9804040300074116010100c12cf8e98b60202018381260134c0806150e980002031b45e115010100c121d1f5800142d8182411501011ce3a1782184a020201824116cf0080806090e98040447018255b6
  | 6, 3, 13 => 0x80806093d94045e0339c3c3a6010840c123684598402020184e3a60101824241d0458040403048da706070080c120f0e98040d06048742f6638080806090e98b602090e81011600074b606090454040d0201854fc69096c0404030bd8b60403048741b60e85008121d0218280202018d83a6
  | 6, 3, 14 => 0x10487408628458040411818742f64900808065f0bd80806092f874396010100c0c092f980404030497c0862d8080806179d98000202019b62f502018243a838e580002021505e08502018246d088e581a0403049ca3962d8080806060bd804040304854fc62d808080617821844020304874116
  | 6, 3, 15 => 0x10340c120f395804047a0e85e0869080808061d0bd804048281a9a1260000808125f02140806090ea583960101824001d045804040304875a162d80808061d2c999a0202018243a60000808063d8bd4005b010105e085000080806092c140404030485ebd64900808060930180404030497c766
  | 6, 4, 0 => 0x152808061d0bd8000202018546d5010100c122a06d80406090e8238862180808061d0bd800022f0183c54501011e83a179d9b460202018243a6010100d95150e98045e0201824cb6010111c06150e980404092fc74506010100c126b0bd9be5b0101824116494a808061d0bd804040304875a26
  | 6, 4, 1 => 0x80cbe178454005b011780c1e500050b6041704962a02030483c3a6010100c2a1d0bd81c020201824cf60e96c080617049800023001874ba52d8080c1208af58040d03048a81160148c08065f0bd80406090e8228c60e96c0806090919825b010100c6c62d808082109021804040304875996
  | 6, 4, 2 => 0x1010241e2a021804041d0bc10506010100c121d69180002340100c0054b0100c121d0bd8b6025a0182411600008083a17821408065f8e85e3962d8081a060904580010010100c12501018243a08b298285b0201824006000080c12600454000202018002f50117808063d8bd8045e0201824b06
  | 6, 4, 3 => 0x101256061d0bd805a502018243a6010104206090018b602020483c086010100d4d1d0bd804d302018246d60000808061d1f55be020304874116010100c125f3f583a5b0201824006bc0080806090e983a020201824e560a0100c12120e992402023440c126010116a061d0bd9240202104243a6
  | 6, 4, 4 => 0x10182454089858045e020e85e0860e8880806090e9804b902018742f6000081a0c1d0bd40406090e822bd6608080806360e983a1411818243a60a0080c123684580404108797e3a60016c04060004543a5b02048740862d8080ce7090458b60202018d83a601010d206090e99300403048742f6
  | 6, 4, 5 => 0x10100c12000799be5b010100ceb6010100c121d1bda72040304874396010840c3a178458000202049e20852d8080c12089859be142d8100c126000080806153f140404030e85e7061280808f50304983a0203048da1160208424bf1d0e5804040304800186010104213030498280403048003a6
  | 6, 4, 6 => 0x5a010243a040e58000203000741152d80808060003d9be1d2d8100c1260a16c0806092f581a04090e8103960117808061d31580002020185ebd5000100c12728e5408061d0bc223960e8100c12000e980404090e810466010100c121d5f98002501018241150a16c084b03049af6020304874116
  | 6, 4, 7 => 0x10104206092f58b602020185c0060239c243a040e5804045f0e85e0866f96c04041584983a5b0201824bd6011800c121d0458285b5a0100c1260000808bf1d1414040d02018da2f60000808066b0bd4040447018246d60e80808122a0218285b068100c12601178080609425804048b018243a6
  | 6, 4, 8 => 0x3048742f088e5800142d8100c00501010742f044b19b825010100c1260a16c0806738498b602700100c1266f8080806758e983a5b5a0100c1260e80808215f8e98b6020201824eb600018246d088e54040d09078740860e96c1a04030499be1402018243a60e8080806091ed804041084874706
  | 6, 4, 9 => 0x10100c120f2f58050d0201824f1601012aa061d0bd80404cd818742f60e8500806091b58b6020200074086010104206150e98001d2d8100c005011800806368bd83a5b02019ce126010113e06092f58040403000740f60a0100c121d2f59840202018251b60025808061d0bd4045e828183c3a6
  | 6, 4, 10 => 0x504a040304940404090e9740868a808bc060f0e98b602020fc0c1260134c08061d0bd804f40304874116010120a0609565804b402019d63a6000102454040e55be02020ac243a60e8100c121d2f5800e8218100c1256100808215f8e98009802018742f5000080821030014045e020840c7b6
  | 6, 4, 11 => 0x744a0403049404b4024140c2f60001042bf1d0e5404040304b3a3a600008080600061404060909c74116000500806000e9404040304875336010134c06093c58045e03048a81160a0080c3a178458000403048f6395010100c12758e9b1e0202018243a68a8080806094258059c0204874086
  | 6, 4, 12 => 0x6f96c040403001808060f2fc743966100808121d021a94040304874396010100c12121518001d02018003a5012d008065f0bd8b60202018240f60000808060007943a02030e85e1160103408065f0bd81a04030a874396010100c1e1d1d992402090e8101160148c0806090e98b6022f01824116
  | 6, 4, 13 => 0x80916030e95825b01010240862f0100c123d8e5804d34e818243a60101034060900180806090e8ec396010100c125f0bda5402020e85e08602018242a1d0e58000202018243652d808084b030018040410819802f6080080806093c58045e020847408601011e806368bd80406090e8a0116
  | 6, 4, 14 => 0x118008065f0bd8b6025a0100c00601018243a928458040447018742f62d8081a04030018000403048742c5022d40c121d0e58b602828182411601018243a08e118040d030a83c3a60a00842121d0458b6020201800bd6010100da7090e9804040339d7c2f60a16c08060909d80404030e85f596
  | 6, 4, 15 => 0x6080808060900180406090e823856010100c122a621800061d0bc223950a0080806150e99be0202018003a6010113a061d0bd83a0202018486d6003040404170494040403048740f6011780c120f1ed8005b010100ceb52d8080c1208c1d80806a684874396070080c121d0458b6020204810c56
  | 6, 5, 0 => 0x10100c122a3298b60202018248c62d80808130304980404030e9747660e8080806150e9804040300074bd6000080806093c14001d2d92c0c125128081a0403049804ae0201824bd62f010243a040e59720403048743960003418121d0e54040403048a88c6010109606000e98b60202019ce006
  | 6, 5, 1 => 0x80806758e943a04030484e3a62d808080609329984020201824d66010340c12728458b602030e85e116010100c121d14583a1402018742f6010340806000e984206090e822396011780806368bd9240203049ac11607050b604030499d05b010100c1260a16cbc04030498005b0101056125
  | 6, 5, 2 => 0x11780806093c183a02024000c1268a8080c121d0458040403049e22f62d80808066a2f58b6020201800676010100c12730e98040d4c8100c12607074b604030498045e09078740860e96cbc0403049800020201875335010100d03090e980406092f87411601011e8065f0bd804b9030483c3a6
  | 6, 5, 3 => 0xe8500821090e980002020197c2f5000100c2a1d0e5404040e048740860101024540404580404d4018243a6010100c121d2318040409818243a66f96c044b030498005b010100c0f50e8080c1e5f8e99bec1010100c126010100c12002fd81a0403048da396
  | 7, 0, 0 => 0x10100c121d0bd74e000000808d1030494000202048740808b0003a0202018246d6000081a040304874c14010100c121d0bdc045e02018243a65380004040304874bd600050040403048dac0202018243a04045c00002d8080806002800b60202019ce1260037c04040304874c002d8096804030498005b01034080609300004040304874ca6
  | 7, 0, 1 => 0x101042060907874e0002018243a178e58045e02019ce121d3808080673848752570000808060946874c00000100c12368e54000202018243a30b000040403078742f600008c0040304874c022f2d00806090e9c1c02068100c121d38081a5e02018243a70000004040300074a000009404040304943a0202018243a17b800040410818742f6
  | 7, 0, 2 => 0xe80808210304874e0001018243a040458000202018243a283050040410818243a7000740404030e85ec00010100c3a17ae98009201010243a043000b6022f0100c1260000808060909c74c000117808060915180014010100c3a17b248040403030243a7490080806090e810e5b010100c121d0bdc0002023d00c121d3485240202018243a7
  | 7, 0, 3 => 0x14e568040304874e00020840c121d0e580092010100c126b300a720d02018243a70002404040304874c1d010100c4c090e9d8402020840c121d38000004030e85e3950a00808060907874e00070080806090e9800022f0100c121d3000040403048752560000004121d02022a002d80809050304980404030497e3a17b800280202084243a6
  | 7, 0, 4 => 0x80821092fc74c00950080806090e998414010100c121d396c0404030483c3a70000808065f8e85ed15011780806090e9d24020266c0c121d3800080609078743960117809050304874e5b010104206090e9c0115010100c121d30080806090e85e117000080806092f874c00010100c123684580002068100c1272b000b60202018742f6
  | 7, 0, 5 => 0x406091b422a0001011ce121d0218040410818243a08b8003a02030483c3a6000096804090e810c02a50100ce7090e9d240202018243a17b800040d02048740866085004040304874e0202018241e5f8e9c000202018742f08b001240202018246d69080808067384874e00014e40806090e98040d02018242a1d380a94b402018243a7
  | 7, 0, 6 => 0x80806090a874c004900808061d0bd80002020183cbf1d3000054a02018243a60010c04040304874cc12d8080806090e9c0002068100c2a1d3002420202018243a600000040410afc74a000016c04040902143a020201824bf1d3800000202048a80850016c04040303024c002d808080609021801212d80808060930000406090e85e116
  | 7, 0, 7 => 0x972040304874c00000081a0c090e943a0202018243a0db8000002030e85e11501012aa067384874e022f0100c121d021c054a2f0100c121d3800040403534243a64900808210304874e02698340806090e9c0002022d40c121d300000020204874085000100c125f8e872c0000008080609001400022f0100c123db05004040304874117
  | 7, 0, 8 => 0x4045a81874a0202019ce121d0bdc00020204874089630000000010100c004000000404030a874a025a0100c121d0bdcb60202018243a08b8081a0403048742f7000081a0403048dac92010100d7f090e9c0000010100c125ea8000806090e822396000084206090e822c92010100c120f0e9c000202018243a383000045e0204874086
  | 7, 0, 9 => 0x81a04030e85ec00010111c06090e98000202018243aacb00808f403048742f70000808210304980c02699780806090e9c005b010100c1217b0003a020304874116000080806091505ecc2490080806090e9c00025a0120a060930080806092fc74117000500406090e822c000134c0806090e98046002018243a17b8000404aa818243a6
  | 7, 0, 10 => 0xb602020185ea000000808062a0bd524020201824bf1d3808bc0403048742f70101042067384874e002d8080c121d0458001d0a0100c121d3000045e02018246d600008c004030e85ec025a0104206090e9c040d020840c121d380004040339c742f60e80808060909074e0000018243a088e54000202018243a17b00004b402018742f6
  | 7, 0, 11 => 0xe8081a040304874e00010100c120f1519240202018243a08b800285b02018243a6000000404030e85ea14012d00806090e9c2802068100c121d3b7c3a0202018243a7000080c125f8e822c002d80808210304980404030497c3a17b800040410818245460000808f4030e85ec02024140c121d0bdc0000010100c125f28080806738483c3a7
  | 7, 0, 12 => 0x2d00806090e872cdf2d8080806090e9e540202018243a17b8001a0403048743960117808210304874e000a00808060915180000010100c1278a800045e02018742f60e80808067384874e02020840c121d141c0002020840c121d30003a5b02018243a60a00808067384874e002d80808060907983a025a0100c121d396c040403048003a7
  | 7, 0, 13 => 0x2480406090e822c0e0a0080806090e9c28022f0100c121d38080905030483c3a70000008060915072a002d8080806000e980000218100c121d28500404030484e3a72d8081a040304874e00010340c120f0e9800040339c243a1cb0000404032f8742f62d8080806090e97ae000e80808060915180002024140c3a17b16c040425818243a7
  | 7, 0, 14 => 0x16c0404030497ec00608080806090e98005e02018243a1cb0000404090e85e086000000404091b410a1d010120a06090e9c040403048742f3b3808080606048742f7010100c121d0bc10e0202019ce1c090e9c00c12d8080806093002540202018742f60707404040304874e1d011780806090e9c00022f01042061d3001840202018243a6
  | 7, 0, 15 => 0x4900968040304874e92010340806090e9c000001010742f0428000404030e85e766011780806092fc74e00010100c0c1d0bd8000202018742f043000b60202018241160000808060915022c92010100c121d621c000482818243a1cb16c045e02018243a700008bc060907874c00010100c121d315804040339c243a08bc543a0202018243a7
  | 7, 1, 0 => 0x4060915022a0001018243a089858000202018246d17b0080905030487411700248040403048a8c14010104606090e9c00020339c243a08b00004040907874086000096806090e822c0202018241e1d021c000206818243a08b000040403048741b600000045e0307874a92010100ce7090e9c000202084243a043008bc04030c8243a7
  | 7, 1, 1 => 0x8121d02072b212d8080806090e9c005b010100c2e0930000404030497c2f6000100c0c090e872c0002018243a040e58000001018243a08a8500404030487470749008bc040304874e02698104206090e9c040d02018243a463808095510818243a7000740404090e810c000016c0406090454001401010243a04307404040304874087
  | 7, 1, 2 => 0x10104206090e85ee02020853a06090e9c040d02019ce121d3800440202018243a600008082103048dad15490080806090e9c00020201824241d3000b6020204874086000003a5b0201824a0206ad00806090e9c005b010100c12003000000202018da2f500008bc06090e822c92010120a06090e9c00000a16c0806092b7c04b402018243a7
  | 7, 1, 3 => 0x2020197c2f50016c0404030497ac00010340806091518000202018243a463008080609078742f7000080806090eb10c002d808084b030498000202018241e36b001be5b010100c1260000808060900074c0001018243a08c1d8000202048740862b00005050304874116
  | 8, 0, 0 => 0x10100c120f0e98040410818243a60000808061d0bd4040403048742f6000080806091b5400020204874085010100c0c090e9804040304874086010120a06090e98045e02018243a6000080806090e94005b010100c12500008080609151404040339c243a6012d00806090e98040d02018243a6
  | 8, 0, 1 => 0x80c121d0455240202018243a6010100c121d04580404030497e3a62d8080806090e98000403048743950e8080806090e98280202018243a6
  | 9, 0, 0 => 0x202018243a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff03fa83c00f400030002bc03f015ff3ffd7fffc04aa00f002a83f00fe0
  | 0, 1 => 0xf03fc07ffffffffff0ffd5400000000fc03f83ffc04aafffe12ebc3ff0bf
  | 0, 2 => 0xfff1bfb83f00fe0fff03fabffc0fea0fc03f803f38ff00ff03fabfff84ba
  | 0, 3 => 0xfff03fa80038010ffffd2ff003e01400002d003f00fe0ff0ffd540000000
  | 0, 4 => 0xfc03f803c00f40fff03fa83f384b0f0000003ffc0fea0fce3fc00000000
  | 0, 5 => 0xf031c03c3c00f400fc03f80003fb550f003d003c38f50000e4047ffc0fea
  | 0, 6 => 0xfff192b8003f015fff03fabc0ff01ffff012a83c00f40f00fc057ffc0fea
  | 0, 7 => 0xf00f8053c03f0150fc07f87c0fe01eff31fd3f2a86bcc000fed543c00f40
  | 0, 8 => 0xfc03f83c3ff0bffff1ffbc3ff8ffafff012abc0ff01f0f003d03c006004
  | 0, 9 => 0xff03fabc007005fffffffc3c00400f0018013fff8ffaf00fc0572bc6bee
  | 0, 10 => 0xfc03f803c00f40003e0068d579433f03fc07c003f015f03fc07fc0c700f
  | 0, 11 => 0xf003d03ff3fff5fff03fabc006004fff1bfbbc03f015000fed57ffc64ae
  | 0, 12 => 0xf003d003f38ff0f0ffc2ff2bc6beefffe3febc3ff0bf0fc03f83c0ff01f
  | 0, 13 => 0x1ed143fc04aa0a802f003f00fe0fff03fabffc04aa0f003d03ff3fff5
  | 0, 14 => 0xfc0540000000fff1bfbbffc04aaf031ed3fffc0fea0ffe3fe8003f015
  | 0, 15 => 0xfff03fabc3c60aef0f1c2bffff94bbca81af13ffc6fee000000003c00f40
  | 1, 0 => 0xf03fc07c00c000af03fc07fffc0fea000fc057ffff4bffab1ef3ffff84ba
  | 1, 1 => 0xf03fc07c3c38f50ffff92f803c00aa0ff03fabffff4bf0fc03f83c0c600e
  | 1, 2 => 0xe6d47ffc74af0f0e7d443c00f40ff3ffd7ffff8ffa0fce3fc3fffffff
  | 1, 3 => 0xf0e7d4400f801a000e0043c3ff0bf0fc03f802a80bc8ff01bd13ffc04aa
  | 1, 4 => 0xf003d03fffffff00000003c3ff0bf0f803f03c3ff0bff03fc07c3f004a0
  | 1, 5 => 0xfc057c03f0150f003d03c03f0150ff03fabffc0feaffc1bf93c03f015
  | 1, 6 => 0xfce3fc3ffc6fee0fce3fc3eabfbddf001c017c0c600e0ff03fab2ac6bce
  | 1, 7 => 0xf003d03eac7bcf000e4047fc07f45faa1af33c007005ff0ffd543c00f40
  | 1, 8 => 0xfff1ffbfeac7bcf00ce02c33f86fec0fce7fc7fff8ffafff1bfb82a00bc0
  | 1, 9 => 0xcaa1af33ff06fe4fff052ac0038010ca81af1000c000a0fc03f83ff3eff4
  | 1, 10 => 0xffc03f832a80bc8faa1ef343f39ff1ffcfffd7ebc7befcaa1af33c08700d
  | 1, 11 => 0xffffffffc007005cfe1bfb3fffffffcaa1af302800b400fc03f802a00bc0
  | 1, 12 => 0xcfefbff32a87bcdca01ad103e38fd0f021c034d439411faa1ef37fc06f44
  | 1, 13 => 0xcfa1bf33eac6bcefab02f2b2b86bec0fce3fc32bc6beef031803bffc6fee
  | 1, 14 => 0xc00280d578432f0000003fcc7f4f355e50cc00f901b054e10c0d539431
  | 1, 15 => 0x3fec7fcf0a002d002800b40000e4047c0ff01ffffe12ebff3fff5
  | 2, 0 => 0xf003d03eac7bcfcfa1bf33ffc7fefcfef92f3ffc74af0fc012833e86fcc
  | 2, 1 => 0xf002abffbfffdf54fd0d40038010000e2d43ea87bcdcaa1af303f384b0
  | 2, 2 => 0xfa01ed17c0c700ffffffffffc3ff55f031c03feac7bcf000e4047fffeffe
  | 2, 3 => 0xe4047ffc6feef031c03c3c38f50caa02f202a38bd0000000032a80bc8
  | 2, 4 => 0xf003d0000380103010400c3f38ff0fabfef7c1578432ffffbffbfff8ffa
  | 2, 5 => 0xe4047c0ff01f0fce3fc3c03f015ff01fd17ffc74aff071c0bfffc74af
  | 2, 6 => 0xffffffffffc0feafa31ed3feac7bcff031c03c2ac0bcacaa1ef37c0c000a
  | 2, 7 => 0x1ed141538430fff012a800000000fcfffd40039011ffafff743f39ff1
  | 2, 8 => 0x355e10cbc0c700fff01bd10d5794330a81ef17ffc0feaf001c014003fb55
  | 2, 9 => 0x50e10400039011caafaf732a86bccf0ffc2ffffbfffdcab1af3bffc7fef
  | 2, 10 => 0xffcfffd41438410cfefbff3ea07bc5f031c03fffc6feefaa1ef37fff94bb
  | 2, 11 => 0xfff1bfb80038010ca21ad302bc0bea0a002d03c0c700f055010880001001
  | 2, 12 => 0xfce3fc0d539431ffffbff83f78ff2caa1af303f38ff0f0f1c2bc3fc0fea
  | 2, 13 => 0xfe42ec3fc0fea0f403d803c00400cfe03fa32a86bcc0ac02f83fc00f40
  | 2, 14 => 0xff3ffd7f3fbeffc0f8e3f403f38ff0fffe52efffc74affaf1efbffffffff
  | 2, 15 => 0xf003d03c33f0b50f01fd173ebefdcfff03fa80038010ffeffff7fff84ba
  | 3, 0 => 0xfff012a800070050fe03fa03f00fe0f0fe02ebc0ff01f0010000bffc7fef
  | 3, 1 => 0xffffd2fc3c00f400fce3fc00038010f00fc0543f00fe0caa1af300007005
  | 3, 2 => 0xfffe3feb3c3ef54cfafbf700000000ff0e3d4003000a005401083ffc74af
  | 3, 3 => 0xcaafef77fffffffcfe1bfb3c33f0b5f00e0043ff3fff50ff03fa80140022
  | 3, 4 => 0xcfe1bfb03d38f70f01fc05cc041003fff012a80000b40003000283cc0f4a
  | 3, 5 => 0xfc41f43
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ccaa002bcd5f005ffabcfff33f8000c0020ffffe0000ac0563fd732a8c0
  | 0, 1 => 0xa3355cfffffff00fffffc02b0158005ccaa3c3ffea800fffea001432a0ff
  | 0, 2 => 0xfffba401732a800fffd3c03fff5f00fffba701733aef003301ffffff0630
  | 0, 3 => 0xfff82001733a800ffffe003733e80000001ffffffffc0fccfe001732a800
  | 0, 4 => 0x5ccc3802bcd5f00fffaa301733a800fccd6003fff0e00ffffffc3f33f800
  | 0, 5 => 0xa331443ebcc49005ccea300000a7ffaf356401733ae0000045bffffee9c0
  | 0, 6 => 0xfffba000001573ffffaa000000003fffffe002b015e00fccff803ffee900
  | 0, 7 => 0xfccfa003ffff9005ccae30e8cd473c0c04383f2a8e9cc0007fffd732a800
  | 0, 8 => 0xfccfe301432a000fffbe401733aefffffd60028cc573faf357803f32ee33
  | 0, 9 => 0x5ccaa3328cc5100ffffe002bcd5800fccba003fffff00a3355c032a8e9ff
  | 0, 10 => 0xfffffc02bcd5f335ffea43cd571633fffffcfc001f7ffa333c7fc000000f
  | 0, 11 => 0xfffffc03f33fef0fff81c03f33f800fffba733f33f8ff00055fffffff800
  | 0, 12 => 0xc002001733ae00a3355fffba9f9fffffeb801432a6ff00001bc3ffff90f
  | 0, 13 => 0x15ffd73200004882a301733aec0fffd6003fff1600af357ffff33f8c0
  | 0, 14 => 0x55ffe8cc5100fffba303fff5700a3315ffffff5900fccffbfc000a0ff
  | 0, 15 => 0xfff92401432a0cca33147fffff1000c883a303fffff00a3355c02bcd5800
  | 1, 0 => 0x3301cfc0cc073f03345cfffffff000006dbfffff5000caa3a73fffff800
  | 1, 1 => 0xaf357cfffffff00ffffa00000000ff03301c03ffea0005cc820028cc4100
  | 1, 2 => 0x45fffffe5000af3124cfffee900af357cfffffaef0ffffbfc3ffff900
  | 1, 3 => 0xaf357ccfffff90ffccfe001732a8ff00000301220a8ccfffba403ffe5100
  | 1, 4 => 0xac056003ffffe00000003fd432a0cc5ccaa30000000ff000458fd732a800
  | 1, 5 => 0x3c7fff33fe33af353c0280150005ccaa3fffff5e00fccba303fffff00
  | 1, 6 => 0x5ccebbcfffef9ccfccffbc3fbbf9cce883e0028cc410c033007332ece9cf
  | 1, 7 => 0xc043803aecf9cf000458ceb015e00feefe7328005000fccff802bcd5f0f
  | 1, 8 => 0xfffbe73faecf9cc50ca83c37bbe9cc5ccebbcfffffff0ffffff332a8e9c0
  | 1, 9 => 0xcaa3a403ffee9c0fff8400c0010630caa3a7000cc010ffffd7c03f33eef0
  | 1, 10 => 0xfccd78032a8a8c0feebe731733bef3ffffffc3aecf9ffeea7e7328cc510c
  | 1, 11 => 0xffffe732b015800ffffff33ffff8c0ebb3e732bcd5900fccba301220a800
  | 1, 12 => 0xdeefbff32a8f9cfcaa3a401733aec0a2214430d571600ebb3e733fffff00
  | 1, 13 => 0xefb3e733aecf9ccebb2a3032a8e9fc5ccea3032ece9ffa3314433ffff9cc
  | 1, 14 => 0x50ca8300d570630fccaa002bcd5f0f355c58c00cd173f144c18c0d131630
  | 1, 15 => 0xaf356403bedffcfab316401220a800ac0578ce8cc513ffffc58c3fffffc0
  | 2, 0 => 0x3301c03bedf9cfefb7ff33ffef9ccdeefa003ffef8005ccc2003bedf9cc
  | 2, 1 => 0x33007fffbbf9ccfccff8c051300000006bfffaa8f9cccaa3a303ffff800
  | 2, 2 => 0xebb3e402bcd590ffffffbc3ffff900a3314001220a8cf000018cfffffffc
  | 2, 3 => 0x44003fffefcca33147fd733a800caa3a701733a8c0000458032a8a800
  | 2, 4 => 0x5cceb80000116302110400d733aec0ffffe73c5570633ffffbff3ffffef0
  | 2, 5 => 0x45803ffff9005ccebffd432a000af357c03ffe510fa33144ffffe5100
  | 2, 6 => 0xffffff33ffe5900ebb3e43f2ece9cf0330043d2eca9cfcaa3a73e8cc5100
  | 2, 7 => 0x3e73cd571630fffd640000006335ccebbfc0000033ffffff31733bef0
  | 2, 8 => 0x355c58c28cc5100fccba000d5716004883e73ffffffc0fcc94000001aeff
  | 2, 9 => 0x144c18000011630deefa7332a8e9cf50ca83c3fbbfffccaa3a73fffee9cf
  | 2, 10 => 0xfccff800d571600fffffff3a20f8c0a3314433ffee9ffeea7e733fff1630
  | 2, 11 => 0xfffba73fffff900caa3a431220a8ffcaa3a4028cc573f011018cc0001003
  | 2, 12 => 0x5ccefbc0d571630ffffa731733aef3caa3a7fd733aeff000003fc00006ff
  | 2, 13 => 0x45bfe8cc57ffaf357cc2bcc5100deed3c03bedf9cc4882a3c3ffea800
  | 2, 14 => 0xfffffc3f7bbe9ccffffff03fffff00fffc5803fff5800caa3a7ffffffffc
  | 2, 15 => 0xaf343801432a0f0af357c3ffffffccfff81bc1432a000fffffff3ffea0f0
  | 3, 0 => 0xfff8043c000000f02201ff00cc07f050ca83c3f33f80f0110000ffff5f0f
  | 3, 1 => 0xffffe43c00006005ffebfc0000a0f0fccfe43ebcd5ff0caa3bffc000510f
  | 3, 2 => 0xfffea3037bbef00deefbf30000010ffffeb80000000f0000018c3ffe000f
  | 3, 3 => 0xcaa3a7ffffffff0caa3bff3f33f8f0fccea001733aef003301bc00000033
  | 3, 4 => 0xdeefbf32fdf5f30fddfe00c0000003fff803fc00006f00000003ebcd5f0f
  | 3, 5 => 0x2bcd5f03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 425 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 425 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 425 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 425 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 177
  | 5 => 1294
  | 6 => 2137
  | 7 => 486
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x4b839fb74b68f1694a2b2c9a484c4fd147c489e145fc5ab945bffc8e450fc7f54450600342bd30cf40e5cb793c69dbd53b5f221839b6b0f33942b61936ec2e6635ec5424335a313232c6271b2e899d122e3211af2d71f7752d610c1b2b916b2928449bf42730bde32679cd342591c39f23427d4e21aba0c8216934cf2005f5721f710f011f1746be1e489d4d1dbe842f1d6fd9831c57664d1bf666db1b41dc7f199d1677187f139817e269ea17d82641155f55fd14f4a31a149b9e6513c645b611e25be311ca5bc21089bdda10764f080f4bae3f0ec658790e6809900b9590c70b8edcc2086824f2084dec2d067804d6067787a105e3367c0507c563010a5aac
  | 4, 1 => 0xb2c42bc5b29fe508b1a40b5fb042d632af6a23daadf3da83abbbd1a2aac170d5aa687a67a799422fa716d5eda5f7ea26a5537125a4a0981ba197bf0d9d3dcd6f995c693298e56d5098d30551950662ce935e853d9300c4fa92d030cb9161d16491031d2b8e7c51e28c1a43878ba659778adcff9e8a4d983f8a119f2888ba3b33857db3578463df8a83a0a15282d2017680ee17a37feefb847c8354007b6bfa537aeaa66c764840577583c0967515653674e47235743605f87171e00b70efe5f06f15bdac68b7c35466ebb678668896b665ffaf016302c35862b81bca60a05cf9601775445cc912d45bf8f9c95b890b605a80b129598c8af857201df95593b061
  | 4, 2 => 0xff30ff4efbaf3536fba1f5bffb7b197cf8407576f75c13a3f3a9ce45f11fa82bf10bb984f08834b0f044f479eefb309dee80422ded2596ade9351a4ee7cf34c0e725ef23e62635bce2a4bb66e2202000e089474de0276275deee8482dd21efbcdb6e0d94da764ef6d9f06228d9b657c7d99d8f3fd994b690d3b55582d386572ad2c5396ad203a143d1cfde9dd003b687ce647ae3cde2734dcd4d8cdcc786cf15c7563ae6c3ba6b5bc33eac37c25da028be663bb5bd7f62aabbac6099ba74ad29b9fdcb2f
  | 5, 0 => 0xea2d6550e9d9a190e68a7660e5ee7080e52f28b0e3a05df0e0eb4630df3a9c50de343b40dc07dda0d97099b0d42a7d60d3431ae0c021f4a0bf7e4aa0bb7bdb30b8737db0afa46780addf21b09ec53e709e1216f09c095d209b30680094225a50873633a083a5e55082bb2f9074a975b07022b2806edf0180660b5d7065ea622064c67ae0631c835061d1631061bf1ab06168a4605ea80fa05dec09a05d9abc905b897160532704305285b6104c3cfaa03d85c15036ef881033f9c77030def3402b8873e025404860251589d023beafb0230f96701f6885101df733d0190316d0162e051012e872200d0122800a24a7700541227004cc024003509ec000f134a
  | 5, 1 => 0x1bd1cd3e1bbe7e501bab6e4d1ba705991b7435221b4b238a1b45cb371b08513e1ae126f51aab928a1a6f2dd319fc38a119f7215819d47043194f399618f5983518b29c6818a1f7971869be49186440151857f4bb1844b2f11808b74c1768253b1739188e16b6fca01673113e1655c7b7163b3e7015f62aea15d5f7151592b94a155902a11512833914f9718f14daef9414529a151432c25b142abfaf1425708813ff38a7134f5bd71332e20e131cc4ac12ca62ab12b3f5a812ad70f5126ede2911935c5d115068d211031c0010dde62910b5ba6710b459661070b98a103326670ff96cf80fedbd580fe28c860f934c0a0f88fa460f66138d0f0ad4c30eac3e2f
  | 5, 2 => 0x2864ae0e284f7e232826bf5427c7aad527c435f927b9bfe127acb3a727a7792a27998f8d273e766b27399aff273377722715a5cf268d9a1d2684bf6e2670a15a2650c872261c031125c819ec2591c39f2570493a252dadda2515df9724953d8724687af0244e620d24236c5823d6db4323bfb2c823a357ab239615d423458dc7232430f9231b8eea2233a342222436d22216eade21b8d2f0219347d22119fdf020b1f6c3207f48f6207c1d92200d9b281fbad7f31fae19e31faa78f41fa476ff1f16380d1eeea8b51ec956eb1eac88631e7c3a271e5ef0821e56bff61e33f1491d2a00531d282fe31d0cb6cc1cf762c21ca78f6e1c4767e11c21b8a51beed11d
  | 5, 3 => 0x35a8ef113552fae9352f99cf351b712d34f6373f34ea5b3834e5e9ef34defca8345ccee6345511f4344d076534488289342215d33396a23a33896938334993e03332225b32a28d1c323fd463321c7b28320441d131d2e23a31caf46a31ba19b231b9af6331ad4209317c0cbe316ac07931188a183117b9b22ff3c3f32f8f2d3e2f3b78132ec504be2e98092c2e8a21be2e70ba2d2e6ab8382e5599612e3dfbda2dc049fa2dafe4922d989d722d77f1b62d38e1d92ca7ac082c800e312c7359ad2c2451492c1dc3872c126c032c123da02bd1dff52b9e9eb32b5f37992b2f57be2a7584202a7299532a66215f29f2c1ae28bf11b628a8a1dc28a009822893e15c
  | 5, 4 => 0x3f2319763f1fa40d3f14726f3f0d34ee3ef95bfe3ec227063e6b078c3e44a2c83dc82fc03da16e3f3d88b0413d85894a3d854c9a3d7131f83d52ccc93ccd8e983cbe30a53c71ce083c3053ae3c1359e23c07e55c3bcfa4bf3b922dc83b70348d3b402e9a3b3d53b13b253e173afd91bc3af9cef93ad145023ac3e36d3a8fb3913a82c7723a7efb2b3a1728a339f1d7cd39dccaf939b1cc63397e5864397917513973e94438aaf86838a9dbf738896f1a386c629e386c21ab386104b33805b5af37fe339a37f5029c37e062a437bbec9637b615e837b51a4837ae3b6037413038370e107b36ec2e66364a58e3364724a536348a503610e05d3608384335ffdc38
  | 5, 5 => 0x493eb0fa492843f749042a0a48f4ba5948f2c5d848d8a43048cb5ffc48ab7aa348827a26487cf6c2484c4fd147cbf6c347c8597b47c174bb47a1f1f347523478472e25f74715e20246c07aba46b2eecb467a39114657b8ff46294f3e46232bda461a3e92460d9b9f460ce98045daf69645cbf42045c5c9894589261b45662dba450fc7f544f1175844be6a094406a76943cc343e43c0d6dd43ba04cf4390dede436d86574344a080433f097042e3ffec42cae1e442c00ffa42ba09d142b0ba1942ada6a342a4b3f9428e9e8742766d9941febc6a40def641407deec54070f6f34070329f40668ea3400610f13fe39ba83fbf3eb33fa41d833f8e5a083f2afb32
  | 5, 6 => 0x55696f28553da53a5521564c550d7fce54e4892854b6fc8054b3d73f5493a54353f9558e53debab3538d50665384ab425321e10a52f2a91152b9fb6452b4e462522ef179521f3fe45205123551ba1e175193853b5192c0e750ee47e65098f9dc508db9f5508ba2f1508b0c4250486fb35041d6d25006e51d4fc7e69a4f91b71c4f8e8e404f6731104f6203384f5a21394f307b764edae4064ed383dc4e7885bf4e6d6a054e6195274df92f5a4d87b32a4d821a3d4d3295ce4d2dcd814d182d814c86c1e84c190e024bf5233d4bf11c824bda0f354bd53dd74b90fe864b67e71f4b04c03c4ade79cf4ad8c72c4ac2fcdf4a5ea4254a0eabeb49da67e94965d71a
  | 5, 7 => 0x62868bef624e7bb26246bd99623f718661f99b7e61b46a7361a1f83d6197b0fa617b259b6174c9c5613af9376133b58e612db62360bfa7c36085dbc960374b006005a8175fd9e6845fd8ea245f84236f5f5a4d3f5f0935975ea91dfd5e45dc735e407e805e3abbc95e2e0e305e221b615e0ddddc5de6e3535cb954e75cacc96f5c6117535c1758f45bddacf35b1455405aaa5b775aa641275a9c10fc5a406afe5a3648bb59c346e2599be9b2590cf45358f1610858a12e855896c1d25876afe4584ce754581c1fef57c72faf57b370dc577e12ac57771f1b576fff9b56f8fd8156e4e15c56af85df5674c9ae565c47965624e565558e711e557713f1556b698c
  | 5, 8 => 0x6e1c53df6e17f2426df9f35f6dab7e1b6d815a236d74fd7f6d558fba6d1c736c6cf22bc66ccdf38d6c9a971a6c52904a6c1e374b6c1d3d606c06d5566bdabddb6bc02e716b7238816b56f75a6aded5986ad7a4116aba946b6aa5ef426aa239a26a943b576a81523f6a6bf1626a416ef56a0840596a01127669c5578369becfa369b5a3ea694ab66368d81ac768b9fbd068753722684b1c8568284212679bce6f6782717167708ca46747375a6714db3466feb183666a1e756663bc8b65ffaf0165fe690465f0ca9465ccf7de657d97586532683c64d175ab64837e3964545529641b25a963c53abd638c7753637dd79d6344e09662c38d4062b81bca62b058a5
  | 5, 9 => 0x7b84b6357b2acea17b17b3687b12bf3f7acd168f7a93284b7a1d37797a0e952f7a004c7979ff51a479fe961579ab73257936513178e8639d78d5616278c63b9f78b2ab9b78ab21c778a6ca9177a64943777f1efa76883cf176620fa876317b79761ec3d87617df6d7608016375b5b86c758bcdad741abca473eaa06273927135737a7e42733b82197321e0de7321a5d6731d635672e8fe91728cf3f4728462747270d788726eeb4c7269f9177219ecca720a3b4171c442fe714031e170f715c170ccd64a707e4b06707b40fa7058a8447025f9457004212d6fc178286f6da0946f498b1f6f4268d16ed982f86e7347406e7281e96e70944c6e57487b6e2d17d3
  | 5, 10 => 0x88d07bf3887f5fa9884b20b28818fd1d87f9173a879c1159878ba812873aee7d8714730c86ee9a1786b1501a869fe1c38651d5e685b597ce8547d22b853748928516a3de851373dc8502f7c284c7e0ed8470498d83adf59c8363197783321eb083312c4882d92057827f3975820ce8f281f0d2c981ced75581bc8a1c819e379c813f085f810ccc0380f3cb4e80e28efb809b275d7fd2a3547f95d5887f89e2b97f832a7a7f482aa17f3ee2277f3465937f2f40d07f26c1367f2518197e51e5e37e35cece7dae4e127d9e78047d8a34257d59d3107d21dae87d0d183a7d09dad67cccb5ac7ccc074e7cb1e7df7c961b787c7656dd7c5ccf197c46233e7bd83e93
  | 5, 11 => 0x94df3aaa94cff10f943dd6b193cb620193abba66936a0b81934848c69334cadd9327d44c92c0c5e492b8bdef92b4184b92a1d1949293e7f7923c8484922dcfdc9203c45192002256918be05d917ffbf9912d13cf90ea32c6903f1907901814768fcfda2d8f79eb758f1956e88f1215608f02a3088eefad8b8ee365ce8eba78e58ea5022f8ea0d7b68e3f92278ded026f8de524d38d7250818d5d63208d3645e68d1575518c4094108c33a7a08c2498308c241e0e8c1936e08bfd304f8bc239368ba63e6b8b7f1d6c8b5d8be48b3123778addaa108aab75ab8aaaef808a24a7118a140cfe89e7b4dd89e6cc9789c3af5589a760678980f73e89322e8d88e216ef
  | 5, 12 => 0xa077408da0767c39a015c997a01139eb9fca8bf69fa0826f9f8b85929f49cc769f0f90b79ef1fb7d9e8f04729e86392a9e44d9be9e36c7f79e315e399e13645e9dfdc09c9dcdb82d9dc496719d87e7f09d73f7119d63c84c9d4005eb9d3dcd6f9d1ab4d19c5b8cba9c1bdabd9c07d2be9bded2059bc8334f9bb967339bb367c89b665d6d9b2634c89b0b8d6e9af35b7a9ae363119ac1e6ba9a5327d09a1b18ee99ee77139903374698f0b63198c06d6e986800499838f87b982f240797ebfe0e97327b14970c960a96feda2c96a1d798969d0a99968d18a196855cb19657dd5f964556bf9617bc0096012fb695fe9ba795d154209595c1e5954a6916953ab182
  | 5, 13 => 0xae0a93a6ae08543aad98b2e3acbfcff6ac931227ac92ff75ac91450aac34498fabff2232ab69660dab287fcdab00695baadc7197aa661367a9e72701a99b6f51a999ef87a94dcec0a921f212a91c9ce1a8f15e3ca8f0db27a890cd87a881a03fa87fa504a80bbabaa7f05cd3a7e14116a7ab40e0a777dd6ba74a0bf7a71bb609a711716fa70db24ca690455ca65eb5f6a6595637a6053b8ea5f7ea26a5d607aea542f2d0a5404610a50fbdc7a50e0bf3a50b97f8a3f13b20a3388b9fa2fab5e4a2f74090a2df2c00a2d95851a2a893caa24f5adfa2347cc0a1c78663a1afea60a180db23a14070aba0f3c72ba0d6c217a0b66c5ca0a3477ba088bb3da087904a
  | 5, 14 => 0xbc76846ebc5ef27dbc54303bbc3d1b2dbbf58e13bbcf45cabb927da8bb5a659fbae705eeba612f3aba1b872db9b7a759b8ef936db8bbef15b89bbd6ab85b5ce7b85710c0b84b355db833ffb7b80fe5cab7f3b464b7b5fc2bb73a38acb7354ee9b70f3639b6dce9aeb6662cc3b65df038b64ee8e4b621f21ab5a38f1fb532f956b49acc09b471544cb44b958ab3a595d3b38f7a6bb326362eb31713aab305b8f8b2cdd392b29fe508b23503dab22a39aeb2125e62b08ac90ab07dcf19b050cb20b037d32ab00ac050aff2ec2eafa0cca3af8f8683af894d11af881403af72f322af5334c2af0e14cbaeda17d9aea06e49ae8e567cae705207ae642c30ae191a5b
  | 5, 15 => 0xca201100c9691773c952aa70c9395c04c92ab3d4c907db18c8f62b11c8ed4b0bc8e5fd0fc89b98f9c8826966c833a5d2c81334e3c8020eecc7738c29c70d4d27c703b08ac6da0f2ec5de9f78c5d340e8c5511326c54c18b5c537ed38c530a125c4c41bbec4ab1d0ac4865799c46529bbc44960fac4493099c4383df4c419ea59c3eb0c1dc3e02139c37d40abc36b4eb3c343a370c32f975ac305114ec2a18649c278c444c26a5805c1f28045c1e36d3bc1a05d61c1303339c0bd7394c0a5ab6ec0634a64c0545e28c03ff573c00a0c18bfc5cc28bf9975b5bf96e840bf7b2bb6bf64fe6dbec35afdbdf81f87bd59acffbd292ad6bd198bb2bcc62435bc9049df
  | 5, 16 => 0xd5680bb3d56649ccd55fca90d55b9724d5327dc7d46d0432d4023907d3f9e05ad3cfd691d3c7ce9cd3b4543ad33acc35d32203add30c4345d2f41e4fd2b6b095d29f8f1ad22e13e2d1daabbcd1d89c07d19247afd17c83ccd16476dfd1250926d0bc05ecd068c72bcfd8195fcf6bf6a6cf5d8558cf515130cf38e708cf12ed91ceb15e10cead46cace7990dace4c4f94cdf9046bcdbde5aacd618e28cd467789cd39c9f0cd1cb5cfcd07d00dccf8cbfcccb38181cc9550efcc920964cc8c6549cc79bda2cc6f222fcc35ab7dcc238ff0cbf1d5fccbc6b609cbba002dcbb5f486cb4ccc3bcb15dc1dcb0be5c2caef5cd6caca33aecab2eb1dcab0a48eca319ab7
  | 5, 17 => 0xe426d6bee418f2a1e35ff6f2e30d408ee2870527e1961953e1191c42e115f701e0bd28d2e0990873e0852c4de05b7550e05a3cc6e04beda1dfef7028dfc7c81cdfb67a2fdf5fe6dfdf107fe4def507f3def088b3deba57acde7bf76ade384455dd8aea58dd7f0300dd7e3da9dd5c8097dd05ebcfdcabd6fbdc878d1ddc4995cfdc361eb1db59c1c8db28f920db16d281db129116db0d41efda2473d3d9e8fe99d9e0d7fcd9cce870d9c1cfe0d9856dedd977ad22d9622d46d90cce36d8d0efd4d8ca8b63d8c52eb7d894d366d8837241d85369d2d80f3778d7c5b790d7b31797d789d0c7d73ec0e3d7012dc0d6ba86dbd686d6b2d64de4f4d575da35d56f273a
  | 5, 18 => 0xef8018adef5a2eb3ef2a31dceefc7ec0eef025c3eee2d11beecbd261eebba414eea19148ee7dd8c2edfd1847ede86607ede184faedcd1e65edad9927eda7ca3deda14b3fed8d6668ed3d1834ed1501b1eceef9a1ecc1a277ec80a23aebfc16dbebfabbbdebbb5904ebb39de7eb644ba2eb4463c7eb2a8cfbeb146d18ea9a57f2ea9071f5ea902df2ea6f16beea551263ea29993ae9dadaaee9d8d24fe9c1cc33e9994cd9e96af424e967f604e90c0839e8b48ef9e81db351e804b296e7e4882ce7d9bd73e7ac4049e748ff5ce725ef23e7181937e6b5b204e5abb718e5a81b7fe590b3d8e55187b4e54e6628e5383bf6e5295faee4ea5ce4e4414535e434ae4f
  | 5, 19 => 0xfc691ee0fc4abcfdfc3e7a74fc045919fb878682fb75967ffb3053f0fb06f993faf8325efaf6722afa3efaa3f959b786f9066d2df8cae253f8b1a44ef8921ee9f865c12bf8407576f83620a6f8253adaf7f158cef7b71336f7639d98f74ad510f71e7678f6b1f37af6800e71f64606a8f6395d24f5c6035bf5873092f52020ecf4d79b4cf48d25a0f47c4f29f45f0735f3e72692f3c79034f3c5a933f3c4cdf3f333b5c6f3084cb6f2da3ab3f2d7b39cf2c5dc4df2977710f27cdb11f27b965df22f3d77f22d3ef2f1d3af0cf1b27105f1aba884f1a2823bf18ac1c6f1629b53f14c2e50f1173ea6f0c5e5e1f0aa9eb6f0249261f021cdc1f0150e22efdc18d5
  | 5, 20 => 0xffd187deff7e4ddeff6a7960ff10981ffedb95edfea3bdfdfea3272dfe6dc03dfdb548fffd618f93fd4c7a6cfd306443fcc25892fca22aac
  | 6, 0 => 0x8d8769f08beeedb0890cd08087caaf8087b0db008723bd808542ba8084b5626083a5e5508338711080ea58f07c0faa807909dff072cd9110728aace0704084306eb4e7b0663b0240660b5d70646ac01064532380642b826064046d7063ca89006289bd10617768405ea80fa05df0b8505bfe30f058920430578eca7057047e905285b6104fe2ecc04ef4e1e04c01d7304519789043c24ca04362bd2042f0bce0416ff2c03d1223d03bef12303b526d203732ac5035f4dfa033350e503074d0d02b3f8ad0263b1dc020bd3a701eff17a019d2ee60106404d010445e900f7b9a500eb0f2700bc2d0d009ec55d009500600077e017004cc024002ae3a60000846c
  | 6, 1 => 0x12564ce21201859111c95e5311a013d9116b79041149d023111ab21910e5309510d02a871085d3c3107afb55106263e8105d5473105287fc1008f6b60f934c0a0f85a7240f0d310e0edd8ab00ecf752f0eb06e560ea5cec30e97e0e60e6f08b40e52f28b0e4cd1600db03f730d94723f0d5eab660d59fc0a0d40b0f40d15fc5c0d11faf80d0757970cce8c4f0cc8b49f0c7b10340c5a7e840c4d842a0c3ac9150c14f5d50b8737db0b4b2d6b0b04c0d00afd82840aec4b7d0aea6c850ade87150ad595070ac433dc0a9fc5ac0a9ae5ad09ec53e709e2bbbd09b36f1f09b306800981ba14098022c7097b66250974d4bb0935e22e090d6eb4090001b908e4a383
  | 6, 2 => 0x1ae9aed11ae49aed1ab6e36e1a9ea9c31a937f741a0e1e011a0d58aa19ce5196193e40b9191b5bbf18e7cd6b1890e47d1867c24b183acace1826968b17e28e2a17e1c8d31791d099175b5c7a174f57d6171bb45e170d0f42170b7d6b16f24c1216dbe4e816d13e2e166c11a6166047631633109a1631d75e1620bd14161c290015e7d96d15b1772f156c1b60152a45d1151f252714ef78f114e58d2414e32b0914e1c7b814e17f6b14d7b51a14b338b4148c04f2147fb58f1463a74f144dd2371424f735141e8ff2137692ce13711278135bcc22133c9b871337f3411323bf8713195c251302018512fd38ce12c5061812a8ee7712a81bdc129dfe451288ee2a
  | 6, 3 => 0x20dcb0bf209a6ae9209a4284208c029f204a804420462c59204089a8202fbf56200ba5691fd31f2c1fbc84251fb593651fb544dc1fb097161f9db1c61f8726571f4f98ae1f3338981f16380d1eed030f1ec3870c1ea518591e939a471e6a8cfc1e69702e1e3bac671e2ba0b81e29e5df1e2551cb1df0fe3f1dee001f1dedd7871ded542d1dd2de681db4c38b1d831f431d4fd1ac1d39514a1cebad9e1cd6d2541ca588081c9ff0f71c9469691c7ca1a11c6200b61c57d3141c47feca1c27b8bd1c2455471bdab0b61bcd6c591bb5ea671b9dc5711b92e06c1b85147c1b7e3b361b716d8c1b6eec2c1b6957791b578f6c1b4ac88a1b2ce8521b12d3491b087755
  | 6, 4 => 0x283a92522830f239282441e827e0f9ff27d05d1227bebc3027b9bfe127a80e2f27a809952780e5cb26cf288c26b547922683fb592667ed50264f9a5c262f66e0262e66162627e4cb261dd0b225fe6b7d25bdec5625b95ee125b71e3c258fc2bd258c480e2588c26025832289258255562554d9642547a6152535f11e24c84cb324c6014e24bb5e20249be686249b183d24806042245240ba244d825c2445f8882441a152243c5d7924298d6923d2dba623a7934e238e3d472342beb62311a02022f7a82222f1cff822e05a122243e2692233a3422221f28521cc523a21c6893b21b2b62e2180da6d217bff2c2168b9f6214bc1e12115b8de210ce16b20e57bd4
  | 6, 5 => 0x2facb0e42fa473fc2f2115aa2f0915632ed1494c2ec504be2eb518e42e9aa8242e9a8ca62e71161b2e307bf72e1a10362e0d60a82e0b8d202e099d422e0794482dbe63ba2da820352da2906d2d87391b2d56fdb32d4a72622d3640172d2c60c42d20a0642ceadaff2ce584b82ca7a2c42c7d65bc2c56ab272c4f21532c4520992c3561912c2cabb82bf1e0f12bee805f2be4164f2ba81ad42b6d7a152b42ebdb2b0f472d2b0390432b00d0ed2aca17912a7584202a51d5e52a4be9df2a01ccb429ecbca429d57b0529d2476f29bbdef929a354c32982ac49295addc428f4a9d128d3472a28d281d328ae69ed28a8ac5c28a7eefb28a4b1972882899928526206
  | 6, 6 => 0x375e32e0375409433741152c373e91593691ddc2364af26136464c6c3623390135e7b92135c207c035b5e6c5359c7ee43589aed43571e9f43555621135423728352f2a30352d16793515855534a5ac40349a0a6034868e873482e16234653f6a3465002634637c9f34073bd233f4c7a733f0837b33eec38a33be143a339fd5cb3396a23a3352c41633318efb32fcf47f32f3ca58325ff708324d26f832459d3f3235091b31faa9a731f5e56f31bba5333182cd6d3164d712315e8b563152f94b314cbf9c313b98a831255c9e3100485330e4b5d730e3bb0230b117c630a9151d30a12d1f30975898308f182f3084056f306741673020bb003005b71f2ffba09a
  | 6, 7 => 0x40a6cdc9409afff0409346083ff0ff7f3fd8ad723fd749383fb4d4913f7076a03f6e5bb03f63e2d23f4a3df73f40ca6a3f2c17733f1d5b413f1826db3ee601e03edcfdfe3e759fee3e4f75373e49a4933e0d4ad33df8dc6a3daaf50d3d8ece203d867f143d7199d43d5665d53d5453633d1ad2ba3cf96d553cb1320b3c6008eb3c22e08b3bfb0d3c3bd9efc83b8abbe23b49ff043b14c2363b0397a63ad271c93acc6e253ab073193aa6b79b3aa316733a85ee783a3bae773a33b4c03a1ed00a3a16aeeb39d640f339ae5ff139ab2092398e074e3973e944396c74f2395e67b73938a8d538d53c2738d448ec37f79a3137d3d8fe37892bca377f2b04376c07f4
  | 6, 8 => 0x47a2a97f47617c3d474925b0472670c946f51e0846f2fd0b46ec485246dea17946a7f74a469950434696769c468606aa467e39d2466d2e5045894dd4457eb7a64579fd48456bffb445665d14454c0a154535ec66452a050e4523fb85452392f244f637be44ce56ea44b930824489945a4472058c44686d62441f3da143f9deaf43f3dca143e3189343d9974343d192ba43b2700743932059433f09704324b8bf430d8b5e42f73de342f5126142c00ffa42bd93244299b0ed428d03544237b62b4220337241f0a53841ca285341ae5c73419c06774188c1e541790f1f41736cc14172a76a416c5a414169a659413d8cb14122af3041088dd540fdbf6140accfbe
  | 6, 9 => 0x4f6820044f6731104f3457994f1921214eb239ba4e8867bc4e7adee24e7a02c14e436a8b4dfdbbbd4dd79d914dcd3c104dc7e76c4da435f84d9f1c664d8640f64d67988a4d625d244d40dc154cceb44f4c9f68ef4c8ec1674c8880ec4c7b51494c6898454c2ed2744c25c57e4c17dab44bd22be64bba0b6f4bb0a0584bb056664b934a2b4b64397b4b5b58154b36cd4d4ac220864aa78e7f4a9023c44a5a3f494a50a71f4a4e74df4a3a492b4a210feb49ea50f149cb6923498510814975830c49688eee49492b11492a0d3f492843f748d8a43048ab7aa348a5a631489b10c6488542c2483bf1c947fe76da47f71c9347eb6c7747e1d63d47dfadaf47bdfd5c
  | 6, 10 => 0x56664a68565fc1da565f8b58564c935656476d7b5606e48855e50f0855c6356e55ac9802555f6b0d554f6acd54f61f6254b773a254a17c8f5493a543544d4f7b542ba448541ed8c053d382ad53c4fb1e53c34f7153b9c923534617a1533d510452b9fb6452ac4830528be3cb52899e10524ef521522a38b65221ae8b521213c05200147151d491ee51cda93651be297251b4791d51aefe8d5193853b5192c0e75179a8185171b7b951494a7f512422d95107c7d850ff824c50ddc99150ce08e550c9518450b93b9b50aa948850a66eb950a60a2b506f222b50321f92500a7aab500445514fef61944fabd24a4fa4d6cc4f9328614f8e5b594f8673dd4f6aa508
  | 6, 11 => 0x5d51b01d5d41bc025d3e4bb25d2650f05cf6ce0f5cc09c6d5c9c331a5c56672d5c4f4d8a5c48d24e5c3db75c5c34cd135c2dad305beba1e15bbfa51a5b920a5b5b8705945b4f406c5b0f668c5ae5dcc15ab570fb5aae49ed5aa3dacd5a3b450a59f696eb59c346e259bdc1af59a716a2599c1334599be9b2595f6189595e5af2594c5df25935a73858fdc3c458f770b158ee850b58d652b458c905b058c6770f58c2679458af978458a222a758654481581fdb78581c1fef5819a032580fb5335809953c57f58c9057f12a0657d5835157c0103057a841e257a41dad579c512c57715f43575b1b1f573d8064572fcdc1569c8b905682e3735673f08656693065
  | 6, 12 => 0x65b1089e6594f8d265868292655e10cb6554e91f654f3c7a6525e0c6650a0f8a64ecbd986464de7f6415375963fc720b63f4caac63e5237d63c53abd63b2ff3b63730f5a633877d8632c138f630f1ff862e9ad8e62d40d9262d025aa62c721d3627bb88f6258ddf062446dd561c8fb6461c0daf561af8459613e65e0612db62360c5e0fd60c2f24860c0382e60a495d3609daab860991464606420b1603544eb5ff5b7315fecd8325fd2981c5fcc59ea5f9423af5f84236f5f4795795f3ff98c5f1aff8c5f12d6095ef024185ee600e35eb57ad35eb2aebf5eb1ea6b5e97d1415e5523935e434cd05e3abbc95e1c5c7e5dcfda9b5da972625d866a6c5d77819d
  | 6, 13 => 0x6e04627f6df9f35f6db6b3716d8d57066d4cbe696d0da1316d065b786cf22bc66cbf40b06c8bbfca6c79498f6c51f2806c41e7c66be43cfb6bd41bb46b8784d76b7238816b6e814a6b6555916b1cb35a6b17bd386affd52e6ad94e756ab335c56a85e6536a4fc4256a4e82cf6a3262896a12f3c869e3119969ce423d69c608fb69b5a3ea69402742693f6148693753596925c4b468f6c7c0688d45ed688226016874cda568548ee6684ee990682a51de680be9f667dcaf5867bbf1bc67b2d6bd67a584b96764071667639fa9672d546966dc5ccc66d7558c669bb37b666183d7660dae8f660326e065fb51eb65fa337065eafcf465c6667265c0c0d365b19348
  | 6, 14 => 0x76a9937476a7fdce7627cb177617c20e75f6599575efb07475c969d475a40bc0753b0f24752a8495752947177521e344751566f174f8dff874f479e974a19af57480d3d074700360743e165d73eb4b3a73c8a1b273bb450c73bae5fc73b73b2c73ad215873a7b608735aedcc73549a7f734be359734a0d5f731dd7b37308fdf972f94ceb729e874b720b9365720a3b417204dca971b1722a71724203716e39b5713d109070a8eaa670909a58708c1d5d700d93e16fd0091f6f92c96d6f8e96c06f89a1c16f85e2de6f367d346f2ed5236f15bdac6f137aa86f0c402c6f0625746ef56a786eca9dac6ea1dd6d6e9a9d966e708f1a6e5dbf0a6e48274d6e3c5d0a
  | 6, 15 => 0x7e667ce37e6481407e5187567dc4bb157db5bc987dae4e127da1c2f37d809bfb7d692b8c7d2bb04c7d1a010c7cf1c5dc7cad49567c8b1e9e7c8480f57c4446c97c0e738a7bd83e937bd1b70d7b8599947b848e5b7b191ce37afe53b77aeca21a7ad3bdc97ac68b0c7ac6224a7abf87967a6c2fa37a6c092d7a61aa097a56e92b7a38d9cf7a0f4b1d7a0de84479f82a8c79eed6eb79e7265579cfef9c79772173796a729a79593f72792fe1c6790be50578a2a6ce788001d4787e4e1b7824af4278147fc577e97cf777d9bdef77d957d0778f0ba9778cacbd7754d6ee77482e0c771a614f770f4e3f76fc77b476e9837376d8e6f276d2e0d376c323a676b0b2de
  | 6, 16 => 0x85268809851dafd98513c4108508766b84fcb60b84e6856e84c7e0ed84c5da1d8499a21784920124845174e6843bd4ea842ae0e784245e1383fb34b183ee409383b67d7883acf4d2839486e18324a7888320c26b82dce69482abb2fc82941f7e827ee24d826787e282453fcc8243af01822f41f28227ff86821f959781f6ad4781d9619d81c2b0bc81b3d79c81788a9181549f8a814d64868143a69f810ccc0380f7dc4880e9850580af5cd180ae977a80abcf99806da005805e9f40805d9e76805527ed803e9f628033d1dc7fe8f39c7fb829597f95d5887f5dffb97f2d989a7f0420dd7ef39ffb7ed7b74a7eb4797a7eb2bc3f7eab3e337ea71a067e8ef510
  | 6, 17 => 0x8f8774f18f7ba52a8f5b40ab8f4050f28ec5d19e8e878f0f8e6481688e6351018e5b546e8d5489258d4d2ee98d3d197e8d14c11b8d092c208cafea5b8ca5e5938c9faa4d8c44f81c8c33df348c1936e08bf7695e8bc476c98b63b0f38b4755728aeec12c8aee9a558add369e8acfdfff8aab56a58aaaef808a9281028a84cfe28a162a8289c874a889c3af5589be9d52891a9e158919d9c18919146a88f7575888ee594f88c9e08488c9cc3288c5902b88c1c1b288bd056588a3b4a0887f5fa988625c368853f4fe87bee915879a0ffe87930d7b878089a38765ed6c86f1bf0e86ee49ea86b042d186a848028671f89986327e63862d4b5985be3aa285505a07
  | 6, 18 => 0x95a1abca959e892d9575b16f9573a910956a02a7955c68c4954642499530690a952a9fee95298c72950771c094dcf20c94d4095994bb4f0694b3aab194580ad7944f65ba94331cf2940007e293efb63893cd9f9493c603a7936ca401934819399347170a9337e706931ea48c93173b5d92fef41992f0d13192ed4ba092c0c5e492b4184b92a4d7e892967d77929678d79270236a926523ee925088c5922dcfdc9227074a9223d5e3922202d191ee814d91c7c61d91b2ef0f91a0bc9e919fd8dd915cc90c91516de0912b8a9990b32e5c90b151ce909cdcb5908c962d90877c03907475b6903cebfe902dcbfa8ff137948fcf85108fa338c98f9a5f5b8f95ef7f
  | 6, 19 => 0x9bc8334f9bb4ab1b9b5c9c6e9b503fd59b2cc5af9b11c62f9af028909adbe1219ac5089d9a7b68d69a754b229a567ad59a19d55499d5469599c05aac99c03c8199a901a8999fe7bc9997027e99833cc8997d9f7d997cc6bd99741aba99486fe8993c22009934b364992da2fb98f9c12d98f1d36a98bc47b1982aeafe981e40809819dd7597eb629a97d8addb97a18fab9795927e97562fc597526026974979bd97464e12973c8fbe971ce0119716b1ad970c960a96e9d2bd96df3a8896af43d996a2d67c96a08266969ae38d968fb036968e2477968d9872966c79cc9650a98896334bec96174109960b80a89609ed7f95d9715195d4f21195bfd2c395b461b3
  | 6, 20 => 0xa2ce3168a2b11961a29644aaa27e1e97a27b2e98a26a994aa252f922a240e7eea22b365ea2117339a20ef659a2082316a1f0efb4a1ce3b22a144b377a0e1d551a0d53b08a0baf7ada0a3477ba08cdf71a087904aa08716f7a07c35afa0691387a0458302a020d7ea9ff48b659ff071979fd341cf9f9ec22e9f9a13039f66b86a9f5f58909f12f8d89f1172df9f08c4f49ee91bf49eb8ccba9eb86ca49e694d8b9e598d349e44d9be9e37399c9e1510ae9e13164a9dfbf8d79de253fc9dcd98c69db788b79d7cd1db9d771e179d59bf379d4bf3ff9d4005eb9d3ca2d59ce61ad79cb4a7be9c5b8cba9c588e859c4c4a2b9c35f1129c2602879bfd08189bd87290
  | 6, 21 => 0xa9c1193fa9acbe1da985995fa94d20c1a9226f5aa8fc8faca8e7512da8e2271ba8b25dd4a87fa504a87d017ca86bf23ea85d2f53a84eabcda83d4547a8398aa7a8246ec5a80d9911a802226fa7e69052a7e004aca7d92971a7b6aa4fa7b2cc2fa7a9cca5a7a7eaf9a798fb65a78f0814a77f607fa775eda3a7106d40a70db24ca6f4b12fa690455ca6857731a677c3b4a6406267a63e9811a5ff8054a5d9d164a5d19baca5d11e0ba5c63bfca5b4c229a5a3f32ea58046e2a57d1fdca55f001aa5304ea8a4ab7790a4a143eea478d841a46ad70ea44d0fd9a3cd4050a3c0119ba3ae418da38c2f8fa365da49a3650b98a3368cc4a3008367a2f9515ba2e1b633
  | 6, 22 => 0xb305b379b3058b14b2e81e35b2bebc7eb2bb820eb2b16c8fb29d01e9b288c6d9b251df28b20dba8fb202e6e6b1ed5575b1e8acacb1e784d1b1dadb88b1d1db1cb194ffe4b179975bb157e592b1521169b13a7099b12d6053b0f079f8b0d6726db084cadfb0717212b066581eb0524a94b0328fe8b025ab2db00ac050af90988eaf803354af661eeaaf5320aaaf4e51faaf19960baf0625a2aebc3a59aeb766a0ae9b7c94ae8829a4ae865694ae67dec1ae4d1aefae08a91fae02bb0dadf1bda0ade2fa2fadb5d25ead99ae17ad88ada9ad7a49fead6508b7ad06555dac6d0390abdaa3e2ab40601fab303c00aacb8ff0aa9dcc29aa226dcaaa187b12a9e42caa
  | 6, 23 => 0xb9ff81bdb9cddc46b9c53ef0b9c3fe32b9be5a31b99cf09cb99bdf84b9968efbb98e8086b982c026b9551e89b93bf0d2b931e05cb91f48aab89417fcb8752a0bb849fba1b833ffb7b8312347b81747b6b813495eb7f7778eb7f5db25b7c8edd9b7b3b732b799c159b792bb6bb7818fa0b780f8d1b77f0861b75a2ad4b747ad89b71c290bb7065085b6cf437bb6bbcb3fb6ac6355b692f29fb654e170b6346731b617019cb60a4000b5f80412b545393bb5213178b51087a8b4e4a95bb4dcfc66b4db6cefb49efa8db49acc09b486da16b4830305b47d250db4783a4fb41bdfa3b4039bf4b3ebbbb7b3af6ee0b36f17c4b36b98bbb355834eb32af961b31a485a
  | 6, 24 => 0xc20de7ffc1e36d3bc1affff0c1a21ea2c18f363bc1835c6fc135f476c12d900bc1118120c10578c8c0dc83dac0baba4dc0b5dda2c0adbea8c0aaa24bc0067883c005b32cbfe4b3a3bfb5baf2bf9be436bf8eec64bf8267b0bf6167a7bf4c0df3bf2eb316bf04d10cbee8cf14bedb229bbec1868fbeb7bba7bea0830dbe2c39b4be24dce1be1c3974be09b4eabe074fe5bdcd39d9bdb6cc26bd629839bd4a4947bd430f80bd3202dcbd2e331ebce62531bcc463c6bcabebbbbc9688f7bc7024fabc676acabc509128bc2ad8debbc95844bbac4738bb7fb67bbb724b20bb58b272bb0f72afbaee7d32badd0adebacce318bac5c335bac393ecbab02339ba91efa4
  | 6, 25 => 0xca7c5300ca73e913ca5afc2cca4256e5ca3a6bceca1ba124ca038e01c9fda218c9f1bfa7c9ea7394c9e0f250c9c7b516c9c6c6ebc98c361dc971647ac93d4d37c936b8d6c91a9387c8ed28f2c8db3269c8c4d714c8923983c83c42f8c831c481c7dfa4b0c7ce52e1c7c19d09c7c08a2bc7bc8f66c79a72c0c7738307c71c8981c6e5fa4bc6db3142c67df314c63860b5c5fd9e63c5e586b0c5cbfa1bc5c818f4c5b6bf5cc5820377c522e6d0c50f97f7c4ba6a74c4b51486c469f4bcc4577aa2c455e448c41e0c58c3e14ac6c3790ddec3646e49c3416b38c324541bc2e817d0c2e16d79c2c539c5c29e9fc2c26a5805c251d361c248a29cc2449abac232085a
  | 6, 26 => 0xd1cf2b62d16ada60d159016ad1467602d11a8567d0cdffdfd05e7cabd04335e9d02401b1d0148fc9d0109ff4cfdb01bccfd2ad51cfcbf3eecfc5b831cfc4bc01cf6f896bcf6bbfd2cf07779bceef2316ceed20aacee33047ceda0418ce9f394dce900a5ece8bd7a9ce8acc57ce535139ce46469cce2adf72ce21b7c6ce1153ecce0eeab3ce0b1b63ce03a998cdce7a03cdb1c19fcd411603cd3f2024ccf6f564ccf44fc5ccf00397ccc940b2ccc3c66ecc920964cc6047d2cc4d77c2cc16f453cbb7d977cbb6f6ebcb975ab3cb936ccecb8e3735cb65fd44cb3a8770cb3a316acb370373cb28e097cb27f900cafd1207caea9644cabb2853caa7c88dca9dc61b
  | 6, 27 => 0xda0c5542da0b90eeda058ef9d9ef4f88d9e50a35d998bfc3d976e3a4d92a3558d908a030d8e8c029d8d3f1efd89cd7c6d87e4608d8534a6bd8481634d829a178d8239297d81ab509d80a6b6cd8072b60d7e00117d7d9ff22d7d1a5a4d7d09b3dd7c9f8c1d7b7651fd73d5dc1d6ba86dbd6950074d6784f00d671f4bfd6333cedd61998cdd618137ed60d7014d5e24e13d5ccf633d5b9f9add5908825d57dd89ad5747fe5d56649ccd50d9a65d4fa7943d4cddb83d4c8d4fbd4895efdd4876499d454537ed4268c8ad4201d1ed3b4543ad377850fd3551ccdd34e86d2d33acc35d3229a7cd3150e8dd2fe8e98d2e1c0ffd2a2a0b3d27d11ded24e7a07d2042200
  | 6, 28 => 0xe1e46545e1cf0aebe1ad067fe1a48a4fe19ab2f9e16d7a84e122397de11d824ae115f701e0f83345e0c63a42e0b647eee094eff6e05b7550e03c4506dfeda4b3dfb5b321dfa91b78df8ff24ddf6f2322df66f12adf3178fbdeb905d9de93520ade772eb3de17f42ade1698dfddfa0f2dddf615beddc6a0a5ddc5ae9fddb751e9dd93eb79dd53e30ddd4818cadcf9c580dce77dd3dce56ee9dcc3a4f2dcb37b25dc9724dedc314afbdc18b200dc16f777dc121738dbd74a58dbd01612dbc61b92dbaae4e7db83aa66db79a6e5db71ee7edb5aecaddb55503ddb32cb6bdb2bc58adb13ea21dae162e6da7a3d0ada5fdb7fda58f374da29a31bda24f87fda246cee
  | 6, 29 => 0xe99d8a4ce99cf978e9905d37e97ad674e971f524e9630681e951663ae941746ce8db4a5fe8bf70b9e8ab22afe868abd4e85f32e5e83b2f9ee7fcf376e73aa1c6e73a01ade73776aae72fe04ce72d0489e70e9101e709ec39e7037f10e6fe30bee6de4c6ee6a1530fe698687de63e4e98e639d22ae62d350fe61fe171e61b09ffe619d1ece5c07ab4e567d70be5514195e5307e86e5192f25e50745d4e5059a75e4d52594e48cdc77e4704c9ee445cf29e444b2b8e42122b1e415909ee402c21ee3d93edde3d177d2e3a08c70e39fa026e3990a5be364778fe3491221e325ab6ee2d45d72e2c67b84e2870527e26c3903e2374141e22e214ae20eb7c4e1fb1143
  | 6, 30 => 0xef670affef4cd18bef36aa20ef362d54ef1032abef08b4aaeeeea407eebcb49beea19148ee9983a6ee908421ee858bd8ee6bc5ddee573519ee54e092ee44644cee2e0e5eee259996ee1c9916edf356b0edb6f9f3ed92bcb1ed7a9ed4ed4a45b2ed4391caed376bc3ed3243dded2257f0ed21c785ed1de3ffed075a21ecdbb08decda12fbecb15418ec4327faec2950bbec18c586ec16e3e1ec0bcdb4ebf938b0ebd4ade8eba9b53beb5a1574eb523aeceb397b52eb1d7df1eb1943d4eb06b406eaba7aceeaad2e7deaa7fc35ea902df2ea8f7f63ea843b23ea712d85ea43f6cbea170e87ea0d902cea04568de9f422f3e9df7989e9ca96f4e9b5a24ce9a3dbc4
  | 6, 31 => 0xf672c366f65e97f4f65e095df65dd3a0f655f61bf6056820f5e8ac2cf5e18fc2f5960787f58854ecf54f70eaf53d8cc4f535d4def52bdc59f51082ecf500addbf4b8d797f449afd7f421ee51f414f67ff414322bf40871cbf4073968f402717bf3eb0888f3e584f2f3e38a8ef3cf201cf366cd84f3536250f33cc8b4f338b215f2b40e1df2946868f23194fcf221bd0ff21f72fef20fcc9df1e8a254f1dfb71af1c64403f1c425fff1a87260f1a19cfaf16c2f4cf14c2e50f13a74a9f133bb46f10dbaf2f1063df3f0fb9201f0cf448df0cbe5cbf099be39f086cd8ef068d891f05fdc22f05d80aff05ce3b8f015dc6befdd3853efcacb4eefbb1891ef6d1009
  | 6, 32 => 0xfdcf2c26fdce8535fdc9c83afd90d7d0fd807958fd67e372fd1e2e4dfcfb229dfcf3f22cfcf2ba1afcd8813bfc376dc2fc25e303fc14e7e0fbe7c49afbe40a04fbd848e7fbc0baccfbb5b079fba9c0e5fb9b8740fb6a01fafb03fd2ffa869084fa64a993fa4e230ffa35fe19f9fc6be8f9fa532cf9f0ab88f9d71d41f9d2e8e6f9af4b42f994061bf99168d0f9818a2df93d6d4cf9386295f8e4b083f8c02d75f8584b56f82198a9f8055e75f7d0dc11f7d0a10cf7c77553f7bcdf4af7b3e4c3f7af5776f7a364a7f77b6c51f76bd6d6f7687644f74a156bf73d0b7af7279064f7151687f7071100f6f65b19f6e9dcbbf6c3666cf6b5e703f67ac6d2f6795090
  | 6, 33 => 0xffff9b07ffe9aeb8ffe3fa89ffdef60bffbd0d8effb6ba41ff95499cff8ee1d6ff6d510dff52034aff49be24ff2e3ab3ff279f43ff1f8203fefee09efee535b0fedf6b98fed8b612fe8d7fd2fe8ca16afe6b57d4fe4d3641fe36d14efdff8b5afdf76e95
  | 7, 0 => 0x2200a8ef21c99be521a8620b202fbf561f7d4f3f1f16380d1ea802361e561c021e50a10f1e29e5df1ceeb5ef1b8aa26a1b0173181a79258e19ef57cd199f5f93199f3940184e1a8e1826968b17aab85b170d0f421701e541162c9838162a946a1620bd14151f252714e17f6b13f52d3d12d00b3f117fcf9b105d54730fec26080e8cab400e7383530d5df6510d59fc0a0d0dfe170ca0bf240c74e5bb0c6da9dc0b9f98b20afc43060aa4161f0a26f5fd0a03e2b509e2bbbd0953e59e090f691808f6698f083a5e5508211c8608088c3707c232ef078efde60728aace06757699055409fa045f366803732ac503254368019d2ee6004cc024002ac174001d64ce
  | 7, 1 => 0x43e31893433f0970431deb014318489243111aac42b0cbf64207508d41cff5134172a76a41690f404119170641011a4f4093c2374043c9fd3fdbc0b63fd137863fae35903f4a3df73c94afaa3c148c763b26db903b1e5a1b36892dda36233901361f6a7a361a5168357eca0434b0cb8f34a05d4034868e87346fb8d33467e4ca3414ebf133d80d6533445ff73216e1eb3161aefe315e8b562f96325f2ec78b8f2e71161b2e0794482d4ee8da2cde55712ca7a2c42c56ab272c3561912b490f632b00d0ed2a4d93002a49f71c29bbdef92982f0a92941749e281e720c27bebc302780884f26a5cf57266c889d249ff5e022f48f8c22f1cff8227960cb22168175
  | 7, 2 => 0x648bc13a6432baff63bbb514636bbcda62f7203662446dd5618cfab1612065035ef517795e59933f5e5072d55d129b915cc09c6d5c34cd135c2e13b05c2e03685b6e43635b4f406c5aedf76b5ab570fb5aa47af95a9c45fa592eb58e58debd5458c2679458af978457b612d9579c512c57661a9f569c8b90564c93565606e48855b0396255604128548f0387545eb2a053d5a2c9522a38b651db39285193853b5171b7b9513ae43350ce08e54f6aa5084f3843994ea7eb694e94281c4e0ae47e4dc3a3e64da683cf4cee56dd4c6898454c67d2ee4c5a1acd4c17dab449a52f424975830c47e1d63d47bdfd5c472e25f746261df44543d86944e04f8d44905753
  | 7, 3 => 0x8acd779688a81302889a1c7687cc21bc87c4cf6d8734170386b042d186981ddb863508a885b08dd7839f2b3c82dce69481f029b780abcf99807787027f5bec7e7f482aa17f2d989a7f162ddf7e71ad8b7e190e847e17e89f7dae4e127d5c793d7d2e058d7cfbddfb7ce14cc37cc1fbe47cb1f2f17bec58c87bcf2fcb7b72526d7aa2b5877aa1ce3779cc812e78a547bc770f4e3f75ff193a736c0bfb704feb47701649ba6f89a1c16f54f8096f367d346e312aad6e1e5c2d6d5a53076c371f126c18702d6c0ce20a6bf2120f6be726d86ae1d4516ad94e75696d303769478eab6894e69f687ad1c267827171673bdbb866bb133665d90366656abff264d14571
  | 7, 4 => 0xa8a88f5da88cdbbea84eabcda7d24483a78f0814a6f26c63a6a2b5e6a5a6b4aca58046e2a468a341a45b0436a443a8c7a2ce3168a2c26725a22f745fa18c6593a15a2756a15198b3a1454acba1451a55a0d53b08a05fc2c49ff48b659f9ebb499f85df499f5f58909ee7200f9eb86ca49dcd98c69d7cd1db9d4bf3ff9cf4740b9ce146989b6916489b291c169a7d73b99a610ae79a2d7b7f99dba3bb992ad461989ce8d798630106965d278f964b5a889546424994f8933b93cd9f9493b7475f92a266999241ef53922a2e5091c7c61d91223d3590b3b74b90a07136901814768fd54a878f9570a78dd2e6d98cf1d9728c9e72d38c58e9438c461a4b8bf7695e
  | 7, 5 => 0xc75b9e0ac70ba5d0c6adaa0ac67374c4c5375be9c522e6d0c4fad20fc4821a33c459b9f3c41b66cbc3e14ac6c33ee7e2c2f4f898c276e94ec18f363bc0a4267ec0662372bfced975bf55ea1abdd900b0bd299b96bce62531bc20aa84bc0693bebaa807cfb9bba6c6b9ac9224b98e8086b982c026b8e659bdb8a22e58b799c159b762f0afb6ae09a1b64ae254b5e349fcb53566ecb534a195b4e4a95bb4ae3198b41bdfa3b3682c48b33def40b331484eb2b1ba1eb2250ec3af59c7e4aeadce76ae64744fade2fa2fadd8816dad5db9eeace40d3fac6dc52bac12b6d8abe51739ab95585aaacb8ff0aa9dcc29aa4f73efaa213212a9df3dc2a99b710ca8c42078
  | 7, 6 => 0xecace8f6ec4ef7f4eba9b53beb6ff03de9a3dbc4e8df144be884c7c5e631ca24e5fc240ae5c07ab4e4b9276fe489b698e4063d6fe3f418aee39fa026e2f6cc52e2b34df8e269044ae251e373e20eb7c4e1ae80efdf155b97dec5635dde1698dfdde07f51dc6c9a6ddc66beb4dc4db2cfdb96775bdb77fd26db2a61e6db0dc7e6da5fdb7fd97bde48d951a140d8f0e129d8344ba8d6950074d5d7a2ced5653317d553ec49d50d9a65d4201d1ed1814d14d100744ad0b127e4d0acc847d008aa5fcfb7b15bcf291408ceef2316cecfcd40ce8d4acece7fd506ce52c4face02d0e8cdce7a03cd3587facc603af1cba2ea2ccaea9644ca5afc2cc9b67325c7c55438
  | 7, 7 => 0xffbd0d8effae031bfe66fc6bfde5dfd5fd6f68affc6db732fb679e49fb3be1aefb17a60ffb03fd2ffa8b0680f97e1a4bf96e2178f93a33a8f8267fbaf7c77553f62828bdf609668af5ee16f0f414f67ff3dbecc8f2c3a399f1e8a254f16c2f4cf12017d5f114d409f10913a9f0c4dbcff01d1233ef882dceef4bcd50ef362d54eee94432eeac7819ee994bf8ee22fab7ed2257f0ecfb3426
  | 8, 0 => 0xe269044ad5d7a2ceb762f0af8fd54a8762f7203634b0cb8f21a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa22122018081010028c04000008020a00300042010018820100b24c8010c04000201c40200420c1200000000000285804028c0400860804020000000003002086490180080010805a26800860200000000022a022031808010031480c00801924060e04840301000080510085105320c04002001c40200214402014a9a002180800c930080c000001420a000008010500000030828100a038c04008218240400410c1200
  | 1 => 0x180210080050008804000018220400400c520100000420810004d130804000000c2040000000000a880c0118080100214804080919260348034043010012202100d1101320c04006890040140410c93010018a60101d44c8010c0400648084020021040201000000000224490010c04080801c60200240042010b00807180c350c100c04140908060214410c9301088080318080040028804000000420a400280e301
  | 2 => 0x14071008000202880c000501c406003440220300020071008000203880c0048180406000180e20300000010818000602880c0060014406000000a1000000002080800c40188040082192402000440e203002026410080002038804008010a40600204042010018a0210080006038804004280440600144c0203000080110080000304400000010820000100062010008207100800c001880c00000000020021484201
  | 3 => 0x1a20210080104204804000700c4020000806203000000708100006028804000100c402003040420100000070800000032440c000018020600404062010019264101800c1028804004081c40200040062010019201101800d000880c006000440600314402010010a07101800c801880c000880c40200040c52010000005081000c500880c0009008402000000610000120011018001230080c006281c406003000e203
  | 4 => 0x8201101800c100880c004201c4020000002100000180510080010028804002881c406004108d201001a00310080100324804000701440200010842010021a201008009130080c004080440200048402010020a64100800c10088040064008402000000e1010010240101800050108040005004402004048c2010010a601018008020480c008409a40200000401010008207101800c5310804000400840200134c4201
  | 5 => 0x190601018000002840688648806020021002201001920510180100124804006800840200010c42010018a0510180051320804002081440200214042010000405100800003244040003004402400180e3010012003100800810188040007004402003040c201001a240101000c130080c000000c20200010062010000007081800c9320804006080c40200124402010010a03100800c800880c0064880402002140a203
  | 6 => 0x20804900800d1018804006201c40200420c52010000020080000c1038804004281c402002040e20300210609008004102880c00608144060010406201000a20110080010324804000018a20600104042010019003100800850288040004808402000280620100092241008010430480400001882020031002201001020110180108034804004080c406002348c201000120410080104034804000600c4020010402201
  | 7 => 0xa005101800d121080c0028804406000004110300000030818000020440c000018220600210022030000042080800c90388040000100206004048420300080011018000002840c000010a202003240e20300200269008000d030804004200c40200000801000000060080800c901880c000810a402000340420100102051018004d1008040042804402400180a30100188051008009103880c00001002020042440201
  | 8 => 0x12203100800001304040000018202000000d1010000040081000000204040064814402001000a203001000710180000134404006280c40200104402030000040880800003204040000012202003040620300122011018008000880c006480440200000c110100000200810008403880c0042908406001000e20300000208808000021440c004280c40600000021020000062880800c50288040000004202003400a201
  | 9 => 0x8410300000200818008001880c0000118202001400e201000200510180000014404002080c40600000491010018a0110080000120404000011a202002400620300020031018000032040c004801c40200314062030019203100800c50388040028004406001400a201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x90442001078381a0c000041600008280209000001208038040c05020040600010000200
  | 4, 1 => 0x80038190086c000b0c00c34190c02c2e02000042c01010042a03000040214000082601
  | 4, 2 => 0x89046220080408010088402200085c40090f808001d0b8643c1d0b80000030b0040001
  | 4, 3 => 0x150a43a01008043a28138102e0200850001e000004c16000000010008641619108940000
  | 4, 4 => 0x6c00340009c66320a00c622118084082c058bc5c0102004001b138b458000e864022b
  | 4, 5 => 0x2200050703700884022b1b074000b010046a29
  | 5, 0 => 0x19243a412411c02461085c2e170e914881d219082e410b9007e3e1c0f4783b1d0506639
  | 5, 1 => 0x22104080520958765508150983b2981400520a144a04f080742019270509a1b2612c284a
  | 5, 2 => 0xe90428172f804885e0185c561402974b80605940b65a2c810a6191087482580b95c0017
  | 5, 3 => 0x7050ce2b20864cc2b2b0840265288500064028382e1731988bc382410800170d9843a60
  | 5, 4 => 0x280b07e6f02084826e26850da5e2785c2e6c0a024d63d1c9a88267001a4be011f1a0022c
  | 5, 5 => 0x1b1188c3932928e00b359e01277231947076109d4e814399c8be4d388f42e221413c1270
  | 5, 6 => 0x20a050000059fc587e0e8e40639349f42e690a1101c5a3e040ca570a004f67a3c8f49a17
  | 5, 7 => 0x2d1a4128a4202c2a39449182e5a361d4104d0b8ed108727a190a214202cbe461ea0d0403
  | 5, 8 => 0x3d9d482211c850aa411c0100215470245655468ec9a7905904168c1e8242e0e22a2c7219
  | 5, 9 => 0x1c234567f231948c420c88504093d80044140ba402e051f1980269288511e0b0b8042809
  | 5, 10 => 0x4225410210080116003d9582818231f12893040e042031c190009205918806705a447a17
  | 5, 11 => 0x1974c8580ba69325a0b805084c1d8ac5e5e20834f8214c0145e141c00016174ba588209
  | 5, 12 => 0xb960161d0b904b0054e010009b10918be192a82c2e1d1086120141f01806011885ca806
  | 5, 13 => 0x50a8032670ba7c72572f1353c330281080090205c3a170a2247a462e840f0414e8ad2010
  | 5, 14 => 0x522247a091780c723c3d040aca1109342022068642ea30ba88f6790b8f8c84125024a204
  | 5, 15 => 0x2f194ee7a5501482050c8f8b00154aa03a82071254ea61c8142ea51096c9421500181617
  | 5, 16 => 0x1602c825d1c85cb0140a08882570d8655e171b05cc4ae00ab428623285d58000a1fc16ab
  | 5, 17 => 0x58511e14322c42e380d8354c6506978121d3d8652c900094402172502cee172c91820b0
  | 5, 18 => 0x410356e141e8d810015b034702d1c2d4126702040ca102205c20b4022cd641900000280e
  | 5, 19 => 0x250507a640caf0a0b95d8f4423c018f4c421542d002ba5987572b8418045617360044296
  | 5, 20 => 0x53afcd20127000be050805016145c0508801208517c210085096015e80d72013d1780257
  | 5, 21 => 0x2896856444e29986093e01184c12d188ac17158e180412695878173e0e0005a3d17cc819
  | 5, 22 => 0x2681992626431c56054585cd25d633146646168f82841622a162460b82cdc140ca2d1630
  | 5, 23 => 0x705002385b904aa142a104ca5e1105072380b8e088b808050002c15810f8705c8e09aca
  | 5, 24 => 0x285c3a6900194b44105b2c725f231682e171e95c3214448745e0e11080323b158242e33
  | 5, 25 => 0xb8f5a069678ac2e190a014060022338a2210082cba0d1e818b40b1e85ca2cd1e85002cc
  | 5, 26 => 0x2105c203d0734844794a0ec5e400599c2e1320204d20b0a19d1a410a1683a696895c885d
  | 5, 27 => 0xb85020466b104446456b5476406a0acba22220744200651a402d3081182e2b2a8888c65
  | 5, 28 => 0x1c0acd2030680008172686450692f94098190a2a428466c8d8c0405d9a5b00132085ae74
  | 5, 29 => 0x3d22c70a61d8748477250f4be396e1903217541c0b03933a81b600179242e7c10b680014
  | 5, 30 => 0x300f882556f884f8196f04008142605dba336c1c0081422160c4050c85c727108140bc21
  | 5, 31 => 0x110743a100e8400a211781042100a024a221001103264568d88c7a0bb6c006b0bb807a3d
  | 5, 32 => 0x1e978ee81431fc285f3d0e002e22a0e42eae348f88a3d0cb5888413f005c2645323c2817
  | 5, 33 => 0x268e0a06b3205108620c994bc821c80008bf71904064a3e14032210b8400a1722074aa1d
  | 5, 34 => 0xb8e4f890111587a5d7297c42783d8ac7a1772040800105888b02140a1012103f05c1640
  | 5, 35 => 0x1e8405821569342810260195a5d08088285d201ec7e3d2b241b44d0282c022f22398ce14
  | 5, 36 => 0x3d1585a050d804163e2d02412ea23b2918a1748001019158fc0a64742f9ce08371949a47
  | 5, 37 => 0x690490173293552d02f990f6783486c3277022989a7a081394c1b5c800ca2b3c1288421
  | 5, 38 => 0xd8742810208b01c4d25040726c2085104962e9952e4f650e41a212d3a5b64110838ba41
  | 5, 39 => 0xbbc1de1b31064b01426a3c32171f814b4ee769942e002a945d8211e86c00d3143ac2e4c
  | 5, 40 => 0xd217018642eb34812872493002d6841
  | 6, 0 => 0xb94d52397996082761c104ea042b8e4ae4d2095de4be1c05d64a72ba31e238298502867
  | 6, 1 => 0x5f3c82e751c05d7c080a21118d12090482751584028f468aa4ae5459850a6381caf82010
  | 6, 2 => 0x349d47af804aa42e572e85118a73b0e09c417bbd82e84080507c103b034805415ac89ef5
  | 6, 3 => 0x3e29d086732210f4387e1d470385f2a552fb1d9d4a61b7d1f006a720bd470f927850828c
  | 6, 4 => 0xb9ecaea5461297c212285020f51e3f552a72bbddf63833948bca97a904c810082307041
  | 6, 5 => 0x2b99da28422a308c1068c0082847f850285d4e00c56fe4105020fb68b253ea90a36c82be
  | 6, 6 => 0x2b8e165030baa4ce4129bee04395704070f720bd1087702c04eadb0a14c70fa3b2a4eaf1
  | 6, 7 => 0x7d85dee177d414a61410a9c823d20aa55304791782838080e028d15499082755f2110817
  | 6, 8 => 0x823c82a72b9d882f11e938be17461d482f12b850ce41299e592671e928a24553b460c38
  | 6, 9 => 0x1c0f6023d1c04152a72b2f952a71c2315256849ec7017594215241818ad95077a8e08239
  | 6, 10 => 0xa104a89c0a2308c64080e0aec90a270b4101eb2442108085e023d2d0842eb5818f442be
  | 6, 11 => 0x2b2a5e4100b94caec554a321446288507010338e14ef2080860c571ca1056141e905e214
  | 6, 12 => 0x298754d0754c057c3801c3020c90a134209d47af964175d8420638858397c640bb45e453
  | 6, 13 => 0x2a41882417901552380823c2f015f41cae410b9121a3b0b8417c173b904cef20ba30b010
  | 6, 14 => 0x2a0ac8c177905c701720158c6be3d9d9f6100b971388c2b8e0a8172b9e9e50e41bc472f2
  | 6, 15 => 0x361742e091e850ae4e79040827987a70828c7f2115214649f1f6100b94c205a64c042014
  | 6, 16 => 0x64841f6f93484028570b904d2fb0ba30c8f90a2a4c8ce20c19e405082a518570805c2e17
  | 6, 17 => 0x888f518fb20aa5e4171c0adeef1230417cf2023c420388201192101c40c8310083ed188b
  | 6, 18 => 0x423242017790e16e101c1040a460294df2a95f0e1fcf25f15de4100b824703823041f657
  | 6, 19 => 0x423ed528c029ed66145f2a5524f0bc0c70140bc49f8173b95e24385385ccefb3c8760efa
  | 6, 20 => 0x8214c80671cbc828be0baf8ecfc0a105ef127e2a5a2be7885d5e576d8e2265f0b850d210
  | 6, 21 => 0x1c10508be792a5f4148a85c2e1723210af131ebe628f5413e5e469083ed383e0a3c9ea38
  | 6, 22 => 0x7e1d47010209622c3853af870141c21007047d1042017793d4ae103385d5253891442038
  | 6, 23 => 0x8912856f9548e0cef57dbc42e108c23108091dbc9e5137d9d4203d7c840d2be422fa2e49
  | 6, 24 => 0x81d8bc9c84aa456db20885a21408040bc381f27070a9420502ea6110e118f220851a2fb
  | 6, 25 => 0x10840f8fc158e072640a0502101464042f124b3c428762b8e48c76080e020176a05c8ca9
  | 6, 26 => 0x420e20d012d17c2057464507010760402ec7832f94efb3d0514ecf8985c563853ac81106
  | 6, 27 => 0x3a840ea1726a3db484019d47003320409a8b42129524120a307014299d4ec5653c48a221
  | 6, 28 => 0x8091908381cbd54e3854950aef420bc9f87664851f68c423d020f21143152fb80af9ac8c
  | 6, 29 => 0x3a8517c3859105e4fb3229cae38460ac2014688e0e3072f2a60c0908040f4392bbc5ee8c
  | 6, 30 => 0x828592411c46a32be8085c20a71ebf116d1081343a970a23152765f3c8201008050ae3d
  | 6, 31 => 0x20af828173b0513c5715850705710c1870840b95e0e102084020107928cd61020a9c82be
  | 6, 32 => 0x7bc117c4102c4c76752bc0cbadb7dbf0071b2695c290653231523815c1c71123aa308c17
  | 6, 33 => 0x18854ef233bc882380b8414e7b2fbe8f4be2b85de91a083c919060b842067c2a1742017
  | 6, 34 => 0x6495c28a96c2f87ad15385de4178912870577d42c28533ca3028f52c3c82e107aa9df457
  | 6, 35 => 0x22850cef12b95df4537d85cae577e024a8380b904ec175f15dee6922144288c0a2a420f5
  | 6, 36 => 0x54aa428b2420423a380829c205a5485c70531c10638d12f8e0f4101d8e420102094d0810
  | 6, 37 => 0x1c15c7abe64324ae5d4e0402e530bb6d4e41808f508762b8e0f6b323041b61753904c841
  | 6, 38 => 0x20aa54f1e2091828f12a2109cb22b85e18fb3b85c805736208a63841085f4b208158f264
  | 6, 39 => 0xa040723842040a63e0a4807107080e082382985df24101900d28c0bc323e380815d4e57
  | 6, 40 => 0x1c3e9f6174605df68453910ea055905d42c915af87a398929c2e755485d4e215f3e4a664
  | 6, 41 => 0xa48420646d8acae3b0b90494171d95c70147b904ae8479051522b2bc1952ea2b850bd01
  | 6, 42 => 0x208400afb3a904288c460410857890402054080e23af979324a8462705070a60bbeca62b
  | 6, 43 => 0x3210472b27f4054e148084202757895c128b1c910ecf27d8ec28577f05070410a2a51817
  | 6, 44 => 0x790aca6644605cae10288e028100b85216be460520f2220a7070140bbc94e411c4302ea9
  | 6, 45 => 0xbafa46040827227037c8ec28a95f15d1f012b0f42017503dd4e417db45e217548ad5246
  | 6, 46 => 0x3ba9d4e21229a57c177d2f9f610808e5f68c2b910701d0bbe8ea410bbe420a9864497c10
  | 6, 47 => 0x1c3ec70392290e48f20a041f61789c30c88c593ec20f17929c56035f0e08cfb320147022
  | 6, 48 => 0x5f05cec3881840aca7250e0828c3d94e0efc7b851fc3b208e42edb833d64b0b792c8cf03
  | 6, 49 => 0x23050280353a30a8a74208616fb0b93c285a108e042387399de2109341882c93d8402017
  | 6, 50 => 0x461a5181494b26066481905ea397914c71140a405ef1408230d3060bca02e107da124ea9
  | 6, 51 => 0xb94df6101c8402ede338e4ce140b9edb65353a9e5475230f428146d9d42e411e85caea7
  | 6, 52 => 0x2985c2e410b8e09e140832508f90b9e4f4140b8e118a90a2303a392f9dde441080e02022
  | 6, 53 => 0x80e47053080e0c909539a508381c9f020fc7abe9ee8c2f0e108f20a2a4207c1c3f05638
  | 6, 54 => 0x109d47a39458514ed5860e028b27940c06384585028f2082a42e387d8402ed16c94d0484
  | 6, 55 => 0xbaf8823b2a425da38379dde4f296150705702bc872170bcac207c860410810549ee2906
  | 6, 56 => 0x80cb57c033d990b4105f1d4aea93917c2884083e89b1308230207b7d8acf44110b248ce3
  | 6, 57 => 0xbaa5e4f24601428050815c832e29bc821030b8f8ae4e7d105e82b320e020382b8405614
  | 6, 58 => 0x2085028be3dbc870047d8e0f6171eaf882410a14de441890417c103e4051814420e08217
  | 6, 59 => 0x7895c2e7622a302e1753c1c705f1b05020751c270ee3d29aa5f610208517cd1158408256
  | 6, 60 => 0x1c0e152172310428f780bc97cbe1c040291420978828c858e224176dcbc2e177d974c88c
  | 6, 61 => 0x1e80c7a102b85de28c5f104283879051ee457aa3028035f405e501792f82ef229bc99210
  | 6, 62 => 0x3314e0c142a051f6413bb448c454615cf658988e083015495e0275221042f302bc18b0a9
  | 6, 63 => 0x805dee3d080e602fc54acc70143385d92761c0e470147d841eef1298402017208e1a267
  | 6, 64 => 0x1c1194e6708160ae75463c883092510482be7905df8544e1ed52532ba311877792f8bc76
  | 6, 65 => 0x1c4302ef25385d4ef17295c70758608882170801472382095c82c92999042173b0420257
  | 6, 66 => 0x570495ceebe080e5e417464042e1020c4cd3328305c88573b86deadb
  | 7, 0 => 0x7a85224145f050290783051ef060a05028108605164fc7bb4482381c040ae141c051e441
  | 7, 1 => 0xa05028140a0520cc9539057c767e05224be0a3442857208502e1420a3029014605d7c14
  | 7, 2 => 0xa10482140b8e1f8144604028410a10429132b85224101c2c9f41020be821030a0502e38
  | 7, 3 => 0x1c05020767aaa48214080e02e8408041a2417910482107d050703854bd66614998410857
  | 7, 4 => 0x892f992f90a0e028140841c70101c05c82f1860e164a70b8402e4154840ae41081042e17
  | 7, 5 => 0xa05020102084082c90805c82381c041f733793c882fb1c3c668fb80afa68107d84020a9
  | 7, 6 => 0x7b8520c41790508241898e082fb2090429342084028fb208e206380805028f20b904282b
  | 7, 7 => 0xa04070141c3dc70380a23082f22b840aef10a0e028a90a10428102085082840bbe48214
  | 7, 8 => 0x64bec211220af9f8140a3f1e2fa2b95cae170a23020a9080502e840a050201054c302810
  | 7, 9 => 0x688e0ae142090482140805c28380a1042841832302e38083d55241208e1eafb1c2f82014
  | 7, 10 => 0xa29c21135385c2e1720bd470412085c28170ba3020767e05c82760a1047014689048241
  | 7, 11 => 0x9a3ec2933208e266140a41c20a97b8e1090c3b2c882fa688e028410a0e02e14080e08238
  | 7, 12 => 0x20ccc201480aa482381c05028f2084d20ef28305070107c840828c20c316501083ed4e17
  | 7, 13 => 0x805de4414640e06f91c051f2f20a04083132090470416484020101c0520f03208e1e238
  | 7, 14 => 0x80e020417d2302ef90a1042041080502e417d8e0ec170805caf130a04268417d905e441
  | 7, 15 => 0x17c14080ac82be
  | 8, 0 => 0x412085028410a0502841
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 5 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 278 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 272 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 278 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192)) (range_split (range_split z4_208 z4_224) (range_split z4_240 (range_split z4_256 z4_272)))))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1167 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 1152 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1167 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 (range_split z5_1056 z5_1072))) (range_split (range_split z5_1088 z5_1104) (range_split z5_1120 (range_split z5_1136 z5_1152)))))))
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
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1342 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 1328 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1342 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))) (range_split (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 317 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 317 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_61 : Lower dom_61 roots_61 goal_61 10 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 5, 7)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (18374961769831528575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131947__k11_aux

theorem PEqualNP.Outside.V_meta_131947__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961769831528575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374961769831528575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131947__k11_aux.upper, PEqualNP.Outside.V_meta_131947__k11_aux.lower⟩
