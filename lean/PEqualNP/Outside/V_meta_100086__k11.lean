import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100086__k11_aux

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

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0f0f0ff000000c000000000000000fff0f0f0ff000000c000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8f0f0ff000000c000000000000000fff8f0f0ff000000c000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (44, 108), (46, 62), (46, 110), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (98, 102), (104, 108), (104, 120), (106, 110), (106, 122), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [24, 26, 28, 30, 30, 36, 38, 44, 46, 46, 52, 54, 54, 56, 58, 58, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 96, 98, 104, 104, 106, 106, 112, 112, 114, 114]
def r2sG : List Nat := [88, 90, 92, 62, 94, 100, 102, 108, 62, 110, 116, 62, 118, 120, 62, 122, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 90, 92, 116, 94, 118, 100, 102, 108, 120, 110, 122, 116, 120, 118, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [85959982864484, 85891531826264]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x109cf4d1
  | 5, 0 => 0x1e05537
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000141414141414141414141414141414142aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500aa000000aa000000aa000000aa00000141414140000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | 6, 0, 0 => 0x3d9886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fff8000f3cf1ffcf03f00ff07c3c03f3e39f000000f807c0000031fe0ccb2ca36d6bfffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8a3fffa157f3cf5ffcfa3f5cff47ebc5ff3eb9faa175cfa47d57a28f5fe8ccb2ca76d6bfffffeb6f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (75, 91), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (82, 90), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (97, 101), (98, 102), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [24, 25, 26, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 44, 45, 46, 46, 47, 47, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [88, 89, 90, 91, 92, 93, 62, 94, 63, 95, 100, 101, 102, 103, 108, 109, 62, 110, 63, 111, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 100, 101, 102, 103, 88, 89, 90, 91, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 90, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 101, 102, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0x7fffffffffffffffffffff
def pool6G : List Nat := [117850601576548, 67308335880254, 94687775912792, 51811522599486, 67325515752510, 124482064639091, 65109311641662, 85891531826264, 87123935778916, 59503943178558, 63971044710718, 117884759991411, 95911438866547, 85959999707492, 117850605043300, 118022738303091, 65074851239998, 84925184097880, 51811656685630, 116798133265752, 124482064636019, 51811992229950, 60607749707838, 83821374433112, 94687775909208, 117901939862616]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 8
  | 5 => 249
  | 6 => 1704
  | 7 => 2864
  | 8 => 991
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x80a738d07f324be654fecdb939cc527b301e994920e85e6f0d14a8f0042a5a94
  | 5, 0 => 0x1d3a36291cf29d051c7040d41c6e2dc11befa3531bef82031b6e01e0190fa9c518e09e7018a9f2d01891285717b88c1017ad89c01742a5cb172ccb3817278197164e98b31533698414d86d11149b1e4b14887c1a1464cb9114517cbe1436077e13905c661313019a12cd40ee1077056d0fa54ce70ea5caed0dde8dca0dd54a4d0cb40fd90c60e4f50bd073850b7d2ef10b72732c0b326f210b269ae00b214e040afbac420a3d720809cbcbd609558cb109359df307d66c5807a3c0110755601d05b2667605a935e40510ceb804d86f0004cfd9bf04a5477804915596038308cb03224b57031c68ac02908613022c881b01c94271010fad2f00d1fbfe00d0f816
  | 5, 1 => 0x4817b4f7479bc4d046a80d8045a256034548989944aee3b544ad83ac4414748a43dfaacf4396442942907526421df1bc4087f4983fd798803e636bb43d4a6bd03b80dfbf3b2570803ad5ac4c3aa9fd013a80adae39e031bd391efc5838c07e7e38660daa384214b737fcceb236accd663625814135b54386338fd5c932da40a9324a44f33174f50e315a88fa3156bb1930f5aa552fdc90bc2f8b8de82f86bb0a2f84040b2f5839622e03c3282b4d34e22a9404432a09ef3e297ae05828c61a30288f7c85284a956827d0b82c263b47b325d0ce50256cfcd62528144e24db53c12429dca923f7c63a23eb6c0e2381935022da686e227564b9218fd6871dcda2a8
  | 5, 2 => 0x83510cda8208eb4e816abaeb81149134810a0f068047656e7cd893347c76eccc7c6a3d7b7a03b3c0794d0b2078b9e12c7852f3aa77187d7c76ce926a760f893d75d835427333ac03725bbd18711ced387039350d6f835cf06f6db5f96e702b956e3f9bfb6d2dad956d21c54d6d216da16854a0f767b957076780d5e4675f2668649eb9a9630c18ab62c5fbed629f76e361f1c35c60bd4f0a608bf7216025ad8a5e4ca4095c7a4c635c43714e5b3aaa3d57c4c03956d3058756cb431c565a7b0e55204add5364eb4a51aaaaaa518d20824efead894c69ece04c5bfe284b46219b4b385df34afdff3549b6d42449b186d84947c60d48d08cb248afc4cd4853cd3f
  | 5, 3 => 0xf022a048ef790a3debecaa3ae80a3989e3f0b765dc2650cedb0f975fd88e3bf4d374e936d1adc7ebd1a24547d0e0961dcc689df1cc07c545c89457cec77b10b8c45d28aec29702a5c02cb524bff7129abd1901dabc23eb1db97de328b74dbd3ab5c92d40aec724e7ad22fb90ac6fe84eabd3a3f8aad98238a8bb535aa8a32fa8a64a90a4a3129af9a2bf9151a27e99fea222c7efa1a93afd9df24d8c9ab3405f9a3f7d0699dcf00699be770798a7b44297efe10c9760486e9497b46b90c9f2518fd8377d8db52ea38da21e248cde1896891420df8814775a85f59e1d85cab307858c4fdf
  | 6, 0 => 0x47c4d100453b61d042fc9190425ed970425aabe042536ec041cb5240413ea6d040e8880040dc92803eb20ac03db60e603da5f8103d0530a03c52b4d03ae4eb303703936034a8a3e03220e71031d4bfb02bb5ad202b370fd029db88302936b9702569170023496f0021a79280215a36f020a4ffb01e58f5c01e21a6a01d9d37f01c6b55201c3185f01b2dd8601b1e65201735e180164b52c014f8741014e0163014cdcb40142aefc0135b2a8012cd39a011d86ac0114896b011459450108cdc200de595000c81b9200c36fed00ba61a100b25d06009e090d008e1edd008156a60072688c0056398700453c24003fdc58003597df0025a6db001235130012327c
  | 6, 1 => 0x8b66d1608b32b8708b288a008b24a8308ad5f2308a9e750089d29650863b3ff084934dc08390eba0827447f0809b46308081b6f0804fb350803ef1107f7c05307ea117407dccaf807d822d007d0c1c407b98ee207b1956e07a3c011079a016a0788156a0782753b075a15f80755f599074c855c0748dc05073b29a00721d59807151f7e06fd25fd06f496e506da89ed06abf104069dcb830697ad36067903de066e8a5b066a1f130665a2e0063789e5060e38ae05ee834e05ea9c6f05cab15e05aed41605ac4ebf05832688057c543a0551209a0548e5cc053bf162053b2224052cbaff05221cc90517f8980500c36604fcb60d04d3840004d1722704c1f8bd
  | 6, 2 => 0xce71e470ce315090cdef9430cd901190cd8a8270cd7b27f0cc74f6a0cb997390ca1c6a90c9eb4a40c9bb1870c8c8afb0c7c13100c7b3cff0c52cb8b0c524d760c33b8220c049bc30bc01ba50bad6edb0bad2a6a0b9fa1ac0b8fe4b30b811c140b7535f20b46a6e70b39406f0b2f43620b2234e40b02508c0aefbcca0ad507bf0a74f6a70a5a52d60a4db9bc0a45934d0a4588800a43427b0a3cfd460a3779d80a336b660a31afe70a2f024c0a1981c00a17cc220a0da3f709fe743a09f0d72a09e0b9d509d210e409b4cfcd09a9e0bf09a901a9098e666d09880106096ff5660964748b096255e9096066f9093da9620901d2af08e7d04a08e074db08d60636
  | 6, 3 => 0x11f67ab711f2d6e211e9babc11d69c4711bdec3811a8a2b911a5445e119047ab117d7ccd117be1b21176d6b5116c5fb71169a62f115946a011578d53114d7664112df578111df14b111b822710f3578510ecf44e10e121b810d3858a10c8355c10afc9cf10add7591063bff3105fb5cc103e6e1f10339bd4102f2ae6101d28640ff8cc7a0fe628d70fcad6500fb876110f78576d0f60dfd50f42895c0f3586570f24fdab0f2149610f1a6fca0f1860cc0f126c620ef5cb580edf8b230eda84b20ec930df0ec867210e6934ae0e5767580e1b980e0e129ac60dfdc9e40dc5911a0db140450da4120c0d889a5e0d78eb260d38d4870cfe3da50cfae7540ce9e3d2
  | 6, 4 => 0x173974ec16f8f9a616ccf49f16b3db1016ae878016acae3816931920168a2651165ee3c2165010171648f8ff164177e7163264831620beee161ca47315bf523015ad7cda15a5d3ba159dd53d1590e6de157a9d11156f9e1b1559b7ad155846441534a23a14f493d614f07e8714eae92314e7b28e14e6531a14c4a43214b7b746148edbbb148be4581486977c147ddea51435f04d142d9eb81418170813e3a8da13d5a2bc13d2d9e813cf386b13b59c1513aaf9b8138e625013627f161341ec6d133958aa1327a08a13252f9413087b0412f62ab612c5851212b6efe11290a673128ecc79127bf0b31250de4212347f24123225fb122dd1421224b760121c7c25
  | 6, 5 => 0x1da893cd1d9367211d7f29fc1d7b666a1d17d85e1cdf60c01cc8c01e1cc2418c1cbf7c011cae2fab1c91d1081c6e2dc11c11177e1bfc963c1b78968c1b4a65341b4473701b42b45a1b2ffadf1b2976511b16bdc11afe23691ad2a6b91ac47fd41ac36dff1ac251271ac0133b1ab99d9c1ab8dd0a1aab9cdc1a9458241a7343021a6763141a54f2941a2eec6e1a2a15e519e3636419aa20e119a327f31988446b1938e70e1935f44c192272bb19218dad18fe09c618cbb2fb18a4f2b01898b6e01895381a189485ea187993bf186e5509186a48c61869082d18660f52184f683a17f6bf5a17c26f2e17b8136d17ad89c0179d43371758094f17564a391750914a
  | 6, 6 => 0x2307f39f22ff32f422f0920622e73eac228c48842281a701227c9eb6227a9089227341822240d8192216cea1220fa3fb220114ec21fe232b21f4776621e4b55221dc6a5221d97f0a21c90fe421b7d72221839a15216b54a82161ea992141c19d2113a7ee21081e8d20ff1b3720f33cc020db298220ce13902092aea6208b56212039200b202af72b201c2056201354d6200ec5f81feff4eb1fec3c9d1fc5dd621fbb34e21fb82d731f7eab091f6f7bd91f57f7631f5690ca1f42df1b1f34ac341f2a9ac91f27f1031f27d53e1f14a1701eaf896e1e61b4741e4cdcd91e4192681e2999cc1e1c999b1e16f1201dfe42be1df5f0b61ded351c1dc70ccc1db4c1f1
  | 6, 7 => 0x28bdd32d2868188f2861a910284af4a5282d3c7c282cd7342820592b27f1a93827e51a1c27df0cbe27d0ead327cf305327965436278a89bb274de05627334748272917ae272431d2271d08ee270d9af626fcb7bf26e18cd826c51d5c26bfd08026ba5b1926ac2c2a26a9ae172668b6c4261d6b822615ea6a260edbc025f2f32725e3906a25c98aab259c122525841009256cedb8256ad885255bca9e255a695f2554cb7b250ebf8424d9081424d8077c24ad43fa24a77fc9249b86f92495a00a246259912426802c2411389c240a62d023ef9b3e23d20f7523a1f86a239a575423819350237e8f1523723c78232f8d6f2321f02c231fa8bb2319360f231657a4
  | 6, 8 => 0x2e81aaa12e71df732e6f19e82e6a59ab2e69cbf72e14d65c2dcfa2bb2dca3dd12dc82e312d95faa92d7402e62d6f445b2d4ad32c2d332ccb2d1b1e122ce74f732caabde22ca570202c8ffb792c8d4c6e2c77dfff2c5aabf92c4b6df72c47a1082c0c06952c0753bf2bd108bf2bcd80c82b81fe6c2b7663082b63978d2b628c232b6109312b5d19622b041f822afe22fe2af217332ae68ffa2ac783472abe9e9f2aa27b402a9be54b2a5883052a4a847b2a479c402a3f65d92a34ad6a2a0de9f82a09ef3e29fa73ee29e57cb729e3389a29cf49fa29bb300f29b2a09d299f92eb299366112983cf812972f8c429460245294030be29373c2c29211ad02917edf7
  | 6, 9 => 0x34226513340677f133fef31d33f7fd9033f6bbbe33c587e433867fdc338431903382d4ae337fb3e9337c427633742113336ec9d73334bdae32f4d7cf32f361f032de056a32d8f8f932a66c6832994a4c32836c81324a56f13220654a320e9b5f3203e59e3202cc1b31f16e9331e6dc2431c3226a31bcaba6317f439c31667a2a3165ba9431551e0a314e5e0031238b58311d719d310d185630a8873930a3dbad3073a6ac306129d2305a0514303aecc63037f560302f142f302bd0f72ff423bb2fdaf9732fda68312fbdc0be2fbd43fd2fb0e3eb2faa7fae2f7f58c82f7127be2f654a5b2f5fe4742f3a1b492efbb5c02ee1ebc62ec39efe2e8bacbc2e85bf0b
  | 6, 10 => 0x38de150338ce095238acd9c638a5412838a2b8f0386e5ce63868615838588f6f383c0aeb383a8972382c4e283802d41437fb2b2d37f5fb6e37f4671c37ea9a4a37e1ea7f37dbcef537c6b00637c2b7dc37b419f037aecd1437a5665c37a39d9b379bdcb83794270f378e047f375339643749333f37408519373d8e6f370d0db53701c37136fdd85436f4a83036d46f7436c3d6ca36bd170836a0c49c369e9847369897ea368be2bc3679b0fd366fd6a2366d01ac3651b677363df56535f4109a35de159e35c7345635b3121635a616f135a3c72e354d9404351c3c1b3518d2a334f8229734f3f92c34e169cc34b6d415349bfa433476ca0334487325343f294e
  | 6, 11 => 0x3fe62b543fba22c13fb3ec073f73ee2f3f5de3ca3f54a44e3f483c9d3f2fe04b3f0e321b3ebfade53e9c02fe3e6c79ec3e4643853e344ee33e339a2c3e207d6a3e16932d3e0f3ed03dfe97ab3dd83da93d92b7b63d67ffee3d4b0fe63d1706f33cf17b2d3cbe13b23c91ab493c9006ed3c1ffec23be3069c3bda709f3bcc5ebe3ba57d6c3b96a0e83b7eff4c3b5b2e983b49bbed3b46e0e33b42f5113b3e57ac3b3966eb3b35caa23b1651493b0600a93afaed733ae940973aace9083aa9feda3aa615583aa4eca93a9b0dd43a7b6a573a33b1783a29ea8339cffdea39ba1172399310493991221e398c394d39792a8f3963f93c392a816939255584390bcc29
  | 6, 12 => 0x47114a0d46fb478946f15bf846e552c446e2682446dde79746d9b8fa46cb4c1a46ad7cad462a732b45e947b445e76e6b4583a2c1452e3c18450c88fc44b7f95d4487da05445d76cc445c918a444745bb43fd985d43bfce9f438a47324379d71b43531c7d432a56a0431f9ec04308a04542cdc83742cc4d8d42bda79f42bca44b4283636c4268dc254243a671421e8e5442173b8b4212c98d42066b3e41d95d4041d5472041d1a1af4196a3d9419673b341635879415b078141407a2a413383bf411a644b4112677141031ea040cad6b140b7b24d40a34ca64080ca73406b1781404eddfe401e1e1f401d5ec240186f64400e07e3400170b13fffc2ae3fec048d
  | 6, 13 => 0x4e4b293b4e303c224e05ba244dfc75294ded3da04db272544d8fe2224d87c4204d81ba744d6938b54d4c8d534d3256a64cfb8da14ce904d24ce4b4174cc0b5164cbb4aaa4c861e9f4c615ffc4c1573b74c00e1904bf38a434bf237fd4bee2a694bebab5b4b90a4104b71dfa84b6d7ad84b5c11d94b32ab0e4b179d7c4aefb83d4ac6a4414abc29ab4a9686104a825cb64a722e714a713f384a219f004a1895214a11cd2849ca3ab3498b3d84497e381049518e464934b19b4914348449106f1148ca65e048c960cd48c4ff6148c1291f487d011348714e22486a99c348415a9c4829e16c47fcae5a47e6d68747da46a347d7b9f447bf107e47bdd9e4478b0a27
  | 6, 14 => 0x5610e89455f7757a55f048eb55a41e6f5597e4b15568fcd25522d48a551a5654550699d254fff91354e4eb8f54bdf45d54b681f354b604905497be99547ebf1f54714ecb546736fc544241375439c86f540de4b754005e5a53f0a15a53cd695c53c0fad2538d4089535224da52eb812a52e854d052d0fd3052cc3cf652827d945248294d522f309252109a1b51f14afc51eea7a551e5210151e1987551d1490751c09b035191480d516a3d75515e4e8c51386609510dca4550ddfe5250d3130650c0888d5099a16e506d99ff500e2dab5009dc004ffc4bd14ff1e20b4fc10e204f9bfc504f3580304f1e886e4ed388a14ec728a54e99625d4e571a5c4e52724d
  | 6, 15 => 0x5d41966f5d3febd55d1ed61c5cf82f0f5c93bafc5c2e1e3b5c0f40095c0bf89d5bde2b9a5babff2e5b7a8b165b0be0ed5af68b665abb9baf5a9681485a8a387b5a6bf88c59fd52b559f50ef459f3575b59c4432b59b5d70059ad4014599ba1d6598ee60f597a18b7597920c05978b6d3596a4c8a5960bc74594311d4591270ca58cdb8df58b7c55858b4d30958a6362758a00a39588b54035883b1a35861831f5845787a58345c9058287ed357f2a97457d864a757ae0bc6579a9c4c57937d60576474c7575a9cd9573c39db572ef3c7572e694d5724d38657141ab5570f873656f6aaae56ebc3fd56e8056d56e0b68756bd67515665224a5663a78d565053d3
  | 6, 16 => 0x66e57bd366c3d65466bfc71766bb7df366530e4665dbb60565c0bd2a64f030cc64e3042b64cfb342649ec9126489d10e64731598645b7488643f2b2e640de01163ca26cc63c23867630c18ab62f9acdb62dcea5f62d76c3362b90d2b6266a42562534b7f621cfa94620ae0bd61efff0161b499966190c419618e4d9d61221fdc60cc931c60b3568860a1d3146053b19d604c13966047f7d0602c540d5fdb62ab5f92007c5f915c705f82911b5f476c845f40440d5f39c23b5f34c6a55f34755f5f2ca08e5f2baaa85eabe65b5e83809f5e82eb695e1731185e1412015e0cd01e5df33d7b5dbe5cb95da819af5d8c6fa05d790ffb5d6039695d53f8015d43f85b
  | 6, 17 => 0x6db484236daebf836d822f066d7e0e756d6cc4186d4c61f16d35d3196d24db0c6d167fbf6ce433bb6cd803356cb2075a6ca27dc36c8893e66c7f68416c47bdcb6c47b4eb6c46b91f6c2a9f886bf9b7fc6bf4564f6bb3448c6b9f54cd6b2c35e86b108cb56afbbeb76aebf5e66ae96d6d6ac07fed6a9fbd8f6a6f05f76a306d836a2ed4e76a01ee9269efa3fe69ed442969c10fb569a7b6d1699580a769628008695f5d54694d53b9693afcd7692a159e68f7c99a68e9b4b868dd4b4b68c8fd6d6898e158686238d76845f09a6817474b67fad54467e8f7d567daf66267dad42b67d53a0b67b9570767b3f5ca677a9306676edef5674c864167318ab1670eb9bb
  | 6, 18 => 0x764f7266761770f275e2df4975a812e77578bc9c756ad709753e4d3e753c66797526b2bf7521280874fe7da874fc5d4b74fc26f274d8afe674a4f2237469c730744c4a80744938a8741a191f73ce317d73cc117c739b446c734826ce7318e02a72dde0fc72d980a872c38ca872bf25f17279a22c7274fcb5726cf0fe722fbcab720c7aac7205c378720216f771ec04df71ba493171b9c740719bc2c271390a9b70ed799f70aa29c670a70bee70a5c708706e2e007067e7c9702c0f577023c3397009635a7002a95e6ff797ce6fd6c7006f9118e16f679d226f121ff56f0cd3196e97317b6e5bde596e2507f36e2439666df4980b6decd1786dbe00926db8cfe1
  | 6, 19 => 0x7d8561c17d4621b07d44675f7d42ef567d402e207d2112827d12215b7cee38877ce580d57cbf41307c965f5b7c826c737c81b4da7c7c00887c6a3d7b7c495b1b7c3fe4e77c347a397c2b97f37c25f0887bdfbe127bc3a9e47bad63887ba544237b8d11317b811dd87b7494f67b60eee57b3473677b2aa31c7b12566a7aee6e397acf62367ab5cbe67a50804f7a3be3f479f22cdb79cd74b179cac38c79c17a0879ab79a5799b9cfb79622eb379092370790510b278f0d45378e1058f789afcba78774a4c786ef1a8784ea796784495017834e77677c16ac677b9337277b04f7f777051117768f9a1774f1a72772cdd2576f7d5c676e0827276bf3d9576737ed1
  | 6, 20 => 0x8943f41889106177890e09fe88c28bc68868a9ab8862de5888463f158812c7b0877376668763064f875febc387576aa7871318c8870571c0867aa2d9866c5eaa8666e3e1865e3c67862fe6648625db0d85cc5995854c0b77853bfdba85380cea85331189850b4e9e84edcd7484a4ab7a8458aa20840f832e83f430af83be50c9839d01ca836b2d9e8344ba6b833fe8aa82e6714a81c2949881b3ad5e8174667181558c94811460e080e8eea880d06a7f80c5e76e80b2b5f180ab34d980a677e780428fa9800b7c407fdb07187fc6f6717fc62ed57fb287467f8cf9197f6d8e597f5e14107f3341337f1601b17edeec3a7e7e89477e4367aa7e2d8f537dbc8b99
  | 6, 21 => 0x9443154094238c6494148a1393e694f293ce00cd93c7f68993b448ee936a6f3e933ae3e992c79ce4922df47892022ef091bf6713918381679130a65590f5063290a479de90952a70908b054c907e80cf90021b958fd5198d8fc5e77f8fba904b8fb3ba7e8fae23048f9e412c8f5c8ff28f1c8be78f11dd5b8eb8b1a48eb057a18e8ee4388e8e8a358e381ba08df8055c8df7492f8dd838358db5e89c8db587508d93eb878d643be68d2323798d1fbab98cf6f2258cdb9e198ccd730f8c9852738c0236ae8b8ddcd78b72df238b51ee1f8b27de318ae3a7da8ab1a1bd8aa71fe78a8d2dfa8a4bbf028a2d2f768a00298789ce254689b920ea89a6fdf48962e895
  | 6, 22 => 0xa1e95c79a1c1f898a1b7bf6ea1951a42a19111bca15ff497a1373b57a12a092aa119107ba105f35aa0f495aaa08f3b86a0477c52a016b0019fc986f29fc974ba9fb18f199fa72c189f9026549ef22c209e9c01ac9e8744989e42e8a79db50de59d32eb259c7e88889c796d9e9c62e12c9b689c559b46755b9b1930ec9b16e7fe9b119e5d9ac2ff709aacd66b9a2a3bf69972ca5f9944e6be993f64f6991d864a98e2966898b91e2998a36eb0985dfd7498202444980854f397ba6aee97ac487c97a96b8496b75db496aacc7996930302966fbb0e966c40029626ccc995f0ea9795ae41dc957b233d956c314c955b36a59536e06b94a1939c946ec9809464c08e
  | 6, 23 => 0xb12e0fc5b03d9941b01c7196afbde03aafa18480af918876aeb0c5f5aea8a4faae49ca49ae48bf2aae3fb19aadc99da3adc85319adb1f6ffad24a444ad1398d2aced3afaacc12421aca7f892ac9aa688ac79994bac66429babf481a9abd9196dab3fe68bab1c3bfdaad98238aa924d59aa879e59a979e408a91843e8a8f9dddaa8df8915a8c8321aa822e22ea8169d9fa7fe8cb0a7c84907a7b41af6a781c93ea76bb016a7659d22a6f79ebea6e54136a6c48534a692d3eda60c9b34a5bbb6eea5af0ee7a5ab598aa579f34da517a725a5001ff4a4dfc39aa4282f4ca4068a6fa3fb17f3a3e46ebaa3da7d74a3cdafa7a3164ecca2e8be93a288b7fba2760a9b
  | 6, 24 => 0xbf557c39bf2e0c2ebf191d62bf1488d8bf00a3b5bee3bc1cbeae03e3be9419c7be658c82bdd80484bd58f4f8bd1f2cddbc8bc069bc46b902bc453a78bbdce0babb9645dabb7b8236bb4f0bf6bb445f94bad3bc47ba6790fdba1a5619b9f6d157b97de328b9666146b96108cfb9450f5eb8e1d069b8853f15b8733095b85cbb1ab7ebf30cb7c8712ab7bdabbab7aef793b76c9b45b75b7e8bb6f7ec62b6b6cf90b6a23432b65c877db598bfbdb4778294b46847afb4418bd9b4394f22b4062645b402af8fb3931f14b38b3054b3694a77b315db80b2e1de90b2dabd56b2c5252eb2536edab1fac98bb1eddfeeb1c02771b16e40ecb165cbe1b155eaeab14341cf
  | 6, 25 => 0xd5f26784d4c30969d39f26fcd357a640d323245bd31914f2d3043c17d2869ae4d2868156d2365afdcfd33c38cfa2f989ce7ff206ce6a2ac0ce403198cd48434ecd00c5fecc36af7dcb3b1177cb191457cab14746ca5190c1ca291862ca177b52c9aad6a3c9a5d449c9a55bdac983edb1c96f807ec95a43b8c93cc506c87d169ec7761931c753d97cc7179185c67a91ecc61e76a0c5e941e5c5a1fce2c56f5e24c555036cc4e00fabc4c6cb5ec4c5b7f2c4496a15c397ccb7c3585d57c35850e2c349f439c30401abc24d887ac24a1651c23c05efc1e1d0b0c1d93089c1bd0140c139ab93c11528c3c0ce92dbc07919eec067cfb8c05ec6b9c02929b3c001035d
  | 6, 26 => 0xf74b0d6af3e2f5eef3988693f262c244f09d7c7ef04c0f3def4257f3ee7bdf61ee67d3e4ed706af9eb597f4aeb35b8f4ead0ebb7ea091f01e8c6666fe86216e0e839ab62e508611de4f6f84fe4c261bfe496c874e455ed0ee34217c4e2f1973be0cbead7e06e57e1e06711b4e04d03bfdf58a7b5de36cf32dca6c8fddba8d2d7db91cb14db6ec025db4db37adae8244edadcddb9dacd0affd84b7e77d63d5dcf
  | 7, 0 => 0x36f2d99036ac1880357ab1f03505b4c034829b8031d5df9031ccbe50313334203089285030285c302ff5ee202fecccd02f837d302f6ee5302dd727602d6b59702cd2a1102c7129702c3ed5002c3a51a02b1b4e602af43b602a8b174028fbc280285c8da028072e9026d5df4025be6850241f1b2021931bd0209e45301ff728b01dd0ad401db182601d9bbc601cb171101c1d4af01c0a2e701b36e5001adefc0014e0163014b17eb0145ee08012e8425012bbe9a0108cdc200fd4d7500e3454100d8554d00d8376400d3eb2400bd337000b4ce0c00b2724200b040de00a618750099c77000957acb008cadbf008156a60078e0bf005fcfe300296a2e00086ca6
  | 7, 1 => 0x67fba65067b72fa06702c4b066eeb89065e6867062261d5061c45b5061b55f7060df97305fb3df205f64e7405eac9b805e8b3f905d5d5b505b0d54a05adbcb60593684105809f57056a17320562d82e055d923e05566afd054d9146053fd13905356f3f0534e27e0531292b052e909a052a474c051aafb50508f76c04e6f83804e05b2604dec94f04d30b6e04d04f7504c8ed3704b784ae04a7d7bc04a619a8049def2604952179048b09aa047e33be046c56c7045ad592044cb4b00448e2bc043c606d042cac6f041491590402e11603d8d98203d1490503ccfee403b6601303ab2eb503a63c32039d8bc8039ca40c038363a4037b89870378c966037872b2
  | 7, 2 => 0x908571508ff991c08ff05a508f56b6408f2a5d908ec0ac908d7ea3a08d2564308c240fe08b8619108b6721c08b4f0a308b20ca8089a90f10891d3ec085d631f0858b50d085741900854b334084e437e082364b4080ed28008087e550802870e07fc3f3507f99ff407f001d107dca6b807ce088007c502a807c39a7007b3f6a5079798d60792a65307847ea507783f8507778738076ca8b507689f95075ae3630752c675074ec019073ebfe6072f7f9a0728576d070c7cda0706b2c407053bda07019c0706f3af7a06eb86ba06e6a5af06e1b52406da9beb06d3b6a906cb4f9006be0edb06af3e7e06a7373d06a58873069ee059069eaa1506931115068b2225
  | 7, 3 => 0xbb3ce1c0bb1a2c40bb16cc90ba052fb0b9faaee0b802fe30b7535f20b6f40850b69124a0b4e86960b4d23150b37ca880b36d09d0b1def470b1de2630b1cf3e20b0bcbd80b0786ce0ad5a8130ad2e2880ac65b250a9c659f0a91bd830a8910280a8682730a7fa2dc0a6e173a0a61ec200a5a52d60a5779500a503fce0a4627ff0a43a2c80a439f390a43427b0a40403c0a3ba75e0a35e04f0a16b86a0a15f3e70a106d0709f56c9e09f4a63c09e8b8d709e815d909abf82b09a901a90998f671098f4acd098bc15f098867910986335a0983d0930980b3f90975d7d209717e6809687eea0955fa560947231309380fd4092ba0000929abb70918becb090bc326
  | 7, 4 => 0xfc78a690fc744db0fc028090fbcc5970fa5401f0f72007b0f5d2be60f00e8f20efe9d130ef32bf10ef195710eea8c280eda3acc0eb4685e0ea94ab10e9bbe830e5087eb0e470e660e41ea2f0e39746e0e2613790e150fb00debac260dea464d0dcbec5d0dc3bf030d8acb3d0d757c760d69f8b30d6683470d65691d0d54f9060d54e90b0d4eb07c0d4d055b0d3044cc0d2a74c50d1f9b0c0d1c85c60cff68d80cfc52f40cd582ae0cd3c1610cd142340ca660d80c965ca70c7697f70c52c6710c51f0e90c4aed7e0c49e7480c451f2e0c3c827c0c3bfefa0c3670f10c33e2950c2c7cb70c1cff9d0c19d8830c18ba750c0222b40beef12f0be626c50bc28165
  | 7, 5 => 0x1380f38d137d159a1354b8f513525e141335302c1330ee4613252f94132087721313846d130fd46b130dea1f12d1ff7e12a2ce6a1295148f1250e7ee124f981e12468c3812373fbc1234443f122b430412267b1d122445001217d218120d0f3e11ed677b11ec4a0911b5688e11af082f11a581a211a0ce07119b4df51198e55d119491301190e5261184775f1171bb40115dfbf9115b7150115946a011542c771129b4bb1116dee6110ce5761104bc0410ffd79210fa400110e7060f10c2f50510b7f35f10ac30dd1090d49310820ec2107bd7e2106e8c781067e67b10666bbe10609285105b5a6710516370103489f20ffb2b260fec53740fcbe2810fcad650
  | 7, 6 => 0x16c0768316aed34e16ac241d16a70093169dd27e16966c951690cf7916658c1a166030cc165ad6cc165248d9163d2d17163044fe162304d0161db57d160187df15ff762c15fa42c915ef054815e7beba15e1007b15decb0815cdc5e315bcb09215b1abb6158ea45c1584b8b31581e159157da31b157d4f47156c1f6315398ceb152fb4ee152e3375151fd902150d896314f94f9714e9bf2214e1ea7814d1eced14a2713214994579146ac20b145506421451c2091443a933143cdd42140a07a413fdc17713f7d32513f1825713ecef1313e3a8da13df42de13db80c413d5a2bc13cca60e13bf10a513b89b3113b59c1513a9910b13a92fb8139202bd13870ab2
  | 7, 7 => 0x1a62c6ea1a565cc81a44a1e41a42a17d19f6988819f13e8319e3636419dea58d19db075d19b0ee6719a4fbc219a3b79719a3723619a027c1199cc2f1197d745f195e111b19564e12193520121931313f192272bb191fe157190d62d619011df918e4ea4e18c96e77188ddd57188bb062188644d01874ded018660f52183977af183776f3183573b7182d10ee1827dd85182592c0181c0ca31815c0da1806591117f82e6017f3691517dcf0d817d0b1b817c0edac17bf34b417b81d9317b8136d179f56e0177d0d36176dceee175f864b175e0d31175808f0173e0bcc1727e3de1720c06617115e691707ea2216f4d72516db87d516d9da4616d19f1c16c52c0a
  | 7, 8 => 0x1dcdaff31da94dd21d8628481d821bb21d6063d91d48f2521d2513cb1d2110ea1d1043301cfffb461cfbd5e31cf51ab41cdfae901cd9d5571cd19f961cbc460c1cadccc41cabaefd1ca890f01c8e841f1c7cdbcc1c71e4881c655f9f1c3ecf361c3486a31c27c3031c1fbec51c1b4f211c135e181c0f84c21c0c404f1bf684ce1bf5e1041be51b771be0f1111bd8fca61bd7173a1bd3ee0c1bcad3701bbca6341bb75dc71bad57cd1ba487b41b93884a1b8fcbbb1b77b3c31b4580a61b411cdc1b112b631aefe2661ae869901ae187861ad32a771ad303bf1acadce91ac69b8f1abab8251a8ed1bd1a8af6b41a82b8fc1a7d1fc81a7a907b1a7a4d401a74c359
  | 7, 9 => 0x21a9affa2192358f2182218f216f511921665c9f21352512212b6303211c5a1e20fa014820f2b3e120ec656720e38a6120d44a1520cd6dc520cd21e820c57e8d20bf63c920beddf120b904b820ae554020a3fdbf2096ee9d2095c48220917237208e2214208cfc252086e9f02085600720843979205bea2e20452ef720404435203127332014f6c6200b1fe4200418631ffdbfd21ff036351fd811c61fcb55db1fb1783f1f97bb241f8a97fe1f5c86281f546afd1f303c131f28eb591f0ebbb21ed15e401ec9a6f71e99ebb21e8e49031e8a14b01e51f3791e4c00cf1e4bb9171e26eaf61e22fe391e16f1201e1458bc1e0a49531df8bd821df150721de6f799
  | 7, 10 => 0x249ed592248f15d7247238692471ca28246cacb8245979bf24510b1c24319918241e76af241397e424115f1d23f4142323ee227823e0a01d23dea53123dab2aa23daaaca23d7913623d66c0123d20f7523ca3ab323c3d3e623b7fcdb23ac289023a126b0238fa2e9238c1e28237f6d08237c27332356b2fa235017ea2333e8cc231f235d231e03d8231151c2230438a222ee679722e2f89f22e00f7c22de9fba22bcc22e22b6f43822b3a1fa22861e72227eed50227c5c63227764612271615e226f8be6226e5fe4225358f3224f0a2c22485010224177ba222e29c8222d056d221de1df2203a0be21fd997521fc0c0b21f97daf21d7fe3c21b2cd3a21af3d44
  | 7, 11 => 0x27b7cc6d27b71d74279ef905279ce962279a9358278b7ca527893e31277d11c1277b6c3e276411332763609f275e42542757fe68274785bf274327e327006b9226fc55d826c432ac26c083d626bde4b626aad17526a541f426a0a84a268e3f46267a268c267858ab26668a4326653d7e265d7657264359e6263ee7db263606932616ccf4260edbc02608a2b82604191425fe02b425fbf88525fb628a25f71a8025d0e70c25ca672f25c8bcd825c807b925b728c2259602d1258e4f99257f3708256155802551c1ca254d36b02546f25f253a3e04252c5761251ff9a0250a137524fe82e824e08d7224dc2bde24d8077c24c6e28524b2ba8124a7ac5a24a7126b
  | 7, 12 => 0x2adb17f52ac92e7d2abb391d2aafe87f2aacedf72a994cca2a97ccdf2a974a332a8b64882a838c252a80bb2d2a6230c02a5c92ff2a5288482a2b1e112a23f4e02a20d2b82a1bc4292a17e7e32a0de9f829ffda8d29e3487529d98b3129d8b8d129ada22229aa786a2992d30e29689b07294ccd72293ffe74293cc1c1293a71f92931c02929118cb729059b4d290193c529018c1128e7344628d8faf328ccdb7c28c9e06028c747de28b5ac2028b34ca628a985ec28a5e6ce2899f5ac289969d02894550428727a44285ea28a284d8d95284616bb283e1289282aaa3b2823bbeb2822d25f28115a8227f0a73527ef95a927e6ad5c27e4ecb627e3632927c49a3a
  | 7, 13 => 0x2da60dad2da28bf22d993d4d2d964cd22d920e5c2d8fbe502d8fa4172d6d37de2d6bd8602d6574822d62ead42d57fae02d5390b72d458a992d4018832d3c4e342d36a8552d367dbc2d2583f22d0bae422d0125432cdd6e902cc7021e2cc6e9a02cb24ee02c9654fe2c8aa4522c7c665d2c76e7bc2c6000622c4f87552c46766c2c3280dc2c2442da2c0bc31d2c0395712bf4f2472beec9102be83dee2bdcf09b2bd5c8612bbf38c12bbc8b712bb265cd2bb254ba2ba56a5f2ba14e5f2b9e37bc2b895bc02b6ded562b6be6042b6264c42b57f9062b4fb9e82b4a4e572b45d55d2b3fba992b2ee6b12b2e3cc42aff62512ae907422ae68ffa2ae324b12adbf1c2
  | 7, 14 => 0x30ea050630d78cf930d324b630cdbf4d30cc821c30c1874830b1fb2c309f5c533084f21b307643023056d5993052aa5d304c1ebc3043c9653037f1333029bc5c301a352330166e86300cc5472ffe65202ffdb8462ff423bb2fe11d9c2fda68312fbfc64c2fa77c282fa440a72f9746aa2f97392e2f8cd8d72f890e292f822b562f81e7802f7bea182f4f3ae72f497c342f40f00d2f3496002f2ce4cc2f0f61bb2f01caf22efde7d02efc0c8a2ee22eff2edb74172ed47f692ec39efe2eb0408d2ea2529b2e99ee532e86ca192e5b0b2a2e44bd4a2e376a9e2e30869a2e2d98992e2c100c2e1b004c2e17c79a2df7d7e62dcef4e22dcabd7e2dca6ca42dc2dfc4
  | 7, 15 => 0x3511e8b535001e8d34fd8f9434f8f66034ee810e34d99d8934d6e72334d458c734cc2cbc348bc674347febe2347ab70e343f147e343e582e3424fe3e341697003416267d341521d833f4f10c33b070ed33af252d33ad0e6933a88a1d33a7fd0033a2557d33a0c5fd339a8ba233867fdc336bcf1033534b413350d0d333488212332092d7331534613313e5fc32efd1de32ead7df32d8423c32bdc41632b82aad32988ce5328181fc327dfa05327d376f326a6037326242f3323d58473233e70f322bb6ad3224facd320b3f6d31fa58a831e7888831d5f72f31c4d86431bcaba63181203131667a2a313f2de73127fb4a30fdd95130fdb59830f8a76830f6cd0c
  | 7, 16 => 0x3878e26b386e351938620156386169bc3844886a3843d3143832967a382d9bbf38236be838153caa380140bd37f5fb6e37ed4d1737e6fc0437e6f4193786d8fd377d3bda376dc589373c43c53734ec33372af2c337235dc337207257370cfcf836fdd85436f73e8c36eae53a36d70d0736c96b7d36c2c61036bab2ed36b8760236b585e236b1bf2b36ae235836a54b32369a158a3684790b367e9fd2367e3a47366f70bd366d01ac365fa820365aa9d43652973f364a85543642a91836231559362166ce361b784d36156009360e644d35d9d3b035c66e1535bc405d358fd5623582d5673547af68354326c4354007b0352c5bc1352a871635223f66351b76b4
  | 7, 17 => 0x3c26095c3c1464d73c01a6cb3be97a793bdd40a63bdc04213bc964ca3bc6ce883bb1c68d3b8dcaae3b8ab2743b762e993b59e4a73b56b80b3b49bbed3b3bf7503b1979d33b175ce43af8c42b3ae77a163ab696913aa6996f3aa4eca93a7ddcbe3a7944eb3a73dc373a6dfa2b3a6769953a46a4433a3fb75d3a3f04ee3a36cbd73a292a323a15bdcf3a12801f3a0ea2003a09f12339fd135939d4aad939c4b5a939c3ebeb39c157c739a231d3399d3ed8398c394d398866643976a0a93971f254395d73d2395642ba39529d45393eacb73927368d390fc926390e57c4390a1faa3901eade390150a338f7877538e602e438cfb0da38b37c9b388af8173881e664
  | 7, 18 => 0x4084be1e4080d437407d670a40741277406732c94062af31404f3bbe40383abf401d5ec2401969124019330d400170b13fffc2ae3fd7371e3fcc8e133fa462ac3f7ec39d3f66c5853f66c3a93f5a453a3f565a033f4384b93f3f760b3f3928bc3f1d89ce3f1870c53f0028873ed3e4373ec2225c3eb17d2b3ea76fab3e9e3d9f3e87621b3e70278a3e6e63313e6738a93e5784fc3e47ef593e43a00d3e06d4c33e02b9c43dbcd7213dab0aa53da1925e3d7faf893d67ffee3d6446dd3d53f6a53d536e2e3d45f12b3d459d153d42acdb3d30a39d3d0b30453cf239d73ccbed2f3cabcc2d3c763adf3c5d4d5b3c57cc1b3c4d647a3c338dad3c2cc8ec3c2b97fe
  | 7, 19 => 0x45117b4044fc48b044c5664a44b8afa144b6707344acb68144a9e41844a77520449e76da4482dbe7446036eb445677d7443ebf0244376a15442e6dcc442856a0441b4f5a43c3903843c02be143b758b843865724437dd1d5434e2aa44345535f43442cca431a0059430dda224308a04542fea59e42eea78f42e9274042e5da05429820a9428bfec1428aa71b4286ca784283636c427d6d00425cbab842482ee8421e8e54421a610e42158be14214259341e127b141dca50e41c2214a41ba6c9041af5a8141add90841a3b493416478b34160afa8413e9ec7412de94d410fde8f410f2c4e40fa01ea40f80d6b40d2088b40cfa0e040bf425e40bc82d5409b8bc2
  | 7, 20 => 0x4969bd2049640b98495d7fa149597aea494dc8ea494aa0a1494a500e49489e2a492d7257491f501848eba98648ea558748e27d6448d1af4748be5a6148a6f8554891a869485aadf0484b38dc48471d164842a79c483e998a483386db481ce8154819dac647d0da8747690df247670017474f6aeb4740aba6472c79c247227eea471f10cd470492d146ec3db946d50fe246ccef2a46c0e4b84699e12446510cc946343317462622b5461875a5460260f14601871a45f9c48845eb763a45d8cf7445d8022045cf858c45cebaee45be6a7d45b5c21a459003fa4581bb1645805f4b4575c7ca45744023455f45b645570b5645553f88454df6fc454c2420452fd3f8
  | 7, 21 => 0x4cafc42b4ca055284c9e3ebe4c999c884c83a5fa4c6c56834c5cf5284c4da15a4c44d5cc4c37c6724c33e35d4c311dd24c16ca034bdc2bbb4bd677dc4bd606374bd466e34bc22b444bbd63774bbd02394bb611254b96cca04b74e1084b71dfa84b65898a4b56c73b4b4f885c4b4d3a7b4b4b224f4b49022a4b41df5b4b3ab72e4b1be2924b16c5504b0f9b704b0b215c4b01ae4b4af7ca634adab48d4ad662074ad4bf8d4ac5b9a74ac1297b4abd17144ab5ff314a8dc97d4a8523904a7aa9714a77870c4a6df7934a202d1d4a1511f04a122ea24a08936649ff594849e1d71549d14abc49c2e74149bd547c49a2a2694982a83a497b7dc24974c047496e2537
  | 7, 22 => 0x519388af517d032a517586c75165e34b51390d62513260145123498051187d61510595cf50ba1ff55091884c508cb812508aa8df50833f63507963dd506dc031503ee0055020cc43501468924ff6c5804ff417044fdce9894fdc9dd44fd24aa64f9b58fd4f9ad1f84f8217a04f73a01a4f5f5cd54f5a36684f4a9ac84f3dc68f4f2eb7bd4f0792e54f071e7b4ee6b9a24ebfaadc4e6f646e4e6ece624e53b6504e52724d4e2d781e4e2650954deac8fa4dd8066a4dd4226b4dd2f6ac4db3d8414da4a55e4d9dd3c94d9b1f0e4d8ff10f4d849ff84d599d444d568f574d4c8d534d2bcbe84d005ddb4cdeec904cd089404cca61154cbfb1264cbf4ce24cb0d6d9
  | 7, 23 => 0x5609d509560077d455eca32755cf124055be50ef55a56d0755a41e6f556ef3b35566d9d955662b08555b6abc554b87375506e3675504e7825503964854ff352254f180ab54e28a3654c5c3a154b9a3ca54a85da1549c90a6549851f05497707f549072755476faa3546736fc5462dc16545d04a75442c475542f61db5422d80d541639a45410e65d53fe502253db85ac53da855c53d69f4a53ba1c8253b74a9a539ee27653877f18537e628e533d8a49532dee84532037405302960f52f635d452f5349d52f107c852e854d052bef0ce52bede4352b0354c529eb812529265b7527949cb52747b55525f0f315258715f5222e87551f3d5ae51e964c251a4352d
  | 7, 24 => 0x5a7412d45a6aa0d55a659f515a5d21cb5a3f1ea55a38e5075a25d2055a0cd1305a0910cb5a04736659fde2ca59df749a59d3124059cbb91359b0721d59a7643759936b9e5991bd9f5991b0c85984db225973576b5971588e59489bb9593190ac5922bc1f58ecde9d58ad262f588f44ed5889655a585f5bb95843081a5833e8685829d0e15821f3d6580bbd9557903a0257896fd05785f1eb57836091577cac46572ffa50572a366257070c4f570331b856ebc3fd56cf2e8f56c6985856c449e256be6d8f56b52cfd56b5173b56b3e7e056b38935569d4a9c56996fef567d76b8567191125670b7aa5670a31956522feb56515fdf5644c5d0562077c356156b0c
  | 7, 25 => 0x5dbe5cb95da43b845da366f15d8b50955d85382e5d81b6995d78e3785d414e7f5d378f395d2eed115d2251fb5d2039a05cf146355cdf973d5cdb3aea5cd8755f5cc5affb5cc574705cbea7345ca815a85c9683485c8b7c2c5c8581a55c7888225c74f67a5c6f7e7f5c6f44e05c6f06355c5f392f5c4423e25c37febe5c2e1e3b5c16ec3d5bf3cfaa5bf34b495beec3b25bea40a25be9bf4c5bc4bcc95bc1c96e5bbbe13e5bb265c85bac8a5f5ba40c035b8e76315b72c7095b6d81d35b5bdba75b56835f5b50d13e5b4549cd5b37ca5e5b2f385c5b0f29b15b0e71645af582115ae63bb05ad4c3805aabb59f5a9e3d925a9ace705a91ffb75a8a387b5a85d80d
  | 7, 26 => 0x6236c44d621c3cdc620adbb961fab13061f799d661f330ba61f1b53461e7721761dffa8f61d6d06561c4ca0961c4648d61b556076176ff9361534d4361109d0b610e0eaf6107235260fb732f60cc931c60c7496560927ba86090e5c3608f099e60876a4b607552796066503d60601bda604d690f6026668c5ff72cc25fe8db155fe1b2e85fd8f5d75fd6aac35fbf91bb5fb177df5f7be7da5f722f0b5f508c135f4ccf1d5f37d0405f0410315f02e4255ef28c9d5ec9c80b5ec6fa7f5ec12da15ea905645e83809f5e7eeda35e7a70745e5e39bd5e21f32a5e2052c05e168d085e0842b65e0501665dfeae4f5de5ef405ddd122b5dd98a345dc8ebe65dbf7c61
  | 7, 27 => 0x6714e3fa67024bdf66fc8cd366efff2b66e9484066dbb40166b7a4c0669ef612669225b266882cc066880327667c5d7c665c371366545b96663ed40c6620dbfc6602c52a66028f3c65da0a8765c90ccd65bad45c65b1479c65a3f96a65a0717365961224658549d7657fefb36565243c655ad617653b971b6534f21a64f452d764eddaac64e9940364e7d4c564e74fd264e4a61b64e1c78564cfb05664c9de6564c8f1916489d10e64271bc16412c20e640b0b216401096263e67dd563d279b563a8c23d637f1e3c63794d0763549fbc632f3cb5632d3374630a18df62feb19d62f5311d62f358f962e8ab4962c5b000629bc29f629bae85627c9cab627a8019
  | 7, 28 => 0x6bfb4b7e6bf1c49f6bd4e7c86bcc5de36bc734426b9f19b56b9d1a836b7f01cc6b6e44a46b5e07266b4f0bcc6b47c2456b34f9f16b12ba756af5956d6af397156adf05166add70fe6ac05b686ab70fe66aab08bc6a9942516a8d8bfc6a5d6d8d6a5b11cf6a40c5b76a34a4c469fc764669fb154c69f047d169ebfba369da8a6469c10fb56989a0f6697ec2f16971b3f8694e584d6947c9956937a9b769352f2a692a159e68f996fa68ca457668c8a28a68c1164a6810f87c6808ce9368055a7e67f6d03567ed2e8267c25a2a67be211367ba188f67b0b06267ae4f0f679f640c679e922067938b9067886c836782860067719d0567626fc1675bbe4b67429e44
  | 7, 29 => 0x72395a8872378e61722e46e57212f919720bcf6a71f9328571ab680f715801f071390a9b70ff6b9a70ec57cc70e66c6970dfdc7e70d4c4cb70ce1c1070b1481870abd6ca708c04e070833a4e7075e59c70509656703e3a6a703d20ac7014f6926fc74e8e6f9e785b6f61bd9c6f14064c6f0d31046edb41df6ed607c66ed18d1b6ec677196ea37a076ea2cc196e93a4626e8dae2d6e6c0d696e5bde596e295eb96e1219f96e0351376e026f156dee6d9f6de910696dd71ed96dc9ac696d6e40fc6d4c61f16d167fbf6d0275426cfe579d6cf638bd6cf2dada6cf2899a6cec92016cb71cf26c9e0db56c7f68416c583cad6c4c33a66c1d2efc6c15e9156c0ef727
  | 7, 30 => 0x771892687708e95a7700022576feaf8876f2570576e2be9a76ba1dcf76b79a6b76aa4bf876a18abe76981fb5764ed881761b00327610b79675cfaff675b2caa275a999bc759e0618759330d2758df98c758401bd7567283f75517b827533679174ffc07c74fa5bd474c24d2f74bbd4ba748abf9d74849a72747e9d507473effc746f70fc746f14e6743ee0ce743459d67431651f7430d2da7429f33473b41ee373a2ad45737b8eb17378819a736600f473631c91735aef7773405c567321822a7318b35072ebefca72d6cc9f72d5e80772d46a6072cc7d5d72c0a34f72bce2ca72abb594729ab36a728c1df77265fc2772626e607261ed79725703227251f0aa
  | 7, 31 => 0x7c8e66227c6ee8da7c5a822b7c504cab7c35fc257c049b887bfd909a7bfaa2187bd4fcb57bd3be817bb75a647b7562417b72c8097b6994847b5841cd7b57b72e7b5428607b35cfc17b2929c17b205a2c7af6e92c7aa4048c7a8977857a3c7af97a3be3f47a2bede47a219d0b79fe75a079f7875079a807f8798b3f537966c62c795538f879332b7c792cbe247920274f78f0d45378ce81dc78b9629278b385b578975718788e60a078860f82787857b9787729be78756459785f88fd785591a8783c078d781831677816723377f6ef0277f5cd5477f3687c77f13b0877e1fdbd77dab3ce77999653779190027767d49b7760210e7759196a7747599877210dc9
  | 7, 32 => 0x8285c69182649a208227d36582125c3081e2ca1681bdfde081b2137381a401858191f8fd81834a0a81746671815e45788159c9f08156f9b58142ead88141899c813bbc6e812d36fe80d2003980ca7f8f80c26a0880b5fa6480b0623380980f6f807d561d800b7c407fe70c397f7740317f544fe57f34ac6f7f19fcc57f16c98d7f1601b17f15e1c67f0d5c5f7edf79a77e7e89477e4bab647e36fe467e36f1407e25f20f7e1cc0b37e09bf007dfe23147ddf644f7dbea5f77d96e0037d86201f7d71db577d6c15fc7d4e079d7d475ee27d3ddfc77d3b8b527d34599b7d2b15527d2177ed7d1437bf7cfd474b7cf9946c7cf068a87ce0a9cc7cbaebfd7caee35a
  | 7, 33 => 0x86cc72ee86bc49ce86a6bff6868e9052868ac88b8687d5498686679c86815118865fa3068645f255860495ee85f34bf985ef501e85c8c0fd85c77d6f85c5752985ad787d85966c7e859142d4857d0f57857a9b808550838c854bebae851b1d07850b4e9e84f45e3c84d1ef8584b54a5f84a63bd984a2a9738496e31e8494ef12848f9194847892e484677fe984648dad84554d61844b1cbb84408b86842ce847841b5931840eb8c6840e18d983fc4f4283d8973a83d55b4e83bdb7d783bda70983b5fb2483af9dc383af0ef9838620778340ba06833e1322833ce7a08320314983134f62830b170782efcd1082e3420f82c7909582bdd06b829bc4ac8294d1fc
  | 7, 34 => 0x8d20592c8d03730c8ce575f98cd699228cc67b818cbb457b8cafb00e8c9d484d8c6299ca8c5bedf68c3c7bce8c384a368c217e8f8c1c911a8bf5056b8bef4d348bd8e1a98bc1e06c8bbd28898ba885288ba4d5568b9b95078b8ddcd78b7232308b7186288b4debf78af0edc38ac96ee18aabbf458a9f34e18a516a6b8a4cadd08a21a6ab89fc154189e1cbbf89c800c8898c180c897912928973e9a48956a05b89253eea890870db88eae02c88e0c85d88dc4f8288c3331f88bc8d9a88a91eb6889e76a48899a3e98889514788856b3a887a3a628850a225881d97e0880cee8687f8a54687e2d2c087bd0df28754db4c873f709d871318c886f2881d86e56b87
  | 7, 35 => 0x9334d6a19331cd6c92cbdb9a92a4fcfb927c3e88926d2fb692581d0292460ade9221ab10920711b691e1bce691c827d091bb27d0919a97cf91945fd99172b72491519451914695639127909491238f3e9117501e9113a2ba9110daea91109a7f910866ae90faa97290f0952e90eb635490d4009890a7af9c9066cae39041c92b901edd42901abae78ff1716e8f978ba18f9568fc8f235d358f0e14ce8ed7b53c8ebddac68e7adc4b8e51afca8e3dd48c8e3540ef8e2367cb8e1d882c8e1ce3428e1bccad8e112fb38ddaf3f08dd853868dcebdaf8dc1baaa8dc0145e8da4a5348da15e9c8d86b0a18d5e7dd98d5841f38d4c72af8d44168d8d31ab898d273982
  | 7, 36 => 0x9b4066ff9b33c62d9b1930ec9ae44e4e9ab5ef7f9ab2a5309aabf60f9a9a9c9d9a98a4469a9081629a71029c9a5d01ff9a5ced4f9a552cae9a1f04419a057c5799b63ac199a96ef699a7df6a999572f699890587997b641d9971b2cb993fbe539938625d98c009e398b91e2998b8067498b731ef9885e98e97ee712497ac487c97a7e280979656a29752cf479749932f96f297ca96e0fc3f96a41741967d9921967ac339965eaf39960ed42695dcf3a895aa98819596f3559570815d95567c7d953d68bf95100f30950e8f5a94e1a58794b5fc8c9464037594237a759408121693eac5e893e694f293abcbd1939604c39388c7ab936a6f3e934a56b593358ca0
  | 7, 37 => 0xa209c314a1dd55d5a1d49452a1c4a359a1b8e86da17419bfa13bc272a0fe42e3a0fc0317a0e07800a0d8e4b1a0c97d86a0c3b027a0ac5e52a08300a5a06ecb91a02cd5ed9fabd1cf9f9db1289f8d98769f473ef19f2837459f1f2f9e9f1a58fd9ef5815a9ee672889ebf4db09ebae6bd9eaa30019e9860309e78d8189e71833a9e5a14da9e4b06549e32ebb99e1e2fe69e176ecb9e0b91d79dea2d989dc450069dbfc3e49dbd96649da4174a9d94ea5e9d6834e89d5e24d09d56dcac9d34bbb29d1992669d12b76f9d1299bd9d0baa739d09b6859cc7ef319cb6c4159ca0039b9c7f54e09c6c5b109c0cd8479bd8e9f99bab27c59b7673659b67fdd89b56ddee
  | 7, 38 => 0xa9cf8fa6a9c70475a9c4022ca9bafbb2a975b853a96ea61da92cf8e1a9287ba8a8faef52a8c8c70fa8b2df49a89574a1a88a8f0ba82e5aaba825c7cba7d3d57ba7ac2d15a76bb016a738b752a7017182a6f4aca9a6dfbf41a6d67604a6b39975a699e0a7a6971700a6319fd8a6076445a5d9f735a5d729caa5b70c88a596f8baa5894e32a51e3323a51066fda5034202a4fdc4b4a4f402a5a4dd9dcda4d55030a454e127a450281ba44f2b4aa443ff5ca401d783a3fa86d9a3e7e7a7a3d65963a3bfc2f4a39daa41a38b0130a363e25da32921f5a31ddd0da2d8e078a2d7f20ba2d71065a2d1f228a2d128c4a2b7fc6fa299a634a294f7bea23cc061a23591f7
  | 7, 39 => 0xb398956eb374fb76b35a91ceb32dd002b2e488ceb28eac9cb2789a5bb1ea7882b1e2dbb3b1bc2115b1a32fb5b165cbe1b140e70eb12eba5eb0d92a91b0cee992b099e289b096b845b044a1abb02433eab0093f9cafec66a5afdf39f1afbaf55fafabdab9afa095e0af95b2a8af82b266af2541fbaefa95c5aef18a41aedcd46bae92901dae74d7b7ae46bcf3ae322b3fae261604ade460c9ada54cd5ad97e07ead46c322ad414d38ad3a037dacef2883acda571bacadb6c1aca577b9ac65e7a8ac52b293ac124d99ac0fcd90abd1ae2fab5dbfffab565fe9ab4f7075ab392a54ab13033faafa63baaac12804aa528b71aa5256f7aa5056b2aa200ceeaa10cf39
  | 7, 40 => 0xbc98177ebc7cbc86bc48b831bbf8801ebbdc97b0bbc40b66bb7b8236bb524b72bb3876d9bb3418a8bb33d263bb119da2bb0a98bebaaa81e8ba5f2f48ba2c554eba2a447dba1a5619b9f1baf6b9d697aeb9c542bdb9b52887b966b376b951b987b9509c4ab94cd0e8b908a40ab8a4789eb89c9b0fb89a4bd5b8326cf4b7c8b347b7abe818b787051bb739b4d9b72f2cf1b71603e4b6b87180b6b6cf90b659775cb63473b7b5f12616b5ea2d8db5de2ff4b5d99231b5c72fceb5a4d64fb5a47420b5a06572b56e394bb567d13fb558a759b5582c3eb517ab5db51290e2b50a61c8b4f05d68b4ac0da2b49f0a9db47928f6b4098ec8b40281c5b3c51639b3bfe351
  | 7, 41 => 0xc8863ca7c832d635c7adb006c793c55ac76de763c75404f1c73b98b8c6e1bd74c68757acc639282cc60f268ac5c2c8f7c5a1fce2c57f804cc579d2b2c57678aac537b917c5321e52c4a048c2c48290e4c463f80ac4427a68c403ad38c3cfae4fc3378b52c3246cf4c31dbbbfc31497b5c2c60f4ac2c02331c2ac51bfc285137dc2849f3bc248e519c1ef4465c1a826a6c18604b2c17e92afc158b9cac11e067bc0eda9cac0db97f3c0c99b53c041c7febfd66a53bfb78c9abf96f89dbf42b562bf3fd4d6bf3f0888bf3a9d18bf127549bea80c7dbe80d422be7db39cbe65871dbe106f4dbdc7ef7ebd816734bd7c0a4ebd492427bd35ff49bcdc24c8bcd156ae
  | 7, 42 => 0xd3bf3db6d3b1d570d31ed56bd31ebaeed2868156d240b5b8d1fb5ae4d15acd80d140a754d0e8f49cd0e77031d0d19668d0b97efcd0a00e0cd0563805d008803ecff9bd74cff89383cf5d67b2ceb75b5dce85770ace6a2ac0ce3ec4abce229952ce143b7dce08cc85cdd53e1bcdd1fc9ccdce6d7dcdb5eb8acd886acdcd74e708cd679067cd3d5fe9cd37f8cbcd27f3c5cd203388ccb48282ccb0237dccab5ddbcc88d239cc669e25cc446739cb66181bcb4a570dcb3ef343cb214f4fcb10e67ecaf61bb6caf4f3c1caed72a9cad384d9cab28e00ca3cff01ca1b98ddc9ebfcccc9a94b84c98e3e2dc945605bc93cc506c91b24fdc90df1b9c8b49109c8af9a56
  | 7, 43 => 0xe44e0aebe437719be3a2571ce35afae6e32eda9ee2f2b800e2acace3e1b1ba0ee13c0a65e0ff7bf0e0cf0ae9e0268d43e01c9ac7e00646dadfcecda7df6afa58deea97d0dde744e3dd8dea65dcc2863adc730046dc3351e5dc2535d0dbef145fdbdf2e83db4036e2db3e4505da880b28d99397fcd98c9dbad972d370d95954fbd8d56b4ed8c02ba6d896998dd8540ed5d8211faad786c149d7377236d72631afd723b091d719afd9d6c73fa4d69cffafd67fb7add670a0d3d66a4724d64c5e49d61bb810d600ba5dd5fe0f03d5d2f3f6d5669d3bd4ec4897d4eb6a13d4e71ac7d4d56aead4ac1907d4a41cafd43ff3dcd42cda16d400d373d3c7b23dd3c73abb
  | 7, 44 => 0xffdf9f6afde618fefc64944efc5978d2f9e8ef85f972b67df84907b6f79fce03f778a92bf72cb833f6e335e7f55b6da7f496d5ebf3e928d1f3667e36f329fe9df2cf0fadf264f621f1b34fb0f0e783b6f0c94cbfeee42dfdee7bdf61ee545ea6ee4b3756ed4a3ecaed145c1aed027a25ecb0f16cec4e636deb693e5beb50b2f4eab87239eab46117e8c6632fe8b96856e87e4c4ee825346ae7df2950e7da129de690109fe668c321e65905a8e619fd63e592816be563cd62e53031e4e4ca4778
  | 8, 0 => 0x9d68ccf09c00ece09b19a3509362f25090539cd08ff991c08f56b6408f35af208f2a5d9089092cb0833f08107db97c807d6e69c07c4f17b07a4118e078c230207783f8507778738074f616d074f5184072f7f9a0706b2c406f8520306e1b52406d3b6a906a7e25c069910f8068a02260681adb40636a78e0611f02b05dedabf05c70dc80542e9eb04d9263804c06354048b09aa0449746d040b579703c5ab7203b7b653039fa6b50335e21d030285c302c61e3b02b2e7c002aad2c5029f3d03025d084f02364b0c02211b0c021425eb0207384501dbcf08017be39a0151f42a0149a9e5012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7107bd7e21046f544100673930fd78a7a0fccaf800fc3b1df0f3fa5900f3ad1d20f3808bd0f0eb80d0f011b9a0ebf39420ebc67fb0e6e27760e5a47ce0e5087eb0e1ba54d0e0815b50dcb36fc0dc84fe20dadfa5a0d82bce40d7d6c860d3268a60ce9471e0cd5cba30c995b070c96cc030c7be21b0c773f860c61d3620c5d09e50c51f0e90c3965cf0bfe0a830bec28f30b907baf0b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a318f150a2c15650a1fa6d609de22d1
  | 8, 2 => 0x1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071bcad3701b7a5e6c1b5611741b2c93f61b23c1681ac0a6871ab270b81a8e34071a8a871e1a69146e19d9378519cec22119adf71319532120194af0fa19056fde18f6971718d249fc188bc8eb188644d0183573b7182316f117d0b1b817beeb92179e92531795e89716bebe4f168f19c1166078f4165c071915ecdf7b15dc6f6415d1728715c9f8f41526407d14e4c63814d87607143b447a13f1825713e03d4013d5d67113b9b29913a62290139e092c1398ef50137f559c13741cbf13525e1413172ba712afea6012859ef0127e084312125046120d0f3e12070008
  | 8, 3 => 0x28b34ca628775138285ea28a283e128927fb74ab27b71d74279ef9052770017727335ae826e82b0126bb1858264ef7d7263c19f42629e4ba2617efd52603f20d25c7729b25050bbd24c6e28524b7414724adcced248ae7172472386924582c842406283b23d66c0123d4433c23c8f7f123c3d3e62356b2fa23511c7e2337f35b22e9472922e2f89f22cbe4a522a83ace227c5c632272cfa322628db6224ab559224177ba22081eaf21b1134021746136212b6303211ed878210bef7d20e76f1520d53b2f20d44a1520c162cc209f67772073dbac1fdcceb81f6c42e51f598dcd1f521a9e1f233dd11f1de2f31e7a9e281e6c691a1dedaf2f1dc4a91f1da0ad9c
  | 8, 4 => 0x32c6f13132624d2e326090e2321af5983209bee431fa58a831f62cad31e4c1ee31caa44b31bcaba631b98c5b316461b03152d1b930f8a76830ef0df930290db42f822b562f407caf2f2a78582efde7d02efd20052efb36e42efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812e33970b2e1d54c32de250752dc2dfc42d9c2f0a2d964cd22d8fa4172d616a342d5db3a82d4e2c012d0125432c76797b2c54b4db2c1b908a2c15bd4a2c07c3d52be60a062b7606152b6edaf12b61d0852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad92a0de9f82a03bd0c29cf964b29c1469029bd37e2299e18fb28e43b1e28c93b4a28c7ba93
  | 8, 5 => 0x3ceb48163cd658e83cc69ad73cc3a4413caadeff3c82caf53c5a87423c4fa8a53c1a0eb13bef7fd43bec44403b860e3b3b833cf43b7a38d33b6409d33b6203c23ae77a163acd677c3ac240543ab903833a9b4ae03a93fdb63a5d6d8d3a4adc8f3a292a3239fd135939c157c739a231d33958a0f3393070e1392c4c5d38fa1ff638e1339038b598033878e26b379bce5137933a55378e462f37599ab23758d8c136c21e2336b8da2f36703f8936650291362d840b360eea82360b263135fd664935a63ddb357b3705352c5bc1351f28e734fd8f9434f2412834ee810e346eef69343d60ba340a2dc333c6600133af252d335439d7330fd5ca32f7a62632ebe777
  | 8, 6 => 0x47aa86504747e7a84732c7a14719203d46a00c7e46710d20466ebc01465f8381465611ed462e36a1460f73274553225e455186bb454ab35b451c491b44a1f91244474d23437dd1d54328eb0143193243431145a443007ac44273a13c423aaae8422334834210a9cf41dca50e41ce8a67416b83fa41579f7d41270551411db98440fbaa5140c24e1740bb7374404f1c0b404bf199403c12c63ff68f7c3fb6052e3f6bf1183f565a033f4c73e93f3c68383f2f8ff33f22939f3f2081f13eeef4383ed3e4373ebff62d3eb9d19d3eaffdf93ea9d6383e95daab3e8e344a3e70b6583e26646d3dd5d1c13d79f0be3d6e44253d5b38783d4653de3d421e443cecc752
  | 8, 7 => 0x55802c59555817c9554b873755432b3054faa4b654e22ead54acda405497707f548865cf547a381d544945c953a138d55398c6f253203740530624a652f4ce4052c743405259d3f6520cb61851fdb13b51e8ca4851b693ab5169f3c250a4bc8750361d054ff417044fd860234fb656414f47666b4f402cf04f3dc68f4f2eb7bd4f23b3f54f0792e54ef8d9b44ee79c974eca5aec4ea4dd984ddd2f934db846f84d625a1e4d1f0d0a4c976bcf4b8cf7014b8bd0864b7de2204b68370a4b4f885c4b1a6c944a3e124249f9435049d14abc498803884982a83a4974c047493fdda948f21333488161e44881287348729a8748262bfc47fa03ff47e83f4847ddb821
  | 8, 8 => 0x6123ef47611f4c95610435b360de9ed75ffebdc45fe8db155f9c88fb5f0070025ec4e5225e9179445e7a70745e6fdd7c5e46c38d5dfdfb1f5df314645d85382e5d2be6265d2578a05d2251fb5cf92bd15cd9d4965ccd19515c99a7b05c6f44e05c5f392f5c4f4d0e5c2e1e3b5c19f3645c0969285be9bf4c5bc117205bbbe13e5b75e7395b4549cd5b104e755b03cc9f5ab1743c5aaf22835aabb59f5aa50f235a85d80d5a659f515a3189ca5a04d7e259e3bf54599a7f1259140b1a58d9d41758afec955843cc14583fe4dd57d4acff57897d185759a0dd57071c3856e8bb2356cab36256bc14ea568219115679e50d5628883b55cccda355ca6f1f55c416e9
  | 8, 9 => 0x6ee24f846e9f6f316ddf391b6dc9ac696db13d6a6d9071996d7021b16d0443e06ce1db266c9dac1a6c6fb5386c3fb0cc6c2af9786c21c35c6c0355d96be756ea6bdfc9916ba28d866a49ed7c69f4777369a020e9698745fb6905f1de686b79bd6820446d6810f87c67fd978d67faecc967f6d0356718f764670c27f966a83bea6633c4bb661c891c65a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1655ad617653f837665386bc5650d018564f452d764e74fd264bf7039649c97a1640b0b2163e0daa36388f31c6379968f63794d07632f3cb5632cf89862fdb383629d57ab6256236e623d59bb61ef8f4561ea5a3f61c4ca0961aab76f6176ff93
  | 8, 10 => 0x7e1a41d17ddf8e827d7af2fe7cd1c3137caee35a7cacc4a47c5139427c35fc257be7163e7be224367ba151157b71e4607b6994847b4f81ea7b34b1e67adff66a7a915ed17a8977857a72d5957a5260d579fe75a079f7875079eac4a479925e63796de2c7789c2ad678684b4e77d546257761408c775fe21d76f5200b76ce8273768099a47665f6b47656ba3b76104223759e06187546e97a75091c44748abf9d7433b9e7742490e174202eff741b9d7c73f5bfea73f2d57473effae7739aba4d736600f472de8bd972ddcc4d7265fc277261ed79724be98d712eded37124643070c409cc700d6a296ffb47d66fe72bac6fe334a96fc23a426f08a1796efb5b9c
  | 8, 11 => 0x8d7d2b808d7050208d6ad0bf8d6196138cf9d90f8cf5db518cbb457b8cac0e998ca131358bf9ac1f8a59084f8a4cadd08a31c0758a2c30a989e55ab8896abc1d89162207890870db88e0c85d88895147887d9a7e8836d17687d44ae6878bfb77873a781287229b2986b12f5d86b0ee8f869920c38679d8ee866762fa862c0e788533b1568529b7e684f45e3c84833e2e847427a684554d61843c1303838f11738379858d8335077582d244e082bdd06b82912c538245fc6c81825f16814eb24381474735813494a0811449ba80f8674380bf2f298080963d8059a2528033a9f37f3218677f07cb617edf79a77eb1fcf27e66cd0b7e5546467e439ce07e29b610
  | 8, 12 => 0xa22ad984a1f93924a1227608a11191f4a0cdf1f5a02f27bea01ea3699fe86e8d9fdffdca9fabd1cf9f796eda9e937c8b9e7fde839e71833a9e6b37349e3da5289d88b8ae9d74f3089cf9dcd99c2db8489b2729919af4a6149a6434249a1f04419980045f99563c299953801d98a02c33988a940b9856c76d980b978697ac487c976cea5a9749932f971b78fa971b0b0c9676bde996598bf095f6170295beaa3695a5e402943c37c09388c7ab93808039936e5d7d93676f2d92e0a5cc92b76c1d9292db5692239134920cf37f913ca0a89117501e90f3b9b090bdf75290a7af9c904481bd8fb8059a8f532f108f07ff298ed83cbc8ebfc4d98e51afca8dbd45de
  | 8, 13 => 0xbda79e73bd803bb0bd29a123bcfa3e40bca839f7bca76cc7bc61b383bb73ec4ebb314856ba84f501ba193071ba0d321fb9a9397fb9797ea2b91eec95b91bb9acb917cd8fb8d96746b873dd03b787051bb6b87180b64c94f2b5f3d32ab54ee1f2b5416367b3f98d29b398956eb36f1e86b3294770b2eae545b2b08fa7afb0ccd5af262ccdade478c5ad414d38ad3efc7bac857047ac0707d9abd1ae2fabb93d63aba72f48ab623f55ab5143c1aa8f5ebaaa3c91deaa179779a9c4022ca9a9ef92a997de53a9167427a8adeb37a87d0737a854886da8249728a707e295a641cd3da6132c8fa5b90342a54897d8a4f402a5a4c18116a46f7ccda390573ea250b03a
  | 8, 14 => 0xdcdb46dbdc73032bdc730046dc2535d0dbcd82d2d980a4dad909a4cbd8a058a1d6d774dfd64c5e49d5785759d4e71ac7d4289873d2ef6187d292fa8ed1bae1c4d157a9bfd0cad57cd0a58c92cff9bd74cfe18f39ce791111cdce6d7dcd75390ecd3d5fe9cd27f3c5cd087d4bcbf8a2e1cb9ed109cb4cccc0cb0bf4d2cb078035caff024acacc134fcaada87dcaa8a944ca6f605dc9ebfcccc954b4f9c88e04d1c74fc98cc749d4ecc6b13515c666052ec5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c439c78cc2f82f95c23db30dc1c961a3c1a17268c01f313fbf932072bed389eebe91cc00be9151c1be46a967be137c31bdadf2e6
  | 8, 15 => 0xfde618fefb97cd91fb443382f76ac41ff50052a3f4ea3e47f2721ab8f11ca230f0ca0198f0c94cbfef602a22ed235708eb693e5be9b49d18e955a311e917f60fe8c6632fe79942e3e6c9add1e61bc707e5439b84e4c69a9de00c7aa9dffc3c88dfdc66f4df995cf2df632782deea97d0dd836026dd4e61d9dd2676c2
  | 9, 0 => 0xfb97cd91f4ea3e47d292fa8ecd3d5fe9cd087d4bc56e85b2c439c78cc2f82f95be137c31b398956eb2f317faaa179779a4f402a5a11191f490a7af9c904481bd8cbb457b7be7163e7b9511f563e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b2efa42272eaf12402a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf8f8f0f000000000f0f0f0f000000000cccc0000cccc0000cccc0000cccc0000ff880000ff000000ff880000ff000000cc00cc0000000000cc00cc0000000000ff000000ff000000ff000000ff000000f0f0f0f000000000f0f0f0f000000000c8c8c0c0c0c0c0c0c8c8c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xfcfcf0f000000000cccc000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8c8000000000000c8c8000000000000cc880000cc000000cc880000cc000000ff880000ff000000ff000000ff000000cccccccccccccccccccccccccccccccccc88cc0000000000cc88cc0000000000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 2 => 0xcccccccc00000000cccccccc000000000f0f0f0fffffffff0f0f0f0fffffffffffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f00000f0f00000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ffff00000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0x88888888888888888888888888888888ffffffff00000000000000000000000088880000000000008888000000000000fafa0000fafa0000fafa0000fafa0000fafaf0f000000000fafaf0f000000000ffff0000ff000000ffff0000ff000000c8c8c8c888888888c8c8c8c888888888ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 4 => 0xffff0000ffff0000cccc0000cccc000088888888000000008888888800000000ffff0000ffff0000f0f0000000000000f0f0f0f0000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffffffff00000000cc00cc0000000000ff00ff00ff00ff000000000000000000ffff0000ffff0000cccc000000000000
  | 0, 5 => 0x33333333333333333333333333333333f8f8f0f000000000f8f8f0f000000000c8c8c8c800000000c8c8c8c800000000ffcc0000ffcc0000cccc0000cccc0000aaaaaaaa00000000aaaaaaaa00000000f8f8f0f0f8f8f0f0f0f0f0f0f0f0f0f0ff880000ff880000cc880000cc88000033773377ffffffff33773377ffffffff
  | 0, 6 => 0xcccc000000000000cccc00000000000033333333ffffffff33333333ffffffffff00ff00ff00ff00ff00ff0000000000ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c0ffc80000ffc80000ffc80000ffc80000aaaa0000000000000000000000000000c8c8c800c8c8c800c8c8c800c8c8c800aaaa000000000000aaaa000000000000
  | 0, 7 => 0xf0f0f0f000000000c0c0c0c000000000a8a8a8a8000000008888888800000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ff88ff88ff00ff00ff88ff88ff00ff00ff00f000ff000000ff00f000ff000000fafafafa00000000fafafafa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 0, 8 => 0xffff0000ffff0000f0f00000f0f00000cc88cc88cc88cc88cc88cc88cc88cc88f0f0f0f0f0f0f0f00000000000000000ccccc0c000000000ccccc0c000000000f0f00000f0f00000f0f00000f0f00000c8c88888c8c88888c8c88888c8c88888fffff0f0fffff0f00000000000000000fffff0f0ffff00000000000000000000
  | 0, 9 => 0xc8c8c0c000000000c8c8c0c000000000ffffffff00000000ff00000000000000aaaa0000aaaa0000aaaa0000aaaa0000ff000000ff0000000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000ff00ff00ff00ff00cc00cc00000000000000000000000000ffffffffffffffffff880000ff880000ff880000ff880000
  | 0, 10 => 0xf8f8f8f800000000f8f8f8f800000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cc88cc8800000000cc88cc8800000000ff88ff88ff00ff00ff00ff00ff00ff00ffaaaaaaff000000ffaaaaaaff000000f0f0f0f000000000f000f00000000000cccccccc00000000cc00cc0000000000c8c8c8c800000000c0c0c0c000000000
  | 0, 11 => 0xffffffffff00ff000000000000000000ffff000000000000ffff000000000000ffffffffffff000000000000000000003377337733ff33ff3377337733ff33ffcc88cc88cc80cc80cc88cc88cc80cc80fffaf0f000000000fffaf0f000000000ff00cc00ff000000ff00cc00ff0000003333ffff3333ffff3333ffff3333ffff
  | 0, 12 => 0xfcfcfcfc00000000cccccccc00000000cc88cc88cc00cc00cc88cc88cc00cc0033ff33ff33ff33ff33ff33ff33ff33ffcc888888cc000000cc888888cc000000fffff0f000000000fffff0f000000000c800c800c800c800c800c800c800c800c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0ff00ff0000000000ff00ff0000000000
  | 0, 13 => 0xccc8ccc0ccc8ccc0ccc8ccc0ccc8ccc0aaaaaaaaaa00aa00aaaaaaaaaa00aa00f0f0f0f000000000f0f0000000000000cccccccc00000000cccc000000000000c8c80000c0c00000c8c80000c0c0000000ffffff00ffffff00ffffff00ffffffcc880000cc880000cc880000cc880000c8c80000c8c80000c8c80000c8c80000
  | 0, 14 => 0x7070707ffffffff07070707ffffffffcccccc00cccccc00cccccc00cccccc00f8f8f8f800000000c8c8c8c800000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c8c80000c8c80000c0c00000c0c000008888888800000000cccccccc00000000c8c8c8c880808080c8c8c8c880808080fffafffa00000000fffafffa00000000
  | 0, 15 => 0xffffffff00000000fffffffffafa0000aaaa0000fafa0000aaaa0000aaaa0000aa000000aaaa0000aa000000cc888080cc888080cc888080cc888080fffafff0fffafff000000000000000008888000088880000ccccccccccccccccc8c8c8c8c0c0c0c0c0c0c0c0c0c0c0c0ff000000ff000000ff00000000000000
  | 1, 0 => 0xfafafafa00000000fafa000000000000ff00000000000000ff00000000000000ffffffffff0000000000000000000000c8c8c8c8c800c800c8c8c8c8c800c800cc88cc00cc88cc00cc88cc00cc88cc00fffafffafffafffa0000000000000000fcfcf0f000000000fcfcf0f000000000c0c00000c0c00000c0c00000c0c00000
  | 1, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0f0a00000f0a00000f0a00000f0a00000fffaf0f0fffaf0f00000000000000000c888c000c888c000c888c000c888c000cccccc00cc00cc00cccccc00cc00cc00fafafafa00000000f0f0f0f0000000003377ffff3377ffff3377ffff3377ffffaaaaaaaa00000000aa00aa0000000000
  | 1, 2 => 0x55ffff00ffffff0055ffff00ffffffffaaff0000000000ffaaff0000000000cccc0000c0c00000cccc0000c0c00000ffaa0000ffaa0000f0a00000f0a00000fafafafaf0f0f0f0fafafafaf0f0f0f0ff00cc00ff00cc00ff00cc00ff00cc00f0f0f0f0c080c080f0f0f0f0c080c080fafafafa00000000fafaaaaa00000000
  | 1, 3 => 0xfffffafaffff00000000000000000000aaaa0000aaaa00000000000000000000ffff0000ffff0000fafa000000000000fafafafa000000000000000000000000c8c88888c0c00000c8c88888c0c0000000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0a00000f0a00000ffaa0000ffaa00000000000000000000
  | 1, 4 => 0xcc000000cc000000cc000000cc000000ffffffff00000000cccccccc00000000fffafffaffaaffaa0000000000000000c8c8888800000000c8c8888800000000ccc8cc00ccc8cc00ccc8cc00ccc8cc00aaaa0000a0a00000aaaa0000a0a00000ffaa0000ff000000ffaa0000ff000000fafa000000000000fafa000000000000
  | 1, 5 => 0x373737373f3f3f3f373737373f3f3f3fcc888888cc888888cc888888cc888888fafaf0f000000000f0f0f0f0000000003333ffffffffffff3333fffffffffffffffa0000fff00000fffa0000fff00000fffafafa00000000fffafafa00000000ffaaff00ff00ff00ffaaff00ff00ff00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 1, 6 => 0xc8c8000088880000c8c8000088880000aaaaaaaaaa000000aaaaaaaaaa000000ffc80000ffc80000c8c80000c8c80000ffffffff00000000ffff000000000000fffafffa00000000ff00ff0000000000fffafffaff00ff000000000000000000ffff0000ffff0000ffff000000000000c8c8c0c0c8c8c0c0c0c0c0c0c0c0c0c0
  | 1, 7 => 0xcccccccccc00cc00cccccccccc00cc00cc88cc80cc88cc80cc88cc80cc88cc80f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a055555555ffffffff55555555ffffffffaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0cc88cc00cc00cc00cc88cc00cc00cc00fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 8 => 0xff00ff00ff00ff00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00f0f0000000000000f0f0000000000000ccc8ccc800000000ccc8ccc8000000000055ffff0055ffff0055ffff0055ffffc888c88800000000c888c88800000000aaaaaaaaaaaaaaaa0000000000000000ffaa0000ffa00000ffaa0000ffa00000
  | 1, 9 => 0x55555555555555555555555555555555ffffffff00000000cccc000000000000ccccc0c0cccc0000ccccc0c0cccc0000ff880000ff880000ff000000ff0000000000ffff0000ffff0000ffff0000ffff88880000888800008888000088880000aaaa0000aaaa0000aaaa000000000000c8c8c8c8c8c8c8c8c8c88888c8c88888
  | 1, 10 => 0xffccffccffccffccffccffccffccffccc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0f0f0f0f0fffffffff0f0f0f0ffffffffcccccccccccccccccccc0000cccc000000000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafafafafafafafafafa
  | 1, 11 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff000000ff00ff00ff000000aa88aa88aa88aa88aa88aa88aa88aa88fafafafafafafafaf0f0f0f0f0f0f0f0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cccccccc88888888cccccccc8888888888888888888888880000000000000000ffaaff00ffaaff00aaaa0000aaaa0000
  | 1, 12 => 0xffffffff00000000ff00ff0000000000cc88cc8888888888cc00cc0000000000eeeeeeee00000000eeeeeeee00000000cc33cc33cc33cc33cc33cc33cc33cc33f0f0f0f0f0f00000f0f0f0f0f0f00000ff88ff88ff88ff880000000000000000ff00fa00ff00fa00ff00fa00ff00fa0000000f0fffffffff00000f0fffffffff
  | 1, 13 => 0xf8f8f8f800000000f0f0f0f00000000005050505ffffffff05050505ffffffffffff0000ff000000ffff000000000000fcfcfcfc00000000fcfcfcfc00000000cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000fffffafa00000000fffffafa00000000ffffccccffffccccffffccccffffcccc
  | 1, 14 => 0xff008800ff008800ff008800ff008800ffaa0000ff880000ffaa0000ff880000fff0fff0ff00ff00fff0fff0ff00ff00f000f00000000000f000f00000000000ffaaffaa00000000ffaaffaa00000000fffaf0f0fffaf0f0fffaf0f0fffaf0f0ffccccccffccccccffccccccffccccccaaaaaaaa00000000aaaa000000000000
  | 1, 15 => 0xaaaaaaaa000000000000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00a0a0a0a000000000a0a0a0a0000000000000f0f00000f0ffffffffffffffffffafafafaf0f0f0f00000000000000000ffccffccffccffccccccccccccccccccf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
  | 2, 0 => 0xfffa0000fffa0000fffa0000fffa0000ffaaff00ffaaff00ffaaff00ffaaff00c8c8c8c8fafafafac8c8c8c8fafafafacccccccccccc0000cccccccccccc000033333333cccccccc33333333ccccccccccddccddccddccddccddccddccddccddffffffffff000000ffffffffff000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 2, 1 => 0xf000f000f000f000f000f000f000f00088880000888800000000000000000000fefefefeccccccccfefefefeccccccccfafafafa00000000fa00fa0000000000c8c8ffffc8c8ffffc8c8ffffc8c8fffff0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00f000ff00f000ff00f000ff00f000
  | 2, 2 => 0xffffffffffffffffcccccccccccccccccccccccccccccccc000000000000000000000000ffffffff0000ffffffffffffffffffffffffffffffffffff0000000005050505050505050505050505050505f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8c0c0c0c000000000c0c0c0c000000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 2, 3 => 0xeeaaeeaacc00cc00eeaaeeaacc00cc00ffaaffaaffaaffaa0000000000000000bbbbbbbbffffffffbbbbbbbbffffffffc8888888c8888888c8888888c88888883333000033330000333300003333000007070707070707070707070707070707ff00aa00ff00aa00ff00aa00ff00aa00c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
  | 2, 4 => 0xaaaaaaaa00000000a0a0a0a000000000ffa80000ffa80000ffa80000ffa80000cccc0000cccc0000c0c00000c0c00000cc888888cc888888cc000000cc000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffafafafaa0a0a0a0fafafafaa0a0a0a00f0f0f0f000000000f0f0f0f00000000
  | 2, 5 => 0xffff0000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffff00000000f0f0f0f000000000a8a8a8a800000000a8a8a8a800000000aaaa0000aaaaaaaaaaaa0000aaaaaaaac8c8c8c8ffffffffc8c8c8c8ffffffffffaaffaaffaaffaaffaaffaaffaaffaaf5f5f5f5fffffffff5f5f5f5ffffffff
  | 2, 6 => 0xaaaaffffaaaaffffaaaaffffaaaaffff8888888888888888ccccccccccccccccc8c8c8c8ccccccccc8c8c8c8ccccccccaaaaffff0000ffffaaaaffff0000fffff0f0f0f0c000c000f0f0f0f0c000c000f0f0f0f0f000f000f0f0f0f0f000f00003030303ffffffff33333333ffffffffff00ff00ff00ff00f000f000f000f000
  | 2, 7 => 0xcc88cc88cc888888cc88cc88cc888888ff55ffffff55ffffff55ffffff55ffffccccc8c8ccccc8c8ccccc8c8ccccc8c8fffff0f000000000ffff000000000000ee00ee00ee00ee00ee00ee00ee00ee00ccccccccccccccccc0c0c0c0c0c0c0c0ff88ff88ff88ff88ff88ff88ff88ff88f0f0f0f0f0000000f0f0f0f0f0000000
  | 2, 8 => 0xcc88cc88cc88cc88cc00cc00cc00cc005555ffff5555ffff5555ffff5555ffffaaaa000088880000aaaa000088880000c8c8ccccc8c8ccccc8c8ccccc8c8cccc33773377337733773377337733773377f0f0f0f0f0f0f0f0f0f0f0f000000000fafafa00fafafa00fafafa00fafafa00fcfcfcfcfcfcfcfccccccccccccccccc
  | 2, 9 => 0xccc8ccc8cc00cc00ccc8ccc8cc00cc00cccccccc00000000cccccccccccccccc0a0a00000a0a00000a0a00000a0a0000aaaaaa00aaaa0000aaaaaa00aaaa0000c888c888c888c888c888c888c888c888fafafafafafafafaaaaaaaaaaaaaaaaaffff0000ffff0000eeee0000eeee0000aaaaa0a0aaaa0000aaaaa0a0aaaa0000
  | 2, 10 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaacccc0000cccc0000cc000000cc000000cc88cc8888888888cc88cc8888888888cc88cc8800000000cc00cc00000000000ff00ff00ff00ff00ff00ff00ff00ff0fafafafafafafafa0000000000000000ffaa0000ffaa0000ffff0000ffff0000fcf8fcf800000000fcf8fcf800000000
  | 2, 11 => 0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaaffffffffffaa00000000000000000000aaaa0000aaaa0000fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f000050005ffffffff00050005ffffffffccccffffccccffffccccffffccccffffff000000ff000000cc000000cc00000088888888880088008888888888008800
  | 2, 12 => 0xffccffcc00000000cccccccc00000000ff00aa00ff000000ff00aa00ff00000037373737373737373737373737373737fafafafafafafafafafa0000fafa0000aaaaaaaaaaaaaaaa88888888000000000055005500ff00ff0055005500ff00fffffffffffff0fff00000000000000000cccc8888cccc0000cccc8888cccc0000
  | 2, 13 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa033220000332200003322000033220000fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0cdcdcdcdffffffffcdcdcdcdffffffffffaa0000ffaa0000ff000000ff000000a8a8a8a8a8a8a8a8888888888888888877777777777777773333333333333333ff00ff0000ff00ffff00ff0000ff00ff
  | 2, 14 => 0xccc8ccc8ccc0ccc0ccc8ccc8ccc0ccc0ffffffffffffffffff000000ff0000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a33333f3f33333f3f33333f3f33333f3fccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8aaaa0000ffff0000aaaa0000ffff0000ffaaeeaaffaaeeaaffaaeeaaffaaeeaa
  | 2, 15 => 0xffffffffffffffffff00ff00ff00ff0055555555555555550000000000000000ff000000ff000000f0000000f0000000fffafffafff0fff00000000000000000c8c8888888888888c8c8888888888888c8c8c8c8c8c8c8c8c888c888c888c888fffafffaf0f0f0f0fffafffaf0f0f0f0ccc8cc88ccc8cc88ccc8cc88ccc8cc88
  | 3, 0 => 0xffff0000ffff0000f0000000f0000000aaaaaaaaaaaaaaaaaaaaaaaa00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ff00ff00aa00aa00ff00ff00aa00aa00cccccccc0000cccccccccccc0000cccc3737ffff3737ffff3737ffff3737ffffcc88ffffcc88ffffcc88ffffcc88ffffffaa0000ffaa0000ffa00000ffa00000
  | 3, 1 => 0xccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ccc8ccc8cc88cc88ccc8ccc8cc88cc8805050505555555550505050555555555ffff0000ffff0000ff000000ff000000ccccccccccc0ccc0ccccccccccc0ccc037373737ffffffff37373737ffffffffaaaaaaaa88880000aaaaaaaa88880000fffffffffffffffff0f0f0f0f0f0f0f0
  | 3, 2 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffcccccccc00000000cccccccc000000000000000000000000ffffffffccccccccffffffffccccccccaaaaaa00aaaaaa00aa00aa00aa00aa00ffffffffff00ff00ffffffffff00ff00ff888888ff888888ff888888ff888888ffaaffaaff00ff00ffaaffaaff00ff00
  | 3, 3 => 0x33773377000000003377337700000000f5f5f5f500000000f5f5f5f500000000eaea0000eaea0000eaea0000eaea0000ff00ffffff00ffffff00ffffff00ffffffaa0000ff000000ff000000ff000000f0f0f0f000000000f0f0f0f0f0f0f0f0cccc8888cccc8888cccc8888cccc888888888080888880808888808088888080
  | 3, 4 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ff55ff55ff55ff55ff55ff55ff55ff555555555555555555fffffffffffffffffafaf0f0fafaf0f00000000000000000aaaaffff00000000aaaaffff00000000fffafffafffafffafffafffafffafffaaa880000aa880000aa880000aa880000cccccccccc000000cccccccccc000000
  | 3, 5 => 0xaaaa8888aaaa8888aaaa8888aaaa888832323232323232323232323232323232333333ff333333ff333333ff333333fffffff0f0ffff0000fffff0f0ffff000037373f3f37373f3f37373f3f37373f3f37377777373777773737777737377777a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00f000f00000000000
  | 3, 6 => 0xccccccccc0c00000ccccccccc0c00000ffaacc88ffaacc88ffaacc88ffaacc88aaaaaaaaaa00aa000000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0cc88cc00cc88cc00cc00cc00cc00cc00ff00ff00ff00ff00cc000000cc000000cc88cc88cc88cc88cc888888cc88888888888888808080808888888880808080
  | 3, 7 => 0xffaaaaaaffaaaaaaff000000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f00000f0f00000f0f00000f5f5f5f555555555f5f5f5f555555555fafafafa00000000fafaf0f000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fafafafafafafafafafaaaaafafaaaaaccc8ccc8ccc8ccc8c0c0c0c0c0c0c0c0
  | 3, 8 => 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0fafaaaaafafaaaaafafaaaaafafaaaaaffaa0000ffaa0000cc880000cc880000cc88c888cc88c888cc88c888cc88c888fafaf0f0aaaa0000fafaf0f0aaaa0000fafafafa00000000aaaaaaaa00000000c8c8fafac8c8fafac8c8fafac8c8fafa44444444444444444444444444444444
  | 3, 9 => 0xaaaaaa0000000000aaaaaa0000000000aaaaaaaa0000aaaaaaaaaaaa0000aaaacc88888800000000cc8888880000000077777777777777777777777777777777faaa0000faaa0000faaa0000faaa0000ffffffffff000000ffffffff0000000037373737777777773737373777777777fffffffff0f0f0f0fffffffff0f0f0f0
  | 3, 10 => 0xc8c8c0c088880000c8c8c0c08888000000550055005500550055005500550055cc88cc88cc88cc88cc88cc00cc88cc00bbbb3333bbbb3333bbbb3333bbbb3333ffff0000ffff00000000ffff0000ffffffffff00ffffff00ffffff00ffffff00aaaaaaaaa0a0a0a00000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 3, 11 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa00fafafafafa00fa00fafafafafa00fa000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ccccccccc8c8c8c8ccccccccc8c8c8c8ffaaff00ffaaff00ff00ff00ff00ff00aaaaaaaa88008800aaaaaaaa88008800c8c8c8c8c8c8c8c8cccccccccccccccc00ff33ff00ff33ff00ff33ff00ff33ff
  | 3, 12 => 0xffbb0000ffbb0000ffbb0000ffbb0000ffff0000ffff0000cc000000cc000000fffa0000fffa0000ff000000ff000000333333330000000033333333000000000033ffff0033ffff0033ffff0033ffff0505ffff0505ffff0505ffff0505ffff0000ffffffffffff0000ffffffffffffc888c88888888888c888c88888888888
  | 3, 13 => 0xcc88cc88cc88cc880000000000000000fffffafaffff0000fffffafaffff0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0c8c8c8c8c8c8c8c8c8c8c8c888888888eaeaeaea00000000eaeaeaea00000000ffaa000000000000ffaa000000000000aaaaaaaa00000000ffffffff00000000aaaa0000aaaa0000aaaaaaaaaaaaaaaa
  | 3, 14 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0bbbbbbbb00000000bbbbbbbb0000000000aa00aa00aa00aa00aa00aa00aa00aaffcc0000ff000000ffcc0000ff00000000000000ffffffff33333333ffffffffaaaa0000aaaa0000a0a00000a0a00000f0f0f0f0f0f0f0f0c0c00000c0c00000ffffffffffffffffcc88cc88cc88cc88
  | 3, 15 => 0xaaaaaaaaaaaaaaaa8888888888888888c888c888c000c000c888c888c000c000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000faaa0000faaa0000bbbbffffbbbbffffbbbbffffbbbbffffbbbbbbbb33333333bbbbbbbb33333333ffffffffffff0000ffffffffffff0000f0f0f0f0c0c00000f0f0f0f0c0c00000
  | 4, 0 => 0xcccc0000ffff0000cccc0000ffff0000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaa000000aa000000aaaaa000aaaaa000aaaaa000aaaaa000ccccccccccccccccc0c0c0c000000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffffffffffffffc0c0c0c0c0c0c0c0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 4, 1 => 0xff0a0000ff0a0000ff0a0000ff0a000000ff00ff00ff00ffff00ff00ff00ff00fcfcfcfcccccccccccccccccccccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffaaaaaaaaffffffffaaaaaaaa8888888888888888cccccccc88888888ffaaaaaa00000000ffaaaaaa00000000ff000000ff000000ff00ff00ff00ff00
  | 4, 2 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ffccffccff00ff00cccccccc00000000fafaaaaa00000000fafaaaaa00000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaafffa0000ff000000fffa0000ff000000aaaa0000aaaa0000ffff0000ffff00000000ffaa0000ffaa0000ffaa0000ffaaaaaaaa00aa00aa00aaaaaa00aa00aa00
  | 4, 3 => 0xcc88cc88cc88cc88cc880000cc88000033777777337777773377777733777777cc88cc88cc88cc00cc88cc88cc88cc008888888888888888c8c8c8c8c8c8c8c8c8c8c8c8c8c0c8c0c8c8c8c8c8c0c8c088888888ffffffff88888888ffffffffff00cc00ff00cc00cc00cc00cc00cc00ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 4, 4 => 0x88888888000000000000000000000000aa888888aa888888aa888888aa888888bbbb0000bbbb0000bbbb0000bbbb0000fffa0000fffa0000f0f00000f0f00000ffff0000ffff0000ff00000000000000ffaa0000ffff0000ffaa0000ffff0000cc88cc88c888c888cc88cc88c888c888fffafffafffafffaff00ff00ff00ff00
  | 4, 5 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffafafafafaf0faf0fafafafafaf0faf0ffffffffffffffffffaa0000ffaa0000c888c888c888c888c000c000c000c000ffaa0000ffaa0000eeaa0000eeaa0000fffafafafffafafa0000000000000000ffaaffaaffa0ffa0ffaaffaaffa0ffa0cc88cc88cc88cc88cc88cc8888888888
  | 4, 6 => 0xcccccccccc00cc00cccccccc00000000aaaaaaaaaa00aa00aaaaaaaa00000000ccc8ccc888888888ccc8ccc888888888fffffffffffffffff0f0f0f000000000ffffffffffaaffaa0000000000000000ccc8ccc8ccc8ccc8c8c8c8c8c8c8c8c8aa88aa88aa00aa00aa88aa88aa00aa00aaaaaaaa00000000ffffffffffffffff
  | 4, 7 => 0xff00cc00ff00cc00ff000000ff000000ff00ff00ff00ff00c000c000c000c00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffafa0000f0f00000fafa0000f0f00000cc88cc0088880000cc88cc0088880000fffa0000fffa0000fff00000fff00000ffffffffffffffffcccc0000cccc0000
  | 4, 8 => 0xf0f0f0f0f0f0f0fffffffffffffffffcc88cc88cc88cc88cc88cc88cc00cc00fff80000fff80000fff80000fff80000cc88cccccc88cccccc88cccccc88cccc33770000337700003377000033770000faaaf000faaaf000faaaf000faaaf000aaaaa0a000000000aaaaa0a000000000cccccccc80808080cccccccc80808080
  | 4, 9 => 0xf8f8f8f8f8f8f8f88888888888888888ffaaaaaaffaaaaaa0000000000000000fcfcf0f0fcfcf0f0cccc0000cccc0000cc88cc88cc88cc88ccccccccccccccccffffffff00000000c8c8c8c80000000037773777377737773777377737773777aaaaaaaa55555555aaaaaaaa55555555faaafaaafaaafaaafaaafaaafaaafaaa
  | 4, 10 => 0xcccc0000cc000000cccc0000cc000000ffffcc88ffffcc88ffffcc88ffffcc88aa88aa8800000000aa88aa8800000000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc88888cccc8888ccccccccccccccccccccffee0000ffee0000ffee0000ffee0000ffff0000ffff0000c8c80000c8c80000fafa0000fafa0000f0f00000f0f00000
  | 4, 11 => 0xfafafafa00000000eaeaeaea00000000fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8c080c080c080c080c080c080c080c080a0a0a0a000000000a0a0a0a000000000cccccccccccccccccc00cc00cc00cc00fffafffaffaaffaafffafffaffaaffaafffffafafffffafa000000000000000033330000ffff000033330000ffff0000
  | 4, 12 => 0xaaaa2222aaaa2222aaaa2222aaaa22220f0f0f0f0f0f0f0f0f0fffff0f0fffff0000ffffffff00000000ffffffff0000ffccffccffccffcc000000000000000000ff000000ff000000ff000000ff0000ffff0055ffff0055ffff0055ffff0055cccc0000ffffffffcccc0000ffffffffffff0000000000000000000000000000
  | 4, 13 => 0xcc08cc08cc08cc08cc08cc08cc08cc08ffffff00ff00ff00ffffff00ff00ff00ccccccccffffffffccccccccffffffff55555555000000005555555500000000fff0fff0ff00ff00ff00ff00ff00ff00aa88aa00aa88aa00aa88aa00aa88aa00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a055550000555500005555000055550000
  | 4, 14 => 0xcccc3333cccc3333cccc3333cccc3333fff0fff0fff0fff00000000000000000ffff0000ffff0000fafa0000fafa000005050f0fffffffff05050f0fffffffff333733373337333733373337333733370f0fffff0f0fffff0f0fffff0f0fffffffccff00ffccff00cccc0000cccc00000005000500050005ffffffffffffffff
  | 4, 15 => 0xfafa0000fafa00000000000000000000cc88cc88cc880000cc88cc88cc880000ff88ff88ff88ff88cc88cc88cc88cc88fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0cccccccccccccccccc880000cc880000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fafa0000fafa0000aaaa0000aaaa000000000000ffffffff00ff00ffffffffff
  | 5, 0 => 0xc8c8c8c0c8c8c8c0c8c8c8c0c8c8c8c0cccccccccccccccccc88cc88cc88cc880f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f55550000ffff000055550000ffff0000ccccc000ccccc000ccccc000ccccc000f0f0f0f080808080f0f0f0f08080808000ff00ff00ff00ff33ff33ff33ff33fffffafffa00000000fafafafa00000000
  | 5, 1 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc000aa000000aa000000aa000000aa0000ffffff0000000000ffffff0000000000ffffffffff00ff00ff00ff00ff00ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffff00000000fafafafa00000000aa880000aa8800008888000088880000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
  | 5, 2 => 0xcccccccccccccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cc8c8c8c8c8c8c8c8c800c800c800c8005555ffff5555ffff0000000000000000ffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000aaaaaaaaaaaaaaaa5555555555555555ffaaa0a0ffaaa0a0ffaaa0a0ffaaa0a0
  | 5, 3 => 0xcc880000cc880000cc000000cc00000000aaaaaa00aaaaaa00aaaaaa00aaaaaaaaaa8800aaaa8800aaaa8800aaaa8800cccc000088880000cccc000088880000fffffff000000000fffffff000000000ffaaff00aaaa0000ffaaff00aaaa0000fafaf0f0fafaf0f0aaaa0000aaaa00008888888888888888ffffffffffffffff
  | 5, 4 => 0xff88ff00ff88ff00ff88ff00ff88ff00cc88cc88cc88cc88cc80cc80cc80cc80aaaaaaaa000000008888888800000000cc88000088880000cc88000088880000cccccccccc880000cccccccccc880000fffa0000fffa0000fafa0000fafa0000cc88c080cc88c080cc88c080cc88c080c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8
  | 5, 5 => 0xffffffffffffffffffff0000ffff0000050505050f0f0f0f050505050f0f0f0fcccccc0000000000cccccc00000000004444cccc4444cccc4444cccc4444ccccfcf8fcf8fcf8fcf8cc88cc88cc88cc88c8c8c8c888888888c0c0c0c000000000fca8fca8fca8fca8cc88cc88cc88cc88eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0
  | 5, 6 => 0xffffc8c8ffffc8c8ffffc8c8ffffc8c8ff88ff88ff88ff88ff00ff00ff00ff00f0f0f0f0f0a00000f0f0f0f0f0a00000faaaaaaafaaaaaaafaaaaaaafaaaaaaaf0faf0fa00000000f0faf0fa00000000fffafff000000000fffafff000000000ffaa0000ffaa0000ff880000ff880000cc88cc88cccccccccc88cc88cccccccc
  | 5, 7 => 0x5555555555ff55ff5555555555ff55ff77777777000000007777777700000000cccccccccccccccc3333333333333333ff00ff00ff00ff00ff00000000000000cccc0000cccccccccccc0000cccccccca8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0ccccccccc0c0c0c0cccccccc00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 5, 8 => 0x44444444000000004444444400000000aaaa0000aaaa00008888000088880000000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffffa0000ffaa0000fffa0000ffaa0000337733ff337733ff337733ff337733fff0f0f0f0f0f0f0f0c080c080c080c08077777777ffffffff77777777ffffffff
  | 5, 9 => 0x5050505ffffffff0f0f0f0fffffffffffcc0000ffcc0000ff000000ff000000aaaaaa00aaaaaa00aaaa0000aaaa0000337733773377337733ff33ff33ff33ffcccccccc88008800cccccccc880088003333333333333333cccccccccccccccc99999999999999999999999999999999fffafffafff0fff0fffafffafff0fff0
  | 5, 10 => 0xff88ff8800000000ff88ff8800000000fff8fff8fff8fff80000000000000000cc88cc88cc88cc88cc88cc8800000000f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8ffea0000ffea0000ffea0000ffea0000ffffccccffff0000ffffccccffff000088888800888888008888880088888800ffffffff00000000ffaa000000000000
  | 5, 11 => 0xfffff0f0ffff0000ffff0000ffff000088888888888888888080808080808080fafafafaaaaaaaaaaaaaaaaaaaaaaaaafffc0000fffc0000cccc0000cccc00000f0ff0f00f0ff0f00f0ff0f00f0ff0f0555555ff555555ff555555ff555555ffccccccccc0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 5, 12 => 0xfffffffffafafafafffffffffafafafaff00ff00ff00ff00aa00aa00aa00aa00cccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ffffaaffaaffaaffaaffaaffaaff00ff00
  | 5, 13 => 0x333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaaffffffffcc00cc00ffffffffcc00cc00fcfcfcfcccccccccfcfcfcfcccccccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc000000000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0
  | 5, 14 => 0x77777777777777770000000000000000fafafafac8c8c8c8fafafafac8c8c8c8fafaaaaaaaaaaaaafafaaaaaaaaaaaaaf8f8f8f888888888f8f8f8f8888888880f0f0f0f0f0fffff0f0f0f0f0f0fffff0000ff000000ff000000ff000000ff00cccccccccc88cc88cccccccccc88cc88fafafafaaaaaaaaa0000000000000000
  | 5, 15 => 0xfcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccfaaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafa
  | 6, 0 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefff0fff000000000fff0fff000000000fffafffafffafffaaaaaaaaaaaaaaaaaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 6, 1 => 0x88888888cccccccc88888888ccccccccccccccccccccccccccccccccffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccccc000000cc000000ffaaffaaffaaffaacc88cc88cc88cc888888aaaa8888aaaa8888aaaa8888aaaafffafafafffafafafffafafafffafafa
  | 6, 2 => 0xbbbbbbbbbbbbbbbb3333333333333333fafafafafafafafafafafafa00000000fffffffff000f000fffffffff000f000fffffffffffffffffafafafafafafafa0000000000ff00ff0000000000ff00ffcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000
  | 6, 3 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffaaffaaffaaffaaff00ff00ff00ff00ff55ff5500000000ff55ff5500000000ffffffff00000000ffaaffaa00000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affaaffaaffaaffaaeeaaeeaaeeaaeeaa0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fcccccccceeeeeeeecccccccceeeeeeee
  | 6, 4 => 0xfefefefefefefefefefefefefefefefef0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0333333333333333333333333fffffffff0f0f0f0f0f0f0f0f0000000f0000000eeaaeeaaeeaaeeaa00000000000000000f0f00000f0f00000f0f00000f0f0000ffffffffffffffff000000000000ffffccccffff0000ffffccccffff0000ffff
  | 6, 5 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fff0f0f0fff0f0f0fff0f0f0fff0f0f022222222222222222222222222222222ffccff00ffccff00ffccff00ffccff00ffffffff00000000ffffffffffffffffffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaaffa0ffa0ffa0ffa0
  | 6, 6 => 0xaaaaaaaa88888888aaaaaaaa8888888800ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaafafaaaaafafaaaaa000000000000000000000000ffffffff0000000000000000bbbbbbbbbbbbbbbbffffffffffffffff
  | 6, 7 => 0xfefefefe00000000fefefefe00000000ff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000cccccccccccccccccccc8888cccc8888cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa05050f0f05050f0f05050f0f05050f0f0000cccc0000cccc0000cccc0000cccc
  | 6, 8 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fafafafaf0f0f0f0aaaaaaaa000000000000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000
  | 6, 9 => 0xff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c05050505050505050000000000000000ffff3333ffff3333ffff3333ffff3333
  | 6, 10 => 0xccfcccfcccfcccfcccfcccfcccfcccfccccccccc88880000cccccccc888800000000ffff00ffffff0000ffff00fffffffafafaf0fafafaf0fafafaf0fafafaf0fafafafaeaeaeaeafafafafaeaeaeaeaffff0000ffff00ffffff0000ffff00ff0505050505050505ffffffffffffffffff0aff0aff0aff0aff0aff0aff0aff0a
  | 6, 11 => 0xf5f5f5f5f5f5f5f50000000000000000ffff00f0ffff00f0ffff00f0ffff00f00303030303030303333333333333333355555555ffffffff0000000000000000ffaaffaaaaaaaaaaff00ff0000000000fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000
  | 6, 12 => 0xffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300bbbbbbbbbbbbbbbb0000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 6, 13 => 0xffaaffaaffaaffaafffffffffffffffffafafafafffffffffafafafaffffffff00000000fcfcfcfc00000000fcfcfcfcaaaaaaaaaaaaaaaafafafafafafafafaffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
  | 6, 14 => 0xffff0000ff000000ffff0000ff004444444444444444cccccccccccccccc55554444555544445555444455554444aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00fa00fa00fa00fa00ccccccccc000c000ccccccccc000c000
  | 6, 15 => 0x55550000000000005555000000000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffaaff88ffaaff88ffaaff88ffaaff8800050005000500050005000500050005fffafffafafafafafffafffafafafafaffffffffffaa0000ffffffffffaa0000faaafaaaaaaaaaaafaaafaaaaaaaaaaacc44cc44cc44cc44cc44cc44cc44cc44
  | 7, 0 => 0xaaaa8888aaaa0000aaaa8888aaaa0000ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333ffffffff0f0f0f0fffffffff0f0f0f0f33333030333330303333303033333030ff88ff8888888888ff88ff8888888888ccccc0c0ccccc0c0cccc0000cccc0000
  | 7, 1 => 0x1111111111111111111111111111111155555555505050505555555550505050faaafaaafaaafaaa0000000000000000ccccccccccccccccccc0ccc0ccc0ccc0ffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaa
  | 7, 2 => 0x440044004400440044004400440044ccccccccffccffccccccccccffccffccfafafafafafafafaffffffffffffffffff00ffccff00ffccff00ffccff00ffccff00ff00ffffffffff00ff00ffffffffffaaffaaeeaaeeaaffaaffaaeeaaeeaaf0f0f0f0f0f0f0f0f000f00000000000ffaaffaaff00ff00ff00ff00ff00ff00
  | 7, 3 => 0x30303030303030303030303030303030ffaaffaaffaaffaaff88ff88ff88ff88fffafffafffafffafafafafafafafafacccc0000cccc00000000000000000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030
  | 7, 4 => 0x5555000055550000000000000000000055555555550055005555555555005500aaaaffffffffffffaaaaffffffffffffcccc0c0ccccc0c0ccccc0c0ccccc0c0cfaaafaaafaaafaaaf000f000f000f00000005555000055550000555500005555ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 7, 5 => 0xaaaa0000aaaa0000aa000000aa000000aaaaaaaaaaaaaaaa8888000088880000fffff0f0fffff0f0ffff0000ffff0000c000c000c000c000c000c000c000c000eaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0f0000000f0000000f0000000f00000001155115511551155115511551155115555555555555555555500550055005500
  | 7, 6 => 0xaa000000aa000000aa000000aa00000000550055005500555555555555555555fefafefafefafefafefafefafefafefafca8fca8fca8fca8fca8fca8fca8fca8aaaaaaaaaaaaaaaa0000aaaa0000aaaafafafafafafafafafafafafaaaaaaaaaffaafaaaffaafaaaffaafaaaffaafaaa0000ffff0000ffff0000000000000000
  | 7, 7 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f0babababababababababababababababa030303030303030303030303030303038888cccc8888cccc8888cccc8888ccccffaaffffffaaffffffaaffffffaafffffafafafaaaaaaaaaf0f0f0f000000000
  | 7, 8 => 0xfafaaaaaf0f00000fafaaaaaf0f000003333333333ff33ff3333333333ff33ffff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaafaeafaeafaeafaeafaeafaeafaeafaeaaaaaaaaaaaaaaaaaa0a0a0a00000000000fa00fa00fa00fa00fa00fa00fa00faccccccccccccccccc8c8c8c8c8c8c8c8
  | 7, 9 => 0x8888ffff8888ffff8888ffff8888ffff00550055ffffffff00550055ffffffffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaff000000ff00ff00ff000000ff00ff00ffffffff00000000f000f00000000000aaaaffffaaaaffff0000000000000000ffffffffffffffff333333333333333300000000ffffffff00000000ffff0000
  | 7, 10 => 0xffff000000000000ffff0000fffffffff0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f00000000044444444cccccccc44444444cccccccc05050505050505050f0f0f0f0f0f0f0f00ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 7, 11 => 0xffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfcccc0000cccc0000cccc000000000000ffffaa00ffffaa00ffffaa00ffffaa00f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afafafafafaaafaaafafafafafaaafaaa
  | 7, 12 => 0xff555555ff555555ff555555ff55555500880088008800880088008800880088fbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbaaaaa0a0aaaaa0a0000000000000000000000000000000005555555555555555fafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaff00ff00aaaaaaaa00000000ffff0000ffff0000ffff0000aaaa0000
  | 7, 13 => 0xddddddddddddddddcccccccccccccccc00003333000033330000333300003333eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000f0f0f0f00000f0f0f0f0f0f00000f0f0f0fff0ff00000000f0fff0ff00000000ff88ff88ff88ff888888888888888888
  | 7, 14 => 0xaa00aa0000000000aa00aa000000003333333333333333fffffffffffffffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00000000000ff00fffffffffffffffffffff8fff8fff8fff8fff8fff8fff8fff8fcfc0000fcfc0000cccc0000cccc0000ffffffff0f000f00ffffffff0f000f00ffffffffcccc0000ffffffffcccc0000
  | 7, 15 => 0xcccccccc00000000c0c0c0c000000000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeecccccccccc00cc00cc00cc00cc00cc0000aa00aa00aa00aa00000000000000003333ffff000000003333ffff00000000fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffffffaaffaaffaaffaafaaafaaafaaafaaa
  | 8, 0 => 0xffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfc44440000444400004444000044440000ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300
  | 8, 1 => 0xf0f0f0f0a000a000f0f0f0f0a000a000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f000f000f0f0f0f0f000f000f0fafafafafafaaaaafafafafafafaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbccccffffffffffffccccffffffffffff
  | 8, 2 => 0xff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333eeaaeeaa00000000eeaaeeaa00000000aaaaaaaa22222222aaaaaaaa22222222cccc8888cccc8888cccc0000cccc0000ffffffff00000000aaaaaaaa00000000fafafafafafafafafa00fa00fa00fa00faaafaaafaaafaaaaaaaaaaaaaaaaaaa
  | 8, 3 => 0xffaaff00ffaaff000000000000000000f888f888f888f888f888f888f888f8888a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aeeaa0000eeaa0000eeaa0000eeaa0000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd333333333333ffff333333333333ffff0fff0fff0fff0fff0fff0fff0fff0ffffafafafafafafafaeaeaeaeaeaeaeaea
  | 8, 4 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff00ffaaff00ffaaff00ffaaff00ffaa55555555555555554444444444444444fafaf8f8fafaf8f8fafaf8f8fafaf8f8ffffffff03030303ffffffff03030303ffaaffaaffaaffaaffaaff00ffaaff00fffffffffffffffff000f000f000f000
  | 8, 5 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aacccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffffffaaaaffff0000ffffaaaaffff0000
  | 8, 6 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00fcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffeeffeeffeeffeeffeeffeeffeeffeeccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 8, 7 => 0x50500000505000005050000050500005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0fc8c8c8c8c8c8c8c88888888888888888ff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffccccccccccccccccccccfffffffff0f0f0f0ffffffff00000000
  | 8, 8 => 0xf8f8f8f8f8f8f8f8000000000000000088888888aaaaaaaa88888888aaaaaaaafffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff0000000000ff00ff3333000000000000333300000000000033333333333333333333000033330000cccccccc0c0c0c0ccccccccc0c0c0c0c8888888888888888aaaaaaaaaaaaaaaa
  | 8, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33ff00f000ff00f000f000f000f000f000f0f0f0f0f0f0f0f0c000c000c000c000fffafffaff00ff00fffafffaff00ff00ff00ff00ff00ff00fc00fc00fc00fc00aaaa0000ffffffffaaaa0000ffffffff33332222333322223333222233332222
  | 8, 10 => 0xafafafafafafafafafafafafafafafafffaa0000ffaa0000aaaa0000aaaa0000fffcfffcfffcfffccccccccccccccccc0000000000000000ffff0000ffff0000ffffffffffffffffaaaaaaaa00000000ff0f0000ff0f0000ff0f0000ff0f0000cccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00
  | 8, 11 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000cccc8800cccc8800cccc8800cccc880000000000ffffffff0f0f0f0fffffffffffffffffffffaaaa000000000000000088888888888800008888888888880000ffffccccffffcccc000000000000000033223322332233223322332233223322
  | 8, 12 => 0x77770000777700007777000077770000f0f0f0f0fffff0f0f0f0f0f0fffff0f0eeeeeeeecccccccceeeeeeeeccccccccffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 8, 13 => 0xff000f00ff000f00ff000f00ff000f0005050505000000000505050500000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ff00fc00ff00fc00ff00fc00ff00fc00ffff8888ffff8888ffff8888ffff8888ffff0000ffff0000ffaa0000ffaa0000
  | 8, 14 => 0xff00ff00ff00ff00ff00ff00cc00cc00ffff0000cccc0000ffff0000cccc000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaff44ff44ff44ff44ff44ff44ff44ff4400000000aaaaaaaa00000000aaaaaaaaffffffffff00ff00ffffffff0000000033337777333377773333777733337777
  | 8, 15 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0000ffff000000000000ffff0000000000cc00cc00cc00cccccccccccccccccc0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ccccccc88cccccc88cccccc88cccccc88ffaaffaaffaaff00ffaaffaaffaaff00ffffffffccccccccccccccccccccccccaaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 9, 0 => 0xffffffffffffffffffaaffaaffaaffaabbaabbaabbaabbaabbaabbaabbaabbaafffafffafffafffafff0fff0fff0fff0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffffffffffffffeeeeeeeeeeeeeeeeccccccccccccccccc000c000c000c0000000aaaa0000aaaa0000aaaa0000aaaaffffff00ffffff00ff00ff00ff00ff00
  | 9, 1 => 0xfffafffafffafffaf0f0f0f0f0f0f0f055445544554455445544554455445544ff00aa00ff00aa00ff000000ff000000ffffffffffffffff00000000ffffffffffbbffbbffbbffbbffbbffbbffbbffbbffaaffa0ffaaffa0ffaaffa0ffaaffa0faf8faf8faf8faf8faf8faf8faf8faf8ff003300ff003300ff003300ff003300
  | 9, 2 => 0xfffffffffff0fff0fffffffffff0fff0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fa00fa0000000000fa00fa0000000000ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 9, 3 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000005550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffaa00aa00ffffffffaa00aa00000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000
  | 9, 4 => 0xff00ff00ff00aa00ff00ff00ff00aa00333333333f3f3f3f333333333f3f3f3fffffffffffccffcc000000000000000055555555555555555555555500000000ff55ff00ff55ff00ff55ff00ff55ff00eeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea0505555505055555050555550505555544444444444444440000000000000000
  | 9, 5 => 0xcccc888888888888cccc88888888888888888888888888888888888800000000fffcfffcfffcfffc0000000000000000fafac8c8fafac8c8fafac8c8fafac8c8ccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000aabbaabbaabbaabbaabbaabbaabbaabbff05ff05ff05ff05ff05ff05ff05ff05
  | 9, 6 => 0xfcccfcccfcccfccccccccccccccccccc0000000000000000ffffffffffff0000ffffffffffffcccc00000000000000000000000000000000ffffffffff00ff00cccccccccccccccccccccccccccc00000000ffff0000ffff0f0fffff0f0fffffccccccccccccccccffffffffffffffff5555000055550000ffff0000ffff0000
  | 9, 7 => 0xfcccfcccfcccfcccfcccfcccfcccfccc00ff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccff33ff33ff33ff33ff33ff33ff33ff33eecceecceecceecceecceecceecceeccffffffffaaaaaaaa0000000000000000000000000000ffff000000000000ffff33333333333333330000000000000000
  | 9, 8 => 0xff00ff00ff00ff0000000000555555550000000055555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 9, 9 => 0xf0f0f0f0f0f0f0fffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff0000000000000000000ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 9, 10 => 0xffffffffffffffff8888888888888888f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 9, 11 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 9, 12 => 0xeeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfccccc0f0f0f0f0f0f0f0f0000000000000000ffffaaaa00000000ffffaaaa00000000ffffffffaaaaaaaaffffffff00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ffffffffffffffffff
  | 9, 13 => 0x55005500550055005500550055005500ffffff00ffffff00ffff0000ffff000000cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffccccffffffffaaaa0000ffffffffaaaa0000fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000
  | 9, 14 => 0xffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000cc00cc00cc00cc000000000000000000ffff0000ffff0000aaaa0000aaaa0000ffffffffffffffffaa00aa00aa00aa00ffffffff33333333ffffffff33333333ffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ff
  | 9, 15 => 0xeeeeeeeeeeeeeeeeccccccccccccccccff00ff00000000000000000000000000faf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x600806800400600806000401600805000400600804800400a00804000400601c03000400a008020004006008008004
  | 5, 0, 0 => 0x2a00c1500a000a0540a0100520014118140040a000281400409c1300050280940b80e048a08c0802203e08540a8030200340028140200800f81e50060080b81d000a0540181001800140181c00405c00280303600805000503405001019000a0600a01702c00140a81402604808a80302003c070005
  | 5, 0, 1 => 0x460f001008000a0ec0103701c00140180206e0740028030740181c80050060e001017000a00c0103705600140c0140040d800281806a0400501e502a00c08034000a054198100100014018020140001928150060401880050060081802f000a00c1701000c0014118140040b40028140040b0158005
  | 5, 0, 2 => 0x461482880e042a08c0a0020a000140a80302013c00283b00401815800509c0400504d098a12c010080560014118100940980f28490060081b80e502a12004039000a0540a04708c11540180208803800281502810c2104150060080b80e080a00c0d81005e00141181407e0f80028030040f4158005
  | 5, 0, 3 => 0xc600c08046000a054198100c400142480300401815a8230280083080050060dc07016000a0603001001417d42f0140201182ea8230280082e00050460500105b000a1680181001400142c80206e0380028030040ac2c00050460502b856000a08c018020aa00141185400405c002853006008030005
  | 5, 0, 4 => 0x60080306e000a1240181b02002940a06d0d803808a82302800835800502a0403406a000a00c0103704c00140a8030041a40028150061a01c800500601815816000a0502386701c11540a81408604820a82302800833000509200c0100a060a054240100ca0014118140041182fa823028008320005
  | 5, 0, 5 => 0x9005001017000a08c0804a03e07940a8030200283da8150060403d000504605001079000a1e00800601c0794118140ac1dc0028030740403b00050460503a874000a054018100e60014118140041c800282302800838800500602818016000a00c0101709a001438003020018002815006040378005
  | 5, 0, 6 => 0x10c0400504d10aa00c0d81002e00140a8101061a800282302800806800504605001084000a054018830720014118140040642fa8140da02815811502a00c08006104a00c4088001c0014240100101fc0028140040801300050061f801017000a00c010170600014018020141f40028150060403e0005
  | 5, 0, 7 => 0x60084784d000a0540a08e01423541180300419000281500604046000504600c01061000a00c0108b01c0014018020140ac20a8030202280300050060080504d10aa0600a00201417d40180206e07c00281500604044800504600c2b856000a08c2900a11008540180206e0c000281410e040050115
  | 5, 0, 8 => 0x2a02c08017000a0500100a12e00144b00300402800280300425407000502a0504a00a08aa0540a01308c04541180300419800284902a00c0806950bc00c01012000a00c4980200c00144903a0200180028230282442a80050060403407f000a0504801301404541181405c200002803074040068005
  | 5, 0, 9 => 0x4600825026000a00c1d01000c0014018810ac0380028a10280083300050282800800a13ea00c0101700027940180202e03820a81413a0400509c50060404187f000a0080302b0d400141181400426c0028230040b44d000509208c0a0020aaa0540a09901426140a8480281d000282302815c3a0005
  | 5, 0, 10 => 0x6008070ac000a08c0a02e0ac0014558140040280028aa00604003000515200c0100a000a0540a04308c1054018a800c0ac002815090040538005090050080a6000a08c0a00202e2954118140042900028150060405180050360400506a000a2840a0020140014018020142880028030360281c8005
  | 5, 0, 11 => 0x1421800100a000a08c5981001408541181407e0980028230c0040050b2509208c0a0570aca2c40a01002407940181002e13442a81500604058000502a00c08068000a0540181008c1054118140042bc0028230280b40b00051420500100c000a08c0106613400142f0030042b80028030202b4050005
  | 5, 0, 12 => 0x6008050ba000a2480100605600140c0140040dc0028150060405c800509208c0a0020e4a08c0a06602c0014018b80040dc00281402003c0701150280e82380a08aa0540181016e0014248230280083328030040185b000502a00c08001000a0540a01016a00142482302800830a8b4028040090115
  | 5, 0, 13 => 0x60403487f000a08c0a00218800140a00202e30c0028230280086100050060081b80e000a08c0a0020142c94018a00040280028030740080300050060081b800182a3000a00201400140c0140042fc0028150060405f000502a00c5e880000a00c010061780014248150060403d28030040185d8005
  | 5, 0, 14 => 0x28008330cb000a18c0181002400140a8030042dc0028490060e80800650060080b8ca000a054490100d200140a81408e04822a84b0740400400050f0040050c903ca00c1d0100d000140a81402632008a82300431c1300050300080b8c6000a00c0100a06000140a03a0200b000281418a05c070405
  | 5, 0, 15 => 0x150060403580050280081b80e080a00c6800206e00140180206e33c0028a10280080b8005028040670ca022a00c1701001400140180219a0ac002815198040040005
  | 6, 0, 0 => 0x540c01402036800300002a05008027000365800015006040050d8000c0000a81418a02807040600008c6b83a020020003000046050080d60fe0018000151240080300e000c0000a8030200186500060002d00a0d002002808b00002a08c0a0d50240018000230280086a02b000c000698b10280400500e600008c0180201c0d800300002a00c080061a40018000230280080b8d1182c000118141a0008168006
  | 6, 0, 1 => 0x2c41a8100140380f30000460500101905a0018000151be00c01006000c0002f0de0200280705d6000050080170400380f3000046050080a61ba00180001a0060080500e000c0000a81408e02807045600008c0a0dc00405c0030000bc00c0101701c00180000300402815800022c0000a8140860286d841600008c0a02b05e05800300002a00c0801219600180002300624c0100a000c000248150300500800a6
  | 6, 0, 2 => 0x540c0141c6028003000046050080680fe001800015046040040001c4c0000a8480280402300060001241181400405c67b000030050080170000798000b40280080500e022c0000a00202e32c000c1600008c0a03a02003400300002a050018100d00018000230280084784d000c000248230280e8050396000054118e10200480030000060400500e1c000180005e0280400505d182c0000a803020018230006
  | 6, 0, 3 => 0x2c40a0101d60380f300002a3a80980a01c0458000e904605008012000c0007401400401815800600008c7381001433c10b00002a08c0a0101cc00180002306a0400300e03cc0000a87802001807000600008c0a0021ca07c003000028008050270560018000150460407200e000c0000181000c0ac3f80060000540a01005e30c00300002a050080ae19600180001503000c0100a000c00031803020028000c16
  | 6, 0, 4 => 0x547901408602800300002a08c0804a03e0018000230280083702f000c0000a8f102029c26800600008c0a06d0143c0003000092054118140201a580001a0280080300e000c0001185e02800809000600008c0a0101de0280030000280080302b000045800014020028770cb000c0001181412600803000600008c0502b02c2680030000960400400e0fe0018000ed0280080500e000c000118141d8158158006
  | 6, 0, 5 => 0x540c0020143180030001f60540a04301403980001500601826839000c000240140200283f800600008c0a0020140007d300009208c0a0d000405d80001504631c0f839000c0000a8030200180705f600008c380140200bc003000046050010bf03e0018000230280e8080f9000c000118141f00080b80060000547b81000c03800300002a3d80a0100140018000231ea3d00502b000c000118f3028008178006
  | 6, 0, 6 => 0x540800609a1a80030000920541180302011980002302800805055000c00024814074040050cb60000540800a13430c00300002a0600a00200c0018000000460500102d000a0008088602001807000600008c0a00202e40000300002804c0500e0fe0458000b10280400501e1fec0000a8030040287f000600008c0a03a1fa028003000046050050161f80018000151421800800a000c00011814020338650006
  | 6, 0, 7 => 0x500100a04c32c0030000060080300e0000798000150304200800a000c0000a9070060400500060000548300302020c003000046050081050fe0018000230280e808104000c000118140200388180060000680a0020140382fb00002a0600a0102040018000030200382c07f000c000118141ce04009000600008c738d002002810b00002a00c6a80a09a0018000230280080505f182c00050814020008050006
  | 6, 0, 8 => 0x54118142244440030001620500800e05e07980004902a08c0a0100c2c000118f30040284d00060001780a0100140382eb0000461c08810f0140018000150060400300021cc0001181400411815800600008c0a03a0200284130000460080506e1340018000230284340802d000c0000a8180281181c800600008c0a10c02002800300002a0500810b1960018000150460500100a104c0000a823214028848216
  | 6, 0, 9 => 0x8c0a01719e0580030000280080b80e1960018000230e00400509a000c0000a8230281588d000600000c0800a0601fc00300002a00c0e01001400180004902a4640800a09ac0000a8230060408c000600008c7380201403810b0000460500111705645980001402002807115022c000118140ce0fc0700060004500c0140200280f300002a00c080062260018000231d40080502b000c0002f0030040dc070006
  | 6, 0, 10 => 0x8c0a00222e09800300002a08c0181024800180002302800805123000c000118960280080500060000540181001436c20b00024408c0a00202e0018000230280084a80e000c0001181424200805000600018c018100140380030000460501d00a2400018000230280088f80a000c0001181402005c0f11e600008c0a00223a0d800300002a08c018102380018000150300500811b000c0000a8030200280e8006
  | 6, 0, 11 => 0x8c0180202e13400300002a00c0307401c0018000490060400300e0fec0001181400402896000600000c0800a2561fc00300002a0502180a01c1018000150460500812a000c0000a92912404003000600008c0a1280143b800300002a41c0a01000c00180002302800805127000c0000a9260280400500060001240a8030201d807300002a08c0104613400180001502031c0f8cb000c0000a803020494070006
  | 6, 0, 12 => 0x2d09481402002808b0001680500806c01c0458000230280403384d000c000118141a005c0b000600008c798142640280030000460500800e26200180002325a4c00500e08ac000248230283b02b00e60002c40800a01c2680f300002a08c8c81008c00180001425e0080500e000c0000a8230284b823000600000c0812d00c03800300002a00c0800616c0018000180280281c87f000c0002f003004028268006
  | 6, 0, 13 => 0x4040180200c038003000046050890560fe0018000230280080500e0bec000738030200282680060004f00a01001403808b00002a0600813b01400180004902a0500802703ec0000a81422404013800600008c0a03a0204e800300002a08c9c81018e0018000150064e00504d000c0000a8030200189b80060000541181026c26800300002a08c0a01026a0018000140040289a0cb000c0001181426605c070006
  | 6, 0, 14 => 0x541181402051000300002a08c018102860018000150065080300e000c0000a8032820400500060000541181426411800300002a00c050390002798000230280e808140000c000248150460500806660000540180a01c0e420b00002a08c6f01027e0018000b10f00400500e03cc0000a81827c0400500060000540c0030200bc0030000460500802d0002718000151e400c0800a000c000118140740409e8006
  | 6, 0, 15 => 0x54018100145340030000460500108f03e0018000230281480502b000c0000a8100141a80009e60000540181001453000300002a08c0a0022960018000150200280706a082c0001181402019ca500060003ec0a80302002807300002a0500814903e00180002302800804026000c000118022600281580060000540180201452000300002a08c0a01028e00180001500604003146000c0000a803020028a28006
  | 6, 1, 0 => 0x541180a01c54c00300002a4180800a0d40018000150060e00800a000c0000a00206e0386580060002d00800a01c26808b00002a0500804701454980002302804053026000c000118020140ac35000600008c0a03a0040b400302302804088826000079c000152a20500800a000c000118142a0040230006000054830030140e400300002a08c0a01029e0018000490460500114e01cc0000a803004018000c16
  | 6, 1, 1 => 0x8c0a08a004028003000046050010cf06c00180002306a040050cf03cc0000a8a100604005000600008c0a03a00406400300002a08c0a09108c0018000230280080b957000c0000a8180280400b80060000540181000c33c00300002a00c0815601c0018000150060407f02f000c0000a823028040aa80060000540c01001431c00300002a060080c605e00180001500604009068000c0000a823028040aa0006
  | 6, 1, 2 => 0x8c0a0022c00ac0030000340500100a19e00180002302805c0b15f000c0000a8180280400515e6000574248150060400530002b80501d0430140018000150460500802f104c00011814020028ad80060000540c01402004800300009208c9481400405d8000230280e80b839000c000118600200180705f60000500115a05632c00300002a08c6387401c459800015046040ac81f000c00011814004028ac0006
  | 6, 1, 3 => 0x540a00302020c00300002a00c0100a1940018000150060180f839000c00011814074040ad000600008cb30020140ac00300004639c0800e05e0858000151be00c08037000c0000a8030202b800011600008c948e702002810b0000460500100a16c0018000230280e808165000c000118140740481c80060000540a16402002808b000046050010172c600180002302800805162000c00011814004028071616
  | 6, 1, 4 => 0x178018020140c00030000460502b81005a0018000150464408780a104c000118141a00081b0006000054508140200180030000460d4680100140798000150460503a01f000c0001181402020c3f800600008cb401001403800300002a0400301f0d400180001500634008006000c0000002302815c2b000500008c0a0022ce03800300002a00c0800a01c101800003004028158cb000c000248150060400b84d6
  | 6, 1, 5 => 0xc1d01000c03800300002a00cb6810014001800023028040b60ee000c0000181001436c3f80060000540180200c03800300002a050b580a0720018000150460503a16a000c0000d0141a00080500060000541181001426841300002a37c0181007a0018000230060e80800a000c0002482300405c0709a60001240a823028040b4b0000460506a8460fe0018000150460500813f000c0000a84b028040230006
  | 6, 1, 6 => 0x540a01000c0382030000280080302b196001800023028040b907f000c0000a803020028b88006000054b80920200180030000460500100a2de0018000150062f408006000c0000a8230280400905d6000054118140aa0e400300009208c0a00a0560598000230280080b80013cc0000a818028040b700060002c40a03a0200280030000280e80801719600180002306a0080500e03cc000588140200281581e6
  | 6, 1, 7 => 0x544901000c0ac0030000060401b80e00007980004902a0500800a186c0006982306a0400500e60000548c81002e1340030000280085f80e1960018000230282042b00e000c0002f0030040280f800600008c0180202e07c0030000464a40a01702c00180001503005008037000c0000002302800830800500008c8301400405c0030000280e808012196001800015028008090cb000c00024815046050080726
  | 6, 1, 8 => 0x1780193801403800300009208c0a0020141b98000230064e00b80e000c0005081400402807000600008cbc81400402800300002a0080504d0d400180001504605008178000c0001181402019c0f80060000540181000c2ec00300002a08c0a0102ee00180001504605023039000c0000a9760200180704c600008c0a03a0145d400300002a00c0800e2e8001800015006040050ba000c0000a8030205cc070006
  | 6, 1, 9 => 0x540817d24a03800300002a0502393a01c1158000230280e80800a0bec000248230e00500800a600005411814020028be30002b800c1d01001400180001400405c1380e000c000118030200483f8006000054118140205ec0030001680500800a0560458000230280403396a000c000248231e60500100a600008c0a00205a0ac00300002a4e40181000c0018000150460500817a000c0000a8180280401e8006
  | 6, 1, 10 => 0x540181000c2f000300002a0502394001c1158000231ea3d00b80e000c000118350203ac0701e600008c0a00201428800300002a5fc0802c01c08580002302806c05039000c0000a82322043ca5800600008c0a0020140b40030000460500808a05e0018000230280080c82b000c0000a82327200804000600008c0b80e02c26800300002a6000a0100140018000150465fc08012042c0001181400405c0017e6
  | 6, 1, 11 => 0x540c18402002800300002a08c0a10a2f4001800023028008c180e000c0001183a0200b44d00060000540d014020048003000046050080ae0fe00180001504605008182000c0000a848020020070006000054018100141342eb0000920541181400411980001504637808012000c0000a814020604658006000054118102962680030000bc0500810401c17580001512404007058000c0000a81004e31c0f8006
  | 6, 1, 12 => 0x8c0a00231603800300002a08c0a01031400180001500604003189000c0000a8230040644d00060000540198800c03822b00002a050080461960018000150960503a00e000c000838140740400500060000001181400419800280002a050c380a01c1158000150060406502f000c00058814020028c301e60000540198500c03800300002a0500802c0003058000151be00c08058000c0000a907028008050006
  | 6, 1, 13 => 0x1241181400405c15b00002a00c0800a3260018001920060080300e000c00011803150028158006000054119910200200030003200500100a196001800015006040c780e000c0000a823028040c7000600008c3001001433c2fb00002a050080470240018001010060401b80e000c0002481504605008136600008c0a00202e63400300002a050c601002400180001504605001118000c000118350200280f0ff6
  | 6, 1, 14 => 0x8c7981401405800300002a08c0a010146001800014036040050cb000c000118350200381781e60000540181006e00060b0000460500506e02c00180002325205001036000c0001192906a0400501e600008c0a00232c038cab0000920544901000c0398000151800500800a000c0000a8180280405f8006000054118102ca26800300002a08c0903913400180001525200c08006000c000ca023028040168006
  | 6, 1, 15 => 0x541199102029c0030000280084780e196001800015006040cc84d000c0000a8030200f4cc000600008c0a0fd02e00060b0000340500100e05e00180001500604003069000c000118141260081780060000541181015c1a80030000344a40a00201400180004902a37c0181000cc0000a803004028a300060000540181010032800300002a65c0181000c0018000231ce0400502b042c000118aa006040050006
  | 6, 2, 0 => 0x180202e13400280002a08c0a04602c00180001500613417839000c0002481503000c0800a600018c01843014038003000046050011a001c0018000150460500819f000c0000a8030200f4000c1600008c0a19e02005c00300002a00c0819d0140018000150306700800a000c0000a81433604005000600008c0a19a02e0380030000461806801001417d80001500604026836000c0000a8180280402c0006
  | 6, 2, 1 => 0xc0800609a1fc00300034a08c0a00202e00180002302031c0f87f000c0000a8030201d826800600008c0100e06c26800300002a0500802c01c00180001500604005000348c000118140745080500060000540c0140040bc00300002810c0500e0fe10580002300405c1309a000c0000a00201468c65800600008cd101400405c00300002a12c080083420018000150060e808006000c0000a823028040090006
  | 6, 2, 2 => 0x540181015c32c00300002a08c0a0100142c9800015046050081aa000c0000a8031400400500060000501d00a35232c003000046040530c701c4598000230046a00502b000c000118141d81582680060000680100a01c26800300002a08c0a00a34e0018000150200484d0cb000c0000a82302804c0900060000541181400450c0030000300500100a05600180001534c00c08006000c000118600040280705f6
  | 6, 2, 3 => 0x540c0020142680030000bc0080500e0d400180002300405c0706a000c00011814004028d800060000544901000c6bc00300002a0502380601c11580004902a0600a01000cc0000a82302842809000600008c0a05202e0380030000460501d01035c00180004902a00c0800a1fcc0000a803020038d6800600008c0113002e0380030000920540c0100143198001ac0283140502b000c0000a823028040d58006
  | 6, 2, 4 => 0x8c0a00201c2b0003000046050080a603e001800015046050080c2000c00011814004028001b560000541181018e37400300002a0608c8100140018000150300509700a000c0000a80336820007000600008c080170940380f30000460500106c01c001800015046050081b3000c000118140ce0381c80060000545081400402800300002a00c0803701c001800015046040d901f000c0000a8231d4040d88006
  | 6, 2, 5 => 0x8c0a1bc00405c00300002a00c5400a09a0018000230286ec0800a000c00011814074028dd000600008c0a05701415800300002a08c0a0101880018000150286e40980a022c0000a0030040dc070006000054118140206e0003000046050011b701c0018000150280400b8c3000c000ce03a0200286580060000600a01000405c00300002a12c0800800030580001536c05008006000c000118141fa05c070006
  | 6, 2, 6 => 0x540a01301404460b00002a00ce1810014001800023028008051c2000c000248150460402309a6000178018100140382eb0000463cc0a00202e001800015028040e08cb000c0001181400405ce00006000054df803020018003000046050010170dc0018000150300500808f000c0000a80337c1582680060000540a1bd01403808b00002a00c0800a09a0018000150060e02180a000c0000a8030200f4070006
  | 6, 2, 7 => 0x8c0a0020c20ac00300002a08c0a01008c10580001504605016839000c0000a8140201a40001160007201181400404800300002a00c0806801c0018000230280e80100a000c0000a82302871c0f8006000054018100b000060b00002a050e304301410580001500604c0504d000c0000a814020028e28006000054838100142680030000060080b80e196001800015046050081c4000c0000a8180284c8050006
  | 6, 2, 8 => 0x8c0a002014184003000046050010173a0001800023028008051cf000c0000a8230280641c800600008c0a0020147380030000060400507f0002798000030200280707f082c0000a823028040e6800600008c0a00202e73000300002a08c0811813400180001500672c0800a000c0000a0100ce0386580060007280181000c03800300002a08c0a002392001800015006040a302f000c00011870028040090006
  | 6, 2, 9 => 0x540a010014038e9b00002a00c08006056001800023028008cc82b000c0001197f00402815821600008c0a08a01400022b00002a748018100240018000490460500b80e02cc000830030200283f80060000540c01402020c00300002a00c08046000045800015046050080b0000c0002f0140200180705d6000054118140201a00030001620500801701c079800023028008050003a2c000118140200b4770006
  | 6, 2, 10 => 0x509684701403822b0000461800800e05e17d80004902a08c0a010296c00011814004028ed000600008c0a0020560d80030000460d40800a056079800015046050081d9000c0001180202e1344d00060000540181000c07400300002a0400300e3b00018000232521800800a0bec0000a823028008eb80060000540181000c75800300002a08c0a0103aa001800015006040051d4000c0000a00204a028158006
  | 6, 2, 11 => 0x500180200c0ac0030000340500100a0560018000490460501d01005ac000118030040280705f600008c0a1de0040280030000460500500e3ba0018000230280e8081dc000c000118de00402815800600018c0181000c0380030000920540181000c3058000150760400300e000c0000a9db0060400500060000541181425c0288f300002a12c0800801c00180002306a0e80800a000c000118600200282f9b56
  | 6, 2, 12 => 0x540800801c78c00300002a0500980a01c045800015006040051e2000c00001802014038f080060000541180302051c003000046050010120fe00180004902a08c0a002032c0000a8140200b4658006000054118920200480030000460500107605600180002302815c0800a000c0000a818028040b900060000540a01004e11800300002a08c0a0103c0001800023028008051df000c000018ec020018070006
  | 6, 2, 13 => 0x720018020141340030001680500801701c045800015020028ac84d000c0000a8a10280401780060000540181001c16000300002a12c080a701c001800015030050081e4000c0001187002804062000600000c0800603e1fc0030000460500106605600180004b0280405300e000c000c90230c0040aa80060000540c01005e2680030000286300100a0560018000490460500808a014c00011814074040758006
  | 6, 2, 14 => 0x50b58100141fc00300002a11cbe80a01c115800015028040f301f000c0000a8030fc04005000600008c0a03a31002822b00002a00c0800a0600018000150287940800a000c00024815006040050ca600008c0a00201419800300002a0600181002e0018000230280080300e0bec0000a823006040aa800600008c0a0ec0ac07c00300009205411814020595800015046040a189a000c0000a823028040828006
  | 6, 2, 15 => 0x540181000c37400300002a00c0800630c001800015046050f681f000c0000a8230060402100060000540180219a03800300002a08c7501008c00180001400600805030000c000118140201543f8006000054118140207b0003000046050011eb0140018000153d400c0800a000c000f48230280080500060001240a803020028f4300002a6440a01000c0018000140040ac178cb000c0000a9e7028040050006
  | 6, 3, 0 => 0x540a00a3e203808b00002a08c0a0fd02400180001504604063826000c0000a818028040570006000124118140040381b300002a08c0a0103e07bd80000300405c1b80e000c00011835020028c301e60000540181002e3f800300009208c0a00202e09980001503005005039000c000f70141400400500060000540c01002e3180030000920540181000c0398000230280e80802f000c0000a803070040030006
  | 6, 3, 1 => 0x8c0a01008c1fc00300002a00c7180601c001800023028008051f7000c000118141700080b8006000054118140200040030000040281589a196001800023028040fb036000c0000a8230280400b882600008c0a00202e7d40030000920680a00201403980004902a05008012196c0002482302824c0100a60007d00a00202e0380030000460500801f3e600180001504600c3a01f000c0000a803020028f90006
  | 6, 3, 2 => 0x8c0a00217e1b800300002a08c0a0690720018000150b20400300e000c000248150300500100a600008c6f81400405c00300002a00c0100619400180004902a00c0504d072c0000180201405c2680060000540181000c7ec00300002a08c0a0100242098000232200e88780a000c0000a8230284482b00060000500101726e32c003000046050011fa05e0018001f90bc05008046000c0000a8033f0018070006
  | 6, 3, 3 => 0x1240a82327204004300002a00c0800a40800180001504600c23039000c0000a03a0140e465800600008c0a0024060ac00300002a08c0a20204c00180005e028040050cf0bac0000a8230288040f845600005401810400018003000046050010173fe0018000230060e808006000c0000a823028040ff0006000054fe80302001800300002a2480800609a00180001504605009120000c0000a9fc0204c0050006
  | 6, 3, 4 => 0x540181010603800300002a08c0a06107200180004902a8200800601cc0000a8031fa02826800600008c300100140ac2fb0000460500703602c00180000302081c0707f000c0001181400405d03000600008c011a802e03800300002a00c1c0102300018000150460402306a000c0000a8030203e426800600008c0a01704c05800300002a00c0800635e00180001500604003205000c0000a00202e33c658006
  | 6, 3, 5 => 0x55078140200280030000bc050680100141758000231420500100a000c000118100242683f800600005411a0e0200280730000460500120d0560018000230288300500e000c0000a8140201a46580060000540181020813400300041600c0800605600180001a02802807016000c0000a8230280410500060000548c80a09a0e400300002a8240181000c0018000230285400800a000c0008a0030200180701e6
  | 6, 3, 6 => 0x540180a09a48000300002a0403b00e0d40018000230282a01582f000c0000d0602640280700060000540c014014058003000006018070390fe0018000230280090a017000c0000a8230283542300060000550981402002800300002a00c3b00e07200180001504605008083000c0000a0d000405c65800600008c0181015c1fc0030000920550900302002980001502804023211000c0000a803020029080006
  | 6, 3, 7 => 0x540c01413202800300002a0610b8100140018000030740700800a000c0000a8230900400400060001240a803020028a33000092054118030204d9800015006040030002a4c000118140202280b80060000540181c00402800300009208c0a00202e135800015006040050db000c000118140208580701e600008c0a00201433c2fb0000200180706a0fe0018000230280080b80e0bac0001181442a008050006
  | 6, 3, 8 => 0x1240a81802804017b00002a00c0813a09a0018000230285b40100a000c0000a8df0060400504160000541181402087000300002a08c0a0104360018000150060400b8ca000c0000a81404a02807024600008c0a01002e86800300002a5700a0430240018000150200190c80e000c000118e702002826821600008c0a00202e0006cb00002a08c0a21801411580001502809c0f839000c0000a823028040b90006
  | 6, 3, 9 => 0x540181028013400300002888c0800a01c0798002220280400507f000c0000a82302804110800600008c0a00204c0d800300002a08d100100140858000150460500821f000c000588140200280f81e60000500101704003800300002a08c0a01043c00180002302804005077000c000c90230c00400900060000540181000c09800300002a08c0a01043a0018000230283400100a0bec0001185e028008230006
  | 6, 3, 10 => 0x8c0a09300405c00300004605001017000305800023028008030bb000c0002f0de00402807000600008c0a00201400113b00002a00c0800644c0018000180280403487f000c000118140045cc070006000054018100580380030000460d40801701c0798000030200080302b000c0000a00204a05c0700060000541180302004800300002a00c0800a44a0018000230281b43600e000c0000a814020890050006
  | 6, 3, 11 => 0x8c018020140007fb00002a0502180a0823058000230280e80814f000c0000a8230280405700060000540a0100cc32c00300002a08c0a0100148a980002302805c26816000c0000a8102fa028f900060000544901000c07c0030000920545081402002980001508e0280709a08ac00011a29028008050006000054118140208a0003000092054118140201e980001504605001147000c0000a8b1028040090006
  | 6, 3, 12 => 0x8c0a0020148c400300002a0400b84d0d40018002300460500100a000c0000a00208e05c070006000054fa01000803800300002a08c0a11245e001800015006008030cf000c0001181445c008050006000055168140200284c30000460500800a1dc0018000150460500822c000c0000a9390280401380060000540a01000c89400300002a00c0b84d0720018000150060e00100a000c0000a810456028638006
  | 6, 3, 13 => 0x8c0a23b00402800300002a08c0a0104740018000230060405301f000c0000aa390280400500060000540181006e3280030000460500808a1ac0018000230e005008172000c0000a8140208e065011600008c0a00246e0380030000460500100a46c001800015006040ad04d000c0000a8230280411a80060001240a0020140ac65b0000460511a00a0560918000231e60500800a466c0000a823028041190006
  | 6, 3, 14 => 0x541181402011919b000046050010060003fd8000150066d02b00e000c0000a8034840400500060004a40a00202e32c00300002a5700181002400180001500604005241000c000118140049000700060000551f81000c0380030000460501d0101b40018000150460503a1cc000c0000a82302051c0002160000541181047c07c0030000bc0500800e05e17580023d0460500800a01cc0000a823478028070006
  | 6, 3, 15 => 0x1241181400405c0fb0000bc0400500e1341758000b40060400300e000c0000aa450280400500060000540a00a07230c0030000460500101701c00180001520e05008017000c0001181407438c050006000054ce01048832c00300002a08c0a0bd1000018000031a00e808006000c0000a823028041218006000054018d000401800300002a08c0a0102160018000150060080500e080c00011814004028130006
  | 6, 4, 0 => 0x8c0a0022740ac00300002a1e00800a09a0018000231ce0400501f042c0000a8030200182680060000540a00200c038203000046050080124960018000150460500824a000c000118140200292480060000541180302073400300002a0502180a01c10580002302892001017000c0012381502811c0500e60000540c01402015400300002a41c0a0100240018000230280e8169a9000c0000a823028041230006
  | 6, 4, 1 => 0x540c0140201180030000460500100a26800180002302804096812000c0000d014004028268006000054118140241d000300009208c0a0100241fd8000230282e00108f000c0000c1ea0280080500060000500502b02c32c0030000460500100a0be6d58000230280080702f0bec0000a8230060403400060001240a8230280412630000460500104d06c0018000232520500100a0bec000118350200282681e6
  | 6, 4, 2 => 0x552901402011800300002a0502392501c1158000000060e808006000a0000a823028008bd8006000054018380200bc00300002a1200181001400180001502804009251000c000118030ae040050006000054e90030202b800300002a00c082500140018000150460502b24f000c0000a8030200180024e60000540181049a03800300002a00c0800a09a17d8000150300500811722cc000118140201540001e6
  | 6, 4, 3 => 0x546f80300c0e400300002a1200a01000c00180002302815c2b01f000c0001181400456815800600008c0a057020018003000046050540da05600180001512401807039000c0000a82302051c4d00060001c00a01001432c00300002a9580a0100d200180002302800805255000c0000c0140200283f800600005411a540200200030000461800801701c17d8000f3028008050cb000c0000a823028041298006
  | 6, 4, 4 => 0x54118140046380030000461780a00203200180002302821c0800a000c0000a8140200b06780060000540180a0e81340030000460501d0103140018000151be0400306a000c0000a8a10280400b8006000054018104ae0380030000002840a00201400140001502800c08069000c0000a81802005c4d0006000054118140205c841300002a08c0815513400180001a0280085f80e000c0000a991006040030006
  | 6, 4, 5 => 0x540181000c0c00030000bc0500800a0561758000150464292d80e042c0000a8180200283500060000548300302002800300002a050081361960018000234b405001017000c0000a84b02031c0700060000540181001432400300002a4a40180200c0018000230280e80800a4b2c000118030040281580060000540c0030140e40030000460500100e4b00018001d20060080b80e000c0000a8180204c0050006
  | 6, 4, 6 => 0x8c0a0104be0280030000460e80800a18e0018000150465fc08046042c0000a8141a00401600060000540181006e33c0030000462480101701c0018000230280400b9c2000c0000a939090040040006000404018020141340030000bc00c5c0020140018000150460512f25d000c0000a823028048dd00060002c40a0020140ac0030000460505c0174b80018000030040180702b000c0000a8230201084d0006
  | 6, 4, 7 => 0x8c0a00200c07400300002a08c6f01008c0018000230280e80825b000c0000a8100143f835000600000c0826101c1fc00300002a08c0a0020240018000230280403087f000c000118141fa05c67800600008c0a00200c0ac00300002a0600a0060720018000231be00c01017000c0000a80302001807085600000c0100a01c00130300002a00c050fe0720018000230280e808017000c0000a8180143181c8006
  | 6, 4, 8 => 0x500800a01c9940030000461800800a09a17d80015c0060080502b000c0000a8031a00401b8006000054118140e80393230000460e80800a4c60018000230280080f836000c000118350200280f81e60000540181007a33c00300002a00c0800603e0018000150280081600e000c0000a81a0280402300060000540c0141aa02800300002a6400181000c0018001190200282687f000c0000aa62028040230006
  | 6, 4, 9 => 0x8c0a0900200280030000469ac0100a0560018000150060081b80e000c0000a8032640180700060000541183502004800300002a00c080064d40018000230e00513480a000c0000a8142d604005000600008c0a01014c73000300002a00c080064d000180001500604005267000c0001183a0200184d00060000540a00a01c99808b0000460501d0100142c980001a0280080501f000c000118140040281585f6
  | 6, 4, 10 => 0x541180302020c003000046050080660fe0018000140202981380e22cc0000a81402002865882600008c0a09002602800300002a050fe0100140018000150460503a0001b2c000118140042980f80060460500111103e0000f38000bc0600a00201400180001402009c0f87f000c0001181400405cba8006000054018d00200f40030000460500108f0003058000231e60505400a000c0000a803020019360006
  | 6, 4, 11 => 0x9c00a82302804005300002a00ce180201400180002309c0400500e042c0000c0141ce0400500060000540802c01003800300002a08c0a26f07200180001504605054046000c001370030040280700060000542581001033c0030001ce0400500e1960858000230280e80826d000c000118140203380f8006000488248230280080bb00002a00c680100d00018000150060081e80e000c000118140040280009c6
  | 6, 4, 12 => 0x541190f0149d860b0000920541181026c2698000230280080b909000c0000a81000c1a8000c160000501d2750200280030000460501d02d07200180001504605008009000c000118140200293a00060000540a01004e37400300002a0402309a1960018000150060181c800182c0000a823006040b90006000054118140209cc003000046180080bf01c17d80001502802807272082c0000a8030209c4070006
  | 6, 4, 13 => 0x8c798144f40280030000920541181402051d8000152520500802c000c0001181400423c070006000054018100149e40030000460400500e4f00858000031aa0180707f000c000118141140281c8006000054118140041a00030001620500800a19207980001504605085046000c0000a84b1a0040040006000648118140040480030000460500d8100140018000230282a00b82b000c0000a8140209dc070006
  | 6, 4, 14 => 0x54018100140013fb00002a08c0a0104fc00180001500602865039000c0000a82342e04005082600008c7981400415400300002a00c6e01000c00180004902a5440a010014c000118103500280701e60000540181040e03800300002a00c081a009a0018000150460500827d000c00011a090060080500060000542580201003800300002a00d3e0100140018000230040285d89a000c0000a8180280413d8006
  | 6, 4, 15 => 0x540a04702e03822b00002a08c0801f50200180005e00600805000182c0000a8140201186180060001240a8180280400bb00002a040050ca0d400180004902a08c0a0102aac000118140040bc000ff60000541191021e0480030000bc3787180a01c001800015028040a58cb000c0000a8230287c46500060001240a8030700400530000060e80800a00c00180000002a00c08068000a00011814500040050006
  | 6, 5, 0 => 0x6700100a05632c00300002a0400300e0d40018000230c00400501f0bec000118350140381c81e600008c018100143b80030000460080b84a01c0018000230280401101f000c0005081400402815800600008c948141fa05c0030000463cc0a00208c00180001500601807039000c000118e7020028ab8216000054118030202b800300002a08c018100148a980001525200c08037000c0001181450405c0f8006
  | 6, 5, 1 => 0x5411814020a1c0030000461809900a01c17d80001503005008286000c000248150060080300e600005402814020028003000092054118140e807d8000230280e808058000c0000a80302013417800600008c0a00a056a1400300002a37c018100d200180002302800805284000c0000a9290060401e80060000540181050603800300002a050081651960018000150280481c8cb000c0000a803004028180006
  | 6, 5, 2 => 0x50080250140380f30000460400502201c0858000150460505e856000c0000a8232720201c800600008c0a28a02004800300002a5700181015c0018000140200281000e03cc0000a8f2028238050006000055110140200280030000bc00c0100a01c00180001400405c130cb000c000018810200280700060000540a010058a24003000046050010170aa001800015046050081c1000c0000a803020a20030006
  | 6, 5, 3 => 0x8c0a0570200bc003000046050010172580018000b41d40400500e022c0000a81402009c13000600008d4600201403810b00002a0600a0100141758000232320e80800a000c0000a803020a2c6500060001240a8230281181cb0000460500101708c0018000150964a408008000c0000a8230203584d00060000540c0140201a4003000046050080a601c99180001500607008017000c0002f014020028070406
  | 6, 5, 4 => 0x8c0a00202e0382fb00002a08c0a01005a0018000150460500800a522c0006f8030200183f800600005548003020028003000358050010060560018000230280087582b000c0000a80302002065000600008c0a03a02023c00300002a08c0a01051e0018000920200180707f000c000118141f0008050006000054118142300e400300002a00c0800a51c00180001503000c08046000c00146803004028070006
  | 6, 5, 5 => 0x540181000c55c0030000bc0500803701c17580001500604005000528c0000a80302029c6500060000540800a28c1a800300002a79c0a01005e00180001500604005000064c000118143f00dc0700060000542401001426800300003000c0800a0fe0018000230ae0400509a000c0000a8030200c01780060000540c01008c3180030005260500800a01c00180001504605054019000c0002f0140200282ea926
  | 6, 5, 6 => 0x541181408c4800030000461800500e07217d800015006008050db000c0000a8230280394b00060000540a01000c0004c300002a0600a02f07200180002302800805241000c0000a8030200dc0e8006000728018100141340030004260501d01001400180001509000c08006000c0000a8030700400b80060000540181006e0ac00300002a08c0a01052a0018000230280081b8ca000c0000a823028008418006
  | 6, 5, 7 => 0x1240a8140200b00730000063b00800a09a00180001514205005039000c000118020140ac4d000600000c0100a01c07808b00002a00c0800a53a0018000150300281c89a000c0002481504605008012600012c0a03a02002800300002a00c0829c01c00180029b0060400500e000c0000aa9a0060400500060000540181007a0ac00300002a00c0800a53200180029802a08c0a01052ec000018100143f83f8006
  | 6, 5, 8 => 0x8c0a0020141342fb00002a00c0804401c0018000230060e808012000c00024823028008050ff60000540a01028632c0030000340500125701c00180001504600c01012000c0001180300401815800600005411814020a8400300002a08c0a01054000180002300405c4d1f5000c0000a8142d60414f80060000540181000c0004f30000460500101726e0018000150060400329e000c0000a82318e1d00f8006
  | 6, 5, 9 => 0x54298030200180030000920540181007a039800015046050082a6000c0001181400402877000600008c0a002014a9400300002a00c0806901c001800015046050082a4000c0000a823028040280006000054118140042b80030000460501d00a07200180001502811c051f208ac0000a8180280415180060001240a8030200dc07300002a051510100140018000140040180701e022c0000a818028040050006
  | 6, 5, 10 => 0x540a275020028a9300002a0600a27a0140018000150281b40500e022c0001181400405c0c800600008c0a0020240b4003000046050010bf01c17d8000230280095400a000c0000a82354e0400400060001780a0100140c02eb0000460500b83f01c0018001140460500801203cc0000a82306a0411400060000540c0142140280030000460500d81009e00180004902a00c0800a09ac0000a8230a80400b8006
  | 6, 5, 11 => 0x54118102e426800300002a00c0100609a00180001504605008064000c000e401802800805000600005411814020aac0030000bc0500800a03e175800015096040040dd000c0000a82322043cb9000600005411814020aa800300002a08d5381014e001800015046050082a9000c0000a80302098407000600008c0a00200c0c000300002a2c40a01008c00180004902a08c0a0100d0c0000a814038040050416
  | 6, 5, 12 => 0x8c0a0105601fc00300002aabc0a010024045800015046050080460bec0000a01002432c3f80060000540181009a46c0030000464e40a00202e0018001140060400504d03cc000118140040295700060000541190802071000300002a08c0a10a01447980002306a0080b80e000c00011814004ab407000600008c0180211e03800300009208c0a0570200298000150060411282f000c0000a803020029560006
  | 6, 5, 13 => 0x5401ab40200180030000460500114e01c0018000235660400509a000c0000a8d7030040040006000054258104000200030000300500100a0fe0018000230280082300003cc000118140040280f85f600005411814020198003000046050010171780018000235640500800a000c0000a81005831c0700060001240a80302002818300002aac40a01001400180001504604063812000c0000a8031a0018d48006
  | 6, 5, 14 => 0x54018d500c03800300002a3cc0181000c00180001502811c0510008ac0000a01006e0380f01160000540181000c1b800300002a00ce301000c001800015006ae008006000c0001181014c31c0f80060000555b8140201a000300002a08d5b0100100018000000060081b80e000a000119390200203f800600008c0a0fd02e0980030000920540c0140140e58000150300400528e000c0000a818028ad4050006
  | 6, 5, 15 => 0xc1d01001400008b0000460501d0101a8001800015046050a1046000c000118140740080b8006000054118140205a40030000060415d80e0fe0018000150300507e80a000c000118140740400504160000680a0020141b80030003280600a01002e001800015006040032ba000c0001181400402815840600008c0a01b02046000300002a08cce01048800180001502800c08118000c00011814004ae4070006
  | 6, 6, 0 => 0x540193800c0380030000460500102b2360018000230280e80816c000c0001181414c0fc0f800600008c0a002014afc0030000460500801757c00180004902a08c0a010414c0000a8140200b02680060002c40a01001407860b00002a0513a81002400180001504605008072000c0000a823028040072bd600000c0800a28c1fc0030000460500502b02c0018000232100080502b000c00011abc0200280701e6
  | 6, 6, 1 => 0x8c0a05702015800300002ab0c0a010014001800023028040cb01f03cc0002481504605008172600008c0a00211e33c00300002a08c0a010584001800015046050232c1000c000118700280400500060000540181006e1340030003202840a002014001800015338040230cb000c0000a8142d6008050006000054118030200b40030000300500802f0fe0018000230280080bac0000c0000a03a020028138006
  | 6, 6, 2 => 0x54018380140e400300002a08c0a01026c0018000230283400108f000c0003180302002920800600008c0a01001e03800300002a00c0503929a0018000b10280400500e03cc000118ea074040050006000000018020140c0002800092054118140208718000150460400500e588c0000a8030200f426800600008c018020560bc0030000460507600e45e0018000230040dc0709a000c0000a8480280402b0006
  | 6, 6, 3 => 0x18c0a04301403820b00004639c0800a042305800014020028071e10bac00011ac80280080500060001240a823028040573000046008d400a01c0798000230280080bac7000c0000a8230280400680060000680a0b8004028003000046050010120560018000150060403b0fe000c0000a8230280400600060000541c0100141a800300002a00c030cf072001800015020028acac6000c0016285e0280400500e6
  | 6, 6, 4 => 0x540100601c1a800300002ab380800801c0018000150060401b830000c0001180217e0384d00060001780180201433c00300002a050081551960018000230280b808006000c0000a82300600857000600005401810014b3400300002a08c0a0105980018000230280096580e000c0000a8030202fc26800600005411814020b2807300002a00c0826705e00180001500634003039000c0000a823028041648006
  | 6, 6, 5 => 0x541191202031c003000030b400a0100140018000230040281809a000c0000a8030200dc0f8006000178018d000402800300002a08c080551340018000150460500800a104c0001181400405c6e8006000054118142640480030000280e80815a19600180001504600c08069000c0000a81402010865800600000c0100a06e0380030000460500800a59e00180002302804053046000c0000a823028040188006
  | 6, 6, 6 => 0x54258140200480030000460500120002e001800014074040030cb000c0000aad302804005000600008c7390a01403810b00002a0600a0020d200180004902a0600a01008cc0000a8140209106580060001780a0020140382030000464a40a00211e0018000140040940500e03cc0000a80302005c6d8006000b480a00206e03800300002a00c082381940018000150460402309a000c0000a8030201d9688006
  | 6, 6, 7 => 0x8c0a03701c0580030000bc00c0100e05e0018000150460516a074000c0000a8140580381c800600008c0a01002e3b80030000460500101700054980004902a05008136196c000248230060080502b6000054118140205940030000460500100a03c4798000230e00500800a104c0000a823260028228c160000549480300c0e400300002a08c0a0102960018000180280409680a000c0001181400405cd78006
  | 6, 6, 8 => 0x541181003226800300002a08c080c75b000180001509602007039000c0000a8100143186180060000540c035020028003000046050081470fe0018000235ae0500100a000c0000a823028040052d6600008c1e0140040280030000300501d01001400180002300405c07263000c0000a8230280416a800600008c0a0020cc03800300002a0401e80e0d40018000230282980f839000c0000a803150018070006
  | 6, 6, 9 => 0x1242f00300402807300002a050b581002e0018000150460500807a000c000118140ae0408b80060001240a80302013417b0000e041c0a01001400180001a0280e80800a000c0000180202e0180700060002d00181001403808b00002a0500500e5b6001800015030050c400a08ac0000a8030200296d000600008c0a00a06005800300002a08c0181026c00180005e028040051d00bac00011814004b64070006
  | 6, 6, 10 => 0x2c40a01001433c0f300002a08c0a0830720018000140202981381f000c0001181400405d6e80060000540c01000c31800300002a08c080c71940018000150280416e00e000c0000a0020140ac658006
  | 7, 0, 0 => 0x54118140200bc000ff70000541181022e07c4d00070000540c014020028178007000450588140200280701e7000054118140ae04005000700008c0a0d0514040050007000054118140208000300070001240a82302804005113700005411ae00280400500070000541192902862005045700008c0801701c2683f80070000000a8030200186500060000556f814020028070007000054118140204e96f0007000054119390200284d000700005411814020028d18007
  | 7, 0, 1 => 0x54118140203e426800700008c081300140383f8007000054118101d60384d00070000540a2e202002865800700005411814020018d780070000557081001403931800700005411814020028a18007000054119080200180700070000000a81408e02807045600008c0a01014c03817800700008c0a0100140880700070000542f003020028000c170000541180302005c000c17000000248150300500800a600008c9481402002853000700005411814310038178457
  | 7, 0, 2 => 0x541181402020c070007000abc1181400405c070007000054118141fa0282680070000540a0100140386585d7000054018d0038040050007000054118100142f04d000700018c118140200286780070006481181400403817800700005411814020b9007000700008c0a0025c605c07000700008c0a01040e0383f80070006501181402005c268007000648119290280080500070000540181001402026800700008c0180a01c0e43f8007000054118140700408c0007
  | 7, 0, 3 => 0x54118140200484d0007000b9c118140740400500070000545081402002815800700008d460140040280700070001240a814020028268cb7000054118f30280402300070000541181402e0981c8007000450118140200180701e70001240a8030200180700070000541192902804017800700008c0800a01c1a83f80070000557081000c0384d000700005411929020029730007000054118143320381c800700005411814020b940700070000541197f0140381c8217
  | 7, 0, 4 => 0x54118145d8444070007000054ce0100140ac6580070000541181402041026800700082c0a82302804009000700005411814020029758007000124118140204b40500e700082c118140200181580070000541181401c0d81c8007000055750030200280700070000541180302002800152700005411814020ba40700070000541181002e128070007000054118145d00400500070001240a8230280283a00e70007200a82302804023000700008c0a0ec020028678007
  | 7, 0, 5 => 0x540a00300c0381c800700008c948140209b43f8007000054118140200294200070000540d0140140381c80070000541181402002977000700005411810014268000ff7000054018100140386d80070000540a01001432c000d970006480a803020028268007000054118141260281c8007000054118140140e4000c17000054119970280401780070000541181402045c072647000054118de0140381c8007000bb41181400402807000700005411814006040570007
  | 7, 0, 6 => 0x54118140ec0381c8007000720118140040280f80070000540181001429c268007000054118140140397980070000540a01000c0397900070000500815a01c32c3f800700005411814020048001167000054ae01408605c0700070001240a8234240500800a7000054118100148640700070000541192902804178800700005411814020028002f0700008c0800a14c0384d000700008c0a0100040dc070007000054118140200397780070000540181000c038d48007
  | 7, 0, 7 => 0x8c0a1c60200283f80070001240a8230200284d1f570000541191021e038178007000648118020140384d00070000540c0140200286880070000541191025243c050007000054118145ec0400500070000541181001007c4d000700008c0a2b80200283f800700008c0a00232c05c07000700008c0a00601c0e43f8007000054118145ea008050007000054118145e80400500070000540a01000c0383500070001240a823028040051377000054118140205c8070007
  | 7, 0, 8 => 0x74811814004028158007000054118145f60400500070000540a18c0140381c8007000be811814020028070007000054119290200284d000700008c798140200283f800700005425814020028070007000b140a8230280400500e7000054118140141349000070000541181402011865800700005411af90280400500070000557c01403804005000700008c0a0100147003f800700005411814020028002f7700008c0a0100141b83f800700018c118141a0040050007
  | 7, 0, 9 => 0x557501402001807000700005411814020018001527000054118140380080500070000541181400402815800700005411814020038f2000700005411814284028c300070006481186002005c07000700008c0a0ec1a00400500070000540a0470140381c8007000054118030200281300070000540a0030201341780070000541181001c0bc4d00070000541181407404017800700008c0a18800405c07000700008c0a0d50140383f800700008c0a00a01c0580001e7
  | 7, 0, 10 => 0x5557803020028070117000054119a602804017800700008c0a01009a0bc3f80070007e4118140740400500070000541181402045c000d970007201181400423c07000700008c0a03a038040050007000bf40a80302002807000700008c0a03a0200281580070000541181402005c2a80070001240a8230280400514670000540a0105f80386580070001240a9290300500800a700000c0800a01c32c3f800700005411814004028eb00070001240a8230285080500e7
  | 7, 0, 11 => 0x1240a8230280410302f7000054118141b8040050007000055578140200286901170000542f0030200280700070000541180302005c070007000054119290060400300070000540a01002e098658007000054118141a0c040500070000558011902002826800700005411814020bfc07000700018c118140040280700070001240a823028008050c170000540a010332038658007000054118140200297f0007000054bf810014038658217000054119970200284d0007
  | 7, 0, 12 => 0x5411814020039830007000054118140208000f800700008c0a0100147303f800700008c0a0ec0040280700070000540a010014038f1800700008c0a00202e0100700070000541181460a0280700070000540a01001c0d865800700008c01810004028158007000054118d7028040090007000054118141700080b800700008c0a01060807c3f800700008d81814020028158007000054118140200298100070000540c17f02804005000700008c0826d01c2683f8007
  | 7, 0, 13 => 0x5411814020368678007000054118030200480700070000000a80303804005000600008c8801400405c0700070000540a01008e0288000070000540a00e05e0e4658007000054118030200291300070000546f01001403865800700005411b080280400500070000541180302096c0700070000541181402005c65000700008c0a010014c1c3f8007000054948140140e4658007000054118140201183f80070000002f0140200280705d60000541181402005c690007
  | 7, 0, 14 => 0x540a010014c306580070000541183a0200284d00070001780a00300402807000700008c0a00300405c07000700005411814020c2c070007000054118140204e82680070007e42f014020028e800070000545881402005c07000700005411814020029850007000055708140200282680070001240a823028040050cf70000540a010014c246580070000000a00202e03865800600008c0a0100147403f80070000540a0930200286580070000540a01001432c000c17
  | 7, 0, 15 => 0x8c0a00201407c3f800700082c0a8030200282680070000500800601c32c3f8007000054118140140e40011e700008c0a0106220383f800700005411b10020028070007000000318030200280700060000541181402002987800700008c0a00222e0281580070000540a0100ec0386580070000541181402005c23000700005411814020c3807000700008c0a0d5014c343f8007000054018100141344d000700008c0a00221e028158007000054118920200280f8007
  | 7, 1, 0 => 0x54118140140381c80070000541181402050026800700008c0a00a01c058900007000055578140200180701170000541181462804009000700005411929020018630007000054119a60200284d000700008c0800a09a2683f800700008c0a00201403989800700005411814020158650007000054118146240381c800700008c0a01002e33c0001e7000054118d70200200f8007000bf40a8140200180700070000541183502002815800700008c0a00202e038000c17
  | 7, 1, 1 => 0x8c0a01000401815800700008c0a01002e0ac3f8007000055468030200280700070001240a99c020028070cb700005411803004028678007000054118140200483100070000541181462c040050007000054118140202b807000700005401810014134001167000054118141c602867800700005411814020029128007000c54118140040280700070000541181000c31c0700070000546f8030200280001170000541181402065807116700005411a8c020028070217
  | 7, 1, 2 => 0x1240a8230283400800a700008c0a01001403877000700008c0a0106300383f800700008c0a0020140ac000217000054118141a00406d00070000540500e072268658007000054118140200298b8007000054118141f0040050007000054118144900281c8007000054118140200b007000700005411814020008090007000054118140201182b000700091c0a8230286200500e700005411814020020000d970001240a8230280280f839700008c0a00201405c0f8007
  | 7, 1, 3 => 0x5411814020c7cf200070000541181000c039318007000054ae00302005c07000700005411b1e00604005000700005411a3f02002807000700005411814020500a5000700005411b1d02804005000700008c94b1c02804005000700005411814014c6c1c80070000541181063402863800700008c0a0100042fc07000700005483018028040050007000054118140200286891e7000054118140140398c800700008c0a00218a05c070007000054118140203ac158007
  | 7, 1, 4 => 0x54118141a038c05000700008c0a002014020158007000054ae0140860f407000700005411814014c341c80070001240a8230280080500e700005411814014058000c170000541181402e1341c800700005411814070008050007000054118140040286e800700008c0a0100140483f80070000541181400436807000700005411814004028c3000700008c0a0d002005c0001e70000541181402005c0705f70000540a010640038658007000000118140040280705f6
  | 7, 1, 5 => 0x541197f0280400511e700008c018d007404005000700005411814310028158457000054118030209b4070007000054118140200280032370000540a01001432c0011e70000000a823028040a38006000054018100140399100070000541181402002807321700005411814004018678007000054118031a00080500070000546b803020028268007000124118140740400500e700005411814020a20050007000054ae014086028268007000450118142840280701e7
  | 7, 1, 6 => 0x541181464e0400900070000540a1be0ac0386580070006501181402005c0f80070000541181402056826800700008c0a00202e0380001e70000541181464c028070007000054119080200286780070000540a0100140386580070000541181402003992800700008c0a010014298158007000054118140203e40f8007000054118036480280700070000540a0a8014038658007000054118030200dc0700070000540a01001409cff800700005474018028040050007
  | 7, 1, 7 => 0x541181402005c898007000450118140200286781e7000ca8248230280080500e70004880a82302804005000700008c5a003020028070007000648118140040281580070000000a8030700400500060001240a8140200280f8cb70000540a1120200286580070006481186002002826800700008d9481400405c07000700005411b28028040050007000054118140200dc6500070000540c01402002800011700008c0a1be0740400500070000541197f020028ab8217
  | 7, 1, 8 => 0x541181403804017800700005411814368158070007000054118140200ac178007000054118140204100f80070000000a8180280400b80060000541181402005c8e800700008c5a0140200286900070000000a8030200186780060000540a01301403865800700008c0a010004028180007000054ae0230280400900070000000a823028040aa80060000541181402081996000700005411b1e028040030007000055958030200180700070000540a248020028658007
  | 7, 1, 9 => 0x18c118140200381780070001240a823028040178c17000cc00a82302804005000700034c1181402005c070007000054118141a00080300070001240a82306a0400500e700018c119290280400500070000541181402004889800700005411835020028c300070000541181400402807040700005411b2f0140399700070000541181402033c8d800700008c0a2ec02005c070007000054118030200f4070007000054118140200bceb000700005596803020028268007
  | 7, 1, 10 => 0x8c0a0ec020038178007000054119081a00400500070001240a8232720500800a7000054118100140399b0007000054118140140399a80070000540181000c03826800700008c0a0104da0ac3f8007000054118140200299a000700008c948141d80400500070000540a010014ccc658007000be0118140740400500070000541181018e0380f80070000541181402002800332700008c0a0d007404003000700008c0a00201403800331700005401810004028268007
  | 7, 1, 11 => 0x54119900c004005000700008c0a0b80200283f800700008c0a01025a05c070007000054118140200299c80070001240a8230280408b81f70000541181401407c900007000054118142240408b800700008c0a0100147d43f800700008c0a00a19e0e43f80070000540a0102b40399c00070001241181402005c0707f70000540a010014c34658007000054588140200282680070000540a01002e1346580070000541180a18e1d007000700005411814014cdc1c8007
  | 7, 1, 12 => 0x1240a8230280407580e700008cc8014020008050007000055a0003020028070007000450118141a00400501e70000500800a26e32c3f8007000054118140203acc300070000546b84b0200200700070000541181400480005000700008c0a33f0200280700070000541191021e028158007000054118140c00402300070000559f010014038658007000cf41181400402807000700005411814020cf007000700005411814020cec0f800700005411814020ce80b8007
  | 7, 1, 13 => 0x54118141a00408d8007000054118140140380b000700008c0a01003e0bc3f80070000540c0140201180700070000541190800402807000700005411810014268eb0007000055a1814020028070117000054118030200280024e70000541181468404005000700005411b410200280700070000541181c0200284d0007000054118100140ac4d000700005411803020028a500070000541181402045cff9167000054018100140380f01170000000a8031a0040030006
  | 7, 1, 14 => 0x5411814014039a380070000541181002e268fa8007000055800140141341c80070000541181468c0280700070000001180307404005000600005411814020029a280070001240a8230200284d0c17000054e90030140381c8007000d100a803020028070007000054018100140399c000700008c6f8140200283f80070000541181402005c9b8007000054118140200182680070001240a823028040050bc70000000a8230281d00f800600005411814004028d78007
  | 7, 1, 15 => 0x54118140040388d80070000540d01402095c07000700082c1181400402815800700008c0a0d00140e43f8007000054e9010014038350007000054018100140186500070000000a80300401807000600008c760100140384d00070000541180302001815800700008c0a0020140ac4d000700008c0184e0200280700070000541180302033c17800700005411814676039a50007000054118140200280034970006b02f014020028070007000055a4003020028070007
  | 7, 2, 0 => 0x54ae0030200f4070007000124118140200285300e700005411810014039a7800700005411814020029a700070000541184b0200200700070000541181469a0281c80070000541181402005ca3000700008c0a00208605c07000700008c0a0100147fc3f80070000541181428405c070007000054118140200280734c7000054118106960384d00070001240a823028040050ff700005411814020028208c1700008c0a01000423c070007000054118140204e80f8007
  | 7, 2, 1 => 0x7200a0020140386580070000600a0100140383f80070001240a8230280400401f7000d440a823028040050007000054118920140381c80070000541181422404004000700005411814020028ab80070000540a010014cdc6580070000541181402093407000700005411814020018a500070000540a01000c0380f0117000054118140200282685f70000541181400405c000c17000054118030202fc07000700005411b500280281c800700005401886020028268007
  | 7, 2, 2 => 0x541181402061817800700012411814074040050007000054118146a6040050007000055a9014020028070007000054119290280406d000700034c8a0230280400500e700008c0a0021e802815800700005557823028040230007000124c90230280080500e700008c0a01002e0000f0ff7000054118140209400500070000500800a19e32c3f80070000541199c02056807000700005411814020350000c1700008c0800a03e2683f800700005411997028040aa8007
  | 7, 2, 3 => 0x8c0a0020141340001e7000054118df006040570007000054118031a00401780070000541181402602807011700005411814020500b500070000541181402005c67800700005411991006040050007000054d10180280400500070000541181001431c67800700005401810014000088c17000054118df0060281c80070001240a8230280400702f7000054118140700401780070000541181402037417800700008c0a0100148183f8007000054118d70100381c8007
  | 7, 2, 4 => 0x124118140209b40707f70000540a010014039aa80070000541181402004867800700008c0a03a02002800152700008c0a03a020028d4800700008c9481402005c0001e7000054118146a80400500070000541181402096c678007000054118030200382c00070001240a82332e0500800a70000000a8230281181c80060000541181402002877000700005411814004028001527000450118350200280701e7000054118df020028350007000054118141a0040052597
  | 7, 2, 5 => 0x541181001433d3180070001240a82322043c0500e7000054ce01002e038658007000d60118140200280700070000506801001432c3f800700005474014020018000c170000540a01001409c000c17000054018100140380009e70000541180300403817800700008c6b81400402815800700005411814020d5c070007000054118141c60381780070000540181000c0381c800700005411814020d58268007000054118140203282c00070000541192902838c050007
  | 7, 2, 6 => 0x54ae0140860280f8007000054118380200284d0007000054118100143744d0007000450118140203ac0701e7000054118146b604005000700005411814020460268007000054118146b4028070457000055578141a00400501170000540a01069a028658007000054118100146184d000700005411b5902002807000700008c01802014038158007000054118143100402300070000541181402045c8b0d97000054118030200281800070000541181402e07c1c8007
  | 7, 2, 7 => 0x5411814020118001ef70000544901001403865800700008c0a0e70201440700070000541181000c33c4d00070000552b0230280402300070000541181402005c168007000054118141a00400b800700005483003020028070007000054118140200280035c7000054118d00200286380070000540a01000c000088c170001240a8140060400504d70001240a8230200280709a70000540a16b020028000c170001240a8230280e80800a70000540a043014038000417
  | 7, 2, 8 => 0x54118141f20381c80070000541199c02001807000700008c0a01025a028268007000055af0140200280700070004880a8230280409b000700005411814020028070417000054118141a00412d800700005411814020aa005000700005411814020039ae8007000054118140205680f8007000054118140141d02680070001240a82334c0500800a7000124118140200282687f70000541181402095c070007000054118140040281300070007e42f0140200280705d7
  | 7, 2, 9 => 0x540a3620860280700070000541180201431c0700070000540a361014039b00007000054118140200280035f70006501181402e0381c8007000054118140140e4ba80070007481181400405c0700070001240a8230060400300e7000055578140040280701170000546f803020028658007000054119290040286300070000541181402004816800700008c0801701c2680001e7000054118141a00400900070000546b810010038658007000054118140202fc0705f7
  | 7, 2, 10 => 0x1240a8140140381c8cb700005411929028040810007000054118140203500700070000000a8140201186580060000500100a02e038658007000054119060280400500070000541191002804023000700005411814020444130007000054118140208001780070000541181402007db20007000450118140200280f0ff7000054118140200bc00363700008c0a01000c3380700070000541181400405c07000700005411929028008030007000054bb003020028268007
  | 7, 2, 11 => 0x5411908020038178007000054118140200bdb50007000054118030200280f800700008c0a00200c038158007000da40a8230280400500070000541181400496c070007000054119292100400500070000541181402001818000700005411814014da01c8007000054118d002002931800700008c0a010014039b38007000054118146cc028070007000648118140140380b00070001240a823028040030ca700005411814020d940f800700008c0a03a02005c070007
  | 7, 2, 12 => 0x54118146d8040050007000054118d00200184d0007000054118140146a489800700008c0181000405c07000700005411814020118000c17000dac0a0020140386580070004882481504605005039700008d8181402005c07000700008c2f01417000805000700005411814020804071167000054119290281181c80070000002481504605008136600005401810014038000117000054118140206bc17800700005411814004048070007000054118142080381c8007
  | 7, 2, 13 => 0x5411814020dc00700070000000a929006040030006000054588140200280f8007000450118140200381781e7000dbc0a8230280400500070000541181402045c8b0c170000540a01002e07c658007000054118140200dc67800700018c1181402002815800700008c0a36e1aa0283f8007000054118ea020028000c17000054118140209b46780070000540181000c0380f80070000541181402635007000700008c0a010014039b680070007200a818028040050007
  | 7, 2, 14 => 0x8c0a00221e05c07000700005411814020029bb00070000541180302002934000700082c118140200ac1780070000540a11902002826800700008c0a00201403800260700008c0a0ec020028158007000054119290280408d800700005411814020029ba8007000648118602640280700070000540a223020028070007000dd00a823028040050007000dcc0a823028dc80500e7000054118d06e20400500070000541180201403931800700005411814284028268007
  | 7, 2, 15 => 0x5411814020ab4070007000054740140200180700070000540a01001409c0700070000541181402005c5d80070000541181402011863000700008c5a01402002867800700008c0a01002e0983f80070000541180200c0384d0007000000118140040285d800600005411814020029bc000700008c0a0103320383f8007000054118140202fcac00070000540a010014039bb800700008c0a00222e05c07000700008cbf8100140383f82170000541180302023c070007
  | 7, 3, 0 => 0x540a16b020028070007000054118140144241c8007000054118140200180f80070000541185302804005000700005411803020029360007000054118140200280017e70000540a0101f20386580070000540a0100ac07c65800700008c0a01001c0d83f800700005411814020029be0007000054118140200295700070000541199002804003000700005411b7b028040050007000de80a818028040050007000054118146f20080500070000541183502005c070007
  | 7, 3, 1 => 0x7e42f014020028000c170000540a0fd01403865800700005411b7d02804005000700008c0a0930200283f80070007e42f0de02002807000700008c0a00e05e0e43f800700005411b2902001007000700008c798140200280001e7000054119390280400b800700008c6f0100140383f80070000540c0140200286580070000540a01000c0380001170006500a01002e03865800700005411919020018070007000054118140200f467800700008c948140140e43f8007
  | 7, 3, 2 => 0x5411b1e02800805000700005411b8102804005000700008c0a00202e0380002170000000a82302804009000600008c0a0100ec0383f8007000450118100140384d01e7000054118141a00401b800700005411814020e0007000700005411814020154070007000054118141a004136800700005411814020029bf8007000054118146fc0280700070000500181000c0383f80070000541181022e31c0f80070000680a0100140383f8007000054118104b6038000217
  | 7, 3, 3 => 0x48824815028040050cb700005411814020028a380070000541181001c46c4d000700005411810014d940702170000541181402001934000700005411814020e1407000700005411814020039c2000700005494814020118658007000e0c1181402005c070007000054118140200bc001527000054118141700400c80070000540a0102080386580070000540a17602002807011700008c0a03a140040050007000054018d002002826800700005411814020039c10007
  | 7, 3, 4 => 0x5411814014039c4800700008c5a0141a0040050007000054118140200280f85f70004880a823028040053887000050c60100140383f80070000541181402005c5e00070000541181402005dc3800700005401810014038000417000054ae0030200280f8007000054118142740381c8007000000118140040285e0006000054119290204ec050007000055c30140200280700070000000a8140200b00700060000541181437c44407000700008c0a002014038180007
  | 7, 3, 5 => 0x5411814020019360007000054118140200288d00070000540a010014b60658007000055c500302002807000700008c0a0d0074008050007000054118142640180700070000541181002e268000c1700005411929006040178007000054118140049b4070007000050080470140383f8007000054118140200193500070000540c0140200283f8007000054ce010014134658007000a60248150460500800a7000054118d7020038328007000054118140201180001e7
  | 7, 3, 6 => 0x5411810260028000c1700000011814004028000ff600005411814020028aa80070000540a00a01c48065800700005411814020118070007000054118142800381c8007000054119390200200f8007000055c58030200280700070000541181402053807000700008c0a03a42e04005000700008c0a00202e020070007000054118141a00401e8007000054ae0140860286d800700005411814020028c68007000054118140201180011e70000540a0100143f8658007
  | 7, 3, 7 => 0x8c0a00201407c0001e70001240a8230280700800a700008c5a0140040280700070001240a8230280400502b700008c0800a14c31c070007046050080172220380001e8000054118ea02002807000702a08c0a01001007c00011800005411814020368158007000054118030140e4000c170000541181431005c0704570000541181402005c000ff70000540c0140200280b800700005401810014018678007000054118140200280038d700005411814020e30070007
  | 7, 3, 8 => 0x500800e05e32c3f800700008cc801400402807000700008dc981400402807000700005411b920280400500070000541181472202807000700005411b9002804005000700005411814020028e805d70000540a010014424658007000054118140200981780070000541199c0200289b8007000054118140204e88000070000541181402007dc7800700005411814020029c7000700008c0a01014c05c07000700008c0a0dc0202280500070000541181402045c071167
  | 7, 3, 9 => 0x8c0a03a0200282680070000540c0140200282b0007000054118ea0260280700070000541192902002863800700008c0a01002e0ac0001e7000e54248150460500800a7000054119290203181780070006481181400405c07000700005411b1e02002800021700005411814004028268007000054118142640280705f7000055ca010014038658007000054118141a0040340007000124318230280400500e70000000a8030200dc0700060000540181000c038350007
  | 7, 3, 10 => 0x541181438600805000700005411814020e6407000700008c0a0100141fc0011e700005408047260028070007000054118141c6028158007000000118141fa05c07000600008c018d50140383f8007000000118140202980f80060000541181402004800045700005411814020039cc0007000124118141d80400500e70000541181018e03817800700005411814020029cb800700005411814020e580700070000541181402045d6c0007000054119290280400b8007
  | 7, 3, 11 => 0x540a01027403865800700005401810608018070007000054119290280400900070000540a0102b4c2465800700005411814020e6c07000700005411810014039cd02170000540a0102b432c000c1700005411803020028688c17000054119290280412d8007000054118140209c407000700008c0a0a80140383f80070000541180300402815800700008c0a01b0200280700070000540a01001409d6300070000540a1be02009c070007000054118030200286d8007
  | 7, 3, 12 => 0x8c0a01025a0280f800700005411814004028a50007000054118100140984d0007000054119a2028040050007000054118140208e00739c7000054118140141d00f800700008c0a1120200283f80070000000a8030200282680060000541183b0040280700070000000a8030200f40700060000540c014020028000987000054018d0020028030007000054119970280400b800700005411814020ae40700070007e42f01402002807000700005411814504028070007
  | 7, 3, 13 => 0x540181001432c000c17000055578100140384d011700005411b9e0280400500070000541191021e05c07000700005411b080060400500070000541199c020028678007000054118142b40381c80070000541181001c0bd3180070000540a0102800386580070000400500e13432c3f800700008c0a0130140383f80070000541181402033c2c000700005411929020029318007000054118141aa028000c170000541181473a0400500070000540d014020028370007
  | 7, 3, 14 => 0x54118140200186d800700005411814740039cf8007000054118140200293c8007000054118141a00405f80070000541181002e0384d0007000054118146a63f4050007000054119290200184d0007000054118140740400b8007000648118600140381c800700005411803020c2c0700070000542581402001807000700000011814074008050006000054118350200282680070000540180201401807000700005411a540280400500070001240a823006040050cf7
  | 7, 3, 15 => 0x5411814020408eb0007000054118100240384d0007000054118102600280700070000541181407404009000700008c0a010014c343f800700005411814020e8c050007000054119a60280400b800700008c0a01002e1343f8007000054118140200216c000700005411814020018688c170000540a010014135d1000700008c0a10a0140383f8007000054118140040181580070000541181402010c23000700008c080020140ac4d0007000e841181402005c070007
  | 7, 4, 0 => 0x54118140203ac2680070000541181456804005000700005411814020029d28007000054118142840280f8007000054118030202b8070007000054118141b80400300070000542f0030200180700070000541181402081c070007000054118de020028e80007000054118147480381c800700008c0a10d07404005000700005411908020028158007000054118030140381c800700008c0a0100140388a800700008c0a00a14c0fc070007000054118140144807e0007
  | 7, 4, 1 => 0x540a01701c0e465800700005411814020029d4800700005411814020029d40007000450118140200281581e700005411b1e0280401780070001240a8230280e00800a70001240a823028040050dd700018c119080200280700070001240a8230280406d00e70000000a823028040340006000054118141a00402c000700005411814020028003a770001240a82302804005186700005411814020029d30007000054118140200280027f700082c1181400405c070007
  | 7, 4, 2 => 0x54118140200ac8d800700008c0a00202e038001167000054740920200180700070001240a823028040030cf70001240a8230063400800a7000055d681408602807000700005411814020eb00f80070000540a01000c32c000c170000000a803020018158006000054ae0030200286d8007000450118140740400500070000546f81802804005000700005411814020029d58007000054588140140381c80070000541199c1a004005000700005411b2d754028070007
  | 7, 4, 3 => 0x540a0102b403865800700008c0a0d007404017800700008c0a2340040280701e700008cbf8e70200280702170001241181402005c0701e700008c0a0021e805c0700070006500a8030200180700070000540a01000c038003b070000541181402005d60000700005411803020028800007000054119290280413680070000000a84b0200200700060000540a18c020029d7800700005411814020019d700070000541180201433c4d0007000054118140141181c8007
  | 7, 4, 4 => 0x648300100140386580070001240a8230060080500e70000540a010014039088007000054118140205800700070000540a01001432dd98007000054119190200286780070000540c0140c004005000700005411814310028268457000054118147640400500070001240a82302838c0500e700008c0a03a0200281c80070000541199c0040280700070000540181001c13417800700005411bb1028040050007000054118140040382c000700005494803020028268007
  | 7, 4, 5 => 0x54118141aa02807000700008c0a0e7020028000c1700008c5a014020038178007000054118147680400500070000549c848028040050007000054118f302804005000700005411803020a2005000700008c5a12902804005000700008c5a0140201b007000700005411814020028e000070000541181438c04005000700008c0a01000405c678007000000118140ae04005000600008c0a00a0560e43f800700008c0a0100146580701e700008c0a010014298268007
  | 7, 4, 6 => 0x54118140fc0080500070001240a823028340080067000054118147700080500070000540181001403865800700064811814004028268007000054118df020029db80070000000a8140260280701160000540a01000c0388d800700005411b1e0200284d000700008c9e01402002807000700008c0a010014cdc3f800700005411814020029db0007000054c80a1028040050007000054119660200280700070000541181476a040050007000054118140207c0230007
  | 7, 4, 7 => 0x54118140140381c85f7000054118140ac039dd8007000054118140200188000070000540a010014328658007000054118e10200280700070000540a010014ee8658007000054118d00040284d000700005411bb902804005000700008c0a2ec0040281580070000540a010014348658007000054ce01001407c65800700008c6b81400405c07000702a00c083aa0140380001180000541181402023c6780070000000a8030200382c00060000540a0b8004028658007
  | 7, 4, 8 => 0x8c0a0104da1343f80070001240a8230280410000a7000bb41181402005c0700070001240a8230280080300e7000b9c0a82302804009000700005411814020029838007000054119191a0040050007000054118030200ac17800700005411810014039de80070000507398c0200280700070000541181006e0384d0007000054e902302804023000700008c6803a0200284d000700005411814020ef01780070004880a82300604005000700008cd1070028040050007
  | 7, 4, 9 => 0x5411814004029e1000700005411814020029e080070000540c0140201a4070007000054119900280080500070001240a823028040051af70001240a8230280400513670001240a8232100400500e700005411814020f000700070003a41181402002807000700005411814014039df8007000ef811814020028070007000c000a0100141343f800700008c0a0d00200080b80070000000a803020028180006000054118145d8158070007000054118140040296e8007
  | 7, 4, 10 => 0x54948030200280300070000541181402045c65000700005411bc502002807000700008c0a03a0200280f8007000054118100141344d00070000500800a05632c3f800700008c0a01069a0283f8007000054118141a00404780070000541191900402807000700005411bc40280400500070000541181007a0384d00070000540a01000c03865800700005411814020c440700070000541181478604005000700008c0a08102002807000700005411814020528178007
  | 7, 4, 11 => 0x541181402007de480070001240a8230280400711b7000054118140380400b80070000541181402043c23000700008c0a010014039e40007000125058230280400502b70000541181478e04005000700082c118140203681580070000000a8180280281c8006000054118140360400500070004880a823028040030007000000248150060400300e600000011814074040178006000055578140200281581170000540181000c03817800700005411814020039e30007
  | 7, 4, 12 => 0x18c1181402005c0700070001240a8230280400b8c17000055d68030200280700070000541181400423c0700070000541180302001826800700005411814270028070007000054118142c8040050007000054118030140380b00070000541181402005c0e80070006b0118140040281580070000541181402075017800700005411814020028003ca7000054118140204440f80070000541181402045c2300070000541181402005ceb000700005411814086028070417
  | 7, 4, 13 => 0x541181402005d638007000124118140140381c87f70000540c01431004005000700005411814020f34178007000000118140201183f8006000054118100145284d00070000540a00a09a0e465800702a0500181001407c000118000000118141700080b800600008de60100140383f800700005411814020a2c6500070007e40a8230280400900070000540a0100140386585f700008c0a0e70200280700070000541181402004815800700008c0a010796028070007
  | 7, 4, 14 => 0x500100a01c32c0001e700005411810014039e9000700005411814020f440700070000556f814004028070007000054118140201440700070000541181402002809000700005411814020029e800070000541190f014038002767000054118350200280f80070000540a0920200180700070000540a010014f3c6580070000000a8230284482b000600005411ac802804005000700005411814020029e70007000054118140200b407000700008c0a12d0140381c8007
  | 7, 4, 15 => 0x54119293380400500070000541181400c0380b0007000054118140144dc1c800700005411814020b2c070007000054119290280402c000700008c0a01002e07c3f80070000541181402002065000700008c0a0ec02015807000700005411814020029ea00070008c0248150460500800a70000541181019e0bc4d00070000540a0100140b00700070000546f81400604003000700008c0a0d501433c3f800700005411814020029e980070001240a823028040051527
  | 7, 5, 0 => 0x5411814014f641c80070001240a8230060400702f700008c0a01025a02880000700005488018028040050007000648118f30280400500070000541180a072268fa80070001240a82325200c0800a7000054118147b04c80500070000540a01001444c65800700005411814074028d480070000541199c0200381780070000540181000c344070007000e2c0a010014039eb800700008c0a002014038003d67000054018100140380039c7000054118147aa028070007
  | 7, 5, 1 => 0x5411814020f74070007000054118140145181c80070000541181001003800264700008c0a0100ac07c3f8007000055ee003020028070007000054118141a0040b90007000054118147b60400500070000540c0140060400500070000541181017e0384d00070000542f003020028678007000054118140200280009870000541181402011804000700008c0a0020140ac000457000054118140203ac0f800700005411814020029ed00070005701181400405c070007
  | 7, 5, 2 => 0x5411814020018ab8007000055f00140200280700070000540a00a0e80386580070001240a0100140386587f7000054118d00200bc4d0007000055ef814020028070007000054018100140dc0700070000541181440c0bc1c800700008c0a0d01aa0283f80070001240a823028040050267000054ae01408602807041700008c0c0140200283f800700008c0a0100145d43f80070000540c014020028000c1700005411814020f78070007000054118140200c0178007
  | 7, 5, 3 => 0x54118141702a005000700008c0a0fd01405c0700070000541181402023c5e00070000541181402005c6e80070007e42f0140204100700070000558001403804005000700008c0a0100142980f800700008c948140201183f80070000541181402005cc30007000054118140200dc15800700005411814020029f18c17000054118147c4040050007000054118143100280f84570001240a823252040050c6700005411814020029f0800700005411814020028072337
  | 7, 5, 4 => 0x1240a8230280412d80e70000541180201c0bc4d0007000054119290040284d000700008c0a01001c0d80001e7000054258140040280700070000542f0031a0040050007000054118147ca0401780070000540a0030200287f0007000054118141700400500070007e40a803020028268007000054118140200dc0e80070000541181402002820be470000541181401433c1c800700008c0a01002e0980001e70001240a8230280400b80e70001240a823252050080067
  | 7, 5, 5 => 0x5411803020028070417000054119a202804005082700005411814020029f4000700008c0a0e7020028440007000054118100140c04d000700008c0a0100143f83f800700005411be7006040050007000054018100140f4070007000054119a6020028eb00070001240a8230280400900e700005411810014269f3000700008c0a010014b603f800700005411814004038f20007000054118140040286d8007000054118030200294f000700008c0a03a020c10050007
  | 7, 5, 6 => 0x54118147d4028070007000054118140200f4158007000054118030140e4ba800700008c0a00a01c4803f800700005411b1e028040a380070000541191902003817800700008c0a3e90200280700070000000a8230280404180060000540181000c039db8007000054118031a00400900070000541181402007c178007000054118030200280009e70000540800a1347d46580070000541192923204005000700008c0100a01c0ac4d000700008c0a03a004028158007
  | 7, 5, 7 => 0x540a01000c039f70007000054118de0200280705d7000054119060060400500070000541181402023cd800070000540a14201403865800700005411814020fb40500070001240a823020028072637000ca8248230280400b80e7000054ce00a01c0e46580070000540a0107d80386580070000542f0030040280700070000541180300405c0700070000541181437c040090007000054118141c605c07000700008c948140200080b80070000540a3eb020028070007
  | 7, 5, 8 => 0x540c0140200280001e7000054118140209a01780070001240a8230200180709a7000054119290280404780070000540a00201432c000c17000055690140200dc07000700018c118140200282680070000000a8030200286d800600008c0a0104da07c3f800700018c118140200f407000700008c0a0100144243f8007000054118140200282e8c1700005411814020a700700070000540a01001451865800700008c0a0e702002807021700005411803020350070007
  | 7, 5, 9 => 0x541181001407c4d00070000540c014020028070007000054118140201184d000700005411bf3028040050007000054119900200284d00070000541191021e0280f80070000551681802804005000700005411814020fc80700070000000a823028040b900060000541181403804034000700008c0a0ec020028268007000fc4118140140381c80070000540a01040c0bc658007000fc00a8030200180700070000545881402002864800700005411814020fbc0017e7
  | 7, 5, 10 => 0x1240a82363c0500800a7000054118140208000b800700008c0a03a0140381c800700005411814126040308007000054118140200290300070000541181402002834000700005411810350028070007000fd00a8230280400500e700008c0a0102740383f800700082c0a82302804023000700008c0a36e0200283f8007000054118140202000f800700008c2f01407404005000700008c0a0d00200287700070000557c0230280400900070000540a01001433c658007
  | 7, 5, 11 => 0x5474014020018650007000054118100149a04d000700005411810014269fb800700005425810014020070007000054118030200180f80070000541181402005cd7800700008c0a01001c0d8f20007000054118030200280017e700008c5a0140da02807000700008c0a00202e03867800700005474003020018070007000fd80a8230280408b80e70000541190602804003000700008c0a3f50040280700070000540181001409c07000700005401810014018158007
  | 7, 5, 12 => 0x5411810014268003fc700005411814020039fd80070000000a82300604009000600005411814020664000c17000054119320140384d000700005411bfa21e0280700070000541197f020028108c170000540a010014039fc8007000054118140040288000070001240a8030200280704d70000540183802002826800700005411bf80204c00500070001240a8230280401b80e70001240a8230280413680e7000054ae00302002807041700008c0a0100140ac0b0007
  | 7, 5, 13 => 0x54118142d60400500070001240a823028041ff00a7000054118350140381c8007000054118f70200280f8007000054118102604e8070007000054118140142ec1c800700072011814170008050007000124118b40280400500e7000054118145c404005000700005411814020ff4070007000054118140200d8000c1700082c1181402005c1580070000540a0106b40280701170000540a0d0020028658007000054118100149b04d0007000054118140202fc158007
  | 7, 5, 14 => 0x5411814020368268007000054118140201182a80070001240a8230280401e80e7000054018100140382c00070000540a003020018000c1700008c0a0d000405c0700070000540d014020028000c17000054118140200280705d7000056010140200280700070006481181001403a0080070000001181400405c000c160000541181402003a00000700005411814020ffc0700070000541181405e0e4000c170000541181402005c002277000054118de020028000c17
  | 7, 5, 15 => 0x8c0a0100040283700070000541199c020028158007001010118140200280701e700005411814020410e8000700008c0a01000c1fc000c17000054118140200ac2c00070000000a8230280405700060000541181402002a01800700008c0a01701c0e43f80070000541181401433c0b0007000054118140201d8000c170000540a0020140386580070000540a010306038658007000054118140200180017e7000054119390280281c8007000054bf98c020028070217
  | 7, 6, 0 => 0x8c0a0d501c0bc3f800700008c0a0e70a402807000700005603814020028070007000054118141d60381c80070000540a18c020028000c170000541180302045c071167000054119290200bc4d000700008c0a0d50040280700070001240a8230280400900070001240a8230060400502b700008c948141aa0283f80070000540a01080c03865800700008c798140200080500070000540c01402010c050007000054118140200280f11e70000541181402002a028007
  | 7, 6, 1 => 0xc00118140740400500070000541180a072268000c170000541181481404005000700008c0a2ec00405c070007000054118140142f01c80070000541181402005d188007000054118141c602826800700005411814020344178c17000054118140040ac17800700008c0a0102b40383f80070000541181402036c1780070000541181402005c001527000000118140200287700060000541181402002a04800700008c0a01002e1340001e700005411814021020070007
  | 7, 6, 2 => 0x5411c0d0280400500070000540a0100142ec658007000054118140140e4000ff70000540a0030200286500070000540a0100140800700070001240a8030200280300e7000054118141a00280b00070001240ac0c0460500800a700005411814020008230007000054118146dc3540500070000542f0030200381780070000541181481602807000700005411814020028001ef70000542f1290060400500070001240a8230280400514a700008c0a33f1a0040050007
  | 7, 6, 3 => 0x540a0101f20b0070007000054258100140384d00070000541197f0200280702170001240a8230280400302b700008c0a0100143483f800700008c0a00201403a0900070001240a8230280406782f7000054118148220400500070000541181402002a08000700008c0a00a14c0381c80070000540a01005e32c000c170000541181481e0280700070007e42f0030200280700070000541181426602807000700005411814020bf007000700005411814021038050007
  | 7, 6, 4 => 0x541181402105405000700005411814021050178007000054118140200381b00070000541181402104c000c170002c40a0100140383f8007000054118020140ac4d00070000541181001c7904d00070000541181401007c1c80070000541181001436c4d0007000054119a20060400500070000541181402005c1300070000540a01004a02807000700008c0a0100143283f8007000054118140209840700070000001181400402813000600005411814020664070007
  | 7, 6, 5 => 0x541181002e31c0700070000553101402002807000700008c0a0100141183f8007000054118140e80380011670006940a823006040050007000054118de020028070007000054118140040182680070000541181402003a0b1167000054119290280281c800700005411814150028000c170000541192902005c6300070000541181437204c05000700008c0a0b80040280b8007000054118f521e0280700070000540a01022e07c658007000054118100143444d0c17
  | 7, 6, 6 => 0x541190802002826800700008c0a01000405c1580070000541181437a0280700070000541181082e028070007000054118dc0200284d00070000541181402089417800700005411814310028800457000054118142240282b000700005425803020018070007000054119080200f40700070000540a0030200180700070000540a0101d60386580070000540d0140200280700070000541181437c158000c17000054119190200281580070000001181400405c070006
  | 7, 6, 7 => 0xa8140860280704160000541181402106c07000700005411814020c5c1780070000541181402003a0d000700008c0a01000c0383f80070000541191001403a0c8007000054118140210600500070000540a01004e0380f8007000054119970280281c800700018c118140200280f8007000054118140201d807000700008c0a0350200280701e70000540a043014038088457000054118140200298600070006b02f0140040280700070006b01181400405c070007
  | 7, 6, 8 => 0x1240a8230280400705870000000a8030200182680060000541181402023c1580070000540a18c020028070007000054e90180280400500070000541197f2140280702170001240a803020028268007000055708100141344d00070001240a8230283400802f70001240a8230200286789a700008c0a0ec0200280f800700008c0a26d01c0e43f80070000540800a13432c000c1700005411814026028000c1700008c01810014c343f80070007e42f014020018070007
  | 7, 6, 9 => 0x54118140740281c8007000054118141a09a40500070006940a8230280400300070000500800a14c0386580070000546f8180060400500070000541183c02804005000700005411814020028678417000054ae0230280402300070000540a01001432c000ff70000541181002e0393180070001240a8233380400500e7000054118140201348d800700005411814020400178007000054ae01438c10c05000700005411814020198070007000054119a2028040030007
  | 7, 6, 10 => 0x8c0a00a09a0e43f800700005411814020350678007000054118140200280041f70000000a8180280402300060001240a82302804005030700008c0a0100140383f85f700005411ad702804005000700005411814014058af80070000541181400405c6780070000540a010014135790007000570018100140383f80070000541181483c040050007000054118140150741c800700005411814021070050007000054118d70281d00700070000541180a01c0e44d0007
  | 7, 6, 11 => 0x540a18c214028070007000e281181400402807000700005411803570040050007000054118140207ec2c00070000540181001433c0001170000541180300c0381c80070000541181402e8080700070001240a8231a00400509a700008c0a00202e03800045700008c0a03a0200287700070000540a01001c0bc6580070000541181026001807000700008c0a01000cc343f800700005494814020028658007000054018102b4038658007000054119a60280281c8007
  | 7, 6, 12 => 0x5411814020c480700070000541193902804004000700005411814150028070007000054118141a0040050417000054118140200280011e700005411c210280400500070004880a8230280401780070000541181402104c0700070000541181400c3281c800700008c9481400405c0700070000541181000c0383500070000540c01402045c05000700005411803020028e00007000054118108400280702170000541180338c0400500070000540c01402043c050007
  | 7, 6, 13 => 0x8c0a0d00740400b8007000054118141a00406a000700005474014020018678007000054118142240400500070000548810f014038658007000054118140200284180070000540a01001409c678007000054118140203680f800700008c381100280400500070000000c0140200283f800600008c0a01001444c3f80070001240a8230040280709a70000541181437c1580700070000541181422e1d0071167000055a40140200388d800700108811814020028070007
  | 7, 6, 14 => 0x72011814004028000c170000541181402002a120007000054018d0020028000117000124118140200080b80e7000054118141a0008090007000054118140040280009e70000540800a01c268658007000054118140260280700070000540c01402002800021700005411803020028e600070000541181400402807041700005411814846040050007000054118144900400500070001240a8232320400500e700005411803020c100f80070001240a8230280400501f7
  | 7, 6, 15 => 0x54118140043500700070000541190602800805000700008c0a00a0e80383f8007000054118141aa0180700070004880a8230200284d000700005411814020b64070007046050080170ac0380001e800008c0a01002e07c0001e700008c5a01402005c07000700005411814020018e0000700005612810014038658007000054118140200183700070000541181442e04009000700005411803020028e8000700008c0a0d00740400900070005740a823028040050007
  | 7, 7, 0 => 0x541181402005c2680070000541181401c0bc0b000700005411814020028b900070000541181001431c2680070000540a010014738658007000054118030040280f80070000540181000c038658007000054119290280280b00070000541181484c02807000700008c2f0141c6028070007000054118100560bc4d00070001240a8230280404780e70000540181001403808845700005411814020029998007000054118141c60280f80070001240a823028040052687
  | 7, 7, 1 => 0xa906006040050006000054118140200283705f700005411814020048b2800700005411814020018e600070000542f003020028158007000054118140200482680070000541181484e028070007000055a4003020038178007000000118030040281580060000541181402096c268007000054740141a004003000700005411b3e02002807000700008c0a00a01c0ac0b0007000054118140200298680070000540c01402002804000700005401802014038000117
  | 7, 7, 2 => 0x54118100141353180070000540a00201409c070007000054118ea02002867800700008c738030200280700070000540181000c0383f800700005411814020d381780070006480a818028040050007000054ce0100140397900070000540a003020028a3000700005411814020018e800070003a01181407404005000700008c0800a1347d43f80070000540d0140200283e8007000054118180280403480070010a0118140040281580070000541181402007c328007
  | 7, 7, 3 => 0x54118140210b00700070000540a00200c03800011700008c2f0140040180700070000541180a01c0584d00070000541181446802807045700005411892020028000c17000054118140040180f80070000561581402002807000700008c0a0810200180700070000540a01000c0380884570004a40c0140200283f800700005411c2a02002807000700008c0a1420140383f8007000054118140210a4070007000054740140040180700070000541181402045c679167
  | 7, 7, 4 => 0xa8230280080900060000001181400401815800600008c0a00202e0381b000700008c0a0100150c03f8007000054118140140e4eb000700005411c2f02002807000700008c0a01001403a1701e7000054118140204100705d7000054118140380281c8007000054119080200280f8007000000118140740400b8006000054118030200280900070000540181002e0180700070000541181000c1344d0007000054118140147c40700070000541181001426a168007
  | 7, 7, 5 => 0x5401c3402002807000700008c0a0e7020018070007000054118ea1a00400500070000541181402002a19800700005619018028040050007000054118140210c40700070000000a8030200180f80060007e42f01402002867800700008c38014020028070007000450118140200280f81e70000541181402083407000700008c0a0600200280705f700018c118140140381c800700008c0a00201405c000c170007201181400402807000700008c79814004028070007
  | 7, 7, 6 => 0x1240a823028040050db70001240a8230200381789a70000541197f0203e4070217000054118140209b42680070010e0118140040280700070001240a8232520400509a70000541181401403a1b8007000054258140200286e80070000541181001403a1b000700005411814004028c680070000541181001455c4d0007000054118140200285700070000540a01001403a1a80070000541181402007c8d8007000054118141a00408b916700005411814020658130007
  | 7, 7, 7 => 0x8c5a014020028268007000054118140203e4000c17000054118102600286780070000540181000c0380039c70007e42f0141a0040050007000054118140200381784170000541192902804005041700008c0a01002e0380002470000000a8142d60400500060000540a01022e09c0f80070000540a0102b44dc65800700008c0a00a03e0e43f80070000541181002e33c4d00070001240a8230280080502b7000054118ea0040280700070006700800a01c32c3f8007
  | 7, 7, 8 => 0x540a04301403a1e00070000540c014020028001167000054118140204d80700070000541181402002a1d800700005411b500280400500070000561d010014038658007000054119290280080b80070000540a010872018070007000054118031700400500070000541181405e0e4ba80070000541181437cd342b00070000540a0100140ac65800700005411803020028fa800700005411814020d34050007000054118140200101300070001240a85e0060400500e7
  | 7, 7, 9 => 0x541181001403a1e800700005411814020410000c17000054118de0204100700070007e41181400405c07000700005411814334028070007000054948030200280001170000541180302007c178007000054119100280400508270001240a814020028658c1700005411906028040178007000054118147645080500070000541189202002807000700008c0a01014c038001167000054018100144dc658007000054119290280406a0007000054118106ae0384d0007
  | 7, 7, 10 => 0x540a0102b433c65800700008c0a00201405c070007000054118140143741c800700040411860020028070007000054118141b40381c8007000054118140146181c80070000500800a14c09c0700070000541181402002a1f80070000541181402002a1f00070000540181000c0dc070007000054118d002005c4d00070000540a010470018070117000054118df0060400500070000541181433c0400500070000540181001c0bc00011700005076010014038658007
  | 7, 7, 11 => 0x5411814014480000c170000549481402002813800700008c0a01000405c13000700005411814020028fd00070000541181402003a2100070000541181402110407000700008c0a0d0074028d4800700005411803020028ff80070000541185902005c0700070000500800a03e32c3f80070000541181417004003000700005411814020018fa80070001240a823028040054407000054118d00204c00500070000546f80302001807000700005411939028040230007
  | 7, 7, 12 => 0x54118022600280700070000540181001433c6580070000541191902005c0700070000540d060020028070007000054118140200bc0017e70000540181001401826800700008c0a0ec02045c0700070000540c003020028070007000054118df02002863000700008c0a0100040381b0007000054118140200280744470000541181402003a218007000054119900280400b800700008c0a01701c0e40001e70000540a01000c4dc65800700005474129028040030007
  | 7, 7, 13 => 0x541181402003a24000700005411814020fb403000700005411814020028004477000054118140200480f80070000001181403604005000600005411803020029030007000054118140a40280700070000680a0100040280700070001240a823028040051007000054118140140ac0b0007000054118140209b623000700008c0a093020008050007000054118df02804003000700005411c450280400500070004500a803020028268007000054119080200286d8007
  | 7, 7, 14 => 0x540a038020028658007000054118140151300700070000540c01402000805000700008c0a0101d60383f8007000054118140204e8000c1700005411814020018ff8007000054118180280400500070000540c0140200282300070000001181400423c070006000054118141a00181c800700005411c4b028040050007000054118140203e4070007000054118140201580f800700005411c4a02002807000700008c0a0100151243f8007000054118147ea444070007
  | 7, 7, 15 => 0x8c0800a1341fc000c1700005411814570008050007000054118144000281c8007000054118140200dc180007000054118140204100700070000540a01000c33c65800700005411814280158070007000054018d0020028658007000054118100142680017e7000054019b40200280700070000540a0022b403865800700008c0a01022e298071167000054018100140387f00070001240a814020028070cb7000054ae0df00604005000700005411814020118000457
  | 7, 8, 0 => 0x54118030200280705d7000054118140146bc1c80070001240a8230280401582f7000054118ea02003817800700005557803020018070007000054118f302800805000700008c0a0ec020020070007000054118140201342c00070002c40a0100140380001e70000500801701c32c0001e700005411814020028070827000054119291d4040050007000054118e11a00400500070000541181438c00805000700005411814020019030007000488248150460500800a7
  | 7, 8, 1 => 0xa80300c0381c80060003a4118141a004005000700008c0a0e7020028678007000054118140140389000070000000a82300604057000600000011814074028d4800600008c0a1be00405c0700070000541181489e0280700070000540180201403865800700005411c4e0200280700070000541181437c1596c000700008c0a0100141fc000ff7000054118700280400500070000540a01008e4e80700070000541181089a0280700070000541199c020028268007
  | 7, 8, 2 => 0x54118147f00400500070001240a8230200281589a70000540a01006e038000117000056290140140381c80070000541181402e0e4000c1700005411b940200280700070007e42f0140200381780070000541181008c0384d0007000054118140200dc0f80070000000a81000c0383500060000540a0d002001865800700082c118140140ac1c800700005411803020028000d9700005411814021144070007000054118141a0041e0000700005411814021140070007
  | 7, 8, 3 => 0x5411814020568000c17000bf40ac540280400500e700008c0a00201514c1580070000540a00200c0386580070001240a8230280400304d70000555b823028040090007000054119a202804017800700008ccb8140200283f80070001240a823028028070167000054019880200180700070000000a803020134178006000054118140200180705d70000541181022e0384d1167000054ae018028040050007000054588140200280701e7000054ae014086028000c17
  | 7, 8, 4 => 0x54118140204f40700070006480d0600200280700070000541181402002a2b00070000541180302005c13000700005411814020018000d9700008c0a0d502e0383f8007000054118140140e4001527000054118140200f40f8007000054840100140386580070000542581402005c07000700008c0a0e71a0040050007000054118140211540700070006940a823028040178007000054118140204e80700070000541181402022c070007000054118020141344d0007
  | 7, 8, 5 => 0x7e42f0100140384d00070004500a0100140386581e7000054119290204c0050007000050018100141343f800700008c0800a01c2683f800700008c0a01000405c26800700005411814020c100900070006501181402005d9b8007000054118140141d0ff8007000054118140200206e8007000054118140044440f8007000054118141a004016800700018c118140200280704170000541181401515cba80070000541181421402884800700005411919020028268007
  | 7, 8, 6 => 0x54118140200280745b7000054118140208180f8007000054119a20200284d000700008cd30140200283f800700005411abc0200280700070000540a01001c46c658007000054118140204122d000700008c0a0e70040280700070000002f00300402807000600005411803020028000c17000054119a222043c0500070000541181026003817800700008c0a01061a0bc3f80070000540a01000c0380045970000541181402003a2c0007000054118141fa0299b8007
  | 7, 8, 7 => 0x1780a0100140380f0117000054118140040280900070006940a8230200284d0007000054118d00146a44d000700005458814020028000c170000545a01402002807011700008c0a0020140181580070000541181401403a2f800700008c0181000c0383f80070011782f0140200280700070000541181402023c2680070000541181402117407000700008c0a03a0200280b800700008c0a01001403a2e000700008c0a0021ca0280700070000541181402052c070007
  | 7, 8, 8 => 0x8c0a0570200280f80070000540181000c0386300070000541181402e0381c800700008c0800a61a2683f800700005411814020b8c0f80070000541180a18e0381c8007000054118140211880f8007000054118148c2028070007000054118140203940f8007000054948140205686580070000541181402002a300007000054c600302002807000700005411814490040a580070000000a81802804034800600045011814004028158007000054118140140981c8007
  | 7, 8, 9 => 0x54118141f00400b800700008c7381001403800021700005411814020038b2800700005401810014134350007000054118144b60381c8007000054118140207001780070000563201402002807000700005411814020fbc0700070000541185e028040090007000054ae0140860280700070000541181412604003000700005411814020018000c17000056318140200280700070000541181402009c0f80070000549481402002908800700005411814020028000827
  | 7, 8, 10 => 0x1240a823028340080127000054ae003020028000c1700008c0a0d54da0383f80070000540a01008e018070007000488248150460500813670006500a8230280400900070000000a8230280401680060000541181402005c8000070000541180a01c0e531800700008c0a0028ca02815800700008c0a01025affc070007000054e90030200287f00070000541181402020c2680070000540181001c0bc6580070000549480302002865800700005411814020568070007
  | 7, 8, 11 => 0x1240a82320c0500800a70000541181402007c2c00070000541180337c15807000700005411814020e9007000700005411814004028fa8007000054118030200280700070000541180601c0e44d00070000540181000c0380001e700005411814020730178007000054740140200382c000700008c0a0100ce0380004570000540c0140200286780070000541181402002a33800700008c0a4660140383f8007000054118140206580f800700005401810608028268007
  | 7, 8, 12 => 0x541181402045c15916700005411c6a0200280700070000542f0030200dc070007000054948180280403480070001240a8230060400501f700005411803224040050007000054118d50140384d0007000056348140200180f80070000549481001431865800700005411814020a5c0f80070000541199c0200280f8007000054118100147004d0007000054118100141b84d0007000056340140200280700070000541181402074017800700008c0a1420140380001e7
  | 7, 8, 13 => 0xfc01181402005c0700070000540c0141a00400500070000541181060807c4d0007000054118960280400500070000540a0100240386580070000541181402047c0500070000541181009a0bc4d0007000054118140200f46d80070001240a823028db00800a7000054118030260280700070000545881402002807000700005494814020018658007000054118034900400500070001240a803020028070117000054118e702002807021700008c0a00202e038130007
  | 7, 8, 14 => 0x7e42f01402002815800700008c948141ce04005000700008c0a0d00740281c800700008c0a01c0200283f800700008c0a0100140ac3f80070001240a8e80280400300e7000054118100147404d00070000541181402002a370007000054118144da0381c800700008c0a00201403a36800700005636014020028070007000054118030200298680070000542f0030200282680070000541181402001807000700005635814020018070007000054118100147304d0007
  | 7, 8, 15 => 0x540a01029202807000700008c0a01002e03a09000700008c5a0140140381c800700008c2f0020140384d00070000540a00201433c6580070000541180201407c4d0007000054118140141d0000c170000540c0140040280700070000541181449004003000700005411810014269e080070000540a2ce020028070007000054118140200286785d70001240a8230280400301f70001240a8230280400517e700008c0a0e70200381780070000540a12f020028070007
  | 7, 9, 0 => 0x5401810086018070007000054119390200200700070000558f01402002865800700005411814020029e7800700005411c6f0140381c80070000541181421401807000700008c0a01000405c0f80070000541181002e0ac4d0007000054d601418a028070007000000118020140ac4d000600008c0a00201423c070007000054119190200280f8007000054ae003020028070007000000248150460500801260006500a80302002826800700005411814020048178007
  | 7, 9, 1 => 0x54118140200288e80070000541197f02002867821700005411810014269470007000054118140200288980070000540a01006e038658007000abc118140740400500070007201180300402807000700005411810014564070007000054118100140ac3500070000540a0d00040286580070001240a823028040a700e70000541181402023c0f8007000054118141a00400505d700005411a6b02002807000700005411814014480ba800700005411810260028158007
  | 7, 9, 2 => 0x460500810f02e0380001e8000054118140200280716170011c4118140200280701e70000540a01007a038658007000054118141700401780070000540800a00c0383500070000541181400c0ac1c8007000054118140200bcfa80070000541181402043ca5800700005411814020048688007000000118140740281c800600008c0a0020140ac0002470000541181402003a3800070000540180a00c0381c8007000054118030200285700070000000a818028040050006
  | 7, 9, 3 => 0x54018100140ac65800700008c0a002014038900007000000248150060400504d60000540181001413417800700008c0a01000c33c3f800700005411c7302804005000700008c018d00200283f800700008c0a010014c3639000700005411966020028158007000720118140040180700070000541193001403800045700008c1a8100140380001e700008c0a0b8020028158007000124fc85e0280400500e7000054118140141d007000700008c0a0380200283f8007
  | 7, 9, 4 => 0x541180a19e0e44d00070000540a01001452865800700008c0a0101d60380001e70001240a82302005c0709a7000054118140208002300070000563b00302002807000700005411814020aec07000700008c0a01001403a3a80070000542f003020028180007000694248150460500800a7000054ce01001432c000c1700005411a120280400500070000540a18c0200286780070000540a0100151d065800700008c0a00202e0382680070001240a8233440500800a7
  | 7, 9, 5 => 0x1240a8230204c00500e7000124118140200298687f70000540181000c0380004c700008c0a0100151e03f80070000540800a26e26865800700005411814020fb00700070000541181400405c1300070000541181400466407000700005411c770200280700070000541181401c1601c80070000541197f004028070217000054118140207fc178007000054118b80200284d00070000540c014020028000457000054e900302001807000700040411814004028070007
  | 7, 9, 6 => 0x5411892020018070007000054118140208181780070000540d0140040280700070000540a18c1a0040050007000054118df0200284d0007000054118de00402807000700005411c7a0280400500070000541181402e0e4ba80070000540a01019e0bc6580070000541181003e0bc4d00070000540c014020038178007000054118140211e40f80070000541181402005c0009e700008c0a0d00200183f80070000541181402005c07041700005494818028040050007
  | 7, 9, 7 => 0x8c0a0100145c43f8007000650118140040281580070000541181401403a3e000700008c840100140383f80070000540a18c004028070007000054118100147fc4d00070000541181437c1586780070000540181002e038000117000054118d00140e44d00070000000a919020028268006000054118140211ec0700070000540a01017e03865800700008c0a00200c0383f80070000542f0030200280f80070000540c01402002834800700005401810014344268007
  | 7, 9, 8 => 0x54118031fa0280700070000540800a04e31c070007000054118100148184d000700005411818006040050007000054bf8030200282680070001240a823028040051c07000054118030203e40700070000540a0d00200bc6580070000540181001403a3f0007000054118030201580f8007000054118140260286780070000541181437c1d007000700005411979028040050007000054118140211f407000700008c0a03a02002863000700008c0a0e7020028158007
  | 7, 9, 9 => 0x4882481504600c0800a70000541181437c3402b0007000054118030204100700070000540a00201c0bc65800700005411814020028168007000054118141a004005000700008c0a00202e0381c8007000056400030200280700070000563f814014039910007000054119190140381c8007000054118140200381785d70001240a803020028070cb700008c0a01001c46c3f80070000547402302804009000700005411814020118d480070000540a01002e09c070007
  | 7, 9, 10 => 0x54118141fa0180700070000000a82302804033000600005411814020018ba80070000540181000c020070007000054118030200287f00070000540181001403a4080070001240a823028040051d07000054118141a004c050007000054c60100140380002170000541181411e0381c8007000054118140200bc000d970001240a823028040051cc7000054118140200288f04570000500100a01c0ac6580070001240a8230280418201f70000540a0100140c0658007
  | 7, 9, 11 => 0x54119292fe040050217000054118ea02005c0700070000540a01001407c65800700005411c8802002807000700048824815046050080067000056438180280400500070000541181402002a43000700005411c850280400500070000548300302002826800700005411c840280400500070001240a8230200282689a7000054119290201186300070000541181402120c0f8007000054118100140384d05d70000541181422400805000700005411814021208070007
  | 7, 9, 12 => 0x8c948100143183f80070000540a0100149a065800700005411c8b028040050007000054118140200bc000c17000055311290280400500070006480d01400402807000700005411814004029868007000124118141ce0400500e700008c0a00200c0dc0700070007201181400402867800700005411c8a028040050007000054118149120400500070000540181000c29c07000700008c5a0140203500700070000541181402002826841700005411810014268000d97
  | 7, 9, 13 => 0x5411c8d020028000c17000054d601402001807000700008c0a0100240383f80070000540a18c020038178007000054118a902804005000700005494814318040050007000054118140206800700070000540a0100149b0658007000054118030205000700070000541181402045c0f800700005411814014bb81c800700008c948140200183f80070001240a8230280400501270000541181402002a2480070000540181001413400011700008c0a01001403a463317
  | 7, 9, 14 => 0x82c0a80302001807000700005411892020028678007000054118100146c807000700008c2f0140140380b000700008c0a0100040280705f70000541181401407c0b00070000541181402002a470007000054118930200284d00070000540c014020028eb00070000541180e05e0e44d000700005474014020018268007000054119a202804009000700008c380141a004005000700008c7a81400405c0700070000541191021e028000c17000720118141a0008050007
  | 7, 9, 15 => 0x5411814020038178007000054119290286f82b00070000541181491e0400500070001240a8230282e00800a70001240a823028040051f57000054118147ea158070007000054080470140384d000700005411c870280400511e7000054ae00308602807000700008cbf814004028158007000054e90031a0040050007000000118140140ac0b000600005411814004834070007000054948140200bc65800700005411a54028040090007000054118140040299b8007
  | 7, 10, 0 => 0x5411814004d34050007000054118ea020028268007000054118145700400b80070000547901802804005000700005411814026038178007000054118140c0040aa8007000054118144900401780070000541192902804c050007000054118140200281585d70001240a8230280400f82f700005411814224040178007000054118921a004005000700008c5a0ea020028070007000055800140040282680070000541181402003856000700008d8f0140200283f8007
  | 7, 10, 1 => 0x54118140144001c80070000540a0030200282680070001240a823028040051ff7000054118140203e467800700008c0a0104da05c0700070000541191021e0280700070000001187002804005000600005411c8d020028070007000054118f30280400b80070000540a010014344658c17000054118031700080500070007e42f0140200dc0700070000541181438c0400b800700005411c920200200700070000541181001403a48c9070000540a0020140ac658007
  | 7, 10, 2 => 0x5411878020028070007000000588140200280701e600008c018100140ac3f8007000054118141700080300070000540180a01c0e59100070000540c01437c0400500070000541181402041067800700008c0a01025a4e80700070001240a82302804005206700005411c9402002807000700005411c93028040050007000054118140201d00f800700008c0a010014c341580070001240a814020028678cb70000541191049043c05000700005411814020c34178007
  | 7, 10, 3 => 0x5531014020028eb00070001240a8141a0040050cb70004500a823028040230007000054118141a03f40500070000541181402001823000700008c0a0100145283f80070000000a8230280409b000600008c0d01400402807000700008c0a0020140ac0001170000541190a0140384d0007000054118140212580f8007000054118141a00407c800700005411814020158e60007000054118142801d007000700008c0a03a92a04005000700008c0a1be020298070007
  | 7, 10, 4 => 0x541181437e040050007000054118148cc0280700070000540a01008e02815800700008c0a0100141fc0049870001240a814004028070cb700008c0a0ec020028000c170000541181446802807024700005401810014038f08007000054118141a0040050827000054118180280080500070007201181400403817800700008c38129028040050007000054118141a0040820007000054118140041580f80070000541181026002826800700125c11814004028070007
  | 7, 10, 5 => 0x126c11814004028070007000a600a8230280400500070000541190f01403a4d000700008c0a23400405c07000700008c0800a19e2683f80070004880a814020028658007000054118140040287f0007000054118140040296c00070000541181402051c000c170000541181402002833000700005411c990200280700070000541180a0560e44d00070001240a823028040050d970000540a01001479807000700008d8e0140200280700070000541181467607c1c8007
  | 7, 10, 6 => 0x541181402002a4f800700008c0a49e02002807000700005411c3a0200280700070007e42f0140200281800070000541181437c158158007000054118df0060401780070000541181402002a4e80070000541181481438c050007000054118140208188d80070000541181402002a4e000700005411892020038178007000054118030200285b000700005401810014134658007000054118140205689b8007000054118145ea04005000700008cce0100140383f8007
  | 7, 10, 7 => 0x541180302081817800700005411803004028000c17000054118de1c602807000700008c0100a01c2683f800700005411803020028a3000700005411814020028004a0700008c0a01025a018070007000124118140200180707f700005411814020fbc678007000054ae01408602867800700040411803004028070007000054018100141343f80070000000a823028040050826000054118141a0040a000070000541181402045c0f91670001240a823028040050c17
  | 7, 10, 8 => 0x5411814282040050007000054118141a0040b28007000054118141a00481c80070001240a929028040050cb7000054118140140381c841700082c11814074040050007000054ae0141a010c0500070000541180302002867800700008c0a03a0200284d0007000054118140212880500070001240a8230140381c89a70000000a8230201184d0006000054118140200189b80070000541181402002a5080070000541181402051c0700070007e42f0140200280f8007
  | 7, 10, 9 => 0x1240a8230286f82b00e70001240a8230280400500e70000540180a01c0e40001170000541181407004005000700005411908020028000c17000054118102600280f80070001780a0100140380005d7000054118141503680700070000541181402002a520007000488248150460500802f7000648118601a00400500070000541181002e07c4d000700005411ca30280400500070000540c01402005c0700070001240a814020038178cb700005411814020554070007
  | 7, 10, 10 => 0x5411803004028070007000054118143f00280700070000541181402046c000c170001240a8230289200800a7000450118140200280f0c170000000a823028040a5800600005411ca8028040050007000720118140040281580070006501181002e0384d0007000054118100145d44d000700005411ca7020028070007000054118140203f8178007000054118031a00400500070000541181402003a53000700005411814020028074a5700008c0a010004028000ff7
  | 7, 10, 11 => 0x8c948100142683f8007000054118140200293b0c1700005411814958040050007000054300030200282680070000000a823028040b28006000054118140212ac07000700005655003020028070007000054118140200280704070000541181402002a3c0007000054e90030200281580070000546f8030200282680070000542f0140200280705d7000054ae003020028678007000054118140040286900070000541181402002a548007000054118143104e8070457
  | 7, 10, 12 => 0x541180302045c0f8007000054118ea0140381c800700005458835020028070007000178018100140383f800700005411814020028074ad700005411814310040090007000054118140200289b0007000054119080200280700070000541181417a040030007000054118030200bc000c17000054118d7020020158007000054118030200285d800700008c0a01001436c3f8007000054119290280422c000700005411814020028003637000054119a2028040b90007
  | 7, 10, 13 => 0x5411a6b004028070007000054ae0140860381780070000540d01402005c07000700005411835020018070007000054118de02005c070007000054118140200282ea927000054118140203ae570007000124e40230280080500e70000500800a1961fc000c170001780a002014038000117000054ae0030040280700070000541197f02005c0702170000541180302068007000700005411a090280400500070000540a01001432c0017e7000450118140200280701e7
  | 7, 10, 14 => 0x500800a01c32c3f80070001240a8231be00c0800a70001240a8230286680500e70001240a8231240400500e7000054118030200381780070001240a8230280409b00e7000054119290060400500070000540a01022e038659167000054118140200185e00070000541181402007e0b0007000054118141fa0281580070000541181400402889800700008c0a0e70200280f800700005411cb0028040050007000054118140212bc07000700005411939028040030007
  | 7, 10, 15 => 0x540800a01c1a865800700005411814074040030007000054118140200f4000c170001240a8230280407c80e700008c0a0020140000f0ff7000054ae129006040050007000054118100141184d000700008c0a0600040281580070006940a814020028658007000054118140200dc000c1700008c0a0100560bc3f8007000054d10140200286580070012c40a8230280414b80e7000054118140200480001e700005488003020028268007000054118140ac07c000457
  | 7, 11, 0 => 0x54118140212cc07000700005411814020ff8050007000054118140200dc070007000054118142843ac070007000054119a242e040050007000054118140140394280070001240a8230280409b000700005411814020028a58007000054118141400400500070007e40a010014038f080070000540a18c0200282680070000540a01001403a5900070001240a8230280408200e700008c0a01000c1343f800700005411b7102002807000700005411814020028001a47
  | 7, 11, 1 => 0x5411814020029e680070001240a95c02810c0500e7000054d601400401807000700008c0a0570200280700070000541181402033c178007000054118143960400500070000000a0020140ac6580060000541181402045ce60007000054118140205181780070000541181402002a3a0007000054118141a0040ee00070000540a00201407c65800700005411814020028074b57000054118140200280f85d7000054118140200f40700070012d00a8230280400500e7
  | 7, 11, 2 => 0x4880a823028040050c170000541181402002934000700005411910028040b900070001780a01001403a5c8007000054118140200186e800700005411c880200381780070001240a823028040051e870000541180a03e0e44d00070000540c0140140381c800700005411814020039e4cb870001240a8230280414b81f7000054118140212dc0700070460500100a2220380001e80000541191021e0286780070012d80a8230280400500e700008c0a0ec020028960007
  | 8, 0, 0 => 0x54119290280400501f00100000a8230280400503701c002000015046050df01002e03800400002a08cbf814020018070008000054118140209b40500e00100000a8140200289b80e19600200001504600c0800a01cedc00400002a08c0a002608028070008000054118140200280f80008b00000a8230282e00800a01c0020000150460500800a01d2300040000460500800a0100383f8008000054118140140386783900100000abdc0460500800a01c0020000150461780a01001433c00400002a08c0800a01c0e44d0008
  | 8, 0, 1 => 0x54118140040288880e00100000a8230281800800a01c0020000150460500800a07a03800400002a08c0a0d00140381c80080000000a8230280281c800182e0000a8230286f80805601c0020000150461780a0d00200280040003f205411814020028268008000054118140202a00500e0010000c90230280400500e0fe0020000150460500800a01c0025d40000000541192902804017800700005411814020028073ee00100000aaaf0460500800a0003060000150460500800e03e0bc00400032805411814020028678008
  | 8, 0, 2 => 0xa8230280080502b000e000000150460500800e3c8001c000150460500800a40c038004000000054118140200286d80070000000a8230200381789a000e000000230283540500e0fe001c00015046050c401001400060c000000054119290200284d00070000000a84b0280400500e000e0000a8e804600c0800a01c0020000150280400500e19e32c00400002a08c0800a01c07c4d00080006500a8230283400800a00100000a8230bc0500100a01c0020000150460500800a8a60ac00400002a08c0a010026028070008
  | 8, 0, 3 => 0x54118140211880500e00100000a8143100402380a01c002000015046050080e501403800400002a08c0a01001403a5f0008000054118141ce0400500e0010000000150460506e010014001c0000002a1780181001403800380002ac00118140200286780080000000a8230060400b80e000e0000a8230280400500e97a0020000150472f00a01001c0bc00400002a08c0a010214028070008000fc00a8230280400300e0010000000150460500800a1a2305c0001504600c0800a01c00008c00002a08c0a010976028070008
  | 8, 0, 4 => 0x4500a8230280400502b00100000a82302800c0800a00030600020b0460500800a01c1fc00400002a3a011814020018070008000054118140200281380e00100000a8141a00400500e19600200001555e08c0a01001403800400002a08c0a010014018158008000000248150460500800a19ee00000015028040050cb000305c000150460500800a19e0bc00400002a08c0a0105c602807000800005411814020d340505600100000a8232200500800a0003060000230280400500e1341fc00400002a08c0a4bf020028070008
  | 8, 0, 5 => 0x54119290280418200a00100000a8230280426080a01c0020000150460500800a0560e400400002ac00118141a0040050008000054118144680080500e0010000c90150460500800a0dc00200004902a08c0a01002e038004000092054118140200280704d8000054118140700400504d00100000a8239800500800a01c00200000002a08c0a00a01c0e400380002aabc1181402602807000800008c0a0100140383f80022d00000a95c0460500800a01c1060000150460500800601c00008c00002a0500800a01c32e3f0008
  | 8, 0, 6 => 0x54118140200294b80e0010000000150460500800a200001c00015046050084650140ac00400002a0500800a01c32e408008000055800230280080500e00100000a8230286200800a01c0020000150460500800a01c16000400002a08c948140209a40500080000541181402005c071a900100000004902a08c0a0d0020029c00015046050680100140bc00400039008c0a01000402807000800005411814020c100702f00100000a8230286f80800a09a0020000150460500800a32c03800400002a08c0a01001515c070008
  | 8, 0, 7 => 0x54118140140381c80008b00000acc50460500800a01c0020000150460500800e7920bc00400002a08c88014020028070008000054118106080280709a00100000a8230293100800a01c0020004b102a08c0a01001403800400002a08c0a010014010070008000648118140c00400500e00100000a8230280400500e9860020000000920541181400402807380002a08c0a00201403817800800008c6b8140200280707f0010002610150460500800a01c0020000150460500800a01c8bc00400002a08c0a010014344678008
  | 8, 0, 8 => 0x1248a0150460500800a01d0000fc8230bc0500800a01c0020000150460500800a01cf8c00400002a08c0a0d00200286880080007e40a8230280400501f00100008a0150460500800a30c00200001504605049810014038004000092054118140200280300e8000000910150460500800a000e0000a8232520500500e0720020000150461780a01001c0bc00400002a08c0a0030200280700080000541197f028040050cf00100000a8230280400500003c30600000002a0500800a01c32c00380002a08c0a01002e038130008
  | 8, 0, 9 => 0x540a0100140386580008b00000a8230280400500e0001760000150460500800a11e038004000742054118140200280f80080000541185e0200280709a00100000a8232fe05068010014002000015046050080c50140380040000920541181402002807039800008c0a0100040280b80e00100000a823028008050d101c0020000150460500800a01c00132400032805411814020038178008000054118140200280746d0010000ca0150464a40a0100140020000230280400100a01c1fc004000000054118140200ac178007
  | 8, 0, 10 => 0x7200a8230060400500e00100000a8230280400500e00047a00015c0460500800a01c1fc00400002a08c0a0100140380001e80000540a361020028070cb00100000a8230280400500e98c0020000152b80500181001403800400002a08c0a32f0200280700080006500a8230200280709a00100000a8230280408b80a3fe0020000152520500800a01c32c00400002a08cbf8140040280700080000000a8230280400304d000e000000150460500500e02c001c0004902a08c0a010014134004000000054118100140ac4d0007
  | 8, 0, 11 => 0x541197f020028070000430000000150460500801719e001c000150460500800a01d2680040000001240a8230280400702f700005411814020028678002fd00000a8230289200800a01c00200004902a08c0a0100140380fc00002a08c0a11202002807000800005411814020028678000230000000150460500800a2ae001c0001560008c0a01001c0bc00400002a08c0a0102b4038658008000055800232520500800a00100000a8230280407e80a01c002000015046ca40a01001403800400002a08c0a010086028000c18
  | 8, 0, 12 => 0xdcc0a8230280400500e00100000004902a08c0800a01c269c0001504600c0800a01c1fc00400002a08c0800a01c0bc4d0008000054118140211e40500e00100000a8230283400800a0000460000150460500800a61a03800400002ac00118100140384d00080000541181402005c0704d00100000a82302931c0800a01c0020000150460500800a01c4800040003900541181402001807000800005411814020c100502b0010001c18150460500500e07200200001504600c0800a01c32c00400002a08c0a1be0200280f8008
  | 8, 0, 13 => 0x54118140200284d1f5001000000015046050050392ea001c000153a408c0a01001400060c00002a08c0a0109900280700080000000a82302834008012000e000000150460500800a000279c0001504600c0800a02e03800400002a08c0a0101a20381780080000000a8230280400500e082e0000a8230280080500e0000460000150460500800601c32c00400002a08c0a0100140380884580000000a82302834008017000e000808150460500800a01c0020000151d008c0a00201403800400002a08c0a010014038f20008
  | 8, 0, 14 => 0x6500a8230280400502b00100000a8232fe0500800e05e00200000002a00c0800a01c00008b80002a08c9497f028040050008000054118140200180707f00100000a8230060400505601c00200000002a08c0181001407c0038003f2054118140140381c80080000541181401403815839001000000015046050080d401c001c000153a408c0a0100ec03800400002a08c0a01001403a4880080000000a82320c0500800a000e000000150460500101701c001c000150461780a0100140ac00400002ad2011814020038178008
  | 8, 0, 15 => 0xa81402001807000022e0000a8230280400305601c00200000002a08c0a01000c07c003800000054118140200280017e70001240a8230280400501f0010000000151d00500800601c001c0000002a0500800a04e03800380009205411814020c100500e80000541181402045c0500018300000a8230280408780a00030600011402a08c0a01002e03800400002a08c0a01002e018070008000056650230280400500e00100000a8230200286880e1340020000150460500800a402038004000092056648230280400500e8
  | 8, 1, 0 => 0xbf4248150460500800a01d00000accc0460500800a01c0020000153a408c0a01001403800400002a08cd10141a00400500080000541181402120c0500e0010002020150460500800a01c0020001f902a0500800a01c32c0040000000000a823028040090006000054118140200280002118300000accb0460500800a01c0020000150280400500e05632c00400002a08c0a01069a028070008000054ce014020028070cb00100000a8232fe0400500e1340020000150460521a01001403800400002a08c0a01002e0381c8008
  | 8, 1, 1 => 0xa8230280408b80e22ce0000a8230286200813a01c0020000000920541181402002815b800000054118ea020028070007000054118140200281582f00100000a823028040051371960020000150460505c0100040280040000000541181402011807000700005411814020028040001830000248150461780a01001403a00001560008c0a0100140ac00400002a08c0a01000c0380039c8000054118f10280400500e00100000a8231be00c0800a01c00200001599a08c0a01001403800400002a08c0a0100140380004c8
  | 8, 1, 2 => 0xa82325205008017000e000c90150340500800a01c0020000150460500801701c07c00400000005411814004028268007000054118140200181b80e0010000c90150460500800a0003060000150460500811701403800400039005411814020028678008000124ca0150460500800a01d00000a8230280408780a01c0020000150460500800e05e00008c00002a08c0a1be0140381c800800005411814020028679c000100000a8232520500800a0000460000150461800181001403800400065405411814020028070008
  | 8, 1, 3 => 0x7200a8230283400800a00100008a0150460500800a09a0020000150460400500e13400008c00002a08c0a01001433c658008000054118140c00400300e0010000000150466880a010014001c000150460500800a00c13400400002a08c0c014020028070008000054118140200280700004300000000002a00c0800a09a0018000150460500800a0004586cc00002a3a0118100140384d0008000054118140201580701f0010000001f90bc0500800a01c001c004ce02a08c0a01001403800400002a08c0a24802043c050008
  | 8, 1, 4 => 0x541197f0280400502b00100000a8230280400509a00030600000002a08c0180a01c0e4003800092055800230280400500e80000000a8230204c00500e000e000e40150460500100a01c0020000000460500800a61a1fc00380002a08c0a0100141341c8008000054118140200280400e00100009104902a08c0a01001403a0000150464a40a01008c0380040000000541181002e0384d0007000055578230060400500e0010000001a502a08c0a010014001c0000002a08c0a0d00146a400380002a08c0a010014344158008
  | 8, 1, 5 => 0x54118140200282b0cf0010000248150460500500e07200200000002a0500815a01c32c00380002a08c0a01001403a1e00080000541181437c0408b80e00100000a823028040050a701c0020000150460500800a00045860c00002a08c0a01001403a6780080006480a8230280400500e00100000a8230280400501719e0020000230280400500e0fe00022c000092054118140200280702f800008c0a0100040280700003d0001058150460500800a00030600004902a08c0a0106e402807400002a08c0a0d0020028658008
  | 8, 1, 6 => 0xa803020028070cb000e0000a82322000c0800a01c0020000150470c80a01001403800400002a08c0a010014038004598000054118141a00400501700100000a823028028071a90720020000150460500800a0e803800400002a08c0a01060805c0700080000000a8230283540500e000e000000150463cc0a010014001c0000002a08c0a0100147000038000000541181438c04005000700005411814020028072e60010000000150460515c010014001c000150473400a01001403800400002a08c0a0d00200283f8008
  | 8, 1, 7 => 0x7200a823028040050bc00100000a8230286f80800801c0020000150460500100a02e03800400002a08c0a0d00200282b00080000000a823028040051cc000e0000a8232200508780a01c00200000002a08c0a01060807c00380002a08c01810014038000c1800005411814020028074d20010000248150460500800a1a203a0000150460506801001404800400002a08c0a188020018070008000054118140200180705800100000a8230280400500e4e40020000159a208c0a01001403800400002a08c6b814020028000c18
  | 8, 1, 8 => 0xa814020018070cb000e0000a8230280400b91101c0020000150464400a01000c03800400002a08c018100140386300080001240a8232fe0500800a01d00000a823028040a100a01c0020000150460500800a01c0024840000920540a010014038658008000054740230280400502b0010001058150460500800a01c00200000002a08c0a010014740003800416054118141500280700080000541181402134c0500e00100000a823028040050d401c0020000150460500800a01c26800400002a08c0a010015258070008
  | 8, 1, 9 => 0x54118146760280703900100000a8232523cc0a01001400200049702a08c0a01001403800400002a0500800a01c6a4658008000054118140200381791b00100000a8230280400300e000306000015046050080f40140380040002441240a82302804005000800005411cd40280400500e0010000000150460400504d134001c000150460500181000c03800400002a08c0d0140200280700080000541185e0280400b80e00100000a8230280400502b0000460000150460500800a01c0008b400002a08c0a002014158070008
  | 8, 1, 10 => 0x54118140200280f8390010000000150460500800a024001c0001504635c0a01001403800400002a08c0a01001535c0f800800005411b430280400500e00100000a8230280400500e00135a0000150460503001001433c004000228054118140200280f80080000540a0100140180700002300026a8150460500800a01c0020000000460507381001403800380002a08c0a0100140180f80080007200a8230280400702f00100000a8230286300800a01c0020000151d00500800a00c03800400039005411929028040050008
  | 8, 1, 11 => 0x5557823028040050cf00100000a8230280400500e972002000015046050081170140388b400002a08c0a00a01c0e5a50008000054118140200180700003d00000a8230280400504601c00200049b02a08c0a01001403800400002a08c0a010015368070008000054118140c03400800a00100000a82365a0500800a01c0020000150460518a010014038004000046050c401025a028070008000054118140213640500e0010000e40150460400500e1340020000150460526c01001403800400002a08c0a01001c0bc658008
  | 8, 1, 12 => 0x54119290280400505600100000a8239b60500800a01c00200010102a08c01810014038004000000054118141700400500070000000a823028040051f5000e00000015046050050cf072001c000000920541181402005c07380002a08c0a01002e038178008000054119290280400501700100000a8230281800100a01c0020000150460400500e13432c0040000460500800a01c0ac3f80080001240a8230280400500e02300000ab000460500801701c002000015046050080f901c00010c00002a08c2f0140200dc070008
  | 8, 1, 13 => 0x5411910028040050cf0010000000150300500800a01c001c004dc02a08c0a01001403800400002a3a011814020028d780080000541181402005c6880e00100000a8230280400500e22600200000002a08c0a0100147fc00380002aabc11814004028070008000054118600200280700004300000a8230200280b80e1340020000150280400500e196d8000400002aabc118141a0040050008000054118140140382683900100000a8230200280709a0fe0020000150460500805601c0bc0040000000541181402007c178007
  | 8, 1, 14 => 0x8c0a1be0200280707f0010000c90150461800800a01c0020001c802a08c0a0100140ac00400002a08c0a1880040280700080000540a0102b4028070cb00100000a8230293780800a01c002000015046050c401001403822c00002a08c0a3f502005c07000802a08cbf814020028070000232000000150460500800a40c001c004dd02a08c0a01001403800400002a08c0a003020028678008000054118100141580709a00100000a8230280402180601c00200000002a0500800a19e32c0038000000541181001407c4d0007
  | 8, 1, 15 => 0x7e40a823028040051d000100000a8230285d80800a01c00200000002a0500100a01c32c00380002a08c0a0100140ac658008000054118140c00400702f00100000a8231e200c0800a01c0020000150464a40a060020028004000000054118140200280705d7000054118141a00400500018300000a8230200280709a3ea00200001504600c0800a01c00026400002ac0011814020028268008000054118140063400800a0010000000150283400800a196001c000150464400a0d0020028004000228054118140140381c8008
  | 8, 2, 0 => 0x4500a814020028070cb00100000a8140200280300e1960020000150460500800a0561fc00400002a08c0181022e0280700080000541180302043c0500e00100000a9d20460500800601c0020000150460500820601c0bc00400002a08c0a0d002002863000800005411c760280400500e00100000a8230280400500e00017e0000150461780a0100140c000400000005411814020028000d97000054119970281800800a00100000a9290300500800a01c0020000150460500830401407c00400002a08c0a003004028070008
  | 8, 2, 1 => 0x541181402043c0300e0010000000150460500800e06c001c000493900541181402002807400002a1780a010014038000118000054118142100400500e00100000a8230bc0500800a03e00200000002a08c0a01002e09800380002a08c018100140380002180000000a823028040cc80e000e000000150465fc0800a01c085c0001555e08c0a01001c0bc00400002a3a01181402005c070008000055578232520500800a00100000a8230280086280a01c0020000150460500100a01c31800400002a08c300100140384d0008
  | 8, 2, 2 => 0x541197f0280400504d0010000ca0150460500800a03e00200000002a08c0a0100ec03800380002a08c0a01001403a0b0008000054118140200280747e00100000a8230200280709a97c0020000159be08c0a0100140380040000000540a0030200180700070000000a81a0280400500e000e0000a8230283400800a01c00200000000008c0a00202e03800300000005411814020028000c17000054118140200282b02b0010000000150463780800a01c001c000150460500811700c038004000000054119290280281c8007
  | 8, 2, 3 => 0x54118140141580700008b00000a8140200280701f196002000015046050080060100380040009c40541181402002807000800034c0a8230280400500e00100000001504602807039134001c0019202a08c018100140380040000460500800a01c6a43f80080013840a8230280400500e00100000a8230280400300e00008600000002a050c601001403800380002a08c0a0105160180700080001240a8230280400500e1970002700150460500800a01c0020000150460500800a01ceec00400000008c0a01000c0383f8007
  | 8, 2, 4 => 0xa8230286f82b00e000e000000150460500800a01c001c0019202a08c0a01000c03800400002ac00118140200280f80080000000a8230282a00500e000e000000150460500800a000479c000150460500800e05e00060c00002a08c83014020028268008000054118143680400300e00100000a8233100400500e1340020000150460500181001c0bc00400002a08c94814006040050008000fd80a8230280400500e0010000000150280400702f196001c000150464400a01001c0bc00400000005494814020028658007
  | 8, 2, 5 => 0x8c0a0100140383f80066300000a8230060400500e13400200000002a0400500e13432c00380000005411814026028070007000054118140c00400502b00100000a823028040070c605e0020000150464400800a01c26800400002ab84118140200280700080000000a8230289200800a000e0000a8232520500800a18c0020000150460508b80a0e8038004000092054118140200282b00e8000000248150460500800a03ee0000001504605089010014001c000150460500800a03e0bc00400002a08c0a01022e0380f8008
  | 8, 2, 6 => 0x541181402043c050cf00100000a823028d840800a01c0020000150460500800a1a207c00400002a08c948140200280011e80000540a01001403865af200100000a823028028070390013960000159c808c0a01001403800400002b1fc118140140381c800800138c0a823028040050001830000000150460500800a61a001c000150460500830101403800400002a08c018100140380011680000000a8230280400b84d000e0000a8230280400500003c3fe0000150460400500e13400060c00002a08c0a010014134000118
  | 8, 2, 7 => 0x540a0030200280704d0010000248150460503001001403a00047102a08c0a0100140380040000007201181400402807000700005411814020028070009cf0000000150460500800a66e001c000150460400500e1340000f400002a08cbf8140200280f800800005411b2f0200280709a0010000fc8150460500800a01c1760000150460527301001403800400002a050083040140386580080000541181402045c050cf00100000a82332e0500800a01c00200001504635c0181001403800400002a08c0a01000c038001168
  | 8, 2, 8 => 0xa8231240400500e000e0000a82302800c0800a0560020000150460506801001400010c0000000540a0100140ac6580070000000a823028041a680a000e0000a8232200500800a0560020000150462c40a01001403800400002a1780a0100140386580080000000ab000280400504d000e0000a82302834008117014002000015046c0c0a0100140380040009c6054118140200280700080000541181402038c0500e00100000a8230283400810f014002000015046cb40181001403800400002a08c0a01001433c000218
  | 8, 2, 9 => 0x54118140200280f80002300000a95c04600c0800a01c0020000150460500800a01c00274400002a08c080430140384d0008000000118140040280b80e000e0000a8230280400500e0012e20000150460500100a01c00010c000000054118df006040050007000055800230280280703900100000a8230280400100601c0020001f902a08c0a01001400060c00002a08c0a01001405c13000800005411814020028cc80e0010000c90150460500800a19e0020001f902a08c6f0100140380040003280540a010014038658008
  | 8, 2, 10 => 0x12c4248150460500800a01d0000000150460600a010014001c000150460500800a19e26800400002a570118140200180700080000000a8230280407c80e000e000000150460500805603e001c004e902a08c0a0100140380040003900541181402002826800800008c0a0100140381c87f0010000248150460500800a52e03a0000150460500800a01c784004000324054118141a0040050008000450118140200280707f00100000a823020028074911340020000230280400500601c1fc00400002a08c0810f014038000218
  | 8, 2, 11 => 0xa823028040050fe000e000000150460500800a5b0001c00015046050df00a0ac03800400009205411814020028070c180000009104902a08c0a010014e0001181402045c050a601c0020000150460500800a19e0008b4000000054118140204100700070007e40a8230280400500e0010000248150460500181001403a0000150460500e01001403800400002a08cce014020028070008000000248150280400500e196e000248150464400a01001403a0000150280400500e05e32c00400002b33411929028040050008
  | 8, 2, 12 => 0x5411803020028070cf00100000a8232520500800a00008600020b02a08c0a00201403800400002a0500800a01c32d9c00080000540a010014344070cb00100000a8230280080500e13400200001504635c0a01001433c00400002a08c0a0d00200280011680001240a8230280400500e18d0001d08150460500800a01c00200000002a08c0a00a01c48000380002a08c0a01022e0381780080000541181402043c0702f00100000a8230283400800a1340020000150460527501001403800400002a748118100140384d0008
  | 8, 2, 13 => 0x5411814020018070cf00100000a8230063400800a01c00200000002a08c0181001400060b80002a08c0a0380200280700080013ac0a8230280400504d0010000000230200280709a0fe001c0001504635c0a0d002002800400002a08c0a010014158268008000054bf814020028070cb00100000a8230280087a00a01c002000015046050080430140ac004000000054118140204e80700070000541181022e0280709a00100000a82302043c0500e1340020000150460500800e05e00010c00002a08c94818028040050008
  | 8, 2, 14 => 0x54118141a00400300e0010000000152b80502180a01c001c0000002a08c0a01000c00060b8000000541181402e0381c80070001240a823028040050001830001768150460500800a01c0020000150460400500801c26800400002a08c0a01001403a76800800005411a8c0280400500e00100000a823028c506801001400200001555e08c0a01002e03800400002a08cce010014038658008000056760230280400500e0010000c90150460500800e05e00200001504635c0a00201403800400032405411929028040050008
  | 8, 2, 15 => 0x56140230280400500e00100000a8230283b00800a01c0020000150460500801700803800400000005411814020028690007000054118140200381789a00100000a814020028070cb00004600000002a08c0181001403800380002a08c948140200284d0008000054118140200280f8cb00100000a8e80280400500e19600200019202a08c0800a01c26800400000005411814020568070007000dcc248150460500800a01d00000a8238644a40a0100140020000150460500819602e038004000390054118140200280f8008
  | 8, 3, 0 => 0x54118d72520500800a00100000a8230280400502b0000860000150460500801701c31800400002b3b811814020028070008000000118140200281587f000e001578231680500800a01c0020000150460500800e05ecb0004000000054118140200180700070001240a8230280400500e00100000a8230283400800a226002000015046050081170140ac00400002a08c0a01021e028158008000054118140200381780022d00000a85e02800c0800a01c00200000002a2c40a01001403800380000005411814020028650007
  | 8, 3, 1 => 0x54119290280400300e0010000000150460500800a226001c004f102a08c0a0100140380040003240541181402002815800800005411b1e0280400500018300000a8230280400300e0001160004f002a08c0a01001403800400002a08c0a01001403a778008000054118140200288200e0010000fc8150460500810401c00200000002a5700181001403800380002a08c94803020028070008000054118140203e40500e00100000a8230280400505603e00200001504635c0a01001c0bc00400002a08c0800a01c268001168
  | 8, 3, 2 => 0x13c80a8230280400500e00100008a0150460500800a01c07a0000150460503001001407c00400002a08c0a0100144e80700080001240a8230280400500e04300000a8230200080500e13400200001504605001810014134004000000054118140141d0070007000054118141a0040050cf00100000a8230280400500e000cc60001140460500800a01c0000f400060008c0a0100140383f800800005411814020cec0500e0010000248150460500811701403a00004902a08c0a01021e0280740000000000a818028040050006
  | 8, 3, 3 => 0x8cbf8140200280707f00100000a8230280280b80e0720020000152b808c0800a01c2680040000000541181402002867800700005411b2b0280400500e00100000a82302885c0800a01c0020000493240541181402002807400002a08c0a1be0200296c00080007200a814020028070cb0010000000150460500820605e001c000150460500800a0560008b400000005411814020028a3000700005411814020028070004ed0000000152520600a010014001c000150460500800a01cd8000400002a08d8f014020028070008
  | 8, 3, 4 => 0x2a08c0a01021e028070000232001b58150280400500e1960020001f902a08c0a01000c038004000092054118140200280711680001240a8230280400500e71100000a823028040070cf05e00200020b02a08c0a0101b403800400002a08c0a0100145280700080000540a0100140386587f00100000a8230280400500e8a60020000150460500800a01cd90004000000054118141a00400500070007e40a8230060400500e00100000a8230060400500e056002000015046051d001001403800400002a08c0a010014018000c18
  | 8, 3, 5 => 0x2a08c0a0100140200700002320000a95c0460500800a05600200000002a08c0a01022e07c00380002a08c0a01001403a7980080001240a8231ae0500800a01d00000a8230283400800e05e00200000002a08c0a01005e00060b80002a08c948141a004005000800008c0a0100140383f80002300000a8230280400500e9ae0020000155a408c0a01001403800400002a08c0a010014038002608000054118140060400501f00100000a8230280400500601c00200000002a0500800a03e32c00380002a08c880140200280f8008
  | 8, 3, 6 => 0x7e40a823028040050cf00100000a823028040053ac01c0020000150460500800a01c0580040000000540a0030200282680070000000a82322043c0500e000e0000a8230280418200a0003060000150460500545701c0e400400002a08c0a01001403a7a0008000054118140200280726800100000a8230284480800a03e00200000002a08c0a01001c0bc00380002a05030010014038658008000055370230280400500e00100000aaaf0460500500e072002000015046050df01000c03800400002a08c0a010014039c78008
  | 8, 3, 7 => 0x6500a8230280400500018300000a8230280402b00e00045a0000150460400500e13400022c0003f2054118141a0040050008000054118141a00400502b00100000acc90460500800a01c0020000150460400500e13498c00400002a08c0a0100140397900080000541185e0280400500018300000a81402010c0500e000046000015046050c40100144000040004160541181402005c070008000054118140200282680004300000a8230280400b80e13400200004902a08c0181001403800400002a08c0a010014818178008
  | 8, 3, 8 => 0x54118140200281780018300000a8230280400702f0012e20004f602a08c0a010014038004000000054118140200281580070000541185e0280400500e00100000a8230280400500e79200200004902a08c0a01001403867c00002a0500800a01c32c000c1800005488014020028070cb00100000a8230280400500e0013d60000150460500100a01c0ac00400002a57011908020028070008000720118140200280707f00100000a823028028070c60720020000150460500830401403800400002aba811814020028070008
  | 8, 3, 9 => 0x54119290280400502b00100000a823028040050d100030600012202a08c0a01001403800400002a08e7c014020028070008000055578230280406a00e00100000001504600c0800a19e001c004e902a08c948140200280040000460500800a0ac0383f8008000055468230280400500e00100000a814020028074f71960020000150460500811701407c00400002a08c0a01021e0280f80080001240a8230283400800a01d0000c9015046050080bf01c0020000000920541181402002860b80032805411814020028070008
  | 8, 3, 10 => 0x1240a8230283400800a00100000a8230293ec0800a01c0020000150280402180a01c32c00400000005411803004028070007000054118140200180704d0010000c90150460500800a03e00200000002a08c018d002002800380009205411814020028678008000000248150460500800a01ce000000150460501c010014001c000150460500800a01c0bc00400002a08c0a01001403a7d00080007e40a8230280400702f00100000a8230280400702b05e0020000150460500800a9f203800400002a08c6b814020028268008
  | 8, 3, 11 => 0x540a01021e028070cb0010000ca0150460507e80a01c00200000002a08c0181001c0bc00380000005411929006040050007000054118030200280701f00100000a82337c0400500e1340020000150465fc0a10a01403800400002a08c0800a01c269970008000054118140200280f80022d0000001140460500800a01c079c000150460500800a01d06400400000005411908020028070007000055578231d40400500e00100000a823028040050cf9de0020000150460500800a1a203800400002a08c0a0100140380f0118
  | 8, 3, 12 => 0xa8030200280704d000e000000150460500803701c001c00015046050084fd01400060c00002ae2c118140200280700080000546b84b0280400500e0010000249f902a08c0a01001403a00001504600c0800a01c1a800400002a08cd11100280400500080001240a8230280400702f00100000a8230280400500e0013f20000150460500800a01c000bf4000046050018100140383f80080000000a0100140386587f000e0000a8230280421000a01c0020000150460500800a01c000cac00002a05008117014038658008
  | 8, 3, 13 => 0x150460500800a4d0001c0000002a08c0a01001407c00380002a08c0a0106080286780080000000a82302804005030000e0000a8230280400702f6c80020000150460500800a01c32c00400002a08c0a01001433d34000800005411814020028071c000100000a8230280408b80e00045a00000002a08c0a01019e0bc00380002a08c0a0109fa02807000800005411814020028658001830000000150460500803d01c001c000150460500800a2ae00010c00002a08cd1014020028070008
  | 9, 0, 0 => 0x3240541181402002807000802a08c0a01001402007000802a08c0a01001403800021802a08c0a01022e02807000802a08c0a01021e02807000802a7481181402002807000802a08c0a0100140380001e802a08c0a01001403863000802a08c0a010014038000c1802a08c0a0030200280700080000540a01001403865800702a08c8801402002807000802a08c0a188020028070008000054118140140381c800702aabc1181402002807000802a08c0a060020028070008
  | 9, 0, 1 => 0x2a08c0a010014018070008000054118141a0040050007000054118140200286780070000541181402001807000709205411814020028070008000054118030200280700073f20541181402002807000802a08c0a0100140381580080000541181402002807000702a08c0a0d002002807000800005411814020028000c1702a08c0a01001403867800802a08c6b81402002807000802a08c0a0100140380011684160541181402002807000802a08c0a0100140384d0008
  | 9, 0, 2 => 0x54118140200280f800702a08c0a01001403865800802a08c0a0100143440700080001240a8230280400500e702a08c0a010014038178008328054118140200280700080000541181402002815800702a08c2f01402002807000802a08c0a0106080280700080000541181402003817800702a08c0a0100140380f8008
  | 10, 0, 0 => 0x5411814020028070007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 48
  | 5 => 59
  | 6 => 81
  | 7 => 92
  | 8 => 103
  | 9 => 92
  | 10 => 81
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 11 0) :: stateWires n (ids >>> 11)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0fdff801c0000f0e0000079e400f30000000000000fff0801ff80780000000001e00f00000000000000003ff00007fe000000000000781fbff00000001e00f00c0c3cf99e07fffffffffffe000000000
  | 0, 1 => 0xe0000000000003cf2000003999accd6655665972aca80000000000000c3c8000000000000000001e61003cc0000000000003ff00007ffc1e1cf0e7866079e7ccf3003c0000000000f30f8000007800001e1801e00f03cc
  | 0, 2 => 0xe0f0e000000003cf3e6001ffffffffffff87e0400fffffffe0000000ffffffe00007f80001ffe1ff80fc3ff000007f83fc3fc0fc007e001818f0c7846061e7ccf23fc001fff0000000000000000003fc1fe1fe07effff0
  | 0, 3 => 0xc0c6063022030c384611fffff000000000000000000000000000000c30800000e0003ff40001f97f003fa1c00000000003f2ffff801fe00000000007fffc00ffc03031818c0880c3cf99840e00033340001ffe5003ff
  | 0, 4 => 0xff0007ffc00003cf2007980181800000000618708003fc001fff0000f03f000000000000000000000000000ff0007ffc0003fffe007fffffff000000007803c000003fc0000fff00000000007f8003ffe00001e7900000
  | 0, 5 => 0x1f0f1878c3ccfc30c198660000000000007e1ffff0000303000000000c3cf9800700003c3800001e79003cc1cccd0000000332cb9500000000ffc7f87f81fbfffc00000181800000f30801e67f879ffffffffe19e0dfff
  | 0, 6 => 0xe0000000000003cf2000003e1e3ffffffff861833ffc03fc0000fff0ffc07e000000003c31e0181e79f33cc0000078600003fff2007fe380000000000000000000003001e18f0800c3cf81e40e00000000001996500000
  | 0, 7 => 0xf1e6000018180000000061870800380001e1cf00c0f3cf99e6007fe0001ffe1ffe1fe3ff0000000000003ff01f87fe3999a00000007e5ffff003ffffe01f00f00fc0800078e0003ff5fe1ff97fffffa
  | 0, 8 => 0xff0007ffc0003c0fc007e001e18c0c786407987c8f3000001fe0ff0f00000000070000000000001e79f3000000007f800003c0fc007e001818f0c6044061e708f23fc001fffff0f0000000007f8003ffe0000000000000
  | 0, 9 => 0x30f3e6001fffff00000007fe00000007000199a0000ccb2801950000000000000000000000e000078700003fff2007fe01fe00007ff807803c0000000000000000fffffffff8000030300001ffe1003ff
  | 0, 10 => 0xc0c00000003f0ffff80000000f007806001e3ccf0003c3000000000f30f9000007fe0001ffe1ff80fc3ff1cccd00000003ffcb957fe00000000000078003f000383c3800000000f007800000606000000000078f3000
  | 0, 11 => 0xfffff8003ffc0000000001fe00000000007fffc00003ffffffff00000000000007f879fffe1e7fe19e0dc3300f0c6003c3203cc3e47983800000000007ffffff00003c000000000ffc0781ff8ffffc3c7ffffe186ffc33
  | 0, 12 => 0xe0f0e000000003cf3e600001e18000786007987c8f33fc3fffff0f3ff0ff87e1980606000000001e61c23ccff00000000003ffffff80001800000784006003c0f2003031e00f00c0c3cf99e0007f800000001ff80fc000
  | 0, 13 => 0xf007863c3303cf3e67983999a0006650665972aca8000000000000f03f0000070787000000001e7900000000007800000030f200781ffffffffffff801ffff0000000181800000f30801e6000003c3000001879003c8
  | 0, 14 => 0xff3f3fffffffc0f00007ffc1e00f0e7860079e7c0f300303000000000c3cf9800000003fc1fe1e0078f33c0000007860000000f000780018180000000079e7cc00003031800c0080c3cf99800e7fe80000001ffffffc00
  | 0, 15 => 0x7ffffffc0000007fe38000ccd00007e5fc00ca8700000000000ccb28019500000303180101e61c23cc1cff07febfffc00000000000000c0c0000079e7ccf3003031e00f00c003c799e00000000000001ff8000000
  | 1, 0 => 0x1cccd00000003f2fe000000000000000007fe0000003ffffe0000000000000000006060001e1001879f33c800f006063c3003cc3e079839ffaffd7fff8000000003800000000000ff3fffe00000003c0000000078003c0
  | 1, 1 => 0xe0f0e7803c0303cf3e678000000cc000007819000fc070001ffaff0f000000000000003031e0001861f03c8e0f000003c3003cf3e07983999a0000000781fbff003ffffe7e7fffff0cf7fe198e666800000019900c8000
  | 1, 2 => 0xe3ffffffffffc0035ff80039fe000000007ff97f000380001e0000000f3c801e00e00033340001e064003f01cccd7f83fc3ff2fffffe001e0000078607fe03c0ffc00001800f008f03f7ffe00e66680000001f97fca800
  | 1, 3 => 0xffccd7ffc000000000000038000ccd00000000000003fc001fff0000fcbf800000e6668000000000000000000c0c7800000030f384781fe01ffff8007801fc0f00000001fe0ff0ff032001f80e00033340000000000000
  | 1, 4 => 0x3c0000799fffff0000000079e7cc00073ff599afffa00000000000606000000001879c200000f007863c3003cf3e079838000cc000006659400c80700000000000fff2801ff8e00000000001f97f00000
  | 1, 5 => 0xff3f387fc3fcfcf0c1987e01818c0c60440798708f30700000000000f03f7fe000ffffffffffffe186fffff1c0007f800003fffe007fe3999a00000007ffffff00073fc0000fff0fff2fe1ff8000033019815e07efff20
  | 1, 6 => 0x6060000030f2006103999a0000000665972aca800001e1800000c3c801e47ffffc0000001ffff000001cffd00000003ff01f800039ffa0007ff80000000003fc001fff0000ffff80000000003c31e0180078f33c0
  | 1, 7 => 0xe0f0e0003c3003cf3e679801e00c0c786407987c8f3000001ff8ff0ffc3fffffc0e666b30198159965cab20e3332fffffffccd346affe38000cc06605665972ac8003c00000f0c00f30f81e60e666b3359955f97ffff2a
  | 1, 8 => 0xff00003ffc03c01e07980198000066506640320ca8000000000000f03f0000000786000000001e79f3000e3fff9997fffc0035ff80001818000000006187c80007333599accaa0000000000e00033000001ffe5003ff
  | 1, 9 => 0xe33329994cd54cd346a9abfffff0000000079e40000380001e1c00000f3cf99e60000030300001ff80003ff00fff8003fffc0001ff80000000c0c00000618400c207000199a0000ccb280000006063c31e1181879c23c8
  | 1, 10 => 0xe0ffe7873fff3fff3fe7fe01818f0c7846001e3ccf0000001ffffffff03f7fffff07873c39e1981e79003cc000007fffffffffffffffe3999accd66556659400cabffffffffffffccb2e55950e666bff5ff5ff97fffffa
  | 1, 11 => 0x1cccd666b32abffcb957fe01fe000000007fe03f0ffc03331818cca8ccb0e51950e666bff5ff5fe07effff01c000666b302b32cb95655c1e1cc0c6044079e7ccc2003031818c0880000000000e7f83335ffe199650032a
  | 1, 12 => 0xfffff80000003ff01f800001e18c0c604407803c0003f3f3c0000000cfbefdc000ff80c3c7e1861e06f0fcc000007f800003c0fdfffe001ff8c0c7ffc000000000003300000ffa0ffc07e1ff807fffffffffe0000003ff
  | 1, 13 => 0xc0c00000003c0fdff801c6665fffffff81a0000ffffc0000000000ffff800007078700000001fe7fffc00e0f0e7873c3303cf3e600001fe00007ff87fe0000fffff3340000000ffffffe007ff873fffe199fffff33ff
  | 1, 14 => 0xc0000030203ff01807fe38000c0c00007ff9400ffc03fc0000fff0ffff7ffff8000000000001e000fc0001cffd00000003ffcbfd00038000ffd7f87ffffffffff83c39e1cf0ccfffcf99ff8e66680000001996500000
  | 1, 15 => 0x1cccd0000000000000000039980ccd66506659720ca800001e00f00cf03f7ffe00e6668000000019010000000fff800003c3ffffffffe3999aff07f87800000000383ff9e1cfffc0f3cf99e6006063fc1fe1ff87fffff0
  | 2, 0 => 0x1c0007fe80003fffe007fe39fe0ccd7ff87ff97f0ffc03031ffaffaf0c3cf99fd707873c3800001e79f33cc1f0f1f873c333c30c19f99c7e1df3ef866879efcdf33ffffe0000000fffffffff8e666b33599558064cab20
  | 2, 1 => 0x3fc03c001f87e000000c0c00000000000003f3f3de1cf0ccffbffffe60e66680000001f900fc00000ffff863fffc30f3fff9000000ff07f87f8003f0fc07333599accaacc8064195000000001fe01ff80fc3ff
  | 2, 2 => 0xffffffffffffc3cf3e6799c1e1cf0e7866000000000000001fffffff00007fffffffffffffffffffffffc00e3332801401400d000000a01818ffc7fc7fe1fffffe0000000000000003c79800007f83fc1fffffffefffff
  | 2, 3 => 0x1cfcd0003c3033ecbf579839ffaccd7ffd00000000007f3f7ffffffffcf3e77ff80606303181101861c23c81f000078c0003c30c00067fe7e7003803801e000001c03300000cca0ffc0641ff800003c31e0181879f33c8
  | 2, 4 => 0x1cccd0000000300c99500000000ccc00007ff9400fff80001e1c0000003c001e000606303181101e00003cc1cccd0000000332cb956543999accd66557ffffffffc73335980cc0afcbffff907ffffc00000001f8100000
  | 2, 5 => 0xff00000000003ff00007fe00000ff07f87f8193fafc3ffffe0000000f03f7fe0000606000000019865ca8001c000666b32ab32ca0065401818fffffff861e7ccffc73ff599afffafff2ff5fff19997fffffffe6fefffff
  | 2, 6 => 0x1cfffe66bffff32cbffe5401818c0c6044079e7ccf3003031e1cf0cc0c3cf99e60e7ffc001ffff9965ffc00000000003c003c0fdfff80000000007f80781fbfffc07c3c7ffffffff0c3067ff807f80001ffe1e000fc3f0
  | 2, 7 => 0xf0c606302203cc3e4799c7fff332ffffffe6bfffff83031e1cf08c0f3cf99e67f80000000001ffff0000000fc00003f3833e01f07ddc1e1cf0e7866001e3ccf0003ff1818fff8fff0ff1ff8000000000001e07effff0
  | 2, 8 => 0xf0c6063c3203c01e0799c7fff332ffff99a6bff354700018180000ccb280184007873c31e1981879f33c8ff0f39f9c3cdfc33c1b86600000ff07f87f81fbff00073301ffaffa0fcbffe1fd707873ff9ff9e1e79f33cc
  | 2, 9 => 0xf0c0003c3003cf3e6799c1e1c0000000079e7ccf307000001a00000c80800050e660333400019965c832a00c0c6063c22030c3e47903999affd7fd7e65972acabfc001fff0000cfbe801f70e000333400019965cab2a
  | 2, 10 => 0x1cffd666bffeb32cb95655c0000f0e00000780000f3003c31818c0880f30f918400786000000001e00f000000ff07f8003fc3ffc0781e3999affd7fd780000000007000199a0000ffff801ff8078600000001fe7fffc00
  | 2, 11 => 0x1cccd666b32a8320200655fffffccd000000000000007000199a0000fffffffffff8003ffffe1ffffffffffe3002fffffffc0000007ffc1ffff0e7fff879e7fff300000000000000f00001e600606000181001861c2308
  | 2, 12 => 0xe0ffe000000003cf3e60000198000000007fe0320ffffcfce1e70f73f3c30661b8e666bff5ff5ff97f003fa1cccd666b32a830c384001c6005fff80078006805003ffffffe0ffff000000000706063c3800001e79c23cc
  | 2, 13 => 0x1cccd660332ab32cb95654380000c1000078610000cc70001fe0ff0ffcbfffff871f9f7ffffffe1ef9f33ff1c00066680003ff00007fe01818ccc66450618708c23fcfce7e73f77f0c306619807f83ffe001fff80fc000
  | 2, 14 => 0xf0c7803c3303cf3e6799ffffffffffffffe0000ffc7333401a00a00c80800050ffffc3c61fe7e1860cc33e00007803c0303cf3e678001e18f0c7866079e7ccf3070001fff0000ccb2801ff8e7e6b335f9d5ffe5fabff
  | 2, 15 => 0xfffffffffffffff01f87ffc666533299aa8000000000000000000000f000001f80e7febfc1fffe00000000000c0c6063022030f38461001818f0c784606187c8f2073ff5fe0ff0fffffffff8007863c31e1901e79f23cc
  | 3, 0 => 0xff0007ffc0003c000007e03999accd6655665972a00000001fe0ff0ff03f7fff8007f800019941ff80fc32ae0f0e0003c3303cf3e6001fffff0f3fffff9e1bff0dc03fff818ffff0f30fffe60e00033340001ffe4003ff
  | 3, 1 => 0xe00007873c03000f1e678001e18c0c7864079e7ccf338ccca665335503400006aff8003ffe0001ff80003ffe0f0e7803c3303cf3e6799fe7e7ffffffff9e1833ffc733358180000ccb2e55847ffffffffffffe07effff0
  | 3, 2 => 0x1cffd666b32abffcbfd655ffffffffffff879e7cc00383c3800000000000000007fffffc39e199fffffffcc1ccc0666b3283320190655fffff0007ff87ffffffffc03031818c088fff0e11ff8e7fe8001ffe1ffe5febff
  | 3, 3 => 0xff0f380000003c33c1b801c6665000000079bfbff00070001f9a0000ccbe801f5007ffc001ffffff80fffff1c00000000003ff00007fe000000000000781fbfffc383031e1cc0880f3ce11e600000303180101861c2308
  | 3, 4 => 0xe3332e617316b0dc99564bc7fe5332fffaffe6bf5fff8ccca6653355fffffffff8e0003ff5fe1e0000000001cfff8000000332cbff80039ffaffd7ffffffffffffc000018180000ccb08019570787000000001e79f33cc
  | 3, 5 => 0x1cc0c666b022332cb84654381820f10791f8418330c87c3fe1e30f3ff0c307e19ff8003ffe0001ffffffffffffff879c3fcfcf0c1986ffe7e70f39fbbf9e18f70dc00001980cc0ac03265590007f80001ffe1e000fc000
  | 3, 6 => 0xe0f0e780000003cf3e678039e18ccd78647ff97c8ffc73334000cca0000000000700003ff9fe1ffe7fffffc00f006063c3003c01e079801fe00007ff80780000f3003c31818f0c80f30e11e600606300180101861c2300
  | 3, 7 => 0x1cccd666b32abff00007ffc1e1cffe7fe7ff9ffffff000001fe00000f03f001f8719994cca66abe6feffcd51cccd00000003f2ffff80000000ff07f87e01932ac8073335ffaffaffcbfe55fd007863c31e1980078f33c0
  | 3, 8 => 0x7803c03000f1e67803999affd66557e5ff2afe87000199a00000f30801e6006063031e1101e61f23cc1c00066680003f2ffffe543999a0000000665972a00003335e18ffaf0c3cfffe4701810c0860880618310c4
  | 3, 9 => 0x1ccc00000000332cb900003999a0006655665972a0000303000000000f30e10007f9f9cfce7eefe79e3dcf71c00066680003f2ca007f5fffff00000007ffffff003fcfce7e73f77f3c30667bfffffffc1fe1fffffffff0
  | 3, 10 => 0x6060000030f3e6611c60053328002800680500003c31818f0c80f30f81e60f878f3f61e67f9e70cf3bff0007ffc00000001ff801fffe0ffffff87fffff0ffc73335980cc0a0000000000e666b33400019965cab2a
  | 3, 11 => 0x1cccd000332833201906543999a0007fd07e5fffffebffffffe0ff0f0fc0801f8707873c31e1181e79f33c81cff0666bffc3ff01f87fe3999a0006040665972ac2003031e18f08c0f3cf99e67f87ffffe1e7e007f0fc00
  | 3, 12 => 0x1f00067ec0003ffce007fffe000fff80000780000f3070001ffa0000ffc0001ff8f878c0000001e1860cc001ffff878ffffc000dff801c7fff002ffff81a03ff01403ffffffffff00007ffff80606303181101861f2308
  | 3, 13 => 0xf0c6063c320000000001ff99afff80007ffffffffc00001fe0ff0fc03e7ddf0006063c31e1181879f33081cccd0000000332fbf70003800000000007ff9400000733340000000ffffffe000e000333400019965cab2a
  | 3, 14 => 0xc0c6603302b30cb956403f9fb00000007e79f3b0007003599a000a0032814007000000000001fff9003ff000007fffffffc30c19ffe38000ccd00006019000c8000001fe0ff0f003c001e07fffffffffffe1e61f23cc
  | 3, 15 => 0x1cccd666b32a830c38461001818000780006187c8f007333599accaafff2e55950e00033340001f965003fa1ffffe7effffff3cfffe763f9fb0f18799fe79f3b0cfffffffff0000fffffffff800003c000001e07efffc0
  | 4, 0 => 0xe00007ffc00003cf2007fe3f9fbcfde7ddfe79f3bcec7333599accaacc80001950e000333598019965c832ae0f0e7873c33000f1e600000000ff07f87801e3cc003ffffffffffff003c799e00e7e6b335f9d59f65fabee
  | 4, 1 => 0x1c00000680003ff02007fffe01ffff8007ffe03f0fff83c39e1cf0cc0f3cf99e600000003e01e1e07effc0ffffffe66b32abffffffe5401818c0c6044079e7ccc20733340000000fff2e54000000000000001ff80fc3ff
  | 4, 2 => 0xcc00003fe83f201f87f5c1ffc0007ff8079e7cc000733340000000fcbfe54000e7e6b33599559f65fab2a1c00000000003fffe007fe38000ccd00007fffc00ffc03ff4000fffa00007f4000e660000199419965c832a
  | 4, 3 => 0xf0c6063c3203cc200799fe7e73f39fbbf8678f70cc03c31818f0c00f30f91e600606303181101879f33c800c0c7803c23030f3e679001818fffffff8618708ffc03c00000f0c00f00781e60e7feb335fff5e064febf0
  | 4, 4 => 0xc0c0000000000000000001818c0c60446658708ca87c0019fb0000fcf38019d8e0003ff40001e07e003f0ff0007ffc0003ff000000038000fff80007ff9400ffc03c31818f0880f30f91e40e7febff5ffffff80fc3ff
  | 4, 5 => 0xfffff87fc3fcfff0e1987e3999aff07fd7fe5fffffebfffffffffffffff2801ff806063031e1100000f03c01c000666800033eca007dc3999affd7fd7800000000073ff5980fffafff2ff5ff807863031e1901e61f2308
  | 4, 6 => 0xe0f0e0003c3003cf3e60003999a0006650665972a00003c31818c0880f3cf99847ffffffffffffe07effc00fffffe66bffe800000000001e18f0c7866061e7ccf2003330000cca0ccb0e51950e66680000001fffffffff
  | 4, 7 => 0xf000003c303ff00007fe01fe00007ff800003c0f0000001fffffffffffffe007f807c03ffe01e001fc3f01c0007f800003f2fe007e001e00c0c000007987c0c2070001ffa0000ffff001ffffffffffffffe1e79003cc
  | 4, 8 => 0xfffff807c03c3ffffffffe01e18c0c786407987c8f3000001ff80000ffff801ff807873031e1981e61f33ccff0001f9c0003c33c0006638000ccd7f807e597f0fe8700000000000ccb2e540070787300180101e79f3300
  | 4, 9 => 0xc0c7fe3fe3c30c3846103999accd6655000000000380001ffcff0f0f3c801e6007863031e1901e79f33ccfffff8000000030f3e6001fe7e73f387bbf9e78370dc733346653355ccb2e546a8e666b335ff55f965febfa
  | 4, 10 => 0xe0000000000003cf200799ffe18ffff8647ffffc8ffc033300000000ccb0e5000007fe3c31fff9fff9ff3ff00f0e6063c3303cf3e6799f8000fcf00007fff400ffffc001fff00000c3c801e40e0003ff40001e07e003f0
  | 4, 11 => 0x1cccd0000000332fbf700001e18ffc7fe7ff9ffffff000001800f0080030791e000000000000018064ca800e0f0e7873c3303c01e079839ffaccd7ffd7fffffffffff335fffffaf0000000000f8003ffe0001e186003ff
  | 4, 12 => 0x1c0c16668308b32ca11655fffff00f807807e07ff03c03ffffff000000007fffff07ff3c39fff8000000000ff0007ffc000000fe00001fe005fff8002ffffc05fff80001fffffff0f3c801ffff80000000000000000000
  | 4, 13 => 0xf0c0063c3003c03e0799fffe00007ff87fffff0fff83c39fffffff0f3cf99fff199940000000669a3540000ff00003ffc3ff01f87fe01980c0c66506658720ca800001980ff0af0327f5f8718000cca0000669a000d5
  | 4, 14 => 0xe00f1f8703ccc3cf219f9801fe0ff07fff8000000003fc001fff0000fcbf801fd71ffffffffffe0680003ffff0f3879c3ccfc30c19867fffff00fffff87e07ff03f83fc1e1cfff00f3c801e671801400a0001fffffffff
  | 4, 15 => 0x1c0007fe8000000000000001e18c0c000007987c8f3003ff1818fff80f30f91e60e0003ff5fe1fe07effff0e0f0e7873c3303cc20079800000cc07f85781fbfffc070001ffa0000ccb280195000003ffffffe007f03fff
  | 5, 0 => 0xc007863c23030f3e6791c1e1cf0e786607987c8f33ffffe67f33f50fc08006ff18003ffe0000669a003ffe00007873c0003cf3e079800000c006004781fbffc03fc03ffff000ff0ff87e198e7fe80000001f97fffc00
  | 5, 1 => 0xf0c7863c3303cf1e679838000ccd00000019400003fffc00000000fffffe0007ffffc001ffe1ff80fc3fffcccd7e7b32ab3efb957ddfffff00000007e5ffff0000000181800000c30801840e666b33599559f65cabee
  | 5, 2 => 0x3cf3e6799c1e1c0fe07e1ff81c330f003031e18f08c0c00781e471fffcccbfffe000000000ff0000003fffffffe000003999accd000000000000007333599accaa334d1aa6a8e00033359815ffe5cabff
  | 5, 3 => 0x606000003c00007983999accd6655001972a0007300199ac080ccb2e019570000303000001e7900308ffff000000003ffffff80039fe0ccd00007ff97f0ca870001ffaff0fccb2801950060630318111fffffffff
  | 5, 4 => 0xff06063ffc3ffc3f87fe01e18c0c786407983c8f307333400000000c30e100000000303000001e6100308e0f0e606000003cf3e679838000ffd00007e5fc00fe800001818f0080f30f91e6000063c31e0180079f33c0
  | 5, 5 => 0xffffffffffffffffe007ffc666500f807801a000003f83c0000000000f3cf8000707870c09e1980618f30c400f0c7fe3ff3c3cc3e479801818c0c6044001e3cc00003c31998ffca0f30f91e60e666bc01e019997dfbbc0
  | 5, 6 => 0xffc0c7fffc233ffffe67fe01ff8c0c7ffc7fe03f0ffc000019800000f03f7fff80e666b3359955f965cabfa1c00d00000003c0ffff80039fe000000007ffffff0007000199a0000fff0801ff807863c39e1981e61f23cc
  | 5, 7 => 0xe3332fffccd7ccd346a9abfe7e7000000079e78f700383c39e1cf0ccf0c306619807f80001ffe1ff8000000e00007873c3303cf20079800000ccc6605661972aca383c39e00f00c0f3cf9800719997fcbfebfe6feffff5
  | 5, 8 => 0xe0302000000000c306200038000ccd00000618400c2000000000fffffffffffff807f80001ffe0007f03c001c00066680003fffe007fffe1ff3f3879ff86783f0cc00001fe0ff0f0030791e07f9f9ffffffffe79e3dfff
  | 5, 9 => 0xe3332fffffffc3f02007ffc0000f0e00007fe0000ffc7330199acca0ccb2801957f879cfce1e6fe1ff0fc33e0f0e000302003cf3e66103e1e30f18799879e7ccf300f0f3879c3993c71e338c8e7febfc1fffffffffffff
  | 5, 10 => 0xffc00000003ffc3fc00001ff8ffc7fff800000000003c31818f0c80f30f9000006063ff1ff1e1879f33c81c0007e680003fffa007ffffe1cfff80007ffffccffc03001818c0800c30e01847ffffc0000001ffe500000
  | 5, 11 => 0xff0007ffc0003fffe007fe01818c0c60440018308c007333599accaaccb2e5595700003ff800001e79003ccff000007ffc3c3f03ff81fc667f33299af99a68df35783c39e00f00c003c799e000606333199159865cab28
  | 5, 12 => 0xfffffffebfebfffffffff401fe00007ff86640320cab83c39e1cc0880f3cf99e6707873c39e1981e79f03ccfcfcf666b32ab3efbf765439fffffd7ffffe5fffffebfc03ffff000fffff81fff8e7feb335fff5ffe5febff
  | 5, 13 => 0x1f0f1878c3ccfc3fe1f86639ffaccd667d67f972acbfffffe000f0c0fffffffe6707873c39e199fe7ffffcc1cfcf666bf3bb32cbf7655ffe00ffff8607ffffc0fff83c39e1cf0cc0f3c80000006063ff1ff1fe07effff0
  | 5, 14 => 0xff3f39f9cfddc0000000003999af0c78467e5fffff207333599accaafcbfe55950060630318111f87ffff08fffff807ffffc3f020001e01fe00007ff800003f000383c39818f0c80f3cf99e60e666b3359954000000000
  | 5, 15 => 0xe0f0e7ff3c3303cf3e67983999accfe67d665972acbffc001fff0000ffffffffff07ff3c39fff81e79ff3cc1cccd0003fc03f2cbfd7e1fffff00000007ffffff00073ff599affaafff2ff5fd7fe66bfffff5ffffffffff
  | 6, 0 => 0x1cccd666bffeb32cb957fe3e1e30f1800078618330cc00001fe0ff00f03f7fff87e7e7bf3df9dd9f7dfbbee00ff000000003fffdff80039ffaffd7fffe65972aca800001fe0cc0af03f655f87fe66bfff9955ffffcabff
  | 6, 1 => 0xc0c7873c33030c384799c1e1cf0e7866079e7ccffc73335fffffffccb2e55ff8e7fff335fffe0000ffc00e0f0e7873c3303c000079839ffaccd7ffd07987c8f3003335818ccaa0c30e55840e666bff5ff5ffffffffff
  | 6, 2 => 0x1fcfde7ef3eefc30c198663999affd7fd7fe5ffff003ffffe000ff00ffffffff87fffffffffffff97fffffa000007ffc003c000000001c1e1c00e786007807c0f3383c39ffff0cc0f3cf99ff807f800000001ff80003ff
  | 6, 3 => 0x1fcfde66b32abf3cf9de5439ffaccd7ffd7fe03f0fff8ffca0000000ffcd7ea007ffffc0000001ffe5fe8001cccd0068028332cb9501439ffaccd7ffd67d97eafbbffffe1ff0ff30fc08001ff07873f3df9dc1e79f33ee
  | 6, 4 => 0xfcfcf7ffbffbffeffffffc00000ff07f87f81fb2afc07c3c61e30f33f0c3067ff800003fc1fe1fe000003f01cfcd666bf3a8000000001fe00000f800007e040003fffffffffffff000000000707ffc001fffe1e79ffc00
  | 6, 5 => 0xff00ffffffc3fc0fffffe000000ff00007801f80f00000001fe0ff0fffff7ffff8e06083041845810408822e0ff07873ffc3fff3f87fffffff00000007fffffffff83ff8000fff0fffcff9ff8e7feb335fff5ffe4febff
  | 6, 6 => 0x1cccd6063022332cb95611fe01ffff8007801ffff003ffffe01f00f00fc0800000e666bff599559965cab2a1cffd666bffeb32cbfd6543999affd6655000000000000001fffffff0000000000fe7ef3f79f77fffffffff
  | 6, 7 => 0xfcfcf00000003feffff80001fff0007fffffe03f0fffffffffe00000ffffffff8707873c39e1981e79c23ccffffff87fc3f03ff3e679e3999accd6655665f7eecab8fffe00500f0034000002807870001e1980000f3000
  | 6, 8 => 0xfffff807c03c3ff0e1987e00000ff07f87f81fbfffc073335fe0ff0fccb2e5400007ffc001fffffffffffffffffffffffffffffe000003999affd00007e5fffffe803ffe000fff0ffc07e1ffff8003fc00001ffff003f0
  | 6, 9 => 0xffffffffc03fc00fe078003f99acfde6557e79f2acec73335f9afcaeccbefddf57fffffffffe1e000000000e000e787000303cf206799c1e1c00e006007804000338ccca00500500000000007f878fffe1e67ffff0cfff
  | 6, 10 => 0xe0f0e7ff3c33c3cffe7f99c1e1cc0c0000079e7ccc2003ffffffffff00007fe000e6603ff5ff5ff97fffffa1cccd7e6bf2bbf2fffffd5fe000fff8007ffffc00fff8ccca0050050fffffffff8e7fe8035ffe1ff81fc3ff
  | 6, 11 => 0xe3332ff97fd7c000000001fe000fff8007ffffc0fffc7c3c60030030f0c306619f19997ffffffe0000000001cffd666b32abff01f8001fffffffffffff81f800fc003fc0000fff0ffc0781fffffffc0000001fffffc000
  | 6, 12 => 0x7ffffffc00000079800000ff07806781fbfffc3ffffffffffff0f00781e60007800001e61e1800c0331fcfde7ef3eec000000001fe000fffff87f81fbfffc003ffffe0fffff03f7fff8000000001fe1e0000ffc00
  | 6, 13 => 0x1cffd666bffebffffffffe3999affffffffe5ffffffc00001ffcffcf0000001fe0e666b3359955f97fffffafffff8003ffffffffff8003999accd665560410220887333599accaafffffff950e666803599419901c832a
  | 6, 14 => 0xfff8003ffc00001ff801c06043021822079e7ccf338cc086653044334d1886a8e666bffffffffffffffff000007f83fc3fffffffffe000000000000781fbfffc003fc0000fff0fc807e1fd707870001e0001e79f33c0
  | 6, 15 => 0xe300000000000cd340000000000fc07e07781fbfff8073ff199afff8fff2ff1fff1801400a00000000000001cffd7febfebfffffffff5fffffccd00007ffffffffc7333599accaafcb2ff595707810c09e1881e18f13cc
  | 7, 0 => 0x1cc0c6668000332cb84655fe000fff80007fff800fff83c39e7df3dd0f3cf99ee8fff8c3c7ffe7e1860cc33fffff807c03c3ffffff81e3e0000f18781f8618330cc03ff1818c088fff0ff184700003c39e0181e79003cc
  | 7, 1 => 0x303081840c44c10408823c6665330198299a68d53407333599affaa000000000707873c39e1981e78f33ccff0007ffffffffffe007fffe000ff07f87ffffffffc3ffffe01f00f00fc08000780000000000019965cab2a
  | 7, 2 => 0xe000218100010003002001c1e1cf0e7ffe079e7ccffc73335ffaffaffffffffff807ff0001fff9ff80ff3ff00ff07fffffffff01f87fe39ffaccd7e757ff97fafb800001fe0ff0ff0007e0000e7fe8001ffe1ff80fc3ff
  | 7, 3 => 0x7803c0fc00c1986039ffaccd7ffd7ff87f8ffc73ff5ffafffffcbfffffd700003c380000000000000e0f0e7873c3303c01e0000000000000000001fc0f00383c01e1cf0cc0f3cf99e60f878c3c61e67e0060cc30
  | 7, 4 => 0xe300019940000000000001c666500019a819a68d535473ffffffffffccb2ffffff07873c3801801e79003cc1cccd666bfeabc001f87e00066500019aa80000d5003fffff818c088fffffff840f878ffc7fe7fe1feffff3
  | 7, 5 => 0x1c000666800033200006543999accd66550618400c23fc001fffff0fffff801ff800000001e0000000f03c01cccd7e6bf2b800f1e67800000000000007800000fc38c0ca6650315304d02a08f19994cca66aa6680340d5
  | 7, 6 => 0x3320000655c6005332800299a68d535473f35ffaffefffbffffff007863331ff95fe65febfc1cccd666b32a80001950003999affd7fd7fe5ffffca87333599affaafff2ff5ff807ffc001fffe000000000
  | 7, 7 => 0xfffff807c00003f020001fffe1c00000007ffffff003fc001fff000f003f81e000e666b3f59f57f967cef3a1f0f1800c00c003000000601e1cc0c786606187ccc2073fff99afffffff2fffff8e666b3359955e07effc00
  | 7, 8 => 0x1cccd7f800003f2ff957e03e1e3fff879ff8618330cc03fc0000ffffffc07e1ff8e7feb335fff5ffe5feb2a1cccd7e6bfebbf2fbff7f43999accd6655601932a00070035ffa000f003f81e00707873c39e1981879f33c8
  | 7, 9 => 0xfffe063fffc30c3ffe11c6005fffffff8006805ffc7f3f79fbcfbbccb2e5595000000001ffe1ff80003fffffff80000003c001f800039fffccd7fff8000000003fffffffffffff0c306619800003ffffffe0000003ff
  | 7, 10 => 0x7ffc00000000007fffffffff07f87800000000000000000ff00f03f7fe00701813c39e1980618313cce3332801401403f020001ffe01ffff800787ffc0f03f83c39e1cf00c0f3cf99e60e666b3359955997fcbf2a
  | 7, 11 => 0xff0007f800003fffe007ffc1ffff0e787e079e7ccf3380001e1c00000f3c800007fe603fff9941ffffc83ffe30007f97fc3fcdfdfffea39f9accd7e75665972aca87333599a00a0ccb2801950e666b335ff55f97fffffa
  | 7, 12 => 0xe33329994cd57ff346affe00018c0c000400184080007f3f7ffbffbffcffffffd8e000333598140000000000000000000000cd346a9aa3999aff07f87f81fbfffc073ff4000fff0ccb2e54007f8003ffe0001ffff0032a
  | 7, 13 => 0xe3f3ef9f7cf743cf3e6798001e30000799800003300073335f9accaaccbee55f5707fffc39fffe1e79f33ccff0007ffc0003fcfe007f8000000007f87f81fbff003fc03e0000000f03fffe00007fe3031fff01861c2308
  | 7, 14 => 0x1c00d0000000000ca050003e1e30f18799ffffffffff83c39fe0ff0fff3fffff8000003ffe001ffffffffff00ffc7fe3fffffffffffffc0000ffe0000079e400f33ffffe00000f0ffffffe07ffffffc380001fffffffcc
  | 7, 15 => 0xe0f0e0000000000f1e60003999accd665567df7eefbb83c38000f0c00f00781e60e006b33400140000000001ffff80000003c30dff80001fe0ff07ffff81fbfffc003ffe000fffff0c37fe198e7feb335fff5f965febfa
  | 8, 0 => 0xff0007ffc0003fffe00799c1e1cf0e7fe7879e7fff33800006040000030c000627fffffffe0001ffffffc001cfffe66b33eb32cb95655c0000ffe00007fffc00ffffc03ffffffff003f81fff8f87803c61e61e1860c033
  | 8, 1 => 0x33003c0fdffe403999accd7e5566597eafab8ffca665fff5ffc07e1ff8e666b3359955ffffcabff000007f80003fc0fdff8003999affd66557e5fffffe8733359fbcfbbccb2e559df07fffffffffe1e79fffff
  | 8, 2 => 0xff00003ffc33e01f07dc00000000000078618330cc73f340000000cfb2fd4000e666830418459965ca822e0c0c787302203cf200799fffff0000000665972a00073335ffaffaffc807e1fd0e666b335ff559965cab2a
  | 8, 3 => 0x1cff0666bffc000000000001818c0c7fc47e187f8fe07333581ac0a80cb0e11850e000333400019f65003eee3f3ef877c3703df3e679a3e1e30f1fffff8618330cfffffffff00ff0fff81e078e666bff5ff5f997dfbbea
  | 8, 4 => 0x7f8ffcffc0fdfffe600000ff07f87f81fbf0fc003ff4000fffaffc07f5fff19994cca66aa0618310c41cc0c7febfe3ff2ffffff5fffff00180187ffffff00c73ff599afffafff2fe1fffffffffffffffe000fc3f0
  | 8, 5 => 0xff00003ffc3ff01907fe0000000000000000000ffc7333599accaa003281400707803c3800001e79f03ccff0007ffc0003fffe007fe01fe50007ffaffe03f5fff83c39e1cf0cc0f3ff9fe67fe66bffe0001ffffcabff
  | 8, 6 => 0xfffff807c03c03f000001ffe01afff8005001fc0a00003ffe000ffff00007e000700003ff80001fe7f003fc1cccd666b32ab32cbffe55f9ffefcf7fff7fff7fefff83c3fe1cf0cf0f3cf9fe60e666bf3df9dd9965cabee
  | 8, 7 => 0xe3000001400000d000000bc6665332800019a68d5357fc03ffff000f003f81fff807ffc00001e000000000000c0c7863c23030c38461001fe00007fffffe03fffffffc39ffff0cc0f3cf99e67ffffffc1fe1fffffffc00
  | 8, 8 => 0xc0c7fe3fe3c00000000001818ccd66550618708ca873ff599accaafffffff957fffffffffffe0000000001f00000000003c30c000003e1e30f18799f8618000cf83c3801c00c00f3cf980600606303181119965cab2a
  | 8, 9 => 0x7f83fc3fc0fdfffe001fe00007ff87fe1bf3ffc00000000ff00f0007e1f8000003fc1fe1e0000f03c01cffd0003ffc3ffffffffe01fe00007ff87f803f0ff070001fffffffccb2801ff8f86083c61845e18608833
  | 8, 10 => 0xfffffe67f33eb3fcb9565e38000ccd00006659400cab83ff9ffcffff0f3cf99e60000000000001ffff003fffffffffffffff32cb95001fe00000f80007fe0400fff83c39e1c00000f3c801e6707873c39e1981e79f33cc
  | 8, 11 => 0xfffff807003003f0200019ffffffff80007fffc00fff83001e1cc0800f3ce01e6000003ffffffe1f81003fffffffffff32a800000000001818c0c00000618708c23ffc39ffff0cc0000000000e07883041e65e1840c833
  | 8, 12 => 0xff0001f9c0003cf3c001ee00000fffff87f81fbffffff3f3de1cf0cccfbefdde67f8003ffe0001ffff003ffff0007ffc0003fffe07ffe00000fc07e07601f3eef8000001fe0ff0ff03fffff80e666b33599559965cab2a
  | 8, 13 => 0xff0000003c3ff00007ffc6665000000001a00000000000001f00f0000000007ff8003ffe0001ffff0cffffff0e7fffc333fffe007fe01e000007fe07fe03f0fffff031fffc088ffffe11ffff8003ffe0001ffe5003ff
  | 8, 14 => 0xff00003ffc3ff01f8799fe000f0e00007fffc00f3000001fffffff0000001ff8e7fff335ffff9965cab2ae0ff21813ffd3ff31fa7fe00000ccd66550000000cabffffe000fff0ffffffe000f9f9c3c67eefe1863dc33
  | 8, 15 => 0xffffffffc03c3fffe007fe01fff000000000003ff00380039e1c000c0f3cf99e67ffffc03e01e01e010000ce0f0c7873c3203cf3e479839ffaccd7ff87ff97faffffffffe1cf0cc0f3cf99e60e666bfff99559965cabff
  | 9, 0 => 0xfffffffffffffffcbfd7fe399faccd67dd7e7973acec73ff5ffaffffffff7ffff8e0003335fe15ffe5febfffffffffffffff3efbf77ddc1e1cf0e786600003c0f0003334000ccaa0000654007fff83fffffe1ff80fc3ff
  | 9, 1 => 0x1cffd7febffffc0fdfffe1c066430219aa19a60d435403300000cca0ffc0001ffffffffffffffe0000003ff1fffde7efffefffcffdffe39fe0ccd7ffd7ff97faffc03331ff8ffaffcbfffffd0007800001e61ff800c3ff
  | 9, 2 => 0xfffffff83ffffffffffffe01e00f007866079e3ccf30033000000000fc807e000007f80001ffe1ff80fffff1c00066680003ffca00655c1ffcf0e7ffe7fe03f0fffffffffffffff003f81e007f807fffe001e000000000
  | 9, 3 => 0x1cccd666bffff32cb95655fffff00000007f9ffff0038ccca6650055034d00a028e666b3359955f9e7cef3bfffff80033283ffffffe55fe01f00f8000000040000003fc0000fff0ffc07e1ff8e666bffffffe000000000
  | 9, 4 => 0xff000033283ff01f87fe3e1e30ff87f9f8618330fffffffe1cfffc000000000719994cca66aa669a35400e3ff01997ffc3ff35f87fe39f9afcd7e7767df7eefbb8ccca005335503401aa02f01810c086088000000000
  | 9, 5 => 0xe0c0c606302203cf38461001818c0c6044061870800383ff9ffcffff0000000000e6063ff5e119f97ff33fae0f0e7873fffc3cf3e6799fe000ccd00007fffc00ca87f3379fbccabccb3e579571ff9400bffe1ff80fc3ff
  | 9, 6 => 0xe0f0e7873ff303cf3e67980000000000007ffffffffffffffffff0cc0000000000000000000001fffffffffe0f0e7873c3303cf3e679801fff0007fff87e07ff03f83c39e1cf0ccffffffffff18000cca0001ffff003ff
  | 9, 7 => 0xe0f0e7873ff33fcf3fe7f9fe01f0000000001fc0f00000001e1cf0cc0000001e60fff8c3c7ffe7ff86fcfffe0fce7873f3b33ef3f67ddfffffccd6655000000000000000000ffff0000000000f878c3c61e66000000000
  | 9, 8 => 0x3ff01f87fe0000033299aa8000000357ffff9ffffffcffffff9fff07873ff9ff9fe07effff000000000000000001ff801ffffffcf7e777fffffffbbf3c39f9ef0cccfbef99f7707ff3ff9fffffffffffff
  | 9, 9 => 0x3f020001fffffff0e78667ffffff003ffff5ffffffaffffff5fffffffffffffffffffcabfffff0e7873c333ffffe6799fe000fffff807fffff0ffc000000000000ffffffe00000003fc1e019e07ef33f0
  | 9, 10 => 0xffffffffffffc30c384610000000007f800000000003fffffe1cfffcfffffffff807f83fc1ffffff80fc3ff000007803fc33c0f1fe7e001fe0000007807e000003ffffc1fff0000fffffe1ff807f83fc1fe1ffffeffff0
  | 9, 11 => 0xffccd666b32abffff95655ffffffffffffffe03f0003ffffffffffffffffffff87fffffffffffffffffffff00ff07803fff3fff1fe7fff9f9efcf7e77665972aca800001fe0ff00f03f7e1f87ffffffc1fe1fe07effff0
  | 9, 12 => 0xfcfcf7e7bf3b8000000001c1e1cffe78667f9ffccff3ffffe01f00f00000000007fe6680000001ffffca800fffffe66b32abffffff801fffffffff8667fffffffffffffffffccaafffffffffff807fffe001ffffffffff
  | 9, 13 => 0x3300000cd40cd00681abfffe0ffffff87fffc00fff80039e1c000c003c818007fffffffffffffffff33fffffffe6680003ffffffe55ffffffffffffff9ffffff3fffff99afffafffffffffffff83fffffe0000000000
  | 9, 14 => 0xffffffffffffc0001ff801fffffffffffffffffffffc03c00000f0c00000000007f8003ffe000199650032afffffffffffff320190655fffff0f18799fffffff0cffffffffffff0fffffffffffffffffe001fffffffc00
  | 9, 15 => 0x3f3f3df9efcee0f3cf99e6007f80000000000000000000cc07f83febff2fdffff5c1e1cf0e78660618708c23fffff99accaaccb2e55957fffffffffffffffefffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dd5fd542a83ff4ffffa81c9410f0e28602f9e540f32daaa1abf55f0fff4a81ffc078000014000be28f014092aa02abd57c3ff50a07fe92aafaa05507fa9fbff50193439e10f00c5d3cf99e07ffffffffffff55d7afebf
  | 0, 1 => 0xedf5fd542a83ffcffffa807999accd6655665972aca99202141000005d3ca80a0525043438a180be69503ccb6aa86afd57c3ffd2a07ffc9e1cf0e78662f9e7ccf3293c21010a0005f34f80a0407801419e180be28f03cc
  | 0, 2 => 0xe4f0e504280317cf3e62816d55055faaf80560400afffffff550aa0fffffffea0497f8155fffe1ffa8fc3ff49557ff83fc3fd4fdfffe0c9a1cf0c78462e9e7ccf23feaa1fff55f0aaeb8015fa4aabffc1fe1fea7effff0
  | 0, 3 => 0x24c0c6063022130c384611fffffaa85507d575ebf0009202101000004c30a00803ec443ff4ab41fb7f503fa7dddfd542a83ff6ffffa81ff550fffaaf87fffd40ffd93439c18e08c5d3cf99a45f554377eabe1ffed503ff
  | 0, 4 => 0xffaa87ffd57c3fffea07fe4981880840042618708403feaa1fff55f0ffffa81ffa4aabea81541f4056afc00ffaa87ffd57c3fffea07fffffffaa85507fffffff5024bfc0aaffff0aac05615fffd543ffeabe1ffff503ff
  | 0, 5 => 0x1b0f1878c3cce830c19866dbabfaa85507fe9ffff50193439410a00c5d3cf98a07b5543d7eabe1fff9503ff3cccd4442202b32cb95200dbabfffc7fc7fe9fffffe2daaa1abf55f0fff4a81ffad879dfdebfef41960debf
  | 0, 6 => 0xe4a08504000017cf2a0280361e35f7aff9d061833afe4bfc0aaffff0ffd47e1fff27873c39e198be79f33ccf6aa87afd57c3fff2a07fe791108880000445140000193421e18f0805d3cf81e41e44422200001996540100
  | 0, 7 => 0x49557d502a83fd4fdffa805989a8884405661972a40393c39e1cf0cc5f3cf99e65b7fe357ffff1ffe9fe3ff92ff02abfffc3ff51f87fefbbbfaa85507fedffff502daaa001f00f00ac080007beeeffff5ff5ffb7fffffa
  | 0, 8 => 0xffaa87ffd57c3fffea07ff49e18d0e78642f9a7c8f312555ffe0ff0fa02b57f587278728214018be79f3140490007f815403d4fca07e0c9818f0c68442e9e748f23ffffffffffffaaebd7f5ffffffffffffff55d7afebf
  | 0, 9 => 0x64d0e5042803174f3e6281fffffaa85507fffffff500f222199a44a0ccb2a019549550155eabe15580002bff6aa87afd57c3fff2a07ff25fe0557fff87fea3f0ffc0000000000005514280a05b554357eabe1ffe9503ff
  | 0, 10 => 0x6dd5fd542a83ff4ffffa8080a0cf0078062a9e3ccf0293c31010a0085f34f90a05b7fe357ffff1ffe9fe3ffbeeed6eff77ebffdbb57fe92aafaa05507fa9fbff50393c39410a00c5f3cf98a03268728214018ba79f3140
  | 0, 11 => 0xffffffffffffeabaf5fd7fff550aa800007fffd40503ffffffffffffaaebd7f5fad879cbc61e6f41960dc33a4f0c6873c3217cd3e4799fffffaa85507fffffff5024be80aaff5f0ffd4781ff8dafbc3c75e7f4186afc33
  | 0, 12 => 0xedf5fd542a83ffcffffa8149e18d0e78642f9a7c8f31fc3ff5f30f3fa0eb87e19d27063439a190be69d23ccfffffd542a83fffffffa8001a0050478402e8a3c0f2193439e10f00c5d3cf99e0497f800015401ffa8fc140
  | 0, 13 => 0xe4f0e7873c3317cf3e67987999accd6655665972aca92555f540aa0ff53f7fea07278728214018be79f3140648087841400174f2a0780daabfaa855078015ebf00292821a1c50c05f34a81e6324043c30a100ba79503c8
  | 0, 14 => 0x922a02abd57c00b000057fc9e10f0e78602f9e7c0f31b757f550aa0ffd3fffea024aabffc1fe1fea7effff0648087861420174f2a07904981880840042e9a74850193439c10e00c5d3cf99a07ffffeaa1541fffffffd40
  | 0, 15 => 0x2abd57c000000057efb110eed22507edfd40da8f222199a44a0ccb2a0195527063439a190be69d23ccffffffffffffeabaf5fd7e49010c0c20402e9a540d2193439e10f00c5d3cf99e049550155eabe1ffa8503ff
  | 1, 0 => 0x7dddfd542a83ff6ffffa812554000000007fea140503ffffffffffffaaebd7f5fb26873c31e118ba79f33c8a4f086873c3017cd3e0799ffffffffffffd575ebfaffb7d7f550aa0fff3fffea0200003c00a000aa78503c0
  | 1, 1 => 0xe4f0e7843c0317cf3e678010000dd02a807a9b140fc3ffffffffffffaaebd7f5f926843431e100ba69f03c8e4f087873c3017cf3e0798fbbbfaa85507fedffff5016d7de5e3af3fa0cb57e199e666a22110159965ca900
  | 1, 2 => 0x415579102a83c00255f8017dff088855007ffb7f050392821e1050005f3ca81e05f554377eabe1ffed503ff7dddfffc3fc3ff6fffffe125f40557faf87fea3c0ffd2555ff40fa0ff53f7ffe03eeefeaa1541ffb7fffd40
  | 1, 3 => 0xffffffffffffeabaf5fd7e79110ccd225044514008abfeaa1fff55f0ffffa81ffbeeefeaa1541f5157afc0064c0c7843402174f3a4780da01faa800078015c0f0012555ffe0ff0ff53f7fff85f554377eabe155c5002bf
  | 1, 4 => 0x80a00283143017c50a0799fffffaa85507fffffff503ffffffffffffaaebd7f5fb260628210010ba79d2140e4f087873c3017cf3e079879110cc822006659500c82faaa1bbf55f0fff6a81ffbec442aa00001fb7f50140
  | 1, 5 => 0x9b2f187bc3fce8b0c1987f49c18d0e68642f9a748f31f777f550aa0ffdbfffea00dafbd7dfffff4186afebfffaa87ffd57c3fffea07fffffffaa85507fffffff502fbfe1bbffff0fff6fe1ffa4aabfb81dc1fea7efff60
  | 1, 6 => 0x648087061020174f2a06907999accd6655665972acabdaaa1ebf55f0fffca81fffffffeaa1541fffffffd40fffffd542a83fffffffa81ffffffffffffd575ebfafffeaa1fff55f0ffffa81ffb26873c31e118ba79f33c8
  | 1, 7 => 0xe4f0e7873c3317cf3e679949e18d0e78642f9a7c8f31b757fff8ff8ffd3fffffc1e666b32198159965cab20c3332bbbddfd4cd346adfe7999acc86605665972ac8293c21a1cf0c05f34f81e63eeeffbb5dd5ffb7ffff6a
  | 1, 8 => 0x92ff02abfffc3ff51f87fe2198044566506648320ca9240015400000f53f280a07278728214018be79f3140415579102a83c00255f80049a1880850042e9a7c8500f333599accaa88a2c55155f554377eabe1ffed503ff
  | 1, 9 => 0xc33329994cd54cd346a9abfffffaa85507fffffff50393c39e1cf0cc5f3cf99e65b554357eabe1ffe9503ff005578002a83c00015f80049010c0c20402618500c20f222199a44a0ccb2a0195326873c31e118ba79f33c8
  | 1, 10 => 0xf6ffe7afffff3fff3fe7fec9a1cf0c78462e9e7ccf212555ffeffffff53f7fffff27873c39e198be79f33cc000002abd57c15450a07fe7999accd6655665972acabffffffffffffeefbf7fdfbeeeffff5ff5ffb7fffffa
  | 1, 11 => 0xbeeed6eff77ebffdbb57ff25fe0557fff87fea3f0ffcd333189acca8ccb0e51953eeeffff5ff5ffb7fffffa3cccd666b32ab32cb95655c9e1ce0c70462f9e7ccd2093031818c0880820c11045f7fc377fffe1dde5ec3bf
  | 1, 12 => 0xfffffd542a83fffffffa8149e18c0c70442f9a7c8d23f3f3d510a80edfbefdca044f80d699e186be2ef0fcc49557ff83fc3fd4fdfffe16dff8d5ffffc55706b8afe4bfc0aaffff0ffd47e1ff80000155eabe00000002bf
  | 1, 13 => 0x6dd5fd542a83ff4ffffa8104440557aaf80120000afffeaa1fff55f0ffffa81fff6fafeaa1541ffe7fffd40e4f0e7873c3317cf3e679925fe0557fff87fea3f0ffffffff550aa0fffffffea07ffd73fffebf9fffff33ff
  | 1, 14 => 0x92ea02abf57c3ff51a07ff7d550ddfaaf87ffb540fff6ffdffefffffffff7ffff802a800015401ea28fc140beffd4442a82bffdbfd281ffffffffffffffffffffffdbeb9ebff5fcfffcf99ff9e666a22110159965ca900
  | 1, 15 => 0x3cccd4442202a228b1500079990ccd66506659720ca92555ff40fa0ff53f7ffe01a4440020000011010000000000000000015450a0280fbbbfff87f87d455ebfac3dbff9ebffffcfffcff9ffb6eafffe1fe1ffa7fffff0
  | 2, 0 => 0xffaa87ffd57c3fffea07ff7dff0ddffff87ffb7f0ffd93439ebaf5ac5d3cf99fd727873c39e198be79f33cc1b0f1ad316b0e830c19d19cbe1df2e7866af9efcdf33fffffffffffffffffffff9e666b33599559965cab2a
  | 2, 1 => 0x5502a83fc03d451f87e049010c0c20400410400823f7f7ff5cfacfffbffffe63eeefeaa1541ffb7fffd4064d5ff863ea3d74f3fff9092aafff07f87fa9fbfffc0f333599accaaccb2e5595497f8155fffe1ffa8fc3ff
  | 2, 2 => 0xffffffffffffffffffffffc9e1cf0e7866051468ca3000000aaf55f000000015fffffffffffffffffffffff822200014014009000000adbabfffc7fc7fe9fffffe101419400a00c553c798a06dffbffdffffffffefffff
  | 2, 3 => 0xbcfcd6c73e32b7edbf57997dffaddffffd55716baafcff3f7bffdffbecf3e77df926063431a110ba69d23c81b0a0078c14c2830c00067245400038038016000001e4bb80aafddf0ffd46c1ffb26873c31e118ba79f33c8
  | 2, 4 => 0x3cccd4442202b32cb952017d550ddfaaf87ffb540fff92821e1c50c05f3ca81e6527063439a190be69d23cc3cccd4442202b32cb952007999accd66556edb76ada9f777fdd0ee0ffdbffffb05b55400200000158100000
  | 2, 5 => 0xffaa87ffd57c3fffea07fe92aafff07f87fa9fbfffc3fffff550aa0fffffffea016626a22110159865ca9003c8886669128332ca80654c9a1cf5ffafe2e9e7ccffefbff5bbffffafff6ff5ffe5bbbffdfffffeefefffff
  | 2, 6 => 0x3cddfe66bbabf32cbdfe5449818c0c60442e9a748d2193439e1cf0cc5d3cf99e61e6efe221541f9965efd0049557fd03e83fd4fdfff8092aafff07f87fa9fbfffc048280aaf55f000c00015fc97f8155fffe1ffa8fc3ff
  | 2, 7 => 0xa4f0c6873c3217cd3e4799a7fef777ffffffeebfffff93c39e1cf0cc5f3cf99e67ffffeaa1541fffffffd4090fc02a3bf3837e51f07ddc9e1cf0e78662f9e7ccf32dbff1abffff8fff4ff1ffa4aabffc1fe1fea7effff0
  | 2, 8 => 0xa4f0c6873c3217cd3e479986eef332ddaf99a6aff354f22219184080ccb2a0184326873c31e118ba79f33c85b0f3978c3cde832c1b86692aafff07f87fa9fbfffc1f7761ffaffa0fdbffe1fd76faffff9ff9ffe7fffffc
  | 2, 9 => 0xe4f0e7873c3317cf3e6799c9e1ca0850062f9e7cc500d222001a00a00880800051e664333599419965c832a24d0c6863c22174d3e4790fbbbfffd7fd7f65dfbfeebfeaa1fff55f0ffffa81ff9e666b33599559965cab2a
  | 2, 10 => 0xbeffd6effffebbbcbdd77fc9410f0e28602f9e540f3293c31818e0885f34f91a45278620214010be69f2140dbaa7d53c03fc2bac0781efbbbfffd7fd7d455ebfaeafaaa1bbf55f0fff6a81fff6fafeaa1541ffe7fffd40
  | 2, 11 => 0x3488822691280220200455ffffffffffffd575ebfafcf222199a44a0ddb6a81b57fffffffffffffffffffff000002abd57c000000057fc9ebff0e7d67af9e7fff324aa80aaf55f0ffd4281ff92606303181109861c2308
  | 2, 12 => 0xf6ffe5042a833fff3fe28125dc0557eef87fea360ffe6cbc61e70f73a2c30661bbeeeffff5ff5ffb7fffffa3cccd666b32ab32cb956548200522000028004805003ffffffffffffaaebd7f5ff27063c39a190be79d23cc
  | 2, 13 => 0x3cccd666b32ab32cb95654341400d1829850610000cdf777fff0ff0ffdbfffff8737973d7febf8bef9f33ffbeaa86efd57c3ffdaa07fe5989accc6645661972aca36cfce7e73f77a2cb16e5bc97f800015401ffa8fc140
  | 2, 14 => 0xe4f0e7873c3317cf3e6799fffffffffffffffffffffcd222001a00a00880800050d878c3c61e6741860cc33e4f0e7843c0317cf3e6781c9e1cf0e78662f9e7ccf30f2221bbf55f0ccb2a01dfdf7f6b77ffbf5ffedfabff
  | 2, 15 => 0xffffffffffffffffffffff8666533299aa91248952564aa80aaf55f0ffd4281fffffffffffffff55d7afebf64c0c7063022174f3a4690c9a1cf0c78462e9e7ccf23fffffff0ff0fffffffff8727863c39e190be79f23cc
  | 3, 0 => 0xffaa87ffd57c3fffea07fe7999accd6655665972acab6ffdffefffffffff7ffffc97f81115dd41ffa8fc36ae4f0e504280317cf3e628136fef0f3d7bfd161abf0de93d7fa1cfacf5f34fffe65f554377eabe1ffed503ff
  | 3, 1 => 0xe4f0e7873c3317cf3e6799c9e1cf0e78662f9e7ccf3208880225115002400004affd543ffeabe1ffff503ffe4f0e7873c3317cf3e6799365e35f7aff9d161833afcf3335918c88accb2e55847fffffffffffffffffffff
  | 3, 2 => 0xbeffd666bbaabffdbfd6d5ffffffffffffffffffffff93c39410a00c0a28d18007fffffeb9f59ffffffffcc3ccc8666b328332cb90655fffffffffffffffffffffedbab1abfd5f8fff4e91ffdf7feb77ffff5ffedfebff
  | 3, 3 => 0x5b0f39500281e832c1b80196eefaa05507fbbfbff501f2221f9a54a0ddbea81f5497fbd55fffffffa8fffffbeaa86efd57c3ffdaa07fe92aafaa05507fa9fbff50393831e1cd0c85f3ce91e612606303181109861c2308
  | 3, 4 => 0x8a6656617316b19c99564ba7fe5777fffaffeebf5fff0ccca6653355775d3aaeabeeeffff5ff5f5157afeba3cddfc442a83f32cbdfa01fffffffffffffffffffffcd222189a44a0ccb0a0195727873c39e198be79f33cc
  | 3, 5 => 0x3cc8c666b12a332cb84654321a30f10791d0418330c86c3de1e30f3fa0c307e19ffffffffffffffffffffff9b2f1879c3dce8b0c1986f367e70f397bbd1618b70dc21115980cc0ac43265590497f8155fffe1ffa8fc3ff
  | 3, 6 => 0xe4f0e7843c0317cf3e67817df58ddffafc7ffb7c8ffcf333599accaa88a2c551576faffff9ff9ffe7fffffca4f086873c3017cd3e079925fe0557fff87fea3f0ffe93c31a1cf0c85f34f91e612606302180109861c2300
  | 3, 7 => 0xbeeed6eff77ebffdbb57ffdbebfffe7fe7ff9ffffff12555ffe0ff0ff53f7fff865bbbeecb76bfeefeffdd57dddfd542a83ff6ffffa8092aafff07f87f21dbbfec1f777fffaffaffdbfffffd727873c39e198be79f33cc
  | 3, 8 => 0x49557fd03e83fd4fdfff80fb99affd6ed57edff6afeafaaa1bbf55f0fff6a81ffd27863439e190be69f23cc7dddff76bbabff6ffffed4fbbbfaa85507f65dfbf4019357fe18fa8f5d3cfffe4601810c0860882618310c4
  | 3, 9 => 0x3ccc84442200332cb902007999a8884405665972a4029383101080085f34e90a06d9f9cfce7eef679e3dcf73c8886ee95683f6daa07f5fffffffffffffffffffffe6cbc63e71f73a2c30665bfffffffe1fe1fffffffff0
  | 3, 10 => 0x64d0e7063823174f3e6690820052200002800480500293c31a1cf0c85f34f91e61fc7cf3f69f67d9e74cf3bffaa87ffd57c2abae0057fffff0ffffff87fffff0ffcf3335990cc0a88a2c55101e666b33599559965cab2a
  | 3, 11 => 0x3cccd666b32ab32cb95654fbbbfffd7fd7fedfffffeadaaa0ab055000ac080158727873c31e118be79f33c8beff86effffc3ffdbf87fe7999ac8c6445665972ac2193439e18f08c5d3cf99e43682feaa0141e00570fc00
  | 3, 12 => 0xbfaa86ffd57c3ffdea07ffff550fffaaf87fffd40ffffeaa1fff55f0ffffa81ff8d878c280140741860cc00095578502a83c000d5f80104eef002d52f81202bf0140155eaafffff000057f5f926863031c110ba69f2348
  | 3, 13 => 0xa4f0c6873c320288344519fffffffffffffffffffffd2555ffe0ff0ff53f7fff8326873c31e118ba79f33c87cdcf5442a03b76fbf72817d55088800007ffb540500f3335110880addb6ed4a01e4443334894199654032a
  | 3, 14 => 0x2cc4d6643302b30cb956407f9fb8a84505f679f3b400b0035110000a0022814007b5543d7eabe1fff9503ff000002abd57c000000057e79110ccd22506659500ca92555ffe0ff0ff53f7fff87fffffffffffffffffffff
  | 3, 15 => 0x3cccd666b32ab32cb9565449a18d0878042e9a7c8f02fbbb599accaafff6ed5b55f554377eabe1ffed503ff3fdffe7efbeffb3cfdfe767f9fb8f9c79df679f3b4cffffffffffffffffffffffa4aabfe81f41fea7efffc0
  | 4, 0 => 0xe4a087afd57c17cf2a07fe7f9fbcfde7ddf679f3bcecf333599accaaccb2e55951e664333599419965c832ae4f0e7873c3317cf3e679892aafff07f87fa9fbfffc3fffffffffffffffffffffde7e6b73df9d5bf6dfabee
  | 4, 1 => 0xb6aa82afd57c3ff52a07feda01faa80007aa9fd4f503b7d7ff5cfacfff3ffffe624aabea9f55ffea7effd4fffffff76bbabfffffffed449818c0c60442e9a748d22fbbb5110880afff6ed4a049550155eabe1ffa8503ff
  | 4, 2 => 0x10dd02aabfe83f651f87f5edffcf5ffffe7ffe7fcffdf7335550880afdbfed4a05e7e6b335d955bf6dfab6affaa87ffd57c3fffea07fe79110ccd22506edb540da801554000aa0a0000574001e664333599419965c832a
  | 4, 3 => 0xa4f0c6873c3217cd3e4798b63e72f1979bd0658b70ce93c31a1cf0c85f34f91e61260630318110ba69d234864d0e7863c23174f3e679049818d5feafc2618708efe4be80aaff5f0ffd4781ffdf7feb77ffff5ffedfebff
  | 4, 4 => 0x24c0c4042002020830400069918c4d62546658708ca8fe2a19fb45b0ecf3a019dffd543ffeabe1ffff503ffffaa87ffd57c3fffea07ff7d550ddfaaf87ffb540ffe93c31a18f0885f34f91e47fffffffffffffffffffff
  | 4, 5 => 0xbfaf987fc3fceab0e1987efbbbfffd7fd7fedfffffebfffffffffffffffffffff926863431e110ba69f23c8beaa86efd57c3ffdaa07ffffffffffffffd575ebfafefbff5bbffffafff6ff5ffd27863439e190be69f23cc
  | 4, 6 => 0xe4f0e7873c3317cf3e67987999accd6655665972acab93c39c18e08c5f3cf99a47fffffffffffffffffffffffffffffffffeabaf5fd7fc9e1cf0e78662f9e7ccf30d333189acca8ccb0e51951e666a2211015bb6dda940
  | 4, 7 => 0x92fa02abfd7c3ff51e07ff25fe0557fff87fea3f0ffc00000aaf55f05514281ff922ac1561fe01ea29fc3f07d8887fc15403f6fea07e149e10c0c70402f9a7c0d23feaa1fff55f0ffffa81ffffffffffffffffffffffff
  | 4, 8 => 0xb6aa8007c03c17f52a029f49e18d0e78642f9a7c8f33feaa1fff55f0ffffa81ffd27873439e198be69f33cc5b0a0178c14c2832c0006679bb0ddd7fd07edb7f0fe8f3335110880accb2e5480727873821c018be79f3340
  | 4, 9 => 0x6dd5fffe3fe3fb0efdff717dddaddfeefd557162aaffb7d7fffcffcfff3fffffe527863439e190be69f23ccfffffd542a83fffffffa81b65e72f387bbd1658370dcf3335335995accb2e54ca9e6eeb775ff55fb6dfebfa
  | 4, 10 => 0xe4a08787143017cf2a0799fff58ffffafc7ffffc8ffcd33310108808ccb0e50807b7ff3d7ffff9fff9ff3ff24d0e6063823174d3e6691fd550fdfaaf87fff540ffffeaa1fff55f0ffffa81ffbec443ff4ab41fb7f503fa
  | 4, 11 => 0x7dddfd542a83ff6ffffa81dbebfffe7fe7ff9ffffff001411a00f0085534791e004222a20110158864ca900e4f0e7873c3317cf3e6799ffffffffffffffffffffffffffffffffffaaebd7f5f8d85017deabe14186002bf
  | 4, 12 => 0x3c8c96669328b32ca916556d55000f8078056040003c0155eaafffff000057f5ffb7ff3d7ffff955d1af2bf6d0085540000000ae00001ff555fffaafaffffd45fff92821ebf55f05f3ca81ffffd542aa0000155d700000
  | 4, 13 => 0xa4f082873c3017c53e0799ffff0ffffff87fffff0fff93c39ebff5fc5f3cf99ffe19994880440a669a35440dbff7ffbffffffffdffffe69990c4d66506658720ca821555ba0ff0af5367f5f8619100cca22a0669a100d5
  | 4, 14 => 0xe4a59f8716b0d7cf2b9f99b7fefff7ffffd575abfafffeaa1fff55f0ffffa81ffc1110155eabe00480002bf1b0f1878c3cce830c198676dfff00fd57f85606bf03fdbfe1ebffff0fffcfe1ff8000000000000aa2850140
  | 4, 15 => 0x7d8887fe95682a2ae0057549e18d0e78642f9a7c8f32dbff1abffff8fff4ff1ffbeeeffff5ff5ffb7fffffae4f0e7873c3317cf3e679892aafff07f87fa9fbfffc1f6221ffa55a0ecbba01dd00000155eabe00000002bf
  | 5, 0 => 0x64d0e7863c23174f3e6791c9e1cf0e78662f9e7ccf32daaa023f11f00ac08004fe19101ddeabe0669a102ffe4f087873c3017cf3e079892aafea07507fa9fbffd01b403f550000f002b81e007ffffeaa1541fffffffd40
  | 5, 1 => 0xe4f0e7873c3317cf3e67985801088800000011400003fffe1550aa00fffffe0a07ffffffffffffffffffffffcecd7e7b73ab7efbb57ddfffffaa85507fffffff500d222189a44a0ccb0a01955e766b73db9d5bf6ddabee
  | 5, 2 => 0x15450a02815b4b30fe07e1d501c330f193439e18f08c5d3cf99e461bbbcccb76be4492afc95ffaa855400003fffea02807999accd6655445162a8a8f333599accaa99a6cd5355f776b77fbbf5ffeddabff
  | 5, 3 => 0xa4a08687143017cd2a07985889a8884405001162a000f322199ac4a0ccb2e01957250438308100be7950348fffffd542a83fffffffa817dff0ccd77507ffb7f0da9f777fffaffafecbbf7fdd1260630318110ba69d2348
  | 5, 4 => 0xb6ff86affffc3ffd3f87ff49e18d0e78642f9a7c8f30f3335110880accb2e54805250430308100be6950348e4f0e7873c3317cf3e6799ff550fffaaf87fffd40ffe93c31a1cf0c85f34f91e6322873c21e018aa79f33c0
  | 5, 5 => 0xffffffffffffffffffffff044400078078012000003f93c21410a0005f3cf80a0603830c0960982618b30c4edf5ffff3ff3ffcffffff8c9a1ce0c70462e9e7ccd22b3d75bbcffcaff36ff5fe3e6e7be21f01dbb7dfbbc0
  | 5, 6 => 0xfffae7fffd7f3ffffe67ff6dff8d5ffffc7ffa7f8ffd2555ffe0ff0ff53f7fff81e666b775bb55fb6ddabfa6d55fd542a83fd4ffffa81fffffaa85507fffffff502faaa1bbf55f0fff6a81ffd27863439e190be69f23cc
  | 5, 7 => 0xc33329994cd54cd346a9abb67e72a01503d9e78f710393c39e1cf0cc0a28d1946497f8155fffe1ffa8fc3ffe4a08787143017cf2a07985989accc6645661972aca393c39e10f00c5f3cf99e065bbbffcbfebfeefeffff5
  | 5, 8 => 0xc0302100080104c306208079110ccd22506659500ca80000000000005514280a0497f8155fffe15580ac2bfffaa87ffd57c3fffea07feb61ef2f1879fd06583f0cd2555ffe0ff0ff53f7fff86d9f9dfdeffef679e3deff
  | 5, 9 => 0x822202abd57c009000057fed550f5faaf87ffe540ffcf332199acca0ccb2e41952d879cbc61e6f41960dc33e4f0e706382317cf3e6690361e30f18799faeb9735cc9f0f3879c3996c71e338cffffffffffffffffffffff
  | 5, 10 => 0xb6ffc4042a823ffd3fc281ffffffffffffd575ebfafe93c31a1cf0c85f34f91e636eaffff1ff1ffa7fffff8feaa87efd57c3fffaa07fffff5cffffafe7ffffccffc93021818c0804c30e01847ffffeaa1541fffffffd40
  | 5, 11 => 0xfffffffffffffffffffffe49818c0c60442618708c21f777fddaeeafecbbf7f957fd543ffeabe1ffff503ffb6fff807eabfc2b035f81f8666f33299af99a68df35793c39e10f00c5f3cf99e016626b33199159865cab28
  | 5, 12 => 0xfffffffebfebfffffffff525fe0557fff877683b0eff93c39e1cf0cc5f3cf99e6727873c39e198be79f33ccfcfcf766bb2bb7efbf76d4fbbbfffd7fd7fedfffffebfeabffff55ffffffa9fffdf7feb77ffff5ffedfebff
  | 5, 13 => 0x1b0f1878c3cce830c198677dddaccfe67d677972acbfffffff5cfacffffffffe676faffeb9f59ffe7ffffcc3cdcf666bb2bb32cbd7655fff50ffffaf87ffffc0fff93c39e1cf0cc5f3cf99e636eaffff1ff1ffa7fffff8
  | 5, 14 => 0xdb3f39f9cfdde8b2c5b96efbbbffac7d47fedfffff21f7335ddaccaafdbfed5b536eaffab1d51ffa7ffff48b6aa8007c03c02b020001e00aa0000550000002b000393c39e1cf0cc5f3cf99e63eeeffbb5dd5f5157afe2a
  | 5, 15 => 0xedf0e7ff3d733fcffe67f87999accfe67d665972acbffeaa1fff55f0ffffa81fff27af3c39f598be79ff3cc3cddd6ec3fc2bf6dbfd7e1fffffaa85507fffffff502fbff5bbaffaafff6ff5fd7fffffffffffffffffffff
  | 6, 0 => 0x3cccd6eff77eb32cb9577e361e30f18799d0618330cd2555ffe0ff0ff53f7fff87e7e7bf3df9ddbf7dfbbeedbff7d502a83ffffdffa81fffffffffffff77dfbfefd25115fe0dd0af53f6d5f87ff76bfffbbf5ffffdabff
  | 6, 1 => 0x24c0c6873432130c384719c9e1cf0e78662f9e7ccf30f3335bbfddfaccb2e55df9e6eff335dd5f1145afe2ae4f0e7873c3317cf3e67997dffaddffffd7ffb7faffc93135818c88a4c30e55847fffffffffffffffffffff
  | 6, 2 => 0x3fcfde7ef3eeea38f1dc76fbbbfffd7fd7fedfffffebfffffff0ff0fffffffff87fffffffffffffffffffff000000000000000000000149e1050e78602f8a7c0f3393c39ebff5fc5f3cf99ffc97f8155fffe1ffa8fc3ff
  | 6, 3 => 0x3fcfde76b3aafb3cf9de557dffaddffffd7ffb7fafff4ffca440aa05ffdd7eaa07ffffeaa1541fffffffd403cccd446a22ab32cb952157dffaddffffd7ffb7faffedaaa00bf05f00ac08001ff27873d3de9d8be79f33ee
  | 6, 4 => 0xfdfdffffbffbffeffffffc92aafff07f87fa9fbfffc06c3c61e30f33a0c306619a4aabffc1fe1fea7effff0bcfcd6e7bf3aa2a8b5555d6d55000f8078056040003fffffffffffffaaebd7f5ff27afe821541ebe79ffd40
  | 6, 5 => 0x6d55fffc3fc3fd4fffffe09200faa00007801580f0036ffdffefffffffff7ffff8c06083041845010408822f6ff87affffc3fff3f87fffffffaa85507fffffff503dbff9ebffffcfffcff9ffdf7feb77ffff5ffedfebff
  | 6, 6 => 0x3cccd6463222b32cb95610da01faa800078015c0f002daaa001f00f00ac080007bee66bff5bb55d977cabba3cddd666bbaab32cbdd654fb99affd6ed55455e2aae800000aaf55f000000015f9fe7ef3f79f77fbefdef7b
  | 6, 7 => 0xfdfdfd542a83ffeffffa8125fef557ffffffea3ffffffffffff0ff0fffffffff8727873c39e198be79f33ccf6fae787fc3f17ff3e679ef9b9eecd76576edf7eedaa08880005005002400000280283000140180000a3000
  | 6, 8 => 0xb6aa8007c03c02b020001e92aafff07f87fa9fbfffc1f777fff0ff0fecbbf7fd8002abc001541eaa28ffd40fffffffffffffffffffffefbbbfffd7fd7fedfffffea4bfc0aaffff0ffd47e1ffffd543fe0aa01ffff503f0
  | 6, 9 => 0x6d00fd540003c00ae078007f9dacfde6dd7679f2acedf373df9afcaeddbefddf57ffffffffffff55d7afebfe4a0e787143317cf2a67994941000e00600500400032088800050050024000002ffd7cfffebfe7ffff5cfff
  | 6, 10 => 0xedf0ffd73c33d7cffe7f99c9e1ce0c70462f9e7ccd200155e000aa0f000057e003eeeffff5ff5ffb7fffffa7dddfff6bfabff6fffffd5ff550fffaaf87fffd40ffe0888000500505754280a2db7fc157fffe1ffa9fc3ff
  | 6, 11 => 0xcb777ff97fd7e89ad5fd6bff55ffffaaffffffd4fffc48280003003000c000001e19995ddeefea4492256bfbeffd666bbaabffdbfd6d5fffffffffffffffffffffe4bfc0aaffff0ffd47e1fffffffeaa1541fffffffd40
  | 6, 12 => 0x2abd57c000000057e92aafff07f87fa9fbfffc3fffffffffffffffffffff8907801461e6141800c0333fcfde7ef3eeea38f1dc77fffffffffffffffffffffd2555ffe0ff0ff53f7fff8002abc001541e0000afc00
  | 6, 13 => 0xbeffd6effffebffdbfd7fefbbbfffffffffedffffffc00000aac55c000000015e1e666b3359955bb6ddab6afffffd542a83fffffffa807999accd6655445162a8a8f333599accaaddb6ed5b51a664113599419921c832a
  | 6, 14 => 0x5578002a83c00015f8018060430218222b8e1c47130cc886653154334d1886a9e666b77fbbf5bb6ddabff49557ff83fc3fd4fdfffe00000000000002a8a1405024bfc0aaffff0ffd47e1fff27873c21e018be79f33c0
  | 6, 15 => 0xc322011000000cd342008092aaffe07f07fa9fbfff82fbff1bbffff8fff6ff1ff8000000000000000000000fffffffebfebfffffffff5fffffffffffffffffffffcf377599aeeaafdb6ff5b5607811c19e188be38f13cc
  | 7, 0 => 0x3cc8c666b12a332cb84655ff550fffaaf87fffd40fff93c39e3df1dc5f3cf99eecdff8d7dfffe75586acebffffffd57eabffffffffa9e361e30f18799d0618330cedbff1818ea88fff4ff1a4727873c39e198be79f33cc
  | 7, 1 => 0x303081840c4481040882386665330198299a68d5340f3775bbaffaaa8a2d755d727873c39e198be79f33ccffaa87ffd57c3fffea07fffffffff87f87ffffffffc2daaa001f00f00ac0800078000000000000882040100
  | 7, 2 => 0x4000210000010002002001c9e1cf5ffafe2f9e7ccffdf777fffaffaffdbfffffd497fb155ffff9ffa8ff3ff92ff02abfffc3ff51f87ff7dffadcf7f757ffb7fafb92555ffe0ff0ff53f7fff85f7feb77ffff5ffedfebff
  | 7, 3 => 0x905187803c0e800c198617dffaddffffd7ffb7fafffffffffffffffffffffffff25043c38a18014510028ce4f0e7873c3317cf3e6798000000000000000000000393c39e1cf0cc5f3cf99e60d878c3c61e6741860cc33
  | 7, 4 => 0xc32201994454089240012b8666533299aa99a68d5354f377fbbfffffccb2f7fdff25043c38a180be79503cc3cddd6eebfeabf6dbfd7f40022500011028000095003fffffd58ea8ffffffffa42dafbffc7fe7febfeffff3
  | 7, 5 => 0x3c8886669128332ca806547999accd6655665972acabfffffffffffffffffffff802801401e000aa28f03c07cdcf7e6bf2bb76fbf77d4000005502a807a8a140fc10c0ca4610315204902a08e19994cca66aa669a354d5
  | 7, 6 => 0x10880222912833240806548200522000028886845103f7f7fffeffefffbffffff567aeb779ff95fe6dfebfc3cccd666b32aa228b15454fbbbfffd7fd7fedfffffeafbff5bbffffafff6ff5ff802abc001541e0000afc00
  | 7, 7 => 0xb6aa8007c03c02b020001ffffffaa85507fffffff501b403f550000f002b81e001ee6ef3f59f57d967cef3a120a0000c00c003000000649a1cc0c7046261878cc22fbfffbbffffffff6fffffbeeeffbb5dd5ffb7ffff6a
  | 7, 8 => 0x7dccd7fc3742bf6ffb57e0361e30f18799d0618330ce4bfc0aaffff0ffd47e1ffdf7feb77ffff5ffedfebff7cddf7eebfebbf6fbff7f47999accd6655665972aca9b403f550000f002b81e00727873c39e198be79f33cc
  | 7, 9 => 0x24d5fe063aa3d30c3dfe1082005777aafa8004805afcff3f79fbcfbbecf3e779dc9550155eabe1ffa8503fffffffd542a83fffffffa8079bbfccd7757c4516bf8abffffffffffffaaebd7f5f80000155eabe00000002bf
  | 7, 10 => 0x2abd57c000000057ffffffff87f87d575ebfac12555ffe0ff0ff53f7fff8601811c18e1882618312cc822200014014009000000ada01faa800078015c0f00393c39e1cf0cc5f3cf99e61e666b33599559965cab2a
  | 7, 11 => 0xffaa87ffd57c3fffea07ffc9e1cf0e78662f9e7ccf3392821e1c50c05f3ca81e67ff743fffbbe1ffffd83ffcb777ff97fd7fddfdfffeb79f9adcf7e7567597aaeb8f222199a44a0ccb2a01953eeeffff5ff5ffb7fffffa
  | 7, 12 => 0xd3bb2bbbddfd7ff74eaffe4801880800040010408001ff7ffffbffbffdffffffd9e666b335995511458aa2a0000000000000441020080fbbbfff87f87fedfffffc2fbff5bbffffaeef2f75dfffd543ffeabe1ffff503ff
  | 7, 13 => 0xe7f3ef9f7cf75fdf7eefba000a300005018000033001f3335f9adcaaddbeed5f5727affc39f59ebe79fffccffaa87ffd57c3fffea07fe92aafaa05507fa9fbff501b557f550aa0ff53fffea05b7fe357ffff1dde1ee3bf
  | 7, 14 => 0x2c00d44400028008a05000361e30f18799faeb9735cfb7d7fff0ff0fff3fffff80000000000000aa2850140ffffffffffffffffffffffdb410ffe2ae07f9fd40ff3fffff55faaffffffffea7ffffffeb9f59ffffffffcc
  | 7, 15 => 0xe4f0e504280317cf3e62807999accd66556edb76adab93c39e1cf0cc5f3cf99e616006a22000140045028001b5f78502a83e830d5f801b7fefff7ffffffffbffffc0155e000aa0f000057e005f7feb77ffff5ffedfebff
  | 8, 0 => 0xffaa87ffd57c3fffea07ffc9ebff0e7d67af9e7fff33008006041040130c080627fffffffffffffffffffff3cccd666b32ab32cb95655ff550fffaaf87fffd40ffdb403ffff55ff002b81f5f8d87803c61e6141860c033
  | 8, 1 => 0x49557f703b83fd4fdffec079b9adcd7e556edb7eafab4ffcaeeffff5ffdd7ebff9e666b3359955bb6ddab6a49557d502a83fd4fdffa80fbbbfffd7fd7fedfffffe8f33359bbcdbaccb2e559df27affd7ffffebe79fffff
  | 8, 2 => 0x92ff02abfffc3ff51f87fe0000000000000000000002f3f35110a80adfb6fd4a01e666a32518559965ca922e4e0c787343217cf3a4799fffffaa85507f77dfbf401f777fffaffaffdbfffffd1e6eeb775ff55d965eebba
  | 8, 3 => 0xbeff86effffc2ab8b5857e49ab8d5c7fc47e9a7f8fe0d323181ac0a84cb0e11855e544373ca9c1bf6d503eee6f2e7877c3717df3e679a361e30f18799d0618330cffeabf55f00ff0aeb81e07beeeffff5ff5ffb7fffffa
  | 8, 4 => 0x49557ff8ffcffd4fdfffe692aafff07f87fa9fbfffc24bfd4aaffffaffd47f5ffe19994cca66aa669a354d57dddfffebfebff6ffffff5fffffaa9d51ffffffff50efbff5bbffffafff6ff5ffffffffffffffffffffffff
  | 8, 5 => 0x92ff02abfffc3ff51f87fe0000000000000000000000f333599accaa88a2c5515727843c39e180be79f03ccffaa87ffd57c3fffea07ff25fe5557fffaffea3f5fff93c39e1cf0cc5f3cf99e67ff76bfffbbf5ffffdabff
  | 8, 6 => 0xb6aa8007c03c02b020001eda01aaa800050015c0a0000155e000aa0f000057e0076d043ff8ab81fe7f503fc3cccd666b32ab32cb95655fdffefdfffff7fff7fefff93c3fe1cf0cf5f3cf9fe61e666b73db9d59965cabae
  | 8, 7 => 0x822200014014009000000b8666533299aa99a68d5355b403f550000f002b81e00000000000000000000000064d0e7863c23130e3c671125fef557ffffffea3fffffffeb9ffff5fcfffff99fffffffffe1fe1fffffffff0
  | 8, 8 => 0x6dd5fffe3fe3ea0af5fd7049818c4d62542618708cabfffffddaeeaffffffffb57ffffffffffff55d7afebf1b0a005000002830c00000361e30f18799d0618330cf93c3941ca0cc5f3cf98a612606303181109861c2308
  | 8, 9 => 0x49557ff83fc3fd4fdfffe125fe0557fff87fea3f0ffe4bfc0aaffff0ffd47e1ffa4aabffc1fe1fea7effff0ffffffffffffffffffffff25fe0557fff87fea3f0ffcf2221bbf55f0ccb2a01df8d87083c61a65418608833
  | 8, 10 => 0xbeeed667f33eb3bcb9565f7d550ddfaaf87779500efffffffffffffffffffffff8000000000000aa2850140fffffffffffffbbefdff7f6d55055faaf87fea540fff93c39e1cf0cc5f3cf99e6727873c39e198be79f33cc
  | 8, 11 => 0xb6aa8007003002b0200019ffffffffffffffffffffff93821e1cd0c05f3ce81e600000155eabe00000002bfffffffffffffeabaf5fd7e49818c0c60442618708c23ffeb9ffff5fcaaebd195f8d07883461e6541840c833
  | 8, 12 => 0xdb2a01f9c55c2cf3c201ee92aafff7fffffa9fbffffff3f3df1cf8cedfbefdde67fd543ffeabe1ffff503ffffaa87ffd57c3fffea07fe90a8efc07e076a9f3eef812555ffe0ff0ff53f7fff85f776b77fbbf5dde5cabbf
  | 8, 13 => 0x92aa02abd57c3ff50a07ff04440000000001200000000000000f00f0000000007ffd543ffeabe1ffff503fffffae7fffd7f3ffffe67ff25fe0557fff87fea3f0fffffab1fffd5f8ffffe91ffffd543ffeabe1ffff503ff
  | 8, 14 => 0x92ff02abfffc3ff51f87ffff550fae28607fffd40f3000000aaf55f000000015f9e6eff335dd5f9965eff2ad2ff23abfffd3ff71fa7fe00000445225000000008abfffffffffffffffffffff8d8f9c3c65e6f41862dc33
  | 8, 15 => 0xffaa87ffd57c3fffea07fe00aaf000550780002bf00190039410000c553ca98a05b554003e01e015810000fe4f0c7873c3217cf3e47997dffaddffffd7ffb7fafffffffff5cfacffffffffe61e666b77fbbf59965cabbf
  | 9, 0 => 0xfffffffffffffffffffffe7d9facdde7dd767973aceffffffffffffffffffffffdf7feb77ffff5ffedfebffffffffffffffffffffffffc9e1cf0e78662f9e7ccf3001114000880a0000454007fffc3fffffe1fffffc3ff
  | 9, 1 => 0xffffffffffffffffffffff8466431299aa19a60d43564bb80aafddf0ffd46c1fffffffffffffff55d7afebfbfffdefffffefffdffdfff7dffaddffffd7ffb7faffdf777fffaffaffdbfffffd49578155ebfe1ffa85c3ff
  | 9, 2 => 0xffffffffffffffffffffff81e0cf0678662f9e3ccf3043740000aa00fd947e0a0497f8155fffe1ffa8fc3ffbeaa866691283ffdaa06d5edffcf5ffffe7ffe7fcfffffffffffffffaaebd7f5fb6807eaa0001e005703c00
  | 9, 3 => 0x3cccd666b32ab32cb95655fffffaa85507fffffff5030c88a4450055024900a029e666b33599559965cab2affffff76bbabfffffffed448010008000000004000024bfc0aaffff0ffd47e1ff9e666b77fbbf511458aabf
  | 9, 4 => 0x92ff02abfffc3ff51f87fe361e30f787f9d0618330ffffffffffffffaaebd7f5fe19994cca66aa669a354d5d3ff03bbfffc3ff75f87fff9f9efcf7e776fdf7eefba08cca0052255024012a02e01810c086088041021084
  | 9, 5 => 0xe4e0c706302217cf3a469049818c0c60442618708c23ffffffffffffaaebd7f5fbeec73ff5eb59fb7ff33fae4f0e7873c3317cf3e6799ff550eed22507fffd40da8f73379daccabccb3e5795497f8155fffe1ffa8fc3ff
  | 9, 6 => 0xe4f5e7af3ff33fcf3fe7f80000000000002a8a140503ffffffffffffaaebd7f5f8000000000000aa2850140e4f0e7873c3317cf3e679800aaf000550780002bf00393c39e1cf0cc5f3cf99e6619100cca22a0eeba501d5
  | 9, 7 => 0xe4f5e7af3ff33fcf3fe7f8da01faa800078015c0f00000000a0c50c00000001464dff8d7dfffe7ffaefcffff4fce7a7bf3b37ef3f67ddfffffeed7757d575ebf8a80000000000000000000000d878c3c61e6741860cc33
  | 9, 8 => 0x15450a02800000011288a80000000257ffff9ffffffcffffff9fff6faffff9ff9ffe7fffffc0000000000000000000001ffffffef7f77ffffffffbbf3e39f9ef4ecdfbef99f77fffffffffffffffffffff
  | 9, 9 => 0x1ffffffae7d67ffffffff33ffff5ffffffaffffff5fffffffffffffffffffffffffffae7d73c333ffffe6799ffff0ffffff87fffff0ffc0000000000005514280a024a833fc1ea19ea7ef33f0
  | 9, 10 => 0xfffffffffffffbbefdff7e00aa05507f8050002b0ac3fffffffffffffffffffffedffbffdffffffffefffff405567a83fc33d4f1fe7e1255400078078056000003ffffe1ffffff0fffffe1ffedffbffc1fe1ffffeffff0
  | 9, 11 => 0xffeed776b32abffffb56d5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2ff67abffff3fff1fe7fff9f9efcf7e77675d7aeeb925541fe0ff00f53f7e1f87ffffffe1fe1fffffffff0
  | 9, 12 => 0xfcfcf7e7bf3ba2aab5755ddbe1cffe7ae67f9ffccff2daaa001f00f00ac080007fff76aaa11015ffffda940ffffff76bbabfffffffed5fffffffffffffffffffffffffffffffffffffffffffb6807eaa0001eaa7f53d40
  | 9, 13 => 0x823300894cd40cd10681abffff0ffffff87fffff0ffd90039410000c0028818007fffffffffffffffffffffffffff76bbabfffffffed5fffffffffffffffffffffffffffffffffffffffffffffffc3fffffe155d7ac2bf
  | 9, 14 => 0xffffffffffffeabaf5fd7ffffffffffffffffffffffe03c00a0cf0c00a00501467fd543ffeabe1ddf7403bffffffffffffffbbefdff7ffffffaf9d79ffffffff5cfffffffffffffffffffffffffffeaa1541fffffffd40
  | 9, 15 => 0x3f3f3df9efceedfbefddf7497f8000154015580ac00059dd7ffabfebff6fdffff5c9e1cf0e7866271c78ce33fffffddaeeafeefbf7f957fffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 87 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 87 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 1278 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 1278 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 1278 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 1278 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 11 0) :: stateWiresD n (ids >>> 11)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 11 0) :: stateWiresS n (ids >>> 11)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 36
  | 7 => 198
  | 8 => 69
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xca3ad2aa86eaeaf95e68f1644cf1b3a31fccd920
  | 6, 0 => 0xdf411d88d1321a7ac586c632a128d315a0e078007e8fdf6c7e4bab647bd477067403f89270d92d9170614fc666276064639c27d36125f8e95f5407435c07af175b5add8757ceb40f53b484b44e24ef703a0ed9d13801eec42d367dbc2b2e3cc4277b6c3e1dfbe5921ce24a021b2965e4186bb595154d921d147d3b5e0ef422fe06f477d403a5b0460323cef0028efbaf
  | 7, 0 => 0x2fab20bf2e51cea52dc2b55f2db8c1c32d2626e52c6796e52bb7946e27531fb926cf67d32648ad6026256a52260f2fa523ca97f723bd7fd6239816802362218522ccbf04228d49a22272cfa3220049b521aab8b821811b9d20e552501f370ef21e9c7e4d1d5ce7251a1cd7b018780cfb1838238b1827745918046e9c1677a17614cb53df13b00445130cb9c812f4614a12ba189012344f221221086011e582e410b3a9d91002ae950fd0eae90f3ad1d20db22c3a0d16d6460cbe7aec0c4168a50b9cd77b0b9916730b20270b091783d60827b3a107c4f17b074f5184060a6a3f04f27c6e04bc783902df34f90279fc320168b25100fe0bba00ddacaa002bd691
  | 7, 1 => 0x6cd6c86069ff3b9a6889e073668d86cd64b2fce363e0daa3630d969562ccf2c4617e618d5ffeb8735fc444005f58cc9f5e5e75555c35b7855c19f3645ac5551e583bc2695679e50d562a450e551c3740548979ee53f4d4284ff74e764fee32ef4ebdc5084ddd2f934d51dbb64c76b6584c4dbb464a1cc89e498803884970e2f847b8accd44eab50e449cab7f421dfd1941f4c3ec41ac3231414c2a243e9969a23e29e5f33d7fd1de3d79f0be3d5a2c6c3d53b7463caadeff3c7aba583c5a87423b7ba0d23b54e5a0399a680e393070e1386319d036fff84636e9b4de35a6f5cd348b8d2f330fd5ca32f7a62632d9ddf0327e91ab3272b14031e429142ff1a14d
  | 7, 2 => 0xe6d02b6de1510ed0e0943642debad3e1db89aee9db640746daf427ebd97dce5fd8bcdf0bd4f9c91cd4d75b0ccbf93ee8cb503a95ca82e4d1c8f25432c8894cafc62dc337c4d7cbf0c439c78cb98de3f4b7a087e6b7599c14b076beafaf12edf9a890d603a56db6dba11191f49e937c8b9d693aad9bec02c396c3f03e9113b1af8eec82708eac1c1c8dbee48b8dbd45de8d6196138b4205528b41cc588a6c67b389aeb17089a81592893e6377882df26785820d04846045eb8146080f80cee8fd7e1a41d17ddf8e827dcbe3de7d6d98b07d3698b97ca1df8b7b2df68d787d4dbb7752afe970c409cc6f63ad416e91b7936da735336d9071996d0f56f16cf6ca2c
  | 7, 3 => 0xfb97cd91f8a2bf48f76ac41febc13645ea43a18ae917f60f
  | 8, 0 => 0xe2a438f4ccf7257bc319c056bf203be4beaa9bedb8c5c946b2f317fab1c03c6daec60e88ab2c30bba58c22649db4285596d0746a92e93b1e8bbd1c5686ca8c497df89e587b9511f57b42f736748f851c73ce2ab66ffad12e6fdeeb23687be4eb61acaf4060b4fdac60800df65d931383586cdc5d55eec6f453064a7250a5f51e4999d4f84518904744bce07c41063c8740c7e7073ef80327375cae673674907335758c3a353ad8eb2eada9342dbc729b2d8692982aa02e0c29d9da5e298a64c9281f543524ebbc021aea0a4d1a017ca4166637bb15d5932113753dcd134c04e30f1efb710e0eabe20dd52f76060e4837053879fc0373a72900e490f200e34df1
  | 8, 1 => 0xf4d53b27f4062968f3b5d1abf023cf4bea6b2033
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x410c82008219040104320801908210032104200
  | 6, 0 => 0x1902000041040000820800010410000190200c84108000064080000c8100001902000032040000820800010410000190200004104000064080000c8100001902000041040000820800010410000208200003204000064080000c810000208200004104000064080000c81000020820000410400006408000104100
  | 6, 1 => 0x190200c84108019082100000c8100
  | 7, 0 => 0xc81000000000000000000000000000104100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020820000000000000000000000000
  | 7, 1 => 0x32040000000000000000000190200000000000000000000000000019020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006408000000000
  | 7, 2 => 0x4104000000000000000000000000000000000000000000104100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010410000000000000000000000000000c81000000000000000000000000000000000
  | 7, 3 => 0x320400000000000000000000000000000000000000000000000000190200000000000000000000c81000000000000000000000000000000000000000000000000000000000000000000208200000000000000000000c8100
  | 7, 4 => 0xc81000000000000000000000000000000000000000000032040000000000000000000000000000000000000000001041000000000000000000000000000000000
  | 7, 5 => 0x3204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320400000000000000000
  | 7, 6 => 0xc8100
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | 8, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 249 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 249 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1696 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1704 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)))))) (range_split (range_split (range_split (range_split (range_split z6_848 (range_split z6_864 z6_880)) (range_split z6_896 (range_split z6_912 z6_928))) (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 z6_1152))) (range_split (range_split z6_1168 (range_split z6_1184 z6_1200)) (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 z6_1264))))) (range_split (range_split (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360))) (range_split (range_split z6_1376 (range_split z6_1392 z6_1408)) (range_split (range_split z6_1424 z6_1440) (range_split z6_1456 z6_1472)))) (range_split (range_split (range_split z6_1488 (range_split z6_1504 z6_1520)) (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584))) (range_split (range_split z6_1600 (range_split z6_1616 z6_1632)) (range_split (range_split z6_1648 z6_1664) (range_split z6_1680 z6_1696)))))))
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
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2864 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688)))))) (range_split (range_split (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864)))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))))) (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))) (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split z7_1552 (range_split z7_1568 z7_1584)))) (range_split (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 (range_split z7_1648 z7_1664))) (range_split (range_split z7_1680 (range_split z7_1696 z7_1712)) (range_split z7_1728 (range_split z7_1744 z7_1760))))) (range_split (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))) (range_split (range_split z7_1856 (range_split z7_1872 z7_1888)) (range_split z7_1904 (range_split z7_1920 z7_1936)))) (range_split (range_split (range_split z7_1952 (range_split z7_1968 z7_1984)) (range_split z7_2000 (range_split z7_2016 z7_2032))) (range_split (range_split z7_2048 (range_split z7_2064 z7_2080)) (range_split z7_2096 (range_split z7_2112 z7_2128)))))) (range_split (range_split (range_split (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))) (range_split (range_split z7_2224 (range_split z7_2240 z7_2256)) (range_split z7_2272 (range_split z7_2288 z7_2304)))) (range_split (range_split (range_split z7_2320 z7_2336) (range_split z7_2352 (range_split z7_2368 z7_2384))) (range_split (range_split z7_2400 (range_split z7_2416 z7_2432)) (range_split z7_2448 (range_split z7_2464 z7_2480))))) (range_split (range_split (range_split (range_split z7_2496 z7_2512) (range_split z7_2528 (range_split z7_2544 z7_2560))) (range_split (range_split z7_2576 (range_split z7_2592 z7_2608)) (range_split z7_2624 (range_split z7_2640 z7_2656)))) (range_split (range_split (range_split z7_2672 (range_split z7_2688 z7_2704)) (range_split z7_2720 (range_split z7_2736 z7_2752))) (range_split (range_split z7_2768 (range_split z7_2784 z7_2800)) (range_split z7_2816 (range_split z7_2832 z7_2848))))))))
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
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 991 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 976 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 991 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592))) (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)))) (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340245715418052742184967183832092508160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100086__k11_aux

theorem PEqualNP.Outside.V_meta_100086__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245715418052742184967183832092508160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245715418052742184967183832092508160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100086__k11_aux.upper, PEqualNP.Outside.V_meta_100086__k11_aux.lower⟩
