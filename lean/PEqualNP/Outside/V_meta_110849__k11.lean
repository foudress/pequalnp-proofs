import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110849__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000ff000000cc00000000000000ffff0000ff000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0ff00c000cc00000000000000fffff0f0ff00c000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0ff00e000cc00000000000000fffff0f0ff00e000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 88), (26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (72, 88), (74, 90), (80, 88), (80, 112), (82, 90), (82, 114), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [24, 26, 26, 42, 48, 50, 50, 56, 56, 72, 74, 80, 80, 82, 82, 96, 98, 104, 106]
def r2sG : List Nat := [88, 58, 90, 58, 112, 58, 114, 58, 120, 88, 90, 88, 112, 90, 114, 112, 114, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [90272465317976, 90375141873776]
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
  | 0, 0 => 0x781f80f3ef81e3eb2377fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff8bebeb2777ff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 78), (70, 102), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [14, 24, 26, 26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 70, 72, 74, 74, 76, 76, 76, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [78, 88, 58, 90, 92, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 78, 102, 88, 78, 90, 78, 92, 108, 88, 112, 90, 114, 92, 116, 94, 118, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [94790435362928, 66169546364986, 83692743189582, 55431623763056, 114711268186224, 90272465317976, 55088698516538, 83692509608536, 83761462663246, 66100826891322, 94756075884132, 94816607826008, 29043344690776, 50707665541178, 83760959346796, 94756478280782, 117004007525976, 116780667918448, 83692743186510, 114590503292504, 92617587440216, 90375141873776, 66203906103354, 116807210784826, 94929152929880]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 32
  | 5 => 393
  | 6 => 1414
  | 7 => 836
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6c4d64def5a57c3edfbe875ea486b9ce98eb581e51f992de48ac568e0c8d8d3d2bee348c85adf59bc261172a9f5e13093d181da85c928b477ac916974d47e0772ff75cb667dd6ff64ef74bd4d443f4b480699f44687019135a0347f3522443334b4efee3070c4912ae0afe014d6a8550da046e10a9a999b02f2b5f701faa8f8
  | 5, 0 => 0x27bcb98a27b153c7275d73dc26c78e2a267ec47f25f8505425e69972256a4dda2564f98f2234a16d1f2b2c881eaa14701e1545ff1c2410461bb4d16b1b9d3ab11b4627081ae7487519b173a3199ea052191c897b18ec773818481599180ca247174e887d16fd68c0161928ba160ea5be160b176e1560e40014c1dbd61484caf41357df6113422b5313200e981218202611276ba91113a1d90fdc92180ead292a0def0f620d488efc0c085c1c0bbae78c0bab22990b1a01010aef4f630ad3dec10ab8e1500a5cef3c0996a45a09840743095c88f70954465e08933d760891ed6d0878f55705844c8504ec133f048c3f86025f3c0d0249304400cc10800023bbc2
  | 5, 1 => 0x513c5cb34e8bdb664e67fc5f4d7431774bdd476d4a745b2c4a094b2449ee9e2249e0c68648a58fa747d7290747820a18471bb91d4615339d45fead7145fceb354547c15044c1a547442cfa9b440b2f6943ee266343eae31343b887a342a5d03c4296869442625167418f911d405f8ec83fa70f1a3db990423d47e5203d1029833c86dd7a3bcbfcfa3b4239193a08910c3949fa5a386740fe37dafdd636c0a68036a16ad7368021f13568411f336c6b4833025b1f32f3f237329e493c323a70a831682580313bebb1304c95ae2f59820a2f14fbc72e4a1f1a2e2a6e482ceacc9c2c5527d62bcf030e2b2ae9e62a55b5c62a4ebd452841eb6827ceb6e127c04b85
  | 5, 2 => 0x7fd38cf87ef3563f7e7dcad87c2e4af07b13c2f07ad5fd267a6bf526796d7a02794ebdf178393bdf774fc832768ae55d75d244cf757283d474cfe3a47408bbe9725b60ba72450c8e71fac25571b8414c71103af9710e0f7470b9dbfe702a98e56ff3f1376fad282e6f2f22966e761fd76d6180936bc18b216ac5f3ba6ab265456a2eb9b269adc0c367526ecd66e754f16681089f64db6d1264d51e0c6442d63163866a506379d7b16218994861f639f661b8b7a560d81b7c5e452c0c5dc85e525da434c05d9fc8cc5cf913835cab3a4d5ca8c02e5c7e99195ac65e685a16050e598666af5838c88857ec7ee957c137655632d52351e34dcb51c1dad651778634
  | 5, 3 => 0xad5856f1ac5bfa4eac3a8fa0aba22bafab9d7ef7a8a34eeba81f7039a7ecddfaa7ded3b7a75b2d05a5b67502a5adf819a47691e4a392df3fa383a14ea30d4bc8a1316531a08c6c799f7a31ed9e6a0cd09e0f7b459c98b6a79b77f9bb9ade65be9ac1fe9d99c2ee6999611c9a982a8683977b926b971cb3d896eb739395a6dae7956b67889551f4de9524b03894f2004694868f4b93fc13cf93af0ffa92fdc73c92441121921da48491fc85e991da5576912eb17f8eb603d58e94905e8e0ea0a48dd4f4cd8d6138f78d4ba62a8c757a788c68ab7f8c43719d89b1b233898b6584893e92a988cd9a3988b6a7dc86dcfdd28491c85a82bda23080a1d72a80346273
  | 5, 4 => 0xd3cf514cd3b524b3d373156ecf52de75cd440d07cc7a5b5dcc6d4354cba1bda4cb1a1248ca396f94c97e65cec8f60855c8f119e1c806d185c74c4365c706ce95c7049b09c628b355c5bada74c5b296afc59d134ac4ba89b0c48c1014c209a859c1f54a74c15f6cadc0ff527ec0f710aac0e80e6ebf61555dbf5942e9bdffede6bce52072bc9a03b3bc94fa2bbc84bc3dbc5cfb52bb59ef17bb2e4538bac9b4c4bac6c488ba19f542b99e3fbfb9921b1ab85576ffb8186f80b79332fbb785230bb6e67665b655a281b5d96e6eb563cd70b3ed110eb34d497ab32416a7b120c814b10ca23bb0c92d42b0a01be3b09a35c4b05b323eafb8f371aea5d0d5adb2710d
  | 5, 5 => 0xf863b653f7d9010df7492e53f72a33c6f552e0baf543b30cf3be85d4f3bdb4acf33e095ef330a549f27d1218f24e881af0bbf594ef4e9adfeeb88b25ee661d08ee193b1cededacafecd75183eb9166b1eb7ea77beb648df9eac749feea75dbe9e8bd861ae7ca7be1e76b1acce7224a5de6147c9ae597151de51f992de49a118ce494c41ae379d447e348557de343e180e32e32d6e238339ce11e8251e0f84276e0ed8a65e0ed2522e0c3a820df9ca251df7b50a0df3f48dbde55901fddd79fd3dd6a4b8edc987d1ddb8bcc02db1d1cdddad215e7da8ed534da7fd573d8be4b89d88e181dd7a3ed22d662f993d625e78fd58c6f73d4e12d73d43b043ad3e39b82
  | 5, 6 => 0xffd40381fe50f5cdfda962fcfd1410a7fc35d267fc3443abfae35eedf9785316f86d794c
  | 6, 0 => 0xc0335310bfd11430bea9c0f0bd32a630bb58b620baeed080b585e0b0aff89330adcac080ac7b1800ac780080aabf7d40a98c5810a6925bb0a5cef3c0a2d34da09f4b87309e83655095fa7c50943321d08e2786a08e104c3089489c9082a4802081d309807d252b907a6a4520794ed700752062407134d8d0700e3e806fa87ac06d8859f0671448f06650df2065f8dad0648eb7f0648b27e06301d7705e36e0f05ddedca05731509052dc858050d18b603f96b9703e930ee03451aae030d9c8f0308bc3902bc4ab90225e0d802223be1020f70ba01d4f77201a1c2d0018dcc030143df5f0114de3f00c146db00a5dfc900638bbf003f64ad001a638d00011edc
  | 6, 1 => 0x17ba430617a8ec5b172b7b77172b46c3171a5f1216fa709f16f9162c16aba0df168a638815f3c6f515ae68ab156cbc1c155712631542ffe8150c0269147c24f81476e6c1141db11913f4a35413f499cf13ddf49913d220a813951847138501021361871f132a6de713228ce512e5844212e4155212c3bb02127a0ff2124bf2391247134c122d8bd911d0d48811276ba9111989af10e2499f10c8d72c10aa82951098bae0107198bb1007ca6d0ff873180fde0bf10fd09bc70fbada580fa5cc4e0f5b65070f36643f0ef82a920eebedc10edac7cd0ec4e1a40ec313550e03985c0d6dc7bb0cf831d10cc424a60cc257470c8bd9aa0c5ce9010c314cc80c2aa8db
  | 6, 2 => 0x220885582154fb9120dcf06820d507f220cf6dcf20b6c2f52071798d2045853b200523d21fd30ae51fb35a1a1f8adb071f77e8301f67e4401f463fa31f0f0e411e6542641e5624171e5437cc1e5024991e32847d1e1bf0cd1df156711d93a3351d6a999d1d1f8b3d1d1b42351ce9f9a51cbd20ed1cb0170e1c82b11e1c7d5b3a1c461be81c2891c31c0b19221c041e2e1bf5ac191bde203e1b6a6d851b10bc5a1afa682e1af84e581a6d9cec1a5dca0819c2ee9519ad049719aa7af9194f8978191a8c1818cd033f18832c3a18788a9a186f3e77186c9993186283ce18558d8d184fbed5184f1bc1182e75ef18245d01181156ee17e47e3617d0a37317bcb809
  | 6, 3 => 0x2b8f1a842b6bb5892af8647e2ada863a2ada1d6d2a9b34942a717b682a67925d2a59bac12a49e2be29d6956929bc494729bb16d029703def295caa07291283f028fcf2dd28ebbbd828cadbe228a1c14728a15bdd2830a13227f0bd0d27da73ff27bad1ed27a8b1df275e830d27360b6827332678271662182707c9a32706330f26d2877226b7505d26b5252a269f52fc269b2830267077b32643c831263f2e2725e6997225db4e9925bafcf725814580257ea0182566dba12531c69324e3a69024ddc68924c92a1624a5eed62485fc7224317bde23c91e9023c500a423a56049238b58c6233de51b22ff33e122f1ed7222bf4219226c64b4222dc7d3220e059d
  | 6, 4 => 0x36be0573366d4f723662c8c8365b9890365139e236291e7a3616949735d9f8ad35610b44351e071f348ebb9a3433393d3410cb4e33ffd42333e930a233d09a1233a377093392c9e0338114e0335f95673343236733061be63255180d3240c124321fc6b13211660231f0808c31d08ad031b07c4d3182f5d9316c037c313240af3100b45230dbd96430bfeff230b41c5a30ae3910302ec56030251ca33003148f2fff449e2ff6687e2fcc9f0f2fa9f45e2f59820a2f2285752f060fcd2ee10ead2edc98f62eb124c42ded25b22debf2a32da4644c2d9338872d4723fa2d33a1fe2d067e762cda0ac52cc3c1982c0bc92f2c0177932befbad92ba0fc672b9cf220
  | 6, 5 => 0x4239713b4216783a420382ac41c5dc8841bde48441adf8de419958ba418f911d418144484173a2db41696066411251e240e470654049aebd4006dd8e3ff3800a3fea50a13fe034cf3fa0cf333f81d3b93f7519563efd01af3edc9d523ebf1e383ebe20473ea82b8c3ea10e203e5c36873e1a0a8b3da75be63d51495a3d20a7d33cfd59143cf4e36c3c8f70d93c7dc88c3c714e793c6f9c3f3c3abecf3c1c02be3c18c5993c0e79d13c09bcfd3bcd920d3b6e52063b2f99cc3aef374e3addcd913ac3bc633ab1f13c3aa66fc33a7fe35439f6a9d639c4e8783921cfd338ed4b973876520c382652e537dafdd637b7ba7b3786179037404b9b36d4404636c3fc44
  | 6, 6 => 0x4e08f97f4d7431774d6fdf1f4d4e00c04d2bed844cf413954cbf0b6a4ca802504c3a7f5c4c3355634c09bece4bf0c7c74be8b6544bdd0db04bb74eee4bac485f4b534fa74ac6fc124aa7aded4a8ccbe64a615bb4497c92d84973bab34965353b4900c2cb48973c68486a0cc5482df5cc47d0e34d4781dcc6475ac5a9471669f546f960f546f5210f46ef1af146999db34680ee2645f1f1e345f12a2f45aed12f45a988d245724bff451f87f7451d1db6451b446945035ed244bbca6c449abe47448c92844489e323447971ea444fdce44428201443fdef7e43a8d4554334d93e431e97c8431bd84242f8409642eed253427ffe9d42718aca424bac2242441fdb
  | 6, 7 => 0x59108dde58fe1c30586d847f5813fe7e57c8bc6d57b7717c57a0d07756f50dff56f28c3256df97c056d5a603564f50a25634f6b85628daff56289fd555feb9f355e7fa535570844a556cd20e551155ee54efeb4054c9cab654a1f9b95478af04547402745452da97543b6ea6542d86c153fbf64c53f3608c53e757a453bcdbce53a1b8d95357c26452f3062e52e532ef52cc914e52be00c952aa7825527850ff521b7be2521671c25204903b519bd5fe51652c19513711765133e508510ca20150c6f8b250a2399a50942f57507eb97a502473d55001e1524f9e16eb4f6c0fab4f44f4744f17640c4f1196514eef14124e7e1faf4e7536214e2e8f604e28c035
  | 6, 8 => 0x640d8752639ec120639c11d66386d88d6359b1466356628462daccac62ae0dc662539b5f624776ba620d7b5961a7777f6137519d60e4173f60b214fe6081b48f605710c060488e9b602c1ed6601833f05ff0fe0b5fce38965f87c6285f84ebb35f281ba75ef9baca5ef6bf135ec9d3495e8b6a415e4b9d785e44190e5e2e1a3a5e2bb3375de930955de62dac5ddc9eee5dc380fa5d8f436a5d7cffae5d6db0f15d66dc2f5d6600e35d52575f5d430ae55ca73f2b5ca4d8dc5c6c6d255c03bed05bdb27945bd972475bbd14615bae48ba5b33d2ef5b2a64875afc04665af7cb505ac56b015a639d405a58195f5a55c5a459e9f8a559c88df759c1fddb59557783
  | 6, 9 => 0x707fb5da7069fa6370415f0d702ebe1570256905701c78087011339870019f056f9acdde6f0bda3b6eba2b2a6e92ae206e613c246de46d6d6d416bb46d0da13e6cf327f06cee397c6c6420ea6bc18b216b5aea676b1d8f7a6b128bd36aba8dfc6aac18846a7bee376a4915726a490dd96a405e476a2871d26a12ba946a0b7fa369c2b5f869b8cd6969b7fa0f69adc0c369a24d03694b7c8969468e7468e9a2f868e7ed6e682511de6813a07e67b31f876799bf7267526ecd672c3e16671664e86650e61b66401c58660a535f653a17dd6532e4f965213152650abc9564f05bfb64dc81ba64d13ed864a801fd648fa248648ba497646b093c6463cfaf640f4ab7
  | 6, 10 => 0x7e41cb137d96f9917d7a4f2c7cf5cf537cba65837c98f7227c4f910e7befab967bebb8af7ba8d5277ae9671a7ae3b5297abbd9317aa3b8d07a1dd8d67a09781c7a0859b479fa08427992a1a6796fb63d795e54e2792fbbfb792a0806791b433878de4d0e78a8109f7899c79177c76deb779d4053776467ce7763019c775740657750d66b76a05444769f2e56764887e67620ae7b75e23165757f9093756af48175537573752fb6fd75229ef474de8ea374da41bc74ce435274b7d54f74b56672745e98bf745719447427333573cf6de8737e5fcc7349c82272eecb34727e9dae725bff7a725439a8724c759f721a0e6b71eef3b971edfce671c7b18d71c0aa72
  | 6, 11 => 0x8c7df4008c1d3a4d8bc34d228bbb4fcd8b7c1ae48ab339ab8a3f4ab58a3ba5cb8a3754a089d4136289d3ddf1898d27b5897903c0895203158919ca59889731278882a2588870eb768860143e8857c7f287ef4b938755b0cc86cd42cf8624e5e28615718b85c5749785bc2ba585a642e08546571884ef861f84c28f41844127a283f0f7ea83bf4b8b83a90b5c839dc3bc83877187833be0bf82e3354682ba0bac82ae7f94827211e582660259823f9db3823a09878221e8f48220e384821e6d8482034f34819d810d8194b4638141b664812d9ede8053ab0a7fb4f0f97f7a085d7f5487bb7f52010a7f2e687c7f1855337ef8687a7eeb1ef57e69e1ed7e633e08
  | 6, 12 => 0x98059602974cff2d973a067f97143fec970b6df196dc59a5968f7dc89682698096405a3b95e76a2c95d203ce9533eaae9506c77894f2004694d26aa5949c423794804e2c94609ef79434031b9421e45693ee514f93dd968593d37cc393a81bcf939d0ae292f019e192c008f592a9e909924e6fe1922112ff9209863c91dad5e391d6a18791cfccdf9187228b9119101e90d4711e90d42679905d0d749054bd9b8ff9c7ee8fc74dbb8f9f5df38ef2c9f68ee395ab8eca77a08ec9d83a8ec3e4e08eac80a88e51a6778e47f7838e2888fd8de8e39e8dd4f4cd8dd152c98d9daa6a8d92f68a8d4a1fba8d2757a18cd90f498cbb93c38cb848b48cb383db8ca34a0e
  | 6, 13 => 0xa505044fa4acdd4fa47eba14a46fe6fba45c208da419e321a3ff4393a398ba8da35aa7cca2f1ce8ba2646c18a22e1804a206847ca1ef0928a1ed5c74a1ac7821a19f1bc1a1893a69a14bb303a1305177a12621cfa122d4eca11f75dda09818baa08e5cada0881f8aa043e2469ffb16db9fe52f739f2a828b9effc6609e8c2cf19e6333369e33103b9df8d6009d792cef9d59f6879d1a1e159cfdb0789cf6a1e59cb097b29c73e1749c73104c9c442cc49c42fe779c2753329bd44c5e9b8d5ead9b8b90569b7cba019b79346d9b4c93bd9b2300089ad9c0cc9a1733fa9a0a996f99d8e9979932f2f3992bbcdb990ca5d2990a73f5989a2e39988b5ee398417b5e
  | 6, 14 => 0xafdab09fafa49650af67c9a0af459951af1a562aae9e3b4bae9debeeae5a0ed7ae174c61adc370fbadbbd3dbadb1ba19adabef4fad65b80fad0744f5acc86646ac84811fac78f026ac6b188aac4a3075abe7c392abb7279eabae9306ab930683ab835743ab376153aaf8f30aaab7e414aab263cfaa70cd4baa61eab4a9dd23dfa9dbb93ea9a0b5cfa9816c20a9668e20a95eb3b1a9575ccba946a215a94154b8a8fa9763a8d91762a8895f21a8715d44a8214454a7ecddfaa7c537a0a7a120eca76072b1a70f20dba707a062a6c7abdfa6b74c9fa67c5521a65c5ba8a65c3156a642d9a7a63a6412a6373036a5fb77a3a5c96c47a5be2659a566ff64a5057869
  | 6, 15 => 0xb9965a73b981b9f4b94a31ebb948e5e3b93c6d48b9163648b914ba90b8d7cb15b8cefb1ab891edb8b853d2d5b846f939b8114d91b80e6884b7716b66b74a0f86b7365658b7333d6bb710d558b6e16e13b6dbedceb6a46b02b66cb617b630cc81b6213bcdb6153fc1b61131ecb606f3aeb5fdea16b5e8aa4eb5cf707ab52b426fb4bdb7bcb4a255c8b470432cb3bed051b3987220b3938025b389fcb0b3893a61b37cd336b37a8703b3452113b3422a87b338aadab32ce602b32416a7b32260ffb2f6880cb2f5a52ab240d1b0b21bd090b219ddecb1d6a955b1b68740b19aa4d3b1489916b13361d5b0be83a4b09cf43ab0886dddb0557aedb0086184affe837b
  | 6, 16 => 0xc3e5c8a3c39f84bfc39ca415c39915c5c3588e1ec31af6b2c2eee257c2ccd64fc26ec6efc253fbf2c1e2294fc1d1e51bc1c54706c19ff2f0c19cf6d1c197768cc17cf2c9c15ead82c1151b01c0e5ddb8c0cf7e10c0ae0cefc0a06d2ac091c20ac0810cd6c01c3244bfed86b6bfe7a098bfb2c460bfa908e4bf178053bec4e8d7bec0730ebea7a6cabe72f15bbe71b0e1be6c8b7ebe4c54e2be4b4298be3197f2be163fa0bdd70fafbdc9a21cbdb0a3babd48136cbcc86d88bcaf8ebebc93dc6cbc91411dbc6e257dbc331f88bc31eb83bc297bb2bc0d3b01bbd56a38bb7d0db9bb43e029bb2e4538bb14988dba74b951b9f77893b9c7aebeb9a81155b9a1cdab
  | 6, 17 => 0xcfd382d8cfc29fc4cf856e15ceb49a89ceadabf4ce9bf512ce9850eece4bdd25ce1a552fcde3bdeecdd94a7ecd3239d6cd2cfb79ccf9bb5bccda66e1ccb90bb6cbf81b42cbf79bb6cbcea106cb83a84acb810409cb6a08f0cb5f323acaedfe52cae9fd0dcab9af8eca9c8bc2ca675508ca512bd8ca396f94ca133eddc9bbb009c94bf706c92cb3c6c927704dc91d1959c8ad0de2c8a5aa98c7a8da51c790f9c7c788a809c7520a03c7496674c73f71fac72c9ea9c6cd2835c6aa87d2c6a753ccc6997f02c688ed2ec65959abc5ed4137c5e10cd7c5866e05c584b60bc584b0e9c5370962c52c80dac516c563c4f88519c4caca5ac49dc153c44ecd96c3fb82a8
  | 6, 18 => 0xdb5ef44adb5c5328db52008fdb48e058db29fde9db10db95dab3f073da7c86fdda1bcd4ad9dd1794d9da1a36d8e66d87d8dbea8bd8706a37d83a38c8d7e3b41dd7dcbb9cd7c58f6ad77bffb4d7178851d6ff7abad662f993d650e2aed5b316a2d56195fdd53fcb84d53f521ed53b3a6fd535db9cd52bfbebd51e46efd51b48e2d510fe08d5010f32d4eb7233d4e564f3d4cf5e92d3ad396ed3864eabd37b9402d37497c9d30b1166d30418e5d2f2f7e6d2ed1c62d2ac91ced26ba1ecd20c1f14d1f5b1c4d1b9bec9d1abe72dd17219d7d14d996bd10f6418d10071dbd0ed875bd0ca4917d066af67d0571295d02f6d50d0254ebbd015d3c9d012cf7cd00513f9
  | 6, 19 => 0xe73a6594e736a0e9e7224a5de71c1a5ee6d7f8b1e6d324c6e693a62fe66eebe2e5664312e501e63ae45fb1a1e42f692ee41ed922e4132338e40e2048e3dbfbb7e3b10d94e371f12ee34caeace32e32d6e30af11ce28b4b38e27a647ee2388730e1ff55fae1d20fc0e168505ce1536cbee147051fe14504bbe12a9931e1081cdce0ca054de09caffde08ee6b8e07fe4dde0632838e0614ff3e0379701dff501b2dfcc617adf7b50a0df56c677df4aed9adf357d91df0011feded2b976deb89cf4de9b5381de67358ade225737ddcb9762ddb48d42dd9e5f23dd908787dd7e321add4ce098dd0021d1dcfb5bcbdcf93408dc91b2ebdbd81d71dba317d5db8f1166
  | 6, 20 => 0xf345014af2d136a8f2a3f9c2f2962226f24fa39ef23a44a5f1f9da59f1f4ed0df1baf8f2f1992dc0f193816ff17c24baf17b01ebf15aeb47f14685faf1278867f11763e7f0e8c32ff0b7c767f0b3f156f0439de9f03765b8ef734c5bef1d8f74eeb431d6eeb40911eeb08519eded8d1fedc57fa3edb6b01aed9ea96fed9ab01ded7700e7ed70c31ced0c14cbece2563becc08b09eca4ba2deca38203ec8ad9f2ec815057ec6de343ec0df6d8ebc705a7eb57ec3deb478e99eb2a34c2eb147d9deafc4375ea7042efea6bb7a3ea44ecbdea419174e96a8ce5e9251cc5e91b6bcee914ea68e90c31b1e8f1e992e8ebc5efe89bd375e851ed33e782ffe7e77a0d70
  | 6, 21 => 0xfe932b7afe50f5cdfe499e71fdfd1678fde95059fd8a716cfd4d36b2fd3d6f00fd1cdbcbfcfc6469fce6212dfccd6389fccd36fafc6d27e8fc3c3b88fc15c8b4fbfc4c9efbcb06a2fb287c25fb022fcefaddbbd5faa842a3fa98a96bfa4ca97ffa2a67defa102d35f98b8fe7f98349c9f975c597f9748f0df95462e3f94d66bef931f593f89a3d5af86f6048f86a3704f8474895f8079b7ef7f29732f7c7b1d0f77c9c79f77c524af7735d40f76ec4ddf734f787f6bf8480f641407ef6338dfef62f73a5f6298d17f5cf9fecf5b35d68f51d2c65f510086ff506335ff4f4ea8af44ef174f4356a4df426aa38f3d653e1f3d0d39cf38cabc8f3721aaef3646c73
  | 6, 22 => 0xfff81f47ff8df672ff714c22ff50b15eff31876fff1ae8d9
  | 7, 0 => 0x12973aff1221649011d0d488117af30d112cbf771045934a1021eb091007ca6d0fc345fd0f75471d0f20d1730ecb19330e6b5a600e1d26db0e198b080de840990dca56e40dc611840db5ed040da9c9430c541cc00c40ff800c4005c00bd32a630b6188e209ff9d2609f82c6209ec042b09c265dc09ba8b2f09615ee00917a0fa0907577608f8bf85089617100794ed700781c491071d21b1069e5fbf067b62b2065f8dad05e3d82c053ecf97053a5c920463a45a04366f0703df96af032d96ed0316f38a02d62cac02835bf0027dc1cd0216094901f0010901c528e901a9e21f019c8785018c63050148620a0140702801402a800137bf310114de3f00fe3abe
  | 7, 1 => 0x2324558d22bf421922af63e2228edf1322745466220885582203505821f19976215748bd2142b78b20c8c5ab20b6c2f520b372792090c5c7203af5be200c9c051fd30ae51f376cbd1ed68e981ec0c4fe1e7702641e24986e1dd8b03c1d65f2681d3d21e41d255e2c1c041e2e1be848351bdf9a451b746bfa1b0571cd1aaed1961a8836711a6f09fc194f897818f7081b18f5e4a218d513c618d2a06418698fbf1859c27e1852fa80183a16db17d70c3017bcb80917902b241728375316aba0df15ebefdb15d0a48515acb303155e1731154595cc14e06d2414dd5fdf1476e6c1144e907413f9fdad13cbf96113943d7f1361871f1361742412fe697912c0e350
  | 7, 2 => 0x3c273cf53ba575813b20f4e13af0d4fa3aed81a639be145a398553d23981a7e738ed4b97380ab87d37dcc7a337b801d236f7585836819051365b98903648522a35ad24d1355814d834e3af233420c5f533c9cfe033c4c5c033591ca032c97cc8321fc6b131e01fd73153caf3314a071031446ced311f799e300b0c6c2fff5b602fc06cbd2faee1db2f2285752ebb9d352ded25b22d80d2bc2cdfff612cd9162c2cc3c1982c690e3e2c6831372c0bc92f2bf13c5f2bd66c622ad63f242abb2ef22a5c44e62a2ba17d29e2fa7e29d2ccb629bc49472931a5d028075caa27a045e1269fdae2264e529724ddc68924842722245dc335245380aa233f9c36233de51b
  | 7, 3 => 0x5289a4d4522308b05204903b51b0da78516064bb51153c5050a99f8850a2399a5081da9d4e7274734d692e1b4d2160bd4c85397e4c7350274c6b282c4c5a6c824c3355634c02f5204bf761d74b2625794b250cbf4b0e70d64acd833e4ac202144a7dafd04a3e96094a1c7718499a879c497f317b4929366749224acd4900c2cb47d0e34d47cb630846ea03a546d222004676502945cf79b5457bc46145664841454d151e44996c48447971ea442820144417b55b43d15723427ffe9d4139701340e3b666407e1838407821cf4078192a4060cd4440419e2d3fc0c9913f9ec7c03f59ba2d3e4a685f3e37d6be3dcc00253da75be63d9a91213d73910f3d6df6ec
  | 7, 4 => 0x64ac8de5646b093c63fd964463fab46e63d7ceae63cf378263b4d4fa638eddd5635d6ed16355645762dbf2dc6299d7bf628b70e06268720861f68ebb61e8188361a693196162ab4d615673116100550860c2163860b214fe60b05f56604f3aa15fcaf5455f87c6285f2211b75e84cc1a5e5558a65e2e1a3a5de930955d9d2ae75d49b1635d398ce35d33b3275d1b8b045c0da6605bf019505bd972475bd7bc9f5bd7b8c25ba85c405a6be2e05a5714cd5a127f7659cb3a3559c88df75940150a5935d57358a9a9fa5886f16157d034a05775082655e7fa53556cd20e5539dcbf54bdfc71548e0b2554603c75540553ef53faf9e853b1da6b53a1b5eb52cdd722
  | 7, 5 => 0x767c59ef7660c4f27647cbd0752075a775164a4774f6c62074da41bc74ab5cc8749e6ddf743552237413c03e73f80dd3739fe491736f0b2e736c9ba373690e1c7343361772eecb34721a0e6b72174bb9716b30bb7149e7d570b157ab70afe2d27066f41c6f5caf6c6f414a886eb4fadf6e9baf496e4464dd6e0beac56dc2807d6dabc8736d735e8e6d0201af6caa68ac6c928d0f6c35a5216c2ad2486bf9df746b3ea2116b1e65786a12ba9469b22ce76929a0756913e4fe691225c66907988e690404ca689436d16806fd8b67ed2f9e67cea50767622c56675d026a67526ecd672c3e1666fc4dc36665ff5a656f8fba653fcf456518832964eceb3f64cb4278
  | 7, 6 => 0x8935535e891883d88879ec9f8870eb76880a3f8a88044e2f87a52ef7874aa1a186e796f68669e8e286175bad85f82a9185b57d71852ac2ec84d7496884c724e884b9a48084b8640684aa8c6a846d37bd83f0f7ea839627498359bfd3834d6fbf8329b9df81fb04ab8143de778133e82b81188765800dd8067fa9dd417f1855337ef6c07f7e13d8c27de1dd5a7d7be5267d7a4f2c7d04729b7ccd608e7c4b94767bebb8af7b9898dc7b2117a27abe0cf77a0f381a79efcf5c79c4844179b598c779aeb2e0794622927944781178f2a90e78e57a4178e2848e78ba6f9978b9c1ef78a8109f7829dace780f72a278007b5c77c76deb77c3e2327784622c76a54ea0
  | 7, 7 => 0x98ad6a4698ab529e98417b5e981b0a1597f2161897caafea977dc47896e8fc5296e5aa529698915f964864b59629d1cc95d9faae95d1fce2954f757094d0b4fd939b553a9364db3e935abf1a935478609295e2a2928fe491928a98289264232e9256f113924c698d91edaff891b14e5b91b0bc1591a29dfc91a1218f91512f159111c02f90e32336907d6bac906ec9f3906c376c902dfc078fc700288f7ac7a38ed503768ec3cc988eac80a88e3a024b8dfbad718df1268f8db741da8d878d2a8d5c9d228d150d418cfd27bf8cf730ee8cf196cb8bea5e268bcd310f8bafa99b8b85bd0c8b71e7458b60ae2e8a6f07608a55ecd689fc60bf89ed5c888941b439
  | 7, 8 => 0xab2916bbab05adefaadb07c4aad79781aab263cfaa8c0612aa736de9aa5a5661aa317fa7a95904f9a93fe5bba8b67a7ca8a02899a89a8e76a8715d44a855a7caa7806d0fa7204807a71b4343a6f0c377a6db6515a6cd1ff1a65c3156a5fb77a3a5a5dcd8a4eaabe4a4d14b3ba4920aa0a4806242a419e321a3f7ddfea3f439e9a3ad564da36518ffa310d9caa2c2467fa285c887a202c25ea180fb5fa1316926a1098affa0cfff94a096be579f5ef7b89f0c9c159f0900429ef6676a9ebf6ca19eb586be9ea5623e9e2997f59e07f5a89df742b69dcc27fb9d1a1e159c6f45449bf08a279beec80b9ae903249a32b8849a305d8b99dce40799ccbf87990ca5d2
  | 7, 9 => 0xc2ec6b33c297995fc23d42a8c22b865ec1bff95ac176c26ec116e33ec0eb7501c0e5ddb8c0b69526c00ab3cdbfe0a263bfaf091bbf1caae4beae75cfbe7047f6be389abebe0e64f5bdc06d85bd8e0feebc4e4a5fbb163aebba95a499b997a53fb9965a73b94790bcb880a235b8114d91b797bfb6b7750becb6f810d4b6dbedceb6213bcdb61921c9b4e41767b4e0047bb4b54753b484c8f3b47f2ed0b3d6b0d5b3a9f70eb3a874afb341fe74b20db8ccb1c59d02b1b367f7b0cf4c3eaffe837baffb2956afb03a38af8ea2feaf88a3f0aefe0e1eae89edfeae67cb16ae5a0ed7adb1ba19ad65b4cfad38fc70ad2d25c6ac4fa8aaabe7c392abd07025abbb0841
  | 7, 10 => 0xd66b36d5d60fd588d53f521ed4211129d3fcb438d3d7c4ecd3864eabd37497c9d32955e9d30b3f34d2f2f7e6d2d5dc65d2c5b7e5d2881f25d27d958ad26df997d1f3f626d1a07ca2d1905822cfc0ea1ccfbbc62acf916973cf097fc5ce9bf512ce5d6c26ce55105dce25a2d8ce092aa6cdd96a53cd366a88cd201a81ccfa79a7ccd35fddcc1f0f06cbfa0de6cb650cfacb5bca6fcae32373caad8994ca7eaeefca6240ceca4a2773ca2b3024c9dcc0d1c98a6392c984c96fc914c7b0c7c05d65c6e35962c6e1b535c688fd4fc6446f98c6291324c60e059fc5d4e6ddc4fce27dc4d8a5dcc4b9451ac44f0aa1c397601dc389659cc37c6010c37a972fc2f5591d
  | 7, 11 => 0xeb742a06eb69e1c7eb478e99ea44ecbde9e002d0e938b634e8980f1be84be4e5e7cba4c9e7841418e7045584e6d7f8b1e61c313ee5c632c3e50303b5e4ab3588e42f692ee40e2048e3d08fdfe3b7f0e2e399ed5fe3834b35e345dce9e30af11ce2a8999be29b301ce28b4b38e2581fd4e1dc530ee098abd6e07a1317e037de6ae0379701df64ab5bdf5cf050df59dcfadf4ff5ebde739157de37b252dd8e447bdd795aa0dd5a9d66dcf93408dcb8c313dc76e46cdc43fadddc23e09edbd81d71dafbbabcdaf1a1ceda4f2cd7d9e19269d9d76163d9c65af9d95009e7d8f9b3e0d8c94defd881faafd854d1add7dcbb9cd791d8a4d71c52ead6dc58cdd6ce4180
  | 7, 12 => 0xfe6abb24fe5bd985fdfd1678fdf8cedafdf670ecfdf176e9fde58e3cfd987f78fd469597fc4a5fa1fb022fcefacbcd62faa842a3f9b51f86f99eaaeef99aa29cf995bff5f96b7769f91d3824f910d293f7bcba1af7a43afef77c9c79f76ec4ddf75c0067f74e8221f6f025c9f6e4d8ccf63bef3ff6298d17f57a6be5f50bcaa8f4ebf3e6f4d4b0bff49546adf46805a3f3ca2f46f377d9c8f2c8f493f2909d9df277392bf2142e80f1ed4745f1bc043df1baf8f2f17015faf15b3ddaf14685faf142b664f0f13330f0f03785f0e2ae38f0744a7cf01d488eef1d8f74ee8bb2c4ee430c80ee4022d6edc1c4e5ed7520efed4fc7daeca39d16ebf2c17bebe3ee1b
  | 7, 13 => 0xff5cb5a6ff1242ddfecddf3bfec28a9c
  | 8, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e202883f0f7ea7d93125077c76deb743552236b3ea21163fab46e635d6ed160b05f565f4485974900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af232faee1db2ebb9d352cdfff6127880699183a16db17d70c3014e06d24112cbf771007ca6d
  | 9, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000888800008888000155554141555501000000000000000002aaa80002aaa80002aaa80002aaa800055005500000000005500550000000000aaaaaaaa00000000aaaaaaaa0000000154000001540000015400000154000002222222222222222222222222222222255555050550050000000000000000000
  | 0, 1 => 0x8888880088888800888888008888880155554141555540000000000000000002200220022002200220022002200220055555555550000000000000000000000a0a0a0a0a0a0a0a0000000000000000154011001540110011001100110011002aaaa8282aaaa828000000000000000055005500550055005500550055005500
  | 0, 2 => 0x8800800088008000880080008800800155555555555555540000000000000000000028280000282aaaaaaaaaaaaaaaad500400055004000550000005500000000000000aaaaaaaa00000000aaaaaaab55554141554141400000000000000002aaa80002a8000002aaa80002a80000055004400550044005500440055004400
  | 0, 3 => 0xaa00a000aa00a000000000000000000154011001540110015400000154000002aaaa8282aaaa8282aaa80002aaa800055555050505050505555000000000000aaaaaaaa000000000000000000000001555400015554000000000000000000008aa88aa88aa88aa88aa88aa88aa88aad5555050000000005555505000000000
  | 0, 4 => 0xaa00a000aa00a000aa000000aa00000154015401540140015401540000000002aaaa82800000000000000000000000054545050545450504444000044440000aaaa8888aaaa8888000000000000000111111111100110011111111110011002aa200002aa200002aa200002aa2000055555550000000005500550000000000
  | 0, 5 => 0xaa00aa00aa00aa00aa00aa000000000141414141414141414141414141414142aaaaaaaaa802a802aaaaaaaaa802a80111111111111111111111111111111110000aaaa0000aaaa0000aaaa0000aaaa01555554015555540155555401555556222202022222020222200002222000055555050000000005555000000000000
  | 0, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155540000000000015554000000000002aaaaaaaaa8000002aaaaaaa8000000050005000500050005000500050005000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141414141400140014141414140014002aaaaaaaaa802a80000000000000000000000000555555555555555555555555
  | 0, 7 => 0x8888888888888888888800008888000155555540000000015555554000000002aaa80002aaa80002aaa80000000000055555050555550505050505050505050aa00a000aa00a000aa00a000aa00a00141414141010101014141414101010102a802a802a802a80220022002200220000000000555555555555555500000000
  | 0, 8 => 0x8888808088888080888880808888808154000155540001555400015554000156a2a00002a2a00002a2a00002a2a000055555555000000004444444400000000aaaaaaaa00000000aaaaa0a0000000015554000155100001555400015510000002a802a802a802a802a802a802a802a80000505555555550000050555555555
  | 0, 9 => 0xa00aa00aa00aa00aa00aa00aa00aa00b555555555555414000000000000000000000000000000002aaaaaaaaaaaaaaad5555454000000005555545400000000aaaaaaaa00000000aaaa00000000000155555554000000015401540000000002222202020202020222220202020202055005500550055005500500055005000
  | 0, 10 => 0x2222222222222222888888888888888814141414141414141414141414141416a802a802a802a80000000000000000055555555000000000000000055555555a0a00000a0a00000a0a00000a0a0000154015001540150015401500154015002222222222222020222222222222202044444444111111114444444411111111
  | 0, 11 => 0x88008800aa00880088008800aa0088014141414141414141414141400000000222aa22aa22aa22aa22aa22aa22aa22a80000505000005050000555500005555aa00aa00aa00aa00aa000000aa00000141414141414141414140000141400002aaaa0202aaaa0202aaa80002aaa800055550000555500005500000055000000
  | 0, 12 => 0x2222222288888888222222228888888941414141400140014001400140014002aaa80002a8000002a8000002a800000555555554400440055555555440044008800880000000000880088000000000154015400015401555401540001540156aaa80002aaa8000222200002222000050500505505005055050050550500505
  | 0, 13 => 0xaaaaaaaaaaaa0000000000000000000111111111111111111111111000000002aaaaa2a00000000222222220000000044444444444444441111111111111111a0a0a0a0a0a0a0a0a000a000a000a00141414141010101010101010101010100880088008800880088008800880088055555050550050005500500055005000
  | 0, 14 => 0xaa00aa00aa008800880088008800880155555401555554000000000000000002a802a802a8028002a802a802a8028000055005000550050005500500055005022222020222220202222202022222021111111111111111110011001100110008888a8a88888a8a88888a8a88888a8ad5555555550055005500550055005500
  | 0, 15 => 0xaaa0a0a0aaa0a0a0aa000000aa0000015555414155554141555541400000000002a802a802a802aaa802a802a802a8055555050555550005555505055555000aaaaaaaa88888888888888888888888955551111555511111111111111111112aaaaaaa80000282aaaaaaaa8000028280550555005505550055055500550555
  | 1, 0 => 0xaaaa00aaaaaa0000aaaa00aaaaab11111101111111011001100110011002aaa80002aaa800000002aaa80002aaad555505044444040555550504444404088888888000000008888888800000001050505050505050505050505050505040000282800002828000028280000282d5555555000000004400440000000000
  | 1, 1 => 0xaa00aa00aa00aa00880088000000000141414141414141401414141414141416aaaaa2a22222222222222222222222255554444555544445555444455554444aaaa00aaaaaa00aaaaaa00aaaaaa00aa015445540154455445544554455445548a208a208a208a208a208a208a208a255550000000055555555000000005555
  | 1, 2 => 0x8888888888888888000000000000000155554141555400015554000155540002220222022202220222022202220222044444444404040404444444440404040aaa00000aaa00000aaa00000aaa0000154015401540154000154015401540156aaaaaaaaa8000002aaaaaaaaa80000055555550550055005500550055005500
  | 1, 3 => 0xaaaaa0a0aaaaa0a0888880808888808155555555111111100000000000000002aaaa828282828282aaaa8282828282850505050505050504040404040404040a0a0a0a0a000a000000000000000000000015554000155555554000155540002a802a82aa802a82aa802a82aa802a8280550055550055000055005555005500
  | 1, 4 => 0xaaaaa0a0aaa0a0a0aaaaa0a0aaa0a0a15555414111110101111101011111010002a802a802a802aaaaaaaaaaaaaaaaad5555454555554544444444444444444888880808888808000000000000000011111111111111111111101011111010002a802aaaaaaaaa802a802aaaaaaaaac4441111444411114444111144441111
  | 1, 5 => 0xaaaaa0a0aaaa8080aaaaa0a0aaaa808155540001414000015554000141400002aaaa8282aaaa8282a8028002a80280055005400550054004400440044004400aaaaaaaaaa00aa00aa00aa000000000155551111555511115554000155540002aa22aa22aa22aa22aa22aa22aa22aa255555555550055005555555500000000
  | 1, 6 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa01555551515555515000000000000000000000000002a802aaaaaaaaaaaaaaaaad5555550555555500000000000000000aaaaaaaa8800880088008800880088015555555400000001540000000000000222222a2a22222a2a22222a2a22222a2c4114411441144114411441144114411
  | 1, 7 => 0x8888888888888080888888880000000000000001555541400000000155554142aaaa2002aaaa200220022002200220055555555444444445555555544444444aaaa0000aa000000aaaa00000000000155555555555555555554000155540002828282802828282a828282802828282d5555050550050005555505055005000
  | 1, 8 => 0xaaaaaaa0aaaaaaa0aa00aa00aa00aa000155540001555400015554000155540222222222200220022002200220022005555555555555050555555550000000000000000aaaaaaaa00aa00aaaaaaaaaa01540154015401540154015555555554888a2220888a2220888a2220888a22255005500550055005500000000000000
  | 1, 9 => 0x8080808080808080808080808080808110011001100110011001100000000002aaaaaaaaaa22aa20000000000000000444444404444444044444440444444400000aaaaaaaa00000000aaaaaaaa0001555555555554000155540001555400000002aaa80002aaaaaaaaaaaaaaaaaaa80005500000055000000550000005500
  | 1, 10 => 0xa2a2a0a0a2a2a0a0a2a2a0a0a2a2a0a155555555555555555401540000000002a802a802a802a802200000022000000555550505555505055554040555540400000aaaa0000aaaa000088880000888955555555555555555555555400000000000282800002828000028280000282854545454545454545454545454545454
  | 1, 11 => 0x8800880088008800888888888888888814141414141414140000000000000002aaa80002aaa80002aaa8888aaaa8888801100110011001100110011001100110202020202020202020202020202020355555151555551515555515155555152828282820002000282828282000200055555555555555555500550055005500
  | 1, 12 => 0xaa00aa00aa00aa00aa22aa22aa22aa2355555555554155400000000000000002aaaaa802a802a802a802a802a802a8000000000550055000000000055005500aaaa0000aaaa0000aaaa00aaaaaa00ab5555540155555401555400015554000000000002aaaaaaa800000002a802a8055550000555500005050000050500000
  | 1, 13 => 0xaa00aa00aa00ab55540001555401555554000155540156222222222222222222222002222220055555050555550505555500055555000aaaaaaaaaaaaaaaa888888888888888955555554444444455555555444444444888888880000000088888888000000011115555111155551111555511115555
  | 1, 14 => 0xa0a0a0a0a0a0a0a0a0a0a0a0000000141414141414141415555555555555554000028280000282828282828282828280000000005500550055005500550055aaaaaaaa00000000aaaaaaaaaaaaaaaa00000000000000015555555400000002aaa28282aaa28282aaa28282aaa282811111111111111111111111155555555
  | 1, 15 => 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a1000100010001000100010001000100022a2a2a2a2a2a2a2a22222222222222254505050545050505450505054505050aaaaaaaaaaaaaaaa888888880000000154015401540110015401540154011002a8000002a800000000000000000000055550050555500505555005055550050
  | 2, 0 => 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a1555400015554000155555555555555540000000000000002aaa80002aaa8000555555555555555555000000550000000000000000aa00aa0000000000aa00ab540154015401540140014001400140028282828282828282a2a2a2a2a2a2a2a00005555000055550000555500000000
  | 2, 1 => 0xaa00aa00aa00aa00aa00aa00aaaaaaaa00000001540154015401540154015402aaaaaaaaaaaaaaaa20022002200220055555555440044005555555500000000aa00aa00aa000000aa00aa00aa0000015554000155555555555400015555555400000002aaa8000000000002aaa800055550000555500004400000044000000
  | 2, 2 => 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaab415541414155414141554141415541408888888aaaaaaaa88888888aaaaaaaa91111111111111111111555511115555aa00aaaaaa00aa00aa00aaaaaa00aa01540154015401540155555555555555540000000000000002a802a802a802a8044440000444444444444000044444444
  | 2, 3 => 0xaaaaaaaaaaaaaaaa0000000000aa00ab55551001555510015555100155551002200000022000000220000002200000044004400440044000000000000000000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a1414141400000000141414140000000000000000028282828000000002828282d0505050505050505555505055555050
  | 2, 4 => 0x8888aaaa888888888888aaaa8888888951515150000000015151515000000002aaaaaaaaaaaaaaa80002aaa80002aaa80005555000055550000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a154015401540154015401100154011002aaaa8282aaa80002aaaa8282aaa800050505050505050505550555055505550
  | 2, 5 => 0xaa00aa0000000000aa00aa0000000155415541554155415541554155415542222220022222200222200002222000055555050555550505550505055505050aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaab55414141554141400000000000000002aaaaaaaaaaaaaaaa82828282828282855555050555550505555505050505050
  | 2, 6 => 0x8888888888888888880088000000000110011001111111111001100111111112aa828282aa828282aa828282aa8282844444444444444444455445544554455000a000a000a000a000a000a000a000b11011001110110011101100111011000888888888080808088888888808080855555555005500555555555500550055
  | 2, 7 => 0xaa000000aa000000aa000000aa00010101010101010101111111111111111002a802a802a802a8000000000000000505050505055505550505050505550550000000000000000aaaaaaaaaa00aa0155541415555414155554141555541416aaaa82828282828000000000000000055445544554455444444444444444444
  | 2, 8 => 0x8800880088008800880088008800895511540155115401551154015511540222222222aaaa222222222222aaaa22255555555505050505555555550505050aaaaa0a0aaaaa0a0aaaaa0a0aaaa000000015554000154000001555400015402220222022202220220022002200220055445544550055005544554455005500
  | 2, 9 => 0x88a888a888a888a888a888a888a888a814141414141414141010101010101012aaaaaaaa02020202aaaaaaaa020202055550000555500005454000054540000aa00aa00aa00aa00aa00aaaaaa00aaab54000001540154015400000154015402aa222222aa22222222222222222222244444444445544554444444444554455
  | 2, 10 => 0xaaaaaaaaaaaaaaaa888800008888000000015555555555540001555555555556aa82aa82a802a802aa82aa82a802a80000055550000555500005500000055000000a0a00000a0a0000000000000000155414141554141414141414141414142222222222222222222200000000000011111100111111001111110011111100
  | 2, 11 => 0xaaaaaaaa00000000aaaaaaaa222222234141414141414141000100010001000222222222222222222222aaaa2222aaad5405540554055405540554055405540aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a154455445540154015445544554015402828282828282828000000002828282855445544554455445500550055005500
  | 2, 12 => 0xaaaa0000aaaa0000aaaaaaaaaaaa01540154015401540110011001100112a8020002a8020002a8020002a80200055005555550055555500555555005555aa88aa88aa88aa88000000000000000155551001555510000000000000000002222200022222000222220002222200055555555555555550000050500000505
  | 2, 13 => 0xaaaa0000aaaa0000000000000000444444444444444622aa222222aa222222aa222222aa22255555555555555550055005500550055aaaaaaaa00aa00aa00aa00aa00aa00ab11111111110111011111111111011102aaa8282aaaa8282800000000000000040405050404050504040505040405050
  | 2, 14 => 0x8888888888888888888888888888000155555554000000015541554000000002a2a2828282828282a2a28282828282855550000555500005550000055500000888888888888888888888888aaaaaaab115511551155115511111111111111122222222222222222aaaaaaaaaaaaaaa80000000000000004444444444444444
  | 2, 15 => 0xa0a0a0a0aaaaa0a0a0a0a0a0aaaaa0a1100110015401540110011001540154000002aaa80002aaa802aaaaa802aaaaa80001111000011110000111100001111aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa111111155111111551111115511111156aaaaa802aaaaa802a802a802a802a8055555555440044000000000000000000
  | 3, 0 => 0xa0a0a0a0a0a0a0a000000000000000000000001555555540000282800002828000000000000000555555555555444400000000000000000000000000000000a0a0a0a0a0a0a0a141414141414141415555555541414140000002a8000002a8000002a8000002ac4444400444444004400440044004400
  | 3, 1 => 0x2222222222222222aaaaaaaaaaaaaaab5555555444444444444444444444444622222222222222222000000220000004444444444444444444444444400440000aa00aa00aa00aa00aaaaaa00aaaaab55115511540154015401540154015402220222022002200222022202200220000000000111111111111111111111111
  | 3, 2 => 0xaaaaaaaaaaaaaa0000000000000000004440444044404440444044404440444088a888a888a888a888a888a888a888ad5550000555500004444000000000000000a0a0a000a0a0a000a0a0a000a0a0b10011001100110011000000110000002220222020202020222022202020202044404040444040404440404044404040
  | 3, 3 => 0x222222222a2a2a2a222222222a2a2a2b55555554000000015151515000000002222222222222222222022202220222011111155111111551111115511111155a0a0a0a00000a0a0a0a0a0a00000a0a00154015401540154015401540000000222aa22aa2222222222aa22aa222222255550000555500005555000050500000
  | 3, 4 => 0x8888888888008800888888880000000141414141414141414155415541554156aaaaaaa800000002aaaaaaa802a802a8000000055555555000000004444444488888888aaaaaaaa88888888aaaaaaaa00000001111111100000000111111112828282828282828000028280000282855005500550055005500550044004400
  | 3, 5 => 0x222222222222222222002200220022011111111101010101111111100000000000000002aaaaaaa800000002aaa800044004400400040004400440040004000000000000000aaaa000000000000aaaa01540110015401100154011001540112aaa80002aaa80002aaa80002aaaaaaa80000000000000005555505055555050
  | 3, 6 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a240404040404040404040404040404042aaa80002aaa80002aaa80002a80000055550000555500005500000000000000aaaa0000aaa00000aaaa0000aaa00001555555540001555555555554000155540002aaa8000000000002aaa8000000050505050505050505050555550505555
  | 3, 7 => 0x222200002222222222222222222341414141454545454141414145454546aa222222aa222222aa222222aa2222255555555000000005544554400000000222222222222222222aa22aa22aa22ab1111111111111111111111110101010282828282aaaaaaaa82828282aaaaaaa80000000505050500000000050505050
  | 3, 8 => 0x2222222222aa22aa2222222222aa22ab55554141515141415555414151514142aaaaaaaaaaaaaaa800000002aaaaaaa80000000555555550000000000000000a0a0a0a0a0a0a0a0a2a2a2a2a2a2a2a354015401100110011001100110011000888888888800880088888888880088055505050505050505550505050505050
  | 3, 9 => 0xa0a0a0a0a0a0a0a000a000a000a000a141554155415541554155415541554154028002800280028002800280028002855555050555550505454505054545050a8a8a0a0a8a8a0a0000000000000000155541415555414155554000155540002222220022002200222222002200220050005050500050505000505050005050
  | 3, 10 => 0x2222222222222222222222220000000155555555551155115555555555115512a802a88aa802a88aa802a88aa802a88800044440000444444444444444444448800888888008888880088888800888814141414101010101414141410101012aaaaaaaaaaa80002aaaaaaa8000000000000505050505050000050505050505
  | 3, 11 => 0xaaaaaaaa0000aaaaaaaaaaab55554001555540015555400155554002aaaaaaaaaaaa222222222222222222250505555505055555050555550505555aa00aa00aa00aa00aa00aa00a000a00111111111000100011111111100010002aaaaaaa800000002aaaaa800000000055550000555500005555000044440000
  | 3, 12 => 0x8888aaaa8888aaaa8888aaaa8888aaaa00011110000111100001111000011112222222200002222222222220000222200000000444444444444444444444444aa22aa22aa22aa22aa22aa22aa22aa2341414141414141404040404040404042a802a802a802a802a002a002a002a0055555500550055005555550055005500
  | 3, 13 => 0xaaaaaaaaaaaaaaaa222222222222222244444444444444440000000000000002a802a802a802a802a802a802a80000055555555000000005555555500005555aaaa2222aaaa2222222222222222222355544445555444455554444555544444888800008888000088880000888800005050505050005000505050505000500
  | 3, 14 => 0xaaaaaaaaaaaaaaaaaaaa00000000000141414141414141414141414155555556aaaa0202aaaa0202aaaa0202aaaa02000551155005511550055115500551155aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a014141414141414141414000014140002222222222a2a2a2a222222222a2a2a2d5555555000000004444000000000000
  | 3, 15 => 0xaaaa0000aaaa2222aaaa2222aaaa000000015555555444444445555555540000000088888888000000008888888810105050101050501010505010105058888888888888800888888888888880001540154015401544554455445544556aaaa22222222222222222222222222244454445444544454445444544454445
  | 4, 0 => 0xa8a8a0a0a8a8a0a0a0a0a0a0a0a0a0a15555555400000001555511100000000088888888888888888888000088880005555000055550000554400005544000000aa00aa00aa00aa00aa000000aa000154015401555555555401540155555556aaaaaaaa22222222aaaaaaa8000000055445544444444444444444444444444
  | 4, 1 => 0xa8a8a8a8a8a8a8a8888888888888888955415541414141415541554141414142a002a002a002a002a002a002a002a00545444445454444454544444545444448888000088880000000000000000000155551110000000015555111000000002aaaaaaaaaaaaaaaa82828280000000005050505050505050500050005000500
  | 4, 2 => 0xaaaa000000000000000000000000000155555401555400015555540155540002aaaaaaaaaaaaaaaaaaaa2222aaaa222545454544444444454545454444444448888888888888888808080808080808155415541554155400000000000000002aaaaaa22aaaaaa22aaaaaa22aaaaaa244444444000000000000000000000000
  | 4, 3 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa8810101010101010101010101010101012aaaaa80000000002aaaaa800000000055555555500050005555555550005000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa0155555555555555555555540155555402aa82a802aa82a802aa82a802aa82a8055505550000000005550555000000000
  | 4, 4 => 0xa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a014001400140014001400140014001402aa82aa82aa82aa82a802a802a802a8055555555555555555550555055505550aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa955555555554155415555555555415542aaaaaaaaaaaaaaaa02020202020202055555555555555555555555550505050
  | 4, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaa8888888814140000141400001414000014140002aaaaaaaaaaaaaaaa82800002828000055555555555555005555555555555500aaaaaaaaa0a00000aaaaaaaaa0a0000155555555414141415555555400000002aaaaaaaaaaaa2222aaaaaaaaaaaa22255005500500050005500550050005000
  | 4, 6 => 0xa8a8a8a8a8a8a8a8000000000000000155555555515151515555555551515152aaaaaaaaaaaaaaaaaaaaaaaaaaa800005050505000000000505050500000000aaaaaaaaaaaaaaaaa000a000a000a00154000000000000015400000000000002aaaaaaaaaaaaaaaaa2a2a2a2a2a2a2a44440000000000004444000000000000
  | 4, 7 => 0xaa00aa0000000000000000000000000155115511111111115511551111111112aaaa222222222222aaaa2222222222255005500440044005500550044004400aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a155540001111000015554000111100002aa22aa2000000002aa22aa20000000044444444444400004444444444440000
  | 4, 8 => 0x2a222a222a222a222a222a222a222a2255505550555055505050505050505050aaaaaaaa00000000a0a0a0a00000000155555555111000015555555511100002aaaa2222aaa80002aaaa2222aaa800055555555505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3008190250000600205c1640001500c0203500000c14004094000020341302500000c11034124000030440d02500000c1001c094000030080f02500000c0503400400003008010390030140d0300b5000030140a02500000c0801c064000050100100100000c02004004
  | 4, 0, 1 => 0x30342a0250000a0080a41a400c1c0080d05940000c0205c094000180080d02500000c020340940002809c0106900001426004254000030202408d00000c02088094000030840d025000014200041f4000030780102500000c1d0281a4000030740a05901c0200106c1a5
  | 5, 0, 0 => 0x30143c028165000050102e004315000180ec010ac165000030143a0e416500038014080b80150000304408004125000370d808004095000350142e03416500003014080a409500033014040043150001800834004165000030cc020043150000301432034315000300142f0b80150002d01404004095000030202c0ac095
  | 5, 0, 1 => 0x50204a00409500018014081241650000301448004095000030b80d0ac315000180140811c165000031182e0041650000302045004095000050402e1101650004301408004095000031082e034165000030142c1040950000502001100095000030203f0680b50003e0143b0041650003d0200106c0b5000080080104c095
  | 5, 0, 2 => 0x30ec53004095000030082e034095000050a00800409500003014520040950000301408144095000050202e140165000030144f00416500018014080044e50004d00c110b80d50000302002034095000030440d0580b5000030cc02034095000050ec0104c0950004c014080040950001500c050204750004b020010680b5
  | 5, 0, 3 => 0x1500c0800801500003004410ac095000030143b05c09500003020011701a50000316c5a0041a5000030140803c09500003014080b009500003164080040950000302058004095000030143b03409500003014080b85750000512801158555000050b80a04c16500003014080040e5000030cc02064165000050202e004545
  | 5, 0, 4 => 0x31942e034165000050bc0106c0b5190050082e18c166000180143b004165000051882e0041650002d00c05034095000030203a18416500003070080041a50000302060004165000030142e17c1650003d0205e0041b500018014080b0095000030145d104095000051282e0b0555000050a0270041650004a1602e004555
  | 5, 0, 5 => 0x30cc1e0041650003d0202e1b81b500005020011b409500003014080b86c5000050200d04c095000051286b004555000030142e03431500005020441a816500003014081a409500003014020340950000301468004165000050202e19c165000030cc050343150001500c050ec015000050a0080a41650000319466004165
  | 5, 0, 6 => 0x4d060050204750000301475004095000030140817409500003014011d009500003014081cc0950004a0b8010ac555000030145b00409500c360080d0580b6000030142e1c83150001d0200104c1a500003020010ac09500003014081c40950000301408004065000030147000409500005010010c40b500003074080046f5
  | 5, 0, 7 => 0x30205a0fc1a500003074080341a5000030147d0b80150000301401104095000031f002004165000031606b004555000150140800413500003014081ec09500003014081e8095000790140800409500018014011e01650003e01408004095000030142e1dc165000110b80d04c16500018020010ac09500003008011d80b5
  | 5, 0, 8 => 0xc050b80d0580c6000030202e004855000180143b11c165000840140820c165000050102e0883150000301408208165000030080d2041650004b0205a0041a5000050b80d200555000030207f0041a50007e014080041b5000180140805c1650001500c050200d50001801401104095000180200211c165000050bc5e0041b5
  | 5, 0, 9 => 0x301410004095000051282e0045550000301408004095000030142e22416500003020020b0095000030cc21034165000330144a004555000030140806409500003008010241f50004d060050ec015000050bc2e1b81b5000880202e004165000030b80d21c165000030080d058095000030f4080040950000301408218095
  | 5, 0, 10 => 0x30080103409500003014010e40950000301408234095000030143b0b0095000030cc02088165000030442e0641650000323008090165000030140a158165000180ec020041650000322c0110409500003020470ac09500003014080fc095000050bc2e0341b50001801408004095000030140d0c40b5000030142e228165
  | 5, 0, 11 => 0x32580800409500003084080040950000301408254095000030140825009500003014471040950000324c08004095000030142e004925000050102e034315000910d82e03416500003014080041250000512c08004095000030149000409500003074270041a5000050b80123c1b5000051282e00431500003014080048e5
  | 5, 0, 12 => 0x30cc02034165000030ec010ac09500005010010c49b500003268080b8015000030149900409500036020011bc0b5000050b8012601650000322c08004095000030206102c975000050202c04c0950000300834004095000031602e004315000030142f004095000050203a11016500003074080a41a50001101032004165
  | 5, 0, 13 => 0x30b80a0ac1650001801408144165000050b801284315000030140811c095000030202e280165000030140827c975000030142e0e49e5000030cc0205c165000330600203416500003020010901a5000030140d0241f50001d0a0080041a50000327402034165000050b85f04c16500003020612709750000300801104095
  | 5, 0, 14 => 0xa50144a0b80150000307402034165000030cc0d0a8165000180143b03416500003074080b01a500005128011540b5000110102e0043150000309c010680b5000050b80d04c3150000301408290a35000180140811c095000030440d158165000180ec53004165000180082e03416500003020011840950000301408288095
  | 5, 0, 15 => 0x3074080042350001802002004095000032300801c095000052ac2e0041b5000032a80800409500c1c020010581a6000031942e004315000030200200409500003014a9034095000a80142e0341b50001500c050202c500003020290680b5000080042b04c095000180143b05c1650000329c110341650000301408298165
  | 5, 1, 0 => 0x28020010680b5000030cc05028165000050b8440e4975000032bc0801c16500003074081e8165000050bc011581b5000030143b0040950000502047100165000032b80800409500c1c02002004166000030200d0ac09500003014ad004555000050044104c09500003014012b009500003160011540b50000304432034165
  | 5, 1, 1 => 0x50bc2e0b01b5000030142e2cc55500018014081c4165000030140d104095000052c82e00455500003014082c4095000030142e028165000030140d0c49b50004c0140811c165000030402e184165000030140808809500003020010a8095000030202e1849e50141c020010581b6000180143b004095000030142e2c0165
  | 5, 1, 2 => 0x32e82e0281a500005020b9004165000030142e064315000b80140400416500003074011041a5000032e002004165000032dc0200409500003074081e81a50004d00c330080d50001500c080042b5000030140811cb650001801475004165000b5014040b8015000030143b004b4500005010011583150004b16c2e0041a5
  | 5, 1, 3 => 0x3014082fc095000030080d0680b5244030140d0580b6000050ec011001650001500c0500441500005020012f8095000030080102455500003014011e009500003014081b8095000050200104c0950d8080041b0680b6000030442e034315000050102e0b0315000030082e2f4165000bc0140820c095000032ec2e034165
  | 5, 1, 4 => 0x30cc0203c165000050b80130c555000030140805c095000050b8013081b50001801408034095000030202e304165000080b844184975000051282e0345550002f0b8010ac1b500c05020010300b60000301408034095000053002e0041b5000030200211c095000050103200431500003074100041650001802053004095
  | 5, 1, 5 => 0x302001320095000051282e1c855500003014c70041f5000030b801318165000030442e034165000030083c03416500003014081c8095000031942e3141650000316c010680b5000050bc2e1ec1b5000030143b11c095000c40140800425500003074080041a500c0507008034166000030cc11034165000030cc1001c165
  | 5, 1, 6 => 0x30140a0580b5000180143b0b0165000030140d1583150001506005020015000050200111009500018020470ac165000030b861028165000050b8012005550004b0202e0fc1a5000050202e110235000030142e3143150001500c050200150000332808004095000c900c1d0200150000000c02034094000040b8010ac315
  | 5, 1, 7 => 0x1801408250165000050204704c0950001801447104165000030142e034cd500003014260040950003d0bc2e0041b5000030ec0200409500003014083300950000301408004005000032e005034165000080b80132c1650000502020004095000330080d04c1650004d00c050b80a5000030200708c0b5000b500c050b80d5
  | 5, 1, 8 => 0x2d00c02004095000050bc2e0041b50000301427004095000030205311c095000030140a0680b5000050bc2e3381b5000030140d024555000330142f0041b50000304408004095
  | 6, 0, 0 => 0x30142e004d5059800134030cc050202c6000030142e0fc4105980000c050200106c09600003014990048105980000cd401408004166000030202e184cf05980000c080b80134c1660000512c5b0b801059800348050202e0041b600c050202e03416279c000b4050102e088166000030cc0814c010258001340301408004d160004d00c05020d033d800014080b80104c096
  | 6, 0, 1 => 0x32e82e0044106980000c050200f0580b600003014d80b82c15580000c050202c0580b6000030202e2542b05980000cda0140800409600003014083640d05980000cd81602e00455600003020580041602d8030d808008010580b7000030140835c2c0598000c0d2014080b8016000030202e2502b059800014083582e0041b6000032e8080b87a06980000c080b8610b0166
  | 6, 0, 2 => 0x3014c00b80105980000c051c02e3141660004d00c2e004410ad800020010acd104c166000110202e0041305980000c1d01401104166000030140833cdb05980000c011042b0580b6000050202e1100d05980000c05020ad0041660004d00c050202e03d80013403014080b82c6000030cc050200d02580013403020580b801600008004560ac1305980000c330f408004166
  | 6, 0, 3 => 0x3388020b801059800134030142e174416000050202e004e105980000c3d0202e00416600003014082702c05980000c33020e0004166000050b80d04c161558000144b0b80110416600003014080b8df05980000c05174410580b600003014080b01637980000cdd0202e004166000030140811c8105980000c052a40d15816600000014040b8010c540000c050b80d370166
  | 6, 0, 4 => 0xea014080b8e905980000c33020020b016600003230080b8e805980000c050b80130816600003014e70b80105980000c8c020071581660002d00c050341602d80000c050202e004e6600003014e50b80105980000c3301408064166000050b80d04ce40598050d8080041606c0b700003230050b83905980000c2f0b8010ac1660000338c080b80105980000c050202e034096
  | 6, 0, 5 => 0x33b8080b80105980000c050b89510416600003014080b819059800000180140811c1650004d00c050200120580000c050200101c09600003014080b8ed05980000c0502047058096000080b82c0ac1305980000cec01408004166000030cc05020010598001342d00c050b80d6000030142e2504105980000c080b8eb184976000030d8020b80d059803014020b80d18c167
  | 6, 0, 6 => 0x33060050200105980000c050b8013d0166000f33c8050202e00580000c053c40800416600003014080b8f005980000c050202e2cc16600005020b20b80105980013403014080c801600003274050200105980000c08034560ac16600003014083ac0b25d800014011584104c166000030cc050400105980000c050202e338166000030142e004ef1558360202e0041606c1a7
  | 6, 0, 7 => 0x4d00c050206b00580000cf80b801104166000030cc050203f059800134030140800409600003014081a41602d80000c05020013dc16600003014020341602d8003d84d00c0502001600003014d81ac0115580000c05020a4004096000030143b0045605980000c080342b3441660000301408004f505980000c1d0202e0041a600003044080b80d05980000c050202c0680b6
  | 6, 0, 8 => 0x3014083800102d8000b4051282e00416600003014083f45605980000c05020eb27097600003014083f00d05980000c050203a20c166000030cc8b0044105980000c050202e3ec9760004d00c050202e1a580000c053e82e0041660004d00c050082e03580000c050b80d058f960001500c330140800580000c33020470ac1660009d060050200105980000c050402e004166
  | 6, 0, 9 => 0x10600d050202e00580000c050202215816600003015040b80115580000c050202e0fc166000050102e0050305980000c332e8080041a6000030142e4080d05980000c3300801034166000030cc0500439059800134050202e034136000030cc050ec2c05980000c0502101004166000050200d04c1602d80000c080b80140016600003014083fcfe059800060050202e004166
  | 6, 0, 10 => 0x4d00c33020010ad80000c080b80d420166000d20142f0b80106d803014080b8830589e700003014700041602d80000c05021070b0166190050d8080b80d059c0000c08008012041660002d014040b80d05980000c050200104c09600003014080b8eb08d80005403014080b8016000030202e11c2b05980000c050210733c166000030082e034160698000142e0b04104c166
  | 6, 0, 11 => 0x3020010ac1602d80000c0543c2e004166000030150e0b80105980000c050205300409600003014083ac0102580000cba0202e0041a600c050202e00416031c0000c050202e434976000330144b0200105980000c050b8010e41660010c014080b80105980000c0542c2e0341660010a0202e0050905980013403014700b8016000030143b0b82c05980000c0503456104166
  | 6, 0, 12 => 0x512c080b801059800014080b91004c16600003014081741602d80000c080b80121c166000030145b0041602d80000c330144710416600003014080042302d80000c0800801058096000030cc9302001059800134030202e0042b600003014080f02c05980000c840140800416600003074050200105980000c050207b1a816600003014080044702580000cd80b8010ac556
  | 6, 0, 13 => 0xc900cba0202e0058002f0050202e45416619003014080341602dc00014080b84405897600003014081782c05980000c080042b058de6000030142e4340d15580000c050202e4501660000000c050202c02540013403014080b85d600003015130b80105980044803015110b801600c050d82e03416155c00134030145b0b8016000370d8080b80d05980000c3301408250166
  | 6, 0, 14 => 0x3014080b80147d80000d1e0202e474166000030143b0048105980000c050b84710416600003014080b90d47180000c050211b33c166000050211a0051905980000cba0202e0fc1a600003460050200105980000c330840800416600003020012702b05980045c050200104c166000030cc050209505980000cb700801158166000030202e1e86105980000c0545801104166
  | 6, 0, 15 => 0x4d00c050202e1e980048c0301408004096000030142e1e80a05980000c054882e0041660002d00c580b80105980000c2e0046110416600003014083fccf05980000c050207b0580b600003014081e81602d800134030cc05004416000bc0140820c5605980000c050202e2501660000316c2e00416069800484360202e00416600003015200200105980000c3d0bc2e004166
  | 6, 1, 0 => 0x30143b0041602580000c080b9270ac16600003014011041602d800060050200133c16600003014081b85605980000c05020010c40b6000030cc050bc0105980000d1e0082e0041660000301408498cf059800014700102e00416600005020011581305980000c050202e2541660000512c080b83f05980000c080b80149524600003014c70200102580013403014080b87b6
  | 6, 1, 1 => 0x3014082c48105980000c1d014080041a6000032dc020b80f0598002e84b0202e0041a6000032dc020b82c059800014080bc2e0041b600003020010ac1a02d80000c050bc2e33816600003021040b801069800014081282e0341660003700c050200102580000ca90b80d0ac16600000060050ec01059400134030142e00441600005020013441305980001408340cf04c166
  | 6, 1, 2 => 0x3014020b80f0598004ac030140800416600003014080b8c505980045c030140803416600003014012704105980000c05020010592a600003014011041637980000c3322c08004166000030142f0b8010598002f0050202e11016600005021290041302d80000d280f40800416600003014080c8220598000cc050202c04c166000030cc020d00105980000c8c0202e184166
  | 6, 1, 3 => 0x30cc0814c2c059800014080b80f04c166000030152e0d095059800014080b82c04c166000030142e06416155800274050211a004166000030cc3b0042b059800020580b80104c16600003014080b92d05980000c330149900416600003014110b80d05980000d2c0205800416600003014100b807059800348050200106c0b600c050d8080341602dc00014080b80130c166
  | 6, 1, 4 => 0x50b85d10413059800014081282e1c816600003014080b93205980013403014080b00b600003014990b80105980000c0841c010ac1660002d0142e004a105980000c050200d15816600003014081e81a02d8000b8011042b04c1660000000c050b80d0c540000c050202e4c4166000030202e01c1608d80000c05020011d80b6001300142e0052f05980000c3300801104166
  | 6, 1, 5 => 0x34e808004810598030143602001059397000030142e4e00d05980000c050b8191a416600003014083404705980000c050202e4dc16600005020040b8010c5800244360202e00416600003014080b93605980000c054d4080b016600003014011041a02d80000c050202e4d016600003014340053305980000c050200d344166000030ec2e0042b05980000d2801408004166
  | 6, 1, 6 => 0x32302e01c41059800014080048104c166000030cc080046105980000c05008320041660002d044040b80105980013403014080b8df6000030142e034164f58000b4050b80d04c166000030f4080041602d80000c080f0010ac16600003014084f00105980000c330140828816600003014084a40d02d80000c330140811c1660013b00c050202e00580000c7c01408004166
  | 6, 1, 7 => 0x3014080b8eb2798000cc180140811c16600003020580b80d05980000c050202e51416600144014084682c059800014080b8012001660000350c050200105980000003020010ac095000030202e0054205980000c050202e504166000030202e0882b05980000c055002e03416600003014084580105980000c050b80d4fc166000f600c050213e059800134030f4080b8016
  | 6, 1, 8 => 0x30cc050200113980000c050202e520166000030202e0046105980000c2e034410ac1660004d00c330140800580000c050402e3ac16600003014081c85605980000c050202e288166000050202e3ac1325d80000c9d01408124166000030cc053600115580000c050b85d51c16600003014080b84705980000c055182e03416600005020320041305980000c08178010ac166
  | 6, 1, 9 => 0x3014080f07a059800014020b80d04c16600018014080b84705980000c05020d7004166000050206b0041305980001408004130580960004d00c050202e06580000c0552c2e0041660000301507004410598003d8050200104c166000055282e0041305980000c050202e52416600003020530048105980000c050b80a0581a600003014080641602d80000c050202e124166
  | 6, 1, 10 => 0x32301d0200105980000c050200153816600003014100041602d80000c050f00110416600003014080e82c059800534050202e20c166000030142e0350305980000c050202e0044e60004d00c050202e0058001343306005020016000030142e0040a05980000c1d020010680b600003014d80b8011558001340327405020016000030214c0b801059800014080b86904c166
  | 6, 1, 11 => 0x5020011105605980000003014011040950004d060050202e00580000c050b82210416600033020010ac1305980000c050202e08831600003020580b87205980000c054d40203416600018014080041602d80000c0502001058de600003014080348105980000c050205a0b016600003014080b95105980013403014100b801600003014080b95005980000c050b94f104166
  | 6, 1, 12 => 0x3015550b80d05980000c3302002004166000030cc052a40d05980000c080b8015501660004d00c050202e0fd80000c080042b059536000030202e1e80705980000c2e004610e41660000301408548010598002f0080b8830ac166000034e8050202c05980000c050203f0580b60004d00c050210100580000c0502032034166000051c02e0041305980000c0517801104166
  | 6, 1, 13 => 0x32e8080041a02d800134030152e0d001600003014d80b8010c580000c080b86e0ac166000050200104d5905980000c05004390580b600003014081ac0d05980000c055602e03416600003014080341602580000c0502001158096000080b8010ac130598003d8030140803416600003014080f00102d80000c050bc2e0041b600003014080b95725d8000dc080b801558166
  | 6, 1, 14 => 0x3014080041a02d80000c055682e0b016600003014a90b80d0598000cc1802002004166000030cc8c0200705980000c05020010241f6000050202e1741305980000c080b83f0581a600003014080b92705980000c332a808004166000d2014081780106d8000145b0b80104c166000032740800801059800134030142e00439619003014020b80d059c000f4080b8010581b6
  | 6, 1, 15 => 0x3301401104130598001340512c080b801600003014080056020580000c05004392701660000512c080041602d80000d35020010ac166000050202e1102c05980057c050202e00416600003014080355e0598001340307405020016000030cc050202c02580000c050202e574166000050202e110cf05980013403020010ac0b6000030155c0b80d05980000c050215b004166
  | 6, 2, 0 => 0x4d00d180140800580000c330143b00416600003014080b96105980000c050202e0b009600003074080041606980000c051c066004166000bc0142e20c4105980000c110200115816600003014020b8010c5800014080b87b04c16600003014700b80d059800014080b87a04c16600018020020b80105980000c8c0202e01c166000030ccae0200105980000c330200d0ac166
  | 6, 2, 1 => 0x3015650b8010598000142e0044104c166000035902e0342b05980013403014080b8946000030142e0341658d800014080b80104c3160004d00c054800800580000c0503456058556001440211a0042b05980000c050206b1c81660004b0202e0041606980000c050102e00431600003014082501602d80000c8c0402e01c16600c050202e03416589c0032403014080040b6
  | 6, 2, 2 => 0x30145b0b80d0598000cc180143b0041660004d00c050202e255803014360200105809700003014080b96a05980000c0502001059696000030140841c0105980000c08005680ac166000030202e0056705980000c3d0205e00416600003014082541602d80000c050b86e104166000030142e0056605980000c3314c0110416600003015350d00105980000c080b80d0ac166
  | 6, 2, 3 => 0x3060050204705980000c050200103409600003015350044105980000c050202e3f41660000307408008010598000b405010011581660001500c050200105980000c080b0560ac166000030cc050202205980000c33020010a81660004d00c050044102d80000c050b8015b13d600018014080ec010598001340502001158136000030143b0b80105980000c050b8015ac166
  | 6, 2, 4 => 0x329c1102001059800134030142f0b8016000030203a0042b05980000c330140d104166000030140800481025800060050ec2e004166000030142f0041602d80000c080b02b344166000d2014080b86e06d800510180140800416600003014080b96e25d80000c110202e0b0166000030142e5b44105980000c050203c004166000050202e3ac4425d80000c33014082c4166
  | 6, 2, 5 => 0x30145b1680105980000c050202e0343160002d00c050b819059800000051282e0045550000301408468940598005100546801104166000050202c04c1602d80000c080b8720ac16600003014080b8b105980000c050b9721041660017100c050202e5c18004ac4d00c05020016000030205a0042b059800000030140800409500003014080b82205980000c080b8015bc1a6
  | 6, 2, 6 => 0x2d00c110b80d0598000b4050102e0b0166000055d8080b801059800000180140800409500c050202e034161bdc000dc360200115816600003014085d40105980000d3a020010ac16600003014a902001025800134050202e0b0136000035d0080b80105980000c050212900409600003014080b9730598002a0050202e0041b6000030142e0344105980000c0502001170166
  | 6, 2, 7 => 0x3044080c80105980000c110b801034166000032e8080f00106980000c0507008004166000d2014080b80d06d80000d7b0143b00416600003014080b97a0598002f0330140820c166000030f4080b86e05980000d790082e0041660003d0202e0041305980000c050b05610416600c050202e034165e1c0000c050202e5dc166000032dc33008010598001340301408034566
  | 6, 2, 8 => 0x3014085041602d80000c33014011e0166000f613403014084f980000c33014081b8166000030145a004410598000202e004440ac16600033014080041305980000c33020010ac09600003014080b93e05980000c050b8015f8166000030202e0057d05980000cb70082e004166000030143a0044105980000c050082e0641660004d00c330140811d80000c080b8075f0166
  | 6, 2, 9 => 0x30082e0058105980013403014080b8476000034e80500441059800274050200104c166000030152c020010598000140812801158166000032a8080b80705980000c05020470580b600003014080b9800598000cc05020012f8166000030cc020041615580000c050217f004166000bc014080b88305980000c050b872104166000050202e064130598000dc360202e0b0166
  | 6, 2, 10 => 0x50202e004be05980000c0502034004096000f6134050200104d80000c050200161c0b6000050202e0058606d80000c050b8011e016600003014080041661580000c050202e0058460002d014040c80105980000c050202e1b81660004d00c080b801185800014080b80104c166000f600c050218300580000c08004610580b60018200c050200105980000c080b8010ac096
  | 6, 2, 11 => 0x30cc080084705980000c05020010c49b600003015350200105980000c050b80162c16600003020011849c0598000cc180205300416600003014080040928d80000c056282e0041660004d00c050200102d800014080b87b11016600003014080b98905980000c3d0202e03416600003014d80045502d800014100b80104c16600003014080b9880598000142f0b8010581b6
  | 6, 2, 12 => 0x3014080b97205980000c050202e634166000030d8080041a02d80013403014080049c60000301408004830258001340301408004de600003014080b98c059800014081282e0b0166000a500c053602e00580000c0502001104096000050b8011104105980000c330140803416600008128580b801059800014080b83f04c16600003014080b96d05980000c3301401104096
  | 6, 2, 13 => 0x3014080b80d05980000cb70b8010a816600003015640b80d0598002e8080b80104c1a600033060050200d05980000c050b8011040960011700c050202c0598000142e0043904c166000030b80d0ac1615580000c9d0140803416600003014084684705980000c180143b00416600003014080b98e05980000c050200127c16600003014080040925d8000152e0d00104c166
  | 6, 2, 14 => 0x30140803c5605980000c050202c15816600018014080b80d05980000c052a40d0580b6000030205800456059800348030140800409600003014100b80d059800134080b8010ac136000050102e004160c5800230050202e110166000f61340301408035800074050200104c166000030142f17801059800020010ac130580b60004d00c330200200580000c330140805c166
  | 6, 2, 15 => 0x3004410acd105980000c110b80110416600003044080b8010c580000c7e01408004166000030cc050200158180000c050202c344166000030152e0ec0105980000c01158410ac16600003014080b99005980000cbb0202e004166000030cc050207205980013403014a90b80d6000030cc050ec4705980063c03014080b8eb600003014080b8170598000b4040b8010ac166
  | 6, 3, 0 => 0x3014080b87205980000c050ec2e11c166000030152e0d00d05980000c080b8016501660004d00c8c0202e01d800000030cc0203416500003014080059305980000c05021290b00b6000bc00c050200102580000c3302001320166000030140841c4705980000c0517456104166000030145b0b99205980000c050202e644166000032300801c1602d800014080b89404c166
  | 6, 3, 1 => 0x3014080b99605980000c1d0140803416600003020580b82c05980000c080342b0580b60002d00c050345605980001401104130580b600003014080b99505980000c050202e0056060004d00c330143b00580000cba0202e0341a6000050204a1ac01059800014080b89504c166000030142e0e40d05980000c020b801058766000030ccca02001059800430050202e034166
  | 6, 3, 2 => 0x3014081683f05980000c050b8016681660003301408004440598000b4050102e0043160000512c080b80d05980000c050b999104166000030b82c1042b059800134030140841c016000030143b0041602d80000c05020010ac096000030141e0b80105980000d980202e0041660004d00c080b80d0ad80000c050202e0059760004d0142e0044104d80000d640b801320166
  | 6, 3, 3 => 0x1440140846894059800014701282e00416600003014080b99f059800014086782e00416600003014083400102580000c055682e00416600003014080b99d05980000c08008010680b624403014080041602dc0000c050bc2e1b816600003014080b99c05980000c05020eb158976000050bc2e00413059800000030140811c0950004d00c050ec2e00580000c0866c010ac166
  | 6, 3, 4 => 0x50204a0b80115580000c050207f00416600003014081680106980013403014080b8226000081282e0042b05980000c05020fd058de600003014080881602d800014040b80106c5560003700c1d0200105980000cba0205a0041a600003014081a456059800014080b80111016600003014020345605980000c056802e0041660004d00c050203c00580000c3301408004096
  | 6, 3, 5 => 0x180140800447059800134030142e03441600003014080c82c05980000c080042b6841660000512c081680105980000c050202e004096000030140d1041602d8030d8020b80103416700033060050200102580000c330ec02004166000030cc05020cc05980000d1e0082e034166000370d82e004410598001340301408178016000050200d1581305980000c050202c204166
  | 6, 3, 6 => 0x3014080b016025800060050202e00409600003014080b8cc05980000c050bc2e03416600003014086980105980000c3304408004166000f600c050202c05980000c050ed1a004166000330140811c13059800244030142e034166000030147000456059800694050202e004166000050202e005a4059800014080b9a3688166000050202e4d81305980045c03020010ac166
  | 6, 3, 7 => 0x32dc020041602d800014080b94504c166000030cc05020012d180000c8c0210701c16600003014100b88305980000c08004560ac166000050b8011103905980000c330140d05855600003014080b9ac0598000d8080b8016ac166000030142e005aa05980000c050206b0b0166000036a4080b80105980000c336a00502001600003014080b9a705980000c081606b004166
  | 6, 3, 8 => 0x80b801184130598001343301408004136000051282e0044105980000da8014080b801600003014081745605980013403014080b93e60002d00c050c80d05980000c080042b344166000030145b00456059800134032dc020b801600003020d033c2b05980000c110202e004166000030cc0814c4705980000c08005250ac0b6000050202e11c1305980000c080083c004166
  | 6, 3, 9 => 0x3014700b82c05980000c05020010242560002d0cc0501001059800014080b8016b416600003014083f00105980000c050202e004b4600003021290042b02d80000c050b80123c1660004d2f0050202e20d80000c330202c0ac1660002d00c330080105980000c050b80d05855600003014080e8070598000000302002004095000bc0140820c1602d80048c1801408004166
  | 6, 3, 10 => 0x35ec050200102580000c050207b15816600003014081e856059800134030cc0814c0160004d014080b80104d80000c050202e6bc16600003368050204705980000c050206e0580b60004d608030140800580000c0509c2e004166000030740502001025800014d80b80104c556000050200104c1602d80045c030140110416600003014080b9ae05980000c050b80d390166
  | 6, 3, 11 => 0x30145b0b82c05980000c0502001158316000036cc080b80105980000c080b801420166000050200104c163798006c8080b8016c4166000030142e034690598000b4050102e004166000030200101c1a02d80000c080b80f0ac16600003014080b99905980000c080b82c0ac166000a8014040b80105980000c050b83905897600003014086c00105980013403014080b86e6
  | 6, 3, 12 => 0x3014080b9ba059800014086e4016e01660000301401104d105980000c05340cf104166000030b85d1042b05980000c05021b76d81660000301408004cf0258001340301535020016000370cc36020010598002d403014080b8016000050202e0348005980000db50202e00416600003021b40b80105980000c050202e64816600005020012701305980000c0500456104166
  | 6, 3, 13 => 0x30cc050b0410598000dc9d0d80800416600033014080044005980000c050202e6fc16600003014086f80105980000c050b80d058316000030202e1840d0598000cc080080104c16600003014080046f02d80000c056f42e034166000056f0080b80105980000c050202e6ec1660004d00c330140803580000c050b8720585560000000c050ec0102540000c05020010b0096
  | 6, 3, 14 => 0x3020010ac8105980000c050b80143455600003014080b9c205980000c053602e03455600003014080341602d8000cc4301408004166000032e8050200102580000c050202e704166000370d8080b8010598000b4030b80d0ac166000d2014080045606d80000c050202e0a4166000032e0050200105980000c0570008004166000032dc050200102580000c054a4011040b6
  | 6, 3, 15 => 0x30142e0b04105980000dc60140800416600003014080b8bd059800014080b80110016600003014080b82c0c580000c1d01427004166000031602e004410598002f0030142e0e4166000050200104c1a02d80000c3302045004166000052a42e03413059800014080b801715c460004d00c050202e03580000c050203a3ac166000030140870c010598001354401408468016
  | 6, 4, 0 => 0x4d00c050202c15980000c050202e72416600003021c80042b05980000c050200d270166000030142e1740d0598000cc050204a004166000030cc051200105980010c050202e004166000030140803416379800000030142e02816500003014210b80d05980000c080b8eb0ac97600003014080b80133580000c050202e71c166000030142e03c4105980000c080c8010ac166
  | 6, 4, 1 => 0x330143b0041305980000c180140800409600064014080b883059800014080b87b20c166000030202e1a42b0598001e40502001204166000030082e0342b05980000dca014080041660004c0cc050200105980000c081ac010ac166000ca0d8080b80105980000c050200102455600003020010ac160258003d803020010ac1660008c0202e01c1305980000c051282e004556
  | 6, 4, 2 => 0x4d00c050205a005800744360202e004166000080b80d0ac13059800014081282e004166000030f4080045605980000c051202e0041660000301408005d0059800014080b86e0581b60000301401105cf05980000c05738017341660004d00c050203a00580000c0502001059396000030cc080080d059800348050202e0b01b600003014087300105980000c0502001059cb6
  | 6, 4, 3 => 0x3074050202905980000c050202e750166000030cc020b80d0598000143b0b80104c166000030202e74c2b05980000c05004412041660004c014080b80105980013403014080b872600005021070041305980000c330145200416600003014080b91005980000c33014081441660000301408005d20598000b4030142e03431600003014d80b87215580000c05020720580b6
  | 6, 4, 4 => 0x1d9014080b80105980000dd80202e004166000030142e3ac4125d80000c051c02e004556000030cc050204702580000c050c80110416600003014080b9d705980000c700b8010ac166001d600c050b80d05980000c0502032004316000030142e0040d0c580000c050200d0680b600003015d50b801059800134034e805020016000030cc05020012d980000c330ec53004166
  | 6, 4, 5 => 0x3015350ec0105980000c050044105809600003014080b8012d9800448030142e034166000f600c05004410598000202e0044418416600003015db0b80105980000c050202e768166000030142e0341b155800014080f00104c16600003014020b822059800014280202e00416600003014520b80105980000c050201915816600003014080b85105980000c054b808004096
  | 6, 4, 6 => 0x30202e1742b05980001408004440580b600003014081786e05980000c5b0b8010ac16600003014080052502d800014080b8830589e600035014080b801059800014081780104c166000030cc050ec0d05980000c050202e11c096000031c0650b80105980000c3d0202e0b0166000030142e1a441059800000050200104c095000050202e0881305980000c051ac01104166
  | 6, 4, 7 => 0x3780020b80105980000c050ec2e034166000f600c050200102d800014080b80177c166000030cc050200f05980000c33014080b0166000030140841c0d0598000600502001158166000030cc081600105980000c051c02e1ec16600003778020b80105980000c050202e7741660004d014080b8011118000142e0344104c16600003021dc004d105980000c0504001158166
  | 6, 4, 8 => 0x3274050202c05980000c080b87b0ac166000030202e1e82b05980000c080b9e50ac16600005020011109c05980000c051c02e00431600003014080fc5605980000c050202e79016600003015e30b86905980000c33004410ac16600003014080b1e2059800190050202e18c16600003015e10b80105980000c420202e004166000030cc050ec1705980000c05020010240b6
  | 6, 4, 9 => 0x360202e004161bd8002dc020b80104c166000030143b0b81705980000c080b8010ac31600003014010e45605980000c05020017a016600003014080b80f05980000c050203c03416600003014080b82c0598000cc18014080b0166000030cc051744105980000c081602e004166000030202e79de6059800014080b8013ec1b60011700c050200106980000c080b861058976
  | 6, 4, 10 => 0x30142e17441059800014085fc0104c166000d2014700b80106d80000c050205e0341660002d00c330140d059800000030140803409500003014100b82c05980000cba020011581a60000301408004240598003d84d00c050202c6000030b8011042b0598000142e0057e04c1660000329c050200105980000c050202e7ac1660001d014280200105980000dea0202e7a4166
  | 6, 4, 11 => 0x30cc05020eb25d80000c05034161540b6000d20202e0042b06d80000c050202e7bdee6000a800c050b80d0598000cc0814c0104c166000032dd350080105980013403020010acd160004d00c110202e00580000c057b42e0041660000512c080045605980000c11020010580b6000030cc08008010258007b0050202e0041660004d00c08004560ad800060050202e0b0166
  | 6, 4, 12 => 0x50202e005f005980000c050b8390b016600003014270041602d80000c054b8340b016600003020020b80102580000c050b87b104166000030142e1e8410598002f0030202e18416600003014086b81602d80000c050211a004096000030142e0e4cf05980000c05020012041660004d00c050b80d1558000b4030142e03416600c050202e0341608dc00014080b86e04c166
  | 6, 4, 13 => 0x30142e004410c580000c080b02b0580b619003014080b91d059c0000c053582e004556000037cc0502001025800015350200104c16600003014080b8eb25d800294030142e0341660000301408005f205980000003074080041a5000030cc050206905980000cba0202e0b01a6000030cc050080d05980000c050202e7c41660004d014080041302d80000c0502094158166
  | 6, 4, 14 => 0xd2014080b87b06d8000144b0202e0b016600003014a90b819059800000030442e0341650000301408004160258003d803014080041660004d0b4050102e00580000c055282e004166000330140803413059800134030202e0b02b600018014080048105980000c1d014080b01660000323005020010258000b405010010580b6000032dc020b80d05980000c0502095158166
  | 6, 4, 15 => 0x30cc0814c0d059800348050b8011041b600000054030140800540000c050bc01158166000050202e0341305980000df50202e01c1660002d00c050b87205980000c3301470004166000051282e0041615580000c050203b00409600003014360200102580000c050202e1a41660004d00c050045610580000c330143b00409600003014020b80d05980000c050b8017d0166
  | 6, 5, 0 => 0x4d00c050200d02d80000caf014080041660013000c050b80d05980000c33020010ac1660004d0dc360202e00580000d1e0202e01c166000037dc080b80106980000c050202e74c166000030cc05020710598000dc36020010580b600003014080a41602d80000c050ec2e0040960014400c050200102580000c05414080040b600003014087d8010598000600502001058096
  | 6, 5, 1 => 0x30cc051d40105980000c050202e7e016600003014080b80a05980000c3301408174166000030cc050047405980000c050203c004096000030cc050207305980000c054d408034166000030142c1041602d80000c330145b004166000030202e0642b0598002f0050203a20c166000050202c1581305980000c051c02e004166000030142e3ac3925d8000540301408004096
  | 6, 5, 2 => 0x2d00c05020010258003d84d00c080042b600c050200106c1a02dc0000c050bc2e0b0166000050205a004130598000f8330140800416600003014080b9fb05980000c080b8010ac166000050203a004130598000cc18020010ac16600003021cc0046105980000c050202e1c4166000030142e005fa059800134030142e0b041600003274080042b05980000c050202e7e4166
  | 6, 5, 3 => 0x301408005fc05980000c054d408640166000030cc050207b05980000c33014081e816600003014750b801059800510050211a034166000030402e0042b05980000c3d0b80110416600003014080b85d05980000c050b8011d0166000050202e1c81305980000c050202e1cc16600003014d8020010258001e43301408004166000030145b0b80105980000c05020010241a6
  | 6, 5, 4 => 0x18014080d00105980000c3301401104166000030cc05020010c580000c050b80d0a8166000030202e005ff0598000f8050202e0041660004d014081282e005800014080b8017f8166000050202e20dfd05980000c081942e004166000c400c0502001025800014d81282e004556000050204a0041602d800060080b8010ac1660000322c2e0053f0598004e8050200104c166
  | 6, 5, 5 => 0xc050202e20c1608dc00015f70202e0041b600117134030140800580000c0516c2e0fc16600003044080b8220598003483d0202e0041b6000030142e06441059800804050202e20c16600003014080b87b05980000c0502047158166000031602e0041615580000c050202e1e816600003014080b9e505980000c050202e800166000030202e0fc2b0598001e4050202e004166
  | 6, 5, 6 => 0x3014080ba0505980000c050200400409600033014080041302580000c050b80110416600003014080e80d05980000c050202e00431600033060050044105980000e040202e004166000050a0080041602d80000c2e004390ac166000030142e0060305980000c9d0140110416600003020011845605980000d2e0d0010ac166000058082e004e405980000c0502002004096
  | 6, 5, 7 => 0x30140881c01059800000050bc2e0041b500003780050b80d059800134030140800456600c050082e20c0d059c00818050202e00416600c36020010581a02dc004484d00c050b80d6000032e85b0b80106980000c1d020010ac16600c050200120c16025c003d84d00c0500441600003014d80045615580000c050205a034166000d20cc050200106d80000c080b80155c1a6
  | 6, 5, 8 => 0x344c2e0042b05980000d3a01408034166000180142e00441059803014080b80105978700003014080060805980012c080b8010ac166
  | 7, 0, 0 => 0x3014080b8014fc16700003014080ba090041670004d00c050202e14c0170004d00c050202e3ac017000bc014080b80120c16700005360080b80104c167000030202e0d0010ac16700003014080b8010593d7000050202e004130581a70002d014080b80104c16700003014083ac010580b70010613403014080b80170002d00c050102e004167000033c8050202e00416700000348050202e0041b600003014360202e034167
  | 7, 0, 1 => 0x3700c360202e004167000030202e004830ac167000030142e0056c1041670000013403014080b82c600037014360202e004167000030202e004410ac16700003014083ac0127016700003014080b8013ec1670000000c050202c0580b600003014080b8011b816700003015460202e0041670014400c050202e034167000030cc050202e0b0167001b200c050202e00416700003015400202e00416700003014083402e0b0167
  | 7, 0, 2 => 0x3014080b801059c4700003014080b80d0581a70002d00c050202e034167000030142e0d001104167000030cc050200103416700003014080b80140c16700005020040b80104c1670000000c3d0202e00416600003014088302e00416700003014080b80105a0b700003828050202e004167000030202e0042b05897700005020020b80104c16700003014080b85d104167000030142e004414bc167000030140841c0101c167
  | 7, 0, 3 => 0x50202e004130581b700003014083fc2e0341670000000c050202e0641660004d0dc03014080b801700003014080b8010341670003700c05020010580b700003014088342e0041670000000c33014080041660014d00c050202e004167000030153502002004167000d200c080b8010ac16700003014081142e00416700003014080b80143416700003014080b80d06416700003014d80202e034167000030cc0502001204167
  | 7, 0, 4 => 0x3014080082e034167000030142e0044105897700003014080042c158167000bc00c080b8010ac16700003015580202e0041670000000c050202e004166000030142e00483104167000000cc180140800416600003014080b801494167000030cc050200105809700003014081282e00416700003015550202e0041670000000c9d01408004166000030cc052a408004167000030cc050212900416700003014080b801204167
  | 7, 0, 5 => 0x3014080b80105a107000030140883c010580b700000060050202e004166000032e80502001158167000030155c0202e00416700003014d80202e1c816700003014080b80105809700003014080102e034167000032dc0502001158167000f600c050202e00416700003014a90202e00416700003014084a42e0041670000000c050402e004166000030160e0202e00416700003014080b801424167000003d84d00c05020016
  | 7, 0, 6 => 0xc050b8010e41660000000c054b83400416600003020d00b8010ac16700003014080b80d0581b700003478050202e00416700003014080b8017a416700003014080b8cf0b016700003014080b80105a12700003844050202e00416700003014700202e0041670000000c050202e0fc16600003014080b8011c8167000037d4050202e00416700003230050202e20c167000d200c050b80110416700003014080b801798167
  | 7, 0, 7 => 0x30140816c2e0041670000000c1d01408004166000030cc0502034004167000032e8050202e0b016700003014080b8015b01670000000c080042b0580b6000032dc050202e03c167000032dc050202e0b0167000050202e0040704c167000bc00c050b80110416700003014080b8017bc1670000000cba0202e0041a600003590080b8010ac16700003014080b801059637000030140800456058557000030cc080b8010ac167
  | 7, 0, 8 => 0xf313403014080b801700003014088502e004167000030cc050200120c16700003014080b82c0585570000000c050202e250166000030152e02001158167000030cc05020011041670004d014080b80104c167000030142e004410ac16700003016020202e004167000000144b0202e00416600003014080b80184c1670010a014080b80104c16700003014081602e00416700003014080b8014bc16700000134030202e0042b6
  | 7, 0, 9 => 0x2d00c110202e00416700003014080b80105897700000134030142e00441600003014080b80120c1670000000c05004410580b600003014080b80703416700003014080b80110416700003014080b80155816700000014080045604c16600003015f70202e00416700003854050202e0041670000000c050202e254166000030cc050b801104167000d200c3d0202e004167000030cc050200105897700003014d00b801104167
  | 7, 0, 10 => 0x30142e0040d0585570004d00cf2014080b8017000d200c050202e00416700003014080b8012841670004d00c050202e0341670004d00c050202e00456700003015e30202e004167000030152e0202e0b01670000000c050bc2e00416600003014080b8013a4167000030142e00441734167000050202e14c0104c167000050202e3ac0104c16700003015050202e004167000d200c330140800416700003014080b82c1a4167
  | 7, 0, 11 => 0x3014080b82c0580b7000030cc05020010ac167000bc00c050202e00416700003014080b801464167000030202e0042c0ac16700003014080b80d04c16700c050202e0041606c1a8000030202e004cf0ac1670000000c050200d15816600003014080b8010591c700003014080b80105a17700003014083582e004167000030140800456058de700003858050202e00416700000014080b82c04c166000bc00c3301408004167
  | 7, 0, 12 => 0x3016190202e00416700003014080b8010ac16700003016180202e00416700003014080b80118c167000032e80516c2e00416700037014080b80104c167000030cc05020d000416700003014080b80168816700003014080b80155c16700003014086e42e004167000032e8080b8010ac167000030202e0042b6c41670000000c330140811c166000032dc080b8010ac16700003014080b85303416700003014080b8eb034167
  | 7, 0, 13 => 0xc053602e0045560000000c05020010580b6000030143602001158167000030142e0042c10416700003015640202e004167000030cc050202e004167000030202e0042b058557000030142e004cf1041670004d00c050202e0040d700003014083402e0041670000000c080b80118416600000134030cc0502001600003014080040d0580b70000323005020011581670000000c050202e11c16600003021dc0b8010ac167
  | 7, 0, 14 => 0xc0502001058de600003014080b8070589770004d00c05021290b80170014400c050200115816700003014a9020010580b700005360081282e0041670021b00c050202e00416700003014084a4010580b700003868050202e00416700033060050202e004167000032e8050b80110416700003014080402e004167000032dc050b80110416700003274050202e00416700003014080b91a0b01670000013403014080b8016
  | 7, 0, 15 => 0x50202e3ac01110167000d200c050bc2e004167000000202e0042b04c16600003014080b8010e4167000030142e00441058557000030152e0203400416700003484050202e0041670000000c330200200416600003014360202e0b0167000034b8080b8010ac16700003230050202e0b01670000000c05020012701660021c00c050202e004167000f613403014080b80170003700c050202e0341670004d00c052a4080b8017
  | 7, 1, 0 => 0x3014083400133c16700003014080045687816700003074050202e004167000030202e0042b0580b7000bc00c050202e01c1670000000c05020010680b60000000c052a42e034166000035ec33014080041670014400c050202e0b016700003014080b9a300416700003874050202e00416700003014d802001158167000d200c050202e0041b70000301408004560581a70002d00c050200115816700003014080b8015b8167
  | 7, 1, 1 => 0x3014080b82c0581a70002d00c050202e0b0167000030143d0202e00416700003360081602e00416700003014084442e00416700003014080b8eb0589770000000c330143b004166000030cc05020010b01670000301408008011581670004d00c050202e0d0017000030cc050200133c167000030152e0b801104167000035ec050202e0041670004d00c050202e60c0170000000c8c0202e01c16600c050202e004070581b8
  | 7, 1, 2 => 0x301408004830580b70022000c050202e004167000030161f0202e0041670004d00c050202e00441700003014080b80103c1670000000c050ec2e00416600003014080b8010b016700003015790202e0041670000301408004410580b70000000c0502107004166000030ccba01408004167000032dc33014080041670000301408010011581670000000c080b80d0ac166000000142e0044104c16600003014d80202e0b0167
  | 7, 1, 3 => 0x301408004560581b70000000c050203c00416600003014080bc2e004167000032e8050202e00416700003016230202e0041670004d00c050202e004977000030142e004410580b700003014080b8016c4167000032dc050202e0041670009100c050202e0041670004d00c050202e00483700003014080041602c977000050202e0045604c1670022200c050202e00416700003014080b80188416700003014080b8e0004167
  | 7, 1, 4 => 0x4d34803014080b801700003014080b8016041670000000c050205e00416600003014080102e0b0167000d200c05020010580b7000bc00c050202e3ac167000030cc18014080041670000000003014080040950000000c050202e08816600003014087702e004167000030cc050200105855700003014080082e0b01670004d00c05414080b8017000030142e1740110416700003016240202e004167000030202e468010ac167
  | 7, 1, 5 => 0x3016250202e00416700003014080b8eb00497700003014080b80d47416700003014080b80139016700003014080b80105823700003060050202e004167000030d8080b8010ac16700003014086dc2e0b016700003014080b801058557000032e8050202e0fc1670000000c050b80d10416600003014080b8013bc1670002d00c05020320041670002d00c050b80103416700003230080b8010ac167000037a8050202e0b0167
  | 7, 1, 6 => 0x3014084102e004167000000cc050200104c1660000000cb70082e004166000032e8050202e0041a700003014080b8011a416700003014020b801034167000050202e00413059c47000030142e468011041670014400c080b8010ac167000030cc054b8080041670004d2f003014080b801700003014080b80d1581670000322c050b80110416700003014080b82c0581b7000bc00c05020010580b700003014d80206b004167
  | 7, 1, 7 => 0x3014088a02e00416700003014080b80105831700003015bd0202e004167000050202e004136e0167000030140889c2e00416700003230050b801104167000002f0050202e20c1660000301408004568981670004d00c050202e0042b7000030152e0202e004167000050202e0040d04c167000ba0144b0202e00416700003014080b8013a0167000030cc050202e11c16700003014080040715816700003014080042b0580b7
  | 7, 1, 8 => 0x3014d80202e00455700003360080b8010ac1670022b00c050202e004167000030202e0042b0581a70022a00c050202e0041670002d00c080b8010ac167000030cc05020010580b70004d00c05020d00b80170000000c050202e1b81660000000c330205300416600003014360b8011041670022900c050202e00416700000014080b80104c166000030144b0202e0041670000301408340010580b7000050202e004830581b7
  | 7, 1, 9 => 0x3014080b85d004167000030142e0044151c16700003014210202e00416700003014080b90d0341670000000c054d40800416600003014080b8070b0167000d2014080b8010581b70014400c050b8011041670000013403014080040b600003014080b80733c167000052a4080b80104c16700005021290b80104c167000050202e004134241670004d00c33014080b801700003014930202e0041670004d00c0502001158167
  | 7, 1, 10 => 0x6400c050202e00416700003014080b87b00416700003014080b87a0041670002d00c050202e0043170000000c050202e03416600003020040b8010ac16700003014083ac011581670004d00c050202e0b016700000510050211a00416600003014080b801058de700003014080b87a0581a700003014080b80136c16700003020020b8010ac16700003014080b80105876700003014080045604c1670000000c3301408034166
  | 7, 1, 11 => 0x5808080b80104c167000037cc33014080041670000322c050202e0041670000000c050202c158166000d200c050205e004167001d600c050202e00416700003014020b83400416700003014a90202e03416700003014084a42e034167000030cc080082e00416700003014700b8010581b7000030202e79c010ac167000030cc050211a00416700003014d80b801104167000030142e004410581a70002d00c050b801104167
  | 7, 1, 12 => 0xc050205a004166000030cc050d80800416700003014020b80110416700003014080b8530b016700003014080b8eb0b01670011200c050202e0041670000000c050203a00416600003014080b8010680b700003014080b8eb33c1670000307405020010580b7000030152e0202e254167000050202e0d00104c16700003014080b80106c557000030cc8c01408004167000030202e0042b0581b700003014080b82c04c167
  | 7, 1, 13 => 0xea00c050202e0b016700003014080ba2d0041670000000d3a0140800416600003274050d80800416700003014080b8014cc1670004d00c05021110b8017000050202e0044104c16700003014040b80110416700003230050202e0041670022c00c050202e0041670000000c050202e1c816600c050d8080b80103416800003014080b801714167000037cc050202e004167000030cc050203b00416700003478050202e034167
  | 7, 1, 14 => 0x3014080042c0580b70004d00c050202e004cf70013000c050b8011041670022f00c050202e004167000050202e0041305897700003014080ec2e0041670000301408004568b8167000f613403014080041670003700c050200115816700003014080b87b0581b700003014360202e00416700003230050402e00416700003014080b8010589e7000050202e0048304c167000030cc050ec2e0041670014400c3301408004167
  | 7, 1, 15 => 0x30202e004070ac167000d200c050202e1b81670000000c33014080040960004d00cba014080b801700003014080b80151c167000d2014080b80104c1670004d00cb7014080b801700003014080b82c059ee7000032e805020010580b700003014080b834034167000032dc05020010580b70014400c050202e00416700003014080b801184167000030142e004410581b7000030140841c2e0041670004d00c050202e0042c7
  | 7, 2, 0 => 0x3014080b8010581a70002d00c050202e0041670000301408004161540b7000bc014080b80104c167000a800c050202e00416700003014080b8830341670000000c050202e004096000032e8080b8010581a700003014080b80d1041670003700c050202e0b016700003014080b82c6d816700003014080f02e004167000030cc0536008004167000030cc05020010581a70002d00c330140800416700000014080b801110166
  | 7, 2, 1 => 0x3014080b801878167000050202e0042b04c16700003014083fc2e004167000a500c050202e004167000050202e00413688167000030cc050200200416700003014088c42e00416700005021b90b80104c16700003014080b8018c0167000030140846c2e0041670000301625020010580b70004d00c050202e00455700003014080b80106416700003014d80202e0041670004d00c080b8010ac16700003014080b80d058977
  | 7, 2, 2 => 0x5020d00b80104c167000030152e020010580b700003014080b80d0591c700003014088c82e00416700003014080082e00416700003014080b8015f01670000000c080042b3441660000000c110202e00416600003014084982e004167000030202e0042b04c167000c900c050202e004167000030142e00407104167000030cc05020040041670000000c08004560ac166000032dc080082e004167000d200c050202e034167
  | 7, 2, 3 => 0x3230050202e01c1670014400c050202e2501670004d00c050b801104167000030cc05020010581b70000001408004130580b6000032a8050202e004167000037a8050202e00416700003014080b8015bc167000bc00c050202e03416700003014080102e00416700003014080b8010fc16700033014080b80104c167000030202e14c010ac167000030202e3ac010ac1670000000c050b80d0585560004d00c054b8080b8017
  | 7, 2, 4 => 0x3014ae0202e00416700003014080b8010581b700003014080b80d0ac16700003014080b80d18c1670000336833014080041670023500c050202e0041670000301408004568d0167000000b4050102e0041660000000c080b82c0ac16600003014086dc2e0041670013000c050202e00416700003014080b80161816700003014080ba3300416700000134050202e0041360022a00c05020010580b700003014080b9e7004167
  | 7, 2, 5 => 0xdc360202e00416600003014080b8018e016700003014080b80105a377000030cc050202e034167000050d8080b91a004167000030142e14c01104167000030142e3ac0110416700003368050202e00416700003014083402e0341670003000c050202e00416700003015350202e004167000bc00c050203a0041670023600c050202e0041670004d00c050202e0040b7000030142e0044104c1670000000c0500456104166
  | 7, 2, 6 => 0x3014080b82c1581670020100c050202e004167000030202e0042b32016700003014080b80d3f816700003014080b88305897700003230050202e3ac16700003014080b8017f4167000030cc050200101c1670000000c050b82c10416600003014080b80125416700003014080b8010a81670000013403014080b80d60003700c080b8010ac167000050202e68c0104c16700003014080b8012501670000000c050200d0580b6
  | 7, 2, 7 => 0x30163a0202e00416700003016390202e00416700003014080b80161c167000050202e004cf04c1670000323005020010580b700003428050202e00416700003780050202e00416700003014080b8015c016700000014081282e00416600c05020020b80120c1680011213403014080b80170004d00c330140800416700003014080b80189816700003778050202e0041670004d00c050202e46801700003014080b80101c167
  | 7, 2, 8 => 0x3014088f02e004167000ba014080b80104c16700003014088ec2e004167000b7014080b80104c16700003014080040d1581670004d00c050d8080b8017000030cc050200104c1670017100c050202e0041670000301436020010580b70004d00c050202e0041670000045c0301408004166000050202e0042c04c16700003014d80b8010585570003700c050b801104167000032dc050082e0041670004d00c8c014080b8017
  | 7, 2, 9 => 0x3014084a4011581670000000c05020013441660000000c05020d033c166000038f4050202e00416700003014020b801058557000030cc050200111c16700003014080b80104c16700c050202e0041606c978000030d8080b8010581a70004d51003014080b801700003014080b8016ac1670000000c0502001158166000030cc0502053004167000030cc05020eb0041670014400c05020010580b7000bc00c050202e20c167
  | 7, 2, 10 => 0x3014d8020010580b70000301408004160680b70002d00c05020010580b700003014080b80d0b016700003014080b80111c167000050202e004133901670000000c05021290040b60000000c33014080b016600003014080b8eb00416700003014080b80d33c167000050202e00413058557000030cc050202e00409700003014040b80105855700003014a9020011581670010600c050202e00416700003014080b801370167
  | 7, 2, 11 => 0x3014084a42e0b01670014400c050211a0041670000000c2e004410ac1660012300c3301408004167000030163e0202e004167000030202e0042b0592470000000c050202e03c1660000000c050202e0b01660004d00c05360080b8017000032e8050202e0341670000000c081602e0041660004d00c050202e0041a70004d0b403014080b8017000030d8080082e004167000ea00c050202e004167000032dc050202e034167
  | 7, 2, 12 => 0x4d00c05020020b801700003014080b801058f9700003014080b80d058557000030202e004560ac167000050d8080b8010581b70000301408008010580b7000030142e3ac010e41670012300c050202e0041670018f00c050202e0041670003700c330140800416700003014080b801059ee70000000c050b85d10416600003015ce0b801104167000054b8080b80104c16700003014080b80105a3f700003014a90202e0b0167
  | 7, 2, 13 => 0xc050202e3ac9760000000c050203200416600003014080b9ef0b016700003014080b80105a40700003020020b8010581a7001b200c080b8010ac16700003014080b90200416700003014080b8018b81670004d00c05020040b80170003700c050202e0041670000000c050200120416600003014080b82c7a4167000032e8050205a0041670000301408010010580b7000030202e0042b344167000000b4030142e034166
  | 7, 2, 14 => 0xc050202e1a41660000000c050082e0341660004d00c050202e0041b70000301408004831581670000000c050206b00416600003014080b801320167000030152e0202e0341670000000c050200105809600003014a90b80103416700003014080041606c0b7000003d80301408004166000030140842c2e00416700003014080045610416700003014080b801454167000050202e004130580b70002d014080102e004167
  | 7, 2, 15 => 0x3014080b82c104167000030202e0040d0ac1670000000c051c02e0041660000000c33020010ac166000d200c0502001158167000030142e004414fc167001d100c050202e00416700c050d8080b801058558000030142e004410593d700003014080ba0f00416700003230080b80101c16700000014080b80d04c16600003014080b8340b0167000030142e0045610416700003328050202e004167000030140800456058977
  | 7, 3, 0 => 0x5020040b8010581b70002d00c050202e0881670024200c050202e004167000050202e005c504c16700003014080b82c3a4167000bc00c05020011581670000000c080b8010ac166000030202e005250ac16700003014080b82c05897700003014080f0010581a700003904050202e004167000050202e4680104c16700003014080b8830b016700003014080b80d0580b700003014080b80111016700003014080b88333c167
  | 7, 3, 1 => 0x30202e0042b798167000050d8080b80104c16700003014089102e00416700003014080b8010881670006400c050202e034167000d200c050202e0b016700003014080ba430041670004d00c050202e004077000032a4080b8010ac16700003021290b8010ac16700003015e30202e0b01670008c014080b80104c1670000000c050202e17416600003014087382e0041670000301408004070580b70000000c0516c2e004166
  | 7, 3, 2 => 0x3014083400115816700003014080b8018d01670017113403014080b801700144014080b80104c16700003014080042b3441670004d00c05020010580b70000000c050202e1ec1660000000c050202e1e816600003014110202e004167000030142e0040d1041670002d00c053602e004167000030202e004070581a7000f300c050202e0041670000000c33014011041660000301408004560ac1670004d00c050202e005707
  | 7, 3, 3 => 0x3014089142e00416700003014a90b80110416700000134030140800456600003015290b801104167000030202e3ac0118416700003014080b80147416700003230050202e0341670000301408004130580b700003388050202e00416700003014080b8010586f70000000c050b801104166000030cc05020011581670000000c050202e004316000bc00c050202e0b016700003014080b91a03416700003014080b801059247
  | 7, 3, 4 => 0x3014080b93800416700003014080b82c0ac1670004d00c050202e0041370002d00c050082e004167
  | 8, 0, 0 => 0x4d00c050202e00580000c05020010580b600c33014080b801059c03014083402e00416700c050202e0042b059cbc00c050202e00416734803014080b801059c03014080b80105897700c050202e00483059c03014080b80110416700c050202e0d001059c03014a90202e00416700c05021290b801059c0000c050202e00416600c050202e0040d059c0000c3301408004166
  | 8, 0, 1 => 0xc05360080b801059c03014080b8010581a70b403014080b801059d4400c050202e00416700c050d8080b801059c03230050202e00416700c050202e46801059c0000c050202e03416600c050202e0041602dc00014080b80104c16600c054b8080b801059c03014080b80105855700cba014080b801059c032dc050202e00416700c050202e0042c059c03014080b80133c167
  | 8, 0, 2 => 0xc050202e00456059c0000c050b801104166000030202e0042b05983700c050202e00416700003014080b82c059803014080b85300416700c050202e3ac01059c03014080b80104c16700003014080045605984d00c050202e00416700c050202e00407059c03014080b8010581b700c05020040b801059c03014080082e004167
  | 9, 0, 0 => 0xc050202e004166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc0006c06c00ff0300000000ff007fe07ef00000781e00ff00007fff8000000078007ecccc1b06db6d0000e0000000
  | 0, 1 => 0xc0cc1806da6d00ffe0000000c00018001a6dff000000000000f0e3800000c00018001a6d00ffe3800000f000fc781e7f
  | 0, 2 => 0x186dffffff800000ff001c7fffff00000078007e00ffff80007f00f0e38000000000007fe07ec00018781a7f
  | 0, 3 => 0xe0000000c0001878007e00ffe3ffe07e00f0e3ffe000ff000000000000ff000000003fffe7ffe5920000007ffd80
  | 0, 4 => 0xe078007ef000e0781e0000000000000000fce386c06cccff1b000000cc001806db6d00cc007ec07ef00000781e00
  | 0, 5 => 0xf000fc781e0000f0e3e71df1ff00fc7fffff3333e4f92492ff00ff801f81ffffff87ff8100cc0306c06c0000007fe000
  | 0, 6 => 0xffff007ffffe0000007fe000ff00007fff800000e0601c7100ffe3fffdff0000e0671df1ff00fc00000000ffffffffff
  | 0, 7 => 0xcccc1b06c06cf000007fff8000ff007fe00000ffe3e71df10000e0781c7f00c003671de1f000fc001a6d00ffffffff80
  | 0, 8 => 0xcc0306d96d0f0003f801fe00fc0067c07cff000006db00ff00007ffd8000cc007fe07e0fff0387e180ffffff80027f
  | 0, 9 => 0xf0fe060fc71ffffe38000000000007fffffcc00007fff80ff00007fe000ff0000781e0000c00306d961f000fc781c7f
  | 0, 10 => 0x3333e486db6dff0f1c18e20ef000fc000000ff000000007f00f000670070c000f8781e7fcccc0306db6dcc33e486db12
  | 0, 11 => 0xc00018001a7f00f0e3e71d80cfff1b87fbedff001c001f81f000fc78007e00f0e3e7007000ff037fe07e00ff0078007e
  | 0, 12 => 0x33cc1b7924ed0000e0601c7100000078007eff00187fffedc00000001a00f0ff03f81e0000ff0006c06cfff01c670270
  | 0, 13 => 0xffff00000000cccc1b06db00cc000006db00cccc1b79249200f0e3e01c7100c0030619613000e47804120000e0781c7f
  | 0, 14 => 0xf00018001a6df0fffc000000f000e0781e7f00ff0387e1800033e0f92492cccc1b001a6dff33fcf92692ff00fc781e7f
  | 0, 15 => 0xf0e3f8007e00ffe3fffd800fff03f81e7f00ffe07ffdffffcc1b06db6dccff1b06db6dff001c7fff80ffff1f87e380
  | 1, 0 => 0xffffff801f81c0cc1b001a6d00ff00001f8100cc037ffdedcc000006db0033c3071e3963ff001c000200ff0000001a00
  | 1, 1 => 0xf000fc001a0000f0e398e20ecccc1b06db6dccff1b7ffb7f0fff03ffe1fe3fffe7ffe5923ccce77ec5120000ffffe001
  | 1, 2 => 0xcccc1b00000000ff007fe07ec0c01b061b6dccc00306db6100f0007f007ef000fc07e180ff00007ffffef000fc781e7f
  | 1, 3 => 0xffe386d96dffcc1b00000000f0e3fffdf100f0e38619610000e0000000ff00ffffe07eff00fc781e7f0f00fc07e1ff
  | 1, 4 => 0xf0e3fffdff00cc0306d96d0fff03ffffffccfffb86db6d00cc03000000cccc1b06d96d0fffff87e1ff33cce486c4ec
  | 1, 5 => 0xff037ffdff00f0007fe07000ffe3f81c7fc000f8001a6dff00fc781e00ccff1b7fe07efcccff7edf7fff00fc7fff80
  | 1, 6 => 0xf0fffc7ffe7fccfffb80000000ff03fffffff0ffff800000ff0018001a6dff0000780000ffcc1f06db6dc33318813aed
  | 1, 7 => 0xcccc0306db0000ffe380007fc0ff18001a6dffcc1b7fffed0000007fe000ffffffffe07e000f1c671d8e0000e07ffdff
  | 1, 8 => 0xf0fffff81e7ff0fffc07fe01cc0018001a6dffffe3ffff8000ffff87e1ff0fff0387e1ffcc331b793b13f000fc780000
  | 1, 9 => 0xc003061961c00018001a00ffccff000000c0cc1b06db6dffff00001ffeffff007fe07eff00fffffffff000fc001e01
  | 1, 10 => 0xf3e3ff3df3fffffff81e00f000fc00006c00ffe3fff97fff00ff801b01ffffffffff800000e3801d81ccfcfbe7dffd
  | 1, 11 => 0xc0001806db6dff0f1c00000000ff007fe4fe033300812080330304182002ccfffbffffff000000671de1fffffff81e7f
  | 1, 12 => 0xf000fc793efffff0ff800000f000fc781e7f0000fc00007f00ff007fe1fef0fffc7fe07e00ffff80007f00ff00670070
  | 1, 13 => 0x7e18000ff03ffe07ecccc1b06da6d00ffe3fffc7fffffff86db6dff33e4ffff92330000792480ff33fff93f93
  | 1, 14 => 0xff0f1c18e20000f0e3ffffffff001c18e20e00ff0387e180ff00007fffff0000007fff8000fce3ffddff3333e4f924ff
  | 1, 15 => 0xc0f0fbe71ffd000000001861ffcf1f06db6d00f0e3e71dfdffffff86db00f00018781e7f00000000000000ff03ffe1fe
  | 2, 0 => 0xfce3e7ddfd00ff007fffff0000007fe07efffffff8007e00ff03800000f000fc601c7100f0e3e7dffdff00ff801f80
  | 2, 1 => 0xf000fc781e7f0000fc781e7fffffff801a6dff00187fff80f00000781e7e00ffffffe07f00ff0000007e00ff0000006c
  | 2, 2 => 0xff0f1c7fffff00ffe3e7fdf133fffff924ff3333e4f93f93ff00fc781ffff000fc7fffff000000781e7f00cc1b06c06d
  | 2, 3 => 0xffffff800000c0ff187ffa7f00000000006cc00018000000ccf0e3e7dff1000000671d80000f1c00000e00f0e3fffdff
  | 2, 4 => 0xffcc1b06dfedcc000067df80ffffff801f81ff00ff800000ffffe3fffffff000fc781a7f00ff007ffdfe00f0e3ff1fff
  | 2, 5 => 0xf000007e180f0f0ffff1fffc0cc1806c06c00ffe3ff1dff00ffe3ffffff00f0e3800000ffffffe71df100ffe3fffdf1
  | 2, 6 => 0xcccc1b001a00c0cc1b001a6d00f0e3ff1dffcccc1b07fbed0f0f0000e000c0c018061a6d3330e0f92490ffff03ffff80
  | 2, 7 => 0xff0007e00000c00306db6d0fff0380000000ffe3e71df10000007fffffffff1c7fe27e00f0e3800000fcccff06db6d
  | 2, 8 => 0xccc0306c100f0ccfc7ede7fccff1b06db7ffff0e3fffff100ffe3fffdfeff00fc001f81c0c01b001a6dfc00fc7edf7f
  | 2, 9 => 0xccfc1b87dbedff0f1c00c20cffc0037fffe100ff0067c07cf000fc781fff0000fc78007fcccc1b06db6dccff1b86db6d
  | 2, 10 => 0xffffff86c06cffffff801ffff000fc7f1fffff00ff801e010000e380000000f0e3e71df1cccc1b06c0003033e4792412
  | 2, 11 => 0xff00007fff9200f0e3801861cccc1b06dfedf0c0ff7e1f7f00f0e3e71df1f300fc793eff00f0e3800071fcccff781e7f
  | 2, 12 => 0xff00ff801fff0fff0386c10000000078187fff00fff81ffffcccff000000c0ff1800000000cc0006d86dffffff800200
  | 2, 13 => 0x1f81000000792492ccff1b07fb6dffffff87e180ffff0387e180ccc01b06db6dffff1c00000000c0e3861de1
  | 2, 14 => 0xcccc1b06db6cff00007f1f8000f0e3e7ddf100ff007f007ecccc1b06db7fcfff1b86db6dcccc1b7fffff00000006db6d
  | 2, 15 => 0xffe3e71dffc000fc001a7fff00ff87ff813300e4800480f0ffffffffffcfcc1b86dbedf0fffc781e7fff0018000000
  | 3, 0 => 0x18e20e00000000007fff001c000000ffff1b000000000000671df100f0e3fffff10f0003800180c0cc18001a6d
  | 3, 1 => 0x3333e4ffffffff33e4f92492cccc1b00006ccccc1b06db6d0fff0387ff81fc00fc781e7fc00018061b6d0033e4f92492
  | 3, 2 => 0xfffffc0000003030e4f904923f3fe4f9e49200ff0006c000ff0f1c00e200c0001800006cc0c003061b6100c00306196d
  | 3, 3 => 0x333ffcf9249eff000067df80cccc1b061b6d3f33e7f925920000e3e71d810fff0387e180cfcc1b07fbed00ff007fe070
  | 3, 4 => 0xcc001806db0000f0e3e7fdf1ff00007fff8000ffff80006dccffff86db7f00cc1b00006d00f0e3801d81f000fc781e6d
  | 3, 5 => 0x3333e4f80412ccc00306db0000ffff80007ec00000001a610000ff8000010cff0307e10000ff007fe07f0000007ffdff
  | 3, 6 => 0x33f3e7ff3df30030e0e1049000ff007fe07e00ff0078000000f0007fe07eff00ffffff81ff0000001f8000f0e3e71ff1
  | 3, 7 => 0x3300e4f9249200f3e7e71df3cccc1b7edb7fff00007edf003333e4ffe592cccc1b06db6100ffffe71dff00f0e3800071
  | 3, 8 => 0x33ffe7f9249200fce3fffdfdffffff80007f00ffff80000000f0e3ff3df3f00018001a6d3300e479249200f0e3ff1df1
  | 3, 9 => 0xf0e38701800fffe3e7fdf100f00387018000ffe3e7ddfd00fce3800000ffff1c7fe07ec0001806da6d0000e3e01df1
  | 3, 10 => 0x3333e4f92480ffccff7ffffff300fcf81effcc001b06db6dcc001b001b6dff0c1818e20cffff007fff80ff0f1c00020e
  | 3, 11 => 0xffff801fff00ffe07ffc7fffff1b06db6dfff0ffe71ff1f000fc781e71cc000006db61ff00007ffe0000ff007fe06c
  | 3, 12 => 0xffccff86dfedcc001b001b01cc001b06db0100cc1b06db6df333fcf93eff00f0e3e10490f000fc601e7df000fc7ffe7f
  | 3, 13 => 0xfffffff924923333e4800000f000fc781e7eff00007fff8133ffe4f9249233ffe4ffe4fe003300792012ff001c18e20e
  | 3, 14 => 0xffffffffe00000f0e3e71dff00ff037ff97f3fffe787e580fffffffffdffff0f1c18e00ecccf1f06db6fff000006c000
  | 3, 15 => 0xff00fff93f9300fffff924ff0033e4800012ff031c182202cccc1806db6d0fff03ffe592cccc1b06db6dcfcf1b06fb6d
  | 4, 0 => 0xfce3e71df1ff00007ffb003333e4f9201200ff007ec07e0fff0387e000f0fffff81e7fffcc1b7fff80fccc1b06db6d
  | 4, 1 => 0xccfcfb86db6df0f0e3ff1ff1c000f8601e7dccfc1b67db7d00cc00000000cc00007ffb00ffffffe71d80ff0f1c18020e
  | 4, 2 => 0xf0ff007ffe7efffffffffb7fcccc1b67dfedcccc1b061961f0f0ff800000fcffff7fff7fcc0000000000
  | 4, 3 => 0xfffffffedf7fcc0c1800c20cf000007ffe00ff00e07ffff1fffffffffffffffffffffe7ff0f0fc7f1e7ff000007f1f80
  | 4, 4 => 0xccfcfbe71df1f0001c18020ef0f0fff81e7fffffffff1ffffcfcffffdffffff0ffffffffffffff861961fffffffffff1
  | 4, 5 => 0xffffffffffed000f0018e00effffffe70070fffffc7ffffffff0007ffff0fff0e3ffff80ffff1b7ffffff000e0781e71
  | 4, 6 => 0xccfcfb800000fffcfbfffffdfffffffffffeff000018e200ffffffe01c71000000780000ffffffe7dffd00000006c000
  | 4, 7 => 0xf00000000000fccc1b7edf6dcccc1b7ffb6df00018781e6dfff0e3e71df100cc007fe06cfc00007edf00cccc0006db6c
  | 4, 8 => 0xccccfb66df7df0f0ffe71df1ff0000671d80ffcc007fffecccff007ffb7efff0e3800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x88cc102eca6cffffffd5b5dbaaff547fea7ef000807a5e24ffaa82ffffa4a055547a4a7ecccc3b2edb6dffffffd5b5db
  | 0, 1 => 0xc8cc392eda6dffffffd5b5dbc044392a5a6dffffd6d5b5da55f0ebc515d1e0557d7a5a7fffffffd5b5dbf055fd7a5e7f
  | 0, 2 => 0xc044392a5a6dffffffd5b5db0000002a4a24e0557d7a5a7f00557d00005bffffffd5b5dbaaff547fea7ee0557d7a5a7f
  | 0, 3 => 0xf055fd50145be0557d7a5a7ffffffffffffffffaebfffff5ffaa82d5b580aaff5455a05a3fbbc6d5a592ffaa82ffffa4
  | 0, 4 => 0xf055fd7a5e7ff055fd7a5e7fffaa82d5b580ddfcfbefdffdeeff7f55b15bcccc3b2edb6da8dd547eca7effaa82ffffa4
  | 0, 5 => 0xf055fd7a5e7f55f0ebe71df1ffffffffffff3333c4d124925500ab8015815faaab85b581cccc3b2edb6dffaa82ffffa4
  | 0, 6 => 0xffffd6fffffeaaaa007fea24ffffd6fffffe5050e9621c71ffffffffffff55f0ebe71df1ffffffd5b5db00557d2a4a7f
  | 0, 7 => 0xcccc3b2edb6dffaa82ffffa4aaff547fea7efffffff7bdfbf055fd7a5e7f55e0abe71de1f055fd7a5e7f00557d2a4a7f
  | 0, 8 => 0xcccc3b2edb6da55556fa4bfe88fc506fca7cffaa82ffffa4ffaa82ffffa4aaff547fea7e0faa0285a18000557d00005b
  | 0, 9 => 0x5a5ae962bc71ffffffd5b5db0000002a4a24ffaa82ffffa4ffaa82ffffa4ffaa82ffffa4ccc82b2edb65f055fd7a5e7f
  | 0, 10 => 0x3333c4fb6eb6aa0f1418e20ef055fd50145bffaa82d5b58000f040670870f055fd7a5e7fcccc3b2edb6dcc99462edb36
  | 0, 11 => 0xc0557d2a5a7f55f0ebe71df1cfee3baffbed000000000000f055fd7a5e7f55f0ebe71df1eeff7f7ffb7faaff547fea7e
  | 0, 12 => 0x3366b9d124c955f0ebe71df1aaff547fea7effeebbffffedc000002a5a24f000807a5e24aaff547fea7e00f040670870
  | 0, 13 => 0xffffd6d5b5dacccc3b2edb6dffaa82ffffa4cccc3b04914955f0ebe71df155e0abe71de13011c4500412ffffffffffff
  | 0, 14 => 0xf055fd7a5e7ffafffd55b45bf055fd7a5e7f0faa0285a1803333c4d12492cccc3b2edb6d3333c4d12492ffffffffffff
  | 0, 15 => 0xf5f5ffff5fffffffffffffff0faa02afeba4ffffffffffffffeebbffffedeeff7f7ffb7fffaa82ffffa40faa0285a180
  | 1, 0 => 0x5500ab801581cccc3b2edb6daaff5455a05affeebbffffedcc88022edb2466c32f363963000000000000ffaa82ffffa4
  | 1, 1 => 0xf055fd7a5e7f55f0ebcd57d5ffeebbffffedeeff7f7ffb7fafff56ffebfe1faa8285a5803c99c6548512aaaa297fea25
  | 1, 2 => 0xcccc3b049149ffffd6fffffec4c43b2e5b6dccc82b2edb65a0f5547f4a7ef055fd50145bffffd6fffffeffffffffffff
  | 1, 3 => 0xffffffffffffffeebbd5b5c9fffaebfffff555f0ebe71df155f0ebc515d15500abaa5fa5f055fd7a5e7f0fff7f85a1db
  | 1, 4 => 0xffffffffffffffeebbffffed0faa02afeba4ffffffffffffcccc3b049149cccc3b2edb6d0fff7f85a1db99cc90aeceec
  | 1, 5 => 0xffffffffffffaafa407fea74fffffffffffff055fd7a5e7fffffffffffffeeff7f7ffb7ffcddff7edf7fffffffffffff
  | 1, 6 => 0xfafffd7ffe7fffffffd5b5db0000002a4a24ffffffd5b5dbffeebbffffedffaa82ffffa4cccc3b2edb6dc36639ab7aed
  | 1, 7 => 0xcccc3b2edb6d00557d00005beaff7d7ffa7fffeebbffffedaaff547fea7effffffffffff55a596e71daaffffffffffff
  | 1, 8 => 0xffffffffffff5aaaa905b401cccc3b2edb6dffffffffffff00557d00005b0faa0285a18066336f513113f055fd7a5e7f
  | 1, 9 => 0x44c02b261961c044392a5a6dffffffd5b5dbcccc3b2edb6d5555d68015daffffd6fffffe5500abaa5fa55000a9001401
  | 1, 10 => 0x77f3eff73df3fffffffffffff055fd7a5e7fffffffffffff5500ab801581ffffffffffff5500ab801581ddfcfbefdffd
  | 1, 11 => 0xc044392a5a6daa0f1410a00aaaff547fea7e032200812080220304102002ffffffffffff55e0abe71de1ffffffffffff
  | 1, 12 => 0xf055fd7a5e7fffffffd5b5dbfafffd7ffe7f00557d00005baaff547fea7efafffd7ffe7f00557d00005baaff5477a87a
  | 1, 13 => 0xaaff547fea7ecccc3b2edb6dffffffffffffffffffffffffffbbc6ffffb6332280d124807733efd13593
  | 1, 14 => 0xaa0f1418e20e55f0ebef5ff5000000084204000000000000ffaa82ffffa40000002a4a24fdfdffffdfff3333c4d12492
  | 1, 15 => 0xd5f4fbef5ffd404029221861eecf3f3efb6fd5f4fbef5ffdfffffffffffff055fd7a5e7fa0555450005aafff56ffebfe
  | 2, 0 => 0xddfcfbefdffdaaff547fea7e0000002a4a24ffffffffffff000000000000f055fd721c7b55f0ebef5ff55500ab801581
  | 2, 1 => 0xf055fd7a5e7f00557d2a4a7fffffffffffffffeebbffffedf055d47a5e7eaaff7d7fea7f00555400005aaaff547fea7e
  | 2, 2 => 0xaa0f143aea2e5ffaebe7bdf13377fdd124db3333c4d12492f555fffa5ffff055fd7a5e7f0000002a4a2488cc392eca6d
  | 2, 3 => 0xffffffd5b5dbeaff7d7ffa7f8044102a4a6cc04439001049ddf8ebefdff555a082e71da000051400000a55f0ebef5ff5
  | 2, 4 => 0xddccbbaedfeddda882efdfa4ffffffd5b5db5500ab801581fffffffffffff055fd7a5e7fffffd6fffffe55f0ebef5ff5
  | 2, 5 => 0xfaa0285a180f5f5ffff5fffc8cc392eda6dfffffffffffffffffffffffff5f5ffd515dbfffffff7bdfbffffffffffff
  | 2, 6 => 0xcccc3b2edb6dc044392a5a6df5f5ffff5fffcccc3b2edb6d0a0a0000a000c0c4392e5a6d3332c0d12490ffaa82ffffa4
  | 2, 7 => 0xaaa0005a00044c02b2e5b650faa0285a18055f0ebe71df10000002a4a24aaff547fea7efffaebd5b5d1fcddff7edf7f
  | 2, 8 => 0xc8802048100f8ddfd7ede7fccdd7f2edb7ffffaebfffff5ffffffffffff5500ab801581c4c43b2e5b6dfcddff7edf7f
  | 2, 9 => 0xcdec3bafdbedaa0f1418e20effeaabffffe5aaff547fea7ef055fd7a5e7fa0557d7a4a7fecdd7f7edb7fcccc3b2edb6d
  | 2, 10 => 0xffffffffffff5555ff8015dbf5f5ffff5fff5500ab8015815500ab801581f5f5fff71dfbcccc3b2edb6d3233c4512412
  | 2, 11 => 0xffaa82ffffa455f0ebe71df1cccc3b2edb6df4d5ff7e5f7ffffaebf7bdf1f377fdfb7eff55f0ebc515d1fcddff7edf7f
  | 2, 12 => 0x5500ab8015810faa0285a180e0557d7a5a7ff555fffa5ffffcddff54955beaff7d55b05bc8cc392eda6dffffffd5b5db
  | 2, 13 => 0xceee3b2ffb6dffffffd5b5dbffaa82d5b580cccc3b2edb6daaff5455a05a55c0aba61de1
  | 2, 14 => 0xcccc3b2edb6dffaa82ffffa4ddf8ebefdff5aaff547fea7ecccc3b2edb6dcfee3baffbedcccc3b2edb6d0000002a4a24
  | 2, 15 => 0x55f5ffe71dfbc0557d2a5a7f5500ab801581110080800480ffffffffffffcdcc3baedbedfafffd7ffe7fffeebbd5b5c9
  | 3, 0 => 0x84204000000000000000000000000ffffffd5b5db00000022082055f0ebef5ff5050002800180c8cc392eda6d
  | 3, 1 => 0x3333c4fb6eb6ffbbc6d5b592cccc3b2edb6dcccc3b2edb6d0faa0285a180fcddff7edf7fc4c43b2e5b6d001144000012
  | 3, 2 => 0xffffffd5b5db3131c4d104923b3bc4d1a492aaff547fea7e0a0a0000a000c044392a5a6dc4c02b2e5b65c4c43b2e5b6d
  | 3, 3 => 0x3337d4d1249affaa82ffffa4cccc3b2edb6d3733c6d1259255a0abe71da10faa0285a180cfee3baffbedaaff547fea7e
  | 3, 4 => 0xcccc3b2edb6d55f0ebe71df1ffaa82ffffa400557d00005bccdd7f2edb7f00443900004955f0ebc515d1f055fd7a5e7f
  | 3, 5 => 0x3333c4d12492ccc82b2edb6500557d00005bc040292a5a650000290000010eaa0205a100aaff547fea7e0000002a4a24
  | 3, 6 => 0x77f3eff73df31130c0c10490aaff547fea7eaaff547fea7eaaff547fea7effaaabffffa555008280158055f0ebe71df1
  | 3, 7 => 0x11008080048055f1efe71df3ecdd7f7edb7fffaa82ffffa43333c4d12492cccc3b2edb6d55f5ffe71dfb005069000051
  | 3, 8 => 0x3333c4d12492fffefbfffffdffffffd5b5db00557d00005b55f0ebe71df1f044b97a5e6d3333c4d12492f5f0ebff5ff5
  | 3, 9 => 0x55f0ebc515d15ffaebe7bdf105a002850180ffffffffffffddfcfbc595d9aaff547fea7ec8cc392eda6d5550ebe21df1
  | 3, 10 => 0x3333c4d12492fffffffffffff155fdfa5eff44002b2a5b25c4443b2a5b6daa0e1018e20cffffd6fffffe00051400000a
  | 3, 11 => 0x557d00005bfafffd7ffe7fffffffffffff55f0ebe71df1f055fd7a5e7fccc82b2edb65ffaa82ffffa4aaff547fea7e
  | 3, 12 => 0xddccbbaedfed44002b001101cc882b2edb250044392a4a6df377fdfb7eff55f0ebc515d1f055fd7a5e7ffafffd7ffe7f
  | 3, 13 => 0xffffffd5b5db3333c4d12492f055fd7a5e7fffaa82ffffa4bbffd4d5a4dabbffd4ffeefe223344512012aa0f1418e20e
  | 3, 14 => 0xffffffffffff55f0ebe71df1eeff7f7ffb7f1faa8285a580ffffffffffffaa0f1418e20ecccd3f2edb6fffaa82ffffa4
  | 3, 15 => 0x5500ab80158100557d00005b001144000012220304102002cccc3b2edb6d0faa0285a180eeee3b7ffb6dcece3b2efb6d
  | 4, 0 => 0xddfcfbe79df9ffaa82ffffa43333c4d12492aaff547fea7e0faa0285a180f055fd7a5e7fffeebbffffedfcccbb7edf6d
  | 4, 1 => 0xddfcfbefdffdf5f0ebff5ff5d054f96a5e7dccfc7b6fdb7d88cc10048048eeaa027ffb24fffffff7bdfbaa0f1418e20e
  | 4, 2 => 0xaaaa0055a000faffd47ffe7effffffffffffddecbbefdfedcccc3b269969f5f5ffd515dbfeffff7fff7fcc8802049100
  | 4, 3 => 0xffffffffffff880c1008c20cfaaa807ffe24fffaebfffff5fffffffffffffffffffffffff0f5fd7f5e7ff5a082ff5fa4
  | 4, 4 => 0xddfcfbe79df9a0051418420ef5f5ffff5ffffffffffffffffdfdffffdffffffffffffffffffffff7bdfbffffffffffff
  | 4, 5 => 0xffffffffffffaa0f1418e20efffffff7bdfbfffffffffffffffac2fffff4fffaebfffff5fffffffffffff050e97a5e75
  | 4, 6 => 0xddfcfbc595d9fffefbfffffdffffffffffffaa0a0018e204fffffff7bdfba000007a4a24ffffffffffff8888002eca24
  | 4, 7 => 0xf00080501400fcccbb7edf6deeee3b7ffb6df044b97a5e6dfffaebf7bdf1aaee107fea6cfc88827edf24cccc122edb6c
  | 4, 8 => 0xdcdcfb6edf7df5f5fff71dfbffaa82f7bda0ffee92ffffeceeff567ffb7efffaebd5b5d1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 582 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 582 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 582 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 582 then wireAt i else 0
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
  | 6 => 93
  | 7 => 67
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xa22ed8289f7e6d499eef302f9c9231209c22522797cf2412971f92b194ab91fb935ac68092b8d4b19126aea3907d6bac8d5c9d228d5677038bcd310f8ae1527a8547c96384dd2c7a84c34312842d292e8329b9df7829dace75c4bf0270fd5bd1700bef796ee4b5b66b548a8d6b031c236806fd8b674448aa65e5625464af3cf263821c3f5e441b395abf646d57ebbde5512f706c4d2160bd4b8d275e481596cb47cb630846e9bbd64029425f3fd0355f3b4c772c39852191392d78403679d2a83200b2f43184b5be2bb3474428d656f7240df0461f376cbd1929025018ade30d14e06d2412538dc211c2e7f00ab41a4107caba3f076fd7660498196d046f3401
  | 6, 1 => 0xfd6609e7fcc32e10efe59087e9ac5f76e7e2016ce399ed5fe349209de1f5fd38df64ab5bdb2fa328da5f4a2cd7eeff90d19980becf097fc5cc1f0f06cbfa0de6cb751f13c9dcc0d1c44f0aa1c33c0a9fc2c9ee52c0527ef9be965819ba5f1fe7ba08a041b5d8fa7bb5b11fd9b18c431babad92d3
  | 7, 0 => 0xdc845a46dc54d87fdb1be6a5da1359d9d6a47ccfd2df40cfd01751cacf2ca285ce630649c892c33ec6451af4c3244c6ac194e057bd79160cb8f16927b4717468af7f719dadf18a16a830f0c19f2a89539dceacd39cac265296626dda94badd4c922f7b7b8a8e2028876be149835f59f682e9100581867e847d9312507d8f16eb7c947bb97b416ea168006464676e0a555f4485975a72fc7d54ff1c054e7d85284b3208494ab934ff426030083f8a73d53c6834f635794fd9328f65fd3168cea32d01afcd2c5e8a222788069925aae48e1de2ed221b1afe1d19619ca7152c5aa31440d944123974e009e7263904d12f0d0217986901e6be4e01c1bd2e014dfc2d
  | 7, 1 => 0xffa47019fa16b9e9ee0bfd7a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 6, 1 => 0x0
  | 6, 2 => 0x0
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 393 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 393 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1414 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1408 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1414 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312))) (range_split (range_split z6_1328 (range_split z6_1344 z6_1360)) (range_split z6_1376 (range_split z6_1392 z6_1408)))))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 836 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 836 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 46 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 46 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 10 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 10 := S_126.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 76, 77)] (by decide +kernel) (by decide +kernel) low_126

def target (x : Fin 7 → Bool) : Bool := (340282061496063543789323751235380051968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110849__k11_aux

theorem PEqualNP.Outside.V_meta_110849__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063543789323751235380051968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063543789323751235380051968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110849__k11_aux.upper, PEqualNP.Outside.V_meta_110849__k11_aux.lower⟩
