import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100430__k11_aux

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

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xffccffccc000c000ffccffccc000c000ffccffccc000c000ffccffccc000c000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffaaff00aa000000ffaaff00aa000000ffaaff00aa000000ffaaff00aa000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfaf0c000faf0c000faf0c000faf0c000faf0c000faf0c000faf0c000faf0c000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffeeffccaa000000ffeeffccaa000000ffeeffccaa000000ffeeffccaa000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffaff00faf00000fffaff00faf00000fffaff00faf00000fffaff00faf00000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffcffccf0f0c000fffcffccf0f0c000fffcffccf0f0c000fffcffccf0f0c000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffffffffffccffccc000c000ffffffffffffffffffccffccc000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffffffffaaff00aa000000ffffffffffffffffffaaff00aa000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffeffccfaf0c000fffeffccfaf0c000fffeffccfaf0c000fffeffccfaf0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffffffffffffffffaf0c000faf0c000fffffffffffffffffaf0c000faf0c000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffffffffeeffccaa000000ffffffffffffffffffeeffccaa000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffffffffffaff00faf00000fffffffffffffffffffaff00faf00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffffffffffcffccf0f0c000fffffffffffffffffffcffccf0f0c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffffffffeffccfaf0c000fffffffffffffffffffeffccfaf0c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 34), (6, 14), (6, 38), (8, 40), (10, 14), (10, 42), (12, 14), (12, 44), (32, 34), (32, 40), (36, 38), (36, 44)]
def r1sG : List Nat := [2, 6, 6, 8, 10, 10, 12, 12, 32, 32, 36, 36]
def r2sG : List Nat := [34, 14, 38, 40, 14, 42, 14, 44, 34, 40, 38, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39608390658082, 39625469862440]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f8cc6037
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfadafacd6577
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(8, 40), (9, 25), (9, 41), (17, 25), (17, 49), (24, 25), (24, 56), (32, 40), (33, 41), (33, 49), (48, 49), (48, 56)]
def r1sG : List Nat := [8, 9, 9, 17, 17, 24, 24, 32, 33, 33, 48, 48]
def r2sG : List Nat := [40, 25, 41, 25, 49, 25, 56, 40, 41, 49, 49, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36322826852648]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcb65274d
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000303000080808080808080b03030300000000c000c000c000c0202000002020000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831ef80067018
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73efd59ef63a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (6, 14), (6, 22), (7, 15), (7, 23), (9, 25), (10, 14), (11, 15), (11, 27), (12, 14), (12, 28), (13, 15), (13, 29), (16, 20), (17, 21), (17, 25), (18, 22), (19, 23), (19, 27), (24, 25), (24, 28), (26, 27), (26, 30)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 9, 10, 11, 11, 12, 12, 13, 13, 16, 17, 17, 18, 19, 19, 24, 24, 26, 26]
def r2sG : List Nat := [20, 21, 14, 22, 15, 23, 25, 14, 15, 27, 14, 28, 15, 29, 20, 21, 25, 22, 23, 27, 25, 28, 27, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [20920971890196, 12125013087246, 20938083931161]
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
  | 0, 0 => 0xffc000f03fc0003c3fce03bc0db372
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea6bf93fd4a6fdbfce17bc5db372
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 32, 34)] (by decide +kernel) (by decide +kernel) low_57

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 16, 20)] (by decide +kernel) (by decide +kernel) low_57

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 4, 20)] (by decide +kernel) (by decide +kernel) low_46

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000000000000000, 0, 64)] (by decide +kernel) (by decide +kernel) low_46

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030000000000000000, 0, 64)] (by decide +kernel) (by decide +kernel) low_57

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 20), (5, 21), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 40), (9, 25), (9, 41), (10, 14), (10, 42), (11, 15), (11, 27), (11, 43), (12, 14), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (16, 20), (17, 21), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 17, 18, 18, 19, 19, 19, 24, 24, 24, 26, 26, 26, 32, 32, 33, 33, 33, 36, 36, 36, 37, 37, 37, 48, 48, 48, 48]
def r2sG : List Nat := [34, 35, 20, 21, 14, 22, 38, 15, 23, 39, 40, 25, 41, 14, 42, 15, 27, 43, 14, 28, 44, 15, 29, 45, 20, 21, 25, 49, 22, 50, 23, 27, 51, 25, 28, 56, 27, 30, 58, 34, 40, 35, 41, 49, 38, 44, 52, 39, 45, 53, 49, 50, 52, 56]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40712214030370, 12125013087246, 20946741693972, 40729495282216, 39694306847010, 14341703341070, 20938083931161]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 26
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xacdc0163a4d87ccf33eab442
  | 6, 0 => 0xfdf4a2a0fb1f0ac0f61649e1cad7f953c808eb21c2d474bfa8fc36118c0b847c7a98c06575aa92f96da70e6560c081b758bcfd2353cecfb746511d3043cfd02240fa38423cc117773bd5fbc93bcc4b8e38f6b3ae36de1e2234bd92e32056064b1ae5543501df37c4
  | 7, 0 => 0xf61649e1ee12c54deab44034e92497e1e5f2c308d43a869fc02871debc1d1430ba47a138b749d50ab4743d2ab40748eeb158ad0fb03b1c5fa42346308f8b65ae77cbd18269904ec95d017f513ef2c9303e51fe3b3ba45360358f846f
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00fff0f0f0f0f0f0f0f000000000fffffffffffffffff0f0f0f0ffffffff00000000ff00ff00ff00ff00fafa0000fafa0000cccccccccccccccc
  | 0, 1 => 0xfafafafafafafafaaaaa0000aaaa00003333333333333333aaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0000ffff0000ffffffff0000ffff0000fafaf0f0fafaf0f0
  | 0, 2 => 0xffffff00ffffff00fff0fff0fff0fff0ffffffffccccccccffffccccffffccccffaaffaaffaaffaaffffffffaaaaaaaa55555555555555550505050505050505
  | 0, 3 => 0xffccffccffccffccfffff0f0fffff0f0ffffffffffff0000eeeeeeeeeeeeeeeeffffffffff00ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc2601d441300aa4188205
  | 6, 0, 0 => 0x488c07158690316764880c595869101cb6189e1301869331a761a5e601d866030ea61a446041922331a56489e6015869119cd61180c515803104c051880c5a9869120c06
  | 6, 0, 1 => 0x188cc6a98627980a61a4c061d86930227620d227819223022561a4408ad86911a2d64980c395869301c76
  | 7, 0, 0 => 0xd0d223018e3488d9031c03488cc6b006913cc06c0d223018e3488c061dc031180c530ee91180c71a44f3018e34d846031c03488c06354691180c71d1223018e01a446045869988c063c8691180c7
  | 7, 0, 1 => 0x1a4c061d8091180c2b0d3c1180c700d22301cc41a446031c034880c5b0f691180c7
  | 8, 0, 0 => 0x691180c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe07fc000ffc3f00000fc03fc0001fffffffffffff8000fc03fcfffe00000000000007e00fffc000000073800000000071f003e3f3
  | 0, 1 => 0xff8073bfe6ff800001ce000000fffe383ff0703038e01cee39b8af03ffffc0ff00c3ff8000fffffff001fffc0000003f001cefc03fc
  | 0, 2 => 0xf001fffffff0003f07e00fffffcffffc7c00f8fcfc007fff03e3f30e39ff3bfffe2bfff81cee39b8af1c7f8c47191d7c01fe31006401
  | 0, 3 => 0x7ff0fffff3ffc1fffff00ff3fffffff0000000e39c7fb8fefefffffe00fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7b6a05ec000dbd3f02453fca3fc0000db5db6a6f3fffed7bfef7ffffff24a249590e1257e84fffc905920df7d2424b0892f1f027e3f3
  | 0, 1 => 0x5ff8df7ffeeff860813ce410908ddb4383f60703078e13cee39b8ab03f6eb00d700c1b78000b6f6d3f921fffd2424b17f837dffdabfc
  | 0, 2 => 0xfdb5fffffff6f33f57ed7fffffcffffe7e2dfdfcfedaffff6febff9ebdff3bfffe6bfffdbeef3dfcbe1c7b0c47191d6801c820004401
  | 0, 3 => 0x29b7fff4fffff3ffe1fffff6aff3fffffffdb5f6f3e7bcffb9fefeffffffacfffed3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
  | 5 => 6
  | 6 => 44
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8b003e21793df6fa6e0f8c8c5936edeb4720414f2056064b
  | 6, 0 => 0xfd76da79fcf71076fb6d2ecfee12c54ded36436ae92497e1e6527f1ce6044e4bdb2c04c2d51a3e9fd43a869fc563420fbff74d00bebd2cbbbd15572dbcd780d0b9653685b749d50ab4743d2ab0b62913b03b1c5facd99b96aab832bfa94a1450a59a5c9e9facb88492c42ceb902d5b0c8699a60984fccbd179200ff0764d3db569904ec961d2dd3a3e51fe3b30b17a1b2fcf65772eb1aa0b27ded55721f40ce01f1e7500178028050eccb740022dc36b
  | 7, 0 => 0xfe971ab2f9554771f92dd199c708d5a6c68acfd0c43bc065c0a94172a0e187959437159c8ff96af68302b3d662a89ff74e31041e46d9577144efaef6448b58423d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc01000000280101c010000002c0100
  | 6, 0 => 0x300003000040000300000000040000000000000020000500002c01000000300003000040000400002000020000000003000030000400003000020000200003000030000100000000000000300001
  | 6, 1 => 0x50000300002000050000000003000030000000004000020000000003
  | 7, 0 => 0x40000100005000000000300004000040000300000000030000400003000050000400003000000000200003000050000200002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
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
    [(0xffffffff0000000000000000, 0, 64)] (by decide +kernel) (by decide +kernel) low_31

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 32, 34)] (by decide +kernel) (by decide +kernel) low_121

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 16, 20)] (by decide +kernel) (by decide +kernel) low_121

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000555500005555000055550000, 4, 20)] (by decide +kernel) (by decide +kernel) low_110

namespace S_127
def pairsG : List (Nat × Nat) := [(0, 64), (1, 65), (2, 34), (2, 66), (3, 35), (3, 67), (4, 20), (4, 68), (5, 21), (5, 69), (6, 14), (6, 22), (6, 38), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 40), (8, 72), (9, 25), (9, 41), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 27), (11, 43), (11, 75), (12, 14), (12, 28), (12, 44), (12, 76), (13, 15), (13, 29), (13, 45), (13, 77), (16, 20), (16, 80), (17, 21), (17, 25), (17, 49), (17, 81), (18, 22), (18, 50), (18, 82), (19, 23), (19, 27), (19, 51), (19, 83), (24, 25), (24, 28), (24, 56), (24, 88), (26, 27), (26, 30), (26, 58), (26, 90), (32, 34), (32, 40), (32, 96), (33, 35), (33, 41), (33, 49), (33, 97), (36, 38), (36, 44), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (48, 49), (48, 50), (48, 52), (48, 56), (48, 112)]
def r1sG : List Nat := [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 16, 16, 17, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 24, 24, 24, 24, 26, 26, 26, 26, 32, 32, 32, 33, 33, 33, 33, 36, 36, 36, 36, 37, 37, 37, 37, 48, 48, 48, 48, 48]
def r2sG : List Nat := [64, 65, 34, 66, 35, 67, 20, 68, 21, 69, 14, 22, 38, 70, 15, 23, 39, 71, 40, 72, 25, 41, 73, 14, 42, 74, 15, 27, 43, 75, 14, 28, 44, 76, 15, 29, 45, 77, 20, 80, 21, 25, 49, 81, 22, 50, 82, 23, 27, 51, 83, 25, 28, 56, 88, 27, 30, 58, 90, 34, 40, 96, 35, 41, 49, 97, 38, 44, 52, 100, 39, 45, 53, 101, 49, 50, 52, 56, 112]
def mpG : Nat := 0x7fffffffffffffffffff
def pool6G : List Nat := [40737883169320, 52858600366641, 20920972021268, 28669715228697, 14341703341070, 40729393899554, 12125013087246, 39608407501090, 6708924455188, 20938083931161, 18747718569492, 14324339319310, 36331448771112, 12125500609550, 36331248291368, 40763654280241, 40793818408994, 18850797653524]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 85
  | 7 => 457
  | 8 => 465
  | 9 => 44
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xab01f00e
  | 5, 0 => 0xf4e4bc73eaccdf15a64d9fcb93e6c0089225c4238132679f6e2b5ad94493b2c0
  | 6, 0 => 0xade9dee0a35a356ba14dd2479c7c5c579c4dcad59bff7acc9bdae5758cf978fa8cdb9e1984b77c9a8345e74a80c68f3d7ac7677279c83b94789afcba7548548a702545eb6df2427d6d26e284694282fa65578d28645581ee6424126761785dc75e0cd01e5d0790215c3bc2f0591270ca56b7767b55b0ef25537a9c2d5223e59251ce7e744db83ce54bb89bf04a219f004348570a3e641ee134ffc1cf314d55cc30d6b87e2d0140372c0753bf29893118229b1a6f2294470f1fdb03bf1f32f1251eb517ae1e27c23f1ce117df1ac42a5117f6bf5a1675e0111347adab12bfd48c108d5bc40df86abc0c376ed70bc1acd308ccbe4a08b93c3703eb20ac01dd4a61
  | 6, 1 => 0xff55283cfdfe1b00fa0d2da3f22e59ecee8ef2f0ea727503e704dad0de9e2b8edd70d815d5a0bb57d5826156d1f3486dcefd5ce3c405e489c2c9fbbec14e1eb0c001035dbd0edd69ba31b942b3baa1d1ae466035
  | 7, 0 => 0x1fdd55ed1e4c00cf1db724be1cdfae901cd4e2461c1b4f211c0afee41bf5e1041b11a84e1a48036e1a42a17d1a2fb73819edad7f195744361935201219011df917f82e6017dcf0d8175e0d31170a4a6016a70093168e070b166030cc165c2d7e158ea45c149dc723146ac20b13fdc17713f61b8c13a6280e13870ab2130fd46b12542bc412373fbc11c0a2fc0eb93ba60e150fb00c33e2950b9faaee0a5779500a4866b60a35e04f0a2f156709380fd408a4d8c4085d631f0854b33406d3820c06a7373d06a5887306931115067fba65060df97305a4cc0905a10989047e33be036ac18802f1115b025be685020b3b2e01c0a2e70104198300f7f1100041bcb5
  | 7, 1 => 0x40b4bc804094529b3fbe81843fbaa9753f3f760b3f0d88523ea6761b3e9706b43e5292743da1925e3d6d90453d2edc593cdba6723b9b79313b56b80b395d73d2393e2975384608913720881d364a855435b2263134ffc1cf34d5a8cb33a2557d338ca333328181fc32385ea93120926e30e893b33096061d2fce003c2f2ce4cc2ea2529b2df7d7e62d6e343a2d2fa5112cf1b2a32ccdadfc2cc663a72c6000622a9d1417298f04d928e7344628a985ec2891e9e227e6ad5c27af3d692736b7132733fa0826bde4b6268b5817267a268c259e177c254d36b024db0b6d24b2ba8124122c4323eb44e02277646121b16a5e20cc784520beddf1208e22141ffdbfd2
  | 7, 2 => 0x69cebe9e6931d89667626fc166dda01166c92d04662ec62465a1aa9e659b03856565243c64e4a61b64271bc163c66b9b62f2ad8e62af5911610e0eaf6105ed176023b7a55fce97245f6610775d378f395d0999eb5cf3b5ca5b5b2b705b5574845ae63bb057070c4f566922df55e5f96d556ef3b353ab03fa533f520a51bceae6517d032a512a4ed85052a9ec4f475a144e6690584deb8f024db0bbfa4d9eef3e4d9dd3c94cafc42b4c04f3214af7ca63496638ed487e9e8f4842a79c4841fa0347596af5474f6aeb471a17ac470492d1469f8cee4699e124463433174575c7ca44c5664a446036eb436c9d5f432281ad42f682b2425cbab8413538524128b858
  | 7, 3 => 0x9650510e95b7921b94aba7e1945846b491238f3e9110daea90faa9728ff1716e8f7af9a48f79b85a8f0e14ce8d4c72af8d391bff8d31ab898cc75b0d89d9ede9896d434e88ea6e9b88e82bac88db1f0e87ffda0c87e6404787d78fd787c77d8587c5dd09875cc5a7875bae1686db185886953e18868e90528658a74c860495ee84de186f848f919483b60a8a83b3d1098395fa1282cae6eb8248605480b062337f7740317d6c15fc7b5428607b4e07a07a7bde1f78c7fc71783dceec7679e2cb75990a0b756ef4f474ffc07c746a552e73ec8ea57318b350720bcf6a71f0a601715faa2e713c407e705a60a26f3bc62f6e3170506cb71cf26b71051d6a775071
  | 7, 4 => 0xbb5dcec1bb08f23ebaca1b44babc7905b8f1c043b7ae08a2b7a1f54db67b7475b5b984eeb55bb435b50f4362b4541452b44a1b23b35499ecb2de4f3db2050e1db1da8becb1c24a7fb1a32fb5b17be717afc067caafa095e0aeb1f0d4ae466035ac9d4b7eac52b293ac523555ac1dc4f6ab238d8aaafa63baaa9420a4a9f31830a8b6d6baa83e9595a81ac8e4a6b7216ca6b4d2a0a696b787a66ecf14a6572f44a5ecd2b1a52e01a8a3f43a8ba2d7f20ba2d4b0bba1d88848a13bc272a0fc0317a0c97d869ef5815a9e3dc2b29e176ecb9dede79d9d6834e89d1992669c33970f9a8db0ae9a6820989a383f6a9a057c57999a02cc993a6305977eb8ed9749932f
  | 7, 5 => 0xdafbac7adaf9a3fcdae8fa02da7d8061da010b13d969bdaed8465216d64aff8ed61e9a62d600bbaed51bee2fd42cda16d40d082cd31ed56bd2856dbad2270463d1b12bfdd10f2d3ad107443acfc299d9cf380029cefd5ce3ce143b7dce08cc85cdd1fc9ccd27f3c5cd1e72efcc446739cc2cda98cbe02928cbc5e90bcb9c06f9cb1388dccb03894ccaf61bb6cac3a190c9a179e3c871f6cbc861f688c844a082c76bcf4ec6d7d67cc5f8d7a5c5687563c537b917c45af3f8c403ad38c2f8a71bc21e179cc1ef4465c1894602c18604b2c1609695c0b0e801c0a0095bc07bc497c066b090c047c27ebf9a88d3bf7ad17dbf4c849dbda6d551bc8cd5b6bc0d8811
  | 7, 6 => 0xf96f133ef9573119f8d30d21f8b68fc1f8aa079bf7fd7f57f7aedcd5f5a8419df5730216f55246cef494a606f48b9148f3e928d1f383f695f2f19ae5f22a66b7f0bad013f0af8180efeb3a30efc08131efaa685cee587d50ee4b3756ed828e9eecdbbd2aec84cd3dec5b0c38ec53e40bec0c0acfebe9a055eae07d5bea216b43e9a35f3de8a59ddce87e4c4ee87bdcd7e82e1261e7c77049e702f557e7014dfae69c1567e61f7211e5eb0704e485ba91e3e840e8e3662ec1e25b2778e2465c03e243d4c0e24042b0e2269ec9e1a5e8c6e1a18727e168d7a3e0656ffee02ea024e0277a65df75648adf56673fdf2502f8de672ca2dd749ccbdc9f5b07dbe7d667
  | 7, 7 => 0xffd52eb8ff797c13fc6db308fc5978d2fc29c4fafb914d86fb480962fb0291e7f992519b
  | 8, 0 => 0x292cd5a027b71d74263c19f4254a64ef24582c842406283b22e2f89f211ed878209f67771f598dcd1ee09f861e9031351d29cf891cb620801b7a5e6c1afe2ed51ac0a6871a69146e19adf713194af0fa19056fde18d249fc168f19c11526407d14e4c638137f559c13172ba712f6841612afea601297dbf812034bf411aa665d10fb98ac100ddd37100673930fd78a7a0dcb36fc0dc84fe20d3268a60cd5cba30c96cc030c61d3620c5d09e50b0609310ab35a530a7b81a90a39349c0a332f510a1fa6d6078c2302074f5184072f7f9a068a02260681adb404c06354040b579703c5ab72039fa6b502c61e3b029f3d03012c9525011ae94c00ddf2a300274461
  | 8, 1 => 0x4c197ce34b8bd0864b7de2204aa6d8864a80849f4a3e124249e3d24e49d14abc4982a83a48c49ed048812873479eb2bf4747e7a8466ebc01465611ed462e36a145f21165454ab35b44cc331244a1f9124291700b4273a13c4210a9cf416b83fa40bb7374404bf1993f565a033d79f0be3c82caf53c5a87423c1a0eb13b772aa23b6409d33ac2405439b5888339a231d3394fb8b4393070e1392c4c5d38fa1ff638e13390379bce5137839df336b8da2f35fd66493517af45346eef69342ef2dd3415ef4932f7a62632c6f131316461b030f8a7682ee480802e4d59812d85324f2c07c3d52b7606152b1fd4852a709c152a68cb132a134ad929cf964b29bd37e2
  | 8, 2 => 0x6ccba2d86c3fb0cc6c21c35c6bdfc9916bc50eb06ba5f3e66b6945db6aad1ab569a020e9696c7d4d68d49d9f67c3833566a00faf66849277661c891c65ac0cb865a3f96a658d4dec6589e6d0657e3cb1655ad617653f8376648b31c7640b0b2163edca6b62fdb383623d59bb61c4ca0961aab76f615fcb7160de9ed75fe8db155fbbd8765f0070025ec4e5225ccd19515c09abb45abc8ed05ab1743c5a04d7e258d9d4175886daca56e8bb2355802c5954faa4b654e7127f547a381d5398c6f253203740530624a652ffcd5b52da947052d9dbb352d7e4e852c743404f47666b4f3dc68f4f23b3f54ee79c974ea4dd984d6518eb4d4d1ae64d1f0d0a4c976bcf
  | 8, 3 => 0x8b44b64e8b313f378af104c38abc432d8a59084f891d8b73890870db8836d17687d44ae68679d8ee863e8dca848e733984833e2e847427a684554d61843c1303838f11738269d1828245fc6c8166b81280f8674380761e008059a2527fd0a08c7fc58d287f07cb617ee8f9c37e5546467e29b6107e1a41d17be06ce07ba115fd7b34b1e67b0689127a7d51517a72d5957a71e2597a4a86af79eac4a479925e63796de2c777d546257703944876f5200b761042237506df3b744b2fc67433b9e773f2d57473c806ee739aba4d737e3fee7340ec507261ed7971d18b37716e180b70c409cc709f29e0709007b36ff842d26def1a866ddf9bf86dc9ac696ce1db26
  | 8, 4 => 0xabb93d63ab8343f3ab5143c1aaab0016a9dcb0daa8249728a7d6ccb2a7b45779a6132c8fa54897d8a5131d6fa3a5a005a2dc573ea1227608a0cdf1f5a0580e3aa02f27be9fdffdca9e937c8b9d7dd3be9d5b548d9d4346a79c5450049af4a6149ac5a49b9a6fb1559a24df7599eba47299e605dd99d191d89980045f98ede31198c4220c98a02c339749932f971b78fa96bfd52d95f6170295beaa369575775e9510fdda94f64d129430861d92e0a5cc928887e5925f47ca924c0e44916cbbed9132947790bdf75290bb5efa903fd50c9016997d8fb8059a8eaf71d78e9eb3de8d8d8c8c8d3fc2168d2ca4e58d217f1f8cf9d90f8bf9ac1f8bf8ef468b46ae33
  | 8, 5 => 0xd303e22ad2ef6187d0cad57ccf7e006acf3c511ccf2bfc21ce91bfbfcd27f3c5cb9ed109cb4cccc0cb078035ca30b375c88e04d1c87414b8c78ef939c77abe22c5c05a0ac5b466f5c57e8c6bc520b378c4950cafc44606acc397ce49c35c2706c31a71ffc1c7c6d9c188a4c0c01f313fbea0b357be9151c1be46a967be3cff8dbdadf2e6bcfa3e40bcb47917bca839f7bc61b383bc1bf5eebb73ec4ebb22517abaf6b536ba7e2584ba6412eaba5dd02cb917cd8fb91526ddb8acea46b89cf869b816bc4ab6b87180b6ad522db68da774b4c678f3b36f1e86b3294770b2840b19b2716118afe6373aafdf0f0dafb0ccd5aedf1bd4adb40031ac0707d9ac03c689
  | 8, 6 => 0xf65a6128f5fca222f589f083f50052a3f4abbd70f4a87c20f3f7ad9df3c280c9f2d80fa1f2d2750bf29d48ebf284aa95f1551f9cf0fa02bdf0c94cbfef8f5aa1ef56e089ee9ef714ec02065ceb9a0147eb6e52dfe9c11186e98d012ee98519f3e955a311e90c618ae815afe5e6666fb2e646e807e60659a2e5b9d19ce5b3348ae4ee52bee48b24f7e42de242e2b31bb3e2699555e1b418c1e168d7a3e1424fc0e0ad28e6df752a01df632782df333469df3041e7deea97d0ded08536dcdb46dbdb22e5a3db1f1e4fdb1011a3da3e4308d9d74a0ed980a4dad92f797bd8bf007fd8a058a1d744e4e4d70629ebd6d9413cd56e1b5dd56a2110d4faffb6d39d0fdc
  | 8, 7 => 0xff8781e4ff42f187ff26a433fe2600bafde618fefdae81a5fc959272fc566e63fbb7c077fb8c9ad2fb443382fa15893bf9305a69f88aecd1f7705476f6ba45b7f6b1a46c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7ddcd7784cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa179779a4f402a5a31aba40a11191f49222e77085e9baae7be7163e7b9511f56aa615615c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba30be63352eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccccccccccccccccc00000000ffffffff00000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0fefeccccfefeccccfefeccccfefeccccfffffffffafa0000fffffffffafa0000ff00ff00ff00ff00ff00ff00ff00ff00fefeccccf0f0c0c0fefeccccf0f0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xfffaff00fafa0000fffaff00fafa0000ffffffffff00ff00ffffffffff00ff00ffffffffffffffffff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000fafa0000fafa0000fafa0000fafa0000fafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffff0f00000f0f00000
  | 0, 2 => 0xff00ff0000000000ff00ff0000000000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ff05050f0f05050f0f05050f0f05050f0fffff0000ffff0000ffff0000ffff0000cccccccccc00cc00cccccccccc00cc00aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 0, 3 => 0xff00ff0000ff00ffff00ff0000ff00fffff0fff0f0f0f0f0fff0fff0f0f0f0f0fafaf0f0aaaa0000fafaf0f0aaaa0000fafafafa00000000fafafafa0000000000000f0f00000f0f00000f0f00000f0fffffffffccccccccffffffffccccccccffffffffffffffffcccccccc0000000055555555555555555555555555555555
  | 0, 4 => 0x333333330000000033333333aa55aa55aa55aa55aa55aa55aa55aa55aaaa0000aaaa0000aaaa0000aaaa0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ccccccccc8c8c8c8ccccccccc8c8c8c8f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffff0000ffffffffffff000033333333333333333333333333333333
  | 0, 5 => 0xf00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffafafafafafafafafafafafafafafafaf0f00000f0f00000f0f00000f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccffccccccccccffccffccccccccccfafafafafafa0000fafafafafafa0000
  | 0, 6 => 0xfffff0f0fffff0f0fffff0f0fffff0f00000000000ff00ff0000000000ff00fffffa0000fafa0000fffa0000fafa0000ccccccccc0c0c0c0ccccccccc0c0c0c0ff00ff00fa00fa00ff00ff00fa00fa000505ffff0505ffff0505ffff0505ffffaaaaaaaa55555555aaaaaaaa55555555eeeecccceaeac0c0eeeecccceaeac0c0
  | 0, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0faaaf000faaaf000faaaf000faaaf000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff0101333301013333010133330101333300000000f0f0f0f000000000f0f0f0f00000ffff0000ffff0000ffff0000ffffcccc3333cccc3333cccc3333cccc3333
  | 0, 8 => 0xfefe0000fefe0000fefe0000fefe0000000000000f0f0f0f000000000f0f0f0fff0000ffff0000ffff0000ffff0000ffffaaff00aaaa0000ffaaff00aaaa0000cccccccc33333333cccccccc33333333fafafa00fafa0000fafafa00fafa000099999999999999999999999999999999f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 9 => 0xff0000ffff000000ff0000ffffffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffffffafafafafffffffffafafafacccccccc00000000cccccccc00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffff00ffff0000ffffff00ffff0000
  | 0, 10 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffccccffff0000ffffccccffff0000
  | 0, 11 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0aaaa8888aaaa0000aaaa8888aaaa0000faaafaaafaaafaaafaaafaaafaaafaaa000f00ff000f00ff000f00ff000f00fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ccccccccffffccccccccccccffffcccc
  | 0, 12 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000aaaaffffaaaaffffaaaaffffaaaaffffbbbb3333bbbb3333bbbb3333bbbb3333ffffffffaaaaaaaaffffffffaaaaaaaaeeeecccceeeecccceeeecccceeeeccccaaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 0, 13 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafcfcccccfcfcccccfcfcccccfcfcccccfafafaf0fafafaf0fafafaf0fafafaf0fa00fa00fa00fa00fa00fa00fa00fa00ffccffccff00ff00ffccffccff00ff00f0f0f0f000000000f0f0f0f000000000ffff0505ffff0505ffff0505ffff0505000000000f0fffff000000000f0fffff
  | 0, 14 => 0x55554444555544445555444455554444a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505ee00cc00ee00cc00ee00cc00ee00cc00aaaa8888aaaa8888aaaa8888aaaa8888ccffccff00ff00ffccffccff00ff00ffffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 15 => 0xffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa001111111111111111111111111111111105050505555555550505050555555555fffafffafafafafafffafffafafafafafffffffff0f00000fffffffff0f00000aaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 1, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa00f000f000f000f000f000f000f000f0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cff00cc00ff00cc00ff00cc00ff00cc000033333300333333003333330033333355555555550055005555555555005500fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00f000f000ff00ff00f000f000
  | 1, 1 => 0x3333000033330000333300003333ccccccccccffccffccccccccccffccff0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a5555ffff5555ffff5555ffff5555fffff5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f00000f0f00000f0f00000f0f00000f0f0ff00ff00ff000000ff00ff00ff000000050505050f0f0f0f050505050f0f0f0f
  | 1, 2 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaafafaaaaafafaaaaafafaaaaafafffccccccffccccccffccccccffccccccaaaa00aaaaaa00aaaaaa00aaaaaa00aa0000fafa0000fafa0000fafa0000fafaff00ff00ff00f000ff00ff00ff00f00055550000555500005555000055550000cccc0000cccc0000cccc0000cccc0000
  | 1, 3 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeefffafffafffafffafffafffafffafffaf0ff00fff0ff00fff0ff00fff0ff00fffafaf8f8fafaf8f8fafaf8f8fafaf8f811113333111133331111333311113333ffffcc00ffffcc00ffffcc00ffffcc00ffff0000fafa0000ffff0000fafa0000ffffccccffffccccffffccccffffcccc
  | 1, 4 => 0x33003333333333003300333333333311111111555555551111111155555555555555555555000055555555555500000a0a00000a0a00000a0a00000a0a0000ffff000000000000ffff000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 1, 5 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0ff00ff00ee00ee00ff00ff00ee00ee00cfcccfcccfcccfcccfcccfcccfcccfccf0f0f0fff0f0f0fff0f0f0fff0f0f0fffffff0f0f0f0f0f0fffff0f0f0f0f0f0000033330000ffff000033330000ffffccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc
  | 1, 6 => 0xcccccccccfcfcfcfcccccccccfcfcfcf000f000f0f0f0f0f000f000f0f0f0f0faaaafafaaaaafafaaaaafafaaaaafafa00330033003300330033003300330033fafafafaaaaaaaaafafafafaaaaaaaaa33333333330033003333333333003300eaeac0c0eaeac0c0eaeac0c0eaeac0c0ffccffccffccccccffccffccffcccccc
  | 1, 7 => 0xeeeeccccaaaa0000eeeeccccaaaa0000fafafafaf0f0f0f0fafafafaf0f0f0f000000000555555550000000055555555aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 1, 8 => 0xfefefefefefefefefefefefefefefefeffffffffcc00cc00ffffffffcc00cc00aaaaaaaaaaaaffffaaaaaaaaaaaaffff05550555055505550555055505550555c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000faaaaaa00aaaa0000aaaaaa00aaaa0000fafafafafa00fa00fafafafafa00fa00
  | 1, 9 => 0xfafafafafaf0faf0fafafafafaf0faf0ff00ff00cc00cc00ff00ff00cc00cc00fffa0000fffa0000fffa0000fffa0000ffffffffaaaa0000ffffffffaaaa0000fafac8c8fafac8c8fafac8c8fafac8c81515151515151515151515151515151500550055555555550055005555555555fafafa00fafafa00fafafa00fafafa00
  | 1, 10 => 0xfafafafafafaf0f0fafafafafafaf0f0ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffaff00fffaff00fffaff00fffaff00ff00ff00ff00cc00ff00ff00ff00cc000033003300ff00ff0033003300ff00ff55555050555550505555505055555050
  | 1, 11 => 0xffffffffc0c0c0c0ffffffffc0c0c0c055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa00550055005500550055005500550055
  | 1, 12 => 0xffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eecceecceecceecceecceecceecceeccf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 1, 13 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff000044444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000
  | 1, 14 => 0xffffffffffffaaaaffffffffffffaaaaff00f000ff00f000ff00f000ff00f000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffaa00aa00ffffffffaa00aa00ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0333300003333000033330000333300000f000f000f000f000f000f000f000f00
  | 1, 15 => 0x33333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffaaff00ffaaff00ffaaff00ffaaff00ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 2, 0 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c022222222222222222222222222222222fffffffff000f000fffffffff000f000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888ffffffffffaaffaaffffffffffaaffaa0f0f00000f0f00000f0f00000f0f0000
  | 2, 1 => 0xffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffff00ffffffffffffff0055005500550055005500550055005500
  | 2, 2 => 0xfffffffffcfcfcfcfffffffffcfcfcfc5050505050505050505050505050505000000000cccccccc00000000ccccccccfaf0faf0faf0faf0faf0faf0faf0faf00f0f0f0f000000000f0f0f0f0000000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeefff0fff0ff00ff00fff0fff0ff00ff00
  | 2, 3 => 0x55555555000000005555555500000000fffffffffffff0f0fffffffffffff0f0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffffcccc0000ffffffffcccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x582410070a282c04080384d4240d0604420a0e078300e00507034140c03a82c040105001404090401c0ca030280808005
  | 6, 0, 0 => 0x282c040a100018060b01010180060905c18110800180a0b01010140060907c18070a8018161e010280e00602848041d0380180a020e0280e00601814040a038018160f010300e006058081a0a0601d816020401c2a1b60d048040c0c86181c17050300e0060584818160a8018140c038500c006
  | 6, 0, 1 => 0x70481a0c0386180a0b010200e25605808080a15801824021501c2a006058a4040a0600180a12010a00e0060582818070a00182402060642a276058481807130018040c0401c4a066058480407120018160205030460060580814220380180a0b0501c2800610814040a0380183412060642a146
  | 6, 0, 2 => 0x5808140c088018240d0601c2a366058d43c020380180a0b0102868006058300e320a00181c12068302a206058cc140c03801816020608064006090081807188018161201030600060582458070a001816121781c2a006010280e2e0300181c12068b4180760d048040c0c895816021601c26006
  | 6, 0, 3 => 0x580814071d00181c1206830221560002c04090401d41c12068300e25605808144003801816121f8f80e00602808140703001816021e81c2a0061e00818070a8018160a060802800605808140c1d801816040503028006010280e061d00183402060642a3960580818380a801816370401c2a146
  | 6, 0, 4 => 0x70481a0c03841816450601c2a006010300e32030018160a038b82800605808080a17001804091601c0c00607048880c0380180a0b010280e0060900818430a80181c0d0601c2a39605808840c03801816120103082006070481a070a8b981602038b864006058301007128518040a0601c0c006
  | 6, 0, 5 => 0xa0b0101c640060102818200300180404050300c0060580814072300186e020401c2a066
  | 7, 0, 0 => 0x2c2454010300e0070002ca602050300e00700048040c038400c0070004804520601c0c0070004804510601c0c0070002ca0020601c300070002c040c038549e0070002c244e01030400070013424020e0300e0070002c24290103030007000682402061304a0070002c0409050300e0070002c960c03854940070002c040c2481c720070002c9002038545c0070002c0447168300e007
  | 7, 0, 1 => 0x2c240c03854b60070002c045a2c854720070000016020601c640060002c240c0401c2a1470002c0e151705072007000481807128500c00700048040c2c0540c00700048040c0395c0c0070002c24021581c4a0070002c0415100b8720070002c042d0601c6400700048040c2b1540c007000001602048b00e0060002c244e0601c2800700048040c128800c0070002c2429010b418007
  | 7, 0, 2 => 0x2c2402140300e0070002c240a0601c28007000081807320e40c0070002c24020618c4a0070002c24020601c260070002c2402068300e2570004804070c0b80c00700188161201030c20070002c040c0398072007000001c12068300e1560002c245f03854bc0070002c240205030400070002c24021f0300e0070002ca0020601cba0070002c045c0601c720070003824170601c4a007
  | 7, 0, 3 => 0x48046e060540c0070002c2402368300e0070002c040a360300e0070002c240204830400070002c246b0601c4a0070000818070c0e40c0070002ca00c038542800700014046a03854720070002c182c03894280070002cd2020601c2a00700048042d038b80c00700048040c03854d0007000382417060442a0070002c242906054280070002cce02038945c0070002ccc65038545c007
  | 7, 0, 4 => 0x1e8240c0385428007001882402061e4400070002c2402039e05c0070002c24020601cee0070002c040416828180070002c2402039d8ea00705848040c309d04a0080002c2402061cc400070002c2402308945c0070002c240c3901c2a0070002ce20c3805472007000001637010200e1560002c241e0101c4a0070002c24090601c280070002c040c3781c72007000085a0c038e40c007
  | 7, 0, 5 => 0x81815100e40c0070002c240206154fa0070002c5a0a0601c2800700000160202028180060002c24021101c4a007000141612010b468007000480e15170500c0070002c24020601cf800700188240c039e4280070002c042d0503040007000480415100b80c00700068040c26054720070002c240c039cc280070002c247b010300e0070002c2433168300e007000141612011480e007
  | 7, 0, 6 => 0x2c2471420302a0070002c240206055060070002c24020681c2a2e70002c24020601d0400700049020c038540c00700000160a0601c280060002c240216830c2007000382417038545c0070002c243f4001c2a007000300e150a0e40c00700048045c0601c0c007000001602050304000600048045a2c8540c0070002c042b03854720070002c240206044300070002c247f061f840007
  | 7, 0, 7 => 0x1416021681c72007000141612011b82a0070002ccc890601c2a0070002c2402038b8ea00700048040c3781c0c0070002c240203855100070002c247f438300e0070002c243f4301c4a00700048042d03818740070019c040c038940c00700198ca0c038540c0070002c2402038550a0070002c040d0601c2a3970002c040a061580e0070002c2402060d030007000382e0c0385472007
  | 7, 0, 8 => 0x2c240c308542800700048040c03a340c0070002c3c0203854720070002c240203a305c0070002c0404050300e0070002c2402458300e0070002c240c08854280070002c040c039d4720070002c2402039905c0070002c240c0c080280070002c040c03895140070002cd60c0385472007000681602050300e0070002c0407128b8720070002c040a038545c00700048e20c380540c007
  | 7, 0, 9 => 0x2c240c03a44280070002c240c03a50280070002ca0020601c4a00700048042b038540c0070002c040c03855260070002c24920601c2a0070002cd2020601cea0070002c2429010304a0070002c240206244400070002c040c480551e0070002c2444010300e00700048040c039e00c0070002c2402062382a00700048040c308940c0070002c242d06080280070002c2471010ac2a007
  | 7, 0, 10 => 0x1602060200e2560002d3202168300e0070001424021681c0c0070002c244e0101c5c0070002c240204830c20070002c247b0f0080e0070002cd202168300e0070002d3002050300e0070002c240c03a5c280070002c24020625c400070001416124081c2a007000dc042c038540c0070002c24020601d2c0070002c2495010b4180070002c042203854720070002c240c1a05428007
  | 7, 0, 11 => 0x2c247f360300e00700048040c039900c0070002c24020601cc00070002d3c02050300e007000081807128e40c0070002c2495060542800700008140c038540c0070002c249d0601c2a0070002c24024e0300e0070002c7e86038547200700048040c039d40c0070002c240206095360070002c9c020601c720070002d34020601c4a007000480407128b80c0070003824170601c20007
  | 7, 0, 12 => 0x2c24020481c5c0070002c040a0601c0c0070002c24020601d4a0070002c2402038b9480070002c520206054720070002c042c0385436007000854602168300e007000480422038540c0070002c24025101c300070002c24020601d420070002c24020385540007000141602050300e0070002c2429010545c0070002c24020501c5c00700048040c03a300c0070002c240c03a7c28007
  | 7, 0, 13 => 0x1416120101cea00700085460c03854280070002c24022881cea0070002c240c5485550007000487e86038540c0070002c0417050300e0070002c042d0501c5c0070008546020605440007001882402039e45c0070002c2402039cc5c0070002c04090601c720070002d300c48054280070002c2402060444a0070002c2402060554e0070002c24020601d4c0070002c24071723428007
  | 7, 0, 14 => 0x2c24020604040007002bc1612010b40e0070002c240228830400070002c24ae0601c2a00700048040c0401c2a0670002c247f039f85c0070002c24020601c321870002c2402568545c0070002c24a203854280070002c24025601c2a007000080e15170e40c0070002d5612010b40e0070002c040c03855540070002c242d039d8280070001416020501c2a0070002c2402060d04a007
  | 7, 0, 15 => 0x2c24b0010302a0070002c90020601c300070002d3012012882a00700008182c038940c00700048040a0601c0c0070002c240c0395c2800700048046a038548c0070002c240c2b154280070002c7e02050300e0070002c042d0601d260070002c240c12880280070002c240c03840280070002c24520601c280070002c24020615c400070002c24510601c280070000016020501c5c006
  | 7, 1, 0 => 0x2c040c08854720070002c040c0c080720070002c240c038642a1470002c180732050720070002c240c38055680070002c24b30601c280070002c24070c0b8280070002c2402308545c0070002c24020605564007000382402068300e1570002c040c32080720070004804090601c0c0070002c9002168300e0070002c24020c0805c0070002c2402062c40e0070002c24020601cea007
  | 7, 1, 1 => 0x141612010200e1570002c900206054400070002ccc02050300e0070002c5a0c0385072007000085a0a0601c0c0070002c246e06054280070002c240c2481c280070002c240203a445c0070002c2402062dc2a0070002c2402038556c0070002c040c03ad4720070002c042d06080720070002c18070c0507200700048040c039cc0c0070002c24022d164300070002c242d038b828007
  | 7, 1, 2 => 0x141612010280e0070002ccc651101c2a0070002ccc65168300e0070002c2471061c0300070002c240203a5c5c0070002c2415100b82800700048040c03aec0c00700000040a0601c0c0060002cca0c038557400700048fe0c039f80c0070002c040c1a054720070002c900c03854280070002d301201030321570001424023501c300070002c040c03ae4720070002c04b80385472007
  | 7, 1, 3 => 0x1881602050300e0070002c2495010545c0070002c040a0601c28007000141612010240e0070002c245c0601c2800700068240206130300070002c245a2c854280070002c2402062fc0e0070002c24021681c8c0070002c181510050720070001416021601c4a0070002c240216af80e007000381602050300e0070002d3012010309200700048040c039e57a0070002c040c03af072007
  | 7, 1, 4 => 0x2c240c61854280070002c2486038558400700048042d060800c0070004818070c0500c00700014246a03854280070002ce202050300e00700048040c308540c0070002cce0206094400070002c90020601d820070002ccc6506054400070002c24021581c3000700048040c088540c0070002c24021101cf000700048040c0c0800c0070002c2402600300e0070002c24025101c4a007
  | 7, 1, 5 => 0x2c6e02050300e00700048040c1a0540c0070002c2402640300e00700048040c03a440c0070002c04c7050300e0070002c240206044200070003824170601c30007003181612388302a007000141602168280e0070002c24be03854280070002c240c3781c28007000485a0c038500c0070002c24020601d8a0070002cce0c03894280070002c24020601d880070002c24025f05440007
  | 7, 1, 6 => 0x2c240c039e0280070002c040717234720070702c2402060d02a0080002c2402068b4180770002c240c3089428007000000a0b010280e00600068240c26054280070002c240c03a34280070002c2402061e0400070002c2402048300e0070002c24020601d94007000382417168300e0070002c040a0601cea0070002c2402068300e1870002c24020601d920070000034120103032156
  | 7, 1, 7 => 0x2c243f010240e0070002c2402678300e00700038241706054400070002c2471670302a0070002c241e010b40e007000854602038545c0070002d9a02168300e007000142402168700e0070002c241e0101c300070002c242b038542800700330161201030c200700048040c03a5c0c007000481815100500c0070002c2402658300e0070002c24020601c322570002c246b0601c30007
  | 7, 1, 8 => 0x2c24021101c30007000141612010b4400070002c2402038405c0070002da602050300e0070002c24022881c5c007000001602050300e0060002c90020601c4a00700048040c260544e0070002c24d20601c2a007000492a02060540c0070002c2402062b42a0070002c240c03855a20070002c2402068302a2070002c24020601da00070002c6e2c03854280070002c24020605536007
  | 7, 1, 9 => 0x2c040c12880720070002c241e01054400070002c249e360300e0070002c040a06054400070002cfe02050300e0070002c2407128b8280070002c24d4010b40e0070002c240206080ea0070002c24330601c2a0070001416121681c280070002c24020395c5c007000482e0c038546c0070002c2402128805c007000840a12010b40e0070002c04a203854720070002c240d0601c2a147
  | 7, 1, 10 => 0x2c2402020b4180070002c240c039f9b00070002c240c0399028007000480407172340c0070002c24026b8300e00700358240c03855aa0070002c240206230400070002c180712850720070002c24020e8300e0070002c241e03854280070002c140c03854280070002c041c050300e0070002c240206190400070002c24022d1644a0070002c240c039d4280070000c1602050300e007
  | 7, 1, 11 => 0x841602050300e0070002c24020601db80070002c040c038642a3970002c240206055b60070002c242203854280070002c04b30601c720070002c04070c0b8720070001424023501c4a0070002d3012358302a0070002c240c03b69b200700260040c480540c007001341602050300e0070002c243f4301c300070002c24021581ce60070002c0407320b8720070002c240c03a3028007
  | 7, 1, 12 => 0x48042d039d80c0070002c24027101c2a0070002c24020601dc20070028c040c03855c00070002c2471061c04a0070002c042d038b8720070737c24020601c2a0080002c24020601dbc0070002c240c03b7428007
  | 8, 0, 0 => 0x48040c038542806004000161201031c6070a8020000005848040c03a5c00e000002c240c0a880280070002c240c03854aa14004000340b090085a0c038020000b090085a070a8b801000058494602168300e008000841612010300e250040001c12010300e15030020000b0900818070aa3c010000d02c24020601c300080002c2402598300e1500400024020601ce015030020000b090080e150c0b8010000584818070a8b828008
  | 8, 0, 1 => 0x3824020b8300e150040000a0b0900858070a802000123880818070a818010007302c24020601c2a0080002c2402061582a200040001612011681807128020000b09008186103854010000599c2402168300e008000381612010300e100040001612010241807128020000b09394040c03854010000580818070a8e5c80080018824020601c2a060040001602168300e151c8020000b0900818070c0800100005848040c2481c2a008
  | 8, 0, 2 => 0x2c246b010300e150040006e12010300e15030020000b0900818070aaf40100005848045f0601c2a0080006816120601c2a14004000167f010300e151c8020000b0928c18070a850010000d02c240206054400080002c24020601c2a460040001612012f818070a8020000b091fc04070a8b8010001082d30020601c2a0080002c24a3010302a20004000000b09254040c0a801c000b73848040c03854010000584818560385428008
  | 8, 0, 3 => 0x48042d0601c2a06004000000b4c00818900a801c000b74848040c03854010000900818070a8600c0080008416120101c2a2e00400016120101c2a7917002000000584804071723400e007402c24020601c2a0080002c240c0385440140040001667090300e150a0020000b4c048042d0601c0100005a602402061582a0080002c24020601c2ac200400016120117018070a8020000b33848040c0a8800100005a6024020601c30008
  | 8, 0, 4 => 0x2c045a0601c2a39004000000b090085a073b001c000505848042d0601c0100005a60240c03854280080000042a3010300e150038000a0b0900818070c0020000b0900818070c3b40100005a60240206054400080002c2495010300e1500400016ec0900818070a8020000b0900818070a89c010000900818070a819d60080002c249e010b41807004000420b010300e151c8020000b75048040c038540100005848040c3781c2a008
  | 8, 0, 5 => 0x2c9012010300e1500400016127780818070a8020000005848040c0384000e000002c2402290300e00700048040c038540cee004000000b09008a20c03801c000b09078040c038540100005848042d0601c0c0080002c24020601cb2180040001612010300e150d802000123f80818070a8180100005848040c03930300080002c2402168300e390040001612010300e18030020000b090081807128b8010000002c24025101c2a007
  | 8, 0, 6 => 0x2c2402061580e250040000a0b090300e150a0020000b33048040c039e00100005848040c0a88072008000840a12010300e1500400016120105c18070c002000f305848040c03854010000282c24020605440008003c81612010300e150040001612010302a2078802000000584818071285000e000002c24020601cae0070002c243f012180e15004000000b0900818562a801c000b0900818070abc0010000002c24020609440007
  | 8, 0, 7 => 0x2c2402638300e1500400016120101c2a25170020000b090300e150a018010000002c24020601c321570000016020601cc83900380016127a80818070a8020000505848042d03854010000002c2402598300e0070000016120101c302e0038004212010300e15030020000b090300e150a0e40100005848040c0a8800c0080002c24020601c2ae0004001e80b0900818070a8020000b090082e2d0601c0100005849a8020601c2a008
  | 8, 0, 8 => 0x1602168300e3900380016121f8085a0c038020000005848046e0605400e0005998243f0601c2a0080002c240c5481c2a14004000000b09008184903801c00120116818070a818010000584818072c854280080000016020601c303900380016121f80818070c0020000b4c048040c039cc0100005848040c03854ea008000001612010b40e2e003800340b090081807128020000b090300e4c0a850010000580818070a8e514008
  | 8, 0, 9 => 0x841666010300e1500400024020601c2a7603002000f705848040c03854010000584818070a851aa00800000161201054402e00380016020601c2a2e1c8020000b09009ec0c038540100005a602402061302a0080002c24170601c2a14004000000b2400818070a801c000b090085a0c039f8010001082c24020601cae0080002c24020b8302a200040001612010300e25100020000b090300e150a36401000058480465168300e008
  | 8, 0, 10 => 0x160c0385428390038001612010302a7e100020000b090fc18070a850010000592c24020601c2a00800000161201170180700380016123f80818073f0020000b7e048040c03854010000002c24022d1642a0070002c24fb010300e1500400016127d0081807128020000b09008ca0c0a880010000002c040c0a880720070002c243f010302a20004000161201031f2070a802000f805848040c03854010000002c24070a8b828007
  | 8, 0, 11 => 0x2c24020601c2ab40040001602061580e151c8020000b09138040c038540100005848040c4301c300080002ccc12010880e150040001666090085a0c038020000b0928c04070a8b80100005bf824020601c2a0080002c040c0385472fd00400016120601c2a7e0a0020000005849020c0385400e000599824020601c300080002c24020601c2aba0040001612011580e15170020000b0919418070a8500100005a6024020601c4a008
  | 8, 0, 12 => 0x381612010300e1800400016120101c2a2e800020001a0580818070a8e4010000282c24022d01c2a008000001612012f80e15003800000b09008186f03801c0000090085a0c0381800e0005848040c039c030008000001667010300e250038001612010302a207f8020000005998ca0c0385400e000900818070a8940c0080000024020601c3006003800340b090080e15170020000002848046a0385400e0005848be0c0385428008
  | 8, 0, 13 => 0x2c040c038544039004000c40b0900818070c002000000d048040c2605400e0005848040c0386028008000001612010300e8d0038001666090081815100020010105848040c03854010000282c24020601c4a00800048040c038545c060040001c0b090085a0c038020004d05848040c0385401000090081807480540c0080002c240c1601c2a1400400016120121c18070a8020000005848e20c3805400e000599c2402038545c008
  | 8, 0, 14 => 0x2c24020601cb225004000000b0900856070a801c000b090310c070a8500100005848040c039304a0080002c040c0385473030040000012010302a2003001c000b091c4040c03860010000900818070a9540c0080002c24020601c4a06004002040b0900818070a8020006205848042d0601c0100005848042d0601c280080002ccc120601c2a14004000000b0900818073c001c000b0900818070ab60010000002c2402061844a007
  | 8, 0, 15 => 0x2c2402064100e15004000000e0905c18070a801c001201030ac070a81801000058dc24020601c300080003816120601c2a1400400016530900818070a80200000058dc042c0385400e006302c24020601c2a0080002c240c039c02a140040001c0b090081815100020000b4c04804070a8b80100005848040c3501c300080002c2402048300e15004001980b0900818071280200000090300e150a01800e0005848e202168300e008
  | 8, 1, 0 => 0x2c042d050300e150040001612010302a20830020010505848040c03854010000702c24710601c2a0080002c24020601c2a360040001612010b418073a8020000005848040d0601c2ae00058dc2402168300e008001881612010302a20004000c40b091fc040c038020000b090098e2d0601c010000584804170601c4a0080002c24020605440140040001698010300e151c8020000505848040c1a054010000d02c2471010302a008
  | 8, 1, 1 => 0x1602050300e15003800ce12010300e15030020000005848040c039d400e008482c24020601c2a0080002c24710601c2a14004001ac0b0900818070a8020000b0900818070ac200100005848040c03b682a0080002c2402061840e25004000000b091ac18070a801c0000058480407128b800e0005848e2020605440008000000a0b090085a0700380017070900818070a8020001a0900818070a818010003102c240c0385428008
  | 8, 1, 2 => 0x2c2402360300e150040000a0b010300e151c8020000005848040c03a3000e000900818070a818740080002c2402038545c390040001637090081815100020000005848040c0399000e0005848186a0385428008001e81612010300e1500400016120133818070a802000050584804070a8b8010000002c040c038947200700048040c03854400600400016121f8081807128020000b090085a0c03860010000002c241e0101c2a007
  | 8, 1, 3 => 0x2c247f010b4180700400016120120018070a8020000b28048040c03854010004c048040c038540c0080002c040c039642a390040001612010302a18100020000b091fc040c038600100005808180726054720080002c040c0385472060040001612010300e1586002000000584804220385400e0005a602471010302a0080002e1612010300e150040001637090300e150a0020000b09428040c03854010000584804070a8b80c008
  | 8, 1, 4 => 0x1341612010b41807004000000b090fd0c070a801c000b09440040c038540100005848040c4301c4a00800000161227008180700380016020b8300e151c8020000b87848040c03854010000584a1c020601c2a0080002ccc12010300e250040001612168300e150a0020000b090085a1c0601c0100005848040c03854fa0080002c2402064340e1500400016120105c0e15170020000b090085a0c0a880010000584818070a86028008
  | 8, 1, 5 => 0x2d3412010300e15004000420b090085a0c038020000b090085a0a0601c0100005848042d0601cf20080002c240c03854284a0040001612010300e70128020000b0900818070abf4010000002c2402060200e1570002c24023281c2a2e004000000b0101c2a2e1c801c000b090fc04070a8b80100005848fe020605440008000841612010300e18004000164b090300e150a0020000b090081856039f80100000048040c038940c007
  | 8, 1, 6 => 0x1612148081815003800c40b090081807128020000e05848040c088540100005848040c0389428008070141612010300e15004800000b09008140c03801c0012010300e15034480100005c4424020601c2a0080002c24022d0300e1800400024020601c2a39030020000b091c4040c2c85401000058fc040c0385472008000381612010300e250040000a12010300e15030020000b090080e153f0b80100005848fe0c0385428008
  | 8, 1, 7 => 0x2ccc120101c2a2e0040001612010300e18840020000b0900a280c03854010001082c240c03854280080002c2402061a80e2500400016120601c2a790a00201c0b0900818072c854012000002c2402048300e007000841612010302a200040001612010302a79100020000b091c4040c03894010000594c2402168300e00800048040c039642a06004000000b2800818070a801c000b090080e151744c010000002c040c1601c4a007
  | 8, 1, 8 => 0x2c240c0385428a800400016127d00818070a8020011805848040c03854010000584804070a8b91a00800000160216828180700380016122d0300e150a00200000090080e151701800e0005998040c03854720080002c240c03854285e0040022e0b0900818070a8020000031048040c039e400e0005848040c038622c00800048040c038540d150040001637090081807128020000005848040c039cc00e00001e824020601c2a007
  | 8, 1, 9 => 0x3816020601c2a3900400016120101c2a2e780020000b090085a0c03894010000900818070a9f80c0080002c040c039c02a3900400016120122418070a802000000002c040a0601c00c0005848042d360300e00800188161201030ac07004000000b091fc18073f001c00120119418070a818010000702c2402038545c0080002c2429010300e1500400000020601c2a3903001c00121f80818070a818010000580818860385472008
  | 8, 1, 10 => 0x48040c1601c2a0600400016124080818070a802000620580818070a8e40100005848e202038545c0080002c040c0385428390040001612010300e1817002000d60584818070a850010000584a32020601c2a0080002c249e010300e1500400016120601db4150a002000af05848040c038540100005a6024022d0302a0080018816120101c2a2e00400016ab0900818070a8020000b090300e153b050010000584804070a8b828008
  | 8, 1, 11 => 0x2ccc02328300e150040001637090080e15170020000b01030d4070a8e40100005848040c0a88218008000001612010b41820003800000b090300e180a001c000b0900818070c46c010000002c2402061842a007004681612010300e150040001612010302a25100020000005848040c0885400e0005848fe020601c4a0080002ce2020601c2a3900400016370900818074b8020000005848040c0c08000e006f82c24020601c2a008
  | 8, 1, 12 => 0x2c2402062a40e150040001612010b41856038020000005848040c1a05400e000002c24020601d220070002c240c03a402a14004001980b0900818070a8020000b4c048042b0385401000058dc040c038547200800048040c4301c2a06004000161201030ac070c0020000b091c4040c38054010000584804840601c2a008000001612168300e14003800cc12010300e15030020000b0900818070ac48010000584818070a89428008
  | 8, 1, 13 => 0x282c243f0101c2a008
  | 9, 0, 0 => 0x5848040c3501c2a00805848e2020601c2a0083102c24020601c2a00805848040c03854280080702c24020601c2a00805848040c039c02a00800048040c038540c00705848040c4301c2a0080599824020601c2a00805848040c1601c2a00805848040c03854fc0080584804650601c2a0080002c040c0385472007058487e020601c2a0080002c2402038545c0070584804170601c2a008
  | 9, 0, 1 => 0x2c240c03854280070002c2402060544000705848040c03854aa00805848040c038545c00805848040c03a402a0080002c2402168300e00705848040c038544a0080002c24020601c3000705848040c03854ec00805848045a0601c2a0081082c24020601c2a00805848040c03854f200805848fe020601c2a00805848042d0601c2a00805848040c0385430008058dc24020601c2a008
  | 9, 0, 2 => 0x5848040c039642a00805848040c039302a00805848040c038540c00805848040c03854720080282c24020601c2a0080002c24020601c4a00705a6024020601c2a00805848040c03854400080599c24020601c2a0080d02c24020601c2a0080584946020601c2a00805848040c2b01c2a008
  | 10, 0, 0 => 0x2c24020601c2a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xf0fe0007f07f87800001fffffffffffffffffffc00001fe001ffe000000787ff003f83fc3cfffff00f1e000000000000001fe000fffff00000000000000000001fe0000000000000000000000
  | 0, 1 => 0xf1e0000000001ffffffe000fffff00000000000000000000000003fc0000003fc003ffc0fffff0000000000000000000001e3c00000000001fe0003c79fe001ffe000000000000000000000
  | 0, 2 => 0x1fffffe003f00fe000f0c1e1e003c79e1e39e1997ffff807ffc00003fffff807fff0e1807ff8007ff0001fffff000000000000003c000001fc0000003c3c000003c3c700000
  | 0, 3 => 0xfff800007fffe0ff0000000ff000fff001fe0003c7800000000003ffc0000000000000000007f00000007ff8007ffffffe1fc000fe0ff0f000000000000000000007c3c3ff870c3c38c3ccd
  | 0, 4 => 0xf01fff80f80787f0f0e001c3f0f1c0f3340000003c780000000007fc03ff870fc038fc30d0000000f00007807f8600000000000ff00000003fffffffffe0000000007ffff8780fffc07c03c3
  | 0, 5 => 0xf807f00fffff8000007ff00fffffff00fff000fc1ffe003c79ffe39fff9000000000000000000000000000000000007f8000ff01fffff00fff000fc00003c3f8001fc1fe1e03ffc0078f0000000000
  | 0, 6 => 0xfff80fffffff8007ff800000001fff00000ffffc0000003c780000000000000000000000003fc0000000000007ff8e00001ffffffe1c3fffffffffc1e1e3fc3861e1c61e66800000078f000003fc00
  | 0, 7 => 0x7f80ff0007fffffff800000001e3cff00000000001fc0000001ffe001ffc000000003ffffffffffffff0f001ff80f807860000000000ff000fff001fffc00001fffffffff83ffff87f03fc07c03c3
  | 0, 8 => 0xf0ffe000000000000001fffff00fff000fc1fffffc00000001ffff800000078f0000000000000000f01fff80f807860000001e3c0000000003e1e1c3fc061fe07e07883c00000003fc003c300
  | 0, 9 => 0x7fff000007ffffffffe0f0f001e3cf0f1cf0ccbffffc03c79ffe39fff900000000000000000000ffffffffff800007fffff000001fff00000000001e1e003c79e1e39e1997c0007ffffc000000000
  | 0, 10 => 0x787800f1e00000000000f0f1e1ffcf0ffcffcf80000003c0001e01e01803c3c0078f3ffc73c332ffff8ffffffff8e7ffe40f0f001e3cf0f1cf0ccbffe1ffc387fe1c7ffe6fc0007ffffc000000000
  | 0, 11 => 0xfffff00fffff8007fffe0ff000000000000fff000000003c7800000000003c3c0078f3ffc73c332fffff00fff800007fffe0ff01e1fc0fffe0ffff0000000000000001fe00000007ffffc03f83fc3c
  | 0, 12 => 0xff878ffffff878e78665f0001ffffffffff0000000003fc00000000000003fff8078f3ffffffffffffff0ff1fff80f80787ffffe01e3cf0f1cf0cc800003c3ff801fc1fe1e03c3c0078f3fffffc332
  | 0, 13 => 0x787800f1e7878e7fe6400001e1fc000fe0ff0f01fe0003c79ffe39ffe000000000003ffc70000000000ff0007ffff800000ff00000000000000003e001fffffe001c60006800007ffffffffffffff
  | 0, 14 => 0xf8000ff0e180070078180f00000000f0000f0c03e001ffc386001c600068000078000003f8000000000000f1e0078078061ffffe01fff00000ffffc00003fff81ffffffe1e0000078000003f800000
  | 0, 15 => 0x7878fff1e7fffff86640000000000f0f1c00003e1e1c3c0061e0060060fc003ff870c3c38c3ccd07ff800f1e7ff8e7ffe5ffffe0000000000000001e1e000000000000000000000078f3c3c700000
  | 1, 0 => 0x7878e000000000000000ff00000003e0003ffffe01fc0001e000007f800003f800000fffff0001fff80f80787f0f0ffe0000f0e30000000003fc001ffffe000000000000003fc0000000
  | 1, 1 => 0x7fff000007f80f8078600001e1fff00fe0ffffc001e003c7801e3800197ffffff870fffffffffffff80ff0e1ff8007ff800ff0000000ff000fff0000003fc0000000000007c003fffffc03ffc003f
  | 1, 2 => 0x780000f1e78000786000f0fe01e3cf0ffff0cfc00003fff8001fc1fe1e03c3c0078f000003c33207ff8000007ff8e7ffe400001fe000ff00000003e0003fc38600000000000000787f00000000000
  | 1, 3 => 0x787800ffe7878e7fe7c0fff1ffe3cffffffffcbffffc03ffe00001ffff83fc00078f3ffc03fff0fffff0f001ff80f80787f0001fffff00fe000003e000003c780000000007c0007ffffc03f83fc3c
  | 1, 4 => 0xfffff0f01fff80f80787f0f0ffe1c30f0e30f337e1e1ffc386000000000000000078f0000000000f80000000000000000000ff0000000ff000fff001fffc03c79e1e39fffffc0007ffffc03ffc0000
  | 1, 5 => 0xfffff00000780007860000001e0000f0ffc0000000003fff8001ffffe1e03fff800003fc003fffffff80000007f8007ff800fffe00000fffffffffffffffc3ffe01fc1ffff80000007f0000003fc3c
  | 1, 6 => 0xfffff807ffff87ff00fffffff00fff000fc1ffe003c79ffe39fff97ffff8000fc0000003c307ff800f1e7878e78665ffffe1e000ff01f000000000003c7800001fe00000007fff0003f83fc3c
  | 1, 7 => 0xf1e00000000000fff000000ff000fff0000003fc3861e1c61e6683c3c0078f3c3ff3ff3e0787800f1e7ff8e7ffe40fffe0000000000ffffc1fffc03c79e1e39e19903fff800003fc003ffc0
  | 1, 8 => 0x7ff8f0ffe7fffe7fffdfffffe000000fe0000001e1e003c79ffffffffffc3c3ff870c0038c3ccd0000000fe0000007f879f00fe01fff00000000fc0000003c7800000000003ffc000003ffc700000
  | 1, 9 => 0x7ff8000007ff8e7ff8000001e000000fe00000000003ffc780000000007ffff8078f00000000000000000f1e007807f861f0f0ffe1c30f0e300337e1e1ffc3861e1c61e66800000078f3ffc700000
  | 1, 10 => 0x7ff800f1e7f8007ff81ffffe01fff00000fffffffffc0000000000000003fc07f8003fc003ffc000000fff1e7ffff8000000001fe00000fe000003ffffc03ffe00001fffffc3c07f870c3c0003cc0
  | 1, 11 => 0xfffff00000000007f801f0001fe1c30f0e3000001ffe003c79e1e39fff903c3c007fffc3c73fffffffff000007f80000781ffffe01ffff0f1cffffc1e1e003c7800001e1997c3c380070c000003ccd
  | 1, 12 => 0xf8000ffffffffffff879fffffe1ffcf0ffcffcf81fe03fff81ffffffffe03fff80000000000000000000f0fe0787fe7f8780fffe00000ff01ffff0c1fffc03c79ffe3fe1f980000000003fffffffff
  | 1, 13 => 0x7878ffffe7ffffffe7c00001fffff000000000000003c0380001c01e067fc3c7ffffffffffc3320000000f1e7878e78665f0001e1fc000fe0ff0f3e0003ffffffe00000007ffffff8000000000000
  | 1, 14 => 0xfffffffffff878e7866400001fe000ff0000000000003fc001ffffffe007ffff800003c3c700000ffffffffe07ffffff879ffffffe000ffffffff03e00003c07e000000000000007f800003ffc0000
  | 1, 15 => 0xfffff000000000000001fff01ffffffffe0ffff00000000001ffffe00007ffc07ffffc00000000000000fff007fffff806000001ffe3cfffff0000000003c0001e1ff800007fffffffffc03f83fc3c
  | 2, 0 => 0xf8000fffff800007f8000f0f00003cf001c00c0bffffc00001fe000000003c3c7878f3c3ff3c3320000000000007f07f879ffffe01e0000f00f00c3fffffffc79fffffe1997c0007ffffc000000000
  | 2, 1 => 0xf8000ff0007ffff800000f0f1fe000fffff000001e1e3c3f8001fc1fe1e00000078003fc07c0000fff80fffffffffffff8000001fffc0fffff00003ffffffffffffffe0000000007f80003c38c0000
  | 2, 2 => 0xffffff0fe07fff07fff800f00000000f0000f30000003c3f8001fc1fe1e03fc0000003ffc73ffc0f807f00000000000000000001fe000fffff00003fe1e3fffffe1ff9ff9f03fc07f8003ffffc0000
  | 2, 3 => 0xf8787000000000000001ffffffffffff000fff001e003fc001fffffe1807fffff87f00000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10889f0fe008ff07f878000017776fbbbb6bbfafffffd995abfead3ffea1d554f9fff4cff93fd7cfffff77f7eb3326b32a882225fe408fffff11000eaaa5895aa66ac1feaa4222244448a2224a22ab
  | 0, 1 => 0x6b33277f3eb332691281ffffffec98fffff550531555b32245999b7115593fc0110917fc483ffc0fffff4444822224a20285444067e7d2220422500bfe80cfcfbfe649ffe053322554d9eaa24aabeb
  | 0, 2 => 0x411124400022224800015ccc9e043711fe011f0c3e1e047c79e1e39e1995f776806fdc00003bbffd005fcc0c10066d8007ff4441fffff222042250042227c190023fc0aa0a07c3c08b063c3c714010
  | 0, 3 => 0x41112449b3a2224d57d6cff24cc245ff569fff00bfe8047c78c8408c88017ffc0020411102110100005f000000066d8007ffffffe9fd055fe9ff0f25333723345119a5995ff83c3f7070c3c38c3ccd
  | 0, 4 => 0xb017d500b0078762d2a225cbf0f1c1e3342808047c784040840806bc03e60e1bc070fc30d1088970f6008fb07f8684660044245ff12033503fffffffffeccc9accaa77bbb0780ffb807c03c3
  | 0, 5 => 0x9916d22cd97f8900887fb00ffbbdba00edf000fcbffe0cfcfbffe79fff91110011091488000894022a8022122998907fa804ff013352a44a96440ad4666fd3f80abfd3fe1e17ffc19f9f5998319950
  | 0, 6 => 0xfffa0fffffff9927ff80000000136700000aafada8881dfcfa4440844a008444b02b0045583fc1441112772047ffbe88801abbbf98182dddfbddafc3e1e2a92a696954966c8d454b8fbf0c5d93fd14
  | 0, 7 => 0x67f92ff326ffffffff801624067e3cff324314008897c8848a459b644bffd110222242666ca66abc55560c0016600d805060000044245bb120bbf001777c00001bbbf7bb5f8aaab787f033086c8a83
  | 0, 8 => 0x3a220f3ffe9110211280000013352a00a96000ad13337fc81044409995fa58992af8f1919348100108894b457d522b227ae5666067e7d6660c2250383c387bc063de07e07883c80110813fc483c700
  | 0, 9 => 0x4ccd000004ccd96ed7e9f2f4abe3cf4f5df0ccbffffddfdfbffefbfffb08444a02200011011014feeedfffff91102777ff7444001bf700000225007e3e547d79e1eb9e99b7d9997ffffd999348940
  | 0, 10 => 0xf87811f1e30306302203f1f3e3ffcf1ffcffcf80202043c0021e01e01827cbd3bf8f3ffdf7c732ffff8ffffffff9e7ffe45f4f067e7df2f1cf2dcbdfe1fb878ffe3c7ffe6fd554fffffc899119954
  | 0, 11 => 0xbffed22dfbff8907fffe4dd000024500000eef002a0a047c7840c08c08807cbc19f8f3ffcf3c7329cced00cd9000006657e6ff13e5fc5fffe0ffff0022008048022241fe0008444fdffbccff93fd7c
  | 0, 12 => 0xffa78ffffff978e796e5f6665ffffffffff3350100003fc81044408000007eff88f8f3f7ffff7bfef7761ff1ff710f90787ffffeabebcf4f5df4cd86a2a7c7ff863fc9fe9e07cbd08f8f3f7fffc732
  | 0, 13 => 0xf8f831f3e78f9e7fe6465513e5fc533fe0ff5f0bfec0cfcfbffe79ffe000888199023ffcf044005199bff6447ffffaa8284ff00000004400044003e889fffffe4458e44a6800004cd4aa66eda66ab
  | 0, 14 => 0xf0281ee0e181870078980f00000204f0100f0c034001f3030400186000680000789020c7f9044000a82811f1e18782782617ddda81bf700440eeffd4666ffff91ffffffe1e0000078100047f804400
  | 0, 15 => 0x4f97afff1e7fffff8e640202022408f0f1c1000381c18380061c0060060e8003f7070c2c38c2ccd6fffa77f3efffbefffe5ffffeccad566449665503e1e0010208081080080581808f8f3c3c70c100
  | 1, 0 => 0x41112552047a7ae880000220044000ff12011003600a777b7401d88001e200007f9020cff904400af7760001be600d80787e0f0fdc0800f0e3050118cc4bfcc9bffffe66a020889330003fd5a44400
  | 1, 1 => 0x5556000006600d8050621113e1fe711fe0ffffc201e04787001c3800197afeff7070f7f7ef7efff7f80ee1e3ff8907ff800bb0000000dd120dda010444bfc810ccc9a000068003eed6a802b5c002f
  | 1, 2 => 0xf82011f1e78182786001f0fe23e3cf0fdff0cfd42227fff9067fc9fe1e0743408f8f080813833205dd8000006ee9c6ed6482225fe408ff76d11003c0803b838604000042008000787f00008008800
  | 1, 3 => 0x1f8f911ffe7878e7f67cdfff5ffe7dffffffffcafbbb48b7ee44001ddff97fd419f9f7ffc93fff0e57560e001e700d80587f4441fffff33fe433503e8881dfdfa4440844a07d554fffffccff93fd7c
  | 1, 4 => 0xae6640b01fd500b00787c0e0d5c1430f0a30b327c1e1fb83860c0820c220401008f0e0008100000fa2204444800000000006ff12c4ac5ff560fff503f3f447c79e1e39f9dfec0196ef6e803b7c0000
  | 1, 5 => 0xfffff4454a7a2a4fa62882225ea408f5ffd110014226ff7f9023ffffe1e13fe6910917fc483fffffffa06656aff8907ff800aaac00000dd9bb99aaefbbb7c3fee23fc1ffff88444806f0000003b83c
  | 1, 6 => 0x10889f9ff508ffb7f87f300db33dba00a96000fc3f7e047c79fbe79fbd9573320000dc0000003c32fff811f1e7a78e7a665deeec1e018ee01f000002a280c7cf862649fe8028ccdffff21dffb7fc3c
  | 1, 7 => 0x1a8a951f5e10322322285fff044a55ff528fff4000002a828616144166487c7c88f8f3c7ff3f73e0f87833f3efdf9e7dfe40999a0000000000ccafc3f7fc47c79e9ebbe99b13fef910917fd5a7ffd4
  | 1, 8 => 0x3fff9f3ffeffffe7fffdfffffe8c9055fe9550503e1e047c79f3f7df3ddf8343e6070c0030c38cd1088920de0088907f879300da019b200000000fc2c0c047c78c0c18408017ffc19b063ffcf15410
  | 1, 9 => 0x2fff83372efff9e7ffa082225e840055fe911001a8883ffcfa4440844a07ffffaafaf19193591142aaa833f3e99f927fae1e0e0f9c1830e0c300336c1a16a8386161441e669599819f9f7ffcf0cd40
  | 1, 10 => 0x2fff833f3effb967ffa1ffffe89bf744449eeffefbbb40112000000880a33fc07f9937fcc93ffc06b332fff3efffff99a8082225fe40877fed11002b9990026ee0000155f5f83c077070c3c0803cc0
  | 1, 11 => 0xfffff645682aab4ff829e0605dc1c30f0e303100bfbe047cfbe1e39fdf907c3c08fdffc3c73ebfbef7760600af7004807817fdfa23ffff0f1cfeffc3a1a00346800001c1995834280070c0000038cd
  | 1, 12 => 0xfbbbbffffffffffffaf9fffffebffcf5ffdffcf9dfe6ffff9bffffffffe02eef80000111125101411899f1fe478ffe7f8784ffac44245ff13bfff0c3f5f847c79f9e3fe1d980000000002666ca66ab
  | 1, 13 => 0x5f9fbffffe7ffffffe7c000017776f22204225004020780380021c01e067fdbd7ffffffffffcf720000011b165858a58645f5553e9fd011fe0ff0f3ecc83ffffffe64866a07ffffffb261999351014
  | 1, 14 => 0xfffffffffffb7aefb6ec82201fe408ff324110010664bfcc91ffffffe007ffffaab263d3d755014ffffffffec7ffffff879ffffffeeddffffffff53a88803c07e4400800a0200096e902003b7c0000
  | 1, 15 => 0xef776040082200480001fff53ffffffffe4ffff00444800001bbbf622007ffd07ffffd9881199404191afff047fffff886096265ffe3cfffff3140004043c4811e3ff822007fffffffffddffb7fd7c
  | 2, 0 => 0xfaaa0fffff999927fa801e0e00203ce001c00c0bffffd99121fead2aa0a07c3c78f8f3c7ff3c732008890000008ef06e879ffffea9e9054f49f40d3fffffffd79fffffeb9b6c0106ef6e8008100000
  | 2, 1 => 0xfb332ff64c7ffff888009f2f5fec18fffff510407e3e7c3fa0a3fd1fe1e20889078023b807c0000fffb2fffffffffffff80a2225fffc8fffff33003ffffffffffffffeeeaa200817700003c38c0400
  | 2, 2 => 0xffffff6feaffff4ffff840f00440410f0200f30000002c2e8023741761413fc8199937ffcf3ffc0d807f4444800224800280000176408bbbb611003febe7fffffe7ff9ffbf33fc97f9023ffffd5400
  | 2, 3 => 0xf0787440400202082009ffffffffffff76dfff511e44bfcc19fffffe3807fffffa7f41119259814
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 79 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 79 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 284 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 284 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 284 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 284 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 136
  | 7 => 1048
  | 8 => 812
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf1058d12dc8ba0c1dc3fd3c9d51f6929988475206fde97005a2a7470549eabb7
  | 6, 0 => 0x78610dfd7611431c757c0ac3740d1d3f72015e0a71692529714a7dc970abf72c6ac3acf86454f41b611ee23d60e3203b602893825fefdfdc5fe64f9b5ee221af5d87706a5cef38d8585c938f57b4eff55583014052c62c9d4fbfe7884f73008b4e77a57b4d6908924ac55ce94542e0774396da46418c3b933f9fb7223ddeb8833bc087c13b836d903859e2293819da1637cf9a6434406e803120926e2eb47c5e2d2fa5112d21f3d72cd482b42b733dc32655c8302377ca5521a5b9a01cc2af481c60984f1b869b7c18d1c1eb17a2e57b1374911512f7c45911c0a2fc0d989bc00cec5a5e0caf2efb0abc41150954368108a4d8c40894cdeb0619c7b4032af60e
  | 6, 1 => 0xf0422f17f0055dcbef840d1dec08ccf6eb51a969e87cff13e7202083e6a94176e64fcec9e2b7066ce168d7a3e0f67e73e087b1e4dd4edb63dceba972dc5f9479d991a8b4d50243ced2fb9deccd0af47dc51fe13fc36a22a3c34fed56c1817aedbc94051dbb2d2200ba9f79bdba4e586bb8e65588b8c687eeb79c13ecb77fa4f6b6f0a992b5290e45b47a0a67b2d3c3b2b09adb06afdb7270aca9eda9a72745be9e5c47159b61861f9a7d17b49a0f5c1499e87d0f98867eea968c2a5795e44bb6953b832995202f5a93f54e879312574a9175a2af913aeb94901fd8f88d96734e8c1944fc8ab385f689d9ede989a585f1881f215c80a6dc8a7badfdba7b1d2842
  | 6, 2 => 0xfff1ce82fd62bfd6f8054e51f7c3cb7cf446f59ef336732ff1d32cc6f0c8e950
  | 7, 0 => 0xfaf18c30faae4700e8515790e6fa2b50e5616c60e29ba6f0e0908ff0dcc7ebd0dcbec5d0d8d100f0d6cdfe80d3e6d8d0d16d6460d03cc140cfefdb80c51f0e90c2733d30ada0c450a91bd830a7035800a56a2dd0a305a7109873cba09768e8d0975d7d208d2564308c5f60d08860e510882b9730819f547080ed28007fdaa7407f001d1074f5184074862a906702c4b060a6a3f05b0d54a04f27c6e04c9b6e7048e99670481648f0371b7ae034829b8032ae224031df9da03121f56024a68570220a75201e41a1a01e3fbdb01cb1711019376c00135b611012c01f6012a1b38010c7b6f00fe0bba00e7463600ddacaa00a6187500a5aff2002bd69100164c95
  | 7, 1 => 0x1ebb6f221e99c3001e22fe391e0dc5231d9eec041d37d14b1cfaceec1ce6ceb81cbc460c1cb7cc3f1c9ac4421c8014c21bce989c1b7358081b61e0a31ad303bf1a7e1d4619f698881965ed0a191b9f8b18682ba9183e6aa4182bcf8317e67a6017846118177f020e174d7911173fb097173278ed1731b413170455be1700d23a16c3dbc716bb92ae16aed34e1693aa3b165ad6cc1651579f15bdb96714b037de147095aa13aaceb513a9910b1360813613593a4e135606d1134569fd12d7441512ba18901297dbf812468c3812344f22120d0f3e1202d07d11ef46d711cf74ed11925abc1145b3e51120de3e10e7060f10cdc72d100cd41a0ff5f66a0fddb04c
  | 7, 2 => 0x2d475e712d1f897c2c9062f22c76e7bc2c46766c2c2ebcf22c1b62002bb5200b2ba205482ba14e5f2a97c1d22a18573529cd4a982981196e291c0d9829169b6a28f4c9af289e16f4280bb4fa27fca41c27e6dd3527c6d074279f947927531fb92719477c2632174b2616ccf425dd33b02564635c2557a55d25444ead252081eb24ea6bf724d28dbb248d6607240b6d2023f4142323daaaca23b2bb5a23a4a06823981680237b0ade2354caa7232ad979231151c222ee679722e2f89f226d89732239875a21f97daf216d20eb20e5525020bfd42a20bbe78c20a2b740202b73212014f6c61fd10fb71fc571071fb56d7a1f989a2d1f732c101f4709081ebc34f9
  | 7, 3 => 0x3ce05d593cdabede3c1464d73bcfc0b43bac22e33b989cbb3adfe3693ab1f08239f86e1c39c351b339c0a70439b5888339a231d3393070e1391876fc390735c53806f51937ccf3823798d1393765cffc3736f35b37253f0436fff84636fcb1a336e9b4de3684790b364d2aee3632ba183622a179361db2cc35fecd0835fb7b1f358d508a357367963550415f353eccb43524c5143516d34034c9ae9d347febe23440c18b342ef2dd3413512933b070ed335a973e3346670032719f5c325712c731ddb2e431d426d331d099fe31aadfd9318571bc30f3381a30d7436830be633530ac6064307b14fa2fc3c1782f81dc8a2f1cdf502e7522b12e06bcc32da28bf2
  | 7, 4 => 0x4a9762b84a907a4b4a80849f4a6da1b349f64f5649dd75b749d14abc494aa0a148f312d648d1af4748471d16483e998a4819e611481112b447ee5d5047deb86147abc88e46fa7c9546f506ba469fccb9466fb4c24669239346401453462596d546171ff545da05c445553f88453aa2a2449cab7f44557dd6444227264432078c4431e3534428f7a443d0663443c04f4443c02be1433bbc604333cf544300e6ae428bfec1428814b941d6072440802c954062af31405f465d401e74e23fa462ac3f710af23f5cdb503f3928bc3ec2541a3ea1ea353e7a01c23e5784fc3e3916a43e2da7ac3ddeb8833db5a0413d79f0be3d6763583d5a2c6c3d459d153cf99522
  | 7, 5 => 0x5c6626a65c64ed535c51a3b65bf9ce315b91b1505b8cfa695b7ba5105b2b97465b0829275b0558825acaf7bb5aa9b1995a25d20559ddbbe259b50b9859af49fa59913760596bc943595192a658b212655886daca57ec4b70575c644856fd542656f9ffcb56bc9d16564a253056444d38559f2ef5552079f2548979ee5476faa35475484e5471400f5432c21153ba1c82539ee27652ffcd5b52d7e4e852d54df2513ee17650fcf2f15044b893503cfc32501af78e4fee32ef4fc893494fad27fb4f357d3c4eed048a4dfdcfab4dcababa4d66e6e34cc975b84cbfb1264ca23c5d4c4d22944c44aace4c2ad3174c1affd44be2eb4c4b9524194acb698b4ac55ce9
  | 7, 6 => 0x6e295eb96e0f47026e0bee5c6dda5a656c64bf5c6c27a52b6c183ada6b25f0816adc270e6a5d6d8d6a46781069bc5eab69745b96694e861568d49d9f68cee2c268ca45766861f12767daed8f6787d0a0678286006770f19467506bad674332d767429e4466ae447a666ff89a661f6e2b6613ff3365cb6ba3659cb067658cbf66655ad6176522b22b64fbc9a264e7d4c564dca5dc64b2fce363e67dd563e0daa3639367c06326d01d624f41de61e7721761d3d5a461b8fef361434f3460e3203b601015575fd8f5d75eef72995ee3092a5ec9c80b5e0842b65e0501665e040a535dc02c935d9fc2ae5d81b6995d77da3b5d73a8115d1f060f5ca9a8645c69f2f1
  | 7, 7 => 0x7c48adfe7c0e26227bf4613e7ba115fd7b63ff1f7b2ffd067b0acff87a9013887a7436d37a71e2597a518eb17a4ecad67a1d945f79f6d08479d53a6d7938793f79243dc9788f0fd978823e467861193e7827639378273e62780535697753994a7752afe977285f4777101fde76de935b7671f94a75ef865375ab53c275689f2f7533679174aa8db5742606087422c4b873fad5ba737492f2737128997340ec50733cc96173334376729ab36a728c1df772723b477261ed797217918371d4fb067188c43a717cb6c0717509e270e52afe70abd6ca708c04e07043eebd704395576ffacb6a6febd4686fea429c6f6e1e206eb3e6a96e872d706e85793c6e732aea
  | 7, 8 => 0x8bba00888b80c9b58b7973b78b1613538b02c9b08af3e55e8ad8f9228ac96ee18a35996589d75b7489b3163389af62c1897c1f5d8959ec9e88ba372488afa992882df2678801cbff87f66cde878a31d486c99a1c86a9c83286a47f5d86410b5085f82c13858dc14c85468f8385325e86851d46a48511d7ac85056fa584c030f2848fffeb84663ee684408b8683e6ada883d55b4e8327345182ebb00982de065382af60f18269d182821a693f81c9447781a4018580c1d2bd7ff077797fd73f5e7fd2a2f77fcaea3a7eeb25197ede16cd7ed1736c7e2aa4bf7e1a41d17e09ce287da049527d6d98b07d6061967d3698b97d172f8c7d01e2cc7c71808a7c58bdbc
  | 7, 9 => 0x9d8b78239d1cd3b69ceb3ece9c5450049c542b6c9c084eca9b0e5f319ac1ef3e9a9a9c9d9a76712c9a5e93519a552cae9a3a2cdd9989058798ede31198d1428798c4220c98b6c509983266ba97acbdb1976134859758d52f97332a1496673857964f252a96416d5295da990595d1348a95c5ea9c957ad50395519d4a9537d78c94f64d1294c26a999412f55d93646bf0935d90219312574a92c49bb8929de29c9212249091607a00911ea9a89113a2ba90fd3acd90e3b91890e33b3890b53a499094177790864efd903084ac900d9bf08f2bb52c8ef542b48ea328cd8e727eb78dfc33d78df3f5888deb1aab8da15e9c8d8e92228c5bedf68c4736428c3f7de5
  | 7, 10 => 0xaf12edf9aedcd46bae8f5244adc0bf04adbbb5eeac823f27ac76ca47ac370f40ac124d99ac013418ab92c3c0ab19564baaab4b85aa346c78aa06e06ba9f41e6da9e7c5a1a93371dea8e34210a8b2df49a8a488f4a890d603a88a8f0ba84c7657a731660ca728727da6f44557a6d67604a6971700a668c145a651fbc7a620425ea60554f0a5b70c88a54b9c4ea5131d6fa4f402a5a4d3afe8a49e2640a48c7509a48b99c5a454e127a43f1543a367fac8a3678678a364175fa330ef54a3120dc9a2feb719a28f9fb3a28cf627a25d4137a20951b7a1eeb564a1e98882a11191f4a06895cda00154f79feabf7b9f9642659f1ea91d9ee8402f9ec525f09e216545
  | 7, 11 => 0xbd816734bcf43956bcafb1cdbca87ef1bc7cbc86bc5c52a1bc46b224bc346a2ebbd4cfdabb907953bb24fc34baf1733aba99dcc8b92fd11bb91c7a6bb908a40ab8f8d12bb8d73c9cb8ca109fb8aab979b89a4bd5b88c586ab86782c3b8644173b8326cf4b77e461cb777c4cfb73af671b6fad843b6c19e31b699b0dab6590e3eb5ffd66bb5c738d6b5a40fa5b57cd63cb57b861fb55e57c8b51290e2b4c678f3b4851212b4163192b3dd09e5b3dc40a1b3a93b75b398956eb362808cb32dd002b31cdafcb2df2d80b2b389cab271eebeb26e81a5b20c4066b1c55dbab16276e4b127d47fb111bd77b071a3a1b061f5bdafe82386af95b2a8af8f98a5af52a14b
  | 7, 12 => 0xcdb5eb8acd88a925cd679067cd5ae5fbcd0af47dccdf6183cc6e811ecbfe62b7cbf93ee8cbee435dcbc0b069cb214f4fcb159846cb0b16d7caeb44edca8cb4aaca3cff01ca299d24ca21211eca1b98ddc9facd37c9eeb17ac952a32ec94b9354c945605bc91bed65c90df1b9c9069245c8fcf0d2c8f6e72fc87414b8c639282cc6301a62c61e73d1c5c246cdc5c05a0ac57966e8c56630fac4e5b8e8c4d19655c44606acc3977027c37cf984c33cedbcc2a846c5c219a844c1efd3aac1e36010c1e1c60dc1d63d2ac1a1de51c0c41093c09d1c90c03e47a5c00c683dc000232dbf666e46bf3f2cb6bf2e94b3bf0bf672bed0a29bbe86551cbe31eb63be1f067c
  | 7, 13 => 0xdf33650fdf11c67edf108b66df0df2f6dedfcd84deb1878ede6be389de3f65c5de3d052fdda7b50cdd141044dd0386cadc9d7196dc6b6999dc16dd87dbc65be2dbbe72bfdb83f44cdb308cf1db2f55cddb2e107ddade628fda9839bdda6cf00dda208f12d9ec8cf9d9d74a0ed9245769d8c02ba6d8012362d7c7e918d7a4e8f7d74b9fccd72631afd653a14bd6097514d5f4d95dd4faffb6d4a68fd9d48c7846d39d0fdcd353abe1d3140a0bd2a1eb78d29a7fd8d27a15f3d2522d80d238ff48d23122e5d2218c4dd21ab375d10d2693d082c6b3d0604f5dd02833bacfdc693acf007eb0cee5fbffceb9b6ddceb80f27ceb75b5dce7418f4cddc2cc9cdcaa175
  | 7, 14 => 0xeb5f082aeb5b6847eb4bb17aead9f088ea86bbddea724ce4ea151f54e9e0f332e9d2a346e9c81d94e99c96b3e98a8d23e98835d8e88adf22e84f7ceae84ee637e823dc91e7e1bd1ee7ce666ee776c717e75ca57ce74ea068e71ab3f7e6b62cade69ebdf2e668c321e6663b98e6264571e5fe8281e5d87284e5b21fcbe5a5692ce5275f36e51e4202e50beed6e4fd9b43e4d51eafe4cb9d88e4b88c32e4ae07dde4a125cde48aef7ae4773f61e3d9d697e3ce679fe38693b2e38553b9e30a9fcfe2a2270fe268be3ce24b12eae2134819e1a61f3ee13f12a1e13cfe9de123dac1e07b9efee04dda4ae049e7b2dfc005fcdf9f142bdf9af509df649da3df6323ad
  | 7, 15 => 0xfbe50d2bfb7aca63fb70e3a1fb694212fb48fb2efb2c27e1fb1f8184fb1b5e95f9ec2af1f91d0ef5f8c4a614f8b10098f88b93dff86e9ce7f86d672cf85763bff85308cbf7eab830f7db01daf7cb9982f6b36b79f6601ff4f5aa601df53a02ecf51c14a9f50333f7f4cad83af49dd205f48dc47df3c5785ef3c280c9f3704b79f317eeccf2f16e5ef2bb34e8f29d48ebf264f621f2426102f20a8c73f1dc3611f0ffd9aaf0b332d3f0ad1ed9f0900a86f03e5264f00a504befc6d38fef57b508ef237065eef3e85ceee42dfdee5d5774ee5beedeedb65947edb1d2a7ed145c1aed10be9eec5cc121ec08ccf6ebc656c8ebbf6fd7eba62559eb85c85feb8207cd
  | 7, 16 => 0xff4bb2c3ff487173ff32eff5ff0e9892fea131e0fe62761cfe52d258fe39f8d2fe2600bafde618fefd948a69fd9364acfd8d0b63fd714dd6fd5df726fd3d3e3efd0dbf9cfcec3634fcead502fc6ebbb2fc64b55cfc50582dfc35797cfc2a0446
  | 8, 0 => 0x13d5d67113a6229013741cbf127e08431203cd3d11f56dd8119d300811984aaf1147512f113370610fe2df3e0fccaf800fc3b1df0f0eb80d0ebc67fb0e5087eb0e1ba54d0e1b74d10e0815b50df8ccb50dd52f760dadfa5a0d82bce40c773f860c0d30c80bfe0a830b19813b0a944c7d0a6e173a0a318f150a165c0409de22d109d68ccf09b19a3509362f2508f35af2089092cb0833f081074f616d06e4b054069910f8065071920564034604e2615e04d926380449746d0428183103b7b6530373a7290335e21d030b9f2e02aad2c50286ed4702364b0c0207384501dbcf08019197140177affb01203cb500fde39700e490f200e34df100cfb35b0028e6e6
  | 8, 1 => 0x29c14690299e18fb2991e011298a64c92977ee9b2946da2728e43b1e28c93b4a281f543527700177276d1af32629e4ba2617efd525050bbd24ebbc02246e4b3d23c8f7f12337f35b22a83ace229502d822643afd224ab55921fceae320e76f1520d44a15208bda8c20758874200b12611fdf7d941fdcceb81f6c42e51f1de2f31dedaf2f1d2594431cf51ab41cca14431cad04911c92f1f71c60800f1c4f9d401c4f95081c429a3b1c28a1b01bfa5e071b5837d81b23c1681aea0a4d1a8a871e1a512f1a1a0a90471a017ca419cec221191da051182316f117beeb92179e92531795e897166637bb166078f4165c07191634e8be15ecdf7b15c9f8f4143b447a
  | 8, 2 => 0x3d8dc4c93d5b38783d421e443d4090303cecc7523cc3a4413bec44403b7a38d33b5e58883ad1ad2e3ab903833a9b4ae03a93fdb63a4ff25939f7a7f6394f0793392da8b638b5980337933a55378e462f36f20d6736a4a3bc3674907336703f89366502913640714835d682b235758c3a353ad8eb3532c137351f28e734f24128333debc03312de0632ffd8c232fc606632ebe777326d609232624d2e326090e2321af59831f62cad31e4c1ee31cd2cc231a9088330290db43011811f2ecb0af82ecb07db2e8161812e61dab42e5ad0f42dbc729b2d9095e52d5db3a82d4e2c012d3e919c2d194d4a2c54b4db2c0aa2cd2b6edaf12adb030f2a9d954d2a4383fa
  | 8, 3 => 0x53af9a6d53a138d5536d36bc53064a7252f4ce4052bb119b5288adbf5259d3f651fdb13b51e8ca4851b693ab5146eedb50a5f51e4fd860234fd261444fb656414ef8d9b44dc8e0544d654bd94d0926484c82c5e34beff0934b8cf7014b68370a4b3cec394ad6c4c949a580014999d4f84979bcf2493fdda94875c71448729a8747f169e847e2139747aa86504729fcca4719203d46710d20460f7327455186bb4518904744e8ce4a4464ac9d440ef93743cc6717431145a443007ac44272782d426ce24241a5e61041621376412b806d4127055141063c8740fbaa5140c7e707404f1c0b3ff68f7c3fa2db913f50d7483f3c68383edd560d3e8e344a3e70b658
  | 8, 4 => 0x670c27f966ef426166d67f9366a83bea6673a3f36633c4bb650d018564fe0ced64cd5747649c97a163e72fb763e0daa3638c7ff9632cf898630cd1b062e4a82462c0d36d6256236e61acaf40616e6cfb61437d3a611f4c9560e2837260800df65faa0f485f42f66a5ed797795e76f40d5e46c38d5e39d9dc5e1b5cf35e10b92b5df314645d9313835d47c01c5d2be6265d220a4f5cd9d4965c99a7b05bc117205b642e405b104e755aec5f875a718fc25a3189ca58afec95586cdc5d5843cc14582b812f5709eed657071c3856f6dacc56cab36256bc14ea569d824c5648323b5628883b55eec6f455deacc355ca6f1f555817c9551bf51d54c439e7548865cf
  | 8, 5 => 0x77e7dc9d7761408c775fe21d77545ac17718055976aedd4d769239d87656ba3b762e800a75ae762f75a3384475835276757c98e975799391756a51b3755088bc7546e97a75460ab474b531aa74a1af3c748f851c746486df73f5bfea72f0848b72ddcc4d723112c2718bd788712e11c771246430704c1f88700d6a296ffb47d66ffad12e6fe334a96fdeeb236fc23a426fbcfbd86efb5b9c6ece9a516ecbe70b6e9f6f316dd35ccc6db13d6a6d7021b16c7230226c6fb5386c2af9786be59fe46ba28d866b39b86f6aef6af06a49ed7c6990f250698745fb692144766905f1de68cac95768afc7f8687be4eb686b79bd67fd978d6789331867372ecf67226952
  | 8, 6 => 0x8bd5dd3d8bcc39818af523a28a80765f896c9c9e892a4b058870e3ea878f7c00878bfb77873abcfc87229b2986ca8c4986b3f4e8869920c386870b918635074885618e778552cf1785096e7584bd3283847d64f5845f52cd83f51b858379858d8319792382912c5381cf418481a96b4a81825f1680bf2f298065600a805cdfa18033a9f37f4e6f717f3218677ed6088b7eb1fcf27e66cd0b7e439ce07e29734e7df89e587dc5044a7dbe67387d7af2fe7d6c23487cc8d37b7cc55b347c5139427bf5a68f7be224367ba151157b71e4607b6994847b560a617b4f81ea7b338a227b2ac4d77b0410d47a73dcc57a4f051779eed83c79bacece79026b7678684b4e
  | 8, 7 => 0xa1893cd7a01ea3699f7083209f665d639f3ab2489ea809f79e9534d49e7fde839e6b37349e2ebeaa9dfe9e7c9db428559d99e6009d88b8ae9d68ef7e9cc2dcc39c702a6a9b53d3019a6434249a1ae87b99f3538199a889eb99563c29988a940b9832770f980b9786971576b396d0746a969dce7695cf9faa95b9b45395a5e402954fdbb995244d0693ef512a93ed392e92e93b1e92b76c1d9258643392358d3092271bc392251e7691ffe788918757d6916d453c90c4429e90961f7f9089b0018fd5b8278f7e85b78f7e68f48f76f72b8ed83cbc8ebcd71a8eb428be8e6174548dbb17a38d7d2b808d7050208cf5db518cb3aece8ca08ee28c564a1f8bfe1f15
  | 8, 8 => 0xb6ec6992b6e81122b6d8d75bb6c6f64cb63c66bbb5f3d32ab56f8e82b5416367b4b78cccb3b7a952b3a73663b30751c1b2eae545b270e6dfb1c03c6db110a28cb0def860b0ba412eb074c118af93f7f8af7b352aaf3dcd76aec60e88ae9a4c6fae295ad8ae13f666adbaaf93ad59fbe6ad3efc7bad2b887fac905a35ac857047ac4113c9ac040c56abb18747aba72f48ab623f55ab31a285aaa5def9aa8f5ebaaa57ed2baa0d147ca9b5990ba990779ba9167427a90a9eb1a8cdcb30a850758ba787170ba7451c10a7325707a6c36e48a69ea38aa693bdeea5b90342a5979a20a4219285a3bc95ada390573ea35d48d6a22ad984a1f93924a1f3a08fa1b7ccb9
  | 8, 9 => 0xc95ae30ec949d226c93813c2c8feaf3ec8b37184c8056c20c77f12c8c74fc98cc749d4ecc6ff1725c6fce2b0c6d80480c665ab70c5abd254c4fea445c4c3a943c42f1e97c401c7bcc3c94e1ec3b68ee5c3a8c66bc39c7c4bc32161ebc2a33399c28895cfc2838668c24a4dcbc23db30dc217ba22c1c961a3c1a17268c13ca045c1162fb5c0b1d38bbffa6377bf932072bf6c4192bf043721beaa9bedbe388ac1be33af47bdfb7090bd930d4dbd501a59bd43e831bd29a123bceb6dddbcbc66dcbc99bf6dbc493651bbec2fc5bbe65413bba2bd47b9a9397fb94a71c2b8d96746b8c5c946b8aa9a25b8a6039ab87c35b6b873dd03b7f3667ab764c07bb7304f88
  | 8, 10 => 0xdfdc66f4df995cf2def13f23ddcd5c28dd836026dd55e609dd4e61d9dd2676c2dcae7700dc3c4b8bdbc995a6db9cc1d4da67937eda3bba91d9d02d79d9ce1a0cd9915874d8a178c2d85ec19bd7e724f5d7a8729ed76b586dd7618cb1d7575791d7202886d66298f4d6416443d5aec1f7d5a17579d5785759d4950c5cd46d5c29d422d79ed4029aa7d3803890d33a43c5d3360f72d2cc32a8d220727dd170931fd157a9bfd12c9509d0a58c92d0a04b2cd00e7b05d00db63ccf539ec1cee4c0d7ce88a557cdfdc547cd9824e8cd75390ecd2c68a3cd087d4bcd05d474ccf7257bcb56f0a8caea6e3dcad798a1caa8a944c9dc7472c9d63b18c96f945ec963e4c0
  | 8, 11 => 0xf2721ab8f26ad793f1714c2bf1585dc2f11ca230f110d2ecf0fd7c3cf0e506c5f0cb414af09436cef08bbb4af023cf4befced22eef7f5168ef463ff4eeeb9debee4e9137ee43f5cfee18f3a5eda38237ed4cb68ced407379ecdca221ec49cb77eb96dffceb94363ceb937f53eb2abf7bea52f08fea205df9e9b0e5b2e87f2d23e86d6cd7e86b9dcae81538b7e7b46f4be7919837e7529919e7484ecae6c9add1e6b6c017e682d354e6351d4ae605e7c2e5e6e061e548998ee5439b84e52a3fb8e4f1973be3e7eb29e3db6be9e39c45fae38914cee267e2dce1e9a166e1daa23be145aa89e08c5b21e05891e7e052c65fe04e20c1e04b7191dffc3c88dff6d8e6
  | 8, 12 => 0xff8a339aff4ee851ff350b83ff1600c5feb4916afea82cddfe27bbcafe1aa226fdcbb131fdaf2c18fd95197efcfd74c7fc53be82fc481500fbd7cab9fb7f6cb6fb615ed6fb0f5a8dfaea3f8cfad91c3efa7fc083fa7de376fa3b72c5f9e8ea12f9cf5244f9073b8ff886cad6f83aaf27f8213c27f7f9260df7f40dc3f7e6f7f4f65f652af5d284e5f52ca743f4ea3e47f4d53b27f4d26aa8f498f3c6f47a2888f4063ffcf4062968f3b5d1abf3481209
  | 9, 0 => 0xe35b233bdec9a6b6d54d50f2d292fa8ecd3d5fe9aa83b7fa904481bd6e80cff66992b6f763e0daa34f82f77d3f2081f131caa44b2efa4227279c9ff61b37b02519d93785158a5a4a13753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40080800003004013a8021060400000c0100000004008080000300400000010020200000c0100
  | 6, 0 => 0x8c00c409814600a204c0a30a49026040000000004e2a30409810000030040c000010020200000c0100e2a304098146149204c0800a6a9840518524813028c00c4098100000000010000018020718018813020f230409814600e204c0b8a8c1026051805881302000006008000000000010000000000800000c0103000000000200000000006300b102605180288130200000600818000030040c00000000080051544202
  | 6, 1 => 0x60081800000000163005102604000000000184132801810000000000400000000080000000004002008410142099400c08000000000d1c265003020000000002c6016204c0800001802060000000004000000000200000000000000010020200000c010300000000000000030040c000000000200000c01038c2924098100000000006384ca00604000000000484132801810000030040e30071026051c26500302
  | 6, 2 => 0x280000000006300710260400000000008c00c40981000002004078a8c10260400000000058c01c4098100000300402300310260400000000018c02c40981000000000138a8c1026040000000006e2a30409810000030040000001802011c265003028c01c4098107918204c080000000009180188130200212841010000030040c0000180207c546081302841328018146149204c0800001002021e46081302
  | 6, 3 => 0x103c8c1026051c26500302000006008180000000014000010020318038813028c014409810000020040400001002020000000006000000000200000000010000000000d180288130200000400808000000000000001802071c26500302000000000207918204c080000000008000008010100000400808000000001a30a490260508265003028c02c409810000020040400000000091805881302
  | 6, 4 => 0x4008087918204c08000010020200000c010384132801814600a204c0800001002020000000004
  | 7, 0 => 0x3480101000000000200000000010000000000100000000040001904880800000000100004881202000000000200181510808000010020200049002020001c4090100016048808008001c404006254c20200230409010018841480800000000120000000004000000000380180544808000000000800505402020000000004800000000200001024404000000000800034409010000000002000000000100010440202
  | 7, 1 => 0x230409010000030040c000c014404006210d20200302a210100000530408000b20040400460812020000000001801815208080000180206000280220200000000040000a048808000000000800028062020013201101000000000040000000008006154c2020030a84101001195308080000000002006015120200000000018000000000c00c2292404004600220200212841010009940080800000000020000000009
  | 7, 2 => 0x3440901001854208080000000012006054420200000000020000000000c00000000100000000003001b2a21010000a400808000000000e000280620200208829010000000001c000000000e00000000090000000004000000000100000000002000000000800014091010014920480800c0212404000180e20200014071010000000000c00051024040000000004000000000200000000010000000000c004654c202
  | 7, 3 => 0x20008020480800c0a984040006900202000000000400185430808000901c404004210020200000000008008020480800a8aa0404000000000100032091010000000001000429084040000000003001b284101000000000100009200404000181220200312a610100118204808000000000e0000000009000000000480000000010000901c404000280e2020000040080800d942080800c09904040000000004
  | 7, 4 => 0x132a01010009900880800c421a404006048420200000000018000a048808000000000e000280e20200000000040001620480800000000020042100202000000000200000000004000000000600401012020021a86101000164008080000000008000000000800282a01010011820480800000000080036508202001906490100099510808000500c4040000000009000040b10100148524808000000000800000c0103
  | 7, 5 => 0x302641010000000001c006ca104040000000004000000000200119530808000c014404000281620200188629010000000001c004ca8040400000c010300000000020000000001000c02a240400604c8202000000000080000000010008c10240400104402020021a8610100085210808000010020200000000080000c8010100000000014000000000e004000e20200000000048018053480800c0a104040052149202
  | 7, 6 => 0x2c4090100181520808000000001200000000060001401101000000000200020880404000000000400302a61010000000001c00c420a404000000000100000000018005940080800aca104040041105202000140110100144514808008ca88404000081620200290a490100000000020008420040400018162020000c801010000020040400c021a40400000000040030aa61010000000002000000000100046081202
  | 7, 7 => 0x24409010014d5308080000000002004350c2020002c07101001515408080001024404004250820200014091010000000000c00c420a4040000000008000000000180000000020000000001000028812020018862901000060588080001024404000000000900000600818000a20480800000000100026540202000000000400099400808008c10240400320c9202000320910100181210808000b01c4040000000005
  | 7, 8 => 0xc0b10100119530808004c8044040046081202000000000380184524808008c1024040000000004000140b1010014d53080800c021a404000000000400282a01010010942080800000000120000000007000000000200059400808000000000200048812020030a841010018151080800c020a404005114520200030051010011820480800000000060000000008000000000080000000020000000000e0056508202
  | 7, 9 => 0x312a610100000200404000c8244040046081202002000710100000000010000000000600000000040003440901000c1300808000b024404000000000400300a890100016038808008ca88404000000000400014031010004110080800842004040036544202000140710100000000010000000000200621052020000c801010000a4008080000000012006154c20200000000040018053480800c0a104040052481202
  | 7, 10 => 0x30082901001815208080000000006000000000300000000020000000000c000000000e004608120200014031010018132080800c4a9840400069002020023040901000000000200000000008002148420200132a21010014d530808000c82440400000000080000c091010000000002400000000080026500202001b2a210100000000000000901c4040000000007000000000380012400808000000000e0046081202
  | 7, 11 => 0x2008090100085210808008c102404006114d2020002c40901000000000240000000008000000000800000000030001a204808000000001200000000070000c01101000020488080000000010006010d202000040b10100148524808008c102404003654420200000000048000a400808000000000800000000060000c0910100188434808000102c404005248120200230409010001904880800000000100000000009
  | 7, 12 => 0x18000000002400001802060000000004000000000400000000020000000000e0000000002000000000180119530808000d200404000388120200000000048000000000c000000000e004608120200032091010000000000c00609804040026540202000000000180006204808000101c4040060484202000244090100185420808000000000600605442020002c409010005940080800c4a98404006210d202
  | 7, 13 => 0x2000c832480800c420a40400000000080000c091010000a048808000302c40400460812020002c0710100000000010000b200404006010d2020000000003800000000100000000006006210d2020000000000800c83248080000000008000000000500308a49010000000001c0000000008001650020200230011010018042480800c0a984040051145202000300510100000000024004ca8040400320c9202
  | 7, 14 => 0x2001094208080003102404000080e2020000000001800d942080800010244040000000008000b280101001884148080000000002000000000700000000020000000001c00c229a404000281220200000000018000000002000000000060000000001003008490100006038808000901c404000180220200302641010000030040c000000000e00320c920200032091010000000001c00000000080000000000
  | 7, 15 => 0x292409010000000000c00c2a18404001650020200200809010010d430808000b10240400000000030019064901000180288080000298204000000000400232a21010000000001c00a8aa040400000c010300210801010000205880800c0a98404000008010100000000018000000001c00071024040004881202000000000400002058808000010020200304c0202000000000200118204808000302c404000600a202
  | 7, 16 => 0x312a610100118204808000000000e0000000007000000000180000000010000d102404000600a20200000000008000000000c004010240400000000040000000004800d9510808000000000e0000000009000148010100119510808006218a40400001081020013280101001492048080000000010000000000100308a490100000000020008c00440400000000080030aa610100181210808000b1024040005900202
  | 7, 17 => 0x8011820480800000000100001816202000000000180159420808000502c4040000000004000348010100012038808000000000000018162020030aa61010000000000400c021a4040050540202000000000400118204808000c824404006114d20200300849010000603880800c020a40400165002020000c091010001240080800aca10404000000000400288a290100018028808000d1024040000080101
  | 7, 18 => 0x38010003880800000000060000000003000000000200118204808000000001200000000090030a8610100000000020006098040400411052020023040901000994008080003200404006210d2020002c091010000a0588080000000008000000000400000000038001603880800a228a404002148420200000000018000000000c000000000600000000040002c071010000000001c008c102404000600a202
  | 7, 19 => 0x132a210100000000004000502c404000000000400100409010000a00880800000000020050540202000000000480000000010000000000e00545502020000000004000000000040000000012000000000400000000020018041480800000000080000000008002304090100159420808000000000800000000090000000001800160488080000000012005354c20200000000040001904880800000000120000000009
  | 7, 20 => 0x200041100808008c00440400000000030000c4090100006400808000000000e000000000300024801010000000000c000b200404005354c2020000000002001182048080060980404006014d20200302841010000000001c004c804404000600a202000000000180000000010000d102404000081620200302a61010000030040c000510240400365442020030a841010000000002000000000100000000008
  | 7, 21 => 0x40000000000c000500c404000000000400000000008011820480800c0a9040400000c010300000000020000000001c000000000e001650020200000000018000e2048080000000006006114d20200000000018001a4008080000180206004000e20200000000040000000002000208804040000000007002088290100000000020000c8244040060151202000000000080000000004000101c4040002812202
  | 7, 22 => 0x48000000001c000000000e0061149202000000000200000000004000000000200000000090000c0110100119510808000c824404000000000900132a21010000a0188080086a18404006054820200210801010000a008808000000000600200812020001407101001445148080000100202006154c2020000000004001515408080000000010006054c202002304090100000000010008c0044040046081202
  | 7, 23 => 0x8018054480800c0908404004608120200024409010018542080800071024040060544202000822010100000000004002ca0040400019002020030a861010018053480800c0a104040000000004003008490100000000010004ca0040400264022020000409101000000000040003102404000080e202000000000180059400808000101c404000000000800000000008000a2048080000180206006114d202
  | 7, 24 => 0x20080901000000000240000210204000000000900230409010000a018808000018020600028162020000000002001182048080000000006000590020200282a01010000000001c0000000006004654c20200308a490100016400808008c00440400000000040030082901000000000240000000008000000000400302a610100159420808000000000800000c010300200071010000603880800000000100004900202
  | 7, 25 => 0x38000000000c0042908404000000000300230409010000a2048080000180206006210d20200000000040014852480800000000100001812202001886290100180424808000301c4040005812202000000000480000000004000028820400000000030003209101001854308080000000006006054820200014071010000000001000000000080000000007000140110100000000020000000000e0000000004
  | 7, 26 => 0x40b1010014852480800c2a18404000000000100000000020000000002000c029a404000600a20200000000018000000000c008ca88404000000000800024409010018542080800c0a884040060105202001b2841010000000000400842004040016500202002088290100185530808000000000200401012020002407101001182048080000000010000081220200302641010000000001c00000000060000080101
  | 7, 27 => 0x28000e204808000000000e004110520200000000018000a0488080003102404006114d202002b284101000c43148080000000012000080e20200132a0101000060088080000000012000000000900302421010000a018808000000000c000080e2020002c40901000000000100000000008000600a20200200809010010d430808008c1024040001802202000000000080119530808004ca00404005354c202
  | 7, 28 => 0x312a610100012038808000000000e00165002020030264101000000000040084a104040000000007001004090100000000010008c1024040051145202000300510100000000010004290840400000c0103002a2a81010000a0588080007102404000000000300282a0101000060488080000000006000000000400000600818000620480800000000060000000009000000000400180414808002ca00404000280e202
  | 7, 29 => 0x300a69010000000002000c0a1040400264022020000000002000c1300808006098040400018812020000c0b101001845248080005200404000581220200230011010000000001000a8aa040400365082020002c09101000000000100000000008006010d202000000000200019048808008c1024040002900202000300510100000000024000000001000000000030000c0110100099510808000000000600310c5202
  | 7, 30 => 0x80180424808004ca80404000000000700212841010000000000c0000180206006048420200200071010000000001000a4902404004110520200200809010010d43080800a4292404000490020200300a89010000000000000000000080000000009000000000400006038808000b01c404000000000100000000048001a400808008c1024040062105202000000000400000000010004ca884040000000004
  | 7, 31 => 0x29240901001815208080000000006000180220200000000008000a0088080000000010001650020200030051010000000001000000000060000000004000000000380000000010008ca88404000000000900000000020009951080800000000080000000003001004090100000000000000000000e0046081202000000000280181420808000000000200000000040029aa6101000c431480800000000100042508202
  | 7, 32 => 0xc409010000203880800032004040002881202000000000080059400808006ca88404006150c20200000000038000000001000c021a404000000000800014801010018053480800c0a10404006114d202000000000400099008808000000001200000000040000c071010000051040800000000060006412202
  | 8, 0 => 0x1800000000240000000012000000000400000000038000000001c000000000e00000c5102000000000200000210408000010a204000010910200000000038000000000c0000288204000000000300000000040000000000800000000080000000007000000b0810000000001c0000000012000000000400000a088100000300408000002c204000000e10200000000040000000002000000000080000000004
  | 8, 1 => 0x200000204408000020820400000021020000005081000000184080000100204000000000300000848810000000001c00002982040000000007000000108100000000010000000000e000008110200000000008000042040800000000060000081102000000000100000510408000000000600001001020000000003800000584080000290204000000000400000010810000000001c00000042040000000001
  | 8, 2 => 0x180000430408000000c2040000002102000000908100000324408000002c20400000401020000060881000000000040000004204000000210200000000018000000000c0000000010000000000200000640810000000000c00000000100000000004000000908100000400408000002420400000000020000000003800000000200000102204000000000300000868810000002840800000000040000000009
  | 8, 3 => 0x2000000000100000208204000000000800000a08810000000000c000001c20400000000010000000004000001044080000000006000000e1020000042081000000184080000000010000008110200000070810000000001c0000000006000010010200000a688100000018408000018220400000000090000007081000000084080000180204000008110200000620810000020440800000000120000000009
  | 8, 4 => 0xa8881000000184080000290204000000000800000a0081000001004080000200204000000e1020000000002000000000100000000008000000000800000000020000000000c00000000120000145102000006288100000018408000018220400000000010000000004000005444080000000008000000000300000a00810000042040800002a0204000000a102000000000100000404408000000000e0000041102
  | 8, 5 => 0x208810000000000c000001c204000008510200000000038000000000c00000000020000000003000000b0810000000002000000000040000000001000000000180000000024000002c20400000c8102000008488100000028408000010a2040000000007000000708100000000020000000000400000161020000003081000000484080000000002000000000800000000040000043440800002022040000000009
  | 8, 6 => 0x40881000000384080000004204000010510200000000008000000001c000010220400000000030000000004000005144080000000004000000210200000400810000054040800000000040000150102000000000200000000024000029a20400001001020000000003800000000200000000006000000210200000000020000000000c00002a2204000014010200000000020000031040800000000040000012102
  | 8, 7 => 0x200000000010000000000800000000080000005081000000084080000000002000000000900000a408100000000010000029820400000000040000001081000005244080000102204000000000400000a6881000003144080000000012000000000300000030810000000840800001022040000000007000008088100000000010000010a204000000000800000400810000000001c00002822040000000009
  | 8, 8 => 0x80000000020000020a2040000100102000000b08100000000024000000000800001041020000000000800005244080000102204000010010200000030810000004840800000042040000000004000008488100000008408000000000e0000000003000000000200000000008000010220400000c11020000000004800000000200000100204000000000700000860810000040040800002002040000081102
  | 8, 9 => 0x7081000002044080000200204000010010200000000040000005840800001082040000000008000000108100000100408000001420400000000020000000001800000184080000004204000014410200000000040000003840800002002040000104102000000b081000000000100000000010000000000800000000020000000000400000142040000006102000000908100000028408000000000e000000e102
  | 8, 10 => 0x40000000000c00000000100000000003000002088100000008408000001c204000000000900000a6081000004104080000000004000000e10200000000020000000000400000042040000000004000000000200000400408000000c2040000040102000000308100000028408000001c20400000000090000000002000002044080000000004000000000300000000018000054440800002802040000000009
  | 8, 11 => 0x380000058408000001c204000000610200000a288100000100408000000000e00000000020000000004000000284080000182204000000000200000000018000000000400000822040000000001000000000100000304408000000000e0000150102000000000400000048408000000000e0000104102000004088100000000004000010a204000014910200000000020000002840800001022040000000009
  | 8, 12 => 0x408810000000002400001802040000000004000000308100000000004000010a204000010810200000010810000020040800000142040000000007000008088100000000010000028a2040000002102000000000480000430408000000000800000000040000009081000000000040000192204000000e1020000042081000000284080000000006000015010200000000020000000000c00002882040000000009
  | 8, 13 => 0x840810000002840800000000100000000004000000108100000514408000000000600001411020000000003800000284080000102204000000000800000a80810000041440800002a220400001401020000007081000000000200000000006000014c102000000000400000018408000000000e00000121020000080881000000384080000082204000000000400000030810000004840800002002040000000009
  | 8, 14 => 0x6008100000414408000021a204000000000700000000040000003840800002002040000000003000000000100000038408000021820400000121020000064881000000184080000102204000008510200000000048000000001000002022040000105102000000308100000400408000010220400000000080000000003800000000100000000012000001210200000010810000000002400000000100000000004
  | 8, 15 => 0x8288100000534408000002c204000000000300000030810000000001c00000802040000000002000000000180000000024000001c204000000000800000620810000000001c000020020400000801020000009081000004004080000000008000001610200000628810000000000c000000000400000000030000005081000003204080000000002000000000800000800810000000002000002082040000000007
  | 8, 16 => 0x908100000000010000000420400000161020000020081000005104080000102204000000000200000000020000043440800000822040000016102000000000200000524408000000c204000000000400000050810000000002400002822040000002102000000708100000048408000028020400000c4102000000000180000000010000000000e0000149102000000b0810000000000400002102040000100102
  | 8, 17 => 0xa6081000004244080000200204000000000900000a68810000000000c00002922040000000004000008208100000310408000000001200000841020000005081000000000240000000010000014510200000a208100000520408000000000e00000811020000080081000000584080000000010000015010200000640810000000000c00002002040000084102000006008100000000020000001420400000c5102
  | 8, 18 => 0x1000000000100000000006000000000200000420810000000000c000000001000000061020000000000800000284080000080204000014110200000a2081000000384080000024204000000e10200000a6081000000000080000000008000000a102000000b08100000400408000000c2040000000007000000000400000018408000002420400000000070000000001800004244080000202204000000a102
  | 8, 19 => 0xa4081000003244080000000004000014c1020000020881000000484080000180204000000000900000090810000040040800000000020000148102000000000480000204408000000c204000015110200000860810000000001000000000060000012102000000508100000324408000000000600000c51020000000003800000000200000014204000000610200000070810000000840800000242040000000004
  | 8, 20 => 0x8408100000304408000000000e000008110200000000018000000001c0000000012000000000400000408810000000001c0000000008000000000300000a2881000000284080000000010000000000900000000048000005840800002a020400000021020000060081000000184080000212204000000000800000000020000000000c000000001000000c910200000860810000000001c000020a2040000012102
  | 8, 21 => 0x100000000008000000001000000000080000064081000005244080000000004000001210200000000008000043440800001022040000016102000000000480000028408000021020400000000020000060081000000000200000000004000000210200000030810000002840800002002040000016102000000000180000404408000021820400000c910200000000008000000000c00000000040000000001
  | 8, 22 => 0x8288100000534408000002c204000000210200000050810000021040800000000080000000009000000b0810000000001c000021020400000c810200000620810000000000800002a2204000014410200000a008100000000008000001c2040000000001000000b08100000058408000021a204000000000100000400810000004840800001902040000016102000000000380000000020000000c2040000012102
  | 8, 23 => 0x200000320408000020020400000000090000000003800000000200000000008000014c10200000000010000000001000000000100000000008000000000180000504408000010a204000000e102000008688100000000008000029a204000000000300000090810000000001c00000000100000000009000004088100000310408000000000e000000000100000000040000030440800000000080000000007
  | 8, 24 => 0xa488100000000004000002c204000008010200000a88810000050040800000000080000000007000006288100000534408000000c2040000000009000000000380000520408000020020400000000030000000004800003104080000014204000001610200000800810000043440800002822040000012102000000000400000314408000001c204000001610200000000008000000002000000000100000000007
  | 8, 25 => 0x9081000000000080000212204000000a10200000a4081000000584080000218204000000e10200000000008000004840800001922040000145102
  | 9, 0 => 0x20000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 7 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 8 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 9 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 85 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 85 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 457 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 457 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 465 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 465 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 44 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 44 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938463463374325737663283200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100430__k11_aux

theorem PEqualNP.Outside.V_meta_100430__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325737663283200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374325737663283200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100430__k11_aux.upper, PEqualNP.Outside.V_meta_100430__k11_aux.lower⟩
