import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110009__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc00000f0000000ffc00000f0000000ffc00000f0000000ffc00000f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000c0c0000000000000ffffffffc0c00000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff000000ff000000f0000000ffffffffff000000ff000000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffa00000ffa00000f0000000f0000000ffa00000ffa00000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc00000ffc00000f0000000f0000000ffc00000ffc00000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffe00000ffe00000f0000000f0000000ffe00000ffe00000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e00000c0c0000000000000ffffffffe0e00000c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa00000ff000000f0000000ffffffffffa00000ff000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc00000ffc00000f0000000ffffffffffc00000ffc00000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe00000ffc00000f0000000ffffffffffe00000ffc00000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (38, 54), (40, 56), (42, 58), (44, 60), (46, 62), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 24, 24, 26, 26, 38, 40, 42, 44, 46, 48, 50, 50, 52, 52]
def r2sG : List Nat := [28, 30, 28, 30, 54, 28, 56, 30, 58, 54, 56, 58, 60, 62, 56, 54, 58, 54, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28682634016796, 55087623183416]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555500000000aaaa0000aaaa000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f83f80f78f190f9ab9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff50fffff5f7bf595fbab9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [77129397450336]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbcecb3b8
  | 4, 0 => 0x8f8d6770
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15400000154000001540000015400028002800280028002800280028002850000000500000005000000050000088008800880088008800880088008954015400000000015401540000000200000002000000020000000200000550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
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
  | 0, 0 => 0x3e0f83c731cf00c03368dac00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3d735cf48d23769daeb7ffd52148fffade
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 24, 28)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 84, 85)] (by decide +kernel) (by decide +kernel) low_94

namespace S_119
def pairsG : List (Nat × Nat) := [(21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 112), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [21, 22, 22, 23, 23, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 64, 65, 66, 67, 68, 69, 69, 70, 70, 71, 71, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [85, 54, 86, 55, 87, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 112, 113, 54, 114, 55, 115, 54, 116, 55, 117, 96, 97, 98, 99, 100, 85, 101, 86, 102, 87, 103, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [91478899897952, 58374315466806, 78293616713813, 92458655757910, 42980934508598, 77129412203872]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b7a19c3
  | 5, 0 => 0xc5d0c8adac0b62f4a744d52e8890f7e774edece15be974e84f7f65ba2de9d766243005b6
  | 6, 0 => 0xeda32f29d3ddc970cf173baa7751cc3664980b2955bc3de24c026c3243da4d093ef05e55
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc0000f0000000f0000000f0000000f00000aa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033ff00ff0000000000ff00ff00000000e0000000e0000000e0000000e00000cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffee00ee00ee00ee00ee00ee00ee00eec0000000c0000000c0000000c000000f00ff000f00ff000f00ff000f00fff000f000f000f000f000f000f000f0ee000000ee000000ee000000ee0000ff00ff00aa00aa00ff00ff00aa00aa
  | 0, 2 => 0xff000000ff000000ff000000ffff000000ff000000ff000000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x6095e0570cc12a8ccd0814666140a30956051a92102a0660814663940a3314805
  | 6, 0, 0 => 0x20a095e0670e0a09587053420640e0a08186a0962061c1472818705148061c0c1281803304a05
  | 7, 0, 0 => 0x70504a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e000078007b80001e0001f19b356659567870e7e18661000007ffff800000180001f1e3c6079e67bffffe000000
  | 0, 1 => 0xfffff800007c00001ffffff1fbf767df77c0000000001e1ffff87fff8380fe1e07e1f1f80067c007c66cd5fffff9
  | 0, 2 => 0x3ff801ff83ff001ff801f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e1402f8a07baa541ea281f39b356659566870e7418661956affffffa9aa541aa281f5e3c62f9e67bfffff55d7f5
  | 0, 1 => 0x6a950000005400000aa280a7fbf76fdf77d28500aa281e156af8575f83aafe1ea7e1f7f9506fca07ef7efffffffb
  | 0, 2 => 0x2af8015f83ff541ffa81f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff49d6d
  | 5, 0 => 0xf4c6a53ec4941fe5b9ed7d4420ca0b611ea5c1f9
  | 6, 0 => 0xe1bfe3c066c2c4d1467828751c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50084200
  | 5, 0 => 0x841000010820000210400002008000084100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (21, 29), (21, 85), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 13, 20, 21, 21, 24, 24, 24, 25, 25, 25, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [28, 29, 28, 29, 85, 28, 56, 88, 29, 57, 89, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109, 88, 112, 85, 89, 113, 85, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [27579349555228, 27682361860152, 89168707084376, 83752287549792, 84890785439829, 89288500321365, 27716835106872, 92467715463196, 89168710802520, 27819260010584, 84856094079072, 27682357927992, 26612982175004, 84856094144864]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 3
  | 5 => 46
  | 6 => 124
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb06f9fd96dc241f94dcc0c06
  | 5, 0 => 0xfd6cad7ef6d895abf684b93eeda247d9ea556667de36fb95dae68a65da955c3dd56d8f54d18ee2b6d0bee35fc7cf434ec2831b7fbe07c43eb987fdb9b1b21da0a69115e8a663d73c97ed730f908e06e58f6d71b081f597a27d999eb47b31981978be709976124bb175a01cb76e17243b6a7bd9175b822fbf5a973a765746c9465408b38b5319f99e4f0e89cd4b9586253d1d8f6b32eac2472746cced1430c2401403fdac0ae4a1ea0963b3130374362001197b2900bd1eae
  | 6, 0 => 0x81bc14907fe7a4397df7bdbe7451403e731587a7731430b772169887704d92e66fc6b7e66f868d206e8678806cd05d226c33cb6a6bbe56de6b6a8dd46b67b747668cf683618300215e11e71a5cc4ad865b719aa55ae2ed6059897e245889470d57f79170554b31524f5118b4481fe8d647966a0c45c5aa034596fb2644bcb20b4406d36a3fe498da3e600d323cc3300e3b42634e3ab3b6093a24a2f5397ce6d237035b0b36046beb34ca3c1f349c05433312b03130e16dc230aaa9962e574ab92b192e3428894ab423d79c13230fc9072253daa82184be2c20e0c8c41a3d0cf51818d50e0fa4fddf0ea60ebf0aa630da0a89ffb008930b1b06a8ad4205e6eda1
  | 6, 1 => 0xffc21ea2ff3036b2feaf2b45fea1896dfbb3426ffa0dd59ef684b93ef391662bf334480ef23c4207efff03b6ef75c688eb97e42ee88cdf7de863d3c4e7c56f77e04a872de01d00f7dc29082cd7d784a2d7ca5fdad61221bdd3aa1b22d0bfe6c2cc8fa5d9c911c115c600064cc067124bbdfba902bdc46414bcc574f4bbf9d0d5b5cae217b4cbf2f7b3e63dffb36399ecb2eef805ac51a728ab927ca7aaf3836caa2f3cf5a8e289bea58da79fa418ba4d9ed4e4ef9d952cbd992ff0d6969d4bd6959baac0957376019245cfde90b8b1df90afef778c700fe18b63455085f13fbb8562927684f349fc83418e9483381569
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0619e8fe15f7ebed61221bdce189fc0cdd223a0cccb0285c3e03a50bcf88b7eab927ca7aa938d87a916c3b2a3933c6a90b8d5e98b63455082fe92577f48a6dc73bf584e7330ab097225d74b66f7d17c62c57de85c5491135588ceb150560ced4f5118b44962669d459f7b62328aca9e27f2bb8820e0c8c413fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88880000cccccccc888800033333333302000003333333330200000cc880000cc880000cc880000cc8800033003300330033003300330033003300ccccccccc0c00000ccccccccc0c000033333333222222223333333322222222cc000000cc000000cc000000cc0000033333333333333330000000000000000
  | 0, 1 => 0xc0c0c0c0c0c00000c0c0c0c0c0c000033333333000000003333333300000000c0c00000c0c00000c0c00000c0c00002222222222222222222222222222222200cccccc00cccccc00cccccc00cccccf030303030303030303030303030303000000000cccccccc00000000cccccccf3333333303030303333333330303030
  | 0, 2 => 0xcc800000cc800000cc800000cc8000033223322332233223322332233223322c080c080c080c080c080c080c080c0800330033003300330033003300330033cccccccccccc000000000000000000022220000222200002222000022220000cccc0000cccc0000cccc0000cccc00030202020302020203020202030202020
  | 0, 3 => 0xcc888888cc888888cc888888cc8888880003333000033330000333300003333cccccccccc88cc8800000000000000020202020202020203030303030303030c0c0c000c0c0c000c0c0c000c0c0c0033223300332233003322330033223300cccc000088880000cccc0000888800000000000000000003333333333333333
  | 0, 4 => 0x44cccc0044cccc0044cccc0044cccf3333333302030203333333330203020cc880000cc880000cc000000cc0000022222200222222002222220022222200cc88cc88c080c080cc88cc88c080c08302000003020000030200000302000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000303000003333000030300000
  | 0, 5 => 0xcccccccccccccccccc00cc00cc00cc0330033003300330000000000000000004444444444444444444444444444444602020202020202020202020202020208888888888888888ccccccccccccccce2223333222233332222333322223333cccc0000cc880000cccc0000cc8800022222222222200002222222222220000
  | 0, 6 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0cccf3333333333333333030303030303030cc008800cc008800cc008800cc0088033003300330000003300330033000000cc00cc00cc00cc00cc000000cc0000033333333202020203333333320202020000000000c0c0c0c000000000c0c0c0e2222222222222220000000000000000
  | 0, 7 => 0xcccccccc8888888800000000000000000220022002200220022002200220022cccccccc88888888cccccccc000000033333333332233223333333333223322cc00c000cc00c000cc00c000cc00c0033223322332233220000000000000000cccc0000cccc000000000000000000033203320332033203320332033203320
  | 0, 8 => 0x888888888080808088888888808080811111111111111110000000000000000ccc00000ccc00000ccc00000ccc000000110011001100110011001100110011ccccccccc0c0c0c000000000000000000000000111111110000000011111111cc00cccccc00cccccc00cccccc00cccf3333333333300003333333333330000
  | 0, 9 => 0x4444000044440000444400004444000333033303330333030303030303030300c0c00000c0c00000c0c00000c0c00033333333333333333333000033330000cccccc00cccccc00cccccc00cccccc033330000333300003300000033000000cc88cc88cc88cc8888888888888888880330000003300000033000000330000
  | 0, 10 => 0x33332222333322223333222233332222ccccc0c0ccccc0c0ccccc0c0ccccc0c33333333333333332222222222222222ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333333333333333333300000000cccccccccc00cc00cccccccccc00cc033223322332233223300330033003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x101c08040c14200406080804
  | 5, 0, 0 => 0x103828400a2070124014719022802981c442155060888400a38b84140147160234028e2254a0051c0450c26a38512160147050834028e220480050e3808a00a3808f1801470d182c028508284805
  | 5, 0, 1 => 0x1c4518400a20391080147050888028e0a1108051c8008c00a38f811a01410e0234028e0a0450051c10a9e00a382842a0147110828ea981c4421c52210a8900a3809b1801471a022802831c046005
  | 5, 0, 2 => 0x8a2424028e2204a8051c1420a00a394841401408d182402981c1420a5303808a24a3808a50014704149c02a61c4420051c1128a00a607011a3147011490028e0a28a005
  | 6, 0, 0 => 0x44b04142403001c4420a184d800e2228a0060c0010e2211080600388af143173001c1008d1801800e225820a00c00c0e221052d6003820a547803003020711083180081c4422c00c0038e2210500600ac7110828030030388960829800e082891e00c0071108295006
  | 6, 0, 1 => 0x60711082983001c45a8a1801800e225820d00c0088414b44806003888c42500300043888a280180081c1061e00c00711682860060060711022863001c4408a5801800e22cc50c00c00704022890060038b041478030064388841401800e2c1420a00c0071108318806
  | 6, 0, 2 => 0x4420a120183001c0450c3c01800e221050074c0018e22106006006071108310b00300871108298011022860900c0040e221090060038237187803001c44c841401800e220450c00c007011430039600388b8082803001c442371801800e2211b2c00c0070414b4f006
  | 6, 0, 3 => 0x100701143003001c4408a24018011083108900c007113e10500600607111430a3001c4420a00fd800e222961400c0071114305806003888a28f803007a388841401800e0828f0060c007110234600600f0711082803001c44d041401800e22ec50c00c0000e2210a805
  | 6, 0, 4 => 0x38884151003001c286143c01800e228020c00c0040e22116806004450c282403001d0450c3c0180181c4420a58c20711083004370008711083403001c4420a8401800e222861400c007041884f00600087041478030010388960801800e230450c00c007110a105006
  | 6, 0, 5 => 0x3888114b40300303820a1879800e082961e00c007111448a006006088414304b00221052c1201800e221054900c0040e22046006003888a192003001c44b01140180181c4420a18c0040e221238060038884140233001c4468c2801800e225821500c0074508286006
  | 6, 0, 6 => 0x4420d182403001c4424e1801800e225851400c0071102280306001050c3c240300003808d180140181c4420a24c0071108326806003a6041431cb001c1050c3c01800e0a1050c00c007112c110806003a5811430030030388841a31800e092850c00c0040e22100306
  | 6, 0, 7 => 0x3889f022803001c4408c42018011082890900c0010e2204500600388d0082803001c4452d280180001c1420a00a007041a30f00600007011448028056607110829800e221054f00c0040e2230a006
  | 7, 0, 0 => 0x1c4420aa83003801c4420c420180021c4420a00c20711082860071c469841430038e221050c3c01c00e221050060d48711082860070438884143003801c4408a18018711082860072e38884143002e7003888414b4030010388841801800e225820a00d4471108286007
  | 7, 0, 1 => 0x1d588841430038e984420a1801c00e221068c00c007041430f006004420a1824030e964420a1801c711082861400e007110828600630388841430038030388841431800e221052c00c388846c2860071d548841430038e221008a1801c00e222861400d0071108286007
  | 7, 0, 2 => 0xe225820a1801c00e221051200c388af08286007
  | 8, 0, 0 => 0x71108286006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0007fffff18000007ffff8181c000660007f800ff0007f87e3e00007ffff81c1cccd7fffff1a00000000007e0fffff80000000
  | 0, 1 => 0xe00007878601c000007ffff800e00007800001c1cccd6666571affffffffff81fe0f0e7878601ffffff800007ffe0f0e7ffff81f
  | 0, 2 => 0x600007f81cffd667fd7fb00f0c6078401bff00fff80781cff000000000001c00066000718ff0007f8007fc00c0c6060401a
  | 0, 3 => 0x1cccd666657fa00fff807ff8031cffd0000000000c0c7878601fe0f007878001f1cff0667f87fb1c0007f800718000007fffffff
  | 0, 4 => 0xe3fff99fff80700f0c7ffff81b1c000000007e01ccc06666071a00f0c667fd01b00000600000181f0f187879fe0e00007f80001c
  | 0, 5 => 0xfffff807f87e300ff000000000e33329999a8e500c0c6060401a1cccd7fffffff1cfffe67fff1b1c0007f8007f81c00066665718
  | 0, 6 => 0xe0ffff87ff81fffffff878601f00cc0006607e200000007f87e000ff0000007e000c0c7ffff81a1f0f1800007e01cccd00000000
  | 0, 7 => 0x1cccd000000001c00d660050181cccd7ffff8001cffd7ffffffb00f00007807e31cffd00000000ff0000000000000ffc607fc7fb
  | 0, 8 => 0xc0c6666501ae333280000000e0000780007fce300299802804e0f0e00000000e3332800000e500fff807fffe3ff0007ffffffc
  | 0, 9 => 0xe3000198000e4e0ffe7878601f1f000078007e0fffffff8007fcffff07fff87ffff000000007e01cffd6666571aff0007f80001c
  | 0, 10 => 0xffccd7fe657fefff0e7ff867fffffffe666571ae0ffe787fe7ffffffffffff80000ff07fffffe31cffd007f87e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbeeefffffff5af6faffffffb7f7d5546eaa87ff49ff02aff87eff6faffffffb7fbeeefffffff5a495502aaa87effffffd5557c90
  | 0, 1 => 0xe4f0e7878613f92aabfffffa40e45047828013f3cccd6666571ab6aafd5557810e4f0e7878613f6d554000005bff6faffffffb7f
  | 0, 2 => 0x6d5546aaa87ff7dffd6effd7ff64f0c6878413fb600fd5007810fffffd5557c903c4446622071aff5547faa87ff64d0c6868413f
  | 0, 3 => 0x7dddd6eeed7ff00aab80557800fffffd5557c9024c0c6868413fe4f047878013f7dff46eff87ffbe4447faa875a000002aaa836f
  | 0, 4 => 0x82aab91557800f6faffffffb7f7d5546eaa87ff3ccc46666071a74fad6effd37f645046828013f1b0f187879ec0f65047faa837f
  | 0, 5 => 0xfffffffffffff49ff000550480c33329999a8e524c0c6060411a3cccd6eeed77f3ceefe6777f1aff5547faa87ff3cccd6666571a
  | 0, 6 => 0xe4faff87d793fffffffd7d7dbf49dd02aee87ef49ff02aff87ef49ff02aff87efb6eaffffffb5a09050000004803cccd44445410
  | 0, 7 => 0xbeeefd5557c103400d44005010beeeffffffe50fffffffffffff49f502afa87ef7dffd44555490ff554550004906dffc6affc7ff
  | 0, 8 => 0x34c8d6666531ac333291112880ed5547aaa87ff8200291002800f6fafd555781041110000000a549ffbaaffffeffffffffffffff
  | 0, 9 => 0xc3110198880e5edffe787d65bf1b050078286c0fffffffffffffffff47fff87ffff5547faa87ff7dffd6677579ab600455000010
  | 0, 10 => 0xffddd7feed7fffff5e7ffae7ffffffff7777f9aedffe7affe7ffffffffffffed0dbffbffffffef7dffd6effd7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 25
  | 6 => 71
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5cb5e360
  | 4, 0 => 0x9584b74f8c793edb1616a3c6
  | 5, 0 => 0xfc367617f334480ef0d9c352e4f48643e3c7c834e01d00f7c6d0542ea313660c96c735168e60095a8dbbbca282804fca817e999b7f73c3867a62ea52789157ba76ef3e466e99d7ee6b67b74769dda05465010b5c4ec79145121787ad10b38c7c020dc463
  | 6, 0 => 0xdbd7da04d7432c41d5ff1043d059a9f2ce189fc0c812d1f5c3e03a50c3c59946bff9652cbe60291ab67c685db59ad30ab598b56bae2f43c7abdaa921aa938d87a843ace6a455e3d3a07f801a9ff5a59896a7afdc954d414492e15c9683c2cd9181c111387e417bfd7d6910797d33b5df79d3d5817831bc0d76eb40fe746d3b2273bf584e7330ab096fd08d8f6f59a2026accefa666438923663b838f5c5491135a72ab8553a46f21500a0f0c488d192b46e102343c5dacc6345f24ad328aca9e322b20f83178ef1d2c07dfb32a501cba29605de027f2bb882516073023fd6e6c2034d4b711f60a430fd7db610c33af110b3484ef0656eec804b6b3e704958a0f
  | 6, 1 => 0xf56a379cf476c5d5f21c4119f13fcd1be637040ae269e89ce15f7ebe
  | 7, 0 => 0xf0d71c25d19c27b9bdf274119b78a8689041d7e28bf79fb68b1f343287b8ef6b68cbee9b5d899d493979f2f73012a4f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40100
  | 4, 0 => 0x401004010040100
  | 5, 0 => 0x40100841018410140100841014010040100401000000000000000004010084101000000000040100841014010000000000008410140100000004010000000
  | 6, 0 => 0x2000020000000000000010000200001000000000100000000000000100002000000000100002000000000240100000020000200000000010000100000000020000000001000010000000002
  | 6, 1 => 0x100002000018410100002000000000100001000010000000000000000000100000000010000100001000000000100000000010000100002000000000200001000020000000000000010000000001
  | 6, 2 => 0x10000100001000000000000000
  | 7, 0 => 0x2000010000000000000010000100002000010000200002000010000200000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 124 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 124 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (20, 28), (22, 30), (22, 54), (22, 86), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 14, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 32, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [28, 30, 28, 30, 54, 86, 28, 56, 88, 30, 58, 90, 96, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 54, 58, 114, 54, 60, 116, 96, 98, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55087623183416, 85959917451360, 92582689781344, 28682634016796, 28923083382872, 92472027273244, 57287116208156]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 11
  | 6 => 54
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9f5f2e229748ccac741175aa5f28dc4c5441e0b646b6c43842a96e17230076e60a3ef7620545a8f5022c8dd0
  | 6, 0 => 0xf8bc6304f8b87f5ff20c0009f0a615cdef1d8f74eed5a2e6d53f521ed13923f7ccbbaca8bf1ea4f5b9965a73b82a80b4affe837badb1ba19ac45e05aabe7c392a91deb29a7c69533a757f69ba419e321a29f36c09f458d099151a8c790e8d0e18bba1d157ebd19ab7803080a72d879516554d610653b719e4f3ab7d23ffaa2fb3ff120033fbeb21a3391c0273225e66831349e7b2f2285752e62305c2cc3c1982c8154962b0886a529f9e92f2863fb7d233de51b1e7f40b41d8a736a17564313149880960eb9392b0b71c0cb0b71a2b90794ed70062913b1
  | 7, 0 => 0xfb022fceef1d8f74d37497c9d208be0ac9dcc0d19ea5623e989b57018ed503768afe4f4e74fd95827435522363fab46e635d6ed14900c2cb45cf79b5407e18383b20f4e134e3af2331348069183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000001410141014101410141014101410141000002aaa80002aaa80002aaa80002aaad5440000554400005544000055440000aa00aa00aa00aa00aa00aa00aa00aa014141414141414141414141414141414000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0x8888000088880000888800008888000000000000000000015555555555555556aaa80002aaa80002aaa80002aaa8000050505050505050505050505050505050022aaaa0022aaaa0022aaaa0022aaab54000001540000015400000154000002828000028280000282800002828000044444444444444444444444444444444
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00ab54015555540155555401555554015556aa22aa22aa22aa22aa22aa22aa22aa2505055555050555550505555505055552222222222222222222222222222222301010101010101010101010101010102820000028200000282000002820000055400000554000005540000055400000
  | 0, 3 => 0xa0a00000a0a00000a0a00000a0a000044440000444400004444000044440002aa02aa02aa02aa02aa02aa02aa02aa05544550055445500554455005544550000220022002200220022002200220023554000015540000155400001554000022222aaaa2222aaaa2222aaaa2222aaad5555555505050505555555550505050
  | 0, 4 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155555555555555555554000155540002aaaaa802aaaaa802aaaaa802aaaaa8055555050555550505555505055555050aaaaaaaa88888888aaaaaaaa8888888955555555555555554141414141414142aaaaaaaaaaaaaaaaaaaaaaa8000000000550000005500000055000000550000
  | 0, 5 => 0x2aaaaaaaaa802a802aaaaaaaaa802a8055554444555544445555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x710344051d00c2014e1ca08f5387343194710330051c308b014710318051c40c9014a24804051c318501440c20405
  | 6, 0, 0 => 0x73550c6018034320c04060071030880180007343180500734a20c01801da0c2200600e1c308815801cd0c264060181cd0d201801cd08f5c0600735608801801cd54324060070d420501801c308f140600e1cd0c24d803873430926
  | 6, 0, 1 => 0x734a08f01801cd0c2780600735d0c201801cd2485c0600735c0c201801c3248140600e1cd0c23d801d50c2140600728220501801cd54330060001ca08f01401cd0c26c0600734a09301801cd282480600734350801803873422176
  | 6, 0, 2 => 0x70885c501801cd088800600e1cd0c921803873550c260073424d701801cd0925c0600734831701801c309314060070c2485018038d0c2201600e1cd28221801cd0c87c060001ca24801401c320c14060075440c201800071030805
  | 6, 0, 3 => 0x70c264501801cd289200684734309201c01cd10308060070c220501801d60881406
  | 7, 0, 0 => 0x73432480187a0d0c220070073550c201801cd28220061cd9c308801c798d0c220071e534308801c038734308861e434308801c734308814078c734308801e11cd0c2200700734308f01873550c220071cd0e208801c01cd0c22006
  | 7, 0, 1 => 0x734221701801c3088140600734309301801cd0c2480600734320c01a91cd0c22007
  | 8, 0, 0 => 0x1cd0c22006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffc00003c3001e1803b00fff807ffc00c7000038000ff800ff0007f83f0f83c39c1e1c03ffffff800003fffffffe00000000
  | 0, 1 => 0x1c0000e00038e000001ffffffffff0007f8003ff07c3c63e1e3fc0e3ffff1fffc01c0000000000fc0e00007000000f0733343999ae3a
  | 0, 2 => 0xff00fff807c0f003ffe01ffffc31cffd0e7febfef83fffc1fff03fe3332f19994714030300181803a000000000000e00000000000ff8
  | 0, 3 => 0x1f0000f8003f038c001c60001c400ffc007fe3fec73fc039fe0ffbe3002f1801401380001c0000ffc1cfff8e7fff8ef83c39fffff03f
  | 0, 4 => 0xe0ffe707ff3fffffffffe000ffcffff07fff83fffffc39ffe1cfff1cccd7fffff8ebfffffc1e1c03fffffffffffc003fc001fe00003c
  | 0, 5 => 0xff07ffffff0fff335ff99affe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92aabfffffd24193c30c9e1827f00aab80555c001f5550faaa8fff49ff024ff83f3f93c39c9e1c27f6d554000002dbffffff25557920
  | 0, 1 => 0x3c4441e22238e800000daaa86dfff5547faaa3ffc6c3c6361e3d8082aabc1555c0012554092aa0fcfe45047228209fcf33347999ae3a
  | 0, 2 => 0xb600fdb007c0c127fee93ff7fcf7dffd3effebfff93ebfc9f5f27fc3332e19994714930304981823a645043228209fdb5550daaa8fff
  | 0, 3 => 0x1b0500d82836030c441862201c56dffc36ffe3ffdf7fd0fbfe8fff82002c10014003b5551daaa8fff3ceef9e777f8ebdbebffffff6ff
  | 0, 4 => 0xedffe76fff3ffffffffffffffffffff47fffa3fffffd79ffebcfffbeeefffffffaebfffffedf5fb7ffffffffffff6c2d80116c008030
  | 0, 5 => 0xdbffbfffffff7fff775ffbbafff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 2
  | 5 => 25
  | 6 => 59
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x967ae64a424ae746
  | 5, 0 => 0xff62b567f520bc9ef4ed73b0dbe03eb9d3661617c3ac09e0b8fd33bb9f458d098b25af0387be46b086bfa7a485674fb37b838dba69b40fc965ec214064804781582554dc5709ceb451965d2336bc37af2b0886a51d98f4c01d75d8c5112a494f0a5dbef5
  | 6, 0 => 0xfba11f5bfb022fcef0d81135eb1b77ace6641d04e630d416dd1fa5e3d935c62ed3864eabd37497c9d208be0acd2ce790cd239f1fc9dcc0d1b8444e32b4ef6a46b07a5041aee8a837a83d884ca61d5513a44baa91989b57018afe4f4e8870eb76870511b786a2d2a28329b9df78a8109f7829dace74fd958274da41bc721a0e6b71ceef96712011f866e4770a60d035ed60b214fe59c88df7572f81a655c3a7e7556cd20e4f1910f24968b54249292ca14900c2cb47d0e34d45a37942427ffe9d3238b51c313480692c0bc92f29bc494724ddc68920b6c2f51f376cbd1c041e2e17bcb80914e06d240114de3f
  | 7, 0 => 0xffa47019ce630649c4b9451abe7047f6afb03a38a6db651591edaff87d9312506b3ea21160b05f565f44859744996c482ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2884010025040200
  | 5, 0 => 0x80100001082040010040400200808008410000080202002104000040080000041000000000200200400004008000084100001082040010040400200808008410200000002002004000020080000401000000000200210400000208000040101
  | 6, 0 => 0x40000000400000000000000200000000002004000000000000000010000000200000000000000100000001000000020000000800000008000000200000000000000100000000000000010000000400000004000000100000002000000040000000c0000002000000000000000400000000000000100000003
  | 6, 1 => 0x4000000000000000000000000000000800000008004010100108200000000080000001000000020010820400000004000000080000001000000020000000000200800000000200000004000000040000000800000000000000200000004000000000000003
  | 7, 0 => 0x200000004000000200000002000000060000000000000018000000400000000000000080000001000000010000000400000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 54 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (15, 31), (20, 28), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 13, 14, 15, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 67, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [28, 29, 30, 31, 28, 29, 85, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 97, 98, 99, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [56191446555704, 30026908590168, 29786996299804, 84856060393056, 27716283414044, 56174333926454, 92587001460336, 58614210781269, 28682650859804, 82580131290200, 25491958161462, 85959934294368, 91375820676184, 58614209077333, 58390469811256, 85959864964448, 84856127765088, 92476338952220, 91358708112469, 81544638584160, 91376323999832, 25491928342582]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 11
  | 6 => 114
  | 7 => 641
  | 8 => 360
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe584e42fe50727fc730421693a95b07813032287414abeb6260c9594c6adc053ef10c831c65bebc13dab651
  | 6, 0 => 0x8cdb9e198a24bc84890e09fe82e3e5167f2a7f147edc18b579dd73d679c0850c7807fa4077a9adeb76627ef3756cf263751a681a745c7f216b5b43a669ed4be762a79e4c611f797e5e25c8d55ab452245927bf86591dcedc542e5c7551a063ae50d5b99d4eb2152b4a95909c4a219f0046fd14e243f64a553fd8b61e3e3b2c003aa3ae2038fa24833897c6ec3701c37132fdac7b32836c812e578f892d5f8d3f2b43fe1c2a1445be2a0271b72972f8c4280315b126e3e45a2684b6cc24bec3b021b6fc102180cd6b212762271f62e1ca1c638d8a1983283d176e0ed40e6dfcbe0d4e57c20998780c0995ad1e08f31af3044494c203d2b80b01b1e65200ab9fdb
  | 6, 1 => 0xfe723852fd4c7d1bfc97d010f8f3d0b4f3a8fe68eea3fda7e839ab62e445ac0ee2f4c0f1e1390b56e1063331df4548b4de1a64a8ddb95492dd418858dc57b2d2d9b989d4d89b6b66d8746a21d49c3f22d419404fd12d4ba0cfda8442cf073d60cea03bfdce1130d4cdb7d596c9de89f3c9c5960cc6a9fc81c11ed75ab8eec056b7af5fc1b7a18527b74c6d2db42429c2b031e78bb0234f19aed6d680ae1693e8ac35ae1dabc7e91aa9afed7fa76ec255a67a8fc8a2bbe3039c9de563994ec03b97d439718cf978fa
  | 7, 0 => 0x176dceee175e0d3117319cfa16f4d725161ca6fe15eb03f414f09fbe1471dec914019ef313cca60e133996d81335302c1234946b11b2c035117fd5db115b71501129b4bb10ffcc9c10f78126107ee1451063ffc61058ad200fa9733d0edb07d10e9ae28d0e6fa2b50e3120a60e150fb00d3044cc0cb1462a0bbde2d40ba052fb0b57091d0b37ca880ac3c2f00a15f3e709e815d9090b87f808b4d95c089a90f10858b50d07c502a806e6a5af05b0d54a059a1c97056a0a6705566afd05356f3f04c274a2049854cd0489a5ac045ad5920453a71603d7999b03747a5c03037fac02c3a51a02225ac90217f6ea0209e4530187ef9601844485015a83ea00957acb
  | 7, 1 => 0x327dfa05320abe7131ac721c3194afc0315b24cc30672346300cc5472fde5ea72f4f3ae72ee83a8a2e5488252e1b004c2de1a7bd2d46e0c92cc663a72c2916912bebff812b895bc02b7899f42b18875c2ae907422adb17f52a77c53e29e3487529af40fd29018c1128c747de28b5ac20289969d02839bed8282ad52b2772f399274f7f6c25b64e9e2579799f255e07d7251ff9a02457c97323daaaca233f98fe233bb589231151c22304fb0d22fa8dcb22340cba21af3d442174f9112039438d1fca32a51f0ebbb21efb0e661e2d3a7e1d5f1f341c98c68b1c135e181bff9afc1bf5e1041ace148f1a6f99001a689af61930386b18b17776184137a017f36915
  | 7, 2 => 0x4daf738d4d974eeb4cea2d1e4ca055284c5cf5284c44d5cc4c37c6724bf834c04be9b81f4afb74aa4a256f2949dd75b749dc933d49ba94ef498c6bec4968042248471d16483e998a47670017472c79c24684fd50466de167465258e745117b4044c5664a43716be3436df6ca435f33b6435ae090434e2aa44320f68d431e5fe6428bfec142870bdb4234e40241ee1c4e4141bd05406732c93f6881563f66c3a93f2e5e1d3e43a00d3dff59f23df1af803dc122773dbcd7213cbe34743cabcc2d3c8b15413c2cc8ec3bc6ce883b869eb03b0164463af7f12a39c4b5a9399d831b390150a337636a5e35541c5834c0a98033a1d4ea3315346132bdc416328181fc
  | 7, 3 => 0x6b7f01cc6b1685c86b0090816ab608506aacc3e16a34abbc69abe8076989366f6931d89668da98a768d99ab1684c9adf6819581967f50e07679932746747949566e9484065f834e66566451d62750143622c788561534d436113f808608204ad5ff310fc5f8e52905f57bf115f0410315d8126cb5d2ad4825c3e47cb5b128f205b0364165a9addfb59d3124059418e1e593190ac58fc3f3e57c60876572a366256d2f673566de42456522feb5644c5d0563011c7560b190655e5f96d556ef3b353f2f23453c3432c53b74a9a536a91e2533f520a530a146a5300cffb522f72ed50da0ef250662d4c502950cc50145d9c4f52bb704ee0995c4e04f6154db23411
  | 7, 4 => 0x80564e057fd1139b7f79c0247f01dd537ebd748f7eaf71887e836c017e6d32707e30875c7e0913087dd0fff87d71db577d58310d7d13eaf27cd4847c7c327ac27c24a0287be6b32d7bb9b36b7b22aca07ae76db07ab94d377a8277b17a43d354799058d5798cf91f7911f3f078b2141b77f2e21577c2d5b177311d347703b2f776f5b2c975f567b07536d6c274b5028c7480cfe8735aef777318b3507316891972fb2d8c72f1848772e1d64372cc7d5d72b1571272abb59471f0a60171b5cf0371b223f271483d0f713c407e710571fe70ec57cc70bbaed670b14818705a60a26f6568216ed11ed66e93a4626e6c0d696d79edae6cf638bd6cf2899a6bf1dd56
  | 7, 5 => 0x9b08f7629abc16a09a7afd2d9a552cae99c3a88c98e38b8d9886f9ef984822e49841accc96ec295d96c8486896a4174195f6876295ca15ba957cf3de9537cc969515b30c94a1bc9894750ca2945e343893cbe0d292cbdb9a92944bd59248a434923af0979162ab09913c4cbb912ca47d90faa97290e847ba8f6d02cd8ebddac68e8f31768e7adc4b8dc931fe8d47d5e18d289ce68c0fcc978b7186288b2d17828b10407b8a2888ea89ad79d2884a06e7883da61f883a1e2887ef607b87e2d2c087bc1b07875cc5a7875bae16848f9194847892e483fe0d7283134f6282cf094782c48793828287ca820bd9fa818950bd80e6c36080acc0b28090e31c806297bd
  | 7, 6 => 0xb16f9c72b08b28f8b032edd5afddf874af9c5338af750a15aecd5a69ad166f31ace65a85acc4bd5cacabc3d2ac5bd2c7abfc4c20aba21d90aa9420a4aa8b77f5a9f31830a9e134e3a9be5ca7a999d69aa92d13a9a8a6c1d8a8472532a82e5aaba7f51706a71f7285a6eefa16a6b712faa5ecd2b1a5894e32a55672b6a4c2c051a443ff5ca40160d4a3f43a8ba3e62296a2af6169a26ac3ada23c6f93a1d567b1a1c4a359a1b458e3a010f3e0a00986ec9ffc2c029ff356169f7181e09f56dc099f07a1fc9e88e1079e8267929e18a1319e176ecb9e0341399d6834e89d1e86679cf785229cbc98229c8253ef9c2a058a9c2486ca9bd8e9f99b86401d9b767365
  | 7, 7 => 0xcbaf31f0cb761153cb64243acad384d9ca3f92b3ca3cf40bc945605bc8fa492ac7adb006c7acca24c748471ec66d6c3bc5464492c537b917c52ebadcc5186684c470b142c4163a5fc398714fc2f55353c2c43e82c2c02331c285137dc22dd38ec1dcdf04c17e92afc1609695c05b6139bfc350b4bf83f7c1bf6b2baebe4758f3bdd57c3cbd3de92cbd339cbebcb84041bcb49530bc6486b8bc59c526bc21c0afbbc3745abb7fb36cbaae640cb94cd0e8b9375b9fb874fc83b72c1aa2b6a0808bb6065c84b5e996d6b5d52153b5b8f130b5af351fb530286ab50a61c8b42f5aa3b4098ec8b3dd09e5b32dd002b32718a8b29ba3b2b2433ca9b203ce36b1e2dbb3
  | 7, 8 => 0xec0c5124eb05f332ead1d72feaa5bfdce9f30323e984d8d0e8773174e734feb3e69d1a69e5d3c32de5abbc3ae575d4bfe4687303e3e5fccbe358905ce2ecde1be2df367fe280c325e13de105e1390b56e0e9f8b1e0e98e43e03e6615e02fe6a6de50faa1dde397fcdd455094dd17d239dc9f5b07dc4734e7dbbbd8b2db814537daa84752da05f54ed9c529f5d9b69e25d988d2ead969bdaed944bbf7d92a8695d8726130d72631afd600ba5dd5b7f70fd486754ad3c5372bd2f117bfd2ba8ec5d2b1965ad275bea4d240b5b8d2178536d1d3190cd16bcd99d0a2f2ecd045cd86cf007eb0cefcf6b9ce849c83ce18c81fcdb84aa7cdaf0638cd8d7ed0cd274301
  | 7, 9 => 0xff26c921ff1cf472fe097982fdd85e3dfd9c6aa0fd7d3f84fd44abd8fd0886c5fc5978d2fbccd141fbc92630fa88a085fa7ee474fa6d2ca9fa0eb0fffa06cc4ff8d54773f87f3635f874c9fbf86b858cf7fd7f57f7f60feef7e6c98af780c77cf76b5307f6d0cfe9f6bb2139f63f4bc7f5a78aebf54e4889f4c3c61ff4a67251f49bd194f4694b06f44badfaf447d024f43e8f12f3a93316f3667e36f3412ecff33dafdbf2fce8b4f2f19ae5f2daaa8af264f621f23e7812f1cff767f1b034b2f19ff405f0f0afddf0c8d92df06eead0efeb3a30efd50b66efc7191def63cd83eefe3d26eed2b9b3ee9b11ddee858cb8edfdd0efedb1d2a7ec8630b2ec1a5c24
  | 7, 10 => 0xff3a73d5
  | 8, 0 => 0x335439d732a3cb59326090e23158e5f730f8a76830672346304d10ac2f6adf782eeb9d9e2e33970b2d5db3a82d194d4a2d137bb42c54b4db2b18875c2a23fcd82a134ad9299e18fb28d3e307278bc2742603f20d24582c8423eb509b22643afd20d44a1520c162cc1dc4a91f1d29cf891ca7503e1c92f1f71b5611741a8e34071a69146e19cec221191da05117beeb921783eafc168f19c116410bfc15ecdf7b14e4c638144d75e413e03d4013d5d67113b0aa691363b45d13525e141344524f12621fea10cf47f7100ddd370d35e4690cf90b1c0c3965cf0b06093107e8d25007a8ecb807a4118e0703f3cf039fa6b5033360f901701e9d0163536b00274461
  | 8, 1 => 0x59e3bf545998ce0d595bcad858afec955627727b561caa3e55b56957551c322b5497707f535bbafb53580fea52f4ce404fd860234f18773d4ef8d9b44d2c78994c976bcf4c5c6bea4c52afd94bda97b44b7de2204b53c2cf4a80849f49d14abc493f1e6c48ecdfec48c49ed0488128734813172c4750e8494747e7a8454ab35b451c491b451304ac44542e9c431145a442b3a25d41cdcf1041bf3ebf41bedf3841579f7d4129e34b411db98440bb73743fa2db913f6bf1183f3c68383ea9d6383e70b6583ae77a16394fb8b438bf936638b598033878e26b38334b8d379bce513799a41a3758d8c136703f89360b2631352c5bc134a6bbf3348ca9593380ffa7
  | 8, 2 => 0x86b0ee8f84554d618379858d815e91d78028538a7f1aac2e7e29734e7dbe67387caee35a7b71e4607b6994847b4f81ea7adff66a7a897785799058d5796de2c7781bbe887761408c7665f6b47610422375ae762f73effae773d6544573c806ee726882b671e3484c712eded371246430705be07b703826c0702538916dc9ac696d7021b16c9dac1a6c7230226be59fe46bc50eb06ba28d866b6945db698745fb694327da691c354e687693c666a00faf6633c4bb65a3f96a65a07173648b31c7632f3cb56256236e6252acaa6176ff9361437d3a5fe8db155fcb7c025ed814615e46c38d5e2929975e10b92b5d220a4f5c6d87de5bbbe13e5b104e755abc8ed0
  | 8, 3 => 0xb78bf1b0b7304f88b6e81122b6ad522db3294770b2eae545b2de2e72b12b8a76b0ba412eaf890e33af54f230ae9e95c5aba938e9aba72f48ab155983aa2928b5a9167427a7a34756a6132c8fa53e5d47a5131d6fa4dddfcfa4d49b60a4c18116a4a1cf37a3d3bf86a2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f39d7dd3be9d5b548d9cf57c319c8471599c8387569c702a6a9c5450049b3bcf879af4a6149ac5a49b9a412a469a24df759a1ae87b999d40fd971b78fa96c7ac3d9570bdbb93ef512a9315886a926d21cf90f3b9b09016997d8cf5db518c2c63ac8bd5dd3d8a80765f8a4cadd0890870db88d05816873abcfc873a7812
  | 8, 4 => 0xdf333469deea97d0ded08536dba22175db9cc1d4da117184d92f797bd8bf007fd7e537bfd7db7475d7575791d64c5e49d5d1d8d7d56ac50dd4a2d4acd49761c3d4289873d35e22d2d303e22ad2353266d22a196ad1a4df00d170931fd134612bd0a58c92d051f780d040fdd5cfa4cb5dcf7e006acf2a06eacd1d64afcb64243acb56f0a8cb510693caa8a944ca247a61c95ae30ec954b4f9c8ddcc02c8382a7ac8056c20c78ef939c749d4ecc50d2899c4c3a943c4852277c28f7a3bc25b793ec24a4dcbc1c7c6d9c01f313fbe91cc00be9151c1bdbf2075bd29a123bceb6dddbac266c8ba7e2584ba6412eab91fb8a3b91eec95b8fca74cb8a6039ab7f3667a
  | 8, 5 => 0xff8781e4fe9888c1fe1aa226fd23babefc53be82fbfa4a8afbb7c077fba678c4faea3f8cf9eda84ff7e6fda7f7705476f6968bb6f617cac1f5fca222f5d284e5f5a78aebf589f083f43ab31cf3a764faf2d80fa1efd70c9eef56e089ee9ef714ee573222ebd29a6deb9773f1ea5ac554e8518078e7ab06f8e7a23e5ee60659a2e5439b84e4ee52bee3db6be9e3006fe2e152439ddfb16006dfae7212df7e4a35
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8ac905a35aa83b7fa904481bd8cbb457b867a8758823aeeab7be7163e6992b6f74d8b8bdc475dbbe836c21e2330be63352a92cbe429b90324227957f719d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffee0000ffee0000ffee0000ffee0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffffffff00000000f0f00000f0f00000f0f00000f0f00000ffffffffeeeeeeeeccccccccccccccccffff0000ffee0000ffcc0000ffcc0000ff000000ff000000ff000000ff000000ffff0000eeee0000cccc0000cccc0000ffff0000ffff0000ffff000000000000ffffffffff000000ff000000ff000000
  | 0, 2 => 0xaaaaffffaaaaffffaaaaffffaaaaffffffff0000ffff0000ffcc0000ffcc0000c0c0c0c0f0e0f0e0c0c0c0c0f0e0f0e000000000ffffffff00000000ffffffffffeeffeeffeeffee0000000000000000ffff0000ffff0000ffff0000ffff0000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000
  | 0, 3 => 0xffccffccffccffccffccffccffccffcc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000f0f00000f0f00000f0f00000ffffffffaaaaaaaaffffffffaaaaaaaa0f0fffff0f0fffff0f0fffff0f0fffffffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 4 => 0xffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffcc0000ffcc0000ffcc0000ffcc0000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00033ffff0033ffff0033ffff0033ffff0011ffff0011ffff0011ffff0011ffff0f1f0f1f0f1f0f1f0f1f0f1f0f1f0f1fffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 5 => 0xeeeeffffeeeeffffccccccccccccccccffff0000ff000000ff000000ff000000ff00ffffff00ffffff00ffffff00ffffefefefefefefefefccccccccccccccccccccccccffeeffeeccccccccffeeffeeff00ff00ff000000ff000000ff000000f0f0f0f0f0f00000f0f00000f0f000000000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xffffffff00000000ffff000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffeeffeeffeeffeeccccccccccccccccffffffff000000000000000000000000ffff0000aaaa0000ffff0000aaaa0000ffff0000ffff00000000ffff0000ffffff00f000ff00f000ff00f000ff00f000ffeeffeeffeeffeeffeeffeeffeeffee
  | 0, 7 => 0xf0e0a0a0f0e0a0a0f0e0a0a0f0e0a0a0fffc0000fffc0000fffc0000fffc0000ffffffffccccccccccccccccccccccccf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f00000f0f0f0f0f0f000000011001100110011333333333333333300ff00ff00ff00ff00ff00ff00ff00ffffffffffffeeffee0000000000000000
  | 0, 8 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff00330033003300330033003300330033ff00ff00ff00ff00ff000000ff000000ffff0000ffff0000000000000000000000000000111111113333333333333333ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffffffccffccffccffccffffffffaaaaaaaa0000000000000000ffff0000ffee0000ffff0000ffee0000fffffffff0f00000f0f00000f0f00000ffff0000ffaa0000ffff0000ffaa0000ffccffcc00000000ffccffcc00000000f0e00000f0e00000f0e00000f0e00000
  | 0, 10 => 0xf0f0f0f0f0e0f0e0f0f0f0f0f0e0f0e0ffee0000ffee0000cccc0000cccc0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0feeee0000eeee0000eeee0000eeee0000ccccffffccccffffccccffffccccffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaffccf0c0ffccf0c0ffccf0c0ffccf0c000000000555555550000000055555555
  | 0, 11 => 0xffffffffffffffffffff0000ffff000000ff000000ff000000ff000000ff0000ffaaffaaffaaffaaffaaffaaffaaffaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffeeffeeffccffccffccffccffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffffff0000000000000000ffffffff
  | 0, 12 => 0xffffffffffff0000ffffffffffff0000aaaa0000aaaa0000ffff0000ffff0000faeafaeafaeafaeafaeafaeafaeafaeaafafafafafafafafafafafafafafafaff0f0fffff0f0fffff0f0fffff0f0ffffafaf0000afaf0000afaf0000afaf0000cfcfcfcfcccccccccfcfcfcfcccccccca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 0, 13 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000ffffffffffff0000ffff0000ffff0000ffaaffaaffaaffaa0000000000000000ccccccccccccccccccccccccfffffffffff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000ffff
  | 0, 14 => 0xffff0000f0f00000ffff0000f0f00000ff00ffffff00ffffff00ff00ff00ff00cfcf0000cfcf0000cfcf0000cfcf0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffff000000000000fffffff00000fff00000fff00000fff00000ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 0, 15 => 0xf0f00000f0f00000f0f00000f0f0ffffffffffccffccffccffccffccffccffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccffcc0000ffcc00000f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f000000000f0f0f0f000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 0 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffffffffffaaffaaffffffffffaaffaa0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000000110011001100110011001100110011ffeeffeeaaaaaaaaffeeffeeaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaeeeeffffeeeeffffeeeeffffeeeeffff
  | 1, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffffaa0000ffffffffffaa000000ff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffffffffffffffaaffaaffaaffaaffaaffaa00550055005500550055005500550055cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 2 => 0xffccffffffccffffffccffffffccffffffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff
  | 1, 3 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffccccffffccccffffcccccccccccccccc000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 4 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffffffff0000ffff0000ffff0000ffffffccffccffccffccffccffcc00000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 5 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaafff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00f0f0f000f0f0f000f0f0f000f0f0f00ffccffccffccffcc0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000
  | 1, 6 => 0xffff0000ffff0000ff000000ff00000000330000003300000033000000330000ffff0000ff000000ffff0000ff000000ffffffffffccffccffffffffffccffcc0000fff00000fff00000fff00000fff000000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0fffafffaffaaffaafffafffaffaaffaa
  | 1, 7 => 0xffaaffaa00000000ffaaffaafff0fff0ffa0ffa0fff0fff0ffa0ffa0aaafaaafaaafaaafaaafaaafaaafaaafffff0000ffff0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffaaaaffffffffffffaaaaffffffffffaaffaaffaaffffffaaffaaffaa
  | 1, 8 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000ffccffccf0c0f0c0ffccffccf0c0f0c0f0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 9 => 0xffffffffffffaaaa0000000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaacccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffffffff0a0f0a0fffffffff0a0f0a0ffffffccffffffccffffffccffffffcc
  | 1, 10 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcf00000000555500000000000055550000ffffffffffaaffaaffffffff00000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffccffccffccffccf0c0f0c0f0c0f0c0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000f
  | 1, 11 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffcfcfcfcfcfcfcfcfccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffeeffeeffffffffffeeffeef0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffaaffaaff00ff00ff00ff00afafafafafafafaf0000000000000000
  | 1, 12 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000ffffffffffffffffffffff0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff00ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f
  | 1, 13 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffccffccffcc0000ffccffccffcc00000000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccfff00ff00ff00aa00ff00ff00ff00aa00ffffff00ffaaff00ffffff00ffaaff00aaaaffffaaaaffff0000000000000000fffa0000fffa0000fffa0000fffa0000
  | 1, 14 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0ff00fff0ff00ffffffffff00ff00ffffffffff00ff00ccccffffccccccccccccffffccccccccfffffffff0f00000fffffffff0f00000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000000000000000ffff000000000000ffff
  | 1, 15 => 0xffff000000000000ffff0000fffafffafffafffafffafffafffafffa0000000000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffffffffffff0000ffffffff000000000000000000000000ffffffff00000000ffffffffffffffffff00ff00ff00ff00000f000f000f000f000f000f000f000f
  | 2, 0 => 0xffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000fffffffffff0fff0fffffffffff0fff0
  | 2, 1 => 0xf0f0f0f000000000f0f0f0f0fffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffffffffffffaaaaffffffffffffaaaaffffffaaffffffaaffffffaaffffffaa0f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ff
  | 2, 2 => 0xf0f0f0f000000000f0f0f0f00000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffffffffffffffffffffffffaaaaaaaafffffff0fffffff0fffffff0fffffff0
  | 2, 3 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x102c0208801424020a85000a12080080e13509040041100280c20020380141e08070180aa04058381a00502030040700281016070500141208038180aa040180802005
  | 6, 0, 0 => 0x90080e2b0a0018082a148180a0060207c04111400184e04130081c06602048040e06801808121280822006020940424028018080207014460060207c040711001808120f8084200602080160e03001808030f8083c0060202c3a06028018380405818360060d0640e06028618080b070182e006
  | 6, 0, 1 => 0x782c1c06028d180833058380c0060784810070301580802038180a3260e010620e030018340b038180a1860e0104a02070018061f0101c28006020c04a020700180802038bc50006020b81c0602801808261681c0c0060d0081c0602861808120581c1a00602048042c0f001808250101436006
  | 6, 0, 2 => 0x90080e350a001808030f80822006020cc4a0203801808030101c7800602094043b02801808120101c7400613870080b07019808120383472006020483e02038e186e0b070180a0061381016060286d824021b0180a006020a81c060280180802038d4500060907c04110a00180812010d43c006
  | 6, 0, 3 => 0x230080e0602801808030101c8a0061b9100e060290d84c020701828006020945a0702801808030f8081c0060204804072100184e04188380c0560202c1c062080188004058380c006020484a021f801834021d8180a186138104a02070158083e010f00a0060202c1c3d0280182430080080e006
  | 6, 0, 4 => 0x200c9c020380180812010386a0060202c1c06001358084c0f8080e0060202c960602801816060286c28006020080e0d14001808122480822006020483e02240018084a010380c00602048040d0f0018080b148180a0060204804112280180803248080e0060200c3e022400180802238180a006
  | 6, 0, 5 => 0x48081c06028d1808300b0080e0060204804072b00180812010180a556020483e021f801808260101836006020080e542980180852128081c00602144040e0280184e040187c04076020489c02088018080b07018a00061b8089e060290d8080b070180a1860e02c1c060a00180808070180a006
  | 6, 0, 6 => 0x2048600200801808120101c1400602048b402038018080b0714c0a0061b82c0e060290d80859010380c0060482c0e06028d18080b03014360062009c080b0701982402038180a5860209404070286186e02070180a436188380c050a00184e040907c04116020483e022b80184a020701428006
  | 6, 0, 7 => 0x1382c1c060285180812270080e136
  | 7, 0, 0 => 0x10245c03014725b70009c0812010180a1b700010241f011940e007000102419030143c0070001004070319050007000102402318182e007000102402031883c007000102402308143c00700010040703014501870009c08120101cc006700070085f0101c0c43700048160602878280070001004070291450007000700407030a02800700010240e03014bc00700010245d011700c5b7
  | 7, 0, 1 => 0x105a630301450007000102402039ac0a00700010240203078a0007000103207030145000700010ba02030785000700010245d3501c0c007000486e02070180a00700010240203818d200700010be0b038180a4370002c0e06028a028007001a02402038180a0070009c08120101c0c17700070081203818bc0070019c08250101c0a007000080e53028a0280070009c0812330080e067
  | 7, 0, 2 => 0x102402038180a7270009c08710101c0c05700010241f0101ce0007000100407030a0a0007000000831070180a006000103e020385c5000700010241f011bc0e0070003c080b070180a0070009c0820090080e0670009c0812011b80c0570009c3804090081c067000100c050f0e4500070009c082d038180a28700010da02070180a007000000825010380a00600010240203078006c7
  | 7, 0, 3 => 0x10ee0b038180a007000080e060b8a02800700010da0b038180a00700010ec07030145000700048601f0101c280070001024023a8143c007000483e0207014280070009c0812058380c05700010242d070180a00700010044f030145000700010241f0101c22007000486e0b038180a00700010241f0101ce800700010241f0101c004d7001cc0812010f00a007000100407030a0006c7
  | 7, 0, 4 => 0x10247d070180a00700010245d010ec0c007000102463030147200700010247c0101c0a00700010240203190f6007000700812011e80c00700010242d0394c0a00700010241f0101cc8007001cc0479030145000700010245d0118c0c00700010241f0101c0a187000107c1f0101c0a00700070241f0101c280070009c38040902c0e0670007008121681c0c007000102478038180a007
  | 7, 0, 5 => 0x10340b070180a0070003c245d0101c0c3470001024820f8080e007000102402070f40a007001004e04090080c1e7000102402032043c0070009c0802030143c28700010240203a00a600700010243b030147200700010046303014fe0070004804070319028007000102426010183c00700010247e0101c0a0070019c3402038180a18700048040703014281870004804070291428007
  | 7, 0, 6 => 0x9d0c04090080e067000102402030150a00700010241f0113c0a00700010240203014f6007000110802038180a007001004e040101c0c28700010241f0101d060070003c24070301472347000483e100101c0a0070019c3419038180a0070004832070301428007000104c02038185000700048ba020307828007000102433038187200700010241f0101ca000700010240b031903c007
  | 7, 0, 7 => 0x48044f03014280070001024020701882007001000812010380c007000004e04058380c05600010248a3e81c0c00700010040e030145000700048040703050006c700010240b038f40a007000102444278180a00700010be5d0101c0c437001740407030a02800700010242d038182e0070009c08120101c0c8970001004074401450007000480c050f0e428007000102487010f00a007
  | 7, 0, 8 => 0x10240b03818820070010008120581c0c00700010248c0101c0c0070009c08120f8080a1e70009c08122e8081c06700010240203a2c0a007000486e5d0101c0c0070009c0812128080e0570009c0812010ec0c0570001060030f8080e0070002c0e0e03014280070009c08120118c0c057001cc241f011e40a00700010be070301472437000102402298143c0070001c0c051c8a028007
  | 7, 0, 9 => 0x9c2402030143c147001004e040907c04077000102402030152400700010da0703014720070009c081f0101c0a2870004804070301522007000103e023181450007000102490038180a0070009c0812070180a3970009c08121881c0c0570009c0812198080e067000486e07030147200700010da5d0101c0c007000102402030151e0070023808120101c0c007000102407030151a007
  | 7, 0, 10 => 0x9c04070301450147000112c02038180a007000484c02038182800700010240203a540a0070007008120101c7800700008c606028a02800700010240244014f600700010245d1681c0c0070001024020305c3c0070001024300101c780070009c38040901c0c3970001024030f8080e0070001004074a01450007000102402038192600700010160e030140043700010240203204f6007
  | 7, 0, 11 => 0x104012010183c0070001024070301538007020240407070180a008000102419038180a1870009c0812038180a5e7000105a0602878500070001004074d814500070004804074401428007000102444070180a0070001004070301534007000700812012203c00700264040703015300070001024300f808220070001024970101c0a007001004e120101c0c1470001004060286c50007
  | 7, 0, 12 => 0x10240b03014f600700010241f010900a0070009c24370101c0c057000104002038185000700010046e030145000700010049f03014500070007008020701850007000102406320787200700010245d3e81c0c00700010240b440143c0070007008122201c0c00700010e202030143c0070019c3402070180a007000113c1f010380a007000113a02038180a00700070081201018f6007
  | 7, 0, 13 => 0x10240203818c40070001024071e814720070019c340b038180a00700010160e03014500070009c08a4090080e067000102402518143c007000700812058183c007000480407298142800700010040e298145000700010245d0101c7a0070001004075101450007000104c02038380c007000102402032843c007001cc080b070180a00700278040e03014280070001024020381940007
  | 7, 0, 14 => 0x100081203818720070017c6e02038180a4370001024020329c3c007000100407030154c00700010241f0101c2e007000101607298145000700010241f01014360070000008030f8080e0060009c241f0101c0a1470001024a50101c0a00700010045c03014505b70009c08121681c0c05700070080b038185000700010242d318180a00700010160e03014280070007008020394c50007
  | 7, 0, 15 => 0x115002038180a0070001040120f8080e007002180812010183c00700010241f0127c0a0070007008120f8081c00700010240207018004d7000103e2d038145000700010241f0101c001370004804070305c2800700010040e0305c50007000102402258180a007000104a0203814004370004804060286c280070009c081201018c81e70001024300f8081c0070001024070310472007
  | 7, 1, 0 => 0x70240207018280070001024b00101c0c007000102402038195e0070009c08120101d5c0670001004072985c500070021808020381850007000b40e06028a028007000102402030155a00700010244e0101c0aac700010be0b070180a007000102402038195600700010240203aa80a007000102402039d40a0070001024020307912007000480407030155234700010244a0101c0c007
  | 7, 1, 1 => 0x10245d012203c0070007008120101c8a00700010240b039d00c00700010240b03818004d7001c4040703014280070001016070305c5000700010040e030156400700010165c070180a0070000008120f80822006000102402070180a1870001024300101c8a0070001162070301450007000100407032245000700010240b3781c0c00700048046e0301428007000102402070148a007
  | 7, 1, 2 => 0x102408038180a007000102402038190200700011182d03818500070001024880287872007000102402038156c007000116a02070180a00700010245d01018f6007000102419070180a0070001004630301450007002d024490101c0a0070001004070301566007000102425010143c00700048160e030142800700010240251814f60070007008120101c0c18700010241f011700a5b7
  | 7, 1, 3 => 0x103e02028785000700010ba02070185000700010241f3501c0a00700010240b03818c80070003c2402030143c347000102406029ec720070007008120c81c0c007000104a02038145000700010160e030140034700048045c03014285b700010043b030145000700010240b038180a187000102431030143c007000102433010183c0070001004b7070180a00700070240b0381828007
  | 7, 1, 4 => 0x1016075e0180a0070001024025d8180a007000080c050f0a0280070019c340703014720070003c04070301450347000101c06028e4500070001062070301450007000106602038185000700010245d012e80c0070007008120307872007000102430248080e00700010240207018006c7002e40802038185000700010240207018a00070001170120101c0c0070019c345d0101c0c007
  | 7, 1, 5 => 0x118207030145000700010240b278180a0070009d8004090080e0670009c08120101c78057000480407030517e007000100e53028e45000700010240602878bc00700010240b03818a000700070080b038380c0070001024be0101c0c007000112e2d0381450007000102402038197a007000700807030e4500070007008120113c0c00700010be02030143c43700010ba020394c50007
  | 7, 1, 6 => 0x160e03014280060001024c50101c0a0070009c0812010180a7b7000103e160101c0a00700010248a0101c0c007000486e02030143c007000102452128080e007000102402620180a0070001024510101c0a007000480407032242800700010241f0118c0a007000100e06029785000700048047903015860070009c0812012200a1e700218240203818280070009c0812013080e067
  | 7, 1, 7 => 0x1004e04090081c067000102402038198c0070001024330f8080e0070009cce1a0101c0c0570009c0802070180a287000102426010380c007000dc040703014500070009c3804090080c1e700048046303014280070009c08122201c0c05700010da02030143c007001cc240b3c8180a00700010da2a038180a0070000008120101c6a00600010241f010ec0a007001cc0871010180a007
  | 7, 1, 8 => 0x483e0202878280070009c0812058180a1e700048ba02070182800700010242d030143c007000100e060b8e4500070009c38040101c0c28700010246f0381872007000484a020381428007000481202038180a3470019c34021d8180a00700048043b030142800700070080231818500070003c241f0101c0a3470001024660101c0c0070001190250101c0a0070001004070331c50007
  | 7, 1, 9 => 0x9c080b038180a28700010245d0101c0c18700010040703330500070001024020381996007000481c06028e4280070001016630301450007000486e02038180a4370009c08020394c0a28700048620703014280070007008120101d100070001004070332850007000102430270080e00700010046329814500070001024073a01872007000102407030e4004d70032408120101c0c007
  | 7, 1, 10 => 0x1004d1030145000700010247d030143c007000102407031907200700011a002038180a00700010be44038180a4370001024020714c0a0070007008120101c0ccf7000102407030147218700010240b03a200a007000100463070180a007000702407030e428007000119c120101c0c00700010240203b340a007001004e040902c0e06700010be1f0101c0a4370007c0407028a028007
  | 7, 1, 11 => 0x9c08120f8081c05700010240203a8c0a007000486e1f0101c0a007000480e06029782800700010fa0703014500070001024021e8143c00700010240203819aa0070035008120101c0c0070007008120101ca60070001004063207850007000101202070180a0070017c04070301428437000104a02038380a00700070089e010380c0070001004070334c5000700010240203b480a007
  | 7, 1, 12 => 0x826010380c006000102407030e4a000700010040757018500070009c08120101ce80670009c38040907c040770001004071e8145000700010245d0113c0c00700010da1f0101c0a007000486e44038180a0070009c0802038182e2870009c0812011bc0e06700010240b0394c0a0070009c08121807c0407700010e2022e0180a0070001004630305c50007000113c0b070180a007
  | 7, 1, 13 => 0x70081201018360070001024d90101c0c007001cc245d011e40c0070009c08120101c0a4570009c38120101c0c1470001024020307800d8700010241f010040a007000102402031043c007001000812010183c00700010241f1681c0a007000102402070182e0070001024d7038180a00700010244f03014720070009c2402070180a14700010120b038180a00700010240203b580a007
  | 7, 1, 14 => 0x10241f011903c00700010240b0301436007000104012010380c0070009c240b038180a1470036c08120f8080e0070001024020394c2e007000485a070301428007000105a0e030145000700010040703104500070010008020381850007001cc247903014720070001024021d8180a18700010247e3e81c0a0070009c08120101c0c6470001004da03014500070001024020e8180a007
  | 7, 1, 15 => 0x9c08120101c0c5070004804063207828007000102402318180a0070009c085d0101c0c287000105a0729814500070007008710101c0c0070009c0812030143c39700010ba0231818500070001024191d8180a007000700812011b80c00700010241f3e81c0a00700070082d03818500070009c08120c81c0c05700010240203819b800700010240b038182e0070009c08122e8080c1e7
  | 7, 2, 0 => 0x102407440147200700010240703015be00700010240203b780a0070001004071e014500070009c080b038380c0570001004074014c500070001024026e8143c007001004e040901c0c3970009c080703014722870009c08120113c0c05700010245d0101d100070001040120581c0c00700010240b4f8180a007000700812058380c00700010248c1681c0c00700010c606028e450007
  | 7, 2, 1 => 0x10240703015c200700010240b2e0180a5b700010240203015c05b700010245d0101ca600700010241f0101c820070019c3402030143c007000100406029ec500070010008120f8080e007000113c5d010380c0070009ce612011e40c057000102444030143c00700010048802878500070004804075701828007000700812011700c5b70001024020381446007002e408120101c0c007
  | 7, 2, 2 => 0x10240207019120070001016e4070180a00700010be02278180a43700000080b03014360060001004530287850007002180812010380c0070019c080b070180a007001002402038182800700010240203819c60070001024072981472007000102402710180a0070007008020307850007000113c0e0301472007000105a070305c5000700010880703014500070001024971681c0a007
  | 7, 2, 3 => 0x1024520f8080e007000103e25010380a007000003804058380c00600010245d010183600700011180203818500070009c245d0101c0c1470009c08120101d1005700010da02148180a00700011d05d0101c0c00700010040703015ce43700010240203819cc00700010040703015ca00700010160703014fe0070009c0812130080e06700010160602878500070009c0802318180a287
  | 7, 2, 4 => 0x10240203bb00a00700010241f01014f60070004804071e014280070007008127581c0c0070001024070305c720070001148120101c0c007000102430128080e00700011d4120101c0c007000100407030a000e970001024060286c72007000102425010380a00700010242e038180a0070007008120118c0c0070009c24070301472147000483402038180a187000486e02278180a007
  | 7, 2, 5 => 0x9c080b070180a007000480488028782800700010240203078004d700010245d0127c0c00700010240b318180a0070009c08120101ca6057003b408120101c0c057000102431070180a00700010ba2d0381850007000102433010380c0070001004060b87850007000700812128080e0070009c089e010380c057000700812010ec0c0070001024023194c0a0070001024300f8083c007
  | 7, 2, 6 => 0x104012038187200700010240b1d8180a00700010249f0301472007000700812070187200700010046f0381850007000480406029ec28007000112e0203814500070007008121881c0c00700010601f0101c500070019c341f0101c0a0070001024ef0f81c0a007000103e02070145000700010242d038180a0070001024ee0101c0a0070007008120f8083c0070003c2402070180a347
  | 7, 2, 7 => 0x3c240b038180a347003cc080b070180a0070000008120101c1a00600010be02070180a43700010040703015e4f170001024330581c0c007000081c06028a028007000102402030143c18700068040703015e0007000102402028788a00700070240203078280070001004073a0185000700070081f0101c500070004888070301428007000113c31070180a007000100407030a0004d7
  | 7, 2, 8 => 0x1004077a01450007
  | 8, 0, 0 => 0x10241a2e8080e0600400008120101c0c05738020007302048040e0301401000020483e02039e40a0080001024f6010380c05004000085f090089e0602802000040101c0c0514260010005a010241f0101c0a0080000008120101d5c0600380008120581c0c050010e000000204804071e81400e007a8480407030142800800010241f0101c78050040000004091f40e0602801c001c0204804070300087000020480e060287872008
  | 8, 0, 1 => 0x2782402038180a1400400008023181c0c051400200004090080e0602bc801000020080e06028a0005b80007008120101c0c2800400008120d01c0c051c80200004090081c060285001000138102402038180a1e8000102402038180ac3004000e61c0204804070300200027078102402038180b000338483402038180a0080000008120101c0c41003800089e0907c040702802000002001024020381800e0002048040e0301450008
  | 8, 0, 2 => 0x19c0802038180a28004000082d0101c0c0514002000042f848040e0301401000000102402440143c0070009c08fa090080e0602c000ce04090080c050f002000000204804071e01400e007a81024f9038180a008000004e040901c0c051cb80008120581c0c050a002000040902c0e06028a00100002048040703015f0008000004e0409174040703380008127b808b8060280200004090080e53028a00100039810240b038180a008
  | 8, 0, 3 => 0x10be120581c0c0500400008120f8080e0522802000040901c0c051c800870000e01024022e01c0c00800000ce1a0101c0c050038000004010380c0514001c0004093dc040e0301401000020483e0203814005b8000003804090080c1e00380008122e8080e060010e00004090080e060b8a00100002048045c070180a00800070085f090080e060040004e040906804070301600000020480406029ec00e007d8102402038180a008
  | 8, 0, 4 => 0x9c0802038180a2800400000040581c0c0514001c00120101c0c050a3fc0100002049fc5d0101c0c0080009c0812010180a1e00400000040101ca60514001c0004090081c060280069000020480407030156400800010240b2e01c0c0500400008120101c0c0570002000120101c0c050a000b700013810240203bf40c058000000812058180a1e003800001c020080e0614001c001c02049ee0203818010001381024fc0101c0c058
  | 8, 0, 5 => 0x1024024f81c0c050040003804090080e0e0300200004091740407030a0010000204a0202038180a00800010240b038180a001a400008120f92404070280200067020483e0203814010000204804075e0180a0080001024025b81c0c0500400008120101c0c05548020007302048ba020381801000800102402038180a0080019c085f0101c0c050040000812350080e060280200004092d4040703014010001381024f90101c0c058
  | 8, 0, 6 => 0x10040703014507f0040000004090080e7403001c00000e010241f0101c00e0000010240203818004d700010240703014721400400008120581c1c060280200000020080e060b8a000e000001024023781c0c0070000008121807c04070038000902090081c060280200067090080e060285001000020480e06028e4500080000008120f8081c0500380008122e8080e060a00200004090080e0602bc0010003981024070301472008
  | 8, 0, 7 => 0x10be122e8080e0600400000120581c0c050a001c00f50e0102402038180100007810040703014500080000008120101c0c640038004e040907c040702802000047b9c4040703014010007a8102402070180a0080000008120101c0c050c38000004090080e0522801c00000e04804070305000e00078102402030143c0080041008120101c0c050040000012010380c050a001c010302048040703014010000e01204120101c0c008
  | 8, 0, 8 => 0x8120101c0c0036380008122e01c0c051c802000000204804070314000e0000010ba0203818500070009c08120101c0c050a40000004090180a1e1c801c0004091383e0203814010000204a0a02038180a0080009c08120101c0c0514400008122e808b80703002000042f8480e06028e4010001384804070301428008000102402318180a2800400000040917404060f001c0027398102402038180b000020080e060287850008
  | 8, 0, 9 => 0x1024070301472001a4000ce04090080e060286200004090080e0602bfc01000022782402070180a008000120412011b80c0500400008120118c0e0602802000040906804060287801000020480406028780109800010245d0101c0c001a403c08120101c1c0602802400000202c0e0e0301400e00020480407030161000800048040703014280083c0000004038180a3914001c000002048044f0301400e00024182402038180a008
  | 8, 0, 10 => 0x9c0812011700e0602c0001e120101c0c050a002000044f04816070301401000020480e0e0301472008000004e04090080c050f3800ce04090640e0602802000270217c2402038180b00002048040602878f600800010241f0101c0a1e00400008122e8080e0e0300200004090240407030140100002068040703014500080003c08120f8080e0500400008120581cf206028020001c0227824020381801000001cc24023c8180a007
  | 8, 0, 11 => 0x10242d038180a280040000012038180a390a001c00047c8080e06028a0010008587008120101c0c00800000245d0101c0c140038000004090080e8802801c0004090080ee4030140100002049f202030143c0080000080270204804070338000812168080e0602802000001381004070301450e001381024f70101c0c0580001214122e8080e06004000000409098040703001c000002008c606028a000e00090080e060287828008
  | 8, 0, 12 => 0x10245d0101cf2060040010cf50204804070300200027024082402038180b0000009c08120f8080e05700010240b038180a002dc000be121b8080e060280200004090080e0602c3001000020080e06028a0004380007008120101c0c002dc0004e04090080e0e0301600004091c4040703014010000001024020394c0a00700000089e010380c0500380008120d07c04070280200004090080c050f0008700002048fa02038180a008
  | 8, 0, 13 => 0x19c3804090080e060040002402038180a148780200004090080c050f0a00100002278245d0101c0c008002183804090080e060040000812013901c0602802000040101c0c0514001e3000000102402038182e007000000812010180a1b0038000812039e40c051c802000f30204804070301401000338102402070180a008001cc0812010180a1e0040000027090080e0602851c010e0e01024020381801000868102402038180a008
  | 8, 0, 14 => 0x2640802038180a280040000004388080e0602801c00040101c0c0514050010000001040120101c0c007000000812011b80c050038000004090093e0602801c00000e01024020701800e0033810240b038180a00800010241f0101c0a0021c00000041681c0c0514001c00048804804070301401000093e404070301428008000113c12038180a390040000812010180a1e0a002000277a8102402038180b0003981004070301450008
  | 8, 0, 15 => 0x1cc08120f8080e050040000812011700c050f00200027022782402038180b00002049de02038180a0080001226120101c0c05004000085f090080c050f002000270e010240203818010000001024022e0180a5b70009c08120101cf20602c00008120f894040702802000000e010240b0381800e00138102402070180a008000102402038180b120040002402038180a140010e0000002048160e0301400e008887008120101c0c008
  | 8, 1, 0 => 0x102402030143c001a40002402038180a280a002000047b8080e06028a001000022782431038180a008001cc2402038180a1400400008120f8080e050a002000040901c0c051c800b700002008b807030145000800010241f0101c0a280040000004010180a1e14001c0004093dc04060287801000798102402070180a0080009c08120581c0c0500400008122e8080e060016e000042f8080e06028a001000024502402038180a008
  | 8, 1, 1 => 0x102402038180a7b004000ce040917404070300200004094640407030140100002049f802038180a00800010240203c600c050040010c04091740407030020000f02048040e030140100000000080b070180a0060001004070301450001a40000812010180a1e8b802000040101c0c05790a0010000204a2c5d0101c0c0080045408120101c0c050040000004090080e0644801c00004301024020381800e000217c2402038180a438
  | 8, 1, 2 => 0x10be122201c0c050040001e040902c0e0602802000048104804060287801000020490e1f0101c0a0080000008120f8080a1e003800000409174040e03001c0004091dc04070301401000021b42402038180a008000100407070180a28004000085f0907c04070280200000020484a020381400e000001024021d8180a0070019c0812038180a390040003804090080e060f0020001c0781024020381801000000102402318180a007
  | 8, 1, 3 => 0x3d40812010180a1e0040000002038180a280a001c00127b8080e060285001000020483e020381400ac800048045c038180a14004000001c020480e061c801c0000090080c050f05000e00024080407030145000800000081f0101c0a2800380008c80907c0407028020005f090080e0602850010000003c2402038180a347000000812070180a3900380008120581c0c050f002000000204866020381800e00020483e022e01c0a008
  | 8, 1, 4 => 0x86d0101c0c0500380008120d02c0e060280200000138102402070180ae00000486e02038180a00700010241f0101c1c05004000ce0409008760602802000040900a36070301401000024682402038180a0080009cce04090080e0602c001ea040101c0c051400200027020480e06028e40100000010240703014bc00700010241a010380c0500400008120f8080e05000d20002702048ba02038180100000010be02038180a437
  | 8, 1, 5 => 0x26408120101c0c050040001e04091740407030020001c02049f2020381801000810480407030142800800000241f0101c0a14003800002702048160703015c00044f04804060287801000024782402038180a0080000008121681c0c050038000802039e40c05140020011d020480407030140100002049f202070180a0080047008120101c0c0500400000270e010240203819c00120101c1c06028500100002049ec02038180a008
  | 8, 1, 6 => 0x1cc08127b8080c050040000004090080c640f001c000f020480e06028e40100002048040e0301400438001cc0812011700c0500400008122e8080e060f002000044f0080e06028a0010000247c2402038180a008
  | 9, 0, 0 => 0x102402070180a007338102402038180a00802048040703014005b8022782402038180a0080204804073c8180a0087a8102402038180a0080004804070301428007024082402038180a00800010241f0101c0a007020480407070180a0080204804070301400348000100407030145000702049ee02038180a00802048045c038180a008000102402030143c0070217c2402038180a008
  | 9, 0, 1 => 0x2048040703014280080204804070301450008398102402038180a008020480407030140043802049f202038180a0080009c08120101c0c057020483402038180a008000102407030147200700010245d0101c0c007020480407030143c008078102402038180a008138102402038180a00800010240b038180a0070007008120101c0c007
  | 10, 0, 0 => 0x102402038180a007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf001fe01fc3f003fc03f0000fff87e0f0f0f1807e1e1e1e67e07e3038e666666ae38ccccccab8e38d400000000007fffffffffe0000000ff800000038ff0000000fffff00000ffff0000001fffe007ff803fc007f807f00000ff00f00003f1fffffffffff80000000000000000
  | 0, 1 => 0xfffffffffffffffffffff00000078000000001f8000000000007fc03fe7e7e7ee03f0f0f0f33f03f181ff000000001f80000001ffff80000000000000000000000fff00007fc000000007e00000007e07e03fff8000000ffff0000000000000000000000000000000001ffe000
  | 0, 2 => 0xe39fffffff8e33ffffffe38e37ffff000000007e00000007fffe000007f807e00000f000f00003fdfffffffffff80000000001ffffff0ff9fffffb800000000000000007fff0000001fffe0000007ffffc00007f807e0e000ff00f80003fde000000000001f87ffff98000000
  | 0, 3 => 0xfc1ffffe300fc3ffffccffffc787ff00ff01e07fe01fe07fff8003c000000000fc000000000003fe01c733333357ffffffffffc71c6a0fffffffffc0ffffffffffff00780000000001fffe000000000000000000000000000ffff003ffc001fffc00000000000000000000000
  | 0, 4 => 0x3ffffffffffffffff871c0000001c7180000007fff1803f0000000003f00000003ffff01e003fc03c07e007f80780001ffff03fffffffff03fffffff00003ff803ffffffe3807ffffff800007ffff807f81f1fff00ff07fffc0201c733333357fffe666655c71c6a
  | 0, 5 => 0xff9ffffffc0fc3c3c3ccfc0fc60000000000000000000007ff80000007ffffff0000fffffffffc01e1ffff3fff781f87878799f81f8c0ff9fffffb80fc3c3c3ccfffff78000000000000000000007ff8003c000000000fc000000000003fe00003ffffff80007fffffe00000f
  | 0, 6 => 0x3fffc00000000000007ff00ff01ff801fe01f87ff80003fe7ffffee03f0f0f0f33f03f180000000000000000000000000000e380000003fffc000000e38e307fff00000000001ffffff800003c0007f800000000ff00003ffc01e1ff3fffff771fe7ffffddffffef
  | 0, 7 => 0x198019838003300320000ff57fe00000001ffe00000007ffffc03f0787878c03f0f0f0f33f03f180003fc03c000007f80780001f8ff0000000003f003fc03f0000ff878030000023f81e1e1e1981f81cffff80007ffffff0000ffc003fe01ff3fffff700000000000000000
  | 0, 8 => 0xf00001fe03ff00003fc0f000ff80000ffffffffffe000000000003fc0f8000073fc0f00000cc0000e00003fffc0000000000001ffe000fffe0000000000000000000000078030303023f81e1e1e1981f81cc38e666666ae38ccccccab8e38d41c733333357ffffffffffffffff
  | 0, 9 => 0xf001fe01fc3f000000000000ff87fffffffffe07e1ffffe67fffe3c38e666666a000000000000000001ff00000007fff8000001ffffe0f0000000003f000000000000ff8071c0000001fffe0000007fff180000000000003f0fffff30000000000000000070000000000001fe0
  | 0, 10 => 0x1fe01f83f003fc03f0000ff787fc000000007e00000007e07e03c007f807f003ff00ff03fffc0001ff000000071fe0000001ff1fe00fc1ffffffc0fc3fffffffc0fc787fccccccd5c7f99999957ffffa83f07f8078003f0ff00f03ffff1fe38cccccca8000000000038e395
  | 0, 11 => 0xffffffffffffffc000000fffff87fff0000001fffe0000000007fc038e7fffe6ae38cffffcabfff8dffffffffffffe007f807e0001ffff001fe01fc0000000000000000007fcfffffdc07e1ffffe67fffe3c38e7f80660e38cff00c83fff8de000000000000000000001ffffff
  | 0, 12 => 0xfffe0000003fffffffffffffff8071c0000001fffe0000007ffffc038e7fe67eae38cffccfab8e3fde1fff33ff37f1ffe67fe5ffffc6af001ffffffff003ffffff000fff87ff0000001c7fe0000007fff1803f0787878c03fff0fff3ff03f1800033003307e007f807e0001fff
  | 0, 13 => 0xe3999999abfe33ff33fae38e357800ff00001f801fe00000007ffffff8000000ffff0000003ffffe01c73ffff35000000000000000000fc1e1e1e300fc3c3c3ccfffffff800fffffe00001fffe007ff803c3ffe67fe6fe38ccccccabfff8d400000000007fffffffffe00000f
  | 0, 14 => 0xf0000000003fffc000000000ff80000ffffffe0001fffe007ff803c3ff800000003ff0000003ffff0000033003307e007f807e0001c6af001fe01fc3ffffffffff000fffffffffffffe0000000000000003fc000000000fc000000003ffffe01ff3fffff771c66666655c71c6a
  | 0, 15 => 0x1fe01fc00003fc03f000000787e0fffff1807e1ffffe67fffe3c0007fff8000000ffff003ffc01e1f83ffffc601f80000001ffff800ffe00000000ffc000000fff0007800cc00cc1f801fe01f80007fe80000000000fc00ff00fc00000000003fffc0780007fff81fffe00f
  | 1, 0 => 0xffc1ffffff3ffc3fffffcffffff871cffffcd5ffffffffffffff1bc3ff807f80f03ff0000003ffc001fffc0000007e000000001fffff0f0060000044700c000011000008071ccccccd5c7f9fffff771c71a83ffe66666ae3ffcccccabfff8d41ff3fffffff1fe7ffffffff1fef
  | 1, 1 => 0xffe00000000ffc03fc0ffff000071c0000001ffffffffffffff183fff80007f0ffff0000fc0003fe01c73fffffff1c67fffffffffc6f0fc1e1e1e300fc3fffffffc0fc7871cffffcd5c719ffff957fff1bfc7180001951c7300003540007201fffc3ffc781fff87ff9fffff8c
  | 1, 2 => 0xfc1ffffffc0fc3ffffffffffc7f8000000001fffe0000007ffffc03f0787ff8f03f0f0fff3ff03f180003fc03f800007f807e0001f8f0e3999999abffff3333ffe38ffd07ff00ff01e07fe01fe07fff8003ffffffffff00000000003ffffe00003ffffff80007fff801ffe00f
  | 1, 3 => 0xf001fe01fc3f003fc03f0000fffffffff00fe1fffffe01f87fffffffff8000000ffff0000000003fe1fffc0003ffffff80007fe001ff00fc1ffffffc0fc3c3c3ccfc0fc60000ffffffe0001ffffff800003c0007ffffffffffffffffc00001e000000000000007fffffe000000
  | 1, 4 => 0xe3999999ab8fff33ff2fe38e350000ffffffe0001ffffff800003c3f07ffff8c03f0fffff300000001c733333357fffe666655fffffa0fffe1e1e300fffc3c3ccffffc607e0fff0ff807e1ffe1fe7e07e3c3ffe67fe6fe38ccccccab8e38d41c7333ff37f1c6667fe5fc71c6a
  | 1, 5 => 0xe399999fff8e333333ffe38e350000ff00cc1c001fe019000071bc3ff807f80003ff00ff003ffc0001f83ffffc6000000000000000000e3999999ab8e33ffffffe38e3787e0f0f0ffe07e1e1e1fffe07e30000000000000000000003fffffffffc0000007fff8000001ffe000
  | 1, 6 => 0xfffe00000000000000000fff000781f0000001f81e00000000001c00000000000ffff0000003ffc0001f83ffffc67ffffffffffffff8f0001fffffc00003fffff0000007800000ff01e000001fe0780000000007fffff00000fffffc3ffc01e1c73ffff357fc67fffff5fffc6f
  | 1, 7 => 0xe39ffff9a80000000000fffe378000ffffcc1f801fffff87fff1bc3ffe66666fe3ffcccccbf8e38d5fffc0000007e000000000001ff0f001fe01ffff003fc03ff000ffff800ff00cc1f801fe01900007ffc38e7fffffffffffffffff8e38de1c73ffff357fffffffe55fffc6f
  | 1, 8 => 0xe39fffffff8e3333332ae38e3578e3000000038e60000000000e400007f8078003f0fffff30003f1fe003fffffffe007f807e0001fff0ffe01fe03c0000000000fff000071ccccccd5ff19ff99fd71c7ffc0007fff8000000fffffffffc01e1c733333357ffffffffffc71c6a
  | 1, 9 => 0xffff99999a80000000000000000071ccccccd5ffff9999957fff1a83fff87ff8f03f0f0f0f33ffff181c73ff33fd71c67fe67f5c71c6ff1c6000065400000000000001c80000ff00fe1c001fe01f800071bc0007f80660ffffffffffc0038dfffffffffc67ffffffff99ffffff
  | 1, 10 => 0x1fffe0000003fffffffff00787e0f0f0f1807ffe1ffe7ffffe33c7180000000000000000071c7201c73ffff357fffffffffe0000000e3999999ab8e33ffffffe38e3507e0fffff180001fe01e00007e3fc007f807f0fc00ffffffc003ffffffc000007ffff800001ffffff0
  | 1, 11 => 0xfffe0001ffffffc000000000ff807e0ffffffe07e1e1e1e67e07e3c3fff87ff8f03f0f0f0f33f03f181c73fffffff1c66666655c71c6f0ff9fffffbbfffffffffffffff7f800ffffffff801fe01f80007ffc38e7fffe6a0000ffff003ffc01e1fff33ff3780000000000000000
  | 1, 12 => 0x3ffffff000007871ccccccd5c7ff99ff97ffff1a83fffffffff03ffffffffc00001ffffffffffffe000000000001ff00e3999999ab8e3333332afffffff800ff00fe1f801ffffff8007ffffff8000000ffff0000ffc003fe0000000000001ff807f81fffe000
  | 1, 13 => 0x1fffe003f003fffff0fff00787e0000000007e1ffffe67fffe000000000000fffffffffffffffe01fffc3c3c781fff87879ff81f8c000199980000003fffc00fff005071cffff001fffffffe007fff1bc38e7ffffff00000000000000001fc700000007fc60000001fffff0
  | 1, 14 => 0xf001fffffc3f003fffff0fffffff800ffff001f801fffe007fffffc0007fff800fffffffffffffc01e1f83c3c3c601f87fffffff81f8cf0000000003ffffffffff000ff87fffffffffe0001ffffff800003c0007ffffff000000000000000000003ffffff8000000000000000f
  | 1, 15 => 0xfffe00000000000000000fffff87f1cffffff5ff19fffffd7fffffc0000000000fc00ff00fc0003ffe00000000007fff8000001fffff0fffe0000003ffffffffff00000000000000001ffffffffff8000003ffffffffff0000ffff003ffc01e1ffc00000781ff800001e000000
  | 2, 0 => 0xffffffffffc00000000000000007fff0000001fffffe01f87ffffc3fffffff8000000ffff003ffc01fffffffffffffffffffffe001fffffffffffffffffffffffffff007ffffffff001fffffffe007ffffffffffffffffffff0000000000001e003fffff87ffffffffffffffff
  | 2, 1 => 0xf001fe01fc00000000000000fffff1cffccff5fffffffffff1c7ffffffffff800ffffffffffffffffffffc0003ff80000000000001ff0ffff99999abfffffffffffffffd7fffffffcd5ffffffff957fffffc3ff807f80f0000000000000000000000003ff800000007fe000000
  | 2, 2 => 0xffc03fc0f0000007ffffffffffc719ffff957fff1bffffffffffffffffffffffffffe1ffffffffffffffff807e1ffffff0001fffe003fffffffc00fff00780000000001fffe0001ff8007fc3fffffffffffffffffffff8e38d5fffffffff87ffffffffe1ffffff
  | 2, 3 => 0xfffffe01fc3fffc000000fffff87fffffffffffffffffe007ffffffc007f807f0ffffffffffc000001fffffc03f87fffffffffffffffffffffe01fc3f003fc03f0000ffff800ff00fe1fffffe01f80007ffffffffffffffc00fffffc3fffffffffffffffffe007f807e0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf249fe01fc3f243fc03f0249fff97e0f0f0f184fe1e1e1e67e07e3078e666666ae38ccccccab8e38d5124aaaaaafffffffffffe9249007ffaaaaaa83bff5555540ffffffa249ffff000924bfffe007ff92ffc927f807f0fc90ff00fc0927fffffffffffffc925555557f249240
  | 0, 1 => 0xfffffffffffffffffffffdb6da079245500541f920aa00a0124fffefff7f7f7ffb7fafafaffff83f99fffd5555507fffaaaaa81ffffff4492aaaa0012495555400fff25fdffe54545416ff4a0a0a07f07f33fffaaaaaa0ffff55555036db6819b6ffffeafedb7ffffd7fffe4bf
  | 0, 2 => 0x1e39dddddff8e33bbbbbfe38e357fff5555541fffeaaaaa07fffffdc927a807a02490f000f00927ffeedb5555550000000000016db6ff7ffbfffffba0922aaaaae9249207fff5555541fffeaaaaa07fffffdc927f807e0ec90ff00f80927fff124aaaaaafffffffffffe924900
  | 0, 3 => 0x6fd3ffffe31bfd7ffffccffffdf86db00ff01e06de01fe07edb0003edb2a802a0feda5500500927fff3e7bbbbbbffffffffffffd75d6a0db755ff57c0dbeabfebfdb600044920000001fffeaaaaa02492401124ffff8004925ffff003ffc97fffffffffffc925555557f249240
  | 0, 4 => 0x1b6d55555406db6dfaf5d5555441d75aaaaa807fff3fdbf4aaaaa806ff55555503ffff7fe493fc03d07e487f80780493fff902d55555fe402aaaaabf0000204002aaaaabe200555555f800000236d807f81f136f00ff07f6d80013e7b3333357fffeeeeed5d75d6a
  | 0, 5 => 0x3ff9fdfdffe9fe3ebebfffe0fe666db5555001b6deaaaa007ff92fd124ffffd5f4925ffffaffffc97e7ffff3fff7d3fd7c7d7dffc9fcc7fdbebebeb09fc3c3c3ccfedfffa249ffff000924bfffe007ff92ffc927f807f0fc90ff00fc0927ffe0002aaaaaf8000555557e000000
  | 0, 6 => 0x8925555557fffffffffff4924804249aa55aa1f921fe01f84922401ffefffffeea7f8fafafbbf93f99124aaaaaafc925555557e0000009f3c8888883fffd555540ebaeb57fff555554124940000004924901124ffaa8004925ff55003ffc97efff7fffff777fefffffddffffff
  | 0, 7 => 0x7249ba01b83b243740360249fffffed5555541ffeaaaaaa07fffffebf97d7d7dfb7fafafaffff03f18c483fc03c036487f80780493fbff249fe01fc3f243fc03f0249fffc0020000022b00e0a0a0880d80ceedb00007ffb6da0000ffc003681ffffffffffc925555557f249240
  | 0, 8 => 0xf248ab54abff24156a94f249fffc4920000001fffeaaaaa0249240240b0000073900a00000cc0000808927fffc002492ffff801ffe4bffffeaaaaa82492800000092492020010101000900a0a0a0000f80ce7cf777777ff3ceeeeeeff8e38d43c7333333577deeeeeed5df7dff
  | 0, 9 => 0xf249fe01fc3f243fc03f0249ffffffffffffffffffffffffffffffe7cf777777f924aaaaaafe082081fffd5555507fffaaaaa81fffffffb6dff55ffffb6bfeabff249fffefdf5555441fffeaaaaa07fff7fc240555550c6ff5fffff31249200e49154015076482a80280493fff
  | 0, 10 => 0xf249fe01fc3f243fc03f0249fffbffd55555414ff0a0a0a07f27f33c927f807f09125aa55ac124a4807ff151515073fe2a2a281ff1fee2fc1f5f5f7c9fc3ebebfffc0fc63ffddddddd5dffbbbbbb57fffffdbf4ffaaf806ff5ff55f03ffff7ec1844444400000000000028a295
  | 0, 11 => 0xfffffffffffffffffffffffffffddb600005416db40000a00006d017aeffffe6aebadffffcabfff9ffffffffffffff6d7fd57ff6dbffff249fe01fc24002a802b00009207ffffffffffffffffffffffffffd7aeffaae60ebadff55c83fff9ff124aaaaaafc925555557e4924bf
  | 0, 12 => 0xfffffffffffffffffffffffffff8f1c4444441df7aaaaaa077df7fdf9e7fe67eaef9cffccfab9e7ffe3f7f33ff37f1f7e67fe5ff7dc6af249ff55ffff243feabff249fff8fdf4455441c7de88aa807df71a8bf9787d78f27fff0fff3ff4bf18241330033076486e806c0493dff
  | 0, 13 => 0x9e39dd99debfe73ff33fae38eb57924ff00541f921fe00a0124ffffffffffffffffffffffffffffffebd77ffff35410455554552490402fc1e1e1e309fc3c3c3ccfc9fdffb6dfffffe1b24bffff587ffdbfc7aee66ee6ae38ccccccabcf38d5124aaaaaafffffffffffe924900
  | 0, 14 => 0xfb6caa00a83fffd5555406dbfffa249ffffabe924bffff5ffff92fcbfda82aa8027ff5055503fdbf192413b803b87e487f807e0411d6afb6dff55fffffffffffff6dbffffffffffffff249555555fc924903db6aaaaaa0fdb55555503fffffefff7fffff771e6777775de79e6a
  | 0, 15 => 0x154015400002a802b000000077fbfffffbfffffffffffffffeff36dffffd5fdb6fffffaffffc97edfa7ffffc637fafffff99ffffbf0db600aa0000dbc015400db60007924ff00fe1f921fe01f8124fffe0005500550fc90ff00fc00012008927fffc07a492ffff81fffe4bf
  | 1, 0 => 0xffdbffffff3ffd7fffffcffffffefdfffffeffffffffffffffff7fc36d807f80f036f00ff03f6d8001fffd5555507fffaaaaa81ffffff8004000004440080000110000000f9ceeeeedddffbfffff775d75a87efe66ee6ae3efccddcabefb8d47ff3fbfbfff3fe7f7f7ffff1fee
  | 1, 1 => 0xdb601fe03c0dbc03fc0fdb60006fdfffffeffffffffffffffff7feedb00007f0b6da0000fc0003680bd77ffffbff5d6fffff7ffffcff2fc1e1e1e309fc3c3c3ccfc0fc66fdfffffefff7dfffffdfffff3fe8510000195145200003540006005fefc3ffc793fff87ff9ffedf8c
  | 1, 2 => 0x6fd3fffff7dbfd7ffffffffffdfffff5555541fffeaaaaa07fffffcbf0787d78f27f0f0faf3ff03f184483e803e812487d007e0481f8c1e3999999ab9e7333336ae38eb502490055000024a00aa006db0001db6aaaaaa000000000002db6dfe8927fffc002492ffff801ffe4bf
  | 1, 3 => 0xfb6dff55ffffb6bfeabff249fffffffff55fe1fffffeabf87fffffffffaaaaaa0ffff5555503fffffe649000015012480000280001b402fc1f5f5f7c9fc3ebebfffc0fc60000000000000000000000000002249555555fffffffffffd2492000002aaaaaf8000555557e000000
  | 1, 4 => 0x1f3d99dd9bf8fbf33ff2febae354492aaaaabf249555555f8000001bf4fffff8c6ff5fffff336db6003c7333333577deeeeeed5df7dff2ff7e1ebe309fffc3d7ccff6fc617e0faf0fb84fe1f5e1fe7e07e307efe67fe6fe3cecceecbfcf38d43c7333bb37f1c6667765fc71c6a
  | 1, 5 => 0x1e399999dff8e333333bfe38e352904ff00cc1d101fe0190124f3fc36d807f800036f00ff0036d8000dfa7ffffc6012055555192492001e3999999ab8e3333332ae38e3517e0f0f0fbe4fe1e1e1fffe07e3000000000000000000000092497ffffd5555507fffaaaaa81ffffff
  | 1, 6 => 0xfffeaaaaa836dbd555400fffb7fc81600000412014000000000010336daaaa800ffff5555503ffdb7fdfefffffeffffffffffffffffbf000155555400002aaaab0000000000000aa01e00000154078000001124ffffd504925ffffac3ffc97fbd77ffffbd7fdeffffff5fffdff
  | 1, 7 => 0x569aaaaa8800000000000b6da7feb4dffffee1fb6bfffff87fff7fc7cf666666fe3cecccccbf8e38d5fffd5555507f6d2a802816dbffff249fe01ffff243fc03ff249ffff924ff00dc1f921fe01b0124fffe7cf777777ffffffffffffaebad5bf7fffff357fffffffed5fffdff
  | 1, 8 => 0x1e39dddddff8e33bbbbbfe38e3550a2000010028a40000200000c01ad07fd578c6ff5fffff31b6ff7fe493fc03f87e487f807e0493fff049200aa00000000000009240000f1ccccccd5df39bb99b573cf7fd124ffffd5f4925ffffaffffc97e3c7333333577deeeeeed5d75d6a
  | 1, 9 => 0xffffffffffe492aaaaabf9249206fdfddddcd5ffffbbbbb57fff7fcbf4f87af8c27f0f0f0f33f93f183c73bb33bd71c67766775c71c6a2040000020000000000000001000904ee00ee1c101dc01d810471ab6cb7fd577fffffffffffdb6fbffffffffffd67ffffffff99ffffff
  | 1, 10 => 0x4493fffe0012497fffc00fff25f97e0f0f0f184febe1ebe67e97e3183088888800000000000051452bbf7fffffbffffffffffffb6d9401e39dddddff8e33bbbbbfe38e3537e9fffff18dda1ff55e65b6feffc927fd57fffc90ffaaffc927ffffffd555557ffffaaaaa9fffffff
  | 1, 11 => 0xbb6c0001ffedb680003ff000da017e0f0f0f184fe1e1e1e67e07e30bfdf87ff8f27faf0faf3ff93f183c7333333571c66666655c71c6affffffffffffffffffffffffffff924ffaaffff921ff55ff924ffff7effffff7fdb6fffffaffffe9fe3f7f33ff37c125445545f249040
  | 1, 12 => 0xf1ccccccd5c75b99bb9575d71a8249555555f024aaaaaafc000001ffffffffffff6d7fd57ff6dbfff1e3999999ab8e3333332ae79e7ff924ff00fe1f921fe01f8124fffeedb00007ffb6da0000ffc00368000000000000092802a800924000
  | 1, 13 => 0xc493ffff543f6d7fffff0fff6dfb7e9fffff18dfebffffe67fffefc00000000006db55555501b6db7e5fcbc3c3c793fd787879ff81f8c4493fffe0012497fffc00fff25fefdfffff441fffffffea07fff7fc78e777777f8208aaaaafe082081fdf55555507fdeaaaaa81ffffff
  | 1, 14 => 0xf6dbfffffc3f6d7fffff0fffffffb6dffff541fb6bfffea07ffffff36dffffd5ffffffffffffffdb7e5f83ebebef93f87d7d7fff81f8cfb6dff55fffffffffffff6dbffffffffffffff249555555fc924900000555555f0000aaaaafc000000000000000000000000000000000
  | 1, 15 => 0x76daaaaaa800000000000b6db7fff7dffffff5ff7bfffffd7fffffc00000000006c905500500925b7e000000000036daaaaaa80db6dbffffffffffffffffffffffdb6da000000000000db6aaaaaa02492403ffffffffffdb6fffffaffffedfe12480000078125000001e000000
  | 2, 0 => 0x76daaaaaa8000000000009249207fffff55fe1fffffeabf87fffffffffffffaa0db6fffff003ffedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff541fffffffea07fffffffffffffffffffffffffff6db681fffffffffffffffffffffffffff
  | 2, 1 => 0x7248aa00a800000000000249b7fffbeffeeffffffffffffff7dffffffffffffffffffffffffffffffe649000015000000000000001240fffffffffffffffffffffffffffffffffffdd5ffffffffb57fffffc36d807f80f024a00aa03e49000000000002af8000000057e000000
  | 2, 2 => 0x924015403c0dbc03fc0f4920007fffffffffff7dfffffdfffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffcdb7fffe003fffffffd40fff6df8000000000049200000a00002403fffffffffffffffffffffefbed5fffffffff87ffffffffe1ffffff
  | 2, 3 => 0xfffffeabfc3fffffd57f0ffffffffffffffffffffffffffffffffffedb7fd57ffffffffffffd24b681ffffffffffffffffffffffffffffffffeabfc3fb6bfc03f0b6dffffdb6ff00fe1fffffeabf836dfffffffffffffffffffffffffffffffffffffffffff6d7fd57ff249b40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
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
  | 5 => 7
  | 6 => 179
  | 7 => 1334
  | 8 => 818
  | 9 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa216591efad294e6d5ab92763e8f71d43bb6e5841b85bee1a167c1e
  | 6, 0 => 0x63fc6c7563f02ef9627d5091608204ad601bba915fcdf01b5f6d305b5f54cd005efb1e735e5b84b95b27d3295aeddb8d5a25e7a756654e8f55befaee557fcab5546cde844fc08e324f26c2714d94b71748ee9a254766e57444080a7c43ccb4614268dc25421fec923f896b333eada9b83e7c43e13d2ad4bf3a8991fa37ed0a313725b6ad34984dac34661643314d61d030f0c62130a2fbab2dcfa2bb2bd70ed529cdc8812964e0a228dc724e26e6ca121e69c2a71db37a461cf44840196429e2194644c418a2966f1798ac2813756ccb136fa961129a21710dffe04f0daa05f30bfc75700a8f18f109e22f0d099d46b0089d18870709ff5e05be174f03f6fb95
  | 6, 1 => 0xb5c54178b418eed9b3d276a7b38130a8b33b56ebb2a7c5bdb0b3bbc1b0a9ffb0aff4697fae289a93ad966e43abf5c3cca8f6d2ada8bfde4ea87b7224a71133d7a42c5297a1d140959bd598649abcd2dd9988d884984294fa97ec637e96804915946049a79438680493f671c6939c78089150a6078ff00cab8e1052fb8d4ecbcd8a9f9c2b8a3b499b895c6f85882dbbd886ca1f7a857082498410627b82a4a538814c6a8b80fea0157d782c7c7ce52d2e7bde85057b5697a177f27dea77612cc274283ac0739221a972fb2d8c7292d57d719ebb4f6f0268e76ec567116d2d7b036ce433bb6c2878966ba6a15b693190ee6917a08a6765fec867260517643fd24f
  | 6, 2 => 0xff269b00fceaac35f76cd841f58f1f61f1b8e5eaedcb8aa4eb881b05e960ffe6e8f18595e7152042e536a1bee4cd6dd7e47fa361e371fc05e2cd317de08d4bfce04bb115e043ab3cdee0c75cded79aedde9ee946dafb4095d9722417d96da44fd88192fbd76ca183d63c2847d46c06e5d27cb8bed2466a5dcee46636ce1f9fa8cae70214c93cede5c9088578c8382a7ac7868c8cc7713245c75b8147c6fce4e7c69217b8c1dc8805bea48092be4dc048bcd38fe8ba7ec252b97344f4b9578a06b7ede1d0b7b30ad2b5db8346
  | 7, 0 => 0xc451f2e0c33e2950bb16cc90b802fe30b5397580b4e86960b4deaeb0a91bd830a74d4000a5779500a35e04f09fc4ace09cbe13e09c3526309ab03ee0975d7d20915a7cb09015a6a08ff05a50894db8b0891d3ec087b508f0877c898084fcf62080ed28007720a17072b8fbc07269d8106f9416206d8467d06d3d5a706cb4f9006a874ac067b72fa05f79f4605f64e74059368410568e1cb0562d82e052e909a03bc41f3039d8bc80352193f034829b80313334202ff5ee202d6b59702c0323a02b5072002af43b60298add00285c8da027d3c0501dfd2d501d9bbc60173efe301701e9d016eee090169a9a50139acb00133703400ed565700e3454100bfa297
  | 7, 1 => 0x185e48ea185335d2181c0ca317efe54517c643f817a21acf179f56e01779615f174a67d117496375172d951b17219a4d16ff47ca16db87d516aed34e166030cc16266467157ca56d1515ef101443a933143cdd4213f3707213db80c413daac7013cdcef5137d159a13525e14130290281247350612344f22122b4304120d0f3e11fa125b11dd249b11b81fcf11949130118e29a2111164b51101aadf10f0ded710e7aa0c10e7060f10d0e74110a1038e1090d4930fd0eae90fc744db0fc21ad20fc1bf1f0f944e600f5ad0bb0e6ee7500e3a65150e2b22870e262e370e02eb100dac57240d71b5260d69f8b30d683f020d2eb4f20cf472090cd582ae0c51f0e9
  | 7, 2 => 0x226e5fe4226acc0822337945222cbc9921fc1be721f97daf21c1e7cd219409bf215c99cb214186472119327220bfad6f20ae55402095c482208cfc25205b4efb20437f9c203127332014f6c6200418631fd4b6831fc4db351faaee2a1f93c0b81f83d1e61f70f68e1f5c86281f3f09f71e8a09ba1e40eba91e01f7391dff30a61dc68fde1cfbd5e31caf01861c9de1971c8014c21c71e4881c67affa1c24695c1c1b4f211c13fd031bc4a2331b8667f21b1e071b1b1bdf051af41d9e1ae00c811aba81ea1ab409c31aa030a61a8af6b419d25a4c19c33557196ff48c1939f47c1931313f190d62d619011df918fa936918b820461885cd54187aa23a1874ded0
  | 7, 3 => 0x2bf82b272bdfc8002bd80c312bb254ba2b87e9732b7c21eb2b5f5dba2b2ee6b12b0f830c2a6230c029ffda8d29d8b8d129c92c4f29c5d58929b9032429adab60299da0842993a3d4297513422931c0292907653628e7344628c82b4228a03c0728727a44283e1289278bc274278b7ca5274f2814274327e3272ca48627006b92268b5817265d76572604191426030115260300c025fe02b425c1039625a9658c259602d1258993a22580b18925771f2b2559c8a3253bc92c24a7126b245a8f7724510b1c244f79562409cb5223d7e80123c3d3e6239e1706236c03ce236221852351a01d233d998e2334551f231a64bb22e324e622de9fba22cbbd5722b6f438
  | 7, 4 => 0x36e9b4de36823e553652973f3621d6503620580035d2ac593583e4e03582d56735595bd2352a8716349c32e3346fc1b13442dad033e68d3533c7430733ac294e33a2557d338ca33333488212332092d732f3eeb732d8423c32b82aad328d461d32607e9c3229cf8a31bf095031932a863164e7e8315fcd2230fdb59830ea050630ce2a6530c1874830be633530ba657c30b1fb2c308357903029bc5c3019f37830166e862f81dc8a2f45eb3b2f3605002f30353c2ea2529b2e51cea52e4ebc472e36f3962e30869a2e2d98992e2afef12dc2b55f2db4abef2d94e5da2d6574822d457aa52d3c4e342cf1b2a32cbc75032c9dae692c76e7bc2c6000622c46766c
  | 7, 5 => 0x46007c0b45cf858c459003fa4581bb16455f45b645553f88453a480944f16e8b4434ab2043c02be142e4dc3642d14849425cbab8424ae69e424564a3423080094224c75b41d6f37d4168482f40ef33fa40d2088b40cce3ab40777f624061a006404c2fed4019330d3f8ec7693f73467a3f61959f3f1eecde3f0ca2f23f0028873ed3e4373ec585cf3ea2494b3ea0d5ee3e1326ac3e0eeced3d6d90453d53b7463d1524cf3cf8c8993cf23fa03c0ba7ee3b8dcaae3b4f2ebc3ae77a163ad32eb03a12801f39f0f12a39a4a0c9395d73d239319ee83927368d3926d0fb39170b0e390a1faa38ed7a2d38dddf433892a3183878e26b38153caa37235dc336ea4a65
  | 7, 6 => 0x52f646eb52936dfc52063d5651d1e6ce51bceae6518db77e5127d96850577f3950460de850447e7d5016bfae50163bdf500498bf4f9b58fd4f55e7254f29e0d14ecbfa234ea8df604e630dd84e50438c4decb0a84deb8f024deb255e4d9b1f0e4d8ff10f4d7ce0cc4d4045134d3320ad4cdeec904cc5bb734cb89b3b4cb0d6d94c73c2354c68bc324c5c6bea4bf7bf074bf6ce9c4bda97b44b94d3bc4b4d97c54b4d3a7b4b4b224f4af7ca634ad4bf8d4a80849f4a7a9e7b4a386e6c4a2d75e249c3ddf9496e2537494dc8ea493fe198491384b74910dbce47ea749447b536f447518ffe4727c039471f10cd46ab16ab4697e439467018b6461875a546168c2a
  | 7, 7 => 0x5dde03f45ddd122b5dd98a345dbf7c615db06e0b5d89450c5d557ca95d4a518f5d448e255d2df83f5cbea7345c8581a55c6f7e7f5c6f06355c19f3645bd404c65bcef71f5bb272975b3fd6e45ae63bb05a3f1ea55a18f8a05a08ae9e59e7324659cc5ad858ff5b2158bb830558712b435821f3d6581f930957df5c5557b3b768578f333a57896fd0578360915780e5035760a78357105f8756b3e7e056650c995627727b55eca32755d15a345554cc13552291215517ad0b54c5c3a154bedd2254ac18085497707f548a745e547bea585463fdb55452cfc0543192965402e19b53f4d42853d021ab53ba1c825392541d5374d8445342b96e5339be9453028e6b
  | 7, 8 => 0x6cfe8d256cec92016cd6c8606cb6ebe16c8e4d4f6c5f0b096c0ff19b6b0f819f6aeb45f06adf05166acca3e36ab67ff26a7398016a5d6d8d6a24140c69fc764669f72db069a3cd4068ba7f136889e07368493ead682b5ec467f8662167ae4f0f679e9220678286006770f1946762ef05675cdf69673f4c28670364cb66dbb40166c92d0466545b966602c52a65e8e1c765a07173653df48664e4a61b64bc79c563e0daa363686534630a18df62d1bbfe62ccf2c4627e365561f330ba616d90ec616029a1614187b8611c07ec610e0eaf60c2b5c860afac8760a491856007cc165fc444005fc3ccf35f4173ee5e5e39bd5e2af37d5e0bf3855e0501665ddf72b5
  | 7, 9 => 0x785591a87818316777cc8da477823ac7776d562d7753c4ef7747599876ef2bcf76d6541976abe47e76981fb5764a4c7b7635c7567609b9cf75a999bc7567283f75426400752d1ab174f0820b74d11cd37481868374778480744c28c0743ee0ce740744aa73fad5ba73dba24373a2ad45737aeb0573760925735540f073405c56731551ac727c2282725d131272562a0c72395a88721be5d97219894471c9719671bb6861719ebb4f719afeef70ed820470dab2b370abd6ca709c30a4708c04e070607915705255ab703e3a6a6fdf32616f4ed3d16ed9ebf36eaed9536e3b7b5f6e36c65d6e295eb96de78ef06da1d0876d97da976d83f4d96d7d4e1a6d7b6fd7
  | 7, 10 => 0x8543ce7d84e4168c849a35be84964c16845e76be8442f5cf8395fa1282ee47748285c69182649a208255a15a823aeeab81c1eef5817774a2815e45788156aae98141899c80b06233809a2239801ee4e3801ede117fcfd85c7fbbfeb07f570ff07f34ac6f7f1aac2e7f16c98d7ea358697e7520ea7e36f1407e014e3d7df65ff57deab6337d86201f7d31c4957d0d2faf7cff4c067cf9946c7caee35a7c8e66227c3625d37c09507f7c06d0a07bf5e21c7bdf4c367bde63107bc7bc8f7b9f24317b7c66037b2246947b205a2c7ad042277ab356f07a804b167a290b27796f77757923b56e792340e378e6f50e78bfb35978a92ffc78a16cad789757187856e101
  | 7, 11 => 0x9254013c9210642891d4ff0d91c827d091b217d3919a97cf916f65b4912e89479110daea90e1406c90ab792990a7af9c908c724c90892e689063591e905f13ac8ff611ae8fc62ac88f7a01798f5a87fa8f212ce38f1981a38ef38f198eea1bbb8ee289038e9086588e6ecb168e3dd48c8e1052fb8d32f1478d321c798cd964bb8cbb457b8cafb00e8cadea3e8c492e8e8c09a78d8b4ea12b8b41456d8afb01f28abe55c88a9f34e18a6c67b38a666e7d8a5d4af88a516a6b8a4cadd089a81592895ec3a3894eb3d188de689b8882b6378867a2bc882df267880948ff875e0a18867a8758865fa3068645f255861c2e0f8608a67785d7c7078576284f8550838c
  | 7, 12 => 0x9f3403d49f0c4dd99ee8402f9ed032089ecfa8da9e5b78069e5494c79e103f359d74c0369d6c74449d693aad9d5e80fc9d577f529d4c36309d1992669d16f8909cd608989cb2a2349c7455d99c5450049c1426b59c0cd8479befbc849be596069baa01589b92527f9b69b2ca9b3bcf879b196dfa9b0709fd9ad212ff9abf43489a9081629a90102d9a383f6a99eba47299d39a8b99a96ef6999572f699890587994f053598ef21e698ede31198da5f1e98c5d583987ee21097bb0c79977d078196ffd3bf96c9855e96673857962e593b953d68bf952eabf594a40e8993da54a19374e84893646bf0935191fe9329b46892e4d3a592ce3a7a926ace639267466c
  | 7, 13 => 0xa9de97f6a98b533fa978411ba975b853a95088d8a9430d46a93de178a902be62a8c8c70fa8b2df49a84c7657a830697da7f3b0e2a7df69cca7d8b92da7ce4ed5a7beda6da7a34756a7504c7ea74de5aaa6f2a527a6d67604a6971700a6572dcea638dc61a5df2d46a5a74b17a56f79faa56db6dba5577d20a551326ca5131d6fa51066fda4dddfcfa4cecc16a497090fa454e127a44f2b4aa44775c2a3d3bf86a377d1c8a363e25da34e7244a30fcab5a2f449c6a2d4b0bba2d128c4a2c5ab50a2754b28a22d2198a20951b7a1ff49c0a1c109f3a1bba7cca1805d3ea117e473a00816c69fe99a059fdc60179fd19a899fd188aa9fa9bde39f7e5b969f73db93
  | 7, 14 => 0xb69bac16b63c00ebb6223002b5f18713b5cf45d4b57b861fb55bb435b5582c3eb5371cfab50de9bfb4f9721ab44b4698b415c00db38c1580b34acaf8b30675b2b2f71c90b2e6f780b2df2d80b2b73e45b2387ba7b20a6775b1eef41cb1ea7882b1ce3c7ab1c24a7fb1bc9bb0b12eba5eb11c225ab01a02feb007a49cafc067caafa095e0af91e392af6a57a8af5fa4cfaf586127af52cb6aaf39fd97aec6dd05ae68b58cadcaebecadadf519ad4b575dacef2883ac9d4b7eac82173dac65e7a8ac523555ac2d1129ac132a3dac131e25ac124d99abc9e5cfabbbaa1babb50bbfab983b43ab739c09ab53afa1aafffa6caafa63baaa858678aa5056b2a9f54c86
  | 7, 15 => 0xc65511a7c639282cc5ff39a1c5fd5b5ec56630fac55a2346c5411131c491dd22c47e3942c4731d75c465a25dc427aa15c3aba13ac39d3cfbc2db7a5ac2c60f4ac28f7a3bc1ef4465c1d8c557c18604b2c1816788c16f202fc16dc736c11c134cc0a69ce5c082a4b8c071433bc057779fc04b1454c03691f8bf4c849dbf40bc43bef9d990bd816734bd67066dbd0af0f5bccb9742bcc42c34bc9c0c5fbc52664fbc4b637fbbeff342bb7901bcbb34bab4ba0d184db9af67a0b94733d5b9042b79b9012b50b8d73c9cb89f86c5b89a4bd5b88be143b846c6edb845b87ab82e4e91b7e0841bb7abe818b78e6097b777c4cfb75f0935b6c626e1b6c11026b69c38cd
  | 7, 16 => 0xd168923cd10f5981d108534dd0dc7e4fd0c7050fd09f043ed09a947fd07f9071d07db22ed0463fbbd01e5080d008803ecff1ac60cfe00e55cfcce651cfa4cb5dcf765337cf1233f2cebd5b67ce9ae0cdce4da72fce2061b1ce0af198cdf784aecdefde81cded8847cdea06cecd811539cd7830fccd726d92cd3d5fe9cd277a05cc9ce5a2cc8bc1fbcc669e25cc63f5ddcc5c66e1cc478247cbedf5bbcb9fec7acb7e32e3cb37e1d1cb214f4fcb03894ccae3e5e9cabc25a9ca63322bca427d5fca413250ca3a5173c9555cc4c952a32ec94813a0c91b24fdc8e03e5ec87a1696c831047bc802a480c7dde41ec77d6521c7778c84c6e1bd74c6ac3bd8c67ed741
  | 7, 17 => 0xdde30552ddbed13bdce44364dc8abbcedc7605b3dc71d6f2dc3521eadc1bc729dc185a64db8b9fa6db57c61adb3a502fdb3988a3db126aabdafe5c63dac79d07da5659e1da1b9afdd9ec8cf9d9dbba11d9521e35d8c02ba6d86c86d8d803b2e6d7f887ccd7f2c462d7dc2e7cd7c9d0fdd7b78622d786c149d74b9fccd7244ef1d723b091d71d3c72d6f70c71d6cf9d79d67d2d5cd654ba97d545c405d512fa53d4a2d4acd4872c3ad46a1c4fd43ee6d4d42cda16d40d082cd3e17c61d3cffe8dd3bf3db6d39c51fed33e7a6bd2f72a3ed2ca58bcd2b03036d2a55aa0d23315a7d227c0c0d2053240d202a09cd1d9f268d1b7c9a9d1a91410d1a4b4c8d19b7059
  | 7, 18 => 0xea5ac554ea410a85e9dfdecfe9d2a346e99e7b6be95de944e84af824e84610d4e835be74e7f9ecdfe7d97a98e7c77049e7911db5e776c717e744fa7de6e25abfe6d64d85e6ac7296e6904ae3e668c321e618b202e5eb0704e5d9d306e5ca3d2be592816be4d3fea7e485ba91e44e0aebe44caa7be42b15fce4205b86e403b329e3e35d16e3d08cb2e3006fe2e2d72b5fe293de15e27f78bfe24d3f82e243d4c0e2409462e20e9720e18ef674e1776341e10476d7e0f8803fe0b26669e0971804e08e32fbe00d11cedfec61ccdfd6b952dfcc4edcdfc005fcdf5e8ecfdf5d562adf293675df0dc7fededfcd84decb2c9cde92ec96de4894d4ddf25f6fdde744e3
  | 7, 19 => 0xf5c285e8f5a8419df4feff73f4f61812f4e6690cf4d74164f4cd8230f4cad83af4959a9af4920bdcf48dc47df48c562bf47d0dc4f40e2feef3e65ab9f38b7a51f367cc98f30616abf26ec657f25056e8f2426102f1efce62f1e4bf45f14bf770f0b3f493f0806e1df0771b39f05a6807f05528faf042d506ef564f34ef505835eed7c636eecfa477eeab2706ee9f484bee5c41c7ee573222ee50e382ee42a838ede0a3aceda63b9ded853575ed828e9eed7f06a7ed5f8d4fecdf4bdaecc37b31eca9b022eca7257eec953893ec3446d8ec1a55b1ec0c0acfebbf6fd7eba62559eb6ffff9eb69e513eb5b6847eb502601eb10593eeaf38a52eab87239eaa74662
  | 7, 20 => 0xffdf9f6affa51c9eff3d0c90ff3a2508ff0cacfbfef12c0cfebbf323fe9888c1fe880d49fe6bb3f9fde618fefdacc1effd8d0b63fcec1601fcd3c5d1fc792c06fc702532fc6ba056fb48ea22fb3c0fc5fb3a3182fb3647f0fb15e084fb0e9d19fb048442facd144efa93a9b3fa7f49d8fa7ade33f9ceb346f9c94e43f9a9375ef98c2f64f91b68adf905cab7f8e93144f8e60afef8b10098f8b06de9f8af847af8aa079bf88a04c2f82af933f7f01294f7db01daf7aedcd5f76ec7a4f75b0221f70d37abf6f0d14df6be1b59f67a3747f6016e92f5d07cd1
  | 8, 0 => 0x11aa665d1134d98b10fb98ac100673930f5790440f3fa5900f3ad1d20f2555520f0eb80d0ea43b7c0e6e27760e0815b50d82bce40c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b907baf0b1aff3a0ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d60a1983df091c8009090539cd089092cb07db97c8074f5184072f7f9a072b442106f8520306e1b52406a7e25c069910f8068a022605dedabf04da411704d9263804c06354048b09aa0455b23903c5ab7203adfa4203a207df031a46c5030285c302b2e7c002364b0c021425eb0207384501dbcf08017be39a012c952501203cb5011ae94c00ddf2a3009aa86a009a68d5006724390028e6e6
  | 8, 1 => 0x27700177265163082629e4ba25cf8ed2254a64ef251245d025050bbd24b7414724adcced248ae7172406283b23d66c0123d4433c239cfdf3237cdf7523771c9922cbe4a52272cfa322628db62227758f21f21be521b11340216a7a5e20d53b2f209f67772073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31ebe6d631e7a9e281e4a28f41e4504de1dedaf2f1d6cc1251cf51ab41c726da01c4f9d401c21cf931bfa5e071b5837d81ab270b81a80a4a91a0a904719056fde18d249fc182316f117e236e6179e92531795e897165c071914d876071499daaf143b447a1398ef5013741cbf13172ba712afea60127e0843121250461203cd3d12034bf4
  | 8, 2 => 0x3b7246d03acd677c3a93fdb63a3de66b39def1f93918c5e237839df3375cae673740a3f836749073366502913621d65035d77e8e35758c3a351f4ba5351f28e73517af4534f2412834b61b21346eef69342fa7293415ef49340a2dc333fa8a6f331bd8e23271372f32624d2e321af59831cf51d531cd2cc231aa84b7316461b03157935130dfb2f8307e3de22f929ca02efb36e42ee480802ecb0af82e8161812e5e87332e5ad0f42de250752d9c2f0a2d8fa4172d4e2c012d3767d92be60a062b7606152b6edaf12b61d0852af013f42adb030f2a709c1529cf964b29c14690298a64c92946da27292cd5a028f77bf628e43b1e28e371b928d33cda27dc96a0
  | 8, 3 => 0x4f47666b4f402cf04f3dc68f4f23b3f54e0283ef4d654bd94d5b0f1f4d54562f4d1f0d0a4d0926484c3413564beff0934b9d19a84b8bd0864b1a6c944ad6c4c94a558d7649f943504982a83a48f2133348729a87485d335648262bfc47aa8650479eb2bf4729fcca4719203d46a00c7e460f732745c4a49d455186bb44cc331244bce07c44a1f9124424224d43007ac44210a9cf416d3a76416b83fa4157e95440fbaa5140c24e17404f1c0b3ff68f7c3fb6052e3f96d4a93f565a033ef803273ed3e4373eb9d19d3e95daab3d79f0be3d4653de3d421e443cecc7523ceb48163c82caf53c72e43a3c4fa8a53c47a3c83c1a0eb13bef7fd43b860e3b3b7a38d3
  | 8, 4 => 0x60e2837260de9ed76068b1075ffebdc45fdbcaf95faa0f485f9c88fb5f42f66a5f0070025ec4e5225e76f40d5d9313835d85382e5d7a95f95d2be6265d2960755d2251fb5cd9d4965ccd19515c99a7b05c2fe5c95c09abb45be9bf4c5b9c324c5b642e405ad63cb15ab1743c5a659f515a4f1bf45a3189ca59d44cdb587c40115843cc1457fb0ff157d4acff5759a0dd5709eed656f6dacc56d70d6f56bc14ea55b0691a55802c59551bf51d54e22ead54acda40547a381d54645100544945c953af9a6d53ad0ab1536d36bc52d9dbb352c74340529774c252936dfc5288adbf5259d3f651e8ca485193eedc5169f3c25148bef55146eedb5024b8534f67b15a
  | 8, 5 => 0x75799391748abf9d7433b9e77432ac4a742490e174202eff73f2d574739aba4d7349f806731551ac723112c2722f1a60709007b37014b70e701382ee6ffb47d66ff842d26fe334a96fdeeb236f08a1796ecdba586e9f6f316def1a866ddf9bf86ce1db266c6fb5386c3fb0cc6c3b3fd86bd100ab6aad1ab569f7689d69f4777369a020e96990f25068f2e2c1689a8b93687be4eb686b79bd67faecc967c38335670c27f966e9ba7566b03c9966a83bea668492776673a3f365cf86ba65c297b665b7cff06589e6d0650d018564fe0ced63e0daa36388f31c62e4a82461ef8f4561cbcfb861c4ca0961ba2ea661aab76f619d587e6182ff09615cecf9611f4c95
  | 8, 6 => 0x8529b7e684f45e3c84cb225e848e733984515c6283a7510f8366f5eb835820f58338b34d8335bccb82bdd06b82912c5381a0fddb81609163814eb24381474735813494a080f8674380bf2f2980761e00800163fe7fd0a08c7fc58d287f4e6f717f3218677f19460a7e64327c7e439ce07e3282a17e29b6107e1a41d17e1902957d4fed507cd1c3137cc8d37b7c35fc257be224367b34b1e67b0410d47aa961167a915ed17a74076c7a73dcc57a5260d57a4a86af79fcbc3979eed83c79eac4a479925e637922f379789c2ad678684b4e7824a817775fe21d7703944876f5200b76c6f065769239d87656ba3b76552a807646b1b3763fb6b175a33844757c98e9
  | 8, 7 => 0x99e605dd99d191d899601a5b99563c299953801d98cdf0cd98a02c33988a940b986b230f9856c76d9838f144980b978697c1956c97a08bf0973ed5bb971576b3969dce7696598bf095dafd7595a5e402948b2054943c37c09430861d92b76c1d9292db5692586433924c0e4492251e76919acc22916cbbed90bff9e9906cc8fd9052b663904481bd8fd5b8278e8a72468d6196138d1ef3018cac0e998ca08ee28bf9ac1f8bf8ef468b313f378af104c38ac9c9408abc432d8ab1aaa88a59084f8a31c0758a2c30a9891d8b738900296988f3d1a288d9bf0888d988be887fc317887d9a7e87eccaff878f7c00869920c38679d8ee863e8dca862c0e7885a5fba6
  | 8, 8 => 0xaf01c3a4aec60e88aec42586ae97cbcaae42d19aadb40031ada8e087ada2c284ad512624ac905a35ac857047ac03c689ab8343f3aaab0016aa8f5ebaaa57ed2ba9dcb0daa8f285a3a8adeb37a8836763a87d0737a854886da7b45779a7a52599a787170ba7451c10a7325707a6c36e48a69ea38aa641cd3da637c91aa4c972f6a46f7ccda44f8f04a443ceb6a4219285a3bc95ada34e479da2bcd0bba2856c09a1f93924a1b7ccb9a1798e48a0d911b6a09fc5889f7083209f665d639ed6f20d9ea809f79e7fde839e6b37349ddc40279d99e6009d74f3089d5b9bb69d4346a79d1eedb49c2db8489b2729919b2579739abe4f1999f3538199ef25fd99eba472
  | 8, 9 => 0xc5abd254c57678aac550af1cc4724e40c401c7bcc3c94e1ec397ce49c28895cfc2054b3fc1c961a3c1b2fdc6c1a17268c174ce48c1162fb5c0b1d38bbffa6377bf6ba5fcbeaa9bedbea0b357be46a967be447e4cbd0b56b6bcfc50b1bcb08eaabca76cc7bc61b383bc493651bbe65413bb73ec4ebb314856bafd5248baf6b536bac7e909ba193071b9821a74b94a71c2b917cd8fb91526ddb89cf869b873dd03b7bcad2cb7687b7fb6b87180b5f3d32ab521d7e2b4e46663b4ca53c9b3a73663b36f1e86b359fd8cb3415c51b2716118b270e6dfb1c7f7b8b1b9b89cb1979858b1969067b1835a13b07cfb78afe6373aafb0dd90af29480eaf1e1cf4af18598a
  | 8, 10 => 0xd9572f2ed94d664ed8a058a1d85ec19bd85dc771d7cb2525d76b586dd74a8cf3d744e4e4d7202886d702bf77d6324223d616c134d56e1b5dd56a2110d553ab03d513ef94d4e71ac7d4029aa7d395ba5ad2f20251d2ef3c3dd2e7ae7fd2cc32a8d220727dd1f2a976d1bae1c4d18f0176d14d2c02d12c9509d0a04b2ccfd519a2cf3c511ccf2bfc21cee4c0d7cdfdc547cd8669b3cd75390ecd6a2309ccf611f9ccb1442eccaea0ebcbfcd68ccbf52518cbeb459bcb9ed109cb4a5d35cb1b126ccb0bf4d2caea6e3dcaada87dca6f605dc9ebfcccc9a9074bc93813c2c88e04d1c871ab81c7ca2bc0c7b2b977c74fc98cc6961c3bc665ab70c5d12534c5bd75a7
  | 8, 11 => 0xef463ff4ee48f08aee43f5cfee40ed3bed4cb68ced235708ec49cb77ec02065ceb9a0147eb6e52dfeb693e5beb629153ea35130dea1cb7a9e9ece1f0e9c11186e98d012ee955a311e945017fe90c618ae8083267e7f270b6e7b46f4be7919837e6ede709e6c9add1e6b6c017e646e807e5b9d19ce5b3348ae591dc4ae548998ee4f1973be4c69a9de48b24f7e43e99c8e3c899bae2b31bb3e2699555e1b418c1e079795be052c65fe02ff8c6e0119ff1dffc3c88dff6d8e6dfdc66f4df632782dd4e61d9dd2676c2dcdb46dbdcae7700dc730046dc6d9039dc2535d0dbcd82d2dbadbba2db22e5a3da67937eda3e4308da3bba91d9ce1a0cd9997548d980a4da
  | 8, 12 => 0xff4ee851ff1600c5fea82cddfe27bbcafe2600bafe02d276fdae81a5fcfd74c7fc9a46a4fc481500fc278b8cfbd7cab9fb8c9ad2fb7f6cb6fb6d6566fa8ae9a3fa46cffdfa3b72c5fa0434e2f98187cef921b10ff8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f5e2e823f4ea3e47f4e5aef1f4d53b27f4a87c20f49d0e79f4873ac1f2cdd8a2f1714c2bf16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf0ed0e96f0cb414af06af465f062e301f02010b5efced22eefbf048eefa22a00ef86a911
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7e2409462ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf124015d5932113753dcd12859ef006b831c80542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x32059050c03906c082601c436081302ca9b0409810000000000708ca902604dc16414300
  | 6, 0 => 0x6e10262181000c831080d886c10260715310c830264034621818001a3208002c6c10260600000401010b188641810000010040400640044000032101200640346218137081018c09880919060400320162000019009100474c4320c0d9062202606c4048c83038298864181454c4320c0d900d1886060032101200620246418131012320c09886c10260600320c0200e418a62181000d8204809886c102606dc204c4302
  | 6, 1 => 0xea9886418171081058c0a0a621906060036081202e418a62181800c9320800000008020200310c8200000b20a100320c4058c0c006219040000048c8200e418a62181000c93208000000080202dc204c4302001900b100310c5320c0c2cc2102607c8314c43026e1026218173101320c0c00000000020032012200e221a64181b7081048c08000008020301310c83030019009100720c5310c0e0262190606c4048c8303
  | 6, 2 => 0x34641000001a320800006c082400d5310c8303641886a181320c4058c0d900d188606dc204c4302641880b181800c80588023ac210260600320122000019060100320c4058c083c6c10260400000000078e9886418132055310c0800c210240400000000010001c6410000101320801906202c6040061081202031b040981800000000058862990604c8311013036403462181000000000180000108209c8314c4303
  | 6, 3 => 0x2c64100000d810480188c418a605d5310c8303e418a6218184984204c0c000008020200404c82000b18864181800001004040020990400dc204d4302000000000083984204c082c6219060400068c8200c2b08409813110d320c0800c408240000000841040020264100720c5310c0988c418a60600000000018e98864181801013208030807102606dc204c4302091b0409818001a3208000064188406c4048c8302
  | 6, 4 => 0x620246418137081058c08006402c400c8068c4302000000000080095320801880919060400324c8200641880b18180000210411880919060505610813026c9b04098100000000014008499040000068c82000019264100000c80508038840824605d4434c83036c21a4098100188104801880919060600164142000000000001404c4320c0c0000080202c8310163020019264100000c80488000003190401cc46481303
  | 6, 5 => 0x18008099040000320162006431882981b54c4320c080000080202c436081303000b20a10031012320c0d902a98860600324c82006202464181800123208000000080202c4360813036221a64181800c805880388c082c60600310c8202
  | 7, 0 => 0x1c809018000a058808000008020200018122030019203101800c43208080000000002000000000500000000030000000000c008690240400038162020022a8a101800000484000000014200000280620300014091018000a41480800051884060000000003000000000000000000008008a814406000651420300000000040005903880800c620240600028c420200032071010000640480c002a8a8406000000e100
  | 7, 1 => 0x1aa6a1018000a048808000702440600000000000001462101800c903880c0062190406004310d202001b24090100012434808000301c40600204162020000000002800c531080c006ca284060000000001000320310180000000004006a9a8404001640e20200000070800000a03880c00c21aa40600000121000020882901800c4320808002c81c404003108120300032031010000a40480c00000000020000000006
  | 7, 2 => 0x18864101000003204000000000002000001410000000000020008541480c000902c40400000000080000020080800c5310808000000000c00411052030018a6210180000000008006c0144060000000009000000000080012058808004080c40400310c8203000000000300000000004000000000a00315012030000000000000d8204808000000000c006310120300000000010000000002000c221a4040001816202
  | 7, 3 => 0x1880b10180000000018000001420400310c8203000000000180000320400008a82c4060065101203001886410100000000020000019020000460d5203001880b1010000000000400000000100001812202000008088000000020400004081c40400314c8203000344090180000000018008c1aa40400000c8100000000000200115450808000002c20400028c4202002324090180000000008000c81c4040003812202
  | 7, 4 => 0x3086490180000028400006a9a84040040416203001888290180000000020002c81c40600610812020001c09101000c432080c002ca284040001812202001b28a1018005903880c004082c404003201220000132071010001903880c004280c404000000000600000000008018141080c0000000002000000000500000000008000a0588080000014200000000000100000000028000605880c000902c4060041416202
  | 7, 5 => 0x13207101800c4320808004c81c406000000a1030018864101000120588080000000000000000a10000188409018000e048808006202c40600405052030022a8a10180000000004008a814404002140e2020000064080000d8028808000002c2000000000008000000000080019018808000018820000028c420200000000040000004840000c221a4060020505203001b0429010000e05880c000000000a00654c4202
  | 7, 6 => 0x1920310100000000018008aa284060036085203000000000080000000018000001420000314c4202003086a9018000a31080c00621024060063501203000248090180000320400008680c4060063101203000000000000000000004000000001000000c410000000000010018143080c000520a4060000000002001b0031010005945080c006220240600068c42020000000001800c805880c000000000a000000e100
  | 7, 7 => 0x1b042901000c531080c0003102406002640e202001b28a10100000038400000c80c4060015406203000140b1018010d03880c006482440600000000030001480901800c432080c004082c40400028c42030000000004000000000140062190406004310d202000000a0800000604880c006202c404003100e2020012a0310100000000008000c80c40400460d520200000070800000004840000050244060032105203
  | 7, 8 => 0x18000005840000070244040000000002000320710100000020400006299040400310c82020000000001800d8214808000019020000354d420300000090810000e04880c000000000400000c8100001328a10180194434808004a81c40400464c420200000000010010132080c002a98840400018c8202000a8071010000000000c00c21924040016514202001b040901000c5310808000000000a003240e202
  | 7, 9 => 0x10001a20480c008a82c40400000000000013262101800d50188080062190406006210d202001880b1010000000002000001902000061081203001b0429018001a20480800408244040000000001000000508000000000000006402c40400038c8202001886410100099038808006c0144060000000001000000000180000000008000009020000038812030001c03101000c432080c0000000006001540e203
  | 7, 10 => 0x70818000000001400c082c40600265142020003462101800d945080c000002420000000000020000003081800c4320808000902c4060000000009001aa07101000c405880c000001c2000031481203002306a901800000000140000190200000000e1000020a0b10180195038808000000000400610d5202000aa2a10100081048808000700c406001640e203000320710100055320808000000000200310c8202
  | 7, 11 => 0x9080000c805880c000500c404000001610000132071018000000002000000000040015081202000328a1010000000000c000d10240600000000000000c0710100059038808000000000200354c420300188641018008531080c000002420000464812030000000003000c4350808000ca2840600000c010000102621010018105880c008082c40600310162030022a8a101000c43208080042824404003140a203
  | 7, 12 => 0x20000032040000002082040036514202000a80910100000450408000d1024040000000005001a8641010000a0388080064824404000000a1020000007081000d821480c00c29024040000012100000b2071018008105880c008621a40600610c920200024869018008101880800c219240600165142030018809101000d82048080000000006002640e2030018864101800d540480c00000000080021501203
  | 7, 13 => 0x640800000032040c000000000200048c82020001482901800d432080c004ca28406006110120300000640800001220480c0062190404000480620200188409018005504880c00c221a4060000000003001020710100012018808008c988406000640620300188641018000000000000002022000002816203001028290180000000018000000000a00455142020012a0910100000120400000518840400354c8203
  | 7, 14 => 0x24031018000641480800c221a40400264c4202003084090180188354808008a80c40600354d4202000000308100000000018000702440400310c820200000200808018520480c006282c40600000000010022a8a10180000000018006c10240400000c81000002407101000000000180005188406001545420300000000010000000001400000000100000000008000000000280059038808006a9024040063101203
  | 7, 15 => 0x1aa6a1018000a03880800c21aa404004310d20300014621010001a204808000301c40600038122030001c82901000c403880c0000000002001545420200310629018011503880c000000000400434c420200188071010000640480c0000010200003140a202001aa0910100000000020004080c404003600a202000006408000000000008000020220000029012030001403101000d8204808006c00c4060000000006
  | 7, 16 => 0x1c091010010d320808008220a404003100e2030000000000800d9450808000001c200000640620200000000010001945080c00c082c406001540a2020000000001000c405880800031904060003901203001b0051018011835480800c210240400018122020000000004000c4320808000c80c40600310c8203000000000100081038808000000000800000c01000022a8a10100000404400000502c40400310c8203
  | 7, 17 => 0x1900b1010019443480c0000000004003651420300132071010008105880c000910240400310c82030000064080000d8028808000000000c0000000001000000000180000038400000500c4060002812202001880b1018018143080c008c1aa4060000000002001b00310100000000004000000000800038c820300000000008010505880c000000000600310c8202001aa6a101000d821480c000d1904000000000003
  | 7, 18 => 0x90810018443480c00031904040000000008002306a901000000000200000082200001640e202000000000400000320400000000000a00000c81000000064080000c50588080064202400000281620300000000030005541480c000002c200000280e203000b28a10100000000020002c81c404001640e203002020b1018010c434808000302c404000000000500188071010019531080c004082440400000c8100
  | 7, 19 => 0x310629010000e32080800621904040000048100001aa0510180019018808000c81c40600000c810000188809018000001840c00c0a0840600000c8100001b28a1010000a350808000c81c4040045406202001b040901000004044000040a0a40400000000080000000000800c805880c00caa02406006210d203001320710180000000004000000001000038162020010262101000c405880800000902000035481203
  | 7, 20 => 0x328a1010009903880800ca9024040000000006000008088000000000000000002c20400028122020000003080000000000140003024406000490520200188091018000000000400000000000016012203001926210180115038808008a82440600360062030000020080800c4048808006201c40400000000080022a8a1018018440480c008c98840600000c810000014621018019440480c002a82c4040026514202
  | 7, 21 => 0x102621010000632080c0062024406000000a1000001c80901800c403880c00000242000006406203000320710100000000018006a9a840600000000010001c091018000010040400ca21a40600404c82030018a621010010c43480c0000000000000490120300188071018009945080c0064a02406000000000600000000018001901880800000000060001901203001020910100000000004000720a4060032016202
  | 7, 22 => 0x24641010000a01880c000d2024060031012202000000a08000081058808006c12a406000000000200000030810000e32080c0000000004001640e203000000108000000038400000c81c4040000000002000000000080099450808000000000800018812030000080880000000000080000000010000000000300000000010001232080c000000001000000000080030840901800d802880c0000190200000000e103
  | 7, 23 => 0x240b1010001945080c0040988404006510d202003020b10180000058408006202440400365142030021a051010005804880800c21aa4060000000003000344090100085310808000000001000310c820300328409018000032040000000000060000000006003086a9010001a40480c000000001000000c8100000328a1010000a04880c006202c40600038812030000064080000d505880c008c1aa4060021416203
  | 7, 24 => 0x208829018010d31080c000c81c406000000e1020022a0910100000000018006281c40600605042030000000003000c805880c0000000000003101220200000000008009903880c000502c40400000c8100000000000200012320808000000001000324c82000018864101800000000040000000006003140620300034621010000032040000621904060000101100000006408000115204808000501c40600610d5203
  | 7, 25 => 0x140b1018000000000c000000000400310122030021a809018009531080800c219240600354d420200000000008000032040000000000040000000005000000000080184324808000500c404001651420200000208800001241480c0064988404000000e102003088090180099038808000919040400310c820300000640800019440480c0000000002000000000100000640800008105880c00c21024040000000000
  | 7, 26 => 0x21a6410180000000020000002c200000000000900000000008019443480c004ca28406002640e2020018864101800003204080062190404000490120300188091018000a03880800c21aa40400000061000000c0b101800c432080800000000020036006202001884090180000000020000000000a00154c4203000000000080000404400006c10a4040065012202000002008080184434808000002c20000354d4203
  | 7, 27 => 0x80000320400006c00c406006041620300024641018000000000c00c221a404000001210000000000020000a05880800000000060003816203000a8641010010c434808002ca284060000000001000000000200000320400006c102406003100e20200000050818010d058808000320a406001640e20300000000030001901880c0062190404000000000600000000010005540480c006220a40600000c8100
  | 7, 28 => 0x14031018018c41480c000c80c404000640e20200218869018000002840000ca102406003100e20300000200808000040440000002022000040406203000244090180000038400000000000a00000000080001c8290180000000010000520240600018c8202000000708100184204808006a9884040000040101000aa641018000620480c0000000000000640e203002088290100000320400008c1aa4060000000005
  | 7, 29 => 0x2800d5320808000000000600360852020018a62101800c5038808000501c40600610d52030000000003000000384000000000002000000000300000620800000632080c00000000040003901203001b0031010019420480c000302c404000180e20200188641010001a40480c00c210240400000000040001c64101000003204000000190200000388120300014091018000000000400001902000031406202
  | 7, 30 => 0x102621010010441480c002a81c40400018c82020000042082000c4320808000002420400310c8203000320310100000058400000518840400000000080000000002800003204000007190406000000000200208829010010c434808000000000400038162020000000001000c504880c006201c40400310c82030000064080000550188080000000000000280e202001900b10000000050400002c81c4040000000001
  | 7, 31 => 0x1800c5310808006202440400000c81000000c0b10180000000020006c10240600048c42020000000002800d820480c0000000008006150c203000140b10180059038808006c01440400038c8202000008488100000028400008082c4060002812202000000000100000038400000020220000000000030018864101000590388080062190404000640e20200000000020000000000800c21924040000000005
  | 7, 32 => 0x22a621018000000001800c082c40600154542020000000000800d501880c004280c4060043481203003288690100000000014000702c40600049052030000c6a1010018440480c004080c4040006881202001b0409018019440480c00621904040000000001000b2071018001903880c000c81c406003608120200302821018001a31080c00c221a404000640e20200000000040001205880c00050244040032416203
  | 7, 33 => 0xc091010005903880c000000000a004550120300188641018000e350808004c81c40600048c8202000006408000081058808004081c404001545420300102621010001220480c00868144060000000001000000000280012320808006c024404006150120300000000040000030040000051884040000000002001b00310180000320400000008020200000081000018809101800c4414808000302c4040031481202
  | 7, 34 => 0x1c091010011532080c0062024404000280620200188641010005502880c00c082c406001548120200000860810001901880c006c10a40600000000060018a091010000a04880c0000000010004310d203000000908000000000018006201c406006510d2030018a621010000a150808008c98840600000c8100000aa409018018143080c006a81c40600610c920300024809018008503880c002ca284060031101203
  | 7, 35 => 0x1b0409018000e32080c0062988406000280e202003288690100012058808006c01440600404c8203000aa091010008505880800000000000006881202001b005101000000000080000000002000000000200188809018000620480c000002c20000610812020000080880000c531080c000d18840400018c82030002464101800c841480800621904060000000002000000000180194434808000902c4040000000003
  | 7, 36 => 0x5080000c405880800000000000000000001002306a90100000058400000000000400610c920200000000018005945080800ca10240600048c82020013207101000d5028808000d20240600310c820300000000040000a31080c00621904040003881203000000000100000000020000000000600310c8202000006408000000000018000000001000000c810000000050800000a01880c002a8a84060000016100
  | 7, 37 => 0x4000c432080c0000202200000481620300000070800009505880800409a840400310c820200000000010018443480c000000001200028062020000000002000c9058808000301c4060000000002001886410180000058400006ca28404000000000800000000030010d018808000000000200610812030021a0b101800d82148080000024200000000e100000148090180000018408000000000c000280e203
  | 7, 38 => 0x640800008104880800869904060000000000000aa2a10100000000020000b190404000000000000132071010000003840c00c41aa406000280e202003086a9010000000840000000000080020416203000000000280000320400000302c4040000000002000aa0b1018001903880c0000000004004340e202003084090180000404400000000000400454c420200000640800001a31080c00000000060000000004
  | 7, 39 => 0x2001044148080062190406006050c2030000000000800c4320808000000000200610c9203000b28a10180000320400000002c200003110120300000640800000605880c0000000008002640e20300000000000001a41480c0080a0a40600038162020000000000800c404880c00000000020006881203001aa091018000000000c002c81c40400214122030018864101000d920480c008c90240600048d4202
  | 7, 40 => 0x28018105880c000001420000310c82030030840901000003204000000190200000480a2020001c0b10180099450808000000000200000c81030000000000800d820480c0000000010000000e1020018880901800c841480c00001902000000000003000b2071018005903880c000000000a000180e2020032886901800d821480c0000190200003200e200001aa0b101000c4320808000c80c40400454c8202
  | 7, 41 => 0x2c2040000000002000328a1010018420480c008099040600310c82030000000000800000184080009102406003108120300000000010011520480c000302c40400464812030003207101800000000180009190406006110d20300000000010000a04880800001902000000000002
  | 8, 0 => 0x50818000005840800000aa20400000000000000064081800000384080000014204000000000100000808818000000000c000000c2040000006102000000000400000434408000010220400000c810200000000000000020440c00001aa2040000000003000004a8818000004840c000001c20400000c8102000008208100000000020000002420600000061020000062081800002044080000202206000010c102
  | 8, 1 => 0x50810000005840c0000000000000001210300000620810000000000c0000000004000000000100000070810000005840c0000000008000000000100000030810000005840800000a8206000008510300000000018000004840c00001a820600000c8103000000908100000038408000002c204000000e1020000042881000000484000000188204000010110300000000040000000000c00000000020000000002
  | 8, 2 => 0x828818000040440c0000102204000000000100000000000000005840c00001022060000016102000008088180000350408000000000200000c410200000000040000031040c0000014206000000e102000000b0810000031040c000000000c000000000300000000040000020440c00001902040000000008000008a8810000005840c000000c204000010c103000004a88100000450408000000000200000c9103
  | 8, 3 => 0xb081000000000140000014204000000000500000090810000031040c000012a206000000000000000090818000032040c000000c2040000000003000006488180000320400000000000600000061020000064881000000000080000190206000008110200000408810000003840c000022a204000000000600000050818000045040c000010a20400000121020000005081000000000000000000010000010d103
  | 8, 4 => 0x320400000010220400000c8103000008488100000414408000002c20600000d410300000050810000001840c000000000c0000055103000000000000000000020000010220600000c8102000006488100000000000000000000c0000006103000006a881000000484080000218206000000e1020000000001000000000040000024204000001210200000000000000045440c00001a82060000101100
  | 8, 5 => 0xc204000001210200000860810000001840c00000242040000000002000006a88180000000008000002c2060000000000000000508180000000008000020220000000161020000009081000000000200000000002000000610200000620810000003840c000002c20400000d5102000000b0818000040440c000022a204000000e1020000062081000000000080000102206000000a103
  | 8, 6 => 0x10000003840c000002c2040000000000000008488180000204408000020a206000010c103000000308180000000010000001c20400000000000000000003000004104080000014204000000000200000070818000021440c00000000020000000002000000000180000028408000000000600001051020000000000000000000200000190204000000000500000000000000005840800000aa2060000000001
  | 8, 7 => 0x50818000031040c000001c2040000085102000006408000000000000000022a20600000c4103000000508180000320400000012a2040000055102000000b081800000184080000102206000010c102000004088100000000000000000c2040000081103000000908100000000018000000000c00000d510200000090818000005840c000000c2060000114103000002a88100000314408000000000200000c9102
  | 8, 8 => 0x708180000204408000019020600000c9103000008a0810000000000000002022060000000006000006a08100000434408000002c20400000c81030000000000000000284080000202200000000000000000070810000025440c0000000000000000a10300000090818000031040c0000000000000000610300000000000000003840c0000202206000000000100000808800000003840800001902000000006103
  | 8, 9 => 0x10000043440c000019020600000000080000080880000003104080000000000000010410300000090810000043440800000aa206000000000200000090818000031040c000012a20400000d41030000000001800000000200000000000000010c10200000620810000001840c000000000000000c81000000003081000000000200000000000000000000000000050818000035440c00000000020000101103
  | 8, 10 => 0x70800000045040c00001022040000105102000000000100000000004000019020600000c9102000000508100000204408000019020400000d410200000030810000000000800002182060000101103000000000080000000000000002c206000000000200000000010000042440c000002c2060000000000000002a0810000003840c0000202206000008510300000000040000031040c0000000000000000e102
  | 8, 11 => 0x308180000000000000000c20400000000060000082081800004344080000212204000000e1030000007081800000484080000188206000000000200000000000000005840c000020a2060000000008000000908100000000004000000000400000000000000009081000000584000000024204000000610300000000000000031040c000001c20400000c410200000070810000031440c00000000100000000004
  | 8, 12 => 0x58408000001c2040000000003000000b0800000003840c000000c20400000c4102000000b08180000310408000000000000000c5103000006488180000000000000001c2040000109102000008288100000000000000002c2060000000008000004a88180000000000000020a204000001210300000620810000000000c000000000c00000c4103000000908180000000000000012a2040000000001
  | 8, 13 => 0x640810000032040800000a8204000010410200000000010000020440c000010220600000c41020000003081000000000180000000006000000a103000006a08180000354408000000000800000c810200000000000000003840c000001c204000001210300000000010000004840800000242040000000008000000b081000000000080000102206000005510300000000000000000000000000000040000000000
  | 8, 14 => 0x42881800000584080000000010000008110300000000010000015440c0000000000000000000800000070818000041440c00000000000000012102000006208180000314408000000c206000000000000000000030000020440c000018a20400000c410200000070810000021440800001aa2060000016100000000b08100000000004000022a20400000d510300000848818000001840c00000000000000055102
  | 8, 15 => 0x908180000214408000018820400000000060000000003000003204000000024204000000610300000408810000005840c00002282060000016100000000708180000404400000000000c0000104103000002a8810000015040c0000102206000000000300000828818000043440c000000c204000000a103000004088180000354408000002420600000000000000040881000000284080000228204000000e103
  | 8, 16 => 0x640810000000002000001882060000006103000000708180000000000000022a2040000000006000000308180000450408000019220400000c41030000040881000000484080000000002000000000100000000018000000001800000000020000054103000000b0818000000002000001a820400000c510300000050810000000000c000002c200000000000000000090818000025440c0000188204000000e102
  | 8, 17 => 0x62081800000000080000190206000000000500000000018000002840000002122040000000002000006a88180000018408000002c206000000a10200000000000000004840c000000001000000c410200000070818000032440c000021a2060000101103000000b08180000058408000001c2060000012102000000000080000000020000002c2040000054102000000b0800000015040800000000040000006102
  | 8, 18 => 0x15440800001902060000054103000008688100000000000000002420400000000080000000001800000000200000000000000000610200000848818000003840c000010a2060000000008000000708000000000000000020220600000c9102000000000400000000020000000000c0000081102000002a881800000000200000188204000000a10200000050810000001840c00000242060000000002
  | 8, 19 => 0xb08100000058408000018820600000c5102000000708100000000004000002420000000000030000000003000000584080000014206000000e102000006208100000000018000001c20000000000010000062081000000000080000212204000000610200000820810000005840c00000000100000114103000000000400000000000000000001000000061020000000000000004304080000190204000000a100
  | 8, 20 => 0x820810000002840800000242060000000008000004a8810000005840800001922060000000002000008088180000000004000018820400000c810200000628818000043440c00000000080000000000000008a08100000000004000002c20400000d5103000006408100000000020000000000c00000121030000062081800000000040000000006000000000800000000010000004840c000000000c0000104103
  | 8, 21 => 0x30818000020440800000000000000000003000000000000000000000000000c206000011510300000828818000002840000001a8204000010110300000620818000004840c000018a2040000081103000006288180000000000000002c2040000012103000006408180000000018000000000c000000000300000090800000031040c000000000c000008510300000620810000000000c00000000020000105103
  | 8, 22 => 0xb081000000000000000014200000000a103000006208180000048408000001c2060000000000000002a0810000004840800000000000000081103000000b081800000384000000000000000001210000000000018000003840c000001c2000000006103000006408180000310408000000000000000c810200000408810000002840c000000001000000061020000005080000000000080000212206000000a103
  | 8, 23 => 0xb0818000032040c000000000c00000c81000000007081800000384080000024204000000e102000000308180000038400000000000600000c4103000008208180000310408000020a2040000006102000000000000000214408000020a206000000a10200000808818000015040c000022a20400000061030000064081000000000200000000010000000610200000050810000002840000000000100000000006
  | 8, 24 => 0xb0818000020440c000018820400000000080000009081000000000000000000000000000a10200000000000000032040c000001c204000011510300000000010000002840800001902040000000000000008688100000150408000012a204000000e103000000000100000310408000018a20400000c4102000000000300000000000000018a206000001210200000000008000043040c000020220600000c4103
  | 8, 25 => 0x60000000001000000908000000000000000000000600000d410200000050818000045440c0000000000000000610300000620818000004840c0000024200000001610200000640810000000000c000021a2060000115103
  | 9, 0 => 0x10000000000c0000000004000000000300000000010000000000c000000000400000000030000000001000000000080000000004000000000300000000018000000000800000000040000000002000000000100000000008000000000400000000030000000001800000000080000000000000000000300000000000000000000c0000000000000000000200000000010000000000000000000060000000000
  | 9, 1 => 0x6000000000300000000010000000000c00000000060000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 8 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 9 => checkCutEntry dom_93 roots_93 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_640 : ∀ i, 640 ≤ i → i < 641 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 641 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 360 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920899777855575668977404215296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110009__k11_aux

theorem PEqualNP.Outside.V_meta_110009__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920899777855575668977404215296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920899777855575668977404215296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110009__k11_aux.upper, PEqualNP.Outside.V_meta_110009__k11_aux.lower⟩
