import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100492__k11_aux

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

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0c0c0000000000000ffffffffc0c0c0c0c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0c0c0c0c0000000000000ffffffffe0e0c0c0c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa00000ff00000000000000ffffffffffa00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0ffc0000000000000ffffffffffc0c0c0ffc0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0c0c0ffc0000000000000ffffffffffe0c0c0ffc0000000000000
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

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [90375074498144, 90255285182534]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd97a84a0
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280028002800280028002800280028440044004400440044004400440044aa00aa0000000000aa00aa0000000154000001540000015400000154000200020002000200020002000200020550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 112), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 7, 21, 22, 22, 23, 23, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [70, 71, 85, 54, 86, 55, 87, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 112, 113, 54, 114, 55, 115, 54, 116, 55, 117, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [91478897870432, 58442783213110, 91487957573717, 75965981341254, 75965744439381, 90323551733600, 56175274385462, 58374062759990, 90259596927046, 42980900954166, 75965744432725, 73835642057030, 72731366733408, 90255302025542]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 5
  | 5 => 80
  | 6 => 168
  | 7 => 44
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x87a91a815e696fc846f490811e6341b812d8a134
  | 5, 0 => 0xc46cc40fc2510b8bc1ff97c0c14b3f6bc00e96a3b942e250b66e4ebdb567f402b4e3716db26a80abb0563e1aad573795a7aa75b9a785d9b2a2bf4beca021c26e9b1e0bb4911845788de5100088073c2984178cdc81b947987f94fe307b9f0e6e7068639f7042ff2b6df8f2cb6ca2ad9568ce1d4d66849fc3649acd085d3fba1e5be974e85a2b823a5876f4465763eba654b9e807523d1b2b51f701114af9dc7843330f5641291c493a6ad51338a7bb1b3886be4838319b5837b61f2c349eb6a63453b75b2e030715297d7dd325bf52e320211a011e9f51b91a2038b717f02fb31342ae7611b07fc80d3cc70d0d2af6860abed2660a364336058f0f77005f6eb3
  | 5, 1 => 0xffec614ef409d5fcf0411bfceac5ffcee62f9e4ae2c9df40de4fdc76d48ea748cd25eea1cc0b4a5dcb1696b9c9047987c8ebdd11c6b8694dc6910d77c6236829
  | 6, 0 => 0x623d3b8f61405f0f60d3639c6018f227601281e75fce0b355f13207b5ecbecbc5e15f5e75ce866d35c9173975c711d225be974e85b9368e55abe33c85a4cd3ba55f7a60254e35e6552e8e531507a9e87506bf5264edae85f4e7510c54c026c3249d7b28a47f3807d46364dc54558998844752c35444d6ecd41f29f333fce55cb3f54c3c73c3240493b0fcc943a6ad51332ecf5c9306cef7a2e0307152bb7cfd62b56856828ec83a520ca0b611a6e52121835c6cb18138278176fd6f3164fe45615ef3910135bf421129ca1ab1001225c0f722d4a0e0204c60d9deeab0a5ed1060a53520d07a26698037e38b801d8b31b01739f520159ef50008465ad0011eca8
  | 6, 1 => 0xcf173baace11ab03cd5892cdcd33f6c6ccec8202cb1696b9cb057a63ca91b268c9410d48c86d6900c6ff8b21c1245bdec120e3dfc077cac1b91d70d1b7f6d7e9b726baddb689c67eb4df1b52b4b96cceb45f2be7b456e30bb3932d14b149e093afd9a2a5af903807a7844403a76764aca3797612a36351ad9ea0b56b9d85a9549b8348359b19da83961680b3918f841189b41059886f96a685c3903d8552916381da5e067fd99f4e7bfee0687b7a11847af90c4c7a68051b79e044d477eb383f7751cc367527128e74fef5e772cc42f470d9b97370a7f98c7088cd5e6f50da296eb151956bfe2a8468a04e1868190a0767379cbe64980b296390cb3c62ffda15
  | 6, 2 => 0xfee325e5fe32368efcf6bc6afcb86c3dfa5d9ca3f9170778f8ebe836f839533bf3ddb0d9f08528e8f03fbeeeee1b7586eda32f29ec3f2a8beb787581eb3ec7e1e91da5e7e7d710bce7adb4d4e6f95c7fe69571d9e5bcb3b7e46cd0d5e422cd46e359b070df952a18de988989dd3a5a7edb9481c8db161116d895eedad52f0985d3ddc970d2e2d68ad255aca2d20785f6d1b30fc8d06d80e0d01adeb4cf58402e
  | 7, 0 => 0xfee325e5fe93ff06f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1da8dfe87d3ddc970cf173baac5580fd0ae8b2317ab989b5c9c3a8c3992f883ab87baa2dc85e85c638381e5777fb5030879675eb67751cc367364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af5623d3b8f60f6a6646018f2275fbc4a4a5b2202474c026c3246782875292c55cc200bb9b71c990bba15eddc0214543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xec000000ec000000ec000000ec0000e0000000e0000000e0000000e00000e000c000e000c000e000c000e000c0cc000000cc000000cc000000cc0000ff00ff0000000000ff00ff00000000f0000000a0000000f0000000a00000c000c000c000c000c000c000c000c0ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff00aa000000ff00ff00aa0000ff00000000000000ff000000000000f000f000f000f000f000f000f000f0f000c000f000c000f0000000f00000cc00cc00cc00cc00cc00cc00cc00ccf000c000f000c000f000c000f000c0aa00aa00aa00aa00aa00aa00aa00aaff000000a0000000ff000000a00000
  | 0, 2 => 0x1f001f001f001f001f001f001f001fff000000aa000000ff000000aa00003300330033003300330033003300330000000000000000ff00ff00ff00ffaa000000aa000000ff000000ff0000ea000000ea000000ea000000ea0000ff000000ff000000ff000000ff0000ec00ec00ec00ec00ec00ec00ec00ec
  | 0, 3 => 0xff00ff000000000000000000000000aa000000aa000000aa000000aa0000f000f00000000000f000f000000000ff00ff00f000f00000000000000000cc00c000cc00c000cc00c000cc00c00000ff000000ff000000ff000000fff0000000f0000000f0000000f00000a000a000a000a000a000a000a000a0
  | 0, 4 => 0xff00ff0000000000ff00ffff00ff00aa00aa00ff00ff00aa00aaee000000ee000000cc000000cc0000ee000000ee000000ee000000ee0000ff00ff0000000000f000f000000000f000f000f000f00000000000000000e000e000e000e000e000e000e000e0f000f000f000f000f000f000000000
  | 0, 5 => 0xf000f000f000f000f0000000f00000f000f000e000e000f000f000e000e01100ff001100ff001100ff001100ffcc00cc00cc00cc00cc000000cc0000fc000000fc000000fc000000fc0000fa000000aa000000fa000000aa0000ff00ff00a000a000ff00ff00a000a0f000f000a000a000f000f000a000a0
  | 0, 6 => 0xff00ff0000000000ff0000000000005500550055005500550055005500553f003f003f003f003f003f003f003fee00ee00ee00ee00ee00ee00ee00eeff000000ee000000ff000000ee0000ea00ea00ea00ea00ea00ea00ea00eaee00cc00ee00cc00ee00cc00ee00cc0f00ff000f00ff000f00ff000f00ff
  | 0, 7 => 0xee000000aa000000ee000000aa0000a800a800a800a800a800a800a800a80000ff005500ff000000ff005500ff0f000f000f000f000f000f000f000faa00aa00a000a000aa00aa00a000a0ff000000f0000000ff000000f00000a0000000a0000000a0000000a00000ff000000aa000000ff000000000000
  | 0, 8 => 0xff00ff00f000f000f000f000f000f0ff00ff00f000f000ff00ff00f000f0ff000000ff000000cc000000cc0000500050005000500050005000500050ff00ff00ee00ee0000000000000000aa00aa00aa00aa0000000000000000e000e000e000e000c000c000c000c0cc00cc00c000c000cc00cc00c000c0
  | 0, 9 => 0xcf00cf00cf00cf00cf00cf00cf00cfff00ff00ff00ff00ff000000ff0000ff000000ff00000000000000000000ff000000ff000000f0000000f00000ff00ff0000000000cc00cc00000000300030003000300030003000300030ee00ee00aa00aa00ee00ee00aa00aaee00ee00ee00ee00aa00aa00aa00aa
  | 0, 10 => 0xff00cc00ff00cc00ff00cc00ff00cc0000f0000000f0000000f0000000f0ff00ff00aa00aa00aa00aa00aa00aaaf00af00af00af00af00af00af00afff00ff00ff00ff00f000f000f000f0ff00cc00ff00cc00ff000000ff0000ff00ff00aa00aa00ff00ff00000000ff00ff00aa00aa0000000000000000
  | 0, 11 => 0xff000f00ff000f00ff000f00ff000fee00ee00ee00ee00cc00cc00cc00cc220022002200220022002200220022f000f000f000f000c000c000c000c0aa00aa00aa00aa00ff00ff00ff00ffff00ff00cc00cc00ff00ff00cc00cccc00cc0000000000cc00cc00000000aa00ff00aa00ff00aa00ff00aa00ff
  | 0, 12 => 0xaa00aa0000000000aa00aafa000000fa000000fa000000fa0000ff00ff00cc00cc00cc00cc00cc00ccff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00ff00ff00000000ff00aa00aa00aa00ff00aa00aa00aa110011001100110011001100110011ee00ee00ee00ee0000000000000000
  | 0, 13 => 0xff00ff00ff000000ff00ff00ff0000cc00cc00cc00cc00cc00cc00000000000000005500550000000000550055ff000000ff000000ff000000000000550000005500000055000000550000fc00fc00fc00fc00fc00fc00fc00fc550055005500550000000000000000ee00aa00ee00aa00ee00aa00ee00aa
  | 0, 14 => 0xff00ff00ff00ff00aa00aa00aa00aacc00cc00cc00cc00c000c000c000c0c800c800c800c800c800c800c800c8ff00ff00ee00ee00ff00ff00ee00eefa00fa00aa00aa00fa00fa00aa00aaff00ff00ff00ff00cc00cc00cc00cccc00cc00cc00cc0000000000000000ff00ff00ff000000ff000000ff0000
  | 0, 15 => 0xfa00fa00fa00fa00fa00fa00fa00faff00aa00ff00aa00ff00aa00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6200804061c0804061808040614200406080804
  | 5, 0, 0 => 0x64428b00a0cb0d160141961a0402913a2c49c50664d8900a0c0983401419902600283222cb805065869500a0c69216014a0326345a831a480805064480100a3c70d1601418c1624028314104805
  | 5, 0, 1 => 0x63520b00a0d581120141aa1a2c02831a900805520c88100a0c8a8020148a1169c02a60664080506345a500a0c6a42a01419902240291462c4a25063410b00a50191422d48a01624fa833204f005
  | 5, 0, 2 => 0x280cb0d16a0d98d16014a032204c28332c80805063438b00a0c881127141991624e2831ac4200506044b000a0d78b3c0141a10c2c02831a185805064570b00a0c68b5a01418d5878028348845805
  | 5, 0, 3 => 0x66508b00a0c881760141ba022402990225380506640b900a0dc0d16015b8d167802833205b0052c345a700a0c8986a01419142540283103458052204c2700a50199022541996804028326345805
  | 5, 0, 4 => 0x64468b86a0d20b7801419902021283222e0805066600900a3520b4e01418d7e2c02832205f00506345bd00a0cc896a014191422c0294063520b5068459a00a0c88172014191420402832c2de005
  | 6, 0, 0 => 0x634c8b010981ce1a2c4cd6063660b12018191402c48064c0c88b780181911b00480622345cb120181911a26500606446c9160181911a2e40068c0c881120181911a540426064638b1201a303322c480606345c5120181911a2e2006
  | 6, 0, 1 => 0x644c8112018a032235a0b6064698b12898003320448050644b0d160181911a405806000cb0d160141911a60a806074868b1201a88322345806000c8813001418d16680426064468b014181911a04042606446cf12018191142c4806
  | 6, 0, 2 => 0x2235a0b4e0181d71a1048060634589ac0181911a2ea806073868b3c018a0322345b66064468ba80181911a24a8060634495340181911a6c4806064469e2a01818d3224a80606445813001818d1660d00606446813001818d322cc006
  | 6, 0, 3 => 0x6446811201818d6890580606446a41601818d322c480606340893401ad111b644806064468bb001818d1678d00606645811201818d1760d0064c0c88d2a0181911a04f006000c6a41601418d32044806284468b129d818d322cf006
  | 6, 0, 4 => 0x4c0c88d160193031a2cd006063868b3c0193032234080606446de160193031a6458060644695ba0181911ab0480606345843c018a03222c4bc622345b64e018191422c48060645a0b7801818d1624d00606445dc1201ad8322345806
  | 6, 0, 5 => 0x1e0c88d1601b1911a2c49f60634589600181911ac45806280c88d170981e222345806222c4bc4e01888d462c4806064468bc20181ab1a2c4806064468b018181df1625e006064578b120194832234580606445b6780181911aa05806
  | 6, 0, 6 => 0x647501120181911a2c069606446e81601819116f0042606446b2160181911ad0a806280c88d1661888d169f380606446b2020181919e25e0068c44e8b120181911a2c49c622345a7010981e61a2c480606446e5120181e4322c4806
  | 6, 0, 7 => 0x6446b416018a03223459e622345984e018a031a6458960635a0b3401800322845805065868b120181911ad0080606446ee1201818d32d0580606446b62a0188b71a2c4806064468bda0181ec1a2c4806280c88d125581911a2f5806
  | 6, 0, 8 => 0x77c68b1201818d16d8d0060644598780181911a05b0064c0cb0d1601818d322db006064798d160181911bc84f16280c88d1625888d1255380607c068b1201b78e1a2c4806280c68b1269819168845806b6501911a2d8a0322340896
  | 6, 0, 9 => 0x6446896a0181911bd448060644089008981991624022622345894e0181911a8458061a2c49a4e01ba032234580622340894e01888d1679380606e868b120186991625380606445d47801818d322dc80628981911a2d81911255e006
  | 6, 0, 10 => 0x644589780193111a2d380606446f61201818b12f0d0060644089780181911679e006063520b120181991625e006
  | 7, 0, 0 => 0xc68b1268036f064468b1201c003223408900c001911a2cf006000c69916240303223790b1201c1ce223458900e001911a24a806000c88d16600346064468b1201c1911a2c4bc00e001911a2c0426064468b120113a6064468b1201c1911a2c4803ef681911a2c4807
  | 7, 0, 1 => 0x64469d1624038322345f71201c1911a2c4a700e0c8d31a2c4807064468b0224038322345d91201c1911c3458900e0c88d1610480700981911a2c0363064468b1201c1911a2c49500e0c88d682c4807075c88d1624038322345893401c003223458900c0c88d322c4807
  | 7, 0, 2 => 0xc88b12f0030322345890135c191f23458900e0fc111a2c4807004468b129c0300064468b6c018191d43458900e0c88d1624071700501911a2c4b0006446b4160181e4223458900e501911a2c4807
  | 8, 0, 0 => 0x1911a2c4806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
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
  | 0, 0 => 0x1e000678007c00000600007c00000601e07f1e0000780078000007ffff8000000780006400000001e07bfffff8000000
  | 0, 1 => 0x198007ffffe4000007fe0000e03e0781f87fe0000780007c1e01e079e67be0000781e07f19b996659566000007fe0064
  | 0, 2 => 0xffc7f9fe0f80198007fe0064e1fe1f861984000007ffffff198007fe007c19800664007cffc007fe007c1e39e679f67f
  | 0, 3 => 0x19800664006400000781f800e03e000000001e000079e07b003ff801ff83e0000780007c003806019066
  | 0, 4 => 0xfffff800007f19b997ffffe61f80007800781f80067c007c00000781f800e03e0000000000380601f07fe03e0781f800
  | 0, 5 => 0xe03e0780007c00380781f87fe07ff983ff831e01e0780078fe0007f8007c198007e40064003807ffffe600380781f866
  | 0, 6 => 0x7fe0000e646699a6a99fffffffe1f841fb9f67df77f1f8007fe007c19b99665f57f1f81e67de67f1ffff87fff83
  | 0, 7 => 0x1980067c0064183986619466e67ff801ff9b1fc1f87e0780003806659566e00007fe007c000006000064198007fe0000
  | 0, 8 => 0xe03e0781f87fe03e07ffffffffc000780078e006018068191fb9f000000019b99000000000380001e07b00000079e67b
  | 0, 9 => 0x1fc1f87fe7fbfffffffe007cffc000000000ffc00780007c00000079e600e03e0780180419b9967df7661fb9f6659566
  | 0, 10 => 0xffc1e7ffe67f003e0001f80319b9966595661ff9fe7f97e6ffffff81f87fffc1e7fe007c19b997ffff8019b990000000
  | 0, 11 => 0xffc1fffe07fc1fb9f079e67b01b816041104e03e0001e07b19b997ffffff1e01e7fffffb00000079e60019bffe65ffe7
  | 0, 12 => 0x19b990000066f98007e4007c1e01e079e67bfffe07fff87fffffffffff8019b997ff9566e046098208801fb9f0000000
  | 0, 13 => 0xffc007fffffc1e01e079e600e64668000019ffc007fe0000e640019a0018fe3fe7f9fe7fe646680000001fb9967d957e
  | 0, 14 => 0xfffffe6595661e01e001e07b18018061e47b1fb9f7ffffff19b997e5fd66fffff879e67b1e01e0000000ffc007fe007c
  | 0, 15 => 0xf9bf97e5fd7ffff997ff957e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e9006f8a07c6a9006a8a07c6a9aa6a9e07f5e0002f8a07895655fffffa8a89007a8a06c4a0aa2a9e07bfffffd575fd7
  | 0, 1 => 0xbdf55fffffec954007fea028eabea7a9f87fea9aa7a9e07f5e0be2f9e67bea9aa7a9e07f39b996659566bdd007fea06c
  | 0, 2 => 0x954559560f80bdd007fea06ca1f41d061984000002a8a028399006eca06c7b9006eca07cffd007fea07c7ebbe6f9f67f
  | 0, 3 => 0x95655d575f80399006648064802407a9f828fffffd575fd75e0aa2f9e07b002ff8015f83ea9007a8a07c28b886219066
  | 0, 4 => 0x6a9aa0000057bdfddfffffee7f9006fca07c7f9006fca07c95655fffffa8eabea50158576abaa6a9f07feabea7a9f87f
  | 0, 5 => 0xeabea7a9f87feabea7a9f87f806ff9035f835e0be2f9e67bfe9007f8a07cb99007eca06cbdfddfffffeea8bc87a9f86e
  | 0, 6 => 0x95655fffffa8c646699a6a99b5f55d561f847fbbf6fdf77fffd007fea07c7bbbb6edf57f7f9be6fde67f156ff8575f83
  | 0, 7 => 0x3d9006fca06c38b986619466422ff8015f9315415856078039b996659566ffd007fea07c289006208064bdd007fea06c
  | 0, 8 => 0xffffffffffffffffffffffffffd007fea07cc20621886819fffffd575fd739b9944515466abaa6a9f07f5e0be2f9e67b
  | 0, 9 => 0x5f4bfaffe7fbffffffffffffffd005560054ffd007fea07c95655fffffa8a0b4050018043db9d6fdf76e7fbbf675d777
  | 0, 10 => 0xffdbe7ffe67f002ea0015803bdfddf77dfe63df9de7797e6ffffffffffffffdbe7ffe67fbdfddfffffeebdfddd575fc6
  | 0, 11 => 0xffd15ffea7fc7fbbf6fdf77f21b014041104eabea7a9f87f39b996edb56edf6ffffffffb140142f9e62839bffe65dfe7
  | 0, 12 => 0x289880000046fb9007eca07cdf6ffffffffbfffea7fff87fffffffffffffbdf997ffb56e8044090208807fbbf4555757
  | 0, 13 => 0xfff55ffffffc5e0be2f9e67b420220000011ffd007fea07cc640019a2018febfe7f9fe7fc64669124a917fb996fdb57e
  | 0, 14 => 0xffffff77dff75e0be2f9e67b5a0ba2e9e47bffffffffffffb9bd97edfd6effffffffffff5e0be0514653fff55ffffffc
  | 0, 15 => 0xfbbfb7edfd7ffff997ffb57e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 122 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 122 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 122 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 122 then wireAt i else 0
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
  | 6 => 30
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf21024fae96f9a06af11f8ba720625fc20ca0b61
  | 6, 0 => 0xfa3cc45cf610c9ebf105ea0bedd03677edbd8510ec668661ec4a942ee7ff289fe1d11418e1bfe3c0c211ee2abdcc7eafb73a2bf3b29fc0b0a2653074a1ead3cd97b443108f4cbc8c8b4925fd7763797b66c2c4d160f6a664467828752a69763b235584151c990bba1b88201e178a9df516ac5a980f1db71a
  | 7, 0 => 0xfdf919b2e37a9bc3b99b7f08b81bd132b16773e67ec2570e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x401008020100402008040100
  | 6, 0 => 0x1004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 80 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 84, 84, 84]
def r2sG : List Nat := [85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109, 88, 112, 85, 89, 113, 85, 92, 116]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [84856161187936, 58400035070008, 84890787274837, 89185890678872, 49603874938936, 80440933045600, 83752354396512]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1626a62
  | 5, 0 => 0xfd634e49ebd15028e6ae51ff729259316a98d73459e59e8a4812b41b27e37cc4
  | 6, 0 => 0xd61221bdce189fc0ab927ca78b634550606071c44f5118b427f2bb881cc4b5b9
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccf3330000333300003333000033330000808080808080808080808080808080800330033003300330033003300330033cccccccc00000000cccccccc000000033200000332000003320000033200000cc00cc00cc00cc00cc00cc00cc00cc033333333333333330000000000000000
  | 0, 1 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33203320332033203320332033203320cc000000cc000000cc000000cc00000333333332020202033333333202020200000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333ccc00000ccc00000ccc00000ccc000022222222222222222222222222222222
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333303030303333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x199c1028ccd2815833040a3095605304aa028d214014e3304aa3314805
  | 6, 0, 0 => 0x186285818c18a140638cc18a18668a080600cc12814666c500680cc1401866785006
  | 7, 0, 0 => 0x660c5006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffffc001fe001ff00c0c60604607fc03ffe01e01000007ffff8000000180001ff00ff0007f87fbffffe0000000
  | 0, 1 => 0xe0ffe787fe7fc03ff181ff1ff00000000007f803031fffff8100fff807ff803ffffe00001ffe0000780007fc733359999599
  | 0, 2 => 0xe0f0e7878678783c39fffffe1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2aaa82abfd551feaa1ff24c0c60604606d803f5401e0192aabfffffaa9b5551aaaa1ff49ff02aff87fbfffff5555f55
  | 0, 1 => 0xedffe7affe7fdb7ff1abff1ff495502aaa87fadbabffffffab00aab80557801b55500000155ed5547aaa87fcf33359999599
  | 0, 2 => 0xe4f0e78786787dbebffffffeb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x1acdef99
  | 5, 0 => 0xe01d00f7d9ca52a96b67b747564c64572cb8253b1c106d60
  | 6, 0 => 0xe15f7ebec3e03a5051458ca53d85d3a8328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x20080000000000000000000000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 14, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 78, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 54, 58, 114, 54, 60, 116, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [50707631202360, 81562271375430, 83752369145440, 81493485828184, 90323671332960, 81579116738656]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff280f89d0616469767e3112
  | 6, 0 => 0xef1d8f749c410ec277c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aaa80002aaa80002aaa80002aaa800055555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa01010101010101010101010101010101000002aaa80002aaa80002aaa80002aaad5555555555555550000000000000000
  | 0, 1 => 0x2828282828282828282828282828282844444444444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x532705645325432105
  | 6, 0, 0 => 0x4398106045320553987066453986
  | 7, 0, 0 => 0x4539806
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
  | 0, 0 => 0xfffff800003ffc00001ffffffffff0007f8003ff000001fffff00000ff0007f83fc80000001818c0f00fff807ffc00fffffe00000000
  | 0, 1 => 0xe0e0c707873c3c7070c3999accf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6d5000002aac00000daaa8554ff4907faaa3ff24a4abfffff55449ff024ff83fc89091449818c0f00b6f80555c00ffffff25557aab
  | 0, 1 => 0xe4e4d727873c3cf0f1c7999accf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 4
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc5e37208262d16c7275d9046e78b6ad
  | 6, 0 => 0xfb022fcec9dcc0d174fd9582297cd64f14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8020100400000080001
  | 6, 0 => 0x200000000080000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 79), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 14, 15, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 78, 79, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [56209636874296, 84865153578566, 91591441663573, 84856192517728, 50707681337656, 91427828031558, 83692625548614, 82597309200472, 58477277365815, 91393468424280, 84890820829269, 56209652080696, 82648514443360, 81562288218438, 84865151557702, 91487957573717, 56209634123830, 49603841516088, 84787741476440, 91393503869016]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 96
  | 7 => 815
  | 8 => 505
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfa27e1367164cdcb694c994d5f23e37f4a9b4556
  | 6, 0 => 0x9f2bd6b49819587b97a0ce3793da41a38cf978fa8cdb9e19861802ab8600ba3f7f54d1e87f54a5df7e3244537aa7367d78383b357621481870b02a4c7009635a6ee35fbe6daf9e1a6c79f4e36af6ec675dbf53745d2c75f35a5c275f5a17328f59790315594311d456783174555ff2464fcc1d144c4598704aaf9dc24a219f0048599ce0485985ad479dd11044038962435f44f93f62d82b3eead9303cb330993b65de9838b6c3cb3701c37134865d0c33f2aaa72dda48ac2d4696472b5471202a181f0f2972f8c428ec7d1924a85cc0236a25c8203985391c0690c31b5bd4e317eb32c60edbb5ef0cc4c2d20b66cb180775e91b05fcc658047c4d1002c6d1b1
  | 6, 1 => 0xfe9618d9f8dbd25df75b44eff6962f43f5d78a13f520983df490ecd5f22fbdfdef22fb52e876e6f2e6dc152de6372707e54ce02fe41ccdc4e359c2a1e043ab3cdf4548b4dcadae41dbb93e81db69d5e4d8a9f0f8d78a866ad12d4ba0d071a75bc9c592fbc59694abc11ed75abddd2aabbd07ea8aab4cce7aa9e1b883a2a921c0
  | 7, 0 => 0x13f3707213db80c413cca60e13b0aa69137d159a13525e141217d09b11b8257d11542e0c1101aadf10f0ded710d0e74110c2f505107ee1450f944e600edbb5ef0e9ae28d0e3a65150e262e370e02eb100d683f020d3044cc0d05d0f30cf472090cb169890b37ca880b0bcbd80ac3c2f00a91bd830a5779500a35e04f09cbe13e08ff05a5089a90f10854b33408439c0e07f0224907b3f6a507809de4077df47207538b61072b8fbc0703f3cf06e6a5af06a874ac05b0d54a0538722e05356f3f04e2684b0472b37b0453a716040352d80402e116037b898703747a5c034829b803037fac02225ac90217f6ea018444850173efe300ed565700bd337000a77701
  | 7, 1 => 0x2457c9732409cb5223daaaca239e17062378220f233d998e2334551f231151c22304fb0d22cbbd5722b4a6cf224572c02233794521f97daf21e866892141864720eef90520bfad6f20ae55401fb278471f83d1e61f58caf81e40eba91e15127d1e0400751e01f7391cdf080d1caf01861c71e4881c1b4f211bf5e1041bc4a2331b995e601b8667f21b0c98891abab8251aba81ea1ab409c31a8af6b41a1ea2181939f47c18b820461885cd54187aa23a1874ded0185335d2184b5e31184137a01815c0da1800426c17f3691517c4581e179f56e0178158301779615f175e0d311749637516f4d72516aed34e166030cc163044fe15e1007b152e337514918ffc
  | 7, 2 => 0x3d2edc593cf23fa03cd70c963b8dcaae3af7f12a3a12801f39f0f12a39c9e253399419c3393dcc7439319ee83927368d38dddf4336fcb22836eb9b0236c2c6103675ac15365aa9d43652973f36269e4a352a87163504a78033d1b98d32d8423c327dfa053164e7e8315b24cc312906ef30ea05063096061d2fa77c282f54374e2f3605002f30353c2ea3725f2ea2529b2e1b004c2dcef4e22d46e0c92d457aa52d25a52d2cbc75032c0bc31d2bb254ba2b895bc02b87e9732adb17f52a7dbc5d2a23f4e0299da0842931c02928e734462831dca627e586f327db75e5278b7ca5267a268c265d76572604df58260419142559c8a3251ff9a0246cacb8245a8f77
  | 7, 3 => 0x4f9b58fd4f475a144e04f6154dd2f6ac4daf738d4d9dd3c94d974eeb4d7ce0cc4d6c88044d4045134d3320ad4cef0acb4c83a5fa4c44d5cc4c0247bc4bf834c04bf7bf074bda97b44ba9c4c84b4d97c54afb74aa4ac5b9a74abd17144a80849f4a256f2949f2511e49dd75b749c3ddf9498c6bec485aadf0484b38dc48471d164800f8fb47b536f4472c79c246bbdc0646ab16ab467018b64642f66b455f45b645553f8844c5664a44b37bcb44390ab24434ab2043d6326943463cbe42d04324428bfec1426d23c9425cbab84234e40240d2088b406732c9400fc7a63f8ec7693f66c3a93f61959f3ec585cf3ea2494b3ea0d5ee3e5784fc3e0eeced3dff59f2
  | 7, 4 => 0x6482279c63c74c1963686534630a18df627501436252acaa61b207b26181971b614187b8610e0eaf60fcf78960c2b5c860690db55f81e1d65f57bf115f0410315e3388f15e2af37d5dde03f45d557ca95d4a518f5d448e255d1b37b95cdf973d5c6f06355b2f385c5b0364165ab414e25a9269665a3f1ea55a25d2055a18f8a059fde2ca59a76ea1593190ac58fc3f3e58d5cd7657ef206b57b3b76857b3aed6578f333a56b5173b56650c99563011c755e5f96d55d15a34556ef3b354c5c3a154adaf9554ac18085463fdb553b74a9a5392541d536a91e253580fea530a146a53028e6b523ac7af51faa8425127d968510e3f3a50ffbcde50ce9b0e50163bdf
  | 7, 5 => 0x75b65fd3754e146e74ffc07c74d11cd3744c28c0740744aa73dba24373a2ad457318b35072cc7d5d72562a0c72395a88721be5d9720d509e71ee1d6671bb686170b1481870abd6ca70607915705687a3705255ab7034ea246ff9f4c36f4ed3d16ee14a5c6ed9ebf36e93a4626e36c65d6e295eb96de78ef06dd475796da1d0876cf2899a6cb6ebe16cae71b66c8e4d4f6bc2002f6b47c2456b34f9f16af45aa56acca3e36a4db41f6a38353a69f72db069a3cd4069944ca76931d89668c8a28a68ba7f13685310e8683535fc67f50e0767828600675cdf6967429e446715221566fc8cd366c92d0466b815de6620dbfc66028f3c65f834e66566451d653df486
  | 7, 6 => 0x8be6761c8bcf54e98a3541e589517772894eb3d188cdd0f988a5e1be883a1e28880948ff87ef607b875bae16868ac88b8645f255861c2e0f85c6760c856969d5847892e4845e76be83337b938327345182cf09478266625e82649a208255a15a81c1eef580e6c36080b06233807220478022a2eb7fcfd85c7f1a61ac7f0b25807ebd748f7ea358697e0913087e014e3d7deab6337d86201f7d2177ed7d13eaf27d0d2faf7caee35a7c45d2bd7c06d0a07bf5e21c7be6b32d7bb9b36b7b9f24317b57b2a27b2246947b205a2c7ac0487e7a804b16796f77757923b56e78e6f50e78af36c1789f8271789757187856e10177f5cd5476f257057635c75675cbffee
  | 7, 7 => 0xa2939eb3a1d88848a1d49452a1bba7cca1b458e3a1805d3ea16164ffa010f3e09f73db939f3780289ef5815a9e2701e89e1963d59e18a1319e103f359e0341399d16f8909cb2a2349c5450049c0cd8479be78a539bd8e9f99b92527f9b7673659a552cae9a383f6a9a16eac299d39a8b999572f69886f9ef988194bd987ee210984822e497fff7a596c8486894f202d493dbdd1893921dff937bc7e492cbdb9a9254013c9210642891e919b991d10b0191b217d3919a97cf917a4b4e912e894790faa97290e847ba90c20f4b9079741d9063591e8f9568fc8ee289038ebddac68e8f31768e51afca8dc931fe8d39a9fd8d32f1478d321c798cadea3e8c31d038
  | 7, 8 => 0xb32dd002b30675b2b2df2d80b2b73e45b23aac22b20a6775b13fee63b1108cb0b0eb5c7fb08b28f8affe681aaf9c5338af91e392af7c2f46af750a15af586127af2ac814af1a1f3baecd5a69aec6dd05ae96cd4fae46bcf3adbefb81ad4b575dacc4bd5cac82173dac65e7a8ac5bd2c7ac523555ac124d99aba21d90aafffa6caa9420a4aa5056b2a9f54c86a9f31830a9e134e3a9db4af4a978411ba92d1504a7df69cca7d8b92da75ba966a7596435a75735b5a71f4004a6d67604a69dcc48a681b707a6572f44a60106a0a5ecd2b1a56f79faa5577d20a53e5d47a5037e37a4dddfcfa4d3afe8a497090fa49337c9a44775c2a3f43a8ba3b43106a30fcab5
  | 7, 9 => 0xcb03894ccac3a190ca4314b5ca3a5173c8e03e5ec8c84686c80e3263c7778c84c6db6c58c66d6c3bc5eadf37c56d8e55c56630fac537b917c5330afec53154c8c47e3942c47709d4c427aa15c4198dc8c39c7124c39a01c8c3246cf4c2cd0c77c285137dc283dc0cc1dcdf04c1d8c557c17e92afc170ff63c0f11e14c0c99b53c0ad224fbf83f7c1bf40bc43bf33a383bda6d551bd67066dbcf52ed7bcb8b0f6bcb49530bc6486b8bc21c0afbbd7c7acbbc864ccbbc3745abb34bab4ba9baf43b9f80808b94cd0e8b8d73c9cb89a4bd5b846c6edb73dbb3eb739b4d9b6d3c395b6a0808bb5c9bb84b5b8f130b57b861fb5371cfab530286ab5049979b3dd09e5
  | 7, 10 => 0xdd29083cdd17d239dc71d6f2dc4734e7dc198727dc185a64d9c529f5d969bdaed94d033ad92b7bc2d8b3a6c1d8ab8c6dd7b762f6d7835ce7d74b9fccd72631afd723b091d66a4724d5b7f70fd545c405d4a2d4acd42cda16d3e17c61d3cffe8dd3c5372bd3b5ed70d39f0defd39c51fed39afbadd37baedcd2f4a8c9d2ba8ec5d28a48fcd25c038fd25b286bd2514c02d202a09cd1b7c9a9d168923cd10f5981d0ef2915d0dc7e4fd0af28cfd0a2f2eccf7d6142cf765337cefcf6b9ce9ae0cdce85770ace4da72fcd9d804ecd8d7ed0cd7830fccd2dcdf1cd2b7e07ccf1fc32ccb0237dcc88d239cc669e25cbaf31f0cb82671bcb761153cb37e1d1cb214f4f
  | 7, 11 => 0xf38b7a51f3667ca4f30616abf2f19ae5f26ec657f264f621f2536c16f25056e8f2366f09f1750b6bf0ffa219f0b3f493efd50b66eefe3d26ee858cb8ee5ea42fee573222ede0a3acedab5e4fed4a3ecaecb0f16ceca9b022ec953893ec4ed445ec1a5c24ec1a55b1ec0c0acfebc656c8eba62559eb6b3dcfeb477ce2ea5ac554ea5587dbe9df6642e9d2a346e9a35f3de8773174e7d97a98e73c13c8e6904ae3e668c321e6311454e5d3c32de5abbc3ae54c9494e49e3efbe4205b86e293de15e23cc773e20e9720e13de105e10476d7e0b26669e08e32fbe062fcdbe02fe6a6dfc005fcdf358e02dee69a17dea08034de50faa1de096a95dd749ccbdd455094
  | 7, 12 => 0xff8bcad1ff797c13ff3d0c90ff3a73d5fef68ba2fe0093cffd9c6aa0fd97ee0efd8d0b63fcd3c5d1fc792c06fc6db308fc67ec09fc5978d2fc09642efbc92630fbc6e395fb9fd784fb0e9d19fa88a085fa06cc4ff9c94e43f9b12052f9a9375ef96935f7f8e60afef8dfb671f8b68fc1f84907b6f7fd7f57f7f01294f7aedcd5f7ae3510f78595cbf766e720f75ce064f6be1b59f635287ef5e03c05f55cc17ef51b9b1bf4f61812f4959a9af46e1d1ff4694b06f44badfaf40e2fee
  | 8, 0 => 0x2073dbac1f714bb31f6c42e51f1de2f31ebe6d631cf51ab41bfa5e071b7a5e6c1afe2ed51a80a4a91a69146e19cec22119adf713191da05118f69717182316f117beeb92179e92531783eafc15ecdf7b14e4c638144d75e4143b447a13e03d4013d5d67113b9b29913b0aa691398ef5013525e1412afea60121250461134d98b10cf47f7100ddd370fd78a7a0ea43b7c0c6f7aa80c3965cf0b0609310ab35a530a7c280e0a7b81a90a6e173a0a4627ff072b44210703f3cf06f8520306d864de04da4117048b09aa0455b23903c5ab720335e21d02c61e3b02b2e7c0029f3d030207384501dbcf0801701e9d0163536b01203cb5009aa86a006724390028e6e6
  | 8, 1 => 0x3e70b6583ceb48163c72e43a3c5548163c47a3c83bef7fd43b772aa23ab903833a3de66b39def1f9394fb8b438b598033804dfb9379bce513758d8c136703f89360b2631351f28e73517af4534f2412834a6bbf33415ef49340a2dc333fa8a6f3380ffa7331bd8e23271372f32624d2e321af5983158e5f730f8a76830ba657c2eeb9d9e2ee480802ecb0af82e8161812de250752d9c2f0a2d5db3a82d137bb42c54b4db2b61d0852b1fd4852adb030f2a7f57d22a4383fa2a23fcd82a134ad929cf964b292cd5a028f77bf628e371b928d33cda283e1289278bc2742770017727335ae8265163082603f20d25cf8ed224582c84224ab559216a7a5e20d53b2f
  | 8, 2 => 0x5cd9d4965c99a7b05c09abb45b104e755b03cc9f5ad63cb15abc8ed05a3189ca592756c658afec95587c40115709eed656cab3625627727b55d71e3d55b0691a55802c59551bf51d54b439e853af9a6d53580fea52f4ce4052c74340527b426651e8ca485193eedc50f2b44d4fd860234f3dc68f4ee79c974d5b0f1f4d4d1ae64c976bcf4c5c6bea4beff0934bda97b44b9d19a84ad6c4c94a80849f4a225d6049d14abc4982a83a48c49ed048262bfc47b4076a47aa8650479eb2bf4747e7a84729fcca460f732745c4a49d453a4809451c491b451304ac44a1f9124464ac9d4424224d431145a441bedf38416b83fa4157e9544129e34b3fb6052e3fa2db91
  | 8, 3 => 0x79925e63796de2c778bbf1df78684b4e781bbe887761408c77180559770394487646b1b375ae762f756a51b37433b9e77432ac4a74202eff73d6544573c806ee739aba4d7349f806731551ac712eded371246430702538917014b70e701382ee6ecdba586e99fac66def1a866ddf9bf86dc9ac696c7230226c3fb0cc6c2af9786be59fe46bd100ab6ba28d866b6945db6aad1ab56a1f299669f7689d699823836990f250698745fb6905f1de689a8b9366a83bea6633c4bb66337e2b65cf86ba65ac0cb865a0717365386bc5648b31c76252acaa61c4ca09619d587e61437d3a60de9ed75ffebdc45ec4e5225e76f40d5e46c38d5d2960755d220a4f5cf92bd1
  | 8, 4 => 0x9953801d98a02c339856c76d9838f14497c1956c973ed5bb969dce7694c2039894a40e89948b20549430861d92586433924c0e4490f3b9b090bff9e9906cc8fd8fd5b8278f7e85b78e51afca8d8d8c8c8d1ef3018cf5db518ca08ee28c2c63ac8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b1197d98af104c38abc432d8ab1aaa88a31c075891d8b73890870db88f3d1a288d988be887d9a7e878f7c00873abcfc86b0ee8f869920c3863e8dca85a5fba68338b34d8335bccb8269d18281a0fddb81609163815e91d780bf2f2980761e00805cdfa17fc58d287f1aac2e7ee8f9c37e439ce07e29734e7cc8d37b7caee35a7b6994847b0410d47a915ed179eed83c
  | 8, 5 => 0xb89cf869b88be143b7f3667ab7687b7fb7304f88b6e81122b6d8d75bb655f301b54ee1f2b4e46663b3a73663b2eae545b2de2e72b2aee19fb23cd91ab1c7f7b8b1969067b1835a13b12b8a76b0ba412eaf29480eaf1e1cf4ae97cbcaad512624abd1ae2faba72f48aaab0016aa8f5ebaaa2928b5a9167427a8836763a7a52599a7451c10a7325707a6132c8fa5e1048ba53e5d47a4dddfcfa44f8f04a3d3bf86a3bc95ada2bcd0bba2856c09a1b7ccb9a0580e3a9fdffdca9f7083209e80c2f39e57715f9d7dd3be9d74f3089d5b9bb69d5b548d9d4346a79c702a6a9c5450049ac5a49b9abe4f199a24df759a1f04419a1ae87b99eba472999d40fd99563c29
  | 8, 6 => 0xda79ad23da67937ed92f797bd76b586dd7575791d744e4e4d702bf77d64c5e49d6324223d6069045d56a2110d513ef94d4f48d21d4a2d4acd395ba5ad2ef3c3dd2e7ae7fd170931fd134612bd0a58c92cfd519a2cf2a06eacee4c0d7cdfdc547cd75390ecd1d64afcd1adb1fcbeb459bcb9ed109cb56f0a8cb0bf4d2caada87dca6f605dca247a61c9a9074bc95ae30ec93813c2c8056c20c78ef939c749d4ecc5abd254c57678aac4c3a943c4724e40c35c2706c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5be9151c1bda79e73bcfc50b1bceb6dddbcb08eaabca76cc7bc358b80bb314856ba7e2584ba193071ba09eb20b917cd8fb8e8ed7ab8a6039a
  | 8, 7 => 0xfe9888c1fe02d276fde618fefcfd74c7fc566e63fc53be82fbd7cab9fbb7c077fba678c4faea3f8cfa46cffdfa3b72c5f855826cf8213c27f5fca222f5a78aebf589f083f52ca743f4e5aef1f43ab31cf2d80fa1f2cdd8a2f0fa02bdf0c94cbff062e301f02010b5efd70c9eef56e089ef463ff4ee5c5056ee573222ee43f5cfed235708ec49cb77ec02065cea5ac554e9ece1f0e8083267e7b46f4be7a23e5ee6c9add1e6b6c017e646e807e60659a2e591dc4ae548998ee5439b84e4fa4eb6e3e7eb29e24d3f82e0ad28e6dffc3c88df7e4a35deea97d0de2301cddd2676c2db9cc1d4
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784dac79d07d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b398956eac905a35aa83b7faa11191f4904481bd867a875885e9baae7be7163e6992b6f75c4f4d0e5c19f3644d8b8bdc475dbbe83dd5d1c130be63352efa4227227957f719d93785120d0f3e0ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00e0e0c0c0e0e0c0c0c0c0c0c0c0c0c0c0ffffffff00000000ffffffff00000000ffa0ffa0ffa0ffa0ff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000ccccccccccccccccccccccccccccccccc0c0c0c0e0e0e0e0c0c0c0c0e0e0e0e0ffffffffffa0ffa0ff00ff00ff00ff00ffffffffffffffffffff0000ffff0000ffff0000ffff0000000000000000000000000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff
  | 0, 2 => 0xa0a0a0a0a0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a00000000000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffffffffffffffffffff00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffeeeeccccccccccccccccccccf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000005f5f5f5f000000005f5f5f5fffffffffa0a0a0a0ffffffffa0a0a0a0
  | 0, 4 => 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffffffff0000ffff0000ffff0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffff00000000ffff000000000000ffff0000ffff00000000ffff0000ffffffaa0000ffaa0000ffaa0000ffaa0000ff00ffffff00ffffff00ffffff00ffff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 0, 5 => 0xffffccccffffccccccccccccccccccccffff0000a0a00000ffff0000a0a00000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0a0a0ffffa0a0ffffa0a0ffffa0a0ffff00000000ffffffffffffffff00000000ffffffffccccccccccccccccccccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffff00ff00ff00ff00ff00ff00
  | 0, 6 => 0xcccccccccccccccccccc0000cccc0000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f00000ffffffff00000000ffffffff0000a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaae0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffffccccccccccccccccffffffffffffffffffff000000000000eeeecccceeeeccccccccccccccccccccf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 8 => 0xffffcccceeeeccccccccccccccccccccffffffffccccccccffffffffcccccccca0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffffffffa0a0a0a00000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffe0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 9 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffccccffffccccffffccccffffcccc0000ffff0000ffffffff0000ffff0000a0a00000a0a00000a0a00000a0a00000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 10 => 0xeeeeeeeeeeeeeeeeccccccccccccccccafafafafafafafafafafafafafafafafeeeecccceeeecccceeeecccceeeeccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0afaf0000afaf0000afaf0000afaf0000aaaa0000aaaa0000aaaa0000aaaa0000cfcfcfcfcccccccccfcfcfcfcccccccc
  | 0, 11 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffffffffaaaaaaaaffffffff0000000033333333333333333333333333333333fffffafaaaaaaaaafffffafaaaaaaaaaffffffffeeeeccccffffffffeeeeccccffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaa0000aaaa0000ffff0000ffff0000
  | 0, 12 => 0xfffffffff0f0f0f0fffffffff0f0f0f055555555555555555555555555555555ccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffff00000000555555550000000055555555aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 13 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0000000000000000000000000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f00000000055555555ffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffcccceeeeccccffffcccceeeecccc
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f0f0f0f00000000000000000afafafafafafafaf0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffaaaa0000ffffffffaaaa0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 0, 15 => 0xffffffffaaaaaaaa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffffeeeeeeeeffffffffccccccccffffffffeeeeeeeeccccccccccccccccff00ffffff00ffffff00ff00ff00ff00fafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffffffff0000aaaa0000ffff00000000000000000000fffffffffffffffffffffffff0f0f0f000000000f0f0f0f000000000aaaaaaaaaaaaaaaa8888888888888888fffffffffffff0f00000000000000000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 1 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccf0f00000f0f00000f0f00000f0f00000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0eeeeeeeeeeeeeeee0000000000000000
  | 1, 2 => 0x33333030333330303333303033333030cfcfcfcfcfcfcfcfccccccccccccccccffffffffaaaa0000000000000000000055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa
  | 1, 3 => 0xffffffffffaaffaaffaaffaaffaaffaaccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c03333333333333333303030303030303055555555505050505555555550505050cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 4 => 0xffffffff00000000aaaaaaaa00000000eeee0000eeee0000eeee0000eeee0000aaaaaaaaaaaaaaaa0000aaaa0000aaaa55550000555500000000000000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffeeeeeeeeaaaaaaaaaaaaaaaa00000000ffffffff0000ffffffffffffffffffffeeeeeeeeffffffff00000000
  | 1, 5 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffffaaaa8888aaaa8888aaaa8888aaaa88880f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaaccccccccccccccccccccffffccccffff
  | 1, 6 => 0xffff0000ffff0000ffff0000aaaa0000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffff50505050ffffffff5050505030303030303030303030303030303030000000000f0f0f0f0f0f0f0f0f0f0f0faaaaffffaaaaffff0000000000000000
  | 1, 7 => 0xffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa00005050505050505050505050505050505000000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 8 => 0xccccffffccccccccccccffffcccccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaffffe0e0ffffe0e0ffffe0e0ffffe0e0ffff0000ffff0000ffff0000f0f00000aaaa0000aaaa0000aaaa000000000000555500005555000055550000555500000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffff
  | 1, 9 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafaf0000000011111111000000001111111100000000ffff0000ffff0000ffff0000
  | 1, 10 => 0xcccc0000cccccccccccc0000ccccccccaaaa0000aaaa0000ffffffffffffffff55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffffffff0000ffff0000ffff0000ffff11111111111111111111111111111111ffffffffececececffffffffececececffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 1, 11 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000aaaa00000000000000000000000000000000000000000000ffffffffffffffffeeeeeeee0000000000000000ff00ff55ff00ff55ff00ff55ff00ff55ffffeeeeeeeeeeeeffffeeeeeeeeeeee
  | 1, 12 => 0xcccccccccccccccccccccccc8888888800000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0ffffaaaaaaaaaaaaffff000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cccccccceeeeeeeecccccccceeeeeeeeecececececececececececececececec11111111111111110000000000000000
  | 1, 13 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a05555555555555555000000000000000033333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffffffaaaaaaaacccccccc8888888855555555555500005555555555550000
  | 1, 14 => 0xf0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffff00000000f0f0f0f000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffaaaaffffffffffffaaaaffffffaaffffffaaffffffaaffffffaaffff00000000f0f0f0f000000000f0f0f0f0
  | 1, 15 => 0xffff0000ffff0000ffffffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ccccccccddddddddccccccccddddddddaaaa0000aaaa00000000000000000000
  | 2, 0 => 0x555555550000000000000000aaaafafaaaaafafaaaaafafaaaaafafaffffccccaaaa8888ffffccccaaaa88880f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f0000000000f0f0f0f0f0f0f0f0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaaffff0000eeee0000ffff0000eeee0000
  | 2, 1 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f00f0f00000f0f00000f0f00000f0f0000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffeeee0000ffffffffeeee0000cccccccccfcfcfcfcccccccccfcfcfcf
  | 2, 2 => 0xffffffff55550000ffffffff55550000ffff0000f0f00000ffff0000f0f000005555555555555555505050505050505000000000555500000000000055550000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000eeeeffffeeeeffffeeeeffffeeeeffff
  | 2, 3 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaafffffffffafafafafffffffffafafafaffffffff00000000ffffcccc00000000ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcf11110000111100001111000011110000
  | 2, 4 => 0x5555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555ffffaaaa00000000ffffaaaa00000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff33ff00ff33ff00ff33ff00ff3300000000eeeeeeee00000000eeeeeeee
  | 2, 5 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccccccccccc8c8c8c8ccccccccc8c8c8c8f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000ffffffffaaaaaaaaffff0000aaaa0000aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffff
  | 2, 6 => 0x3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0fffffffff55555555ffffffff000000000000ffff0000ffffffffffffffffffffffffffffcccccccc0000000000000000fffffffff0f0f0f0ffffffff00000000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0aaaaffffaaaaffffffffffffffffffff
  | 2, 7 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffe0e0e0e0ffffffffe0e0e0e0f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 8 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaaffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaddddddddddddddddcccccccccccccccc0000ffff0000ffff0000ffff00000000ffffffffffffffffe0e0e0e0e0e0e0e0000000003333333333333333333333330000ffffffffffff0000ffffffffffff
  | 2, 9 => 0xffffffff00000000cccccccc0000000033333333303030303333333330303030aaaa0000aaaa0000aaaaaaaaaaaaaaaaddddccccddddccccddddccccddddccccc0c0c0c0ccccccccc0c0c0c0ccccccccffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffff0000ff000000ff000000ff000000
  | 2, 10 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000
  | 2, 11 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f0000000000000000000000005555555555555555ccccccccccccccccffffffffffffffffffff0000ffff0000cccc0000cccc0000fafafafafafafafafafafafafafafafa00003333000033330000333300003333ccccccccffffffffccccccccffffffff
  | 2, 12 => 0xfffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffff0000ffff0000f0f00000f0f00000ffffccccffffcccc0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffcccccccccccc
  | 2, 13 => 0xfffffffffffffffff0f00000f0f00000fffffcfcfffffcfcfffffcfcfffffcfcfffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffcccc00000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0
  | 2, 14 => 0xffff0000ffff0000aaaa0000aaaa0000ffff000000000000000000000000000000005555000055550000555500005555fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfc
  | 2, 15 => 0xfffff0f0fffff0f0ffff0000ffff0000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0
  | 3, 0 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x403830040050202c0c0505281c06020480141004038180aa040180802005
  | 6, 0, 0 => 0x1c0c02048002cc0002088421207001800040303840010030003e07030781c0f6000100e060907400c0002018380e008018000403830240e00300008070306c34006000100e060106400c000c0100e0601001800170201c0c0200300008060100400166000200807030382ac00020500e06010018001303048221007b0000e060703412006
  | 6, 0, 1 => 0x7c4c280903820c000201c0c0213801800070303840090030000807108781c006000104c060106800c00038900c020d00180007030701c090030000826030781c006000100c021280400c00038900c1e0700180004030481c1011b000080b03008340a600018041a0082400c000202c0c1e07029800060f03802090030003e0703008340f6
  | 6, 0, 2 => 0x2008070300862c0002018600e0080180004018481c010030000e060705412006000100e060f0bc00c000201c5c0601001800080201c0c2d0730000e060109412006000100c021600400c001581c0c120704180004038a0041a00300008070307854006000100e280f03800c00020181c15008018000403884041a0030000e061483820006
  | 6, 0, 3 => 0x100c2d0700400c04038f40c020d001c00080201c0c121e300010040381876026000100c3a0704000c001c818240e080018000403818702a0030006c350300834006000900c121b84014c001b0d40c1e0700180004030086801003000100403818660e60002030040381804c000b82008070300980004038180a000530000c120704064006
  | 6, 0, 4 => 0x1c0c120704086c000204c0c1e0700180018038180409003000100403818380e6000100c3b0100400c000201c0c020010980004038181c1020b000100403008340160002008060f03802c000201c0c400700180024030fc1c100530000e0616838120060006008060100400c000201c0c02160018000405818243c0530000807030b47c006
  | 6, 0, 5 => 0x1096070305400c0002084041a0080180007030ec0409003000100403818042560001094060903820c00040100e060112580013031201c1007b00008210f03802006000200e060106812c000401c0c1e07025800040381824470030008c04038182a006000100c022280400c00040100e06070818000409818041a00300010040381888026
  | 7, 0, 0 => 0x1c0c122b838120070013c0807030ec04007000100c120715802007000100c122a838020070013c080703048a800700020080703038a6107000100e06071489800700020080609038a2017000100e06280409800700020080703048880e70013c080b030481c0a70013c0c120700412007000100e06091381c00700134080703038980070007c260609038200f7000100c120f03802007
  | 7, 0, 1 => 0x10160609038c00a7000100e0609038be0070001c0c12289741200700178080703048ba00700010b807030481c007000200807031201c107000100e06091547c0070016c0807030481c007000100c120106802007000100c120711402007000100e06090a820007001680e0609038200070013408060903802007000200807030481c59700010260609038340070002008072c018240e7
  | 7, 0, 2 => 0x20086c03818240e7000200807031ac1c107001a80807030481c0070013c080703048d200700010d007030481c00700020082109038200170019c080703008cc0070013c0e24030481c0070001026060900820007000100e060919420007000100c120719002007000100e0607130c6007000d86a0609038c40070001c0c120718812007000100c102e93002007000d80861030481c007
  | 7, 0, 3 => 0x100e0609038007470001c480609038c0007000100c3f0704002007000100e0609038e60070007c0e0609038cc0f7001c80807030481c007001c40e06090381200700010e007030781c007000100e35030781c007000200e0609038340970013c0826030481c007000100e0637838206e70007c0e0624038200f7000100c1207004c6007000200807030481c6d70000030040381804006
  | 7, 0, 4 => 0x107a0609038200a7000100e350300834007000100e7c0903820007000100c1e07040020070002008070304822107001ec0807030481c007000100e06091e81c00700018240e2c804120070007c0e0635838200f700010f21207040020070001c0c7809038120070001c0c0e331301200700010260609038a2007000100e0607040ee00700020080703048ba7670001c0c020802400757
  | 7, 0, 5 => 0x1004038183c0e60001c0c0e26024da0070019c0807030084a0070001c0c1207208120070001042120706802007000100e0609008b2007000100e060903820817000110007030781c0070001c0c121d838120070001c0c1207024007f7000200807031f81c4c7000200e060900820097000200807030481c25700010160609038207d7000100c1201144020070013c0807108481c007
  | 7, 0, 6 => 0x100e060f039140070013c080703049120070007c0e0609044200f7000200807030481c887000d8480609038200070001c0c120f03812007000200806091f81c0170013c08070321c1c007001340807030701c007000100e06090390c007000100e85030481c00700010160609038cc0a7002103e07030481c10700018240e33004120070019c0c830704002007000100e063583834007
  | 7, 0, 7 => 0x100e0607240980070013c0807140481c007000200806070409801700010d8070304804007000200807030491e107000100e0635808200070013c08070323804007000100c8d07041180070001c0c120715812007000100e0609038008b70001c0c122a8381200700000100403818041a60001042120104002007000200e0609038a209700020bc0403818240e700018240e00824da007
  | 7, 0, 8 => 0x100e06090412e0070013c08070304854007000d86a0609038007670001c0c102e93012007000100e060925820007000100e060903800957000102807030481c0070001c480609038cc007000100e0609039280070024c0807032481c1070001c0c1201068120070007c0e0609040ba0f7001340e060903812007001c81004038181c4c7002440807030481c007000100e6103048ba007
  | 7, 0, 9 => 0x10160609040ba0a70001c0c1207024c60070005c0807030481c0070001824102e80412007000100e2109038b2007000100e060903936007000100c124d04002007000100c120700400167000100e060f038000a7000100e0635838a2007000100c1207264020070001042120714402007000100e060704130007000104c0609038cc007001c81004030481c017000000807030ec04006
  | 7, 0, 10 => 0x1c0c1e0704012007000100e060903800a47000200807030481ca37000100e0609039440070001c0c120704142007002800807030481c007000100e0601068000a7000100e2109038cc0070001c0c3f0704012007000100c0e0d13002007000100e9f140481c007000102606091f81c007000100c124f04002007000100c9d0704002007000100e060904138007000104c063583820007
  | 7, 0, 11 => 0x100e060704154007000200e06091f81c097000115207030481c007000100c120718002007000100e06092a0200070001c480609040ba0070019c0807030ec1c007000100e0609038320070013c0e06090394e007000100c12530380200700020ce040381804107000100c12070054a007000100c0208130020070001c0c12011441200700178080703048040070001026060704098007
  | 7, 0, 12 => 0x200e060704098097000100e283583820007000100c0e2893002007000100e060704162007000100e060903800b070001c0c12070415e0070019c0807030781c007000209e0403818245d7000100eae09038200070007c0e0609039460f7000100e06092b41c007002b0100403818240e7000100e2809038cc007000200807030481cab7000104c0609040ba00700020080730818240e7
  | 7, 0, 13 => 0x100e06358a820007000100e06359f81c007000100e06092d8200070019c080703008340070001042123f038020070013c0807030486e007000100e060f03812007000100e2109040ba007002d40c120704168007000100e060716498007000100e060906c20007002cc0807030481c007000100e06090a8cc0070002008070304804767000100e060f03802007000100c12082c802007
  | 7, 0, 14 => 0x104c06090397a007000100e0609038007f7000200807030481cbc7000100e060903976007000100c12070417400700020080703048a81070001c0c120726412007000100c1207164020070013c08070326898007000100e060106802007002e40c120704170007000100e064680820007001c81007030481c097000116e060903820007000100c0e2984002007000200c120704002097
  | 7, 0, 15 => 0x1c0c124f040120070001c0c9d07040120070001188060903820007000102606090398600700010d8070303898007000100e0609308ba007000100e12070418200700300100403818240e7000100e065f8481c007000100e06090397c0070007c0e0609038340f7000100e060106812007000100c48070400200700010420e08130020070013c0807030701c0070001c0c124d04012007
  | 7, 1, 0 => 0x100e0635838e60070007c0e0609008200f7000100c1207004da007000200e24030481c107000d89e35030481c00700010d80609038020070013c0e060903812007000100c6b0704002007000100e610304804007000100e0609039920070001190060903820007000100e2809040ba007000100e060931c200070001c0c120731812007000118a07030781c0070001c0c0e0d13012007
  | 7, 1, 1 => 0x100c122e80400767000110061030481c0070002008cf03818240e7000100e066704098007000101607030781c0070001c0c125303812007000200826030481c1070019c080703008a20070001c0c020813012007000119a06090382000700010160609038340a7000100e0607330980070032c0c8e070401200700018240e0d00412007000100e06090399400700020080703048d2107
  | 7, 1, 2 => 0x1340807030781c0070007c0e0609038a20f700010160609008200a7000100c7e07130020070001824020800412007000100c120709402007000100e06378781c007000100e0609038c8007000100c1208840020070004c0c120704012007000100e0609038a4007003440807030481c007000100e0609140200070001c0c12071801200700020080703048cc5d7003400e24030481c007
  | 7, 1, 3 => 0x100c120700400887000100e063780834007000100e06091ccba007001c8080703048ba007000100c1207041a6007000100e0609038c6007000200807030481cd270001c0c12082c8120070001c480609038340070001c0c0e289301200700178080703038980070007c4c0609038200f70000008060f038020060001016070300834007000100c6f0704002757000200807108481c107
  | 7, 1, 4 => 0x1c480609008200070024c10040381804107000100e060f038000f700020080703038ac4c7000200807030491210700010160609038a20a7000200807030481cc2700000080601068020060001c0c0e298401200700018240e28804120070017808060903802007003580807030481c007000100e0609039aa0070002c480609038200a7000100e060735098007000104c060903834007
  | 7, 1, 5 => 0x1c0c1207041b60f7000104c06090082000700010c20609038000a7000100e210903834007000100e060903800da7000100ed909038200070001c0c4807040120070013c08b7030481c007000200807140481c1070013c08070300800757000100e06090384e007000200807032380410700011b007030481c0070001c0c126b840120070001c0c120716412007000100e790903820007
  | 7, 1, 6 => 0x84240e0800412007000200807030481ce3700020080703048541070001c0c1271038120070019c0807032782000700020080703049c20e7000100e060903800e07000100e0635839be007000100e0601068000f70001c7a0609038200f7000100e0609039bc007000209e040381824027000d86a0609038cc0070002008070303898767000100e066e83820007000100e060903800dc7
  | 7, 1, 7 => 0x3a80e060903820007000100e0609039d2007000100e0609039d000700098480609038200070013c080703049ce007000100e2109008200070007c0e2809038200f70002008060903802767000100c8e07041cc00700011ca120704002007000d8d835030481c0070001c480609038a2007001b00e060903812007000000807030701c006000100ee4030481c0070001c0c6b0704012007
  | 7, 1, 8 => 0x100c12070b002007000100c120728c020070001c0c12088401200700000080703038400060001c0c1207124120070007c0e06090a8200f70007c0e06091f81c0f7003bc080703008200070001c0c122e82400767000100e06770781c007000200807030481ced7000100e280903834007000100e060917400ec7000100e0609041d6007000104c0609038a2007000200807031f83c0e7
  | 7, 1, 9 => 0x7c0e0607040980f70013c080703174980070001c0c6f07040127570019c08060104002007000100e06090a834007000100e2109038a20070004c0c1207040000f7000100e610303898007000200807030481c737001c8100403818240e7000100e0609009840070001c0c7e07130120070001c0c120709412007000100e06090392000700011e22109038020070001c0c0208025e0007
  | 7, 1, 10 => 0x7c0c1207040020f70013c080609174020070001c0c120702400887000100c12072ac0200700010c2060903802007000900c1207040000a7003d008f3030481c107000101606091f81c0a700018247e0700412007003c808060903802007000d86a0609040ba00700060080703048ba00700118080703048ae007000100e280900820007000000e060f03812006000100e2e030481c007
  | 7, 1, 11 => 0x104c280903820007000200807030481cf870001c0cf70704012007000100e067b03820007000100e2809038a20070002008070304804667000100c1201004007670013c0807030fc1c0070019c0e067a8382000700010160607040980a7000181c1026004120070001026060903800767000986a0609038200070007c0e0609038e60f7000000e060106812006001780e060903812007
  | 7, 1, 12 => 0x1c0c8307041f800700020080703268204c7000200807030481c317000100c12072f0020070019c9e070320c1c007000100c122a04002007000100e06090a8a2007000200807033ec240e700011f4120704002007000102606090382000700021220403818240e7000000807030084a006000200807030486e1070001c4806091f81c007000100e06093e41c0070013c0807030781c007
  | 7, 1, 13 => 0x209e04038181c4c70005c100403818240e7000104c060704098007001c4080703048ba00700020080703048345d7000100f00030481c007000100c1207041fe0070001c48060704098007000200e060903812767000100e0609008e6007000100e06093f81c00700011fa060903820007001c808070304804007000200807030481cec7000104c06090a820007000104c06091f81c007
  | 7, 1, 14 => 0x100e0635838007670019c0e060104012007000100e0609038b20070001042120700400767000119607030781c007000100e58030481c007000100e0609174007f7000100c120740402007000206c35030481c107000100c122c9740200700020300403818240e70001c0c120728c12007000100c123484002007000900c12070400200700010960703048ae007000100e21091f81c007
  | 7, 1, 15 => 0x11960703008340070001c0c12072ac12007000100e0607042080070040c0e0609038200070013c080703049340070001cc206090381200700020080703048ae0e7000100c12070d002007000101606090dc200a7000100e060104001027000100c123317402007000104c0609038e6007000000807030382a006000100e2107040980070001016060903814f87000209e04030481c017
  | 7, 2, 0 => 0x100c120734802007000100e060730898007004240807030481c007000100e060942020007000100e0609038010770013c0807030493c00700010d807030481c0070013c0807032741c007000100e06358382000700020080703048a25d7000100e060913854007000100e28090a820007000100e28091f81c007000100c120741802007000120a07030481c0070013c0e060917412007
  | 7, 2, 1 => 0x100c120743c020070001c4806090dc20007000121c07030481c007000100d0d0704002007000100e280704098007000100e06091f854007000100e060104218007000100e06090f0000a7000d86a060903834007000100e0635c2c20007001780e0609038000f7000100e0601040006e70001c0c120102400767000121407030481c007000200807030481c627000100e060900800ec7
  | 7, 2, 2 => 0x1c0c12072f0120070006008070304804007000100e060903a28007000100c8e010400200700020e20403818240e70001c0c122a04012007000100e0609039980070013c08070300898007000100c0e2b130020070044c0807030481c7f70001c0c1207042251170002c0c1207040120a7000100c124484002007000100c1207308020070013c08cb032381c007000100c128803802007
  | 7, 2, 3 => 0x200807031e0240e70013c0806090080200700020080703038cc4c7000100c0e2600400767000100e06091f85e007000100e0609174c6007000100e2809038e600700020080703008207570013c0813030481c007000100e0609338200070045c0807030481c0070001050120704002007000100f160300820007000100e060903a2a007000100e061504098007000d86a060900820007
  | 7, 2, 4 => 0x201c7a060903834008000100f1a0903820007000d86a0609038a200700020080609038cc0170001c0c1234840120070013c08070304964007000200807030481c827000100e06090a8e6007000100e060946420007000100e060903a3000700020080703048760e7000100c120738c02007000200807030481c7f7000100c121504002007000100c12708380200700020080609038b2017
  | 7, 2, 5 => 0x1c0c120747412007000200807030481c567004700807030ec1c00700020080703048aa0e70001c0c123317412007000100c12073b402007000100e0609039a80070013c080703038a6007000209e07030481c097000100e060713000747000100e06071cc98007000200807030483c0e70046c0e060903820007001c808070303898007000980c120704012007000100c7e0f03802007
  | 7, 2, 6 => 0x100e060903a480070013e4607030481c0070001244070300820007000100f2109038200070001c0c120702640007001c408070304804007000100e060903a3e0070001c0c122e824da0070001c4212070401200700020080703048041a7000100c12071cc02007000209a0403818240e7001c8080609038020070201c7a0609008200080013c0807031201c007000100f1e0903820007
  | 7, 2, 7 => 0x1c0c1244840120070001c0c120730812007000d80807030781c007000100e0609008007f7000100c12011640200700010260624038200070019c080703008007670013c0807031ac1c0070001c0c12074a4120070013c08210903802007000100e060903a50007000100e060903a4e00700020080703040ba4c7000100e060903a4c0070001c0c120734812007000100e060903a4a007
  | 7, 2, 8 => 0x7c0e06090381e7670001c50120704012007000100c120119802007000100ef1108481c0070001c0c8e0104012007000100e069683820007000100e060903858007000100e060903a58007000d40c1207040007d7000100e060903a56007001c8100403818245d7000200807030481c63700010260609038cc0070001c0c0e2b13012007000100f2a030481c00700020080609040ba017
  | 7, 2, 9 => 0x100e06090f821337004c8080703008200070001c0c0e9884012007004c00807030481c007000100c121b840020070013c0e0609008120070001c0c0e2602400767000100c129784002007000d8080703008340070013c08070304822007000100e060713000ec7000100e064b0409800700358100403818240e70007c0807030481c7f7000200807030fc1c1070013c08070304a5c007
  | 7, 2, 10 => 0x18240e0082400767000100c120700400ec7000100c9a0813002007002b00807030481c007000100e61030481c0070001c0c120738c120070001c0c121504012007000d86a06091f81c0070013c0807031bc1c7570001c0c12708381200700011a007030481c007004d0080b030481c107001180807030701c0070002008070304804517000200807030781c107003c80807030481c007
  | 7, 2, 11 => 0x1c40e35030481c0070013c08060713002007000200e0609038126d70001042120716402007000100e06090426e0070001c0c12073b412007000100e06070426c757000d86a0607040980070001c0c7e0f0381200700060080703038980070001026060904420007000100c120d174020070001016060903814767004d40807030481c007000200e0609038cc09700020ce070320c1c107
  | 7, 2, 12 => 0x11808070314c20007000100e0635838cc0070001016061f838200a70001042120719802007000100e0609008c60070001c0c12071cc12007000100efa0903820007001c80e0609038120070001c0d3c07041e0007004ec6a0609038200070006008060903802007000200807030781c007000100e060903a7400700010260609040ba007000100e060903a72007000100e069c03820007
  | 7, 2, 13 => 0x4f40807030781c007000100e06a10781c007000200e0609040ba097000100c1228974020070002008070304934107000100e060904282007000200807030481c997000104c060903800767000d80c120704280007000100c122b83802007000100c12070427e0a7000100e060903a7c0070002008070300834007004f40807030481c007003000807030481c0070001c48060903800767
  | 7, 2, 14 => 0x104c060903820007000100e210903800767001c408070303898007000100e060903a02007000100e060903821467005140861030481c00700020080703038344c70001c0c1201198120070001c48061f83820007000200807030493c107000100e0609164ba007000200807032741c107000100c120718802007000100e06095101c007000100c1207042860070001c48060903820007
  | 7, 2, 15 => 0x1042120817402007001c408060903802007000100e0601041f8007000100c0e2c930020070019c9e0403818040070002008cb032381c107000100e0609528200070002008060903834017000100f4909038200070001c0c1201024da007000000807030b41c0060001c0c121b84012007000119e07030481c007000100c120700400b07000100f4809038200070001c0c12070268e007
  | 7, 3, 0 => 0x100c0e3313002007000200813030481c107000100e0609039147f700010260609039460070001c0c120d17412007000200807030481c607000100e06095301c007000100c0208004007570001c0c12a5840120070001c0c120702400ec700010d80703048ba007000100e0635840ba007000200807030494c0e70001c0c9a0813012007000100e0607130007f700020080703008204c7
  | 7, 3, 1 => 0x13c0e060713012007000100e068683820007000100e060903aa0007001c810040381824027000100c121d83802007000100c1207004007f70002008060900820017001180e060953c20007000100e280903800767000100e0609038004270013c3e07030481c0f70007c0807030781c007000100e06090429c007000200807030481d4d7000100c780903802007000100c8d0104002007
  | 7, 3, 2 => 0x7c08070300834007000100e06ab83820007000100e06090a800767000100c1263840020070024c080703008200070002008070304820b27000100c1207042ad557000600e06090381200700020080703038a24c7000100e06094401c00700552a607030481c107000100e060903aa4007000100e060903a1e007000d40c1207042a2007000100c120720802007
  | 8, 0, 0 => 0x9e040381824020038000004038181c4c001d9c00043601c6a0609038010001b0100e0609038a2008000100e060903820003fc0000807030481c10ac802000040581c0c1207000ed000230100e0609038cc008000100e06095601c10004000080609038b21000802000000201c50120704000e00278100e0609038000a8000100e060903821120040000004038191c0208001c004f0212c0e0609038010000201c6a0609038cc008
  | 8, 0, 1 => 0x100e0609038213f004000ce04038191c0e080020004d0201c0c120704001000040100e060900820008000000807031f83c0e003800080b038187e0e0800200004030481c1000ae0010002781c0c120704012008000100e060903ab6100040000806ad0481c100080200000040100e0609038cce00000100c120700400767000200807030481c1a004000000403818242a08001c000403818de1207000ed000000100e06093841c007
  | 8, 0, 2 => 0x100c120704002003ac0000807030481c10001f60004f0201c0c120700401000040100e0609038204c8000100e060903820fc004000ce4f0201c0c12070020000703049060e08024010000407c0807030481c108000d80e35030481c100040000807030481c10ae802000000201c0c12071cc00e000f8100e06090394600800000e40403818240e00380008071a81824102e8020000403818240e0003ced000ae0100e060903820008
  | 8, 0, 3 => 0x100e06090a81c10004000000403818240233001c000403818240eaf840010000201c0c1207042bc008000d8080703048fc0e00400000080201c0c1208175c000403818240e3300015000022000e0609040ba008000109607030481c660040009e0403818240e04802000cb03818240e0802401000020191a120704002008000100e060903820630040000807030481c10ab0020000403818243e0720801000040100e0609038a2008
  | 8, 0, 4 => 0x12c007030481c100040000e06ad0481c10048020000003818240e04800ece000f8100e060900820008000100e06090bc1c10004000000403818240e003b1c00000201c0c9a0813000e00040100e06091f81c108000100e06090f81c003b40009e0403818243b07002000080254c0e060903821000278100e0609038007f8000d8080703038204c00400008070304914102e8020001f0201c0c120706801000498100e060903820008
  | 8, 0, 5 => 0x9e04038181c4c003800ce0403818240e3300200008230100e0609038210000201c0c1208174000a8005500807030481c100040000807031bc249e080020000403818240e2c80401000278101607030481c0080002008071a818240e084001e8080201c0c12070420000403818240e0858801000025840e06090382000800000080703048345d003800080703049dc0e080020013b0201c0c1207040010001b0100c120704002008
  | 8, 0, 6 => 0x20080703049240e08400010044001c0c12070420000403818240e3302401000338100e064183820008000009e04030481c010038000806b18481c100080200072040100e0609038210000202c0e0609038c000800020080779818240e084000100403818247e070020004d278100e0609038010000f8100e0609038a2008000100e0609038cc010040009e0403818de1207002000001b0d40c120704000e00000600807030481c007
  | 8, 0, 7 => 0x200806090382001004000ce0403818240e128020004f0201c0c12070001f000230100e0609038340080013c0807030481c63004000100403818240e45042000000201c0c122897400e000201c0c120704001648000100e0609038126d00400008071a818240e0d00200007030481c1004ad001000040100e06070409800800000080703048ae0e0038000807030481c10730020000403818240e084d80100003818240e0802400758
  | 8, 0, 8 => 0x20084b03818240e08400008070359c240e08002000046581c0c1207000ed000001c40807030481c007000100e06358481c100040009e0403818248e07002000040381824102e804010000201c0c12070400166800000100403818240e0d380008071e818240e08002000040381825650704001000338100e0609040ba008000100e350304804100040000807030481c106d80200072040100e0609038010001b01016060903820008
  | 8, 0, 9 => 0x100c1207040028c004000000403818243b07001c000403818de120719801000000100e0609038007f700000100403818240208380008071a818240e288020000002018240e2c80400e00022000e060900820008000000807031e0240e0038000004038181c6626001c003603818240e0802401000040100e0609038200a80000008070300820003ab800080b03818240e33002000040381824102e824010000201c0c1207042a2008
  | 8, 0, 10 => 0xd80807030481c6200400000080201c0c1207145c00042581c0c1207068010000201c0c120716420008000009e07030481c090038003e04038181c1026002000070358c240e0802401000000100e06090781c007000100c12b483820010040009e0403818243e07002000040381824024504001000b40100e06090382000800000080609038cc01003800084b03818240e558020001f0201c0c123f03801000230100e0609038a2008
  | 8, 0, 11 => 0x100e060903820b8004000086c03818240e08002000000201c0c102e93000e000419c0807030481c108000106a060903820000540000807031ac1c100003e00004030481c1026004010000202c0e0609040ba00800000080703048041a0038003e04030481c100080200000268100e060903800e000201c0c1207198000f8000100f6a030481c10004000000403818240e2b001c00000201c0c122a83800e000201c0c1207068000a8
  | 8, 0, 12 => 0x109607030481c510040000004038187e0e08001c0004038187c0e2984001000025b40e060903820008000000807030481c63003800000403048205d00801c00040381824f50704001000040100e060903820098005b00807030481c10004001080403818240e08002001450201c0c1207040010000201c0c6f09040ba008000200807030481c1000c00008070304804100002a0000803818240e08024010000201c0c1207042d6008
  | 8, 0, 13 => 0x119607032381c100040000807030481c1a0080200004038191a1207040010000201c6a06070409800800012dc07030481c10004000000403818240228801c004f0201c0c124183801000000100e060f03820007000100e0609040ba0007c000080703038204c0040a000049181c0c120704001000338100e060903834008000100e0609038a2000540000e0609038200900446000043801c0c123f038010000201c6a06091f81c008
  | 8, 0, 14 => 0x11808060903820010040000807030480410008020000003818240e049b400e000201c26060903820008000106a060903820010040009e046581c0c120700200000040100e06091f81ce00338100e060900820008000100e06090383409004000088003818247e070020000003818240e3302400e00230100e06070409800800000ce070320c1c100038000807030481c105a0020000403048fc0e08004010000201c0c121f038cc008
  | 8, 0, 15 => 0x19c0807030481c510040000e0609038204c048020000403818240ea7840010000201c0c120704280008000200807031bc240e0840003e07030481c1004802000460201c0c121f040010008e0100e060903820008000100e0609008200900400000080201c0c0e08131c000403818247e0722801000022000e060704098008000100e063783820003ac0006c0403818240e001da000080202c0e0609038210000201c0c0e0813218008
  | 8, 1, 0 => 0x101607030481c1a0040028a4f0201c0c120700200004030481c8a08004010000001c0c12081741200700012e207030481c100040000807030481c5104802000000201c0c124d04000e00278100e06ad0481c008000100e06b80481c1000400008070304ade0e080020000403818240e2880401000001c8100403818240e7000001004030481c1000b8000807030391410260020015c040100e060903821000022000c120704002008
  | 8, 1, 1 => 0x24c100403818240e084000097303818240e08002000000232c0c8e0704000e00000100c120706802007000101607030480410004000100403818240e001da001130201c0c1207040010000201c0c0e08130000a8000100e21090382001004000097203818240e08002000042581c0c0e08130010000201c0c6f090383400800000080703038344c003800100403818240e0803e000000201c0c9d0704000e000201c0c123f038000a8
  | 8, 1, 2 => 0x1c6a060903820090040000807030481c10ba802000000204c0c120704000e00278100e0609040ba008000100e0637848041000400008060903820010002a00004ba01c0c120704001000278100e060903800758000100e61030481c10004000084b030481c1000802000670201c0c124484001000040100e06092381c108000000807030494c0e0038000e06091f81c1004802000046581c0c120719801000000100e060104098007
  | 8, 1, 3 => 0x7c0e0609038200007c0010007030481c1004802000080201c0c121f038210000201c0c1201040000f8000100e06091f81c01004002a8080201c0c12070420000403818de12071440100403818240e080001e0a90000008070304820b2003800ce0403818247e07002000000201c0c0e2893000e000202c0e0609038a2008001180e06090382009004000160712018240e080020000403818240e0d0001f000000100c120104002007
  | 8, 1, 4 => 0x807031201c100038000e06090382009780020001f0201c0c12070401f0000201c0c120700014f88000100e0607040980100400008cb0381824102e80200004030481c1000802ab000000100e0609038b2007003bc0807030481c10004000080703048fc0e04802000670201c0c0e0813001000000100e060714c20007000001007030481c1004b8000004030481c5100801c011c278100e0609038010000201c0c120704001118
  | 8, 1, 5 => 0x1c0d3c090382009004000104f0201c0c120704200004030481c1000824010000201c0c121f0383400800000086c03818240e003800000403818d60e08001c000413018240e080001f0000001042120704002007000100e06095a41c100040003e0403818240e001da0000405818240e08000150000201c0c1207144000f8000100e06070409809004000ce04030481c100080200007030481c8a08024010001b13c0807030481c008
  | 8, 1, 6 => 0x100e0637848fc0e004000080712018240e08002000000201c0c6f07040eae00040100e060920c1c108000000807031f81c4c003800000703048041004801c004f0201cc20609038010000202c0e06091f81c00800000080703048ba003b38000e060903820090002a0004b03818240e08024010000201c0c1207040017680044c9e0403818240e0040017204030481c10008020004f0201c0d6309038010000001c0c120706812007
  | 8, 1, 7 => 0xe0609038a209003800005e0201c0c1207001c0004bc01c0c1207040010000201c501207040000f8000100e0637838204c00400010046581c0c12070420000403818243e0714401000000100e060903800887000100e06090382177004000000403048fc0e00801c00b503818240e08024010000202c0e060704098008000209e0403818240e0040009a0403818247e0700200000000100e060f03800c00038d40c1207040000f8
  | 8, 1, 8 => 0x1c0c120704002090040000807030481c100040a0006703818240e0802401000230100e060903800768000100e06090a8200007c0000806378481c10008020000403818247e070001f0000254c0e0609038200080013c080703048041000400008071a818240e001da00000020181c102600400e000201c0c6f09039da008001348c0403818240e0040006c0403818240e3300200000000100e060106800c000202c0c120704002008
  | 8, 1, 9 => 0x101607030486e10004000080779818240e080020000403818240e398001f0000201c0c12bd03820008000100e0609038200037400008060903820010003e00004038181c10265780100002018240e085580200800020080703568240e08400000080201c0c12071d9c01790201c0c1207040010000232c0e06090383400800010e007030481c10004000080b03818240e0802a00004038181c10260001f0007a0100e060903820008
  | 8, 1, 10 => 0x4d00807030481c1000400008078b018240e08002000041301c0c12070400100002018248e070400200800000ce040381804100038009e0403818240e26002000070304ab00e080240100003818240e0844812008000200807030481c660040009e1f0201c0c1207002000040381824ee3f038010000232c0e060900820008000d8080703048205d0040000807030481c10860020000403818240e3984001000390100e060903820008
  | 8, 1, 11 => 0x8070304804003b38000807034f0240e0800200000038181c102602400e000201c0c3e07040980080002c0e06090382009004002f60403818240e080020000403818240e00028ed0000007c0e0609038200f7000009e0403818245d003800084b03818240e001da000046581c0c1207144010000232c0e06091a4200080007c0813030481c100040000004039840c1207001c000003818247e0702400e00040100e060903820758
  | 8, 1, 12 => 0x1c0c1207040120007c0009e04038181c1026002000049101c0c120704001000278100e35030481c008000100e06090382000be400010360201c0c12070420001f0201c0c4807040010000201c0c120704001338000000807030481cbc0038009e0403818247e07002000080201c0c12081740100000010160609038200a7000000c120704002090038000807030481c105380200004030487c0e080040100003818de120704012008
  | 8, 1, 13 => 0x100e060903812003b40000008278100e0609039c0007030491c0e0802401000040100e06b18481c1080013c088003818240e004000000413018240e08001c000403818240e08002ab0000201c0c1207004007680001c0c120757c20090040009e04030481c100080200000038900c120704000e00338100e060903800768001189e0403818240e0040003e0403818240e33002000040381afa120704001000022d40e060903820008
  | 8, 1, 14 => 0x2e40807030481c100040006c04038182402080020001f0201c0c120817401000000100e0609039a4007000d80835030481c1000400008cb038181c1026002000000201c42120704000e0002018248307040020080013c0807030481c8a0040003e0403818241108002001320201c0c120704001000bf0100e060903820008000d80807030481c1a00400008cb03818240e71802000000201c0c123317400e000232c0e06091f81c008
  | 8, 1, 15 => 0x100e060715898007000100e060903b0210004000000403818240e61001c01800201c0c1207040010000212c0e064e838200080019c0807031bc1c100040000e06090f81c10048020000465818240e0800401000025fc0e060903820008
  | 9, 0, 0 => 0x1b0100e0609038200080201c0c1207040007580201c0d5a0903820008000100e0609038007670232c0e0609038200080201c0c124183820008278100e0609038200080001c0c1207040120070201c0c121f038200080201c0c1247038200080201c0c1207040000f8000100c1207040020070201c0c6f0903820008000100e0607040980070202c0e060903820008000100e06091f81c007
  | 9, 0, 1 => 0x201c0c1207040000a80212c0e060903820008000100e0609038340070201c0c120722820008000200807030481c107022000e060903820008230100e0609038200080201c6a0609038200080201c0c123f03820008000100e0609040ba0070201c0c1207040980080f8100e060903820008000100e0609038cc007040100e0609038200080013c0807030481c0070201c0d630903820008
  | 9, 0, 2 => 0x201c0c1207040120080201c0c120704002008338100e060903820008000100e0609038a2007000100e060900820007
  | 10, 0, 0 => 0x100e060903820007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffe0000003fffc000000fffff80000ffff0000001fffe007fff83000000000000000f000f03c003de00000000007fffffffffe0000000001ffffc000003fffc00ffff06000000000000001e001e078007bc0007ffffff0000ffffffc00001fffffffffff80000000000000000
  | 0, 1 => 0x7e003f007807e1e1e1e678787bc00070007000000f000f03f003fe0003ffff8000007fff801fffe0cffffffffffffffc000000fffff87fff000000000000000000000003ffffffffff00000000003fffffe00000000007ffffffffffffffff
  | 0, 2 => 0x1c001c03ffffffffffffffff8000e000e000000000000000000000070007000000f000f03c003de00038003807fffe60064198019afffe0000003fffc0000000000007800fc00f81f801fe01f87f807fc3f001f803c03f0f0f0f300000001c738e339971c6666665599999a
  | 0, 3 => 0xfffffffffffffffffffff0000000000e000e01c001f801f07e007fc3fe01f803c03f0f0f0f33c3c3de00038003807e007f807e1f801ff000000000000003c003c0f000f78000e000e01c001980190660066bfff8fff8ff00000000000cffcca00038003807ffffffffff98019a
  | 0, 4 => 0x1c001c038003300320cc00cd7fff0000001fffe0000007ffffc00007000700e38ccccccab30033400000000007fff8000000000000fffe00000000003ffffff000007871c0000001c7180000007fffe400007ffffff0000ffffffffffc1ffffc7ffc7f8fff81ff83e07fe00
  | 0, 5 => 0xfffe07e00f00fc3c3c3ccf0f0f780000000001fffe00000066006400000000000e000f000f03f003fe0003fffffff0007ffffff98019ffffffffffffffffffffff00000007e003f007807e1e1e1e678787bc3ff81ff83ffc00ff00fc003fc000003fffc0000007fff801fffe0c
  | 0, 6 => 0xfc007e00f00fc0000000f0f0f07fff0000001fffffffffffffffc00000000000ffff00000000000000003f003e070007f807e198019f0001c001c03f003fc03f0ff00ffffff00000000001fffffffffffc00007000700e38ccccccab3333340003f003e070007f807e1f801ff
  | 0, 7 => 0xf001f801f03f000000000ff00f87fffffffffe07e1e1e1e678787bfffffffffffffff00000000000001ff00fc01e01f87878799e1e1ef0001c001c03f003fc03f0cc00cd780003ff07ff80001fe07ff807c00007ffffffffff000000000001e000380038070007e007c1f801ff
  | 0, 8 => 0xff807e00f00fc3c3c3ccf0f0f787e003f0079fffffffffff8787bc00071c6732e000cccccab30033400038003807e007f807e1fe01ff000000000000000000000ffffff8000e000e0000000000000000003c007e007c003ff00ff03c03fc00000380038070007e007c1f801ff
  | 0, 9 => 0xe39c719ccbffffffffffcccccd07fce3fce7dc7f9f9f9f77e7e7fc3fe71fe73effffffffffff3f3fe1ffc0ffc1f81ff807f81e01fe00fffe07e00f3ffffc3c3ccffffff8000ffffffffffe0000007ffffc00000000000e0000000003300321e003f003e07e007f807e0000000
  | 0, 10 => 0xff9c7f9cf80fc3c3c3ccf0f0f787ffe3ffe7fc7ff99ff97e67fe683fe01f803ce3fcf0f0f33f3f3fe1c000e001801c07860791e181eff001f801f000003c003c0f000f787ff0000001c7fe000000667fe4038e0000000e38c00000033333201f800fc01e01fff87ff9fe1e1ef
  | 0, 11 => 0xfffc7ffcff8e3333332accffcd071ce38ce65ffffffffff8000003c0ffe07fc3fc0f0f0f0cc3c3c201c738e33997fffffe67f599999a0ff807e00f3fffffffffffcfcff80000000001ffffffffff800003c38e7ffffffe38cfffffff33333e1c700000007fff8000001fffff0
  | 0, 12 => 0xf001f801f03ffffffffffff00fff8e31c7319a38e666666a99999943f001f803c03f0f0f0f33fffffe1c73ffffff80007fffffe00000ff1c638e63340000000000333332871c0000001c719999995666664038e0000000ffff00000033333201c738e339971c60000001999990
  | 0, 13 => 0xffffffffffff003fc03f0ff00fff800fc00f800000000000000000038e71c6732000000000033333341c738e33997fffe66665599999af001f801f03f003fc03f0ff00fff8e31c7319bffffffffffffffffc3f0000000003f0f000f03c3c3de1ff00fc01e7ffff878799f9f9ff
  | 0, 14 => 0xffe07fe0fc0ffc03fc0f000000071ce38ce6400000000000000003c007e007c0000000000000000001fff8fff9f800000000000000000e39c719ccb8e3333332acccccd071ce38ce65ffffffffffffffffc38e0000000fffffffffff333321ffff8ff39f7ffffe7e7ddffffff
  | 0, 15 => 0xe39c719cc8000000000000000007fce3fce7dc7f9f9f9f77e7e7fffff8000000000000000000000000003fffc1f80007fff81ffffe0c0ff9c7f9cfbfffffffffff0f0f787fce3fce7c07e1e1e1e678787bc0007ffffff0000ffff003fffc181c738e33997fc67fe67f599999a
  | 1, 0 => 0xf001f801f03f003fc03f0cc00cd78e3ffffffe0001ffffff99999bc38e0000000ffff0000000000001fffffffffffffffffffffffffff00000000003f003fc03f0000000071ce38ce640701818184606062bffffe007c000000000000000001ffff8e33997fffe666655fffffa
  | 1, 1 => 0xfc3c3c3ccf0f0f7f8000000001f8000000007f807c3c007fffffffc00ffffffffc03fe0003f003e000007f807e000000f0e39c719cc800000000000000007ffffffffffc7199999956666668000000000003f0f0f0f33c003de1ff38ff39f00000000000000000
  | 1, 2 => 0xf03ff801f03f03c3c00300f0f0807ff03ff07e07e1e1e1e678787bc38e000000000000000000000001e38c01c0060e399818188666665f001f801f03ffffffffffffffff80000000001f801fe01f87f807fc38e71c6732fffffffffff3333341fff8e339971ffe66665599ff9a
  | 1, 3 => 0xe39ffffccb8e33ffff2affffcf07e003f00780001e001e078007bfc000000000fc00f000f03fc03ffe07ff03fe1fe0007800601e0010f000380030071ccccccd533003287ff03ff07e07ffe1ffe7f87ffbc38071c0730e380ccc0ca33303341ffc0ffc1f81ff800000001fe00
  | 1, 4 => 0x38e3333332a00000007fc0000001c7f80000007e7e7c038e71c67320000ccccca8000015e38c000000000000000000000000e39c719ccb8e3333332a00000007fce3fce7dc719999995666666bffffffffff0000ffffffffffffe1ff38ff39f7fffffffffe000000
  | 1, 5 => 0xffffffffffc0000000000fffff80000ffffffe0001fffe007fff83c38e71c6732fc00ff00fc33003341ff38ff39f7ffffffffffffffff0e3807000c38e33030308cccccd07ff03f007807fe01e006007f8003fe71c6732ffffcccccabf3f3f41f800fc01e01f87ffffffe1e1ef
  | 1, 6 => 0xfffe0000003fffc000000ccccc807e003ff07e07e1e1ffe7f8787bfffffffffffffff0000003fffffffffc00000000000000001fffff0f0003800303ffffffffff330032f800fc00f81f8001e001807800403ff81ff83f03ff00ff03c03fc001c73ffffff80000000000000000
  | 1, 7 => 0xe39c719ccbfe33ff33facccccd071c0000001c718000000666664038e0000000e38c0000003333321e0007000600e0019801a0660065f1c638e633471ccccccd53333328000ffffffe0001ffffff800003c0007ffffffffffffffffc00001e000000000000007fffffe000000
  | 1, 8 => 0xfc007e00f00fc3fffffff0f0f7871ce38ce65c001980190666666bffff000700fffffc00f83fffffffffc0000007fff8000001fe01f00e3800000038e3000000000000078e3000000038e60000001999983fff80007ffffff0000ffc0003e61c738e33997ffffffffffffffff
  | 1, 9 => 0xe39c719ccbffff33332afffffd07ff03f007807ffe1e1e6787ffbffff8000000ffff0000003c3c3c01fff8fff9ff1c6666665599999afffff801f03fffffc03f0ffffff871ce3ffe7fc71999ff97e66666bc018e018c1000000000000c0c01fffc0000007fff8000001fffff0
  | 1, 10 => 0xfc007e00f00fc0000000f0f0f7871c0000001fffffffffffffffffc718e398cd00703030310c0c0ca1c738e339971ffe67fe5f99999a0001ffffffc0003ffffff000007f8031c03182380606060881818003f071f873cffffffffffff3c3fe1c738e33997fffe66665599999a
  | 1, 11 => 0x1c001c038003300320cc00cd071ce38ce65c719ffffffe66667fc007e007c0fc00ff00fc3fc03fe1c7000000000000000000000000000000000000000000000ffffff87fce3fce7c000000000000000000007fff8cd0000ffff357fffc1a1ff38ff39f7ffffe7e7ddf9f9ff
  | 1, 12 => 0xfc007e00f00fc3c3c3ccc0c0c5000003ff07e000001fe0780000000007ffffc00000fffffc3fffc1e1c738e33997fff80000000000000e39c001c038e33300320cccccd07fce3fce7c07e1e1e1e67e7e7fc3f071f873ce3f0fcf0fb3f3c3ffe00c700c6080000000000000000
  | 1, 13 => 0xf0000000003ffffffffffff00f87ffffffffffc7f9f9f9f77e7e7fc38e71c6732e000cc00c83300335e38c71cc6680000000000000000f03ff81ff0ff03c0000000f0f0800000000001ffff999995000000038e71c673203f0f0f0f33030315e38c0000000e3999999aa666660
  | 1, 14 => 0xf001f801f03f000000000ff00fff800fc00f81f81ffe1ff9ff87ffc0000000000fc00ff00fc0000001fffc0000007ffffffffffffffff00000000003fffc000000fffff8071cfffffffffffffffffe66667c38e7ffffffe38cfffffffffff3fe003f003e000000000001fe01ff
  | 1, 15 => 0x1ffffffc0003ffffffffffff871ce38ce65c7f9f9f9f7666666bfff8000000ffff0000003fffffe1ffc0ffc1f8000000000001fe000e39c719ccbfe33ff33faffccff8000ffff0000001ffffffffff833ff18ff98fd03f0f0f0f33cfcfde1c7000000000000000000000000
  | 2, 0 => 0xf1c638e63340000000000000000071cff8cfe5c719ff99fd666667c38e01c0030fffff0f0f333333341ffc0ffc1f81f8007801801e00000000000003fffffc03f000000007ff03ff07e0000000000000000038e7ffffffe38ccccccab3333341ff00000007fff8000001f9f9f0
  | 2, 1 => 0xe39c719ccb8e33ffffffcccccd071ce000e01fffffe01f8666666bc007e007c0fc00ffffffffc03fe1ffc00000001ff800000001fe00000000000000003c003c0f000f7871ce38ce65fffff9f9f766666683fe0000000ffffffffffff3f3e01ffc0ffc1f81f87878799e1ffef
  | 2, 2 => 0xf1c60000003ffffffffff33333078000000001fffe0000007f807c3c718e398cd1c003300340cc00cbe38c00000000000000000666660fffffffffffffffffffffcccccd7fffffffffe00000000007ffffffffffffffff000000000000000001ff3fffffff1fe7fffffff9f9ff
  | 2, 3 => 0xe39c719ccbfe3f3f3f3bcfcfcd0000ffff0000001fffe007fffffc38e71c67320380c0c0c23333335fc73fe33f97ffffffffffff99ff00000000003ffffc3c3cc0000000000ffff0000001ffffffffff83c3f001f803c03fff0fff3fc3ffdfe00c0000000e018000000060600
  | 2, 4 => 0xf1c7ffffffc0000000000333337871cfffffffc719999995666667c38e71c6732e38ccccccab333335e38c71cc66800019999aa66666500000000003ffff33332a0000007800fc00f81fffffe01f87f807fc0007ffffc30000ffff0cffffc181ff38ff39f00000000001f9f9ff
  | 2, 5 => 0x7e00f00003c3c3ccf000f78700038006007e1e1e1e678607bfc007e007c0fc00ff00fc3fffffe1c7000000071c60000001999990f1c638e633471ccccccd5000000071ce38ce65fffe000000666664038e71c6732e38c0000003333335e38c71cc6680000000001ffffff
  | 2, 6 => 0xf03ff81ff0ff03c3c3c330000000000000000007fe01fe07807f803c718e398cdffffffffffc0000000003fffffffffffffffffffffff0fc007e00f000000000000000007800fc00f81ffffffffff8000003c007e007c00000f000f03fc03fe1c73fffffffffffffffffffffff
  | 2, 7 => 0x3ffffff000007871ce38ce65c7ff99ff97e67fe680007000700ffffffffffff003fffffffffffffe007f807e1fffffffffe0000003ffffffffff000000071ce38ce65c7199999957ffffffc718e000c01c733300340cccccbe003f003e07e007fffffffe01ff
  | 2, 8 => 0xe39c719cc80000000000cccccd7fff03f007800000000000000003ffff1c6732ffffffffffffffff5ff8c7fcc7e81f87878799e1e1ef0001ffffffc0003ffffff0000007ffffffffffc001f801f07e007ffc0ffe07fc3fc0f0f0f0cc3c3c21ffffffffff80007ffffffffffff
  | 2, 9 => 0xfc3c3c3cc0000007800fc00f81f81e1e1e19878004038e0000000e38ccccccab333335ff8c0fc01e0ff9f878799e7e7ef0fc007e00f00003c003c0f0f0f787e003f007807e1e1e1e678787bc0007fff8000000ffff003fffc18000000000000000000001fffe00
  | 2, 10 => 0xf001f81ff0ff003fc3ff3ff00ffffffffffffe0001ffffff800003c0007ffffff0000000000000000000000000007ffffffffffffffff00000000003ffffffffff000000071cff8ffe7c7199f9f9de6666680007ffffff0000000000000001fe38c71cc668e398000000666660
  | 2, 11 => 0xfffffffffff8e3333332affffff8000000000007fe01fe07800000000000000001c733333354ccccca1f800fc01e7fffffffffffffffffffe00000000fc0000000f0f0f07f1cff8cfe5ff19ff99fd7fe67fc0007e07fc300000f0f0cc000001ffffffffff81f87878799ffffff
  | 2, 12 => 0xffffffffffffe33ff33faffccffffffe38ce6400000000000000003fff8000000fc000000003fc03e1fffc0fc01e00000000000000000ffc1ffe1ff3ffc3ffc3fcfff0fff81ffc0ff8600000000000787843ffffffffffffffcccccabfffff41f800fc01e7ffff878799e1e1ef
  | 2, 13 => 0xffffffffffff000000000ff00f87ffffff0ff9ffffffe1fe7fffffffff8000000ffffff00fc3ffffe1fffc0fc01e7ffffffffffffffff00000000003f03c3c3c330f0f0807e00000001fffe00000078787803f07ffffff03f0fffffffc3c3dfffffffffffffffffffffffe01ff
  | 2, 14 => 0xfffe00000038e30000000ccccc800000000000000000000000000000000e398cd0000333335400000a00000000007fffff807e0000000ffffff19fcbffffff33fafffffffffffffffffffffe1e1e67fffffc0000000000fffff0f0f30000001fffffffffffff87ff87f9ffe1ff
  | 2, 15 => 0xfffff801f03fffc000000fffff87ffffc00f81fffffffffffffffffffffe007c0fc00ff00fc3fc03fffffff003e000000000000000000ffc1ffe1ff3fffffffffffff0ffffffffffffff801fe01f80000003fffffffffffffffffffffffffe1ffffffffffffffff807e1ffffff
  | 3, 0 => 0x3ffff1c6732e38ccccccab333335fffffffffffffffffffffe1e1ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe924a803fffd555540fffff82249ffff000924bfffe007fff830c923248354a490f000f03e003ff124a492a55ffffffffffeaaaaa0569bffffc432497fffe20ffff8f112024902a84921e001e078007bc0005b6d5ff0000aaaaafc00001fffffffffffc925555557f55555f
  | 0, 1 => 0x892524952ae492aaaaabf00000017e027f02f84fe1e1e1e678787bcc9232483542490f000f03e003ffbf7fffffddedb7ffffd7fffff1efffffffffffffffffffffffffffffff492540124940000005555541db6b6dab5400000000002aaaabe000000000036daaaaaa80aaaaa0
  | 0, 2 => 0x1209c101c43b6d7755760dd55dd0904e080e2100011001104400468c927248754a490f800f83e003ff365b8203887fffeeaaec1baabbafffe924a803fffd555540fffff87924fc90fa9f921fe01f87f807fcbf013f817c27f0f0f0f33c3c3de3c738e339971c6666665599999a
  | 0, 3 => 0xfffffffffffffffffffffffffff9924e490ea9c921f801f07e007fefff7bff7ffb7fafafafffe3e3ff6493d243ea7e487f807e1fa01ffab656db57fedb6beaabfff000f78904e080e21c1019801906600669934869a844000000000008aa88b365bcb2bddfffffffffffbaabba
  | 0, 4 => 0x9b2de595eefcb2bbaabbfcc00cd7fffdb6fd57fffffffffffffffc068a7144732e38ccccccab311335124a492a55ffffffffffeaaaaa0fffe924a8024928000000aaaaa82f5d4925401d75aaaaa807fffe41124ffffdff4925ffffafffffc1f9b6c6dbc558db781ff83e07fe00
  | 0, 5 => 0xfffedfeadf2dfebc3c3ccfafaffcd964000401fffeaaaaa06eaaec0c923248354e490f400f03f003fe2413db6bfff040775577f98019f76dadb6ad51b6d5555540ffffffd7f2b7fabff6ff5f5f5fff8787be124c892c80fc90ff00fc156a9419b6ffffe55edb7ffffd7ffffe0c
  | 0, 6 => 0x2fc04fe05f09fc3c3c3ccf0f0f7ffffdb6fd57fffffffffffffffc22490000000ffff55555015555402413d243ea7040770076198019f3249c921d53b243f403e0fd00ffbb6ddb6fd56000155555fd5555404827040710e184cc44c833113346493d243ea72487f007e1f801ff
  | 0, 7 => 0xf249f921f53f243fc03f0ff00fffffffffffff6ff5f5f5fffd7d7ffffffffffffffffffffffffffffe7ff19fd1be53fc7878799f1f1ff9209e101e43f243fc03f0dd00dd79244a4a457f920ab54a7ff807c22491248154ffff555550155555f6493d243ea7a487f007e1f801ff
  | 0, 8 => 0xbffccfe8df2dfebc3c3ccf8f8ffd7f2b7fabfffffffffffffafafbc4827144732e080cc88cab300334241382038876486e806c1ba01ba892524952ae492aaaaabf0000004d96f2caf77249555555fc40046bc927e487d49125aa55ac2a956bf76dbdb6bfffb6d7f557fff801ff
  | 0, 9 => 0x9f3de79deefffffffffffdddddd5ffef7fefffeffdfdfdfffe7e7fefff7bff7ffffffffffffff7f7fe1b6c0dbc1581b7807f81e01fe00fffedfeadf3ffffd7d7ccffffff8000b6dabfedb6bffffffaaaaabc4822000200e0804400403300321e493f243ea7e487f807e1fe01ff
  | 0, 10 => 0x3ff9cff9dfa9fe3e3e3eef8f8ff8fdfe3efe77c7df99ff97e67fe68ffe33fa37ce7fcf4f4f33f3f3fe5c809e40ba13c87860791e181eff249f921f52d243e803f0fa00ff8fdf4125401c7de88aa80667fe4078e2082200e38c44444033333205fc89fe8bf93fff87ff9fe1ebef
  | 0, 11 => 0x1ebbc75bccb8e3333332acceecd4f9ef3cef77ffffffffffeeeeeeb40fec07e83d80f0f0f0cc3c3c213e7bce33d97fffffeeff5bbbbbabffdeffdffffffffffffffdfdffc492924a957ffffffffffaaaaa8078e7bef7ffe38ceeeeeff33333e3c7104110077deaaaaa81bbbbb0
  | 0, 12 => 0xfb6dfdb5fffffffffffffff55fff0e31c7319a38e666666a9999994bf013f817c27f0f0f0f33c3c3de3c73df7bffc104555557f11111f60c2186211000000000002222228f1cc30cc45c71999999566666427cf2082200ffff55555037777603c738e339971c6666665599999a
  | 0, 13 => 0xffffffffffffb6bfeabffffaafffdb6fedafff249555555fd50057c58630c2310000000000022222353e7b8e33997fffeeeeed5bbbbbafb6dfdb5ffffb6bfeabffff00ffb0610c31088db6aaaaaa03bbbb94bf012d815427f0f050f03c3c3df7ff99fd1be7ffffafaf99fbfbff
  | 0, 14 => 0xdb606de0ac0dbc03fc0f00ff000f1ce38ce650411111115444446bc927e487d49000aa00ac2a802be3f7f8fbf9dc125445545f11551a9f3de79deefcf3bbbbbbfcccccd0f1ce38ce65df7bbbbbb56eeeeea7cf69a76abfffffffffff777761ffffbff7bf7ffffefefddffffff
  | 0, 15 => 0x9f3de79deee492aaaaabf88888d1ffce7fcefdcff9f9f9f77e7e7fffffedb7eab924aaaaaafeaaaaa08927fffc15a492ffff81ffffe0cbffdeffdffffffffffffffdfdffdffef7fefff6ff5f5f5fffc7c7fd124ffffdff4925ffffafffffc1f3c73ce33d97fce7fe67f5bb99ba
  | 1, 0 => 0xf249f921f53f243fc03f0ff00ffb061befbbfe000155555f911113e7cf2082200ffff5555503777760edb5b6d5aa36daaaaaa81ffffff80012001203f243fc03f05500500f1ce38ce654711919195646466bffffffffff924aaaaaafeaaaabfffffaeb7997fffeeeeed5fffffa
  | 1, 1 => 0x2240492055096c3c143c0f050f7f9244800401f920aa00a07f807c3c927f6d7fffc90ffaaffffc03fe0002d242ea0000550056000000f9f3dc719cca492a22222a88888d7ffffffffffe79ddddddff77777cad0136817c27f0f0f0f33c143de7ff39ff3bf4124545455d51515f
  | 1, 2 => 0xd03fb00ba03603c3c14300f0f0817fb27ff2fe4ff5e1f5e7f87d7be7cf69a76ab924aaaaaafe222221c38c31c4260e399898988666665f249f921f53f6d7fd57f0ff55ff80000000000d920aa00a02a8028078e71c6732efbddddddab7777743f7f8eb79971f7e66ee5599ff9a
  | 1, 3 => 0xdfbfffffeefefbfffffbfffffcf17e027f02f84da1e141e678507bfc923648354fc90f500f03fc03ffa07f603f41ec0507850661e1410e14438a433471ccccccd533113297fb27ff2fe4fffe1ffe7f87ffbc78271c0730e380ccc0ca33303341b6c0dbc1581b7807f81e01fe00
  | 1, 4 => 0x892524952afcf3bbbbbbf4444401ffc4124401cff8a8a8a07e7e7c078e71c6732820888888aa222235c38c208400082100000004444401e39c719ccb8e3333332acccccd5ffef7fefffe79ddddddff67677ddb6b6dab5400000000002aaaabf7ffbdffbffffffffffffffbfbff
  | 1, 5 => 0x76dadb6ad500000000000aaaaafa249ffff2a8924bfffe007fff83e7cf79e77bbfedaffaafff7623747ff39ff3bf77fefefefddfbfbff1e38c708cc38e33131308cccccd06db036505006de01ea06007f802fff71d6732ffffdddddabf7f7f45f809fc0be13f87878799e1e1ef
  | 1, 6 => 0xfffe924a803fffd555540fffff817e027fa2fe4fe1e1f5e7f8787bffffb6dab54ffff5555503fffffeedb524950000000000001555550e9653cb53bfffffffffff775572e804d800d01b0001e0018078004012480928000125005500003fc003c73df7bffc104555557f11111f
  | 1, 7 => 0x9f3de79deefff7bffbbffddccdd4f9e4104401e79c888880666664078e6186622e38ccccccab333321c0807040620e0819801a066006560c2186211030c4444440333332800024902a80000000000000003e2495b6d5ffffffffffffd55555e0002492a558000555557e000000
  | 1, 8 => 0x2fc16ff57fc9fc3ebebfff0f0f78b0ce184e21c101980190664466bffff6daf54fffffd55f83fffffffffd2495007fffaaaaa81fffff01e3882088038e31111100ccccc870e3082100038e62222201999980c920000354249000005000003e73e7bcf3bddfffffffffffbbbbba
  | 1, 9 => 0x1e39c719ccbbef777776adddddd17fb27f52f84fffe1ebe6787ffbffffa492a00ffff5555503ffffe03f7f8fbf9df1e7667765f99dd9afffffb6bf53fffffd57f0ffffff8f1ce3cee77c71999dd97e666669000840080000000000000080800edb524950036daaaaaa81fffff0
  | 1, 10 => 0x2fc04b605509fc1414140f0f0f78f1c4104401df7aaaaaa06eeeec38718e398cd14723232354c8c8ca3e7b8f3b9df1f7e67fe5f99bb9a89256db57fe492aaaaabf000007e003180310230060606088181802ffb7bfd7ffffffffffffff7d7ff3e7bcf3bddfffffffffffbbbbba
  | 1, 11 => 0x1a29c511ccb8a2332232acc00cd0f1ce38ce65c719999995666666bedb7e487d4fedaff00fc3fc03ff3e79041100492500000011111100000000000000000000000000005ffef7fefff249555555fd45457d124ffff8cd4925ffff257fffc1b7ffb9ff3bf7ffffefefddfbfbff
  | 1, 12 => 0x2fc04fe05f09fc3c3c3ccf0f0f78000024a05600000154078000001124ffffdd44925ffffac3fffc1f3e7b8e33997fffeeeeed5bbbbba1e39c309c438e33311320cccccd1fec67f46f84fe1e1e1e67c7c7fcff273f877ce7f0fcf0fb3f3c3ff800c600c4088010101022040400
  | 1, 13 => 0xfb6db495aafffffffffffff55f87ffffffffffeffdfdfdffff7f7fc78e71c6732e288cc88cab322335c38c71cc668821111112a444445d03fb01fa0f603c3c3c330f0f084492924a957ffffffffffaaaaa827cf79e77bbb7fafafafff636375c38c618c448e3999999aa666660
  | 1, 14 => 0xf248d920d53f241540140ff00fff924fc90fa9f92bfe0bf87f82ffe24949254abfedaffaaffd540141fffd2495007fffaaaaa81fffff000000000001b6d55555405555504f9ef7defffffffffffffeeeeefd7aefffffffebadffffeffffff3ee491b241aa0000000000154015f
  | 1, 15 => 0x16db57fc0002aaaabf000007cf9ef3cef77effdfdfdffee6e6ebfffa492a00ffff5555503ffffe00924049400000000000000154001e39c719ccbbe7377336addccdd2249ffff956924bffff5fffff831bf097f897c27f0f0f0f33cbcbde3c7104110041040000001111110
  | 2, 0 => 0x60c2186211000000000002222228f1cf79cfedc719dd99dd666667e7cf31e2338fffff5f5f337777741b6c0dbc1581b5007d01e01f400892524952afffffffffff55555006db036f0560494015407805500078e7bef7ffe38ceeeeeff33333f7ff90491007fffaaaaa81fbfbf0
  | 2, 1 => 0x1e39e79deef8e33bbbbbfcccccd4f9ef184f21fffffeabf86eeeeebc927f6d7fffc90ffaaffffc03fe1b6c04940001b7802a80001fe002b404da05f09b43c283ccf000f7cf9ee3cce75fffffbfbf76eeeeeafff69b76abffffffffffff7f7e05fa49fd4be13f87878799e1f5ef
  | 2, 2 => 0xe9e734d72afffffffffff7777707db64800401fffeaaaaa07faafc38718e398cd1c523322354cc88cac18420840000000000000444440ffffffffffffffffffffffffffffffffffffff249555555fd55557ddb6b6dab5400000000002aaaabe7ff3dffbfff3fe7f7f7fff9f9ff
  | 2, 3 => 0x1e39c719ccbae3737372acdcdcd2249ffff000924bfffe007fff83078631c23302380c0c0c23232335fefbff7bfffffffffffffffbbff892524952afffffffffff5555502249ffff000924bfffe007fff830bf013f817c27f5f0f5f33c3d7df800c2004000c018080800060600
  | 2, 4 => 0x60c2596255000000000002222278f1ce79ceedc719999995666667e7cf71c6732f3cecccccab333334c18471cc668000111112a4444458925041108bffff77776a5555507db6fc90fa9fffffeabf87faaffd124ffffc834925ffff0cffffc186db196d1aa0000000000151515f
  | 2, 5 => 0x22404da05f09243c283ccf000f797a027d02f84fe1e1e1e678687bfc927e487d4fc90ff00fc3fc03ff3e7b4d3b55f9e7777777f999990e1c638e633471ccccccd5333332cf9ef3cef77ffffffffffeeeeee878e30c2310e38c4444403333334c18430c42200000000000444445
  | 2, 6 => 0xd03fb01fa0f603c3c3c330f0f0800000000000024a00aa00002a803a79cf3dcefffffffffffdddddca0002db6affb6daffffffeaaaaafafe56ff57fe492aaaaabfa0a0a7fdb6fedafffffffffffffffaaffdc9236483542490f000f03e803fe3c73df7bfff7defffffffbbbbbf
  | 2, 7 => 0xf1ce38ce65c75b99bb95666ee6aedb7b6d7ffffffffffffff557ffedb7f6d7ea7e487f807e1ff55ffffffb6dfaaffffffffffffffff80f1ce38ce65c719999995666666b8718e188c41c733311340cccccbe493f243ea7e487f807e1fe01ff
  | 2, 8 => 0x1e39c719cca082222222a88888d7ffffffffff249555555fd55557fffffdf7fbbffffffffffffffff5df8cffccfe9bf979797bbe5e5ef00016db57fc0002aaaabf000007fffffffffffedb5fd55ffff557fd406a402a00480505050003c3c20edb7ffffff8000555557f55555f
  | 2, 9 => 0x892524952aedfebebebff5050506816d80ad07b01e1e1e19878284078e2082200e38c4444403333321df8cbfc4be1ff9f8f8f99e7e7ef26c04b605509243c003c0f0a0f7d7f227f02f96ff5e1e1e678787bf36dffff800db6fffff003fffc199b6d2494006db7aaaa801fffe00
  | 2, 10 => 0xf249f935f5ff243fc2bf3ff00fffffffffffff249555555fd55557c0005b6d5ff0000aaaaafc00001f124a492a55ffffffffffeaaaaa000000000001b6d55555405555500f1cf38ef67c7199d9d9de66666800012481540000000000000001fc38c71cc668e3999999aa666665
  | 2, 11 => 0x7efbdf7bddb8e3333332aeeeeef8492024a05606de01fe07802a80000000000000c3111111004444405f809fc0be37fafafaf99ebebeffffe924a802dfe9414140fafaf87f3cff9cfedff39ff99fd7fe67fc000480548300000a0a0cc000000ffb5bfd5be13f87878799f5f5ff
  | 2, 12 => 0xfffffffffffff7bffbbffffeeffffffebade652495111115555556bfffa492a00feda5500503feabe1fffdbfd5be4925505051955555fffc9ffe1ff3ffc3ffc3fcfff0ffa80d480540000000000000505043fffffffffffffffffffffffffff5fc89fc0be7ffffafaf99ebebef
  | 2, 13 => 0xffffffffffffb6bfeabffffaafffffffff5ff9ffffffebfe7fffffffffec92e80ffffff55fc3ffffe1fffffffffffffffffffffffffff00000000001201414140005050057f20120001fffeaaaaa07afaf80bf05bfd5ff27f0fafafffc3c3dffffffffffffffffffffffffffff
  | 2, 14 => 0xfffe924a803cf39111100eeeee844920000001249400000000000000000a290cd0000222225400000b124a4002407fffffaafe0aaaaa0ffffff7bfdbffffff77fafffffffffffffffffffffffffffffffffe2490120028fffff5f5f31555541fffffffffffffd7ffd7fffff5ff
  | 2, 15 => 0xfffffb6bf53fffffd57f0ffffffffffffffffffffffffffffffffffffffedafd4fedaff00fc3feabfffffff6d7ea4925550056155555fffedfff5ffffffffffffffff5ffffffffffffffdb5ff55ffffd57ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0x3ffff5d6f32f3cecccccabbbbbb5fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 386 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 386 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 386 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 386 then wireAt i else 0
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
  | 5 => 5
  | 6 => 195
  | 7 => 1188
  | 8 => 746
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5c75e39e325880bcb23957da329b1c20064f142
  | 6, 0 => 0x55c4965953a1cb2053582735513bb3da4fbc4f624e563a974c81ff314b32ab0e4b1fdd984a3b104c466328b544968c454473c93840b75ce44024560a3f1c8bfe3e99ef9e3de594733d840d193d1deebb3adb88f23a6b58ee39f0479239c53cd238d5655537b620c73720ab943661a601328d6a4b2e4448f12b3002752a7dbc5d29ef2d9e29a65c5c28de67872343193e2326440b22f7e9302243a0cf216e12bf1dc677121c791d941bac900b1b995e601b6ee9ee1aa0107b19da0cf11578c4b113756ccb130ed02e12b4010612071d9c11cc76e7114ab1370c731f180c211a9d0a2d13900a09c65707b4f4470586da780442f5db00f4e7f900e4b97b00954cb3
  | 6, 1 => 0xa87c389ca7f4cc84a688c30ba39ab356a225084da19b404da155dd3e9dec5c3a9ae7bb7699f9181f99e2a94d98ffca3a98bbf8459849629e960b632f94bcfc899325e9ec910e3eb78fef8ced8b109a8789c3dcd58943788d88a9c74c8825974284ef160b83fc95c1838f074e82d850ea8297b6ee7f1a61ac7e14a6897beba28e7b31555679a7a54378d80f3d76e725f675dc5cec72a55ffe72326a78720d509e713ba80f6f6e94196f5f5bd86f30488c6f0290df6d3702776b51192b6a57cb46693190ee6849d95d663dc21465943b7163ff330862dc43dc6272a01b60b4223560690db55fe923465f7926a45f360e485ead2ea85bba091b594f470058a19b89
  | 6, 2 => 0xf58f1f61f43e5c13f1b04e01f06d0a5dedf23b5cedd11ea0edcc8827eb587260e9ce8a4ce77d990de6595436e2f4e97fe1d625c8e0d09429dec8c774dd28a88fdb3f6172da551fb1d98f59ced95d6038d93730f7d82f5c9dd2b14bd8d119cee2d0060fb8ced21c77cea01bf3ce5732aaca780349c9eed407c7f1316bc7a8003fc6f3ceadc6971bc3c5a43acac55d643bc508614fc3d0fb9dc31126c1c2bf8f6ec1c50b69bf83697fbe775498bd39890dbaac0c41b8e8ed7ab8369657b6d7ca9ab6c96196b61414d5b5eb2170b4bcb726b40bececb3fff7e1b23cd91ab1d73de3b0f1d223b026f733b020c880aff4697faf29a3c0aea0e0e4aa45bdc3a8e1d684
  | 6, 3 => 0xfd7a1b6bfc9ed011f9e93853
  | 7, 0 => 0xf1bbb400e150fb00de17a1d0d69f8b30d3721ed0ccef9a70c8fadbe0c7fd7a60c6f7aa80c51f0e90c33e2950c22cb6f0bddc30e0bc14fd20b8ad0ed0b802fe30b27aa5a0a9c659f0a4866b60a15f3e709f9386e09ecdd2d09e815d909c3526309715198093deaba09380fd40915a7cb087b508f0877c8980858b50d08574190080ed28007f001d107c502a807afb533077c0398076ca8b507682a9a06f9416206d864de06b831c8060dadcc05d3c346057d9fd9052e909a04c274a204bc7839049c212e045ad592039d8bc8035417fb02c0323a02b50720025be6850209e45301f493e501dfd2d501986d0c014f167100e3454100ddacaa00c98b4100957acb
  | 7, 1 => 0x1d8d418b1d74b63d1cf3364a1cb72b1e1cadccc41c82a3bd1c8014c21c0f84c21bd7173a1baf46be1b647bc21afeb1ca1aa0107b1a76988919d25a4c19c3355719a3b797199b8946197bcba4195e111b193520121931313f190d62d618fa936918f6745818b17776187ebe0017bf34b41790a8a6176dceee175808f017319cfa16ff47ca16d9da46165ad6cc15de72ac153e33c31538356614e9bf2214b6dbab14a271321495e0e613ca84291335302c12f79db512adf9cc12903fdc124bb9ea1247350612373fbc122445001217d218120d0f3e12070eea119315e11105c6a510e7060f10a1038e1090d493104b1ffd101631ce0fee7d350fd0eae90fb0fb1e
  | 7, 2 => 0x29689b0729018c1128c747de28a985ec2899f5ac289969d0287f38ec284b9dcc283e12892839bed828124cda279b0d65278bc274278a5c502772f39927658a05272ca486270442b326c083d626bde4b6263606932634a7e02609d2a425fe02b425fbf88525c8bcd825b64e9e259602d125952790254128a7252993fe249ed592249782d9244f795623f4142323a94f69236c03ce23622185234d7525231c17d722ee679722e324e62273fc402272cfa3222105b121fd997521fc0c0b2192358f21811b9d212fed4420cab67820b5faaa2095c4822086e9f01ff036351fc4db351f3f09f71edcc3e71e9c7e4d1e78be8a1e706c7e1e6a2cb51df8bd821daf3f79
  | 7, 3 => 0x3582d56735541c583549e58034fe19b334ed7fbb34b5acc0347febe233e5cd29338d7ef43382ae1f336bcf103348821233442022332092d733153461330fd5ca32d58a5b328d461d328181fc32607e9c321b92e73204fa4d31932a8630fdb59830e893b330cb4cad30be633530ba657c309c92d93067f7cc2fde5ea72fb2cfb62f8b44352f4f3ae72ee83a8a2e5488252e51cea52e17c79a2e10974f2dc2b55f2db4abef2d7813492d66d4722d6574822d4504682cc663a72c76e7bc2c6000622c2975fb2c027c432bebff812be875e42bdfc8002bd80c312b6264c42b2ee6b12a5563c929ecf39b29e3487529d8b8d129c92c4f2998b3542993a3d429751342
  | 7, 4 => 0x453a480944976d784494f466446036eb4417dafc43eda43a43eb0c7843c02be1436df6ca431f5d604316f3cd42bf322f421a610e41ee1c4e412ec88440ef33fa406abf2a4062af31405a00c3405830e3404389863fed202b3e8d2cca3e60d2653e57cd213e53053f3e43a00d3e06d4c33dfc73db3df1af803dcb5fbb3dc122773da1925e3d2c3dc53d21c0753d1dc2bc3d1524cf3cf65b663c8b15413c2cc8ec3c0ba7ee3bdd40a63bc6ce883bb55a9d3b56b80b3b0c8b4d3aecbb1e3ae77a163aafa0d539c4b5a939170b0e390a1faa3804dfb93757743e375409f437535db637246ae437235dc336ff4084369a158a364dbd60362166ce35e429ae35d2ac59
  | 7, 5 => 0x543192965422d80d5402e19b53fe502253f4d42853ba1c82539ee862539de95c5374d8445359c2aa5346d48652d7e4e8527b4266522f72ed51f5741951d1e6ce51b27c0b517d032a511a28bf51187d61507963dd50662d4c505c8c7950577f3950447e7d503ee005502950cc500498bf4fd0fd9e4f29e0d14ea8df604e6491014e50438c4e04851c4deb8f024d5727714d0eb2024cbfb1264cafc42b4c5c6bea4c573e6d4c3be6884bf6ce9c4bec6c984bcddd2b4b96cca04b55cbb84a5c904b4a50ca294a1e2fb04a0c7ab649d14abc495d7fa148eba986484bb68b4841fa03480d3d3747e42155470492d146e3fac84697e43946401453461ee80045cf858c
  | 7, 6 => 0x61109d0b6107235260e19d6760df4a9160acf94160a49185604efb1b600664d45fc444005fb94ce95f81a1c95f1c13215ef28c9d5ede9fa65ec709475e0501665ddd122b5dd98a345d8126cb5d3a967d5d2738d75cc5affb5c8581a55c6f7e7f5c2735735c19f3645beec3b25bd03aab5bcef71f5bc1c96e5a9addfb5a6f4f0a5a4afcc25a1e2c7e59d3124059b96e775994d05459936b9e5970d25d58ff5b21587c401158712b435821f3d6580d98ac57c6087657896fd0577cac46571f670657105f8757070c4f56d92d1d56d2ddef56b3e7e056901fa9566de42456351a405627727b5613d8ca560b190655eca3c955d71e3d5565e3aa556012295442c475
  | 7, 7 => 0x72b66a1272ac70c772abb594725d1312722a8a6e71d703ac719afeef71483d0f70d5566e70bbaed6708e7242708c04e0705096566fea429c6f18b6bf6e14b2e16e1286a16df22b9e6d438a076cfe8d256cf2dada6cd6c8606c85ab036c5f0b096bc734426b9f19b56b71051d6b6e4a926b0090816af397156ac05b686a73980168c6a1126889e07368175921678db1c76747949566fb0f7b66e9484066dbb40166cbbb60664a37e86608295f6602c52a65b72dbc65a07173656d1f416542147e653b971b6522b22b64e7d4c564d4c25764bc79c56451957a6444381b643191986401096263e0daa362ec72d162ccf2c4625000bf6200f11861d13c44612d8694
  | 7, 8 => 0x8114bdd58090e31c808509f2806297bd8026a2c2800429dd7f9adebb7f7740317f1aac2e7f01dd537ed72b9e7eb189157e836c017e3b5cd77e1641fe7df65ff57d6c15fc7d58310d7d56409e7d475ee27d0b10b77cf842807c8e66227c327ac27c23b9497bde63107bd4fcb57bc7bc8f7b92d5907b55ad3e7b22aca07b2002ac7af6e92c7aa2ea437a4dbe1a7a3ecb9478eeca5b786b0650786ac26e785591a8781936597818316777f2e24b77be71ec77816ace7753c4ef76f5b2c976b53c2b76abe47e76689af47567283f755bd4ce7550630f753cd87c7536d6c2750cc31e74b5028c7477848073f9fb95737b8eb1735aef777347d38f731551ac730835df
  | 7, 9 => 0x8df3f5888d9a8b918d7c80688d31ab898d20592c8ce6217b8cdd274a8cbb457b8bca30fa8bc412f78b9e1cbb8b9bc9e58b7ca34a8b4205528b2d17828b1197d98b10407b8afb01f28acf34678abe55c88a9f34e18a6c67b38a2888ea891e3ecb88b31da288793d9e883da61f882df26787bc9a8487bc1b07878ee18486d2b72286a4b7d6867a87588624ab3a860495ee85af0b43857d0f57857a9b8085381e9d85325e86851e1c9a84e4bebb84e4168c848f919484514fa88422344c841b5931840254fe83b7251783b5fb2483134f6282eac36982c7909582b9ab55829df33682995f31828287ca8201c19e81e18a5581d3c32f81bd6e238156aae98141899c
  | 7, 10 => 0x9b8654d09b69b2ca9b4af1969b0709fd9ad50d409abd2e659a9a9c9d9a6816749a51301c99eba47299890587993a63059932bd7e991a769d98ef21e698d1428798d1323598c5d58397bb0c7997acbdb1971df7bf96ec295d96c9855e96a4174196908a2095ffada995f6876295b9ba5f957ed42b950e8f5a94b0cd9494a40e8993da54a193cbe0d2931a579c92f9946e92dde498928f374992728e5b92581d02924a311b923e8a8f91eef7d39184e978913e0b65912ca47d9113a2ba90e1406c90d4009890c8e0b990ab79298f6d02cd8f5a87fa8f5371058f212ce38f0e14ce8f0439188eec82708eebe2598ed7b53c8e7adc4b8e4095808e2cdb3d8e112fb3
  | 7, 11 => 0xa640357ba637c91aa62644baa616e4bfa6122c92a5df2d46a5b70c88a58ed908a5894e32a56db6dba4a9a228a48c7509a488fc3ea476667ba454e127a450281ba443ff5ca3f275a7a3d3bf86a3c6529da2d4b0bba2d128c4a232fd31a22fb625a2238da5a20951b7a1c4a359a121793ba11191f4a0fd57dfa0d28962a0c698b2a06a69f09ff356169fd19a899f7181e09f62cb0c9f4625199f3a78fd9f365de99f3403d49eeddbd39ecddde99eb668fa9e9ddfd89e937c8b9e88e1079e7284d89e57715f9e4081b29e176ecb9dbfc3e49d6834e89d577f529d1992669d16fe069cb6c4159c6c5b109c65cebf9c542b6c9c4501d19c1426b59befbc849bc9c811
  | 7, 12 => 0xb678c9cab6649978b655f301b5f12616b5e996d6b5a174f8b56e394bb5663557b55bb435b5582c3eb529253cb50a61c8b4098ec8b3ec02b1b3c8953ab3bfe351b398956eb38c1580b2de4f3db23cd91ab1e2dbb3b1cfdef2b1ce3c7ab16f8f89b12eba5eb096b845b0898949b03607c1afc067caafbbc9e8afa095e0af95b2a8af6a57a8af497b24af30a67baec2a81daec19b9facbe40f2ac2ff7d2ac132a3dac131e25ac013418abef5dd6abb50135aba17a17ab739c09ab443c5aaafa63baaa7b3ef3aa0b4670a9de97f6a9be5ca7a96e0869a964a337a95088d8a92d13a9a8b2df49a846e594a833fadca7f51706a6eefa16a6c8dad4a6971700a67bea5b
  | 7, 13 => 0xc4e6fdfac49e94e4c46b04dbc412c2bac403b7dac3aba13ac33a5035c2f96f19c2f55353c2c60f4ac1ae50e5c18604b2c1816788c16f202fc16ce0f6c1609695c11c134cc07bc497c03691f8c0160020bfee87bcbfcc71d9bf9a88d3bf0d2c90be9ac9cebe6838b1bdb64b1ebdb613c2bd9f2fcabd816734bd7e7961bd57b953bd3de92cbd339cbebd2f0dafbd0af0f5bcf1d5a9bc9c0c5fbc4b637fbc0d3be1bbd9aa7dbb8b5491ba9aa7d2ba2a447dba28122bba1b9cc9ba061fc4b9ba34f0b9b17a84b97fde1ab954e260b94fde4eb94733d5b9375b9fb9042b79b90213d8b9012b50b88be143b7eeb56eb7ae08a2b7abe818b78e6097b72c1aa2b69bac16
  | 7, 14 => 0xd1f00881d1d4c5dad1d3c1d7d1d3190cd10ed3a8d108534dd0dafc25d09f043ed07f9071d066fb3cd045cd86d02833bad008803ecfe00e55cfd519a2cf929c9ecf1008b0cf007eb0ceec91bdced100d5cebd5b67ce849c83ce26e691ce18c81fcdf784aecdd53e1bcdb84aa7cd679067cd3d5fe9cd203388cd0520bbccc04787cc63f5ddcc623daecc478247cc3ff22ccc34ea2ccb4a570dcb405243cafdf294cae3e5e9cad384d9cabc25a9cab207c0ca631999ca5ae829ca3cff01c9f1106cc9f06b21c952a32ec945605bc8bc9a67c8677298c831047bc7e261f9c731dc37c6adc326c6ac3bd8c639282cc61e73d1c57678aac5464492c52ebadcc5186684
  | 7, 15 => 0xdf305dd9dedfcd84dea88205de6f68a2de562c78de4894d4ddbed13bddbba01fdd6aa711dd1950dedcc2863adca64ce1dc9f5b07dc8abbcedc8733d7dbef145fdbbbd8b2db8828b0db80ec10db57c61adb1743f2dafe5c63dac952a4dac79d07da9ae5d0da49790bda208f12da1b9afdda07c6e1da05f54ed9a0bd29d8c49050d8c02ba6d8726130d855a002d803b2e6d7f887ccd7c9d0fdd7b78622d74fbb92d6dbf9d0d6cf9d79d633f60ad6024525d600bbaed600ba5dd5fe0f03d53cc987d4f2ea0cd4ac1907d4a27a0dd4872c3ad445b925d436d7fcd40fa247d40d082cd2f411f7d2f06e18d2d081b0d2ca58bcd2b1965ad2218c4dd20e7e9bd1fb5ae4
  | 7, 16 => 0xed7f06a7ecc37b31ec296628ebbf6fd7eb7388ebeb5b6847eb4488d2eab87239ea86bbddea4cc358e9f30323e9d6bf0ce988f496e984d8d0e8bdf12de8b96856e875cb50e84d65d8e83af8b5e8314373e7f7dd42e7f14df5e7df2e94e7c77049e7675aa1e6d02b6de6af0601e603d098e5eb0704e4f9b551e4b06ecde49b19a4e4802607e42b15fce40dfedee403b329e4002b32e3f14ce3e3e840e8e3d9d697e3c85480e3a2571ce358905ce3006fe2e24d3f82e2409462e1e899f6e1d906c6e1c35852e1776341e1664c1be13cfe9de13c0a65e123dac1e0c3e70de07ee5e7e075f5ffe0560425e02ea024e0277a65e01c9ac7dfd6b952dfbf0fc1df5e8ecf
  | 7, 17 => 0xfaec58acfaa06856fa6d2ca9fa0eb0fff9fde3c6f9d49f2af9a492cff979884bf95093e6f905cab7f8d693c7f8d54773f8d3c12bf8b10098f8af847af874c9fbf87395f0f7efff24f7db01daf780c77cf6bee892f65f197bf64e45d9f6016e92f5ef83e5f5ef30d3f5a8419df5a78aebf52ec368f4e6690cf4cd8230f4950799f494a606f447d024f3cf99bdf383f695f2426102f1ee5b8bf1e4bf45f1cc1a80f176b8b7f16413b5f0ffa727f0efa983f0a15c78f06eead0efeb3a30ef63cd83ef505835ef23c38beefdf988ee9f484bee95e064ee7470cdee5c41c7ee50e382ee4b3756ee42a838ee0f2c2aedc161b4edb5ee6dedb1d2a7ed853575ed828e9e
  | 7, 18 => 0xffef333fffed5e5cffdf9f6affd52eb8ffa51c9eff68985bff26c921ff0cacfbff07581cfee102d9fedb5971fed01455fec11671fe9888c1fe880d49fe699d2efe483483fe0ccb4cfde618fefd7d3f84fd78ffc9fd5d2f32fd5a7d4ffd588862fcef2995fcec1601fc702532fb9b0fd5fb7b65c8fb5e3d05fb48ea22fb44f4a7fb449628fb3c0fc5fb3647f0fb15e084
  | 8, 0 => 0x14d876071499daaf13741cbf13172ba7127e084312621fea1203cd3d12034bf411f56dd811aa665d1148f4dd10bf01891088948f1082a12f100673930fc3b1df0f3fa5900f3ad1d20f0eb80d0e0815b50dcb36fc0dc84fe20d82bce40d7d6c860c773f860c6a0e1c0c61d3620c5d09e50bfe0a830b1aff3a0abeb7b10a944c7d0a39349c0a2c15650a1fa6d609d68ccf09cffd8209b19a35091c800908f35af2089092cb0833f08107c4f17b07a4118e074f5184072f7f9a06a7e25c069910f8060e483705dedabf053879fc04d9263804c063540449746d0437229603b7b65303a207df039fa6b5030285c302364b0c012c9525011ae94c00ddf2a300274461
  | 8, 1 => 0x2e5ad0f42e4d59812e33970b2dc2dfc42dbc729b2d8fa4172d85324f2d4e2c012d3767d92c76797b2b7606152b6edaf12af013f42a709c152a03bd0c29c14690299e18fb2946da2728c93b4a28c111d3281f543527dc96a027b71d7426e82b012629e4ba254a64ef25050bbd24ebbc022406283b23d66c0123c3d3e623771c992337f35b22cbe4a522a83ace2272cfa321fceae3217a73ff20fe59dd20d44a1520c162cc1f598dcd1f3737ef1f233dd11e6c691a1e4a28f41dedaf2f1dc4a91f1cca14431ca7503e1c4f9d401c21cf931b5837d81b2c93f61b23c1681ab270b81a8e34071a0a904719056fde18d249fc1795e897168f19c1165c07191526407d
  | 8, 2 => 0x4273a13c426ce2424210a9cf41a5e61041270551411db98440fbaa5140e84f8e40bb7374404f1c0b404bf1993ff68f7c3f96d4a93f6bf1183f565a033ef803273ea9d6383e95daab3d79f0be3d4653de3c7335f03c5a87423c1a0eb13b7a38d33b6203c23ae77a163ac240543a93fdb63a5d6d8d3958a0f338e13390386f3fd63799a41a37839df337599ab23739210536b8da2f36a4a3bc3674907336650291360eea8235d77e8e357b3705353ad8eb352c5bc1351f4ba5351a71ab34fa3e95348ca959346eef69335439d7330fd5ca32f7a626326090e23229cf8a31f62cad31cd2cc231aa84b7316461b0315793512f929ca02efb36e42eada9342e5e8733
  | 8, 3 => 0x5c2d31435be9bf4c5bbbe13e5b642e405b5f44915ab1743c5a718fc25a4f1bf459e3bf545998ce0d595bcad8586cdc5d5843cc14582c6ced57d4acff57071c3856d70d6f56be7b5a566fec9355ca6f1f54faa4b654e7127f548865cf5464510053ad0ab153a138d55288adbf528823fa5169f3c25148bef55146eedb4fb656414f8c4ec84f67b15a4f23b3f54ef8d9b44ea4dd984ddd2f934d654bd94d2c78994ceeee9e4c3413564c197ce34b8bd0864b7de2204b53c2cf4979bcf24881287348729a87485d33564750e8494732c7a14719203d45f21165454ab35b44fac76444bce07c44542e9c43ef3faf43ce3f7143007ac442d3728c42b3a25d42a96605
  | 8, 4 => 0x6fe334a96fdfd4706fdeeb236efb5b9c6ecbe70b6e9f6f316def14606dbc6b376db13d6a6d7021b16c6fb5386c3b3fd86bdfc99169a020e9694327da687be4eb687693c6686b79bd6845dcd76820446d67fd978d67c3833566b03c99668492776673a3f365c297b665a9e55465a3f96a658d4dec650d018564fe0ced640b0b2163e0daa363c0dad3632cf89862fdb38362e4a8246256236e623d59bb61cbcfb861ba2ea661acaf4061aab76f6176ff93615fcb716123ef47611f4c9560e2837260b4fdac60800df6606bdc575fe8db155fdbcaf95faa0f485f42f66a5f0aed525f0070025efc72495ed814615e2929975e10b92b5df314645d9313835d2be626
  | 8, 5 => 0x838f11738379858d8366f5eb82bdd06b82912c5381a96b4a81825f168166b81280f8674380a4cea98065600a8059a2528028538a7fd0a08c7f4e6f717f3218677f19460a7eb1fcf27e66cd0b7e64327c7e22d36f7df89e587ddf8e827dbe67387d7af2fe7cd1c3137c5139427c29ac4f7be224367ba151157b71e4607b4f81ea7b34b1e67b0689127a7d51517a73dcc57a72d5957a4a86af79eac4a4789c2ad67824a81777cb535677666fac76f5200b7665f6b47610422375a33844757c98e9757993917506df3b73f5bfea73f2d57473effae7736600f472973ea3723112c271e3484c716e180b70c409cc709f29e0706ee542704437e3703826c06ff842d2
  | 8, 6 => 0x9e2ebeaa9ddc40279d99e6009cf57c319c8471599c5f7a039c2db8489b2729919af4a6149a6fb1559a64342499f3538199e605dd99d191d89980045f99601a5b988a940b980b978697a08bf0971b78fa971576b396c7ac3d9676bde995a5e4029510fdda9501a08594354ce093ef512a93ed392e926d21cf923e8a8f92271bc391d4f78c916cbbed90e558af90bdf7529052b663904481bd8e6174548e2c693f8d7050208d6196138d4cfa1f8d3fc2168d217f1f8cf9d90f8c564a1f8b46ae33896c615488d9bf08887fc31787eccaff873a781286ca8c498679d8ee8529b7e68517eb8784f45e3c84cb225e848e7339847427a684554d6184515c6283a2a3aa
  | 8, 7 => 0xb1c03c6db1b9b89cb02a5e0aafe6373aafb0dd90afb0ccd5af54f230af18598aaec60e88aec42586ae42d19aadb40031ada8e087ada2c284ad5b52d7ad59fbe6ad2b887fad0ecbffacd12ef0acade3f4ac905a35ac88f15aac857047ac0707d9abb93d63ab8d39dcab8343f3ab24231eaa57ed2ba9dcb0daa8f285a3a8b166afa87d0737a854886da8249728a81cf1a1a81a4110a7b45779a787170ba6c36e48a69ea38aa641cd3da637c91aa595d4a4a4c972f6a4c18116a477a994a4219285a3a5a005a2dc573ea250b03aa22ad984a1f93924a1798e48a1227608a0d911b6a02f27bea01ea3699fe86e8d9ed6f20d9ea809f79e937c8b9e87d3649e6b3734
  | 8, 8 => 0xc6ff1725c6961c3bc665ab70c5d12534c5bd75a7c5b466f5c550af1cc541960cc520b378c4fea445c401c7bcc3fbbc62c3cac511c3c94e1ec397ce49c31a71ffc28f7a3bc28895cfc2838668c1c961a3c1a17268c0b1d38bc01f313fbffa6377bf203be4beaa9bedbea0b357be91cc00be46a967be447e4cbd29a123bc493651bc1bf5eebbe65413bba1d803bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cba0fad65b9a9397fb94a71c2b91eec95b8fca74cb8acea46b89f86c5b893fc46b873dd03b6ad522db68da774b64c94f2b6074455b5f3d32ab55cf615b521d7e2b4ca53c9b4bc9425b428e0a8b36f1e86b359fd8cb3294770b2716118b270e6df
  | 8, 9 => 0xdcae7700dc730046dbe4cf51daaf06cdda3e4308da3bba91da117184d9d7a6ccd9ce1a0cd9997548d980a4dad962ace9d8bf007fd85ec19bd7202886d714b7dfd70629ebd6d9413cd6cc961cd5a17579d58cc4afd56e1b5dd56ac50dd553ab03d4faffb6d4e71ac7d4a1fb70d4950c5cd4289873d4029aa7d35e22d2d3360f72d303e22ad2ef6187d2cc32a8d258d557d220727dd20732cdd1d1994cd1866965d12c9509d0a04b2ccf7e006acf3c511ccdf784aecd8669b3cd6a2309cd087d4bccf7257bccf611f9ccb1442eccaea0ebcbf8a2e1cb510693cb4cccc0cb078035caea6e3dcacc134fcaa8a944c9ebfcccc89dcc01c88e04d1c7ca2bc0c7b2b977
  | 8, 10 => 0xf1714c2bf1551f9cf0fd7c3cf0cb414af0ca0198f0c1a738f0144d17efced22eefa22a00eef0d408ee9ef714ee48f08aee40ed3bed529dd5ed4cb68ced407379ecdca221ebd29a6deb9a0147eb6e52dfeb693e5bea52f08fea35130de9c11186e955a311e945017fe905cf20e7f270b6e79942e3e7919837e7484ecae6ede709e6e25abfe6c5ad87e682d354e6004226e5b3348ae5443967e4f1973be4ee52bee48b24f7e42de242e3db6be9e39c45fae2b31bb3e2a438f4e2699555e1f7d916e1daa23be1b418c1e1693461e079795be052c65fe0197569dff6d8e6dfdc66f4dfae7212df632782df333469ded08536ddcd5c28dd999779dd4e61d9dcdb46db
  | 8, 11 => 0xff8781e4ff4ee851ff26a433ff1600c5fea82cddfe2600bafe1aa226fdcbb131fd7c02acfcd07d12fc481500fbfa4a8afbdf11d5fb8c9ad2fb7f6cb6fb6d6566fb443382fad91c3ef9f4cbb4f9eda84ff9305a69f7e6fda7f7e6f7f4f7705476f6ba45b7f65cc7a3f617cac1f5d284e5f50052a3f4ea3e47f4d53b27f4a87c20f49d0e79f3f7ad9df3e99500f3b5d1abf3481209f2d2750bf2721ab8f2355aabf2301733f1c13b9f
  | 9, 0 => 0xfbb07c3ff98822ded54d50f2cd087d4bb777c4cfb34acaf8b2f317faaa179779a31aba409222e7708cbb457b7b9511f56aa6156163e0daa3586cdc5d4328eb013f2081f13d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100152020000000000000000000000000083119210804018511921080401
  | 6, 0 => 0xc92108030100000000000000000010012203000983244130100119430c03010000046440203001d446480301000001001620200000160c02030000000040102000000000000000000058402030000040440203001d9430c03010009c164c0301000003544020200084320123010000000000000000000000000000000434402020011462115301000000000000000000000000000000000000000000001000e2030000004840202000000000000000000000000000000000000000000000000000000000054402030011521080301
  | 6, 1 => 0x84621013010000005840202000000000000000000058402030000010105203001cc604163010001621080301000c12604130100000000000000009c164c0301000162604130100000160c020300000601052030000000000000000006110120300000000000000000000000000000000000000000000000000000001636041301000001000e20200000100c520300000464402030011921080301000000000000000000058402030000000000000000000000000200000000000000000000000000
  | 6, 2 => 0x38402030001621080301000004544020300000000000000001621080301000000000000000000100d520300000000000000000035040202000004644020300000000401020001626041301000001001220200000160c02030000005840203000066310130100084404c83010008462101301000001000e20200000354402030001e63101301001cc4641430100119210803010000000000000000000384020300000160142030000000000000000004544020200000000000000018d6310130100000101052020000004840202
  | 6, 3 => 0x11921080301000980484130100000058402020001e26041301000000484020200000000000000000060105203000d804841301001c846441301000000584020300000048402030008463101301000000000000000000414402020000003840202000000000000000000038402030000000000000000802100e3010000061101203000c1631013010000e26041301000006110120300000000000000000010012202000166310130100000414402020000005840203000d521080301000000484020300084621013010009835441301
  | 6, 4 => 0x9c164143010000005840202001c8464413010000010016203001cc4648030100000000000000000a631013010000046440203000006110120300000000000000000e2108030100000000000000000e210803010000e21080301000c0460d53010009c164c03010018021109301001802110930100000000000000000004840202000dd260413010000e26041301000162604130100000048402030010d210803010000000000000000000384020300016320843010000000000000000122108030100098434413010000030440203
  | 6, 5 => 0x846310930100000000000000009c1641430100000611012030000000000000000001601420300000601052030000003840202001cc4050d301000126310130100000048402030000000000000001cc6041630100180211093010000003840203000122108030100000611012030000006840202001cc46441301000122108030100000000000000000000000000000980484130100000654402030000000000000000001001220300000000000000001e260413010000006840203000d92604130100000000000000000003840203
  | 6, 6 => 0x484020300000454402030011526041301
  | 7, 0 => 0x16102000000480e2010000000000000000000000610200000000000000000000000000000000000000000000000000020000004841201000000001410300000260412010000000000000000000000000000000254942010000000000002000000000e103000004340a20100000000000030000021014201000001040a201000002101220100000000c0103000000480a20100000000401030000000000002000000000000000000000401020000000000000000000000000200000000c41030000025494201
  | 7, 1 => 0xc4103000000380a20100000210802010000000000000000000000e1020000000040102000000004010300000210802010000026041201000000180a20100000048c020100000464142010000000040102000000000000000000000000000000000000001000002600220100000000000000000000000000000004340e20100000000021020000065041201000000380a201000000000000000000000c01030000065041201000000001210200000000000000000003841201000000000000000000354d42010000001802201
  | 7, 2 => 0x161020000000000003000000000e10300000000c010300000000000000000000000000000000591520100000000c410300000601152010000010054202000000004010300000460d520100000000000020000040484201000000000000000000000000000000040406201000000000e103000000000000000000008c9201000000380620100000164802010000036041201000000000000000000000000000000000000000000000000000000000210802010000000000000000000184020200000000000020000000012103
  | 7, 3 => 0x21094201000000000000000000000401020000000000000000000000000000000000000000000000000000000000000000000000028c520100000164c02010000000040103000000000000000000631012010000000040103000000000000000000000000000000001802201000000000000000000000401030000000000000000000000610200000000000000000005016201000000000000000000001011030000040416201000000005410300000001401030000000040103000006310920100000000000000000036514201
  | 7, 4 => 0x260412010000021109201000000000000200000000121030000000000000000000000610300000000000030000020115201000000000000200000000c01030000000000000000000580220100000038c52010000000000002000000684120100000000401020000000000000000000000000000000000000010000000014103000000000000000000211092010000021109201000000000000200000305012010000003840202000003644120100000451152010000000002102
  | 7, 5 => 0x4350c201000000490d201000000000e1030000000000000000000480a201000000000000300000464402030000000000002000006310120100000000000000000000040102000001640a2010000000006102000000640a2010000000000002000000484120100000000401020000036002201000000000210200000000000000000000040103000000000000000000604162010000000014103000003541420100000451152010000000000000000000000000300000000c4103000000000000000000018c9201
  | 7, 6 => 0x620d520100000354d420100000038122010000000000002000000000000000000210142010000000000002000004048420100000000000000000000040103000000500a2010000021002201000000480a2010000000000000000000000000000000000401030000000040102000004041620100000000121020000000000000000001040a2010000000016102000000000000000000210802010000021115201000004511520100000000000030000040406201000000000000000000000000000000032084201
  | 7, 7 => 0x6010d20100000320122010000026041201000000000000300000000000000000000014103000000000e10200000000000020000000002103000000000000000000301152010000005802201000000000e103000000500e20100000354d420100000000000020000000040103000000640a20100000038122010000000000003000000000000000000000000000000003841201000000000000300000000121030000000000000000000480220100000000000020000000040103000000010510300000165142010000016480201
  | 7, 8 => 0x12102000000004010200000100122020000000040102000000000000000000000541030000006514201000006041620100000000000000000000000001000000640e2010000005840203000000000000000000000141030000045014201000000000e101000000000610200000460d520100000000000000000000000000000000000000200000000000020000000016102000000684120100000000000000000000000000000002100220100000018142010000000040102000000000000000000260022010000000000000
  | 7, 9 => 0x2000000004010300000101052020000001802201000000000000000000611012030000000000000000000000000300000404162010000031040202000000000000000000000161030000036412201000003651420100000000000000000040484201000000000e10200000000161020000000000000000000000000000000048c52010000000000000000002108020100000000000000000000000000000000010110300000058c92010000000000003000000000000000000460d520100000000000000000036514201
  | 7, 10 => 0x100000000000000000000000000000000000e102000000000e1030000000000000000000004010200000000c410300000000121020000006841201000003248020100000018c120100000000000000000000000000000000010110300000000000010000000040103000000000000000000000000000000000016102000002100220100000620c52010000000002103000000004010300000000061020000000054103000003208420100000000c410300000000000000000001816201
  | 7, 11 => 0x3208420100000434142010000000000000000000291520100000000000020000000000000000002604120100000000000000000006901201000000188020100000210c920100000000000030000000040103000000640a2010000000012103000000481420100000000000030000036002201000000000000300000650022010000036055201000001640a201000000010110300000000000000000004841201000000501620100000404d520100000320842010000000000000000000000000300000000000000000010515201
  | 7, 12 => 0x210802010000000016103000004350c2010000003915201000004648020100000650022010000005884201000000000000200000001011030000040484201000000500a2010000000000000000004040a20100000000000000000000002102000000000000000000600d5201000000000000000000360412010000000000002000000000000000000000401030000016514201000000005410300000000000000000000006102000003210920100000210802010000000000002000000004010200000000000030000000000000
  | 7, 13 => 0x80a20100000000000000000026041201000001641420100000000000000000000000000000002604120100000260412010000000000002000000001610300000000000000000000012102000000000000000000000401020000000000000000000580220100000038142010000000000000000004040e2010000000040102000000000000200000324c0201000000000000000000610c92010000000040103000000500a20100000000541030000000054103000000000e102000000001610300000165142010000016480201
  | 7, 14 => 0x26041201000000000000200000164c020100000210802010000006514201000002108020100000604162010000000000003000000380220100000000000000000000000000000000000000000000000000000000000000000000000010110300000210142010000030416201000000000000000000000021030000000040103000000000000000000018c020100000000000000000026041201000000005410300000000000010000000000000000000000000200000000000000000000000000000000004010200000000c4103
  | 7, 15 => 0x1410300000001051030000060508201000000080a20100000000021020000000002102000000000000000000605082010000000000000000004040e2010000021094201000000181620100000000000000000000000003000000010110300000464c020100000260022010000000000000000000004010300000058802010000000000001000000000000200000000000020000001816201000000000000000000050c520100000000121020000000040102000004040a201000000000210300000354022010000000000003
  | 7, 16 => 0x3000003048420100000260412010000016414201000000491520100000600c92010000000040103000000080e20100000210c0201000003244120100000000000000000000000000000001640a20100000000021030000000006103000000000610200000000000000000000000000000000184020300000000000010000062101201000000000000000000651012010000005884201000000000000000000018c0201000000640e201000000000000000000000121020000021002201
  | 7, 17 => 0x2000006050c2010000003840203000004350c20100000260412010000000002103000002108020100000000061020000000000000000000640a201000000000000200000164c0201000004050d20100000000c0103000000188020100000058c0201000000000000000000028c9201000000004010300000018d52010000026041201000000000000000000048142010000040412201000000000e10200000000000000000065002201000000000000100000000000010000026041201000001640a2010000000040103
  | 7, 18 => 0x1011030000006901201000000004010200000000000000000000000000000000480220100000000000010000000040103000000000e10200000260412010000000000000000000180a201000004350c201000004648020100000000000020000000000000000000004010300000210802010000000000003000003240e20100000000000000000000002102000000000000000000000c01030000026041201000004040a20100000210802010000001880201000000000610300000464c020100000464412010000000000000
  | 7, 19 => 0x40103000000000000000000058c0201000000000000000000000000000000000000001000002108020100000000401020000026041201000001641420100000000401020000000000002000000690120100000000c010300000404c8201000000000000200000000401030000000000000000000180e20100000000000020000062101201000002604120100000001011030000000000000000004040e201000000000000200000000141030000036095201000000000e1030000021080201
  | 7, 20 => 0x6514201000000000000200000210c020100000000401020000000000000000002604120100000000000000000021080201000000000000200000620c520100000260412010000000000000000000000e1010000000016103000000001210200000430c02010000000000000000000000000000000404122010000060416201000000500a201000000000000000000018c0201000000000000300000000000020000000000003000000000000000000620d5201000000000000300000000000020000000000001
  | 7, 21 => 0x588020100000000000000000021094201000000588420100000000121020000000000000000000001210200000000000000000000000000000000000e1020000000000000000000000000000000000061030000043402201000000584120100000000c010300000464c02010000000000000000000588020100000000000020000021094201000003541620100000048022010000042109201000000000000000000404c5201000003651420100000000000000000000000001000000381420100000000000000000000000003
  | 7, 22 => 0x6310120100000621012010000000012102000006510120100000000000000000021080201000000004010200000048402030000005884201000000000e1030000000006103000003044120100000000401030000000000002000000580a201000000000000000000000000000000003884201000000640e201000000000000100000605082010000000000000000000080a201000000010110300000000000030000000016102000000000000000000000161020000000000000000000000000000000060122010000000000000
  | 7, 23 => 0x1210300000000000020000000000000000000000000100000260412010000000000000000000001610200000000c01030000060416201000000000000200000000401030000000000000000000000e10300000354802010000000000000000003040a201000000580e2010000000000000000000000e1010000005115201000000380220100000000000000000000040103000000000000300000210c0201000000000000000000048c920100000000000000000004802201000000000000300000000401020000000000000
  | 7, 24 => 0xc4103000000000210200000000000000000021080201000000001610300000464412010000002880201000000000000300000354842010000000000000000000190d201000000180a20100000620c520100000000000000000000000003000003040e2010000000000000000000640a20100000164c02010000000000000000000181220100000354d420100000058c020100000000541030000000101103000001640a2010000040412201000000004010200000000000000000000000000
  | 7, 25 => 0xe10200000000141030000000014103000000000e102000000690120100000000c010300000354c0201000000010510300000038062010000000000000000000001410300000620d520100000460d5201000003604120100000000000000000004814201000000181620100000028842010000000012102000000004010300000320c92010000000000000000002000e2010000000040102000000380620100000008c52010000021080201000000000610200000000000000000026041201000000180a20100000000c0103
  | 7, 26 => 0x651012010000042109201000002604120100000028c02010000021012201000000001210200000000000000000000000000000000000000000000000000000000000000000000000000000100000000000020000000000003000000004010200000000401030000000000000000000000000000000060122010000000040103000002100e20100000620d52010000000000002000002604120100000000000000000000000002000000000000000000000021030000000000000000000000000100000631152010000000000000
  | 7, 27 => 0x401020000000002102000000000000000000000000020000000000002000000584120100000000121030000026055201000000581220100000038c0201000000010110300000048022010000000000002000000000e101000000000000000000421092010000000000003000000000210200000000000020000000002102000000000000000000000161030000000000000000000000000000000000000000000000014103000000000000200000210c02010000000012103000000000000000000260062010000000000000
  | 7, 28 => 0x320842010000000000000000000000000000000028c020100000360022010000000000002000000004010200000000061020000003816201000000000000000000000c0103000000000000000000464802010000000000000000000004010200000000401030000000000000000000580a2010000030412201000000001610200000000000000000000000000000006211520100000000000030000006012201000000000000000000000121030000000016102000000590d201000000640e201000000580a201
  | 7, 29 => 0x38c0201000000000000000000620c52010000032016201000003604120100000000000000000000040103000000000e1020000004880201000003544120100000604162010000000006103000000000000000000018122010000000105103000000000000000000000000000000003816201000000000000000000000021020000000012102000001640a2010000040515201000006050c20100000000000020000000000001000002651420100000000161030000001816201000003241420100000000401030000032084201
  | 7, 30 => 0x320c920100000354c0201000001040a2010000021012201000000000000200000000000030000000000000000000010110300000028802010000000006103000000000000000000620c5201000003540a201000006311520100000000000000000000000000000000181420100000000121020000000000000000000004010300000000c0103000000000000200000018122010000000000002000000000000000000434802010000000000000000001640a20100000000c410300000000c01030000063101201
  | 7, 31 => 0x6504120100000000000000000036041201000000000000000000001051030000002884201000001040e20100000631152010000000040102000000000000000000058c5201000000000000000000320c920100000038802010000000000000000000000e103000003540e2010000000000000000000000610200000000000010000026041201000000640a20100000000c0103000000388020100000028802010000043484201000000001610200000028842010000026041201000002549420100000058402020000000000001
  | 7, 32 => 0x600c5201000000000610200000260062010000003884201000000000000000000001051030000000000000000000001610300000434c02010000000000000000000280e20100000000000010000000000002000000000000300000631152010000000000000000002108020100000048c020100000464142010000000000000000000000e102000000000e1020000000000002000000004010200000000000000000003880201000000001210300000000000010000000016103000000388420100000260412010000000000003
  | 7, 33 => 0x5841201000000000000000000018c02010000000000000000000000000200000000061030000000000003000000000e10200000200c5201000000640e20100000000541030000026055201000000581220100000009152010000000000000000000001610200000210142010000026006201000000000000000000000401020000000040102000000004010200000028c020100000000401030000000000002000000000000000000621152010000000000000000000004010300000000000000000063115201
  | 7, 34 => 0x12103000002651420100000000000020000000000000000000000000000000621152010000000000000000000000000000000000401020000000040103000000000e103000000000000200000048c02010000063501201000000640e20100000631012010000000012102000000004010200000000000000000000000001000000001410300000000161030000000000000000000501620100000000021020000000000001000000000000000000621152010000026055201000000581220100000610d520100000038c0201
  | 7, 35 => 0x12103000003541220100000320c92010000000000002000000001410300000000000000000002884201000000000000000000000000000000000000000000006050c2010000000000000000000000e1020000021109201000002651420100000000401030000000000002000000000000000000404c92010000000000000000000000000000000000000000000000000000000000000000000000611152010000000000000000000000e1010000046414201000000000000000000000000000000063101201
  | 7, 36 => 0x200000018142010000045115201000004040620100000048802010000000006103000006341620100000000000000000043441201000000640a20100000210122010000000040103000000000000000000000000000000000000002000006310120100000000401020000000000003000000000210200000000401020000000000002000004644120100000048412010000000016102000000000000000000655012010000000000002000000191520100000314c0201000000488020100000000000020000000000000
  | 7, 37 => 0x1210200000000161020000000012102
  | 8, 0 => 0x2103000000001410100000000121010000000000000000000000000200000000000000000000101103000000000000200000000000030000000006101000000000000200000000d41010000000000002000000000610100000000c5101000000000e102000000000000200000000000000000000000002000000000000300000000000000000000000003000000004110100000000000000000000080101000000001210100000000061010000000000003000000000000000000000121010000000006102000000000a101
  | 8, 1 => 0x10510100000000c01010000000016103000000000a1010000000002101000000010c101000000000000000000000c51010000000000003000000004110100000000401020000000000003000000000000000000000401020000000012101000000000000200000000000030000000000002000000000e1020000000000000000000000000300000000000000000000000000000000004110100000000161020000000000000000000000000200000000851010000000012103000000008410100000000141010000000000003
  | 8, 2 => 0x30000000014101000000000000000000000000020000000015101000000004010200000000401030000000016101000000001210100000000c110100000000000020000000000001000000000000200000001011030000000000000000000000e1010000000000002000000001610100000000161020000000101103000000000a10100000000c110100000000000000000000000000000000010910100000000c41030000000105101000000000e1010000000000003000000010c10100000000000000000000000003
  | 8, 3 => 0x200000000d41010000000000003000000000000200000000000010000000000003000000000000000000000c5101000000001410100000000c11010000000000001000000000000000000000121020000000014101000000000e102000000000e101000000000000000000000000000000000000003000000000000200000001011010000000000003000000001410100000000151010000000012102000000000610100000000000020000000006102000000000000300000000c01010000000000000
  | 8, 4 => 0x9510100000000121010000000014103000000008410100000000021030000000000002000000000000200000000161030000000000002000000008410100000000141010000000000002000000000a1010000000101101000000000000200000000000020000000101101000000000000000000000d51010000000000002000000000000200000000d4101000000008010100000000c01030000000000002000000008410100000000c510100000000000010000000041101000000001410100000000000020000000080101
  | 8, 5 => 0x210100000000000000000000105101000000000000300000000000030000000109101000000000000000000000000030000000109101000000000e102000000000000300000000000010000000000000000000009410100000000c01010000000000002000000001610100000000000000000000000002000000000000300000000000030000000000002000000000000100000000000000000000014101000000000e101000000004110100000000061020000000000000000000000000100000000021030000000101101
  | 8, 6 => 0x300000000000000000000002101000000011510100000000000000000000000002000000000000100000001011010000000000003000000008010100000000000000000000006102000000001210100000000c81010000000000002000000000e101000000001210200000000161010000000012101000000000000300000000061030000000000002000000010910100000000000000000000000002000000000e101000000004010300000000000030000000000001000000000000300000001141010000000000002
  | 8, 7 => 0x30000000000001000000000a101000000000610200000000c910100000000000010000000000002000000004110100000000d5101000000001210100000001011010000000002101000000000e1030000000000002000000005510100000000000030000000101101000000000000300000000000030000000000002000000000610100000000c010300000000000020000000101101000000008410100000000000020000000006103000000000000000000000000000000000101101000000000e1020000000002101
  | 8, 8 => 0x100000000c1101000000000210200000000c01010000000016103000000009510100000000061010000000000000000000010110300000000000020000000006101000000000e10100000000000010000000054103000000000e1020000000000002000000000000200000000c01010000000080101000000000a10100000001011010000000000000000000000000000000000000020000000012102000000000000200000000d4101000000009510100000000d51010000000000000000000000000200000000c0101
  | 8, 9 => 0x300000000000020000000002101000000000000000000000161010000000000003000000001410100000000000000000000114101000000000000000000000000000000000002101000000000e1010000000114101000000000000200000000c81010000000000000000000000000300000000000020000000000000000000000210100000001011010000000000000000000000000200000001011010000000000001000000000e1010000000006101000000001610300000000000020000000000003
  | 8, 10 => 0xe1030000000000002000000000000300000000000010000000002101000000000610100000001011010000000016103000000004110100000000801010000000094101000000001210300000000c910100000000c8101000000001510100000000000000000000006103000000000000100000000000030000000002101000000010d10100000000000010000000040103000000000000000000000c81010000000002101000000000000200000000000030000000040103000000004010200000001081010000000012102
  | 8, 11 => 0xc0103000000000e1010000000041101000000000000300000000551010000000000001000000000610100000000c0103000000000e10300000000000030000000000002000000000210100000000121010000000012102000000001210100000000161010000000000002000000000000300000000061010000000055101000000000000000000000000020000000000002000000000a101000000000000300000000161020000000002103000000008010100000000161010000000000000000000000e1010000000016101
  | 8, 12 => 0x401020000000101101000000008410100000000021020000000084101000000001610100000000000020000000000003000000000000000000000000020000000000002000000010110100000000c01010000000006101000000000000200000001051010000000080101000000008010100000000161010000000000000000000011410100000000000020000000006101000000008110100000000000030000000014101000000000000000000000000000000000000002000000001210100000000000020000000084101
  | 8, 13 => 0x20000000000000000000001610100000000c910100000001011010000000000003000000000000300000000161010000000108101000000000000100000000c01010000000055101000000001210300000000c010100000000000020000000000000000000000000000000000161010000000101101000000010d101000000000000000000001081010000000014101000000000000300000000000020000000000002000000008410100000000161010000000000003000000009410100000000000020000000000000
  | 8, 14 => 0x161030000000016102000000000210200000000000030000000041101000000000e1030000000000000000000000000000000000161010000000000000000000000000200000000801010000000000000000000010d1010000000000003000000000610300000000c510100000000c9101000000001410300000000121010000000006103000000008010100000000c9101000000000000000000000000010000000016101000000000000000000000000000000000000003000000000000200000000000030000000000000
  | 8, 15 => 0x20000000016101000000008410100000000811010000000014101000000000000000000001011010000000000002000000000000200000000851010000000000003000000000a10100000000801010000000000002000000000000200000000000030000000002101000000008410100000000000000000000000000000000000a10100000000000000000000016101000000000000000000000811010000000000001000000000000100000000801010000000000000000000000e10300000000841010000000080101
  | 8, 16 => 0xc0101000000000610200000000841010000000000001000000000a1010000000000001000000000a1010000000006101000000008010100000000c01010000000000000000000001610100000000941010000000041101000000000210100000000000020000000000000000000010810100000000c010100000000000020000000040103000000000000000000000411010000000084101000000004110100000000000020000000080101000000000e1010000000000001000000010c10100000000c01010000000012101
  | 8, 17 => 0xc0103000000000000200000000121030000000000000000000000000000000000000020000000000000000000001410300000000c01010000000000003000000000e10100000000000020000000000000000000000a101000000001210100000000000000000000101101000000000000300000000000020000000016102000000000e102000000000e101000000000e10100000000000000000000000002000000000000200000000c010100000000c9101000000000a101000000000000000000000941010000000000000
  | 8, 18 => 0xa101000000000210100000000000030000000040103000000001210100000000000020000000000003000000004110100000000000030000000000000000000010d1010000000000000000000000000200000000141010000000041101000000000610100000000000020000000000002000000010110300000000000000000000000003000000010d101000000000210200000000c010100000000000000000000000002000000009510100000000021010000000084101000000001210300000000000000000000000003
  | 8, 19 => 0xa1010000000006101000000000000200000000000000000000006102000000000a101000000010110100000000000000000000000002000000004110100000000851010000000000003000000000e1010000000000003000000000a1010000000041101000000000000200000000000020000000040102000000000000300000000000020000000012103000000000a1010000000085101000000000000200000000000010000000041101000000000000000000000d5101000000001610100000001151010000000000002
  | 8, 20 => 0x14101000000000000200000000000030000000041101000000000a10100000000000000000000016102000000000e101000000000a10100000000000020000000016101000000000000100000000121010000000000002000000000e1010000000000003000000000210200000000000010000000000003000000000000000000000121020000000041101000000000e101000000000000100000000161010000000012101000000000a1010000000012101000000000000200000000411010000000000003000000000e101
  | 8, 21 => 0xe1010000000000000000000000000000000000000030000000000003000000008410100000000000000000000101103000000000000000000000c8101000000010510100000000c810100000000c5101000000000e10300000000000030000000000002000000010c101000000000a101000000000e101000000000000300000000000020000000000000000000000000000000000811010000000105103000000008410100000000000000000000000002000000000610300000000021030000000041101
  | 8, 22 => 0xa10100000000000010000000012101000000001610200000000151010000000000002000000000000300000000401020000000115101000000000000100000001011010000000012101000000001210100000000000010000000000003000000001610100000000d51010000000006101000000000e1010000000000002000000000210100000000c1101000000000000200000000141030000000000002000000000000300000000021020000000000002000000000000300000001151010000000014103
  | 8, 23 => 0x109101000000000000300000000000000000000000000000000001210100000000000030000000115101000000000000300000000141010000000000000
  | 9, 0 => 0x3000000000000300000000000010000000000003000000000000100000000000010000000000002000000000000300000000000020000000000002000000000000100000000000020000000000001000000000000100000000000020000000000001000000000000300000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000002000000000000100000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 815 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 815 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 505 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 505 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900688091715242097492623360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100492__k11_aux

theorem PEqualNP.Outside.V_meta_100492__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688091715242097492623360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688091715242097492623360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100492__k11_aux.upper, PEqualNP.Outside.V_meta_100492__k11_aux.lower⟩
