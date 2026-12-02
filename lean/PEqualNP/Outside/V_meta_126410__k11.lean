import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126410__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xcacacacacacacacacacacacacacacacacacacacacacacacacacacacacacacaca
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x30303030c0c0c0c030303030c0c0c0c030303030c0c0c0c030303030c0c0c0c0
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xcfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0xfafafafa0a0a0a0afafafafa0a0a0a0afafafafa0a0a0a0afafafafa0a0a0a0a
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f00f0f0000fffff0f00f0f0000fffff0f00f0f0000fffff0f00f0f0000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xcfcfcacacfcfcacacfcfcacacfcfcacacfcfcacacfcfcacacfcfcacacfcfcaca
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3a3a3a3acacacaca3a3a3a3acacacaca3a3a3a3acacacaca3a3a3a3acacacaca
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x3333aaaaffffaaaa3333aaaaffffaaaa3333aaaaffffaaaa3333aaaaffffaaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x33333030cfcfc0c033333030cfcfc0c033333030cfcfc0c033333030cfcfc0c0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffffafa0f0f0a0afffffafa0f0f0a0afffffafa0f0f0a0afffffafa0f0f0a0a
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x33333a3acfcfcaca33333a3acfcfcaca33333a3acfcfcaca33333a3acfcfcaca
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x33333a3affcffaca33333a3affcffaca33333a3affcffaca33333a3affcffaca
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (2, 6), (4, 6), (5, 7)]
def r1sG : List Nat := [0, 5, 2, 2, 4, 5]
def r2sG : List Nat := [1, 1, 3, 6, 6, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116927233]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32322
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f27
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (4, 36), (38, 6), (32, 36), (38, 36)]
def r1sG : List Nat := [2, 4, 4, 38, 32, 38]
def r2sG : List Nat := [6, 6, 36, 6, 36, 36]
def mpG : Nat := 0x3f
def pool6G : List Nat := [41945288541702]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x77f6a84d
  | 3, 0 => 0x834a950169ecf1221eb140cb0aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44000000468000000285500000000880000008814000000168000000004000000040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0x971cace9671a3
  | 4, 0, 0 => 0x12b3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x16bb8a51a28
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34ff42c0d0b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_38 == dom_38) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

def isoMv_22 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_22 : Lower dom_22 roots_22 goal_22 4 :=
  lower_iso isoMv_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_37 : Lower dom_37 roots_37 goal_37 4 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_52 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_22

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (2, 3), (2, 6), (4, 6), (4, 36), (5, 7), (5, 37), (38, 6), (39, 7), (32, 33), (32, 36), (34, 35), (39, 35), (38, 36), (39, 37)]
def r1sG : List Nat := [0, 5, 2, 2, 4, 4, 5, 5, 38, 39, 32, 32, 34, 39, 38, 39]
def r2sG : List Nat := [1, 1, 3, 6, 6, 36, 7, 37, 6, 7, 33, 36, 35, 35, 36, 37]
def mpG : Nat := 0xffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 13
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe08831c1cd4b4082c7fb9dde87ebf7b47ea6ce1f6fa607716ec2c0b36829b511598d483a497dcd0945a9bd322f2ca42423a60008
  | 5, 0 => 0xb6f5a4a5a58940fea0788b9792bf07eb708f56693e9727f5059a1708
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa0f0000000ffa000000fac0000000c0ff00000000f0000000f0cc000000cc0500000005
  | 0, 1 => 0xff000000ccff000000f0ff0000000f3000000030330000003300000000fffa00000000f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x35164247a4d1764d2174176a4327c427ba4521a45921428474347643524432104
  | 5, 0, 0 => 0x31764f32175035214321765e321750217a4032474
  | 6, 0, 0 => 0x32174
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa2c21c0de3f2e300ff00e3f2f30c1c0d
  | 0, 1 => 0xff0cfff2ff0d00f20cf300ffe300e300
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6c73407ffff0358fca0cbf8335c0000
  | 0, 1 => 0xfffcfff8fca7c8a0cca3035ffca0c8a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 11
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdb6b3943ce294fa0bb4da4f576e5fe7b6d592d15630cbc9345b1378a2a0faba61e5b4ca917d382da0e38f5ca
  | 5, 0 => 0xa7717904a25e47989b5b93198fe2317a8ac538fc76e5fe7b385d57c42b6625b42b3eec7d195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1008020000008000086100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x29a61688
  | 5, 0 => 0x15b6d355
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (50, 18), (51, 19), (32, 33), (32, 48), (34, 35), (51, 35), (50, 48), (51, 49)]
def r1sG : List Nat := [0, 0, 2, 2, 50, 51, 32, 32, 34, 51, 50, 51]
def r2sG : List Nat := [1, 16, 3, 18, 18, 19, 33, 48, 35, 35, 48, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6b7e47b
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000c000c000c000cf0000000f0000c000c00000000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30f30a20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc033ccba300b65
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 16), (2, 6), (2, 18), (4, 6), (4, 36), (38, 6), (20, 16), (50, 18), (20, 22), (20, 52), (54, 22), (32, 36), (32, 48), (38, 36), (50, 48), (54, 52)]
def r1sG : List Nat := [0, 2, 2, 4, 4, 38, 20, 50, 20, 20, 54, 32, 32, 38, 50, 54]
def r2sG : List Nat := [16, 6, 18, 6, 36, 6, 16, 18, 22, 52, 22, 36, 48, 36, 48, 52]
def mpG : Nat := 0xffff
def pool6G : List Nat := [59606463156240]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 5
  | 4 => 79
  | 5 => 83
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdce8c9eccaad3f2a63cc214855a7f5eb41c6dd39
  | 4, 0 => 0xbd9da288b94d8d1ab0e43e62afedd246ac8b541ba8d373e19d9938db9c1698479b6c1ee199920af0954bf7b6946c8aad9299fcb2827762597d22532a77e13906770a50737506cb0d6a201a2069bf3f36640ad9cb6096f5ee5efa6fd65bcb781f59e1b2aa576805b453da762453a849d452e41aa450614b094ee2eceb4bd5b33245dae2373b99f94639e08ade38e465f637555377367f39b5360628d7348b7baf2f5af2852ecbb2752ea021f42e9fe2ee2dc9c92c2cd6652e2bd60b2627998b6726289c4b2104b99d1d5136ce1bfbb5bd14d862fe1081870f0e91e8f80d4161b50bd1a1790a99d51e08956aa6084b254b08167ef803bfc0b203a59d68039c3d18
  | 4, 1 => 0xfe07cb55f95a4119f5df27caf5222b96e49cdec8e40570c9e3743517e32fea89d9fa68d7c81a1b48c7cfd5edc6531311c5da0233c4aa8a3ac189ecc5
  | 5, 0 => 0xaed3c544ac8b541ba7eb4f85994175319324f5cf908c04a8902114218f84cacf8dde9a0e8b885d9a872f735383d179e58063f1847fd12ad77d22532a7b9f147f795d36d975bd0bd96fd1b21e6bc35b825d3dccc25c4644fc59e1b2aa59976d4f5696295b5658d5fa55d250fe5010b54a4e3029dd49dcce82438acd133fcfae593e52eb7d3d26b23437555377347141ab32cdf01f2d6c62812d33b6432c85cf6f2afc7a62272d286a2643a15e23136a681ff69354160a31fb15e9732b14a6f547143ef9bb142de4690f5eb5e60ee9ea8c0db4da7f0d6569740c7020e70bf184be0b24ce3b0b0e14bd0a99d51e0a43b597088c030703e5f12b0388360600870b35
  | 5, 1 => 0xff2f4bbffd26226ef5222b96f47dc10deeba8febe9d77d1de5a20d86e4ad6fc2e228e26bda7c92edc9ae4817c901eabec6531311c28df6c0bd9da288bcc411c4b6aed16fb6987444b48f4af3
  | 6, 0 => 0xff2f4bbff5222b96d19745bb9f2d00d686e9c2f885bd89af5d3dccc23e52eb7d165a03e51198c2390ee9ea8c0b24ce3b0784a33b
  | 7, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008904010401040106a802a80000000550050005500502200220020002154000001540002800280028002844004400110011
  | 0, 1 => 0xaa0000000a00001400140014001400000002a002a55005500500050aa00a000000001540154000000162002280220022d5005500010001
  | 0, 2 => 0x20002000a000b10010001100100280000002800000000500000005220022002200220001540000015400000002a802ad5005400000000
  | 0, 3 => 0xaa00aa00aa00a154015401100112200220000000000000500000055a000a000a00001400140000000000000000028002d5004000550040
  | 0, 4 => 0x22002354011001540002a8008002a800800000000550050a800a800a800a800000001400142200220020002054005400500050
  | 0, 5 => 0x22000000ab50015000000002a802a802a002a550055000500050200020002000300010001000102a80280028002855005400550050
  | 0, 6 => 0xa000a000a0008154014001540102a8000002a8028500050004000408a008a008a008a10001000100012280228002800291001500110015
  | 0, 7 => 0x220000002354015401540002a8028002a800050004000500040aa008800aa008814001400000002a002a0022002211001100000000
  | 0, 8 => 0x154015001540152a802a802a802255000500550005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x280893101039850418c284066080803
  | 4, 0, 0 => 0x181439440a10d87410080874046839940a6038e40a0839740a044944160809640e38a914181420740a049944024c9114201008740a3c38e4040438d418105874
  | 4, 0, 1 => 0x82d18740a0808940a10b0e4081c8a24082c08741810d0741808d214081c71140a8039243e2c087430043914160809341808d1343c04e924044c71140a0439c4
  | 4, 0, 2 => 0x5a14207408049914581420740404d2140a103ab40a8d512408a458740aa100740a0439440404ea740a9838e40804b114160439443c08e8e40a94087408043a44
  | 4, 0, 3 => 0x4049914181421340a103a240a100b040a1038e414100874021ca9140a11007404b838e43c1009d40a043af404043a44181039140a08b0e4041c71145c043924
  | 4, 0, 4 => 0xaa008740a09b8740ad808740a0838e408b808746a0439140405a1d40a099b240a0988740a1c71440e3891140804391404050914082c096418142214
  | 5, 0, 0 => 0x141012c8302820285428202f03a80040439140a091871ca15d820e39428202d03a8c0a0809353c141010ea141071ce9400c0a103a05082c08750a09c810ea1410126e14282021d128416080875
  | 5, 0, 1 => 0x142010e814201341d400416043a050404d1350a043aa24af81010e4540025c043a05021c911558141071caec1010e4540057a043a05040439450a0918154a14202461d4005048d520c0a100875
  | 5, 0, 2 => 0x3c141071ca142020e39429804043a8c0a09187518141010ea140873a494005021ca200021c91140a11d810ea1410754394f05021c9285041c71150a0918126a140871c494282021dfa800a1c7124
  | 5, 0, 3 => 0xa981010ea002840e390605021c9285080439153c0808722a141012645608504043a84040439150a0438e2aa08087228941010e388a800a1c71540a080874ea141073a3940020e388a0580080875
  | 5, 0, 4 => 0x7c15d810ea14120021d42c0041c72800a98087400141200e800f0202750284021ca2ad0a0808750a100873aa002010e450f0508043a800404991458141010ea141010ead4284021c728584100875
  | 5, 0, 5 => 0x141010e3942c204043a800a0838e4
  | 6, 0, 0 => 0x5040438e500141071c8002810e4902bb04043a800a0808740a0809a0ea30282021d400508043a05040439350a080873aa001010e450f0504043a8508080875
  | 7, 0, 0 => 0xa080874
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe4a6bc21fca0e7f81b58c7c0a778e7f9
  | 0, 1 => 0xc4805887035efff8e4a0fca7fca7fca1
  | 0, 2 => 0x1807e4a0408018071b59383f035fe4a0
  | 0, 3 => 0xfff8fca6e4a0181fa760a4200007e7e0
  | 0, 4 => 0x359e7e0c7d80358e7fe0358e4a0e7f8
  | 0, 5 => 0x181fe4a0fffefca71801a420e7f8e7f8
  | 0, 6 => 0xa760e7e0c7d8a420fca74086fca71b5f
  | 0, 7 => 0x1819ffe0e7e0a760e7e65880e4a61800
  | 0, 8 => 0xe7feffe6dfc7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ae556bfa10fffffa10d7c5af3a0041
  | 0, 1 => 0xd2c550c505aeff3afa10fa1005aefa51
  | 0, 2 => 0x50c505ae50c50000fa51283a05effa10
  | 0, 3 => 0xffffffbe0000002aaf10aa1000c5d7ef
  | 0, 4 => 0x41d7c5ffd505efafbe052a052aaf3a
  | 0, 5 => 0x283aaa10ffbefad55041052aff3affff
  | 0, 6 => 0xaf3affffd7efaf3a55ef008450c5fa51
  | 0, 7 => 0x2810ffd5ffd5872ad7ef5000afbefa10
  | 0, 8 => 0xffffffffd7c5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 67 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 67 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 67 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 67 then wireAt i else 0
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
  | 4 => 60
  | 5 => 63
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe5a20d86e4ad6fc2e228e26bddc28687d19745bbc561fcbcba8c9d28b5258920b0703d75a79147519efdd5fb96a87e7f958758148ff90e0e8c26d1618af7630d86e9c2f883d179e57321b08b702cd7476dcca15c6da2351a6cad97566c5114b863507fdb5f5e2bfa5eec7c7e5bc62fec59976d4f5553b25c50ad56734fdb270f4c5f695f40e12cf94031fed93fec8f353fcfae593e52eb7d3a49b3d8344550e82e1b31ce2d33b643287015e12643a15e25183afe22c4887b1f4609581e6fef961b29d4f415e9732b15991147143ef9bb1092d4590fef25e30ee9ea8c0e068670080fa6ee07444f94015b40f5004142a5
  | 5, 0 => 0xf35eb037efd999f1e9da8399e8bd5dcbe5cc79c8decac905dc5d5b3cd19745bbcd06132bc0709900b517448baefe3186a6a8da0aa1238e699f5e47599f2d00d69ac8fd799998e9cd8ac36e1586e9c2f885bd89af81c590777dbd7afa7cbbb44979308a1774daabf770510cc76f5c6f03686cb62962e79b9056c76fde5532392f52da8d12523225fe520473504f86f96c4e11ff554d0331a34a99b4c23d7e26d03c4f5062397726113870716c35d857ad30ae52382c7132f6287015e1275e6eed22c9250d21c0a570208b17851e1e5e19165a03e5159911471198c2390dbdb1430d96aff70a7aafd80901661707d6a4c40784a33b06938ce600221863
  | 6, 0 => 0x9f5e47599ac8fd793870716c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42012040000010a1008020000004000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x951b5504a88ab52b4b4a3440
  | 4, 1 => 0xb6930598820a21d891a9d
  | 5, 0 => 0x48a7c5479a6990d34d428a4a
  | 5, 1 => 0x492492622092512ada8daa9
  | 6, 0 => 0x49
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 79 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 79 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 83 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 83 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 8 := S_54.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (5, 1), (2, 3), (2, 6), (2, 18), (4, 6), (4, 36), (5, 7), (5, 37), (38, 6), (39, 7), (20, 16), (21, 17), (50, 18), (51, 19), (20, 22), (20, 52), (21, 23), (21, 53), (54, 22), (55, 23), (32, 33), (32, 36), (32, 48), (34, 35), (39, 35), (51, 35), (38, 36), (39, 37), (50, 48), (51, 49), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 0, 5, 2, 2, 2, 4, 4, 5, 5, 38, 39, 20, 21, 50, 51, 20, 20, 21, 21, 54, 55, 32, 32, 32, 34, 39, 51, 38, 39, 50, 51, 54, 55]
def r2sG : List Nat := [1, 16, 1, 3, 6, 18, 6, 36, 7, 37, 6, 7, 16, 17, 18, 19, 22, 52, 23, 53, 22, 23, 33, 36, 48, 35, 35, 35, 36, 37, 48, 49, 52, 53]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 185
  | 5 => 815
  | 6 => 780
  | 7 => 173
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9aa02d03
  | 3, 0 => 0xdc4f813acd124ea3bbda5ada98946e618c0d75f3766b1d2e739f4cc9714f2552677402f66021ca17363d5bdb2f2c86d81f8475461e16573b17ae411c
  | 4, 0 => 0x3dfae2cf3d8420443c28526f3bc37a583b32f5bd3ae8a16339e4fada381cd0fe37e4582136d30d9035cca987347f2afe3408c56b33be29943330720432fe9b19327ceb2e312267822fdf075d2e712da42d82e1432d6314682c52d8242bf6d61d2bc2b2902ba96f2a28cec0622890623f285b78e327f0fd4526091f5825c3fcee245ce4e723165abe229f88cb223f3ae821fa7a9e21b9a9ed1fb18a681e3e41341dea7c861d241b0f1c3a942f1a667c5b1a44ddc41988226f16658c3e160d92b015dbde9b154b87dd12e6139212b12a3611cc37910ef0c0150e98c6870d32d657090c03270861b621073f80f706ecb0490425b4d6034883e3006f923c0032dd42
  | 4, 1 => 0x76e97aaf75fb69fe745e03e9734b09a473350ecf72a7e91171965fe6711a260e6f9e9b026f3189ea6eea385c6e9f44b46cfa74c66ce937c06ce041216bf86e0b6bc042a6695cf8f96939ffce680b1a1f67756c33672fc6e766386d4965109fa76483a1e2619ef4ef61348688610ba91360ff9d2c5f5392815e53cd905d6dab915d168d525c9730305b65c0115af094c55ae2da0f58618fe8571698f7564379e456012c4f5522640753deff4b526158f751d0d45c51a7008250ecc3bf502c583a500116ef4fc832a44f2123a14eceadbb4e1682844d61b50c4d5d131a4bc9fa844bb068a54b7639754b3811934a5c08334867d5f6482e460347b5eef14321b6bc
  | 4, 2 => 0xffc7ad9ff852e176ef703036ed2edbc9ebce9be4eb03fe06e78c82d8e1713f80e1708a23df09a927d047dc0bc7189afdc44e52d8c40f86b3c40de747bcac5225bb77c61abb3a9754b807ab10b37d0270b3658267b0db16e6a75f8ed3a4893006a47428249ff579e59fb858e19880adbc987b91ff96ec2916940f420993dc990c92101ca690fb395290657a2990571699900eceaa8f27d43e8db1b4718d76774c8aa1260a89f52442889a02818840846183733b5f8314aed38057df0f7ce70fc07cbd614c7cbcd1d67c1d30307bfe6f367bb1875e7a26e7317a1cb53a775f1537775c9f0c
  | 5, 0 => 0x814898b0809149507e081ca07cb798707876c6a07853493074ec9bc072e88cf071094b80705736406eb3fbf06d44181068dc5eb0681391206812a57062db5f10625d4a20614ac3306131cff060602f605ed5731059f97b8057aa8f20576426d0565584e0547b3e3049bb60704536da40435ed03041bb95e041afecb03c33a8903c1e6cd03bc4a19037784b70371b5c6034f669803428e77033c95f703226252030c601902ffca3102f9e8ee02f233e102e7b23d02e2cea002d8003c02c475fc0279771b020a5ace0207ae4701dafe2f01b6843201b5126c018b8c250179557401113855010eda8b00c9519c00945ec00048945b002786080011890e0010686a
  | 5, 1 => 0x13758fe1134c31f012eb2da612e766ec12de38c3129b5c1a127de8261264913a125b26c9121ef5b41210c4b31202372211da974f11a16a38119d8fae117cd0dd1171471f113c3c0a1067f4cf10477eb91024eac70efdbb4b0ef135550ed98c680e490daa0dc5ee400db8c6d10da460480d8fc8fa0d7f623c0d59fe320d4d972e0d2b17680d275dc70d0d7b0d0cda24770cabca380c9ea3ed0c99dc120c685c820c3373260c2bace90c1980120c00170f0bdabe900bc6b37d0b63b4a70b5049d70ab8a9e50a9de7db0a9544a50a6eb51709fa6fb709e71f5c09bfa8e2099264cf098c9a7e091a0dbd08f96f7a08f4f41a08e526ef08ba5ef608b155a9089e4417
  | 5, 2 => 0x1d92d6f71d5c6d8c1ce01ab81cd8a6eb1c9733551c40406a1c3f796a1c3a36af1bf527631b947d1b1b599cbf1a89971a1a7bf6371a7b8df81a5ff9cf1a5c33151a0fe90a1a06e1d119cff2f219ce957e19c62962199fe83c19976b63198590dc198190fb1968ad191916366118a23fd818270b7d17f5d26017dea34d17dcc0f817d7fe2317bf4ef517bcacbf179dbc3b177d7b4e175d8453174b274a1743e90217359ba317323d5f16af67ad16640132165bfaa51649c7b51587127d157e65f01563183e155235d11550f3f9153aba6915323a4a152d92fa14e0e5bf14cfea2914c2635714b2b156149fe3911470f67a1445b6d913b183e113a70fd5138fc386
  | 5, 3 => 0x29012617284769862845d6af2832dc4d282266a22813347827dc03c5277d24ab27700aa2276fe81d2713b5ed270e448e26da830226c6ed4926aa9b4326a1e5eb26a12bd726978d16268d7c5c25d0733925b20abd25861123257d21612511bba02507e8952506da92246bed8e24496dc82443fc69243344c923ff28e523f61f5223f3efd323ea67bc23e95b4c23d116b623cf3cdb23cbf7ef23c8281c23c36f7123af02d82380a58d23509a0c22ff947d22d151c522873bb42242a5e92235d82521f05a2121e8ae2a214361a720f6ae70202a791d2026b5b120109f011f81217c1ea709881ea0ed131e6de5451e692ba41e1fd0bd1dcc676e1db45e9d1daea664
  | 5, 4 => 0x3738b1b537256d46371f6e2c370767543646fe0b3618094835dba9d835d68f0e35939007351a2970342f2d913408c56b33f967f633588d0f331161b332e63fb832e035fd32df361b32d15f8a32c947e232b72be532b2d37b32241a2a321ed0c731e36bc0317b68393166bbf531467b0830ec33ba30a11969308f86b230750eac303dc6db2ffcb79a2fd9d4252faa1e012e8310b72e7dfc0a2e722fce2e6841c52e1b59ed2d6758d12d4614182cd9badf2ccdbc532caf18462c40bd8c2bf2f0682be22ec32bde38152bb8c8922b7ef0c62b6a69f22ab5f17e2aac50f92a5f56af2a55b96129ea108f29b7721229912cf4296c2e10294880cc29472ade293df430
  | 5, 5 => 0x42947ead427a4b08425dca20424fbfc6423899d242106940420e8b2e420268ae41b41df341a16c224197f3d0414d8ddc414a2f984146d033413ae581409ab465407bf36b403be315402f0b933fed2a2c3fbeb5c23fb035a23fa15fb43f9f04b63f771ec73f322ffd3f220d953eed6c853ee548253edf79453e74b4bf3e3147093e013b013dfc5dad3dc3b4bb3da981163d3929db3cff59253c8bfee13c68258e3c67e7d83c1b00003bbc27b23b8478443b7bb0883b66fee43b09cc2d3ad960f23a6ef55539efb56b39be81be3988be3639828b6c397621993953d4da3920e7323909278e38fb16ea38c2342e38b5341c387bdcf1386efe5237af6ec53739f0a0
  | 5, 6 => 0x52dad4d652a5627c5240325851c32502518d3d6f5187da56513687225123360b5109026650ebe90f50e6bfb350be301050a6028750074c0850035af04ff66c3e4fc0cf8a4f7375e54f510d674f40a3314f1f2e084f1230814eb190c84eac0da04eaaa2af4e014d854debb2fe4dccfecc4d6d7f404d3d03e34cba9fb14cb78a174bc4de854ae440b04a9e0d134a1d382949d2964949810a504931365e49285ec049122bea4899b96248256728480b338347e459a747cf196147cd79f547b5eef1475f816046df552046bba6da465832a346488390453857c845367a2845322fc844c3562e43e687b743b96e6243998334434e256f431cfe6d42f07cb142a86c00
  | 5, 7 => 0x6579503064fbcca7648e23e263434d7a6311383c62ff9ab562da2667610e834e60ff9d2c60c4b03c60434d6f5ff315715f56bdeb5f3f30c15eea2d685eb5a1365e103a325df6068d5dc551065d8aac905d6eb23a5d64bcc35cfe31f15cf916345cb136db5bca1e985b335e705b30b0095aec699a5a922f8659e5e49d597c208058d6aae358ba063a58ae47df58a6ef81588cc63e583ec23758260c185760dd5a574aeac8573ce4f3570039ba56dd321256d85e07565084dd563769095613ede7556e0c7e5524229e5511e98d54f4eabe54ecd91954e2fe5e54d49ace5463716c5454fc225452227b53dc80c953997986537370e4535282645321814d530b42ca
  | 5, 8 => 0x76e97aaf7675144b7673d330765af7b876556dba7580dc00749f83af7477a9aa7445fbdc73c55834739c1090734e8d34734050f9732a6c8f7316c589728a58b37259143a7239191371e70b9a71e56c2e71a35b28711434ed70c4de8270770f656f9e9b026f94a9406f9371ee6f504a016f3a288f6eea519f6ee5f0776ec1ba2c6ea165596e740bec6d9cde386d26df476d11a6dd6cf7e3336cd12fb36c508c0b6bed758d6bdd13086bb7cb056b9b05b76b7c59ea6b5f6e196b43d9e46b32a09f6b31a14c6a8413546a568ee669bf6bf869121c3b6874695567c34aee671b12536714c29e67011d1666cb8a14667a195466536e1e65e049c165b767d565b33ecb
  | 5, 9 => 0x8f7875a68f6a9e088f547d3f8f4a8a568f036d328ecb47518e61eadf8dedd92d8d1ba5128c41e8c58bcdc9808bbaadf78b95e1148b5ef7548aac42f789dcb5dc89c84b2e899371398903815b88f065d28825800f86c929148664a3ee86425844863ce105854b50a984338d048363d89d82a7ef2a829dd6c3827ea5ec823d690f81832aa08181367280b1a1d080964de0805d4a977ff54a4f7ff005177fb81b897ec629207e5e46d87dbb07e47d4e12747ce5968a7c50a40d7c2a7c9f7c1274247bb56d1d7ba52ea47b3323017b26855a7b03db487ac89ce67a0e5e77797442f7793435bf78d191dd78c98301783bfce477fe689177e3069c779f3128775c9f0c
  | 5, 10 => 0xab350b17aa753cd0aa55d5baa9e87a32a9dd2d02a98f87bba9565211a8fe5883a8f3afeca8363c48a8177b4ea7fbcc93a6fd88c3a688f468a55e92fda53e7793a4e0a2efa4a8d979a26969ada2165acaa15e0555a143d1b0a1232bec9f391a7f9e7c805a9e58e3c79c3f1a289b4c2a5a9a7abdfe99ddcd91990243d898db47ae98b9e80598b3b7b1986df11798455238979b270797423ab7972ff9b89707ad0696df6a31968a4b1f95b1500d9549938594c560409490713b94725489946f119293d75e31935e95e9934848559323a3159305f1d592b87372926901689251796191e4479f91667b8590f924ee90c65058906a5baf902fd1899025a0aa8f80aa2c
  | 5, 11 => 0xca7341bec9f4778fc81c62abc7a8f999c7815827c6b647b5c5c3e0dfc4c57b36c431a5c0c3f1e297c3ee55adc143b2f2c12438b5c0c2b1a8c0930057c049cfc2c0199d39c0150083c010910dbf8baa0ebf6a4b8bbd52a083bd3b954ebd341e41bcd065abbcc81351bcade5e5bbfef94fbade4291baaab249b9fdcb2cb9a95386b934b12ab907ca10b8bee2eeb8a4d110b863a582b7f16250b73db255b5bf5218b59cd568b5471afab4be485ab499d59ab37ccc38b3470102b33dacd2b29265d8b20d2ab6b14273f1b0e1a8bbb07c9627b0791a80b05a4a7daf7fe18aaf6901d8af3c297aae729004ae176096ade7d7edad478746ac3d5d91abc5cfa6ab9fe3cb
  | 5, 12 => 0xff98f073f6e3b79df32c702eef703036ece6d88cebb7a405eb5ba52be96b23f3e8513bd1e7f8d27ae7ea44e9e574a747e3adfc07e2bcc349e22366a6e0b81864e085f5a2dfa7b6a9df5f0d33de8651dedd6a15bedcea25ecdaecedc5d9ab4850d980f411d9759da1d8feae6fd8eb9fc9d85376aad60f93cfd5bb4fb8d567c9f0d46dc7f3d3164abcd2864f8fd139ca7ed0c064cbd0b08c94d0a63126d05cea84cf912ed4ce23bb90cd33e2cecd16faa3cd029d2ecb8fbc8aca8caa1e
  | 6, 0 => 0xc405dca0c3373260b735fcc0b6b61cb0b1cef2f0ac580d50a79a3b80a3763c30a19210c09819c36097ce5e009675a0f08f96f7a08d73c280896ffd2087ccc2d086023b80845f013082725e607f3302b073894f40736c1af0725f0350719d3fa070e032506f11f6206b61e0706a70c21065d697105f3c7b205dc2cc705d259ab0566b63f055d88d20536c5c3051c921e04fb3e22048c65b50469dff10434ff6a03dc2cea033abe29031a7d3c02cefd8702cc6fa502c32cb202b4c9e202b28bc702a540ee028624a5028215af0271663d0267e20a025a554802573b9a022bf62d01d9e3ed01992b3701922b2c01484fbd00b259bd007ce7630074a252003de217
  | 6, 1 => 0x17d0b01d17bf4ef517b6ed4b1796f0df1758590b17062cab16eecb7616e4cd0216b9fd7f16a5b978164d2d71164bee3c1628941615f3cbc215f2d63e15a7410a1598b4fd1587127d155adeb5152e2ee2150b1e2214ec4785149b22171473f073143063f313de89a113bddbfe139d012013403cda132a30b612feca2312a3f503129b5c1a1247691e124367c71226197d114f0cab113c3c0a1122086510f1d9f410da4c6510d7a64f1085cab81056e1ad0fd06be30f93b32e0f9160820f73058b0ed722130ea632f00e89c5a80e5085a70e0f4c9b0de625890dc7bc530d77d8f00d4b32d80d4022130d21fe670d04481a0d04092e0ce1d6450ccb26cc0c8ccfdc
  | 6, 2 => 0x28a021cd28923e7628875f4128780ad128178a2a2781370e276e0ec927565e5f2731c504271e94e926a1e5eb265e740726518b982626b19025b93abb259f0716257d2161254e1c1725414a4d25309ede24eed28524e8c8ca24d278ea249a29d424496dc8242d345e241656ea23d3c0c523b50c9323509a0c22526ec0222b723c220830c5215430a3213e69f82083d69c200db0151fddea591faf63de1f4807fa1f3b02421edf1e2d1df0ddb11dd0f9471dbbd2b51da12a871d793f5c1d489eaa1d47d0431cf4bd0f1cf088851ca195991c9af5981c7fea4b1c293e871c2456131bd05d101b286ba91b09b8e41b058f221ace091219bd531818aed0a4186dfff3
  | 6, 3 => 0x331161b332cc3f333251e721324454113222fe1631e53e5b314eb3e8311e4d423103416d30efdd1b30b8edaa30755baa3050c02e30354f3a3014edf63004f07a2fc3c6682fa8a09a2f7d24542f5fb3772f250e2f2f234fc42f0c3aa02f0197892ecb2a882eb53a842ea6912d2e7c46b32e5178662e3cf02d2e1176732df637aa2df2fc7d2db2fefc2daac6872d9a67e82d8b2f7f2d6b83d12d326f752d2776ff2cf32cbf2ce1cfa52cce93642cc5f47d2cb762772c6a41592c2974822c1f76d02bcc0d812bb11d702b9a21522b5eb6ea2b11cf122b0037c52af571b62ac1642d2a6928cc2a5dcdf62a4887162a01bc9729d030042995caff29334d4828a9b816
  | 6, 4 => 0x4384ebff436c720341f90e0941dd264441d46af74157d56e413da1c9409f2c20408ff859406e0ea3406b2f2b40651faa4040864f3f8577a13f5ae55d3f46211b3f219b903ee8828b3ebef96b3ebea46d3e74b4bf3e4d612e3e41e0963e03ac033dfc5dad3d7cca673d4222ef3c67e7d83c2338303c1b00003be5f5b03baa3d7d3b7d85803b7425473b707c193b66fee43b57c0323ad960f23abcd93a3a9dbcf13a6ed3e63a40bbd83a13723839d8079f398b1a15390ad33038f9460338e4110438c950db38b97a2d37fe17c236fd3f8036ca940036a9dfcc362b53b835dba9d835c3a9ab3464adce34122d75340ce84833d865e533935ee33385ed6e336e2637
  | 6, 5 => 0x56e6859d567e5ba75677315d5662b50b565c335b5615194155e3ffba559fdf51555bc3f355557d3b54e7dfe45460794f53e8223d53c80e8b5380f167533c15865336203b52ec5b3752c66f5c5276f45e51992947510aa6c850ebe90f50766640504f65d95024e4144f6a970a4f6925014f577b814eea6b234ed1e0ae4e9be9574d851db44cf7cfea4c991b384c3c2eda4bbfa2bb4bbf9fbf4ae47f664ae228234ade4da94a9355514a6ca3b549ed41f249841e574909e1bc488490e6486a5d4147d9ebd347d3c4ee47b55278478d20a046d0b26345a2abe1454b2b09453857c8451f143f44dacecc44b6ef1844a985df44312ecd43bfdb5243b96e62438ae283
  | 6, 6 => 0x6851e27767aa289f6794bca0677b279f67302e5566ebaf62663b2a696623b777660c3f4265c22fb665ab606565986bd46560836d64c311d964366dde63ebb2b063df79de62ec7f2c62e219bc6281f4a7617f10f7616a929a612482d9611531b960c1506260b7cda66078dc08605c4e0160023c835f20c60d5f17ede15eeb8f225ee665c65e5490345e178b885e0ce1a25dc8ad375dbdb6de5d796c975cc82fad5cb136db5c9d305f5beb59115b99783d5b5ab9455b363f7b5b0feca25aee41195a2346d659ecaa6a59cfdd875974cf795878d24c5806309d57eb326957dc1a1e57a321b85783760a575f278c575edcaf572f615357226b93570b1ef8570672f6
  | 6, 7 => 0x774512e47709756976aa9c30768c1dee76897b21760c96fc75d794f475bff82675312fac750ad1a074f69eb57461500274519b5d73c1d5c9738bbd93738b2595733c27ce7332a56f72dbea2872c6e1ae72b9acc8728c8dae726967f272655c22722b825b71f8df7d71cd77a771bd6a167188bc05716771bf71657eef7142ca406ffcde0f6fd83afd6f7eb70a6ec178186eaa892b6e7e90fd6e77e1796e59f2806de4b9b46dd1609b6d84643c6c8bd3f76c5ceaec6c00ca096c002db36bf772076bd185706b85be836b186e286ad684bd6a8600dc6a60005969e78ed169c9c4ab696aceea695e272469398dc96930561c68dd30f868691f816868587a685237de
  | 6, 8 => 0x8780bd4d872e7b0886c92914867ca252864d2bb9861d36018567ef518544f6ad8544b8f784ac0f548453c7268409c88b83e91ae883e7cfc083e69d4c83c59acc837298e0836ec1a48273e9e08226519681f42481817a1e8b812a12a2811d18de8102e539809c2932805645aa7fe438737fdc93b07f8d54fc7f8193347f3278c27f28367e7eefb9157ddb7b237dc41bf97dc1477e7dba442d7cfe73177ce5968a7cd639157c597e387c355e2e7c33ccd47c0675237bd85d157b26855a7af0bfbf7aeb183e7ab17d097a5839587a3cd64d79c3ddef79acdb20796f6dba78b39ca4789968ff7814fbed77fe689177fa506d77deeab377ccbcb777c0e6da7787ee5d
  | 6, 9 => 0x9f37798a9f143a289ef576069e698d969e12979a9d4560a49d36cc619d1dec1a9d0853d39cdaaa259c764aa59a7cb0cd9a3ee2869a38d3ed9a2f50189996a9439982d3a698f1ccf898bd7d6098a349bb9871e4b99819d4cf97f6f82797c7f14197b075d997342622969dcb719609884a96057ef695f8448395ca460095ba64d194b309209477f292944b55b492dd965392c6e9dc92af67689230f6c4922bfcb092029aa091cb4437910d29dc90edabfe9082b44a903ba9b08e7062e78e100f488df5dba38de1263d8dd970178dc6f2988dc6c8668db532298d98da8a8c71b2258bcf563f8bbaadf78b84e32f8a8e8caa8903815b8843457487ac813387847fcc
  | 6, 10 => 0xc07ce0afbf51e56abf50a44fbe59f090be52f8b0bd7f879dbc7ca3b0bc2b5e53bc077150bb515aa2baf19861b991b6d7b934b12ab7624c2fb7075161b69fc8abb6181962b5471afab4e11ff4b433a2b9b4196f14b3eb2e5fb3d0fabab3bc4a48b352387ab34dee3bb32ea91ab28a4038b1c4736cb11a135eb035283aafa85b33af5dab68af5cab30af50da5baf4377c3ae605594ad50bfa2ac777807ac7656afabee095bab5d84c0aa6c1435a98b26f3a8cfe690a86f2bc3a82b803ca7dc0e32a644f84ba5a1cebaa4c96f42a3b0f620a32547b1a258f19fa2165acaa2107d45a1f6dceca177ca51a11b9356a0af8f1ea0973221a04c43f6a027bbe79fc1c0eb
  | 6, 11 => 0xed8e2998ed08fb9aeceec7f5ec02c6abeaf32be9e6303503e616a4fee586f3ace3b28a72e34aeb00e24bb574e1f362b5e14ac236e085f5a2def9122ddeb166a3de421236ddd43c81db2fc1aadb2e4a80daf30fa4da281591da0e8131d8b47d6cd8314e5ed79e91f9d6e4eb37d6cab792d67f0ba1d5afbd51d592d5bdd580fe3ad51fec1fd4b5edc8d3f447e4d2c52149d25791c9d12c9684d11262dfd0d515acccc78c6ccc7871facc5c253ecb84c049cb7041eccb6420c2ca7e8b5aca1d1bedca0b0550c98e72efc87eebe7c7a8f999c6fe0feac67ea0e2c51f8ee2c50a3a1dc4c57b36c3fb75c3c3442931c309bf31c233ca6fc21996cac0b5bdaac0ab890e
  | 6, 12 => 0xfdd74ff1fb6f36f7fac00517f5123e8ff4f3f52bf452a90df20acc41efd6fd99ef6d9ea3ee860cf1ede2326bedc4af13
  | 7, 0 => 0x3d7cca673d22f5d73c7becc63c701abe3baa6c9a3b3215883aa3c6ac39f23b44380162aa36a95e293660e9cf3580ea2a34fffba834df97ca31d366d82f0d06222e5c7c902dd340302d73b74a2d3aa8552c00e2632b4844bd2aa13bac2a28e49a248c163a20430dda1fd54fb91cd880781c3177671bd8c2d11b3fc8261b3338d019b1e6cb185a351515f2d63e156d8568155351c314a6b23413d1ffbe1382e54c12c9bc96113d3554111a234f1085cab810710c501056e1ad1028c99f0fe011240dfc600109fa3b3c0934404a08922b2d0559226604e9a55004e4426f03f2196303de45710392d44e0311e4a202524f20021182490176ab7100f0143800513693
  | 7, 1 => 0x8cef5f288ad5df2888f065d2886248c087ac8133870221258544b8f78538e8228399aa59825fe46781a621fa802b286e7f7334ba77e734e477779b6075a9ceb273c1d5c9737c8a95731eda2872c2b7ec704adfe86f7eb70a6f719c506e78821b6e01e2966d9883a06c5436476935e58e64ad2e2f635fadec62b8a4db60769a715eeb8f225d6f512d5d68cb145c49ea615a3bd4ed59d128af5970e6a6595aa6a7584fd6aa582cb4a0568436f9566a0354551d2ee954cd4d3953a251f4534ad11c52442b2e5071cd614f577b814f3d47dc4d851db449a9e3904973cb5a47bdbdb2477f15a444a985df439cd6364241a02e416dcc4a3f689c733f1df3553e506641
  | 7, 2 => 0xfa742401fa5cabccf267f812f208b3b4ebd3e294eac79de7e80e2744dacab1a6d90bc9ecd2c52149cafa4c56c978fa51c5109df3c5095a34c3cd90dec24c3ed9c1fb3311c1ead472c1d0a0cdc1bbf05bc079e10cbc67f6b4bb6f0173bac38cb1b12f08fdb0f20223b0102358af70b01ead371f9dab07f9e6aaf62602a82ef62ba6bd2373a6a2efcea3e41fb8a3c9ec13a0dd3c66a06699219bbef4ca9ae7da409367956491e8c0fb8f79c49e8f1cbef18f028b4c
  | 8, 0 => 0xd8f9f269cffad924bef1a83697e340d89661eed367d0cec244608fe22932dee32659db28236d2b7b2352f7d611927a610322b61c01e8f02a
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00fa00ff00faff00f000000000cc00cc00cf00cfff00f500000005f000f000f000f0cc00cd00cc00cdff00fa0003000acc00c000cc00c0
  | 0, 1 => 0xff00ff0003000fff00f000f000f000000a00ff00faf000f500f000f5ff00f300030003cc00cc00cc00ccff00fa000000000f000a000f000a
  | 0, 2 => 0xff00ff0000000033003f00300030ff00f000ff00f0cc00cc00300030aa00aa00aa00aacf00ca00cf00ca00000000fc00f000000000fc00fc
  | 0, 3 => 0xff00ff00fc00fcff00fa00ff00aa0f000f000f000fff00f00000000fff00ff00030003ff00aa00ff00aa00000000ff00f0cc00c800cc00c8
  | 0, 4 => 0x50000000500000000ff00ffff00f000cc00c0cc00cc0000000033003f0033003ffc00fc00000000fc00f000fc00f0cc00c500cc00c5
  | 0, 5 => 0xff00ff0030003033003300000000ff00ff000f000fcc00cc003300333300300030003000000f00ff00ff00000000f000f0fc00fc00fc00fc
  | 0, 6 => 0xfa00fa00aa00aaf000f0000f000fcf00cf00cf00cf00005500000055fc00f800fc00f8c300c300c300c3ff00ff00f000f0ff00fc00fc00fc
  | 0, 7 => 0x33003000330030ff00ff00000005f000f000f000a0cc00cc00c000c033003300330033ff00fe00000000fa00fa00fa00faff000000ff0000
  | 0, 8 => 0xff00fafc00f0000000003600360036003600000f000f000f00000f0000000f33003a0033003a3c003c003c003c33003300cc00cc
  | 0, 9 => 0x30003000300030ff00fa00ff00eac900c900c900c9bb00ba00bb00bacf00c000cf00c003000300030003ff00fa00f000f0ff00f300000000
  | 0, 10 => 0xff00ff0000000ffd00f000fd00f005000500050005ff00fc000000000000ff000000fffc00fc00f000f0cc00c000c000c000000000300030
  | 0, 11 => 0xff00ff00cc00c0fc00f000f000f000000500000055f000f000000000ff00fe00ff00feff00ff00cc00cccc00c000000000000000000f000f
  | 0, 12 => 0xff00ea00ff00eaff00c000ff00c0ff00fa0000000a33003700330037cc00c000cf00cf00000f00ff00f0c000c000c000c0ff00ff00cf00cf
  | 0, 13 => 0xf300f300f300f3cc00cc00cc00c0aa00aa00fa00faff003000ff0030ba00ba00ba00baff00ff00010001ff00fa00aa00aa0f000f00f000f0
  | 0, 14 => 0xfa00fa00ba00baf000e000f000e0ff000500ff00050500050055005500000000030003ff00f000ff0000fc00fc00cc00ccff00ee00ff00ee
  | 0, 15 => 0xfe00fa00fe00faff00fa00ee00ea33003300300030fa00ea00fa00ea00000300000003fe00fe00000000c800c800c800c80c000c000c000c
  | 1, 0 => 0x330033ff00f000ff00c033003300320032ea00ea00ea00eaee00ea00ee00ea00003f0000003fcc00cf00cc00cfff00fa00fa00fa
  | 1, 1 => 0xff00f000ff0030ff00f300ff00f3aa00aa00ff00faf000f000fc00fc33003300370037f000f000c000c0ff0000000f0000ff00ff00ff00f0
  | 1, 2 => 0xff00ff00330033cc00cc00ff00ff0f0000000f0000ff00fc00ff00fcff000000ff00ccff003300000000ff000000ff00ff330033003f003f
  | 1, 3 => 0xcf000000cffe00fe00fe00fe3f003f003f003f0f000f00ff00ffc500c500c500c5cc00cc00cc00c8f000f000f0000033003200330032
  | 1, 4 => 0xff00cc00ff00cc01000100010001cd00cd00cd00cd04000400040004030003000f000f11001500110015ee00ea00aa00aaff00aa00ff00fa
  | 1, 5 => 0xff00aa000f000a0000ff0000000f00000000cc00ccff003300ff0033ff00ba00ff00bafa00fa00000000fe00fe00fa00fafc00fc00c000c0
  | 1, 6 => 0xff003200ff0032fa00fa00c800c8f500f500f000f0ff00e000ff00e0ff00fc00f000f0fc00fc00fc00f033003300330030ff00ff00ff00aa
  | 1, 7 => 0x33003300ff00ffff00ff00ff00faf300f300f000f00f000f003f003ff000f000ff00ffff00ff00ff0000ff000000ff00f0ff00ff00c800c8
  | 1, 8 => 0xff000000ff000f03000300ff00ffff00ff00c000c0f000c000f000c005001500050015ff00fc00ff00f0ff000000050000c000cf00c000cf
  | 1, 9 => 0xaa00aa00ea00eafa00fa00ea00ea00000500ff00ffff00ff00fa00fa00000c0000000cf0003000f000303700370037003755005500050005
  | 1, 10 => 0xcf000000cf0000fa00fa00ff00ff00000000fa00fa000000003f003f15001500150015cc00cc00c800c8f000f000300030ff003000ff0000
  | 1, 11 => 0xff000000ff0033f000f000f000e0fa00aa00fa00fa0500050015001500000f00000000f000fc00f000fcff00ff00000003ff00ff0000000c
  | 1, 12 => 0xc000c000f000f0ff00ff000c000cff000f00ff0000ff000f00ff000f3300330033003f00000f0000003fff00ff00f000c03f0000003f0000
  | 1, 13 => 0xff00ff00ff00fcf0000000f000f00f000f00000000ff00fc00cc00cc00000000050005ff00ff00ff00ccfb00fb00fb00fbff00c800ff00c8
  | 1, 14 => 0x55ff00c000ff0000ff00ff00ea00eaff00cc000000000f000c000f000cff00ff00ff00c0ff00f000ff00ff00003300000033
  | 1, 15 => 0xf000f000c000cff003300ff0000ff00cc00ff0000ff00af00ff00af000000000000ff32003200320032fe00fe00cc00cc33003300330000
  | 2, 0 => 0xf300f300000000cc00cc000c000cc800c800000000fa00fa00fa0000cc00cc00cc0000ff00ff00fe00fe30003000000000ff000300ff0003
  | 2, 1 => 0x33ea00ea00aa00aa0000000000000fff000f00000000ff00ee00ff00aaf000f000f300f30c000c00000000ff00ff00ff00ee
  | 2, 2 => 0xc000c000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x407028c0c0c0c185c0e1630a8502660609028c0e0008981c001030781c0060600020c1c0a069818180030382c1460900020c0e0602981006023
  | 4, 0, 0 => 0xb854262b40b85400084038285429403818142940b8a000274038003a2640389406244038240623403888420a40b81c062040f85c0e0040f018141d40e00c1413404854180a40d854001340d00c00194
  | 4, 0, 1 => 0x2054060a41c0dc6c0a40a8886a1340b87806004188181434416818340a403818660a40b854641340b81c180041881c120041801c0c0a417854262e41681c0c0a40a80c581340d0003a2641286806244
  | 4, 0, 2 => 0x1c088264141c0e406404038a0142a40b81c4223403818063f4038004c2941f00c002740b8687a0040a8f0262940300c762741d01c0600401828540d40300c140d4038186a0a40a8e4141040b83814274
  | 4, 0, 3 => 0xb83006004030283a2740b81c144440300c0034403068500040a800261140b854240a40a8002610401828682a40504c86104078540013404854140840a8282610403818500040b80c462740b8e006424
  | 4, 0, 4 => 0x39241200403920060a40b81c000841881c0c3c40b8003a3440380c00474038a08c0a4038380c0040b854183b40d0e0062c40a818180a4038a0002640b8e0064540b81c1c3b4038380c0a41885c00274
  | 4, 0, 5 => 0xb8540642403068062340b938060040b8e0064d40300c302740d854340a40b80c9823418818343c40b92c264a40381806234030283a08401800682640d0a0002640b80c402740d81c2a0a40b86870324
  | 4, 0, 6 => 0x380c462640b854720540a80c264040d854263b40b81c461d40b830002740b81ca40040b81c1c51403818063c41c0e46c0a41881c142a40a890265041881c0c0a403818144f403838142641c0d878134
  | 4, 0, 7 => 0x380c142a41c0c8262642a0680600403824420a40d00c462642b81c060040b8c82653407028261941c0d8141340b80c000840b868461d40b958145541c0b0261d42a01c06004018b02653403068063c4
  | 4, 0, 8 => 0x1c0d80a13403854141042d818061840b868004a403818060240b854261640b854760842d01c065940b80c004c40b81c005840b81c004a41881c002640b814264342b8680600403824420040b8540a134
  | 4, 0, 9 => 0x3068506140a84c76104038185061403918060040b81c064240b81c06514039240c0a4300544813407018142742f81c065940b81cbc0040a8681410403818301d40300c145d40f0180600403838b80a4
  | 4, 0, 10 => 0xb99864134038380c5143280c1443432854060a403818066440300c002741c04c801d403920063b403818420a40b854c61341f054180a4038380c3b40182826624038181444402018060a40b8e006204
  | 4, 0, 11 => 0x3068001d403818001d41c00c581341c04c7668403824500042b838141343380c002641c00c281341c0e4062c4
  | 5, 0, 0 => 0x34818060a21a8c42e153704d42e15358ec9ea171c04c461d50b854141d0428e0066d1d89942e070182846a060d00c143b50b80c146b29a85cd803358ed40e090a8a014a07030e006185350e0720305285cd215018ed40c660180026a170380c001d5
  | 5, 0, 1 => 0xb9c8063c09a85c2a0a099cd4e403098ec4ca3838890261d51c0e4060a152818e01a0182942e381c8f03aa171c80c785350a8d4141313285cd86f0993d42e070a80c46a381c8ec3a2650a81834031da85c2a2805155472031d94c4ca661408814135
  | 5, 0, 2 => 0x1c00c26231328e0f439019e542e1a1c0d4f0a310d0e0b83b50b8e0ee031da85c0e030008d42e071c1d814a3801828d62650b81cea030528546e03050994cc39018284ca170a84c7e1d50b8e0141d3a285c060a3a14d462170a86878a690a81806005
  | 5, 0, 3 => 0xb8546a2409a85d00150182942e153f88400a173f0e0060a51c0e4063c13285c3403000754a8380180026a061c0e4060051c00c142c09a85c70133e87542e03099f4a6a17038e0060250a88814130ea85c2a211c8294707c018284ca1701800267b5
  | 5, 0, 4 => 0xb998060a2aa854062409a1d42e15108e400a170a868062351885d0c0a09a85c703901a1542e151c80cdca170a80d063b50a81806840528540c03418294ae380182826a17018ecaa5350b8e4060a41285c2a030c09d4ae3801a0426a150184c7e265
  | 5, 0, 5 => 0xb81c2a0a27a85cea38018ed4ae380180026a170d1d4060a50b8541c131da85c703901a2d4700a0987432a1507028262a50a8380c0a09a8e0508a1204d5120a098744ca172d8e006185440380c0a09a85c700a1904d4b41a1c0903aa380184cfa265
  | 5, 0, 6 => 0xb8e0060a2ea85c703c0987542e070300c76a1507018001350ba3806131fa8380c0a0990d42e38018291aa1514000262650b868700301285c0e151d87540e150182832a171c00c7855514028264313285c2a8c0504d470031d9544ca070a818141d5
  | 5, 0, 7 => 0x1828da531328c42a061e04d462170385400a17038e0301d503818060a13a998060a09899462170a84d20a1733000261d50b81c2a031e285d1e03098ed40e15018ec4ca1734854141d50a8a08c0a09a8c42e070510d400070300c308310b81c14005
  | 5, 0, 8 => 0x1c00c00131529c814130e89942e6c1c80c76a170a868761d503818060a1228543403050654b4151409026a170d244063b50a818340a0ea8e4141d2989942e150d0289ea170a9487813524054060a09a8e80e380182942e1a3600c14a38051b43a265
  | 5, 0, 9 => 0x38e0f40305285c2a033704d42e941400026a312a05414135188540c3905287c2e860504d42e210504c86a1a4980c142651f0e0060a13a81c70030c0994cc030004c4ca171c000264a51c148b8131da85c2a391d93d470031e04c4ca170d248063b5
  | 5, 0, 10 => 0x189c8b8131da85ce4030004d42e150d00c78a17038e0069854b8e0069609a8540c030988d42e074700c76a150d00c762650b8e072000ea85c2a03358ed462170d02886a170a948720a50b8e4063b4aa8c42e151c8ed47028421844ca1703068063b5
  | 5, 0, 11 => 0x188e078134e28c4ae150504d42e380182936a1703854069a50d0e0b80a2c285c0e381418542e1a1c00c0aa1f0b81c2a0a51c0a0440009a85c0e154c82942e153784c9ea17019b8264350d8e0c213252a500e0601829462170a86800a170d0e0301d5
  | 5, 0, 12 => 0x4a01834030528c4705c099f542e1a1c00d30a383d0e4063b50a80d080a1328c4ae0a0990d42e38140c826a170aa0c001d50d0e0061813281c0c381402942e38019307ea3829088c2135188e0725c1e28e072030009942e384f00c30a381404d3a265
  | 5, 0, 13 => 0x500e0060a13285c06131da7d42e3801800aaa1503028264f54b8e0262e0ea854068300099434381100cc2a174300c001350f85c2a1a05281d22030509942e6c0184c76a151c028261050a838141313296870031604d42e07030283aa15018291a195
  | 5, 0, 14 => 0xd0e044031da85c700352a9140e06018284ca171e04c3a95518854141315284c761d4a899462150302826a570a8e4060a51685414132c295070283084d42a06098ec3aa170a84c764f50b81c2a0340a85c706109a8d42e150182944a150300d420a5
  | 5, 0, 15 => 0xa818063c09a8c40c0a0990d436151402826a170a80c269050b8e0067953285c2a03002894ae390182886a171a84cf053518970263b29a8e006810989942e131d93c86a170380d02435048e072031da85c2a280509d42e1a488283aa170a94814135
  | 5, 1, 0 => 0x1c0d4267813285c70a9019e542e150d00d02a173900c143450b81c060021a85c2a520004d40e150300c30a1b0b854141350b85478132c28c42a3c0989942e060d0283aa310a818001350b948141321a8e150031204d42e075380c00a070300c14185
  | 5, 1, 1 => 0xa80c262313281872030510d42eab1c00c14a0003818500a40b868068121a8e072aa018f143638098ec3aa170a8e4144a518854720a1328547203050a94702201a1014a88030e4060a52d090261d29a85d2803418014705c098ecb0a170a84c461d5
  | 5, 1, 2 => 0xf8540c0a09a85c34030010d4707a1c8283aa570a80d021353d0e4060a29a85c2a99098ed42e0a098755ca31038242a0a50b9f82a03052854141314ab54a8150180026a15030e4060050b81c2a030129c8b80a0996142eac0182868a171c80c76435
  | 5, 1, 3 => 0xd8e0720305295c2a030004d42e281c984a6a170a868ec0a54880c14130ca85cb615018614ae030504c86a17578e0141d52b80d021321a85ce437018ed470223084c94a000a828261040a8a0443905287c2e15098ed4ae150182826a061c0a0c2135
  | 5, 1, 4 => 0xa828264f13295c06000990d462170383814a030504c541950f8e0b83c09a9b0060a0989940c030504c32a174a00c262350b854060a46a85c2ab23704d42e380184d62a091c0e4141d50d0e0440a0eaac00c1a018294000601828688170f054060a5
  | 5, 1, 5 => 0x2e02826532c2818060a0990d42e380284c3aa1701814265351c1e8060a2aa85c0e150c07543438018910ea170a8a06e0a50b85414132528c42a0a0989942e66140e414a38140e4c22650b81c5003002854060a098a942a131d8744ca880300c14135
  | 5, 1, 6 => 0xb854001325296c0e0601829462150004c4ca065380c001350b85450131fa85d681a0182942e070300c30a15018f0262650b854481327a85c14132510d400380184c808880300c0013518828264313285d66150504d42e03098ec86a030504c54435
  | 5, 1, 7 => 0xb8e06e3b0ea85c6e031d94d40e150509852a171c8283a4350b81c700337281806000990d470030284c4ca171c0e56a0a50b81c921505285c70283095542eab3600c14a3e0a80c142750385406181329a40c38018ed4b4150196426a170a80026585
  | 5, 1, 8 => 0x2d0e006241a28e06e031d899470395b00c48a1703854506150b938700305286c70030504d4703901a2848a22019842653514088141321a85c0e1501a6142e38018284ea170a8e4001d50b8e0761d04282470030515542e1a1400c00a5a0b81c06005
  | 5, 1, 9 => 0x1c0d8b80a09a87c708a1204d40e090182886a5a0b868060050a868142614a85c70843092942e070a8a076a80030e0060a51885d280009a85d6e39018ed47022098ec3aa220184c765350a8e4060013285c0e380199142e38018004ea00038380c0a4
  | 5, 1, 10 => 0x5d01806131da85c0e0e0182942e3809a7494a1a5c80c142651c0d814132c28e050224218542e381c80c7eab81c0e4062450b9d4060a13a85c2a03001554b4151c80c48a170a868506150b9a42a2805285c2a810987547022018f026a1701828aa435
  | 5, 1, 11 => 0x3818065c052af80e060182942ea70004c3aa171c2f4264f51c00c48135e285406810989942e15018ec68a171c278f21d50ba78067929a8e0443901829470395d82852a150300c143450b85434281da85d02130e90d40017038841483103818700a5
  | 5, 1, 12 => 0x1c278067913285414130c8a5462151caa814ac20300c141350b8e0503900297c2a032c84d42e152f00026a170004c3a4350b8dc141d29a80d021321899462382e02868a1f2d054481350bb04060a2aa85c060a6004d4d2061c0283aa5a1c04d7e1d5
  | 5, 1, 13 => 0x5c060013a0e06e0a0e899406000990c4ca311c1700a1350b854065109a85c2a0a099f542ec40504c86a171c148726150b85450840528e0728c0509942e380182986a170a814265850b854508305297c2e0701801462152e0f026a091c0e406185
  | 5, 1, 14 => 0x1c090261d43a80c481329a1d4be170d00c00a57038e0060a50b8e06e0300285c34c70182942a061418426a152300c001350b8e006131fa8e072030531942e381a80026ac51c0e4062450b8545083002ae4060a098654440a09874a6a15098ec4c295
  | 5, 1, 15 => 0xb9a42a0e05281c92090a829434ac018ec4ca2f1c00c262e50b854141d1a28e044030004d42e150184d62a171c27806c95000c40e0605201c2a0e0302942e1a560ec3aa15140282610503854500a1328e0060a6409957203098ec4ca5a0189026435
  | 5, 2, 0 => 0xb8e0dc130ea85c0e720182942e660d0283aa07030e0060050b81c2a2105280062060d02902e156504c76a171c00c641351881870131da82470030509d42a1a140284ca2d1c2ec141350b854700509a81c7003050a9400173380c008170300c14345
  | 5, 2, 1 => 0x33068060a13285cd23801801598155500c14a171c0e4c24a51885ccc39052868703b0e899462170380c00a1703854066e51885ce4131da8540c0a0991142e071082800a6614088c21351c088063509a8f870390182942e034084d96a312e02826435
  | 5, 2, 2 => 0x1c00c14cf13296870030990142e070a80cc8a170a80c002750b8e19c031da8c42e15098fd5720a098744ca170182800275000e06c0a09a05c0eac018294be150189026a1b0a80c141351c0e4060a66a9507003098ed470390182820a170504c86295
  | 5, 2, 3 => 0x1c060a15205450131d89945e170a82826a171c0e5a23b51685c141321a85c60150504d470031e04c52a381100c143451885c340300285c2a1a019b942a283084c4ca310a88814135400540c030529c80c39018294706f0993c4ca176800c263b5
  | 5, 2, 4 => 0xba18340305285c70134807542e070a94814a171c184264a50a88872030528000e0601801062070a81814a000b8e026414660e1540369285c3c38018ed42e151c80c7ea170a9fc500a50b81c700a0ea8541c06098ed45a170a80026a000b8540a134
  | 5, 2, 5 => 0x188540c1a05285ce4030517543e151102826a170a80c14d35038e006001329202a03098ed4700309a404ca1503084141350b854ce030028003403050a902e281c82886a1501a28481351c00c141308285c2a034188d42e15060284ea17038e0001d5
  | 5, 2, 6 => 0x390e4060a13285c06131f90d42a220182826a170a8a01413518868705c1e285c2a03098fd4b4071c00c48a310b8e0720050b8dc060a21a85c2a350004d4700309afd0ea176700c145350b8543452052a200c033704d42e720504cb0a000306806004
  | 5, 2, 7 => 0xb854a46109aa200e060182942a8c0504c4ca170380c145951885c0e0605285c2a0e1e04d4263b0e94c4ca38018b0481350005c0e000ea0c42e1541801444030504c86a1714028264351c0a0c21363285d0c03098ed42e1e1c0283aa380189026d45
  | 5, 2, 8 => 0x38540c0300285c0e030016558a150189026a3801800261950b81c063b21a81870000987540e060182800a170a948263b52d0e19c031228000e030009902e070a82894a38018291a265038194e0305285c703901a694cc0a098744ca150304c764f5
  | 5, 2, 9 => 0x182826821328c42e150988d42e150d02894a971c0e4062e50b8e0720340a85cd2030510d5ae0a098744ca170a84c464f544018340305281c2a281102942e391d8752aa170a9b8261d50a8380c5109a8002e1a00075070d601829aaa170504c3a825
  | 5, 2, 10 => 0xb81c141d21a85c703b0e8d142e1501a1000a1703854141d52d0e072240ea96872031214d5b0030504c86a174a084141350b854500a1a2b602a030504d42eac018ec68a1503068060050b868063b21a8183403050014a8150184c76a000d00c00264
  | 5, 2, 11 => 0xb854723b0ea81c2a03000995b2380182826a3801890265051c149142409a8c4b83c0994d47000098744ca251c00c481351c00c763413285c2a131d96142e15098ec94a03098ed2a2650a80c1413082a200c03098ed42e381404c82a170a984264a5
  | 5, 2, 12 => 0x188e0446109a85c0e38018fd42eda0504c86a5a03854062450b81c060a6da8c42e151c80142a39018ec4ca171c00c762750d0e0068a12285c2ad1098ed42e156d02826a1703a38060a50baacd8031da8e0065c09a414b43801890aaa5a4300c48135
  | 5, 2, 13 => 0xb854263b0ea85cce660507542e1501a8414a07048e0061854401814130ea9682a1a0189142e381c80d30a1703894060a50b854063b2aa8e0f4390182942e3801829b8a170182826ae5038e044030528e19c03450914ae060182826a5a0a94848135
  | 5, 2, 14 => 0x486870030c285c9c860182942e670d00c00a386e80c142650b81c060013299ccc030509942a030004c32a1712868060a50a81800130ea8c42e810990d42e150004c9ea17098ec3a4350a80c148d13281c1c0601829462170aa0426a1f0b854720a5
  | 5, 2, 15 => 0xf85c141321a85c70b50515545a170385414a1f0b854141352d0e072035fa85d4e390180142e38018ec10a171c80c144350b869be0305296848130ea5542e15098ecfaa171c0283a2751885c001321a85c34386f02942a066202826a03098ec86265
  | 5, 3, 0 => 0xb8e0728c052b642a030504d42a250189026a381c80c488751c00c581343a8e11424098754d2150701814a0345090265354b85406131728b42e150d02940c381400026a385d828da2957085c2a0a09aa18068a1204d42e153a80c14a1709b80761d5
  | 5, 3, 1 => 0x180540c0a09a8e0062409a1d42e381c80cdca153d0e4060a51c00c263f13285c70030532142eb71c80c14a601c00c4813534818700300285c2a031d89d4b4151204c3aa170182826e250d0e0060a0828e0060a6989942e691c00c76a0739018060a5
  | 5, 3, 2 => 0x1682a0309afd470034504d7ea170d00cb8005000e0062c09a05c2a35098ed42e070197000a170a8283a2750b854061371a85c060a1a10d40e38018ec4ca17348e0141d50b854141351a85c0e381d87540e090a80c30a2f0b854263b5
  | 6, 0, 0 => 0x1885c70390518583e171c0e4060a6188e014130e89982e381c80c147861880c141329899870960504c3a2666285c703901829972030504c4c2960bb94700a0987580c3801828261d6330e0060a098998001a1c0283a2650b81c2a032e02997c1703854060a60bb9070280504d800310b9c814135
  | 6, 0, 1 => 0xb8e1d239018ed82ee81c0e4060a60b8e014130ea1d82e030504ca68761c00c14e70989982e700d0e0141d67305c70030504d8343801828c22660b8e1ac3901829800541c00c141350001870390182942e380504c3a4a60bb082a030504d82e1a1c028761d60b80c14132514d928381100c14136
  | 6, 0, 2 => 0x1c0a0440a098758502201828265360b85434032e02980017390e4060a51c00c141313161862171c00c001362d05c2a030004d870030504c942660d0e0060a1d89982e3801828d63b60b85470033704d9d4171c0e4060a64405c70033704d800171c338060a52d05c060a0990d82e39018283a536
  | 6, 0, 3 => 0xb854500a098ed8001507018141350bbb070030504d82e0a09874f05360b8e07203053ad8001514028262650b8e0440a0987587039018283a2660b85406131d8fd870030504c4c8760b8e0de131d87582e1514028c21360015c70030504d4e01a1c00c142666605c703905075998171c80c14536
  | 6, 0, 4 => 0xc42e070a82942e861c00c141360b8e0062409a1d8001733028261d5038247039018299de171c00c141361c1bc06131d8998700377028262661886870032e02987039018284cad60005c3c380182942e150182826ed60b8e0141317075998381c80c142660b8e006131d9f580017098ec3a535
  | 6, 0, 5 => 0x198060a0989942e6c1c00c263b60b8e0726f0182982e150182826bf6000e0060a098a9400171c0f0261d50005c063c0994d40038098ec3a2650b8687003050a580003098eca62650f85c70030504d98a171c00c141361c028261d3c09982e383084c761d6000002e0701801174170a828261d6
  | 6, 0, 6 => 0xb85470520504d80038018f0262650005dae0a09875400061c00c001350b81c2a0305075862170a8e0263b60b8e05039019e586215030e0141360005c7003051b5470033084c762665d054060a098998b43801890268760b85470131d93d91017038e0060a66605c70030515582e380504c3af06
  | 6, 0, 7 => 0xb854065c098ed800170a80cdc1351885c060a09a5582e070a8e0060060a818065c0504d800000b868060041c00c1413780998001701828268252f85c2a030504d82e03098ec3a9560b81c70030510d800310b854340a50b81c7003050019c2171c00c141360005ce4030504d42e3801828aaa46
  | 6, 0, 8 => 0xb99c7003420298623801970263b62a29c70030504d82e151c0e4063b60a80cb80a1204d82e150d00c141d60a81870390182992e3801970263b60b8541413130a582e1501828267b61885c2a031e04d82e155d80c141362f85c2a030004d82e751c00c145561885c7003050d185a170d0e0060a6
  | 6, 0, 9 => 0x2b85470030504d82e0a3084c3a5360bae4060a0989982e380184c762961c00d880a0989982e380504c3af360005d0c030504d5e4173300c141361885c2a39018299e21501828262660b868700a12075862382e028265860001c1238018294705201970141361885c70030284d82ea71c0e4063b6
  | 6, 0, 10 => 0xc42a060504d4700305090262960b85406131d8b9800090d0e0060a51885c70283084d83e310b854141362b8e0060a0990d8363801828264a60005c2a131d93d42e0a098ec3a5360b8e00684050998005a1c0e4062450005c343814185400173600c263b52d0e006240987582e15030a014136
  | 6, 0, 11 => 0x5c0e15018014700a098ec3a2661c14844030504d8060a098eca62661685c7003098ed800171c000261d50b854500a1204d800170380c144350005c0e0305001400171c00c763450005c2a520504d42e071c0a0060a60b855e8030504d800170184c769551c028c2130e8998060a3084ca6266
  | 6, 0, 12 => 0xe006000989942a0601828261d60005dec030504d42e151c028264a618854700a0989985e171c00c263b60006922030509942e3812184261d60b8547203051e582a3801828262a64405c7003098ed800171c8283a9554401870030504d922380184c762667a85c70034202987039018284c296
  | 6, 0, 13 => 0xb8e006131dbe182e690a818060a60005c2a39018ed42e381204c761d62d05c0e380182982e380184c76436000540c390182947003050f026266030e0060a0990d85a380182848136030e0060a0004d82e1a1c00c14f760ba502a280504d92e170a80c141360b85406131d875800311c17078135
  | 6, 0, 14 => 0xc4700a09a7142e725380c141360b8e05039018ed82e1501828dc1362a0e050030504d82ea71c0e4141d61c00c48610989982e153900c141360005c34030510d462032e028265360005c34030500142e151c0e4141d60b8e0060a09a8d82a061c00c001360ba4470390182982a032e02826266
  | 6, 0, 15 => 0x15c2a030504d400171c0e4061850f85c70283084d82e030504ca62966285c70283084d870031204c762661885c2a030004d82e061c0e4060a60b8e0060a09b5182a3814088141360bb9070131d875910170a80cdc136000c470392e02942e1510828001360005c2a1a01801462170182826436
  | 6, 1, 0 => 0xb854500a0989982e381c80d4a0a67785c2a030504d8ae171c00c14136038242a38018298b4171c0e4063b65d05c7003420298005701828264350b8e00635098ed9e4171c00c141360b85558030504d82e381c80c14276660e072aa0182982e387c8e4060a61c00cb80a0996194e381c80c14266
  | 6, 1, 1 => 0x5cce66018294b4381c80c14246488e014130e8998001501828262a50b8e072031dbe9800880300c141351885c2a0a3084d83e170a80c141366285c2a030504d82e151c80c145560b8e164030504d85a1701828265360ba9c7003051558b4171c338060a60005c700a0e8d142e151c00c14556
  | 6, 1, 2 => 0xb8e0140009875870030504c4c1960b8e0060a1d8d19d4170a80c141360005c06131d90d4702201828264a60b81c2aa7018299601a1c00c1426600018060a0990d42e381400c263b64405c0e1501829800170a828264a54405c700a09875800310a828262650b8e0060a308d182e941c0e4060a6
  | 6, 1, 3 => 0x33070aa018294700305000262660005450220504d42e721400c14136000e0065c1e04d42e38140e4141d60b8a072030514d82e6601828262660b8547000098759103801828262660b85450210504d82e070a80c144360b81c2a0305001800170a8e4141d50b82848130e94d800150300c00135
  | 6, 1, 4 => 0xb85434030510d8000704854060a50b854340305001870032e02826ad60b8e0720305355870281c80c142660b8547203050ed8001b1c00c141350005c50610994d42a3801800262664405c2a1a018298b4171c00c263b62d01870030504d862382e028781360005c70030509d42e38018f026266
  | 6, 1, 5 => 0x5c2a0a09875462170d0e0063c60b8e0060a099cd82e381c80c14fb60b81c12380182982e381400c145560b8e0066b1d93d8b4151c00c481365d05c2a280504d82e38018283a0860b8e0720305061800170a80c14555000e05061098994b4173900c141362d05c7039050758b4171c80c14536
  | 6, 1, 6 => 0xe0068a1204d4b4171c00c145562d05d0c030504d82e381c8283aed60005c2a0009875574171c04c761d6000e044390182942e070a8a0060a60005c14130e90d42e251c00c141361c088060a0987582efd1c0e4060a60b8e0500a098758ae1501828264360bbf034380182982e380184c76ed6
  | 6, 1, 7 => 0xa818060a0004d800171c00c14d350b81c7039018ed82e1a1c00d140a60b8e118030504d82e030504c7643600054060009899574171c00c781360005c2ac40504d574380184c762660a8194e030504d910170a80c263b6440540c030504d82e1501828b21361885c2a060504d82e030518426436
  | 6, 1, 8 => 0x1885c705c1e04d82e3801828483460b8e0060009899870032e02878136000b4700a09bb5462a71c170141360b85434280182982e1501800b21362d05c0e150182982e150184c7643618854705c0504d82e1501800263b60b86870031d8b982edf1c00c141360a818060a0990d910311c17014136
  | 6, 1, 9 => 0xe1760a098a5462171c0e4b80a60b86870031d875862174a054141360b9c8065c098ed8b4381400c481360b8e1760a0996182e151c00c142760005c7003098fd42e385d80c263b6001682a031204d42e1a1c170141d61885c700309a4182e15030e4060a60bbf87003098ed82e151c02826296
  | 6, 1, 10 => 0x2b85c060a0990d800171c0a0001350b81c7003051e585a170a8e0141360b8e0a4390182982e5b1c0e4060a61c0a01461098998ae170a80c141360a80c1413130a582e380182826ff60b85472030509182eb91c00c141364b85c7039018ed800173300d080a52d05c2a1a01829800381100c14135
  | 6, 1, 11 => 0xb81c70390507582eac1c0e4063b60b8545003098ed82e1e0d0e0060a65d0e014130e89982f001c00c141364405c2a0a0987580017038e0063b50b8e0068a098ed82e940a8e4060a60001c0c380182942e380504d7e1d60005c70523084d470395d80c142660b8e0de030993d82e280504c3a956
  | 6, 1, 12 => 0xb8e006963084d82aa701828262662d05c14130ea5587003450284813644054060a0989980017348e0060a50b85470281c829800380182826c650b854060a098a982e150504c3a4360b854140009875800c51c00c481354405c0c030504d82e380184c77016000c42a5c0504d42e1514028264a6
  | 6, 1, 13 => 0xb85450220504d82e3801970781360b8e0a4030504d8b4170a80c263b60b8e00696098ed82e38098ec3a4a60b8e1760a09875862061c00c14136168e0060a09961800170a80c142750a80c14000989983e170d0e0060a66285c34380182982e381c80cf23b60b818060a0990d800170a82826295
  | 6, 1, 14 => 0xd85c70030504d862173900c141361c028269c0e89986238018f0262660b81c70030515582e1501890001360b85470370182982e8e0a80c141360b8e072030540d8001739068060a58105c70390182982e661c0e4060a66605c70aa018298625a1c170141360005d72030504d42e030509026436
  | 6, 1, 15 => 0xb8e0720305129800170d2b0060a57601870030504d82e9401828264361c00d080a3089982e381cc10060a60b81c12150182982e151c00c263f61c00c263b1321d82e0a09875da9560b854060a09b6d82ee401828264360b8e0060a098fd82e940a80c141362d054060a1204d8002d0b85414135
  | 6, 2, 0 => 0xb81c70030518582e3814028264361c00c141314ab582e151280c141360bbd0700a0987582e381c80c148760b854500a0987582e38098ec5c1d60b80c263b1714d80e090d0e0060a60005c0e380507542a381100c141360005c70034180142e0345028265360b80c141321b6d82e381418426266
  | 6, 2, 1 => 0xa8380c030504d82e38110e4060a60b8e0720a3c87582e071c00c143b60b8e4060a3c94d82a2801828262661c00c263b170998003801828261051c0a0443901829870030504d3a2660f85c7003098ed974310b854141366285c7003098ed82e381c80c765560005c706109929400170a8a0720a5
  | 6, 2, 2 => 0x5c2a370182942e690a8e0060a60b9c8700a098758703901828f22667305c700a0987582e381c80c142e6001c80c030504d400171c0e4761d50005c72031d94d4b4170a828261d67505c7003098ed82e1a1c00cec0a64b85c700a0987582e07380e0060a60b80c263b0e94d82e070a8e0063b6
  | 6, 2, 3 => 0xb855fa030504d82e381c80c487960005c2a03098fd45a171c02826ed62d0e0068a1204d82e380197000136000e072031d89942e38140dc060a60b8e0060a09929800171c1f0060a50b854060a09bed82e381c80cc23b65d05c2a390182982e1501800262661c00c263b0e89982e381c80c15056
  | 6, 2, 4 => 0xf85c060a0994d98a171c028261d60016834380189158a1701828265360b8e072030532582e381c80c14a460b8e4060a2a94d8b4171c0dc060a6560e0060a098998001714028264350005c70031d95542e150504c3aed60005444030504d42e3801828f25560b8e0060a09a1d82eac1c028261d6
  | 6, 2, 5 => 0x5d05c060a0990d8001734854060a50b8e20e03098ed800171c8283a5350b8e014610992983438018284c2967505c700a0987598a3801828262662d0e044030504d82e751c0e4060a60b81c2a380507582e151c00d060061c278f439018298001703854063b50b8e015060987583e171c028261d6
  | 6, 2, 6 => 0xb8687028018ed82e071c00c142460b8e0720a1d87582e390182876536188540c030504d92e170a80c263b60b8e014130ec258007201828262650005c2a1a018ed58a171c00c481360b81c70030509d800171c0a108615000e0060a3689945a170d0e0141d60b8e4060a3094da10170d0e0060a6
  | 6, 2, 7 => 0xb8e07203121858623801970781360bc30700a0987582e1501828263f60b86870030509d8001701828aa5350b8553c390182982e723880c141361c0e4060a1d89982abb01828262660f96870031204d82f0b0d0e0060a60b8e214030504d82a720300c141361c0e4060a3089982e152900c14136
  | 6, 2, 8 => 0x25c7003098b945a171c04c761d60b854500a0990d80017098ec3a9550b8e0060a1d95587003098ec4c2960005c0e150507542e381c80c483b60005c2a0341801400173a8e0060a50b8e0060a099f58b4170d0e0063b67516870031204d82e3801828c25560b8e050034202982e155600c263b6
  | 6, 2, 9 => 0x16870240987542e1501828264a60b8543403050ed8005a0189026535000c4e45c0504d462170a8e0001360005c72030525542a380184c762660b8e0060a0e8d182e1a1c0a0141d6168e0142409875800170a868141d51c0a0060a0984182e921c00c263b60b85470131d87582e070a80c143b6
  | 6, 2, 10 => 0x4b8e0060a09a1d800383d0e4060a54a01870030504d8700a098744c296018282653130a582e381c828481d60b8e4060a1214d82e381c80c144360b8e0508a0504d82e381a84c761d60bb907003098ed8b4170d0e0141d60b854060a09a1d82e1538068060a60b854065c0004d834381400c14266
  | 6, 2, 11 => 0xb81c3438018ed870280184c762661785c70030504d800310b854001350b8e0060a12155800150184c762650b868700a0ebb5862381100c141362d05c2a280504d82e0a098ec3a9560006870220182942e1501828262e60005c2a131d87545a170504c3a5360b85444030504d83e170a8e014136
  | 6, 2, 12 => 0xb8e0060a09c3583e381100c141361c00d2c0a09ab58001f0b854141352d0e01424098758b4380184c762660b854a40a1204d800171c0dc063b50005c72030510d42e5b038e0060a60b80c14130e90d82e070a80c142462d05c70131d8758b4170184c765360b81c2a030509d82e3801a9414556
  | 6, 2, 13 => 0xa80c14131d899800175380c001352d05c14130e94d8001701828264350b81c343805075870280504c3a2661400c14132989982e150504c761d60b8a014130e94d82e070a8e0500a60bbf034380507582e1a1c148060a60b96c34380182982e38548e4060a60b85434030509182e150180026236
  | 6, 2, 14 => 0xb8e014130ebfd82e151c80c14436000e06e030509942e382900c263b60bbf4700a0987582e1501890263b60b8e07203052fd82ec21c00c141361c230060a09899800171c0283a0850005c703705075400171b80c145350b82848130ea5582e071c278060a61c00c26bf1d8998005a1c00c26bf5
  | 6, 2, 15 => 0x2d05c060a09a5582e3829028261d60b948060a0994d82e1505090261d60b81c700305075862170a8a0141361c1c444030504d800170a80c143450b86870030521d82e383d0e4060a61c028261d76899800171c00e1c0a50b8687003051298003801890268754a0540c030504d98a171c00d080a6
  | 6, 3, 0 => 0xb8e0060a09c3d8b4382900c481360f9682e150504d8b4170a8e4060a61c27872030509992e171c0e4060a60f85c708a0504d92e380184c762660006870031d8994b4171c00c143460b8e072b60182982e155380c00136
  | 7, 0, 0 => 0xb8e0a4030509026e000bab070030504d82e383880cb80a09b8c42e3801828781370b8e0065c0504c76e000b9c870030504d8b4171c0a0060a09b8002e380182a20136000e0065c0504c4cc000005c7039018ed4005a0b854060a09b0012e171c00c141360005c7003098ec3ac000b8e0060a0993d82e3801828261d3c38002e381c80c14796
  | 7, 0, 1 => 0xb8e0060a098ec3ae000b8e0720305185800000b9c8060a09a80000171c0e4141d5000002e3901828a6a007505c70030504d8001701828261d29b0002e070a8e0060a60b8e0060a098ec5ce000b998060a3084d80000030e0060a09a8003e171c00c141360005c70030504cf0c006285c70030504d800171c0e4060a2ab0002e3801a6414136
  | 7, 0, 2 => 0x7505d4e380182826e000b8687028018298b4171c00d140a09b80062170a80c14136000002e150d00c14a000ba9c7003098ed800170a8e006131db0002a061c00c14136000002e070a80c14a000b8e0de030504d800000b8e0060a2aa8c42ea71c00c141371885c2a380182826e881885c70030504dc003801828262656b0002e381c80c143b6
  | 7, 0, 3 => 0x5c70280184c76c000ba9c700a09875800170a8e014130eb07c2e381400c14137000002e150184c76a00000540c030504d400171c0a0066109b0005a171c028261d6000002e0a098752aa001c00c1413130a5800171c0e4060a1230002e381b80cb80a6001682e1a1c00c14c171c00c142409875c00002d0e0062409a8c42e381400c14137
  | 7, 0, 4 => 0xb8e050030518426e000b854060a3084d800171c0a014130eb0002e280182826536000002e150504c3aa000ba5070030504d8005a1c00c142409b3a8b4171c00c141370005dc8380182826c002d05c7003098ed83e5a0b8e0060a09b85c2a3801828263b70029c70030504c4cc170a8e0060a3084dc0017030e0060a09b00000311c17014135
  | 7, 0, 5 => 0x70220182826a170a8e0060a1204dc00177e8e0060a09b1682e3801828263b70005c70030504df6c005d05c7039018298b4171c00c146109b80000171c0dc060a55d05c70030504c3ae170a81870030504dc005a0b8e014130eb000b41701828265360b8e050030504c76e000b81c343801829800381400c14131330002e1501828263b6
  | 7, 0, 6 => 0x5d28150182826c000b8e0060a09a71800171c278720305300070bb01828262660b8e050030509026e000b8e0a4030504d82ea71c00c14131338002e1501828481360025c2e380184c76c000005c3438018ed400310b8e0b80a09b0002e150300c141360b8e0060a0989852e174a29c70030504dc2e940a8e0060a09b8002e380504c3aed6
  | 7, 0, 7 => 0x5c70220182826c001c0a044030504d800000b854500a09a8002e381c80c141d60005c70030504d0ec000b9c0343801829800171c00c14132530002e1a1c00c143b61885c70030518426e000b86870030518582e381400c14131338002e380182a06136000002e1a1c0283aa000b85470280504d8b4171c00c142409b8002eac1c00c263b6
  | 7, 0, 8 => 0xe0060a098ec4cc000b80c14130ea558003801828c2131330002e380504c761d60005c060a098eca6c000b8e01461098758001701828c21329b00000170504c3a5350005c34380182848c17538e0065c0504dd745a0b8e0060a09b80000380184c76265002e82e150182826c000b8e0060a098b9800000b8e0263b0ea80000170184c76535
  | 7, 0, 9 => 0x5dc8380504c3ac000b8e050390182982e381400c14130eb80000170a8e4060a50005c700a1204c3ac000b80c14240994d800171c00c141321b0002e1501828261d6000b42e380182826c000005c7003050d14b4171c00c141343b85c702801828264a70005c2a381c80c14c000b8e00624098ed82e151c00c14130eb8002e3801890c2136
  | 7, 0, 10 => 0x17038e0060a50005c70034502826c000b8687003050758b4170a8e0060a09b8002e1501828264360005c0e381c80c14c000b8e0060a09afd82e151c00c141321b85c70030504c76267000002e030504c86a002d05c7039018298b4171c00c14130ebae862171c00c14137
  | 8, 0, 0 => 0x2d05c70030504d800170a80c141350b85470030504d800171c0e4060a50b8e0060a09875974171c00c141360b8e0060a1204d82e3801828263b60b8e0060a3084d800171c028261d50005c060a0994d400171c00c263b51885c70030504d800170d0e0060a5
  | 9, 0, 0 => 0x171c00c14135
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0ffff13fc30cc00ff8c330effff0cc3bcd0fcff13fff0cc3bff0c33003fc30cc00
  | 0, 1 => 0xfffc330effc3fffc40003ccf1337ff3fffff7c3300ffe30cc38ff0c33000c800c000
  | 0, 2 => 0xfffc3300003cf33c4ff0ffff13fe3fffc4ab0b2ac13fc30cc000003ccf10000f33fc
  | 0, 3 => 0xffffffff3fc3fff0432f0300effc30cc3bfffc3300fec3ffb040003ccf13fc30cc00
  | 0, 4 => 0xf0000ec000f33ffff0c33003fe30cc0000f3ccffffe30cc00ff0ffff13fff0cc3b
  | 0, 5 => 0xfffffff1001c00000fffc330effe3fffc70003ccf1003cf33ff0003ccf13fe3ffffc
  | 0, 6 => 0xef0f2bc1334300c3bfffc330ec13c004fbff0ffff1335f00c03fffffff13fe3ffffc
  | 0, 7 => 0x3ccf13fff0cc3bcd0fcfc13fe30cc000073ccf1ffe30cc00ef0feff13c83ff000
  | 0, 8 => 0x3ccf13fc30cc001083dcff003c0003b00f0000ec000f33c43283fcff001c00038
  | 0, 9 => 0x3ccf13fc3fff04ef7c2300eac2fbbc4ff0c3300001c00003ff0ffff13fdf0cc00
  | 0, 10 => 0xfffc330effc3fffc410f0100effe30cc000df003ffffe3fffc4ff0c33000000f33c4
  | 0, 11 => 0xfffc33003fc3fffc400f0003ef34300c00ff8fffff3fff0cc38ff0c330000000003b
  | 0, 12 => 0xff0fffc13fc3ffc00ff0c3300003cf33ffff0c330ec03cf33c4cd0c03003fff0cc3b
  | 0, 13 => 0xcd7fcff1ffe30cc00ab0beef13c83ff3c4ab0beef13fff0cc03ff0f3bc10cbcff3c4
  | 0, 14 => 0xef0feff13343f3f04f2fffc0ec43c350fb00000000ffc3ffc00ff8c330e3fe3fff3c
  | 0, 15 => 0xff0ffff13fc3cef040073ccf13bc3fbf0400700000ffe30cc00ef0c23000ca00c038
  | 1, 0 => 0x3ccf1ffc3ffc000073ccf13bc3caf04ff0f3bc1003c003fffffc330effc3fffc4
  | 1, 1 => 0xff0ffff13fdffffc7ab0beef13343f3ffc0073ccfff34300c00f20c30003ffffffc4
  | 1, 2 => 0xfffffff1ffe3fffff320030003fe3ffffcf20ffc0e3c9f0c000f20ffcffc01cf33ff
  | 1, 3 => 0xdf0030effe3ffffc32f3fcffccbcff3ffddfc130effe30cc00cd0fcf000000f33c4
  | 1, 4 => 0xff8fff0e001c00003fffc330ec420040380070000ec03c310fbff0f3bc13ec3ffbc4
  | 1, 5 => 0xfb0c3200037c00c3b0000000e3c9fff3c7fb0ffef13bc308c00ff8ffff13fe30cc00
  | 1, 6 => 0xf20ffcf13bc308c00ddffdff13fc3fff04ff8ffff13fe3fffc40073ccf13ffffff04
  | 1, 7 => 0x73ccfffffffffc4cd7fcff10cbcff3ffcd0fcfffffffffc00f20ffcf13fff0cc00
  | 1, 8 => 0xf20ffc0ec01cf33fffffc33003343f3c0010f0103effe3fffc4f20c3000337f00c3b
  | 1, 9 => 0xab0b2ac13bc3caf0400f3ccfffffffffc40080000e3003f33c410f3dcffd53d0443b
  | 1, 10 => 0xf20c30003bc3fbfff0003ccf10000f33ff10f0d43effe30cc00cd0fcff13c83ff000
  | 1, 11 => 0xf20ffcf1f343f3f04eb0feef1043c350fb00f000003363f3ffcfffc3300ffff0cc38
  | 1, 12 => 0xcd0fcff13fff0cc38f2fffc003cbfff03b0073ccffc03c003ffffffff000c80ff000
  | 1, 13 => 0xffffffff3003f33c432f030003fe30cc380000000effffffc38ef7feff1ffc3ffc00
  | 1, 14 => 0x3effc3ffc00ffff3bc13fe30cc003280300e3fffffc00ff0fffffc01c003c7
  | 1, 15 => 0x32f0300e3c9fff000ff8fff003effffb3f000000ffc000f33c4ff8c330e001cf3000
  | 2, 0 => 0xcd7c03003fe30cc38ef0c23003bc3fbc00ff8c33003fffffffc000000003c9fff003
  | 2, 1 => 0xf1fbc3caf040000000efcbf0c000ff8fffc13343f3fc7328030003ffffff3c
  | 2, 2 => 0x334300c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff18a0280038d7f5fff18a0280cc2fc3f400e35cd78fff28ca3c0035cd70
  | 0, 1 => 0xfff28ca3ff1bf0fd0039d7f5ff30bf0fd0fc728ca1c0e35cd78fff280a00cf40f02f
  | 0, 2 => 0xfff280a03ffca0280fc6ffffc80e000000ab9b2ac34cf75fd7f000d735c00035cd78
  | 0, 3 => 0xfffff3fe3fffffbaf33d03c0bff18a028dfff28ca1fef7ffb2f000d7f5c80e35cd78
  | 0, 4 => 0x35fd7ffc6ff3fc00e000000fff28ca3f3e8a0280cc2ff3fc00035cd70
  | 0, 5 => 0xfff280a03f1ca0280fff2bcabc0e003007fc6280a000e75fd7f000d435433ebfcff8
  | 0, 6 => 0xefbbaae37308af2af33dd7f5fc108004d0cfaff3fe0c1753d57ffffc3f43ffbfcff8
  | 0, 7 => 0xfc628ca0bffca0280cc2fc2e000e350d50fc728ca1fffca0280efbfebf77c13ff022
  | 0, 8 => 0xd7f5ff308a0280ec3298a940e40f02f039000037ffca328fcfa2b0aa3f1ffcff8
  | 0, 9 => 0xcc2280a03ffffffff13cd6756bffeebb8f304d7f5c8c1403007ffffc3f43f1ca0280
  | 0, 10 => 0xfff280a3771bfdff210401408bff8a02800fb003f773ebf0fd0000d4354000000000
  | 0, 11 => 0xfffff3fc330bf0fd0000001143308a0280fffffffffffffcff80000000000000f02f
  | 0, 12 => 0xfbdfffdffc13ffd72fff280a37f1ca3287000d7f5fc0e75fd72000d43543ffffffff
  | 0, 13 => 0xfc7fcff5c0e35cd70ab9f6bd77f1bff2a2efbbaae37ffca1282fffbaae34cf750d50
  | 0, 14 => 0xefbbaae37203f0f50f04ffc0884111547200000c01ff1bff2a2cfaff3fe3ef7fff7f
  | 0, 15 => 0xefbffbff7ffffeffdfc7280a03ae7faf5d001000017beca0280038d635600e00c028
  | 1, 0 => 0xc01ff1bffff2fc7288a16ae7daf5dab9f7bdf43ec0028d039d735f7ffffafdd
  | 1, 1 => 0xfc6ffca8bf1fffff7ab9f7fdff30bfcff8fc729ca9f30bf0fd0f042bc08bfffffff2
  | 1, 2 => 0xfff28ca1c0e35fd7f30403c08bffbffffaf04fff5ebf1ca0280f04fff5fff1caf2af
  | 1, 3 => 0x39003577beffeffdfff2bcabccf75fd7f104d575c80e35cd78cc2fc0a03f1ca3287
  | 1, 4 => 0xf3cfff5e84100100213cd775e80000402030503c0bd51821082ab9b2ac37ef7fff7f
  | 1, 5 => 0xfbd2bc8bc3ec0028d000d735e3f1fff2a7fffffeebfbeca0280efbfebf773ebf0fd0
  | 1, 6 => 0xfc7ffca9fbeff8fd8dc6fc3f43e13fff72ffefc3f433ebfcff0fc728ca0bfffffbaf
  | 1, 7 => 0xfc7fffffffffffffffc7fc3f40cf40f02fcc2fffffffffff2a2f04fff5cbffff8fd8
  | 1, 8 => 0xf04ffc0bcc175fd7fffffc3f43003f0d5014601428bffbffff2f042940880e750d5d
  | 1, 9 => 0xab9f6bd77beffafdd000d7f5ffffffafdd03800002330bf0280fc729ca9d518250a2
  | 1, 10 => 0x304d7c08bbeffffff000d6b5740000f02f5460942880e358d58cc2280a03f1bff2a2
  | 1, 11 => 0xf04ffc09f30bf0fd0eb9febd74410050220390000033ebf0fd8fff280a17ffca0288
  | 1, 12 => 0xd43543ffcac2a8f3dffc08bcf7ff02ffc728ca3c0e40000dffffc3f43c10af022
  | 1, 13 => 0xfffffffeb003f0d5033d000003ffbfcff800001408bfffffffaffffeff7fcf3ffd7a
  | 1, 14 => 0x1143c13ff022ffffebf77cf0a000033c03c0abfffffff2fc6fffffc30c00285
  | 1, 15 => 0x33d0300a3f1fff2a2f3cffc08bef7ffb2f000003577b0ca2285efbff3fe3f1ca3282
  | 2, 0 => 0xfc7280a000e00c028038000003beffa280038d70083ffffeffdcc2280a03c17ff027
  | 2, 1 => 0x16ae6cab0d000000037cf4a0000fbdffecbf30bf3fd7038000003ffffffff
  | 2, 2 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 273 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 273 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 273 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 273 then wireAt i else 0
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
  | 4 => 64
  | 5 => 846
  | 6 => 1284
  | 7 => 255
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6e453e2eaec594be2cb1d54d57a4c36cff2e2c1c2af637dc0da1743bc921e80bada4e909b840e329b2816d49a36609f98db47ae97da465296c1737195a0ad5f9490713b93b7d72f9215f23391667b858f4ca7488e6f1d508d1ba5128c430b068a87653584322d757e5e46d87ac89ce6797442f774ff36b66dad397269e60bf268a952b165c899b965b767d562145da65a63c95758d6aae3533ec6ad52da267350035af04fa3122c4f2abb1a4aa4eec545eed00040112ef63f220d9537af6ec52faa1e01227fc71f1eacf4831a5adfbb1a25f65f183914bd17062cab1401c46f119d8fae11377c4a10fe38621080cf500f91608208b0cc6306d810d7064f929b
  | 5, 0 => 0xa665ed30a62014c097396cd09405767090f27bf0900584e08cd400508a4fcdc089933140880c376084c4206083234a4082acab607f3302b07b8895e077b8536075d272f06b2706e06741368065be7a005dc4b3205c2178d0593ee2c056a04310564759804e74ba204def55e040cfba103ce6b890392d44e03802d9b03578221033abe29031a7d3c02c59f4e02c33296029fbc0c0263177d024b018a02388e4f023653e40231b9b4021c203f021c076502118c4b01f692e301ee2c3901de4c0b01cb0e8001c0ca8a01a0d6590138d110012b6bfa012b06f90104d3a700fcdd70009dff45008bb38a007e99810050df94003de2170030e82e002e4b5c002debce
  | 5, 1 => 0x1401e90f13fe276713dc84da13cd0c6313c8dd5313b786f913b4aa8d138eccec1382f6ea1379993512df84c112dc7f1612cd3347127dfd6d12634ede123f16f6120ca1b411afbdcb11a1be4b11944aa2114f0cab11377c4a11220865111a234f10e860b8109444631077168710551d77104c2a920fe98b8f0fbe7e440fb350f40fa629850f9160820f826bbe0f6cb0860f6b52de0f527ce10f4122840f3af9e20f266a3c0f187a1c0f085b300ef459740ed722130eb3dd7b0e5085a70e1fa6600dc9fc3e0d81e26d0d268a5d0d21fe670d1463e10cdded7e0cba207f0caaeb370c7fa86d0c1d93760c1478ca0c0b54ee0b4981020b2eae5e0abee9db0a9456a4
  | 5, 2 => 0x1fafb38a1faf63de1f3303eb1f1927c91f020ee11ee7db3c1e40bea71e2799631e1d739b1dbbd2b51d9a7b3f1d81dfcf1d66fcc81ceea5b61cb6c1041ca706731c68bbc61be018361bd2c68f1bcf79b51b7e56851b26500a1b1ef8581af8d8951ad6de871acfa5341abc56821a41ff701a0478d819a5b52819675d561953b8ee19499c4c193bf3c9190dbd61185c580e1854b033181652bb180c966217feaf2517c6806b17bd90d9177b6f511722f348171294a0170fc9e017062cab1702d35416e4cd0216b80ff5167d27591673cd6b15f2d63e15e7acbb15dc86ec159f6d10156d8568155351c31527e836150c4f1014d8905a14c1ecfa1448897d143063f3
  | 5, 3 => 0x2d52f2b82d416a552d3ff5832d326f752cea5ea72c1f76d02c00e2632bff9e042bceac642bcc0d812b9a21522b6211452b348d922b2335252af571b62ae5672c2acb0c252a9597332a46e4132a35b5122a01bc9729fad57629b239442983af7f29827e642943c1132933c06d291292ec28fba74228dda64e28a021cd2830cac3281c781a27ca04672781370e27565e5f273d3e812731c5042721d1bb26a89d02269c9e1426315f1d2626b19025ae5a7e2597e01925309ede2506b806248c163a2400e7b523e752ce23dc7deb23b50936232511aa230ade0522cd97f421c4205521574e2e212d2dfb2119c262210c378c21019ff9204f770c1fd54fb91fc87258
  | 5, 4 => 0x3a4952003a03e72039a97833398b0b7a3984caba3984a2bf396f85b03936a837390c4bad3905c34138cbcfb4389b00773861a94c380162aa378ffb2f378adb12370c42553704956c36b8008736acbe0336359a29352b4b2634a1d25e346986e83424ec5c3415512a34087a9533d4c4e433c664f333c48a2433bb08633347cb1e32f4737c32f12e6632e5323e32da3fd732cc3f3332764cbe324d8e2b323a7c6931f2800331d366d831870779317c4f2f30d9b68730d477613069ad1b3050c02e300bb9eb2ff53e9b2fc406902fc3c6682fb3374a2fad9cfd2f02575c2ea6912d2e74d4052e30eb002e0248852dfd3dfa2dbd5e952db893ee2d7bd2092d57cca6
  | 5, 5 => 0x49095aea48d85b084876750948459557480bfd2047d3c4ee47c04a50475c1de046fa66bb46f4da8a466885db46679e0746127de646090eea45a72c1045a035fb457b7fb5455d0e94454c636d4542bb9c4524dc1244c083a6444b2cd44425fc86440e65b7438cad2b4384ebff4325af9a4310210c42c5ecce42b467a1421daf684202ad0941f90e0941d46af74161b5d341441d924141ae4341334de7410f457440195467400214853f9191133f46211b3efa2a023eca8d943ead57023e77661e3e5066413e48562c3e45b8ac3e34fff03e2a3ca33dea98183dace5583d5d564e3d46464d3c156e3d3c129a103baa6c9a3ba5ce903b7d85803b39136f3b321588
  | 5, 6 => 0x555bc3f3550ea2e454ce1cf154ae36e7549989de54809e42545ed64c5413b04853ca2b7d53a5cf6153555fe95336203b531512de53074da852f5988752f4745752f10f2552e49d70529175fa523ebf6a5238b1d4522b7040522a4bf752128a6651e3cef2519929475153468950e51ebe50c08f3b508b17c4504f65d94fbc8e874fa0937a4f4891174f43e58a4f4154564f2abb1a4f1eaa3f4f18ebfd4ef93a854dcfd9584dcc5a5a4dcb14634db13dbe4da2f62b4d8d7d324d851db44d47b3c54cf05da24ce734ce4c72e3404c2ef2604bf4a45e4ba78f524b55bd074b3fb0fd4b1e99124a84ed354a792c394a4baaf84a33e3814a28eb6849b939bc49ad65fb
  | 5, 7 => 0x640a87ce638e5a9b6365d8dc635b6432630b6fa662b212f062986acd626c5d9a61d8155061c6e33461bb61ab6144209f60911c0d5f7da7455f780f445f65b6755f6373a05f52bd255f0416e05eeb8f225e834f985e4d945a5df7cbf45d8d96dc5d6a67cc5ce4316c5cd28a0c5cc5c5475c43eb565bf2495b5bca02c35bc526255b9642015b8053ae5afeeec55af635705a68b2675a4fa0ff5a457b6d5a20f3535a144d6959ec517059dbb8a159d4cdfa59d272f859b434e3599f18205976d4aa5973fa5e595aa6a7589fd295587bddcc5877325557cb466e57accc52577a4fb257782719576b386756e8420e56bc81e15657ffce5618806255e3ffba55a02950
  | 5, 8 => 0x726647bd72425a1b71a392e671657eef7160e7f471343821711258f4709ba8c07086e8646f4518e66f3413cb6eb1bb716ea884986e3deebf6dd1609b6d9883a06d636ccc6d5515ea6d0d097b6d0587a86cefbacd6cddaf8e6cd85d1c6cc281236c7176086c3e07ef6bf772076bec5d306be2d22a6bd97e7f6bacceac6b90a5826b5c983e6b3f9c4c6b176da76a9807d36a6912e36a34105769ea89ba69c9c4ab6998bd986930561c6919fbe4690dbcb968e49e7668c029be6892d91b688299366868587a68397c6567cdac75677cf993677079be6756461967080b3966c7894e6623b77765ab6065658b7f826560836d64cf257164b3551864a527a0641bd959
  | 5, 9 => 0x86426632851d167c84bd50d78487752e843428d3842c3fa2840443a98387404d837e0c42837298e0829e169a829460788290c485824aad4b822cbacf8218c11c8212fd1a81a75e0f814d4dee812a12a280ed697c80c7827380bc505f809089087ff7dff17f7334ba7f5918bc7eb30e367e9551a67e6174c47dffd6d87d57cc577d2085b57cd9e5477cb166d17ca5515a7bfbc12b7bf8407f7b8afaff7b28ed7b7a3291e6791bbcdf78d5401378bfb79c786dc75978517774784480e677deeab37753ea377709756976f9dc8576be80c976855f55762e03a8753c9aa874470eb473f9aa73738b2595737fc651734aad7c732ecf21732c972e72ead64172860795
  | 5, 10 => 0x98a93ce89877add3985d682b97e340d897c7f1419749b4c8972e67a796d068fc96bf567f967dce4c9678395b96581ad1961ca3d39609884a96057ef695def4c395c4c0e59581309a952e7dfd94f35489948d39c49477f29294076be993e1bcb79367956492e687a292e3913492d4132992bbb62c929e3fcd9295f3ac9285fdb791e26bf691b3132d915800bc9141cb89903ba9b08fb99b7e8f96e6448f67a4168f1cbef18f028b4c8ef7196a8e934ee68db19c618dab7a768d48c2d48cdcc1718c929fc08bc9cfa78bbe0bd78b7805ce8b6ec50b8ac1fd768a920f528a2e44ce8a0e164688bbb8ca883e529e87d216c086ea7c4586ce8bce86bce58d86b592e9
  | 5, 11 => 0xb32fd6a5b314ffa0b269f8dbb223586db20abf5bb1f3cb78b1e45a4ab0a435bdb04b9bedaf0fb4e9aec9cd53aec4018dae605594ad3bbddeaceecea2ac777807ac629f84ac556f18ab475d95aae7f4b8aa36ecf4a9b4c005a9ab9e52a93c1e6ca92465e2a87d1570a7b8746ba72d18f6a724ee46a6ce05a3a6989a5ba676a325a667eadea65d0e3ea63c5cdca5e2e6eba4aec443a48ea5d4a45aa621a403bd7ea3d2916ca3bd1d10a3b0f620a3a2e96ba33784e3a29de5fda1f6dceca19d8d5ba177ca51a1084947a0dd3c66a0932f0ba0799c6ea060af81a059fdad9efda1579d52b6e89d39a86e9ce99f9e9bfac6fa9bce93bb9b33713299ce8916996802e7
  | 5, 12 => 0xe393c862e21b80ede0aa90fce000d52fdf7a7296dd301be1dc1c6838d7a8b26cd79e91f9d77303f7d580fe3ad5403bc0d504799fd41bdadad3643654d2c52149d1fd51e2d09f576ed00338a2cffad924cef7a441cdd50f49cda98147cd2881f9cc40af83ca09c55fc7778682c64512cbc5365f5bc52a2311c3658aa6c281578ac21f7e72c21ac35fc1fb3311c19c116bc1297f4dc1158a25c08bf9f1c0846628bfc172edbfaef5e6bf5331babe59f090bc97254cbbfa5e2fbb864f6cbb6f0173baf19861baf0e7ccba771e1ab8b7401ab851543fb8269fa7b825c63db7ede6a9b6e09bbbb693c4c5b66956eeb56a2eecb55ca416b5225923b481b177b463e5d9
  | 5, 13 => 0xfaee4b54fa742401f702c356f696b510f56e797cf499624ef42d3f19f3e00fb0ee3cbdfaedf71952ec32c928e9069e7ae7d01144e59f4296
  | 6, 0 => 0x5c00f7b05b373400573f66b055869790547c13e0542bd4e051a409904f7d11004e9a55004e885a804c44828047232100451adc704501bb6044a20d50446e7ab03e9082403de2c6403c11eb903b5bf67039cdd6f039b0cc3038d2775038a5f250384ce400377ae370370b11203638204033f1b8d033d8f410322b61c030cb94b02f39b3e02a8f90d029fbc7102524f2002499337024021a3021182490200437101fb164b01e8f02a01e06b1101d0fbc601b950f8018699b00176ab710174c5cc01733b76016d9d35014cd4d7012e1c180128c9a6012036f600fcec4100c943e900acfa9d0099ec3e0097915e00759248003ffe34003e4e180018d77700036f98
  | 6, 1 => 0xe4b42750e389a640e3447020e0fca650df9aa5b0de4807b0ddaee980dbfd07f0d8586aa0d68c1540d2a420c0d02ea090ceb1d0f0ce9d5890cbe33e30cba207f0ca7ec170c5ad47f0c4bebe70c162c970bea09eb0bba09790ba9d14b0b751e600b52e2f00b14c4ee0b1153dc0aaf61a90a5f70130a15c76a09fa3b3c09e8288809d6d65809bd739109a9a53a0962b23b09613747094859a6093d28dc093391b008fe4ba208e20f080893e0840836145f07f3401707c3c9630790ff9c078ed964078bb9ca07658a980758653b074b7f4506fc2f4106dd16ef06dc8fb6068f01cb068ec3220671de26064dc23406465024061d5d010612dd6905fcfbbd05db9c14
  | 6, 2 => 0x149f0e351480df251464d753145fc67614484c7b143271e61429ee5d1428ebb71427a62d1416390f1408663914069dc513f0fa1a13d1ffbe13a98546138577ba138526d51382e54c13665c521334cb1c131c91971311a6fa12e8f30212e6967e12bcda5712bb14d8128b17b51289c15e128383ec121d75441215857212150c1a120ca1b411dbd2fd11d05d1d11a9267b11927a61113d3554111a234f10e61e5710c484c710710c50105457a11028c99f101e6653101bec3e100861690fe011240fb2b18e0f797f890f7923780f75a5ca0f6cb0860f2fb34a0f17a4c00f08354b0ef8dc560ece4eb90ec47a2b0ebf50cf0ebf416a0eb1fcb60e990dee0e535e82
  | 6, 3 => 0x1c80c3171c719a5f1c562f0d1c1292f11bc8378d1bc2d9a21ba8a5fd1b87f9fe1b6867671b58d5fa1b488e7e1b3fc8261b3338d01b1ef8581ae17c581ac8cf831a9efcdf1a90f0641a6cb3971a5d71ed1a0e8fb119ec40c819e51adb19ddf349198bc7481984539319721851192327d0190dbd6118f88ba918a550311869743c185a35151854b033184f4097183a90251815f6ca17e5c0a417dee74117ddf1b717bc46691730e11216f880d616b1e06816a7d02c1696a5e51689283816865266167d2759167c7240165dd27b16533cf2161b4ec515e6441c15c82aab15c3b93e15c096f515bb4e9615594ca4155140e7151d80a21517936a14df902014a6b234
  | 6, 4 => 0x25830933256540b82562a37d2505437f24e4414724ac2caa249c556e248c163a24749e05243945c52434114d24054e8223e752ce236d2b7b2352f7d6233f30482337e581233654e5232c00962321c02e22e348122275b3f7225869e92226e0be2217293022082c8c21e2a67721daf6fe219794e6216b3176215518ec21439958212d2dfb210f637320d976f9209568982047f19820430dda203988a71fe6b5b11fcbf6031fc872581f804df41f7c72fa1f126a001f0bbd081f07a53f1ef24b2d1ecc52571ec5ce291eab9a841e5e82d01e32af8c1e2da31e1e1ffb0c1dd6aa0c1dc1f99a1d9d603f1d83bc4a1d6589f91d01d7181cfc4fc41cf6de961cb2f15d
  | 6, 5 => 0x2c77e75f2c7156e82c59d6092bfde6802bf295312b8e9daa2b858f6e2b81c0342b66a2db2b4617972aee4bc92acfedab2aa730882a8d84812a7454922a6de6bb2a5ffced2a3df3a72a28e49a29ff020229f3972b29c4b64e29b8a2d129b881bc29b01c5229ad063629ab613729aa82a929a0a6ce2994f0432968ff2e294891af2943c1132932dee328f42f8828e0a47a28dda64e28c18b2e285f93d22854dc90280eff9627f4cbf127d5e17027ae896c2796e10c278a0ff92772590f2767036927356428272a2aac27247fb3270d150826f831bc26f44a5126f341c626d4027b26acc4fa2659db282632d88025c4d8fc25be35cc25a97e58259976df2584e4fd
  | 6, 6 => 0x380162aa3800f46f379f8a1637861774373b4be537217d1e36c6ced136bfde5036a95e29368ba46636284ab63616f2a535f44e6235f1e38c35ce07a03580ea2a35761ae23543d532351c031d34760637342db9a334206d22341e60543415e3513323789c325e87b6322fa07131f7bb3131e70e6931c166cb31a733263179e0ab3140055830ef632d30a103d830595bfc303d92bd302a21502fe8f6d32f95c6212f866b772f43ea0e2f091c1f2ed8a2292ecf6e292ebe6e842ea3e0272e680def2e62130e2e578de72e518cf62e4f84c22e0a0b9c2e0379442dc427e52d8034432d46ea762d3db0672d2c09862d1e4a812cf9b1262cf1851a2ca420992c985e4e
  | 6, 7 => 0x3fe01ce43fdf94753fc8f4323f73862f3f52dcb13f4634eb3f4199cb3f2f85a33f2c01463f1df3553f0767eb3ef25f203e8cc70e3e76a78e3e4a641f3e38dd493e3823683e3487233e1a537e3dfc0adc3dd8979a3dc716123d5c714e3d00e53b3cf994a23cc2de1c3cbce0cf3c75f01c3c6dcde03c24ab443c2171963c09048b3bd9b31c3bb721cd3b6ddb433b5648743b5571153b3ad8373b3215883b1cc0ab3afbca473ad370763ac70faf3a85f2de3a36588c3a27287239f8035d39f23b4439e241bd39d0a57939cf7d0b39bffc9539b45b92398c0dff397f6f91396af5ab39503437391a2fa838df125e38d733a338be8a4338b326d538b29cd7389c43b5
  | 6, 8 => 0x4c13fd8e4be675d84ba003b54b9aadaf4b8931344b1972014afefb4c4adeac7c4aa7df9f49eb13d749d9ae8f49ae208d49a9e39049a574a348f7da344897b98b48749b75484d69e947c009154780893e477f15a447706675476c3cb3461e84414605c57345abf3044599d24e45594bc944fb852e44f0889744e82dfe44dab735448da1ec44608fe2445293054447531044375dae44143083435a20674307075d42e9332342b7d83342796b1f4273d3594272274e4269999d4252825e423ac607422de90341a747c141611c9140d45cfa40c9d2a14088326e408322504075c4b44062441f4053cdc6402f434a402e03a24024898f401876124002952d3fe8a2dc
  | 6, 9 => 0x55140a1f55118a3c551044455492894d547855a853de725f53bdbaba534ad11c53346ee453278e8752b83929529df5e05263c8f45246f923521d288651f63a5951b72d0651a7f7de518c533e518a336f516850a3512f015c5121a700511b706f511544f25111dc5d511023f5510f05c3510302ff50f0732350e4b6ff50df4e8a50db4b96508ece465071cd61506b04075063af64504acab94ff6684f4ff58a034fe99cd84fe584224fa054fb4f87eb1f4f4154564f3f09084f08f1d64ef2d06d4e9deab24e8672734e67560a4e1f23004e1d40bb4e17951f4e0dbc164dfc22b04dd713ec4d7224184cf3a6284ccf06594cc7cd614cc417924c770c314c275ed6
  | 6, 10 => 0x605c66cc5ff822a25fe86d305fe44eb05eb267af5e9ec8ac5e58585f5e34b85c5df684785ddaef795dd006335dc7966e5dae20ab5d73e6065d68cb145d5db0445d251d9a5d011f1d5cf08ee25cbf78c15c87b1925bf093045be846495b7f44985b68451a5b59931a5b4ded315ad8c8525a99262a5a7e8f6a5a70b92d5a6d8c935a5ce53b5a5449ff5a3b8b315a3b399e5a144d695a12fd7859bf59a75990846c598fbc5d598f714959852fc0598100db5958313d5949e3fe591dd1895904dca158f941bc58f4c71158f21bcf58dd5fc058d0eeea58902213583fa29e58031bdf57b8a32957b5f730572e21c0568a6c7456120ec855f7db23558f9647551adc29
  | 6, 11 => 0x6ba331056b42a0846b2a8b666b2551fe6ae485cb6acbee926ac496016a592c6b6a509f886935e58e68bc13b468b32052685015a16837aed267eee85b67d0cec26766faba6715fab067046a8266f7ca1166dd966c66db03fe66d58177665eb0ee6643cde76633f6ab662cac4b661b1190660d30a96600447b65ebe31265ab04e7657e382f657ce48264ee17b564c170e464bbb8e56476d770645fe8bb645bf5f1643343a3642bff22640a2d7d63fe805e63a47331637e0c0a6364e489633c4776632e1c5e62d1ebf662cb243d6292f2b2628e47cb624bb1a7620db4b9620b2f7761d03b1d61aedb276160648160efae8f60911c0d6078db0660769a716063f394
  | 6, 12 => 0x7943dfb878a3cfd778900869781e7f01780ea7c577f4742077e6f05c77e434ec77d759c877b655c676fa133376e4448976b3a45a7651888a76320aac762fc3d7760da77475a9ceb2755c9562753af60b74f7ed1c74374d4c742928bf740208b673fea73173ee34c4737c8a957374cea67336ac8b7332d73f731eda2873151e0e72d7a69572c2b7ec7252fbdc723ea4ae72358e0872247109719707dd70f01f9870c4b87b70acbb73706cd4c270561bff704bff767020e1b46ffea2da6ff9b44b6fd808fd6fb6bc5c6fa35e516fa1acd96f6a38ad6f118e4f6e5dadd46e2d43926e01e2966da5c4106d8fa9a36cec849a6cb3a3c46c7176086be61a636bb761ee
  | 6, 13 => 0x864426f98538e82284b257af847d0db2844f9f5d844c0f438445193b843ef72283bb0f4a83ae1ad4834713e68326231f82ff2f4d82fe3afb82bd196b82864952826173de8259b63b82408e488213795681f9508681e3a10981d4656581c5b8d981ac4a31817c5df38177be2181622a4e8161a7aa811fdb7680d0ba9e802b286e80191136800510e47ff000777fcd1dba7fc2600b7f9023447f7038d77f5605327f350b307ee53f727ee4d6c27e94519d7e7381b17e6c312f7e0eb4627df95a5e7dc32fa37d5ce94a7d00e7ef7ca69fac7c6505f17c33dd857c19a9e07bbb19297ba225a87b91a4937aa86fcc7a219b9079d7151279a9aa4a797f7b0479479c0b
  | 6, 14 => 0x92ecd1f792cb128b92a7c53292290c649216c31f91f3c25091e26bf691c78775917d255f915346289130b64c90f2f63790dd504e907c2c5d9070db0e904e32cb9046e24990358bef8fed9ede8fe299508fd40b788fc48abd8f79c49e8e8ec9a98e8002748e5f6e9e8db30e2f8d7e17158d7cd6c28d3c04378d324eec8d27fdf38d181b478d0c5e4b8cef5f288cd92be78cd3226d8ca63a048c3c2fb68c2c90108c0914c78ad5df288a9a18e28a48787389bdf48489a953ca8963fdcf89334fc089199d95889b986c888e55748888894a886248c0885206a287ce24e9878a2821876a4c27873d0fd386c7693786bec05386a744eb86a5269b869fa3cb869e489e
  | 6, 15 => 0xa253a5c9a1f60964a0ae3864a0697ac3a049fce5a03a1fb8a0219d52a01fec13a00529b49ff26b249f58c82f9f3e948a9ef2cc619ec230879e7de89b9e5b66339e4535259e3a46d59dfdb56e9de48b7b9d5f94499d5724a69cf67fef9ce58e6e9c9cae909c7c8fbd9c4d80419b6e47199b2825a99aefce899ac5675c9a6349f39a0c8ab399822ae69881f605985d682b9809289697e340d897b975b896dc162696b27d6696abab5c966c73ef9661eed3960395d295e48c8295e479a59588cbee955540319553dd509500d32594e071fd94846071945ca84394589eef9421f153941096f694076be993fb6a3193f9467d93be522393526f3b9339a36f92fa8c90
  | 6, 16 => 0xadbf038cadab2812ad421112ad3aa846ad2c08caad02d6c3ace8a31eacd804f3acd132e9ac7ab12cac668bd5ac159f73ac080036ab43511bab367274ab07f9e6aaf62602aa7c0b73aa761d01aa5c0cdcaa20f1bea9c970e6a982d078a96ded2ca9125984a88d2e80a8865c76a872fadba81d6156a8114c97a7fd14e3a7de46eca7b2b2cda6ef3d5ca6d49d13a6cc5421a6bd2373a6a2efcea65d0e3ea620a2c1a5e2e6eba5d61b4ba5bbe7a6a590d97da579d499a5200d56a4c78311a49c6d1ea4731320a45d24cda403bd7ea3d546d7a3d3068fa3bd1d10a3a2e96ba3a2d0b4a3a134f1a3918f0ea3851ee3a367dc5aa357d679a33da2d4a2af4417a256dd77
  | 6, 17 => 0xc3189b2fc30edb0ec281578ac23617aec19c88bbc0ae98b9c079e10cbf6bcf89bef1a836be4b4200bde55ccdbd267ae5bccbde5bbcb645d6bc67f6b4bc0ba040ba771e1aba422cd9ba2e0454b9ebfdb1b9c85841b98d63e7b96ed453b944b85ab85d6095b85b74f8b851543fb811e7cab769d91fb709b421b6f53a3bb6ddcee3b6a47438b6771e38b6707d92b641de2cb62d0e28b5a15a81b57d81ceb56e4836b56a2eecb5235ed0b46d76a1b447f6ffb3fcfd5fb3e76adeb3bd4ee5b38a39eab364f025b2e726b7b27a3af9b2700c93b26de025b2004ac7b1b76952b178269cb15f6a55b0c206e9b0c1001eb0ba74b7b036174daec03f88aea05b15ae6850a1
  | 6, 18 => 0xd97419bcd963c6d5d9389a88d8f9f269d815588dd7b14979d763fc86d7206d2bd716298ad7063986d6d4288ed5380b30d51dd78bd47dc2bed4000b47d3bfc96cd3ba7b44d385df65d314de09d23d5e24d205bed3d11b23bdd1111f91d0fc2de3d0497d39cffad924cec8c12bce910266ce65d4aecdd50f49cc7d14fdcc282f42cc17f295cc0d558bcb537bd2cac5a77dca32c202ca07ebd5c96698fec94157b6c92a4845c9185e8ac8e81ee0c8a44a30c835e9dbc7dd8fa6c773e526c771409ec7363f16c6e3dc45c5fd56d4c5e1f439c5c186a4c5bae778c5095a34c4f721e5c4ef268fc4b08177c4936ad8c4808260c3acbcdac35d5a16c34439f8c3290eb3
  | 6, 19 => 0xfc5995e8facc4f0efa742401fa5cabccf8b3c900f7c304c5f75bdc30f6bcca24f6188efdf5f27350f5aefc29f2ce1ae3f2cbd76ff267f812f1bad456f11cb509efc446e5ef214c6dee3cbdfaee15e144edc0be9cec8fddf3ec5d05b9ebda14b7ebd3e294eb7fcdddeb0f6215eac79de7e9e6352ee975e829e9594b01e91e897be8e0eaa0e8395527e80e2744e710440ae67fe8ede5f86468e5b39936e59b5ebbe5812b16e4ca511fe42d37bfe3ee7eb4e3d44b0fe38c79e8e2242e53e21cc6e4e21b80ede182df57e04682aedf984150de5e01b9de2b20fddd4f0d29dbc358c1db9018d5db6b439edad8dbffda109af5d9ff639dd9ad7b1ed99d9163d982e1a3
  | 6, 20 => 0xffce7561ff9dbde6ff368ec1fce345a5
  | 7, 0 => 0x21a2a1cf2182bb76216efda0216887d120fda0a32086d3651dfa6d7e1c29bcc41c0f70781b9eba861b6867671afb6b131af7b17519f1da7f19d0e52b198658c9194ad16e17fe875e17a9b9cb176dd38516d8e31016bdbeac16b1e06816ad550e16340d931617511115ef63bb15c82aab15704800153da8bc15050061146a710a14697dc013c367f913c0a56113a671bc12c3ee3b12bc9db91249c6e811d60545110cd5c31065ccb20ffabc5e0ff292320fa80a5c0c9f2b6c0c21f22c0b063f8a0b0410e40a5f36790a5e13fe079c5f810728131f06f55670064e77b9046f0bf6044a20d502f294c302c8ced002801eab01e5f4470138461700c30f6700340466
  | 7, 1 => 0x4e181c254a47c5f8459eca234560d26642761fdd4263661941ebf2ed400fa5843fb932903e3416ee3d7dfc4c3d08c2323c61b9213c031f573baaec023abf37753aa4f89138ecd9a837fe1d8c37f33d3e37b848e434b409c8347e308a33d40a2333531ba13348c15e3312632532abd2bd3262073831e2157731c0a4733135faf8300f6a4c2f7892332f542f782dcbb22c2c2660292bff91442b5888332b02e9f02afc17e62a6e16e52a54025c2932dee3288ab1cb284bd6bb27e3a8ba27486ede273d3e8126f831bc269ef6b4267978ee2632d88025dd97ca25cd91e924cc98e72485f879246f6b23246780ac22df363322afdb282249aae022166f9821ce839f
  | 7, 2 => 0x8fd40b788f4bdbac8d4a33348c643e1c8c5f2bff8be3d87c890ad4c187e8588e86b568b9868bd03b861e251485a2471884690da0838c081b8322b60d8186991e811e803b80df900d80b30460804ac9297fb17ead7f5901157e049ea67df95a5e7dc654b37cd87af27b2b9aeb7a847ae579ebcb4579d197a0783eeb3e7824b79977cdffa4744373fa71ec330e71c7696b71368d1d704b57ba6e5d89626e4fd0276cbd7d796beba3996b70d9b56b56a6106abf77966a06ef5d68ed19c968111a2b66643a246499e9c35c8656655a2704e95996289b58abad4b582448a857e3e8db57adc6a0551d18f754e58f1d5496da9853d161ef5246f9234fa2ce184e90445f
  | 7, 3 => 0xff53ef57ff1c5b1cfee96144fea998f5fbe6740bfadd1be6fa943a71f912e86cf8c743faf0bb180beeae1299ed2c5104ece08e9deb33ae96e5da9ff9e114841cde659d0dcfb3a3efc94d6c4fc7b087dac220b0d7c12d841fc0aa4293c04e530abfd22cbebfb70f65bc5f6c20bc45387bba771e1aba154586b944f33eb7ee5f6eb33e5d05b14e5d99b0c76fdfaf45221caeadde77ad529066ad08d041ace6fe9cac2e5e41aaad0c3caa84bb06a96ded2ca711897ba65d0e3ea5e2e6eba3bd1d10a26fc25aa2103d09a13b8999a0c687f29eb9b91a9adf2fac9a0bd27b99ecf51499324fa59661eed39599bee094777ece92c0bb259224df678ffb421a
  | 8, 0 => 0xfc6186b5fab4a6aeede69525ba2e0454a5e2e6eba3f876e6963660d13ed527901249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x469184080050085018c050aa800a072008010043085301000000000000c0000040120800000011a0710200000404842040a9aa0910a802000010123081000800244298080000230842046a90a090828020051500214c04000019203102000003248c204ca88009082803953001230500400000000000380041430853010000000000000000000000000c0000000000010000000048100000000000c2000043100214c04002a920031808000021002204000008610a4080005085038c040000118011020000000040100
  | 1 => 0x182600146020005900214c040026922261808000020406204000000501c408000000e00880400001024610200151008063010009a0910a602000504d028c0400002022410200000008062010001407004602000001221081000000a2051020000043081204000aa0609860200000020288040008820031808004d3100230100000000000120000000000020002aa0042980e500504840401000004211840800000c8018810000011a421020000000000005000002401c40994304123010040000108051020000000000004
  | 2 => 0x9a260146020000090018810006a10a01180800000180a2040001c4800c6020021402018c0400a810a07180800050484030100000091184080000806028c0400428a001180800002040a204002984280c602000004d21480400002004290080095140023010002a0910a602000440e018c0400001180510200000314c4204002906880c602000001220481000001a205102000851040630100000488044020024402018c04000012007102000150180a301000002811a4080004410038c04000011a05102000c130006301
  | 3 => 0x1a8208806020021505304c04000021842900800854108d3010000062014408000590c214c0400a800c051808000041009204000000000000200000812108100000024429008004c0484d30100000001082080005412134c04004a98801180800000380a204000008211a4080013500214c04000000c07102000854004d301000002801c402000504d018c04004281c0118080095130063010001c03014602000180e008c04000000005080000000004c10800000030144020000081214810000020840902000002300e204
  | 4 => 0x1a24280c6020021450038c04000a21a4298080000214062010010a860826020000000234410000000003082000002040e2040002c620046020010440028c04000002005102000d410406301001a8208146020000000230410006002460980800001344c20100000428044080000000008400000a09a26180800c1048c0301000128010a6020000091038804000012003100800002140620400000429184080000085210810000112003180800000000a104001a820804602000000020441c0000102629020000024406201
  | 5 => 0x2900880c6020025404038c04000010a011008009510006301002928010a602000000e00881000001a024902000850140e301000006810a408000000e0188100001024429808010c04885301000002601c40200000c4008810000001403102000911344c3010002c8009a6020025440008c040062a1842980800d50488530100000050044080001812214c04000000c0110200095048853010008242804602000010c024810000b12226180800951400e30100082428806020014450008c0400a2a184298080000000c4108
  | 6 => 0x1a260080602005440c130c0400a810a01180800c1214c03010000028014408000010c02881000a218260180800003140a204000002600c402000008513080400001026210200000104402010010a0908260200000c50188100068a1842980800000000e1040018a090986020004500214c0400a009a2618080095340403010000024908408000000e018804002890a601808005530006301001200100c602000010d204810000b0a001180800d1038063010012a821826020005891100c04004aa0846980800002140a201
  | 7 => 0x10a202000005100880400001a003100800001440e201000000701440200000911008040000000030808000004006201000004091a40800000d101880400001a001100800002140e201000000000420800000c000880400001222610080000000c8104000000000a2080000000028404000020860900800003004020100000628044020000005038804000010a26900800004004d20100000280044020000085104804000009a0310080000000811040000062804408005250c214c0400a800a07180800002140a204
  | 8 => 0x48980402000008d01880400000242010080000424c1201000000018a2080000081214804000002203100800000004c101000002801c408000000203880400001920110080000214c1201000000201c402000004001880400000246090080000304c02010000009102402000010c104804000000062082000003440220100000000902080000010038804000000001080800001340e201000000001a20800000c0018804000000020080800003000a20100000268144020000000214410000021a42900800000004d104
  | 9 => 0x481c4020000091018810000020840900800000000910400000001922080000081008804000000020880800004048520100000608044020000012234804000020a60900800004108d201000006888040200000d010080400001820310080000000c11090000000098208000004c028804000010a201008000043081201000002080c4020000100234804000010a60100800003040a2010000026898408000005130080400001880110080000104022010000020814402000008d03880400001020310080000048c0201
  | 10 => 0xd101000000018220200000003004040000000070808000000081101000000009a202000000023440400000242090080000104852010000006818402000001213480400001a2031020000021006204000006200c40800000c4210810000008001100800001000a201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x486430170b054281309044200f070281a010602c1409048200407030140803010040000
  | 4, 1 => 0x120a40e241409c0e24130944809118284022108803e02058283c0b0e828121c0686c141a
  | 5, 0 => 0x158e4702a1b8804836150a86a34188246608150c86230150bc5c2a068b4582a158a8160d
  | 5, 1 => 0xd92892481a028162a238248c2a228a888432106c822a200fc6237040f87a3c1d8e8481b
  | 5, 2 => 0x2c944b0342b958685306954a8532914454502793c361b05034962a229389a2a2606c324b
  | 5, 3 => 0x351a4c66833998ca3732090c66230980565f2e0a8bc4d1582c485d1693cb85b27854925a
  | 5, 4 => 0x121ccee763a8349e200f800920d2a1d0e60a121c8400738950e01b3198c406f371b4d86b
  | 5, 5 => 0x408a82a0940128fe7e2e1f4547c1e0e41a090a8a8167b3d06cf2242798c56781806cec00
  | 5, 6 => 0xd8284275101450c203813d0a4d248203e7542a10ec24188c4922a0f98d068231928c639
  | 5, 7 => 0x101dc067d47234ea8c0508c1a074595d1400068403c4c44a20400a439e454242782ca21b
  | 5, 8 => 0x4a02816933085898920524448082f034369015034542a101004e7312970120c479343015
  | 5, 9 => 0x1502c940d3e968362a29994a23001a14600d0fa44ee394b0a85689152540e64048ac1a64
  | 5, 10 => 0x1526cc80a10151342645928481c3b07c2254160a856100d881320d0688410694c0912e5d
  | 5, 11 => 0x4306d38a3069f5442a3b8a8462405a84562306891409f0d8853c9d24a61209c180a86221
  | 5, 12 => 0x369f4488449248543106a384c3006aad54243795d523154130b82b53a98548930a954843
  | 5, 13 => 0x39a54b818578603c0d1002842a05505816ae120a8a84506a48ea0756879582a10084f20b
  | 5, 14 => 0x58a8ec2a15248482444ad454162489cee245a2cc3624322c88ab11004040b0002200427
  | 5, 15 => 0x5d8a854842b285743c152e4deb8028a958b7122b43683042ac544a47144f4940d9d8a2b6
  | 5, 16 => 0x588086242f034a22b0b0357c4a1c880b84515248f41b330ccfaad5e9f4540d5e1bc420b
  | 5, 17 => 0x121d8002a1889cea751001c1a2444a74ea346115c542006ad84c626088c5464602fc380b
  | 5, 18 => 0x64b20f4c7569d848c61807020036286130510191d882b2f30cf4542a0a8362b0b1cc480d
  | 5, 19 => 0x6786c68ce0b02d6a21150a99a2415008b8cc15a981a926587c081c1e3291c4d069283c0a
  | 5, 20 => 0x1a061a2665e808b8d0330cc364e1583492562a06d0c3c0f1182c441a25440233d2d41a7a
  | 5, 21 => 0x5526ca8771583404d50518c122a50350d6aa0e0a8c2b5471f508b619b4c3cd22609c1a18
  | 5, 22 => 0x388016776c0b892052a35d8e6305034a29825150ac5c0d8a87e092a0a8ee2a318a958d6
  | 5, 23 => 0x6e931b8406da24c8da31034482a582d8408901211087512364782315080c22424aa82c85
  | 5, 24 => 0x49144ea2425380949c3b37c1a6e10168a8630d9718e5e4497112090d9d8c6de05150a845
  | 5, 25 => 0x1e041c60b06a485ce20382c1a9c420e5c2aa102a9562005815380a2e27d380b120817a84
  | 5, 26 => 0xa875100a8a8113a82cee6344a802c20
  | 6, 0 => 0x75265ac0d7486c681b721dc54e8068e9ce890d9f448d010399ca992a1dc56514486cdee4
  | 6, 1 => 0x12268406306a681a987818dc8ef18945dced5e83448ec4d0acee0d15880fa92720a9d6e8
  | 6, 2 => 0x3bb28de243bbd4482b1503440f43824040c639834487542081e690790a830f139a64e624
  | 6, 3 => 0x7c34194e415945ee3431b91d20b7906cee203982c1a24153a5ecf135928ee840d9d53224
  | 6, 4 => 0x4cbf1f6701d3e9240d74be1f2f93bb9056926a09054241a1f5d22b068a8562b723e4540b
  | 6, 5 => 0x2908114d072145c80d15035e2511018c16bd05bfdfc2a43080a2f63a835fa993582c1a2b
  | 6, 6 => 0x829d6087528bccee3c4203538f93ab941a771040ce702103e9dc9c15034a20d2e405ff00
  | 6, 7 => 0x6a430ca510b0aa168010080370a849d610754d0901a997a34124203b944ead43b9520f06
  | 6, 8 => 0x31a10370e06bf8923a15b90c6733b9cc48891541a08f942351e70d421cc4077152693424
  | 6, 9 => 0x28a4908243ab9054ff151d624774218cc62a29354142a05c45a11010351ccff150ac550f
  | 6, 10 => 0x3a8e90c5105c5048891a0b9dc753a8810873854384034420a8a2734d44ceed2069d45451
  | 6, 11 => 0x100822cbd150a8fa8e4ca25249212144487343248fb153b328a8fa06a6454fb74834568a
  | 6, 12 => 0x10465a9024d46220f64c835c834150b92051723f464e4152601a2406c5e2075288345409
  | 6, 13 => 0x42265b11b4206df073358ac1a890686da9184217a349c3a928c2868b0a81a0710329f690
  | 6, 14 => 0x8f1d440d012264fa7705c75129228c38542a8dbe8c6bd8e0a854fd45225dce41003448d0
  | 6, 15 => 0x5880362a15a11390142248e61b9047ca28042329f6e44e0900e5112434160b3b9dcda9a
  | 6, 16 => 0x93412169892890ee9928c91087715034eb0628995080d4e02da07306c8e3473913901b21
  | 6, 17 => 0x5c50549c120001a2b151cc55188134054f1068348f28423a1f9272634134806d8a81b0d
  | 6, 18 => 0x76890547715270549901bd1082042438ee204e0a81a1b8089132701503436d494a644076
  | 6, 19 => 0x8d02d252b91a481abd0dc0a582073342571b423d5a0bd95399c899101f5082a8ea641a1b
  | 6, 20 => 0x59c02360d05c650d1442080b8d00dcc4fafa9809124ea860d25e0d4c9dc48246bcb8d72d
  | 6, 21 => 0xd891081b05a10490d78ba0da2b153ea1a20724391424493a0549278a8041330697a642a
  | 6, 22 => 0x120a8402b152f5f42068398547d1040938fd10025082b3e8f056204226924921011dfa0d
  | 6, 23 => 0x68e8ef1c30a65e337319f5087d42390ef3678b426a341739267341e0341ad03ba64fb1e
  | 6, 24 => 0x440ae0a2a2889054847fc6cee8078a490c3c422f4540d9c090371d06858402a15bc5e075
  | 6, 25 => 0x7324840541509054e49d928ee209d270a2201a11c8ed07a880542a068ac542b01c02720d
  | 6, 26 => 0x17224553512340682e5ebfde2604c8b8562e15bcc1a84104c6501b5e8341b3c884bcee0d
  | 6, 27 => 0x68425c09a0dbb848731d2f4ee2a9ea125e4a1a24a1a2a42264a8d6100a91c2406af41b0d
  | 6, 28 => 0x17080573f449f495108c43a21190f834413e06c6642187cc40c6114cb90401b4cc41240b
  | 6, 29 => 0x4c9f4b8bd8d98c68e81d3e4c6e415af5ec84318d1a80d31a41eabd44bc9f3374e080686b
  | 6, 30 => 0xa14e108e4681dc5c84a0ce8ee635e8a8549c77080ef4026350d6637ca1248204201d329c
  | 6, 31 => 0x1218dc89c28c1a050406c426328319dc1a991013100d07c86c554340224a2549ba022020
  | 6, 32 => 0x36c38550c1a0b841023bcae462a1206108bd058a9382a153e4c744069dd085c653ec929c
  | 6, 33 => 0x8824040e4104c651139f8368a8106c09cd1644891122b752f468206844a43407f264de9c
  | 6, 34 => 0x44a7016d03986c42778703416d006c7e1c73a3410551b42271c88422c311336421ee202a
  | 6, 35 => 0x3a8b9088401a0054203a8801a4c4e210541644bd84084119c21b0e05ba51302150a9fa0b
  | 6, 36 => 0x3b9de5347068901afc15091cc20474387420398924c0d0b4bd012942418e70c39c961c34
  | 6, 37 => 0x8dc981b11420863e34680ba62d7973cc4c1b3b881c93c85880482a4c9d4369aa4271089c
  | 6, 38 => 0x318e81ae4153d5c834174344034170a9080b4941e6473154452549420ea1a074c88108b3
  | 6, 39 => 0x1d1d5fe2a151dcc6e45b0a8c71b403e416e4250a8ef201d1dc54843a86c54ff1d0d04884
  | 6, 40 => 0x5b0a90884
  | 7, 0 => 0x773fdf2ee103b9dcffa63fc40ff84d3a9a203b881f34c103fc3620724e5082a84d2e9424
  | 7, 1 => 0x103e5feeea78ae9a1b1008041181053273097fbfc369a15529f30510530480b7f9ddf34c
  | 7, 2 => 0xa553df34f9c8804077a6541ff09a64e5ff091021272ff3ba669aff3bc1636ffa7082954f
  | 7, 3 => 0x10462131ba74629e24a7409322010342373939bfc54204253a0518a7a4a04203b8ae9e20
  | 7, 4 => 0x82a66a073848820a2084c25f2ee9cb41ff0984880167384cbe94ff8c4269f4ba6b40549a
  | 7, 5 => 0x424141b4e7ca64e6f97c835080d06c25c8209c8820ad08488212997cc160b097cbb9f2ee
  | 7, 6 => 0x12082130d7f8829d391539109091043440777c835f27715d3a9d3942539f2997c9ce12ee
  | 7, 7 => 0x3e440ff3b891f2e4423fdf34d8dbe5f277103e61b4f06ce69d4d7f82c40f977080414a
  | 8, 0 => 0x3b9dcee203b9dcee77101dc4077
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 8 s ws hint
  | 2 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 5 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 6 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 8 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 9 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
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
private theorem z4_176 : ∀ i, 176 ≤ i → i < 185 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 176 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 185 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176))))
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
private theorem z5_800 : ∀ i, 800 ≤ i → i < 815 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 800 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 815 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))))) (range_split (range_split (range_split (range_split z5_400 (range_split z5_416 z5_432)) (range_split z5_448 (range_split z5_464 z5_480))) (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592)))) (range_split (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688))) (range_split (range_split z5_704 (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 z5_800))))))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 768 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 780 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 173 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 173 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 14 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (3689356544820902602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126410__k11_aux

theorem PEqualNP.Outside.V_meta_126410__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689356544820902602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689356544820902602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126410__k11_aux.upper, PEqualNP.Outside.V_meta_126410__k11_aux.lower⟩
