import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100702__k11_aux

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

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffcc0088000000ffffcc0088000000ffffcc0088000000ffffcc0088000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xee00ee00ee00ee008800000088000000ee00ee00ee00ee008800000088000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfef0fef0fef0fef08800000088000000fef0fef0fef0fef08800000088000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfef0fef0fef0fef0cc00cc0000000000fef0fef0fef0fef0cc00cc0000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffee00ee00ee00ffffcc0088000000ffffee00ee00ee00ffffcc0088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffef0fef0fef0ffffcc0088000000fffffef0fef0fef0ffffcc0088000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_59
def pairsG : List (Nat × Nat) := [(10, 42), (11, 27), (11, 43), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (32, 48), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (40, 42), (40, 56), (41, 43), (41, 57)]
def r1sG : List Nat := [10, 11, 11, 16, 17, 18, 19, 19, 24, 25, 25, 26, 26, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41]
def r2sG : List Nat := [42, 27, 43, 48, 49, 50, 27, 51, 56, 27, 57, 27, 58, 48, 49, 42, 50, 43, 51, 42, 56, 43, 57]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38564697680432, 38530472161322]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2a0f166e
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f00c0c0c0c0c0c0c0cf0f0f0f00000000f0f00000f0f0000c000c000c000c00a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f838798e7ffc000007fe000c03e646d6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d4fa3af9ae7ffeb7b55ffe954d23e64ed6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_91
def pairsG : List (Nat × Nat) := [(9, 73), (10, 74), (11, 27), (11, 75), (19, 27), (25, 27), (25, 89), (26, 27), (26, 90), (65, 73), (66, 74), (67, 75), (72, 73), (72, 74), (81, 89), (82, 90), (83, 91), (88, 89), (88, 90)]
def r1sG : List Nat := [9, 10, 11, 11, 19, 25, 25, 26, 26, 65, 66, 67, 72, 72, 81, 82, 83, 88, 88]
def r2sG : List Nat := [73, 74, 27, 75, 27, 27, 89, 27, 90, 73, 74, 75, 73, 74, 89, 90, 91, 89, 90]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [96864835422793, 96804689103178]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f0c63de63678a53effe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f4fffff6b6f9ad7efff4b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (10, 74), (11, 27), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (19, 27), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (25, 27), (25, 89), (26, 27), (26, 90), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (64, 68), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (72, 73), (72, 74), (72, 76), (80, 84), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91), (88, 89), (88, 90), (88, 92)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 11, 11, 12, 13, 14, 15, 15, 19, 20, 21, 22, 23, 23, 25, 25, 26, 26, 28, 29, 29, 30, 30, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88]
def r2sG : List Nat := [68, 69, 70, 71, 73, 74, 27, 75, 76, 77, 78, 31, 79, 27, 84, 85, 86, 31, 87, 27, 89, 27, 90, 92, 31, 93, 31, 94, 68, 69, 73, 70, 74, 71, 75, 73, 74, 76, 84, 85, 89, 86, 90, 87, 91, 89, 90, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [33111384148251, 96821936079946, 96804705880649, 73732091237449, 89185383564873, 96821936081226]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa02d5e517ca6007f6b491cd2
  | 6, 0 => 0xb6d73b30981c673a83d52acc771f1b10755dd77028ca70c60c971c4e02205305
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000cc00cc0000000000cc00cc00aa00aa0000000000aa00aa00ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaa0000ffffffff0000000000000000
  | 0, 1 => 0x5555555500000000555555550000000000000000ffffffffffffffff00000000ffff000000ff00ff0000000000ff00ffaaaa000000000000aaaa0000ff00000000000000ff000000ff00ff0000000000ff000000aaaaaaaa00000000aaaaaaaa
  | 0, 2 => 0xffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x24624014e33140a4188205
  | 6, 0, 0 => 0x20c488018e4189e0671c831219a418900638c486018831216063906640188a189006
  | 7, 0, 0 => 0xe4189006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00fffe00000000c601ce0000003181ad0e0380ff81ff000000f87df0f1e078c673cec1986631ea000fffff0000000
  | 0, 1 => 0xe6799ce1452500000fffffffffffffffe0001fc7f007e00f1980031ea000e0000ff80000e0380ff800001986631ebada
  | 0, 2 => 0x3ff0001fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00fffe84054150d6a3ce0310c473a3ad0f53d4ffa3ff08ae2bf87df0f5e178d6f3cec398e673ebadafffffad5d7bf
  | 0, 1 => 0xc67198c145250000052a2840ffffffffffff0ac2b005c00f3980073ea840f5000ffa2840f53d4ffa3ff0398e673ebada
  | 0, 2 => 0x3ff00017bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa7043c7682045feb6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (34, 42), (35, 43), (36, 100), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 42), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (64, 68), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (72, 73), (72, 74), (72, 76), (96, 100), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (104, 105), (104, 106), (104, 108)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 15, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 44, 44, 45, 45, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72, 96, 97, 97, 98, 98, 99, 99, 104, 104, 104]
def r2sG : List Nat := [68, 69, 70, 71, 73, 42, 74, 43, 75, 76, 77, 46, 78, 47, 79, 42, 43, 100, 101, 46, 102, 47, 103, 42, 43, 105, 46, 108, 47, 109, 68, 69, 73, 70, 74, 71, 75, 73, 74, 76, 100, 101, 105, 102, 106, 103, 107, 105, 106, 108]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [108916732740682, 114414393567818, 109045581759561]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00fffe000380e03f807ff000000f1f9f83c781e0079f9ec19866cd95966bffffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00fffea283d4f53fa9fff08ae2bf1f9f83d785e15f9f9ec398e6cd95966bffffea56575f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 73), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (24, 56), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (32, 48), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (40, 42), (40, 56), (41, 43), (41, 57), (41, 105), (65, 73), (66, 74), (67, 75), (72, 73), (72, 74), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (88, 120), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [9, 10, 10, 11, 11, 11, 16, 17, 18, 19, 19, 24, 25, 25, 25, 26, 26, 26, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41, 41, 65, 66, 67, 72, 72, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88, 96, 97, 97, 98, 98, 99, 99, 104, 104, 104]
def r2sG : List Nat := [73, 42, 74, 27, 43, 75, 48, 49, 50, 27, 51, 56, 27, 57, 89, 27, 58, 90, 48, 49, 42, 50, 43, 51, 42, 56, 43, 57, 105, 73, 74, 75, 73, 74, 112, 89, 113, 90, 114, 91, 115, 89, 90, 120, 112, 105, 113, 106, 114, 107, 115, 105, 106, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [109208319765040, 96864835422793, 45127642591274, 27535725965339, 12452773900315, 12521226973226, 96804689103178, 109208320809776, 28696157694491]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 15
  | 6 => 76
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff5f1f47f859bdfeee5bf29bdb0e36d4d84e51b6d247e3feb9dd3565b34946bf821714f27c95600c77ddf8375a82bd514ecc4c1a1afb84161a4d8ee4
  | 6, 0 => 0xccdeb539c7c87d5dc5a0cef4c2e0e9d6bcde4446bad819c4bac0a27fba12d2b8b82792ccb37edee2b253132daf932e0fae29c769a98cc057a8d83e359edcd3239e5d4a479adc0ba2998fa1109662dc6192fbb26a8c6510fe84574ada833c3f8a821714f27ea131737dacd9be7d0f120e7c11cded7a82c5b9791755377373bd03720d57356dc9294062b20a1862551e8661c9809d5ebc9a965a504900595bf14b579063e2500367114f22d4904364df5e435caf9d42d9417541e4e9c03db772c03cf7e42b3a6bb22337abcd053341d9a731c799aa291c484a2630013826112873202033551f5beff41d4e9dc518a6fbb815e7169a06381e05012ff42d006bb0cc
  | 6, 1 => 0xfb3c217ef6b6c764f3ef82caf36f0619ee0e3d00e9f1b767e2876e71d80c29a9d6a3fba0cf9e9a57ce0e5e46cd1a0691
  | 7, 0 => 0xe388f41bdaef8eb2da6193ead717d1f4cd1a0691c8bc1351b9cc4acab313b80ca097e2039c90aff190717f2f8dcd670d8048d7967dacd9be61c9809d60d528e860128e285ae762a9595bf14b569c0c2d4b992bdd41e4e9c0418bafcc3f074be339f6e67134901c9631d42deb2a4cf9df2748436a23b408a9202033551a1e1dce0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe000e000e000e000e000e000e000e008080808080808080808080808080808f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a30f030f030f030f030f030f030f030ff000f000f000f000000000000000000
  | 0, 1 => 0xa080a080a080a080a080a080a080a08c080c080c080c080c080c080c080c08f0c0f0c0f0c0f0c0000000000000000a000a000a000a000a000a000a000a0000000000f0f0f0f000000000f0f0f0f50f050f050f050f050f050f050f050fc000c000c000c000c000c000c000c000000f0f00000f0f00000f0f00000f0f
  | 0, 2 => 0xf000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a00000a0a00003030303030303030303030303030303c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00f000f000f000f000f000f000f000f50505050505050505050505050505050000000000000000f0f0f0f0f0f0f0f
  | 0, 3 => 0xf000f000f000f00f000f000f000f000c000c000c000c00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0f0f0f0f000f000f000f000f5000500050005000500050005000500f0f00000f0000000f0f00000f000000c0c0c0c0c0c0c0c0c000c000c000c00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 0, 4 => 0xf0000000f0000000f0000000f000000c0c0c0c0c000c000c0c0c0c0c000c00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f00000c0c00000f0f00000c0c0000c0c0c000c0c0c000c0c0c000c0c0c00a0a0a0a0a000a000a0a0a0a0a000a00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aa0a00000a0a00000a0a00000a0a0000
  | 0, 5 => 0x3000300030003000300030003000300a0a0a0a0a0a0a0a0a000a000a000a00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cc0c00000c0c00000c0c00000c0c0000a0a0a000a0a0a000a0a0a000a0a0a00a0a0a0a0a0a0a0a0808080808080808c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff0f0f000f0f0f000f0f0f000f0f0f00
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f0f0f0f0f0f0f000f000f000f00f0f00000a0a00000f0f00000a0a0000
  | 0, 7 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c944054040c9314424c205510324c01432422c0510324f15440cc045510338c15440c93055103242354324c2c5510324a154424220051031c615440c20405
  | 6, 0, 0 => 0x1035d1545610350c48560d40922c5611a5d408561035d428561035d90856103614305611750220061035c254561035d44c5610350908061035cc54560d70952c561035d4585610309548561035134856
  | 6, 0, 1 => 0x1035df502610351e085610374908561035d409c61035c9085610351148561035c930561035d430560d72422c5610324230560d750c2c5610350271264045d40886103242485610350248561035d46c56
  | 6, 0, 2 => 0x1035e6085610350248061035c204564040d709561035ce085611709520561035e518561245d408560040c930551035c944561035d444561035e308561035d488561215d480561035c254060d75112c56
  | 6, 0, 3 => 0x4035d408b61035e9085611750c20565d40882c56103509305612d5ec08561035c908061035d4ac564040d409261035d4a8561035d430060d75022c0611409220561035d43c56103a4248561289d40856
  | 6, 0, 4 => 0x1305d408561031d408564040d751161035c2bc561035d4b85611751120560040c908054040d724261035d444064040d750c611724220561175022056
  | 7, 0, 0 => 0x35d408b15840d750244570040d409215b51035d408571035f450215c40dd5d408571035d408815c40d79d40857cc40d750215c40d75023057c840d750215c01035c254561035d409215c4a035d40857103c5750215c40d85d40857
  | 7, 0, 1 => 0x101035d4098011750220561380d750215c01035d40806dc40d750215c40d753608571035d424215c48435d408571035d408615c40d750280570040d751115801035c908560040d750215840d795408571035d409515c01035d43056
  | 7, 0, 2 => 0x40d752c0857e440d750215c4b435d40857
  | 8, 0, 0 => 0x1035d40856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x700fc0fc6018080c00638ffffff80000003ff0001ffc0000003ff0000fff0066198bcc876b9fffffffff1ff0780e0300000000
  | 0, 1 => 0x1806027301d8e46018080c3863efe3f8f00000000000001c007039003fff800ffffffffffe3ff8fc6000000000e00fbff003fffc003f
  | 0, 2 => 0xe0380c7c0fe0fc66198a0007680e1f87cfc31e304781e0c0f3873e1fc7f3f3f1dfe47f1fce0fc07c0e6799d0cde2518000001fffffff
  | 0, 3 => 0x7c0fe0ff80e030003803efe3f8f7fcffcfffffffe0fc07c0e0380c0c0e201800e000003f8001e0783000e00fbe6f9bbfcbfebf
  | 0, 4 => 0x3800000fe0007800000f3803e1f87e3f3efdefc001e000038700000780000e1cf8660001cc8703919bff2f32fffe40019800007680
  | 0, 5 => 0xe0380c7c01e00466198bc0070391e3ff303cffff8001e0000387000006607001dae466198a0c006381fc7f383fe1ffb80fff1f03ffff
  | 0, 6 => 0xfffffffff00003ffffffcc876b9ffc662fff1dae7fffffe0f3873efff80c7fffe0ffff1e0dfff873efffffffc0fe0fc0019800007680
  | 0, 7 => 0xfffff07fffff03fffffe003ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a9aaff54fc8fc6018084c09638ffffffc0090097ff9541ffd2dd2957ff02abfff20e6399bcc8f6b9b5ed74eab1b707aaeabf0024025
  | 0, 1 => 0x388e26f303d8e5685a2c5d3963efebfafc0090094a2289bc40f239001aaf800b48b75dd7643bf0dc64a128b154e48f9aa003f5500037
  | 0, 2 => 0xeabaaffd4fe8fce6399b888f6a9a1e874e831a305785e2c5f3973e3dcf76f3b3dfe45515400ac05c0c671990cdc2518000000ffdbfda
  | 0, 3 => 0x3d46e86baaeabf553d23ffebfafffcffcffffffff0ae45e5c230890c4c201a55ffc0aafffc85e178b154e48fbeefbbffdbfebf
  | 0, 4 => 0x803aa0280fe821785e2c5f3973e7f9feff7efdefe55df40aafbfc85e178b17ce5cf8e6399bcc8f6b9bdfff6fbbfffe4443980888f688
  | 0, 5 => 0xa0a824e801a004e6399bc40f239df7ffb3ffffff8505e000a39708398e66f323dae4e6399b4c0d6395f57db17fe5ffbfffffffffffff
  | 0, 6 => 0xfffffffffdb7dfffffffccaf6bdffef76fff7ffefffffff5f3d73fffffffffffffffffdf6dfffbffefffffffd4fe8fe55bdc0aadffc8
  | 0, 7 => 0xfffff07fffff6bffffffaafffed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
  | 5 => 4
  | 6 => 22
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe2876e71c30b9f6ca9da361e76db931a
  | 6, 0 => 0xfc45a9d0f2b78cc7dd4895a6d717d1f4c19369e0b9cc4acab71ac66cb486ad7c9a507bc58e901a0d8e2dc6118d855c83849e699d60d528e8569c0c2d53da3c654819b5bd3fbcc3832c3c2ef525f99cd31ff75add111c9154
  | 7, 0 => 0xce6c705ec8901368acf257f67d4e94aa5f6186d84e9cd5043a0d1654344d270617019fdc11d9147d01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100841008410084100
  | 6, 0 => 0x10000000000000000000000001000010000000000000000000000001000010000100000000008410000001000010000100000
  | 7, 0 => 0x100001000000000100001000010000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_91 roots_91 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 49), (18, 50), (19, 27), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 48), (33, 49), (34, 42), (34, 50), (35, 43), (35, 51), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 42), (40, 56), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 68), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (72, 73), (72, 74), (72, 76), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 90), (88, 92), (88, 120), (96, 100), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [4, 5, 6, 7, 9, 10, 10, 11, 11, 11, 12, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 65, 65, 66, 66, 67, 67, 72, 72, 72, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 88, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 104, 104, 104, 104]
def r2sG : List Nat := [68, 69, 70, 71, 73, 42, 74, 27, 43, 75, 76, 77, 46, 78, 31, 47, 79, 48, 49, 50, 27, 51, 52, 84, 53, 85, 54, 86, 31, 55, 87, 56, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 48, 49, 42, 50, 43, 51, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 42, 56, 43, 57, 105, 46, 60, 108, 47, 61, 109, 68, 69, 73, 70, 74, 71, 75, 73, 74, 76, 84, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 89, 90, 92, 120, 100, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 105, 106, 108, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [49602830740016, 96882082399305, 42946775363626, 33111384148251, 96822205498442, 107864063418160, 45437116367945, 33051522969627, 49542936080426, 96821936079946, 31951019454491, 41910678532394, 108916463326281, 49543929016362, 42979991169584, 91453395780937, 12520217588778, 45187604622896, 91384406819913, 91388701787210, 96821936081226]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 12
  | 6 => 140
  | 7 => 670
  | 8 => 521
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef937bf5e2369eb6c70ca1c4b65c77bca9b51236910879a95c80573b5719c5503fc0c60d2159b4e021483cfe1be1ab13
  | 6, 0 => 0x779c3eb175a14cd6757b25c372e207f471c0fdb4702fd9356eadc2756e7bcb706aebe5e5697a3cfc67a0e49763d50d456324eb3c62dfcbad60082fa85fe634e459dc7d0d58b8397f524ba468523d8d244ffc6e7e4992edfb46f2ac163da66a743d83a5a939ba90413701c37134dae8ce33d8c03e30d6b87e3017fb3d2e8c39872c46d5e12be2e7a72925a79c275e69d926ba059f25eb0a8d2595c2112586cdcc2563cb0c22acbd0720203be11f1404ab190586771904cf8e18b98a3215af0a03146de57c13d034a8139e3da3114a248a100e58180fdae5900c7a1ccd0b39fd0f0b2cbf290aa64aaa0a7453a509dd5c2c0808b1a807bde13b06e46e1a03eb20ac
  | 6, 1 => 0xe11d200cded09560db8943b5d4dca2e6d475a7c2d3b0dc81d07391b3cfeefff1cbdd043fcb21e7e3cb0b363bc876b70ac77fc5a7c5d69b55c5a4a450c3390253c310251fc214bec5c20cc40ec009b375c001035dbe74452dbe713730be297288bca63223b96108cfb59a7deab4ff888ab1c02771b11459f1b04f315cac756922ac7093ecac5284bdac21df0faa52c829a725475ea35ab877a312a9cfa286ba18a1d039e39fa937339edf68469bd84ffd9aef8e7b99a1eade94ad24be93a378fd92a0a6528f9c8d7d8e3ce7128d6c38678d5014af8ce147ea8b72df238876c714881aec0984485daa80a79a677ffdc6e17eb9839f7991fef1789afcba782d8d55
  | 6, 2 => 0xfed3f6a6fe445f51f965a3e3f51ee0b1f3b18864ef0cb25eec221862e98d4629e8c2ccabe704dad0e4effdbce207c163
  | 7, 0 => 0x1b6db82a1abab8251a609bfb1a4307a918c6294d1848586617bf34b417b4472e178e88c9174f322d16e0664513d5607813a9910b13a36973134bd7691320f996130cb9c8127d75521268faa012344f2211523d8b1137c77611191dab101383e80f544ec70f3ec5f50f09099e0cd661dd0ccb350e0b54e87e0b4e86960b20270b0aacf1fd0a8dbed60a8559900a448bfe098bc15f09892a5e09380fd408ff05a508ec05ad0891d3ec079798d606d353ef06477c68062a64c9060a6a3f0508f76c04c9cdcd04c2ea5104bc7839045d2b9c0407a16f03d8d982035e78b502cd2a110285c8da02802b1002608f5601c8edaf01c0a2e7010903cc0026efe00013caee
  | 7, 1 => 0x30c187483065364c2fd41c552fce003c2fca71a22f9746aa2f3605002f2ce4cc2ec3067e2eae8b412ea2529b2e8ba3d72e2d98992e1b1a982df7d7e62dd1e7c02db8c1c32db7a5782d4b4a562d0125432c8b66352c46766c2bb7946e2ba14e5f2b4d2cc72ada22932acf5be02aafe87f2aa9d01f2a52b62929ffda8d29872c71285c4dd927b0a806279a93582795f4ba277ca5ed2757fe68274327e327240e7a25ba81a224dbb8c024d2d63e2303c0fb2290d028228d49a22277646122508b892170420620e5525020b904b820a5f12120a245902086e9f020433bcc1e4bb9171d1043301cd9d5571caf01861c9097a41c8e841f1c8dd8af1c1b4f211baa94c3
  | 7, 2 => 0x493c112548eba98648d1af4748471d1647bfe5134776b23b46f2ac1646ec3db94634331745f0d75244f1f742449cab7f447f08114474265b446036eb444e344d434e2aa4421dfd1941c9edef4128b858403073ea3fa462ac3f30f0a73e4151ca3dc8c2183da1925e3d8a41553d6d90453d5b4a8c3d57ec1e3d306db33d0d0d823b8dcaae3b801cbc3b41eb9b3a04e49639b52a9d39ab11f43969f3d638ae67c737a654823783701d372418d336fff84636ee023836ae2358367e9fd2364a8554363581d93506e00b34c9ae9d34b1ebf2347febe23422af8e340361eb3347d5dc33153461328181fc325632be3233e70f320592b63202a67731fa49f931b11721
  | 7, 3 => 0x637407306349f90962813438627dd0fd6279d81661aeb0f5617e618d606293f3603d677f600d8e46600c5bfc5ee1c7e15e0501665dced7795d8657255d2738d75d2251fb5d1aa24d5ca815a85c7a160f5c5e381e5c481f0a5bf9ce315be1c1aa5bc1c96e5bbf03255ba47d135b5bdba75ab5f5015aa9b1995a3f1ea55a25d20559dc7d0d592b844c58b8397f58b6388d57bbc010577cac465738a9f556f8a744564e7ebe5560122954ff0d665462dc16543f07e954357bce53be1ef9532618e551b27c0b510786b54fee32ef4fdeef984f794c924f2f8ef04ddd2f934d745a754cdeec904cafc42b4bf847314b526d134af7ca634a77870c496638ed495a5de8
  | 7, 4 => 0x7d6d98b07d0a8db37d0305217c674eb07b92d5907b4e4f277b4e07a07b3c6fc47b303ff87b2cdee67b1e98d27b0f8c157add95107a618aea79f31e18779f059d775bb929775303c2774daf85769aab27768628ac7603029975e9fdec75b806e7734c64ea72d14ab6723873b2722a6edb7228215c713c407e708c04e0706e71057020e91c6fea429c6fb0790f6ee49ddb6e93a4626e86f26e6e6c0d696e6463096dff6f096dbd23816da735336d38acc36b2975c86b12ba756af397156adc34cb6a7ae5b86a7750716a31dc9469d17f0b6991849b6983ba136983752668fdd11e68e44eaa6770f19467607f7d66028f3c64e7d4c564b2fce363e67dd5638adff9
  | 7, 5 => 0x950e478c9506cb2f94b4569094b35c5a94825f8b93ff3e4592eecc9b92ec477e928210369113a2ba90f27a008ff1716e8f4736618ee76eb08eac1c1c8e9fe9448e0bc07a8dc0fb368da15e9c8d6196138d4c72af8d3ef1a38d1b7e4b8cc4c84d8cc120bc8c9dad648c8f94688c4661908bd8affb8b83ed5e8ac96ee18a6c67b389d827e989c1a69789a81592896d434e895177728943d5b088db1f0e880cee8686e9adc286721e1085d32e138496e31e84288f378423565c841c76e0840eb8c683b3d10981f99a168168d1ec8159c9f080980f6f804fcc11804426fb800163fe7f16c98d7eeebb767ee2ae6c7ec36c387ebcc4717e738c597e1cc0b37e1a41d1
  | 7, 6 => 0xac9d4b7eac5bd2c7ac52b293ac20bb8eac16f3faabd70eb2ab951a5aab40e85faaf7b587aa66fef0aa1d5a1ca9c19100a89574a1a890d603a872fa8ea7f529a7a7a2c918a6a5973ba6292400a626a7f1a5d11986a5b70c88a46037bda3ea7592a3ba5e21a3120dc9a2d4b0bba2cdcad7a2c6791ca1d039e3a17419bfa15a08cda13f0550a11d15f3a0dff563a0d8e4b1a0c97d86a01da0619f9ed0dc9f0120089ef5815a9ef135449ec525f09dede79d9dbfc3e49db7aeba9d94ea5e9b0d9c679a8db0ae9a53094c99ffa31e99e8f176998ff080981f8bc4979656a29754724596cc2a19966ae86f9661c83b965daa89965d80e295d7360a954ffe0795100f30
  | 7, 7 => 0xc8b49109c871f6cbc8435f1ec7846e85c67ed741c66834e2c5bbbe75c54f73bfc490a242c45af3f8c3a53f24c3931b8dc3246cf4c28f439fc18604b2c15ab574c07bc497c047c27ec00bd42ebfec9735beb18fb5be2e9e58bdc78934bda6d551bc003497bb4021c0b89a4bd5b86b0164b7a087e6b7599c14b739b4d9b713d307b7006928b6d0dfbbb5f12616b5c738d6b5c72fceb5a4d64fb59fa9bab55bb435b40f1e9bb3f28450b3cdb8f7b3a34628b2cbb00fb2b0923cb2ab3aa7b21132e4b2050e1db1dbfb0db17be717b11e3baab11cd10cb0b93c27b0545d2caffadb47aff6235bafdf39f1ae536968ae0157b3adf88a58adc0bf04adae509bacbd1471
  | 7, 8 => 0xde635fcdde4dcd44de1a2cf5dda7b50cdd8c6fafdd4a099fdd455094dd1950dedbef145fdbb46fdbdb9571fcdb57d808db57c61adb2d59dedb126aabda78f9f4da23af82da208f12da17b84ad9ec8cf9d98405e5d9520ee0d8faaf55d8c49050d8bcdf0bd7c0e84fd79fc674d74b9fccd71006a7d66adc9dd63f6ad4d62ee011d5d34a53d5c22955d5b10f2ad4f9c91cd4a27a0dd46da0e1d42dbc0fd40d082cd3a96ad8d3984e2ad2239776d1f036bad1b12bfdd1534cfad089b05ad0563805d04e8caecfb91ec9cf34f6a0cf007eb0ced66d1ace805520cdd1fc9ccd2dcdf1cd221a8cccbd058bcbeeca11cb4be2eacb214f4fcac62a48c9dbe0cfc909674c
  | 7, 9 => 0xf6650233f55246cef5353541f5240c81f4c8c5c8f494a606f4737d4cf4418647f18a7842f12a388cf0af8180f0a226bdeefdf71cee10b70dedf1bfe6edb1d2a7ed36b700eb81f638eb4ed34ceb1ba777eab87239ea86bbddea43a18ae9d2a346e9cf2f0be969a5c0e95de944e89db55be83f33b2e804970ae7e341b2e7e1bd1ee7962871e7790a6ae776c717e772088ce651a75de5d3c32de59b297be48cc53ee47c4251e36d6b55e29b2344e270f368e2446f84e212787fe19c86b9e16b748fe16874dae11b01c6e0f8803fe0943642e06c77bfe027dfc5dfdf8bdfdfdd4bbcdfcc4edcdfa6d682df6f9a27df565032debbf3e3deb8a0cbdeaecad4de8292f4
  | 7, 10 => 0xfeff169ffef5b678fe8e9fb3fe4ead68fe4df67ffe445f51fe2f1eb1fd69f4c2fd3b8b21fcd81474fcb7da38fc5b1017fc09642efb9fd784fb60c495fb0291e7fac0a2e2faa06856f9deadd5f968ac25f9573119f8f912c3f8d8aad7f8c43025f889eefaf80362d7f77e567bf72cb833f6be1b59f6934b7b
  | 8, 0 => 0x2337f35b224ab5592192b39b211ed87820d44a15209f67771f598dcd1f233dd11cf51ab41cca14431c4f9d401bfa5e071b7a5e6c1afe2ed519adf71319056fde18f6971718d249fc1566e6f21526407d13e03d4013b9b29913741cbf127e084312034bf411f56dd811aa665d10cf47f7100673930fd78a7a0fc3b1df0f597a970f3fa5900f0eb80d0e0eabe20dcb36fc0d3268a60d1f0d050ca67d530c96cc030c773f860c0d30c80bfe0a830a6e173a0a39349c0a1fa6d608f35af20833f08107c4f17b078c2302074f616d072f7f9a069910f8068a0226053879fc05133d14030b9f2e02c61e3b02aad2c5029f3d0302259117011ae94c00e34df100cfb35b
  | 8, 1 => 0x3d4653de3c5a87423bef7fd43ac2405439b9f00639b588833969f3d63958a0f3386f3fd637db8c5937839df3375cae6736650291360eea8235c8138a35758c3a351f28e733fa8a6f33c660013380ffa73320e7c332d3b478326090e2321af59831b1172131a90883316461b0315b8c383157935130ef0df9308c6c302f407caf2ed6cecf2ecb0af82e8161812e4d59812dc2dfc42d85324f2d0125432c6412602c07c3d52b7606152b57d14a2b25da452b1fd4852adb030f2a4383fa2a23fcd82a134ad92993b03c28e43b1e28d33cda281f543527b71d742795f4ba277001772629e4ba25eb3ab6254a64ef252c39f925050bbd24ebbc0223d4433c23c8f7f1
  | 8, 2 => 0x623d59bb61c4ca0961705634615fcb71611f4c95610435b360e2837260de9ed76067bfc35ed814615ec4e5225e46c38d5e10b92b5d2251fb5d220a4f5cf92bd15c84385a5c5f392f5a659f515a3189ca5a07587a58afec9557fe302e57071c3855ca6f1f555817c9547a381d53064a7252d9dbb35287781550a5f51e4fb656414f3dc68f4ef8d9b44ddd2f934999d4f84881287347aa86504747e7a84732c7a147311ff74729fcca46f7d7e6467d24f346710d20466ebc01465f838145f2116544cc331244bce07c44a1f912423154884210a9cf4129e34b4127055141082a1641063c8740c7e707404bf1993f236fb03ef803273ea9d6383e70b6583dc25916
  | 8, 3 => 0x7df89e587c5cd0ed7c5b23ec7c5139427be224367be06ce07b6994847b34b1e67b0689127a72d5957a4a86af79eed83c79eac4a4789c2ad677a9b5ef775fe21d76f5200b769239d876808453767fbeac75a33844756a51b37506df3b75001a6b749a9120748f851c744b2fc673f5bfea73f2d57473ed845973d65445739aba4d7377405772f0848b716e180b70c409cc709007b3701cc08b6ffad12e6ff842d26fe72bac6fbcfbd86efb5b9c6e6463096def1a866ddf391b6ccba2d86c3fb0cc6c2af97869dfb63469a020e9696c7d4d67c38335670c27f966a00faf661c891c65a9e55465a3f96a658d4dec657e3cb1653f837663edca6b632cf89862ece910
  | 8, 4 => 0x94ba15be93ef512a936e5d7d92e0a5cc92b76c1d92251e7692043f4f916cbbed913ca0a890bdf7529016997d8f9c8d7d8f7e85b78f0439188ed83cbc8e158a828dbb17a38d8d8c8c8d6196138cf9d90f8c564a1f8c39ef2c8bf9ac1f8bd8affb8b44b64e8af104c38addefd28a59084f897f98c8887fc3178836d17687d44ae6878f7c00878bfb7786ca8c49869920c38679d8ee85618e778552cf1784a4eb09847d64f584554d6184515c628429fe2383f51b858379858d8315e72a82af41db82912c5381c436db81a96b4a81825f1680f8674380bf2f298096d1e380761e008059a252800163fe7fd0a08c7f3218677f07cb617eb1fcf27e29b6107e1a41d1
  | 8, 5 => 0xb917cd8fb91526ddb8acea46b8a6039ab87c35b6b77b7096b359fd8cb21132e4b1c03c6dafb0ccd5ae320383ad8c860fad3efc7bad2b887fac857047ac6a2aeaac040c56ac03c689abd6dc81aba938e9aba72f48ab74272cab623f55ab2c30bbaaf8f363aaab0016a920f00ca90c755aa854886da8249728a7d86a90a7d6ccb2a7325707a69ea38aa5979a20a54897d8a51d260fa4b1058ea2801d8da22ad984a0cdf1f5a01ea3699f7083209e3da5289db428559d99e6009d88b8ae9cc887c49c702a6a9b53d3019a6fb1559a1ae87b99f3538199e605dd98a02c339856c76d971b78fa96d0746a96bfd52d95f6170295beaa3695b644f095a5e4029575775e
  | 8, 6 => 0xdf7e4a35df752a01df632782def13f23deea97d0de635fcdde1a2cf5dd2676c2db9571fcdb22e5a3db1f1e4fdb17a115db1011a3d98aad38d96314cbd8bf007fd866e599d7575791d5f04245d57b2f68d4029aa7d3803890d33ae6d7d3261dd9d2ef6187d2cc32a8d2239776cfe6bf07cf7e006acd75390ecd2c68a3cd221a8cccc2315bcbf8a2e1cb9ed109cad798a1ca61dc07c9723d2ac8f9ad78c7d6cdfec7b2b977c7a1eb60c6d9260ec65c11b6c57e8c6bc57106b6c4fea445c4c3a943c401c7bcc35c2706c2838668c23db30dc1c961a3c1c7c6d9c1a17268c1666d39c007f3c7bf344d4bbf203be4be3cff8dbdadf2e6bc61b383bb73ec4eba5dd02c
  | 8, 7 => 0xfb443382fa8ae9a3fa3b72c5fa15893bf9cf5244f9305a69f886cad6f7705476f6b1a46cf65a6128f60d202bf5d284e5f50052a3f4d53b27f4c26ffbf4a87c20f42ebc7ef4062968f3b5d1abf2d2750bf29d48ebf2721ab8f16dda4df1551f9cf11ca230f110d2ecf0c94cbff023cf4bef83ac5cef602a22ee7ae469ee5c5056edaebc5ded4cb68ced407379ec02065ceb937f53eb6e52dfe9f35729e98d012ee90c618ae8b74285e7b46f4be7ab016fe7484ecae682d354e5e6e061e5d309aae5439b84e4ee52bee3db6be9e2b31bb3e28124aee2699555e1b418c1e17f6a1ee11b01c6e0ad28e6e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdf8bdf
  | 8, 8 => 0xff42f187fea82cddfe1aa226fe02d276fdae81a5fcfd74c7fc959272fbd7cab9fb692170
  | 9, 0 => 0xf4ea3e47dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd7be7163e6aa615615e7a48b8586cdc5d4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41acd78dd15d5932113753dcd12859ef0120d0f3e0a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888888888888888888888888fef0fef0fef0fef00000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fef0fef0fef0fef0cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffff0000000000000000
  | 0, 1 => 0xfef0fef0fef0fef0aa00aa00aa00aa00ffffffffffffffffaa00aa00aa00aa00faf0faf0faf0faf00000000000000000cc00cc00cc00cc00cc00cc00cc00cc00ffff0000aaaa0000ffff0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ee00ee00ee00ee00cc00cc00cc00cc00ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 2 => 0x55ff55ff55ff55ff55ff55ff55ff55ff0000ffff0000ffff0000ffff0000ffffcc33cc33cc33cc33cc33cc33cc33cc33ffff0000aa000000ffff0000aa000000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffffffffffcc00cc00cc00cc00fcf0fcf0fcf0fcf00000000000000000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffcc88cc88cc88cc88cc88cc88cc88cc8800000000ffffffff00000000ffffffffffffcc00ffffcc00ffffcc00ffffcc00cc000000cc000000cc000000cc000000ffffcc0000000000ffffcc0000000000
  | 0, 4 => 0xffffaa00ffffaa00ffff0000ffff0000faf0faf0faf0faf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff337733773377337733773377337733778800880088008800880088008800880033ff33ff33ff33ff33ff33ff33ff33ffffffaa00ffffaa00ffffaa00ffffaa00aa000000aa000000aa000000aa000000
  | 0, 5 => 0xee00ee00ee00ee00ee00ee00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55aa88aa00aa88aa00aa88aa00aa88aa00fef0fef0fef0fef0fcf0fcf0fcf0fcf0ffffff0000000000ffffff0000000000cccccccccccccccccccccccccccccccc55aa55aa55aa55aa55aa55aa55aa55aafaf0f0f0faf0f0f0faf0f0f0faf0f0f0
  | 0, 6 => 0xffffffffffffffff8888888888888888fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00ff00ff00ff00cc00cc00cc00cc00cc88cc88cc88cc88cc00cc00cc00cc00aaaa0000aaaa0000aaaa0000aaaa0000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff00000000ffff0000fffffcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0
  | 0, 7 => 0xcccc3333cccc3333cccc3333cccc3333cc88cc00cc88cc00cc88cc00cc88cc00aa00aa00aa00aa000000000000000000cccccccccccccccc8888888888888888aa88aa88aa88aa88aa88aa88aa88aa88eeeeeeeeeeeeeeeeccccccccccccccccaa00aa00aa00aa008800880088008800030f030f030f030f030f030f030f030f
  | 0, 8 => 0xfef0fef0fef0fef0fef0fef0fef0fef0ffffffffaa00aa00ffffffffaa00aa00aaaaaaaaaaaaaaaa5555555555555555ff00ff00ff00ff000000000000000000ffff0000ff000000ffff0000ff000000ffffffffaaaaaaaaffffffffaaaaaaaa11ff11ff11ff11ff11ff11ff11ff11ffffffcc00ffffcc00ffff0000ffff0000
  | 0, 9 => 0x55555555555555555555555555555555aaaaaaaaaaaaaaaa888888888888888877777777777777777777777777777777cc00cc00cc00cc000000000000000000ee00ee00ee00ee00aa00aa00aa00aa0055775577557755775577557755775577050f050f050f050f050f050f050f050fcccccccc88888888cccccccc88888888
  | 0, 10 => 0x9999999999999999999999999999999966666666666666666666666666666666ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc333333333333333311ff11ff11ff11ff33ff33ff33ff33fff8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0ffff0000cccc0000ffff0000cccc0000
  | 0, 11 => 0xffffcccc00000000ffffcccc00000000eeaaeeaaeeaaeeaacc00cc00cc00cc00aa88aa88aa88aa88aa00aa00aa00aa00ffffffffaa00aa00ffffffff00000000aa00aa00aa00aa00aa000000aa000000ffff0000cc000000ffff0000cc00000033cc33cc33cc33cc33cc33cc33cc33cceecceecceecceeccaa00aa00aa00aa00
  | 0, 12 => 0xff000000ff000000ff000000ff0000ffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaa5555aaaa5555aaaa5555aaaa5555ffffffffcc00cc00ffffffff00000000aa88aa88aa88aa888888888888888888ff0000ffff0000ffff0000ffff0000ff
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffffff0000ffffffffffff00000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccccc00cccccc00cc44cc44cc44cc44cc44cc44cc44cc443333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00ff
  | 0, 14 => 0xffffccccffffccccffffccccffffcccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaa0000aaaa0000cccc0000cccc0000cccc0000cccc0000ccffccffccffccffccffccffccffccffdddddddddddddddddddddddddddddddd44444444444444444444444444444444333333333333333333ff33ff33ff33ff
  | 0, 15 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff0000000000ffff0000cccc0000ffff0000cccccccccc00cccccc00cccccc00cccccc00aaaaaaaaaaaaaaaa888800008888000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff
  | 1, 0 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeebbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffaaffaaffaaffaaff00ff00ff00ff00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00
  | 1, 1 => 0xffff0000ff000000ffff0000ff00555555555555555555ff55ff55ff55ffffccffccffccffccffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ff00ff00ff00ff00ff00cc00ff00cc00cccccccccccccccccc00cc00cc00cc00ffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 2 => 0xffffffffffffffffaaaa0000aaaa0000aaaaaaaaaaaaaaaa0000000000000000ff33ff33ff33ff33ff33ff33ff33ff33ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000aaaa2222aaaa2222aaaa2222aaaa2222dddddddddddddddd5555555555555555ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0000aa00aa00aa00aa00aa00aa00aa00aa000000000000000000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaacccccccccc00cc00cccccccccc00cc00ffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaa00aa00aa00aa0011111111111111111111111111111111
  | 1, 4 => 0x33003300330033003300330033003300111111111111111133333333333333335555555555ff55ff5555555555ff55ff555555555555555555005500550055005555555555005500555555555500550000005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaeecceecceecceecceecceecceecceecc
  | 1, 5 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff00003333333333ff33ff3333333333ff33ffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaa22aa22aa22aa22aa22aa22aa22aa22
  | 1, 6 => 0xcccccccccccccccccccccccc88888888ffaaff00ffaaff00ffaaff00ffaaff00cccccccccccccccccc88cc88cc88cc8800003333000033330000333300003333ccffccffccffccffccccccccccccccccccccccccccffccffccccccccccffccff00000000000000005555555555555555ffccffccffccffcc0000000000000000
  | 1, 7 => 0x33330000333300003333000033330000ffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ff00ff00ff00ee00ee00ee00ee00000000000000000033333333333333333333330033333300333333003333330000000000ffffcccc00000000ffffcccc
  | 1, 8 => 0xff00cc00ff00cc00ff00cc00ff00cc00ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00ff11ff11ff11ff11ff11ff11ff11ff11cccccccccccccc00cccccccccccccc0055555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff55ffff3333ffff3333ffff3333ffff3333
  | 1, 9 => 0xaaaaaa00aaaaaa00aaaa0000aaaa000033333333333333333300330033003300cceecceecceecceecceecceecceecceeaaaaaaffaaaaaaffaaaaaaffaaaaaaff1111111111111111555555555555555500ff00ff00ff00ff0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 1, 10 => 0xcc00cc00cc00cc00cc00cc00cc00cc0000ffff0000aaaa0000ffff0000aaaacccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff33ffff0000ffff3333ffff0000ffff3333ff00ee00ff00ee00ff00ee00ff00ee00
  | 1, 11 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff00ff00ee00ee00ff00ff00ee00ee00f0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa33223322332233223322332233223322
  | 1, 12 => 0xaaaaaaaaaaaaaaaa8800880088008800555555ff555555ff555555ff555555ff00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0033333333330033003333333333003300ff88ff88ff88ff88ff88ff88ff88ff88f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f555555555555555555555ffff5555ffff
  | 1, 13 => 0xcccccc00cccccc00cc00cc00cc00cc0000000000ffffff0000000000ffffff0055445544554455445544554455445544000000ff000000ff000000ff000000ffbbbbbbbbbbbbbbbb3333333333333333ffffffffffff0000ffffffffffff0000ff00ff00aa00aa00ff00ff00aa00aa00cccccc88cccccc88cccccc88cccccc88
  | 1, 14 => 0xffccffccffccffccccccccccccccccccaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaa88aa88aa88aa88cccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ffffffffffcc00cc00ffffffffcc00cc00ff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 15 => 0xff00ff00ff00ff00cc00cc00cc00ccffffffffffffffffffffffff00000000aaaaaaaaaaaaaaaaaa000000aa000000ccddccddccddccddccddccddccddccddffccff00ffccff00ffccff00ffccff00aabbaabbaabbaabbaabbaabbaabbaabbeecceecceecceeccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 0 => 0xffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff5555aaaaaa00aaaaaa00aa00aa00aa00aa00ccffccccccffccccccffccccccffccccf0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff000000aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ff00ff00ff00ff00ff00ff00aa00aa00
  | 2, 1 => 0xffffffffccccccccffffffffcccccccc00550055005500550055005500550055cccccccccccccccccccccccccccc000055555555555555557777777777777777333333ff333333ff333333ff333333ff00000000000000000000ffff0000ffffff00ff00ff00ff00ff000000ff00000000ee00ee00ee00ee00ee00ee00ee00ee
  | 2, 2 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa00ff00ff00ff00ff33ff33ff33ff33ffeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff333333333333333333333333333333330000000000000000
  | 2, 3 => 0xffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff0000000000555555550000000055555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeecccc
  | 2, 4 => 0xffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccaaaaaaaa88888888aaaaaaaa88888888
  | 2, 5 => 0xffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff0000000000000000aaaaaaaaaaaaaaaacccccccccccccccccccc0000cccc0000ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000ffff0000ffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000
  | 2, 6 => 0xff000000ff000000ff000000ff00ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000
  | 2, 7 => 0xcccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaacccc8888cccc8888cccc8888cccc8888ffffffffffffffffcccc0000cccc0000ffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000
  | 2, 8 => 0xcccccccccccc0000cccccccccccc0000ffffff00ffffff00ffff0000ffff00000000000000ff00ff0000000000ff00ffaaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffffff55555555ffffffff55555555aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 2, 9 => 0xffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffff8888ffff8888ffff8888ffff8888ffffffff33333333ffffffff333333330000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffffff00ff00ffffffffff00ff00ff
  | 2, 10 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00ff00ff000000ff00ff00ff000000ffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccccccccccc00000000
  | 2, 11 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x202c260c002810281306001408030900422a0401830200d50200c180f002810060c0703540803060140ca0401830020650202c1409002810060803819408030101400a040180802005
  | 6, 0, 0 => 0x200c1401120018060a00888360060200c2601110018080309830460060200c14171100180813060142c00602084140c100018081f05030021e60e810060a0e0058140c00858360060204c18010b0018081a05064020060202810070b0018300305030020060202818170b00180803050540a006
  | 6, 0, 1 => 0x200c5809028018560305030020060184c18010d80180803050a8520060182810070d8018080314030020060182818170d80180803130300a0060200c260c0b8018082705030020060200c4c0c008018080309830400060200c260c080018080309814440060200c18010004584a1d0200c18016
  | 6, 0, 2 => 0x200c14080380180803050302e0060200c14081b80180803190480a1160202838010b00180803050240e0060200c140111001808031b0d40a0060200c143400801808030502466006020c8142a028c58080318030020060200c142f1500180803050a85c0060200c140c16801806130601436006
  | 6, 0, 3 => 0x200c143e0080180803050301c3d60200c6c0c1d8018080305020780060200c14081180183a04018d8180160182838010d8018080309870020060200c141c0b8018080b05020540060e810060a060ed8080b19028740060200c140c1c8018080306004700060202812050b00180803190a81c0d6
  | 6, 0, 4 => 0x200c140c250018080305030020060200c1801248018080305020900060200c8e080380188c040184c180060200c640a15115808031b0480a4460210c140c00801884040184c180060200c1407208018080305024720060182812050d801808400503002006020c8143f02801808031b04802006
  | 6, 0, 5 => 0x2028183b0b00184a0401830020060200c1408270018080305014a60060e810140c008598080329030020060200c102a028198080328830020060200c141c008018085005030020060200c260c2780180803050249c0060200c1408268018080305048024c60200c140c25801808030601492006
  | 6, 0, 6 => 0x200c8e0c0080183a0401828181760200c1805000358080305030b00060200c640a2b8018080319028ac0060202c641315001808031b004440060200c18010003580803050a80a5560200c143b1100180836060042c0060200c640a02951808141904c540060e810060a00889808030502402006
  | 6, 0, 7 => 0x200c140c2e8018b80305030020060200c140c2d8018080b050300200621010060a0480180636060043600602168140c00801808031b0302e0060200c14052c8018060a060ec360060e81006130601580803238300a00602050140c0080183a0305030021b60e81006130600583a040182810076
  | 6, 0, 8 => 0x20c8142a318018080305030760060200c260c038018080a008882c0060200c260c0700180803050249e0063100c140c008018080309830660060200c140c3080180860050a80a0062f80c140c00801808030517802006
  | 7, 0, 0 => 0x200c640a0613800e04200c8140c02801c080319028546f003810060a0600440007370c8142a0285800e04018c8142a36801c0803190d824050038100632050f80a0070200c640a3601400e04018c8146b27801c0803050a80a41003810060a009a8d2007021a0142a0299c00e0401998140c00801c0803328c85405003810060a320a802007
  | 7, 0, 1 => 0x200c140c0085c00e040182854013c801c08030503002000f3810060a151e0020070200c640a3201c00e043b80c140c00801c0632051d80e1b0038103e32050a8ea1e72f80c640a029a800e043302854050b111c081a19028e80500380008031b0300200601828e6053486c00e0419028184f0b001c080319028e471003810063205014e0007
  | 7, 0, 2 => 0x200d020a1500400e1d0202c640a15015c3a0401828540c00b8100632050a9000070200ccc0a0601488e0401828100503801c080a060142c00223810060a060142e0070200c640a2788800e04019fc142a00801c08032382054050039f8567d050a80a0072f80c142a029a400e041902854053e001c0832051ec0a160038100632050a8f4007
  | 7, 0, 3 => 0xe810060a15004d2e0319028544e0d801c5603190285487003810060a02888004470200c14081513c00e04018c86c2a27801c0803190290c4e42b810060a15030760070e810063205004d4e0401828180111001c080319028548400380c140c02804360070200c640a41a0800e040184c180500801c08431902818050038100632050e89e007
  | 7, 0, 4 => 0x200c640a3208c00e04018c8142a46001c0803050a87669003810060a060042c0070200c14761a81400e0401a2c142a02801c08031b0a818010038100632052289e0070200c142a1a93c00e04018c8143b35001c081f19028544f0f3810140c029a42c00702224640a1501400e5f19028547402801c640a1513c2c1b003810060a15220d2007
  | 7, 0, 5 => 0x200c640a430050ae04480c8140c19801c08031902838010038100632050a82e007021f8fa0a0601400e0419028540547801c0666050a80a1b2238943a04018c8544f70200c1405111a400e0319028184f0d801c08031902824052638100632051cc9e0070e97c0632050a80ae04018c8142a47001c088d050300a16003810ee32051d002007
  | 7, 0, 6 => 0x200c640a1525d2ce04018c8a20c02801c08034a82854010038100632050700a00702084060a0600400e041902854870b001c0894190285493003810068d05014440070200c1408029a800e04280c8140c02801c0803190d80a6a003810060a150480a4470200c640a1524800e04018c8142a48801c0632051ec0a1b003810060a1d014d2007
  | 7, 0, 7 => 0x200c142a02a7488e0401828e60c02801c080319029382a00381006320526c9e0070182818050d80088e04018286a0535001c081f190280a6a0f3810069a05004d400712810642a0285800e04018d8540534801c640a029a82c1b0038100632290300a007020c8142a4c85800e04018c8147935001c0803190280e980038100632051e0d4007
  | 7, 0, 8 => 0x207c060a0600400e04018c8140c43801c080319028ec37003810060a45014d2007020c8142a19a8800e1d0200c64a115015c0803051cc0269003810060a50030020070207c142a029a43ce0a15014d2160d801c3a041902818050b38108632050a93e0070200c140c02a7800e04018c8142a1c801c0803050a8f269003810060a151e0d2007
  | 7, 0, 9 => 0x20c8142a3a85800e1d0200c640a02889c060a06014d21b003810640a02a9c2c0070200c640a02a9800e250e8100632029a9c0803051cc0a69003810060a500300a0070200c640a0481400e250200c640c02801c0803190a80a380038100632050a94a0070200c640a0626400e04018c8142a52001c3a04018c8142a1db8100632050a946007
  | 7, 0, 10 => 0x200c640a152b800e04018c8142a56ab1c08ab19028543300380d1a0a0601436007020c86c0c0285800e04018c8140555001c08030503002004b3810067d050300200700010140c0085800c901902854330d801c4a1d0200c540534b9f8fa0a15014360070200c143a0481400e2b018c8142a27801c0832050a952160038100632050a950007
  | 7, 0, 11 => 0xe810060a150d40ae04018c8142a58a59c3a0401a68142a00b874640a150142c1b70e8100632050a8f2e1d0200c640a151e1c0004018280222003010060a0601400b070200c149b029a400e04018c8140c54801c3a0401828102a02b8100632050a95e0070200c640a150387ae1d0200c643615015c08030513cd469003810063205030ea007
  | 7, 0, 12 => 0x200c640a5b81400e1d018c8140c0286dc08035b02854010038ac063205014d40070200c640a5a81400e1d0200c640a39815c080319028544e00389406321501436007018c8142a4c86c00e0419028e8055a001c080b19028ec2a003810060a59814d2007018c8142a4386c00e1d0200c640a45015c080319029640500381006321b01444007
  | 7, 0, 13 => 0x10060a0401c00c0401828380500801c000401828181700300c640a02a9c360070200c640a3d80400e04018c8141035259c080a1503002160038108632050a802007021f8060a0600400e04018c814761e001c0803330285401223810063205015720070200c640a3b08c00e031902854055c001c5603050a80a6900390808031904c54007
  | 7, 0, 14 => 0x200c640a3d81400e04018c8540124801c0803052ec5405003800060a0600436006020c814013505800e000200c260c0080183a04018c8149b02b80c640a152a4360070200c640a02ae90ae460200c641315001c085a190281805003810060a15040d29670200c14860600400e0401a54140553801c0632050a8ea1b0038740803190289e6a7
  | 7, 0, 15 => 0x200c1408150cc00e0401828181900801c0803190a80a49003af8080305030020070200d7a0a0601400e000200c260c028018080319028544a003810060a15004440070202854013485800e04058c8140c02801c080319028e67800380c643606014360070e810060a1513cd2e04018c8143a19801c08030503002002238100632050a978007
  | 7, 1, 0 => 0x200c140c02b1400e0401828548434801c080319028384f003810fc7d051ec0a00721010060a0600400e1d1580c640a15015c3a0401994642a02b810060a06004d20070200d880a1501400e04018c814c302801cbe32050a80a160038100632050a984007021dc640a3a13c00e0401b04142a3c801c08c0190280abf0038100632050a896007
  | 7, 1, 1 => 0x2f80c640a0601400e04018c8147624001c0803050300a00653810068d05030020070200c640a1532400e04280c8142a00801c0803190299005003810060a06014d20070200d8e0a1500400e04018c8262a27801c08031902874070038100632051780a007021f8fa0a1500400e04018c814c602801c0803190290c4f42b810060a0600400857
  | 7, 1, 2 => 0x200c640a3da1c00e62018c8140c02801c0803190282e6a003810060a3993cd20070200ccc0a1526488e1d020c8142a00859c060a15030021b003810061315030020070200c14081501c00e04018c814cd02801c0803191485401003918080305030020070200c142a0605c00e04018c8142a66001c3a04018280a6a34b8100632050a996007
  | 7, 1, 3 => 0x200c640a3b13400e772f8c8147402801c08034a828026a003811a232050a80a0070200da00a1501400e0419028543b0b001c0877051d00a690038100632050a99e0071281006321500400e0401828541734801c0803098a8180500380c640a009a8360070200c6413009a800e04018c8149235001c0803190280ace0038100632290a80a007
  | 7, 1, 4 => 0x200c147302b5c00e041902854056b001c0803051e0d469003810060a43014d28570200c141c029a400e04190280a220b001c08031904c0a6a0038100632050a9320070200c640a6a81400e03050a802690d801c0803193505405003874080319028180170200c262a009a400ed3018c8142a02801c08036902854050038100632050a90e007
  | 7, 1, 5 => 0xe811bc03190a80ae040502054050b001c08031902854dd00381006320527cd40070200c64dc1501400e04190d854050b001c08036d828540500381006326d0a80a0070200c142a6c9a400e04018c8140153801c0803190294007003810063205015b00070200c140c0093c00e040184c540534801c0832050e80a1600381006320503076007
  | 7, 1, 6 => 0x202854350285800e04018280a2253801c089a050a802160038100632050a8ea0070200c142a4f9a400e0401828108602801c08030502018010038100632052a0d40070200c64364301400e04018c86c0c00801c0832050a8f216003810640a151e02c0070200c640a02a9c00e04018c8540100035c087e3e82854870038100632050a9be007
  | 7, 1, 7 => 0x2068640a0c81400e04018c8140c3c001c3a031902854010db8100632708a80a0070e8100632098a802e0419028e6050b001c3003190281805003810060a040a8200070200c14080601400e1d021dc640a3a015c3a04018c8142a0bb810060a3b01cd2007020c8148a0285800e04018c8142a2c001c08031902854e00038100632051d89c007
  | 7, 1, 8 => 0x200c640a02b8c00e04018c8147b27801c0632050a8761b00387408031904c540570210c640a1513c00e250e810642a02859c080333028544f2238100632238a80a0070200c14350601400e040f8c8140c02879c08034d02818010038740803190283805702050640a1500400e32050300a160d801c080319028187900381006e2050300a007
  | 7, 1, 9 => 0x200c140c008007ae0401b04140c02801c4a1d0200c640c02b8100632053a00a007020c8149b0285800e0401828184f00111c0803190280a2400380c640a0288836007020c8144f3505800e04018c8140c73801c08031902854e6003810060a06015ca0070200dc80a1501400e04018c814a011801c0803190289c6a0038740803050a8f0697
  | 7, 1, 10 => 0x75010060a0600400e04018281805000f5c080374828180500381006bd050a80200702084640a150cc00e1d0200c640a3b01dc080319028240542b810063206014001170202c640a1500400e1d0200c640a1527dc080a1513cd21600380c640a1d014360070e810060a39814d2e000200c141c0080180803050a89c690038101632050a800967
  | 7, 1, 11 => 0x21f4142a02bb000e1f1902854050d879c069a050a8021b003810069a098a8020070210c640a029a800e04018c8140575801c0803050309e6900380c640a151e436007018c8142a3c06c00e04018c8142a2d801c0803330280a6a223810060a430d40a8570200d340a0e00400e0401a68142a0b801c060a040a80a1b00380c64361501436007
  | 7, 1, 12 => 0x20c8142a3685800e000200c1409028018080346828184f003810a032050a89e007018c8142a02bb800e0401828f60534801c3a0401828180500b8100632050a8ba0070210c142a029a400e04018c8142a76801c5632050a80a16003810060a150d472007018c8148a0286c00e043f1f4142a27801cb80319028540100380c142a1a81436007
  | 7, 1, 13 => 0x200c14640600400e250e80c642a0286dc0832050a820164b38100632053d00a0070200de60a0601400e0401828540579329c0803050300a3b0038101405351a42c0070200c14760401c00ef10200c140c00801cbe03190285401003810060a399e0d20070200de00a0601400e0319028e6050d801c080319029de05003810060a15004d2007
  | 7, 1, 14 => 0x2240640a199a800e043f1f4140535001c0803190c018050038100632050e89c0070200c640a060412ce04018d8180500801c4a04018c8544f00380c640a279a8360070e810060a0600400e0401828541c00801c3a0419028544f0b38100632098a8660070200c640a1518400e04018c8142a7a801c3a04018c8142a2738ac0632050300a007
  | 7, 1, 15 => 0x200c640a1a01400e04018c8149b4f801c08031904c5407003810a00a15014d20070e8100632051ec0ae04018299a0534801c3a04218c8142a02b8100632051ac0a0070200c14f70601400e0448028543334801c0850190280a6a003810640a060042c0070200c640a153d800e04018c8262a07001c060a1513cd21b003874080319028184f7
  | 7, 2, 0 => 0x128100632029a800e04018c8149935001c0803190d8184f003874080a15014d21670200c140c1980400e04018c814f900801c0803190290e6a00381006327c0a80a0070200c640a150ec00e04018c8140111001c56323e8285405003810060a150240a0070e810640a029a82ce04018c9422a02801c0803050a86a4e00381006320513d4e007
  | 7, 2, 1 => 0x200c14740600400e041902854170b001c0803190d854010038100632050a9fa007018c8142a0806d2ce04018c814fc02801c4a04018a80a6900380c1405351a4360070200c142a0b9e400e0401828549934801c0803190280a2200381006fb050300a0070200c142a439a400e0401828240c00801c08031902874010038100632050a9f4007
  | 7, 2, 2 => 0x200c6c0c0280088e1d02240640a150cdc081f1902854010f3874087e3e828540571902854010b06c00e041904c54010b001c0803050301c010038100700050a80a0070200dc40a1500400e1d0200c140c029a5c08033302914052238740632050a89e1b70200c142a02bfc00e0401828180553801dfc04018281801003810060a040a802007
  | 7, 2, 3 => 0x200c640a151e400e0401b04140c27801c0803190285478003874080346828180570200d1a0a060ec00e1d02140640a15015c08031940c54050038100632051d4d4007020c81486028590ae04018c8148a00801c08030502054050038104232050a8400070200e040a1501400e041902838050b001c0803190285501003810060a150d402007
  | 7, 2, 4 => 0x2418640a1501400e04018c8148a02801c0803050a8ea690038100632050a86e9670200c640a3980400e04018c8262a11801c0803050a86a05003810142a3c1a42c0070200c640a1541400e04018c8140803801c0803050154e69003810060a82014d20070200c640a549a800e041904c54050b001c08030503002070038100632050302e007
  | 7, 2, 5 => 0x2028e6053485800e04018c8260c02801c3a04018c8142a43b810063205016160070202c640a1513c00e0419028540585079c08031b0300a690038943a04018c8540170200e120a0601400e0401828540584001c0803050a952690038100632050a81c967018c8140c0086c00e04018c8260c00801c0803050481805223c1c0632050a80a007
  | 7, 2, 6 => 0x200c640a4d80400e0401a346c0c02801c080305030020026381086320526c0a0070200c640a8681400e0419028ec070b001c080319028550c003874063205014d41b70200c14760600400e040d00c140c00801c3a04018c8142a4cb810060a061e0d20070e81006326a0a80ae04018c8142a73801c08031904c5410003810640a1527c2c007
  | 7, 2, 7 => 0x2f80c640a1513c00e040182854784f001c3a04018c8140553b810140c028042c0070200c64281500400e7719028e8050d801c0632050a82e1b0038100632098a82e0070209c640a1500400f0f0200c140c00801c0803050a8030e0038100632050313e0070200c64261500400e04018c818051c001c08031904c5420003874060a15014d21b7
  | 7, 2, 8 => 0xe81006321b0300ae04018c8142a89801c560319028540100380c640a4301436857018c8141c0286c00e2b018c8147b02801c08031902855120038003a0401828180160202c640a029a800e0401828180135001c8404018c8143a00380c6413150043600702240060a0600400e04018c8140588c41c3a04018c8142a3ab810060a0600446007
  | 7, 2, 9 => 0x803050a80b160038100632050a85a0070182854783486c00e0401828181000801c08030501402220038000803050307600621010060a040a800e031904c54050d801c08031902914990038100632050322a0070202c142a029a400e040182854016b801c0832050a89c160038100632050aa28007
  | 8, 0, 0 => 0x8031902854104b3800080319029402a0280200004018c8142a418140100000010060a029a8d200700010640a150149e160040000803050a80a073480200004018c8142a02938010000207c0632050a80200800010071719028540500400008031902854055a00200004018c81405039a801000878100632050a89e0080001006320528054010040000632050a818050d80200004018c8142a02a7801000020840632050a80a008
  | 8, 0, 1 => 0x100632050aa34050040000832050a80a168c80200004018c8142a008012d0000200c640a3b014d40080001006320546054050040000803191f4142a0080200000020c8142a0085800e005f0100632050a93e00800074080319028540519c000080319028549b02802000031902854050d8010b00000074080319028544f7000100632050a89e6a0040000632050a80a690d802000044800c640a1513c010000200d2a3205014d4008
  | 8, 0, 2 => 0x10063205218544e004000089a1902854050b002000000200c640a0600400e0087810063205014d400800075fc04018c8142a02c0000803190285405588020001d0200c640a151d00b0000200ccc32050a89e0080001238031902854050040000803190280b11350020000401828ec2a029a4010000200c640a15016140080000d1a32050a80a1b0040023604018c8142a0280200004018c8142a0813c010000200c640a060149e008
  | 8, 0, 3 => 0x118003190280a6a0040000803190282005350020000401a68640a06014010008f8100632050a80a008000003a0401828540534b8000803050a80a6a34802000044800c142a029a4010000200c651e050a80a008000003a04018c81405353800080319028544f002b20001d0200c640a150140f0000200c640a1513c001e8000112003190280a6a0040000877018c8142a2780200004018c8142a02c740100087810060a15014d2008
  | 8, 0, 4 => 0x3a80832050a80a160040000803190290c2a008020000401998142a029a4010000200c640a908a80a008000112032050a80a3300400000043b8c8147402801c00000200c640a1505c00e000e8100632051d85405800010060a150400a690040021e043b80c640a02802000031902854052786c01000021f80632050a802008000100666190280a6a004000080319028540590002000043f00c640a3d814010000200c640a15015e4008
  | 8, 0, 5 => 0x100632050a818010040003b0f0200c640a1501600004018c81405350003d0000200c640a1513ce2008000000803190290c0542b8000877018c8140535002000000200c640a0e01400e000200c640a15004004480001007271902854050040000926018c8142a0280200000018c8142a0086c00e00000100632098a802007000100632050a80b250040000924018c8142a0280200004018c815231501401000910100632050a80a008
  | 8, 0, 6 => 0x740890018c8142a02c000081f018c8142a3a8020000401a68640a0e014010000e810072a1902854058001dcbe03190285405004001d404018c8140c0280200004018285405348003d0000200c640a1513c2c008000000803050a8f06900380008031902a522a02802000043b80c142a029a4010005f0100632050a8020080001006325e82854050040025004018c8142a02802000000200c64131501400e005f0108632050a80a008
  | 8, 0, 7 => 0x100632050aa58050040000004018c8147603801c001d0200c640a150400b0000200e5632050a80a008000100632050a8020042c0000004018c8142a4f801c00000200c1473029a400e000200c640a150158a008001080803190285401004000080319028540134802000034d0c8142a0286c010000200c640a15015320080007408031902854053540008404018c8142a0025a0000401828ec0815014010000200c640a150150e008
  | 8, 0, 8 => 0x10fc0319028548700400008031902854053a80200004018c8140535058010000200c640a320300a008004bc0803190285405004000080319028540597002000043b8c8142a3a01401000230100632050a802008000100632050a80a8200400008031902854055680200004018c81405352fc01000788100632050300a008000100632050a80b2d0040003a0401998640a150160001d020c8142a02858010000200d1a32050a802008
  | 8, 0, 9 => 0x832050a89e160038026404018c8142a02802000000200c640a1513800e000200c640a390a80a00800010060a15014d216004000081f018c8142a2780200004018c8142a02cc4010000200c640a430a80a8580007408031902818050040003a043b80c640a15016000000200c140c0280400e00024c00632050a80a008000100632050a838050040008c04018c8142a0280200004018c8142a54814010000200c640a3b0a866008
  | 8, 0, 10 => 0x1006320504818050040000004218c8142a02801c00000200ccc0a1501488e000207c063205014d4008000100632050300a33004001fc041902854050b002000000200c640a0613c00e000200c640a41814d4008000100632051d854070040000803194cc142a028020000401828540534a78010000200c640a150049e00800010060a398a80a690040000803330c8148a0280200004018c8142a278012d0000200c647d050a89e008
  | 8, 0, 11 => 0x1006323e8280a6a0040000004190280a6a0b001c00fe0200c640a06014010000200c640a040a80a00800010640a150140e16004000080319028e80c0280200004018c8142a02c64010009b0100632050a80a00800010060a150300a0100400008039a8c8142a02802001340200c640a15014010000e8100632050a80a168000103e03050a80a690040000004018c8147b02801c001d018c8142a0286c010000200c640a1501574008
  | 8, 0, 12 => 0x10063205218544f004000080319028180503802000041902854050b4dc010000200c142a02804d200800010fc0319028544f0040000803050a80a690025a00004018c8142a02bb0010000200cfa0a15014d2008000100632050a86a050040000004050a80a690b001c0004018c81405009a801000021a00632050a80a00800010069a1902854010040000803710c8142a0280200004018c81405350012d00000010060a0601400447
  | 8, 0, 13 => 0x200c640a150300a33004800080319028553a0280200004018c8142a0613c01000000112032050a86600700000087e3e82854050038000803190285401000f60000401b04640a1501401000018c8142a028cc36008004e40803190285405004000080319028ec860280200004018c8142a278008900000010060a06014d2007000000632050a89e1b0038027004018c8142a0280200004018c8142a02b9401000020c81476150142c008
  | 8, 0, 14 => 0xc640a151d00a1b004000080319028547b02802000ea0200c640a15004010000200c640a06014004c800010073c190285405004000080319028ec2a0800200004018c9d20a15014010000200c640a3b0300a0080001034031902818050040000894018c8142a02802000000200d1a0a0601400e000200c640a154ec0a008002f8080319028544f0040000004280c8142a02801c001d0207c0632050a80b00087810640a150142c008
  | 8, 0, 15 => 0x100632050a95a4f0040000803050a81805001120010f0200c640a06014010000200c640a1513c00858000740803191f4142a02c000080319028540587002000000e810640a150142ce00020c8142a029a82c00800108080319028544f004000080319028544f34802000043f00c640a029a80100002240640a150142c008004f408031902854050040003a04018c8142a8d016000be021f8060a15014010000200c142a02bc8d2008
  | 8, 1, 0 => 0x10060a430a80a6900400008031902818051180200004018c9e00a15014010000200c640a029a80044800010640a150142d3f0040000832050a820050b002000001281006321501400e000000c640a029a83600700010068d19028544f0040000004018c8142a4c801c00031902854050386c010000e8100632050a80a018004f808031902854050040000803190290c0535002000043f00c142a029a401000000100632050a90e007
  | 8, 1, 1 => 0x50c080319028540500400008031902854056b80200004018c814721513c01000025080632050a80a008002f80803190280a6a0040000803050a80a6900112001410200c640a15014010000200de632050a80a008000100632050a80a3b0040000003050a80a690d801c0004018c8142a02d00010000007408031902818057000100632050300a6a00400008661902854050b002000420202c640a1501401000022400632050300a008
  | 8, 1, 2 => 0x10068d050a818050040008404018c8140535002000000200c640a151d400e000200c640a029a8d2008000100632050a80b440040000803330c8140c02802000043b8c8142a0285801000000100632050154e0070001006320519054050040000632051d854050d8020001d0200c640a15004010005f010060a15014d20080001006320503020050040003a04018ca3c0a15016000f10200c640a15014010000200c142a06014d2008
  | 8, 1, 3 => 0x10ee031902818050040003a043f00c640a1501600004018c814f715014010000200d1a3205014d400800010060a15014d20042c0000803050a80a690032a000000200c64360601400e0021010060a15014d2008000128c031902854050040000803190280a6a4100200004018c8142a02d14010000000008030503002006000100632050a80aa20040000004018c8142a54801c0004018c81405350010b0007f0103e031902854058
  | 8, 1, 4 => 0x10640a150142c00a5c00008031902854330025a00004018c8fe0a1501401000000740632050a80a1b700010074a1902854050040000632050a80a6a0d80200090018c8142a0286c010000e8100632052185405800524080319028540500400008034d0285405008020000401a34142a029a401000a40100632050a80a008000100632050a80a7900400008031902818050007a00004018c8142aa3814010000200c640a151e00a008
  | 8, 1, 5 => 0x748404018c8142a02c0003a04018c8142a029a600004018c8142a09014010000200c640a150154e008003f8080319028540100400008031902854740080200004018c8140c028880100001998640a15014360080001006fb1902854050040003abe0200c640a15016000031902854100286c010000200d0232050a80a008000100632050a866010040003a04018c8142a060160014c0200c640a1501401000022ac0632050a80a008
  | 8, 1, 6 => 0x129a031902854050040000803050a80a4f3480200004018c8140c02858010000200c640a150153a0080000c640a1501436000f40000803190d8540c0280200004018c8142a028dc010000200c640a1501c0096800010060a430a86a05004000ee031902854050d802000000202c640a1501400e0000010060a150300200700074080319028540596c0000803190280a4f3500200004018c8142a07004010000200d3432050a89e008
  | 8, 1, 7 => 0x3a8080319028544f00400008680182854053480200004018c8147615004010000207c640a150142c00800010069519028540500400008031902854783480200004018ca120a150140100000010060a15004d200700011280319028544f00400008031902854054c002000000200c640a009a800e000200c640a150040e008000100632050a80a0e0040000803608c8142a278020001d0200d1a32050a80b0000200d1a32050a876008
  | 8, 1, 8 => 0x10640a150140216004000094e018c8142a02802001410200c640a1513c010000200c640a150162200800074080319028540527c0000632050a80a160d802000041902854050b0012d0000207c0632050300a0080043c0803190285401004000080319028e6053480200004018c8142a080152d0000200d340a15014d20080001034031902854050040000803050a80a693380200004018c8142a02cdc010000200d343205014d4008
  | 8, 1, 9 => 0x100632050300a0100400008031902854051e002000ea0200c640a029a8010000200c640a1501446008000100632050300a004b40000803191f4140c0280200000020c8140c0285800e000007408031902854017000100632050aaa0050040000803190285401350020007e1580c640a1501401000022400632050a802008002f8080319029360500400008031902854011180200004018c814053500221000a78100632050a80a008
  | 8, 1, 10 => 0x10ee031902854010040003e031902854050d802000000200c640a1d01400e0087810a032050a80a0080007408034d0c8142a02c00008c0018c8142a0280200004018c8142a00880010000200c640a155440a008000100632050a89e7900400008031902854059f802000000200c640a0288800e000200ccc32050a802008003a80803050a80a690040003a04018c8142a2780200004018c8142a0800401000000100632050a876007
  | 8, 1, 11 => 0x81f1902854050f3800000401a68142a00801c0003191f4142a0286c010000200c640a150142e00800000640a150142c1b0038000004018c8142a3c801c00000200c640a151e000e00020c81486150142c0080000008030502054050038000803050a80a696b8020000401ad8640a15014010000001006321b0a80a00700548080319028540500400008031902854010b80200004018c8142a008003d000021f8640a150142c008
  | 8, 1, 12 => 0x75d404018c8142a02c0017c041902854050b0020001d0200c142a029a401000018c8142a0280436008000100632098a80a010040000832050a818050b00200004018caa60a1501401000021f80632050300a0080000008031902914050038008404018c8147615002000031902854050d8012d0000200c640a150cc9e0080001006661902854052240003a04018c8140535002000041902854050b0008900000010060a150d40a007
  | 8, 1, 13 => 0x2f808031902818050040000832050a80a16002160014c0200c640a029a80100021010640a150142c008000100632050a80a220040000832050a80a690b00200000128740803190a80ae00a4010060a15014d200800010060a151e00a69004000080319028180500112000fe0200c640a1513c010000000c640a0601436007000100632050a8e84f00400008031902854480280200004018c814860601401000000100632051cc0a007
  | 8, 1, 14 => 0x100632050300a6900400008031902854052680200004018c814760281c010000200c640a028ccd4008000000803190293605003800080319028544f498020000401998640a152640100002234640a150142c008000100632050a80a7100400008031902854054f802000000200c640a279a800e000200c640a1501c9e008000100632050a80216004000080319028742a0280200004018c8140c0c814010002101120031902854008
  | 8, 1, 15 => 0x100632051d8544f004000080319028548a02802000fe0200c640a029a8010000200d1a32050300a008000100632051d00a6a00400008031931c142a0280200004018c8142a02a5c010003f00c640a150143600800010060a150146669004000087e191f4142a0280200004018c8140c028010b000025540632050a80a00800010063205014d4a70040000803190285405aa002000420200c640a060140100000010060a1513cd2007
  | 8, 2, 0 => 0x200c640a398a80a0080000c640a150143600224001fc040182854053480200004018c8142aac014010000200c142a3a014d20080055c0803190285405004002ac04018c8142a0280200003190290c2a0286c01000020840632050a802008
  | 9, 0, 0 => 0x200d1a32050a80a0080200c640a1501400858210100632050a80a0080200c640a15014d20085f0100632050a80a0080200c640a150300a0080200c640a15014004480000c640a15014360070200c640a430a80a008021f80632050a80a008000100632050300a0070200c640a15014020080200c640a15014009680200c647d050a80a00800010640a150142c0070207c0632050a80a008
  | 9, 0, 1 => 0x200c640a15014d4008022400632050a80a008878100632050a80a0080200c640a3b0a80a00800010060a15014d200700010063205014d40070200c640a150140e0087f0100632050a80a0080200c640a151d00a0080200c640a1501466008000100632050a89e0070e8100632050a80a008750100632050a80a0080200d3432050a80a008000100632050a8020070200c640a150149e008
  | 9, 0, 2 => 0x200c640a150142c0080200c640a15014001e8021dc0632050a80a0080200ccc32050a80a0080200c640a150400a0080007408031902854057
  | 10, 0, 0 => 0x100632050a80a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe001c0060001c0600003818e1c40000000000000000000000000000038e071c19b8e71990e0ee66b9735fffc000001ffffffc000000000000001fffc000000001fffffff000000000000000000000e0e00007cf8000000000038e00000e0e00039721fffffffffe000000000000000000
  | 0, 1 => 0xe3800003838000e5c87ffffffffff1c00001c1c00072e400000000000000000000000000000000000000000000038380001f3e000001c70000000000383b99a000000000000007e0ffc0ff01ff07f03c000000000000000070700003e7c00000000001c700003f3f0001fbf0
  | 0, 2 => 0xffffffffff1c7ffffc7c7fff1a37ffff0001fffffffff00000007fffc00f801f01c0001e1f070078fe7c600000000000000000707000000000000000000ff9ff81fe3bfe0ffcfffffffffff8000000e0e00007cf800000000000000000000000000001ffffffffffc738cc87077335cb9a
  | 0, 3 => 0xffffffffff0000001fffffff00000000fffe0000000000000000000000000000003fffffffffffffffffe1c003800c000380c38387031f3e80001ffffff0000001fffffffffff8000fffe000000000ffffffffcf8000000000000000007070000000000000000000000000000000000000
  | 0, 4 => 0x1fffc000000001fffffff000000000000007e0ffc0ff01ff07f03c0000000003ffffffffffffffffffe3ffc7ff3fffc7f3c7c78fce0c17000000000000000000000000e1c07ffffffffffffffff1f1ffff8307c0007fff0038e00007fffffff97200000000000000000070700000000
  | 0, 5 => 0xe3800003838000e5c800e301c60cf1c1ccd1c1c332f2e5400007000038e00000e0ee06397200000000001f83ff03ff87fc1ffeff000000000ffe00000000000000007e00fc03c000fc3ce0e1f0e7cfb3f8e7f1cf9871f19971f1e66868d40000000001f83ff03fc77fc1fc0f
  | 0, 6 => 0xffffffffff001c0600003818e1c400000000007e0ffc0ffe1ff07ffbfc007800e0000000070700003e7c01c003800c000000038380001f3e000001c70000000000383b99a00007800f001c07ff0000fffe0007ffc00007fff003ffffff80000003fffe0000000001f83ff03fc07fc1fc0f
  | 0, 7 => 0xf03e1f8387ffe0787c1c3e1c060980000e00000000000e0e1c0c7cf8000000000000000000000000000001f803f00f000380c00007031c3880e001c0060e39c060383b818e5cc07fc0ff83f000fc3ce0e1f0e7cfb00000000000000000000000038701fffffffffe07c00fc007803e0010
  | 0, 8 => 0xff9ff81fffbfe0ffffffff0000007ffffff1c1c00072e4038e071c198718e66f1f1199468cbe003c007000000000000000000000001e000000000001fffc00000007fff0e38337ffffff1c1dccd72e6bfffffffffc71ffff8181fffc081e0003fff8000000003ffffffe0000
  | 0, 9 => 0xf1c7e38f991c6399bc7c46651a32871c0e3833000e0300001c0c70e23c7ff8ffe7fff8fe7ffff1f9c78ee00000000000000000000000000000000000000e3800003838000e5c878fff1ffcf8e31fcfe3e23f38d19ffffffffffc01801f8071007c00c01f803800c0003f0f00007031c388
  | 0, 10 => 0xfe07fc0fe11c7c1e20607879e3c480fc01f80f71c1f0efcfc3c30e1dbc007800e00007fff8000fffc001e1f803f00f1ffc0f0c7c783c60c13ffffffffffffffffe3e3ffff060f80000000007e0ffc0ff01ff07fe3c0000000003f07fe07ff0ff83f81e00003f000000000038387c380000
  | 0, 11 => 0xfc0000000001f87800000000000071c0e38330000000e0e00007cf8038007001838e00000e0e00039721fffc000001ffffffc00000000000000000000000000003838000000000000000000000000e0e000000003ff07fe0fe3fffe1e0f8ff87018381f803f00f1c7000007070001cb90
  | 0, 12 => 0x1ffc0000000000003fff00007ffffffffffff0000fffe0007ffc00000000003ffffe07fffff83fffe1c7038e0cdc738ccbf3f7335fbfaf1c61c73991c6399a383b99a1a32ffff0000007ffffff00000000000038007001800070180000e06387101fffc000fe003fffffff8000000f
  | 0, 13 => 0xe381c7066001c060383b99ae1c47fff0001fffffffff0000000000003fe071c1fb8e7f9f0e0ee66bf7fc1f803f00f000000038387c39f3e001c00380180003819c1c0604f9f2781ff03fc3fff03c31f1e0f18304c3ff87ff1fc007fff8000fffc001e1ffffff8fe003ffffffffffe000f
  | 0, 14 => 0xfc1fffc78001f879ffffffff9f607fc0ff83f71cff3efcfdfcf7eff838e071c1980000000e0ee668000000003f000000000038387c3800000ffe1ffc7f001ffffc1c3ffff9f7ffe3ffc7fc8e3fcfde3e3f3efdfb407000e0060000e067070181060c9e07fc0ff0fffffffc7c7fffe0c1f
  | 0, 15 => 0xf000000000ffe0001c1c0000f9f07800ffffc07ff0000ffffffffffc000078000000000007fff00000001fffc0000f1ffffffc0000001f3ec00001f80000000001c1c3e1cf9f0071c0e383300000000001c0c00003c007800e0071800071f1000068c01ffc3ff8ffc73fffc7077fffcb9f
  | 1, 0 => 0x1c7000e380000383b99ae5c87fffffffff800fc3ce0e1f0e7cfb03f007e01e00000000000000000001ff03fe0fdc73fcf87077f3dcb9efe3ffc7fe7fffc7e63e3f9fbe7cd801c00380371c03021c1c0c10204bf8e7f1cf9bff80007fff0003ffe01c7038e001c738cc87077335cb90
  | 1, 1 => 0xfffe000380ffffffe0000000fff878e3f1c7cc8e3ffffe3e3fff8d1bfff07fe0fe3fffe1e7ffff873fff81c703800c1c738cc87077031cb98f001e003800000001fffc000f9f007e00fc03c0000000e0e00007cf800007fff1fc0000007ffffffc001e1ffc3ff8ffc738cc87077335cb9a
  | 1, 2 => 0xffffffffff0000000383b99a0000071c0e38330000000000000000003c0ff81fe1fff81e1ffff078fffe7e38fffff3238c7337ffffffe34650001e38c000000001c7c46650000001c0e380371c03021c1dccd0204bff1ffe3fe4718e66f1f1199468ca1c73fff8cdc738ccbfffffffcb9a
  | 1, 3 => 0xe38000000e39c6643838000e5c8071c0e3833000e3320001ccd000280000000000007fff8000fffc001e1ff03fe0fdc73fcf87077335cb9a0fc0000000001f879c1c0000f9f07f1cfe39f37ffe332ffffccd7ffe838e071c19b8e00000e0e00039721e00fc01f0238c03040c080c20401
  | 1, 4 => 0xf001e00380ffe00003e3c00006087803f007c0fff03c31f1e0f18304fc71ffffffc718e66f1f1fffc68dfe38fc71f3238c00038f880003460f1c7e003801c6399bc7c40001a3078e30001cc8e31ccd00000000d1940000000003fe7ff97f8effebff3e1f803f00f1c73f0f3f3f7c39fbfc
  | 1, 5 => 0xe001c7060e39c060383b99ae5cc071c0e383371cffff1c1dffff2e7ffffffffffc718e66f1f1199468cbe38fc71f320000000000000000000e39fffc660000001fffffff0000781ffffffffff03c31f1ffff8307c3fe07fc1fb8e71990e0ee66b9734007000e00dc700c087070305cb92
  | 1, 6 => 0xfc01f8078001f8780003818e1c47800fe39c07ff0000ffffccd7ffc03f007e01e00070187070e063e7d1e07c00070fffc0f0c00000000c130ffe1ffc7f001f879c1c3e1cf9f607e00ffe3f800fc3ce0e1ffffcfbc0000000000718e66f1f1199468cbff83ff07f0000000000000000000
  | 1, 7 => 0x1e07c0000000003e3c1e300007ffff001c07fffffffffe0007ffc3c007800e03ff80000000000000001c7038e0cdc738cc80007031c388f001e00380e380001f9f8000fdf800000000007ff03c31f1e0f18304fc00781fe03ff80000f8f078c18200003fff8f00000003ffffffff3ec
  | 1, 8 => 0x1e000000000001fffc000f9f007e00fc03c000ffffe0e1ffffcfbfc007800e038e00000e0e00039721e00fc01f03ffc0307fff80c3fff10fc01f8000001f879c1c3e1cf9f078e3f1c7cc8001c0ce0e03020c193c71f8e3e67ff8e66ffff1997ffebe07fffff0fffc0f0fffffffe0c13
  | 1, 9 => 0x1c70000000000383b99a0000781ff03fc3fff00001f1e000030403fe07fc1f8007f9f7070fe7be7dc1ffc38e0ffc73fffc7077335cb9ff007e00f811c6399bc7c46651a3287ff0ffe3f800000000000000000038e071c19bffffff8e0ee66bfffe1ffc3f00fe003ffff8387c39f3ef
  | 1, 10 => 0xfc01f8078001f8780003e1c00067fff0000337ffffff000000072e683f007e01e0007e1e70700003e7c00000000001f83fff3ff87ff9ffeffffe00007fffffffe00000000007f800f001c07ff03c3fffe0f1fffcc0007fffe1c0000007ffffffc18260003c00001c700003fff8001fbf0
  | 1, 11 => 0xe381c7066e39c664383b99a000000000000007e0ffc0fffffffff03c38e071c19b8e00000e0ee66b97200000000001fffff0ffc7ffc7fc1ff000000000ffe0001f9f8000fdf800000000007e0ffffff01fffff03c38e07ff19b8e71990e0effff9735e073c0e70dffc0c087c783040c12
  | 1, 12 => 0xe381c706600000000000000e1c07ffff1c7ff8e3ffffe3e23328d1bc00f801f01c0001e18000078c0007e003c00701ffc00038380001f3e0f03fe00380ffe07863e3c00006087f00fe01f07ffe030ffffc0c7ffe00000000003f1ffe6fff1ff97f8dfe38fc71f33fffffff8f88ccbffff
  | 1, 13 => 0x1f80000000001c1c0000f9f00000ffffc00000000ffffffffffc3c7078e0e60718e0671f1181068c81ffc0000fe003fffc0000000000ffe3ffc7fe7ffe07863e3c1e30609fffffffe007fffffffffffff80003c000000003ff80000e0e000397201c003f00c000380c38387c39f3e8
  | 1, 14 => 0xffc1ff83f8001f879c1c3e1cf9f6071c0e38337ffe3f31f1fcfdf3e6c38e071c19b8e70180e0ee06397301f803800c0003f0f38387031f3e8ffc1ff83f8ffe0001fffc000fff87fffffffff800ffff0001fff8003ffff8000003fffffff0700003e7c00003c00001c700003fff8001cb90
  | 1, 15 => 0xffe1ffc7f001f8780003e1c00067ffffffffffffffff00000000000038e071c1980000000e0e000000001f8c3f18f2003f3f78387cfbf3edf001ff8380ffe0001ffffe1cfff8071f0e3e33f1ce3f31c1dcfdf2e6c3f007e01e0007e1e7070f873e7d80000000001f83ff03fffffffffff
  | 2, 0 => 0xfffe000387ffffffe000000006098000ffffcc8000000fffffff8d194000071c0038e00000e0e000397201f803ff8f0003f0f38387ffff3ec0000000000ffffffffe03fe0fffff800f001c07ff0000fffe0000000038e071c19b8e71990e0e00039721e003c00701ffc00007070001cb90
  | 2, 1 => 0xfffe1f8078fffffffc1c3e1cf9f600e301c60c8001ccd0000332800143f007e01e0007e1e7070f8700001e38fc71f33ffc7f3ffff8fce3c77ffffe07fffffffffe3e3c1e3060f80000000007ffffff00000007ffffc007800e000000007fff000000001ff03fe0fc003fcf80007f3c000e
  | 2, 2 => 0xe39fc7066e39c665ffff99ae5cd07ff0ffe3ffffffff1f1ffff8307c38e071c19b8e71990e0ee66b9735e38fc71f3200000038f88cca0000f001e38f801c60001c7c46651a30071c0ffe3ff1ce3321c1dffff2e7fffffffffffff81e18f8f078c1827e07fc0ff0e000000000000000000
  | 2, 3 => 0xffffe00000ffffffffffc000000000000000007ff0000fffe0007ffc000078e3e6400000071f1199468cbff83fffff1ffff0f3ffffffffffcfffe1ff07effffffff9fbf9efdff0000000000000fc3ce0e1f0e7cfb038e000019b8e71990000000397341f803fe0f0003f0f3f3f7f3df3ec
  | 2, 4 => 0xfc1ff8078001f879ffffe1cf9f67f1cfffff37ffe332ffffffffffe8000781fe1c0000000f8f078c1827ffffffffffc738ccbfffffffcb9affffffffffe39fe7df9fbf9efdff7ffffffe007ffffff0000000000003f07fff1e0007e1e7070f873e7d81c703800c1c738cc80007031c388
  | 2, 5 => 0xffffff83f8fffffffffffe1cfffe00000000000000000fffffffffffc00000000038e71990e0ee66b97341f803f00f000000038387c380000fff9fff3feffffe7dfffff9effff00000000000000000fffffff8000038e07fc19b8e71997e7efe7b9735fffc3f00f1ffffffc00000000000
  | 2, 6 => 0xf000000380ffe00000000000fff87ffffffe3c7ffffffffffffffcfb3c007fffe03ff80007fff0003ffe1fffffff8cdffffffffffffffcb9affffffffff0000001fffc00000007fffffffffffffffffffe0007ffc00000000ffc00000000000003fffe1f83fff8f00000003ffffffe0000
  | 2, 7 => 0xfc0000078001f8780000000f9f67fff0e00307ffffff0001c0c70e23fffff1cf9bffffffffffe66bfff5fffffffffffff8ccbffff335fffa0e001f8060001c061c1c3e1ce1c47fffffffff8000000e0e1f0e00003fff871c19bffffff800000000001ffffc00701ffffffc00000000000
  | 2, 8 => 0xfc01f8000001f879c1c3e1c00007800ffffc00000000fffffff8000000007ff1fc0000000000fffc001e1c0038e0c000380c07077335c388ffffffffffffffffe383b99ae5cd7fffffffff800fc3cffffffffcfb3ffff8e3e67fffffff1f1199468ca1c7038e0cdc738cc800000000000
  | 2, 9 => 0xffffffffffffffffffffffff000007fcfffe3f71cff3effffffffeff83807fff1800070187fffffff8711ffffc0ff0fffffffc7c783c60c13fffe0003ff0000000000000000007fffffffffffffc3cfffff0e7fff3fffffffe03ffffffffffffffffe1fffc3ff8ffffffffc0007ffe000f
  | 2, 10 => 0xfffffffffffffffffc1c3e1cf9f67fff0e38007ffffff1c1dccd00003ffffffffffff80007fffffffffe01c7038e001c738cc870773340000f001e00000ffe0001fffc00000007fff0fc0007ffffffe0e1f0e00003f8e7f1cf9b8e71990e0ee66b97341f803f00f0003f0f000000000000
  | 2, 11 => 0x1c73fff8cdc738cc87077335cb9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe001c0060209c060484b818e1c43b6d76dbffc90928092912a04b97c78e0f1c39b8e71991e1ee66b9735fffe249001ffffffd252a56e91208925fffc0049492d7fffffff20403b6d76dbffdb5b694f6f56a47fffc5040a083138e10081e1e20239721ffffffffff2424a024a44a812e5f
  | 0, 1 => 0x76daedb7fff3965217d7ad48f7effffffffffff9cb290bebd6a47bf7d596ab2dbbe484940490895025c3e49009202a049490539391011f3e089253e780049492d6faffbbf20402125424b15fe0ffc0ff01ff07f03cd241a487529a920a7a7a2023f7e06920d243a9cf49053f3f1011fbf0
  | 0, 2 => 0xebefd7df3b1c7bfdf87877f71a37bb6d0001ffdb5b69400000006fdfc92b925754c9293ebf27227afe7c7124a74d00092925adf5fb57e4080565aacb6efff9ffa1fe7bfe8ffcfffffffffffdb5b694f6f56a47fffd9b2b365dee404940494095025c9fffffffffffe73cecafaf7bb5efdf
  | 0, 3 => 0xffffffffffdb5b7d7fffffffb76fc492fffe00000000092912a0000000000000001b7b6bfb6b76afda3405d00ba02e049790d39397031f3e80000edb7ff00000016d6ad48b76fd6d2fffea836f6d7fffffffffcf8000012400000000007272202081015b4a249000dbdb5fd252a56e9120
  | 0, 4 => 0x9d35fffcc4cb492d7fffffffa5482b2d565b77ff0ffc0ff11ff07f87d092a1258aff7ffffffb7fffffb5fa2ff45fd1fb686f2c6c68fce0c17040008004020840204848808e1c06dbfdb7f57edadbeb1b1bbfb8307e74d7fff313af34bdffffffff972000005040008200000f0f10104080
  | 0, 5 => 0x34906921d4e7a4829f9f8808fdf80aab155666f1c38d93c3c736f2e547040f083138e30181e1ee0639720edb5db6ffffd7ff53ffd7fd1fffffdb5124800ffedafe92952b7489017e02fc0bc125fc3ce4e5f0e7cfb3aaa7554cc871e39361e1c64868d48495596c57fa3ff03fcf7fd1fc8f
  | 0, 6 => 0xffffffffffb29e5616d6bd58f7efb36566cbbdfe5ffd4ffe5ff47ffbfd247a48f52da920a7b7a2023ffe05d00ba02e049690539395011f3e808203c70004108244787b99a20407a48f491ea7ff2414fffe4047ffc22497fff00092920a494895012240cd959b2ef7f83ff03fe07fc1fe4f
  | 0, 7 => 0x591a5f82879209551c9cbe1c264996402e80a81256434e4e5c0c7cf805040a083120800000808000214205f80bf02f0413c0c29297831e3cc1e103c20e4e39c060787b818e5cc1ffc3ff8ff535fe3cf4f5f8e7eff85040a083128a10081a1a20239721326a64d10806800ac006802e0010
  | 0, 8 => 0x76daedb7ffffbffa9fffbfe8ffffffff9d34627ffffff7d7ed5ff6ec078e0f1c39a39c726a8a98c963475e923d247a924000024a400012e508925fb680049492d7fffdabf20407fff9f3c737ffffff7d7fddff6eeb2dbe5b78ac616df58181dfdc081f5b4bfffaa092925affffffff62c0
  | 0, 9 => 0xe1c7c38f191c6399b87846651a328f1c1e3873514e2303435c8c72e6bc7ff8ffe7f7d8fe7eded1f9c78ee49009202a000000020200001224034906921d4e3840217978808f5e870f7e1ef8d8e31fcfc3c23f38d19ea6954d24400180178061005c00c05f803c00c0497f0f19197439d3a8
  | 0, 10 => 0xce079c0e6138dc1e24e4f879e3c498fc31f8cf6391f0ed8d83c30e1dbd247a48f524824b5c9484ade5ca05f80bf02f092a450e262c947224ccb6f96de2b595b7d616177f70207a325464b35fe4ffd0ff25ff47fe3d092b3658aff07fe07ff2ffa3f91f124abf900092925afb7bfd7e4080
  | 0, 11 => 0xafe51248006dffafe92952b748901f5c3eb8fb535a614f4f54847efe87840f083938e50081e1ea0239731fffe74d189ffffffd656a56f9b3014102820c4c3000007878808a5484492ada40024a496bedeed5f902036d46da8ab36d6c140d8dd85018387fa0ff43f9c72c042f2f5811ebdc
  | 0, 12 => 0x92416dc0000092d600037f700007ffffffffffffb694ffff6a47fffd092a1258aff7ffea7fb7ffa3fb5e7d70fae3edcf79cdbf3f7335fbfa68e23c7319552ab4c787b99a3a72ffffada4a87ffffffc9ca95becd807840f083928a70181a1ae06397310497d2405692a4a03fff9010408f
  | 0, 13 => 0x1e383c70e6e39c664787b99ae5cd7fff8925fffffffff494a95befdfcfbe0f1c7fb9efb9b1e1ee66bf7fc5f80bf02f0497f0f39397c39f3ec25c04b815824a7839c9c8e0cf9f2681fd03f43eda03c31b1a0f18304c2db85b70ac006df58000dfdc001f16dffff85692b6fafffffffe408f
  | 0, 14 => 0xafe5fffd786dffaffffffffff9f61ffc3ff8ff73dff3efcfdfcf7eff878e0f1c39b0c61911e1ee66a95341200bf000000120a39397c3840802fee5fdd7b24bffffc9cbffff9f7f7e3efc7bc9e7fcfde7e7f3efdfb487010e0460108e066060181060c9a07f40fd0fb692fac6c6a7ee0c13
  | 0, 15 => 0xf491490150ffe4829dbdc808f9f07edaffffea7ff6d7fffffffffffc20007a480012500007fff20208100edb40002f16d6da500000001b36c2d805f815024ad879c9cbe1cf9f00f1c1e3873410c2203435c8c52a6b8207040c4071820261e1000068c03efc7df9dfc73efecf0f7fffcb9f
  | 1, 0 => 0x1c303c70c4e38c264787b99ae5c87fffffffffdb5febcf6f5fae7fffcbf017e05e00048004040900244983ef07de1ddc73ece8f0f7f3dcb9ede3fbc7ee7fbdc7e67e7f9fbe7cd881c103843618030218180c10204bfae7f5cfdbffd30a7fffa423fff43c7078e189c738cc8f0f7335cb90
  | 1, 1 => 0x76da0003d4b6b6d280000000dfb870e3e1c78c8e35defc3c2b7b8d197ff47fe8ff3fffe1e7ffff873fff83c7078c1c9c738cc8f0f7135cb98f491e923d4ffe4829fffc808fff817e02fc0bc125b414e4e56047cfb22497fff0ad2524b5fffffffc811e3efc7df9dfc73cec8f0f7bb5cb9f
  | 1, 2 => 0xffffffffffd31a7457d7bddab76f8f1c1e3873410820010110804286bd2ffa5ff5fff93ebffff27afffe7d3cffffe32bad77bfffffffe74e58105c38c000841093878466500000c1c1e384361843223c3dccd1224bbf1f7e3de471ce66e1e199966cdb3e7bfff9cdd7badeffffffffcb9a
  | 1, 3 => 0x1e383860c4e39c664787989ae5c805140a2811000c32200018c90002800000000000024b580004adc00007ff0ffe3fdcf7fcfbf3f7f3dfbfe2fc05b015024bf879c9c9a1cf9f07f5cfeb9fb7ffe736ffffccd7ffe878e0f1c39b8e51081e1ea4239735800f001c0230803040c080c20401
  | 1, 4 => 0xd011a02284db40000363400006086003c00700aca01c30b0a07181007871f1e7cec718e66e1e19d9468dfc38f871e3238c52130f088803465e1c7c30b101c6399b87842251a30306100018c8a1148400000000d195092a1258aff67ff97f96ffebfb1e7fa0ff43f9cf7f0f3f3f7c39fbfc
  | 1, 5 => 0x1e303c70e4e39c264787b99ae5cc0f1c1e387371ceb7b3c3dddff2e6bfffffffffe79cf66e9e99d967cffc38f871e3220042020a0088024459f3dfffce6cb596d7fffffffa54d681fd27f57eda03c31b1b2f18307cffe1ffc7fb8e79995e5ef66bd7bc287050e18dc708c48f0f1315cb92
  | 1, 6 => 0x2fc05f817824bf879c9cbe1cf9f67e58feb9ea7ff6536ffffccd7ffc0bf017e05e092fa1a7272f063e7d8a03400050f2400a0000000000c132fee5fdd7b24bfd79c9cbf5cf9f797e02fcabd925fc3ce4e5fae7cfbc0000000000318626a0a108942041ffa3ff47f924240024a448012e5c
  | 1, 7 => 0x8025a07c00494028636341e300007ffffdb5ea7fffffffffed5ffffc3d247a48f53ff920a6ded00037ee03c7078e1cdc738cc8f0f7335cb9af491e923d4f7a4829fdf8808fff8000000000024a0143090a0518000340d681fa136d00a18d8d078c18200001db6af00000002dad5a9162cc
  | 1, 8 => 0xa481e921506de4829fffc808f9f017e02fc0bc125fd7fe4e5f5ffcfb3d247a48f53ce10085f5e2023dfa1e92fd25fabffc9357fff90d3fff12fc05f815024bf879c9cbe1cf9f070e3e1c78c8a11c8cc2c03220d197d75faebf77ff9e6effff39b7ffebb27ffffd0fb692fafffffffe4c93
  | 1, 9 => 0x1c303c70c4c308244787b99aa548681fd03f43eda02801b1a0a00304cbfa17f45e892ff9f7272fe7be7dc3cf478e1dfc73cec8f0f7335cb9fc007800e011c6199a86842650a1085b70b6e15800928000012a00003c78e0f1c39b9ef39b1e1ee66bb7745f94bf02f6497faf39397c39f3ef
  | 1, 10 => 0xb40168028001b050000361400063b6d0000735b5b694000000066ce8bf017e05e092fe1e7272f873e7d88495092c57f97fff3fd97ff9fdafffff12482bffffffe92952b74897fa48f491ea7ff2557fffe455fffc22497fffa1d2524b5fffffffc99276923d243a9dfc9053fff9011fbf0
  | 1, 11 => 0x1e383c70e6e39c664787b99ae5cd2125424b15feaffebff6ffffff23c78e0f1c39b8e71991e1ee66b97348495092c57fabff0ffc2ffc7fc0ff4916921d4ffe4829fbfc808fdf82125424b15fe0ffebff01ffbff03c7cf0fbf39b8e75bd9e1effff9735a07340e50db680c086c683040c12
  | 1, 12 => 0x1e383c70e6a294420686a908e5cd71e7e1c79d8e39ecdc3c23328d1bc00b801700c0001e18000078c0007e923d247a9ffc9053fff9011fff0d03fa06a84db4078636340a306087f48fe91fa7ffe434ffffc0c7ffe1092a1258aff1ffe6ffa1ff97f85fc38f871e3279cf3770f08ccab565
  | 1, 13 => 0x2d805f815024a4829c9cac08f9f0000076dbea0000000b6b56a45bb4387070e0c60718e0661e1181068c804940000560024a000000000000fde3fbc7ee7db5078636361e3870dfffffffe007fffffffffffffb4683d244a08313ff920a3ebf2023b7605f00bf02e0497b0f39397c39f3e8
  | 1, 14 => 0xffd1ffa3fcb6bf879edebe1cfffe0f1c1e387375ee3733d3fcddf2e6878e0f1c39b8e71181e1ee46397345f80be02e0497f0f39397439f3e8ffd1ffa3fcfff6829fffec08fffe7fffffffffc90dbeb9291bfbcb97ffffd6d2543fffffff6f76affe7c12823d24189d788043fff9011cb90
  | 1, 15 => 0xb6e16dc2b001b55000037540007fffffffffffffffffdbdbbfbefdfc78e0f1c39b0c41001e1ea42295345f8cbf1af2497f3f79397cfbf3edfd91ffa3d4ffed879ffffe1cfff80f1f1e3e73f1ce3f33c3dcfdf2e6cff41fe87f29afe1e7a7af873f7f88495092c57f83ff03fc97fd1fc8f
  | 2, 0 => 0xffff124a87ffffffe92952b74e99c492ffff8ca4a496bfffffff9931470c0f1c3138e10081e1ea42397205fc8bfbaf0497f5ff9397ffff3ec424a84962bfcbffa9fe03fe0fe97fa48f491ea7ff2414fffe4047ffc078e0f1c39b8e71991e1ee66b9735e923d247a9ffc9053fff9011fff0
  | 2, 1 => 0xffff5fc978fffffffdbdfebff9f600a301460480018c9000033280014bf017e05e092fe1e7272f873e7d9c38f871e32bac773f2f28dce3465d27fa07eafdb5278636341e3060f80000000001252414000000024483d247a48f536d00007fff2022dda016d02da0540036ca80006f2c000e
  | 2, 2 => 0x9e39fd70e6ebdc665ffff99ae5cd05b70b6e15a4adbeb090bbfb8003cfae1f5c7db8e71995e5ee66bd7b5c38f871e3230863270f08cca2445e185c38f101c6189b87846651a300f1c1e7a77f1ce3323c3deed72e7fffffffffff6d49e1cdcd978e5cbfa07f40fd0f2400a0048402800c13
  | 2, 3 => 0xfffffb6800ffffffffffdabf68d0000000000036f24146d6e404346800003061c6400000041401100488bffebfffff9ffff5ffffffffffffcffff7ff9feffffffffbfffbffdff00000000001256c3c6464d0e34680586000039a8a51080000000316345fc0ffe2f0cb7f4fbf3f7f3df3ec
  | 2, 4 => 0xafc1ffa1786dff879ffffe1cf9f67fdefffffb7ffef7fffffffffffe8000280da1c000000090805001827fffffffffff7befeffffffffefdffffffffffff7bff7dfdfbfdefffffffffffe007ffffffdbdbbfba4482bf97fff5e092fe1e7b7afd73e7d83c703880c1c738cc8b0b7135c388
  | 2, 5 => 0xffffffebfcfffffffffffebffffe0000000000000000024244041020000000000018630991616626983005f80bf02f000360a39397c3962ccfff9fff3feffffe7dfffff9effff000000000024a496b6d6ed5f902007ce1ffc39b8e759d7e7efe7b9735fffebf92f1fffffff272ed6fb36c
  | 2, 6 => 0x74900003d4b6a48280000000dfb87ffffffebc7ffffffffffffffcfb3f6d7ffff53ff920a7fffb523ffe1fffffff9cdffffffffffffffdbbaffffffffffdb52501fffed48b76fffffffffffffffffffffffffffffc0000000ffc000000000000025cbf5fcbfffaf092b65affffffff62cc
  | 2, 7 => 0x26c000017824b68280000000d9b67fff8f24307ffffff6d6fd5ff4ea3fffffdefdbffffffffffeefffff5fffffffffffffdedbffffbb5ffff0f005f8060209d071c9cbe1ce1c47fffffffffc90daa8f6f5fae5bb7ffffcf9e39bffffffacadcedf3675fffff6d7a9fffffff6f6a56fbf70
  | 2, 8 => 0x2fc05f800024bf879c9cbe1c68d07edaffffea6da496bfffffffdbb4000001250ac00000000009500001e1c4078e0c0c3384c8f0f7335c388fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4f3c67ffffffe5e55bdd6aca3c7078e1cdc738cc860663258b1a
  | 2, 9 => 0xffffffffffffffffffffffffffffdffefffeff77fff7fffffffffeffa3c97fff181a774bdffffffff8711ffff64fd0fffffffd6d6a7ee9d3376da0003ff92125000000000972fffffffffffffffebcfffffae7ffffffffffff53ffffffffffffffffe1fffe2db857ffffffd252efee912f
  | 2, 10 => 0xffffffffffffffffffffffffffffffff9f3c007ffffff7d7fddfb4683fffffffffffffffffffffffffffe3c7078e001c738cc8f0f7334c180f491e92000ffe4829fffc80868d07fffafe4007ffffffedeff5fb4683fae7f5cfdbce71995f5ee66bdfb45f80bf02f0497f0f30306c29b36c
  | 2, 11 => 0x13e7bfff9cdc738ccafaf7bb5cb9a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 345 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 345 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 345 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 345 then wireAt i else 0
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
  | 5 => 6
  | 6 => 59
  | 7 => 409
  | 8 => 477
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8c857ee3892d4788795932e078e40dc92f3b481f0f2095ad
  | 6, 0 => 0xfff2a859fe19035aef63c25ce9588eede639d85eddfe50e8dba0352bd236c2d6d07810f2ca132439c9bfff38c5dab71bc1ed8917bf4ff015be2bac87bcaf58ddb73abc5ab3856edfb1dbfb0db0165148ac661f1ea6f1829ba6b57597a3a21b15a33c3520a16a29099fca03639358e156915c244d90695744874859c9853a32f76ffcf0b269efa3fe6932d08f63b7d2595e6c85cb5cb45a425c481f0a5a4d11534c489f864a41502942a5a8da4289f1953fafe1663e9e78622b5e12762902c3f11b388053174f6e1514e6531a0bc154dc0743aceb06d353ef04eb2c550414f929024d93530208112301294fc5
  | 7, 0 => 0x268b58172604191425dd4c872543d5b823eeb04a23daaaca23a2aace2398168020d7c669208cecac206c5824200418631ec9a6f71ec922211e89ccb61d6f7c091cbc460c1c8d0fad1c5e9a9f1c463f541b265ac11acd78dd19f6988819edad7f19cc3351193520121931313f19011df917e67a601784a5ec16e9f60016d5794f166030cc165ad6cc161db57d15c9631713cca60e13a5768b137d159a1279452912244500120d0f3e118364151167acd0105fae6e0ff2c9fb0e9463140e7fe8620e18e35e0e150fb00b5dff560a35e04f099bbbfc0962ca5207b3f6a5069311150593684105593a4404d04f75037b898702d6b59701ed1a4101520e14006f4674
  | 7, 1 => 0x4ab7752c4a6d35bf48a074f0485aadf0484b38dc46a5bd27468e74ce4594ea5f4552fee744e89d09445e0ad843d6d2d5438d9ffd43271bac428bfec1426c37d5421ddd714108e50440cb0ceb40adb8bf406ff8b64062af313f4cc78b3edaabed3daeaf7e3d7f4eaa3d459d153cef233b3b63b54d3a7aec1c39b58883395d73d2380da3c337970a7e37754f5e3698b3b835d2ac5935ab76f5347ab70e3449c64132958d94327dfa0532226dfb30fe9cc530be63352e6d20802d5eedfb2d4a41062cc663a72ca043cc2c9b14692b92157d2b6264c42b25da452a9d141729e34875293cc1c1293a71f928e7344628a985ec28727a4427cddfab276c2f1926bde4b6
  | 7, 2 => 0x79f6d08479d53a6d79d4591d797f781b79473eb675fe789e759330d27516bf6673ed845973196ec2727fd6507219f05b71e382527199e6aa716ac3be70ff8aad7047e4446fe18a426e295eb96df680d76cf2899a6ca2f2a26c15e9156b7f01cc6a5d6d8d6810395f679e922066fc8cd36522b22b6401096263e0daa362369c916200f1186105ed176039df885e7a48b85e21f32a5c5f392f5c539b3d5ba8fc525b8ca6ef5a82492a5a6ac51a5a1bef2859b50b9859a76ea158e63e395810bbf356b5173b56a319c9563cbfc755440f9954f0ea9852e892b352d7e4e851920652517d8ba0510ba27b508cb8124e350ad14d3e1ed84d1e74774c83a5fa4b467cb2
  | 7, 3 => 0x9bc412cd9b0e5f319ab3a5e79a552cae993a630598f0df7497248a2996c5a9eb954e69d194b872569274984b92043f4f90ea7f4990cb44529021a2cd901c17b58f212ce38f203fe48f0439188e441ff08df2c8258d4717c78d38fc838d2a907c8d0967c28c5bedf68b2393b98ace89978a89fb078a344baf898c180c89602e078850a225880affe887ef607b87e64047875bae1686d476138698f625868b433b8647bd1d85caad4c856331c085325e86848f9194847892e4841b59318406884283bdb7d783af9dc382688dbc82649a2082632a1a817ed13380b062338096d1e38045f8ba800a23d07ef40c837e61588b7e36f1407b35cfc17ada59fa7a94adbc
  | 7, 4 => 0xce143b7dcd3d5fe9cc496e56cb176c72c9cf63c2c9544dabc945605bc861f688c8605c18c7ff40e8c7383d11c6354925c56630fac47709d4c3418c63c295c503c2931cfdc1d2ac37c18f8f05c16ce0f6bf7ad17dbdde9a4abdd7fd38bd71a336bbc864ccbb3418a8bace1b3bba4c07dbb9375b9fb7ae08a2b777c4cfb754e947b678c9cab5582c3eb5179399b4b13997b398956eb350a29bb2df2d80b2de4f3db1a7239cb1a56d88b03607c1afa095e0ac71c6afac6b4aeea920f00ca750c4cfa711bd3ba597a390a53e5d47a4cde5cda4b7ded9a2d128c4a1cdfa4aa1af4b50a1147e11a11191f49f55cc2d9f28fb8b9edd66de9d65f69e9d46d0fb9d199266
  | 7, 5 => 0xeeb3e26fee587d50ee0f2c2aedb5ee6decfdd758ea7e72b0ea34180ee9f35729e9d6bf0ce9c8c069e99d712be8d49d57e878840de7e545a2e5e99108e5d309aae574d706e4d7559fe4cb9d88e4951a20e485ba91e3d9d697e38db4d9e2dbfd61e2269ec9e1ed1569e1db0a1ce13de105e0dd078ce02ea024e01c9ac7df9f142bdf0d0535debad3e1dc022e61db8828b0db2c0f0edae8fa02da9f1017da222d67d9bea2ced960f761d84c0d0fd74fbb92d6377cd4d633f60ad63069a2d6037abbd5f04245d5723b89d515bb5fd46a395dd3d7d611d3c8e790d39c51fed3628d8ed1d9204fd0f9b3c2d0e5cc5ed02833bad0070b00cf1008b0cefcf6b9ced06394
  | 7, 6 => 0xff8e5b83fd9c6aa0fc868856fc5978d2fbb3eaeffb7b65c8fa6b6002f893c2a6f860be5ef8534844f7aedcd5f6819ca5f64e45d9f5100085f48dc47df477ac20f47418e3f2d5091bf29d48ebf2801299f1ee5b8bf14c2303f1417604ef68ee2ceefdf988
  | 8, 0 => 0x1d6cc1251d12c60c1ceb37d71c429a3b1b23c1681aea0a4d1a8a871e1a69146e19cec221194af0fa191da051190c087618668b0217beeb92179e9253168f19c115ecdf7b15c9f8f4158378621472a59a13d5d67113a62290136e7e03133beb4813172ba712afea6011a74fbc1147512f1134d98b1133706110fb98ac0ff72b020f8b0a810ebc67fb0dd52f760c8c6ab90c5d09e50c3965cf0b0609310ab35a530a944c7d0a7c280e0a7b81a909d68ccf09b19a350958a75709362f25090539cd088e2d4807db97c806eb5efe068504fc05dedabf04782a1603b7b653039fa6b50335e21d02364b0c01dbcf0800e490f200ddf2a30028e6e600274461002734cd
  | 8, 1 => 0x443d19be4340ea8c4315416943007ac44273a13c4272782d426ce24241f729fd41a5e610416b83fa41579f7d40bb7374404f1c0b3f3c68383e95daab3e8e344a3d5b38783d421e443cd658e83ac0c3fa3ab903833a5d6d8d394fb8b438e1339038b5980338066d9637933a55378e462f36b8da2f3674907336703f89360b263135d682b23517af453415ef49340a2dc332b0d2f13281b02f327bf0533242a89b31e4c1ee313616a930f8a7682ee480802de250752dbc729b2c54b4db2b6edaf12b61d0852ae1f8ba2a709c1529c14690299e18fb29488055292cd5a02651bd622603f20d24582c842386ef3922a83ace20e76f1520d53b2f207f55311f54e029
  | 8, 2 => 0x63e0daa3637cf86f62e4a8246256236e61ea5a3f61aab76f61437d3a5fe8db155faa0f485f0070025e76f40d5dfdfb1f5cd9d4965ccd19515c8529465c09abb45b642e405b104e755abc8ed05a5db14f58d9d417586cdc5d5843cc145709eed656e8bb2356cab36256bc14ea55eec6f454faa4b653af9a6d53a138d5536d36bc52f4ce4052c743405288adbf5259d3f651e8ca485146eedb4fd860234f47666b4f23b3f54d654bd94d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b68370a4982a83a493fdda9490f85aa48c49ed0485d335648262bfc4824f9f1479eb2bf462e36a1460f7327455186bb454ab35b4518904744fac7644464ac9d
  | 8, 3 => 0x7f4e6f717ee8f9c37e66cd0b7e439ce07dbe67387cd1c3137bf5a68f7b71e4607b560a617b4f81ea7b4906297b0410d47a915ed17a7d51517a73dcc579e4cdcf796de2c778e8b0d578bbf1df781bbe8877f911f8778082467761408c770394487656ba3b762e800a7610422375ae762f75835276757993917546e97a74755ecb7433b9e7723112c2712eded3712e11c771246430709f29e06fed42076fe334a96fc605806e9f6f316ddf9bf86db13d6a6d7021b16ce1db266bdfc9916ba28d866aad1ab56a43e0666990f2506905f1de68cac957687be4eb67fd978d679d2e7c668492776633c4bb65a071736589e6d065386bc5650d018564fe0ced642c250c
  | 8, 4 => 0xa7451c10a729c84aa6c36e48a6132c8fa4bc5e18a493f4f9a3bc95ada390573ea34944c9a2dc573ea2b5914ca2856c09a12276089fdffdca9f665d639e6b37349e57715f9e2ebeaa9d7dd3be9d74f3089d5b548d9d4346a79c35912b9b2729919af4a6149a1f044199b0d3c299a889eb9980045f9953801d980b9786973ed5bb973e1753971576b39631d63d95cf9faa946db52f93ed392e92e93b1e924c0e44904481bd90063eec8ebfc4d98e6174548cf5db518cbc55858bfe1f158bd5dd3d8b313f378abc432d8a31c075891d8b73873abcfc86b3f4e8863e8dca8584a56f85096e75848e733984833e2e8335bccb8245fc6c808328c3805cdfa18040ebe5
  | 8, 5 => 0xcaada87dcaa8a944ca247a61c8df9adec88e04d1c8200e9bc8056c20c74fc98cc749d4ecc5abd77cc5abd254c3edbbc0c397ce49c33e8f23c31a71ffc25b793ec2054b3fc0b1d38bc05ae385c01f313fbf932072bf043721be46a967bde04f65bd919daabd29a123bceb6dddbca76cc7bc2f8825bbec2fc5bbe65413baf6b536ba7e2584b94a71c2b9344ae2b8d96746b8c5c946b7f3667ab6e81122b6c6f64cb54ee1f2b5416367b3a73663b36f1e86b2eae545b29d1a79b1b9b89cb1835a13b0ba412eb074c118afe6373aaed3962eaec60e88ae13f666adeac070acfa78fdac0707d9aa8f5ebaa9dcb0daa9167427a8a06769a89c5e09a87d0737a7b45779
  | 8, 6 => 0xef463ff4ee43f5cfec4d3744ec49cb77eb9a0147ea6b2033e9c11186e9b0e5b2e955a311e7a23e5ee7919837e646e807e5b9d19ce5b3348ae59bb07ae4fa4eb6e4f1973be42de242e3e7eb29e1daa23be15a8946dfdc66f4df995cf2df333469ded08536de2301cddd4e61d9dcdb46dbdcae7700db9cc1d4da3bba91d9ce1a0cd980a4dad965f631d92f797bd909a4cbd8a178c2d8a058a1d85ec19bd76b586dd744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd436f57fd303e22ad2ef3c3dd2e7ae7fd12c9509d0cad57cd0c5d5bfd0a58c92d0198869cf539ec1cf2bfc21cee4c0d7cdfdc547cd087d4bccaea0ebcb644391cb4cccc0cacc134f
  | 8, 7 => 0xffdc5800ff4ee851fe4a5a22fdcbb131fd95197efc481500fbb7c077fb8c9ad2fb7f6cb6fb7dff07faea3f8cf8213c27f7e6f7f4f649ea54f5b7f4c5f589f083f4ea3e47f42190f3f4063ffcf3f7ad9df3481209f2d80fa1f2806609f1585dc2f0cb414af0ca0198f09436cef08bbb4aef56e089
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fc9544dabc2f82f95ac905a359222e77085e9baae7b9511f56992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe82eaf1240227957f719d9378511f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10820294654843000000042080e5080210c002a401086008465480300
  | 6, 0 => 0x4a9004218021080354c0000c62a2404800688430000000000008008021080128c212a6000000084101c01084298005880210c00006218040400200842004e0b20a18075480210c0100c21026001e20084300011284218000084154801000d1086000000000001000004208080000210405382c8286009815055300420344018020184204c00004010840084200123000032a4210027041100c0000621804048406880300
  | 6, 1 => 0x20094210c00004002a4008006884300ca1084298003880210c0000ca90040000000000014a0244218005480210c01084022a60000300c4202401082a98021080048c01382088060084068803004a0344218025195210c01084a01c600000008410100180621012001a210c0100ca90860180210853004a9284218003880210c01000b1086000061151202
  | 7, 0 => 0x24011000000000000c004c0aa400002540e2000001c6a9000008001880000000042040006884200000000000000002038800000d100400000089420000000000010001221080000c620240000200842000002a0b1000000a038800004a108400000180e200003008a90100184254800008a82c40000000c010200308649000009421080000c62124000015416200001284a9000008021080000000000040000884200
  | 7, 1 => 0x300649000000001840800001a020400300c42020012803100000160388000060188404000000000300000000000000000000000000a02040000000002000000000180094210800004212a400002008420000108429000008435480000c620a40000000101020032a401000001a210800000000000600000c41020032a05100000c0304800000000000000324c82000000000001000800288000000000000002100a200
  | 7, 2 => 0x100421000001a210800000c8a840000000d0102003006a90000000000000000912a400002600620000300429000001235480000ca90840000300c420200024051000008403880000000000040020016200000240510000080210800000b10840000000c0102000000000080000200400000001c204000000e102000006808100000210404000900c4000000012102003004a9000009402880000401084000000006102
  | 7, 3 => 0x8208100084028800000a82840000000000030001c2a900000c031080800c212a40000300c4202001302a90000081200800000901c4000026002200000320510000000454408000902c400000005010200000620810009810480000000a0204000000000100000000018000005840800000000020000080100001004210000084214800000018820400300c4202000b20a1000008021080000001802040000012102
  | 7, 4 => 0x8000030040800401aa4000020012200001284a90000000430408000000000200210152000000000000000800288000040108400000280220000000010810000000000c00000000020061109200000000000180080018800000100c40000211152000000062081000150388000000000004006310120000100421000008415480000000000020020084200000000000100012210800008a81c400001640a200
  | 7, 5 => 0x3081000005444080000000002000008410100100421000000004040800c010a40000000c0102000008208100080210800004a12a400002000e200000000000180012054800004201c4000000000003001000b1000000205880000000042040000000002000000b0810000a0188000000000000000000000300000000018000000000c0000000000000485520000000000010005415480000000000000020095200
  | 7, 6 => 0x1302a90000080210800006a1aa40000204802000002407100000980088000000000002000640a200000140b1000000030040800ca80c400000001210200000070810000004840800c00aa4000026041200003004a90000000340408000302c4000000000001001280710000000000000000000c20400000161000000442100000000000080000180204001641420000000000000000000000000401084000006884200
  | 7, 7 => 0x18018442480000001082000000016102000040310000080454800000c814400000010c10200100421000008015480000c2102400000008410000000000008008004880000002082040004884200003006a900000002104040000000002001640a200000006208100000000004000018820400314c420000034401000000000000c004a108400000000000000000280810000005840000c212a4000000000000
  | 7, 8 => 0x1800d5018800004001c400000080e200000040310000180154800000b0044000000002102000008008100080210800000a82840000028062000002c4210000080210800000020020400300c42020010042100000942108000000000004000089520000000000018000235480000208804000000084101000244a10000016008800004002a4000060109200000b2051000000000000800000000060002802200
  | 7, 9 => 0x7081000160088000000108202000280e200000344210000000000000000b0144000000002102001284210000195008800000301c400006540a2000002c0310000000000008000002c20000610c920000000000010018c42480000c402c40000000000000000062081000802108000040108400000088420000000000010000a25480000000000020000084100000146a9000000000840800090144000025406200
  | 7, 10 => 0x128421000000000000400000000040000915200000000000000000018408000d100400000640a20000108429000018c41480000401084000000855200001806090000054154800000021820400324c820000000000008018420480000ca814400000000000300108051000008004880000000000060004802200000000000180095058800000018020400314c4200000344010000000000000006a82c4000020094200
  | 7, 11 => 0x1806210100000038408008a80c400000285520000000000008000004040800c620240000000161000000c2a90000012028800004202c4000000000000001302a90000000310408000900c400001640a200003004a900001842548000020880400002008420000000070810000005840800c01924000000084101003008490000015008800002c81440000350d52000001c0b10000000018408000000000200000c0102
  | 7, 12 => 0x48162000000000001800802108000000024204000000000000000000000001a21080000000000060000000001000140a9000000203880000000000000060055200001004210000000058408000c8a84000005406200003006a900000003104080000000006000291520000130031000008403880000401084000000000000
  | 8, 0 => 0x620800000000000c000000000200000801000000042880000003544000000024204000000000200000000018000000000c000001c20000000000000000000001000002004000000000004000000000200000600800000000000000001002000000002100000000000000000210400000000000000000000020000000000800000000080000000006000000000000000010800000000840800000142000000000002
  | 8, 1 => 0x800002004000000014200000004010000000000000000000000800000000020000012100000000708000000028400000000000600000061000000020080000000384000000000002000000e102000000b08000000000004000018020400000c0102000000000100000054400000002a200000008410000000408800000001840800000a820000000d510000000000008000000000800000000040000115100
  | 8, 2 => 0x6208000000008408000001c2000000000001000000b08000000310408000000c200000008410000000000018000030440000000000040000002100000000000080000008400000002c20400000000030000000000800004144000000000004000001210200000000018000020040000000242000000104102000000b081000004344000000082200000000000000000000010000005840000001082000000100102
  | 8, 3 => 0x6a0800000031440000001082000000000000000000108100000000008000000000600000801000000000001000000184000000000006000010910000000070800000000000c000000000000000000010000000000000000284000000108200000009510000000000008000000000000000000040000002100000000b0800000005440000000aa200000000000300000010810000000000000000242000000016100
  | 8, 4 => 0x8a880000000484000000188200000000000200000000018000000000c000022a200000000a100000000108000000000008000001c204000000e1000000020880000000084000000180200000000e102000000308000000008400000000c204000008410000000000010000000000400000000020000080100000000308100000320400000002a200000000000000000050800000000000c00000000000000000001
  | 8, 5 => 0x210400000002c204000000a100000000000080000018400000002c204000000a100000000108000000048400000000c200000000000100000000010000003840800001082000000006100000002008000000058400000001c200000000e1000000007081000000084000000000006000000210200000400800000000000c0000000002000000000300000030810000000000c00000000060000000003
  | 8, 6 => 0x60880000000184000000000006000011510000000090810000001840800001aa2000000000000000004208000000058408000020a20000000000010000007081000000284000000004200000000e100000006288000000000004000000c2040000000002000000000180000000008000000000000000000000000020880000000000080000000000000000a100000002a8800000005840000000000000000080100
  | 8, 7 => 0x100000404400000000c2000000055100000004a880000000000040000000004000000000300000420800000005840000001002000000015100000000000080000000008000000000000000c410200000090800000005040000000000040000016100000006408000000038400000000000400001011000000000000800003004080000014200000001610000000000008000001840000000000020000094100
  | 8, 8 => 0x4a0800000001840000000242000000000002000002a8800000000000800000000000000000002000000b080000003244000000218204000000000200000000018000020040000000000060000016100000000000100000008400000002c20000000c1100000006a08000000454408000018a20000000000010000000000000000084000000180200000001610200000050800000020040000000000040000084100
  | 8, 9 => 0x90800000020040000000042000000012102000000000000000150400000000000600000061000000080880000003244000000014200000000000100000050800000003840000000000000000000000000000000000000000008000002420000000000020000007080000000184000000212200000000000100000050800000000000000001082000000000000000000108000000000008000002c2000000000001
  | 8, 10 => 0x70800000001840000000000040000000000000000108100000354400000002c200000000000200000000018000000000c00000000040000012102000006a8800000021040000000000020000000002000000b08000000310408000001420000000c410200000000010000000000000001282000000000001000000308000000000008000001c200000000000300000420800000021440000000000020000012102
  | 8, 11 => 0x800002544000000000006000008410000000090800000031040800000242040000000002000000000180000210400000002c20000000801000000000001000002104000000004200000000000300000000008000000000c0000028200000000e10000000000008000000000000001002000000002100000006008100000028400000001c200000000000200000620810000000000c000002820000000c8100
  | 8, 12 => 0x508000000210400000002420000000951000000000001800000284000000000000000005510000000828800000000000800000042000000000002000000308000000000008000012820000000c9100000000b0800000000000c000000000000000801000000062081000000384000000102200000000210000000070810000000000800000000040000006100000000000000000200400000000c2040000000001
  | 8, 13 => 0xb08000000000004000010020000000000020000042880000000000040000004200000000000300000408800000035040000000a8200000010110000000050800000002840000001082000000115100000000b0810000030040000000000020000006100000008688000000000008000000000200001091000000009080000000000080000000004000000e10000000420800000004840000001282000000000003
  | 8, 14 => 0xc0102000000000180000210400000000c20000000951000000003080000000384000000024200000001610000000400800000000000c00000000040000012100000004008000000058400000001c200000000e100000006008100000100400000000420400000061000000086880000003004080000000004000000000000000000008000000000c00000042000000012100
  | 9, 0 => 0x20000000001000000000000000000000000000000200000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 140 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 140 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 670 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 670 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 521 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 521 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282345449778798201555853927400865792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100702__k11_aux

theorem PEqualNP.Outside.V_meta_100702__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345449778798201555853927400865792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345449778798201555853927400865792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100702__k11_aux.upper, PEqualNP.Outside.V_meta_100702__k11_aux.lower⟩
