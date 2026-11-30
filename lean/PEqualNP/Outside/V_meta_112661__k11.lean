import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112661__k11_aux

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
def goal_122 : Nat := 0xffff0000cc000000cc00000000000000ffff0000cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0f0000000f000000000000000fffff0f0f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff0f0f000a000f000000000000000fffff0f0f000a000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0fc000000fc00000000000000fffff0f0fc000000fc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0fc00a000fc00000000000000fffff0f0fc00a000fc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (74, 90), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [26, 26, 42, 48, 50, 50, 56, 56, 74, 80, 82, 82, 88, 88, 96, 98, 104, 106]
def r2sG : List Nat := [58, 90, 58, 112, 58, 114, 58, 120, 90, 112, 90, 114, 90, 120, 112, 114, 120, 122]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [90375143963248]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xcc71e8d37f03f03efb8041fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77fabf7ffff8555fffaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (36, 100), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (68, 100), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (96, 112), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 28, 36, 44, 44, 48, 52, 52, 56, 56, 68, 76, 76, 80, 84, 84, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [60, 92, 100, 60, 108, 112, 60, 116, 60, 120, 100, 92, 108, 112, 92, 116, 92, 120, 100, 112, 108, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [83752338078820]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c03fc0f8f8f31b1b03737fffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3eb7fdafafaf35b5b57777fffeb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (28, 60), (28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 100), (69, 77), (69, 101), (73, 77), (76, 77), (76, 92), (76, 108), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 100), (96, 112), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [13, 28, 28, 29, 29, 36, 37, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 69, 73, 76, 76, 76, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [77, 60, 92, 61, 93, 100, 101, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 100, 77, 101, 77, 77, 92, 108, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 100, 112, 101, 113, 108, 120, 109, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [115677113115760, 58400101459004, 83752352828772, 83946902483036, 115642954707044, 83688197799004, 93583935562829, 62867205284924, 115815074260080, 83756649823332, 114539148177764]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 29
  | 6 => 138
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc30b6affb9959a8f0206635e909c9b4e3c2ca22adafd494a496a5b8a1f538758daf92f3875e66e381e3472a807e88977c85809f7c72d00774f11e636cf79c666b62e8a362bf36f65b068bbb5851d2e6547c790a54199e144a71794d42bd9aa9416c5e9f32f0c6b31789b94a129e54f40302bca0
  | 6, 0 => 0x721698877151dd387108ca776fd08d8f6f868d206ea831c66e8678806e145a0b6b6a8dd4668cf683663b838f65f9c6096478d9876422a2ec62fb93fc62bf36f66248cd755bef35945b719aa55ae2ed605a72ab8556afb06e4c99fa3e49bfaa24473f0402458b199e45881f9e44bcb20b4406d36a43459c033fe498da3e8d54623cc3300e3c5dacc63beb15943b42634e3ab3b6093a2ccf1539449ceb34ca3c1f345f24ad34311f753178ef1d30e16dc22c07dfb32bfbe4872a53580229605de0280abaea27d1060b2516073023d79c13230fc90722abcf352253daa81fd7840e1b4021d01a3d0cf5159f1e9e0c33af110a89ffb009a8cf5e04958a0f00cc62f9
  | 6, 1 => 0xe2ccd924e269e89ce04a872ddd22299ed8bc3bfed89473b4d7daa985d7ca5fdad61221bdcf57856ece189fc0cc8fa5d9c7d0af62c600064cc57e3c9cc568cf9fc54e5d6bc046b60bbf47c6ebbdc46414bd54db6ebcc574f4b5e2a448b5cae217b4cbf2f7b1f1b266b1657212b0f9ce72ae2f43c7ab927ca7ab643628aa2f3cf5a5d9237fa426f42ba38004c0a0e1cb029ff5a5989d952cbd9cc79a979b8a75cc9aceb855959baac09245cfde91a37d288c700fe18b634550887391b287e4e46d85f13fbb8562927681c111387df7bdbe7d9a8d127d6910797d33b5df7a9f80fe78a78b3976eb40fe7451403e742122b773bf584e7330ab09731587a7731430b7
  | 6, 2 => 0xfd5160f5fc70ee6efa0dd59ef67356c6f56a379cf23c4207eac65b21ea0bed13e9b1ff7ee6ec9396
  | 7, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8fd89473b4d61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eb31c75feab927ca7aa938d87a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0000000000000000333300003333000033330000333300000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000cccc000000000000cccc0000000000033002200330022003300220033002200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c000033333030333330300000000000000000c0c0c0c080808080c0c0c0c0808080830003000300030003000300030003000c8008800c8008800c8008800c80088033003300330033003300330033003300cccc0000cccc0000c0c00000c0c000022222222222222222222222222222222
  | 0, 2 => 0xccccc0c000000000ccccc0c0000000030303030300030003000300030003000cccccccc00000000cc00cc00000000033003300330033000000000000000000c0c0c0c0c0c08080c0c0c0c0c0c080830303030303030303030303000000000cccccccc0000000000000000000000000000000000000003333333333333333
  | 0, 3 => 0xcc008800cc008800cc000000cc0000030303030303030303030000030300000cccc0000cccc00000000000000000003300330033003300330033000000000000cc44cc00cc44cc00cc44cc00cc44cf00020003000200030002000300020000000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333
  | 0, 4 => 0xcc00cc00cc008800cc00cc00cc0088033002000330020003300200033002000c0c0c0c000000000c0c0c0c0000000033333333303030300000000000000000cccc8800cccc8800cccc8800cccc88033000000330000003300000033000000cc00cc0000000000cc00cc00000000033333333330033000000000000000000
  | 0, 5 => 0x888888888888888800000000000000022222222222222223333333333333333cccc8888cccc8888cccc0000cccc00033333333303030303333333330303030cccc0000cccc0000cccc0000000000033333333333322220000000000000000cccc0000cccc8888cccc0000cccc888b3333333000000003030303000000000
  | 0, 6 => 0x88cc88cc88cc88cc88cc88cc88cc88cf333333333333333303030303030303000cc00cc00cc00cc00cc00cc00cc00cf3333333222222223333333322222222cc00cc00c000c000cc00cc00c000c0033333333333333333300330033003300444444444444444444444444444444473332222333322223333222233332222
  | 0, 7 => 0xcccccccc88888888888888888888888b3033303330333033303330333033303cccccccc88008800cccccccc880088033003300330033003300000033000000ccccc0c0ccccc0c0ccccc0c0ccccc0c33303330333033303330333033303330cccccccc80808080cccccccc808080833333333333333333333333300000000
  | 0, 8 => 0xcccc0000c0c00000cccc0000c0c00003200320032003200320032003200320000c000c000c000c000c000c000c000c23232323232323232323232323232323c8c88888c8c88888c8c88888c8c888891001100110011001100110011001100880088008800880088008800880088000000000222222220000000022222222
  | 0, 9 => 0xcccccccc88888888cccccccc000000033332222333322222222222222222222cc00c000cc00c000cc00c000cc00c0033333333333300003333333333330000cccccccccccc8888cccccccccccc888b33320203333202033332020333320200ccc0ccc0ccc0ccc0ccc0ccc0ccc0cce0202020202020202020202020202020
  | 0, 10 => 0x4444444400000000444444473333333330033003333333333003300c0c0c0c0c0c0c0c0c000c000c000c0000001111000011110000111100001111cc888888cc888888cc888888cc88888b3333333222222220000000000000000cccc0000cc000000cccc0000cc0000033333333000000003333000000000000
  | 0, 11 => 0xcccc0000cccc0000cc000000cc0000033332222333322220000000000000000cccccccccc00cc00cc00cc00cc00cc033003300220022003300330022002200404040404040404040404040404040411111111111111110000000000000000c8c8c8c888888888c8c8c8c88888888b0303030300030003030303030003000
  | 0, 12 => 0x8000800080008000800080008000800332233222222222233223322222222220000888800008888000088880000888b3003300330033003000300030003000c0c08080c0c08080c0c08080c0c080833333333333333333333000033330000cccc888888888888cccc88888888888b3333300333333003333330033333300
  | 0, 13 => 0x33223322332233223322332233223322cccccccccccccccc888888888888888b2323232323232323232323232323232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8186081ca1010132014302026002970c304005081810100a10316100143150220a2840c2898050c2890822a402060405420a1e2072840c346005081858100a10509101d42060414028406080805
  | 5, 0, 1 => 0x40c280aa5522809800a18528101d42064e0402840c9808050c2928848a111a202014321022102840c7c08050828f083aa18e0110454206026c02840c04d005
  | 6, 0, 0 => 0x103251820030008c0501320180040c29b080ec0020602d402f600d0206141403000819981100180040cc808828c018061404c006001030a02212300201030a02c58004601850100c00206141402f600b82061404030008b430a0201802c0c2928800c0022b14044006
  | 6, 0, 1 => 0x18501626003000c28098800180040c280bf00c002061015a80600d020602d403000819f011001803d081850100c00206780440060011d8a1e2003000818501108180040ce860800c01c840c28080600e030a02208b0008180b76a018004601808c00c0030a2a044006
  | 6, 0, 2 => 0x125061404030008180889201801008185080ac0083408185016001030a90140300091c501100180040d1808800c0020602222806001030118c403000818501880180040c2a18100c0020a02c4c806004020614057b000818501840180040c0808800c0020644060806
  | 6, 0, 3 => 0x1030190d403000944501100180040c046005ec0035014044006013c2061404030008185019c0180041404c805ec0023b0c304006001034d022003000c2809800bd804c062808800c0020618200076001030a02dc0300961030a020180040c2a08500c000040c080805
  | 6, 0, 4 => 0x105080a6403006810501320180560c8408800c0030a1014c006001030a242003006818501300180040c2aa8800c002060305a806001030a0350030008185011a0180040d4c50100c0030a02a04006001030a10140300681030a0201801008180886ac0020614040526
  | 6, 0, 5 => 0x11186140403000818502020180040c2ac8100c00b8614044006001030a3c2003000804435320180040c2ac0800c0020a02244006004020614060b000c0443530018010081850190c002300c080806001030a035c030008180886a0180040c3040500c01a040c046006
  | 6, 0, 6 => 0x10501826403002010301182180040c0464800c008041404419600185018260030008280c832018004600c50100c00806140441860018501906003000818501103980040d7408800c0020615700806001030a036c0300201030a022180040c7008800c00206140405a6
  | 6, 0, 7 => 0x1808c1060030008185310a01800a0220c9800c002300c05a8060c0c50110008b80081808c100180040c280e300c00262140441d6001050110640300098430a02018006140441800c0026044044006001030119040300082af8110018004601850500c00206140405e6
  | 6, 0, 8 => 0x1008c030a02c0020602333806001030162d40300081b30a020180040c2a20500c0171008185016001008c106403000819f080a0180041404ce500c0020603904006
  | 7, 0, 0 => 0x81850110008b840ce85011001c206140441900e1030a02944007001030a02017b3808185011001da040c2808800e1030a022001d708185011000a380081850162018206148408800e1030a023c40070818568022003840c2808c1001c004601850100d5820614044007
  | 7, 0, 1 => 0x8185011014039008185011001c0040c280c100c008040c280886001030a032003040c29b011001c23b0c2808800e1030a0220007708185220220038008180886a018206140441800f30206140440070818501d220038008185080a018034081850100cb020614044007
  | 7, 0, 2 => 0x40da85011001c206642808800e1180614044007081818a02200384c4185011001c0040c0460800c0020a0220c806001850110600304c0185011001c206140443500e0020614044006
  | 8, 0, 0 => 0x20614044006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf3b80000003ff01ff81efff0c4786003fc0001fffe00000007fe00303c011e061f000f3b879ffffffffe00000
  | 0, 1 => 0xf0007807803ffee00000000c03079fe40000e00079fc0c00460187fc3c0f1e079f00ffc007807b33321d99659
  | 0, 2 => 0x7fff800000e00079fff0000781e03c3c0f000000000f03079ffc003cee1e7e0ff0000000000000001fffff
  | 0, 3 => 0xc0f004780078003cee1e01e00ffc0000003c3c0f1e07803f0ffb87e7800000000061fff003f801f8403fffe0001f
  | 0, 4 => 0xf0f004781e7c03c001e061f000000079f83fc3cee00000c0ffc47ff87c03c001e001ef00000781e03ffc0f000000
  | 0, 5 => 0xcccc8700000333321dfffffccffc77fe07bfc3ceffffff00ffc07fe003ffff1c0000000ffc77fe07ffc00001e7e0
  | 0, 6 => 0xcfcfc7e7f9e7fffffe1e7ff0f0fc387e183ff321dffff9f00038781e7fffffffe079f33337899a69b33ff1dffe5f
  | 0, 7 => 0xffcc87665967ffc3f1e1f9fffc0047fffe7c3c0f1e001e00fffbffffffc3fcfffe7ffff0c037fffe7fffffffffe0
  | 0, 8 => 0xf007fe07b0300f18079f000f03878183fff31df9e59cccf8767d97cc0c0e060186c0c00460186403321c00019
  | 0, 9 => 0xffcc877fff8333ff1d9965900f038781e7fffff01ffffeffffc77ffffc03ff0dffe5fffffc7ffe18000300c18659
  | 0, 10 => 0x337880001bffc0f1fffff000f3b801e7ccc00e2001a0ccfc877e597fff321c0000000f0007fe07bfc0001ff800
  | 0, 11 => 0xffc078007b33ff1c00000fff03c781e7fc30011e0799000338818698cccde200000cccc8767dfe40000e01e7ff
  | 0, 12 => 0x1867f3321df97d9cc0007001907c3c0f00079f000f0307997fffffffff81ecccc877ff967c3fff1fff9f
  | 0, 13 => 0x3f3f2fdf97dfffffffe65967333eff9f7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x555f3f8515d6abff41ffa9eaaa0c0506003feab8bfffeaaaaac07fea2b83d475ea69f555f3faf9fffffffff55d75
  | 0, 1 => 0x5f102f8a7bffffff55d75554e2faf9fed4154f4aa79fc0d51d6a9a7fc3d4f5ea79faaffd07fea7b33323d99659
  | 0, 2 => 0xffaae2ffffa9557cfebe7ffffaae2ffffabc3d4f540515555f3faf9ffd557cfebe7ffffaae2d57580000000aa28a
  | 0, 3 => 0xe0f51d7a9a7d557cfebe7ffaaffd0556053c3d4f5ea79f1f0ae2856581015474aa69f55002f80158401547400015
  | 0, 4 => 0xf0f53d7a9e7f83d475ea69f550a22af9fabffffff55d75eaffdd7ffa7e83d441ea29ef0a0207a9e2bffffff55d75
  | 0, 5 => 0xcccc8f44514733323dbb6dbeeffdf7ffb7ffffffffffffaaffd07fea7bffffff55d75aaffdd7fea7ffeab8bfffea
  | 0, 6 => 0xcfcecfe779e7fffffffffff0f0ac2856183ffbbbfffffbf0f53d7a9e7ffffffffffff33337099a69bbbff7dffedf
  | 0, 7 => 0xffeeeff77de7ebd7f5ebf9fffeeefffffefc3d4f5ea79fffffffffffffd7fcfffe7ffffeeefffffeffffffffffff
  | 0, 8 => 0xaaffd07fea7b4354f5aa79f050a02850183bbb33dd9e59ccdf9f6fdb7cc0c4c062186c0c40d62186401103400011
  | 0, 9 => 0xffeeefffffefbbff7ddde5df0f53d7a9e7fffffcbffffeffffffffffffbbff7dffedfafaac2d5618111303c98659
  | 0, 10 => 0x1110000013fffffffffff555f3faf9ffc44008200120ecfd9f7edb7fffbbbf55d71aaffd07fea7bfeab8bfffea
  | 0, 11 => 0xaaffd07fea7bbbff7d55c55ffffffffffffc390b5ea79b111330898698cccdc244924ddceafefdfed557cfebe7ff
  | 0, 12 => 0x40440d221867f3b2bdfb7db44000f001107c3d4f5ea79f445f1f2f9b7ffffffffffffeeeecf7ffb6febfff5fff9f
  | 0, 13 => 0x3f3f6fdfb7dffffffff77df7777effbf7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 107 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 107 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 107 then wireAt i else 0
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
  | 6 => 29
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf11d51c2e7bcb50ad7801811d5ff1043c3e03a50c3c59946bff9652cb71e4c67b598b56bb31c75feabdaa921aa938d87a07f801a96a7afdc954d41447e417bfd746d3b225c54911353a46f214feaa6fa46e10234328aca9e3225475623fd6e6c2034d4b712a98a23111bbd090b3484ef0656eec8
  | 7, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 138 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 138 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (68, 100), (70, 102), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [26, 26, 28, 28, 30, 30, 36, 38, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 68, 70, 74, 76, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [58, 90, 60, 92, 62, 94, 100, 102, 58, 60, 108, 62, 110, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 100, 102, 90, 92, 108, 94, 110, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [94790437452400, 116746744524900, 116918914278512, 94687758804058, 59503925683258, 83752371501668, 61772001862716, 97093815002204, 61772005401660, 85959984823396, 116884722446436, 92582824262244, 96998050642544]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 23
  | 6 => 73
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd59a4c7
  | 4, 0 => 0x82a0ca8b39d995041fafc0f5188c45fe
  | 5, 0 => 0xfe50f5cdebd820fdd804597fc2579abac141a19eb86dc145ac8920eb9fcc55369012c07f8528a9907c4014826b3f11e7660939bd59587bb94c2fb132326926f92b56262b2b457639280c29122097b8e30a5cef3c09cfa664066c5442
  | 6, 0 => 0xe42f692ee40e2048de441b76d7dcbb9cd53f521ed24bfe9bd13923f7d0d2d7bac0e5ddb8b9965a73b8114d91b2850204b07a5041affe837badb1ba19abe7c392a91deb29a5fb77a3a419e321a0aa4f929d7f6765919ac70b9151a8c790e8d0e18870eb7686a2d2a282e6237c818f51a680c1530d74fd9582721a0e6b6a12ba946554d61060b214fe5e2e1a3a548c194f522d71cf510853e94f3ab7d24900c2cb47d0e34d38ed4b973391c027321fc6b12f2285752cc3c19829f9e92f24ddc689233de51b20b6c2f51e7f40b41a44a582194f897817bcb809177acd191756431315d5123d149880960fcd62960bd32a630b71a2b90813ade30794ed700114de3f
  | 6, 1 => 0xfb022fcef8bc6304f77c9c79f3f8209ef1baf8f2ef1d8f74eed5a2e6eb478e99e630d416
  | 7, 0 => 0xfb022fceef1d8f74d37497c9c9dcc0d1c4b9451ab75da4bbafb03a38a6db65159ea5623e91edaff88ed5037683f0f7ea74fd9582743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a800a800a800a800a800a800a80155555554000000015555555400000002a8000002a8000002a8000002a80000054545454545454545454545454545454aaaaa0a0aaaaa0a0000000000000000155554140000000015555414000000002a0000002a0000002a0000002a00000055555555555555550000000000000000
  | 0, 1 => 0x88888888888888888888888888888889555555555401540000000000000000000000000000000002aaaaaaaaaaaaaaad4545050545450505454505054545050aa00aa00aa00aa00aa00aa00aa00aa0151500001515000015150000151500002aaaa8282aaaa8282aaaa8282aaaa82855550000555500005555000055550000
  | 0, 2 => 0xa8a0a0a0a8a0a0a0a8a0a0a0a8a0a0a004041414040414140404141404041416aaa8000000000002aaa800000000000555555555555000000000000000000000000aaaa0000aaaa0000aaaa0000aaab50014001500140015001400150014002a802a80000000002a802a800000000050505050505050505050505050505050
  | 0, 3 => 0x2222222222222222222222222222222355555555555555555555555400000002a802a802a802a802a802a800000000055550000555500005555000000000000aaaaaaaa0000000000000000000000015554000154000001540000015400000002a802a802a802a802a802a802a802a81550155015501550155015501550155
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0001555400015554000000000000000000022222aaaa2222aaaa2222aaaa2222aaa80000000555555550000000055555555aa008800aa008800aa008800aa00880151415141514151415141514151415142a802aaaaa802aaaaa802aaaaa802aaac4440000444400004444000044440000
  | 0, 5 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaab55555401555554015555540155555402a8028002a8028002a8028002a80280055555555555555555500550055005500aa00aa00aa00aa000000000000000001100110011001100110011001100110002828282828282828282828282828282d5555555000000005555000000000000
  | 0, 6 => 0x220022002200220022002200220022011155115511551155115511551155115402a8000002a8000002a8000002a800044000000440000004400000044000000aaaaaaaa00000000aa00aa000000000154015401540000015401540154000002aaa80002a8000002aaa80002a80000011110000111100001111000011110000
  | 0, 7 => 0xaaaa8888aaaa8888aaaa8888aaaa888955415541554155415541554155415542aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a1555555551111111111111111111111100808080808080808080808080808080d5555555550055005500550055005500
  | 0, 8 => 0x55555555550055005555555555005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0xc2c50340c240804042038040c142034
  | 5, 0, 0 => 0x18410300140061004800500343080e4140061014b805001840c24014006102cb00500545901e51400612203805001840518014006122c50050018390260140020a407805001841220014008224078e5001840b080d400d0c2058c5
  | 5, 0, 1 => 0x83a4079b50c20390006d801c164079b50018d101e01400612142005001840c3201400616309805
  | 6, 0, 0 => 0x3430b203c9b000c9c5901e998006102c82500c0040b08412006000840b203c03000c211901e018006101421000c003082080c806001840b444003000c210901e0183080a4078036e0031c164078060018590404c03000c2058c2001800d0c205903ec00f08164079b6
  | 6, 0, 1 => 0x34308164103000c216901e018006164151300c003090a4078060c205842000db800018407200140060a4079300c00686102c80f6001842c203d5b000c205aa52018006101481f00c003083a4078060034308203ccb00102c7a94801800610147a900c0042816407806
  | 6, 0, 2 => 0x343080a407b000cc45901e018006163d49300c003150a4078060018404206403000c2c21026018006101482000c0030816418006001840b3ea403000c2080f5e018006102c39000c003081628800600184040e4003000c202901e0180065c1480f00c0030820a8c806
  | 6, 0, 3 => 0x1840b20dc03000c2029054018006101c80f00c0030820d8c806001880f324c0300001840b1801400610407b500c003080a41a00600205b3203c03000c2081f3201800d0c2059054c00309102c20060018432203c03000c207a9320180061640f9300c0068816407a46
  | 6, 0, 4 => 0x308203cc80600185904a4c03000c2059074018006102c83900c003081641b00600185901e4c03000c8480f2601800610e080f00c0030816814806
  | 7, 0, 0 => 0x18405203c030610f85901e01c308164078056e19388164078070cb840b203c03801a1840b203d8309102c80f00e1840b084078070c205901e4c03bd0c205901e01cf06102c80f00e00308164100060c205901e64038610f05901e01c30816ec80f00e0030816407806
  | 7, 0, 1 => 0x184101e6403000c2c80f26018006102c81f00c00308163d48061a1840b203c03800c2058420018308164078036e1840b0a407807801840b203c038610545901e01c33f102c80f00e0030816415006
  | 8, 0, 0 => 0x30816407806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0003e001f3fff00007fffc000e00070003fcc1fbf8fdfff00fffd8000000000007ffec000000000003fffffff800000
  | 0, 1 => 0xcc19b30cd9b3ffe03e0000000000007fffff001fbd8fdefff0e03e701f3f001f800fc03f00fffdfffeff00ffc07fe03f
  | 0, 2 => 0x1e3d8f1effffe0427021000000007fe000ffffc0000000ff003f801fc000003c001e3ff00000701f00001e3d8f1efc
  | 0, 3 => 0x33e64cf3264cffffffffffc0f0e03e701f0000ffc07fe000ff000000000000e00070003f0f1fc18fe0c03fffc1ffe0c0
  | 0, 4 => 0xffffffffe03f00ffc0000000ff19bf8cdff300ffff80003fc0e03270193fc01e3f8f1fffffe03ff01fff0019800cc033
  | 0, 5 => 0xff1fff8fffc0f0fffe7fff3f00e03c701e3ffffffff01f3ff0e03e000000c00032001933ffe1c270e103ff00007fe000
  | 0, 6 => 0x30e00c70060ccf1ff38ff9f3001fc00fe000000000000033ff0000701f00f0e000701f3f00e0007fe03f00e64073200c
  | 0, 7 => 0xccfff37ff9bff0fe3fff1fffff19b37ffff3fcf9bf7cdfbfffffff8f1efcff19b30cd9b333e040702000ffe03e701f3f
  | 0, 8 => 0xffe03e7fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd06abe355f3fff9569ffffd5a0ea96754b3fdd7fbfbfdfffffffffcab4eaff9569ffffd5806a96354b3fffffffcab4ea
  | 0, 1 => 0xcc39b31cd9b3ffffffcab4ea000000354b15dd7fbfbfdffff0eabe755f3f887f963fcb3fffffffffffffaaffd67feb3f
  | 0, 2 => 0xd57ebfbf5fff228040402000aa95407feb15ffffffcab4ea5500298014c0d06abe355f3ff08028755f15555e3daf1efc
  | 0, 3 => 0x33c64ce3264cfffffffffffff0eabe755f3faaffd67feb3fff9569cab4c0aaffd67feb3f0f15418aa0c02f9541caa0c0
  | 0, 4 => 0xffffffffffffaaffd64aa02add39bb9cddf3006a9600002ae0eab6755b3fd57ebfbf5ffff5eabff55fff8839921cc933
  | 0, 5 => 0x5f15698ab4c0fafffe7fff3ff0eabe755f3ffffffffffffff0eabe40142ac028b2145933aaa1c250e103ff9569ffffd5
  | 0, 6 => 0x30c20c61060ccf3df39ef9f30a15400aa000802892144933ff9569ffffd5f0eabe755f3faaffd67feb3f22c64463220c
  | 0, 7 => 0xeefff77ffbbff5febfff5fffffbdfbfffff7fcfbbf7ddfbfffffffefbefeffbdfbdefdf3228040402000ffffffffffff
  | 0, 8 => 0xffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
  | 5 => 5
  | 6 => 31
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd24bfe9bc0d72cd783f349cd510853e90604a796
  | 6, 0 => 0xea489a9fe6641d04df64ab5bd3864eabd37497c9cbfa0de6cb6de26dc9dcc0d1b75da4bb83f0f7ea8329b9df7bdbd96d78a8109f7829dace74da41bc70b5af5c6c59f8686806fd8b672c3e1666e4770a64bac1cc59c88df7556cd20e427ffe9d313480692c0bc92f2029ed421f376cbd1c041e2e14e06d2411d0d488
  | 7, 0 => 0xffa47019ce630649be7047f67d93125060b05f565f4485972ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18020100402008040100
  | 6, 0 => 0x800000000200004000080000000000000000008000000002000040000000010000200000000000001000010040000008000100002000040000800010000000004000080001
  | 7, 0 => 0x40000000010000200004000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 73 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 73 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(13, 77), (15, 79), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (68, 100), (69, 77), (69, 101), (70, 102), (71, 79), (71, 103), (73, 77), (74, 90), (75, 79), (75, 91), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [13, 15, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 68, 69, 69, 70, 71, 71, 73, 74, 75, 75, 76, 76, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [77, 79, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 100, 77, 101, 102, 79, 103, 77, 90, 79, 91, 77, 92, 108, 79, 94, 110, 112, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 90, 92, 120, 91, 93, 121, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [62806805868602, 56535447004272, 95791582179418, 98193343407196, 85895844543580, 109226814360932, 62867238173244, 118022720873584, 85959999442276, 60607748203578, 116746761367908, 95860301653069, 51811505038394, 94790454295408, 117781681748570, 97990638989402, 91478967335536, 62875828773948, 62807107858490, 93686647634532, 95894259973220, 61772022238524, 109088838532196]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 9
  | 5 => 67
  | 6 => 415
  | 7 => 1047
  | 8 => 519
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbf2d7031ab92a576a8d3722c90ed91e883e5a6ce7a6d78cf58be56fe46261e1e2b4144f8
  | 5, 0 => 0xf54ec225f3dd2173ea380d3fe7453e5ae3ef425edde05440d2522cfbd0eb4055cf1ff849cb36e60bc41b57f3c10bd287bba49853b1ddbfa8af2fbaf0aed35819ac3577af9e35425b9117bdd98c9f2ca386541479851de5287ea44f4978ab9ba8772b7bdc717032406d3804e46b3ef36568a6472865c373036284387361c6c5666081eccc5edb1abc5ea6d420597cb5355939b1a4568b591a4fc183a54a9e582f4a692a194578ef74448f6a113acb613e32a0fb952f61c1052e4bcdb72d930f3029deacf42324f9721f69b6551ebeb3691968c30417cb17f9177be0c113efa79e130ab70810edb4b310b06d0e0ff6dd6d0e3489490bc301b7099289090117bd06
  | 5, 1 => 0xfb24d6c4facee2cef5fbb1e9
  | 6, 0 => 0x225dcf1321e918402098d647205d20be1f8354b01f3d00121f12ebe01ed575671ea5a68d1ea083ca1e2c34aa1e1380121d7b666a1ca7590f1a270e6e19fa482c197bf53d191bcf3418825fe217f6bf5a17e95d751679f3b215b847fc1527e5f814705970143726141392437d1382e79a1331fcf612698618124fdb6811cc76e7119b943111983db41179d16d0fff1ed30fbb9c320f8157ff0f6cc7a30f3956800e906ebf0e633a170dc5487f0da57a030c4eb0900b375bdb0b1b54730ae1195c0abdc0df0a4f2c9a09925fae092a686208842f72084de4f807f5066b06465466061a405d05d6ca4e0453b61d02e4648302c2a1bf01c6b5520158f06e01219ede
  | 6, 1 => 0x562fa034549143af51adfc81507c2b11500c01514e6c99324c2ee9ac4c1573b74a9e582f4a722e714a219f004a08c78b49d141ab48401b45481e588146435e3c46219b784483c76c42d3d6af42c5f4e341d5aff9408913a03f1d5d3d3efb9a793e54cb2a3d0225f83ce063343ca001623bfa81303be9397d3b7c76223b228531393cb7cb3909b27a390582dc38c83b373846918c380eab963701c3713605044335088fbb3449096833dacfe033d939ef33a2ba2431aa5732305f99e92d7b87382cb806322c5bc1b92c57303c2c317eca2a206e8829b05f1427e4ff172728b2122675fb56266eeae626491a5b258b5a47257422b62526195024035939227f91d7
  | 6, 2 => 0x75e2df49755f9ba9752128087457dfdf74361d1b738d259171fb1f4671fb035871b48cd2712201267009635a6fd97e336f6609b36ef49c936ed2d9cf6d90bd9d6d8a8c396d4d492d6ca7383a6aef9a996a22ec276a188c0869ab5da468e03a3d6890b173680198c067b553d0669423c16650654665d04d5e65c37303652f27e0650f451364706d4762e32f6762a560526284387361b721ef6117fbe85ff8aec65fcdd4925f20eae75eddcfe05e4508835d4dd4335d300d5f5c0c814d5beabe895bba091b5aabd5275a5bf6455995e1d9596f465a594311d4591270ca58c0880a580bca705801ac4b57d69f4757967b6857798f2e56639be056594c9c565162f8
  | 6, 3 => 0x9882190696890787965048c5963ab99995fcfd8c9547a2f892ce81da926ae481924921bd91ce773f90952a708ffef7698f05582f8eae68058e1343e48cf978fa8cdb9e198cda2c888cc054828c9f2ca38bcc00ee8a9c069c8956d8cc890e09fe87eac4be87dc5ec087cc530e87b30cef879529c88725aff186f8ec688670f75a85bf874c85bbcf25858214c68558c2f584baea19848d187e8483c5c6838c03aa836b2d9e834acf618194835e80a051e97fe3dc6d7fd678f87fc6f6717f9da4a07efa5e287eeaaf787ed89b647d50f09b7c7e62af7abdd5447a9c12807a78f95779ff5ad579cd74b179b0c5b77845aabd77de8f0a777b720276c3445a76b30042
  | 6, 4 => 0xc4a6284dc47f9171c360cc60c1c60bcfc18e893ec11ed75ac02136febfff743abf97c1d7bf8d8499bf6bc1d5bf557c39beeb09f8be9b56fabd76bc60bcb0bba9b9d26644b9b0a380b96108cfb8a46553b6ef4b12b6cd884eb67944e0b3444b07b29032a2b1b13f92b169cf96b14341cfb067f94aaea80caead35b351aceb7119ac9832e5ac355d46ac0054b3aacf4ae6a61ae6eca5f92428a5b34857a474031fa4416bbaa40a16eca3f5afcaa351d6e1a314b7d8a2993d11a22700a6a08af0e1a03c5d07a038174ba035da689ed8c9299e2cbed79d5999839d46a6729cd6dce39bac5bda9b69fad99b41eb6b9b2fb6a69b21124d9aff4f8999cd5d7a98aa92bf
  | 6, 5 => 0xeb8dcc78eadcc17bea85c2f9e98ea022e943b274e84e91e8e824142ae7ac0757e7a6e098e768ec66e750de15e74f12ace71ff672e704dad0e6eeac75e57ede5ae391c077e388941fe3577c44e1adce11e1233e23e10e99b1e0a272b6e0530d16e0132e3fdfeed859dfcae0e0dfa91e1cdf4548b4df44f197debf52e8deadf7edde32f0c8dbd7c590daa2069fda99e5c6da2a5baed77f8bd1d755e02bd72c8e5ad6eb2642d4993ca6d315b50bd12d4ba0d11127bdd07fd519d05836a3cf8deb9bcf063c7fcec49cddcec480efcda53c01cd6934adcc6f2465cbc1d730cafdb21dcadbef59cab14746ca74812ec97f567dc9439cb4c6f4f36dc6d972a4c675f673
  | 6, 6 => 0xffb31c53ff0a71d8fe1606a5fdf5e042fdb72b8dfd70de35fba246c0fb48f435f9ef8ce0f9c63b0ff96c3684f8ccdcb9f72ad1dbf5d78a13f58dd5e0f490ecd5f431d46ef3d38819f3284a41f2c731c9f1f06067f0f69517f0d00408f0bd0c58f0a1b61eeffc4036ef656c15ee63ddfeed4b8c91ec33261cebe6640c
  | 7, 0 => 0x106f59aa0fc21ad20f63c4990f51ff090f03be340f00ef090edbfaf90e9ae28d0e262e370e150fb00cf472090cea597a0ce5b7c40c52c6710c18f2de0b7defd80b37ca880b35b8ad0b13f5e90aec1de60ac3c2f00ac27edd0a606dbb0a0916cb097d04ea094a654f089a90f10891d3ec086cb65f085d631f0842130f07f0224907dca6b807b3f6a506efe27e06eb86ba06e6a5af06d72111067fba6506477c6805cb050505b5f86d05566afd0549c27205362ebb04d04f7504c8ed3704c274a20453a716044f8bc20439375003bc41f30393a40503864bf0031c44c00313303702d6b59702225ac90217f6ea01c0a2e70184448501701e9d012c01f600bd3370
  | 7, 1 => 0x1e15127d1df8bd821de50b0d1dc348491d821bb21d79596f1d63285b1c98c68b1c8e841f1c71e4881c49a2971bf5e1041beb56421bce40da1baa94c31ae869901a8af6b41a3cd7d119fed26a19f69888199cc2f11939f47c190ee44f19011df918b82046188ddd571823ad111815c0da17f3691517d1ff4b177d3a3e17650aec1743482816f1634816aed34e1679f3b2162a77ff1626f0081626d59d15e7beba15e1007b15c9631715c215b014e9bf221497194e146ac20b13f3707213cca60e1398a60a1385109f1307e7a912b0971f1280c4e8126d9114124bce5011614ffe1160b519115dfe3111427efe113f8d3a10dc8e7a10c61fff10c2f505107ee145
  | 7, 2 => 0x2efc0c8a2edc79862ed47f692e802f4d2e2e78a52e2bc1752e0cb5e12d8fa4172cc663a72bf013192bba257a2b895bc02b57f9062ae907422adb17f52ada6fe82a5c92ff29e34875299da0842970be97296d4243293cc1c128025eef2800a8b12757fe68274327e327081a1826ec5ae2267858ab26668a43265d7657263cde682634f4c4260dae6b25843005253ce80a251ff9a025079966246cacb82457c9732409cb5223e7ab3f23daaaca23c86183239e6b4b231151c22304fb0d22cbbd5722c9928a224177ba221de1df21c1a0cc2116864820cf6a47204dcd23203bddc52014f6c6200418631fdd55ed1fbc435a1f42a0041ec9a6f71e502afe1e22fe39
  | 7, 3 => 0x406732c93f67d1eb3ede7a643ed82e5f3ec585cf3e743e693e43a00d3df1af803d87d9ec3d6d90453d6696e63d3fb4213cabcc2d3c766e513c763adf3c26095c3bb7bdcc3b49cb1f3b3596cf3b177dd93af7f12a3ad32c653a73dc373a4a0f4f39f0f12a39f0b0df39da82e139919f96398eef70395d73d2393cb7cb386169bc378495cc36c2c610367e3a47365c1b033633f71236289c4535a094a8357a787a352a871634f2d6df34dbcbf6347ab70e3462598833abf1fe33aaa62733a2557d3388e363338780cc3352c39633486d45334864763315346132bdc41632988ce5328181fc327dfa0531f300223144371030c187482f9fd1252f4f3ae72f01fb1e
  | 7, 4 => 0x4ffccd404fdab0ff4fd24aa64f40803b4f2f8ef04eddeff44e60e8844e53b6504e04f6154deb8f024deb255e4de81f684daf738d4da328704d974eeb4d7ce0cc4d6c88044d1cbf9a4cd1460b4cbf4ce24c83a5fa4c37c6724c30b8a94be803844b526d134b4d97c54b2e44ba4afd9c0d4aa167104a759d3c4a35a3c04a1e2fb049dd75b749a8dea7498c6bec496638ed48a08456485b9b8f48471d16483e998a478b049c4776b23b47690df2472c79c246eb99b4464402d34598f8e745553f8844db246f443b71ab44052520436df6ca434e2aa442a3cf6d428bfec1427afdc5421faba5421a610e41e127b141dca50e41c1df4a417fc094409b8bc2409a2e0b
  | 7, 5 => 0x5fe289355fd8ab745f57bf115ece81bf5ec4c6e55e84028c5e7a70745e21f32a5d378f395d205de45d2039a05cf6e7cf5cc18c7c5c8a03075c7bbd575c6840435c5f392f5c13b8715c03a08b5bf108185ba7b3515b2f385c5b128f205aaa0b085a9addfb5a91c5055a18f8a059e6eac659cac03a59b96e7759b0721d594ce299593190ac58c59b5a585f81d5572a36625705487256e7f9b156bd3f8856a325ad56522feb563011c755e5f96d5596417f5595cf54556ef3b354ff352254d6a6b05476faa354738fe2546efe6554494cf353fe502253d021ab53b74a9a5392541d536a91e252bede43522f72ed51d1fa475149e0dc510e3f3a502950cc5025c54b
  | 7, 6 => 0x70973b927062918c70607915703d20ac702172806f0d31046ef1ab4c6ed9ebf36e93a4626e6c0d696e3cf1986df17a256dee6d9f6de910696dd475796cf2899a6c3955c36bd7c96d6b7f01cc6b40a50a6b34f9f16b12ba756b04a4196af45aa56aeba4d86acca3e36a5d6d8d69c0783c698741c96884795d6881d343686cbb4267f50e0767479495673ef015671cd93c671368a266fbb15d66e94840666c9953661cab1865f834e66566451d655cc67964f8315d64e4a61b647651c364124f59640107a66309a56b62fe977f62f2ad8e62f03d99624e764d6236c44d62270064621c3cdc61d0533a61b2090b611354e860927ba860171ebd600c5bfc5feaad15
  | 7, 7 => 0x8094519480197a747ffcc4f07ffa9d427f6653577f570ff07ef8e5e47ecff4b47ebd748f7eb5b3787e8f65687e5bbcb07e476e5d7e0913087d7fd5b67d7f39fa7d58310d7d2177ed7d0d2faf7cff4c067cfc958b7c09507f7be6b32d7bc7bc8f7b286e4b7ab2dcb27a33cbf279945916796f7775794318fc792b006d7928ffe178b5d8b3787a557c78756459786ac26e785892b87791900276b37fda75fe78b875e86c5175e5f45875d861e675997a10753cd87c74ccc6757481677e746f70fc7447234b7446b7d573dba24373a42ebe739859d473532d867321822a7318b35072bf3727729d746372562a0c721be5d9713c407e70e76e8670c5abc2709b34bc
  | 7, 8 => 0x8d3346fe8d1a424e8cee458f8c4661908c3351a28c0fcc978bbf66068b9379568b26a4c38b04e1ff8a9c069c8a891d648a55d2268a36db318a0e8f9289fc154189f3052f89cef01889b5f810892ffc6e892fca118904916888dc4f8288bb8eed884a06e7883da61f883a1e28880cee8687ef607b87e5a2bb87bd0df2875bae1686e9adc286d2dcde8698f625868b433b865cd6ac8645f255861c2e0f857a9b80856d995c8547db88848f9194847892e484219e8284028cb283d8973a83bc0cd483af9dc383a36f538395fa1283134f6282c3a350828287ca8273c46e8266625e82649a20824100268218446381adb00281a401858122caca81141d29809a2239
  | 7, 9 => 0x9e0b91d79e0341399d6834e89ca0039b9c6c15489c4deb449c444d279b6496b69b0d9c679ae143e99a5d01ff9a552cae9a3e723999cc5afb99a96ef699a7df6a9969f8b998935c5e9886f9ef984822e4981a16b397f14c5c972ba9739709e6af96ec295d96eaa7f896aa27e19659883f95a25a6295738f3a94bff63093ff3e4593e5cbe993ca376593b4f316937bc7e49347b7de9329b46892cbdb9a91d10b019172b72491594fe8913fc5b2913f8f6790fc68cc90faa9729063591e901e67d39004c8ca8f7116658ef38f198ebddac68eabf1ea8e8f31768e756af48e51afca8e441ff08e1d882c8e106c448def74748dce4c958dc931fe8d5a4e2c8d391bff
  | 7, 10 => 0xadbe89eead7b7eb6ad5428b2ad3a037dace65a85acc4bd5cac9d4b7eac82173dac65e7a8ac5bd2c7aba21d90ab915a7fab8d39dcab629d8aab392a54ab2b35feab1e6490aaf7b587aa9420a4aa85986ba9f69f8fa9f54c86a9e134e3a9d577b0a9be5ca7a99ad198a92d2baba92d13a9a8aa3d9ca89b58dba8472532a76d6ab2a764f077a70604ffa6eefa16a6b712faa699e0a7a696b787a56f79faa500c3e0a4d55030a49337c9a39b1c5ea379599aa2feb719a2f946d7a2c6791ca2b3e0a9a29b4f7ea1d567b1a1c4a359a1bba7cca11e80c9a0f4b9899ff65d339ff356169f7181e09f473ef19f3571869ef1634f9ecace6b9e9a6f8f9e7e74ea9e1e2fe6
  | 7, 11 => 0xbc8f5deebc6486b8bc5c52a1bc53f60abc21c0afbbe8538dbbc3745abb3418a8bb0557aabace1b3bba60efe6ba0d184db9d3c315b94cd0e8b9375b9fb84bc6d0b80069d2b7ca69b3b7c60ee9b78e6097b78a7264b710088cb6fad843b6d3c395b64e9fcbb5f03dbbb5e996d6b5ce7af7b5b8f130b5a4d64fb54488cab5371cfab530286ab5163661b50cda0bb4fe8898b4f1fab1b4b6faccb48a66c7b426320ab4098ec8b3a34628b32dd002b2b0923cb2115aa0b1f69d32b1b2d846b13fee63b0eb5c7fb0040d53b00292e7aff6235bafd72ca0afae72acaf9c5338af750a15af4ca8e9af2f93d3ae88c583ade04cb2addfb1cdadd75575adcaebecadbefb81
  | 7, 12 => 0xcefcf6b9ce522e14ce4da72fce26e691ce10f251cdcb1680cd2dcdf1ccfe52ceccb0237dcc6544b9cc057ca9cbde57bbcbc5e90bcbaf31f0cb81e411cb8040fecb761153cb37e1d1cb2c8601cab28e00c94fc850c945605bc9363893c8e3deddc8c84686c813aa97c7d6f5bac6f4f36dc6448d00c5bbbe75c59b4121c577fa23c57167acc55a2346c551b04fc53154c8c4a0b950c47e3942c3f71161c3171db2c2aac395c24e5a2fc244f79fc1ef4465c1dcdf04c17e92afc1609695c0f11e14c0c99b53bfdfd202bfdf6843bf83f7c1bf6c937fbf4ad0bbbf40bc43bf071140be1895fcbd858808bd5f7121bd4bc386bd2f1e5dbcf52ed7bcb499b3bcb49530
  | 7, 13 => 0xde50faa1de1622acdde397fcdd8012f5dd455094dd17d239dc9f5b07dc9b34e1dc36dbffdc16dd87dbbbd8b2dba99926db57c61adb2135beda706628da222d67d9ec8cf9d9c90dbbd9c529f5d969bdaed9521e35d889e4bdd87fc773d86821f9d8034276d7b888aed755e02bd73a597fd739dc77d72c8e5ad72631afd6cee20ad69cd7bbd63069a2d600ba5dd5fe0f03d58d2b10d56b684cd4e71ac7d4c61c2dd4ba2763d43ee6d4d3e17c61d3c5372bd39f0defd39c51fed2e7190fd2c7f64fd2bf91f9d275bea4d256b5f8d240b5b8d234f334d15ac8aad140a754d0f9b3c2d0aaf3fad06dac55d045cd86cfc769f9cfb41cb4cf765337cf47edd7cf007eb0
  | 7, 14 => 0xec975f9aec63bf3bec20b726ec1a5c24eb50b2f4eb477ce2eb22e140eb1cbbc8eafaf904eaf3ab7deab89a10ea9f905bea5ac554ea4dbb54e9f0726be9ddd9f8e8ff6100e8f75c4ae83190e8e824142ae8174263e811a6d8e7d97a98e7ce666ee7962871e7838ffee74bdd42e6b32523e693c195e685ffaae668c321e65869afe603d098e5e5d6b4e5d3c32de5c413f0e5abbc3ae5661d35e4fa7372e4b499fce485ba91e42b306ce4205b86e379aea7e2aa69b2e2a5312be1e899f6e1db0a1ce1c871a9e17f25fde13de105e0e9f8b1e0bc337ce0a04c60e08e32fbe062fcdbe02fe6a6dfdd4bbcdfc005fcdf8a22f0df6be908df565032df358e02dee55677
  | 7, 15 => 0xf9356e65f926833ff8e60afef8d54773f87004ccf85763bff838a23cf7fd7f57f7bb82e7f7ae3510f7a652a3f780c77cf771dbe4f6ba9977f665e77af6598d22f509ab1cf4e8833df4d3bca8f4c4b163f4b52652f48dc47df486f28ef44badfaf4216b0bf3ff4328f3a93316f306c8f5f2f3bd82f2affc07f2af6122f295e96df28e3943f28c4f57f27426a9f264f621f26323a3f2536c16f2366f09f1ee5b8bf19ff405f0ca90eaf06eead0f008d9a9f007c874efd50b66ef62260bef406347ef2bee39ef1f004cef189e53ee9f484bee99326fee893859ee587d50ee090cfeedc8dd90edb1d2a7ed565736ecf4ddb2ecde33eaecd31aeeecc60ad2eca9b022
  | 7, 16 => 0xff3a73d5fe8e9fb3fd9c6aa0fd31deb4fcb0cdadfc792c06fc67ec09fc5978d2fbc92630fb6e9cfdfb5e3d05fb0084e5fa88a085fa7c244efa6d2ca9fa6b5027fa5a618afa0eb0fffa0e9511fa06cc4ff9dc8960f992519bf9573119
  | 8, 0 => 0x24bbdf5924582c8423c8f7f122722fb322643afd224177ba21746136211ed87820d53b2f20d44a151f8b13d91f233dd11f1de2f31d6cc1251d29cf891d0051661b5611741b1e971e1aa6076c1a8bf4d21a80a4a91a69146e1a19358c19cec221198c707319532120194af0fa191da0511884162217beeb92179e92531783eafc17583170168f19c115ecdf7b14f6021314eae91714e4c638144d75e4143b447a13e03d4013d5d67113b0aa6913525e141312c72d10fb98ac10cf47f70f59536d0f4b63b70ddbe2190c3965cf0bec28f30b0609310a1fa6d609362f25090539cd0703f3cf0455b239039fa6b501701e9d0163536b01203cb5007ff02200274461
  | 8, 1 => 0x431145a441dca50e41bedf3841579f7d4129e34b40cb005240bb73744005044c3fb6052e3f6bf1183f5b16513f3c68383ea9d6383e8e344a3e70b6583c82caf53c72e43a3c47a3c83c1a0eb13b6409d33a639c7939a40a0839a231d33969f3d639575b63394fb8b4392c4c5d38b598033878e26b379bce513758d8c136703f89360b2631351f4ba534f2412834a6bbf3348ca9593380ffa7332bc412326090e2322fe9df31b11721316233783158e5f73157935130f8a7682f407caf2eeb9d9e2de250752d8fa4172d137bb42c6d94d32c54b4db2b6edaf12b61d0852a23fcd82a134ad9299e18fb28e43b1e27dc96a026516308263c19f42603f20d25cf8ed2
  | 8, 2 => 0x5ffebdc45fe8db155fdbcaf95f9c88fb5ed814615e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5d16d8ca5cd9d4965ccd19515c5f392f5b104e755b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a659f51595bcad858d9d41758afec9557897d1856bc14ea5628883b5627727b5624840a555817c954645100536d36bc53580fea52ffcd5b52f4ce405259d3f651b693ab5148bef54fd860234ef8d9b44d654bd94d625a1e4d2c78994c976bcf4c5c6bea4bda97b44bb054c54b7de22049d14abc48c49ed048812873485d335648262bfc4747e7a846a7880d462e36a145db167245d30e8d454ab35b451c491b451304ac4483c76c44832c87446204a8
  | 8, 3 => 0x84554d618379858d8335bccb8245fc6c815e91d77f4e6f717e29b6107e29734e7dc3de7e7dbe67387caee35a7be224367b71e4607b6994847b4f81ea796de2c778684b4e781bbe88781b5a2d7761408c775fe21d7656ba3b7610422375ae762f7432ac4a73d6544573c806ee737eae2a734612e3712eded371246430709007b3702538916ffb47d66e9f6f316ddf391b6dc9ac696d7021b16ce1db266c7230226be59fe46ba28d866b6945db69f7689d69a020e9698745fb68cac95767fe4364679d2e7c66a00faf66963696668c0c92666ae4b36633c4bb661c891c65a3f96a65a071736589e6d0657e3cb1648b31c76256236e6252acaa619d587e61437d3a
  | 8, 4 => 0xa53e5d47a2dc573ea2856c09a23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f39e7fde839e57715f9d7dd3be9d74f3089d5b548d9c8471599c702a6a9b2729919af4a6149ac5a49b9a24df759a1ae87b999d40fd99563c299953801d98dd79eb980b978697a08bf0973ed5bb971b78fa9609484e95f6170293ef512a93b4f31692251e76913ca0a890f3b9b090bb5efa9016997d8fd5b8278f50254b8f137f868ebfc4d98e51afca8d0962348cf5db518ca08ee28c2c63ac8bd5dd3d8b313f378a80765f8a59084f8a4cadd08a31c075890870db887fc317873abcfc873a7812872cbe0d86dc950e85d3cf8785618e7784800e6c846c584a
  | 8, 5 => 0xbf45b7d7bf344d4bbe91cc00be9151c1bdab94d2bd29a123bcfc50b1bceb6dddbcd86f7ebca76cc7bc61b383bbec2fc5bb73ec4ebb004d94baf6b536bac7e909ba7e2584ba6412eab91526ddb8a6039ab7f3667ab77b7096b7687b7fb7304f88b6e81122b6b87180b6ad522db5e61abeb5c96880b4c678f3b3a73663b36f1e86b359fd8cb3491b5db3294770b31cb028b2eae545b2de2e72b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eb0a24d24af22ab5cae97cbcaadeac070adb40031ac65906aaba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaaa2928b5a9167427a86d7689a7699ab9a7451c10a69ea38aa6132c8fa570bcdc
  | 8, 6 => 0xdb9cc1d4db6181a4db194a79da67937eda3bba91da117184d92f797bd909a4cbd8bf007fd8a058a1d8233b4ed7575791d64c5e49d5d65817d4f48d21d4e71ac7d4289873d303e22ad2ffd68cd2ef3c3dd2e7ae7fd220727dd2093797d1ed45d9d170931fd134612bd0a58c92cfe6e6c3cf7e006acf2a06eace88a557cdfdc547cd1d64afcb9127c3cb56f0a8caa8a944ca5fb61aca4e20e1ca2c5e1dca247a61c9a9074bc95ae30ec93813c2c87dfbd2c8056c20c78ef939c74fc98cc749d4ecc577fa23c4c3a943c397ce49c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc2054b3fc1c7c6d9c1905420c1162fb5c0b1d38bc01f313fc010bcfdbf6fd654
  | 8, 7 => 0xfba678c4fb8c9ad2faea3f8cfa551912fa4cc15df8213c27f7e6fda7f7e43a7df7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f4eb2b32f43ab31cf412b20ef2d80fa1f2301733f06e3af4efd70c9eef56e089ee9ef714ee43f5cfedc89cd9ec353e28eb6e52dfea5ac554e98d012ee7a23e5ee7629ee4e7489cb8e6c9add1e6b6c017e60659a2e5d309aae5b3348ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e25122e0e1b418c1e144e1cae02ff8c6dff6d8e6dfdddd12dfdc66f4df7e4a35df632782df4c7c1bdf3590d5df333469deea97d0ded08536de1a2cf5dde64920dd836026dd2e048adcdb46dbdbfc84aa
  | 8, 8 => 0xff27f417fea82cddfe9888c1fe1aa226fe120a71fd833675fbb7c077
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35aa83b7fa904481bd867a87587be7163e6c79d2d16992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff0000000000000000fc000000fc000000fc000000fc000000aa00aa00aa00aa00aa00aa00aa00aa00fe00aa00fe00aa00fe00aa00fe00aa00ffffffff00000000ffffffff00000000ff00aa00ff00aa00ff00aa00ff00aa00fcfc0000fcfc0000fcfc0000fcfc0000fffff0f0fffff0f00000000000000000
  | 0, 1 => 0xffffaaaaffffaaaa0000000000000000a800a800a800a800a800a800a800a800fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00ff00ff00ff00ff00ff00ff00fffff0f0ffffa0a00000000000000000ffff0000ffff0000ffff0000ffff0000fffff0f0fffff0f0ffff0000ffff0000fc00a800fc00a800fc00a800fc00a800
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0fffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000ff00aa0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccff00aa00ff00aa000000000000000000
  | 0, 3 => 0xfefeaaaafefeaaaafefeaaaafefeaaaafc00fc0000000000fc00fc0000000000fffffffffc00fc000000000000000000fcfcf0f0fcfca0a0fcfcf0f0fcfca0a000000000ffffffff00000000ffffffffffff0000ffff000000000000000000000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f00000000000000000
  | 0, 4 => 0xff00ff00ff00aa00ff00ff0000000000ff000000ff000000ff000000ff000000fffff0f0ffffa0a0fffff0f0ffffa0a0fc00fc00fc00fc00fc00fc0000000000ffffffff000000000000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a003ff03ff03ff03ff03ff03ff03ff03ff
  | 0, 5 => 0xffffffffff00aa000000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0303ffff0303ffff0303ffff0303fffffffff0f000000000fffff0f000000000ff00f000ff00f000ff00f000ff00f000fc00fc00fc00a800fc00fc00fc00a800fffff0f0fffff0f0fffff0f0fffff0f0fcfca8a8fcfca8a8fcfca8a8fcfca8a8
  | 0, 6 => 0x3ff57ff03ff57ff03ff57ff03ff57ffff00aa0000000000ff00aa0000000000ffffffff00000000fc00fc0000000000fc00fc00fc00fc000000000000000000fccc0000fccc0000fccc0000fccc0000fcfcf0f0fcfcf0f0fcfc0000fcfc0000ffffffffaaaaaaaaffffffffaaaaaaaaff00ff0000000000ff00ff0000000000
  | 0, 7 => 0xff00ff00ff00ff000000000000000000ff00aa00ff00aa00ff00aa0000000000fffff0f0aaaaa0a0fffff0f0aaaaa0a00000000000000000fffffffffffffffffc00f000fc00f000fc00f000fc00f000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffaaaa000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xff55ff00ff55ff00ff55ff00ff55ff00ff00ff00ff55ff00ff00ff00ff55ffff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00000000000f0f0f0f0f0f0f0f0000000000000000ffffffffaaaaaaaaff00ff00aa00aa00
  | 0, 9 => 0xffffaaaa00000000ffffaaaa00000000ff00ff00ff00aa00ff000000ff000000ffff0000ffff0000fc000000fc000000ffff0000fcfc0000fcfc0000fcfc0000ff00aa00ff00aa00ff00ff00ff00ff00ffff0000ffff0000ff000000ff000000ffffffffff00ff000000000000000000fffffcfc00000000fffffcfc00000000
  | 0, 10 => 0xffffffffffaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000fcfff0f0fcfff0f0fcfff0f0fcfff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000fcccfcccfcccfcccfcccfcccfcccfcccfffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 0, 11 => 0xfcfcfcfcfc00fc00fc00fc00fc00fc00ccccffffccccffffccccffffccccffffff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00aa00ff00ff00ff00aa00fca8a8a8fca8a8a8fca8a8a8fca8a8a8ffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00ffff0000aaaa0000ffff0000aaaa0000
  | 0, 12 => 0xf0f0f0f0f000a000f0f0f0f0f000a000ff00ff00ff00aa00ff00ff00aa00aa00fc00ff00fc00ff00fc00ff00fc00ff00fffffafa00000000fffffafa0000000000000000ffffffffffffffffffffffffffffffffffaaffaa0000000000000000fcfcfcfc00000000fcfcfcfc00000000fffffffffcfcfcfc0000000000000000
  | 0, 13 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00aa00ff00aa00ff00aa00aa00aa00ffffffffffffffffff00aa00ff00aa00ffffaaaaffffaaaaaaaaaaaaaaaaaaaafcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcfcfc0000fcfcfcfcfcfc000003030303030303030303030303030303ffffffff00000000ff00ff0000000000
  | 0, 14 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffff0000ffff00000000ffff0000fffff000f000f000f000f000f000f000f000fcfcccccfcfcccccfcfcccccfcfcccccffff0000ff000000ffff0000ff000000fc00fc00fc00fc00fc000000fc000000ffffffffaaaaaaaa0000000000000000ffff0000ffff0000fcfc0000fcfc0000
  | 0, 15 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0f000f000f0f0f0f0f000f00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f00000000000555555550000000055555555ffff0000ff000000ff000000ff000000
  | 1, 0 => 0xffffffffffffaaaaffff0000ffff000003035757030357570303575703035757fff0faf0fff0faf0fff0faf0fff0faf0f000a000f000a000f000a000f000a000ffffffff00000000ffffaaaa00000000fc00ec00fc00ec00fc00ec00fc00ec00ffffffff00000000ffff000000000000fcccecccfcccecccfcccecccfccceccc
  | 1, 1 => 0xf0f00000f0f00000f0f00000f0fffffaaaaffffaaaaf0f0a0a0f0f0a0a00000000000005555ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000fcfcfcfc00000000fcfcfcfcfcfcfcfc000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 1, 2 => 0xffffffff00000000ffffffff0000ffff0000ffff0000ffff0000aaaa0000f0f0f0f0f000f000f000f000f000f000ccffddffccffddffccffddffccffddfff0f00000f0f00000f0f00000f0f00000ccccaaaaccccaaaaccccaaaaccccaaaafcfcfcfcfcfcfcfcccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 3 => 0xfeaafeaaaaaaaaaafeaafeaaaaaaaaaa00000000ffffffff00ff00ffffffffffffffffffffffaaaaffffffff00000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffff00000000ff00000000000000ff00f000ff00a000ff00f000ff00a000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff0000fcfc0000ffff0000fcfc0000
  | 1, 4 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffc00fc00fc00fc00abffabffabffabffabffabffabffabfffefefefeaaaaaaaafefefefeaaaaaaaafcfcfcfcfcfca8a8fcfcfcfcfcfca8a8ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffcccccccccccccccccccccccc
  | 1, 5 => 0xfffffffffc00fc00fc00fc00fc00fc00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff0000f0f00000f0f00000f0f00000f0f0fffffafafffffafa0000000000000000ffffffffffffaaaaffffffffffffaaaafeaaaaaafeaaaaaafeaaaaaafeaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 6 => 0xff00fa00ff00aa00ff00fa00ff00aa00fccca888fccca888fccca888fccca888ffffffffff00aa00ff00aa00ff00aa00ffffaaaaff00aa00ff00aa00ff00aa00ffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff00aa00ff00aa00ff00aa00fffffffffffffffff0f0f0f0f0f0f0f0ccccddddccccddddccccddddccccdddd
  | 1, 7 => 0xffffffffffffffffffffffff0000000000ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000fcfcfcfcfcfcfcfcfcfcfcfc000000000000000000ff00fffffffffffffffffff0f0f0f0f0f0f0f0f000a000f000a000ffffffffaaaaaaaaffff0000aaaa000000ff00ff00ff00ff00ff00ffffffffff
  | 1, 8 => 0xababababababababababababababababffffffffff00aa00ffffffffff00aa00ffffffffffffffffffff0000ffff0000fffffc00fffffc00fffffc00fffffc00aaffaaffaaffaaffaaffaaffaaffaaffffffff00ffffaa00ffffff00ffffaa00ff00ff00ff00ff0000ff00ff00ff00ff00005555000055550000555500005555
  | 1, 9 => 0xfffff0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffaaaaffffaaaaffffaaaa00000000ffffffff0000000000000000ffffffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00fffffcfcfffffcfc0000000000000000ccffccffccffccffccffccffccffccff
  | 1, 10 => 0xfcfca8a8fcfca8a8cccc8888cccc8888ff00ff00fc00fc00fc00fc00fc00fc00fffffafaffffaaaa0000000000000000fcfcececfcfcececfcfcececfcfcecec00ff00ffff00ff0000ff00ffff00ff00ffffffffff00ff00ff00ff0000000000fffffffffc00fc00fffffffffc00fc00ff0000ffff0000ffff0000ffff0000ff
  | 1, 11 => 0xffffffffff00ff00ff00ff00ff00ff00fc00fc00a800a800fc00fc00a800a800fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ff00ff00ff00ff00ff00ff00aa00aa00ffff0000fc000000ffff0000fc000000fcfcfcfcfcfcfcfcfcfc0000fcfc00000000ffff0000ffffffff0000ffff000000ff00ff00ff00ffffffffffffffffff
  | 1, 12 => 0xafaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafaf00000000550055000000000055005500ff00ff00aa00aa00aa00aa00aa00aa00ffffffffffffffffff00ff00ff00ff00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 1, 13 => 0xaaaaaaaaafafafafaaaaaaaaafafafaffcfcfc00fcfcfc00fcfcfc00fcfcfc00fffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaaffffffffaaffaaffffffffffaaffaaffccff0000ccff0000ccff0000ccff0000
  | 1, 14 => 0x55555555ffffffffffffffffffff0000ffff5555ffff0000ffff5555ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffffffffff00ffffff00ffffff00ffffff00ffffffffff00ff00ffffffffff00ff0000ff00ff55ff55ff00ff00ff55ff55ff
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcececececfcfcfcfcececececffff0000cccc0000cccc0000cccc0000ffffffaaffffaaaaffffffaaffffaaaa
  | 2, 0 => 0xfffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00fffffffffff0f0ffff0000fffff0f0ffff0000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f03000300030003000300030003000300fafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff00ffffff00ffffff
  | 2, 1 => 0xffff00ffffff0000ffff00fffffff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaffaaaaaaffaaaaaaffff0000ffff00ffffff0000ffff00ffff00ff55ff00ff55ff00ff55ff00ff55aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fff
  | 2, 2 => 0xffffaaaaaaaaaaaa000000000000000003030303030303033333333333333333ffffaaaaffffaaaafafaaaaafafaaaaa00ff00aa00ff00aa00ff00aa00ff00aafffffffffcfcfcfcfffffffffcfcfcfcfff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000ffffff0000000000fcfffcfffcfffcfffcfffcfffcfffcff
  | 2, 3 => 0xffffffffffffffffff000000ff0000000000ffff0000ff000000ffff0000ff00ffff0000ffff0000ff000000000000000000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333f0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 4 => 0xffffffffffffaaaaffffffffaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaafffffcfcfffffcfcfffffcfcfffffcfc000000000000000000ff00ff00ff00ffffffaaaaff00aa00ffffaaaaff00aa00af00af00af00af00af00af00af00af000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 2, 5 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccfffffffff0f000000000ffff000000000000ccccccccccccccccfcfcfcfcfcfcfcfcaaffaaffaaaaaaaaaaffaaffaaaaaaaafffffafafffffafafffffafafffffafa00000000ffffffff0000fffffffffffffc00fc00cc00cc00fc00fc00cc00cc00
  | 2, 6 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccfffffffff0f0a0a0fffffffff0f0a0a0ff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000ffffffffaaaaaaaaf0f0f0f0a0a0a0a000ff00f000ff00f000ff00f000ff00f0
  | 2, 7 => 0xccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 8 => 0xccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffcccccccccccccccc0000000055555555555555555555555500000000ff00ff00ff00ff00ff00ff00ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 2, 9 => 0x555555005555550055555500555555fcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaa
  | 2, 10 => 0xffffffffaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaccffffffccffffffccffffffccffffffccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafccccffffccccccccccccffffcccccccc
  | 2, 11 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000055550000000000005555ff00ff00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00aa00aa00000000000000000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc000000ffff0000aaaa0000ffff0000aaaa
  | 2, 12 => 0xfffffffffffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00afafafafaaaaaaaaafafafafaaaaaaaafcfcfcfcfcfcfcfcfc00fc00fc00fc00
  | 2, 13 => 0xfffffffffafaaaaafffffffffafaaaaaccfcccfcccfcccfcccfcccfcccfcccfcaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 14 => 0xffffaaaaffffaaaaffffaaaaaaaaaaaaff00f000ff00f000ff000000ff00000000005500000055000000550000005500ffaaffaaaaaaaaaa0000000000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0fffffafffaaaaaaaaafffafffaaaaaaaaaffffffffffffffff0000000000ff00ffffff00f0ffff00f0ffff00f0ffff00f0
  | 2, 15 => 0xff00ff00ff00ff00fc00fc00fc00fc00ffffaaaafafaaaaaffffaaaafafaaaaaffffffff00ff00ff00ff00ff00ff00ffffffffffffffaaaaffffaaaaffffaaaaff00aa00aa00aa00ff00aa00aa00aa00ccccccccfcfcfcfcccccccccfcfcfcfc0000555500005555ffffffffffffffffffffffffffffffffff00ff0000000000
  | 3, 0 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffaaffffffaaffffffaaffffffaaffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 3, 1 => 0xff00ffffff00ff00ff00ffffff00ff00f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0f0f0f0f000f000f0f0f0f0f000f00ccffccccccffccccccffccccccffccccfffaaaaafffaaaaafffaaaaafffaaaaaffffffffccccccccfcfcfcfcccccccccffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000
  | 3, 2 => 0xcc00ff00cc00ff00cc00ff00cc00ff00ffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000000000000f0f0f0f000000000f0f0f0ffff0aaa0fff0aaa0fff0aaa0fff0aaa0aaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 3 => 0xfffffafaffffaaaafffffafaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000ffffffffffaaaaaaffffffffffaaaaaaff00fc00ff00fc00ff00fc00ff00fc00
  | 3, 4 => 0xffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaafcfcfffffcfcfffffcfcfffffcfcffff0303000003030000030300000303000000000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffff00000000fffff0f000000000ffffaaaaffaaaaaaffffaaaaffaaaaaa
  | 3, 5 => 0xff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff0000000000000000003033333030333330303333303033333ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff
  | 3, 6 => 0xffffff00ffffff00000000000000000000000f0fffffffff00000f0fffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff00000000ffffaaaa00000000ffffaaaa
  | 3, 7 => 0xfcfcfcfcfc00fc00fcfcfcfcfc00fc00ffffffff00000000fff0fff000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555fffffffffafafafafffffffffafafafa
  | 3, 8 => 0xccccccccccccffffccccccccccccfffffc00fc00fc00fc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fffffffffffff00000000000000000000ffffffffffffffff00000f0f00000f0f00550055555555550055005555555555fffffffffcfcfcfcfcfcfcfcfcfcfcfc
  | 3, 9 => 0xffffff00ffffff00ffff0000ffff0000ffffffffff000000ffffffffff000000f000f0f0f000f0f0f000f0f0f000f0f0ff03ff03ff03ff03ff03ff03ff03ff03ffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000
  | 3, 10 => 0xf0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0fffffcfc0000cccc0000fcfc0000cccc0000ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0f
  | 3, 11 => 0xffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffffff0000ffff0000f0f00000f0f000000000ffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff
  | 3, 12 => 0xfffcfffcfffcfffcfffcfffcfffcfffcff00fa00ff00fa00ff00fa00ff00fa000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfccccccccccccccccc0303030333333333030303033333333300000000333333333333333333333333
  | 3, 13 => 0xffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000fc00cc00fc00cc00fc00cc00fc00cc00ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffaaffaaffaaaaaaffaaffaaffaaaaaa
  | 3, 14 => 0xfffff0f000000000fffff0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f0ffffcccccccccccccccccccccccccccc
  | 3, 15 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ff000000ff00000000000000000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 4, 0 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000
  | 4, 1 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fff00000fff00000fff00000fff00000fffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff000000000ffffffff00000000f0f0f0f000000000
  | 4, 2 => 0xff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000
  | 4, 3 => 0xff00ff00000000000000000000000000fffffffffffffffff000f000f000f000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000
  | 4, 4 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00ff000000ff00ff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc090340f400c0603800400c0a0340b400c0c0040b400c0a02000400c0902007400c0601400400c0400400400c02004004
  | 5, 0, 0 => 0x28240481508d4030280d08807500c0a0842001d4030301f0040050281e048150754030280c070075030010541b0014030201206407500c140280d0014030240d0541a500c0d054190014030280d03c18500c0a0201701d41600c0a03415500c140240d01d40a04c12044105
  | 5, 0, 1 => 0xc0c0542d00142c0ac0105407500c0a0a81201d40a0342106c07500c0a030280014030a40200407500c090302801d40303001054005028270481108d4030940a03407500c010341500140303421064075028080481b01d40a0341506c00500c26034150014030940c004075
  | 5, 0, 2 => 0xb00c00415001403004150e000500c0a0483701d4030280d08407502836048110bd43100c0a03400502835048150d14030303305400500c0c0c8150694030a4040040750c40303001001403028020b800502830048110bd4030280804807500c0a03415001403024020b8075
  | 5, 0, 3 => 0xc0a0542000141600c0c00415500c3d0280d01d4030240c0b80f500c0c018150014030340605400500c3d0300101d4030280c0b80b50f003028080494030280801c1850b00a0341500142c0283b05407500c2b004150014030280d0e807500c290280801d4030280d048395
  | 5, 0, 4 => 0x30500c0040050283e0481108d43c00c0a034215
  | 6, 0, 0 => 0x31028300481112580000c0c130120540760003c00c0a12c1204580000c290340605407600003128120441512580000c0a0b8210e00760000a030280481b01d8001200c004120540760000a0481111c1b01d80000c0a0481111807600003114440441506980000c0a00812044006000030280d0481500180010c4204811054236000030280d0540710580000c0a100120443f6
  | 6, 0, 1 => 0x53148020481101d80000c0a03055054076000531480d0481501d80000c0c00454054076000531480c0881101d8000280c0881106c0760003100c0a0341701d80000c2903006054076000030280c1441500180000c500300105407600003028280201201d80000c0c0041501c0060004f0280c048110e580000c0a13812044076000030344d0481501d80000c0a01001048076
  | 6, 0, 2 => 0x30285f0481501d80000c020485e064076000030281f0341201d8000285d0481105407602852030120442303dc0000c0a17012044076000030280c16c1201d8000c4030341206407600003168590481101d80000c0a030120442f6000031600c048110e580000c0a030120445760003c00c0a0341506180000c0a0300d084076000030f40a0302e01d8000284215811054236
  | 6, 0, 3 => 0xa1a00d0481501d80000c0a048110e0396000030a40a0542001d80000c0a0086704407600003028660481101d80000c0a19412054076000030285c0b81201d8031480d0181205407700064028020481101d80000c0a09c12044076000480280d0481501d8000f0030280c0b821600063028420481105580000c0a164120446260000a0306104815181800028020b81206c076
  | 6, 0, 4 => 0x3028720481501d80000c0a0341201c716000031c00d0481501d80000c0a1bc0d048076000030286e0481101d80000c0a1b412044106000030280d1501501d80000c0a034121b007600003028021ac1201d80000c290500c004076000031400a0341501d80000c0a0341501c006000520306a0481501d80000c0a008121a4076000030240c0041501d8000286800812044076
  | 6, 0, 5 => 0x3028120444701d800028770c012044496000030240c0b81506980000c0c0b815064006000030285c048110e580000c0a0302e03c1860000303012044151d98000b0261d41105407600003028280341201d80000c29030010540060001600c0a0302e0558000c40a0341206c07600003028021d01201d80000c140240c0b8076000031cc590481101d80000c0a03001054006
  | 6, 0, 6 => 0x30280d1101501d80000c0a00812044076000030280d0487901d8000a40c0041506c076000030282e0484701d8000f00302812054206000030084a0481101d80000c4a03412054076000030a4140280d01d80000c7300812044076000031cc0d0481501d80000c0a0542001c186000030a40d0541901d80000c090280d054076000031e0120441512580000c140280c0b8006
  | 6, 0, 7 => 0x3c00c0a0341505d80000c431b812044076000030500a2081201d80002881030120440f600003028022001201d8001fc0a0087e044076000030a40a034150018001cc301f4110540760000000c0c0041500140000c0a1f0120441560000a0307b0441501d80000c290301f00407600003030010541a06180000c0a0087a044076000030280d1e81501d80000c0a00844044076
  | 6, 0, 8 => 0x31605c0481101d8000a40a0341506c076000030500a0340706180000c290980d0540760000a0308b048152298002240a0301204415600003028880441501d80000c87030120441a6000030280c0488601d80000c0d0541901c18600003028852101101d80000c0a030010840760000a0302e0541b00180000c0c0982e05400600083028020481101d8000f00302802044176
  | 6, 0, 9 => 0x3028020489101d80000c0a03022044396000030302e0841901d80000c0a030151a40060000000c0a0341500140000c0a034150681860009000c0a0341501d80000c0c0041523c07600c0a0341501c23061c0000c0a0308e0441860008d00c0a030120458000f0030500a03412600c0a01812054070d1c002303c00c0a0341260003c00c02048110658000f00303412054196
  | 6, 0, 10 => 0x30280d0480703d80000c9603012044716000030302e0041500180000c0a00812178076000031e0950441501d80000c0a0489411c076000030a40224c1101d80000c0c04892064076000030280c0481102d80000c0a0102e0480760000302859048111258000c4030280d0840760000302802048110e580000c0a034120541d60000000c0a0201201d40000c0a154150e0076
  | 6, 0, 11 => 0xa26c12044150fd80000c0a008122500760006804811054190fd80000c0a00812044496000030280d0481512580000c0a268120440760002c0ac930441501d8000b00a03099044076000032600d0481501d80000c0a030740540060000c048110549701d80000c290040d0540760000a1a011054170fd80000c43008120440760000310c0d0481501d80000c250280c0b8076
  | 6, 0, 12 => 0x3028021581101d80000c09030120440f6000030280d1581501d800028a11a0120443f60000303012044190e58000f00a008120441b60003c0280d0481506d80002842048a0054236000030289f0341201d80002812044152783f60009d0280c0481108d80000c0a0309c0440f6000030280d0548f01d8000500a1a0120443f6000030280c044170e58000280d0541b01c186
  | 6, 0, 13 => 0x32980a0341201d80000c0a2941205434600042048110541908d80000c120542006407600003028122902001d80000c0a0b80d054006000030a40a0302801d80000c0a008080480760000a0c07d0441512580000c0a28c0d0480760000a0302e0841b01d80013c0a03022044076000030280c2881201d8000f0030285c0481160000a108110541708d80000c0a05417080076
  | 6, 0, 14 => 0xad030120441501d80000c0d054192b0076000030280c0846901d800000030280d084075000030a40c0542d01d80000c0a0302e054006000030280c264112ad80020445048110541a6000aa00c0a0341201d8000500a10812044236000030282e0201201d80000c140281208007600003028a90341201d80002842048112a02360000a034350481501d80000c0a29c0d054076
  | 6, 0, 15 => 0x3100c290300101d80000c29028020b807600030048110541912580000c0a088110e007600003028b20481101d80000c0a1dc0d04807600003098750441500180a148020481101c23702852034120540708dc0000c0a008b10441860000a0c0110541712580000c0a008122c007600003028af0481501d80000c0a0a0120e00760002c030010481501d80000c0c2b811054076
  | 6, 1, 0 => 0x32e40c0481106980002812044152e0236000030284b0481101d8000b00a0ac2e05407600003028590341201d80000c140280d05c07600003028b70481101d80000c0a030b604807600003028b50481101d80014c520301204439600003028b40481101d8000280c0481106c396000030081105c1901d80000c0d05417064076000032cc260481101d8000500a0c012044496
  | 6, 1, 1 => 0x30285c0881101d80000c0a008120442f60003c00c0a0302204580000c0a0080d0480760002c028020481101d8000b00a034120540760000a22c0d0481501d8000f0030280c0a0126000bb0283004811055800028120542006c076000030a40c0cc1501d80000c0a008ba044076000030500d0481901d8000f00302812044476000030280c0c81501d80000c0a0302801c186
  | 6, 1, 2 => 0xa0081105c1b01d8000280d0541706c07600003028120441530580000c0a03412300076000bf028020481108d8002fc0a034120542360003c00c0a0082e04980000c430301204471600003028020b80706180000c0a034120546060000a04811054be125800028bd048110542360003100c290280d01d80000c0a0b80d0840760003100c0a0302e0018000280c2f012054236
  | 6, 1, 3 => 0x3170120441901d80000c0a0341231c076000c6028300481101d8000500a0341206c0760006812812044150fd8002040c110110541a600003314020481106980000cc5034120541a600003310060481501d800008120441906c0760000d048150641b01d8000b00c24c11054006000030285c0441701d80000c0a0341230c0760000302802048112ad80000cc209812044076
  | 6, 1, 4 => 0x30283e0481101d80000c2b24c11054006000030280c2641100180000c140280804807600003194120541901d8000c4030280d01c186000030280c1101103d80002881008120440760000a2040d0481501d800028681e8110543f6000900f0030280d05580000c29004150e00760000304811054ca01d80002868048110543f600003030010481532580000c0a00812320076
  | 6, 1, 5 => 0x30282e0543800180020c0a030120440f600003028020881101d8003300a0307e04407600098030610481501d8000a42c030010540760000a108120441508d80000c0a04815080076000030280c0b8120e58000280204c1204407600003028020a01201d80000c0a03011054cb600003028021441201d80000c0a108120447160003c0c4030280d049800028680b8120543f6
  | 6, 1, 6 => 0x531485c0481101d80000c0a0302805c0760000a170120441b01d80000c0a0441711c076000030280c33c1501d8003180a0d812044076000730c012044151258003380a03012044236000030307004815229800028420b81205423600003028021f41101d80000c0a0347d0540760000a03012044153358000f0030a40c004156000030280d0481532580000c0a034152b0076
  | 6, 1, 7 => 0x30280c0201201d80000c0c00412054006000640280c2641101d8000c40a1a0120443f600003030280481901d80000c0a0300d0540060000a0c01204415125800028120441534c0760000302802048a001d80000c12044470640760000a348120441508d80000c4a1e8110543f6000d10281e0481501d80000cd004811054076000030a42b0041501d80000c0a03408048076
  | 6, 1, 8 => 0x43030560441508d80000c0a034122a00760008c00c0a0341201d8003600a1a01204415600003028022701101d80000c0a03412290076000030280c048d701d80000c0c088110640760000a0c02e0481512580000c0a3581205407600003028020041201d8000a42c0280d054076000030280c0481135580000c0a008d40480760002c0280c0b8150018000286804811054496
  | 6, 1, 9 => 0xc0a0ec12054076000030280d3781201d80000c0a0901205407600003028dd0341201d80000c0a370120447160000336c0d0481501d80000c0a0ac2e054006000030082e0481901d8000c40a108120442360003100c0a0482001d80000c090081204407600003030da048150698000f0030a40a034156000033640c0481105580000c0a0082e05c076
  | 7, 0, 0 => 0x303012044e6064077000030280c048113940770000302812264110e0077000030280c048111c41a700003028020d812044077000030500a03074048077000030280204893044077000030280c0481139007700003028e30441505c3f70003c00c0a030123881170003100cc5030120441a700003384120441538007700031030120441906c07700003028df04811054077000030307404815064077000bf10c0c04811054237
  | 7, 0, 1 => 0x3030123b0150640770003c00c0a03056044157000c600c0a00812044077000030304a0441505c077000eb0280c04811054077000030280c0b812054c970000a030ea0481106c0770000a048c80543806c07700003028590481101c3f7000e900c0a030120440770000c0485e0541906c07700003028123a0150e0077000030940a03012044077000031cc0c0441505c077000030280c0481139c07700003028b1044150e0187
  | 7, 0, 2 => 0x30280c048f3054077000033c80a00812044077000033c80a03412054077000030500a38c120443f7000030280c044171e4077000f100c0a16412044077000030280c048113c007700003028df0b812054077000030a40a0b8150e0077000030280103412054077000030280c048113bc0770000338c12044150643f70003100c0a030123200770000302877048110e0077000030280c3b812054077000033b40a03012044077
  | 7, 0, 3 => 0x30500a044170e0077000030280c048f9054077000030280204884044077000030280204875044077000033e00a03012044077000030500c12812044077000030282e0341505c0770003c00ca60280c048117000f700c0a03012044077000030441505c38064077000310288103012044077000033d80a0301204407700003050730301204407700003028df048110543f7000033d40a00812044077000033d00a00812044077
  | 7, 0, 4 => 0x30a40a0300d0540770000a030120446c06c0770003100c0a030510480770000a0306b0481506c077000030280c3ec120548a700003028020481101c3f7000030280d0481501c3f700000028020481106c0760000a030120546906c077000aa00c0a170120440770000302859048110e0077000000280d0481506c0760003100c0a030fa0480770003c2a8030280c048117000bf0280c158110542370000303012044191e4077
  | 7, 0, 5 => 0xf100c0a03412054077000030500a0b80d0480770000a031010481106c0770000000c0a17012044076000030501204438064077000030500a03044044077000030a40c00412054077000030281204415400077000030280c044153fc077000030307a044150640770003c00c14028020481170003c00c0a10812044157000030b80d0481506407700003028fe044153f4077000030280c0481101cfc7000030304404415064077
  | 7, 0, 6 => 0x30280c0481105507700003028a1030120440770003c00c0a03012264117000033c81204415418077001051480c048110540770000a030120841106c0770002c02812044150e0077000033c8260441505c0770000a030120441b01c7170000a1bc0c0481106c077000030500a0307a044077000034100c048110541a7000030290304811054077000030280c04815408077000290b00a0302e054077000f100c0a00812044077
  | 7, 0, 7 => 0x3100c0a0310e044077000bf02842048110542370000302802048110e0077000030280d048150e0077000030280c110110541a7000030500a43412044077000034300c128120440770003100c0a030220440770000342c0c04811054077000632fc0a03012044157000030280c0b8122a00770007f0307e044150640770008c00c0a0302e048077000030500a428120440770000302812045090e0077000030281204415420077
  | 7, 0, 8 => 0x30290c03012044077000030280c04811054007000030280c048154580770003100c0a0307d044077000033c81409812044077000030280c45412044077000030500a04811450077001130280c184120540770003c00c0a44875044157001110280c048110540770000a030740481506c077000030280c440120540770003c00c290280c0b815700003030120441543c0770007f0500a0307e0440770003c00c0a1dc0c048117
  | 7, 0, 9 => 0x3c00c140280c044177000030280c0b8dd048077000030282e0543801c187000030280c048150b40770008c0f0030280c04417700003028020481101c0f70011b00c0a03012044077000030280c0451a05c0770003100c0a37c12044077000030280c048154640770003c00c0c0441505c197000030280c36812054077000030280c048b03000770000303118044152b00770000a03012044e606c077000030280c0481101d177
  | 7, 0, 10 => 0x30311f048110541a7000bf02812044150e02370003100c0a03012280077000030280c0b81501c4170003c00c0a0b81205438700073030120441506c07700003028261f41105407700003028020487e0440770000303012044154780770000a38c120441506c3f70003c00c0a03059048117000030a40a0ac2e054077000f1028301f411054077000030311d048110540770009000c0a0311c0441570001420c0a03012044077
  | 7, 0, 11 => 0x30280c1f4110544970000348c0a030120440770003c0b00a030120441570005300c0a17012044077000030a40a00812044077000030280c04811488077000030a40a034120540770000302845048110540770000a0441505c3806c0770003c00c1403012044197000030281204438300077000030280c044154840770000c128120441506c077000034800c048110540770008c0f00303012044197000030280c0b812054007
  | 7, 0, 12 => 0x3c00c0a0300d048157000d100c0a03412054077000030280c048114980770000a0b80d0481506c077000034940c004120540770000331412044150e01a7000030280c1781505c07700003030122441506407700012044150e01906c0770000a030440441506c0770003100c0a0300104807700003028df048110544970000302812044154903f7000030280c0341501c1870000302845110110540770000337c7804811054077
  | 7, 0, 13 => 0x3100c0a0302e05c0770000310c0c0441505c0770002c0282b04811054077000030280c048114ac077000030500a0301204439700003028450b812054077000034a80a03099044077000030280c0441701c0f70000a03012044154a4077000030500a0301224407700014028120443806c0770000a0307a0441506c077000030280c4a0120540770012700c0a030120440770003c00c0a03002048117000f1028300441505c077
  | 7, 0, 14 => 0xf10500a0c0120440770003c00c0a0302e05418700003030120441901c0f70000000c0a03028048076000030280c0492e054077000030500a030121780770000a4b40c04811054077000030282e048c30e00770007f00c0a030210440770003c00c0a0312c048157000030a40a03051054077000531480c0b812054077000030a41403093044077000f10c012044150640770000000c0a0481111c0760000a38c68048110543f7
  | 7, 0, 15 => 0xa03012044154c8077000aa00c0a00812044077000030280d07812054077000030504303012044077000030280c04931044077000030280d048151a40770003c00c0a0ac120441570000a20412044150e0077000aa00c0a03022044077000f2098120441506c077000030280c0cc120540770003100c0c0b8120640770000302812044154c0077000030280c048114bc0770000c1a04a04811054077000030280c0441505c497
  | 7, 1, 0 => 0x3100c0a03012044007000030500a030120444970000302851048150e00770003c0c40302812044387000030280c048114dc0770000000c0a030220440760003c0280c0441505c1b7000030280c049360540770013500c0a030120440770000a4d0120441506c0770000303012044150644970000a03068048110540770013300c0a030120440770003c00c0a03012044c07000030280c24c11054007000030280c07c2e048077
  | 7, 1, 1 => 0x14103012044155000770000313c0a008120440770008c0f00a030120441b7000030280c0493f05407700003028020489904407700003028120443801d3e70003c03012044150641b7000034f40c048110540770013c00c0a030120440770003c00c0a03012044c37000030a40c24c11054007000030280c0493b054077000034e80a03012044077000480280c0b8120540770000a030681e8110540770013903012044154e0077
  | 7, 1, 2 => 0x30280c520120440770000000c0a0082e048076000030280c1d4110540070000a03068048110543f7000030305604415064077000030301251c15064077001460280c048110540770000302945030120440770000302812510150e0077000030280c0481150c077000034940a034120540770000302885008120440770003c0500a030120441b70000a030680b81205407700003028020481101c187000030294204811054077
  | 7, 1, 3 => 0x30280c0b854054077000aa00c0a0301105c077000bb00c0a03012044157000030280c0b8121b00770003c00c0a03012320157000030500a03056044077000031400a0302e054077000030280c0494e054077000035340c04811054077000030294c048110540770014b00c0a164120440770009d00c0a03012044077000032980a0301105c077000030280c0b81501c007000030281204415528077001490f0030280c048117
  | 7, 1, 4 => 0xf102812044152f8077000030280c0b81201c717000030302e1c012054077000030286f0302e04807700003028420441505c077000032cc0a030120440770003c0288103012044157000530c45203012044077000032980c04811064077000030287d044150e00770000302811398170e007700003028020481101c1070000a030122441506c077000030280c049500540770003100c0a11412044077000030280c0481153c077
  | 7, 1, 5 => 0x3c00d560280c048117000030a40a03001054077000033c86f098120440770000a030121781506c07700003028020481111c077000030280d04815080077000030280c048111c43f7000030280c04955054077000030301255015064077000030280c0455305c07700029030930441506c077000030280c04952054077000aa00c0c04811064077000030280c048115440770000338c4a048110543f7000030500a0081105c077
  | 7, 1, 6 => 0x31cc0c04811054077000030500a108120440770003100c0a048c80e0077000310280c0b81206c07700003030120441956007700043030120441506c0770003100c0c0485e0640770005300c0a030220440770000302812280150e00770000305002048110640770015702881030120440770000a030120441b01c0f70003c00c0a03051048157000031081204415064077000030280c048ec054077000e900c0a048110e0077
  | 7, 1, 7 => 0x30500a030122c0077000030280c0481101d5b700003030b10441506418700003030122641106407700003028fb03412054077000033300a03012044077000030304a0481105407700003028e31e8110543f700003028770301105c077000030280c0b8280480770000a0304204811054237000030280c04815080077000030282e048155680770005300c0a0081204407700003029590b8120540770005300c0a03412054077
  | 7, 1, 8 => 0x30240a0302e0540770003100c5a0301204407700003028e30b8120543f7000031dc0c048110640770000302801048150e00770500a1480c0481101c238000030304a1e811054077000030280c0481157c077000500280c1f811054077000030280c04811578077000030500a030b1044187000030280c0495d0540770000a030120441506c4970003c00c0a0315c048117000030280c048c830c07700003028df25411054077
  | 7, 1, 9 => 0x3c00c0a030113981770000302812044a80e0077000030500a448750440770003100c0a030121a4077000030304a0b812054077000000c4030280d0480760008c00c0a048110e0077000030a4140280c0b8077000030280c1641105c077000c52040c048110541a7000030280c0456105c077000030280c58012054077000031cc0c0b812054077000034487504415064077000310280c1a012044077000030a40c0b815064077
  | 7, 1, 10 => 0x35982604811054077000030305904811064077000035940c048110540770003100c0a030120446270000a030560441506c077000030280c04964054077000030500c044170640770003100c9603012044077000030280c0b8121e40770003c00c0a37c120441570000358c1204415588077000034a80a00812044077000ed0b00a030120440770003c00c0a0307d044157000030282e054170e00770003100c0a0306b048077
  | 7, 1, 11 => 0x30500a0b8120e0077000030280c1a8120540770003c00c0a03012280157000030280c044155b00770000302802048113000770000303012044155ac077000c600c0a030120440770000a4100c04811054237000030280c048115a8077000030280c04969054077000030b812054380640770000302861034120540770000a03030048110544970002c0280c0441505c077000030280c5a0110540770000a030120441559c237
  | 7, 1, 12 => 0xaa0280c0481106c077000030a40a0302e054007000bf028df048110542370002c03012044150640770016f00c0a030120440770000302910048150e007700003028125b8150e007700003030930441523c077000030280c0081105c077000030280c0341505c077000532985203012044077000a60280c0481106c077000030280c048115b40770003c00c0a008120440770003c00c0a03412054077000033140a030120440f7
  | 7, 1, 13 => 0x3c00c0a030010481570000303002048110640770000302972030120440770000a108120441506c077000030300d04815064077000030280c04811055717000033080a030120440770002c0500a030120440770000000c2903001054076000035c012044150e00770000302812044150e00070003100c0a03074048077000030293404811054077000030280c0041501c187000aa14c52030120440770000302812044152e0077
  | 7, 1, 14 => 0x30282b0441505c07700043030120441501c2370003c00c0a03012044a870003100c0a38c120443f7000035dc0a03012044077000030280c10012044077000030280c04811468077000030297604811054077000030280c048115d4077000030500a0300d048077000030280c0481101d747000030280c5cc11054077000bf0280c048a005423700014028020481106c0770000a0c0120441508c3f7000033c8260b812054077
  | 7, 1, 15 => 0x30280c04417300077000030302e0541901c187000035f00a03012044077000030280c0481108c0f7000030280c5ec1204407700003028e3048110544970003100c7303012044077000030280d0481501c347000bf0280c0441505c2370000a030125e81506c0770017900c0a03012044077000030500a170120440770003c00c0a0302e0541770000a030b10441506c1870000a030122641106c0770000a0317804811054237
  | 7, 2, 0 => 0xf11cc3004811054077000036080a030120440770000a448750441506c077000030ac1204415064077000290280c0b81506c0770003100c0a044170e0077000030500a0302e01c18700081030120441501c1a70018100d8003012044157000030282e5fc12054077000035f80a03012044077000030a40c0982e0540770000a1dc0c0481106c077000030280c2f0120540770003100c0c128120440770000302812044155f4077
  | 7, 2, 1 => 0x302812045260e0077000bf0500a03012044237000d800c0a38c12044157000030280c044c305c0770003c00c140280c0b8127001841480c04811054077000bf0280c048112a023700003028bd04811054077000030500a0ac120440770008c0f0030280c0b81270005314812044150e0077000bf0301204415064237000030280c60c110540770003c00c0c0b8120541970002c0280c048110540070000321c0a03012044077
  | 7, 2, 2 => 0x3028120452b0e0077000030280c0b815068187000140280c0441706c077000030280c628120540770009000c0a0302e0540770003100c0a0b80d048077000036240c04811054077000036200c04811054077000030280c0481161c0770003100c12044380640770003100c0a03044044077000030280c61811054077000033140c0441505c1a700c0a0302e0540708c188000030280c048116140770000c0441505c1906c077
  | 7, 2, 3 => 0x3028020481105c077000030280c044156340770000a0b8120543806c0770000303012044c3064077000031cc0c04811054497000030485e05438064077000030280c0498c054077000031480c00412054077000bf00c0a00812044077000bf00c0a034120540770000000c0a0302e0540060000a030590481106c077000030298b030120440770003100c0a0307a044077000030280c150110541870000a1a0120441501c3f7
  | 7, 2, 4 => 0x3050c5030120441a700014030120441906c077000f102868048110540770003c00c0a031900481170003100c0a0302e0840770000363c12044150640770003100c0a0318e0440770000310c0c04811054077000030280c3201505c0770000302868048110543f700003028a503412054077000030a40a030151a40770000000c290280d0540760003c46c030280c048117000030500a03012044ab700003028ea048110e0077
  | 7, 2, 5 => 0x30280c65812044077000f1028300b812054077000030280c04811054497000030301204415654077000030282b048110540070003100cf2098120440770000a2040c0441505c077000036500c04811054077000030307804811054077000030280c0481101c397000030280c0481101d9370002c0302604811054077000033d00a030120440f70000a0307e044156480770007f0c40a0307e044077000030299103012044077
  | 7, 2, 6 => 0x30286b048150e00770019900c0a030120440770008103012044150640770003c0c4030280c0441770000302812054690e0077000030a40c0b8010540770000a030020481106c0770000a0300d0481506c0770003c00c0a114120441570000310c0c0b81205407700003029980b812054077000030500a03012320077000030280c0b81201c0f70000a1a012044150e0077000030301265c15064077000030301232015064077
  | 7, 2, 7 => 0x30280c049470540770003c0c403030120441970000302901048110e00770000a0301204415674077000030a40a03074054077000030280c0b812054497000030280c1701204407700003028120459c0e00770003c00c0a0481130c3870001402881030120440770000a108120441501c2370003c14c520301204415700003028120446c0e0077000032600c0b812054077000030280c048110559b70019a0280c04811054237
  | 7, 2, 8 => 0x30280d018120540770003c00c0c0485e0541970000a0ac120441506c077001a10280c04811054077000030500a0481111c077000030500a03051048077000030280c0b81523c0770000302812084110e007700003028120443801c717000030286f048110e00770000368073030120440770000367c0a030120440770000a0302e0541b01c1870000303051048150640770000302842048110542370000a030120459e06c077
  | 7, 2, 9 => 0x3030010481501c1a70003100c0a0301224407700031028120443806c077000036800a0301204407700003128120441501c3f70000302874048150e0077000030280c0481101da370000a03012044c006c07700003688260481105407700003028df048a00540770000302852008120440770000302852034120540770003c00c0a030ea048117000030500a030280480770003c00c0a048c80543870003c0280c0b8120541b7
  | 7, 2, 10 => 0x1330f0030280c0481170000a03012044c306c0770000303012045a6064077000030500a03022044077000030280c0546901c187000030f40a0301204407700003028df0441505c0770000000c0a0341501c1860000302812044e60e007700003031a5048150640770000302812548150e00770000331445048110541a7000030280c01812054077000030280c048156900770003100c0a03012044397000035dc4303012044077
  | 7, 2, 11 => 0xf0030280d048156000030280c04811560077000030307d04415064077000030280c044e705c0770003100c0a030121780770000303011398170640770000309812044156a8077001a900c0a030120447170000a03012044156a1a77000c5030120441506c1a70003100c2903093044077000f100c4a04811054077000030284204811054077000030280c28c2e0480770003c0280c1a0120441570000a0c0120441501c497
  | 7, 2, 12 => 0x3100c43030120440770003c00c0a030120446c7000aa00c0a0302e048077000031cc12044150e0077000030a40a0b80d054077000030500a0307d0440770000337c1204415064077000030280c2801505c0770000302830048110544970003c00c0a0306b04815700003028a70302e054077000000f003028020481160003c00c0a03012054697000032980a0302e048077000f10c40a0c012044077000030280c0481154c077
  | 7, 2, 13 => 0x30301228015064077000030280d0481501c8a70003c00c0a1bc0c048117000030500a0082e048077000030302e054192b00770000000c0a0302e084076000033380a0301204407700003028420b8120540770000a20445048110540770000302812320c30e00770003c00c0a031010481170000a030123201506c0770000312812044150e0077000030500a37c12044077000030280c048e805407700003028df048112a0077
  | 7, 2, 14 => 0xa030120441b6c0077000030280c0041505c0770011300c0a0341205407700003029af04811054077000030500a03012280077000030280c04811055ae7000030280c048156b4077000030280c048a02a00770003100c0a0301204449700003028e3008120440770000302812044381e407700003028e3034120540770003c00c0a030120841170000302812044156b1ab70003c00c0a5140c0481170003c00c0a03012044717
  | 7, 2, 15 => 0x30282604811054497000030280c0441701cfc70003c00c0a0307404815700003098120441501db77000030280c044a805c0770000a03012044156d80770008c00c0a0301105c077000030287a044150e0077000f10283004811054497001b500c0a6d012044157028520302e0481501c23800003029b303012044077000030280c0481101c10700003029b2048110540770000302844044150e0077001b10280c04811054077
  | 7, 3, 0 => 0x3029ba04811054077000030500a03001048077001b900c0a030120440770003c00c0a03012044e6700003028020481101c1a7000030280d0481501c1a7001b800c0a03021044077000030280c0481111c077000030a4261d41105407700003030010481506407700003028770302e0480770000a030510481506c077000030500a030d4048077000030280c04811584077000030280c0488e0440770003c0c40a030120441b7
  | 7, 3, 1 => 0x30500a0302e05c0770000a6f80c0481105407700c0a030010481501c238000030280c048116f4077000030280c048c71a4077000030280c048116f0077000033100a03412054077000030302e05417064077000030500a0309c0440770019a0283004811054077000033140c048111b01a70000302875044156ec0770000303012044a80640770008c00c0c048110640770007f0287e044150e00770003100c0a03056044077
  | 7, 3, 2 => 0xa030113981706c07700003028b903012044077000030500c0b812064077000030280c0441505c0070000305009030120440770003c00c0a0441505c387000aa00c0a03012044397000030280c6fc120540770000310c0c15811054077000030280c048114240770003c00c0c128120441570000002868048110543f6000030280c1642e0480770003c00c730301204415700003114120441501c1a70002c0280c04811054077
  | 7, 3, 3 => 0x3c00c0a030440441570000000c0a030120443960000a37c120441506c0770003100c0a108120440770002c0280c0b8120540770000a0302e22c12054077000030280c71411054077001c40280c0481105407700052030120441501dc37000030280c04811055c270000a0307d0441506c077000030282e0341501c187000030280c048117040770003c00c0a03012044797000030280c700120540770001600c0a03012044157
  | 7, 3, 4 => 0x3029c9030120440770000302812044157200770007f00c0a00812044077000030280c049c70540770007f00c0a034120540770003c00c1402812044387000030280c048116780770003c00c0a0307a044157000030240c048110541a70000303012044150640070008c0f003028120443870003c00c0a0b80d048157000030280c0481103c187000bf00c0a03012044717000030280c049c60540770003c00c12044150e0197
  | 7, 3, 5 => 0x30280c0452205c077001ce1480c0481105407700003028450441505c0770000310c4204811054077000030280204811064077000030280d04815064077000030282b0481105407700003031cd0441506407700003029cc048151a4077000030280c04811055cb70000a030122801506c0770003100c0a030b10441870000355c0a03012044077001ca00cc503012044157000030280c0082e048077000030500a03012044007
  | 7, 3, 6 => 0x3c00cf209812044157000030280c0b812054607000030280c04415740187000531480c0441505c0770003100c0a4487504407700003028020481106c0770003100c290280c0b8077000030280d0481506c0770000302812244150e00770000302983044150e0077000000284204811054236000036080a048110e00770000373c26048110540770000000c0a048150800760003c1fc0a0307e0441570000302978048110543f7
  | 7, 3, 7 => 0x30280c04811754077000030500a114120440770000302812178150e0077000030282b0b812054077000030280c750110540770003100c0c04417064077000030a493044150e0077000030280c74c120540770000a030010481506c077000f1028770c0120440770000311412044150640770000a37c300481105407700003029d204811054077000030280c04811744077000030291f048110543f7000030281130c170e0077
  | 7, 3, 8 => 0xa0302e0541706c077000530505203012044077000033140c110110541a7000030305e05417064077000030280c0b81230007700003028120443801c0f70000a03012044a806c077000030298f048110540770008c0280c0481106c077000030481130c380640770000a031d80441575c077000030290a048113000770000a37c68048110540770000302812630150e0077001d61480c04811054077000bf0280c0b812054237
  | 7, 3, 9 => 0x302842158110540770000302830008120440770000303012044157781a7000030283003412054077000030280c04811774077000aa13c0a03012044077000030280c0481177007700c0a030610481501c8a80000a0c0120441576c077000030280c768110541870014900c0a03012044077000030280c07c010480770003100c0a0b8120e00770000303012044157640770000310c12044150e007700003028c8054170e0077
  | 7, 3, 10 => 0x30500c0485e064077000030280c049e2054077000030280c04815784077000000283004811054496000033140c0b8120541a7000310b00a03012044077000030280c0481578007700003030ea0481106407700003048c8054380640770000c0b8120541906c0770000302812044150e0497000030280c0b81230c077000030280c0499705407700003028590981204407700053030120441577c0770005300c0a03012044397
  | 7, 3, 11 => 0x30280c0b81231c077000030500a7981204407700c0a1480c0481101c0f80000a2040c11011054077001e500c0a03012044157000030301204415790077000030280c048116c0077000033140a00812044077000033140a0341205407700003028a71d41105407700003028120441578c077000290b00c24c110540770000a2040c048110540770000a030680441505c077000030500a048c80e0077000140280c0b81206c077
  | 7, 3, 12 => 0x30280c0481101ded70000a030120441506c007000030280c0446c05c07700003029ec04811054077000030280c7ac12054077000640500a03012044077001ea02812044157a40770000303026048110540070003c00c0a030122441570003c02812044150e01b700003029e8030120440770000000c0a0081105c07600003029e7034120540770000000c0a0341505c0760003100c0a0300d048077000aa00c5803012044077
  | 7, 3, 13 => 0xc0d04815064076000900f0030280c0b81570000302912034120540770003c00c2903093044157000140280c1a012044077000030280c049f005407700003029ef048110540770000302856044150e0077000030280c049ee0540770000a0309b048110540770003100c0a170120440770000c1a012044150640770002c0280c1d411054077000035580a0301204407700003028022c412044077000030280d2c412054077
  | 7, 3, 14 => 0x30500a030121a40770000000c140280d04807600003030120446c064077000030280c0481101d3e70000a03012044152780770003c3c40a0c0120441570003100c0a0302e01c187000030280c0441701c717000030286f0301105c077000030306b048150640770003c00c0a030121781570000302826034120540770000a2040c0b8120540770000000c0204811064076000030301205469064077000030291200812044077
  | 7, 3, 15 => 0x30282e04815080077000037d02604811054077000312fc0a03012044237000032980a048110e00770003c0c4030280c0b81270000a7cc12044157c80770000a2840c1a012044077000030310104811064077000030280c049440540770003c00c4303012044157000031cc0c1f4110540770003100c0a0ac12044077000037c40a03012044157000030280c570120440770003c00c0a030120440f7000030500a0306b048077
  | 7, 4, 0 => 0x5203012044157e0077000310280c0441706c077000030280c694120540770003100c0a37012044077000aa00c0a048110e007700003030120841106407700003028020481101c2370000a114120441506c0770000a03012044157dc077000030280d0481501c237000030a42b24c11054077000030a40a0309904407700003030120441901c717000031bc0c048110640770000302812045f60e0077000030280c048117d4077
  | 7, 4, 1 => 0x303012540150640770000a0481130c3806c0770000303012044157f1fb7000030286d0081204407700003029cc0b812054077001fa7e40a03012044157000030280c04811698077
  | 8, 0, 0 => 0xaa00c140280c0481101e00000c0a030300b812054078000033140a030440441501e00000c290280c048110540080000303012044150654001e0000280c048110543806c078000030280c04811055e901e00000c0a03068048110540780000000c0a030122801501dc0000ca60285203012044078000f10280c048110541b01e00000003028df048110540770003100c0a030120440706a00000c0a03012044156a0078000030280c0b8120541b01e00000c0a04811054170e0078
  | 8, 0, 1 => 0x30280c0b8b10481501e00000c0a14812044150e00780003c00c0a030120441505e00000c0a79c0c0b8120540780000000c0a0302e0541701dc0000c0a03012044156480780007f0c4030280c0481101e0000280c0487e0441506c0780003c2fc030280c0481105600014c0a1480c048110540780000000c0a03012044a801dc000008c00c0a03012044077000033140a0302e0481501e0003c40a0303004811054078000030280c04811055de01e000000030280c00412054077
  | 8, 0, 2 => 0x30280c0485e0541901e00000c0a030260b8120540780000000c0c0b8120541901dc0000c0a4480c0b8120540780003100c0a030120441b01e0000a40a030120441506c078000030500a030120440706200000c0c4601204415064078000030504f0280c0481101e00000c290302604811054078000030280c3f8120441501e00000c0a03012044157f0078000030500a030122641101e00000c0c048110541901c188000030280c048110540770e0000c4030280c04811064078
  | 8, 0, 3 => 0x30280c04811054230fe00014c030280c0441505c078000030280c04811055ac01e00000c0a0302e0481501c238000f100c0a38c120441501e000000030280c04811054007000030280c048110541a062000738030280c048110540780009000c0a030120441501e0000003c00c0a0481105438700c0a030120441501c2306240000c0a031b404811054078000030280c04811055fd01e00000c0a38c120441501c3f8000030280c04811055bb01e000000030500a0302e048077
  | 8, 0, 4 => 0x1fa00c0a030120441501e0000000302845048110540770003100cc50280c0481101e00014c030500a030120440780003c00c0a1480c0481105600000c0a030120441501dfe8001810f0030280c04811056000758030280c048110540780005300c0c048110541901e00000d63030120441506407800003028e3048110543801e0000c4030280c0c0120440780003100c0a030120841101e00000d660280c048110540780003c00df90280c048110560000c4030280c0481101c718
  | 8, 0, 5 => 0x3c00c0a03012470110560000c4030280c098120440780007f00c0a0307e0441501e0000003100c0c048110640770003100c0a4480c0481101e0000f0030298003012044158000033c80a0302e0481501e00000c0a048110543801c1a8000030500a030020481101e0000000302812044c30e0077000030280c0b8010481501e0000c4030280c2c412044078000030280c108120441501e000000531480c04811054077000f100c73030120441501e0000003100c0a0301105c077
  | 8, 0, 6 => 0x3100c0a030120440708e0000c4030280c048111e4078000030280c048110560101e00000e000280c04811054078000030280c0b812054070fe00000d2a0500a030120440780000000c0a030ea0481101dc000000302812320150e0077000000280c0b8120541b01dc000280c048110541b4e007800003029ff030120441501e0000f0030280c0441505c0780000000c0c0485e0541901dc0000c0a030120441523c078000030280c04811055d001e0000280c048110541b01c188
  | 8, 0, 7 => 0x302904030120441501e0000000a0306804811054077000030280c049da0441501e00000c0a0304a04811054078000030280c048110556701e0000f0030500a030120440780020300c0a030120441501e00000c140280c048113000780008c0f0030280c0481101e00000c0a8080c04811054078000f100c0a0302e0481501e00000c0a1cc0c048110540780003c00c0a38c0c0481105600000c0a030120441501dab80003c00c0c048110541901e00000c0a4480c1d411054078
  | 8, 0, 8 => 0xc0a031010481101dc0014c0a030120441506c0780000302812044150e01901e0006d4030280c048110540780003c00c0a030120441506a00000c0a03012044157e00780000000c0a030120446c01dc0000c0a29c0c04811054078000030280c0b8120543801e000000030280c1ac120540770007f00c0a048110543801e00000c0a03204048110540780003100c0a0301224c1101e0000000000c0a008120440760000000c0a030120546901dc000000000c0a03412054076
  | 8, 0, 9 => 0xc40a030120441b01dc00000030280c1d012054077000bf00c0a030110541701e0003c4030283004811054078000030280c5e0120441501e0000c4030280c048750440780020700c0a030120441501e000818030280c04811054078000030280c814120441501e00000c0a0c0120441501c3f80003100cf20280c0481101e00000c0c04811054192b00780000000c0a030120841101dc00000030280c0481101c7170000000c0a1bc0c0481101dc0000c0a048110543806c078
  | 8, 0, 10 => 0x31480c048110540706a00000c0c0481105417064078000030280c0ac120441501e00000c0a098120441501c3f80000000c0a38c12044150fdc003c43100c0a030120440780000302830048110543801e0002fc0303012044150640780000302826048750441501e00000c0a030120441501c4980000302877030300481101e000000030280c04811398077000030a40a0302e0481501e00000c0a0311f048110540780003100c0a03012044070fe00000cf20282604811054078
  | 8, 0, 11 => 0x6300c0a030120441501e0000000302811054170e00770003100c0a030120443801e0003c403028260481105407800003029a2030120441501e000000030304a048110540770003c00c0a030120441506600000cc502812044150e0078000d800c0a030120441501e0000f00a030120441506c078000030500a030120441701e00000c0a03012044155000780000302812044150e1e901e000000031cc0c048110540770003c1fc030280c048110560002fc030500a03012044078
  | 8, 0, 12 => 0xc0a0307a0441501dc0000c0a03012044156a8078000f100c0a030120441512600000c0a0302e048151a40780000000c0a0b80d0481501dc000280c048110541b01da780000302826048110543801e0000000304811054380640770000000c0a030440441501dc0000c0a44812044150e0078000033840a030120441501e00000d050280c0481105407800003028b1048110543801e000000030280c048111e4077000030280c04a080441501e0000f0030280c048110541b8
  | 8, 0, 13 => 0x3100c290280c0481101e00000c0a8240c048110540780003c00c0a0303004811056000668030280c04811054078000001fc0a0307e0441501dc0000c0a048110543801c23800003028fe048110543801e00000c0a03012044154e0078000030a40a030930441501e00000c0a03118048110540780000302852030110541701e0000c4030280c0487e0440780000303012044150656201e00000c0a030110541701c418000030280c04811054e001e000000030500a048110e0077
  | 8, 0, 14 => 0x30280c04811055df01e0000f0030280c2c412044158000030a40a030750441501e0002fc0a030120441506c0780000302812044156b03801e00000c0a030120441501db78000030281224c110543801e0000003c00c0a03011054177000030280c2c411054070620000f0033140a03012044158000030280c0441505e0a01e00000c140285203012044078000034940a0302e0481501e00000c0a10c0c04811054078000031480c048110541901e000000033c82604811054077
  | 8, 0, 15 => 0x2812044150e01b01dc0000ce303012044150640780003c00c0a030120441508e00000c0a04875044150e0078000aa0c4030280c0481101e000029f3030120441506c078000033c80a048110543801e00000c0a0301282c11054078000000f0030500a03012045c0000c0a38c0c0441505c078000002303c00c0a03012045c000f0030280c098120441580000302963030120441501e0000003c00c0c048110541970003c00c0a4480c048110560000280c048110541706c078
  | 8, 1, 0 => 0x3c00c0a0301224c11056000000f102830048110540770000302a0c030120441501e0003c40302812044150e00780000000c0a030121781501dc002403c00c0a030120441580000000c29030930441501dc000f0030280c6d012044158000030280c0441505c0706a00000c0a37c0c0481105407800d840280c048110540708e40000c0a030fb0b812054078000030500a38c0c0481101e00000c0a048110543801c3f80005300c0a0302e0481501e000000030280c04891054077
  | 8, 1, 1 => 0x3c00cf20280c04811056000000030280c048110544970000302812044150e0076ae00000dcf0280c04811054078000c502881030120441501e000834030280c04811054078000030280c04811055db01e00002852030120441506c078000030500a030120440706a0000003100c0a0302e048077000031480c098120441501e0000000310c0c048110540770000000c0a030120440703dc0000c0c048110541901c1a8000030b00a030120441501e0000c4030280c0481101c188
  | 8, 1, 2 => 0x30301204415064077ee0000f0030280c048110543f800003028121f8110543801e00083c030280c048110540780007f00c0a030110541701e0000003c0280c048110541b7001b80c4030280c0481101e00000c0a030120441501da78000bf0280c048110540708e0000f0030280c0b8120540780003c00c0a030121d4110560000c4030280c16412044078001fa0f0030280c04811056000838030280c04811054078000030280c0b8610481501e0007a8030280c04811054078
  | 8, 1, 3 => 0xca60280c0481101dc0000e110280c04811054078000033140c048110540706a0001fc030500a030120440780000a38c0c048110541b01e00000c2902812044150e0078000030280c0441505c1b01e0000f0f100c0a030120441580007f00c0c048110541901e00014c3100c0a03012044078000030280c0481105407842000000030280c158110540770000a030120441506dd701e0002fc030280c04811054238000030280c0441505c1901e00052c3100c0a03012044078
  | 8, 1, 4 => 0x30280c0c0110541701e000000030500a00812044077000030280c048110552401e0000280c048110541b01c1a80000000c0a108120441501dc0000c0a03213048110540780000303026048110540706a00000c0a030120441501e128001a90c4030280c0481101e000504030301204415064078000030500a030120441b01e000000aa00c0a030120440770000a031d8048110541b01e0000f0030280c048110543880000303012044150641b01e00000c140280c04811064078
  | 8, 1, 5 => 0x30280c114120441501e000028e30306804811054078000037d00a030120441501e0002fc030280c0b812054078000033140a030110541701e0000f03100c0a0301204407800003029f3030120441501e00002852030120441501c238001b50f0030280c0481105600000c0a2040c048110540780000000c0a030b104415061c000f0030280c0487e0441580000000c0a030122641101dc000a42c0280c048110540780003100c0a1600c0481101e00000c0a0321404811054078
  | 8, 1, 6 => 0xc0c0441505c1901dc0000c0a4480c0441505c078000033840a048110543801e00000cc50301204415064078000038580a030120441501e00000c0a03012044c30e007800003028df048110540708e00000c0a030b10441505c0780003c00c290280c0481105600000003029121d4110540770000302a15030120441501e000000030a40a0302e054077000030500a030300481101e000000030287703012044077001390280c048110541b01e00000c0c0c01204415064078
  | 8, 1, 7 => 0x30500a030b10481101e00000c0a03012320150e0078000030a40a0ac120441501e0001fc0a030120441506c0780000000c0a030590481101dc0000c0a048110543801c188000030280c048a00540708e00000c0c2c412044150640780000000c140280c0441701dc0000df90280c048110540780000302812044150e0e001e00000c0a0301204415418078000030280c048110556201e00000c143140a03012044078000030280c098110541701e00000c0a0301285c11054078
  | 8, 1, 8 => 0xb00a030120441501dc00860030280c048110540780000a030120441506df201e00000c140280c098120440780000000c14030120441901dc0000c140291203012044078000033140a030120441506a00000c0a030110541701c2380018100c0a030120441501e0000280c048110541906c078000030280c048111b00706a00000c0a030120441501c4180000303026048110541901e00000d1203012044150640780000000c0a0b8120543801dc002a85300c0a03012044078
  | 8, 1, 9 => 0x312fc030280c0481101e00000c0a1480c0b812054078000030280c048110560a01e00000c0a8700c04811054078000030500a030120440708e000000030280c008120440770000000c0a0300d0481501dc0000c0a6000c04811054078000030280c048112a00708e00000c0a0301286c11054078000030280c048110540786a0030280c098120441501c2390000303012044150640708e00000c0a03011054177f4078000038640a030120441501e00000c0c04811055fc064078
  | 8, 1, 10 => 0x33140a114120441501e00000cf20280c0441505c078000030500a0301224c1101e0000f0030280c04811054188001ca00c0a030120441501e0000280c0c0120441506c078000f100c0a0307d0441501e000000030280c0b81501c1870000302a1d030120441501e00000d840280c04811054078000030301224c110541901e00000ce30304a048110540780005300c0a048110543801e0000c4030280c0481105c078000030280c04811054be01e0000280c04811055a806c078
  | 8, 1, 11 => 0xa030b1048110541b01e00000cf40500a03012044078000033c8140280c0481101e00000c0a031d804811054078000030280c0441505c070fe0000003100c0a048110e0077000000280c0441505c1b01dc0000c0a38c0c1e811054078000033c80c048110541901e00000c0a04811054383f40780000000c0a03012044c001dc003140a030120441506c078000002fc0a030120441508dc000003c00c0a0302e048157000bf00c43030120441501e000000030282b04811054077
  | 8, 1, 12 => 0x30301204415064070fe00044c030280c0b812054078000030280c048110540787e000000033140c048110541a70000a03026048110541b01e00002852030121f811054078000030500a030121d41101e0003c4030280c0441505c0780000003012044150641b01dc0002912030120441506c0780000000c0a03012044c301dc0000c0a38c0c0b812054078000030280c04a1e0441501e00000c0a0302e0481501c8a800003030121d4110541901e00000cf50500a03012044078
  | 8, 1, 13 => 0x34e40a030120441501e0000280c048110541b01c238000031400a030120441501e000000030280c048c8054077000030280c0441505c3801e0000c4030285203012044078000030280c04811054070020000f05300c0a03012044158000bf00c0a030560441501e0003c4030301204415064078000030280c0441505e0101e0000f00302812044150e0078000030500a03012044070fe00000c0a0322004811054078000000500a030120441b01dc0000c0a38c0c048110543f8
  | 8, 1, 14 => 0xa03030048110540708e000888030280c04811054078000bf00c0a108120441501e000000030280c14412054077000000f03100c0a03012045c000280c048930441506c0780000302a21030120441501e00000c0a030120441501dfb8000030500a030120443801e00000c0a0302e034120540780000303012044150e01901e0000000a2040c04811054077001ea00c0a048110543801e00000c0a0305404811054078000030280c0b8120540706a0003c4030500a03012044078
  | 8, 1, 15 => 0x30240a030120441501e0000280c048750441506c0780014100c0a030120441501e00000c0a1bc0c098120440780007f00c0a0302e0481501e00014c031480c048110540780003100c0a38c0c0481101e00000c140280c0487e044078000f20280c048110541b01e00000c0a03012044157c8078000033c80c098120441501e00000c290280c0441505c078000038900a030120441501e00000c0c0487e04415064078000030500a030120440703e00088c030280c04811054078
  | 8, 2, 0 => 0x30280c1f4110540770000a030120441506c070fe000000030280c044e605c077000bf00c0a048110543801e00000c290500a03012044078000030280c0b8120541901e00000c290301204415064078
  | 9, 0, 0 => 0xc0a03012044150e00783c4030280c0481105407800c0a030120441501c3f80000a030120441506c07700c0a030121d41105407800cf20280c0481105407800c0a0301224c1105407800c0a030120441501c238000030500a0301204407700c0a030260481105407800003030120441506407700c0a4480c0481105407800c0a030b104811054078000030280c0441505c07700cc50280c0481105407800c0a0303004811054078
  | 9, 0, 1 => 0xc0a03012044150640781fc030280c0481105407800c0a030120441501c1a800c0a38c0c048110540780003c00c0a0301204415700c0a1480c048110540780000302812044150e007700c0a030120441505c0782fc030280c048110540780f0030280c048110540780003100c0a0301204407714c030280c04811054078000030280c0b81205407700c0a030120441501c18800c290280c0481105407800c0a030121f811054078
  | 9, 0, 2 => 0xc0a030120441506c078
  | 10, 0, 0 => 0x30280c04811054077
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff0000000000000000000000000000000003ffccc00e00000340e0000cc83333cc00e00000340e0000cc83fffffff000000000ffffffffc000cc00fc0000340fc000cc83fff000003ffc000003ffc0003ffc0000ffffffc3f000000000000
  | 0, 1 => 0xccccfffff0376000000000000c00000000030000000cc83333f00000000ff8000000ffc3fffff00fc000ffc0fc000ffc3fff0000fffff00360000000000000000fffff0000fffff0003ffc0000ffffffc3ffffff0003ffcc00000000030000000cc83fff
  | 0, 2 => 0xfffffc03f03c0fc03f00c003cffff0000003c0ffffffffffffcccce33320376e3332ccab333ccccfffff0376fffffccabfffffff000000000fc000cc80000000003fc0fc3f03fc0ff3ffc3f0f003c3ce3b803c3cf0f3c3ecc00fc0000340000000000000
  | 0, 3 => 0xcccce3ffe0376e3ffeccabffff00000000000000000ffc0000ffff00000ff80000000000000000003ffc003603ffcff3ffff0000fffffffff000000003fff0000fffff0000000000000000ffff00000ffff00000fffc003000003fc0fc3f000000000000
  | 0, 4 => 0xff00fc0000340fc000ffc00000000fc0000000fc0000003ffc0000fffff0036fffffff3fffff00000000ff8000000ffc0000ffff000000000000000000000000003fc0003603fc0ff3ffc3000003300003603fc0ff3f3030ffffffff007ffffff003c000
  | 0, 5 => 0xfffffc0000340000000000000f0f003ffcffbf03ffcffffffffffffc003fffffc003fffc0030000000000000fffffff3c0000000fc000fc00fc000ff03ffff00000000030000000ffc3fff0000ffffffc3ffffffff3ffffc0c003ffc033603ffcccabfff
  | 0, 6 => 0x3fffffffffcfffffff337c000cc00000000000fc000cc80000ffff00000000000000ffc0000f00000000ff80000000000000000003c3c000003c3c0003ffc000003ffcfc3f03ffc0003ffcffffe33320376fffffffff333ff00000000000fc000ffc0000
  | 0, 7 => 0xff00fc000ffc0000000000000cc00fc0000340fc000cc800000000e33320036fffffff3f3330000000000000ffffffffffff000000000fc0000000ff03fff000003300003603300cc2b303fffffffff037600000000000000ff03fff003f03fff003c000
  | 0, 8 => 0x33ff03ffffcbf03fff337c00000ff03ffffcbf03fff003c000ff00fc000ffc0fc0000003ffc000003fc0fc3f03fc00003fc00000fffff0000fffff0000000ff00fc000ffc0fc000ffc0000fffffc03f03c0000000000000ffffe33320376fc000ffc3333
  | 0, 9 => 0xcccc000000000fffffcca8000ff00fc0000340fc0000003ffc0000fffff0000000000003ffc000003ffc000003ffc0003ffccc00fc0000340fc000ffc3fff0000fffff0000fc0000003ffcfffffc000ffc0000000000000f0f0000000000ffffffffc000
  | 0, 10 => 0xffffff3320376000000000000000003fc0fc3f03fc0ff3c000000003ffffc3f03fffff3ffff0000ffffffc3f03fc0ff3ffc3fffffffff0000fffffffffffc0000000000000fffff0000000f0f003c3cffb803c3cfff3fff000003fc0fc3ffffffff3ffc3
  | 0, 11 => 0xf0f000000ff8000000ffc3fffffff03c3cffff03c3cffffc3fff0003fff003ffc000ffc0000ff00fc0000340fc000ffc3fffc0c003330033603330ccabfff0000ff3320000fffff0003ffcff00e00000340fc000ffc33330000e33320000fffff0003330
  | 0, 12 => 0x3fc0ff3ffc3ff00fc0000340fc000ffc3333ff0000000ffc000000ffc3fffcccc000000000fffffffbc0000000fffffffffffffffffffffffffff332fff6000000000000f0f000000000003ffcfffc000ffff03ffcffbf000000000000
  | 0, 13 => 0xccccff3320376ff332ccabfffcc00fc0000340fc000cc83333ffffffffffffffc000cc83fffccccfffff0376e3332ccab333f0f003c3ce3b803ffcffffc3ef0f003ffc000003ffcffffffc0f0ffc0030040fc0030000000ffff000000000fc000ffc0000
  | 0, 14 => 0xffcce33320376ff332ffeb3330000fffff000000000fffc003000000000fc0000000ff03fc3f0f003ffce3b803ffcf0f3ffe0000fc0000000fffff0003ffcf00000000ff80000000003ffcffffe333203760000000000000000fffff000003ffc0003ffc
  | 0, 15 => 0xffff03fc0fc3fffffffffffc3000000000000003fc0ff3c000000000000fc0003fc0ff3ffc300ff03fff003ffc000ffc3fff0000fc03f03c003fc0ff3c03c000003fc0fc3f00000ff03fc300001cccdfc89000000000ccc0000fc0000000fc0000003ffc
  | 1, 0 => 0xfffffffff0376fffff0003ffc3f3ffc003fcc9fc0033354000cc00fffc0ff7ffffc0ffbffff000000000000000000cc03fc3ffff000000000fffffcca8000f00000000e38000000fcc3fffffff000000000fffff0000000f0f003c3ce3b803c3cfcf3fff
  | 1, 1 => 0xffff0000003c00000000c0000ccccfffff037603fc0cc2bfc3000000000fc89ffffffffffffcccce33320376ffffffffffffffff00000000003ffcfffc000f0f003ffcffbf0000000000000000fffffffffffffffffc00000ff0003ffc000003fff03fc3
  | 1, 2 => 0xfffffffff000000000ffffffc0000fffff0000fffff0003330000000000fc0000000ff03fc3f3ff03fffffbf03ffff3ffc3e000003fc0000003fc00003fc0cccc03c3c037603c3cccabc3ff0f003ffcffbf03c3cf0f3c3e000003fc0fc3fffffffffffff
  | 1, 3 => 0xfccce33320376e3332ffeb3330000fffffffff03fff003fffffffffffff0376ffffffffc000000003fc0fc3f03fc0cc2bfc3ffff000000000fc00000000000000fc0000000fc000ff03fff000003fc0003603fc0cc2bfc3000003ffc0000fffff0003ffc
  | 1, 4 => 0xfffc0fc3ffffc0ff3ffffcccce33320376fffffccab333fffffffffffff00000ffc3fffcffffffff037ffffffccbf333fcfce33320376e3ffeffff333f0f003ffc033603ffcfffffffffffe33320376ff332ffeb333ffff03c3ce3b803c3cf0f3c3e
  | 1, 5 => 0xffff00000ff8000000ffc3fffffff03fc003c003fc000c3fc0000000000fffffffff0000003000000000fc3f00000ff3c003ccccfffffff7f000000000000fffffffff0376ffffffffffffcccce33320376e3332ccabfffffffe33320376e3332ccab333
  | 1, 6 => 0xcc00fc0000340fc000ff83fffc0c003c3c033003c3ccca3ffffffffc0000340fc000cc83fffccccfc0000340fc000cc83fffff00e33320340fffffffc3333ff00fc0000340fc000cc83ffffffffffffffff03fc0ff3ffc3f3f303c3cffb903c3cf3f7c3e
  | 1, 7 => 0xfffffffffffffffffffffc00000fffffffffff03fff003ffffff00fc000ffc0fc0000000000f0f003ffcffbf03ffcfffc000000003fff003fffffffffffff000003fc0fc3f00000cc03fc3ffffe33320376fffff000333000ff03fff003f03fff003ffff
  | 1, 8 => 0xcfcfff3330376ff333ccab333fffffc0000340ffffffffffffffffffffffffffffff0003ffcf000fffffff80fffffffc3fffccffe3fff037fe3fffccbf333ff00fffff0340fffffffc3fffff00fc000ffc003fff003c000333300000fc89000003354000
  | 1, 9 => 0x3ffcfc3f03ffcff3ffffccccfffff0376fffffcca8000ffff000000000000000003fffcccc03fc00036fffffccabfc3000003fc0fc3ffc03f00c003cff0003fffffc003fffffc0003f0f0fffffffbf000000000000f0ff03fffe3bf03ffff0ffc3e
  | 1, 10 => 0xc0c003ffc033603c3cc0a3c3eff0000000ff8000000ffc3fffccccfffff0376000000000000f0f003ffce3be03ffcfcfbfff00fffc000ffc003fff003fffffffffc000ffc0fc000ffc0000ffff00000ff80ffffffffffff00fffc000003ffc000003fffc
  | 1, 11 => 0xfffffc000ffc0fc000ffc3ffff00000000030000000ffc3333f0f003330033603ffcffff333ff00fc000ffc0fc000ffc33330000000000000fffff0003ffcf0f003ffcffbf03ffc0003ffcffff00000fffffffff0003ffc00ff03fff003fffffffffffff
  | 1, 12 => 0xffccff33203f6ff332cceb33fffffff33f03f6ff33fcceb33f00001c000fc80000000000cccff00e00000340e0000cc83333ffffffffffffffc000ffc3fff000003300003603fc0ff3ffc300fffffff003ffffff003fffc000003fff000003fff0000000
  | 1, 13 => 0xccccff33f03f6e3332ccab33ff00003ffcff8003ffcffc3fffcccce33320376fffffffbf333fff003c3cfff803c3cfff3c3fffff000000000ffffffffc003cccce3ff20376e3ff2ccabff3ffffe3fff037ffffffffff333000003fff000003fff0003c3c
  | 1, 14 => 0x1cccdfc89ffffffffffff0000ffffffc89fffff0003ffcffccffffffff6fffffffebfffffffffffffffffffffccabffff0f003c3ce3b803c3cf0f3fffff00fffffffc0fffffffc3ffffffffc000ffc0ffffffffffff00ff1fffffcbf03fff003cccc
  | 1, 15 => 0xfffffc03f03c0fc03f00c000000ff03ffffc3f03fffff3ffc3000003fc0003f03fc0003c000ffffff33f03f6000000000000fffffffffffff03ffcffffffff0f003f3ce3be03ffcfffff3f000003c3c000003c3c0003c3cffccfffff0376fffffffebfff
  | 2, 0 => 0xffffffffffc3f000000000000ffff03fffffff03ffffffc0030000fffff0000fffffff3fffcffffffffffffffffff0000000fffffc000ffc0fc000ffc3fff0f00fc0000040fc0000000000cccce33320376e3ff2ffbf33300ff03fff003f03ffffffc003
  | 2, 1 => 0xffff03fffffff00000fffc003000003fc0fc3f03fc0ff3f303ff00fc000ffc0fc000cc83fffccccfffff0376ff332ccabfff0000fffff003ffffff0003ffcff33fc000ffc9fc000ffd7fffccffe3fff037fe3332ccab333ffff03fff03ff03fff00fc000
  | 2, 2 => 0xcccce333203760000000000000f0ffc0030040fc3c30f0c3c1ccccfffff0376e3ff2ccabff300cc03fff003603fff0028000ffff03ffcffbfffffffffffffff00fffc0fffffffc0fffffffffff000000000fffffffc0000f0ff03fffffbf03ffffffffff
  | 2, 3 => 0xffffffffffffffc0000003ffcffff00000ffc000000fffc0030000fffff0000fc0000000000000000000000003fc0ff3ffc3cccce33320376fffffffff333ccccff33f0376ff33fccab33f0f0ffc3c30047fc3c3000c000ffff03fc0ffff03fc0fffffc3
  | 2, 4 => 0xfffffffff0376fffffffff333cccce3fff0376e3fffccab333f0f0fffffffbfffffffffffff000000000000003fff003c000ccccfc0000340fffffccabfffff00fc00003c0fc000ccc333ffffffc03f03c0fc03f000003c0000fffff0000fffc00003ffc
  | 2, 5 => 0x333300000fc891cccd3354cccf0f003c3ce3b803c3cffffc3f0000000000000fffff0000000f0f003c3ce3b803ffcfffffffccffe33320376e3fffccbf333ccccfffffff7ffffffffbffff0000fffffffff00000ffffffff00000000e38000000ffc3c3e
  | 2, 6 => 0xcccce33320376e3fffccbf333fff003c3ce3b803c3cf0f3c3effff03fc00036ffffffffffc30000fc000ffc0fc0000003fffccccfffff0376ffffffffffff0000fffffffff000000003ffcffffe3332037603fc0ff3f303000003fff003f03fff003c000
  | 2, 7 => 0xf0f003fffe3bf03c3cf0f3c3eccffe3fff037f0000000000000000fffc00000fffff0003ffcccffe3fff037fffffffffffffffff03c3ce3f803c3cf0f3c3effcce33320376fffffffeb3330000ffffffffffffff0003fff0000fffff0000000000003ffc
  | 2, 8 => 0xffff03c3cffff03c3cf0f3c3eff00000000000ffffffffc000cccce33320376ff332ffebffff0ff03fffe3bf03c3cf0f3c3e00001cccdfc891cccd3354ccc0000fc000ffc0fc000ffc3fffffff00000ffffffffffffc003ffff00000000000000fffc000
  | 2, 9 => 0x333300ccdfc8900ccd3354000000003ffc000003c3c0003c3c0000fffff0000fffff0003fc0ff00fc000fc00fc000ffc3fffffffff332fff6ffffffffffff000003fff003f03fff003c000ffffe33320376ffffffffffffffffe33320376e3ff2ffbf333
  | 2, 10 => 0xffffe33320376fffffccab333cccce33320376fffffccabfffffff03fffffff03fffffffc3ff0f003c3cffbf03c3cffffc3fffffff33f03f6e3332ccab333f0ff03c3ce3b803ffff0ffc3effffe333203f6e3332cceb333ffff03c3ce3b803c3cffffc3e
  | 2, 11 => 0xffcce33320376e3332ccab333000000000fc89000000000000ff0000000e38000000f0c3c3ecc00e00000340fc000ffc3fffff00e0000034000000000000000f003ffc003f03ffc003c000ff0000000ff80fc000ffc3fffffff00000037600000fffc003
  | 2, 12 => 0x3fff0000ffffffc00fffffff03fff0000fffff0000fffff0003ffcf0f003c3ce3b803ffff0ffc3efffffc000fffffc000fffffffff0000000ffc000000ffc0003ffffe33320376ff33fcceb333f0f003ffcffbf00000ffc3fff
  | 2, 13 => 0xffffe3ff20376fffffffffff3f0f003ffce3bf03ffcf0ffc3eccffe3332037fe3332ccbf333fffffc03f03c0fc00000c003cffff00000ffff00000ffc0003cccce33320376e3332ffff333f0ff03c3ce3bf03c3cf0ffc3e000003fc0fc3f03fc0ff3ffc3
  | 2, 14 => 0xccccfffff0376fffffccab3330000fc000fc00fc0000003ffc330000000fc80000003340000ffcce33320376000000000000000003ffffc3f03fc0ff3ffc3ffcce33320376ffff2ffff333fffffffffffff0000000000000000fffff003ffffff003fffc
  | 2, 15 => 0xff00fc000ffc000000ffc3fffcccce3ff20376fffffccabff3ffff03fff003f03fff003c000fffffffff0376fffffccabfffcc00e00000340fc000cc83333f0f003ffcffbf03c3cf0f3fff333300000fc89ffffffffffffffffffffffffffc000ffc0000
  | 3, 0 => 0xccffe333f0376e333fccab333000003fc0fc3f03fffff3ffc3ccccff3320376e3332ccab333fffffffff0000fffff0003ffc000003ffffc3f03fffff3ffc3ccfffffff037ffffffccbffff0000fffff0000ffffffffffff0000000000000fffff0003ffc
  | 3, 1 => 0xfffffc000ffc0fc000fffffff000003300fc3603fc0ff3ffc3fffffc00003c0fc03f00c003cf0f003fffe3b803ffff0f3c3eccccffff20376ffff2ccabfffffff03c3ce3b803ffcffffc3e0000fffff0000fffff003fffc0000fc0000000fffff0000000
  | 3, 2 => 0xff0000000ffc000000ffc3c3fccccfffff0376fc000cc83fffffff00000ffff00000fffffff0000fffff0000fffff0003fff333300000fc890000000000000000fc03f03c000000000003ccc00fffc00376fffc0ccabfffcccce33320376e3ff2ffbfff3
  | 3, 3 => 0xccccfffff0376fffffffbffffccccfffff0376e3332ccabfff0000fffffffff000000003fff000003fc0003f03fc0cc3f303fffffffc0ffff000000000000fffffc000ffc0ffffffffc000ffffff3320376fffffffffffff000fc000ff80fc000ffc3fff
  | 3, 4 => 0xfffffffff000000000000ffffe33320376e3332ffff333ffff03ffcffff03ffcfffffff0000fc0030000fc003000000000001cccdfc89000000000000ff00fffffffc0fc000ffc3fffffff000000000fffffff3c000ccccff3320376fffffccabfff
  | 3, 5 => 0xff00fc000ffc0fc000ff03fffff00fffffffff0000000000000f0ffc0031c47fc0030f0c001fffffffffffff03fff003c00000ff03fff003f00000000000000ff00000003f00000003c000ffffffffffffffffffffff333fffffffffffff000000003fff
  | 3, 6 => 0xff00fffffffc0000000000000fffffffffffff0000000c3fffff00fc000ffc0ffffffffffff0000000000000fc000ffc3fffff00e33000376fffc0ffff333ff00fc000ffc0fc000fffffffffff000000000ffffffffc0000000fffff0376000000003fff
  | 3, 7 => 0xf0f000000ff8003ffcfffffffffff000000000fffc0fffc000cccce33320376e3332ccab33333331cccdfc89000003354ccc00ff0003f00000003f0000000ff00fc000ffc0fc000ffc3fffffff00000fc89ffffffffc000ffffe3ff2ff7ffffffffffff3
  | 3, 8 => 0xf0f003c3cffff03c3cf0f3c3ff00000000ff8000000f0c3c3e000003fc0fc3f03fc0ff3ffffffff0000003c0ffffffffc000fffffffff0000000000000000fffffffffffff0000000c000000331cccdfc8900ccd0014cccffff03ffcffbf03ffcfffffff
  | 3, 9 => 0xff00fffffffc0fffff0003ffcfffffc0000000fffffffffffc000000000fc3f00000ff3ffc3ff0ffc003ffc0fc003ffc3ffffffffffffffc0000000000000ffff00000ffffffffffffffffcccce33320376ff332ccab33300ff03fff003f03fff0000000
  | 3, 10 => 0x3fc0fc3f000000003fc3fffffffff0000ffffffffc000cccce33320376e3332ccabfff000003fc0fc3f03fc0fffffc3000003c3c000003ffc0003c3cff00fc000ffc0fc000ffc3ffcfffffffff0376e3332ccab3330000000000000fc03f00c003c
  | 3, 11 => 0xfffffffffffff00000fffffff000000000000000000fffc003cccce33320376ff33fcceb33fcc00fc0000340e0000cc83333000003fff003f0000000000000000fffff000003fc00003fc0ffff00000ffff03ffffffc0030000fffffffff03fc0ff3ffff
  | 3, 12 => 0xfff0ffffcffffffffcfffffffcc00fc000ff40fc000ff83fff0000000000000ffffffffffffffff00000ffff00000fffc00000ff03fff003f03fff003c000ffff03ffcffbf03c3cf0f3c3e0f0ffc3c31c47fc00300003c10000fc3c31c47fc3c30f0c3c1
  | 3, 13 => 0xff00fc000ffc0fc000ffc3ffff0ff03c3fe3b803c3ff0f3c3eccccff3320376000000000000ff00fc000ffc0fc000ffc3fc3f00000000e38000000f0c3ffeffff03fff003fffffffffc00000ff00000000003fff003c000ffccff3320376ff332ffebfff
  | 3, 14 => 0xffffffc3f000000003fffcccce3ff2037fe3ff2ccbf333cccce3fff037fe3332ccab333ff00fc000ffc0fffffffc3fffff00ffffffffffc000ffc3fff0000fc000ffc0000000003fff0000000000000fffffff3fffff0f003c3ce3b803c3cf0f3c3e
  | 3, 15 => 0xff0003fc0fc3ffffc0fffffc30000fc0000000000000000000ffff000000000fc03f00c0000fffffffffffff00000fffc003ffff00000ffff000000000000ffff000000000ffffffffffff0000000000000ffffffffc000000000000ffff000000000003
  | 4, 0 => 0xfffffffffffffffffffffffc3fffffffffffffffffffffffff0000000000000fc0000000000ffff03fc0fc3f03fc0ff3ffc3fffffffc0ffffffffffffffffff00fffc0fffffc000ffc3fffff00fc00003c0fc00000c003cff00fffff0000fffffffc3ffc
  | 4, 1 => 0xffff03fc00000ffffffffffc0fffffffffffc0ffffffffffffffff00000fc00ffffffffffc30000fffc00000fffc00003ffcfffffffffffff03fc00003fc00000fc03f0000fc03f000003cff00000000000fffc0fffc000ffff00000000003fc0ff3c000
  | 4, 2 => 0xff00fc000ffc000000ff03fc3ffffffffffffffffffff3ffffff00fc000ffc0fffc0fffffffff00fffc0ffff03fc0ff3ffc3ff0000000fc00fc000ffc3fc30000000000000000000000000ff00fffffffffffffffffffffff00fffc0ffff000000000000
  | 4, 3 => 0xff00000000000000000000000fffffffffffff00000ff03fc3000003fc00000fffff0003fc0ffffffffffffffffc0ffffffffffffffffffff03fc0ff3c000ffff03fc0fc3f000000000000ff00000000000fffffffc0000ffffffffffffffffffffffffc
  | 4, 4 => 0xffffffffffffffffffffc3fffffff03fc0fc3fffffffffc000ffffffffffc3fffffffffffffff00fffc0ffc0fffc0ffc3fffff00fc0000000fc000ffc3ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffff92aabaa3eaaba0006d5544a806d55455c3ffccc00e11102752e1110cc83333ec00ed5546fd2ed554ddc3fffffff92aab902dffffffffd554ee00fd5546fd2fd554ddc3fffa0a06fffc4a806fffc55c3ffcfffffffffffff92aabaa3eaab
  | 0, 1 => 0xeeeefffff6ff692aab882aaabc40061110275261110cc83333f5006d554ffd26d554ffc3fffff00fd554ffd2fd554ffc3ffffffffffffffff92aabaa3eaabaaaafffff4a80fffff55c3ffcfffffffffffffffffffffffffe4006d5546fd26d554ddc3fff
  | 0, 2 => 0xaaaab403f0280b403f00c003c00000000000006d55455c1554cccce33322776e3332ccab333eeeefffff6ff6fffffddebfffffff92aab902dffffffffd55455554bfc0fd7f4bfc0ff3ffc3f0f027c3ce3b827c3cf0f3c3eee00fd5546fd2900008802aab
  | 0, 3 => 0xececefffe6ff6efffeddebffff5000000090006d554ffc1554fffffffffffff92aabaa3eaabf5f56fffcffff6fffcfffffff00006d5546fd2000000002aabaaaafffff4a8092aab0002aa8555500000b57f00000aa3c00355554bfc0fd7f02a80aa3ea83
  | 0, 4 => 0xff00fd554ffd2fd554ffc3fffaa00fd5544a80fd55455c3ffcffffffffffffffffffffffffff5006d554ffd26d554ffc3fffffff92aab902d92aabaa3c00055554bfc0fd7f4bfc0ff3ffc3555543b80b57f4bfc0ff3f7430aff92aab002d92aab003c000
  | 0, 5 => 0xfffffffffffff92aabaa3eaabf5f56fffcffff6fffcfffffff5f5f90003b57f90003aa3c003ffff92aab902dffffffffd554ff00fd554ffd2fd554ffc3ffff5006d554ffd26d554ffc3ffffffffffffffffffffffffffffe4e46fffc6ff66fffcddebfff
  | 0, 6 => 0x1bff92aab902d92aab223c000ee00900000000fd554ddc1554ffff92aab902dffffffffd554f5006d554ffd200000aa02aaba0a06fd7c4a806fd7c55c3ffcf5f56fffcffff6fffcffffffffffff3bbbb77ffffffffff777ff00900009000fd554ffc1554
  | 0, 7 => 0xff00fd554ffd290000aa02aabee00fd5546fd2fd554ddc3ffffffff3bbbb77ffffffffff77700000000000006d55455c1554f5006d554ffd26d554ffc3fff555543b80b57f43b80ee3f303fffffffffffff92aabaa3eaab00ff02aab002d02aab003c000
  | 0, 8 => 0x11ff02aab902d02aab223c00000ff02aab002d02aab003c000ff00fd554ffd2fd554ffc3fff55554bfc0fd7f4bfc0ff3ffc3aaaafffff4a80fffff55c3ffcff00fd554ffd2fd554ffc3fffaaaab403f02809002b0000028fffff3bbbb77ffffffffff777
  | 0, 9 => 0xeeee92aab0024fffffdde9554ff00fd554ffd2fd554ffc3fffaaaafffff4a80fffff55c3ffcaaaafffff4a80fffff55c3ffcee00fd5546fd2fd554ddc3fffaaaafffff4a80fffff55c3ffcfffffffffffff92aabaa3eaabffff92aab902dffffffffd554
  | 0, 10 => 0xfffffffffffff92aabaa3eaab55554bfc0fd7f4bfc0ff3ffc3f5ff6ffffffff6ffffffffffffffffffffffffdbfebff3ffebfffffffffdaadfffffffffffcaaaa92aab0000fffff55c1554f5f06fd7cfffa6fd7cfff3fffffffdbfebfd7fffffffffffd7
  | 0, 11 => 0xf5f56fffcffff6fffcffffffff5f527c3cf7ff27c3cfaffc3fff00900009000fd554ffc1554ff00fd554ffd2fd554ffc3fffe4c46f7746ff66f774ddebfffaaaafffff4a80fffff55c3ffcff00f1110b752fd554ffc3777aaaaf3bbb0200fffff55c3774
  | 0, 12 => 0x55554bfc0fd7f4bfc0ff3ffc3ff00fd554ffd2fd554ffc3ffff5006d554ffd26d554ffc3fffffff92aab902dffffffffd55400006d5546fd26d55455c3ffffffffffffffff92aabaa3eaabf5f502aa8902d6fffcfffd554fffffffffffff92aabaa3eaab
  | 0, 13 => 0xeeccff7766ff6ff776ddebfffee00fd5546fd2fd554ddc3ffffffffffffffffffffffffffffeeeefffff6ff6f3bbbccabbbbf5f527ebcf3bd6fffcffffd7ef5f56fffcdaad6fffcffffffc0a0a900030000900030000000ffff92aab902dffffffffd554
  | 0, 14 => 0xffccf3332b776ff776ffeb777aaaafffff4a8092aab0002aa8550049540fd5249540ff03fc3f0f06fffcebb86fffcf5f3ffeaaaafffff4a80fffff55c3ffcf5006d554ffd26d554ffc3ffffffff3bbbb77f92aabaa3e223aaaafffff4a80fffff55c3ffc
  | 0, 15 => 0xffffdbfebfd7fffffffffffd7555502a80902d4bfc0ff3d54055554bfc0fd7f4bfc0ff3ffc300ff02aab002d6ffff55fd554555526a9492ad4bfc0ff3d56855554bfc0fd7f4bfc0ff3ffc300000c4444880000000000888aaaafffff4a80fffff55c3ffc
  | 1, 0 => 0xfffffffffffffffffffffffff1b1b900039009900032214000ff55fffd4fffffffd4fffffff4400495406d5249540dd03fc3ffff92aab902dffffffffd554f4006d554efd26d554fdc3fffffff92aab902dffffffffd554f4f06fd7ceffa6fd7cfdf3fff
  | 1, 1 => 0xeeeefffff6ff6dbfebdd2bfeb00000000000006d55455c1554cccce33322776ef776ddeb777ffff92aab902dffffffffd554f5f56fffcffff02aa8aa3eaab00006d5546fd26d55455c3fff55aa4956bfd524956bff03fc3
  | 1, 2 => 0x55556d554daad00000aa3eaa8aaaafffff4a80fffff55c3ffc55554bfc0fd7f4bfc0ff3ffc3f1ff27ebff3bd27ebff2ffc3e00004bfc048004bfc05503fc0e4e427c3c67f627c3cd8ebc3ff5f56fffcffff27ebcfaffebf55554bfc0fd7f6ffd4fffffd7
  | 1, 3 => 0xfdcce3332b776ef776ffeb77700006d5546fd2000000002aabfffffffffffffffffffffffff55554bfc0fd7f4bfc0ff3ffc3ffff92aab902dffffffffd554ff00fd554ffd2fd554ffc3fff44444bfc06d764bfc0dd2bfc3aaaafffff4a80fffff55c3ffc
  | 1, 4 => 0xff55fffd4fffffffd4fffffffeeeef3bbb2776fffffddeb777fffffffffffffffffffffffffcefff3bbb277ff3bbbccbf333fdfde3bbab77fefffeffff777f5f56fffcffff6fffcffffffffffff3bbbb77ffffffffff777ffffb7ebff3bdb7ebffaffc3e
  | 1, 5 => 0xfffffffffffffffffffffffff00004bfc048004bfc05503fc0aaaa92aab2552fffff55c1557555500000b57f00000aa3c003fffffffffffff92aabaa3eaabfffffffffffffffffffffffffecccef7766ff6ef776ddebffffffff3bbbb77ff3bbbeebf333
  | 1, 6 => 0xff00fd554ffd2fd554ffc3fffe4e06fd7c6ff26fd7cdde3ffffffffffffffffffffffffffffeeeefffff6ff6fffffddebfffffaaf3bbbb752fffffffc3777ff00fd554ffd2fd554ffc3ffffffffffffffffdbfebff3ffebf1f127c3cf3b927c3cf2f7c3e
  | 1, 7 => 0xfffffffffffffffffffffffff00ff6ffff6fff02aab003eaabff00fd554ffd2fd554ffc3ffff5f56fffcffff6fffcfffffff00000000000006d55455c155455554bfc0fd7f4bfc0ff3ffc3fffff3bbbb77ffffffffff77700ff02aab002d02aab003c000
  | 1, 8 => 0xcecef33332776f3333ccab333ffffffffffffffffffffffffffffffffffffffffffffffffffffaafffffffd2fffffffc3fffccffe3bbb277fe3bbbccbf333ffaafffffffd2fffffffc3fffff00fd554ffd290000aa02aab1111000009009000002214000
  | 1, 9 => 0xfffffffffffffffffffffffffeeeefffff6ff6fffffddebfffffff92aab902d92aabaa3c000eeeedbfeb6d76fffffddebfd755554bfc0fd7f26a94aafea9755aa02aabb55202aabaa00003fffffffffffff92aabaa3eaabf0ff27ebfe3bd27ebff0ffc3e
  | 1, 10 => 0xe4e46fffc6ff627ebcd8ebebfff00fd554ffd2fd554ffc3ffffffffffffffff92aabaa3eaabf4f46fffceffe6fffcfdfbfff00ff6ffff6fff02aab003eaabffffffffffffffffffffffffffffffffffffffffffffffffffaa55fd5544aadfd55455ffffc
  | 1, 11 => 0xffffffffffffffffffffffffff50061110b7526d554ffc3777f5f563bb8b77f6fffcffff777ff00fd554ffd2fd554ffc3fffaaaafffff4a80fffff55c3ffcf5f56fffcffff6fffcfffffff555500000b57f6d554fffd55700ff02aab002d6ffff55fd554
  | 1, 12 => 0xeeccf733627f6f7336cceb33feeeef733f27f6f733fcceb33f00000c4444880000000000888ff00f1110b752f1110ee83333fffffffffffffffffffffffff44444330025764b740dd2b743aafffffff4aadfffff55ffffc00aa02aab000002aab0000000
  | 1, 13 => 0xcccce733627f6e3332ccab33bf5a06fffcffd26fffcffc3ffffffff3bbbb77ffffffffff777f5f027c3cf7fa27c3cfaf3c3fffff92aab902dffffffffd554ccccebff26f76ebff2ddabff3fffff3bbbb77ffffffffff777a0aa27ebf428027ebf50c3c3c
  | 1, 14 => 0xc44448806d55455c1ddcaaaafffff4a80fffff55c3ffcffeeffffffff6fffffffebfffffffffffffffffffffffffffff0f027c3ce3b827c3cf0f3c3effaafffffffd2fffffffc3ffffffffffffffffffffffffffff00ff0eeef48ad02aab003c888
  | 1, 15 => 0xaaaab403f0280b403f00c003c55ff4bfebfd7f4bfebff3ffc3005502a80002d02a80003c000eeeef733f27f69222b882a22bffffffffffffffffffffffffff5f567fbcf7ff6fffcfffff7faaaab7ebf4280b7ebf50c3c3cffeeffffffff6fffffffebfff
  | 2, 0 => 0xfffffffffffff92aabaa3eaab55ff02aabb57f02aabaa3c003fffffffffdaadfffffffffffcfffffffffffffffffffffffffff00fd554ffd2fd554ffc3fff0a00900000000900000000000dddde3bb2b77febff2ffbf77300ff02aab002d02aab003c000
  | 2, 1 => 0x555500000b57f00000aa3c00355554bfc0fd7f4bfc0ff3ffc3ff00fd554ffd2fd554ffc3fffeeeefffff6ff6fffffddebfffaaaafffff4a80fffff55c3ffcff11fd554ffdbfd554ffd7fffccffe3bbb277fe3bbbccbf33300ff02aab002d02aab003c000
  | 2, 2 => 0xeeeef3bbb277692aab882a2230a0a900030000d81430500140eeeefffff6ff6fbffbddabffb00ee02aab002402aab0028000fffffffffffffffffffffffffff55fffd4fffffffd4fffffffffff92aab902dffffffffd554f5ff6ffffffff6fffffffffff
  | 2, 3 => 0xfffffffffffffffffffffffff555500000b57f00000aa3c003aaaafffff4a80fffff55c3ffc0000000000000495405501540cccce33322776ef776ddeb777eeeef733f27f6f733fcceb33f0a0f90283000590283000c00055554bfc0fd7f4bfc0ff3ffc3
  | 2, 4 => 0xfffffffffffffffffffffffffcceee3bbb2776e3bbbccab333fffffffffffffffffffffffff0000000000000000000000000eeeefffff6ff6fffffddebfffee00f511427d2f5114ccc333faaaab403f0280b403f00c003caaaafffff4a80fffff55c3ffc
  | 2, 5 => 0x11110000090090c4443354444f0f027c3ce3b827c3cf0f3c3effff92aab902dffffffffd554f0f027c3ce3b86fd7cf5f3d7eccffe3bbb277fe3bbbccbf333fffffffffffffffffffffffff00006d5546fd2000000002aabf50025414f3906d554ffc3d7e
  | 2, 6 => 0xcccce33322776e3332ccab333fff0b7c3cf3b8b7c3cfaf3c3effffdbfebfd7fffffffffffd7aa00fd5546fd2fd55455c3fffeeeefffff6ff6fffffddebfff00006d5546fd2000000002aabfffff3bbbb77fdbfebff3f76300ff02aab002d02aab003c000
  | 2, 7 => 0xf0f027c3ce3b827c3cf0f3c3eccffe3bbb277f82aab883e223aaaafffff4a80fffff55c3ffcccffe3bbb277feffffddff777f0f027c3ce3b827c3cf0f3c3effeef3bbbb776fffffffeb777aaaafffff6fd2fffff55c3fff00006d5544a80000000002aa8
  | 2, 8 => 0xf5f527c3cf7ff27c3cfaffc3fffff92aab902dffffffffd554cccce33322776ef776ddeb777f0ff27ebfe3bd27ebff0ffc3e00000c44448800c4441140ccc00006d5546fd26d55455c3fffffff92aabb57fffffffffd557555500000902d00000aa3c000
  | 2, 9 => 0x1133008899009008892214000a0a06fffc4a8027ebc50c3ebcaaaafffff4a80fffff55c3ffcff00fd554ffd2fd554ffc3ffffffffffffffffffffffffffff0000000000000000000000000fffff3bbbb77ffffffffff777fffff3bbbb77ffbffbffbf773
  | 2, 10 => 0xfffff3bbbb77ffffffffff777cccce33322776ef776ddeb777f5ff27ebff7ff27ebffaffc3ff5f527c3cf7ff27c3cfaffc3feeeef733f27f6f333bccab33bf0ff27ebfe3bd27ebff0ffc3ecccce33322776e3332ccab333f5f527c3cf3bd27c3cfaffc3e
  | 2, 11 => 0xffccf3332b776f3332eeab3330000000000000000000000000ff00b5414f390b5414fac3c3ecc00e11102752ed554ddc3777ff00f1110b75290000aa0222300f502aa8002d02aa8003c000ff00fd554ffd2fd554ffc3fff555500000b57f00000aa3c003
  | 2, 12 => 0xffaafffffffd2fffffffc3fffaaaafffff4a80fffff55c3ffcf0f027c3ce3b827c3cf0f3c3eff55fd554fffffd554fffffff550000000b55200000aa00003eeeef333b2776f733fcceb337f5f56fffcffff6fffcfffffff
  | 2, 13 => 0xfffffbffbff7ffffffffffff7f0f527ebce3bd27ebcf0ffc3eccdde3332277fe3332ccbf333aaaab403f0280b403f00c003c555500000b57f00000aa3c003cccce33322776e3332ccab333f0f527c3ce3bd27c3cf0ffc3effffdbfebfd7fdbfebff3ffc3
  | 2, 14 => 0xeeeefffff6ff6fffffddebfffff00fd554ffd2fd554ffc3fff1100000009000000002200000ffccf3332b77692222aa2a22355554bfc0fd7f4bfc0ff3ffc3ffddf3bb2b77fffff6ffff777fffffffffffff92aabaa3eaabaafffffff4aadfffff55ffffc
  | 2, 15 => 0xff00fd554ffd2fd554ffc3fffeeeefbffb6f76fffffddebff7ffff92aab902d92aabaa3c000fffffffffffffffffffffffffee00f11102752fd554ddc3777f0f06fd7ceffa27c3cf0f3ebf11110000090096d55477d5554fffffffffffffffffffffffff
  | 3, 0 => 0xcceee333b2776e333bccab33355554bfc0fd7f4bfc0ff3ffc3eeccff7766ff6f3332ccabbbbfffffffffdaadfffffffffffc55ff4bfebfd7f4bfebff3ffc3eefffffff6ffffffffddfffffaaaafffff4a80fffff55c3ffc00000000000006d55455c1554
  | 3, 1 => 0xff55fd554fffffd554fffffff55554bfc0fd7f4bfc0ff3ffc3aaaab403f0280b403f00c003cf0fa27ebfe3b827ebff0f3c3eeeccffff66ff6ffff6ddebfffffffb7ebff3bdfffffffffd7eaaaafffff4a80fffff55c3ffcaaaafffff4a80fffff55c3ffc
  | 3, 2 => 0xf50025414f7d225414fac3c3feeeefffff6ff6fffffddebfff555500000b57f00000aa3c003aaaafffff4a80fffff55c3ffc11110000090090000022140000000240140280000000000028ee44fffd46ff6fffd4ddebfffcccce33322776eb772ddab773
  | 3, 3 => 0xfffffffffffffffffffffffffccccef7766ff6e3332ccabbbb00006d5546fd2000000002aab445543b80257f43b80cc3f303fffffffffffff92aabaa3eaabffffffffffffffffffffffffffffffffffffffffffffffffffff00fd554ffd2fd554ffc3fff
  | 3, 4 => 0x6d5546fd2000000002aabdddde3332b77fe3332eebf333f5f56fffcffff6fffcfffffff0a0a90003000090003000000000000c4444880000000000888ffaafffffffd2fffffffc3fffffff92aab902dffffffffd554eeeefffff6ff6fffffddebfff
  | 3, 5 => 0xff00fd554ffd2fd554ffc3ffffffffffffffff92aabaa3eaab0f0f900031447900030a0c001fffffffffffff92aabaa3eaab00ff02aab002d02aab003c000005500000002d00000003c000ffffffffffffffffffffffffffffffffffffff92aabaa3eaab
  | 3, 6 => 0xffaafffffffd292aabaa02aab00006d5546fd2000000002aabff00fd554ffd2fd554ffc3fff00000000000006d55455c1554ff55f3b90b77ffffd4ffff777ff00fd554ffd2fd554ffc3fffffff92aab902dffffffffd55400006d5546fd2000000002aab
  | 3, 7 => 0xf5f56fffcffff6fffcfffffffffff92aab902dffffffffd554eeeef3bbb2776f3bbbccab33311110c444d88900000221488800aa0002b00000002b0000000ff00fd554ffd2fd554ffc3fffffff92aab902dffffffffd554fffffbffbff7ffffffffffff7
  | 3, 8 => 0xf0f027c3ce7fa27c3cf0f3c3ff5006d554ffd225414fac3ebf55554bfc0fd7f4bfc0ff3ffc3ffff92aab902dffffffffd554fffffffffdaad92aabaa3eaa8fffffffffffff92aabaa3eaab00330cccd4889008890014888fffffffffffffffffffffffff
  | 3, 9 => 0xffaafffffffd2fffffffc3ffffffffffffdaadfffffffffffc555549540fd7f49540ff3ffc3ff0afd557ffd2fd557ffc3ffffffffffffffff92aabaa3eaab555500000b57f6d554fffd557eeccf33322776ff776ddeb77700ff02aab002d02aab003c000
  | 3, 10 => 0x495406d52000000002a83fffffffffdaadfffffffffffccccce33322776e3332ccab33355554bfc0fd7f4bfc0ff3ffc3a0a027ebc42806fffc55c3d7cff00fd554ffd2fd554ffc3fffffffffffffffff3bbbeebfbbb00000000000002401400c0014
  | 3, 11 => 0x55556d554ffff00000aa3eaab0000000000000000000000000cccce33322776e7336cceb337ee00fd5546fd2f1110cc83bbb0000000000000000000000000aaaafffff4a80dbfeb5503fe8555500000b57f00000aa3c00355556ffd4ffff4bfc0ff3ffeb
  | 3, 12 => 0xfff5ffffcffffffffcfffffffff00fd554ffd2fd554ffc3fff00000000000006d55455c1554555500000b57f00000aa3c00300ff02aab002d02aab003c000fffffffffffffb7ebffaffebf0a0ad81430c429000300002810000481400c424814005003c1
  | 3, 13 => 0xffaafffffffd2fffffffc3ffff0fa27c3fe3b827c3ff0f3c3eeeccff7766ff692222882aaabff00fd554ffd2fd554ffc3ffff0006d554eb906d554f5c3ffeffff92aab902dffffffffd55400ff02aab002d02aab003c000ffccff776fff6ff776ffebfff
  | 3, 14 => 0x6d5546fd2000000002aabccdde3bb2277fe3bb2ccbf333cccce33322776e3332ccab333ffaafffffffd2fffffffc3fffff00fd554ffd2fd554ffc3fff00006d5546fd2000000002aab00000000000006d55455c1554fafab7ebfe3b8b7ebff0f3c3e
  | 3, 15 => 0xff55dbfc0fd7ffffd4fffffd7aa00fd5544a80900000002aa8aaaa9002b0000b403f00c0014fffffffffffff92aabaa3eaab555500000b57f00000aa3c003ffff92aab902dffffffffd55400000000000006d55455c15540000000002552000000000003
  | 4, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffaa00900000000fd55455c1554ffffdbfebfd7fdbfebff3ffc3fffffffffffffffffffffffffff55fffd4fffffffd4fffffffaa00b40140280b401400c003cffaafffffda80fffffffc3ffc
  | 4, 1 => 0xffffdbfebd82dffffffffffd4fffffffffffffffffffffffffffffdbfebfd7fffffffffffd7aa00fffd44a80fffd455c3ffcfffffffffffffdbfebff3ffebaaaab403f0280b403f00c003cff5592a80902dfffd4fffd554ffff92aab902ddbfebff3d540
  | 4, 2 => 0xff00fd554ffd2d9540ff03febfffffffffffffffffffffffffff55fffd4fffffffd4fffffffff55fffd4ffffdbfc0ff3ffebff00d9540fd52fd554ffc3fd7aaaa92aab000092aab0000000fffffffffffffffffffffffffff55fffd4ffff92a80aa3eaab
  | 4, 3 => 0xff0090000900090000aa00000fffffffffffffdbfebff3ffebaaaadbfeb4800fffff55c3fd4ffffffffffffffffffffffffffffffffffffffdbfebff3ffebffffdbfebfd7f92aabaa3ea83ffaa92aab9000fffffffc1554fffffffffffffffffffffffff
  | 4, 4 => 0xfffffffffffffffffffffffffffffdbfebfd7fffffffffffd7fffffffffffffffffffffffffff00fffd4ffd2fffd4ffc3fffff00fd554da80fd554ffc3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 549 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 549 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 549 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 549 then wireAt i else 0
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
  | 5 => 27
  | 6 => 261
  | 7 => 1124
  | 8 => 616
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xee0ccf10d96afad7d6dcb998cb32b080c1851a93aff1f500a92931bd9fb4efc49143517989e5632287cf0f8084086b207ca17d407c82ec5277aff77871ff82de69d6648d64bb9cfc649d0c0e5d1da6885ccb1e525abd51344537c64442d770f01dd5501e114b140605f2af54
  | 6, 0 => 0x3a88cea03a40d77b3962e22f3948ccd738ab62ef383497a937ea9a4a37dbcef5313cc3762fe1b5352fbef0942ecf15342e14d65c2e0a7d7d2cdd95ef2caeb01e2c407c392c37b41b2c0b55da2b80620d2b3e41192a5466242a03d23f270d9af62554cb7b24a54c52249a4ae7232f8d6f21b7d722213c20d7212a0d391f76d1001e09e8df1d79523c1a36b28819bbb2ab1956e33216acae3814eae9231486977c14820ea5145d45ab14049f3211614ffe113f8d3a0e4c25290d1ef11c0c8ced220bd8fb4f0978a5fb08064d6806d1cecd0641cbc40613e5ed060ea40704b50ef9047958ca0465146c0425aabe041fcc3e041cb52401e21a6a0182c900003d2430
  | 6, 1 => 0x7df38ad07de191a77c2831897ba217f978d5c5c0782de7b676e082727619436b75e86c517081da66704da0b46f6aa4666e2185126de2c0186d4ec5e769899ae06974fba7676bc1a266fbb15d66f104736631ae7d66038cc465db0ee364ece87364e16ff064d6f55664cceaec6458e7ed6368470f62d8219e61190ac960828e035f0ad68e5ead49c75e9b6bd65d5b1f615cd8e8ee5af8f0ef574c314353b3154953967bb152b0446550488cc34e70448b4e4ad66e4e3ca28f4e1350be4d1cbf9a4b3cc79b491f64404905ba1b446204a8442f1a904340c8ab42a3cf6d4267b6d240b313ba406b17813ffbf5d03e2824f73ddbb5d13dc53ec43cac987d3b177dd9
  | 6, 2 => 0xc7ccbdedc7bd3dcdc54c52f0c50de317c4f72b7ec3d42b8fc1bdee8fc18e6182bf2e0c2ebe358edfbdf8c20abab43031bab405a2b798594bb5768b85b4b6faccb31923a2b2536edab1fd314bb1bbaaa7ade04cb2adbe89eead773bfea9d577b0a99c9a41a857f803a7cd0074a5f7a2afa4b94b69a49aba7ba4854a1ca46ee5c5a3e17beca31f2859a20e9071a0e411209f10b2649ec1de3e9ea932129bac10fa9b3cf556925b8a3891ee32b691acb47b912377298fe720308f99838f8f71a4c18ee5be638e427e658dce4c958a8531b28a08630e88f472968867baaa885ee98c88264f9e86b8f31f86076556853ecc4e853574b182d51f5d817bd17a800ff7b7
  | 6, 3 => 0xfa9a7e07f9906da7f7a48d35f77cc70ff743343df67cc4a2f4e8833df49d4bdcf3bbc866f2affc07f2937a4bf28e3943f12b4239f0295605f01c8a0aefbbfbd7ed84c24eed2e71aded27a758ecf4ddb2eccf2eb5eaef413feac75204e954f971e8dffbfae7d07b89e76c8903e7062f01e6a74f96e5b3c075e584b6cfe546c071e50c33afe49ef860e399db1ce3805f3fe3605efee3157cc8e2bd823fe1a06740e05d2cebdff8a220df19b2c6ddbf5109dd70539adb3c0922daa721abd9f58dd1d9ce0a43d34035b4d1ef4e40d1c5fc6fd170d388d140ffe6cfbf1bb5cf8ef8eccf65a71bce522e14cd6691eccca98045cc0c2b24caff03e6c9dac4e2c84dee38
  | 6, 4 => 0xff64e739fefe2cf3fd98077dfb2c467bfb19030d
  | 7, 0 => 0xd634f9d0d2401d80d1410b50cd142340c902a490c51f0e90c451f2e0beae6200bb16cc90b782d270b4e86960ae101ee0ac65b250a9bb57a0a44ae240a448bfe0a35e04f09f2c1820975d7d208ff05a507c0ec4507926c2e076ca8b5076b1da6075d156e073180ef072b8fbc070298d906d8467d06c5c6160693111506702c4b05f64e7405f4b6be05edd87405936841058821c30538722e052e909a04f27c6e04ea1047047e33be0469870f03b4ae7b039d8bc8038ed97903490a240313334202fa81fc02c735ee02af43b602a8b174029cf2ff0285c8da0218019b01d9bbc601adefc0019d61e40133703400fe0bba00e3454100bde8f6005a07ef002483ea
  | 7, 1 => 0x1b5a390f1acd78dd1aab48741aa030a61a82b8fc1a7a907b1a565cc81a1c587a1a05dbac19edad7f193f4ae41931313f190d62d618780cfb1874ded017d3ca0017c643f8179f56e0179a1aaa17219a4d16d5794f1666cf1b166030cc1615c02c15bc02f0157da31b15670eae153f75811536f5a0152fb4ee14e04d8314a271321467593813db80c4137d159a13525e14134bd76913070f6812f79db512e3be4f12df202d124b489e12344f221217d218120d0f3e11bef23911523d8b1101aadf1090d4931057d59a10215d4f0fe849b20f9d2ef00f9bb3750f944e600f84572c0f59536d0f303c450f1dfd2a0e0bb6c30e02eb100dfd8ba00da8d0900d69f8b3
  | 7, 2 => 0x2a6230c029ffda8d29d8b8d129c92c4f29a144a82993a3d42958074c2931c02928fb3b4428e7344628727a442854f259283e128928370b722829122c27dee5ed27daf619278b7ca527848d53277ca5ed27658a0526cf67d32699e792268b58172604191425c8bcd8259602d125771f2b24b64aa324a7126b249ed5922490f63623cbd7ca23bd7fd62303c0fb22e906b42273fc402271615e21d7fe3c21aab8b821811b9d2141864720ae55402095c482208cfc25205b4efb202c095d1fefd0381fc36eba1f60509a1eeae19e1e89ccb61e56fbc61e42d59d1d6063d91cdae5cf1caf01861c9de1971c9097a41c8d0fad1c669ad51c1b4f211b8667f21b6db82a
  | 7, 3 => 0x36e9b4de3652973f35d2ac5935bea0af3580e82b34b1ebf234b07cb834a4bb4b343c79b9340361eb33f0c978339b8194336456b53312508032607e9c325632be3233e70f31fa49f931b1172131a30c97319074243164e7e830fc9c9530cdbf4d30cc821c30be633530bb446530ba657c30b1fb2c3065364c30166e862fc5c9d62f3605002f30353c2eecde952ee99cf62ea2529b2e9d90152e8bd2fe2e51cea52e44bd4a2e36f3962e2d98992e2bb4162dd1e7c02dc2b55f2da938602d9ef2452d457aa52d3c4e342cdd6e902cccdd222cbc7aba2caedf972c9b14692c9aa6e82c76e7bc2c6000622c46766c2beec9102b92157d2b5f5dba2b46e2812acd8b62
  | 7, 4 => 0x49a2a269497468f2494dc8ea492b0b9e491384b747cdac8a471f10cd467018b64666328c4634331746168c2a453e4e04452fd3f84483c76c446204a84434ab2043f6006e43c02be14345d1d1429614b6424e80b1423b2a014238d4a8421ddd71411320814110923040b80b0740777f62406c7ca24019330d3ff50f153f8ec7693f61959f3f341a963f1c9a9c3f0ca2f23f0028873efb72bd3ed3e4373ea0d5ee3e0c274e3d4d10723cd077133cbc45483c9b1d693c7613233c5ebc873c58ab683b8dcaae3b41eb9b3b28c4d63ac8ab9f3a15bdcf3a1361173a12801f3969f3d63927368d3926d0fb39170b0e38ee06623878e26b37878bda37235dc336f77f61
  | 7, 5 => 0x58d2fcee5821f3d657d6bebd57b36da457896fd05756bf3657105f8756f8a74456b3e7e056b3893556832d6156650c995627727b55e1adfc55d15a3455440f9954ff0d6654f5641854c5c3a15498acb3549851f05463fdb554323c2253ba1c8253877f1853560f42529eb812526a42ea521ba0685215aaac51f84f4f515f63465127d968510786b550ffbcde50f773b75042e51550163bdf4fbbe0534f084cb34edfaee24ea8df604e50438c4d9b1f0e4d993b704d5c95d24d3320ad4d005ddb4cdeec904cd089404cbd1a7b4c8a0abe4c5c6bea4c350c634bf6ce9c4bda97b44bcddd2b4b38e61c4b273f664af7ca634aa191504a77870c4a1cc89e4a13e0fc
  | 7, 6 => 0x65a0717363e0daa36368653463522ea463223c7a630a18df62d1bbfe62ccf2c4628ff35b6279d81662369c91620cfb8261f528b461e62284616d90ec614187b86105ed17610452c8604c65d2603d677f6039df885fe2f2035fd6473d5fc444005f722f0b5ec9c80b5ec9502f5ec06aa95ea3fd745ea340ce5e81e0665e7a48b85e77ec1a5e60b8875e5638f35e0501665dfd2e695ddd122b5dd98a345dbf7c615d81b6995d448e255cb9cc0e5c8581a55c6f7e7f5c6f06355c2afb815c19f3645c163bfa5bf9ce315bd734665bb272975b72c7095ae670115ae63bb05a9eb6445a82492a5a5679105a3f1ea5596a12495954919f5913de895913636a58ff5b21
  | 7, 7 => 0x7415c86473c50db873a2ad45736e5d06731551ac72a411757263b16172226be571f9328571b5487e719afeef718fe5f4718e1014716ac3be714a9c6570abd6ca708c04e0705096567047e444703626aa6fe36aab6ea37a076e6463096e3969a16e356e346e295eb96de78ef06da50fba6d25bd346cd6c8606c79d2d16c543ca86c0ef7276bfb4b7e6bc734426bb3172d6b72a6146b2975c86ac05b686ab67ff26a9dabb86a09992e69d17f0b69944ca76989a0f668e6710468c920746889e07368631a7e681828b067ba188f679e9220679d2e7c678eeb5e6770f1946754fd586748e19f672b654a672a9d2f66991e53668ca777666906cc6602c52a65d2e2c2
  | 7, 8 => 0x829bc4ac8285c691826b03ba81b3e3d88192bbf98168d1ec8141899c8140228c813abf1b80b06233806998928031dae5801ee4e37fefb15a7fbbfeb07f34ac6f7f16c98d7f0d5c5f7f05c65f7eeebb767ea358697e36f1407e1f40d17deab6337d475ee27caee35a7ca5710b7c8e66227c64985d7c2831897bf5e21c7bae49da7b3c6fc47b2246947b205a2c7ac8128e7a9af9cf79802c0d792340e378a16cad78975718787729be7856e101785591a878276393776d562d77658d677713c9a176ec3a3b769aab2776981fb5768812b4768628ac7664c19b7662a497765476527603029975fda0f175a999bc7595d43f7567283f7498330c7468dbe8744c28c0
  | 7, 9 => 0x903084ac901c17b58fedabbe8f9cdb348f4736618f212ce38f1981a38f1371988f0fd9888e4e612b8e2235c08de4625f8d4c72af8d38fc838d32f1478d11843a8d0962348cf93e198cd964bb8cafb00e8befe1b18bee0bd78bd8affb8bd3b9018ba885288b4205528b41456d8b05909f8afb01f28ac96ee18abe55c88aba84428a6c67b38a4cadd08a206f6189a81592898c180c8959ec9e89260e2888eb1ddf889a5c2c877ae398872c744a86b339ff868ac88b867a8758864f6fe9864015d1862c79cf85caad4c8550838c84e61be5845e76be84518e928422344c83f37ebe83bdb7d783ae5f9e83a1def0839be445836a57f88303c5de82ee477482a18ab2
  | 7, 10 => 0x9e6d2d9b9e57715f9e3111949e0e98239db3b2ca9d693aad9d577f529d56dcac9d2c109c9d2030b59d1992669cb6c4159c60dd669c1426b59befbcf09bab27c59b92527f9b6fb6219b69b2ca9b680f909b0e5f319a9081629a3f8c8b99d39a8b999572f6998ff080998be1649989058799283a1e98f0df7498df513a98c5d5839831800497bb0c79979656a297457b0a9705bda696908a20966ae86f965f42d895fa8e4195d7360a9506cb2f94f1963094c5185d94b4569094640375943b823793da54a1928f3749926ace639267466c9254013c91cfc13591a1805b91a16909919a97cf91945fd9918cc9d090fe0fbe90e1406c90c20f4b90b7a4a590a7af9c
  | 7, 11 => 0xaed0c148ae322b3fae1f337fadf88a58adc0bf04adab6a14ada54cd5ad3c9579ac43cda6ac16f3faabc4f88bab4a57d0ab468195aafa63baaa8ab377aa7b3ef3aa66fef0aa5056b2aa1d5a1ca9de97f6a9c9db72a9873909a975b853a964a337a9430d46a93d9ef2a920185fa84c7657a830697da7df69cca7d1cecfa7699ab9a7474a8ea6f4aca9a6f0698da6c3aad8a637c91aa626a7f1a611727ba5df2d46a4cde5cda476667ba454e127a40bee79a3ff13cfa3c6529da39b9c04a323c780a3120dc9a30fcab5a30a8dd4a2d4b0bba2d128c4a2754b28a20951b7a147638ea0c97d86a0b572eaa045b5df9fd19a899f73db939f6954d89ee8402f9ecfa8da
  | 7, 12 => 0xbb1884c3baaa2b12baa2c51eba28122bb9e78f5eb9d0372db9c482a4b98de3f4b93b4552b9388b3db9042b79b9012b50b8c36772b89a4bd5b88be143b8734063b85cbcd7b849d5beb846c6edb7f81430b7b5fe2fb7b151b8b7abe818b777c4cfb754e947b69bac16b6223002b6149251b5cf45d4b58526fbb57b861fb55bb435b5582c3eb5179399b4acccbbb3e0c6e7b3d8a140b3a760c3b37d6ce8b363f10bb3142493b2e5cbcfb2df2d80b2b73e45b2ab3aa7b2203137b21132e4b20a6775b1e2c690b1cfdef2b151df95b11c225ab0b93c27b0a24d24b07f88d3b061e6a8b050b63ab03e1dc7b032b5edb01f7f16afc067caafa095e0af5fa4cfaef18a41
  | 7, 13 => 0xcc478247cbedf5bbcb82671bcb214f4fcb1e4658ca9d48a3ca4e20e1ca3efc4eca2c5e1dca265e9ac9e68fbfc952a32ec92ddc4bc90df1b9c86f33eac861f688c77d6521c76058dbc6ebced0c6e1bd74c6db6c58c6c1003bc6ac3bd8c68f7498c67ed741c639282cc5c6048cc5afee9bc57678aac56630fac506b13dc4c5cc32c3f6374ac26576dec25b691bc19d0f9bc18604b2c11c134cc10ff2eac0f31e4bc0b3447cc07bc80fc047c27ec03691f8c0116838bfbebc3bbf9eb5febf7ad17dbf5169aebf16cc31be70644dbdb112e4bdab94d2bd816734bd68541abd67066dbd51e54fbd343ab3bd0f724abcb9d0f1bc9c0c5fbb8b5491bb69eeebbb48c70c
  | 7, 14 => 0xd8b3a6c1d860e58bd8540ed5d7e9df34d7c9d0fdd7c0e84fd7b762f6d79fc674d74b9fccd7244ef1d723b091d6cf9d79d6be730cd682427ad58f0a27d56132d8d4fca1f7d4f9c91cd45cea96d4306fb2d42cda16d40fa247d40d082cd4035e0ad3c8e790d39c40ead3984e2ad345fb93d2f411f7d2b03036d2053240d202a09cd1ed45d9d1b7081dd1b12bfdd1a91410d168923cd14c61b5d108534dd0e5cc5ed0e5aa67d0dc7e4fd06fc62ccff30c36cfe4ce9dcfcce651cf8088dccec838b8cea4dce7ce85770ace26e2a9ce0f70d8cdf784aecdd59e19cdb98a2acd88a925cd7b9949cd3d5fe9cd24bdf9cd203388cc86b3eecc669e25cc63f5ddcc4a92ed
  | 7, 15 => 0xe4f43369e4d7559fe47c4251e43165f4e42b15fce42b11fce3f43fd6e3d1af63e3ae8bf7e37f4679e37b7936e36cade1e2e37376e2e238b9e293de15e24d3f82e2269ec9e2134819e18d4dece172a024e102f5a9e0f8803fe0c3e70de06c77bfdfcc4edcdf6f9a27dedfcd84de8eccb1de6f68a2de635fcdde2fb6f5de1a2cf5de0c226bde096a95ddf25f6fdd99ddf7dd69221ddd51a717dd191330dcc11cffdca588b8dc8abbcedc71d6f2dc536908dc3ecb7bdc2f9540dc1e7956dc185a64dbd56cfbdbb49797db8b9fa6db8828b0db640746db126aabdae8fa02dac79d07da2b0fa7da17b84ada0f70dcd98405e5d92e15f4d92c6563d8cf0c46d8c02ba6
  | 7, 16 => 0xf4e6690cf4cee2faf4cd8230f473714bf3f667d2f3e928d1f3e0c51df3288bb9f316d20ff25056e8f2426102f23ecf1cf174372bf116c312f0f52b22f0b3f493f0b138d6f08ed00df0806e1df05a6807f040f900efd50bf6ef5a62ccee94a760ee5ea42fee5c41c7ee4424d3ee0f2c2aeda63b9ded853575ed25b140ed0991efecf442cdec953893ec3446d8ebebf9b8ebea2dceeb935a2deb5b6847eb1ba777eb07a909eafbe6e4eab87239ea7269cbea5f4cd6e9d2a346e99f4477e95de944e8d49d57e8bdf12de8b96856e8a753b5e89db55be875cb50e7e545a2e7e1bd1ee776ca17e776c717e744fa7de70272e5e5d83bd8e5d309aae592816be56d3d5b
  | 7, 17 => 0xffdf9f6affa51c9eff3d0c90ff27f417fe9888c1fdb3b671fd942647fd41744efd1e2335fc1d4b35fc098cb2fb762a92fb70e3a1fb7065a6fb531aaefb48ea22fb44f4a7fb3c0fc5fa86c0f2f9fde3c6f9ceb346f9c1622cf9a9375ef988a1b1f905cab7f8c94348f7b57b24f7aedcd5f766e720f7610cd8f7215584f714f5daf6be1b59f656bd26f5ef30d3f4f61812
  | 8, 0 => 0x13741cbf13172ba712afea60127e0843121250461203cd3d12034bf411aa665d11984aaf1134d98b11337061100673930f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c5d09e50c0d30c80bfe0a830b907baf0b0c56a20abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c156509de22d10958a757091c8009089092cb07db97c8074f5184072f7f9a072b442106f8520306eb5efe069910f8068a022605dedabf05133d1404d9263804c06354048b09aa04782a16030b9f2e02b2e7c002364b0c021425eb0207384501dbcf08012c9525011ae94c00e490f200e34df100ddf2a3006724390028e6e6
  | 8, 1 => 0x2e5ad0f42da938602d4e2c012c6412602c07c3d52b7606152b57d14a2b1250252adb030f2a709c152a03bd0c29cf964b29c14690298a64c9294fefd2294880552946da27292cd5a028f77bf628d33cda2770017726e82b012629e4ba254a64ef252c39f925050bbd24adcced247c3e7f2406283b23d66c0123d4433c237cdf7523771c9922cbe4a521b11340216a7a5e209f6777207f55312073dbac20413c611f6c42e51f598dcd1e7a9e281e6e8b4f1e4a28f41e1e5e521dedaf2f1d12c60c1cf51ab41cb620801c4f9d401c21cf931c0e35fb1bfa5e071b5837d81aea0a4d1ab270b819056fde18d249fc1795e897165c07191472a59a14577e261398ef50
  | 8, 2 => 0x455186bb44cc331244bce07c44a1f9124424224d43007ac44273a13c4210a9cf41f729fd416b83fa412e2e3140fbaa51404f1c0b3ff68f7c3f96d4a93f4c73e93ef803273ed3e4373eb9d19d3eaffdf93e95daab3dd3d1193d6725923d4653de3d421e443cecc7523ceb48163bef7fd43b860e3b3b7a38d33a93fdb63a909cad3a3de66b39def1f939b588833918c5e237db8c59378e462f37839df3375cae6737480a6e3740a3f8367490733670394336650291357b370535758c3a351f28e73517af453415ef49340a2dc333fa8a6f32d3b4783271372f321af5983209bee431cd2cc2316461b0315b8c382efb36e42ee480802ecb0af82e8161812e5e8733
  | 8, 3 => 0x61aab76f61705634611f4c956105d48b60e2837260de9ed75fd157055faa0f485f42f66a5f0070025ec4e5225e9179445e76f40d5d9313835d85382e5d2251fb5c99a7b05c09abb45b75e7395b642e405a9e160e5a3189ca5843cc1457b36da45759a0dd5709eed656f6dacc56d70d6f55b0691a54faa4b654b27511547a381d53af9a6d52d9dbb352c743405288adbf5287781551e8ca485193eedc5169f3c25146eedb4ff6b4164fb656414f47666b4f402cf04f3dc68f4f23b3f54d1f0d0a4c3413564beff0934b8bd086498946894982a83a48729a874824f9f147aa8650479eb2bf47311ff74729fcca4719203d46a00c7e466ec9ef460f732745c4a49d
  | 8, 4 => 0x79e4cdcf79413ee2789c2ad67703944876f5200b769239d87680845375f5044775a3384475835276757c98e9757993917433b9e7742490e174202eff73f2d57473e2a59b739aba4d733f0d8f731551ac723112c2722f1a60722baf2571ed8a396ff842d26fe334a96fdeeb236efb5b9c6ecdba586e6463096def1a866ddf9bf86c6fb5386c3fb0cc6c21c35c6bdfc9916bd100ab6aad1ab56a08f33d6990f250696c7d4d689a8b93687be4eb686b79bd67c38335671340e6670c27f9668492776673a3f365c297b6650d018564fe0ced64e8453c64b2eb92642c250c641f140363e0daa36388f31c637cf86f62e4a824623d59bb61cbcfb861c4ca0961ba2ea6
  | 8, 5 => 0x92b76c1d924c0e44916cbbed90bff9e9904481bd8e53f6198d6196138cf9d90f8c39ef2c8c11d1b58bf9ac1f8af104c38addefd28abc432d8a1e349e896c6154891d8b7388f3d1a288d9bf08887d9a7e87eccaff87d44ae6878f7c00878bfb778754b390869920c38679d8ee867886b0863e8dca85a5fba68538221a85096e7584cb225e848e733984515c62842e0a238429fe238338b34d82912c5381825f168160916380f8674380bf2f2980761e00800163fe7fd0a08c7f3218677f19460a7e66cd0b7e439ce07e1a41d17d8efbe07cd1c3137c35fc257c29ac4f7b34b1e67b0410d47a915ed17a73dcc57a72d5957a5260d57a4a86af79eed83c79eac4a4
  | 8, 6 => 0xaf18598aaed3962eaec60e88ae42d19aada8e087acd12ef0ac905a35ac857047ac36fad4ac03c689abd6dc81abb3b26eaaab0016aa0ea173a9dcb0daa9aa8a22a9873909a8b166afa8adeb37a8a06769a8836763a87d0737a854886da7b45779a7a52599a787170ba7325707a729c84aa6c36e48a641cd3da637c91aa595d4a4a51d260fa4c972f6a4219285a3bc95ada2bcd0bba1f93924a1798e489f7083209f665d639ed6f20d9ea809f79e6b37349ddc40279d99e6009d4346a79c2db8489abbdf9e99f3538199e605dd99601a5b98a02c33988a940b9856c76d971576b396bfd52d96598bf095b644f095a5e4029575775e943c37c094228548936e5d7d
  | 8, 7 => 0xcfe6bf07cf56029bcf2bfc21cee4c0d7cde7a1accd8669b3cd75390eccf611f9ccc3229fccb1442eccaea0ebcb9ed109cb53f772cb0bf4d2caea6e3dcaada87dca6f605dc9723d2ac8f9ad78c8df9adec88e04d1c7d6cdfec7b2b977c6961c3bc665ab70c5d12534c5abd77cc5abd254c57e8c6bc57678aac4724e40c401c7bcc3c94e1ec33e8f23c28895cfc1c961a3c1a17268c1666d39bffa6377bf932072beaa9bedbe46a967be447e4cbe3cff8dbe28080dbd919daabd0b56b6bc493651bc2f8825bbe65413bb3c7291bb314856ba193071b94a71c2b917cd8fb8d96746b873dd03b5f3d32ab5295263b428e0a8b3415c51b21132e4afe6373aafb0dd90
  | 8, 8 => 0xedaebc5ded4cb68ced235708ec4d3744ec49cb77ec02065ceb9a0147eb693e5beb5d2db6e9ece1f0e9c11186e955a311e90c618ae8b74285e8083267e7b46f4be7ab016fe7919837e646e807e5b9d19ce59bb07ae4f1973be4c3df4fe43e99c8e3609535e2b31bb3e2699555e17f6a1ee11b01c6e079795be052c65fdffc3c88df80c0bcdf3041e7dd4e61d9dd2676c2dcae7700db2bf2bcdb22e5a3da3e4308d9ce1a0cd980a4dad965f631d96314cbd9572f2ed8a178c2d85ec19bd76b586dd74a8cf3d744e4e4d7202886d702bf77d6324223d5785759d56e1b5dd513ef94d45b9bcfd4029aa7d3261dd9d2cc32a8d18f0176d12c9509d0c5d5bfd0a04b2c
  | 8, 9 => 0xffdc5800ff4ee851ff42f187ff1600c5fe4a5a22fe02d276fdae81a5fd7c02acfcfd74c7fc481500fbd7cab9fb7f6cb6fa8ae9a3fa3b72c5fa0434e2f83aaf27f7e6f7f4f6b1a46cf4ea3e47f4e5aef1f4d53b27f4a87c20f42ebc7ef3af6996f2cdd8a2f29d48ebf2806609f16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf0cb414af02010b5efced22eefbf048eefa70086efa22a00ef83ac5cef463ff4
  | 9, 0 => 0xfbb07c3ff98822deddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa42271acd78dd15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x38041650c540028041650c5400314dc26041400321d431441400850c536041400261d431441400480c526041400261d43144140038041460c5400261d431441400361d4314414003149c36041400480c526041400261d4314414000009c604c4302361d4314414000000000040101480c536041400361d431441400261d431441400001c8304c4302850c526041400361d431441400750d83144140000084650c5302000000004010128041650c5400
  | 6, 0 => 0x1d4635013020009c360413000009c10509300001c830406302000d83144130000094460953020010865109302001c845514300001c4455143020001e2604130000000314c820000000048c82000000004884202001c830406302001c8464c130200098038413000001226041300000122604130000012620c13020000626041300000dc265143000000000040101000c8460c5300000c526041300001c8304d5302001c8304123020009446095300001c830485302001c845514302001944310d30000041650c53000000000040101
  | 6, 1 => 0x650c520200006260413000000000000001001c4464c130200000000000010000e2604130000108651093000010865109302000c5260413000001e620c13020000e26041300001c86050d302000d81505530200041650c5300000000004010100000304c42020001e620c1302001c4265143020011d620c130200000000000010001226041300000003100e2020000626041300001c845514302001086510930000016260413000001e26041300001cc45514300001c84551430200094460953000011c31484302001c83040e302
  | 6, 2 => 0x1086510930000012260413000009c104c93000000000000002001c83050d302001c46050d3020000036084202001c86350130200012260413000009c1048530000000604c420200012260413000000000040101001c8455143000001e2604130000000320412000000000000001000003148420200000048c420200012260413000009446095302001c86350130200000000000010000e620c13020000000000001001c8455143000000e26041300001c8304123020009446095300000c9620c1302001c83040630200000610c1202
  | 6, 3 => 0x1d4314843020011c254943020000000000002001d5620c1302001d526041300000d926041300001086510930200000210c520200000314c4202000d831441300000dc26041300001c463501302000d831441300000d526041300001d46350130200000000401010000e26041300000d4610d530200000404842020000000000001001c8635013020001e620c1302001c830406302000dd260413000009826441300000dc2651430000016620c130200185620c13020009c604c4300000c8650c5300001c8304123020009825441300
  | 6, 4 => 0x1c8304063020000000000001000981504130000016620c1302001086510930200000315012020009c10494300001c8455143000000000000001001c463501302000000000000100000000401010000000040101000d831441300001052604130000000324c820000115620c1302001c8455143020000031484202001d4314c43020000e260413000001e620c13020009831441300000000000000100012260413000001226041300000c526041300001d463501302001d431441300001d43144130000188624c13020011d26041300
  | 6, 5 => 0x1d431441300000980584130000000000000010009815041300001d4464c13020009815041300001c8304953020011c254943000011c2549430000000000000010010865109300000000000000100000000000030011c354d4300001c8635013020000061101202000d8314413000011463115300001d431441300001c5620c130200000058c82000000005884202000984544130000000150842020000e620c130200098058413000009831441300000162604130000041460c5300001d43144130000016620c13020009815041300
  | 6, 6 => 0x626041300001c4620c1302001c83040630200188464c1302001942604130000094460953000010865109300001c4635013020019442109300001c830406302000000004010100000460c52020019526041300000c52604130000016620c13020000000000001000000000000000109620c1302001c8455143000001e26041300000984644130000041460c530000000028c520200114621153000001e26041300000006510d200001c8635013020000000000001000c5620c1302000c5260413000000000000001001c830412302
  | 6, 7 => 0xd4610d5302001c463501302001d42604130000188654c13020009815041300000c83144130000000304842020000000000001000944609530200000038c8200000984504130000000038842020001e260413000001e620c13020000000000001000552604130000188430c130200000620c520200098038413000000032006200000c53604130000016260413000000e260413000000e620c13020011c354d4300000c52604130000006260413000009815041300001d46050d3020000e620c13020000031416202000c4650c5302
  | 6, 8 => 0x1c84551430200000320d520000016620c13020001626041300001d463501302
  | 7, 0 => 0x4806202000000000e10000000604c82020000032406202000006544120000000631152000000000000001000000000000000000068c1202000006050820200000000000000000025501202000000000000200000430c82000000061101202000004551420200000000401010000065101202000004140a20000000460c520000000604c820200000000000020000042109200000004540a20200000620c52020000006514200000000640e20000000000000000000015055202000006050420200000610c12020000003806200
  | 7, 1 => 0x621012020000001841200000000640620200000000000010000030406202000000480620000000354d42020000000000002000000480e2020000065041200000003240e202000000640a202000000000000200000651092000000040412202000000000a10000000038062020000036041200000000000000100000354d420000000000000010000036041200000006111520000000620c120200000260412000000000000001000001640e20000000000000020000002901202000000000000100000424122000000021085202
  | 7, 2 => 0x460d520000000455142000000000016100000006310920200000058412000000000000000000000580e2000000003841200000003040e202000000000000000000620c5200000000580e200000002500a2000000025494202000000581220000000314c42020000030484202000002600e200000003144120000000620c120200000000000010000005812200000000184120000000000c41020000000084102000001504120000000304122020000031501202000000388420200000304c92020000000000001
  | 7, 3 => 0x63105202000000000000200000450412000000001885200000003640a20200000650c52000000063109202000000000000100000620c1202000004210920200000069012020000000000001000000281620000000000000000000005905200000001045520000000000000020000045416202000002604120000000460d520200000028062020000021012200000000480620000000000000010000026041200000000000000100000360952020000003841200000004250120200000460c520200000620c12020000062115200
  | 7, 4 => 0x620c12020000000000000000000640a20000000620c520200000621152000000065109202000000000000200000000000000000000000000000000381220000000455142020000000000001000004540a20000000038852000000000000000000000640620200000620c120200000320d4200000003040a2020000061095202000002604120000000620c5200000000645420000000650c520000000354d42000000005901202000000380a20200000610d5202000000000000200000038122000000004806200000000580a200
  | 7, 5 => 0x4340e20200000048c920200000000000020000002901202000000000000000000000000010000036041200000004310d20000000624162000000004806202000002540620000000000000010000000000000000000000000000000620d5200000000004010100000068c120200000460d5200000002501620000000320c92020000000000000000000000000000000000000010000032406200000004551420200000620d520000000610d520200000635012020000041504202000004340620200000620c52020000003812200
  | 7, 6 => 0x354d4202000000001210000000000000000000001841200000000381220200000260062020000000000000000000000000000000000000010000026514202000002540e2000000000000001000000640a202000000000000000000000061020000060484200000001500e200000000000000200000000000010000031441200000003050d20200000210122020000005806202000002604120000000314c42000000000000001000003240e2000000061109202000004310d2000000006406202000006109520000000320c9202
  | 7, 7 => 0x4541620000000354062000000030406202000003200e200000002540a20200000058c1202000000384120000000614c1202000000640a20000000104122000000060416202000000180e202000000640e2000000000000002000000580e2020000063109200000000000a100000000000a100000000640a2000000010412200000000180e2000000030412202000000640e2000000000000002000000480620000000068c82000000000000000000000640e200000000000a10200000000000020000032006200
  | 7, 8 => 0x45514200000000000000000000068412000000021412200000003140a2020000026041200000000000e102000002651420000000605042000000032114200000002604120000000068412000000026041200000004609520000000460c52000000061109200000003540e200000000480a20200000620c120200000000000020000046095200000000000000000000460d5202000000640a200000006540e200000000000000000000610d52000000026041200000000640e20000000620c120200000000000010000002841200
  | 7, 9 => 0x650c52000000000000000000004310d202000002604120000000434122020000000000001000000000000200000355012020000063501202000004240a20200000215012020000063115202000000000000100000000c81000000000084102000000651420000000650c12020000000000002000000000000100000000000010000010509200000000000000100000000000000000042109202000002604120000000000c4102000003210120200000065142020000060504200000006041620200000314c42020000005901202
  | 7, 10 => 0x265142020000005812202000001641220000000620c120200000404062020000001812200000000000000100000650c5202000006110920200000048062000000006406202000000580a20200000604c42000000000000001000004551420000000460c52020000025412200000006510d20000000058412000000036041200000000010410000000000000010000015012200000000011410000000620c520000000604c4200000002604120000000048c92000000065109202000002541620200000000000000000000040101
  | 7, 11 => 0x640620200000028062000000003841200000000000e1000000041406200000000000000200000620d5200000006310920000000454062020000036095200000006210d20000000354d4200000000000610000000000000010000003812200000006111520200000254942000000000000001000003141620200000620c12020000063109200000000381220000000320122000000000000001000000000000200000104122000000025494200000000000000100000018412000000001812202000000180e20000000624c1202
  | 7, 12 => 0x640a20200000260412000000063501202000000580a2000000046095200000000380a20000000610d5200000004310d2020000000000001000004140e200000000640a200000001505520000000620c5202000004540e202000006050c2020000000000000000002604120000000059092020000000084102000004040620200000000000010000061109200000003140a2000000026514200000000280620000000620d5202000003541220000000000000010000031441200000003609520000000000000010000000000000
  | 7, 13 => 0x10000000000000000000651420200000620c12020000032084202000006041620200000028552000000000000000000003210920000000621152020000061095200000002640e20200000000000000000000000002000004040e20200000460d5200000004210920000000260412000000003841200000000380a20000000610d520000000000000010000061095200000000000000000000650c52000000000000001000003051520200000000000010000026041200000003040a20200000068412000000000000000
  | 7, 14 => 0x6540a200000000000000200000000000010000060508202000000000000200000320c920000000620d520000000000000010000000000000000002641220200000320c92020000036412202000006510920000000460c520000000320c9200000000000000000000415042000000015055202000004640e2000000000000001000000000000100000610c120200000000000020000060484200000000000000000000000000010000000000001000002500620000000620c120200000604c4202000004150420000000000c5102
  | 7, 15 => 0x620d52000000030406202000000381620000000064d4202000000001210000000260412000000032084200000006500e20000000650c5202000003200a202000000000000100000631152020000000000001000000380620200000620c12020000031416200000000580a20200000000000010000005806200000000000000100000621152000000046095202000000000a10200000000000010000000000001000004310d200000000580620000000210852020000000000002000000000000000000000000020000003894200
  | 7, 16 => 0x4540e200000004541220200000104852000000036095200000003040e20200000611012020000065101202000000585520000000604c8202000002651420000000620c5200000000000000100000028d52020000000000001000002140a2020000000000001000000640a200000006050420200000104122000000025494200000000480e20000000000000010000021085202000000580e2000000026012200000000640e20000000360062020000045406200000006210120200000058c12020000065501202
  | 7, 17 => 0x2000000640e200000002110120200000068412000000026041200000000640a20200000314c4200000000280620200000620c1202000004310d202000002604120000000000000020000040412202000000000000100000325012020000000000002000000000000200000460952000000006454200000000480a20000000404062020000000000001000000640e200000000651420000000620d520200000000161000000006454200000000281220000000460c5202000000000000200000414122000000010412200
  | 7, 18 => 0x640e20000000000000020000000000000000002540620200000604c420200000631092020000063115200000002544120000000058c8202000002549420200000104c920000000631152000000000000000000000000e100000003604120000000000000020000042109200000000000e102000000640e200000000390120200000620d5202000000000000000000620c1202000006109520000000650c120200000314c42000000026041200000004210920000000605042000000006406202000000640e200
  | 7, 19 => 0x604c4200000000480620200000320412000000000000002000002540e20200000610d52000000006901202000000000000000000068c1202000006510920000000314c82000000061109202000004240a20000000455142020000035416202000000004010100000000d410000000264412000000005885202000000280620200000000000020000065109200000000000000200000620c52020000036055202000000000000000000360952020000025012200000000000000000000320c9200000000000610000000620c1202
  | 7, 20 => 0x30412202000000580a200000002549420000000000000010000005806202000006111520000000354d420200000064d420200000104d52000000003812202000000640a2020000026041200000003040a2020000005812200000006109520200000620c120200000314062020000000000001000000280e20200000610d52020000005812200000002604120000000304952020000000000001000000001610000000460952020000003841200000004040a2020000016012200000006141620000000000000010000000000002
  | 7, 21 => 0x2640e2000000000000001000000000000200000464c1202000001640a2000000000000000000000000000100000320c92020000000000002000002100a200000000280620000000000000020000021085200000006110120200000314c120200000360952000000065101202000001600e200000000000000100000604c82020000042406202000004150420200000604842000000045412200000003140e20200000631092000000000000001000006050420200000650c5200000006111520000000000000010000000000001
  | 7, 22 => 0x610c120200000320c9200000000000000100000059012020000000000000000006211520000000620c12020000006406202000006109520000000620d5200000000000000100000650c520200000620c12020000062115200000002604120000000305092020000005909200000004041220200000620c1202000000380a20000000610d52000000005806202000000000000100000460d5202000000390920200000000000000000036441200000006501220000000354d420200000620c120200000000000000000043501202
  | 7, 23 => 0x1041220000000360952020000031441200000002541220200000320c920000000620c120200000000000020000000000000000002604120000000631092020000015055200000000380a2000000000000001000004150420000000058c12020000000000002000000000000000000460d52020000025494202000000000000100000650c52020000000000000000006041620200000150552000000000000002000003148420200000000000000000000000002000000580e202000004310d2000000001901202000000010d100
  | 7, 24 => 0x610d520200000038062000000025494200000000000000200000260412000000000000000000003040620200000464c120200000260412000000005884200000000580620000000038062000000000000002000001040e200000000000a10000000069012020000000000002000000000000100000210852000000002812202000003240a20200000000c410000000314412000000006406202000000640a20000000104122000000000000001000000000000200000314062000000002806202000000640e2000000021085200
  | 7, 25 => 0x63115202000001040a20000000000000020000000000000000002604120000000650c1202000000000000100000000000000000000000001000003040e202000000000000000000415042000000046095200000000580e200000000000000000000000000010000026514202000000284120000000314122020000042109202000003040a202000004144120000000018552000000002812200000006109520200000000000010000000000002000006110920200000314c42020000006406202000003140e200000000380a202
  | 7, 26 => 0x260412000000000000001000000645420000000028122000000000000002000000580e20000000620c12020000062416202000006510920200000320c9202000000000000000000460c5200000006050d202000000000000000000424122020000000000001000004609520200000620c120200000460c52000000000108100000004150420200000430c1202000000385520000000620c12020000000000000000000000000000000605042000000000012100000006111520000000068412000000026041200
  | 7, 27 => 0x3540620200000018852020000063115200000000580e2020000061115202000000651420200000000c810000000604162020000000084102000001504120000000604c420000000000000010000005884202000000000000100000360952020000042109200000000640e20000000654c120200000000000020000005812202000003641220000000104942000000002812200000003200620200000058c920200000314c4200000002140a20000000650c52000000000016100000000580620200000210852000000026041200
  | 7, 28 => 0x541020000000000001000003240a20000000038852020000004806200000002549420000000000000010000045514200000006510920000000455012020000005841200000000640e2000000031441200000000290d20200000620c520000000068c120200000320c1202000004551420000000611012020000010416200000000000000000000000000020000000000001000000000000100000058c1202000000580e200000000000000200000620c5200000001504120000000604162020000015055200000003200e202
  | 7, 29 => 0x631152020000062501202000006211520200000304122020000000000000000000580a20200000354d42000000025494202000000581220000000000000020000003812200000000180a20000000000000010000063416202000004544120000000360952000000061109200000000000000000000304d52020000063501202000003141220000000000000000000002812202000003048520200000048062000000062115202000002540a20000000631092000000000000000000001500a200000006050c202000003540e202
  | 7, 30 => 0x640a20000000631152020000015055202000003600a20000000610c12020000026041200000002640e20000000650c12020000062105202000000380a200000000581220000000620c120200000000000000000000000002000000000000000000048552000000003806202000003609520200000058852000000061115200000000000000000000000000000000042109202000000000000000000620c120200000354d42000000002841200000000381220000000650c520200000620c1202000000180a20200000314c4202
  | 7, 31 => 0x460d5200000006109520200000620d52020000000000001000000000610000000260412000000000006102000000000000000000000c81000000021085202000006510920000000651092020000000000001000000000000100000460d5200000000000000000000424062000000000000001000006050820200000000c8100000000000000100000028d52000000000000000000000640a2000000000000000000000000a10200000000000010000043114202000000000000100000000000000000030406202000000000a100
  | 7, 32 => 0x61020000005806200000000000000000000150412000000026055202000000390120200000000000000000063109202000006048420000000320122020000000000002000006210120200000000841020000005812202000003040620200000254162000000000000001000006211520000000611152020000060484200000000640a2020000015016200000004310d202000000390920000000320c920000000058c9200000000180e20200000320942000000040406202000000640a200000000590d2020000000000000
  | 7, 33 => 0x100000604c82020000000000001000000000000000000260412000000021085200000000000000100000000c81000000031441200000000580e200000000000000100000460c5202000000000000100000265142020000000000000000003541220200000058c820000000604c420200000000000020000021412202000002640e2000000005841200000003040e20200000058062020000065412200000001505520000000000000010000061115202000000000e10200000620d520200000150412000000026412200
  | 7, 34 => 0x6100000000000000200000064d42020000002841200000000280e20000000620c120200000265142000000000000000000000000000100000620c12020000006454200000000000000000000621152020000002812200000000480620200000000000000000002812200000006110920000000265142000000046441200000000000000100000460952020000003884200000000380620000000631152000000061109200000006350120200000620c1202000003541620000000260412000000062115202000006050c202
  | 7, 35 => 0x16100000000000000000000065142000000000000001
  | 8, 0 => 0x85100000000008410200000000551000000000101102000000000000200000000000010000000000000000000000a102000000001610000000000551000000000006100000000000e100000000000a100000000000000100000000d510000000000000020000000006100000000000610000000000c510200000000c810000000000d5100000000000000200000000951020000000012102000000000e100000000010410000000000121020000000000000000000000000000000000061000000000101102000000010c100
  | 8, 1 => 0x161020000000006100000000010c10200000000951000000000114100000000000000100000000c9102000000000a100000000000000100000000161020000000000002000000001210200000000000020000000000000000000000e1000000000000001000000000610000000000c8100000000000e10000000001091000000000085100000000001610000000000851020000000000002000000001210200000000d410200000000c110200000000c81000000000012100000000000e1000000000016100000000000e100
  | 8, 2 => 0x610000000000c9100000000000e1020000000115100000000000a1020000000054102000000011410200000000851000000000012100000000000a1000000000105102000000004110000000001011020000000000002000000000000100000000c41000000000016102000000008410000000000161000000000101102000000004110000000000d41000000000000001000000000000000000000c4100000000000a102000000000e10000000000000020000000000001000000011410000000000841000000000115100
  | 8, 3 => 0x610200000000061020000000000001000000009410000000000c810200000000c91000000000012100000000000000100000000d510000000000121000000000094100000000010c102000000000e10000000000000000000000000001000000008410000000000000010000000012100000000001210000000000d410200000000161000000000084100000000000a100000000001210000000000c91000000000095102000000001210200000000c11020000000006100000000000000200000000c91020000000000002
  | 8, 4 => 0x12100000000010c10000000000000000000000006102000000000a100000000000000200000000121000000000000000000000000000100000000d5102000000000000000000000c11020000000016102000000000a100000000000000000000000161000000000012100000000000e102000000001610000000000d5100000000010d1020000000101102000000000e10000000001081020000000000000000000000a102000000010910000000001091000000000105100000000001610200000000d4102000000000a100
  | 8, 5 => 0x100000000c91000000000000000000000000e10200000000161000000000000001000000010810000000001091020000000104100000000010510200000000c11020000000006102000000000e1000000000000001000000010410000000000c81020000000000000000000000e102000000008510200000000c81000000000000001000000004110000000001011020000000000002000000000a100000000000000200000001051000000000016100000000005510200000000000010000000006100000000000e100
  | 8, 6 => 0xe100000000000a102000000001210200000000061020000000095102000000000e10200000001011020000000000001000000000e100000000000000100000000c8100000000000a10200000000c4102000000000e1000000000085100000000000a10200000000951000000000055100000000000610000000000000000000000006100000000001210000000000c510000000000d5100000000001210200000000161020000000016102000000000610200000001141020000000041100000000005510000000000c5100
  | 8, 7 => 0x851020000000115102000000000e10000000000411000000000000000000000010d102000000008410200000000c410000000001041020000000012100000000010d10000000000941020000000055102000000000000000000000121020000000000002000000010c10000000000061020000000084102000000000610000000000c110200000000d5102000000000e102000000000e10000000000c910200000001141000000000000001000000010110200000000d410000000001081020000000041100000000000a100
  | 8, 8 => 0xc4102000000000e10000000001081000000000084100000000000e10000000000c5102000000000a1020000000114102000000000a10000000001051000000000000000000000000000100000000c91000000000041100000000000a1000000000006100000000000000000000001011020000000016102000000000000000000000411000000000041100000000005410000000000c1102000000000000000000001091020000000006102000000001610200000000c81020000000054100000000000e1020000000101102
  | 8, 9 => 0x10c10200000000841020000000016102000000010510000000000121020000000000002000000010d10000000000c1102000000009510000000000000000000000000001000000000610200000000061000000000104102000000010d100000000010910000000000c1102000000000e1020000000041100000000001210000000000c410200000000000000000000000001000000000000100000000121000000000000001000000000000000000000941000000000012100000000000a10200000000121000000000006102
  | 8, 10 => 0x5410000000001041000000000000000000000004110000000000161020000000006100000000000a102000000009410200000000d5100000000000e102000000000e1000000000012102000000000000000000000121000000000016100000000000000000000000841020000000055102000000000000000000000c1102000000001610000000000000020000000108100000000000e102000000000610000000000161020000000000001000000000a10000000000c510200000000c9102000000000e1000000000109100
  | 8, 11 => 0xa1020000000012102000000000a1000000000114100000000001610000000000c11020000000000000000000000a10200000000951020000000094100000000000e1020000000012100000000001610000000000c5100000000000000100000000c810000000000c5100000000000e100000000008510000000000161000000000000001000000000a1020000000115100000000000000200000000c810000000000d5102000000010910200000000411000000000006102000000005510000000000000020000000000001
  | 8, 12 => 0x11510000000000061000000000006102000000000e1020000000115100000000000610200000000c9100000000001210000000000000010000000000001000000000000200000000000010000000054102000000001610200000000c5102000000000000200000000411000000000095102000000001210200000000c41000000000012100000000000610200000000161020000000104102000000000a102000000005410200000000d41020000000000002000000000a100000000010d10200000000000010000000094102
  | 8, 13 => 0x1210200000000000000000000000002000000010910000000000000010000000006100000000001610200000000c1102000000000a100000000000e1020000000041100000000001210200000000c1102000000000e102000000004110000000000000000000000094100000000010d1020000000105102000000010110200000000161020000000016100000000000e10200000000121000000000000001000000001610000000000061000000000054100000000005410000000000000000000000084100
  | 8, 14 => 0x1000000000610200000000000020000000016100000000000e10000000000d510200000000000010000000000002000000000000000000000061000000000104100000000000a1000000000000000000000010c10000000000161020000000000001000000010810200000000061000000000000001000000010c10000000000551000000000054102000000010d1000000000000002000000000000100000000061000000000000001000000000a1000000000101102000000000a100000000000a100000000000a100
  | 8, 15 => 0x9510000000000c5102000000000a1000000000012102000000000610200000000951000000000016100000000000000000000000c810200000001011020000000000001000000010d10200000000c110200000001141000000000000001000000001610000000000d510200000000c8102000000000e1020000000085102000000001210200000000161000000000000002000000000000000000000121020000000000001000000005510200000000161000000000109102000000001610000000000c5100000000000e100
  | 8, 16 => 0xc110200000001081020000000000002000000000e10200000000061020000000041100000000000a10200000000061000000000000000000000000a10200000000c410200000000d4100000000000610200000000000000000000000002000000000610200000001151020000000105102000000000000100000000d410000000001011020000000000001000000001210200000000c510200000000411000000000016100000000009410000000000000020000000085102000000000000200000001141020000000000001
  | 8, 17 => 0x109102000000000e102000000000e10000000001051000000000012100000000000e100000000000610200000000000020000000054102000000010510000000000061000000000085100000000000a100000000009410200000001011020000000115100000000001210200000000061020000000006100000000000a1000000000084102000000001610000000000c1102000000000a10200000000411000000000012100000000000e10200000000c91020000000000002000000005410000000000121000000000016102
  | 8, 18 => 0x11510200000000061020000000012102000000001610000000000000020000000115102000000001610200000000000010000000012100000000000a100000000000e10000000001151020000000000000000000000a100000000000a10200000000c1102000000010d100000000000000200000000121000000000095100000000000e102000000000000000000000c410000000000c5100000000000000100000000121000000000000001000000010c10200000000c11020000000101102000000000e1000000000016102
  | 8, 19 => 0x1081000000000000002000000000a1020000000000001000000010410200000000d4100000000000a1020000000108100
  | 9, 0 => 0x20000000000002000000000000200000000000000000000000000000000000000200000000000000000000000002000000000000000000000000020000000000000000000000000200000000000000000000000000000000000000000000000000020000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000002000000000000000000000000020000000000002000000000000200000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 415 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 415 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1047 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1040 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1047 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))) (range_split (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))) (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 519 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 519 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282061495134786531863576885732573184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112661__k11_aux

theorem PEqualNP.Outside.V_meta_112661__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061495134786531863576885732573184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061495134786531863576885732573184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112661__k11_aux.upper, PEqualNP.Outside.V_meta_112661__k11_aux.lower⟩
