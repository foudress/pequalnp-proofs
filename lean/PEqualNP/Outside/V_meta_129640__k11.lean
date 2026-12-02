import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129640__k11_aux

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

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xcc00ff33cc00ff33cc00ff33cc00ff33cc00ff33cc00ff33cc00ff33cc00ff33
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xdf13df13df13df13df13df13df13df13df13df13df13df13df13df13df13df13
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xaaaa333300003333aaaa333300003333aaaa333300003333aaaa333300003333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5a5a5f5f00005f5f5a5a5f5f00005f5f5a5a5f5f00005f5f5a5a5f5f00005f5f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0333300003333f0f0333300003333f0f0333300003333f0f0333300003333
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xcc00df13cc00df13cc00df13cc00df13cc00df13cc00df13cc00df13cc00df13
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5a5a1313000013135a5a1313000013135a5a1313000013135a5a131300001313
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeaaff33cc00ff33eeaaff33cc00ff33eeaaff33cc00ff33eeaaff33cc00ff33
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcf0ff33cc00ff33fcf0ff33cc00ff33fcf0ff33cc00ff33fcf0ff33cc00ff33
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xde5adf13cc00df13de5adf13cc00df13de5adf13cc00df13de5adf13cc00df13
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_26
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (2, 10), (24, 8), (18, 26), (24, 26)]
def r1sG : List Nat := [2, 16, 2, 24, 18, 24]
def r2sG : List Nat := [0, 0, 10, 8, 26, 26]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19868820701184]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3aa15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30f34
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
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

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (5, 1), (2, 10), (3, 11), (5, 4), (6, 4), (6, 14), (7, 15), (13, 9), (13, 12), (13, 15)]
def r1sG : List Nat := [2, 3, 5, 2, 3, 5, 6, 6, 7, 13, 13, 13]
def r2sG : List Nat := [0, 1, 1, 10, 11, 4, 4, 14, 15, 9, 12, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe655be25
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0aaaaff00cccca0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4f36e001dbf24
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xde0b16f98998900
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (17, 49), (19, 51), (34, 32), (48, 32), (35, 33), (35, 51), (48, 49), (50, 51)]
def r1sG : List Nat := [2, 16, 3, 17, 17, 19, 34, 48, 35, 35, 48, 50]
def r2sG : List Nat := [0, 0, 1, 1, 49, 51, 32, 32, 33, 51, 49, 51]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5d3717e0
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000a000a000a000af0000000f0000c000c000c000ca000a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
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
  | 0, 0 => 0xfc033ccbab65300
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30a20f30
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

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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

namespace S_53
def pairsG : List (Nat × Nat) := [(16, 0), (5, 1), (17, 1), (5, 4), (20, 4), (17, 49), (20, 52), (48, 32), (37, 33), (37, 36), (48, 49), (48, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [16, 5, 17, 5, 20, 17, 20, 48, 37, 37, 48, 48, 53, 53]
def r2sG : List Nat := [0, 1, 1, 4, 4, 49, 52, 32, 33, 36, 49, 52, 49, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502638731264]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab6497e416e99c75
  | 4, 0 => 0xf66b4e06dd81e049d6b593facd200c19c3d1acae9f9ae12e9f1a1b899f0353f59c7b160e9736108a856b764a7a4bc2d077ec0a57701ec6ec6e3fb4f3600260f0531db19e50a540c04b506e3340f5afb83fdbe7602f79f196296782a022d1617b21607bb702503902
  | 5, 0 => 0xdd81e049c718bdfca9f456bea7355e989f0353f58ae29d8277ec0a576f7e33ba531db19e4b506e3343ca2f9142547b2634e74be6327f83aa218c661015d5e500
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c220022002200220000cc000000cf2003200000000800080008000833000000330000c000c0008000822002200000000
  | 0, 1 => 0x880000008800032003200320032cc00cc00cc000110011001100110c000c000c000f3003300000000cc008800cc00033000000000000
  | 0, 2 => 0xcc008000cc00833003300000033cc00c0000000033003300300030c000c000000002200220020002000000000cc00cf3002200330022
  | 0, 3 => 0xcc00cc0088008b300300033003000000000cc00033003300200020880080008800800003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x441988203
  | 4, 0, 0 => 0x55ce64b08e6451cc54398b14a88e64a0a664508e64508f2411cd14540ef4509c346a0e64120ec45098b4524e6441cc54
  | 4, 0, 1 => 0x110e64120e6411cdb4d08e6451d854508f94b1cc54508ec411cd8411d914
  | 5, 0, 0 => 0x9073228483995423cccaa11cc350284762284e39940a398a8d508e65028473200473453aa11ccaa11cc55508e68aa84732d55c11ccaa11ccf5
  | 6, 0, 0 => 0x508e64
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd6b32e0c2b300cc2bcf5cc2b300
  | 0, 1 => 0xc09337effd4cd13297f80ffd7c80
  | 0, 2 => 0xfffff8afe03fdacc0330a01fffff
  | 0, 3 => 0xfebbfff01d7f8accb837f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa9615260e7ff600003c60a901520
  | 0, 1 => 0x5083f7eff82ad9569ffe0f583c60
  | 0, 2 => 0xf183ffff983ff8a901520007fd66
  | 0, 3 => 0xff9be780003fe0508039f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 4, 5), (0xf0f0f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_26

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (5, 1), (17, 1), (5, 4), (6, 4), (20, 4), (17, 49), (19, 51), (20, 52), (22, 54), (34, 32), (48, 32), (35, 33), (37, 33), (35, 51), (37, 36), (38, 36), (38, 54), (48, 49), (48, 52), (53, 49), (50, 51), (50, 54), (55, 51), (53, 52), (55, 54)]
def r1sG : List Nat := [2, 16, 3, 5, 17, 5, 6, 20, 17, 19, 20, 22, 34, 48, 35, 37, 35, 37, 38, 38, 48, 48, 53, 50, 50, 55, 53, 55]
def r2sG : List Nat := [0, 0, 1, 1, 1, 4, 4, 4, 49, 51, 52, 54, 32, 32, 33, 33, 51, 36, 36, 54, 49, 52, 49, 51, 54, 51, 52, 54]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 49
  | 5 => 189
  | 6 => 143
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3ed616515dc60a9
  | 4, 0 => 0xf4d823aff39559ceef6d76bcd713fc8acd31967ccb486a0cca5922dbca192865bf062297ade168d0ace48b9da2da6d62a045a849985c11c492c7526c91b3ced090ceca9d8d6e6a0986f16df97afcbdd175c6a7757351af70717a3bb56f9e9b026bef192066580fe554840d75542d9ec24fa7f3444a973ae63e509f603cf89d0c34dee70c2ffb42072b8d72472a909514277fc25121f889511ffe4e4d1e463aae1dcfecd9167be01e10506cee0f23dfbb0b490121097593bf06dffa9e053c46bd02bdc9e1
  | 5, 0 => 0x3d126632383b0bbb3769284f356a32e5345eddf333dede7b32b171252ef92b732c599ef42b722a3e2b3208982b1de2ef294c3ae028adcffc282aaa7a282aa735280ec88127f494dc26cc887026c9cefd25e28101256a5c77255930202506b80624a0641a2461fc1123cb3ae623ac06d522b2576921c0504420b90b061ff852aa1fde1f051f0485c91d70f65c1cd30fa61c09ac3c18ffee9d1635af2f15bdd65d1483df77132f8929114f0cab111a234f10773ac50f60a4d10f31ae2c0e0c965f0ddbac030bc9deb80bc98e2a0bc321db0bafab130afb9ab90ab156110a97226c099a453908f96f7a0550240304a667a50469f50f01f9c4af015ba87a003bb25f
  | 5, 1 => 0x90cbd1548ff3803a8fc7d2fe8fa0efa88f9c44fc8f3c775b8e8a343a8e7f949e8d2711818c46f34380ff0f9e804c07928048eb9c7e7ad7027df987767de3d0bc7d8508f47c01311f7be6fd7a7a29bd64763acd9d74c9ca4273d2d7317256e8ae6f0791946d6cc14567de27096798c31965e97d196511c49063c09954622b6eff6136b2ed607bccb6603318a8601e2a466018e5035ee665c65b25076f58d0825858afd57c553afcab536e2c7d5339791d521838e851b693c4518c533e50c3f768508862064fbfd8f44f2fb34e4f21b61f4eae918e4dbb401e4be3df1649a574a345e172d8452ca5b142aa949c418c2a6840952ec24065cc1b3fa334e33e462438
  | 5, 2 => 0xff4e66f4fdc553cbfbc0e648f75bdc30f4e43a9bf3c163d6f2b34698f0bcef92f02efeeeeec746bdeb4da694ea623ca5e74c7950e6e89c7ce1f73b54e076c306d743b641d65be8b3d3f7ebbbd104ce51ce49784fcc1ea279c92a959fc8bf39a4c7c25c71c5cdbcc3c5babed7c1a046dbc136c48cc01aa587be053fadbbc0772cbb49fb73ba12ffb4b8578c61b6e4f15bb59fecddb5940d4cb490c5b2b43c02efb21f347baac7ec70a9b7d1e3a77e11efa73d78b3a5cc2e5fa5a9423ba52d3158a48373f4a440f2e8a2cd9a48a26e0e1aa045a8499d2c3ebe98bfa3c697aa88089713ce8c961debb894cf060b9474cd53945a99ae
  | 6, 0 => 0x5246f9234eae918e4e181c254dd5ab314dbffdd94ae1062c40ea8d6a40c6c33940952ec23f1df3553f020b743e5066413d69cb3e3c7becc63c61b9213c111c863c031f573974e070379e153f36a95e292d117dc02c7c9cd62a54025c2a28e49a29cd67c82823286126f831bc26930a922582915525685db0251c74f31fbc2dd31e286fb21bda94ab183709d6180b7bd416ea88c316bc180e15704800145f2cc213d1ffbe13c0a56113a671bc12c3ee3b12c3ea3912bc9db9128b312f111a234f10aca41e0ffabc5e0d1976be0aa9465e09b478de099a4539066ea6de05c2aad805381bf604e9a55003de457103b87178025175fd024a52df00d1709f0096414b
  | 6, 1 => 0xd071de20d04b2f33cd4c9b1cbe4f6e8cbe053fadbde63789bc5f6c20bc45387bbc436a2ebb2ae187b9c2216cacfc0ebfac3a71bea538f599a52812d9a26e0e1aa1722eea9f48cb16990c6155987754ad984bc6ab972f164d941ee1eb928aab7391225c208e3f9a288d8b89ce8d2711818d251d198a68fb878603f16f7e36a1b87d794bf17cb261947ca93c367c7dae347be4219c79ebcb4579d197a0792c266a78d1490b783eeb3e74c71c52742a57f472c2b7ec6fbbb0286f149ea96e98fec86cf22bba6c5436476b56a6106adaf0ae69e6349c69788b9168c866b260769a71602887c15f214d135f12804e5c4907235a3bd4ed59a155e657d137ce57adc6a0
  | 6, 2 => 0xfe4eff39fbafedf1f8c743faf891144beffbfaffeedb2de7ecf79b0dec090fb3eaa6bd03e9a5e9c5e540dfaddd9e58cad44682d9d42de288d32be2df
  | 7, 0 => 0xede69525ba2e0454a7f84cc59661eed3963660d18c2a344e67d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d61249c6e80893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00ff00ccff000000ff0000cc00cc00cc00ccfa000000000000a000a000a000a0ff00cc00ff00ccf000a000a000a0aa000000000000
  | 0, 1 => 0xff000000fff000a000f000a0aa000000aa0000ff00ff00000000f0000f00f0000fff00aa00aa00aaf000f000f000f0aa00aa00aa00aa
  | 0, 2 => 0xff00ff00000f000f000f000f0000ff00ff00ffaa00aa000000000f000f005f005fff000000000000aa00aa00a000a0ff00cc000000cc
  | 0, 3 => 0xff0000000000ffff00a000000000f000f000000000aa00a000a000a0fa00fa00000000f000f000ff00f0aa00aa00ff00aaff00ec00ff00ec
  | 0, 4 => 0xff00ee00ff00eeaa008800aa0088f000f0000f000fff00a000a000a0fa00fa00fa00faf000f0000000f0aa00aa000000aaf000f000a000a0
  | 0, 5 => 0xff003300000033cc00cc00ff00cc05000500ff00ffa500a500a500a5aa00a800aa00a8fa000000fa00000000330000003355005500550055
  | 0, 6 => 0xfc00cc00cc00ccff00ff0000000fff00fc00000000dd00cc00dd00ccff00f000ff00f0f0000000f00000aa00a000aa00a0ff000000a00000
  | 0, 7 => 0xff00f00000000000000000ff00aa00000000ff00fff000ff00f000ff0000f0000000f0ff00ff00ff00ccff00aa00ff00aaff00aa00000000
  | 0, 8 => 0xff00f000f000f000000000ff00ccff00ff00aa00aaff00cc00cc00cc00000000ff0000a000a000ff00ffff00ff000000ff00000f00ff00ff
  | 0, 9 => 0xff00ff00050005ff000000f00000fa00fa00f000f01300130013001355005000550050ee00cc00ee00cc00000000fa00faff00cc00000000
  | 0, 10 => 0xff000000ff00ff00005f0000005fff00ff00f000f0fa00aa000000000000ff00000000000000005f005f00005500000055f000f000f500f5
  | 0, 11 => 0xff00ff000000aaff00ff00ff0000f000f000ff00ff00000000f000f0ff00ff00a000a0000000000000fff0000000000000ec00ec00ec00ec
  | 0, 12 => 0xa000ff00a000ff0000330033003303003300030033ff00ff0000003355005500500050ff00a000ff00a0ff00cc00ee00cc00000000550055
  | 0, 13 => 0xff00f000ff0000fc00cc00fc00cc05000500050005fe00cc00fe00ccff00fa00000000ff00aa00ff000000003300ff00fff000f500f000f5
  | 0, 14 => 0xaa00aa00ff00fffa00fa00aa00aaff00ff00aa00000f0000000f00000000aa000000aaaa00ff00aa00ff50005000500050fa00f000fa00f0
  | 0, 15 => 0xff00fa00ff00faff00ff00fa00fa55005500000000550000005500000f000f00000000ff00ff00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x104066080803
  | 4, 0, 0 => 0x42440741220a874242440740418d8340c68299430484884121441740420b1540c14a13404484914202440f4180870d4182c2884042848040c2440740c042804
  | 4, 0, 1 => 0x4484ab404487084180950341220aa94044941644e484a640c9428840490488404491834441508f40418e9144014a0f43e242884047848840c7429c404480884
  | 4, 0, 2 => 0x4c048845e4848840c882a1404104884242542945e2442945e1848843078488412b8415424257084361418f4042441540c141ad418182ac4201848840c102834
  | 4, 0, 3 => 0x4bc4884
  | 5, 0, 0 => 0x18882881ea0831210595cb812146a8624dc488504484881ea30705103d43051058aa890a20a8f524242881ead83090a215a820c24428c0c25a08504484884ca089096421463364158a8c0c802945
  | 5, 0, 1 => 0x121440f86a1848532f55c061c144280044841640c2428884a301061245463364154286466c283582242a81eafc106122143090a2202bf0c2428850c242887ca1870510f5463c0a21daba04484885
  | 5, 0, 2 => 0x181a5082ca304ca103d43090a224a8290184a85042890910a0031b0a0d1d480c2442c70c74288504184888ca9c11212214602242542c50c8029450a20b0f7aa189010a2162061220aa860a20b435
  | 5, 0, 3 => 0xc24288a4a08909105143095c21ea8c12146d15181a80510b3c3090a2160890a847a8c053848850c265087aa1a69d0a214f06121442c10c882885181848898a30c06122146061c14a28c0c242cb5
  | 5, 0, 4 => 0x4484d910a18909b0214602ae244282242443d50c6c48510a0a409103d4312401442d7121444351824288aca184a00a5160820c2442b3641443d5821848510b541063a214354121442c112144535
  | 5, 0, 5 => 0xbc0890910b7c485103d43120aa0b2de1214415524242a81ea1ae851171460612d142a40c2428851818d0510a18d05110d460636141a86248c28350018e852296c485103d49090a22d2820c6c4885
  | 5, 0, 6 => 0xc4242887aa301065059460212a07a8c4e184a65881890950a0090910a503121c14428cc2184885180832306a184852981460654141abf0c242a85824848510a303056259431212214ab9242428d5
  | 5, 0, 7 => 0xc484ca10a3220612a141121220b28c04187085044918910a0830910555f890a207a82242442950c242882aae03090aa1711e121442820c2543d5c81848852a30c621221460272246a8c0c242e35
  | 5, 0, 8 => 0x901848852a30109114d431b121542820c244435180950910a3090910a543090a221a800424415488484881ea1848522f5460612232ac10c242a85180830956b5431d0aa146060a44b28c121488f5
  | 5, 0, 9 => 0x82084881eb04485103d6a9d0a207ac40c2443d50c1048510acc1121221464412207ade24242a8518184ae10a0890910554606d014428612b84435c80830910a30485119d43121223328212207bd5
  | 5, 0, 10 => 0x1826c081eb889090a2143301214428c0cc82b15b60830910a3030950a541571221ea8c0424415536242881ebac3090a21448510561a9212144435d44848510a0830911a543090a216a8c0c244665
  | 5, 0, 11 => 0x612214bd5180b10910a182a82cf5460550587a8c0c141ed5141848500b7a212122162822424428c0db048850c8c2837aa184d810f546230a0c7a8224244035
  | 6, 0, 0 => 0x18189090aa186090a207d361808309109986020c259086001890510594012121440f5181848551c58606e0242886aa301061221866f0c2428860c24e8510f5800c0db848851809c861221ad8c0c2428861818485118186330c242b16
  | 6, 0, 1 => 0x181848511b586069c2428860c242882cf58323121443d600303090a455d0c0418488618cc3090aa186020c2440f618242882c3d860646144166188c485103d863c121440f614189090a2186090a207f361818485e421803f0c242885
  | 6, 0, 2 => 0xc4848510f5800c881848851848485103d83090a21edc6189c1061221860a0c24288618cdc890a2199bf0c242886000830910f546330c74288618182882dd1aac50c24288600301061059400c042440f50c48485105180440c484885
  | 6, 0, 3 => 0xc242887b0d800636242885bc189090a21a28c0c242a8619103121221ba8c0c242886180830910519986121443d601043090a21463f0c2428860c8cd890a2180550c7428850c484d90a2186330c14416618cc485103d86570c242886
  | 6, 0, 4 => 0x303230a0d6a8c0c7428861824288063d86390c2428d6bc301061221800c0c26c0851818485503d86060a20b796f0303090a21805e2424288518184b20aa186061217b88618184851169aa8c0c242a86180830910f58606ec242886
  | 6, 0, 5 => 0x3030910a54606362428860c4848510598312462428860031c890a35400c0c1541650030485503d6286121443d6181848511ed86060a2141668a30485103daa8c0c2429160d7448510f583090a201bd6181848511e9a08c0c242886
  | 6, 0, 6 => 0xc484851055800004484884f8303090a2186020c2441661808323122186020c2442960c242881ef586061214453618195090a2180020c484885003030e0a21400612144155bc309090a218309641443d61825905103d8006121543d5
  | 6, 0, 7 => 0x1818485110d800290184885003011212216f0c0c242a860104485103d6b86121443d61818288285986090a20a0f61808312122186061214415618184851145a086121440f6181848550f599862424288600242881ef5400612144435
  | 6, 0, 8 => 0x6029018488600331090a21467d0c2428860c48485103d86020c2440360c484b20a2183093a1441468230485103d86620c242886bc1848510f5af0c121440f68a189090a21805b0c2428850c48485100d86090a207bd6
  | 7, 0, 0 => 0x1818485100d8606242428860030106122146061214416618191890a21800624242885bc303090a218606121443d6181848510518006121443d500303051059400c121440f51818485103d860612c82886aa303090a2186390c242886
  | 8, 0, 0 => 0xc0c242885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd5fd7ff02f92b8d5a45e400000e428028ffd7fd7e428028e400000
  | 0, 1 => 0xfd06de428ca8e400310ffff000e415c85ff3e33ce4e8ce8e43c33c
  | 0, 2 => 0xfdf921b1731700fdfffe43c0001b17fd7ff02000e43c028ffd7045
  | 0, 3 => 0xff0206dff2a000e4e8000e428028e4fc000e4e8ffae43cfbefffffff
  | 0, 4 => 0xfffffffe414314e4e8317ff2a028e4fcffce4e8068e43c02ce4e8028
  | 0, 5 => 0xff2a028b8d5fd71b03fffff2b02be43c33ce400f9000280281bc3cc3
  | 0, 6 => 0xfcd5a45ffff005ffff000bbd7ec7ffeaffae400c80e428338ff02000
  | 0, 7 => 0xffea0000000fbe0000fffe4fdced00e8068fffffd7ff3efbeff3e000
  | 0, 8 => 0xffeace80000fd7ffff33cffd7a450000f92e428fffffff06d0015fff
  | 0, 9 => 0xffff003ff02c80e4fcce803025921bc2cc2fcd5b550000ffcffd7000
  | 0, 10 => 0xff02fff00d5045ffffce8e43c00000fd0000000fd700c1041e4e8ceb
  | 0, 11 => 0xffff02cfffff92e4e8fff0000ce8ffff028000006de400000fcfda6d
  | 0, 12 => 0xe4fd06d00285ba032a13affff0281bc3cc0ff2afbaffd7b550000cc3
  | 0, 13 => 0xffeaf92fcd5ec51b03003fcd5fd5fffe000ff3ef920028fffe4e9ce9
  | 0, 14 => 0xe43cfffe4fc33cffff3101b02312003c02ce4fd37d00c0cc0e4e8ff8
  | 0, 15 => 0xfffeffeffffffc1bc30001b02c821b17000fffffbe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff90f00b890a00ff90f000000000ff90f00d280c002d10300
  | 0, 1 => 0x6f0ffd280c002d10300fffff00d28fc1fff9cf1cd2e0ce02d1c31c
  | 0, 2 => 0x6f0002d1f31f006f0ff2d1c3002d1f3ffff90f002d1c300ff90f00
  | 0, 3 => 0xff90fffff90f00d2e0c002d10300fffcf00d2e0ce02d1c31cff90f00
  | 0, 4 => 0xff9cf1c2d10300d2e0c1fff90f00fffcffcd2e0ce02d1c31cd2e0c00
  | 0, 5 => 0xfffffffb890a0000030ff00030032d10300ff90f00006f0ffd2e3ce3
  | 0, 6 => 0xfa90e00fffff1ffff0f00fa90e00fff0fe0d280c002d10300ff90f00
  | 0, 7 => 0xfff0f00000001c00000ffd2efcff00600e0fffff00ff9cf1cff9cf00
  | 0, 8 => 0xfff0fe00000000fffff1cff90f00000000000000fffffffff000f0ff
  | 0, 9 => 0xfffff03ff90f00fffcfe0476f5ffd2e0ce0bd90b0000000fcff90f00
  | 0, 10 => 0xff90fff006f0fffffffe0ff9cf00006f00000000ff00630e3d2e0ce3
  | 0, 11 => 0xfffff1cfffff00d2e0cff00000e0fffff0000000ffd280c00b890a00
  | 0, 12 => 0x6f0ff006f0ff056f1fffffffffd2e3ce0ff90f00ff90f0000000e3
  | 0, 13 => 0xfff0f00fa90e000003003ff90f00fffcf00ff9cf00006f0ffd2e3ce3
  | 0, 14 => 0x2d1c3fffffcf1cfffff002d10300000c01c2d7f3ffd2e0ce0fff0fe0
  | 0, 15 => 0xfffcffcffffffcd2e3c00d280c002d1f300fffff1c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 126 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 126 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 126 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 126 then wireAt i else 0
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
  | 4 => 13
  | 5 => 99
  | 6 => 116
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff39ec1fe900011dba0d9f129f48cb169119efed7b37637d74c9ca42521838e8438b990f3de775cf256a5c771cd30fa6165effcc
  | 5, 0 => 0x8a2414b5829a1c397cc9b6c5780cae7d7549d8af675f8167664ece7c65700bf564e16e1c61c7c2de5af4f1825934c1d25337137652e9da26522e8dbb519311dc4e58678e4d4db3334c92df214aa7bd6e4a7b291d454e24b13ff6164f3d7803043d5487063a5add3939884ae338d73c7237da5f3f3395009630d2d2b93087d0602fc3c6682e6991892c8252af2b66a2db2ac522a329b4d32327b801ee25dff1a225b22e8923bd7c70236d2b7b2352f7d6213c63e81fbc2dd31f33950c1d8c99f21d18d2041c4613f71a8f186317b9423b16ea88c310f1d9f410d7a64f0e1da1900d67cf620cb403ca0c8ccfdc0bf730850417ac3d01caece701956e55010323bb
  | 5, 1 => 0xfbafedf1fae95cdcf8d6a4f7f59f7d8af299d130f259d6bae7fffb0ae59b5ebbdc7e75c1d8a1bf30d44682d9cf22ce36cd4c9b1ccad0e089cabdc41ec50cfc40c3b365f6c2bf32c0bff72b5bba5e2504b7e60ccbb6f85bceb1051181ac44c238a9fff9b7a9e08f78a7f84cc5a5e2e6eba3cc52fd9f48cb169ed6030c9b55c7a88e3f9a288d8b89ce8c2a344e
  | 6, 0 => 0x663d22966553873964ee17b563a4733163069edd62457c065acf0d6c5996289b588575b057227ddb57181550566a035455bbd1f453083dc5511544f24f577b814d4db33347cf14f8479e5ac5477f15a4446534ef43b39c2b416dcc4a3d08c2323afeb71c39f23b44375c9255362910ed32abd2bd326207383135faf82f7892332d0dfcc72b02e9f02afc17e62aa7dd452aa13bac25dd97ca25cd91e92485f8792182bb76216887d11c4a31131b58d5fa1b3fc826177d485b16175111153da8bc14a6b234137684751249c6e81085cab810710c500fe011240f7a2c460e9757710e50dca60ca1288b0a5e13fe03f2196302faf5b50211824901e5f44700804d26
  | 6, 1 => 0xf7d9c7c4e4ecff9ee25e28a0e114841cd797c291d3806238cabdc41ec635aae5c5095a34c1d0a0cdc16b656abf413fccb9b49330b8d0b775b6e92f98b17c39cbab07f9e6aa84bb06a912d827a82ef62ba6a2efcea5e2e6eba5dffeaaa3e41fb8a3c9ec139adf2fac996aad23970843d39661eed39553c75a936795648f028b4c8dfb50e08a3fc4498a3b6098863cd90784d010b88289d7c081ac4a31811e803b8118f013802b286e7fb17ead7df95a5e7cd87af2744373fa73a32292732590316ec086196ddf7d246b454bb368111a2b
  | 7, 0 => 0xf150752ed8f9f269bf98b147a5e2e6eba3f876e644608fe22932dee32659db2811927a61
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4110100008062010010440201000000a101003404120100314c4201001440a20100400c5201003408520100244402010040085201003444020100048c82010021484201000080a20100000c8101003440a2010000000002000180e201000280e201002400e20100320022010000000001000180a20100324c82010000000000d410440301003200a201c0410c130100000c4100003200620100000c0102
  | 1 => 0xc010100000c1101000004010100000c4101000008110100000851010000084101000000210100000c910100000c51010000080101000000e1010000006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20821050840800c2040
  | 5, 0 => 0x38e39218f30618234c45018e24f18e18d30b289207186186
  | 5, 1 => 0x6585c911618f39010e54618928930640650e1863d34c4186
  | 5, 2 => 0x41c24f7867463101dc0021866d33c43da389251409190384
  | 5, 3 => 0x6713
  | 6, 0 => 0xa49a109d084681c1a685094690672324e4222503898607ce
  | 6, 1 => 0x18625cac686a18e39c84642026580e18685ca4e409386265
  | 6, 2 => 0x70942072524680685c81018984639fa8995c9669617061a5
  | 6, 3 => 0x41071c42472139c85070640686c261
  | 7, 0 => 0x9249249249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 189 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 189 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 143 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 143 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (2, 10), (3, 11), (24, 8), (25, 9), (17, 49), (18, 26), (19, 27), (19, 51), (24, 26), (25, 27), (25, 57), (34, 32), (48, 32), (35, 33), (34, 42), (35, 43), (35, 51), (56, 40), (48, 49), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [2, 16, 3, 17, 2, 3, 24, 25, 17, 18, 19, 19, 24, 25, 25, 34, 48, 35, 34, 35, 35, 56, 48, 50, 50, 56, 56]
def r2sG : List Nat := [0, 0, 1, 1, 10, 11, 8, 9, 49, 26, 27, 51, 26, 27, 57, 32, 32, 33, 42, 43, 51, 40, 49, 51, 58, 57, 58]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9b543f31120929a2
  | 5, 0 => 0xe4fac21bc55bddd05bafac8c
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0000f0f00000f0ff0f00000f0f0000f000f000f000f00a0a0a0a00000000303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x54c46884
  | 5, 0, 0 => 0x1d5d14354a76b05
  | 6, 0, 0 => 0x76ae5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000069b6b0cf471a81e8035fc2ff95881c3000d000066171ca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff9200b69b6b2ce1f1802f80fffa0fe01cb1dbc16d2480263c1cf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc20f095b6c10d58a476d625915038f7c
  | 5, 0 => 0xa1841c5a9cc8eb909113e5436ecbae430f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c010100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x44
  | 5, 0 => 0x8a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (5, 1), (17, 1), (2, 10), (3, 11), (5, 4), (6, 4), (20, 4), (6, 14), (7, 15), (24, 8), (13, 9), (25, 9), (13, 12), (28, 12), (13, 15), (17, 49), (18, 26), (19, 27), (19, 51), (20, 52), (22, 30), (22, 54), (23, 31), (24, 26), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (34, 32), (48, 32), (35, 33), (37, 33), (34, 42), (35, 43), (35, 51), (37, 36), (38, 36), (38, 46), (38, 54), (39, 47), (56, 40), (45, 41), (45, 44), (45, 47), (48, 49), (48, 52), (53, 49), (50, 51), (50, 54), (50, 58), (55, 51), (53, 52), (55, 54), (55, 63), (56, 57), (56, 58), (56, 60), (61, 57), (61, 60), (61, 63)]
def r1sG : List Nat := [2, 16, 3, 5, 17, 2, 3, 5, 6, 20, 6, 7, 24, 13, 25, 13, 28, 13, 17, 18, 19, 19, 20, 22, 22, 23, 24, 25, 25, 28, 28, 29, 34, 48, 35, 37, 34, 35, 35, 37, 38, 38, 38, 39, 56, 45, 45, 45, 48, 48, 53, 50, 50, 50, 55, 53, 55, 55, 56, 56, 56, 61, 61, 61]
def r2sG : List Nat := [0, 0, 1, 1, 1, 10, 11, 4, 4, 4, 14, 15, 8, 9, 9, 12, 12, 15, 49, 26, 27, 51, 52, 30, 54, 31, 26, 27, 57, 30, 60, 31, 32, 32, 33, 33, 42, 43, 51, 36, 36, 46, 54, 47, 40, 41, 44, 47, 49, 52, 49, 51, 54, 58, 51, 52, 54, 63, 57, 58, 60, 57, 60, 63]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 43
  | 6 => 394
  | 7 => 731
  | 8 => 252
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x713cc8c3550039331aa28984
  | 5, 0 => 0xeca3d5bddcfafcf7d7e63ba9c1017ad6b7bad9f3afa1b28aaf3e2d04a798be06a08a055b9f6eafe093340954913b6e138c2e818f8c2550a98a5c60e5809847747bac4f8d79600e2b77c0c6b56e8afe8c648874a564032628637fbb9e5fcf49385f02444e5aa78c0758c0908d4482e2534323203d3c14679227818dc7202c7bb3191dc30816507c2813fcbe71135820fc105dadcf0f6b82490990b0fe08c5708e07f3e1c005aad1f9059ddc6f
  | 6, 0 => 0x1c5113411bfdf2541bb9f6c01bac758c1b06eb1a1adac3591a8ad68619f58fc01958e8ff18879a6b1823fdfb17eb03f1162fb6b41603466915ec3cf415c6355d15425a96149dbce114362cda13f8326f137c1ddb13482b5e12fbee4d1215c2f71178e1c01161e45f0fb71aff0f256f9e0d5e83790d0a60820c432ff80c2365bd0be0e3310b9554b00b1419d90ab1918c0a532bb409d9ee1709c4760709a7e2cd0942b70108d7f62e072b8745072b246b06fa25b006d5175d06c31f250687c99b065c15ea04eb393304dc8ace04c0a7fe046e2d4d0440f33f03f1ee4303ecc48203c1d79e01525a5b014ae29b0136a12900d834e400a71413006244bc00598859
  | 6, 1 => 0x396aa3ac39452d34393a4abb38d5ce74383a77d13791a219376cffea36bcef6335b422c0351c8c793445ac78341d1c0b332e701333115ea932f9c3b432dec133327b201f3267de9932124cbd3190fe9831147e13305e8bbe2f3679eb2f1b61032f19cddd2e6c61032df2c94c2be45b072b5925ee2a9652ee2a69b03e2a4f350e29f473a129b67936298daf6228a86f83289078d3285f7a18283a6bc527d207f226c1d59325be06ea25b38adc249b79c922e5baf622ced8f7228d854b2265cf26221aca7b2200e2c721e97c04209b5dd3205d5b6f1fbb9e3b1f8ce8801f5cd3cb1f5aed031f32b6a61edeee741ed63e481e9156fe1cd4ee081cc9c8a81c6528f7
  | 6, 2 => 0x50ac6bf350a17daa5099632f506210e75061fe0e4ef0e4ea4dc98a5c4dc83d8e4db5e3764c73adc54ba8ecf14b9606c94b6882954a9eea754a8f67f84a8ed78e4a6ca5344a540a0349534563491e2c4d490ae1df48893a7a4836b02447aa6938473265e84707790446e5253646ce433746a72acb45f62df145c92714457a8313456d4dbb455a0514453591d24459c9ea43834bc34381e7d2434ed06c434551584318995042de58b4421260af41fed005417a81cf40d3a2cd406e3e153ffd5c943fbf8a8c3f4d07a43e26d9273dac369d3d9fe8d33d6089e83d45543c3c6c3f823bf02aee3bcfa0093a9b6ad83a34683139feb07539fb5db839c4ea223981e442
  | 6, 3 => 0x759b802c752b618374bc8e9b74297a2b7397e2387348f1ca72592698722375c471e57b5970fa02a470c7a0b8708793b16f5b08846f2dc9df6f1b37de6dbfd48f6bb95e6b6ba26c6a6b4087c06b3f9cd46a0153b268ea44c068b4beaf689d8daf672f738c672e7b7c67024a0e66427f57661467a1660157556543ddec653d59ad6493b3bf6357cdb3621440fd61c8aeb261464e055e177c725d013caf5ce704d55c6148365b49d8815ae0fa7059f30cd659df37c5590258e958cda01a5816730e5738c89656e19d0355ff9d9555f284045532c42f54f4c9c454761e8b5409510f52d4351352ce3353520a99a851e39d6251c266e051bee76f519e5f3b50d3973b
  | 6, 4 => 0x9eb63d339eb5ddb99c1a15d69bdd91c599428cac99179fc897a78488970ccba4962c2cd595b73f289504f7d594b1cd8f91440b27901815b38fd610858fb5af758fadd5768f96905d8f4176b68f1d742a8f04eded8ee932258e9116618e60c7e98defe0e48d8ff2cc8c73f4aa8c5cd5bb8be05f688bc8d12f8a5041d08a2e19598a2cb56889d009e7891e1227889f1ccb878e82d687755c36869988348636a10f854e1d1084d98572849fc7968353770f833ea0ba80df35c7803ec3267f65e2cf7f17c94c7dc69c9e7d910eeb7c349f4c7bc75a0f7ba061757b3832d67a41d41d79bc2c3f78e3bdaa7808bb4f77d6596377bf4ba9771b394f763157e976082f62
  | 6, 5 => 0xe9dc09d1e8e0fa4de831b7fce771bc43e74e6a98e6fc12ede6d12609e3eec1a1e321434ce26379f6e1d241a2dfed5a42dfc26d5edebbf901dc240b61d9d65c84d64e4e35d2dff55cd272f572d2548d2cd1c0e224cd2804ebcc61ec24cae954e0cab22979c7b9228ec62df103c59e9abbc52ff14bc5237affc3da9c35c2e5e368c28c984fc0fe258ec0235505bf666da2beb73b7dbdd81e3ebce75020bc39d56abbd72abdbae3eb25ba6ed4b9ba2d674eb9ef6ce3b9d2e626b791813db5d89775b3b8f06fb2c42d7bb0ef38c4b0b28d16b0a8cc00ae4cf411ac59af4cac1ef04fa8b3a965a88737c8a7998a53a56ca988a47de22ea24bd05aa19964b5a04ca7a0
  | 6, 6 => 0xffeb6d05ff10e480fd3b5006f7e9bb32f56999fcf3eb99b1f0db0287ee8074eeebe74499ea2ffbf7
  | 7, 0 => 0xd16ec7b0cf8593e0c2d1daa0c00178c0b1419d90af1588d0ae4e73e0a83948a0a7bfb9f0a668a080a3a77c00a200d4a0a1c88f4097f4255092816c208cb9ce108be319b08a3c86a0893c4d7086df8bb084617540835910107cb813407c6446507983db607793dee0750f592074e33b2074a9e19073b4383071ebcc60719ce8206d33f740694c235064fcace05ecc2ee05ab6a7705a82a2b0584bedf05411f1e053be41f0514ad1204fa6d9d04e3ea0204710008042a17210408974203f5a3180371beab035dd96e03274eb402f2e5b202213183021f2246021a30de01b419a6019ba0cd018c5de9015f401000bcc889009d282a009978f5001167ce0010041b
  | 7, 1 => 0x1b30be7f1af5031e1adb9ef91ad1552d1a76b50e1a23412a1a181d6d1a0397ba19f58fc019d6702619ae2724197635b719657ed51929eff61907eea1185ae1601840553e181b6ec817e0543f17d900ce17d58bc31783d36c1740cf131728990216f534c4163d204d1635ced61585bdc915613a26155737d015527e7c149a4ea1145005eb138bc72e1357233a133bd65512f5bc5712e6d71512dd98a11227f09d1194d57e11319c93108dfb001082e40b105c4fa7104494740fb5a8b10f47b66e0f4449ac0ef2837c0eeac9300ed4fd100ea7c1f50e79731a0e68f5ce0e5684bd0dc94ea20d8893c70d6a41550d5e83790d52fdb80d3c03aa0d2e0ffc0d1a2027
  | 7, 2 => 0x2d365a682ca409f32c0d41422c02a5fe2b75cd092b08aee72abf74ef2aafe6892a4f350e2a4abc0b2a1cd32229c9501129c7eff6289b6973286b8554282ec36b282e0aca27e1f9eb271201df2703085a26b85e4825fb5ca025db175725d1910e257d279f24f4abb424efa82f245dbecd2405f5cc23efb98523e95a4623a12dde238685eb2343ced9233bab092331768c22e5baf6222383cc21ea3496219c09a22186f6212129344020dc7ec920d83d99206d00e32059c65c2016bee31ff483da1fd4e8051fc35d531f11e3181ed593121eb906901eabde4b1e0885081e0807f01de8e6291d6c46091d0c61251d05f3ec1c9476741c8277381c6686f61bf31810
  | 7, 3 => 0x3ceaa2313c771e663c0771773bfbc27a3bd23dc43b4b9e023b27d3a13b22fa393af3c39b3ab865803aa0418d3a2919be3a1afdc039a8489438f9f1d038f9c63438f267cf38f0c3013899b8e1387d1ace387cf5323811290137e92e0f371fff3136e6415535a4da96359ae37e3569440b355a85df3537df6e35017f8434ea9d8534c3851934b3185b34824e4b34779434344513133409b91133b3dc6c33ae285833a9acd5339a8ea933102a5c32a1c46d322004c131e20a56316e3c87315e430b311656bb3102705630fab302302c87ea2fcef3112fa0d4092f4cd03b2f3679eb2ecf95bd2e7b65df2e73ac012e1f778a2e19b6e22d81375d2d7eac952d7454d3
  | 7, 4 => 0x4ea7c3e84e42b01a4e240b844cefaf374cc3be474c2e2dab4bafb81c4b0721694aee95694a993d914a1b18154a08d0f84a04c698495345634904ab3748c6f342489636af4887d501488041ea4872a6944853a48d483a13a94819470e47ef23c547a3798546f8474e46c1b2c846a5aa934696f8e6465ec4094623f110460067fd45c9271445b5059c453591d2451526ee44a7958744699b1c42fd434042a5c7fd427373de424092b3423d3c4e4224a1e641e6977c41be98b941953c0c41055e2c40fbfef940e06b1a40d7902040a741a8403aa2ec3fa229c93f96f1e83f4ff09c3ee60e733eba6e693e4848ff3e2a98cc3e26d9273e1c72803e066e433df6acf9
  | 7, 5 => 0x5e3814425e1161035dd47c0b5dd366985da62f275d97f1e35d37922c5d0c7e285c52cea15c1db9e85bd98c4f5aca5d735ab8a9c85a5f46385a56176959db1ce459d2e09259cb464e5997d10e5916f36a59166efa5874c9ef5830905d580aba2258039e4a57f295f257d412c65790cf0457378c3856f73cc15697767c56186cc3560a5f2a55eaa36555aa677b5539a68b5532c42f54f4c9c454b21510548cc5b5542a9fec53d8dd92538a35da535d66b75359b3fb52dfc42352bc8da35288c9f25271f78f52083abf51ccfdab5142489f5102dbdc50fcb6f250fc577850fc017750f4e59f5089060c508168075011dd494fec4b764fe884164f968dac4f094581
  | 7, 6 => 0x6e804f296e27620a6dd70a656d72199c6d2479296c195fe56ba2e3c56b7f1f5b6b1fb7016afb3f026ac5e7666aa680f36a9e81306a6c21046a6356dd6a5e2e496a13ecfc69fdfe6a69be6e3d697efa2a69548d24693685706930df5d689eda7668377a7467fcab5667cd1911678ce5c6672e7b7c672e598166ecd00a66dcb78966731261664606fd6625159d65ff6a2e65dc2b3565448fd76539ae4664e21f4364a6aa8e64a5af0763ccff8763b72ebb63965c28636680266335b283632c349262ef45bf62b9d8a962796e4d6245d47962387e78623567bb62266e7c61c7627360d6c1955fe54eea5fdd15045f83829a5f6459b65ef22cfa5ede3a695e656a0e
  | 7, 7 => 0x838cae8a8315c732828b485b82771924823c15fd81dbb5a88167be348086b7e67fda735e7fcb0c4b7f8b9f887f29300d7ec9c7b37e9e811e7e7ba7e07e71d2907e5eb0787debd82b7debcb257de5e2f37dc7732a7d6e9ad67d17b6c97c9f7e7c7bdfce387ba061757afcd7057a5716df7a451b0379f15f8f78f4340478ecff3a78cad2577862d68977f91bf477300fd3768b9554763327937623de9a7590c5d1752c5d277480d24774391d8f7438a398741f2269740c88497394462073449f4d72dc9b3e7224cbf9722375c471ebea7c71e57b5971541dde71347e7f7098f8c1708db2d56fa458616f7dd52e6f4a5a926f2dc9df6f0fbf896ed13d906e9fdaee
  | 7, 8 => 0x9e2dbe589e2d3ac79dfc23f69daa7bcd9d5eeb2d9d1c0c8f9c7675b69c6d66999c029e899bdd91c59b27740c9a43ff8699428cac99179fc8990e95b299016ebb98a20661985e3987984429e797b2375997a1e2c996ed6b4b967c8c2e957a19a99507779f9413414f92fb6e899296efa992646ea391ecb7d98f46575b8ed8dd848ecbd7548ec7b0ec8eb6e2ca8e7fa0178e6b60fe8e6a85208e5910f58e33487d8e29d7d78d2b33818c8b20b28c3afb688c13567c8bc200e88b8ad6f08b55b5f88b0074e58aac706d8a7a9a9d8931b3178869664f87b698fb8759260286eeafff86d62f96864773ab8574e55284f3169584366cf784075be383dbb22d839db7c2
  | 7, 9 => 0xbe22d424bcf80b4bbb82aa29bb386982bad83093ba606b29b9c476c0b9720104b9719e2ab9695cedb9409f6fb75215e4b7141b79b6fea666b6df6e11b4bbb986b3520c41b3162dc0b29c2d66b1ea3e9eb1514e89b1074598afbef88aaf8ad50eaf81c9c5af6a54ceaedbeef0ae40f7faadf95653adcd7a96adbb5be8ad40cc1bad0806d3acd6670dac11c4d5ab857edeaab59f25aa82d705a8255610a7352dc1a7153f15a6e4eccba4d35194a46a78e5a42ac53aa3b74bbea3a7b9afa39c9fa5a350c817a307e057a3045da6a293f09fa219d787a18ed7a9a0fdb8f1a0c6eeada0b1fca3a04acc1e9fd634209f75beff9edb5df39ed629319ec0ba8c9e8fb938
  | 7, 10 => 0xe75621b1e6d3c175e5d4d3dae5a0141de458c67ce2cbffe1e2a82170e1232a51e05ce993e00d90b2dfb96348df0fbfd0de8ede08dcdbb855dcc9e4eedc9dbdeadc8e32f7dc240b61dbace4cedb3dab48d9fde2d5d9084f52d82ac424d7781e3dd5fede1cd57f7a4cd55324bed51552b6d4ee2432d466f399d3eac63ed342f70ad2f50777d17225bbd0cfa936cff5abb6cf1b67c7cdf2ef4bcd7fbe86cd721b3acd4d64d9cd3bad64ccde85f8ccbf29a0cc4309eccb7d4e04cafc3a61c9fb10a3c932e57dc928a34fc8da031cc87a937dc7d0e849c722c4afc673f56fc47bb400c406c3f6c3c143e6c3a85e1ec22b236ac06f00ecbff50da0bfa4fd38bf653cc4
  | 7, 11 => 0xfffc5d35fdaefc54fb88fb78fb2abd33fb10699bfaea6e76facfb439faac740bfa9321d7f80fa0d3f6b5bc52f58fe05cf4a423e9f1fe0360f1de31ecf1a6f290efa703a7ef8bcdfbeee43796ebb11d6beb9304d6eb80d15beaed3c19eaa78c21ea533c63ea4bc40be8bab8e2
  | 8, 0 => 0x249d63ef23937e8522d42c9421f40ce01f28e87e1dbf2e791d0c61251c4478291c3bd1d81c1a73291b9b06e31b3be7891ae554351ad3e37a18b98c20186b8f5c180f157b179ba568178b099617802805172899021723715416ed244d15303b88147ef837147be17a1439cce4141f8fdd140ddc3213b478a2131d3b5412b53745126ac74e122bc8a911f546a611c9fc591147c85c10dfc44d108cbea20feca8e60f52f7e70e49fc2e0de1f81f0cda57470cd4669f0cc838990b5d6d290af1fed60ae68dfb0a5133e10a4a180909efeca509d69a71093db68007793dee075d3abb073b438306d33f7405a02dba02c7e1c601dd076b01737d8800f8abef00f26ece
  | 8, 1 => 0x55da7180559741d653fb90b353d9433553ad13b651bfab7250d632f750429db54fc5f4ae4f4e6d214f1c75a54e240b844d2885244cfebf194cd3f7294c50a0f34b550f714a258bc547c09368479295b94716cec64541e84844aae862443331984307780a42de074341a234a6412582f040fd5c89409f8ab43eca17bc3cf2ea2c3c8ae61d3c79d3023bcc4b8e3a4a87f93a2919be3a1aa6c239dbea50387f886f36fa74a836aa15773578c84e34bd92e333ac49493354954531c32ec330c2219f2faf50962f21b87a2ee5f83b2db401b12c9d909e2c8995d12b3aadc32ad2a9b42aa950482900b4f72781934226c74c06268e2ccc2566d73a25029ba324f1d90e
  | 8, 2 => 0x90c13cd3909436918ed4acb68e6a85208dbf9f568d8425078c27a7848a7a9a9d8a713de38875e2ba87a84624859d96c684013fe7836a9b7e8319913682fc96368128f3f38077f7197dc3c7c37b9abeb87b7c8fb07ac297f5764d3db57596bf2d759045d873e927a173a4843a70694de3700149d46fef2b266f1f7e7a6d7ee3416d7b8cdc6d16df326bf5ec266bee9c076afb3f026a75398c6a0e5a806999900367360e8c6722ad0067108e52655be55d64ede01564d6e24c644d15206438425e6430b85d63d8096f61b0ce8d608a602b603fd012603ddda46013f4556001d5a75e4e7aea5a910ab559bf3e13595bb8d4592b668a58bcfd2356b41d9755fdc57d
  | 8, 3 => 0xffb3f673fdf4a2a0f80fa0d3f77c0b91eeb98278ebe13684eb373cc0e7311744e6c3db03e68b8cd2e2182b15e1f09bdde183f5d5e17cf3aadd44ebefdae1e332d71460e3d65b2656d6363344d304bc80ca86cefdc9d81675c66c1ee5c6579413c3753fb4c3101f35bfb0bb14bfa4fd38bd4946fdb9653685b8db3bf4b467ab42b4659c05b401a675af8e44b8af7aafbbad7136f2ad70b361acd99b96a8fc3611a7d65a1ba6ea9da8a4c92733a3ac4ce7a039bc459deb9d439dd97e959cee05e09bce994c9b0132a198a6ec6897e410729790a9e095f2f054958aec459492ddb29353153f92e1305c91ffdd07917f8e97
  | 9, 0 => 0xee12c54dc09075edbc1d1430ba47a138b749d50ab03b1c5f9437159c8ff96af68f8b65ae5d017f514e31041e46d957713ef2c9303e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccca5a5a0a0ffffa0a0fafa000000000000a0a0a0a0a0a0a0a0ffffccccffffccccf0f0000000000000cc00cc00cc00cc00aaaaa0a0a0a0a0a0
  | 0, 1 => 0xffff0000fffffffff0f000000000f0f00f0ff0f00f0faaaaaaaaaaaaaaaaf0f0f0f0fffff0f05555555500005555ffff0000ffff0000ff00ff00ff00ff00
  | 0, 2 => 0xf0f0a0a0f0f0a0a0aaaa5555aaaa5555f0f0a0a0a0a0a0a0aaaa000000000000fafafafa000000003333333333333333f0f0f0f00000f0f055555555ffff5555
  | 0, 3 => 0xffffffff05050505ffffffffffff333300003333f0f0f0f0f0f0f0f0ccccffffccccfffffafaffff0000ffffaaaaaaaaffffaaaaffffffff00000000
  | 0, 4 => 0xffff00000000ffff5555555555555555f0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaaa0a0a0a0f0f0f0f000000000555555555f5f5f5faaaaafafaaaaafaf
  | 0, 5 => 0xaaaaaaaa0000aaaafafafafa0000fafaf0f0f0f00f0f0f0fffff0000000033330000ffffffff0000f0f0f0f0fffffcfcaaaaaaaaffffeeeea5a5a0a0a5a5a0a0
  | 0, 6 => 0x5555555505050000ffff0000ffff0000000000000000ffffffffccccfafafafafafafafaa0a0a0a0ffffa0a0a5a5a5a5a5a5a5a5ffffffff00005555
  | 0, 7 => 0xff11ff11ff11ff110f0f0f0fffff0f0f00000000ffff0000ffffffff0000ffffffffeeeeffffeeeeffffaaaa00000000aaaa0000aaaa0000ff00ff33ff00ff33
  | 0, 8 => 0xaaaaffffaaaaffff00000000f0f0f0f0ffffffffa0a0aaaaff00ff00ff33ff3300000000fffff0f0ffffffff00000f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaa
  | 0, 9 => 0xfffff0f0fffff0f0ffff0000f0f00000f0f0ffffa0a000000000ffffa0a0a0a0a0a0ffffaaaaaaaaaaaa5555505055555050ffffa0a0ffffa0a0
  | 0, 10 => 0xf0f0f5f5f0f0f5f50000555500005555ffffffff0000aaaa0000fcfc0000fcfc0000f0f0fffff0f0ffffffff05050505fafafafaaaaaaaaaaaaaa8a8aaaaa8a8
  | 0, 11 => 0xf0f00000f0f0000000000f0f00000f0f00000000ffffaaaa0f0f5f5f0f0f5f5f0000ffffffffffffffffcccc000000000f0f0f0f00000f0fffffaaaaffffaaaa
  | 0, 12 => 0xeeeeeeeeececececff03ff03ff03ff03aaaaa0a0aaaaa0a0fffff0f0ffff000000000000ffffcccc0000ffff00000000fafaf0f000000000f0f0f0f0f0f0a0a0
  | 0, 13 => 0x5f5f00005f5fa0a0ffffa0a0fffffffff0f0fffff0f0f0f0f0f0ffffffff00000000fcfcfcfcffffaaaaffffa0a00000333300003333fefefefefefefefe
  | 0, 14 => 0xaaaaaaaa00002222ffffffffffff0000ffffaaaa0000aaaa5555555555555050ffffeeeeffffccccff00ff00ff03ff03fffff0f0f0f0f0f0fffffafafffffafa
  | 0, 15 => 0xfffffafa00000000ffffcccc0000ccccff11ff33ff11ff33ffff0000ffffaaaa0000000000003333ffffffff000003030f0f00000f0f0000ffffffff00003333
  | 1, 0 => 0xffffeeee05050505050505050f0f0a0a0f0f0a0affffffff0000eeeeeeeeeeeeeeeeeeeeffffffffa0a0a0a0ccccccccffffccccfffffffffcfcfcfc
  | 1, 1 => 0xff00ff33ff33ff33ff00ff00ff00ff33fffffffffffff0f0fffffffff0f0f0f0aaaa8888aaaa8888ffffffff0000f0f000000000ffffa0a0ffffffffffffcccc
  | 1, 2 => 0xaaaaaaaaababababffff5050ffff50505555000055550000aaaaaaaaafafafafff00ff11ff00ff11ff11ff11ff33ff33ffff0000a0a00000ffff555500005555
  | 1, 3 => 0xffffffffcccccccc0000ccccffffcccc00000000fafafafafffffcfcfffffcfcffffffff00005f5f00000000fefefefe0000aaaa0000aaaa0f0f0e0e0f0f0e0e
  | 1, 4 => 0xaaaaaaaaffffffff00000000aaaaaaaaffffececffffececffffffff0000fafafafafffffafafffffefefefecccccccc0000ffff0000f0f000005555ffffffff
  | 1, 5 => 0xfafa0000fafa00000505000005050000aaaaababaaaaababa0a0a0a0ffffffff00000000ffff0f0fff01ff01ff01ff015555555554545454aaaaaaaa0000a0a0
  | 1, 6 => 0xf0f0f0ff0f0f0f0f0f0f5f500000000fffffafa0000ffff0000ccccffffffff01010101ffffffff0000fcfcf5f5f0f0f5f5f0f05050505050505050
  | 1, 7 => 0xf0f0f0f00000a0a0fffffafaffff0000000000005f5f5f5fff13ff13ff13ff135555555550505050ffff0000ffffffffffffffff00000505f0f0f0f0e0e0e0e0
  | 1, 8 => 0xeeeeeeeecccccccccccceeeecccceeeef0f0e0e0f0f0e0e0ffffaaaaffff0000ffffeeeeeeeeeeeefffffcfc000000000f0f0c0c0f0f0c0c0101010101010101
  | 1, 9 => 0xeeeeeeee00000000fcfcfcfcfcfcfcfcaaaaaaaaa8a8a8a80000fafa0000fafaffff0000ffff3333ddddccccddddccccfcfc0000fcfc00000a0a0a0a0a0a0a0a
  | 1, 10 => 0xababababababababeeee0000eeee0000ececececececececffffcccceeeecccc1111111111111111ffff0000cccc00000000000033333333ffffffffeeeeeeee
  | 1, 11 => 0xfafaf0f0fafaf0f0a0a0f0f0a0a0f0f0fcfcccccfcfcccccfffff0f0ccccc0c0ffffffffffffaaaafefefefeeeeeeeee0303030303030303fcfca8a8fcfca8a8
  | 1, 12 => 0xa8a8a8a8a8a8a8a8ffffccccccccccccf0f0f0f0c0c0c0c0fafaaaaa00000000ccccffffccccccccfffffffffcfcccccf0f0f0f0f0f00000ffffffffffffa0a0
  | 1, 13 => 0xffffffffecececec0000333333333333ffff5555ffff00005555555544444444afafaaaaafafaaaaaaaaaaaa88888888eeeecccceeeeccccfefefefe00000000
  | 1, 14 => 0xfffffffffafafafafefefcfcfefefcfccfcfcfcfccccccccffff0000fffff0f01111111133333333fefef0f0fefef0f0fffffafaffffaaaafffffcfccccccccc
  | 1, 15 => 0xe0e0e0e0e0e0e0e0f0f0f0f00000000fffff0f0fcfcf0f000000000eeeeeeeefcfcfcfcccccccccdcdcdcdcdcdcdcdcfffffefefffffefe0000000000005555
  | 2, 0 => 0xccccccccffffffffcccccfcfcccccfcf55555555000000005454545454545454fafafafaf0f0f0f0fcfcccccccccccccfefeccccfefecccc0000000003030303
  | 2, 1 => 0xccccccccfcfcfcfc00003333ffffffffaaaaaaaabbbbbbbbf0f0fafaf0f0fafa0000111100001111fffffffff0f000008888aaaa8888aaaaffffffff11111111
  | 2, 2 => 0x3033333030333330000eeee0000eeee5555555555550000ffff0000f0f0000000000f0fffffffffffffeeee00000000fffffffffffffafae0e0e0e0e0e0e0e0
  | 2, 3 => 0xfffffffffefefefe00000505000005051313131313131313ffffffff0f0f0000aaaabbbbaaaabbbbffff1111ffff1111aaaaffffaaaaaaaaaaaaaaaaaaaaa0a0
  | 2, 4 => 0xfafaaaaafafaaaaafcfcfcfc00000000fffffffffffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48200e06401814020440180802004
  | 5, 0, 0 => 0xc0201a0710282410050204941005038101ea080681c181f50482008120f28200e040f03d43a080e06c18a09040680e045048201619092860101703859406080a81c28a0809810240f504820040009282022070803d41c080681c18a090402c0e0a5
  | 5, 0, 1 => 0x4820222f0928205c070203d4102d038301ea2c040700e0c504070181215a824101512049412081501c52a18040340e2650c024100714280c10050381144e080e01c4ca0812890240f504820442109282022071183d4101a038101ea081101c420f5
  | 5, 0, 2 => 0x241007020d944e080e03024a08088bc240f51a82038070b2860101c0b0494101c0383068a09040cc0e3250c024103109286010071883d460080e01c2ca09040b418125
  | 6, 0, 0 => 0xc120101c0391d87809040700e0a6048201607061198120805830243d62282038070603d81235220700e0c60e8d4101c0383181208038308243621024100706105880080e01c5e0f6048fc38070607d81208038307c3d61e02038071183d8763a040700e396048e038070607d812080e09024376
  | 6, 0, 1 => 0xc02038070803d812080e01c185360c024101c038818300819810240f62902038070603d812082887048126018d4101c03941860090401c184160c024100d0383186a0803830824f60c0209c0c0913589809040701812625824101c060498940904070281260c0241007249058780806048820f6
  | 6, 0, 2 => 0xc0200e0c2e03d830080981c080f61e02410330381186a081981c080f6040700e262d83d8b4091c0700e0c60c0200e0c2c83d80009040880e215040880e0c1183d8a40904070181262c02038390907d830082b81c7256604820380c090f58aa0803830820f60c0209c0706151830090404418126
  | 6, 0, 3 => 0xc024100c091718101c038301e6361e020380713189830090404c08126048d410330204986a080a81c180f60482038260916d81c09040701812604820c21c060498120811030461260c020c0070603d830092201c18416048200e192087d8105f03830bc1f6048200e0c20975800081281c480f5
  | 6, 0, 4 => 0x482026070203d8d409040880e236048d4101506049812080e01c921f61a820381b061a5812083404c0e0460c024102232849812081119c0e2360c024cc1c038998300904180181261d020380c0903d86a080e01c186360c024104e03995800090409448125320d4101c060498b4080e01c4c0f6
  | 6, 0, 5 => 0x1e024101c1304986a080e098240f601874101c038318e0090404c0e04601930101c038318064b040700e0c601928101c03851830080e01c8e6f60c020380c3704987835040700e2663682410250389183058040700e1661e02038071303d810130e030240f604820d807061ad8120803830b23d6
  | 6, 0, 6 => 0x1a820360706105830090405c4c1263b020380c0916d830580405c721261e024101103899812080e01c526360c120101c060498ea080e01c180f60c024101c039d181208058700e196000241015038914e635040700e0c60c0202e071303d83009390700e0c6388241022060498120803830823d6
  | 6, 0, 7 => 0x4820380c09079874080e01c725663e0203807060f586a080e01c187b63d024101c03831890080e01c183d60c0241007329e587635040700e3960c024100b03899830090415c0e2660c1601057038e58f009040700e77604820160c0907d87809040705e1261a8203807131a5800080e01c182b5
  | 6, 0, 8 => 0x404c0e0c2083d830080e01c8e6564102038070603d86a080e2040e0c64002410220388d8300813048820f63f824101c0604980635040cc0e0460182038071316d8740803830820f621024101c038818fc09040700e0c60c02038650903d8306d0417c4c1260c0204a071303d830093e8700e0c6
  | 6, 0, 9 => 0x482038070621d860090405c0e0c641024101c0604983008038110c0f61e024101c0399580009040440e2f5018d410150383186a080e01cca0f60c16010071ca158740904030244164202038070603d806351c0700e0c6040cc0e040787d83009040944c1260482044830388d812080383082636
  | 6, 0, 10 => 0x210200e0c2083d8123504070ca1264502038070603d812080e01c521f61e0241007060f98120819810241f6048203807062258305804070ca12636820be070610d8846d0417c0e0c61e0241007131058120809830244161a8200e262083d91035040700e26604820380c0916d80009040b40e0c5
  | 6, 0, 11 => 0xc020380c091bd830091c0700e2660c0251e1c038318f009040700e26645024101c0604981c080e01cca0f646020440c0903d860080e01c72566048d410260910583009470700e0c64682410220388d878080e01c140f60c02410040921991809040700e1961d8d4101c03a2d806090404c0e046
  | 6, 0, 12 => 0x40704c120787d86a080e030243d607024101c32849830080e01d280f61e024101c0604986a080e030240f60c025261c038318101c060481e3d6260203807061bd8300808830240f60c025241c0383181291040701812648024101c03831830080e01c400f6048202e07061758120803830b21f6
  | 6, 0, 13 => 0x40700e0c07a758309c0417c0e656048d4101c0388193648040700e0c604820380706269830080391c829960c024101c4a049830090401c18986048200a1c0604983009040700e9761e02066070203d86a080e01c186f6000601208038c543096040700e9560c024101c1004983a080e01c18696
  | 6, 0, 14 => 0x18d4101c03995812080e030249d60c120101c32849878080e01c18a1600060101c03859412080e03024a060482038070c97593e090404c0e04604820380706279806080e01c185b60c024101c03829830082f81c4c5e60c020383909159812080b81c183d6040440e0c1783d8ec350403024416
  | 6, 0, 15 => 0xc0241025120498101c4081c185b60c024101c0c84981007131041e1f60c0201a070617980691040700e0c6048203807118f5878090401c184161a8200e0c2083d81007061041e3d6040700e650787d86a380e01c186961a82038071c959830090401c18856018d410071310581c09040700e206
  | 6, 1, 0 => 0x24130101c0604980608028700e0c6070200e0c2083d94a4c040700e0c60c020ae071303d8f009040700e0c6048204c122087d830080b81c185e61e020382f0903d948080e01c180f6048201812208f5812080e194241f61e02022071303d83009040a80e0c60c02410a303811812085104c0e046
  | 6, 1, 1 => 0x2022071783d4101c038301eab60c025541c03831918081281c180f60c024101c03aa58101c03830de1f64502038075403d8903504070181260c02038071083d812080e29c24a6607024100c0910594a35040700e0c64d8203807061bd8fc080e01c180f62a82038071783d87848040700e0c6
  | 6, 1, 2 => 0x46024102506049812080e01c401f60009c101c03831430085781c080f60c0241007022b983009040700ead604820380c560498101c06048b63d63c024701c038318780803898820f60407018122d83d83009040704212641020380c0903d812080581c4c3d60c02038072803d878080e01cca0f6
  | 6, 1, 3 => 0x2002410240910587835040701812659824101c03831878080e030240f60482038070610d88409040700e0c6200200e242083d914080e030240f60c02410af020498101c03830b669659024101c03831878080e030246260c19838070603d874090401c188560c02410b103ac187808038307c0f6
  | 6, 1, 4 => 0x24020380c0907d918081101c460f60c024105f3284986a080e01c189e60c02038230903d83009042d80e0c6048203807062d58b03a04070721264402038070616d86009040700e246048d51e1c038318102e0e01c180f601824102503891878080e01c18b46048d4cc1c0383180009040540e145
  | 6, 1, 5 => 0x4f8241025038918123504070461262402038070622597209040700e0c60c0202e071c959830085c01c180f60c024100c092158da350417c181260002026070203d41022038301eb760e824101c0383187809040700e2361a82038071183d9180904088461260c00c10af0381183008038310a0f6
  | 6, 1, 6 => 0x1820380706279812351c0700e0c600024100702079430030417c0e6560c024101c5d849812080e01c18326048206607020f58300904054181260c02038075d83d8ec090404c0e046048d4100706215800090402c0e1955d02038070618d8f035040700e0c60c0202a070603d800090404c08125
  | 6, 1, 7 => 0x4d824101c03831812081984c08126040700e0c2da798101c0388c1e1f60c0217e070603d812080e0302443621024101c0604997c090404c0e046040700e0c07af580635040700e236040cc26070203d8101c038301e4362102038070603d830095e0700e0c604820261c06049830080881c4c0f6
  | 6, 1, 8 => 0x2582038070603d8120803898823d65d020380c090f590409040704612600024100503811430440e01c180f64102038071183d812080e08c241f61a820380c0913d812080e03024bd6
  | 7, 0, 0 => 0x3b1b46a080e01c18e9f0c024101703831c0635040700e0c20b80030080e01c186f61e024101c060481ee09040cc261c06049c3009040700e1906380c6a080e0080e0c7000246a080e01c00c8d0c024101c03995d1818040700e2607b900101c038301e1f7018246a080383082e1804820380706301c12080e089060712380118081101c180f6
  | 7, 0, 1 => 0xc1b4101c038301ee1804820182409105c00080e01c180f1eb0018835040700e0c6048200e0c2083c3ee181d82410c503831c306d620203807063b0c1235040700e0c74e30812080e01c18e000c02022070603d91009040700e0c0fb96812080e01c186970000c6a080e01c4cc0004a44101c0383183009040700e0c2eb86012080e01c18c17
  | 7, 0, 2 => 0x1e160101c038301ee550482038070603dc3009040700e242b3a303009040704c1270003812080e01ccac080e01c18410787dc80090407018120fb860100706105900f7048200e0c2087c7ae001e024101c03831830090431c0e0c20ba011809040880e0c70c02038c6038301ee001a82038070603d8008c04820440c0930f0101c038305e0f7
  | 7, 0, 3 => 0xc0ec101c038301ee031a82038070607dd1a18040700e0c07b8613809040700e6570006012080e01c40c9f0c1b4105f03831c30cb0482038070638614a48040700e0c70c0203883038901ee180482038ca03899c300904324380713380c101c038301e1f74602410224181c18e00040700e260787d80035040700e0c1eb234ec35040700e0c7
  | 7, 0, 4 => 0x4820380c091043ee880c348101c03831c3009040700e262f386012080604882c870002410050e01c18c80048d4101c03831c3058048200e3920ba7c300803830820f7048d410ce2f81c18e1804910380706345c30ba04820380c09380012080e030243d668024101c6781c18e18048219c1c03b35c3009041380e0c023860101c038301ecc7
  | 7, 0, 5 => 0x18d4101c0383048e090407106071307dcb0090401c18410fba34300904070181270c35012080e01c18e000702038070603d830032c02038071cb860120803831a64171e0601007061041ee182c0202e070603dc0009040704c120fb060101c038301ed17048203883038307ae000c02410073290593e1804820380711b8003009040700e946
  | 7, 0, 6 => 0xc16012080b83024e18048200e0c2093dd105a048203807063860b0080e3580e0c70482038d5038303ee003b0d410070610581208671b00e0c0fb9b41235040700e0c7018d4101c03830b6e6d048203807060f5c3009040714e0c093860100706104f20f73b024101c038983ee8d46024102203831da018048204a0706386010ce0e01c4c0f7
  | 7, 0, 7 => 0x24101c0383140c182c024105703831c30080391c184107b8246a080e20c0e2470c02038071303cace401e02038070603dc7409043383807063860101c1101c4c0f70003812080e03024c581d024101c03899c007104820040706300030090405c0e2461e02038070603d32e180482038076b831c300304820380728380030080e01c72566
  | 7, 0, 8 => 0x4820161c038307aedb0c024102503831c78090401c184107b86012086d0700e0c70c02038070622c1ee9f048d4100706105c306d2c020380712382410ce098700e0c700024101c038313ac3b048d4101c03831c307004820380706380cb4080e01c180f70c024100c09104f2e8d048d4101c03831c12080e01c18d90fb86012086c0700e0c7
  | 7, 0, 9 => 0x1e00c101c038301ee18040700e0c6f03dc3009040cc0e0407b860b0080383082797000f0101c038981ec800c024100706105c30090437438071338f0101c03830820f72c0246a080b81c18e09040718e070607dc3009041a066070238246a080e01c18d1704820380c120483ee186e024101c03831c30090413838071338e812080e01c18567
  | 7, 0, 10 => 0x4683812080e01c18e000c02410250389183009040700e3969b8003009040700e1960c02038e3038301eee20c024101c03831c12350401c18413cb860101c4181c8e0f70c024101c7083024ee00c120101c03831c1235043383807133860101c2f830240f73b06012083001c18e18040cc380c0903dc3009040700e472b386010df0e01c180f7
  | 7, 0, 11 => 0x1a820661c038301ee18040700e0c7383dc306404820380c09380078080e01c5e0f6730246a080e01c4ce1804071ca070603dc30080e01c4c0f31386012086f87018127000241007061047ac0004821c81c0383180009040700e650fb060e009040cc0e0470c1601208038310ae180407018040903dc306d04820440732ba7c101c038301e1f7
  | 7, 0, 12 => 0xc0ec12080383082e400c0204a070603dc303a04820380c093a3430090401c184176806012080e01dd4e1804820381b061a5c30080e3a40e0c07b800304804070181260c00d74080e01c18e1804821060712105d840904338380706380c120803830821f70c024101c03830c6e09043a0388303831c00090401c4c410fb0f01208198700e0c7
  | 7, 0, 13 => 0xc0d4101c038981ee091a820385f06049c30090401c184168b8c012080e01c18567048d410330e03024e760c120101c03831c3009040700e2676386012080e01dd60c7250d4101c038301ee031a8203807061a5c3009690203807133a701c09040700e0c71e024101c0383008e35040700e0c0203dc101c038301e1f233800904c040700e0c6
  | 7, 0, 14 => 0xc024101c03898f2e091a820380c02049c3009043380e2620b8009035040700e0c604820380c0907c8ce400c024102506049c0009040704a0712300012080e01d4ea660003812080383082c180482038ca03831c309c0432438070639b4b03a040700e0c70c3b412080e01c4ce18048219c1c03995c781804820380713386012080987018127
  | 7, 0, 15 => 0x201b412080e01c48e761a8219c1c03831d1809040700e0c1eba0012080e01c181f70c0246a080e09824e0904338be070607dc3073048203807063860101c060481e4d77020812080e01c18e4a048d4101c06049c309c048200e0c20b86012080e01c185e70c1b412081103024e091a8203807063b9c3009040704c1207b8241068098700e0c7
  | 7, 1, 0 => 0xc3c012080e01c18e18040cc0e0c2083dc0009040700e0c563000101c03830b63d60c02038070603ca8e091a82038e903831c3058040700e2607bbbc3009040700e0c76d860b0080e01c72e00040700e0c2d83d83009040700e47133824106c0e030241f700208101c038301ec1804820388303a9dc30080e01c182307b9c07409040700e0c7
  | 7, 1, 1 => 0x24101c06048b6c18040700e0c07959c008204820380c09306012080e030461271e024101c038309ae35040700e0c07935cece61a8203807063860120803830828570c16090080b81c18e091a82038071303dc3009040700e2634b861e209040700e0c73802410130e01c18e1804820360706105d3e3c040700e0c07b80cb4090401c18417
  | 7, 1, 2 => 0x7a024101c038303ee18040700e0c078ddc3009040700e0c79b8003009042bc0e046048203883038903ee1804821e41c03831c3009040700e0c3db8601208198302441700168101c038301ec001e0203807061898004a048203807123060b009040704c1274400c6a080e01c18e187302038070603dcfe6d0482038070638607609040700e397
  | 7, 1, 3 => 0x36824101c03830b6e090402c38070607dc003c040700e0c07b06012080e2040e0c70c024101c06048ace9f048200e0c2087dc300304820660702386012087a81c184171d824101c038303ee000c024cc1c0383183058048202e071cb9d90409040700e0c746824101c038303ee004502038070603d8b0090404c3807063824101c4181c185b7
  | 7, 1, 4 => 0x48219c1c038983ee180414438070603dc3009040700e0c7c386006091c0700e0c73c00c12080e01c18e00200241007121058003c1a820380706310030080e01c4c0f77b860101c038301ee1836960101c03995cec1804070181207b86012087b0700e0c72c0246a080e01c4ce183882038070603dc30090407018121bb96012080b81c181f7
  | 7, 1, 5 => 0x48d4101c03830ace18048200e262083dc0635040cc3807063a203009040700e267000f012080e03024c001a820380c0903d8300904071f407133860da080e030240f70c3e412080e01c18e18041380e0c0203dc001836820be0732b024100706104f21f73b0606a080e03024e184b024101c03899c30080e01c180f53386012080e01cca0f7
  | 7, 1, 6 => 0xc0ec12080e01d16e1804820380c09299c6058048203807063860120828870181270c1c012080e01ccae18040700e262083dc78090407106070639003009040704c1277b86012080e03024e350407106070603dc3009040700e0c7e39b4b409040700e0c70c021f61c038301ee1838824101c06049c00180405c0e0c07b00c6a080e17c0e0c7
  | 7, 1, 7 => 0xd4101c03830d2c3c36824101c03831c765a0482038070639b46a080e01c180f70006012080b83024c18040700e0c4303dc30031a820380713386012080e03024627000f012080881c18c03250d4101c03831c1c0904338380706386010680e01c180f7040cc38070603c3ee180182038071303dc0635040700e0c023860da080e01c8e0c7
  | 7, 1, 8 => 0x60101c0388c1ec00048200e0c2096d8ec18048202e07063860101c038981e1f70c1b4b0080e03024e0904070be0c0907dc12080e01c183d53382410330e030241f73b0246a080e03024e8c0c024102206049c063a04820380706386012080e09824417040700e0c0203c3ee18048203807063b1cda0e04820380732b800b03a040700e396
  | 7, 1, 9 => 0x4820380c020483ee09040700e0c0f9adc30090407018121eb80090080e01c181f62c024101c03830bae091a820380c0a049c001836820be0c0931b4123504070181270c024101c060490ce884f8d4101c03831c06090404c3807063860e0080e01c180f70c16012080389882e182c02410c503831c001804820be0732b0001208098700e266
  | 7, 1, 10 => 0x6806012080e01c48e000c024101c1184993e180482066070239b41c080e01c180f70c024101c130483ee18048203807061bdc30080e01c182f07b800300806048820f60c1b4105f4181c18e18048203807063fdc3009043380e0c7f38246a087d8700e0c70000c101c03830b6c187e824101c03831c00091a8202e07063060da090401cca417
  | 7, 1, 11 => 0x1b46a082f81c18cd00c02410b803831c30090440438070639d8300803830820f70482038e9038303ee004602410220388d8005a048200e0c20b1b4b035040700e0c7048d410680e01c18edb0c024101c03831c307004820380c09386012080e01c18b474f86012085c01c18e1804821441c03831c3009040700e0c803861cc090401c18417
  | 7, 1, 12 => 0xc1b412080e01c46e18048219c4e03831c003c048200e0c20b02038070603c9a1f7000d41007061041ec18040700e268283dc00881a820380706306012080e01c4d0473683812080e03024e0004822062203831812080e01c18261eb8246a08810700e0c7000601208038310ac18048204a8303831cec1804820380711b86012080383082c17
  | 7, 1, 13 => 0x1e0203807060101ee1804820382682849c3009040720e0c68b86012080e01c184970482038070607c86e1804820380732979c306d040700e0c4ab8601007060e4820f70000012080981c08a760c024100c09105c0009040880e0c5bb3080609040700e0c71e020661c038301ee70048d4101c03831c3009040720c070638001235040700e236
  | 7, 1, 14 => 0xc00c12080389882e18040700e0c8483dd3e3a048203807063861386d0417c0e0c73b0246a080383082e580482038071307dc0009040700e191eb0601208060e4244170006012380e01c18c003c024101c038318300304820380732ba3030080e030240f70c02038070603d42f080c024101c03831c00091a820181220b06012660e01c18d97
  | 7, 1, 15 => 0x48203807061583ee18048200e0c208f5c30090407018124cb800101c060481e1f63b00c6a080e01c18e9f04820261c03831c3009040700e0c85b860101c4181c720f70c31012080383082e18048e03807061a5cf009040700e0c34b860da580401c184170c02410680383082e180482038071c959e141804820380c09386006080e01c18627
  | 7, 2, 0 => 0xc02410ce03830f2e8c048d4101c06049c003a048203807063060b0090401c185c70c0203607061041ee1838024100706105c1208343a0380706380030090401c464160716012080e01c18e6d018d4101c03831c101c4181c180f0fb860101c0391c4c0f773024101c038303ee000c024101c03aed9183c048203807063a306a080e01c180f7
  | 7, 2, 1 => 0x1824101c038321ce8c01824102203831c30090407018127f3860b0080e01c185e70c120101c038301ee0004820261c038318ec090407018120fbb9812080e01c185b70c024101c03c3418e091a820388303851c76031a8203807063a003009040700e2670c16012083001c18e180443038070603dc300904338be071339b4101c038301e1f7
  | 7, 2, 2 => 0x4820d01c038303ee182c024100712105c300904071ac071338601208588700e2672413012080e01c18e820c02038070603dc3009041a220070638609009040701812701824101c038307ae1836960101c038e5c30080e088181207b8614a09040700e0c736824101c060483eeba04820380c0907dc12085104c3807063824101c8781c181f7
  | 7, 2, 3 => 0xd4101c038309ec031a82038070622dd041804820380c093c443009040700e0c7730d4101c038301ee18040700e0c6403dc0009040700e0c5eb27c30090401c4c417001b4105f038303ec001e020380c0903d80009040cc26070232343009040700e26700024101c0383086c0021024101c038318300904138380c0939b4b0080e01c181f7
  | 7, 2, 4 => 0x48d4101c1103024e703f824101c03831c12080e2040e0c1eb9b412080e01c1913745060101c038301ee700482038070607dc000e04820380713300012080e01c461f64f86012440e01c18e764f8d4101c03831d1840040700e0c07bc48b009040700e0c71e0203883038301ee0061024101c03831890091a820380706386012080e030245b7
  | 7, 2, 5 => 0x7006012080e01c18e8c4f824102203831d18031a820380706380012080e01c321f601824101c03830c6e18043380e0c2083dc00182c0200e3920b34030080e01c180f70c02628080e03024e8c20024101c06049c30090401c18412f3a0812080e01c180f70c024101c0604990e1804070181207989de00e04820380706386012080389882797
  | 7, 2, 6 => 0x1ae8101c038303ee9f048203807060f5c12080e01c181f31b86012080e030247970c02038070603d68e180482038071234dcb03a048200e0c20b86012080e01c19167002e8101c038307ac18048215e1c06049c3009040700e268ab8618609040700e0c71e06012080e03024e180407018260903dc303504070181207b8003009220700e0c6
  | 7, 2, 7 => 0x48d4101c0609824e000c02066070203d83009040700e955838246a080e030240f7048d410ce0383082e18040700f190603dd1a180482038078c380030082701c184d60013012080e01c18c00048203807064398004b0482038070630f012080e01c182671a8203807060981ee181a8203807061a5c300324020380706386012080e01c19177
  | 7, 2, 8 => 0xc024101c0388c1ee1804820ae1c03831cec180482066070238600714040700e0c7000d4101c0d81c18c880c02038070603dc3009040702e0c0938246a080e01c186970006012081981024c883b0d4101c03831c0052048203807063060101c038981e4d71e024101c038305ee180182038070616dc0009040700e0c1eb060101c0b81c180f7
  | 7, 2, 9 => 0xc160101c038e4ace090407102070607dc3003042bc38070638607609040700e2470000012081281c48a000c024101303811830091f871060706380c12080e01c185b7000246a081981c08cef41024101c03831d04030482038070638623409040700e0c724024101c038303ee1836824105f06049c307036820be07063a203035040700e0c7
  | 7, 2, 10 => 0xc16012080604882e0004820261c0604983009040700e202f3860101c060481e1f70c02038d5038301ee000c0203807061b9812080e0881824093a201235040700e0c78e06012080383082e182c0200e0c2083dc0009040700e0c31b00010130e01c180f64f86090080e01c18e780c024101c03831c3009040700f1b0638601208670700e507
  | 7, 2, 11 => 0x9006012080e01c18f1f0c024101c03831cb0091a8200e0c20b82410330e01c183d7001d8101c03830b6c1804820380706479c3009040700e0c77386090080e01c186f70c024101c7a81c18e180482038e303831c300827070181207b86012080e01c191d70c0203807063641ee3c01824101c03831c0009043a0380706300c6a080e01c180f7
  | 7, 2, 12 => 0x48d4101c06048b6e3c0c020380c0903dc12080e01c18690fb9083009040700e0c70c00c12080e01c46e000c0200e262083d8007f0482038070630246a080e01c18d9700024101c038303cc091a820380c0907dd3e09040700e0c2dba7d0409040700e0c704820380c0907c7ae091a82038d503831c12080e01c18041eb824101c060481e1f7
  | 7, 2, 13 => 0x48d410071310580018048200e044331d830090401c4c4170c024101c060489ee081984c38070603dd3e3c04820380706380012081981c081f64f8d4101c038301ee003b0d4101c0604980009040700e0c2db00030090409824416
  | 8, 0, 0 => 0x60101c03830720f7001003009040700e267003dc3009040700e0c74f86012080e01c180f8001d83009040701812700060e209040700e0c7000007809040700e0c64f86012080e01c18ea8000006a080e01c180f600060da080e01c180f7001d83035040700e0c7001d830080e01c180f70006012080e01c183770c16012080e01c181f800000b409040700e0c600060101c4181c180f7
  | 8, 0, 1 => 0xc00c12080e01c18418002303009040880e0c70006012080e030721270006012080e01c4c417000246a080e20c0e0c70c1b412080e20c0e0c80006012087d8700e0c70000030090405c0e0c60006012080e01c18627000001235040701812600060da0904070181274f86012080e01c182683b06012080e20c0e0c84f8601235040700e0c8000601208288700e0c7200600609040700e0c8
  | 8, 0, 2 => 0x469d83009040700e0c84f860b009040700e0c8000246a080e01c1814700000306d0417c0e0c6001b41235040700e0c70c0ec12080e20c0e0c80006012080e01c18867000618809040700e0c700060da58040700e0c700024101c2f81c181f70c024101c41b580e0c8000601208340700e0c70002410330e01c181f7000600609040700e267001d81235040700e0c73b060da09040700e0c8
  | 8, 0, 3 => 0xc02410ce908700e0c80c00c12080e01c18248001b41c09040700e0c700000300904030244160c02410ce198700e0c800060101c0d81c180f700060e009040700e0c7000003009040700e2360c00c12080e01c181f846860da09040700e0c80006012080e01c4c1f7000246a080e01c1839700000300803830820f60c1b412080e01c1839800024101c03830081f70006012080e01c183d7
  | 8, 0, 4 => 0x635040700e0c60c00cb409040700e0c8000601208038307241700060b009040700e2470023030080e01c180f7681003009040700e0c80000012350401c1841600060da090401c184170006012080e01c4d0574f9003009040700e0c80c02410ce0e01c18d98001d830090401c184170c270da09040700e0c8000601208670880e0c7000601c09040700e0c70006012084181c18417
  | 8, 0, 5 => 0x46060da09040700e0c80c02410330e01c180f80000012080e030241f64f86012080e01c181f80006012080e01c185e70c0241068198700e0c80006012080e20c0e3973b2303009040700e0c86d9003009040700e0c84606012080e20c0e0c8000601208648700e0c700000101c038301e1f600230300904070181270c16012080e05c0e0c80027c3009040700e267004283009040700e0c7
  | 8, 0, 6 => 0x601208270700e0c70c1601208198700e0c8000609009040700e0c700024101c8381c181f7400601208670700e0c800060101c1101c180f7001b412080e01c181f7002e812080e01c181f70c1c01208198700e0c80c00c12080e01c186984f86012080e01c182480c024101c03830080f80006012080e01c18fe7001d812080e01c181f700024101c4181c181f7002301235040700e0c7
  | 8, 0, 7 => 0x440600609040700e0c8000246a080e0880e0c76827c3009040700e0c80c02410ce0e01c183980c024101c038301e4d84f86012d2040700e0c80006012080e01c185b7002083009040700e0c70c1b41208670700e0c80c024101c1120c0e0c80006012080e01c4cb070000078080e01c180f60006012086e8700e0c700024101c03a9c181f7000601208910700e0c70006012080e08818127
  | 8, 0, 8 => 0x6012080e01c187970006012086701c18417000601208578700e0c7003403009040700e0c7000f03009040700e0c7001c41235040700e0c700060101c038304c0f7000606a080e01c180f70006012d2040700e0c70006012080e01c4c95700060b409040700e0c7000601314040700e0c7002308009040700e0c700000120803830821f6003981235040700e0c700060101c038301e627
  | 8, 0, 9 => 0x6012080e01c186970c1b412080e01c180f83b06012080e01c18268000601208360700e0c70036c3009040700e0c70023012080e01c181f70c0246a080e20c0e0c80c00c12080e01c180480c024101c4181c180f80006012080e0304c12700060123504070181270c00c12080e17c0e0c80c00c1208198700e0c80c02410680e20c0e0c8000601208198700e2670006012080e030240f7
  | 8, 0, 10 => 0x60120803830820f7002203009040700e0c700060da090417c0e0c70c1b41c09040700e0c800060101c038301e9970c1b4b009040700e0c8000003009040cc0e0460c02410ce0e01c18e78460601208670700e0c84427c3009040700e0c80c1c0da09040700e0c8000246a080e01c182670c1b412080e01c182680c1b41235040700e0c80006012080e33c0e0c7000246a080e01c180f7
  | 8, 0, 11 => 0xc1b412080e01c185e800024101c038303ea6700060b0090401c18417000001208098700e0c60c024101c4181c1841800060101c038301e1f720060da09040700e0c8000007409040700e0c600024101c1101c18247000600635040700e0c74f86012080e01c180480006006080e01c180f70006012350401c184174f86012080e17c0e0c800024101c1101c181f74f8601208198700e0c8
  | 8, 0, 12 => 0x10030090401c1841700024101c038304c1f7000246a080e01c181f700024101c038303e3d70c0ec0609040700e0c800024101c038301e1f7002303009040700e2370006012080e01c18d970c024101c4181c181f80000c1235040700e0c70c1b40609040700e0c80006012080e030241f70006012080e3540e0c74606012080e01c180f800060104e0e01c180f73b0600609040700e0c8
  | 8, 0, 13 => 0x4f86012080e01c18d18000011809040880e0c60006012080383048417000f012080e01c180f7000241033098700e0c70027c1235040700e0c73b27c3009040700e0c80c3981235040700e0c80006012080e01c184f70c00c12080e01c188b800000ec35040700e0c60000030090401c4c416000246a080e01c185b7000f030080e01c180f70c1b412080e01c182480027c30080e01c180f7
  | 8, 0, 14 => 0x27c12080e01c181f7000003048040700e0c6000601208198701812700060101c03830080f70006012080e06c0e0c70000cb409040700e0c70006010330e01c180f7441d83009040700e0c800060b0090405c0e0c70006012080e01c18d17000607609040700e0c70c024101c038304c0f80000c12080e01c181f70006012080e41c0e0c7000617409040700e0c70000012080e01c183d6
  | 8, 0, 15 => 0x61cc09040700e0c70000030080e030240f60000012080e01c185b6000010409040700e0c60c00c1235040700e0c80c00c12080e01c180f8000246a080e01c18047000601208098700e0c73b06012080e01c18048000246a08198700e0c73b0601208198700e0c80006012080e03008127
  | 9, 0, 0 => 0xc024101c4181c18e000c024101c0604980018040700e0c07b06012080e01c180470c024101c2f81c18e1804820661c03831d3e1804820380706386012080e01c182470c024101c038303ee1801824101c03831c00180482038071331003009040700e0c70c16012080e01c18e1804820380706099c30091a820380706386012080e01c180f7
  | 9, 0, 1 => 0x482038070607d800091a82038070631d83009040700e0c7
  | 10, 0, 0 => 0x3009040700e0c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3780f7503b80d65fffff88afffffa9ae3c4000000000000e3c4e8888202a888ffff1f77fffd5f77e3c40000000000000000000000000000e3c4e8888202a888
  | 0, 1 => 0xeffd0002adedffffff8a00000000e3c40075e3c10265e3c4e8ec9a36e8dce3c4ef88ffffff9a1c3b171300000521ffff1002fffd5212fc00f000fc03f000
  | 0, 2 => 0xe3c4e888e3c3aa88e3c407119a344531e3c4e8888202a888e3c4000000000000e3c4efec00000000fc87f08afc47f29ae3c4ef880002ad881c3b1713fffd5733
  | 0, 3 => 0xffffffff1c3b1013fffffffffffff08a0002a088e3c4ef88e3c3af880378effd03baadede3c4effd0002adede3c4e8ecfffffadeffffffff00000000
  | 0, 4 => 0xffff10020002aded1c3b171365c91723e3c4ef888202a888e3c4e8ec00000000e3c4e8ec8202a888e3c4ef88000000001c3b17137dfd5777e3c4e8fd9a36e8fd
  | 0, 5 => 0xe3c4e8ec0002a8cce3c4efec0002adcce3c4ef881c3c5077ffff10020002a0880000effdfffd5212e3c4ef88ffffffffe3c4e8ecfffffffffffff88a860ab88a
  | 0, 6 => 0x65c917231c3b1002fffd5212ffff1002000000000000effdfffd5f77e3c4efecfbf7efdce3c4e888fffffa9afffff89b860ab8abffffffff00000521
  | 0, 7 => 0xfc03f002fc43f2021c3b1077fffd527700000000fffd5212ffffffff0002adedfffffffffffffffffffff8ee00000000e3c400009a344010fc00f088fc03f088
  | 0, 8 => 0xe3c4effd9a36edfd00000000e3c3af88ffffffff8202a8ccfc00f000fc47f29a00000000ffffff9affffffff000000651c3b10771c3c5077ffffffff9a36e8dc
  | 0, 9 => 0x2adede3c4effde3c3afed0000ef880002ad88fffff88a00000000fffff88a8202a888fffff8ee9a36e8dc1c3b170265c91702fffff88afffffa9a
  | 0, 10 => 0xe3c4ef99e3c3afa90000071100000521ffffffff0002a8cc0000effd0002aded0000ef88ffffff9affffffff04081023e3c4efec9a36e8dce3c4e8ec9a36e8dc
  | 0, 11 => 0xe3c40000e3c10200000000750000006500000000fffffade1c3b17771c3c55770000effdffffffffffff1f77000000001c3b107700000065fffff8eefffffade
  | 0, 12 => 0xe3fceffd83baadedfc03f002fc07f012e3c4e8889a36e898ffffff8afffd521200000000fffd5f770000effd00000000e3c4ef8800000000e3c4ef88e3c3aa88
  | 0, 13 => 0x77500000565e3c4effd8202adedffffff8affffff9ae3c4ef88ffffffff00000000e3fbafedfffff8eefffffa9a0000e0880002a088e3fceffdfbffeffd
  | 0, 14 => 0xe3c4e8ec0002a088fffffffffffd5212fffff8ee0002a8cc1c3b171365c91702fffffffffffd5f77fc00f000fc07f012ffffff8ae3c3af88ffffffeeffffffde
  | 0, 15 => 0xffffffee00000000ffff1f7700000d65fc03f08afc43f28affff1002fffffade000000000002a088ffffffff000000001c3b10021c3c5012ffffffff0002a088
  | 1, 0 => 0xffffffff1c3b1013040810231c3b10661c3c5056ffffffff0002adede3fceffd9bbeedfdffffffff8202a88803780f75fffd5f77ffffffffe3fbafed
  | 1, 1 => 0xfc00f088fc47f29afc00f000fc03f088ffffffffffffff9affffffffe3c3af88e3c408649a344854ffffffff0002ad8800000000fffffa9afffffffffffd5f77
  | 1, 2 => 0xe3c4e8ec9e36f8deffff1702fffd57121c3b100265c91202e3c4e8ec9e3ef8fffc00f000fc03f000fc03f002fc47f29affff100282000000ffff171300000521
  | 1, 3 => 0xffffffff03b80d6500000f75fffd5f7700000000fbf7efdcffffffffffffffffffffffff0000056500000000fbffeffd0000e8ec0002a8cc1c3b10771c3c5077
  | 1, 4 => 0xe3c4e8ecffffffff000000009a36e8dcffffffffffffffffffffffff0002adcce3c4effdfbf7effde3fceffd03b80d650000effd0002ad8800000711ffffffff
  | 1, 5 => 0xe3c40000fbf542101c3b100204081002e3c4e8ec9a36e8dce3c4e888ffffffff00000000fffd5277fc03f002fc03f0021c3b171361c90721e3c4e8ec0002a888
  | 1, 6 => 0x1c3c5077e3c4ef88e3c3afa900000000ffffffde0000effd00000d65ffffffff04001002ffffffff0002adedffffff8ae7cbbf8a0000070061c10700
  | 1, 7 => 0xe3c4ef880002a888ffffffeefffd5212000000007dfd5777fc03f002fc47f2121c3b171361c10700ffff1002ffffffffffffffff00000021e3c4ef888382ad88
  | 1, 8 => 0xe3fceffd03b80d650378effd03baadede3c4ef88e3c3af88fffff8eefffd5212ffffffff9bbeedfdffffffff000000001c3b10771c3c50771c03100204001002
  | 1, 9 => 0xe3fceffd00000000e3fceffde3fbafede3c4e8ec8232a8cc0000efec0002adccffff1002fffff29a1f7b1f7767f91f67e3fc0000e3f902000000006418344054
  | 1, 10 => 0xffc7f8ee9e36f8dee3fc00009bbc4010e3fceffd83baadedffff1f779bbc4d751c03100264411202ffff100203b8000000000000fc47f29affffffff9bbeedfd
  | 1, 11 => 0xe3c4ef88fbf7ef98e3c4ef888202ad88e3fc0f75e3f90f65ffffff8a03b80d00fffffffffffffadee3fceffd9bbeedfd1c0310021c045012e3fce8ece3fbaacc
  | 1, 12 => 0xe3c4e8ec8232a8ccffff1f7703b80d65e3c4ef8803800d00e3c4e8ec000000000378effd03b80d65ffffffffe3f90f65e3c4ef88e3c10200fffffffffffffa9a
  | 1, 13 => 0xffffffff83baaded0000e088fc47f29affff1713fffd52121c3b171301880521fffff8ee9e3ef8dee3c4e8ec02300844e3fc0f759bbc4d75e3fceffd00000000
  | 1, 14 => 0xfffffffffbf7efdce3fceffdfbffeffd1f7b1f7703b80d65ffff1002ffffff9a1c031002fc47f29ae3fcef88fbffef98ffffffeefffffadeffffffff03b80d65
  | 1, 15 => 0x380075183c40751c3b107700000000ffffff8ae3fbaf88000000009bbeedfde3fceffd03b80d6503780f7563f90f65ffffffffffffffff0000000000000521
  | 2, 0 => 0x3780f75ffffffff03780f7503b80d651c3b1713000000000038071161c90721e3c4efece3c3af88e3fc0f7503b80d65e3fc0f75fbfd4f75000000001c045012
  | 2, 1 => 0x3780f75e3fbafed0000e088ffffffffe3c4e8ecfe77fadee3c4efece3c3afcc0000000000000000ffffffffe3c102000340e8ec0232a8ccffffffff64411202
  | 2, 2 => 0x1c03f08a1c06f09a0000effd0002aded1c3b171365c91202ffff1002e3c1020000000075ffffffffffffffff00000000ffffffffffffffdee3c4ef888382ad88
  | 2, 3 => 0xfffffffffbffeffd00000011000000211c0310027c455212ffffffff1c3c5012e3c4e8ec9a36e8dcffff1002fffd5212e3c4effd9a36e8dce3c4e8ec9a36e898
  | 2, 4 => 0xe3c4e8ecfbf7eadce3fceffd00000000ffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8b788e70afba0c608a208800ae9a0800f7df0440516400008200880082020800ffff8e70fffe0c60d3920400414000008a208a30ae9a0c60a64d884092260800
  | 0, 1 => 0xfbbf0003ffffffffcfc051640000d392343fe3c0707fa64da86c9a36685cd392cf80efdb8f8059b25793414197a3ffff0440fffc0000fe20fa30fe9bfc60
  | 0, 2 => 0xd3928c00e3c20800a64d53d39a3597a3d3928c00c3420800a64d004010240000f7dfefec516400007487718f5045f39fd392cf8041438f8059b25793efd997a3
  | 0, 3 => 0xae9bffff08201013ae9bffffffff75cf5165f39fd392cf80e3c38f808b78ffffafbbfffff7dfffff5167ffffa64da86cbebe685cffffffff51640000
  | 0, 4 => 0xffff04405167ffff59b2579365c997a3d392cf80c3420800a64da86c10240000a64da86c92260800d392cf804140000059b257936dd9f7ffa64db87f9a36787f
  | 0, 5 => 0xa64da86c1026685cf7dfefec5167efdcd392cf804d58707fffff04405165f39f0000fbbfae980000d392cf80efdb8fe0a64da86cbebe6c7c8a208800860a0800
  | 0, 6 => 0x248997a308200000ae980000ffff0440516400000000fbbfae9a0c60f7dfefecfbf7efdc82008800ae9a08008a209813860a1823ffffffff516597a3
  | 0, 7 => 0xfea2fbb3fedbffe32c6d307fbebc707f00000000ae980000ffffffff5167ffffffffae7cfffe6c7cffffac6c51640000a64d00409a340000fe20fbbffe9bffff
  | 0, 8 => 0xa64dfbff9a37ffff00000000a2838f80ffffffffd366685cfe20fa30fe9bffff00000000ae9b8f80ffffffff5164707f2c6d307f1c3c707fffffffffdb76685c
  | 0, 9 => 0x3ffffd392ffbfe3c3ffff0000cb8000038f80ffff8c4051640000ffff8c40d3660800ffffac6cdb76685c59b2478065c98780ffff8c40fffe0800
  | 0, 10 => 0xd392df93e3c39fa300005393000197a3ffffffff5166685c0000cbb000038fe00000cb80ae9b8f80ffffffff556c1023f7dfefecdb76685ca64d88609a360840
  | 0, 11 => 0xd3920400e3c000000000303f0000707f00000000ae9a685c2c6d73ff1c3df7ff0000fbbfae9bffffffff8e70516400002c6d307f1024707fffffac6cfffe685c
  | 0, 12 => 0xaf7dae7cbfbe0c60fe25fa3ffe9ffc7fa64d88409a360800ffffcfc0fffc000000000000ae9a0c600000fbbf00000000f7dfcfc051640000d392cf80e3c20800
  | 0, 13 => 0x73bf0001f7ff8200fbbf8203ffffffffcfc0ffff8f80d392cf80efdbffff00000000ae9b8fe0ffffac6cfffe08000000718f0001f39fffffeffcffffeffc
  | 0, 14 => 0xa64da86c1024601cfffffffffffc0000ffffac6c5166685c59b2579365c98780ffffae7cfffe0c60fe20fa30fe9bfc7fffffcfc0f3e78f80ffffefecffffefdc
  | 0, 15 => 0xffffefec51640000ffff8e7051660c60fea2fbbffedbffffffff0440fffe685c000000000001f39fffffffff5164701f2c6d00401c3c0000ffffffff5165f39f
  | 1, 0 => 0xae9a6c7c08201013040810232c6d206c1c3c605cffffffff51666c7caf7dae7cbfbe6c7cffffffffd36608008b788e70afba0c60ffffffffffff8fe0
  | 1, 1 => 0xfe20fbbffe9bfffffe20fa30fe9bffffffffffffffff8f80fffffffff3e78f80a64d88609a360840ffffffff51678f8000000000ae9a0800fffffffffffe0c60
  | 1, 2 => 0xa64da86c9a36785fffff47c0fffd878059b2040065c80000a64da86c9e3e787ffe20fbb3fe9bffe3fea2fbb3fedbffffffff0440d3640000ffff57d3516597a3
  | 1, 3 => 0xfffffffffffe0c6000008a30ae9a0c6000000000aa93efdcffffcff0ffff8fe0ffffffff5165f7ff00000000ae9beffc0000a82c0002685c2c6d207c1c3c607c
  | 1, 4 => 0xa64da86cbebfffff000000008a12685cffff8e70fffe0c60ffffffff5167efdcf7dffffffbf7ffffffffeffcfffe0c600000fbbf00038f8000005393ae9bffff
  | 1, 5 => 0xf7df0440fbf400000820000004080000a64db86f9a36785f82008800ae9bffff00000000ae98707ffe20fa33fe9bfc6359b2579365c987a0a64da86c10260800
  | 1, 6 => 0xc18707fd392cf80e3c39fa300000000ae9befdc0000fbbf00020c60ffffffff51641003ffffffff51678fe0dbb2cf80e7cb8f805192478061c18780
  | 1, 7 => 0xd392cf8041420800ffffefecfffc0000000000002c99f7fffea7fbbffedfffff59b2579361c18780ffff0440ffffffffffffffff51641023d392cf80e3c20c00
  | 1, 8 => 0xaf7dae7cbfbe0c608b78ae7cafba6c7cd3928e00e3c20c00ffffac6cfffc0000ffffae7cfffe6c7cffffcff0516400002c6d00701c3c00600000100300001003
  | 1, 9 => 0xaf7dae7c11240000dbfacff0effb8fe0a64da86c9a3608400000ebac0003efdcffff0440fffdf39fdbfa8e70effa0c60dbfa0440eff80000244d206c1834605c
  | 1, 10 => 0xa64db86f9a36785faf7d0440bfbc00008b788e70afba0c60ffff8e70fffe0c605082518340419383ffff0440fffc0000000000000001f39ffffffffffffe6c7c
  | 1, 11 => 0xf7dfcfc0fbf78f808200cb8082038f80dbfa8e70effa0c60ffffcfc0fffe0c00fffffffffffe685cffffeffcfffe6c7c2405300f1004701fdbfa8c60effa0840
  | 1, 12 => 0x824888608a320840ffff8e70fffe0c60d392cf80e3c20c00f7dfac6c516400008b78ffffafba0c60fffffffffffe0c60d392cf80e3c00000fffffffffffe0800
  | 1, 13 => 0xfffffffffffe0c600000718f0001f39fffff57d3fffc000059b2579365c80420ae6da86c9e3e685ca64da86c9a360840af7d8e70bfbe0c60ffffeffc51640000
  | 1, 14 => 0xfffffffffbf7efdcffffcff0ffff8fe0af7dbe7fbfbe0c60ffff0440ffff8f80508251834041f39fffffcfc0ffff8f80ffffefecfffe685cffffcff0fffe0c60
  | 1, 15 => 0x2c6d207c1c3c607c2c6d307f10240000ffffcfc0ffff8f8000000000ae9a6c7cdbfacff0effa0c60dbfacff0effb8fe0ffffeffcffffeffc00000000000197a3
  | 2, 0 => 0x8b788e70afbbffff8b78be7fafba7c7f59b257934140000059b2479065c987a0f7dfefecf3e78f80dbfa8e70effa0c60ffff8e70fffe0c60000000000000701f
  | 2, 1 => 0x8b788e70afbb8fe00000718fae9bffffa64da86c9a37fbdfd392eface3c3efdc0000518300019383fffffffff3e400008248a86c8a32685cffffffff51659383
  | 2, 2 => 0x2405718f1005f39f0000aa3c00026c7c59b2579365c80000ffff0440f3e400000000303fae9bffffffffae7c51640000ffffffffffffefdc83108e00a3820c00
  | 2, 3 => 0xffffffffffffeffc00001013000010237487718f5045f39fffffffff5d7c0000a64df9ef9a37fbdfffff55c3fffd9383a64dfbff9a36685ca64da86c9a360800
  | 2, 4 => 0xf7dfac6cfbf6685cdbfacff041600000ffffffffffff8fe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 291 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 291 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 291 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 291 then wireAt i else 0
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
  | 5 => 141
  | 6 => 1315
  | 7 => 2644
  | 8 => 565
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4d4c43844a6b1ddc4a5f9a53488e379c485d25d5463d8ad94583b3f94381e7d24169d4823ffbac823cf59fa73c23371b3b072c863b069c1c3ad2884938ecf3d737a1ebe935939aa533c694fa32dec1333039fb102f85125b2e23fb2b2ce404102cd2a2b82c67ef7c2c600c8a2b1806312aac2cbf2967fea526430642260344e3237c75e92371884222a0702b202715241cd4ee081c7a4cc31bc771ce1ac0af6d1a3afb631a077bf21a0573f019e47ca119083d6118d73ea618b23053185776b818394c8116b2b08014a0fd921242ca190d0db1f00c4968510a93e83e07a070a506715a1b05d7e32d046bd75b04674300044c25c802e354b501b6b7e3001ac106
  | 5, 1 => 0xd8a97c8ad2db3e84d007e2eacf1b67c7ceb550aec8b1658bc6c612c3c5ff8a97c4fd397cc2e5e368c2cc51babf64bc4bbef0d1ecba4e5f49b7c552fbb19cc4d8b0df5ee9af2ae4a0adec5272aae69947a95ae920a80945cba5df6e2da24c3075a12a51a4a04ca7a09e9bbe0f9912dec29811654594f5a6bc914029778f4176b68d77d7a58c8603068a2cb568864f172a862f03b681ef9514809927c1801e6c57752c5d27749d96e273cb3b9d7156fa556f84a1766e4984ed6e3e612c6d563edd6cac63da6c6672ee65a3261163c0b65861752a365f92fc6c5f63206a5ef8f08a5c3122f957adba3857a7381a57a6400a55b9de70522495d34f6bde804eafd8d0
  | 5, 2 => 0xfde85eb8fbcad3d0f6e44811f5b5c740f469b2d1f07c133cefd58f66ebf21cf6e66532dde4a45db0e460967fdf58774dde61ae49
  | 6, 0 => 0x76d96df076cf9520751eef8073c0d49073b43830722e32e0720ad8c06b1ddd3068f6d4d066ca093064fcace061ff27d05ecc2ee05e1fdb605cdaaf805ca50b20598a42c057a2f1c0566de440557bae705190d700514ad1204f155cf04cdba9204cc8fbf04c9dff704c7ca7904c1c42b04710008042a172103f8295d03a9ed5e036d80e503555d2f034537ac03050af702cb356c02c35f8502a8912302a877cd029b3eb602673f7e0231d6ba0220f75e0211667a01f700cc01f153f401eae11801de8f5601d5f9a901bcfde201b2583f014bc9820140ca1f00f8abef00d9ca2b00c78cfd00bf18a70090f864008a3b47004c81e60037f771001c6bc000142a83
  | 6, 1 => 0xf47b66e0f3aec1d0f1b2ec80efd143c0ed15f660ea7c1f50e9fc0db0e49fc2e0e33c7b90e2146200dfa053f0dbc0ad40db5f94b0db59adb0db32e660d9ceb350d7db87a0d3eca400d0b0dfa0cee65510cea3ee90cce62560c7c72830c5bc44b0c3b8fae0bd4c53f0bc24eb10baf20a90ba7f0c70b9b427a0b9200890b7ae7dc0b7126830b04595a0ab0025c0a6305e50a56dea409f23bfe09d61b6709cf589909cab90e09ba3b3509ae5f2e09a9f761099db1e109806107097fb32f097bd7d1093a5cff092950b3092816c2091a6de80889d267085818cd084d505108265c8d0819ffed07efef6007d0354107cebc1607a181a00779734007793dee07729535
  | 6, 2 => 0x17ba9f93178028051776f0f0170095b516e3c60d16d3029116754f0016597d23160be5361602723615d3fd2b15a93e8115993f92158a6e8a156e95a5156a06a01568f11a1508fbc914da6cc714c27d32147e8deb1439a4161418d8901403688213fe5e0b13fe4a7913f2ead713934f4a1374ab17132a059c131418ed130eaf3312e8a33812e8889912e6d71512a1fe16129c2d5d127daf081261f924124a3054124a06f11235b33611a9e07e11985680118ac7001171be90116b3cc7114e1b6811191146110c9412110b11be1102eca210de114410c7817110a1db74108d56fb10722828100fad0a0ff0ac860feca8e60fcca3cd0fb606520f6ea3620f66ac31
  | 6, 3 => 0x212b78112101407620f51a8220eca7c220ea12b320d921aa20c3fe2c20bd7cfc20b8fef020b71560204b46fe2039fdd71ff1e3f51fe5a0601fddeb5e1fd2ba361fc494c91fc111e31f475a4b1ec054711e9910561e973c181e6c75601e06cafd1de8e6291dbb54dd1d87017f1d71da831d5eab0f1d4a39ee1c95f7d51c8c6e9f1c69b91f1c4478291c06ed161bf09c081bed91971b9c5e751b87cf761b64b0e11b30be7f1b2f010d1af080381ae554351adb2ecb1aace10f1a9fb1f11a2c019b1a25df461a24a5611a10361f19f7414419f0853419b9c86819ae272419a4c687199261ec196a26af18ee4644187e2fd5185ae1601843f0b21815825b17e72340
  | 6, 4 => 0x289ee267288899a12884ead12879578928682de228638cdd28345cfc282951ab27f5688927ad6f2427a098852799f5f4275461f52703085a26ed46ef26df838426ca9fac26afb4e626512a1826345a70261c9f2426170d452615fb7025dc9b6c25c887c4259d9ae02597b424258dd42824f7fe9d24f3166f24d6e1c824a4f1052458270c244bec26241c1024241bd6002417a42e241394c324125337240d11a523f5ee3523ead74523d9b09523c5c8f2239ac0132374b2842373e1a2235af793234093fe230caaff230c5b4722c53f7a22b4741e228932ab227c8dde22725c462269dfd1225a720d225881c1220d095f2204d48e21f40ce021aa047621a82d2e
  | 6, 5 => 0x31c3429f31b711b031ad60fd317d22ba317212b8312d445030e62ab73045aee5303d3c253019ee573008d22f300876762fc6833e2faf50962fa4693e2f9aacba2f9896a32f83974f2f6a8dbe2f16d6662ee623c42edaf1f22ece18e22eb279cf2e61000b2e5295f42e4444692dd6ffb62d83b4092d80ed182d575f602d4ed0932d4ce9c52ca7cc942c93eea42c6400eb2c38d3472c1fb7682c02a5fe2bedc5d12bb3a9b02b95dbd02b86667e2b5c24492b5781792b4fd7bb2b3aadc32b3987962ab3b9702aa5d5152a836b2f2a787b5b2a4abc0b2a41149b2a200d222a1cd32229fd757229f046542979221b2946e210293f63c528fc70ce28d82d2228d38963
  | 6, 6 => 0x3ac119a03aacb8ac3aa4143c3a9453573a31691b3a044dd339bddf0e39ba7a3d3932ec5538ed2a3c38d4e88738ca12c638c2cc7738c006bc387d1ace387414dd386a73d93860a14c384d0531380b79f63809662d3802995b37f139a437e92e0f37d92e04377b881b3745fcec370ebd7436fe038736e6415536d688973689b529366e59d636499a9436369b91363017e73586dd8035743994355e437835191c2734ee2f4334c6df3d34bd92e334b9130234b4ec9a34ab5128347f1cf53419aea833d88edc33d11c9533a6ed97339a36b63390e8573378123f337507ce3338b455330110fd32fc7e7c32bfee8332b500dc32951f29325beb013209c3cc31d38308
  | 6, 7 => 0x44ddb33344498b79443e78e943fbe58b43b2872843aebfc643a5743a4341fe9b42e1846c42e17cba42ad9c65429e41fd421e5f3741ae4a0041826078417aa06a416c130a413b8445412449ab4119d68040d5dcab40b46f8240a741a840649337405e2bbd40416ba74034b7354003ad2e3fd8cb713fb9c1a73f42b8ee3f082ffe3efcf3873efb88b03edbd82c3ed42bb23eba6e693ea1fecd3e36b8273e242ad43e1d34483df477883d6773c53d22d0e43d02b9c43cd4486c3ccb2b353c9d7e283c5a5e5c3c4b3a123c331bbc3c307b343c277caa3c07c4dd3bf368d73bcc4b8e3bae7f7c3ba67adf3b9753643b40bbba3b3e5a343af4b34d3ad79f7b3ac21545
  | 6, 8 => 0x4ebf1ea34eafd8d04e9fef134e3b60b84e302c204e240b844e1f899b4e08c2864daf56ba4d947f0c4cc9452f4cc6026d4ca3c5b04c957e764c85d4c24c2af8504c272b804c1c9aa44bfbd46d4bef001a4b94a9374b5859404b4d31944b08b8654b0113f54ae3c8134ae179954ad70ac64ad4e4b74acddbf74a625d424a4aa5204a1a43b049c00720497e06634972eb684965d546493a2765492cc78548a662ee47ddfff847b065f847a3798547741cc4476ee943475c0e594747c28e469031514671e38e464f0ebb464373e14632383f46222c094613b02845f7fc1c45f7994245ef580545df942c45c69a8745a18c34459e348345543e72453a09ba4514342e
  | 6, 9 => 0x58ce9ac658bcfd235890b81558594f6758255dd657c70ba957a6400a575af02957540f4257381e955697767c565b55415655d8c3564852af560e102d55fba6e9558acbc455528f8b5548907f55482da5553fec6855172eea54f2209754e594f754af237854a4d2d55472119854703f9a5456e3615444c415540db02354083c6f53c43edb535ca1c65335f5b3531a03845302f5f3528a2a08527565cf526b65fb522a864951f280be51ea6e8d518cd9e9518a1b8951551b20510a117650fc577850f10a1b50e013e250a2dad3508cbf0e5054d992504385ab503f5932502e59365013bded501360e84f85d0be4f02fe524ef442cc4eed922d4ee4194c4edff29b
  | 6, 10 => 0x62facecc62ef45bf62e2560662b9d8a9629e1daf624056796201fa3e61db8c1561d91fd6619b4dce61113cc260b5f0db6085102b6058f4ba602fe5745fcdf8475fc3552a5fc21f205fa5e51f5f8dc4f65f7eed995f64ed2d5f499c5a5f3c4d2a5f26e13f5ee0606f5ec1dbf25e595d575e4ecef35e498fb65e3814425e3760445e0b954b5df3516a5dd275755db6e07d5dab634b5da858db5da62f275d9c3db75d97b4845d8ac5d65cce0c015ccca9bf5cb15bad5c9afd395c52cea15c3527565bdeac135ba162df5b963d7f5b95c95a5b7b8cb35b2c64545b295b815afe46525ad5f2d75ab952045a78ea635a3605d159f67feb59d35ff159574b5d592515aa
  | 6, 11 => 0x6da9f1ba6d9d1d886d94d6746d6850e06d4cdceb6cfbf7ae6cf483566c704b8d6c45d8a36bbf9c2c6ba2e3c56b749b936af1f7426ae6d1e26adc551b69fdfe6a69c97ec669a95f9d69904ec9694fe006693625156930cedc6923f45468cda02c68c0e87868aa067968a7dfc06882ee0d6859eedb681b6a5368134c3a67ae2a06678d49496775f23967734ea96717daf666ecd00a66cccaf166b36e7e66a4a3a5669c75556651ba0f6647dd9265ff6a2e65d1868a658e4a6a653c249464ba1bf664b06826649b1acd64816ebd647a57de6424ceda642233b064201dfd640d4af963a777c463834aa46371b14a63408f71633801c2632c3492632b41c66307a406
  | 6, 12 => 0x78cb254c78a074697886b97878371883772d50a87721d81e7721a8cd76f13e7776d8ac9b76bf3839764eac46764d3db5759ba135758c4b04752c5d277507a07774e3b55774dedecd74ae3185748728a37479db4e7429a63f7427dab473e5b40073d24e98735f56e87314c9f1730a627772cbc1a672bc591a72b3da8b72b0ab217298639c71ddd380717871f671347e7f713453707129b43970ebe23170dec19470b9ef8c7098e5e87096fac4705d736f70311ce37020915d700ee5937006853e700364166ffc45b46fde79db6fc9808d6f91d3996f3ce1986ee9971e6ed675066ed44ef76ebdd3a56e8cc7816e804f296e44ae556de07b1d6dc9b1f96dadd5f0
  | 6, 13 => 0x830604af82efd65982c8f40382ae82a2829e911e8296401f828af99882872eca8278af5a823172d881c69990812e67e380e9f4a880dc36b180c7e95a80ba614480b6dd79808545538084e7d38032bc35802f55f77fd9ddf77fd575557fae07d27f85c0f17f439be27f3f757a7f39b5777f37a2787ee2210f7ebfb6277eae177c7eab0d0b7e73597b7e5dc07f7e1a823a7e183c017e032f7e7dcaccc77d8e09817d3385be7d2fce9f7d2f9e9e7d275ffb7d19276c7d17b6c97d02e5407cc5a51b7cb729807ca423e57c710b3d7c2cfebf7c19adc17c11c9137c09d51b7be1e93c7bcc9cb17b5a6a577b3b493a79da5a5a798a9fc47951f9cb792cb17478e550d0
  | 6, 14 => 0x93c13e9b93a4b7de937c2234937393fc932b8eee92d5c5e692cfde1a9285d526922758ce9101083b90eed04390e0d01290b2209290b01239906cdee08f78e0ca8ea4ff558e6a85208e17b4978dd9ba2c8dd6afbb8d5005f68c95ff338c82584d8bfc5acb8b9ab91c8b8de4ab8b8880c98b7d93228b7197cc8b625d768b392fdd8b37f3058ad14cfa8a7a9a9d8a36abd28a34f76c8a2f0bc18a18015f89207eda88931dff887b825e881f883d881bb9af8805db5f87c4a4168787ace687825db68755af5187524ebb871bdc8687191cef86865812859ab80e857f3c2d856b869a84959beb8485fe9884075be383a276fb833bb76a832e4de4830eb437830677ff
  | 6, 15 => 0xa3593c72a3536a93a34fcd69a34a299ba311d2fea2e2eed2a2265a49a1b41d96a0fdb8f1a000a69c9f8fc39c9f72cdb89f3f73b09f2f7f849eef239d9ed629319ec9752d9e3c3eec9e1e9eae9dca5ceb9dc48e399d97fcbf9d7ba7379d32ad139cea49f89c8989639c122df99be693969bd2ecb09b2dbd0d9b2d63b39aa59b5e9a77a5109a72735199e47e9199858bcf995c9450993d801998c09a8698b0a30d98a27c42985e5cbe9852c3d2979a14f197942e3e97713614972a7c9e96a643b496a5b6769602e23c95f3ca5195ae11da95ab193295a3769e955cffc6954abca994f4f3e194eb4c7194cda74994cc126c94c1fdf8944b700293ff390693e6304e
  | 6, 16 => 0xb3acd54fb3890372b36ec320b2fa2c5db295c506b242d147b16bea9eb0f28c23b0e6776fb0c18690b091d709b088540fb06e2521b06cd22eb06b3dd2b0499080b00d48f8afbf548eaf435036aee8852baecac303aeb94fe1aeafbaf4ae787120acd99b96ac7d95f3ac64706fac637b96abf19a83ab8765cdab857edeab21f2baaaffe8ebaac3ca33aa7e5170aa7ac7f4aa6ee141aa47f47ba9e08019a92ac1d0a8fc3611a8cd190ca84dbdf3a8422d84a7b6b997a7b3db04a7766af4a757329fa6eaa954a69e4eeca68ff546a6512ef0a63e382fa63adfd7a6069ca6a5ff7a0fa5c42affa5bac3d3a5337e14a5305344a4fea63da4f45d4ca41ca6cfa3c9d0cf
  | 6, 17 => 0xc3b88966c3a85e1ec36c3c6dc2f32f9ac2d997d5c28a9bcec26f0fe0c24b2f0bc1e9ea49c1caf03dc1476dc4c0cd3770c09075edc07e302bc05f4b75c021bcacbfa4fd38bfa3574cbeee04c0beec9c2bbeaced51be6ef2e6be22ecfcbde9dfc8bde4f291bde43e23bd6bb6a7bd564a86bcf4bb6dbcdc257fbc9d66d3bbbc7503bbb26e0dbb7f8b05bb5c098cbaa78cc5baa632acba35d9a7ba04a7adb9bf75a4b9968a82b9719e2ab9695cedb9653685b9474c6db93e8312b931e345b8f2580bb8467b77b81163e6b79a28deb7074dfab6c5d4eeb6a60560b64a8591b62fce1db60f2821b5cdb6b3b569172ab529115db4f3788eb4e801bdb4cb91efb467f503
  | 6, 18 => 0xd4c2822dd4b1e453d453aa49d429749dd3ddd85ed3db7257d3d188a3d38c8742d37e4266d378278cd3225edfd31fe5fed2bcd0d0d2a4e404d24f222cd1bb8cead12290fed1085540d077163ad01a2abccfffed1acf994254cf87845ecf64d69ccf25d8b5cf2569d9cf1b67c7ceb3d768ce2d77cccdd66c68cd736896cd5d8b38cd537ce3cd34d286cd32fe06cd2d3cc0cd2ccff7cd158278ccf51d18cce01f45cc454fd0cbc9927ecb406981cb210aa7caacd43fca75a763ca617ebbca345165c9d24619c9995479c973c199c959e7b6c9553c10c833b8f5c803b5f7c7d0e849c75b09abc5fd8e5bc50315e6c502ed9ec4ebf77fc4acc54ec3d1aa84c3c2845f
  | 6, 19 => 0xf2856546f2323363f1d497c3f19cf3caf17af885f0f66ff4f0733ccaef8bcdfbef7540d7ef1b8df0ed8a19c0ed190208ecd2e6f3ec843494ec4582deebf14246ebb11d6beb9e1ad9eb6741f1eabe0f5ae9fa9affe9d43b76e986d3dae829b52ce5c53e3ee4e004dee449360fe37a0900e2ced6c9e27e3191e275c7eee21eb71ee1ef8d84e1b8bf47e17cf3aae17ac4dce164f719e15e2f6ddf8255b1dd825290dcc9e4eedcae1f9bdc7dd123dc388d31dbc78eb0db52e72ddb078307dacb00f1daaa069cda90fde4d9fd68a2d987ca57d9084f52d8d70c68d844a4d7d722905ed65e635cd652a91bd5ace93ed55324bed522cb00d51552b6d5021c28d4f8a1ac
  | 6, 20 => 0xff92bd43ff50132fff240698feae66dcfea4e05efdf4a2a0fded9a48fdba7997fdae2d85fd9ebe78fd701dccfd03f230fcebb45efc8c96b5fc813e75fc48bce7fafb5918fafa525cfaa90a06fa97d1d8fa0ea3bdf8a70625f86e0c57f80fa0d3f805289ff7f4af39f77c0b91f765cf57f7560a7bf6f0178af683f982f6504e92f64ccf56f55bae90f3b47694
  | 7, 0 => 0x3ddb4b703dc30aa03d42f3f03c598cf03afd08103af162503ad58cf03a7a7ad038d424b0361e5ad0351243e0312e37b02f9226f02f6c71502e65fec02e42d5302e28bdc02d65d1402d338cd02c4fbd302a7bb830294dda5028e484802714fc4026e45530265ec6202596bcb02463e470233d51402210919021cc56902137a5001dfe0b301c3552d01bb2cb601b97cec01b60d1501b3c5c5017340e7016bd1af0167dd2501387c5e012e2fd6012d94cb0118105d0105986200f8abef00ed4cdb00e52d7e00d64fc300d4b78b00a8eff1009e5f150095b9cd0091a9e300918f1c0069d022005394b10045ce3a00412c3d0023a49b00161144001528ba000747d8
  | 7, 1 => 0x7b0971c07a1618d07850d3207780a8f076f88b2076e1a64076d5b7e073f35800735b008073325e007318e47071ae8d3070b6e2706e3a3cb06dd0edc06dc1cba06d1ce7d06d1977a06d133fa06cf00e606c841b906b6b95906abd1f106a947f1069a0df00674bcee065b88aa064bc907064b238c0635b73c0620bd3c0612365d060a4b7205f6b71805eac08505dba0bf05c6c8a205b78e4a05b2eac505a694300583d1110564b381056404970560aa72055d2908055be94d054819710533fba60532d23705085d7004d4175504d064d1048bbb230482adbf04715e1604670a8d043d33b90438fa7d042c3d300405c08203f53a5403f28e3f03e863b503e01529
  | 7, 2 => 0xb66943c0b64c0700b5d6d290b49210b0b24a2690b2284d00afaed940af60df50adb1bc30accf95f0acc9fe20ab1ebd10aaa5a0f0a9cd3050a75aa570a5222730a51d1c70a49c2db0a3643350a2d480b0a2632930a1bf75d0a0f27a80a0eeb570a01adfb09d41c9d09d0162a09ca1cde09c8d28f09baeccb09980d660993718c098a34cd097b206e097a53e009691cef09646595095572bc095537f909521c5709413bf5093db6800931d263092f65e90904fa14090422d808c04d1d08a584ed089e50d00895d519088ec9d50883b66b087d4564084975360844a46f081475360812e9d208028ac807f8a01807e60fd707d513eb07c52b8207bdaf2907b7fb56
  | 7, 3 => 0xfdb63180fd8b3870fcf05c80fcdb3e10fb89c5c0fb19ba80fb172a50fa21c940f9f8c4e0f8e768b0f86cbb10f6a88660f66eb650f5e8c8c0f52f7e70f4d50c40f44efe30f342ea80f27162b0f232de10ef98ba80ee047db0edabba70edaafd50eacf7b40eaaa57a0e86711a0e61175a0e5a0b6a0e4468b30e41de8b0e29a17e0de050250dde4b6f0db5f94b0daeef0b0dabd4840d8e646b0d4b6ee40cfdf2310ce1239a0cd494d50cbb9b490cb396660cb2e1170c9328990c8fcf4b0c7d955a0c58bb520c3fdd5e0c3025590c23ba7d0c1f09b30c11c00d0c0fe2340bf1fbec0be15d200bdf8fea0bd38b9f0bd00f4f0ba8a9e60b9e8c080b7a8be00b70e1e8
  | 7, 4 => 0x145be6f1144ddb3d1425a526141f8fdd14157e51140b4313140467c513ff4d9413fda56313ec0a3313ad7a42139e8f96137227ea1370e8061332ca0112ed65f812e75e5712d6319e12b621211288b046128091f1125667471255565b1238304e123241fe1231c29f122fef111229b7271223cd30122391de11e861ff11c9fc5911b4999e11ac3450119a2057118ab44a11881a5e1182c6e9118205e0117ddf401142a669113fcc38113c00b6112ec5f5112ba951112b6c90110fc78210f31c5810ee709e10d0ce6c10c9a57610c7913810c657ce10b47c75109959ad10987933108cbea210873aff107e292e1056c74b104dd56b103915950ffd599a0feca8e6
  | 7, 5 => 0x18287b19181b9df31810e180180be6e417ec8ed517e4f71b17e17fa417c0c8c917bee38a17be0f8e17919cb6178b0996178afd72177042611769b970176707ad1760c7b517531f2b1747ce4017340f391714a0de170706f517012b7f170095b516fc749216f8c3a616f738fb16ddbd6216c4ecbb16bdefe116b303a416b0e23816a7a1ad16a13f011697e19f16936a43168319a41682538b167ebc1d167616ca1629dc5716202697161b6076161a947e15ef008615c5698315c20c2115bf0bfb15b4c0a7159301331586e4e015822a4d1576c63c15653d68155cc95715303b881515e2611511f02a14fbddd214e6f9fa14c1c47914b7c4bd14b70344146907d9
  | 7, 6 => 0x1c4e86941c4478291c1284641c0feb111c0377111bff47e41beeb5211bdc203c1bb8628c1ba9074c1ba123781b9b06e31b8f4bc21b8240731b67bfdb1b5aa7ce1b5236211b23c71b1b0cee2b1b0c122d1af080381ad58c451ac426e21aa51f3a1a939d131a82a1991a812e9f1a6b10fc1a506ed41a3f93451a3c6d051a28899f1a256fb81a1046591a0a201f19f1274919ed676819d6e25419b9c86819b45c2419a27999199a573e1986d798198257a319729319196926bf1968ee0f195e4838195708111935b4981924cda4191c88071915a6ab19006e1d18f4e10a18f4153718da7e6718ce2c7618b26e2218917f94186b8f5c18569815184e84e3183e4131
  | 7, 7 => 0x2051b98a204cfb9c2038101b202b40b2202715242014b8841ff8840e1ff874121fe9ee101fde3fe01fd910571fd7cf621fd17d591fcef5c61fce16b31fc1b3651fb5a0c21facd7a31f997d081f904b671f89a9f81f8166861f7c6fb91f7674491f35a1691f1b3a151f0fd3db1ef020b11ee037e11ec8cee61eb1f0a11ea89fbe1e9a33da1e90f7041e85d81f1e82e74f1e78bd001e6e6ef41e2f7dc81e2098c81e0ab7b81de527be1dd933891dca328c1dbf2e791da3b7e81d87017f1d7fe65b1d7722761d7550671d64beba1d51cc141d29ee631d2962ec1d1d84151d1a31a91d134ea11cff836e1cbc6c011c9f7e3f1c857ee71c8242da1c6ef0421c54452b
  | 7, 8 => 0x2461748c245634cc2452fef1244c7235242a74e02414ac9723d61f6823c9233623aa13392394a64e2389cf18237396c4237151092354fc282320811e231e048e22d42c9422b667a622b12ef022b0f35f22a39c5a228611c72284b3332278eb6c2272c853227061a4226708832254b62c225227cd224318f1223fc74c22272e9b2222d26421fcd0dd21f5914321d8db4c21d8207721d2836121c06e8b2195a69b21883b572185dc37217a4b8a2174264121677a512161cccc214d3e85213b82992118d8ca210940e42102b3f420fb4f1320eba2fb20e5768320de48f320da045020d35b4c20cb0c8a20b6d82820b45b6820b14afe20ada89020977a6d208e6f23
  | 7, 9 => 0x28d581f528c7a1c428b7dffc28997e9b28992b9b2885da4d2870857728663b0e285eafc82807443f27f211d527d6d48b27c003a927bf8f0327bc613b279dd74927872db92761c81c2726dd4726f3c2d426e77b1b26d06c1026c65b7f26be4e09269d0485269314442692a93026512a182647cd5e2613f6fd2609b8e825fd7cc625d1e1fb25c92d8825c5d19325c57df725b758692597e2692579079a2566d73a255eaa5025492096254384522539909d253426f5252ce78025271dcb2525ce5d25171e0725044d2725029ba324fe889724fce11724ecb71b24d5ba0324cde72424c8e15624bc32c924b28a9424a4de902485e17f247e0a25246a0b8a2465f4e2
  | 7, 10 => 0x2d9502332d4ca52a2d0b08af2cf45da32ce31b062cd48a3e2cbfb75d2cb5531d2ca651be2ca5acfa2c9c3fd02c81bcac2c6ac60c2c60eef42c35d6762c13df762c05dd8b2bf3edcf2bb167452b9f72c22b93415e2b8ad2742b6d142c2b411ce62b3e9fc02b32a9b92b3290202b1941312b18b8892afbe5a92ae3339f2adfe0252ada82fe2ad101ba2acb48102aca669f2aab3c312aa950482a8f35402a7ffae22a7f3f4d2a71985b2a5f79ad2a5af2ea2a41149b2a335b0a2a20277c29fa197129ebfa5729c7eca729b4905c297cc0d4297400f8295f74a6295ab482294551f0293c0fd529368a86292cb8d42920d6ee291f14fd290449ee28e13c0c28e07b21
  | 7, 11 => 0x315e9a723157be82314ce6a13128b4da3107d3ae3106a48c30f8fd8130f28d1230e763cc30dae18130da716d30d3ff1530c2219f30b2612f308ead5a308a8d7e307c574130640fb2304cf6a43037a380303247ff302f8f99302a0ae3301c9a4430170cf32ff39f242fedd83d2fe8cc2c2fd90f922fb4080e2fb342932faf50962f9ebac62f60d99f2f3d7c162f33f4072f29a4ba2f2664432f0e601e2ef590472eee210f2ecd445d2ec7b9562ec3c8822ea15e5e2e80ed852e6bce782e65c3952e46958b2e28a2bd2e1d68462e1574652e1488072e11824d2dfd8d012ded15fc2de25a1b2ddbe4da2dd66c822dd5e4112dcf806a2dba570b2db401b12da45fb0
  | 7, 12 => 0x3578c84e3576bc2135747c403564cd08355f55463553e225353ffe89353f36783532e67c350939373502d30834ff8d1634d1c21a34c7ce2534aeaf2434ae4d7b34a2d8da348ee9a3347d7be33465f32b345c55333457b9423434cfff34300a76341c5d5033f8b6f933f6876c33e033d933c385f433bc261333ba9fed33b8069c33addc96339a4d6d3395cf30338c9ad2337098c03355cbd13326806b331102a8330c45153306887e33036e7132f5b1f632dfd22e32dfb21b32c4c0d932b0148932ac8e8132a2983a32a1551e327c882932681bf4324aead1323446193227dcef322057b6320f02f831f3ad7631eb022d31d5479631c97fcf31b7265a318eb2df
  | 7, 13 => 0x39dbea5039c9195e39c2e4c239c22cbe39bb472c39b00e10397c92923977cb6c3976307c395f96ae3946c7173940865e3928b26a391f6c3e38e99df938c4955b38c12eb93895e6533893beba388ed17438879a07387d4d373872f2083849e4bb382d8f77381516bf3808745f3805db1037cad22737c08b4037aba67c37a336f5378ac532376cca45376a4f69376907f137410a95372231663720ad3f371be0213709d18b36fc90e836db17c736d9930836d7c21c36c90eb036c0b59336727dff365b88e6362b0c5d362670f83622fc1e361b2b21361a875c360686e435e7bfcb35c4726635ac22d835a1263435907712358f846f358ad93f35823129357c7759
  | 7, 14 => 0x3e4480d63e435d163e41d5433e4085f23e313e683e294fff3e24e9a83e1e6a8c3e098a5f3e0301fa3ddba7eb3da22b0c3da049b23d964f053d927cff3d7b3eea3d71fd593d5db2783d51cce33d4d12c53d35d18c3d1f58a03d1bf2473d1bc8603cfdbc0b3cfa499c3cf963813ce794db3cd921923cc98e253cc314d03cbf200e3ca233863c9e943e3c9d398d3c7ebbf73c7bdb083c5fea2a3c4b2c0a3c104bc03c08061b3bed95723be02c023bc75aa43b8ba3563b7bc3343b7827f33b6671ed3b62a3043b5e08753b58f2743b388d2d3b1a4b523b02a7df3aa128873a9deb413a936fb93a8927f03a6372fa3a5731083a5372933a4153e53a1fbb5339f7320a
  | 7, 15 => 0x434d0023434b0b8443327a6c432c864e4301e80f42fc4e1d42c12d2342bb8ad942b870d042ad9456429bb670429786a6429678e342869af8426dd9344258c7cf420c355541f44f3541f305b641e0677f41ce3aea41cae48541bbd4fa41ad18104197cdb14170ec194157c9e4414e70624107babd40fd5c8940eda65a40eb971d40e406e840c8eea3408d53e24087a18d40710ef040677ecd40587af6404331cb400c1e22400633023ff414543fd7ff193fc6f07c3faa646c3f82dc623f73c4e33f6527fd3f633f803f4bef103f4469d73f0d3cfb3ef869953ef57a873ef2c9303eca76ba3ec4f5c93eadf8b13ea34f7a3e8c7c4f3e7774b13e51fe3b3e4cdb07
  | 7, 16 => 0x47a969a647a7bf18479295b9477e23da477294e6476ee9434758bef7473de1b2473c5cb2472eec96472d1a59472be22546f3f1d646eb3efc46da15bd46d9577146cfadf846c6e88746bf151146ba482546b0993046a31a044697f60b4652360e4646e00c463514bc462698db45f4fb8345eb319d45e42abb45bd00e645a4de7d459ded534591ff1b458c1b08457ce102457390814566e4914561370c455478e345256a4c4516de6e450d58f644e3171544d8eb5a44d2c58c44ad12d04488eff644837adf4477af8f4433319843ff470e43f8662a43e3fd0e43e12dec43bdd24743ace99643a70ae543a5743a43665c3643619ea34358c7ff43546aa6434f2296
  | 7, 17 => 0x4d20604a4cfebf194cd3f7294cc68be54cba213e4cb7f0c94ca9aba14ca0b7c64c9ad3b34c980e0e4c8b8f134c87034d4c4a3e6e4c42ef004c36b62c4c2af8504c272b804c1021324bb6a0f34b9c124d4b9779ef4b6fa6144b6d7f204b6ac4ff4b5a26174b550f714b4480574afcfe734ac781234a9c663a4a97a0934a7fa04d4a48e1604a058ddf4a04bd4649c6fd4349b6faac49b03c2b499c20a54947c66d49313e4e492a2f2d4921b5a348fdf2d748dcf39548c10a3548b02b1148ae4b2648acad0948a98b88489e7dbe486b9cc54860daab485e935b485d290d4852601f4851f9d248335e00480895304804f0f947dc3ca447c2ddf347c0936847b78d77
  | 7, 18 => 0x51f0381351e1ba9751db4f1a51d54e5151cea8ce51b23da851affe5e51aadc6b51a3c9f0514a20395135c4a8512733bf50f73d0950d022c950b9f53e508bf315505729215047ce89504385ab503e3f22503e3abd503c2b805013ea855008758d4ffee2eb4ffb3acc4fd835f04f961a4d4f8a3cb44f88446d4f84e4414f69f5e04f5a6fd74f47ef4c4f419c344f28937c4f2308104f1c75a54f1775264f13b9f44f0a347c4f09552f4f0819274f03a1c94ee60e444ee29ddf4ed160d14ebdb7684eb232304eabf50f4e9e4d854e94fe3a4e5bc7d14e5a8cf94e31041e4e2ff7f04e142ea64deb64974da171e74d7c1ea04d6d7cb44d5a1ec24d5415874d288524
  | 7, 19 => 0x56125a7455fdc57d55e758a955e3586255e1749655d9162255d3a9eb55ca845455af346c558827b05582580355784b9c55733494556da6c75565a4a3556115e6555728c2553eb09b553bc6005529dc49550f9dbf55073dee550243ad54f4926e54cd266354bb116254b1cb6f54abc921548e179a547db453547d8254546e3f885456a21a54566bc65431b23f54132bd553bbb74d53ae9375539e25065396465d5395b0f553857156537ad372535def0f534fdb71530f7a3a530dd69552f219fd52d27e1452ae215d529fb6f952996d675292b283528cf08452631c12524b30b652368d01521c231652131f6c52084b2c5205fd8a520551e45200f47051fb152a
  | 7, 20 => 0x5b3f064e5b26af105b212d615b10def85aedd26d5aed0b785adffc4a5ad8fd485a910ab55a762c4a5a757c235a656b815a63a30b5a60bf715a24f22f5a24817b5a1effc55a1154915a06035559dd40be59cc2a8659c808ea59bf3e1359b8f8d459adaf26599470e7597460c8595bb8d4595870de591450ac58fc5c9c58f3fde758dd2e8f58d6963f58c2ef5958c0f65358b5a95e5896b7bc5884b1ee58612ef158119e9857ef772a57c41e7d57b5072c5789f01b574a3c07572f6f4b5718f8f757106ce8570cca15570607de56f51c3656f3747f56d76f9056d73f1f56b41d9756abf8c1567f93a356713ef9565e118d565a3d7756590b95563a36375618d38c
  | 7, 21 => 0x6006ceba5ffed7895ff7d54a5fcd3a315fc3552a5faa2c4f5fa7bd845fa624535f8feac15f66e6445f5909f05f4bcf2f5f48864b5f32ed555f16df6a5f165cf25f0fe0325f014e9d5ee6aeb05ee334925ee0e9d25ee0352e5ed1d7c75ec7e9dd5eb20b5c5eab043a5e9230975e8bce515e88f3ec5e7132cc5e54362c5e4e7aea5e4644e35e3f5ca45e35d72c5e2767d55e0044cb5df3516a5df298bb5ddf67e95dd275755d995c535d4631575d068fe35d017f515cff8ca15cf2064a5cf0a9455cb8336e5cb2738c5c90af7e5c8e9f345c8c99095c8704475c46243c5c4617e25be7e2d45bb9c0fe5b99d9e55b96d7675b874a8f5b7b8cb35b6d297d5b60eb4b
  | 7, 22 => 0x65cda52a65c078d865af630c65aea5f0659a579265949f4b6575a4166564da55655c4e5a64f1c4cb64ef0a7e64b3ca606438425e6430b85d64170e50640cd66f63e43a67639d7a81639a5bfb6397fc72638246a2637ba882634e7c64632a33a46323e1a16311e73162e1216e62d6318562bc2e5c62b4f35b62adb27b62a0e515628be68f625d944d6242ae606241b5f7622d0e096226436761f7222a61eea8e661d9161e61b0ce8d6184e4f56178d6cc616dfee361515b05614a3f2d6142d5686142791d61113cc2610ca97860fd5a8260e6e5d160e5b79460d35735608a602b6088d7de607e89b7605ea918605c2bfe603fd012603ddda4603482b56013f455
  | 7, 23 => 0x6a0ced6c6a03c48169f43b7669cae70769c6108669c1909169bc6b2669b64845699d81266991695b69904ec96985d502697c5b6069658e9969627b626951e5e669506ea2693e0e7b692befcd690ef285690758b768ff83c268e6746468e24a6468e057d568cd9ffa68ca237d68bee2ec68a3fc9b689777d868832f49683ff35c6814c4b167f8c41b67e20fe067d44f0c67c3a34567bd3c87679b211f67967091677efbbb67796d5c67729a9d676ecbc2676e54196767de4a6756ee6f6739e7116722ad0067059b8f6700896266f87fdc66e4cb6d66bb724e667cc29c66606e58665d5e786658320f6653a3d966531f0b664bccff664169d9662141df65d9faca
  | 7, 24 => 0x6f658ee36f508a4a6f4eac076f43ea976f2f67706f1f7e7a6eb17b956eac48236e991aae6e7696f56e6dbd796e6656486e0cd92a6e09f0ed6e02eec26ded4b716dc5812b6db9340f6da19bfd6d939a626d7ee3416d7663b46d6cbf2a6d4f0de56d025b646cfbca986cfa59176cee2f236cdc10756cd1684b6cb455396c9b7dca6c9372ab6c936a8c6c9139b16c873f416c6b07056c3d6c836c24c4ee6c0ecbaf6bee9c076be971366bcc8d236bc2830b6bb38dc86bb1a9576b7e56f36b78b4ba6b73aeec6b3555d86aefe1a56ad9b6196ad97ffd6ad963c86ad5748f6acb85d86ac0678d6ac0491a6ab17fae6a981a826a94442f6a7bb2e16a4247fd6a38ec4f
  | 7, 25 => 0x7527fdbd74fd500874f8aee274f44fdf74f0902f74d9cfda74bf559d74b13bf6748d27b17484cbd374730a65747215127440dbf1743129e873f750a373de7fd073c4e75773b7125c73b59d93739f2b39737f8d32736c3eab735d6ad27357c9947350c393731187ea73030c0972eaf05e72c6c33e727ac8077231b5d1721403af720cc2bf7206812871fe46de71cee00e7199924471686d2e7141ec52713315ea7128b0c3710533a270f3945670e551cc70e3ee0370db175f70cd5ae470ac39d17084376f707dcbb870694de3704a659070397887702759d96fef05cc6fdc58a56fc727d96fc2e55f6fbc3fd26f93c2616f926de26f7696206f6d0f5f6f6bb680
  | 7, 26 => 0x7cf70da37cbd2ffa7c85f1297c765a027c4862047c1ebfe47bd8a2127bbe961b7b8055d47b7c8fb07b594b057b103aa87a7add177a591e0f7a2c29837a2a4a7c7a264abb7a2269da7a15a3c979fd2fbd79f2dab479e6d0c779c53e6079bcff067984da57798382f1797b37ee7976ef16795b686a7933923e79125abc78eda74878e7729778ccefc378ba6f2e789ffcfc789e7b0c789d0a56785ddb1277dfd53c77dbdffd77c708b577c4255077bd37d87777aedc776cef35775c2141773a24fb772d50a8771e700576e48b8376d220ec76d0c1e376b872ad76883f0f7683bf93766a83c4766667f9765f42f57631c5f176155b5476010ff075e8794b75b1a7e8
  | 7, 27 => 0x82f3bceb82e3654682d0219582c9e5be82b18e6982b0af5c827bed6c82621c4d8253a06c824705c48243fbff823ec6e48236f38f821c9d5a82154e12820ee78981f7532581975c2381957b358147aab08128f3f3810bc5d8810ac0a180f9bccb80f4170380de33ee80c5a2ed80c09e798077f719806943d18066a305805f9bca80355c7f803070bd7ffd68267ff196777fca39d47f8349fe7f6c93bd7f68fc7a7f4a638f7f348d087f2e03877f295a5c7f1dbf9e7f17bc3c7eee8de77eeda02d7edf668a7eb814087e9f37be7e9642097e4c27237dec58af7de629e77daf3cfa7d68d6d77d5b202e7d5a85507d5383257d4a419d7d3d964e7d2fce9f7d15cdf3
  | 7, 28 => 0x889d2f59887b09918875e2ba885f34ee885bec338856635b883806fa88352eca88320b9e8820d24187ef3f0887d4a50f87d4997b87c248c387a82a1f8782d64e874a584a87410439873c288b87276c6e87263362870dcc3b86c8433f86bb989c86b369b7868b04e4866ab4e2865fd91e865a602686453eb9864345b3864120378602b0d385f6bca685e61f5f85b2a22d8575445085721f6a8535915b84f2d5e084eb872d84c9382284b77d6d84b1beab84959beb84789220844c13e6840206a983facee083f73f8a83f6625883f484c783cad9cd83caa13d83bf71ac83b341868394a9d48392ebcb8369a809836650848363c3f68328c4a28307a6bf83079e27
  | 7, 29 => 0x8f8b65ae8f6f7fe28f577a9f8f533e868f4ddcde8f2f8aec8ed3aa658ecc8e8d8e625b0d8e3d634f8e3270a98e032ec18db72a9c8d9ebf6c8d8425078d7ea7078d7869e68d3aeff68d27d7738d166cbc8d0a84aa8ccad26d8cbb13f68c839dfd8c82d77a8c76e3458c50b03d8c488a708c47a2068c465dda8c3f5d9c8c39f18b8bfbe3e68bd8ba188bd6858c8bd1e93e8ba664528b9aefbc8b90331e8b793b1c8b6e36028b2f2b7f8addff2e8ab5c30a8a9de2f18a7a9db88a5161848a3b11f38a24d52f8a22a43e8a1fe8d98a1656d289dea0d689dd480289bf68078952d794893198eb89284873891c294588ddb23a88d6051288d56eba88b702eb88b334a0
  | 7, 30 => 0x96d0132196ae3f2d969c8921965c958996305e1095ff77d895f2f05495ec69ca95dd2641958dbf9b957a44279575de8b955cb4e895522fc3954d6df6954c1bfa9540ad169529772394c2b3cd94b8dcd494a6be26949a11839492ddb29475b1e394603ffe945c2a619437159c941f7fc493ff390693e6304e93d56e6b93cfe37993c13e9b935cf7b593593a8c93529b0c934ff48a93384e8a930608ea92ddd806923619c0922628d2921a903591ffdd0791d39d7891ce723291b901cf919d043e9155cba09143acf2910a122a90bda49790b4006f90a6310190943691906c05739063d3a49061903f9033b524900e35ef8ff96af68facd3798fa4fb548f912a81
  | 7, 31 => 0x9d3df8079d26726b9d1d32c69cee05e09ce503cd9cdca2109ccf3b6a9cc8fe499ca61f269c9c72169c8e5d689c8009d79c6395789c420f6c9c3461a49c14133a9c13384c9bd8f2ff9bd4a9df9ba8ca2e9b9703f59b9190b49b8a85ee9b6f9ad19b0132a19ae0c7819acff7469aa006b19a91b62d9a67f3379a5e5fd59a4707359a1dcd2a99ba47d099a8312299a4bb029997adca9972845b996dd3cc995d02aa995097ba9944d26b98f5fe4c98b7a53898b61d5698a6ec6898a41970989b05a9989affd698762bcf984dd53897fd83ad97e6f80697c4975d9781008d9773f442974a5a39973e36969737905a971c53999705120b97003c2b96fce5c696d72ef9
  | 7, 32 => 0xa4d4300ea4bc745ba4a067c7a4923716a46da3d8a406231da403f25ca3d38329a3949242a38da818a375a935a3731f65a34fcd69a33be304a311d2fea26fa34ca26b8c33a2553695a241a4fda214873fa1e53f60a1c22db6a19ac5dda176bd35a1607947a104f34fa101dc92a0e18795a0d0a45ea0cfbfc5a0cf4f11a0c9df3ca0c15f01a0b0d0eba0a58af5a093d74aa08f5b06a07a6a93a06a0ba9a0195ee5a010042ba0079d68a006866a9ff57eba9ff274499fbed9729fa3366c9f8a2bb69eb1c3c19eab00239e9e71419e3bb3879e31fd9a9e0d47ce9deb9d439de877ef9dd249f19dcdc3749da9a9399d78660b9d6869949d4e037f9d3f16bb9d3e8f32
  | 7, 33 => 0xabf9e0bdabcd01fdab9c9261ab94a992ab6e1e2fab63b88cab5944a7ab298762ab04c9ddaaff06abaadb85f3aab955c8aaaa7dffaa61b361aa4ba25eaa452991aa3034f1aa163a6ba9c34916a9c2e99ca9984c37a9925c3da9907e58a9536d8da93f9e2aa90624aea8d0e661a8ca7341a8866956a86f31f2a862bd1da85b9c23a84315e6a7e878c9a7dcea2da7db6d6fa7d65a1ba7d049eda79fb3c7a79f1c77a778c454a7752a14a76cd643a754e387a74520ada742c4d9a721479da715035ca6eae166a6ea9da8a685b79ea627c35ca623d7aaa620a784a5f1ecc4a5904268a57dc04fa54674b0a53f8738a53cfe2da4fe0e27a4f94880a4f18a74a4ef6b11
  | 7, 34 => 0xb4122ae2b401a675b3ed0442b3d5df57b390f841b38cc02db3686ebfb356b780b313de72b2c3b3c8b2a312aab29e475cb28cc84eb27d94c4b27d87b3b275c1e6b269e62db25c76edb2178744b1f1e989b1db2302b1b80fbab1b5d2d5b1b43169b1918fb0b176d427b0e12fb9b0e0351cb0d34201b0d183e5b0bf6537b075b182b05bdff8b05587b2b05270f5b03b1c5faffbd78daff61f58afea3a03afe9653dafe46badaf5a27acaf470c66af0ce2c6aef3cacfaee9412baec445a1ae49084eae0bcf42ae025824adf473f8ade71943ad9e7681ad71661dad444677ad3a5d5bad1e57d7ad09eef0acfdeca1ac4ee4a6ac0970d1ac08d977ac0816faac08012b
  | 7, 35 => 0xbba81d9ebb887e76bb6bf353bb35131dbb30df81bad421dfbacdc140bac15411babaebcfba47a138b9f6f76eb9dd9279b9a8c71bb995bdf4b941dd1bb9114bf3b8fa157bb8e2f0a0b8bd4e66b8b0f5b1b89bc33ab87a7005b81b07a4b7fafb32b7da88b1b7d3b0e4b7d2bcfab7bc432ab7a8f6efb791368db760e134b749d50ab73ff736b73008afb72bfc32b6e02c80b6967739b66db2f5b6547e81b64186c5b63e8ff7b62871f1b60a28a2b5e1844eb5e0fc76b5ca4c10b5c668b8b5b77e2ab593394eb5902909b58d74c5b558942eb54f7a5ab54ea20eb54a1540b5449823b5216170b4d3a14db4c08736b4901b9bb467ab42b4659c05b4421ed7b4265a72
  | 7, 36 => 0xc6d9a3e1c6d2eae4c66f5291c66c1ee5c61fa59ec5f87b2fc5e58297c5d82793c5d2f840c5bbbdecc5945edcc58dfe2bc57fd30dc4f17c22c4dff209c4bc0901c4a909ccc492aefdc4828b8bc46e9559c3101f35c2ef53cbc23da4f7c2290d86c1c08eb1c180557dc1438dfbc124aa0ac10adb92c1009540c0df4715c0c437dac09075edc08a7c9fc05095c6bfb0bb14bf9201d8bf8928b0bf851e63bf74493ebf52f044bf1f539ebeee72e6bec5fc52beb8ab0abeaabc0fbe9e61dcbe6e7b3dbe159bfbbe14a030bdad5056bd481cb7bcd904bbbca06b93bc8cd216bc885194bc7ca571bc77fd23bc5e3305bc57fc22bc3b9256bc354baebc1d1430bbc7133a
  | 7, 37 => 0xd4f26931d4f171c4d4c51439d4c3eee7d4a7688bd4468e80d41890d1d4144138d3fcff7dd3e45aa5d3c5c492d3571d07d30aaa4cd2d4b27bd281ea23d277150ad2283e1ed1a0f434d13a2985d11c0b79d116d8b0d11415f4d0fc2f1ad0b92cb0d09cd622d094225ed08ab774d000b71fcfed907acfd785f5cfba9652cf47fcefcef74cf6ce43ae61ce317d5ace314510ce02a9e4cdb26b80cd9bd94dcd8357a1cd77ce1acd6d5593cd66305ecd366db4cd286b2bcd2585ccccaf2f41cc98b11acc0b3171cb85e011cae8033acadd4cc8cac93eebca9f525dca86cefdca58af00c8fd7c87c8cfc993c85246a6c8084020c7e4a5b2c7b58e37c76f3b0ac746e14d
  | 7, 38 => 0xe2a68b76e283c095e2744767e2364cfce1b5ea2ee17cf3aae12ddecce10c9b80e107e125e0f74a87e04d6edde01dd565e009c113df99d6a4df382235df3232c2df314706df273f89de41b497de3e9d1bdde9042cddc3876ddd5c2e0fdce58daedcd3ec04dcc898cddc8da6cedc761a2fdc58fb12dc20ac21dbff3966dbf3b568dbf2fd04db697852db24685edaf3b57ddabcacbbdab95c9ddaaa069cda9544d8da803c01da457359da337b5dda2eb777d9a4f755d9472ce8d8e17f45d8c69522d852b343d80e38fad7db0a89d7806269d7154d41d71460e3d6d828a2d6b0802ad6951e9fd65b2656d632e366d62f68fbd61a4d78d558a97bd50ef428d5092c8e
  | 7, 39 => 0xee39e296ee36c9a5ee12c54dedf00c4ced26731fecf6989eecc5cb2aecacc272ec8de6bfec87d0bfec5256e7ec4cb908ec20b13cec192d30ebe30bfdeb9e1ad9eb9e1840eb9651bfeb584f55eb3d04aceadc660dead47602ea3b5d21e9fa9affe9e08265e8cb42f1e7bc1e00e76c92fde74840b9e7311744e72b167be7253829e6cd35a2e67125ffe6711f6ae645392be6334511e5b41e25e5b161a2e5ae6e8ce59d96b3e58377c9e56e18dee5465ba0e5260c39e507ba77e4c24696e48f5f95e4844c2be42ad462e41a242ee3e76642e3ac7695e398d376e39722e3e38f2d78e3692534e3609dbae33a18afe3106e12e30df211e2d1c9bae2d0f16ee2ba2073
  | 7, 40 => 0xfb84f944fb31eed1fa6aefcffa37f49ffa250a65fa10fd1dfa04de59fa0187f4f98d80d1f9554771f9158fc7f82ca004f821a1bdf7a3d856f77c0b91f7712f20f75095bbf7228f30f6f63604f6f4507cf68e4a3df5b4f1e4f595cd8ef53d07daf517e2e5f501f605f4e4b923f4a1f9dcf469dc77f41c0488f4037259f3ee0630f3e6b4a2f396896af3733036f37209e4f367d1f7f28aad12f21bf636f21939acf205c88bf1d454f8f165d328f1645e74f16191faf1480d4bf127f201f11de759f1160c4cf0f8695ff0e4d49bf0c49457f0be3d76f0ba83bff0a7140ff0a4ef4bf0945cbff07522b8f06dfaf0f02bbb01efaeb364ee894606ee8127b1ee60f2f9
  | 7, 41 => 0xffdc7f40ffb3f673fede9f94fed227d0fe7e7e7afe0d06d4fdf17d70fdeac4ccfd9d02e8fd875e08fd2ce99afd03f230fcff4c17fcc3aa8ffc38425bfc165f8dfbd86522fbc7ad2efbb45d77fb9c1d90
  | 8, 0 => 0x1444561114352eb413ec0a3313cb5eb4134220d9133606d912d88d1712a036a6128177ed126f593f11b6e00f116093e1111d5c611106cdc710eee49c10af5719109989db108a8de8106602d20f970d4b0f1c517e0ecd7e060eccb7400eb2ba8a0db3a33c0d4c5b2b0d359d660d31a8270d2e3d660d2c2e290cd29d6b0c5bdf350c23ba7d0c11c00d0c041eab0bedd9ed0b8bbf6b0b15b6280b0770120a9f6c0309c8d28f0907828d08cb2a350858d4330801277907f0d02407a3890607852a5a0769545207540f0806940e5505c078cc0544cdf604e56c6204be9b5d0499b2c10402104d03e57276020fff7e01c0cf2f0132a60a0122554d009cec3f002f4827
  | 8, 1 => 0x2232fccd2222d2642209c14921d460ea21b4474221a9023c219525c62136416c20c3fe2c20bd10b42085ba6f2039fdd71feb40ca1fbe639e1f505e561eb180c41eaec2be1e08fcca1da0f8bb1d8af6f41d43fbd41d42c60e1d291e511d22f2e51cc1ea541c91f0b51c8d2d2f1c7f660e1c1160c61c02e4e51b96e8611b54b30e1b36540e1a6beff41a51558f1a3039c41a28899f19edd2a919b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae189246be1867ad1418097fbf1803566017c0281517a9689617948f0e1773f9151741648716ff67ae16c885cc167ebc1d167506e1159b56a6155b070714f312d414c25be7147387c8
  | 8, 2 => 0x3d0bb5b13ce83b323ce7d84a3cc117773c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a392a12193889bf72382614fb380b1a5e37fc88ca37a1d1e4376a4f6935e8537e35db239335a8333934d1c21a33c0c90033833edf33513a6032db8bcc32c96d1e3265f7993263f9b831b30d7c315f0dca313507a6307f0a653069bd2d30452eee300da5172ff1212a2f6a8dbe2f1583e82ea7d59d2dbb214e2cf45da32c33b3742bcffa712b7a0cc62b61f5292b5379482b384c952a9cb8fe2a5066c529e93d172990644b293de185292e66d9292c0d9728a5bcb427928aca2563fe19250036df24ba3ed62492319723fc0e4423d4986c2358f6eb22f2b390
  | 8, 3 => 0x53fc1e2653e9ff785325690852b2351451a2f1b5516466395123e0195111b38450ba5f8b50a840dd509f8ca350556e954fed6a864f85907a4ed13bb34eb1e7524def43ed4dcff4e94d1671054cae6cf64c8d80f44c11abda4be20cd84b8b4c2a4b43cfa04a0c99e049e5240849c137dd4937a4af490e14d748a30f484749554c46f3f1d646d9577146cd9c50465f78f845c57163452bb7f644ea4890440fed9243fdcee443ee7c4343cfd02243cb0728438a0115436b49e5434d744142ed440f42a809fe424b4c7341b46758417604ab414c6349409e34a4400015073ff1a89f3fd242ec3fc0243e3f643da43f521ef63eb72f933e0da1cd3d9f9c853d41059b
  | 8, 4 => 0x6ea4acc46e3ca8b56d97aec66d42739e6cd46e566cb455396be3cd786bbf6b7e6b58cb236af4746f6a866f276a314b076a20792e69904ec9690b818468f8c50e6874221a685bd80f679e3ab8679b211f6716b473664b1a33655e0be163ff7f4763e020e463ce02366371691462a89ff7620d6f8d619f6a4561318505611f665760f5b64260c081b760965ffb604bbc7e5fecffb25eec2d245ebd6c475e4f53365e471a635c6c86d75c6705685c0fa18f5bff01595b919bb95b8b47325b7badac5b1760205ab5abb15a9a336259428c4e58652e3d57f3a3ab572b3dcc567ab1f456713ef9563a3637562852a0561e30b35619d07f55b00d5b555e780a54bb1162
  | 8, 5 => 0x8e3118c78d4f66ca8d29a2818cac4f718b3625d88b1d15ca89e954c889941c668969c355895dd9a18911bc2488a3b6dc87abe5728726336286bb277686ac8c48855c72848402ce37824f20f6824ebd7681c95283816c4ed8814773118124f5e7811ec7de8112770580d29a397fbb0c1d7f2d59fd7ed5e67c7e2a903d7dd7bdf57ae964887ab727867a98c0657a5bb7ea79fc07f67985c0977937382478ba6f2e770282c076e1ad9c76cf8eee7673e45e764401fc75b7bbb07584e27373f742fa739f2b39735a86ea72970f857278be2072675a3b71cfa26f71801e4470f1504670821968706ffaba705b213270519bba7011161a6f36b6b86f321f156ee55b73
  | 8, 6 => 0xada97aa9acab5189ab858806ab7128a0aabb0592aa7319c3a9536d8da92e1f67a91c00b9a8fdcabba7de7870a7787976a643b4c5a5ef21d7a5dd0329a52b97c7a4c9dd97a451de4ea3dc3944a304b735a1a94993a07a6a93a05927dda022680c9e9b8e0a9df24a1a9de491ff9dc0a26d9cf9c3bc9c6b500d9c4dfd449c26fc249b8b7f669b87d20b9b4c7f429b237b579a8d182a9a7af97c9a6daa2d99661cd898fd6fd79839f57d97a2ad88979476b897181da9964fc4fc96292136960bbbd995b97c5095a7016595546bd09542aab19452b81d9406f9df93a06ffc92a47a84928a05769242763791505196902d5b0c8faa1b9f8ea1b5b78e5c135a8e349d82
  | 8, 7 => 0xd9e2caf7d80e38fad753c3f4d69e5019d519e096d5053b33d35f5289d2c7c583d271ba71d20f18d0cf7791e2ceca0d03ceb7c1d8ce63f497cdc8ba32cb884e68cb78c448cb5da1a9ca94fea2ca93785dca8c625dca1e5d15c92fe007c90dcec6c88323f1c8357a45c7fd48dcc77d5d96c76b3ee8c74aa3c2c6dc9e7ac6457565c638f60bc492f2f4c1ad5ec7c09467eac088584ac026c9e4c016ba9bbdf9dc12bdb79b24bd15572dbc41653bbaa031c9ba7a062eba427f45ba322c81b9a8c71bb96ac126b5f481dbb5e0fc76b53fb63ab535655eb52d978cb51da5ecb41a71fab35ff266b2554b98b1f1f8aeb0bd8805afe37ca7af0a244eae5dd3faadb8d1c0
  | 8, 8 => 0xfffdfc59ff123350fbadfa39fb236d54fab21684f8d80eccf8037aa5f7e1aeb9f6b00b97f6a010b9f5b49804f4ed8e48f452118af3c7c4c5f36e4cfcf2dc4118f29bf981f1dccc71f1af9c79f179c596f0715766f02ec572ed070007ed03ec8bece124ddecc677f9ec58a0dbec4ae460ec01c0ebeb500845eace13c6eaacf0eceaa4dc92e9877a69e8f3ed30e78c552be72b167be6a45857e4e004dee337d007e2afe6ece03fa7b4deae0fc1de2570bcde139a83ddae2572dc06615adbff73e2db7c6105dac958abdabcacbbda8a437ada025fd3
  | 9, 0 => 0xf9554771f61649e1eab44034c708d5a6c0a94172b40748eeb158ad0fa4234630a0e187958302b3d669904ec962a89ff7448b58423ba4536017a485a00566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2ca186a024800813150c20100280c428286200314020590c40082a3040900801d8454c5039000000022862100f6500059014002ca180b18a8010c008163150000060208609828010c058c5300eca180b21a8000000100404808000018a821008000000000001eca180b18a800c5460d52010032a62a1840200504c55010c400c43008a81c80000000164008080000288861008000000000004e0312862108000000016410807b26002c60a000000000000003c2a10a021280000000000000080000000400820000041002201
  | 1 => 0x82a00a42028001e43016315002386c10240200000005010c202001a82088060a0000000020413aa62a1840200670c54540e400a2a10a0212800c5460d42050030a8c1aa40200174d80590c40062b188a900800c54300a00900218c428262a002001a450814008618aa0192801d8314164310032a6281c0920026419350124008e1024000c800c540148405002384090007200000004100e201000008000c40541431403150018a8c10240200000004000e202c2a3040900800c562141431000000000000003764c8058c9400
  | 2 => 0x30aa620260000304c5300c00000019003102800c50590c30000218a41826000000000430408008c92807180000000000e10200218a42026000036480048c00000000082080801182048030000000002182020006914314c0000c4202071800001921402300002100b2126000000000000000006280407180001854300a300ec9000b102800c543140425003806498a642007610d0590c400000008220a40300621010190018a6c10240200401884040e4000d210a021280085621014010038a8c10240200601884540e400
  | 3 => 0x3286081460000000000384040064a1864180000000000a1050018a8a1026000040148404c00000000003081000193501230000300a498a6000060109420c00006c02c8618000115450c5300000b2400246000046416314c000000122201028010850109300000000001c20a00460c5028c0000609802498000000000c4101000000919040a0000000048408008c19264180000c5450c1300002180500c6000041515038c00008a8820718000000001001020021862a0060000000c800881400000000108080000324c8205
  | 4 => 0x42040060109028c0000001200710280000214c8205000008200c40200164c8008c0000001a04290280000340812050018a860046000065109008c000082814091800018830412300000b260014600001040a048c000000000010828010c501093000000c0702460000000003004080000102401028010c0180e3000021a86004600004540a038c000086014071800018035449300002306281c6000063505430c00000018a62102800000400e205001aa8609260000000510388140000004051028009542100300
  | 5 => 0x6801440a000180a048c000060a186018000002350123000018aa019260000624c5028c00002c98007180000d5314123000018a050246000032016324c0000002188210080000410c1205003008482460000620c1300c0000c2a1801180001954210030000014070246000042508008c0000c022a0718000118524c53000030a860246000051514324c00006098003180000c9320123000032a8620060000000020388140062a18051800000000012101000006401440a00000d0104814000000000002800c54540e300
  | 6 => 0x40b18a6000000041400808000000003080801854000e300000aa861806000046449038c00000000403102801884540e300002320a01c6000062141414c00008c192011800008141480300000008010a40a00460d5124c00008602c869800001a5150c300003108a88260000614c0048c00000d22a4018000194324023000022a0301c60000434c5430c00004c82c8098000000058c5200000000001020c00164d4008c0000ca1920918000119058c93000018a050046000062141314c0000a282c861800004902812300
  | 7 => 0x301440a0016494048c0000a2a188018000118304413000022a860926000031402048c00000010a421028005935012300000006098040a0041402038c00004098a40180000d535012300000820101c60000314d4048c00002c82807180000d9124123000030a84a106000016540430c0000c290240180000554300e300000004881c40a00464c5430c0000002084090280059250023000021262a1060000304c0028c0000001a00290280095250123000021aa2a18600006150c038c0000000a20510280059058c5300
  | 8 => 0x230628046000051514204c0000ca18a091800008120006300002320b1026000012402038c0000c2a1a0118000149450c53000018aa0a18600004150c008c0000ca21a091800010c10402300000006888040a003150c200c00000020a8210080141500c5300001024001c6000005500420c000062a186418000185454803000018a861026000025494038c00008c1aa40180001954308030000282a02186000041514204c000020a2840980000550280e3000030a8a192600000000a03881400002006290280114414c1300
  | 9 => 0x82024402000000603881400caa1820980001952000e300002306080c6000036441038c000086a0a861800010d430413000030a649906000046081038c0000c428286180000c4400c53050020a050046000016548430c000002814011800010c214023000000c0101c60000600c9420c0000c29a84098000000450c0202002306081c6000041540324c00006a98a401800018835441300001aa8621060000000d10288140040a1840180000020590c30000230a49806000016500028c00008c18224980001191240a300
  | 10 => 0x18a8601c60000600c9018c00000002005102801813150c300000aa86100600000004101081400010140718000118354813000031262a1860000600c9038c00000d22840980000c55010c3000020a6a02460000324c5430c0000209a80918000081200123000022a629006000026441038c0000c4182011800010d0590c3000021282a106000042405420c000024a8064980000c54500e3000030a800246000046449048c00002c90007180001182544130000312862106000045402038c00008c102031800010c0080e300
  | 11 => 0x2306a8826000035505200c0000000000308280019058c93000018aa0212600001550c320c0000861a80918000114500c9300002320b21a6000063115038c000084a10031800000e3501230000192629906000063115200c00002c9a8051800001a3548030000218a018a6000042508038c000086014011800001a450c1300001000b1026000043140324c00006c80a05180000593200e3000021a8600c6000046405028c00008c012051800019503812300000040500c60000654c5200c00004aa1820980001153140e300
  | 12 => 0x1aa861006000051548304c00008c19205180000c5350813000031a8281c6000045505038c000082a18071800010c1040e3000030a86a186000036480018c00002ca280718000059450023000018aa62126000000081320814004c88209180000c5038123000020a0b2186000010416430c00008aa0a401800000040500202000000b08240000510c1300c1400ca1020918000002028123000030a8a1026000006945320c0000629aa0918000000104402050018a84a186000051540424c00008c1a8409800000635012300
  | 13 => 0x8a1024000000109420800000000064082800003140e20000000a021840000000c80088000000102011000000002802200000006a01440000464c5048c000062a18091800018535480300003008480c6000045016314c0000c0212071800010503812300000820702460000068c5048c00000002c82900001954300e3000000aa42026000036081200c00008aa280718000105501093000000c0b2186000046480018c00008618a011800000001802205000342a9006000032505320c0000ca90009180001192000e300
  | 14 => 0x502440000001143248000000182071000000042412200000000b2184000000002038800000021840900000000080a200000000b0924000000000304414000022a0410000000324062000000082a0040000000d5048800000002a071000000015412200000000018a20a000010143080000000004208280000314022000000086a184000000014048800000010203102800003140a20000000409004000000140324800000021803100000005150c200000006a02440000000c54308000000292861000000043080200
  | 15 => 0x628244000000095038800000000c07100000003548020000000a299240000000003244140000228609000000025041200000006299040000000003104140000228209000000031481200000006a0044000000049048800000000409100000001240e200000000018020a00000c9320800000021807100000000500a200000008081c400000010d028800000002a091000000021402200000008608240000000140388000000122621028000025412200000008600440000000c1430800000022a609000000003812200
  | 16 => 0x808144000000002018800000010a801000000042100200000000008220a000000a0188000000298829000000000081105000000000a20a00000c5400800000000042882800001240a200000008a882400000014c404800000000040082800000440a205000008a900400000010c02880000002020310000000314802000000084024400000010d0088000000228071000000050505200000008a18a40000000c94308000000180051000000001812200000000501c4000000115038800000022a62900000002140a205
  | 17 => 0x6a092400000014042480000001900710000000524c020000000608244000000145300800000020a01100000003240a20000000a0a18400000010d0488000000082071000000045049200000006800440a00000c40288140000202801000000015480200000008001c40000000d54008000000290861000000032402205000002a81c4000000055400800000010207102800000140a200000006a8924000000041008800000018205100000000004010500000860924000000009028800000020a071000000043012200
  | 18 => 0x4a02440000000d5020800000028a64100000004140a200000000000820a00000c904880000002906090000000314c9200000000b21a4000000148404800000029a8290000000434c5200000006000c40000000164048000000218641000000042002200000004082440000001140288000000190621028000021406205000008620040000000c00388000000120011028000020012200000000b21240000000c8018800000022801100000004150c200000004aa0040000000c004880000002000310000000304c0200
  | 19 => 0x2081440a00000c01048000000188071028000014002205000008219040a000010504880000002988490000000304c820500000a018a40000000d510480000002026410280000454c920000000a2902400000004140080000001a8209000000040012200000006080c4000000105200800000020a64100000004148120000000640824000000101048800000002c409000000020441200000008001440000000c8038814000022a24900000003040a205000006409240000001413148000000218601000000045481200
  | 20 => 0xaa1040000000163048000000292629000000032449200000008680c40000000c1008800000000a031028000040402200000006081c40a000010d038800000012a2090000000315082000000064a1040000000c5018814000020a6490000000324412000000086a0a400000010d1048000000190209028000020006200000006aa104000000081018800000018203102800004240a200000004001c4000000145424800000022a601000000035081200000004081c400000010931480000000a0051028000010412200
  | 21 => 0x180200000000041440000000008608000000000c910000000002022000000000048400000000024880000000000e100000000000420000000003204000000000868800000000041100000000000c2000000109404800000021203100000004240e200000006481c40a0000145434800000022a641000000012508200000008489240000000d5204800000019260900000001040e2050000082a124000000109104800000029082900000003240e200000002801c40a00000c90288140000190091000000032402200
  | 22 => 0x200200000000020040000000008488000000000c5100000000010220000000000284000000000608800000000108100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5c16054140000404c120441003c070380d030040240b028040240801c04018050100400c0200400
  | 5, 1 => 0x2a0180f0a4280100b010270081d098250002408c18088210102007c1e0741c06c13068190600b
  | 5, 2 => 0x10411003f0f83d0f03b0a43a0e4380dc300d8190d4280d0330b0320c4300bc290b82d0542c0ac14
  | 5, 3 => 0xb84a100441203b0b827064001244809004018440104710c0f11845024440b80910c420a02a0f408
  | 5, 4 => 0x40ec0012c0f094280104b0a00410004
  | 6, 0 => 0x17c5e1745c0205b168591600415404138041544e15c561545414c04148511404f138081344c02008
  | 6, 1 => 0x1b05c010040206b1a869084150205308408010680106713866008580ec650106418c041885318460
  | 6, 2 => 0x107f0847e1f4141f0580107b1e8791e0041dc02040761d404010741cc721c4701bc041886e0206d
  | 6, 3 => 0x10912408f238212348c1388b22889008040108821c532186b214841f80420c82010040108115480
  | 6, 4 => 0x1707e020040209b2680808421010211d06126470260641c0541e40425c960204f254941381024c92
  | 6, 5 => 0x2a4a81c8a71e808274a6084691aca5290a315408010a219004020041383a284a027c7a2789d1549c
  | 6, 6 => 0x2d0b32c8622c40401004084552c0af010ae2b4042b0212ac6101010168a61e8041e0011f83a138aa
  | 6, 7 => 0x10bd250bc2ec08138040086c0104e010ba258552e4992e010010b7008b6010040408b01004040b5
  | 6, 8 => 0xecc33085a01004050c10105a0f0041a808188081509d2649e30004020bf0105515410244be0043a
  | 6, 9 => 0x330a81a804218cb154ca324541e8c818808010a5190c729c7a3180415453314c4010550400402024
  | 6, 10 => 0x2cc041e84e34c082b4af09c04020d22c87e224043440428870084b0340a42b8ad33cce188cd27401
  | 6, 11 => 0x1bcde3746e04053370942f0db3680815414010d9010d83200835c082900435804010cf354d42d804
  | 6, 12 => 0x28404020a51ac9d3a0c53100423c5239ce60040436404154e53906038ce2384be380df2600801021
  | 6, 13 => 0x290d214cf1020d13c05a3bcee14c583b461010ec02098334780204e3ac552a004324ea1505a388e9
  | 6, 14 => 0x1f808180d80207a35cfa3e4083e0f7010d5274b319004010f63d4f41848f010f30100a2bcf201008
  | 6, 15 => 0x41103160e61610204004404e4204a3181003fc723f8fd3f0081546f084043ecea010851e4a401008
  | 6, 16 => 0x108e43ca6008550210e2747e28c042b4780110d010642750c42ca54290914855421074188a14d05
  | 6, 17 => 0x184140200401008020e925ca402008461174591500804450041acf41e46444c7e28c4d0211244510
  | 6, 18 => 0xe855010041885801008188611387a2448547c080111e4751c1a0551e91b010c701004468044646b
  | 6, 19 => 0x43caf0105548c04170081d84c16004004ff0100427408429091490841d220108a484793b07b08520
  | 6, 20 => 0x28cc80405a4acf91e4ce204084a9294a06c360551547a49c10454970212613004150040112549004
  | 6, 21 => 0x3dc7e010040551f0080847536041354d0084cc5a041324c40446c024c12f010150112e4b52628d2c
  | 6, 22 => 0x2123184080113d1507608455010040053c0053b2b00418064284554e9393b1383a412004554dc8d
  | 6, 23 => 0x4b858020530112b021450106c174bb1e92701061150041394450c04494d25094149140010714fd3e
  | 6, 24 => 0x10ad264605351d4d94c14d4b010b201102529351c8040110152404520c3169470e85a0ed4608408
  | 6, 25 => 0x5594450d550087e5500854d5254550374581544e0413c2ac0402021264080105c4040453ca43294e
  | 6, 26 => 0x30404291130100802004154021e821574085715b0115a1b159009580e821011572386428c0404004
  | 6, 27 => 0x58421580a11500457c7e3e004218ad138081384e010a6534045315e010b20205239c4e138c71746b
  | 6, 28 => 0x10a55b0045ac602616a010085a5560100855408540a15a167599653c808590dd0101058c85588a3
  | 6, 29 => 0x5d9753e144011745cd11048080201527d725c5705bd36498a3388085b96d010dd40904564105606a
  | 6, 30 => 0x21716016b288a35fd7e010555f57c5ed7a34d5001060021790100428c0819165151782848d5dd64
  | 6, 31 => 0x10045dc045d9015d05a011724440451024154215c0a43e4b4010a202008611836096e5b58147404
  | 6, 32 => 0x4046058a6247300455620110103b5b008051295f0101b00409c041800861c21618045e5265e185
  | 6, 33 => 0x107828592020dd010533e010021910105c0e8106405463c081858e6358c3443b31d8b28ca102002
  | 6, 34 => 0x65455408101500162189010210844f6500216193138530116c0840402010150550206c0506b0207a
  | 6, 35 => 0x1e804674871e07c011263e0766719b5e4041b0ff5d05418000669991945c6610965d4f1503a04196
  | 6, 36 => 0x58109010750215f010041503a5900468145020646107c2812662015320a30205367c550207e67808
  | 6, 37 => 0x4980467c871bc53154216a5a8020d06745469da63a8a11746b695a468c7c15526155a201004011a1
  | 6, 38 => 0x288cb1588c6b404005ac289a11d4e2284530115b6b16468014020e3138551b0710209d010086adaa
  | 6, 39 => 0x15926020f50207e020216c408010556b0ea011b00847c6bc146b004010541f84e6a8876a45c6b97b
  | 6, 40 => 0x611b623c7c21926085b51bd84181a4011b41bc4e640146d00459061154cd020081c9b3151136c85c
  | 6, 41 => 0x5502021
  | 7, 0 => 0x1f1c26f5c1204a1700536fc04285be020106f5bc0407c6ec040107c6e926010a3040026e4026e1b7
  | 7, 1 => 0x181be085c22907e728dd26408011c615410499c97200271c04011c65f5c5710086f40834c1070c04
  | 7, 2 => 0x765d8009d7759d575008011d31e5d2744027400473dce0406a011cd0208e0101073021191cb010a1
  | 7, 3 => 0x788dd020100202170ca31f9e0020581f05a01004785e077dde0200277408175b8021dc76c5d76984
  | 7, 4 => 0x9ee04010285ed1a8c802004284083a5ec7ac02168047a8047a5e879c7e769e604002795e478c08
  | 7, 5 => 0x11f8009f7374217d9f57d004721f36f5f15f5cb021ee7c808021c31397d7c5cb7c1ef0400804010
  | 7, 6 => 0x811cb00a03808047c60117600021ff0404e73dfe011e37f5fc285ca01008284047edfa011f916004
  | 7, 7 => 0x106a8340840810021fa82dbf8301082e0a8260828607020618187e041bd1b05a814210406181079
  | 7, 8 => 0x1004009ef499da76c53709ed8446f6f6100840483df21bdf11ac046e0f97da0e6f89f2460300802
  | 7, 9 => 0x7bc04862176f616778043fc108541001004851fa042131397d010027cc21010080861271dbc009b8
  | 7, 10 => 0x84a17340828408781e386c0486810184082840480808012197b57d4041037402708212046100821
  | 7, 11 => 0x874047ac0486e0284e11826081bc531545a6e1fd6f5e686a1385404789f91aa15871be1bdc377821
  | 7, 12 => 0x88c21782187c5dc04222161ee7c821885f104008880c8021e073810010102347187e1e70c2171410
  | 7, 13 => 0x80410851fc020028a04e0209189df1899fd6e2250209f022116fe24021de27c08012070209883c02
  | 7, 14 => 0x40087fa2c020082882101002020088acf7040a40404e82a2a2700470dca286038a5c37141001004
  | 7, 15 => 0x139f180a0470810138d96e1bd8c20e7e5f10222f021e981e2e80c210860914e2d0120b0100873e03
  | 7, 16 => 0x83c041f85378c580100401234849bc40a2f8cde181232139d180a318ac217680474004769ed0220e
  | 7, 17 => 0x71c02175c28edbd8e810010041b239191de6f5f277804885f18e0108ddc2778a18d802284a416235
  | 7, 18 => 0x8fdf51604e86804611f601004139cd7da3e8f63c1881008408291c85f47c7b404285ff0400475c21
  | 7, 19 => 0x265bd90ca17bc21905ce90804008218797d714107800827c0402241855c690234011f98700400804
  | 7, 20 => 0x27ddf00a31896450123e085f1880046fc856e04e022447780470c02781fc011de8aa03498611e402
  | 7, 21 => 0xa477c8a10087987e0a00810008087286f918dd139fc71004845bc020041740277dbb010a61f226
  | 7, 22 => 0x1f06b1bc108c249012482911302008010048b45802002011db020a172c04020087f9028500404008
  | 7, 23 => 0x935bc041e3205e3021ee041bd00a4c00a2f1f9c3084086e8048861a0100892e04928086e461285bd
  | 7, 24 => 0x9400400a4f808c8011da022441f9bc6f4dd021e67addb845e786c530405a71a0f0224e8ddc292dcd
  | 7, 25 => 0x734211e44e34c087c60e8ec2108404798106e230010a48f86a76e031f1c24f804010040400475d3e
  | 7, 26 => 0x81e5487808040c802008042531c47c780041900484410009c8168083a4021f0080202194a0f6e251
  | 7, 27 => 0x4021139f18362014dcf839cb1f85313808041c3691fc085f97f62a80dbd9380290c219581095602
  | 7, 28 => 0x2846091dbf968916de1f13a037080481e599621a1bc04021bd6f4042384e1b1be4f80414c2187a57
  | 7, 29 => 0x85513821084042840877c9f8f821974a2284029700475c102442177c7c01061011bc6f65b73dd0
  | 7, 30 => 0x14dc37da44138a102261718916f5db022608865f010100220f8c0027f1ff499ff1bc1028e5e7c404
  | 7, 31 => 0x8c5c20400473a1a809fa010640084e085db0087c8080283c217b4c8989c21bdc60105892e4e809bf
  | 7, 32 => 0x11dd160587213e99dc4286662906f89db8838a18ec21086657c4040126476e1e041e30205302263
  | 7, 33 => 0x41f27424e0401078ce9499bd9b5c45f4101f1e0086159b0049726b9aa019a6688a0dd6f8027f408
  | 7, 34 => 0x1008008028600414e5700885708027160772dd608410011fd204bf1e421010108f808020080422b
  | 7, 35 => 0x2842100804244a46fa6f1e402284041560e749c3008a19007c286071866e020081f0108600802259
  | 7, 36 => 0x7c4a1809db284108806b08404009ed0417d3e5da6f47c0220f0106f9c1e0008047b0046f5df021cd
  | 7, 37 => 0x8087c0113e139ed6f60716810010640084e744109c97d1547e809bf1fa71865ff911d0722308049d
  | 7, 38 => 0x808a497278285c65f40440408012779944e18676041bd98ca66f4089d5e03fdf67ba74084049cc08
  | 7, 39 => 0x716097881016a317dc6f139db286030406a7d004722046fa2b27cd97a60f9e65b99c08375bd0405a
  | 7, 40 => 0x1008011c5040041904e81e7b0425913a7a6f5e66e2598f9c81be3e021c487c5a7b1ad0080428402
  | 7, 41 => 0x284080127c72c028857d7cc7e7a00496408285260120c02061040086f40881c9f85008041db085c4
  | 7, 42 => 0x7d8a30218b284c80100204270374856b4107b00800804011f97121a20408010086f408749c37f5b7
  | 7, 43 => 0x13a801f8a40406a9ca500427f9c5ff7b8555f408139bd7427e9f5cb291d0085f1808047c6077b5bd
  | 7, 44 => 0x174049d9ed7f4027b82186c0818404244040105aa081001281010a1161d69e9bf01081021c1041da
  | 7, 45 => 0x83a86a15ad009db14e1580e02245ed7f5b716a3e0206a8aca197010a123d14c0481c08a0c0480dfc
  | 7, 46 => 0x40211e5c70868904202a21be04221086870100487a596f5df8d63e27c089657d02021185c282498
  | 7, 47 => 0x207c0228a7a00486a371fa25138218f0557fc21714040840201058138210107e012112844e6b5ed
  | 7, 48 => 0x84c0873c048686a2350208404009c5086022907c7b64485e8b5f40202053010026dc6c0400470a46
  | 7, 49 => 0x611e07157d7fdef00a387ba8c010a40227a7f004909c31fa557b46f9747c00810008916f40804062
  | 7, 50 => 0xa0ca180c08040101c45516804040a1020a47fc619a84e78c04245bd6e0617e602a34a114c0400808
  | 7, 51 => 0x8e8087b8040084e0206f0200801004914eb08402285bf0107c944108f804a3dd983a2ba3a3d81c21
  | 7, 52 => 0xa4e3c00a0f0205580e03a4a40911c070808a45e7008a4042900228774802285c3810556f0020220e
  | 7, 53 => 0x792957800481c10138550107e085b89c9bd9c68b7084e0840414e9477e3e8dc042857d7f1db239c2
  | 7, 54 => 0x1846f041bf0202186810041e0020a180df9869cb9700401004185c872c4e6f4049e9fc7a00200a76
  | 7, 55 => 0x400494698711e0169d9838a10105d1f20781e4e95004a5e9680dad7f4d30084e13a637e8046f408
  | 7, 56 => 0x960080101049a9a7d8106f4080846f76e3a14e0f7a4dd284a38c01071e07810988ee991a8046fc7e
  | 7, 57 => 0x808086f5ed1869ba4e0e0107e778601ac08020a202113375d6009c070a226f4087089f7b0048120e
  | 7, 58 => 0xa7c08780046f404a79be971cf021c2a75fd7b41001021a70610847e812036fc101bc6f1f23780a0e
  | 7, 59 => 0x93c0802010a5861010048ac080417d29058782078d4047082118021a806f0082183c2179262839c4
  | 7, 60 => 0x7b453a920f77dda882a3781cb70c08285bc70dcb04004805bd708a4292a220a1a6dd3ea8404085fc
  | 7, 61 => 0x9802100a9b1f8216f6023744e0084e885bd0406f08404a69cc709e0810102163a92021809db08410
  | 7, 62 => 0x29a028380476ca1085dd042047827a7e63e7ba026f453290217a1ff0204e8d526155bd020a31f298
  | 7, 63 => 0x12a71f1c34081081e35286a601008008087406f286098ae0491ea5710047829e7149d021d41be1e
  | 7, 64 => 0x18008a564f284100222004091021bd7100872c026f86aa58dd8504e7c677085e71bc048f808186a8
  | 7, 65 => 0x70e80138086f5ee70df6011e30226980a017b4a128408021a4042831bdcb1faa9a84a12647c49a56
  | 7, 66 => 0x20046fc6f76dc479c4e6f4a4084103e404291fa0200814e9876e601820f13a7a922020200870e20
  | 7, 67 => 0x86828086f7122b6f609161c2021c181df90422b041db01008086aa3e5fd01021a2a3e138611bc08
  | 7, 68 => 0x22a9a85e001295aac9f93dde0120772c040107c6fdbe28408610046f66679e270209d405fd70dbd
  | 7, 69 => 0xa79bd7fdc67f1c4011ee00a69a2d138a802214a170a02765ee2d01014eac5f502041c7708046f404
  | 7, 70 => 0x21c7020a173602022441f21b011e05f408285df009fd808047b5bd7e80814c6474248021bf70c7c
  | 7, 71 => 0x21ad8147c02224041bd042801bc047162b7b455246aa274080122f8f821285e0008100101081e04
  | 7, 72 => 0x7b5d07142171a41011bd3763628404275de6f42171ca1a1ead7bc100402127c107148e285c295dc7
  | 7, 73 => 0xa560701218084a47147e6f4a27b802086aa0128c02021408081bc10285ff010a27806f0407c291c7
  | 7, 74 => 0x12af7e855702217f24e1bdbd71c558d636abaad011c214d26a54a39663e6fe4b810085f5fd19008
  | 7, 75 => 0x425701008085fc740107e9bf71c7c1ac04020100084e8080876c4e7b5d28e5e0911e70400801202
  | 7, 76 => 0x11c2138041bdbe80871021d0138020206b6fc02020107f80476c7c1f27aa56076fdbd0202181e2b
  | 7, 77 => 0x6f609498a37081072e2413808690b474a4f2900470804085bd499c276c0493a0f13a366f22bac1bd
  | 7, 78 => 0x6f0040860702010ac9de5f5bf375f014c0802296020606f4536f4087f1b8741e87121bac5e0021fa
  | 7, 79 => 0x4284780212746f809db711ed6f4531be0f6fc7ca6c21008080121913a02810c8891cb138218107e
  | 7, 80 => 0x21c56e07e811c47f40874a091f1c46f5fc1ae8781e02285b87f408008a444c6f085c42847c02004
  | 7, 81 => 0x92004021c3865bd7b4c8010a10428c40901041c772dc2274081fa8381c0413ab272dcb6f40871804
  | 7, 82 => 0x6f5bd6f6197827a6f408186840206f0228a80a027b60102021
  | 8, 0 => 0x4010afc045f6beaf6bc04004042bd286bcaeebaae6b8ad410adeb6ad0a113ab5ad2b304002084a1
  | 8, 1 => 0xacebe04010b12b5012b9245bdb16b4adac475ac300810adc7cb0ac2286bfae2c1ae0a102004b0002
  | 8, 2 => 0x400201010008a1246b5adeba042b5ae8a10417db017dad2bd6f410af010022b8020a1b1810aceb8
  | 8, 3 => 0x8107346fafc04af6bf13ac6b144eb01cd86ec25f6bdaf2bd73e18012bc85410042b6b0ec2af6bf
  | 8, 4 => 0xb1404b1ab8b12be75ac5286b4ad821b0ec2ae810020027bc0228410aeabd1bc02ae0028900228410
  | 8, 5 => 0xb1404022b8042ba008a1ad2b5b02baae4a128410245f6ae810042b91bc4eadebdb04a1b0ab8b08a1
  | 8, 6 => 0xabaad2c0012ba00810012bfacebb012c5042c5b0ac6af410af0041f06f010080400486eb6b0eb5
  | 8, 7 => 0xadebd012c101010022b8245bdad1bd85410042be1387caf6bcadeb87eabab08a1284a1086c0ad5ef
  | 8, 8 => 0xae2c2adebab084eb06b8ae2c7af6c0af2c0ada18b0c10af008b12b500ac2040a1ae6b4286c0b0802
  | 8, 9 => 0xaf6bcae00801010020a1735cd042b50404e02010286b428410b16c6acd7dadebd00ab3adac3adebd
  | 8, 10 => 0x42b8aeabdae2c4b1402b1ab7af6be285cfb12b81f002af6c5042c7012b4adebd6f421b0aba042b3
  | 8, 11 => 0xad624ad4a11f2c0ae9cfb12b37361b01002b100404008ae2c2b16ba042c100ac3042c0040101bc6f
  | 8, 12 => 0x6f615ade15adebdb0008040a1ae2be7eabf00ac4010a1b1410286c500abdaeca1ae8a1286ba7d802
  | 8, 13 => 0xb1ac0022b32844e1f0916f6c3286be1f2b7af410afaba13ab8b18100844eae6ba13810086c47eaba
  | 8, 14 => 0xafab8b10a1aeabab1010b1ca102002afac4041bd008025f6b77eabdadebe286b80104e0404e084a1
  | 8, 15 => 0x1f010b0c6fb1ac3aeabeae802afac6286bcae224b12bd13804adac30106fad010aeab7af5cd86c08
  | 8, 16 => 0x286c4b0c0428410b104eb1ab8b1008af8a11f06fb0c4e086baae2c6af802afc4eb184eb106f042c3
  | 8, 17 => 0x8acca1af6b8afab86f6b508408ae9bd021fa04010acec61f2b5
  | 9, 0 => 0x2844e1384e1384e1384e2844e138a12844e1384e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 43 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 43 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 394 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 394 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_720 : ∀ i, 720 ≤ i → i < 731 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 731 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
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
private theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 240 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 252 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (16022363900443942675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [15, 11]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129640__k11_aux

theorem PEqualNP.Outside.V_meta_129640__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16022363900443942675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16022363900443942675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129640__k11_aux.upper, PEqualNP.Outside.V_meta_129640__k11_aux.lower⟩
