import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99453__k11_aux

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

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffccff00ffccff008800880088008800ffccff00ffccff008800880088008800
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0fcfcf0f0ffffc0c000000000fffff0f0fcfcf0f0ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffcfff0fffcfff08800880088008800fffcfff0fffcfff08800880088008800
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0fff0fff0c8c0c8c088008800fff0fff0fff0fff0c8c0c8c088008800
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ffccff00ffff880088008800ffffff00ffccff00ffff880088008800
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0fffcfff0ffffc0c000000000fffffff0fffcfff0ffffc0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0fffcfff0ffffc8c088008800fffffff0fffcfff0ffffc8c088008800
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_91
def pairsG : List (Nat × Nat) := [(3, 11), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (18, 82), (19, 27), (19, 83), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (64, 72), (65, 73), (66, 74), (66, 82), (67, 75), (67, 83), (80, 82), (80, 88), (81, 83), (81, 89)]
def r1sG : List Nat := [3, 8, 9, 9, 10, 10, 18, 19, 19, 24, 25, 25, 26, 26, 64, 65, 66, 66, 67, 67, 80, 80, 81, 81]
def r2sG : List Nat := [11, 72, 11, 73, 11, 74, 82, 27, 83, 88, 27, 89, 27, 90, 72, 73, 74, 82, 75, 83, 82, 88, 83, 89]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73774977387336, 27570759419915, 89142466398290]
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
  | 0, 0 => 0xf03fc0003e3e0f31f1cc8d8dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fc0a5febf5f35f5cc9d9dffeb6a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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

namespace S_118
def pairsG : List (Nat × Nat) := [(4, 68), (6, 38), (6, 70), (16, 48), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52), (36, 100), (64, 68), (66, 70), (66, 82), (80, 82), (80, 84), (80, 112), (96, 100), (96, 112), (98, 102), (98, 114)]
def r1sG : List Nat := [4, 6, 6, 16, 18, 18, 20, 20, 22, 22, 32, 34, 34, 36, 36, 36, 64, 66, 66, 80, 80, 80, 96, 96, 98, 98]
def r2sG : List Nat := [68, 38, 70, 48, 50, 82, 52, 84, 54, 86, 48, 38, 50, 38, 52, 100, 68, 70, 82, 82, 84, 112, 100, 112, 102, 114]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [107847975448614]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3c0fc000e00fe000e3c7c186cdbff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fd5aaf15fe153ebc7c38ecdbff82a5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f0, 64, 68)] (by decide +kernel) (by decide +kernel) low_91

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (34, 38), (35, 39), (35, 43), (36, 38), (36, 100), (37, 39), (37, 101), (40, 104), (41, 43), (41, 105), (42, 43), (42, 46), (42, 106), (44, 46), (44, 108), (45, 47), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 12, 13, 13, 14, 14, 14, 34, 35, 35, 36, 36, 37, 37, 40, 41, 41, 42, 42, 42, 44, 44, 45, 45, 64, 64, 65, 65, 66, 66, 67, 67, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [11, 68, 69, 38, 70, 15, 39, 71, 72, 11, 73, 11, 74, 76, 15, 77, 15, 46, 78, 38, 39, 43, 38, 100, 39, 101, 104, 43, 105, 43, 46, 106, 46, 108, 47, 109, 68, 72, 69, 73, 70, 74, 71, 75, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [109045631830084, 109045042857032, 8122490308676]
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
  | 0, 0 => 0xff00ffff800000000ffc07ff000000f03c7e0fef0f00e03f18f9ccccc1b30c6e5ffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffa0048aaaaffc27ff215555f43dfe0fef0f05e97f5af9ccccc3b31cee5ffffa9684b596
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f00000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_91

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 38), (6, 70), (8, 72), (10, 74), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 38), (34, 50), (36, 38), (36, 52), (36, 100), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 68), (64, 72), (66, 70), (66, 74), (66, 82), (80, 82), (80, 84), (80, 88), (80, 112), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [4, 6, 6, 8, 10, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 66, 80, 80, 80, 80, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [68, 38, 70, 72, 74, 76, 46, 78, 48, 50, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 38, 50, 38, 52, 100, 56, 104, 46, 58, 106, 46, 60, 108, 68, 72, 70, 74, 82, 82, 84, 88, 112, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [107812976216132, 48508708204582, 107881697914962, 107847336478788, 107941825235012]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c9c9dcc0d177c76deb4900c2cb42578290
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154015401540154015402aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa44444444444444444444444444444444282828282828282828282828282828280000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5621b065462a065461906462180675462165432106
  | 7, 0, 0 => 0x5462106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1fffffffff0001fe07f80f8fc01fff80000003c00007fff000001ffc7ff8ff0001c1c7878e7e0383836666d6fffe000000000
  | 0, 1 => 0xfc3ffff8000ff1fc7c7c999929fffe3e387871803fe0007fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdafaaab424915fe07f80f8fe01fffaaab4293e092affff006d9fffd7ff8ff248bc9d7878e7e0787876666d6ffff2505554bd
  | 0, 1 => 0x6c1f6d50000ff1f87878999929db7436287871801fe0005554bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fce3960d27e14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (16, 48), (17, 49), (18, 50), (18, 82), (19, 27), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (80, 82), (80, 84), (80, 88), (80, 112), (81, 83), (81, 85), (81, 89), (81, 113), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 12, 13, 13, 14, 14, 14, 16, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 42, 42, 42, 42, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 80, 80, 80, 80, 81, 81, 81, 81, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [11, 68, 69, 38, 70, 15, 39, 71, 72, 11, 73, 11, 74, 76, 15, 77, 15, 46, 78, 48, 49, 50, 82, 27, 51, 83, 52, 84, 53, 85, 54, 86, 31, 55, 87, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 48, 49, 38, 50, 39, 43, 51, 38, 52, 100, 39, 53, 101, 56, 104, 43, 57, 105, 43, 46, 58, 106, 46, 60, 108, 47, 61, 109, 68, 72, 69, 73, 70, 74, 82, 71, 75, 83, 82, 84, 88, 112, 83, 85, 89, 113, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [108951798820902, 108951194841170, 31985985865995, 107812976216132, 48507850394406, 89486401089618, 27913379333192, 109045631830084, 89159713375314, 108951144771666, 49578171838502, 109046289420811, 25387940720688, 49672962196528, 89486399320146, 108980891421512, 109046289024038, 73698055300676, 8122490841156, 40781204687654, 108981259612242, 89185705403972, 88081898743364, 49672958446384, 108951144900164, 106846610925124, 108976592864328]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 147
  | 7 => 924
  | 8 => 747
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7a5c4d36
  | 5, 0 => 0xf8b60aa2f0baf97fcbdd4e8fbde92672996100468bb9ef63865565ad63ee296b5bc93d05
  | 6, 0 => 0x5ae7c6a259bf0368599416bf591270ca58b976ee52d047f651866d545145d92d5080e0da4f58f4564beab7e04b556d814ae8201c497dace848d2366d481ac77847d9890347d43b3346ceaeb943a8886c3fa8330a3c0e5eb439e7a4a43701c37136e571af36a993d132abe6ee327126b3326d0aed3224e616316b9a3930a7a05f2dea3bd82ca4198a2a1feabb2928350c26e8fb3526a3d23c236d16b72198f2c7215a934d1cbe7abc1b3650ad19e4d51e194f860518c84072185c464217f6bf5a157b325814e6531a13bbb6f612cf73c30fbfac8f0f6a27cb0eb932ad0e0098a10c3fa6cb0a72a0ef080e5a9c061bcedb05f05bc804139ea203eb20ac02189bac
  | 6, 1 => 0xdbf7df91daccf2cfd666a158d658f735d233268fd12d4ba0cf222de6ce2f9fbacc5f3099cab3bb3cc94ac9dac91085a7c8fe803dc7870dcfc6150236c56440cfc405e489c0b342e6c067cfb8c0093fe6bd468b9abcc1d6ddbc2d919fb96108cfb5473d26b26e0039b1c02771b11b6c2daf939a91adf4fb33aaee924faabea273aa5f31b0a8b1d0e0a7e54f91a5114c98a4a4135ba32b731aa1b404d19f5616419ad4e3c09704af1993cd883a8cf978fa8cdb9e198b1192b9877bf38d838c35828300b28782f2dc7b7d89cc837b61ca0f7acdf015789afcba7876dc4577d06ca7773cba42743815e571819bed703aad886e9e80bb658f825b5ed211ca5dca1c95
  | 6, 2 => 0xfc5d2d93fa16ec7bf45bce26ee0809c6ebd7f10aeae2019fea049e7de7f3880ee7d46a35e7b13aa9e704dad0e2f8faf8e1f36e7ee0acd062df514411df4548b4de1a12c8dd3af0bcdcedd982
  | 7, 0 => 0x12acdeed12378f8012373fbc1234443f11bc74d3101329a210048b0e0ff63e310f4c529b0f1a56ff0ee0f71e0e9ae28d0e7231730e150fb00df55ab60d65691d0ccb350e0c3f7a660c3a54940bda75390ba477470b54e87e0af91c830a8a9ccb0a35e04f0959526e0929abb70926aba60909518d0908571508ec05ad0891d3ec07b3f6a50753d60a072f7f9a06ad35a0069ee0590693111506702c4b05e8b3f90585680905809f5704cf7e7604c274a2046c56c70407a16f03d63cb3037b898703460249031902ed030ddf900308337902dd727602d6b59702a8b174021f215801fdae0801e4d96901c8edaf019d61e4017d6c280127e61400e3454100bd3370
  | 7, 1 => 0x20d44a1520bf63c9205b4efb2014f6c61fe19e721e3bdd201e2b7a9e1d6063d91cfaceec1cf51ab41ceaccc41cd9d5571cd19f961cbc460c1caf01861c8dd8af1c5e9a9f1c234b381c1b4f211c0c404f1bf5e1041bbca6341baa94c31b6ff8e11b6db82a1b61e0a31abab8251aa030a61a74c359191b9f8b1911519b190ee44f19011df918de9e07182d10ee17f2add517c116be17bf34b417bbf6e5178e88c9173fb09716e06645166030cc161db57d160fd4f7160187df15e1007b159d0695152fb4ee14bc4ede149d5878143938b013feeb2a13ecef13138e48961385109f137d159a1362b7d01360813613563346134ef323134c178f132f3bae13208772
  | 7, 2 => 0x30166e86300dcf042f9746aa2f3b37e52f3605002f33278a2ed47f692ea2529b2e6edadb2e2d98992e1f0a0f2e1b1a982dd1e7c02dc2dfc42d4f0c542d3c4e342d054bb12cc663a72ca7873e2c6000622c46766c2c0bc31d2ba205482b92157d2b7c66cd2b4459db2ad468722a97ccdf2a6e6cd02a4e6ff529e34875293bf0c228fb3b4428e7344628a985ec2896a42f28727a44285c4dd9282aaa3b27f85c1027e6dd3527de9f9a27ab8c72274327e3268b58172688cd3c267a268c265d76572650a4c82608a2b82604191425970400252081eb24b2ba812449b05c23daaaca22fe1ce922b9d5102290d02822776461226f8be622508b89221de1df211d4ebc
  | 7, 3 => 0x446036eb4434ab2043beafb7434e2aa442d5da6c428bfec1428814b94286ca78427d6d00426c37d54269b9eb41f503d84128b85840cb0ceb40b572d740b0f8cf40615e6b405f465d3fc3efb63f0ca2f23e9e3d9f3e5784fc3e06d4c33e0322453d6d90453d306db33c766e513c338dad3c1464d73bc416c43bc32dcc3bac22e33b8770e43b523aaf3a6dfa2b395d73d238b4604b37ccf38237c2a59237754f5e3760f95236c2c61036ae2358367e9fd2364a855436269e4a360e644d35c8ed5934fe19b334ee45df341521d833a87e5b3315346132dee43232c06a0632988ce5328181fc31d5f72f31d426d331d1db6931554b22314c8f8030c1874830298b25
  | 7, 4 => 0x57715d2156d087e556cf2e8f56a319c956659ea3563011c755fa010c55db6cd455ae46e155949ffb5560122954e2d8f754c5ed86547a415054357bce539f99d65235187251b27c0b5175d9c35171bdfd51588a9150eb3dd0508cb8124ff417044f56601e4f27baa24f0acf314edadf1c4dd8066a4da104644d9065bf4ceeeee84cdeec904cafc42b4c83a5fa4c37c6724beab7e04b4d97c54b1f58a54af7ca634abd17144ab7752c49fd1e33497a9c3e493c11254935f30748e27d6448a7e7ea484b38dc48471d16481ce81547d3edab47bfe513479ddf184776b23b4741990d47390baf46dbfe3245f9c48845a8854c459b6cdd45911eed44e27ca744902830
  | 7, 5 => 0x68631a7e683442a467cdcc3e6770f19467607f7d6747949566d8ee4366028f3c65b6472165a3f96a658f825b658cbf66655a9fbd64e7d4c564e4a61b645fe74f64551343644ac5536414c6136403b6576401096263f6989a63e67dd563dee608636e0bb4636865346275a1f86200f11861fd510f61c4ca0961ba7c19603d677f5fe8db155fd12aa25f57bf115f4037585ea479365e0d79de5e0501665ded0e415dc0a8245d6411ef5d637a325d46a2d75d2eed115c5e68305c5e381e5c09abb45bff5dc45be1c1aa5bc1c96e5b4a52075b2f385c5adb56825aa9b1995a9addfb5a82492a5a5319465a25d205595a399758e63e39589098175843081a57a50371
  | 7, 6 => 0x7b0f8c157afc00717aa391e579f6d08479bc33b478ea442b78c3b67878804a3377a2b06f77353d23771bc928770b5dba7708dc6a76a18abe767e664a7675243f761f99f6761b00327603029975ae762f759330d2751a0d7c7516bf6673a42ebe7387e2537377417d7318b35072d5e80772cd55e771d4fb06713c407e70f86d2570e66c69708c04e0708b2064706e7105706079157047e4446ece9a516e86f26e6e295eb96e13b0096e0f47026e0351376d9f73646d33b51a6d25bd346d0a1c126cf2899a6c895a616c6033e76c4bff4a6b828e3b6af397156aef6af06ae51d006a9942516a8fa54c6a7750716a42d5ae69ecd32c69c6793a68825ff868810486
  | 7, 7 => 0x8972a068896d434e8951777288eb1ddf8850a225884a06e7881f9cfd87f0894b87ef607b875bae1686e9adc286d47613868b433b867e3c678676cf71852758b68494356b848f9194847892e484554d61842ce847841b593183fff40483e9904a83b5fb2483a1def0834dc402832734518320314982f8a7a782e3420f827b6bc48278ac3382649a208225cf018168d1ec8159c9f080b0623380a90889809ab38380761e00806bd0107f16c98d7f05c65f7eeebb767e77e4ef7e5349947e3cba347e1cc0b37e09bf007df9ddbe7dcc76ea7d9d1b4f7d6c15fc7d16a8c67d0d2faf7d0a8db37ccecfa57cc9d9287c674eb07b6994847b4e4f277b4e07a07b3cfa31
  | 7, 8 => 0x9d12b76f9cee39879c8707669c780b329b7673659b0d9c679a552cae9a3f7dfe9a3e72399a1ae87b99ffa31e99e74dce99890587996a544a995eda82993a630598f0df7498d142879736616196d51fb796bb7341966ea3a3965f42d896416d52957fab2194e9d7af94b8725694b45690944781f694029eb192fd123791f8e42991da455091d10b0191bbdcff916206979113a2ba90d4b8d690c20f4b90864efd90391a669031877b901b65d28fd9f7068fd751e68f0439188ee76eb08ec594d28ea328cd8e0bc07a8da333cb8d5841f38d3c60b98cc4c84d8c8f94688c4661908bd696888b09f57a8a89fb078a05eba189f3052f89d827e989ae3d2789791292
  | 7, 9 => 0xb2ab907ab22b59f7b11e3baab098762cb0803ca9b0040d53aff5525cafdf39f1afa095e0af58c04baf24759cadbefb81acd93693acbd1471ac9d4b7eac76ca47ac5bd2c7ac1622fbac0bd50babc4f88bab40e85faafa63baaaf7b587aa5f31b0aa451f16aa1d5a1caa1b86d6a9c19100a93692e9a8b027b2a8492c8aa816a15ca7115bb4a6f7308ba6a8f0bfa6a4e888a586cc79a564ed48a5079c5ca4a4135ba40fe6ada38b0130a31ddd0da3120dc9a2d4b0bba2cbf171a26c4967a2332987a1d88848a1d49452a13bc272a05b11ed9ffe549f9fabd1cf9f25729f9ef5815a9ee672889ebae6bd9e54c8589e0b91d79dede79d9d94ea5e9d6834e89d199266
  | 7, 10 => 0xc43be9b6c42598aac3a8c66bc3a53f24c3376a2fc32d2581c3246cf4c2e4ee56c2c98d13c2c13aa4c295a66cc1ef4465c1e6d52bc1dcdf04c19d0f9bc19019f2c18604b2c1609695c0e47d7ec047c27ec0116838bf6e1062bf0d26e2be86551cbe5ac951bdd6c696bda6d551bd816734bd5d6366bd55d176bd482c64bd3adb21bd3a3532bd2c47f6bd0e6ebebbe8989fbbd88bbfbace1b3bbacb7a69ba9cd7cbba7e2584b97e3405b9509c4ab9279b05b89a4bd5b88b3d03b81bab46b7ae08a2b7a1f54db77241e9b739b4d9b710088cb55bb435b530286ab5179399b4af6017b4ac0da2b43b05b8b3cdb8f7b398956eb35d48eab32dd002b2df2d80b2d23b4a
  | 7, 11 => 0xd5669d3bd44bf036d441a246d40d082cd3c8e790d3a10dfcd34bb2d8d322fe80d2fece1cd2c8d0b7d2c617f7d28a48fcd1b51155d16ba524d0e5cc5ed0563805d02e5931d02833bad0201f3dd01cb6e7cfc1de9bcfb91ec9cf8fac33cf144095cf007eb0ced644e2ce708fc6ce143b7dcdd8a037cdd1fc9ccd97494dcd679067cd2dcdf1ccfe52ceccdd5265cb82671bcb214f4fcae51e18ca00893dc9f7080bc963e4c0c945605bc91085a7c8c84686c8af9a56c8a1fef6c899eba6c813aa97c7b683f0c7846e85c74c6499c71ad989c646d81fc639282cc5f949a1c5baed76c579d2b2c56630fac54238eec515e0e9c5032ca6c4c9114bc47e3942c4418cf6
  | 7, 12 => 0xe5d3c32de54fd431e519b546e4b5c37de485ba91e468f3dfe3fe676ce3d9d697e35afae6e29b2344e2326e0de2269ec9e21090ece1e899f6e17ae10ae16b748fe0a2eb0ae02ea024e01c9ac7dfdd4bbcdfafde5adf0f2d53df0df2f6deea97d0debbf3e3de619599de096a95dda7b50cdd7ee344dd7de9dadd4ce9d6dd4a099fdc9f5b07dc3e8f5edbef145fdbbc3bfddb8b9fa6db8828b0db7b0d73db3e52f8db2135bedae8fa02da89dfb6da222d67da17b84ad9ec8cf9d9c529f5d98405e5d8c02ba6d82b1f97d8034276d7b9d970d772a463d7547389d74fbb92d74b9fccd72631afd71006a7d6ecf6dfd682427ad679cc0fd65b3f0fd633f60ad627f433
  | 7, 13 => 0xf8e4b3acf8d54773f8cf0298f8652d4af860be5ef84907b6f8230059f7fd7f57f7aedcd5f7ae3510f79fce03f78595cbf7481018f72cb833f6d24ef4f6924df1f66e5f27f6650233f65173b6f64e45d9f5a78820f55daa45f4f61812f4a16f80f494a606f48dc47df3c09ea2f367ccf1f342bbfbf2cf0fadf264f621f1ee5b8bf0ec4dbef01e968aef189e53ee5c41c7ee0f2c2aedc8dd90edbdd211edb5ee6dedb1d2a7ed4a3ecaed1e88abecfd6279ecb2d012eb59dbd0eb477ce2eab6c049e9d6bf0ce9d2a346e95de944e92f0392e8a85c02e84f7ceae839ce3ae81538b7e7ed8c62e7e1bd1ee7d97a98e776c717e73c13c8e618b202e5fd3d0de5ddae4e
  | 7, 14 => 0xffba6adbffb18372ff72944dff39d38cfef49eacfe8e9fb3fe204b9ffe172c6afdf5f7c2fd5aec58fd1ec5d8fcd36892fc792c06fc6db308fc5978d2fc3fa3ccfc32fd15fc09642efbc1fe0ffb0291e7faa06856fa6b5027f992519bf97bbcf7f9573119f9512a3bf94e73fef906bdb1
  | 8, 0 => 0x1472a59a13e03d4013b9b29913b0aa6913a62290139e092c13741cbf13172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1147512f1134d98b10cf47f7105fae6e100673930fd78a7a0f3fa5900ebf39420dcb36fc0dadfa5a0dac57240ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c0d30c80bfe0a830b0609310ab35a530a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d1098434f40958a757089092cb0833f081074f616d072f7f9a0703f3cf06eb5efe05133d1404e2615e04d9263804c06354039fa6b50335e21d02c61e3b029f3d030149a9e5012c9525011ae94c0028e6e600274461
  | 8, 1 => 0x2c07c3d52b7606152b61d0852b57d14a2b1fd4852adb030f2a92cbe42a4383fa2a23fcd82a134ad929cf964b29bd37e22993b03c292cd5a028e43b1e28d33cda27fb74ab27b71d7427700177263c19f42629e4ba2617efd52603f20d25eb3ab6252c39f925050bbd24582c842337f35b224ab5592240676921fceae3211ed87820e98c7920d53b2f20d44a15209f67772073dbac20413c611f598dcd1da0ad9c1d6cc1251d29cf891d12c60c1cf51ab41c92f1f71bfa5e071bcad3701b7a5e6c1b37b0251afe2ed51ac0a6871a69146e19adf71319056fde18f6971718d249fc18c949bb17beeb92179e9253168f19c115ecdf7b15c9f8f41526407d149d5878
  | 8, 2 => 0x41ce8a67416b83fa4129e34b4127055140bb7374404bf1993f6bf1183f2081f13ee651823ea9d6383e8e344a3e70b6583dc259163d4653de3d4090303cecc7523bef7fd43b6409d33b20111c3ac240543ab9038339c157c739b9f006394fb8b438e1339038b59803379bce5137933a5537839df33758d8c136c21e2336b8da2f36650291360b263135d682b2351f28e73517af453415ef49340a2dc33380ffa7333debc03320e7c3326090e2321af59831b1172131a90883316461b0315b8c3830f8a76830ef0df930e2f8b830be63352efa42272ee480802ecb0af82e8161812e5ad0f42de250752dc2dfc42d85324f2d5eedfb2d121e5d2cfa0dc62c54b4db
  | 8, 3 => 0x5a3189ca58afec955709eed657071c3856bc14ea555817c95531749d54faa4b652f4ce4052c743405288adbf51b693ab4ff417044fd860234f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d1f0d0a4c976bcf4c197ce34beff0934b7de2204b68370a4b4f885c4a3e124249d14abc4982a83a493fdda948c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf479b573f4747e7a84732c7a14729fcca4719203d46a7880d467d24f3465f8381462e36a1460f732745c7f056454ab35b4506208844e8ce4a44cc331244a1f9124464ac9d44474d234328eb01431145a44272782d423aaae84210a9cf41f729fd
  | 8, 4 => 0x6d7021b16d0443e06ccba2d86ca5b7746c6fb5386c3fb0cc6c2af9786aef6af06ae51d006aad1ab56a43e0666a2305c369c6793a69a020e96990f250698745fb67c3833566a00faf668492776633c4bb65a3f96a6589e6d065386bc5650d018564f452d764bf7039648b31c7642c250c640b0b2163e72fb762e4a8246256236e623d59bb61ea5a3f61da8d7c61c4ca0961aab76f616e6cfb61437d3a60de9ed75fe8db155faa0f485f42f66a5f09e6af5ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645d2578a05d220a4f5cf92bd15ccd19515c99a7b05c8529465c5e68305c09abb45bc117205b5f44915b104e755abc8ed05aaf22835a659f51
  | 8, 5 => 0x7ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387d7af2fe7cc55b347c5139427be7163e7be224367b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a4f05177a4a86af79fe75a079eed83c79eac4a4789c2ad6781bbe8877a9b5ef7761408c771805597703944876f5200b769239d8768099a4768084537656ba3b7610422375ae762f75a33844759d1f7e75846a7275799391756a51b37546e97a744b2fc67433b9e77432ac4a73f5bfea73f2d57473ed845973d6544573c806ee739aba4d72f0848b723112c2712e11c7709f29e0709007b36ece9a516e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db13d6a
  | 8, 6 => 0x92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76916cbbed913f15cc913ca0a8904481bd9016997d8f9deae28f7e85b78f0439188ed83cbc8e51afca8e158a828dbb17a38d8d8c8c8cf9d90f8ca426748ca131358bf9ac1f8bd5dd3d8b313f378af104c38addefd28abc432d8a59084f8a31c075896abc1d891d8b73890870db887fc3178836d176878f7c00878bfb77873abcfc873a781286c21144869920c38679d8ee863e8dca85e9baae84a4eb098494356b848e7339846c584a845f52cd84554d6183f51b858379858d834f78638335bccb8319792382912c5381fd568a81825f1680f8674380bf2f29808328c380761e008059a252800a23d0
  | 8, 7 => 0xa87d0737a7b45779a7325707a729c84aa6ccf1cda6c36e48a6b6a45ca69ea38aa699b8eba6762c30a641cd3da6132c8fa5efcd55a5979a20a53e5d47a51d260fa4b1058ea408e3d7a390573ea2dc573ea2856c09a230c1eda22ad984a1227608a0cdf1f5a01ea3699fe86e8d9fdffdca9fabd1cf9f7083209ea809f79e7fde839e57715f9ddc40279d99e6009d88b8ae9d5b548d9d4346a79c702a6a9c2db8489b2729919af4a6149a1f04419a1ae87b99f3538199e605dd99563c299953801d98a02c339856c76d980b9786973ed5bb971b78fa971576b396bfd52d96207c3895a5e402959819669579d74f95244d0693ef512a93ed392e936e5d7d93676f2d
  | 8, 8 => 0xc1162fb5c01f313fc007f3c7bdadf2e6bd919daabd29a123bceb6dddbc99bf6dbc61b383baf6b536ba7e2584ba6412eaba5dd02cba304ae5b9a197a3b94a71c2b9344ae2b91bb9acb917cd8fb8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db63c66bbb4005fd8b398956eb38e477eb36f1e86b3294770b30751c1b2fefee4b2eae545b21132e4b1b9b89cb1902a73b12b8a76b0def860b0ba412eafe6373aafb0ccd5af8218c1af3dcd76af22ab5cae5f719fae320383adeac070ac857047ac6a2aeaac4113c9ac0707d9aba938e9aba72f48ab5143c1aaf8f363aaab0016aa83b7faa9dcb0daa9c4022ca9a9ef92a90a9eb1
  | 8, 9 => 0xd9d02d79d980a4dad96314cbd92f797bd8bf007fd8a058a1d866e599d76b586dd7575791d744e4e4d6d774dfd64c5e49d5a17579d57b2f68d56e1b5dd54d50f2d4f48d21d4950c5cd4029aa7d3803890d303e22ad2ef3c3dd2cc32a8d134612bd1300d07cfe6bf07cf7e006acf56029bcf1e1ca8ce791111cd75390ecd3d5fe9cd087d4bcbf8a2e1cb9ed109cb10881bcb0bf4d2caada87dcaa8a944c9dc7472c963e4c0c95ae30ec949d226c8755623c8056c20c7d6cdfec7b2b977c7a1eb60c6b13515c6160ec4c5abd254c577fa23c56e85b2c4fea445c4c3a943c3a8c66bc397ce49c35c2706c31a71ffc249bed2c23db30dc2054b3fc1d0a481c1c7c6d9
  | 8, 10 => 0xf0af7675ef83ac5cef463ff4eee682d4ee9ef714ee5c5056ee4e9137ee43f5cfee18f3a5ed4cb68ced407379ec4d3744ec02065ceb9a0147eb94363ceb6e52dfe9c11186e955a311e92179cde81538b7e7b46f4be7a23e5ee7919837e7484ecae682d354e65117a9e646e807e605e7c2e5b3348ae548998ee5439b84e5427ecae4fa4eb6e4ee52bee49af9b4e48b24f7e3e7eb29e3db6be9e2699555e231d891e1e9a166e19a597cdffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782df333469df3041e7df14aed6deea97d0ded08536de635fcdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3dadfddefda3bba91
  | 8, 11 => 0xfeb4916afea82cddfe1aa226fe02d276fdcbb131fdae81a5fd95197efd6648a9fcfd74c7fc519ce6fc481500fc32fd15fbd7cab9fbb7c077fba678c4fad91c3efa8ae9a3fa7fc083fa3b72c5f9cf5244f7705476f6775773f649ea54f5fca222f5e3b212f5d284e5f589f083f52ca743f50052a3f4d26aa8f4a87c20f498f3c6f42190f3f406f4ecf3481209f2d80fa1f2806609f16dda4df1551f9cf0fd7c3cf0f93e04f0ca0198f0c94cbf
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffcccccccc00000000ffff0000ffff0000ffff0000ffff0000ffffffffccccccccccccccccccccccccffffffffffffffffffffffff00000000ffff0000cccc0000ffff0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 1 => 0xffffffffffffffffaaaaaaaaaaaaaaaaccccccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f088888888888888888888888888888888ffffffffffffffff0000000000000000ffffffffccccccccffffffffcccccccc
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0faf0faf0aa00aa00ffffffffccccccccffffffff00000000ffffffff00000000ffffffff00000000
  | 0, 3 => 0xcccccccccccccccc00000000000000000000ffff0000ffff0000ffff0000ffffcccccccc00000000cccccccc00000000faf0faf0faf0faf0faf0faf0aa00aa000000000000000000ffffffffffffffffaf00af00af00af00aa00aa00aa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 4 => 0xf000f000f000f050f050f050f050f3333333333333333333333333333333300000000ffffffff00000000ffffffffffffffffffffffffffff000000000000ff00ff0000ff00ffff00ff0000ff00ff00ff00ff00ff00ff55ff55ff55ff55ffff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccc8800880088008800fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000fcfcfcfcfcfcfcfcccccccccccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 0, 6 => 0xffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaa88888888aaaaaaaa88888888ffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccccccccc8888888888888888aa00aa00aa00aa00aa00aa00aa00aa00000000000000000055ff55ff55ff55ffff00ff00ff00ff008800880088008800
  | 0, 7 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff00ff00aa00aa00aa00fffff0f000000000fffff0f000000000fff0fff0ff00ff00aaa0aaa0aa00aa00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 0, 8 => 0xaaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffff8800880088008800ffffffff000000000000000000000000fff0fff0fff0fff0faf0faf0faf0faf0fff0fff0fff0fff00000000000000000ff00ff00ff00ff00bb00bb00bb00bb00f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 0, 9 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaeecceecceecceeccaa00aa00aa00aa00cccccccccccccccccccccccc00000000cccc3333cccc3333cccc3333cccc3333ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000cccc0000cccc0000cccc0000cccc0000
  | 0, 10 => 0xff0fff0fff0fff0faf0faf0faf0faf0fffffff00ff00ff00ffffaa00aa00aa00fcfcfcfcfcfcfcfc0000000000000000fff0fff0fff0fff0aa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffaf0faf0aa00aa00faf0faf0aa00aa00
  | 0, 11 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffff00ff00ff00aaaaaa00aa00aa00cccccccccccccccc3333333333333333fffff0f0fffff0f0ffff0000ffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffccccffffccccffffccccffffccccffffccccccccccccffffcccccccccccc
  | 0, 12 => 0xffff000000000000ffff000000000000cccccccccccc0000cccccccccccc0000ccccccccccccccccc8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffff0f0f0f0ffffffff00000000cccccccc33333333cccccccc333333333333333333333333ccccccccccccccccffffffff888888888888888888888888
  | 0, 13 => 0xffff0000ffff0000ffff0000aaaa0000ccccccccccccccccc8c8c8c888888888ffffffff0000000000000000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0ffff0fff0ff00ff00faf0faf0aa00aa00ffffffffffff0000ffffffffffff0000
  | 0, 14 => 0xffffffffffffffffff00ff00ff00ff0055555555555555555555555555555555ffff8888ffff8888888888888888888800ff00ff00ff00ff00ff00ff00ff00ff000000003333333300000000ffffffffffffffffff00ff00ffffffffaa00aa00cccccccccccccccccccccccc88888888ff0000ffff0000ffff0000ffff0000ff
  | 0, 15 => 0xf8f8f8f888888888f8f8f8f888888888fffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555ffccffccffccffcc0000000000000000ffffffff0000ffffffffffff00000000000f0f0f000f0f0f000f0f0f000f0f0ffff0fff0fff0fff0ff00ff00ff00ff00cccccccccccc8888cccccccccccc8888
  | 1, 0 => 0xfffafffafffafffaaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffff0000cccc0000ffff000000000000ff00ff00ff00ff00ff55ff55ff55ff5544444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00f000f000f000f000f000f000f000f000
  | 1, 1 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff888888888888ffff888888888888ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00ffffffffffffffffffaaffaaffaaffaaffffffffaa00aa00aa00aa00aa00aa00555055505550555055505550555055500000ffff0000cccc0000ffff0000cccc
  | 1, 2 => 0xffff0000ffffff00ffff0000ffffff00ff00ff00ff00ff00ee00ee00ee00ee0000ff00ff00ff00ff00aa00aa00aa00aaffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffff00ff000000000000000000ffffffffff00ff00ffffffff00000000ffffffaaffffffaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000aaaaaaaaaaaaaaaa8888888888888888ffffff00ffffff00ffff0000ffff0000aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0f0f0f0f0f0f0f0f0f0f0f0f00000000ffccff00ffccff00ffccff00ffccff00
  | 1, 4 => 0x3030303030303033333333333333333ffffffffffffffffffffffffaaaaaaaaa8a8a8a8a8a8a8a88888888888888888aa88aa88aa88aa88aa88aa88aa88aa88ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00aaffaaffaaffaaffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 1, 5 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00ffffffffffffffff55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff00ff00ff00ff00ff00aa00ff00aa00ffccffccffccffcccccccccccccccccc
  | 1, 6 => 0x5050505555555550505050555555555fff0fff0ff00ff00fff0fff0ff00ff00ff30ff30ff30ff30ff30ff30ff30ff30ff33ff33ff33ff333333333333333333aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffff00ff00ff00ffffff00ff00ff0000000f0f00000f0f0000ffff0000ffff
  | 1, 7 => 0xf3f3f3f3f3f3f3f33333333333333333000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc00000000000000000aaaaaaaaaaaaaaaaffff333333333333ffff33333333333355005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffccccccccccccccccccc0ccc0ccc0ccc0
  | 1, 8 => 0xff00ff0000000000ff00ff0000000000ffffaaaaffffaaaa00000000000000005555555555555555550055005500550055555555550055005555555555005500ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffff333333333333333333333333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030
  | 1, 9 => 0xfafafafafafafafaaaaaaaaaaaaaaaaa00005555000055555555555555555555babababababababababababababababa0303030303030303030303030303030388008800880088008800880088008800cccc888888888888cccc888888888888bb33bb33bb33bb33bb33bb33bb33bb33ffffffffff00ff00ffffffffff00ff00
  | 1, 10 => 0xffeeffeeffeeffeeaaaaaaaaaaaaaaaa000000ff00ff00ff000000ff00ff00ffffff000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aa00aa00aa00aa0088cc88cc88cc88cc88cc88cc88cc88ccfffffffffff0fff0ffffffff00000000
  | 1, 11 => 0xafafafafafafafafaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000ffffcccc00000000ffffcccc3333333333333333ffffffffffffffffffff0000ffff0000aaaa0000aaaa000000003333000033330000333300003333ccccffffccccffffcccccccccccccccc00000000555555555555555555555555
  | 1, 12 => 0x3333333333333333000f000f000f000f00ff00ff00ff00ffff33ff33ff33ff33ff33ff33ff33ff33330033003300330033003300330033000f000f000f000f000f000f000f000f0000000000000000004444444444444444fafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 13 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffffffffffaaffaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fff0ff00fff0ff00fff0ff00fff0ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000000000ffffffffffffffff4444444444444444
  | 1, 14 => 0x11111111111111115555555555555555cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaacccccccccccccc00cccccccccccccc0055555555555555554444444444444444fffffffffffffffff000f000f000f000
  | 1, 15 => 0x3333333333330000333333333333ffffff00ffffff000000000000000000ffffffff00000000aaaaaaaa000000008888888888888888aaaaaaaaaaaaaaaa0000000000000000777777777777777700000f0f00000f0f00000f0f00000f0fc8c8c8c8c8c8c8c88888888888888888aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 0 => 0xffff0000ffff0000cccccccccccccccccccccccccc00cc00faf0faf0faf0faf0aa00aa00aa00aa00ff00ff00ff00ff00ff33ff33ff33ff33ffff0000ffff3333ffff0000ffff3333ffffffff33333333ffffffff3333333333333333000000003333333300000000ffffffffffffffffbbbbbbbbbbbbbbbb
  | 2, 1 => 0xffffffffffccffccffffffff00000000aaffaaaaaaffaaaaaaffaaaaaaffaaaafafafafafafafafa000000000000000000330033003300333333333333333333f8f8f8f8f8f8f8f88888888888888888ccccc8c8ccccc8c8ccccc8c8ccccc8c8fffcfffcfffcfffcccccccccccccccccffff0000ffff0000ffffffffffffffff
  | 2, 2 => 0xffffffffccccccccaaaaaaaa88888888aa22aa22aa22aa22aa22aa22aa22aa22aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3aaafaaafaaafaaafaaafaaafaaafaaaf00000000000000000000ffffffffffff
  | 2, 3 => 0xffffffffffffffffcc00cc00cc00cc0003030f0f03030f0f03030f0f03030f0f000f000f000f000f000f000f000f000fffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00
  | 2, 4 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffffcccccccc0000000000000000000f000f00ff00ff000f000f00ff00ff00330033003300330033003300330033fffffff0fffffff0ffff0000ffff0000ff00ff00ff00ff00fa00fa00fa00fa00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 2, 5 => 0xff00ff00000000ffffffff55445544554455445544554455445544000000ff000000ff000000ff000000fffffffffffffffffffafafafaaaaaaaaafffffffffcfcfcfcffffffff00000000ffccffccffccffcceecceecceecceeccffffaa00aa00aa00ffffaa00aa00aa00c8c8c8c888888888c8c8c8c888888888
  | 2, 6 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa0000000000000000ff00ff00ff00ff00000000ff000000ff0000ffff0000ffffaaaa888888888888aaaa888888888888ffffffffffccffccccccccccccccccccfffffff0fffffff00000000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f000ff00ff00ff00ff0000000000000000
  | 2, 7 => 0xffffff00ffffff00ffffaa00ffffaa0000005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffffffeeeeeeeeeeeeeeeeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cccccccc888888888888888888888888
  | 2, 8 => 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00aabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffff5500550055005500fffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00aaaaaa00aa00aa00aaaaaa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f
  | 2, 9 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0fffff000000000000ffffffff0000000000ff00ff00ff00ff00cc00cc00cc00ccffccffccffccffccaa88aa88aa88aa88ffffffffaaaaaaaaffffffffaaaaaaaafffcfffcfffcfffc000000000000000055555555444444445555555544444444
  | 2, 10 => 0xababababababababababababababababffffffff00003333ffffffff00003333aaaaaaaa88888888888888888888888800000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc3333333333333333777777777777777754545454545454545454545454545454
  | 2, 11 => 0xfafafafafafafafafafafafafafafafabb00bb00bb00bb00bb00bb00bb00bb00fefefefefefefefeaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000000000000000333333333333333333333333fffff0f0fffff0f0000000000000000000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff
  | 2, 12 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaabbaabbaabbaabbaabbaabbaabbaabbaa00003f3f00003f3f00003f3f00003f3faaaa0000aaaa0000aaaaaaaaaaaaaaaacccc8888cccc88888888888888888888ffffffffaaaaaaaa0000000000000000ffffffffffffffff333333333333333333333333333333330000000000000000
  | 2, 13 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555550055555500555555005555550000000000fffff0f000000000fffff0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 14 => 0xffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc000000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000ccccccccffffeeeeffffeeeeaaaaaaaaaaaaaaaa
  | 2, 15 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000ffccffccff00ff00ffccffccff00ff0000000000555555550000000055555555ffffffffffff00000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 3, 0 => 0xaaaaaaaaaaaaaaaaffffffffffffffffeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffff0000ffffffff00000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000
  | 3, 1 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc000000000000000000000000ffff000000000000ffff0000
  | 3, 2 => 0xffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000
  | 3, 3 => 0xffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffffffffffffffff000000ff000000
  | 3, 4 => 0xfffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000
  | 3, 5 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff000000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa
  | 3, 6 => 0xfffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0000005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc0000cc00cc00cc00cc00cc00cc00cc00cc
  | 3, 7 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111ffffccccffff0000ffffccccffff0000
  | 3, 8 => 0xcccccccc88888888cccccccc88888888ffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc000000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000
  | 3, 9 => 0xffffffffffffffffffffffffccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x10030481c095000440c02008014100403008020060800c0401000258080306008020f60200c040e000258000d0602c14095000200c020380140004030080a005
  | 6, 0, 0 => 0x400c0e1106412c000801842200987d8001b080081c000f300010060107400096000440c0c010041ec0808018040100025c001003030380e04b000361003038001960004006020700012c00080181c1a0c8258000d0602c1c1304b00030060b838000960800c18020705812e1001830040e0a825c001003008281304b00022060103800096
  | 6, 0, 1 => 0x400c0b0700012c00080081c300f02580010030081c311730002002070583c2e6000400c0e1806412c00080bc040e0002580010030382c191730400c2d010385809700040562a0700012c00080180429000258001001038441e04b0002006140382c096000400c0e0009c12c00030080026128258001003090040e0030000c230103826096
  | 6, 0, 2 => 0x18040e0b0945cc00080d0040e00025800101a030043304b00020060103874096080d018020705412e000801818391c0258000601038442504b000200c0103826376000440c0c010382ac00080186c0e0002580003060083a3504b000200607080000960006c0c02070004ac00080d05a0e190258001003030403304b0002028070c83c096
  | 6, 0, 3 => 0x400c3e070c886c0008018800e000258001003008842604b00020062083826096000400c0c200cc12c000803800190f0258000d030081c0004b000202b060fc14096000340c0c010cc12c00030a01c32128258001003008002604b0000c02070c04a096020400c020083800e00080187c0e000f58001003090780207300076061683864096
  | 6, 0, 4 => 0x400c440705812c000401818020383d8001003030040126b00020060600898156000100c0c010141ec0008030044b098258001b08018880e003000204a0103800496000081c000f09412c00068300448238258000607000322504b0002006168081c466000100c02070008ac000d8400c02070018001003110002604b00076060103800096
  | 6, 0, 5 => 0x40040e0007812c00081600c02000258001003038ae0004b010060c0100426097000400c0e0006412c00081580c020702582006060081c152ab800200601014000960003418022402812c0008018040e2a025800100314c1c0004b000200c29038260960014418020704c12c00080185a500702582006168389e3204b800220606008024e6
  | 6, 0, 6 => 0x1818023104c12c0001830041d050258001003030046109b0002059011200009600040880e0007812c00080180422130258000403030040e303000200601038265f60006c2006010004cc0008018040e2f025800100303004132eb000205c010380009600040680c2d82812c0008018185a09825800102c830160a04b010060c010381e097
  | 6, 0, 7 => 0x18880e0009412c1003030040e03855c001b08018040e11300020060119400096000400c281909812c0008018180e099ad8001003038646a04b0002006010c04c096000400c690103812c00080180416130b980068338081c0004b0000c02070004a0960019c18023302812c0008018186532025800100300802000fb000c6060103800096
  | 6, 0, 8 => 0x1c820062203812c000d8400c28070c98100403030040107b8002006011c400096000400c0c0100458c000d8400c02070c180010030081c1621b00020700103826096000400c020701c00c00080181802038cd80010378081c0004b000200606008dc0960001818020704cdac00081b00c0e0002581004030081c0004b840060c010041e097
  | 6, 0, 9 => 0x8018b6390002580010010004c1e04b00020060009832096
  | 7, 0, 0 => 0x400c02098004c0970004068020704ce80970004056063c83826097000400c0c280081c097000400c0c011e026097000400c770704c322e7000ec0c0c01038ec097000400c0c01038ea097000400c0c010380e0f7000400c0207000123d7000400c0219098e8097000400c0c0101464097000440c0c01038140970001818020704ce6097000400c0c1f04c4c3d7000105e0c0103826457
  | 7, 0, 1 => 0x6c2006060d81c13700045080c0103826097000400c0209898e8097000400c83010381e097000181802072084a097000181802072044a097000400c2d4004c4c097000400c0c3f8081c097000400c0c01038fc097000600c0c0b83814097000400c0c071f432097000400c3e0704ce83d7000400c0c01004267c7001ec18020704c3c097000400c0c0704cf40970006c20060603840137
  | 7, 0, 2 => 0x340c020704ce8097000400c0c010382a1f7000400c0c0103914097000400c0c010391209700040060c01038140970004018020704d1009700040b0060600864097000401802071f43c097000401813130643c097000400c790104c4c097000400c0c010390e097000410c0612030040e7000400c0c011c41e0970006c2006060090a267000340c0c0104c4c09700040ee020704c3c2e7
  | 7, 0, 3 => 0x80185a0c0713c26098000440c0c0704c3209700040185b1c84c3c097000200c0c0107414097000400c77010381e2e70006d2206060081c137000400c0c01039200970006c200601038642e70006c2006478301c1370000020062203800096000411c06060081c0970006c208d03030040e7000400c0c0103918097000401c130c9d03c097000400c8b01038000970006c20060603814197
  | 7, 0, 4 => 0xec0c0c0104c4c0970025c18020704c4a097000400c0c0103866097001a020060103800097000400c024b0381e097000400c0c0119814097000400c020704d2a097000181802072504a097000100c0c01038ec45700040b80c0103864097000400c0c0789832097000400c0e0780032097000400c02070c812437000400c0c0103926097000100c0c01038269270006c200c01038141e7
  | 7, 0, 5 => 0x413c9d0704c320970006c2034060081c137000181802050984a0970004418020704c3c097000400c24060081c0a7000400c0c01005381f70006c209b060081c1370006c20060600864267000400c0e07864e8097000400c0c010393409700018180e3b0644a097000400c0e108802609708018185b010382a098000400c0c070d432097000400c0c0704d32097000400c980103864097
  | 7, 0, 6 => 0x40060c0704c32097000400c0c010a41409700030040e3b0784a09700018040e051d04a0970006018170704c3c097000401802070d43c097000400c0207284e8097000440c0c01004260970006c20060103864747000400c0c2d8e41e097000181802072704a097000400c0c0728032097000400c0c0127c14097000401802078983c09700040040e078003c097000ec0c020704ce8097
  | 7, 0, 7 => 0x6c2006010382674700040560c1503814097000401802072803c0970006c200616a001c1370029820060103800097000400c5b0103800097000400c2d010382c097000400c0c010a54a09700040040e079d03c0970006c200606008262670006c20060103826007000400c0c012904c097000181802072144a097000400ca35104c3209700040940c01038ec4970003418020712026097
  | 7, 0, 8 => 0x400c0c072a832097000405e0c0103814097000100c0c0104c4c45700040060c0100426097000600c0c0b8381e097000400c0c0111c4c097000400ca9010381e0970006c200c0704c321e70006c20063c8081c137000400c2801038640970006c1a06060081c1370004146025104c3c097000400c0c5404c3209700040b20c0112064097000400c0c0104d4e097000440c0c010381e097
  | 7, 0, 9 => 0x6c2006060081cb37000181813130644a0970002018020e84c3c0970006c20060103800097000400c0c072c832097000400c0c01004641f70004018025404c3c0970004162060103864097000413c9d010381e0970004018020704d600970018c0c0c010386409700018ee020704c4a2e7000400c0c072bc32097002b83610030081c327000400c0c010395a097002b02006062ac1c137
  | 7, 0, 10 => 0x6c2006060381e197000181c130c9d04a09700040b20c0583826097000400c0c010396e097000401802072bc3c097000401802072a83c097000400ca3012881e097001a0ce0c0103864097000400cb6010386409700040060c010381e097000400cb50104c4c097000400c0c0104d68097000400c0c0700032097000340c0c010388e097000100c020704ce8457000181802071f44a097
  | 7, 0, 11 => 0x400c0c012f426097000400c0c072f032097000400c021084c4c097000417606060082609700040940c0104c4c497000400c2d070c8320970006c7606060081c137000300413130784a097040400c0c010041e098000401802072c83c097000400c0c220381e097000400c0c012e84c097000400c0c012e44c097000400c0c01004261f7000400c0c0583814097000400c0c012e026097
  | 7, 0, 12 => 0x400c0c0104d84097000405a02070c83c097000400c0c6084d80097000440c0c01004261f70004094020704ce8497000400c0c0104d7e0970006c200c010381e1e70004018021484c3c097000081c133a0784a097000400c0c0708014097000200c0c010741e0970006c0c0c0103814257000400c0c012a01e09700040680c2d83826097000400c020704d7c2e7000401802070003c097
  | 7, 0, 13 => 0x400c0c0103994097000400c0c0103992097000181802070d44a097003218e020704c3c097000400c0c010381ec67000181802078984a09700018040e078004a097000400c0c0713832097000400c24060081c0f7000405e0c0704c32097000400c0c010398a0970006c2006060081ca47000400c0c0103988097000400c0c0103986097000400c0c1b03814097000401802072f03c097
  | 7, 0, 14 => 0x40d806060386409700040560c150381e097003400c0c0103826097000181802072804a097000400c0c0133c4c0970006c2006060081c477000400c0c0119426097000400c0207058122e7002793a020704c4a097000401802071383c097000400c0c010399c097000400c0c013344c097000400c0c1c84d98097000400c2d0103996097000400c0c010a41e09700018040e079d04a097
  | 7, 0, 15 => 0x400c023b098e8097000400c0c01014ec097000400c0c010544c097000400c0c01039a809700010200601038000970006c0c0c0704c32257003200cc7010381e097000400c0c0134c4c097000400c020733ce80970000c18020707426097000400c020712000097000400c7901039a40970001946025104c4a0970000c18020704c4a097000400c0207344e80970006c20060600978267
  | 7, 1, 0 => 0x40180e1004c3c0970006c18020704c3c257000400c0c4289832097000400c8301038fa0970006c2006060081cba7000400c0207054e80970006c2006060081cb97000400c0c058042609700040680c01038140970001818025404c4a097000400c0c0113014097000405e0c010381e097000400c0c010584c097000400c020705800097000400c0207000320970006c20060103978747
  | 7, 1, 1 => 0x181802072c84a0970004018022404db40970004018360704c3c0970004018026c84c3c097000002006010004c096000400c0c01039b0097000400c0c01039ae097000181802072bc4a097000181802072a84a0970019c18020719826097000400c020704dac097000400c0207058e80970006c20060103842137003542006060081c137000400c0c1f038143d7000200c0c0113026097
  | 7, 1, 2 => 0x40180e050643c097000400c0c011c426097000400c0c070801e0970006c0c0c010381e257000400c790103814097000340c0c01038140970037020060600802137000400c0c010390a097000400c830103826097002440c0c0704c32097000400c0e19064122e7000181802070004a097000401802428983c097000400c020736c0009700040b00606008ec097000400c0c058381e097
  | 7, 1, 3 => 0x40400c0c010382c09800041360c0704c32097000400c0c01039c0097000400c0c1909832097000400c026f03800097000400c0c0737c3209700040b80c01038ec097001ec0c0c0103826097000400c0c1b0381e097040400c0c010382a098000400c0c01378660970024418020704c3c09700040040e19078122e7000181802072f04a0970001818020704dba097000185a02070c84a097
  | 7, 1, 4 => 0x400c0e0980032097000181802071384a097000400c0c0104dce1f7000400c670103800097000bc18020704c4a097000400c020704dcc097000400ce50104dc8097000400c020284ce8097000400c0e19064e8097000400c0c0704cd40970006c200606008ec267000400c0e19065c6097000400c0c010049c1f7000400c0c01039c40970006c2006060081ccf7000400c2d063841c097
  | 7, 1, 5 => 0x400c0e09864e8097000400c0c01039d009700040183e0704c3c3d70006c2006060081c167000400c0c2d8e464097002440c0c010381e0970006c200601038ec747000400c0c01038700970002020060103800097000400c0c1404c4c0970006c2006060081c157000400c8f060381e097000ec0c0c0103814097000400c0c01038fa097000401802190983c097000400c0c0989832097
  | 7, 1, 6 => 0x400c0c010cc4c097000400c02070006609700041de060103800097000400c0c01039dc097000400c0c00880261f700040b0060104ce809700041da0c0104dd8097000413c24060081c137000400ceb0103864097000400c0c013a84c09700018180b0704c4a097000400c0c010381ee97000400c2d0103902097000401802098983c09700040040e098003c09700040040e191d03c097
  | 7, 1, 7 => 0x600c0c0b83864097000400c02070cce809700040f2020704c3c097000400c0c013c8260970003418020704c3c097000400c02073a8e809700040680c010381e097000400c0c01039e209700041360c010381e09700040040e099d03c097000003610030081c006000400c2d7803826097000400c02070004c09700040b20c01120ec097000405a800704c3c097000440c0c0103864097
  | 7, 1, 8 => 0x1818020704dea457000181802428984a09700040b8020704ce80970801818020702812558000400c0c013d04c097000400c0c01004ec1f7000400c0c0103c4c097000400c020703c00097000400c0c013cc4c09700041620601038ec097000400c0207268e80970018c0c0c01038ec097020400c0c010041c0f8000440c0c0103826097000400c0c1f0381e3d700040b80c0104c4c097
  | 7, 1, 9 => 0x18180e050644a0970006c20060104c4c747000340c0c010381e097000400c0c01039ee0970006c2006060080a1370006c20060603864197000400c020703ce809700040060c0103864097001a0ce0c01038ec097000400cb601038ec097000400c2d400381e097000100c0c0103814457000400c770103800097000400c0c2d93c26097000400c0c013d8260970000020060103844096
  | 7, 1, 10 => 0x40b20601038000970006c2006060081cfc70006c200c01038641e70006c20060603826197000400c0c072903209700040b2060600866097000200c0c0107464097000ec18020704c3c097000400c0c01039f609700018040e19094122e700040182a0704df4097000400c0c01039f2097000191e0c0704c4a09700040180e078643c097000400c0c01039f0097000400c79010381e097
  | 7, 1, 11 => 0x181802190984a097000002006010382c2e6000400c24060081c327004080c0c0104e020970006c20580303004137000400c0c0103a00097000400c0c200381e097000400c0c0104dfe097000102006060081c15700040940c0103814497000400c02070001249700040940c0103826fe70006c2006060a01c13700030040e050784a0970018c56060603826097000400c02073f400097
  | 7, 1, 12 => 0x400d040103826097000400c0c2d8e5540970006c2006060081c337000400c440703c0009700040060c010386a097000400c0c0711c320970004162060104c4c0970006c2006060081cea7001641a0c0112026097000ec0c0c010381e0970018c0c0c0104c4c09700042060c01038260970006c200c01038261e7000401802072903c09700040b2022404ce80970026c18020704c4a097
  | 7, 1, 13 => 0x40b20c0113c26097004202107060081c1370006c205c060081c137000400c025c898e8097000400c020084ce81f7001a0ce0c0104c4c0970018c0c020704ce8097000400cb60104c4c097000181802098984a09700018040e098004a097000400c0c0141826097000400c0c010a46409700018040e191d04a0970000020060103860096000400c2d070e464097000400c0c0103a0a097
  | 7, 1, 14 => 0x6c2006060081c0f7001a0ce020704ce80970001018020704c3c45700018040e099d04a097000200c0c010746a097000400c0c0708138097000400c0c0104e18097000400c0c0103a16097000400c0c014282609700040560c1503864097002980c0c01039fa0970004018020711c3c097000400c0c0113c1409700040d80606038ec097000400c0c01424260970000020061403864096
  | 7, 1, 15 => 0x400c0c0103a26097000400c0c012044c097000400c0c8903826097000405e0c0103864097000400c0e1084c32097000400c0c0103a22097000400c0c01038271070043c0c0c010382609700040940c0704c32497000301c130c8784a097000400c0207438e8097000400c0c072e832097000400c0c072e432097000100c0c0101426097000400c0c010381f0d70006c2006060081cf47
  | 7, 2, 0 => 0x200c0c0101c2609700040040e1084c3c097000100c0c010381e457000400c0207208e8097000400c02070003c097000400c0c014584c097000401802072e83c097000401802072e43c097080181802070e42a098000400c0c013244c09700020060c01074260970006020060103800097000400c0207454e80970006c2114030301c137080181802070742a098000400c0c012084c097
  | 7, 2, 1 => 0x400c02070740009700042380c0103826097000400c0c0103a36097000400c2d1f038640970006c20590600890137000400c0c01074660970006c2006060081d1a700018180e078644a097000400c02070004a097000400c0c0583864097000400d19010381e09700010b0060600826097000400c0c0103a30097000400c0c010389c097000400c0c010389a097000400c0c0103a2e097
  | 7, 2, 2 => 0x400c0c1b0386409700040b20c011208e097000400c02070841e09700040940c010381e4970006c20b1030081c1370006cc606060081c137000400c0c012504c09700030040e078784a09700040d8060604c4c097000440c0c010389c097000400c0c07080640970006c0c0c0103864257000400c0c0704e3c097000400c02070e400097000400c0c010e466097000400c02070ca3a097
  | 7, 2, 3 => 0x4018020733c3c09700042440c0103826097000400d21010381e097000400c0c0705432097000401802074803c0970006c200601039727470006cd067060081c1370006c20065b0081c137000400c0207250e80970006c0c0c0103826257000181802072904a097000400c0c0103a3e0f7000400c0c708084c0970006c2006060397819700040d8060704ce8097000400c0c3b09832097
  | 7, 2, 4 => 0x1818020711c4a097000400c0c0704e4c097000400c0c2d8e4ec097000100c0c0103827257000400c020704e48097000400c0c012144c0970006c200c01039781e70004018023b0983c097000400c0205098e8097000400c0c0101414097000400c0c0705832097000400c0c0136426097000400c025104e46097000400c0c012704c097000400ce101038e8097000400c0e3b064e8097
  | 7, 2, 5 => 0x400c3e0103800097000440c0c01038ec097000425206060081c097000400c0c0103a500970001819270704c4a0970801818020701c14098000400c0c01038620970000020060700032096000401802070583c097000400c0207214e80970006c2006060081c8270006c2006060081c81700040040e3b1d03c0970004094060103800097000400c77060081c157000401802070543c097
  | 7, 2, 6 => 0x12818020704c4a497000400c0c011f44c097000400c0207000fa097000400c0c1f038643d7000181802072e84a097000600c0c0b838ec097000181802072e44a097000002002070003c096000400c2d0103800097000400c770104c4c2e700040680c0103864097000400c0200884261f7004ac0c0c0103826097000400c029503800097000400c2d010396409700040b0060600814097
  | 7, 2, 7 => 0x1818020704e5e097000400c02070001245700040060c01038ec097001c82006010380009700040b80c01038140970006c2006060081c947000400c02071f4e8097000400c0c0103a5c097000400c1313064e8097000400c4401038000970006c206c030301c137000400c0c01039be097000116206010382609700018040e1084c4a097000413a020704e5a097000400c0c960081c097
  | 7, 2, 8 => 0x400c5b1c84ce8097000400c0c014cc260970006c2006060081c9c7000400c0c0103827327000400413131d03c0970004018020284c3c09700040180e190643c097000400c0c9884c4c0970006c20060600814267000400c790103864097000340c0c0103864097000400c0c0104c4c097000400c02070c8133070006c200606384040e70006c200606038ec197000400c0c298381e097
  | 7, 2, 9 => 0x400c0c0103a70097002b820060103864097000400c0c070cc32097000400c0c014dc4c0970004018280704c3c097002b820069b0081c137000400c021503800097000400c02078004c09700040180e098643c097000440c0c0104c4c0970006c2006060081c8570004018020704e6a0970006c200c01038ec1e70006c2006010381474700040b0060600a68097000200c0c01074ec097
  | 7, 2, 10 => 0x18040e3b1d04a097000600c170704ce8097000181802070544a097000413c9d0104c4c097000ec0c0c010386409700040b20c0112014097000400d390103864097000400c0207898e8097000400c0c010141e0970006c0c0c01039782570001818023b0984a097000600c0c0b84c4c097000440c020704ce809700040682d0603826097000400c0c010d44c097000400c24060081c767
  | 7, 2, 11 => 0x400c0c073d032097000181802074f44a097000400c0c0703c3209700040060c0104c4c097000400c0c01004265570004278060103800097000400c0c0103a76097000413c060103800097000401802070cc3c097000181802070584a097000400c029d03800097000400c800704e3a097000400c0c012804c097000401802073a83c097000400c0c010a4ec097000400c0c014e866097
  | 7, 2, 12 => 0x40b006060081e0970004006020704ce8097000400c020083800097000400c770103826437000400c0c010046609700040560c15038ec097000400c0207054600970006c2006060081c7d7000400c0c01004141f70006c20060604c4c19700010d80606038260970004162060103814097000400c0c140381e0970018c0c0c0103814097000400c0c0103a7c097000400c791f03826097
  | 7, 2, 13 => 0x400c0ca083826097005000c0c0103826097000427e060103800097000405e0c01038ec0970006c200c0104c4c1e7000400c020703d2a097000400c2d0b83864097000401802073d03c0970004018020703c3c0970006c20060704c32747000000c02070004a096000405e0c1b03826097001a0ce0c0103814097000400c0c014004c097000400cb60103814097000400c0c0103942097
  | 7, 2, 14 => 0x405606168386409700040b20c2404c3209700040b80c010381e097000400c0c0103a8a097000400c240600826267000400c0c012c84c097000400c0ca2038c809700320200601038000970006c20020704ce81e7000400c0c0103a860970004162060103a84097000200c020e84ce8097000405606060a426097000400c0c012bc4c097000400c0c012a84c0970006c20060616c72137
  | 7, 2, 15 => 0x400c0c01038274970006c2006060081e2670006c2006010381e007000180413131d04a09700018180e190644a097000400c240103826747000ec0c2d06038260970006c2206060081c13700040560c1f83826097000400c0c05838ec097000400c0c0103a90097000400c0c0100427257000400c0c010004c097000400cb60103a8e097000100c0c0103864457000400c0c0103a8c097
  | 7, 3, 0 => 0x40560c1504c4c0970006c2006010381e747000400c021484ce80970006e9a06060081c137000400c0207000121f7000400c0c012f04c097000400c0c07080ec0970006c0c0c01038ec2570006c30060605c1c137000400c020704e980970006c2006060081c3570006c200606009ec137000400c2d010c84c097000400c0c0103a96097000400c0c0084c321f70052820060103800097
  | 7, 3, 1 => 0x40562a0704ce8097000400c0c0103aa00970004018020084c3c1f7000400c020703c440970006c2006060081ca07000400c0c1b038ec097000400ca301038000970018c18020704c3c097000400c0c0103a9e097003200cc70104c4c0970001818280704c4a097000400c0e5c864e809700040940c01038644970006c209e4e8081c137000400c0c0704e9c3d700030040e190784a097
  | 7, 3, 2 => 0x400c0c01016aa0970001818020e84ea80970054c20060600aa413700040040e5c9d03c097000400c020b83800097000416c020704c3c09700040b20c011201e09700030040e098784a097000400c0c011384c097000400d440103800097000405e0c0104c4c0970006c2006518094413700040d8060603814097000400c0c0103aa2097000400c0207000c80970006c2003060081c137
  | 7, 3, 3 => 0x4018020704eb2497000400c0c0584c4c097000400c0c010041e1f7000416206010381e097000198e020704eb00970018c0c0c010381e097000400c0c0103aae0970006c1006060083a1370006c20060600950137000400c0207138e8097000400c0c0720832097000400c0c072043209700042780c01039b6097000405e020704ce8097000181802070cc4a097005580c0c0103826097
  | 7, 3, 4 => 0x400c0c1004c4c0970006c0c0c0104c4c2570006c2006060081cb27000400c0b0704ce8097000181802073d04a097001a0ce0c010381e097000400cb6010381e0970001818020703c4a097000401802072083c097000401802072043c097000400c0c0104eb60970006c2006060081caf70006c2006060081caa7000400c0c1f0382643700040940c01038275a70004056060103800097
  | 7, 3, 5 => 0x400c0c015784c0970006c2006168081c327000400c0c0725032097000400c0c1f038ec3d7000400c0c1b04c4c0970006c20060600852137000400c0c0103aba097000400c0e1004ce80970006c0c020704ce8257000400c0c0103a40097000400c0c01039a2097000410c06060081c09700040680c01038ec0970006c2006060081c0070004018020704eb8097000400c0c1f80814097
  | 7, 3, 6 => 0x2440c0c0104c4c097000340c0c01038ec097000400c0219098122e7000400c0c0727032097000400c8f0604c4c097000400c0c011941e097000411a06060084c097000400d5f01038000970016418022404c4a0970006d9006638081c137000400c0c050983209700010060c0103826097000400c0242898e8097000400c0c01039a60970006c202b060a81c137000400c360704ce8097
  | 7, 3, 7 => 0x400c0c015984c097000411a0601038e80970004018020704eca097000400c0c07214320970006c2006060081c4e70006c2006060081d647000400c0c0103ac60970004018e1010383c09700040180e3b0643c0970006c202f060081c137000400c0e05064e8097000400c0c010381f627000400c0c0103a7a097000400c0c0104ec3607000400c7901038ec097040100c0c0100426098
  | 7, 3, 8 => 0x5bedc06060081c137000400c0c0103ada0970019c18020704ed8097040100c0c010381e0980000020060103800096000401802072703c097000400c0c2d8e414097000400c0c0103ad60970001818020084c4a1f70001818020704ed4097000400c02075a4e8097000401802050983c097000400c0c0103ad0097000400c0c0103858097000400c7714038260970006c2006060081d677
  | 7, 3, 9 => 0x400c0c01038c009700040de0c010381e0970801818020713c6409800040680c0104c4c0970006c20060602c1c13700018040e5c9d04a097000401802072143c09700041360c0104c4c097000400c0c010041c16700040040e051d03c09700040d806060381e097000400c0c0103ae0097
  | 8, 0, 0 => 0x20060104c4c7404b800001003030040509825c000008018180e1906412e00081280c0c0103864098000405606060081c0f04c0002006060081c4f098260001003032be0e09864130006401818020704c4a098000400c0c010382609b140002006060081c136d02600008080181802071d81300008018180207028123d8000400c0c708081c1304c0000c0c01039441312826000100319c1802071d81300008018040e09864e8098
  | 8, 0, 1 => 0x400c0c0103aea1304c0000c0c0103826250487e00010060081c130f5d013000a501818020704c4a09800040195f01038261e04c000204a03030040e09826000000d8400c0c01038ece00080181802071d84c098000400c0c015cc1c1304c0000c0c010382674128260001003032e4020704c13000080185a0c070e426098000400c0c1f0081c3204c0002006060081c13b88260001003394180209898130000801818020721426098
  | 8, 0, 2 => 0x40564a060081c1304c002a61003030040e098260001003030040e09d641300000040b006060082609700019460c01038262504c002ee1003030040e098260001003030040ea904c1300008018183e0103826098000400c0c01378262604c0002006060081c0709826000000801818280704c12e00000401802070c83c097003202006060081c8104c000200616830040e1902600010035d818020704c13000000400c0c0704c32097
  | 8, 0, 3 => 0x400c0c01038640922c00036040801818020704e0001003030040e099f413000000400c0c01039d4097000400c0caf8081c0f04c000d01003030040e050260001b08018180207120270000801af40c0704c32098000400c6706008262604c00020063b830040e3b0260000008030040e0987812e00085e40c0c0103826098000400c0c0104ec22604c000200616830040e098260001003009bc0e099d0130000801819780103826098
  | 8, 0, 4 => 0x2006060081c0f04b800205903030040e3b02600010035f418020704c130001581818020704c4a098000400c0c01038277c04c0001010030081c133a026000100303004010727013000085e818020704c3c09800000205c060081c1304b800200c01038261e048f60001003030040e09826f700008018ce020704ce80980006c2006060081c130cc0002006060081c13049f2000080801818020989813000000400c0c0103866097
  | 8, 0, 5 => 0x400c0c010381e091ec001581003030040e09826000000d8400c020704ce8e0008018040e09898e8098000400c0c010141c1304c000200616830040e500260001077818040e099d01300008018185b0103814098000400c770103826091740002006060081c138e8260001003030042a070c8130000006c20060600826267000400c2d060f81c1304c0002006060081c760492600000080181802073d012e00083bc0c0c0104c4c098
  | 8, 0, 6 => 0x6c2006060081c0a04c00000102c830044809825c001b0801818026f03827000086000c0c0103826098000400c020703c267404c0002006060081d7f098260001b085b80c0c010382700004040b2060600826098000413c06060081c3204c00020063b8300413130260006808018180e0986413000083b40c0c0104c4c098000400c0c0103c262604c0002006010381e130002600010035e818020703c13000bf0400c0c0103826098
  | 8, 0, 7 => 0x400d85060081c1304c000218403030040e09826001080d8400c0c0103827000000181802070c84a097000400c0c01038275404c000213c03030040e09826000104f01818020704c130000801818029d038260980060c2006060081c1304c000d010060081c130f026000102c01818020704c13000080181802c103826098000400c0c010041c3204c0000c0caf8081c131282600010031dc040e099d013000080181802c083826098
  | 8, 0, 8 => 0xd067060081c1304b800221003030040e0982600000080196c020704c12e000001818020704c4a097000400c0c010041c1304c000301003030040e3b0260001b040400c0c01038270000801818020989812498000400c0c2d838261904c002de1003030040e09826000000801818020084c3ee00081640c0c0104c4c0980000020b1030081c1304b800006303030040e09825c00100322c18020703c130000d8400c67060081c138
  | 8, 0, 9 => 0x6c2006060081c1313400036100303004ab0704e000100303016020704c130000d841de06060081c138000400c0c01038ec2504c000200c2d8081c130f026001870d8400c0c01038270000d8400d07060081c138001a02006060081c0f04c000b20d03030040e0982600010030081c133a02493000080181802071d83c09800000200601039727404b80020060600b0c0e09826000102c818040e099d013000640400c0c0103864098
  | 8, 0, 10 => 0x6c2006060081c0f09c000218b03030040e0982600018080ac0c0c0704c130000801b140c0103826098000400c0c010382609c4c000001003030040e41025c001003030040e190243f00003030040e0989710098000400c0c01038727604c0003610030301c130c8260001003030040e09be81300008018185b01004260980001af40c01038262504c0002006060081c13a7026000c80801818020704c1300008018180207074ec098
  | 8, 0, 11 => 0x400c0c01038900a04c0003010030300413130260001003030040e09bd4130000816418020712026098006382006060081c1304c00020060600826267602600010031e418020704c130000801818020704c121f8002982006060081c0f04c0003610031dc18020704e0001003030040e09826610000d84018020704c3c098000400ca3060081c3204c0002006060081d8d098260001003030b6020703c130000801818020763026098
  | 8, 0, 12 => 0x400c8f060081c1304c000200606510040e0982600000081b00c0c0704c12e000c0400c020704ce8098000440c0c0103826090fc000100403030040e09826000104f0181802072bc13000080181802098983c098000400c0c0103826096340002006060081c0a0c826000100328c18020704c1300008018480c0103826098000100c67060081c1304c000081003030040e050260018f0801818020704c130000801818020b83864098
  | 8, 0, 13 => 0x400c0c01074262604c000d006060081c131282600010030081c133a07813000570400c0c01038260980006c2006060081c1324c000202b03030040e1902600010250181802071d813000080181802098984a0980006c2006060081c0f04c0002006060081c13b6026000100303004010704c3f0000d840b206060081c138000400c0c0704c339104c000001003030040e4a025c0010c801818020704c130000801818020713826098
  | 8, 0, 14 => 0x200601038147404b800200616830040e3b026001950801818020704c13000081640c0c010388e098000400c0c01038279404c000202b03030040e0982600010030081c1d099d01300008030040e0987b26098000400c0cc90081c1304c0002006060f8040e3b02600010030081c133a094130000801818021c84c4c09800000200606008142604b80020069c830040e09826000000801818e10103812e00000400c0c071d832097
  | 8, 0, 15 => 0x40940606008262604c0000810060081c130f0260001003030040e3b0248b0000801818024284c4c098000400c0c010382609494000200606660040e0982600010030b418170704c130000801818c70104c4c09800010200606038261904c0000c0c2d8081c131282600010030301c4809864130000801819970103826098000002006060081c8504b8032c1003030040e0982600010030081c39099d013000000401802071d83c097
  | 8, 1, 0 => 0x40940601038267404c0002006060081c13660260000808018180207028130000d81818020704c4a098000400c0c0103826e704c0002006010382674cc826000104681818020704c13000080185a020728826098000002006060081c7d04b80000100303026260c825c00100303004012404c13000080ac0c2d06038260980006c301003030040e09c000200c0103826190f026000100319c18020702813000000400c7701038262e7
  | 8, 1, 1 => 0x400c0c4e808262604c001b81003030040e09826000040801818020703c13000000401802098983c097000400c2d06008262604c0002006060081c48078260001b0801818020704c4b000ce8400c0c01038260980000020060704c327404b800200606008540e3b026000100303338020704c13000640400c2d0103826098000400d9b060081c1304c003341003030040e0982600010030307c0209898130000d8400c0c01038261e8
  | 8, 1, 2 => 0x413c06060081c7604c0002006060081c13968260001003031bc0e098641300003030040e09894139f80000020020704ce81e04b8002006168081c133a0260001003030020e1004c130000d8400c0c010387213800000361003030040e0538002006060081c0a1302600010cf01818020704c13000080181802070c8123d80000020060616c721304b8002006060081c0f0c8260001b0801818020707427000080187c020704ce8098
  | 8, 1, 3 => 0x400c020704ce80922c00020063b830040e050260001003030040e09c8c130000801818020703db6098000400c0c1f8081c1304c000200c013781c130f02600010030300401071d813000000400c0c0103c4c097000002006010381e0004b80021a203030040e098260001003030040e270243f000080185a0caf83826098000002206060081c1304b800200c01038261ed082600010030300413130248b00008018180e0986413a08
  | 8, 1, 4 => 0x2003060081c1304b80036102501818020704e00010030301c130ce90130000404018020704c3c098000400c0c0103b461304c000200606008541313026000180201818020704c130000801818020989a0209800000209e4e8081c1304b8000010030081c0f3a025c001b0801818c70103827000000181802071d84a09700020200606038261904c001221003030040e09826000000c01818170704c12e000801818020704c12e98
  | 8, 1, 5 => 0x400c0c01038140924c000d01003030040e190260001003030040e09825fd00008018042a0704ce8098000003610030301c130cb800200645830040e09826008100303004010704c13200081640c0c0103814098000400c0c0704c4c1904c000200606009bc0e078260001003030040e09826c1000000400ca3012882609700041de0606038261904c0002006060f81c13048f60001003030040ed284c13000640400c0c01038ec098
  | 8, 1, 6 => 0x400c0c0703c261904c002a61b0801818020704e000000401818020e84c12e0008018ce0c010381e098000413c0606008262604c00000100303004a809825c001077830040e0987813000d40400c0c01038260980006c2006060081d5209c0003610030307c020704e000c8082780c020704c130000201818020704c4a09800020200606008021304c0034e1003030040e0982600006060081c4809894130000801818020769826098
  | 8, 1, 7 => 0x52820060657c040e04c0002006060080213130260001003030048009898130000801819ab0103826098000413c0601038267404c00020060600b540e0982600010031dc180e098641300008018185b070e426098000202006060081c0f04c0002006060081c760487e000680801818020704c130000d8400c0c4e8081c138000003610060081c130f38002006066a4040e098260001b080185a0c010382700008030040e098983c098
  | 8, 1, 8 => 0x400c0c010381e2604c000000601038267412825c00100303004a20989813000081dc18020704c3c098000400c0c010381e3304c000361003030040e09916000107781818020703c130000801804010704ce8098000002006060081c0004b8002006060082626048ba00010060081c130f6b01300008030040e0784c3c098000400c0c2d8081c3204c000000606008262612825c00100328c1802071d813000000400c24060081c137
  | 8, 1, 9 => 0x202b060a81c1304b8003610030326c020704e001b10801818020704c13000530400c0c0103826098000400c0c0103827b004c00020060603826190492600010036bc18020704c13000000400c2d0103864097000435c06060081c1304c001901003030041313026000102c818180e098641300008018185b0103826098000400dad060081c1304c000001b0801818020703dc0010030300417071d813000000400c0c010a426097
  | 8, 1, 10 => 0x10204a03030040e09c0002006518081ca2098260014a080181802098981300008018180209898e8098000400c77060081c0f04c0002006060081c0a0f026000102c830040e09878130000d8400c0c010a81c138000019006638081c1304b8000c0c013781c13128260001b080181802070c813000080ac0c0c01038ec09800320200601038267404c001581b0801818020704e000180801818020702813000086c80c0c0103826098
  | 8, 1, 11 => 0x400ca306008262604c00020060103826740487e000101a01818020704c130000401818020704c4a098000400c0c01038260986c000200601038267404cc20014a08018040e099d0130000801818020707414098000413606060081c1304c000361003030040e098260001003030040e09d6013000080181802070284a098000400c0c0103827b304c000001003030040e27025c0010030300413130243f000000405e0c0103826097
  | 8, 1, 12 => 0x3bc0c0c01038262504c00036100303004010704e0001b0801818024003827000b786c2006060081c138006d02006060081c1304c0002006060082e1313026000100328c040e099d0130000801818020703c12498000400c0c01038cc1304c000001003030160e09825c001003030040e07bf413000081640c0c010381e0980006c209e03030040e09c0001006060081c1d09826000100303004a80704c13000080181802070e414098
  | 8, 1, 13 => 0x2006060d81c1304b800200606008520e098260001b0801818020728827000810400c0c0103826098000400c0c0704c321e04c000202b0303004131302600010060081c130f0276d0000801818020727c260980006c2006060081c1317400020060105c1c133a0260000008018180e1004c12e000006c0c0c0103826257000400db5060081c1304c0000c0c010382626128260001003030040e098273f0000201818020704c12458
  | 8, 1, 14 => 0x400c0c01038903204c0000010030301c0a0c825c00100303182020704c13000086dc0c0c010382609800040940c01038260924c000204a03030040e05026000063b830040e0989413000080ac0c020704ce8098000400c98060081c1304c00036c80801818020704e0001003030b602072a8130000c04018020704c3c098000002006060090a2604b8000c0c010381e13128260001003030040e09e44130000801818020704c12438
  | 8, 1, 15 => 0x6c2006060081c130fc000200c010383a130f0260001ba50400c0c0103827000080181802070c832098000413c67060081c1304c0002006060081c76048f6000004881818020704c12e000d8400c0c01038267480000020060103864091738002006060f8040e050260001003030040e6784c1300008030040e098784a098000002006478301c1304b8002006060081d1f0982600000082340c0c0103812e00020400c0c0103864098
  | 8, 2, 0 => 0x200606008642604b8002006060a0040e098260001b08019460c010382700008019460c0103948098000400c0c010381e1e04c00020060657c0413130260001003030040e09af81300003030040e0989412498000437006060081c1304c0002006010041c21098260005903030040e0989413000020400c0c0103826098000401802070e4261e04c0000010060081c0a0f025c0010030b4180207028130000c0400c0c010381e098
  | 8, 2, 1 => 0x416206060081c1304c0002006060081c39078260001015818180e098247b000081280c0c0704c3209800000200601038647404b8015c1b0801818020704e0001003030040e050248b000000400c0c1f038263d7000400c0c010383a0f04c00036100303004170704e000100357c040e099d0130000801818020704f72098000002034060081c1304b8002006060081c0f128260002b1d81818020704c1300000041360c0103826097
  | 8, 2, 2 => 0x1a06060081c1304b8002006060081c851302600068080181802071d8130000812818020704c3c098000400ce5060081c1304c00021ba03030040e098260000008018040e099d012e0008018183e0704c320980006c202b03030040e09c0000010030b5000e09825c0010032d818020704c13000640100c0c01038260980006c2006060081cbc04c000001003030041313025c000008018040e0980012e00080318e020704c3c098
  | 8, 2, 3 => 0x400c0c010382609d04000202d060081c130f02600008080181802070c813000086f00c0c0103826098000400c67060081c3204c0002006010382674048f600010060f8040e09878130000801818c7010381e098000400c020704ce9bb04c0002006062741c130c82600000080301c130c87812e00080185a0c0704c32098000400d7a06008262604c000200606008540e050260000008018f2020704c12e0008018180209898123d8
  | 8, 2, 4 => 0x400c0c010041c0a04c0002006060f8040e078260001b08018195f0103827000000ec0c0c0103826097000202006060081c1304c000200606008262604d82001bf0801818020704c13000000400c0c0703c320970001818020704c4bbe04c00021bd03030040e098260001003030b602071d813000082780c0c0103814098000400c0c01038276104c002101003030040e09826000102501818020703c1300003030040e098784a098
  | 8, 2, 5 => 0x400c0c01038262604c0002006060081c13198260006808018180209898130000801818020703cfa098000400c0c01039d41304c0030e1003030040e09826000100370418020704c1300008018189d010381e09800000200c010381e1e04b80020060600b800e0982600010030b418020703c13000000181802070284a0970004018020704c3c0922c000001b080181802070c9c001003030040e2604c13000080181802070c84c098
  | 8, 2, 6 => 0x10202f060081c1304c0002006060081c13049560001b0801af40c0103827000083b40c0c0103826098000413c0606038261904c000361003030040e098f60001003030040e09eb013000087080c0c0103826098000400c0c010381e0922c00020063b830040e190260006808018040e099d013000080ac0c0c2d83826098000202006060081c3504c001901003030040e050260001b080181802071d8130000006c2006060081c137
  | 8, 2, 7 => 0x400c0c010a81c0f04c00020062d8081c133a0260001003030040e190249300000018180e098644a097000413c0c01038261e04c0002006010382674e2026000102c8181802070c8130000801818010704c32098001280c0c01038262504c003861003030040e098260001003030040e050243f000000100c0c0103826457000400c0c2d808262604c000101001830040e0982600006060081c1312dc41300008018ee0c0103826098
  | 8, 2, 8 => 0x400dc6060081c1304c0002006060082e0e0502600000060081c130f09412e00030b418020704c4a098000002006060081cba04b800001003030040e5c825c00102c81818020704c13000080181802780382609800040180200838261e04c000200c012001c130f02600010030301ca20986413000030307c020704c4a098000400c020704ce9b004c0038a1003030040e09826000100328c1802070281300008018180e09864122e8
  | 8, 2, 9 => 0x102006060d81c1304c0019010060081c130f026000101596418020704c1300008018180e09865c6098000400c0c01038260992c0003610030081c133a02600010060081ca20987813000084f00c0c010381e098000413c06060081c0f04c00020060600a740e078260001b080181802098981300008030040e09878122e800000200601038421304b800001025030040e09925c000606274040e0989413000640400c0c0704c32098
  | 8, 2, 10 => 0x400c0c01038ec1904c0002006e4830040e098260001003030040e078245d0000001818020703c4a097000102006060081c7604c000200606720040e0982600010030301c130c8243f00008018180207120ec098000400c0c0103b8e1304c000200606008020e078260014a08018180e0986413000080181802400381e098000400c0c0704c327404c0002006060081c1304d6a0001b340400c0c0103827000080ac0c0c0103814098
  | 8, 2, 11 => 0x400c0c010381e0004c0002006060081c320f0260001b08018185b0103827000000400c0c010399e097000400ceb060081c1304c002941077818180207026000104f12818020704c130000801818020704c13b68003202006060081c0f04c000200c01038261e0487e0010208018180209898130000c0400c0c010386409800528200c01038261e04c0002006518301c130c8260001003030040e5103c1300008030040e099d03c098
  | 8, 2, 12 => 0x5282006060081c0f04c000200606008262672026000100328c18020084c13000000400c02071d8e8097000400c0c010381e7404c0002006060081c1d19026000000801818020705412e000801818c10104c4c0980072c2006060081c1304c0002006060081c321282600010031dc1802072c8130000828c18020704c3c098000400c0ce50081c1304c000001b080181802072f1c0010030300401098243f000000400c0c011d84c097
  | 8, 2, 13 => 0x10030081c0004b0000c0c010041c13128260001015830040e0987813000081700c0c0103826098000400c0c0103b9c1304c0002006060081dcd09826000100328c18020703c13000020400c0c0104c4c098000400c0c01120262604c0013c06060081c13128260001003030040e078243f000080181802070e46409800040560606038261904c000001003030040e0b025c0010e601818020704c130000803004170704c3c098
  | 8, 2, 14 => 0x2006060082e0e0782600006060081c13128245d000020400c020704ce8098000400c0c01039281304c00020060600826266002600010030081c48099d013000080185a770103826098000400c0ca20081c0f04c0039e1003030040e098260001003030040e07990130000801818020989832098
  | 9, 0, 0 => 0x8018180207288260980801818020704c122e80001818020704c4a09708018180200838260980801818024003826098082780c0c01038260980801818021503826098000400c0c010381e0970801818020704c1245808018189d01038260980004018020704c3c097080185a0c010382609808018183e0103826098000400c0c0704c32097081280c0c01038260980801818c70103826098
  | 9, 0, 1 => 0x400c0c01038ec0970d8400c0c010382609808018185b0103826098340400c0c01038260980801af40c01038260980801818020704c123d8000400c0c0103826097000400c0c010386409708018195f0103826098080ac0c0c01038260980801818020b8382609808019460c01038260980801818020704c121f8a50400c0c01038260980801818020704ce8098640400c0c0103826098
  | 9, 0, 2 => 0xc0400c0c01038260980801818020704c12498081640c0c010382609808018ee0c01038260980801818020703c260980006c2006060081c1370801818020704c4c098083bc0c0c0103826098040400c0c010382609808018ce0c01038260980801818026f03826098000400c020704ce8097000400c0c0104c4c0970801818020704c32098020400c0c01038260980801818020712026098
  | 9, 0, 3 => 0x80181802070e426098000400c0c010381409708018180207074260980801818020704c4a0980801818020704c3c098
  | 10, 0, 0 => 0x400c0c0103826097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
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
  | 0, 0 => 0xfffffffc0f001f00000000000000007f8000000001fffffffe00003ffc03f003c007ce0e0f87ce31f3ffffffffffffff80000000000000000000000000038383e1f0000000000001f803f01fe01ff01f83fbfffffff03c007ce0e0f87ce31f20000000701c0000e0e00000c600
  | 0, 1 => 0xffffffff80e71c8707399c86372fe0007e007800f9c1c1f0f9c63e7f00000003c007c000000000000000000007fff0007fff80007ff0000000003f007e03ff83fff3f07f7000070000000e00001c0e000387fffffff00000000000000000001ffe01f87fffffff0707c3e718f9
  | 0, 2 => 0x3f007e000000000000007fffffffc0700003838000031803fffffff00000700000e070001c207ffe0781e0fc1f07003c1f1806e38f0e3380e71c8707399c8637280000001f873f003838000031803ffc03f0fffffff0000000000001ffe00007ffffff8000000000000
  | 0, 3 => 0xfc000fc000000000000000000007ff807ffffffffe00000001ffffff00000003c007c000000000000000000007e1cfc00e0e00000c60000000003fffffffffffffffffff80000001c0700003838000031803fffffff03fe07f00ff007f03e03ffe00007ffffffff807fc07e0fe
  | 0, 4 => 0xfffffffc0f181fc038c01fc0c8081fff81ff87ff063e3e0f0639c18003ffff0000000ffffffffffffffffffff80000000000000000000000ffffffff80000003fffc007ffffffffe3f8ffffc7c7ffffce7fc000000003c0000e0e00000e30000000000000000070007c00700f8
  | 0, 5 => 0xff000000000000000000000000000000000000000000000000000000000fffff80ffffff80ffffdf8001f800000000000000000000000ff003f007e03fffffffff07f000000000000001fe01ff0000003f0003f003c007ce0e0f87ce31f200000007e00fc07f807fc07e0fe
  | 0, 6 => 0xff003ffffffc00000003ffff80000001f803f0000000000000038e00380e039c720000e070001c2001fe0000000007ffffffff00f8fc000fc000001c0000381c0007080000001c070000383800003180000000001fc7fffe3e3ffffe73fe000000000000000000000000000
  | 0, 7 => 0xfc000fc00f001f3ff83fff38c7cfffffffff803f01fe01ff01f83f80000000000000000000000000000000000701c0000e0e00000c60000000003f007e0000000000000000000001c073800383800003180000000000000000e000f800e01f1f8001f87000e380e0073380c0e5
  | 0, 8 => 0xe00f0e0000001c0707399c80070fffffffe00000000000000000003ffc00000000000000000000000000000007e1cfc07f8e7fc07e6fe00000000000000000000000000000000001f87c0003e3e000039c03ffffffffc0007fff00007ffc00200000007000e007e007f007c0fc
  | 0, 9 => 0x38383e1f3807c7fc787f9c0738e43839cce431b97f0003f0e0380001c1c000018c01f8001f801e003e000000000000003f0003ff0ffe0f8383e1f073837ffffffe0000001fffffffe00000003fc00000000000000000000000000000000000070707c3e00000
  | 0, 10 => 0xffffffff8ff81fc73fc01fc6f8080000001c0700003838000031803f0003f0000000000000000000000000000701c0000e0e00000c60000000003f007e007003980060727ff807fe07fc0fffe01ff0007c0400003ff000000000000000ffffe00000007e1cfc00e0e00000c600
  | 0, 11 => 0x7ffc0003fffc007f80000001c0700003838000031803f0003f0fc3ff831f1f07831ce0c001fe0000000007fffffff80000fc000fc3ff07ff3ff83fff3fc7f81fff81e007c007c03ff007c1fe3f03fff003c007cffffffffe31f3f8001f801e003e70707c3e718f9
  | 0, 12 => 0x7e00000007800f9c1c1f0f800003f0003f00000070e000f870e01f200000007000e000e0073000c0e4fff00003ffffffc0000000000007e07f81e07800f83e3e0f0639c180fffc0f03c007ce0e0f87ce31f3ffe01c0000003800007038000e1
  | 0, 13 => 0xff0000000000707399c800007e0007e000000e00001c0e000387ffc00000000000ffffffffffffe00000007e00fc07f807fc07e0fe000000000ff81fc03fc01fc0f80fffffffe07fc0fe01fe00fe07c040000000fc39f801c1c000018c01ffffe007ffffffffffffff80000
  | 0, 14 => 0xfffffffffff8003fffc0003ff800e3878e63f8c71bc7c6331bce46b803ff8000000700000e070001c3fffffff8000fff80007fff800ff000ff03c0000003fffffffffffffff80001ffffffe3838000031803f0003f003c007c0000e070001c3ffe01ff8000fffffff8000000ff
  | 0, 15 => 0xe0000e03f007fc0000381c00070f1c7ff19c0738e43839cce431b9400000001fc638de3e3198de7235f8001f800000000000000000000fff00fffffffffc0000000000007ffffffe07fc0fe000000fe07c040000000fffe000ffff0000ffe01f8001c001e003e70707c3e000e1
  | 1, 0 => 0xe38f0e3380e71c8707399c86372ffffffffc0738e43839cce431b978ffff8ffc3fff31f1fe7f31cfce00000000000000000000000000000000003fff8e37fffc6637ff8d0e0000e00780019c1c03019c60638e00000e039c721c1c000018c0000000007e000007f8000007e000
  | 1, 1 => 0x3f007e03fffffe03f07f7000070000000e00001c0e0003878e3c38ce039c721c1ce67218dca001fe00701c0000e0e00000c600ffffffffffff1cbffff99cbfff2fff80001c070000383800003180000000001fc6380e3e31980e7235ffe01f87ffffff80000000718f9
  | 1, 2 => 0xff0000000003ffffffffff8000000001c7f0001f9f80001f7803fffffff0001c720000e672001cbc71ffc6701ce390e0e73390c6e50000000380e70007073980063727ff8000000000000000000000003ffc0000fffffff0000000000001c71ffc6701ce390e0e73390c6e5
  | 1, 3 => 0xfc000fc000000038003e003807c0007f801fffc001ffffffffffc0000000000000000ffff000000001c71e1c6000003800007038000e1000ff0000000003fffffffc00007fc787f9c0738fc3839fcfc31bf7fffffff03fe07f000000000000000000007fff0007ffffc3e7ff00
  | 1, 4 => 0x3fff03ff0ffe0c7c7c1e0c73837fffffffffffffe3839cce431b97800038000000700000e070001c3c0001c0701c0380e0e70380c6e1fc000fc3fff81f3ffffe1f3fffc800000000780001c1c00001c6003fffffffe039c721c1ce67218dca0000000701ce000e0e73000c6e4
  | 1, 5 => 0xf000380e0000707399c8630000000001fffffffffffffffffffc7003c7003c000ce3e3198de303000000007fffffffffffffffffff00000003f007e03fc03fe03f07f70000701c0038e03801cce0303940000000e038000ffff000018c01f8001f801e003e70707c3e718f9
  | 1, 6 => 0x1c70f1cc0f180378f8c66379c8d00000001fffff01fffe0001ffc000000000fffff80ffff0780ffe0c07ffe07fe1ffc18f8f83c18e7060000000380e71c8707399c86372f1c78719c07000038380000318000000000fffe000ffff0000ffe01ffe01fffffffff800000007ffff
  | 1, 7 => 0x3fff03ff0ffe0c7c7c1e0c7383000000000003ffe0001fffe003fc000000003c0000e0e0f87ce31f00000000701ce390e0e73390c6e503fff03ff0ffe0c7c7c1e0c7383000000003f8c001c7c60001ce403fffffffe039fff1c1cffff18dfff8001f801e000070707c00718f8
  | 1, 8 => 0x3fff800000000000000071c7ff180000000000000000000071c3c731fc6000e3e30000e720038e00000fe31c6f1f1800073900ffff0ff380e71c8707399c86372fffff81ff87ff063e3e0f0639c180fffc0ffc3ff83ff1fff83fcffc00000007e00fc00f8003c00e006
  | 1, 9 => 0xe38f0e3380e71c8707399c863728e3800e63f8c71bc7c6331bce46b8e3c38cfc39ff21f1ce7f21cdce07ffe07801f001800f8001807000000000000000000000000000007000070000000e00001c0e0003840fffc0ffc3ff831f1f07831ce0dffe00007ffffffffff80007ff00
  | 1, 10 => 0xff8f0ff380e71c8707399c86372fffffffe0003ffe0001fffe003fc0000000ffffffffffffffffffffc71e1c6701cfff8e0e7fff8c6ffe3fffe3f80e71c8707399c8637280000001c0700003838000031803f0003f0000007c0000f87c001f3ffe00007ffffff8000000000000
  | 1, 11 => 0xffffffff80e71c8707399c86372ffc787f9c7f38fdf9f9fcfdf7bf4003fff00000000ffffffffe31f207ffe07ffffffffffffffffffff000ff0000000000707399c8000001f8001ff87ff060000000039c1bffc03ff03c007ce0e0f87ce31f20001e398fe31c6f1f18cc6f391a
  | 1, 12 => 0x3f0ffe0c7c7c1e0c73837ffffffe0003ffe0001fffe003fc0fffc0ffffff83ffff0783ffe0c00000007e1f0000f8f80000e700000000000ff800003fc00000f80000000000780019c1c03019c60638e3c38cfc39ff21c1ce67218dcbc71ffc7f01ce390f8ff3f98e7e7
  | 1, 13 => 0xe38ffe3380e71cbfffffffc6372ffff8719c0738e43839cce431b940fffc0ffc3ff83ffffffff1ce0c001fe0000000000f8f83c18000000000003fff8003fffffe03ff807fff8719c0738e43839cce431b97fe3c3fc00000000000000000001fffffff81e000670700c0671818
  | 1, 14 => 0x70f00c7f18e378f8c66379c8d0000000007800f9c1c1f0f9c63e400000000000000fffffffffffffc71e1c6701ce390e0e73390c6e5e38ffe3380e71c87c7f9fcc6372fe00000007800f9c1c1f0f9c600071c3c7303c000ce0e0180ce3031ffffffffe000007f8000007e000
  | 1, 15 => 0x3fff03ff0ffe0c7c7c1e0c73830007f80000000000000000000003ffc0000e039c720000000000001c0001c0701ce390e0e73390c6e500000003ffffe3ffffc7e3fff8f7ff807fe07fc0fe0000000007c07800038000000700000e070001c3fffe1fff01cfff8e0e73390c6ff
  | 2, 0 => 0x3fffffffc00007e0007e007800f9c1c00001c60000000000e0380001c1c000018c0000000007ffffc1ffff83c1fff06000ff03c0000003fffffffc73837ffff81fffffffe3e3e0f0639c180fc0000fc3ff830000000000001ffffffffe1fff98f8ff3f98e7e7
  | 2, 1 => 0xfff00fc3ffffffc00000000000071c7ff19c0738e43839fffe31b978e3c38c0000000000000000000007ffe07fe1ffc18f8f83c18e706e0000e0000001c0000381c00070f000070000000e1c1c1f0f9c03e7f0003f003c007ce0e0f87ce31f2001fe007fffffffffffffffffff
  | 2, 2 => 0xfff00fc380e71c8000381c0007081c78019c07380438380c0431813fffc38ce039fff1c1ce67218dca00000007e00fc07ffffffffe0fefc0fffc000001c0707399c8007080000001f87ff07fe3fff07f9ffbfffffffe039c7f1c1ce67f18dca00000007fffffffffffffffffff
  | 2, 3 => 0xfffffffc0f00003838000038c007ffffffe07fc0fe003e000607c07fffffff000007f0000007f00002001fe0000000007ffffffffffff1c70f1cc7f18e378f8c66379c8d00000001c0738e43839cce431b940000000fffe0001c1c000018c01ffe0000701ce390e0e00000c600
  | 2, 4 => 0x3f007e03fffffe03ffff7ffffffe07800f801c000f806007ffc03f000000000000000000001fffffff800003f80007fff800ff03fff03c0007e0c00001e0c00030007f8000000001fffffffe000000000000fc38000ff1c0000fcc01fffe1fff01ce390e0e73390c6e5
  | 2, 5 => 0xffffc0000003ffffffffffff8e0000e03f8c019c7c63019ce463ffc03ff0001fff00000000001ffffffffffe1cff90e0e73390c6e5fff00fc3ffffffc0000000000007e0007e1c7f00f9f9f9f0f9f7be40000000e0380001c1c000018c01c0001c0000003800007038000e1
  | 2, 6 => 0xe3ff0e33f0fffcc707399c8637280000001fffc001fffe0001ffc03ffc03fffffffff00000000fffffc0001c0000003800007038000e1fff00fc00f001f38383e1f38c7c8007f800000000000000000000000000000fc3ff80ff1fff80fcffdfffffff80000000000000000000
  | 2, 7 => 0xff00380e0003fffffffc63000e3878e63f8c71bc7c6331bce46b8e3ffffe039c721c1ce67218dcbffffffff01ce397fffffff8c6e5e38f0e33f0fffcc7c7f9fcc73f3ffffffffc7f38fdf9f9fcfdf7bf40000000fffe000fffff800ffff1f8001c0000003800007038000e1
  | 2, 8 => 0x380e700070700000630071ffff1fc073fe63839cfe631b9ffffffff1fc6000e3e30000e7201ffffffffe1cff97f8e7ff97e6ff000ff00380e0000707399c8630000000001c07000038380000318000000000fc01f80fffffffffffffffe01fffffffff8000000001f01
  | 2, 9 => 0xfffffe3380e71c8707399c863728000000007fc0fe01fe00fe07c040000000fffffff0000000000001fffffff800003e00007c3e000f9fc000fc380e01c0707381c06370ffff8719ffffffe3839cce431b97f0003f00000000000000000000038e00380fe31c6f0700c0671818
  | 2, 10 => 0xe3fffe3f80ff1cc707f99cc63f2fff8001fffffffe0000000039c1b8e0038000000700000e070001c2001fe0780000000f8f83c18e706fc000fc3fffffffffffffffffff8000000007800f9c1c1f0f9c63e40fffc0ffffff8fffff1f8fffe3c38000380fe01c671f00cc67381a
  | 2, 11 => 0xe38f0e33f0e7fcbfc73ffcbf37f80000001f87c0003e3e000039c03fe3c3fce039c721c1ce67218dcbffe01fffffffff8000000000000000ff03ff0ffe0c7c7c1e0c73830007f800000000000000000000000000000fffffff00000000ffffe001ffff800000000007fff800ff
  | 2, 12 => 0xe380000380e71c8707399c86372f1c78719f87f8e43e3fcce439f97ffc03fffffffff000000001fe0e001e000701ce390e0e73390c6e5e0000e0000001c0000381c00070ffff871800000000000000000003ffffffffc3ff831f1f07831ce0c07ffe0780000000000000000000
  | 2, 13 => 0xfff00003fffffffffffffffffff80000001ffffffe00000000000038ffc38ffc3fff31c1ce6721cfce00001ff8000000000000007ffff0000f0007f180038f8c66379c800007f8000000001fffffffff83fb8e3c38ce039ff21c1cfff218dffc71fffff01ce390e0e7fff8c6ff
  | 2, 14 => 0xffff0ff3ffffffff3f3f9fbef7efe0007e1ffffff9fffffff9ffffff00000003c007ce0e00000e3001ffe00007ffffff8000000000000ff8f0e338fe71f8707399c86372fe0007e1ff800f9ffc1f0f9fe3e400003f00000000e0e0f87ce31f3ff1fffe701ce390e0e73390c6e5
  | 2, 15 => 0xfffffffc00000038003e003807c7ff80001ffffffffffe000000003f000000fffe07cffff0000ffe000001e39800000071f18cc6f391afffff000000000000000000000071c78719ffff8e5ffffcce5fff97f03fff0fffe07cffffffffffff3f8001f87e00fc07f807fc07e0fe
  | 3, 0 => 0xe38f0e33ffffffffffffffffffff1c78719c0738e5f9f9fcfc31b97f0003f003c007cfffff87ce31f3c71ffc67fffe397ffffffffffe5fffff003ffffffc00000000000071c78719c0738e5f839fce5f1bf7f03fff003c007ce0e0f87ce31f2001fe007e000007ffffffffe000
  | 3, 1 => 0xfff00fc3fffffffffffe1f3fffcfff80001fffffffffffff01ffffbf0003f00000000e0e0f87c00000000000001e000070707c00718f8000ff003fff8003fffffffc00007fc787f9ffff8fdfffffcfdffff7f03fff000000000000000000000001fe0000000007fffffff80000
  | 3, 2 => 0xfffffffffff80000000000000007fffffffffffffffe01ff01f83fbffffffffffffffffff0000ffe0038e1e3981e3006807180068190000000003f007e0000000003f07f7fc787f9fff3ffdfff9fffdffbfff0003f003c007c00e0007c03003f81fff800000007fffffff80000
  | 3, 3 => 0xffffc00000000000000000000007f801f803f01fffffffe00003ffffff0fffffffffffffffe31f3f8001f87fe0ffe70707c3e718f9000ff003fff8003fffc0003ff807fffff19ffffffffffffffe31b97ffc00000001fff0000000000001fffffff80000007fff800000000
  | 3, 4 => 0xffff0e33ffffffffc73ffcbf37f800000000780001c1c1f0f9c600380003800000070e0e0f87c001c2001fe000000000007f803f80000fffffffc00000038383e1f000007e07ffe1ff83ff9fffffffffe3fc0000000fffe00000000000ffe01fffffff80000000000000000000
  | 3, 5 => 0xfff00003fff8003fffc0003ff807ffffffe07800f9ffffffffc63e7f0003f0fffe000ffff0000ffe01f8001f801e003e00000000718f9ffffffffff07ff3ff83fff3fc7ffffffffe0000001fe01ff00000000000000ffc1f80ffe0ff80ff1fdfffe1c67fffffffffff3397ffe5
  | 3, 6 => 0xff003ffffe03ffffffffffff7ff807fe00000000000000000003ffffffffffe07cfffff87cffff3ffffe007fffffffffffffffff001c7001cc7f18e34000000039c8d71c7ff19f873fe5fffffffff9bffffc0000fffffffe0e00000e3001f8001f8000003e00007c3e000f9
  | 3, 7 => 0xffffffffffffffffffffffc0000000000000000001fffe0001ffc03fe3fffce3f9c7efffffffffbdfa001fe0001e00007ffffffff1800000ff00000000000003fffc00007ffffffff803f01fffffffff83f801c3c031c063810303018104205f81fe0001e003e7fffffff80000
  | 3, 8 => 0xfc000e000f001f0000381c00070fe0007e1fffc0f9c1c1f0f9c63e7ffc0000fffffffe0e0f87c0000000000000000fc000007fc0000fefff00fc3fffffffff83fff3fc7ffffff8000000001fffffffe00003ffffffffffff80ffffff80ffffdffffffffe00fc00000000000000
  | 3, 9 => 0xfffffffffffffff8383e1f38c7cf000070000000e1c001f0e1c03e7f0003f003c0000e0e00000e3001fffffffffff0007ffffffffff00fffff003ffffffffffffffff07f71c78719c0738e5fe39ffe431b978e3c38cffffff2fffffff2ffffe001fe007e00fc07f807fc07e0fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffedfb5bf34b4b75b35aef4927fc809225297fffffffe00003ffe67f0b7ed6fce4e4f87ceb5f3ffffffffffffffededeff7eb5de92499901244a52fb7b7ebfc00001249112bf903f29fe01ff01f83fbfffffffb7ed6fcf6f6fd7cffffe9248895793e0105f5f10085ff21
  | 0, 1 => 0xffffffffc9f79cafafbddeafffbfe008fe04f909f9c9c9f0f9d6be7f9220006fdadff49494aa74009092488957fff0107fff90087ff21b4933b57f607f73ff93fff3f07f7000870040908e04849c0e052b87fffffff92252009292954896b2dfff33f87fffffff6f6fd7ff5af9
  | 0, 2 => 0x24900003f207e5124012a0100247fffffffe4fa4417d7d6ab17fedffffffffb26d670b6b6f578bffee95b549293e4d91f27213c9f5a27e38f0e3381e71c8f0f399c8e772b6db337ffdfbf69ff7dff21fffffffe67f0fffffffc9c9daefc21b1fff10007ffffffa4a4a553a0048
  | 0, 3 => 0xfc011fc0080000202024122084836d8037f6ddad6800000001ffffff00000027c84fc4040482440090cb2c4cefe7cfda7f9e7fc87eeff00000001b76b7fdb5b5aadda534a4922255c4f8040797c402077c876db776a037e06b00ff007f03e03fff544afffffffffa4ffd3fe0fe
  | 0, 4 => 0x92499900040812c010401bc000001ff701fb06f60636360f0629418001dfff0000000b6b6b558bff6ffffffffed9bda5ededeff7cb59649233b57fff808125265521004b5b6dddaa1b07fbe8283bfde80379249112ab7ec020f6f62010ffe42492444ada40b4a7b007e807e0fe
  | 0, 5 => 0x924ff901244a52f6f6f7fbc0000249222552448001252400012d401b6d99bffffffb4ffffff90ffffff8023f811240105252582c55ab1b6dffb57f64ff7ffffffffff07f000110009001201fe01ff0000003f24cff5b7c96fcf6e4fd7cff5fedb6ccdfff52fca7fc97fc07f5fe
  | 0, 6 => 0x924ff90093212d24a4a5521a5349249112bf903f29b601bf01a837b8e24380e079c722c2ce272295c36c9ff6836c96effffffffff40f8fc011fc089211c29293c1e2ad78a0820211c0f0040787840207388400000000d82ddf41414aa740090924889559360105b5b10085ff21
  | 0, 7 => 0xfc033fc1bf237f3ff93fff3ad7cfffffffffd4bf29ff25ff91fd7f892488959001200920095009412c92488957dbf0107fff90085ff21b6d88003f64ff7d25252a9d002436da2255e4fbc617d7cc4217fd8490000902480494e400f800e81f1f9267faf924f385f527bbc5faf7
  | 0, 8 => 0xe20f0e0181631c8f0f399c8a570ffffffff64da4416d6d6ab17fedfffe200092252000000000000000db6ccdfff7efda7fdf7fc87ffff6db666fe48948024a4a54025acb24922255f4fc0417f7e40217fc864926640fc8004bff00206ffc040492444afa40f4a7f007f807e0fe
  | 0, 9 => 0xb4011b4096013739393e1f3a07c7fc78ff9c4f38e57979ecf577bd7f4147f8e278020bcbcb058bbd63f8023f813e427e60606c36610d891b1193e44949239393e1f052837fffffffb66f697ffffffff2d65a493fe40000000092929548000012002320008002472727c3e00000
  | 0, 10 => 0xdb6dddabcdf81aefbfc81feff90edb66255f6fd2d7fffed56f7fc87f24cff59201200928095489612cdb6ccdff93e9105f5f5a885ffb724922257f207e53fc03fe03f07f2491125494d9241fe01ff0007c0649221bf491294b49494aa7bff6ecb280847e7cfda3e9e35483ce69
  | 0, 11 => 0x492444aa489377e4a492a9e5aa46db66255e4f90c57d7cc4657fc87f0047f04a12903898992cb821216dbff6aec89da5ffffffffca096fc933fd7ff27ff3ff93fff3fd7f93b66134496c92fc837f007d17e3f93fff06fdadffffffffffeb5f3fc933f837ed6fff6f6fd7ff5af9
  | 0, 12 => 0x92488001244a52d25252a9c00007e008c804f909f9c9c9f0f880123f0047f026c84f4e4a4f878eb5f2492444af800f085f007b805e0f6fffaa257fffffff6d277e9f506f7e03301e4f909f8a4a49a48a95380ffb80fb5ed6fc76766d347dedffff31c05936b381212703814ae1
  | 0, 13 => 0x924ff901244a52ffffffffc00007e008fe04d909e9c949f0f1d6be7ffe2000922520024242010294436db544afec9fefffa4ffd3fe0fe24922256456c9ae49b654de554bc924cc8002b40d600da00fe02805b6d112afefdfb4ffbe6a90ffed3fffff207ffffffffffffffa0048
  | 0, 14 => 0xfffffffffffc883fffed563ffdb8e3878e63f0c71b8786331b8c46bc93ffc02048470b6b6f578295c36db776a8000fef80006ff7800de0006603c0000000d8d89440f793fffe6255ffffffffffed56fffda7f0047f027c84fce4e4f87ceb5f2492884aa489b4a7fff9008000de
  | 0, 15 => 0xe4910e03f327fd1b493abc1a574fbefffbbe0f3ce57d7deef57bbdc00000000d8218d4141088540011fa4abfd4912000494948244b590fff886ffffffffd25252a9f5aef6db4ced404d80d6000000de07c05b6d99bfffff220ffffb510fff6ff8023e013e427e72727c3e34ae9
  | 1, 0 => 0xefbf6effc9f79cafafbddcafffbfffffffff6ffef7ffffffff7ffdf8fffb8ff87ff733f3fe7f33dfcf249332024894a5e4e4ed7780000492444abfff86b7fffca257ff948e0008e00f0011981803019840638e30108e079c723c3c623239cc200000007e400007f8010007e020
  | 1, 1 => 0x24966257f64fe53fffffe43f07f7924c700d2b5af6dadbd5ee52b87cf3e38ce97bd7b7d7deef739dcba69ffa4703c0105f5f5aac1ce21ffffffffffff9cbffffddebfffbfffe4211e4fa440787840207388430c18331f86384c3c31980c6234db600d85b76b5a0000000075af9
  | 1, 2 => 0x924ffda9244a52ffffffffeff90a4922255eff8041fdfc4021ffc86db6eed50001e520000d76a001ade79ffe6703ce395f5f7bbd1cee56db666ffc9f78c2fafbdc42fffbfffe6255244a401252400012d403fff312afffffffdbdb4aa7d6a91f7dfff7793ee395f5f7bbd5ffe5
  | 1, 3 => 0xfc011fc09a012539203e123a87c6db7fed5fffd2d7ffffffffffc8400110004912000ffff201000001c71e1c65034a381a1a72381cee5db6ffdab6cda52ffffffffe5a807bc78fb9c0f39fc7879fcfc73bf76db776a037e06b00db006f02a01b24abb57fff0347ffffc3e7ff21
  | 1, 4 => 0x36cc02920da40c246c0a0c02807fffffffffffffffffffffffffff820c384a0494703424e470395cbc20a1c4703c2381e1e70381cee1fd255febfff93f3ffffe1f3fffca40002404f90041c9c84021d6887df7efdde079e723c3cf77a39deec30c0c6703ce181e1e73081cee5
  | 1, 5 => 0xc30f0c2381e2188f0f399c8e710a4922255fffdbfffffed56fffda47103c700f8218dc3c3198dc2030492444afeedfffffb6ffdbfeaff00000001b203651b401aa01a03470418709c0938e07849cce072b95249112afb7e020ffff2010bfe43fa4abfd5bf627e7b7b7c3e7fff9
  | 1, 6 => 0x1860f1cc0c180260b0c4436188936da2255fffff69fffed521ffda526d992fffffb20ffff2790ffe4e97fdc97ed1bd81cdcd83c1cb5064104042381e31c8f0f188c8e730f1c78719c0f2040787948a073a976db312afffe96bffff6ab7ffe429240095137625a0000000035f69
  | 1, 7 => 0x27fee27f60dec0e6c6e5e0e52cb000000000001bbe0000954e00123f0047f027c84fce4e4f87ceb5f20000000302c6391616311914a6193fee03f64ded2d6d6d3e9c5283041020443f0c001878600018c403df7efdde079fff3c3cffff39dfff8023f813e425a72727c2c75af9
  | 1, 8 => 0x49200003fff808125240001000079e7ff99004200125252a902121071c3c731f86200c3c31108c622438e18110fc31c6e1e18442e3108ffff9ff3c9f79caf2f3d9eaef7affff701fb46f60636360f06294189ffb89ffcb7f97ff1bff83fcbfc0124402ec00d800d8003c00a006
  | 1, 9 => 0xe79f2e77c1e79caf8f3ddcaf77b861800663f0c71a8282110b8c46b8e7cb8df879f723f3ce7f23ddce06d9805001b001800d80018050040000400812008090908040a510f800870042908f0c8c9d0e852b850ffb90ff87fb233f3f27933de4ffff98957ffffffffffb55bfff69
  | 1, 10 => 0xffaf5ffbc9f71cafafbd9eafffa92499daa0002d2800012a900037a49220006ddadff6d6d6ab7694d3c71e1c6703ceff9e1e777b9ceede3ffee3fc1f79c8f8fb9dc8f7f3b0c30319c0f20407879482073a97d0047d020484fc2424f87c295f3fffdcdffffffffededefd3eb5de
  | 1, 11 => 0xfbefdfbb89f71c8f2fb99e8eff2ffc78ff9cff39fdf9f9fcfdf7bf4001dff00000000b6b6b558ab56207fdc07fefffffbfbfb7dbbef6f924ff901004210afafbdde8000000d8001f204a400000000002941bf6c47ffb7ed6fce4e4f87cffffe0000e3986c10c6e1e18cc6e311a
  | 1, 12 => 0x1204a40c24240a0c00004924cc800001bbe000095de001212ffb92fffffb23ffff2793ffe4e02488056c1b0000d8d80000a500492444a80df808003fc00400f80800000000b0011880801008800239e7c38cfcf9ff67d3ceef279ddbc71edc7f03ce391f1f73b91efe7
  | 1, 13 => 0xf3cfff33a5ef5effffffffce772ffffe75de4fbce57d7dcce57ff964fffe4fd937b4bffffffff14a0c049dc0024094818d8d83c180000492664abfffa483fffffe43ff90ffffc719e4fbce47879cce473b97fe3c7fc82210009090944892929fffffffcbd294669694ea66b59e
  | 1, 14 => 0x70e00c7618e350d0c2615108548008c804b909f9c9c9f0f8d29a4000000000000002424201029443d75e9d7793ee395f5f73395ffe5e3cfee33a1ef5ccfcff9fcce772fe008ec04f909f9c9c9f0f9d69a471c3c73178428cc2c2190cc6235fffffffff529007fc95aa47f5b6
  | 1, 15 => 0x1b6603e40948004848140052836db7fed5244800125252a912d403ffe2000f27de720808422200081c0021c0302c6391616713914ae100000001364a63d25242a1d00042490025404d80400000000007c0790043902048470a424f070a95e3cf3e1cef03cf7b1e1e73391ceff
  | 2, 0 => 0x1244a52db5b5aadc00007e008fe04f909f9c9c9f0f9d6be5965899df079220be3cb510bdd6e92488957fff491ffff9149fff21924ff93d244a52ffffffffc52837fff701fffffffeb6b69f4ea95380fe2000d837b030909028300001ffffffffd3ffb9dfdffbfddfff7
  | 2, 1 => 0xfffddfebfffffff6f6f6bbf5aec79e7df99c0f3af67879fffe73b979e7cb9d9021200921095409492c05b5402a409d81848483c180006e4932e56c1259c2d893d5c2f57bfa008fa04b909f9c9c9f0f9d2be7f6ddfffb7ed6fcf6f6fd7cfffff249ff2036ed6ffffffffffb4a69
  | 2, 2 => 0xfff99fc3c9f79cab2b3c9eaad78a1c70219c0f304478784c2473897df7e38ce079fff3c3ceef739dda492444afec9fefffb6ffdbfe0fefe4fffc189631cafafbddeaad789249112bf927f2ffe13ff07f83fbcf3e7cce079c7b3c3ce67f39dca0000000126425a1212100834a69
  | 2, 3 => 0xfffffffedfb4883dbdad563ffdba5b6625404fc0460036000607c064926640000004b0000006f00001249ff2024894a5ffffffff94a211860d1883e18635070c2235088410410109c0b38e47859cc6472b95249112afffe020ffff2010ffe43fff9895793ef395f5f31195ff61
  | 2, 4 => 0x249666fff207e53fedbfe43ffffedb6eed406d80d001ec00f807c07ffe67f092252008080904882121249776a800002580004ab78009602daa0140006c0c00001e0c00037fffffffb66f697ffffffff2d659249112afefc020ffbe2010ffe43df7e1dff93ef391e1e73395fff7
  | 2, 5 => 0x33b5400000009092d560a55b8e1028e43f0c119878630198c4609240095000169400000000001bdfffffffff7effb7fdf7ffd7fffffffbbfd7fffffff6f277fbf586f7e92aff5eff89f9fdfdf0f9fffe74d32108e97a96b7d7d6ab739c43c8021c0126427a3212743834ae9
  | 2, 6 => 0xe3ff8e33e1ffdccf4f79bcce77280000000dbb4040dada4020d2884924009524c96b400000000695ffc4121c0302c6391616713914ae1fffddfeadfb5bf3dbdbe1f3fffcffffffff244a40125252a912d65896d989ffcb7f94ff1bff80fcbfd6db776a800090000004aa400096
  | 2, 7 => 0xdb6ffdabedfa5affffffffeff90861838e62d08509050422118c46b8e3dfffe079c72bebef77abffefffffffffdbffbdffffffffdfff7e38f0e33a1ef5ccf4f79bcce772ffffffffeffbdfdfdfdfefdffffdb4911bafffe4b4fffff810ffff3f8021c011242381212703814ae1
  | 2, 8 => 0x6184042381e70c0f0f18840e730f1efd71bc0f3ee67879cfe673b9ffffffff9fa7200d3d39548d6b2dfffffffff7effb7fdf7ffd7ffffdb6ffdabc9f218afafbddeaff90e1860211c0f10c47878c464738849248895fc81f94ff24ff90fd5fffff10957ffffffa4a4a553a1f49
  | 2, 9 => 0xffffff33c9f79cafafbdde8e7728000000002b40d600da006e0280649220006ddadff49494aa7400916db776a8000b6e00006eb6000defd255febc9f11c2fafbc1e2fff8ffffc719ffffffefafbddeef3bb7f6ddfff92252009292954896b2c38e12380fc31c6e0e08c46e1018
  | 2, 10 => 0xe3efce3b81ff1ccf0ff99cce7f2fffc401fffffffe9292954ea953b8e24380a0694702424e070295c2000cc078000000090902800a506fc011fc1bf6b7ffb7b7ebffad7c800000004b909f8c8c8d068d29a40ffb80fddb7b8f5b5b0f8754a1c38206388fc01c661e00cc66301a
  | 2, 11 => 0xe79f2e77f3e7fdbfcf3ffcbf77fa0922215f0fc0407e7e40207bc87fe7cffdf279e72bebcf77abfdeedb600dfdb76b5a000000006b5de0006603d204a40c6c6c1e0c52835b6ffdab200240125252a9128258000000024c84b400000000694d2000676a800000000004aa400096
  | 2, 12 => 0xe388000381e71c8b0b188c8a530f1d7a71df0ff8e47e7fcce47bf9526c012f926d2200000000017e0f041e100302c6391e1e733914a61f0011f0081211c29293c1e0a570ffffc719244a4002021088021213fffffffda37b039b9b97cb96b2c07fdc07c812900090902800a506
  | 2, 13 => 0xfff88003ffffffdb5b5aadda53480000000dbb5bfe9292954e801238efc38ff07de723c3ce6723dfce00000df8000000000000005ffb71860f1887e184270f0c663718800003bdaa00000016d6d6ab1782db9e7cb9de079ff63c3cfff239dffc71e7eef03ce391e1e7bbd1cef7
  | 2, 14 => 0xffff9ff3ffffffff7f7fbffef7efedbbfffffffff9fffffff9ffffff00012027c84fce4e46834eb4d2db600005b76b5a0000000020048ff8f0e339fe73f9f1f3b9d9e776fe008fe1ff909f9ffc9f0f9febe400047f00000000a4a4b058ab563ff9fffe713ce395f5f7bbd5def5
  | 2, 15 => 0xfffffffeda95a53da4bf523faff7ffe6001ffffffffffed56e80123f49112afffe4fcffff6834ffed20000e3980000004141088443112fffff90248948024a4a5520000075d7a75dffff8e5ffffcce5fff97fdbfffafffedffffffffffffff3f9267faff40fca7fc07fe47f0fe
  | 3, 0 => 0xe38f0e33b7ef7fdf5f7bbdde776f9c78f99c2f38f5f9f9fcfc73b97f0157f06fda4fcfffff87ceb5f3f7dfff77fffebdfffffffffffe5fffff903fffffff6f6f7fbd002473c78739c9f39edf879fce5f3bf7f93fff027c84fcf6f6fd7ceb5f3249ff207ec94a5fffffffffe020
  | 3, 1 => 0xfffddfebfffffffffffebfffffcffff737ffffffffffffff6fffffff0047f00300048e4e4f87c82120d8000d813e425a72727c0875af9db6ff903fffa5affffffffd00007fd7affdffff9fdfffffcfdffff7f93fff002000009292954882120000ef2000000005b5b5aac00000
  | 3, 2 => 0xfffffffffffc8836f6e55235acb7ffffffffffffffffb7ffdffd7fbffffffffffffffffffffffffffe30c1a310183004806180068110024900256d205a5000000003f07f7fcf9ffbfff3ffdfff9fffdffbff6004760034806800e4007c03403fc9fff825894a5ffffffffc1090
  | 3, 3 => 0x77ffc00000024a4a55225acb5b6ffc81fb27fbffffffffe80123ffffff0fffffffffffffffeb5f3f9223f87fe4ffe76f27d7e75af9db6ffdabfff8083fffed563ff90ffffff99ffffffffffffffef3bb6db620000001fdf00004aa700091fffffffed9b9007fffdaac4b596
  | 3, 4 => 0xffffae77ffffffffdf7ffdff77fec008ec04f900d1c9c9f0f9d6887c0047c02148478e4e4f87c295c3249bb200089025807f803f80000fffffffe4c94923dbdbf5f25acb7f6fffebffb7ffffffffffffebfd248012ab6ec02000000000ffe43b6dbbb501120000049002401500
  | 3, 5 => 0xfffcc4abfffc883fffc8043ff90fffffffffffffffffffffffffffff4957fafffe020ffffb058fff62d8000d8136425a0000000075af9ffffffffffb7ff3ffdbfff3ffffffffffffb44b601ff25ff912d659b2489b5ffc9fb4ffe4ff90ff5ffffff9d77fffffffffff77bfffed
  | 3, 6 => 0xfffffffffffffffffffffffffffb6d8037f244a400000000012d65bfffffffffff6fcfffffd7cffffffffffb57fffffffffffffffff690c3000cc5a10a1000000003188d7befffbbfbf7ffffffffffffbbffffe2120fffffffeded6ab7eb4d36802368000026e00006c36000d8
  | 3, 7 => 0xfffffffffffffffffffffff5aef0002225400000016d6c40217fc87ff3fffceffbdfffffffffffbdfbb49ffb037ed4b5fffffffff5a21924bb900000252c00037fbc00007fffffffff6ffbffffffffffd7f801c380318063010303018104205fc9ff2037ed6ffffffffffa0048
  | 3, 8 => 0xfc010e009f213f19193a1d1a574fe908fe1fffc9f9dbdbf0f9d6be7ffe6640fffffffededfaff40090492444a8000fca00006fc0000defffbbfd7fffffffffb7fffffd7ffffffc81b66f697fffffffe00003ffffffffffffb4ffffffd8ffffffffffffff52fca6dc96fe46b5de
  | 3, 9 => 0xffffffffffffffffffffffffffff200872049909e9c849f0e1d2be7f0047f027c8020e4e4b058eb563fffffffffffdb5fffffffffffb7fffffb57ffffffffffffffff07f71c79719d0f3ae5fe79ffe473b97befdbbfffffff6fffffff2fffff6dbff6afe40fca7fc97fe47e0fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 464 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 464 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 464 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 464 then wireAt i else 0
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
  | 6 => 44
  | 7 => 583
  | 8 => 495
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfc32fd15eb97492de19e9236d565f512c57a976dbdd1ca2ab9909993aedb417aa72f5745a68354fda5fe7996a402870a94957fec91199b6e8a9785a089e9ee9484e9f9fb83c302c4827b6bc47ff175fc7e77e4ef7afc00717afa4dd77ae29abe7445402e6d0a1c1262018aa94b9717c647f2e4fc46b194113f08c6ce3e41efc7377d71442cdd396a2ca8ed4024c77cf220c522fc1f4b16be19e539b1125098120f1a56ff0abd6e7609dc5bf402f078cd
  | 7, 0 => 0x1bcad3701b37b02519f6988819a37236199cc2f1195e111b193520121931313f18c949bb1815c0da17e67a60172d309e16aed34e165ad6cc14f58bc9146ac20b13e7346713b0aa6913a9910b12dfbd1b12a578e812a19c30124f981e12344f22120d0f3e11d23f4f11b5688e1164664f10c2f505105fae6e0eda3acc0db22c3a0dac57240d69f8b30cbe7aec0ca67d530c51f0e90c0222b40bbd3af40b9cd77b0a6e173a0a448bfe0988679109380fd40846faa10845c5390703f3cf06ec477606eb5efe04f27c6e04bc78390469870f04423e6404311bd203afe7780394b2c90313303702f837d301f65bcb01c0a2e7016e377301520e1400ddacaa00c659e6
  | 7, 1 => 0x3a67699539d6b62d39c157c739b58883399419c33926d0fb391876fc38a5bb7e37ffac033798d13936e9b4de3646319235179ab5347febe233a2557d3347b6d53202a67731fa49f931ddb2e431b1172130f8a76830e893b330e2f8b830be6335308c6c302f96fda92f547a8d2f2ce4cc2e36586b2df7d7e62d5eedfb2d121e5d2cf0b8ef2cdd6e902ba14e5f2b6264c42b57d14a2aeb6d2b2aafe87f2a9d14172a7509e22a52b6292891e9e2287b3a16283886fe2829122c27b71d74276fbca327658a0526bde4b6254d36b02465667b23e6a35b231151c222ee679722e8322520e5525020cdd00120b904b82086e9f0206c58241f3d62c71d1043301c71e488
  | 7, 2 => 0x596e5c37583e83c657f32f07577cac4657725e5656b5173b564a253055e5f96d54ff0d665476faa3541c01f053ba1c82536da2d1536a91e252ab43455149e0dc5065356c4fddbd464f3dc68f4f2eb7bd4e6f646e4e04f6154ddd2f934dcababa4daf738d4d5c95d24d3e1ed84d27f2064d21f0954ce7ac624c30b8a94b4f885c4b453a6c4add0e754a4638e349dd75b749d14abc4982a83a48eba98648d1af47485aadf046a7880d4616648d45c7f05645553f88449cab7f43f0fb0443c44e0142d148494281e26240e2c6864062af313e6d974a3e02b9c43df3b5183dab0aa53da6c0433da1925e3d7fd1de3d0d0d823caadeff3c3132a73b6cdcb23acbca7e
  | 7, 3 => 0x768628ac763e52c07497e3b5744b2fc673ed845973b93c3b737a60f97378819a73454a7872562a0c722f1a60721be5d971e3825270ff8aad709007b370833a4e6fb564ed6f61bd9c6ee49ddb6e5d542a6df680d76def1a866de910696d9071996cf2dada6c6df3a36bc734426b7f01cc6b78404b6b34f9f16b2975c86afe209f6a5d6d8d698741c96810395f67fe6ecb6788b5196713386466fc8cd36613f98e65b31ead6501cb2c64f452d7640b0b2163e0daa3638adff9633409036212ade961a56128614341506105ed176062d4eb5f58cc9f5e7a48b85e24b7b15d81b6995d2738d75ca815a85c8022265b9bbe6b5b5bdba75a659f5159c0a23559a76ea1
  | 7, 4 => 0x8eec82708e51afca8e2df5068e1a059a8da15e9c8d4c72af8c6299ca8c5bedf68b313f378ac96ee18ab5742a89aeb17089a81592896c9c9e8955c375893e6377893753b2890870db87e64047879cb8be878099b386d7a60086c211448698f625868e9052867f2035861c2e0f85caad4c85ab3a8685966c7e85820d0485325e86846c584a846045eb83b3d1098395fa1282f8317e82af60f181fd568a81f9df87800a23d0800163fe7f7740317f6653577ed72b9e7ebd748f7ebcc4717e36f1407e1a41d17e0913087ddf8e827cd8d37e7c5fa1537bfd909a7b2cdee67add95107a7d51517a5cce3079fe75a079a807f8796f777578273e6277967ecd774daf85
  | 7, 5 => 0xac52b293abc7603faad7c162aa7af8f7aa4ecee6a9c4022ca8f8dfb4a8d1e28da7c9973aa76d6ab2a75f0fd6a6b6a45ca626a7f1a6076445a5efcd55a5b7b460a5b70c88a5634a12a53e5d47a4e4364da48c7509a454e127a408e3d7a2b7fc6fa25a43c8a20951b7a1bba7cca17419bfa1501271a13492f3a11191f4a0893b6a9ee8402f9e57715f9dbfc3e49d950c5d9d693aad9d65f69e9d46d0fb9d3b690a9c542b6c9a1f044199e8769b98a1d40c97b27a7e97acbdb1979656a29787e5309757991a95cf48e89598196694e4b07494825f8b937bc7e4928f3749913362cd90faa97290f27a009041c92b9021a2cd8ff1716e8fe4f7088faa386b8f58542e
  | 7, 6 => 0xc7d6cdfec70134b2c675a168c61e73d1c5f7f547c5c6048cc580e533c577fa23c506b13dc490a242c47709d4c45af3f8c412c2bac244f79fc1a882d3c16ce0f6c13a6001c1275bc5c07bc497c001cd12bf9eb5febe8be309bdb64b1ebd0f724abcb753e8bc21c0afbbed647ebbe8538dbbc864ccbbc40b66bbacd4a2baaa81e8b9a197a3b9344ae2b8d0c4b4b7a087e6b777c4cfb7599c14b7551651b745e89db72f2cf1b6b87180b5f12616b5a4d64fb30c7f63b2de4f3db29efa65b17be717b151df95b14e9730b132cff3b12b8a76b0e92351b03607c1affadb47afac493faf8218c1af750a15ae5f719fae320383ae27b593ae0157b3adc0bf04ac65e7a8
  | 7, 7 => 0xe13c4d92e123dac1e08e32fbe059d6cadfdf8bdfdfcc4edcdfaac59fdf7e4a35df358e02def21a63dedfcd84dede61eade635fcdde1a2cf5dd8c6fafdd777b33dd3d3700dd0386cadb8b2296db4e918ddb33a2eadb126aabda78f9f4da208f12d969bdaed9540efed9520ee0d92f797bd9245769d8c49050d64c5e49d5d00441d5c22955d59440b6d58334a3d4faffb6d4c3fe82d4a27a0dd46a395dd3e17c61d39c51fed3984e2ad3407cefd2cd0fbfd1d9204fd1b7081dd1b12bfdd17678aed0070b00cf1008b0cdbe22e3cd955fcccd88a925cd3d5fe9cd221a8ccc8f832cca5f237fca3cff01ca1cc6bdc9dbe0cfc8844109c8755623c861f688c820d431
  | 7, 8 => 0xfce00f9cfcd4e632fb97cd91fb7b65c8fa76bac0fa66c5d8fa4d8e88fa3c768df9b12052f986b781f97b01bbf905cab7f85763bff827f406f80362d7f6819ca5f5fd26dcf5e99d22f5e3b212f5aa601df4d3bca8f4a87c20f4737d4cf406f4ecf3f424f1f3e928d1f3b2c976f2d47587f2c921e4f2426102f21c923ff1184fe7f10f8f43f0f93e04f0efa983f0dd1ef9f0c94cbff0befecff01e2c64eefdf988eee682d4ee587d50edfb81e6ec3446d8eb9028f0ead7139aea9f905bea86bbdde96f82a4e892bc86e804970ae668c321e639df8de5cf861ae5ba54d6e5a6d24de53031e4e51bf545e4fa7372e4cb9d88e406020be3e75bade32084a6e2bad37c
  | 7, 9 => 0xffd52eb8feff169ffef5b678fdc0814afd9c6aa0fd7a852bfcef2995
  | 8, 0 => 0x1dedaf2f1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d1a8a871e19d9378519cec221194af0fa191da0511795e89716bebe4f165c071915d593211583786214e4c638145fd9fd143b447a13d5d671137c4e3813753dcd12859ef01203cd3d1133706110fb98ac0fccaf800fc3b1df0f0eb80d0ebc67fb0e0815b50dd52f760d82bce40d1f0d050c773f860a944c7d0a7c280e09d68ccf09b19a3509362f25090539cd08f35af207db97c807c4f17b069910f8068a022605dedabf0542e9eb053879fc0455b2390449746d03b7b653030b9f2e02aad2c5025d084f02364b0c022591170207384501dbcf0801203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x3ef803273e95daab3e1d5bad3dd5d1c13d5b38783d421e443caadeff3c82caf53c5a87423c1a0eb13b7a38d33a93fdb63a5d6d8d39b588833958a0f3392c4c5d386f3fd637db8c59378e462f375cae673674907336703f8935758c3a353ad8eb34f24128343d60ba32f7a62632ebe77732c3fab131e4c1ee31cd2cc231caa44b315793512ed6cecf2eaf12402e4d59812dbc729b2d8692982d4e2c012c6412602b6edaf12b25da452aa02e0c2a709c1529c14690299e18fb298a64c9294880552946da2728c93b4a281f54352795f4ba2651bd62254a64ef24ebbc022406283b23c8f7f122a83ace227957f720e76f151f6c42e51f233dd11f1de2f31e7b260f
  | 8, 2 => 0x628e8b8f619d587e615fcb716123ef47611f4c9560e283725ffebdc45f0070025e7a48b85dfdfb1f5df503545d9313835cd9d4965c4f4d0e5b642e405b03cc9f5ab1743c5a718fc258d9d417586cdc5d5843cc1456f6dacc56e8bb2356cab36255ca6f1f549491a2547a381d53af9a6d53a138d5536d36bc52d9dbb35259d3f651e8ca485169f3c25146eedb4fb656414ddd2f934d654bd94b8bd0864979bcf248729a8747e83f48475dbbe84751ba5d46710d20455186bb451c491b4518904744fac76444bce07c43baff444319324343007ac44273a13c426ce24241bedf3841a5e61041579f7d41082a1641063c8740fbaa51404f1c0b3ff68f7c3f3c6838
  | 8, 3 => 0x7e1a41d17df89e587ddf8e827cd1c3137c5cd0ed7c493b477bf5a68f7be06ce07ba151157b9511f57b71e4607b0689127a73dcc57a72d595796de2c778bbf1df78684b4e775fe21d75835276757c98e97506df3b74b531aa74a06e04722f1a60716e180b712eded37124643070c409cc701cc08b6ffb47d66ff842d26fe334a96fdeeb236f7703606efb5b9c6ecbe70b6d9071996ce1db266c7230226c21c35c6be59fe46bdfc9916ba28d866b6945db6aa615616a49ed7c6992b6f7696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d670c27f96673a3f3661c891c65a9e554658d4dec657e3cb1653f837664fe0ced63e0daa36379968f632cf898
  | 8, 4 => 0xa9167427a854886da8249728a7d86a90a7d6ccb2a787170ba7451c10a58c2264a54897d8a4df4548a4219285a3bc95ada31aba40a1f93924a11191f4a0580e3aa02f27be9f665d639e6b37349e2ebeaa9d7dd3be9d74f3089cf9dcd99ac5a49b9a6fb1559a24df759980045f988a940b96d0746a95f6170295cf9faa9575775e92e93b1e9222e7709176e31190bdf75290bb5efa8fd5b8278e6174548d7050208cf5db518ca08ee28c7642ed8c564a1f8bfe1f158bbd1c568b44b64e8a80765f8a1e349e896c9c9e87d44ae6879cb8be86ca8c4985618e7785096e75847d64f584515c628245fc6c81a96b4a805cdfa1800163fe7fd0a08c7f4e6f717f321867
  | 8, 5 => 0xc93813c2c88e04d1c78ef939c74fc98cc749d4ecc6961c3bc666052ec665ab70c65c11b6c5d12534c57106b6c401c7bcc3c94e1ec2f82f95c28895cfc2838668c25b793ec24a4dcbc1c961a3c1a17268c1905420c0b1d38bbffa6377bf932072bf5373f7bf203be4bf043721beaa9bedbe9151c1be46a967be3cff8dbe137c31bcfc50b1bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebac7e909b91526ddb8d96746b8acea46b873dd03b77b7096b5f3d32ab54ee1f2b3f98d29b3a73663b359fd8cb2f317fab270e6dfb1c03c6db1835a13aec60e88ae13f666adb40031ad2b887facd12ef0ac905a35ac03c689ab8343f3aa8f5ebaaa3c91deaa179779
  | 8, 6 => 0xe60659a2e5b9d19ce4f1973be3d8d44fe39c45fae2b31bb3e1daa23be1b418c1e052c65fe02ff8c6dfdc66f4df752a01df4c7c1bdf2178c2dec9a6b6de2301cddd4e61d9dccf8335dbced63cdb9620ccda67937eda3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d70629ebd6d9413cd58cc4afd5785759d4faffb6d4f91132d46d5c29d33ae6d7d3360f72d3261dd9d2ef6187d2e7ae7fd292fa8ed220727dd170931fd12c9509d0a58c92d0a04b2ccf2bfc21cee4c0d7ce88a557cdfdc547cd2c68a3cd221a8cccaea0ebcbf453a8cbc2a3a1cb644391cb56f0a8cb4cccc0caea6e3dcad798a1cacc134fca247a61c9c5b1c5c9a9074bc9819739
  | 8, 7 => 0xffdc5800ff4ee851ff42f187ff1600c5fbb07c3ffba4bd59fb97cd91fb8c9ad2fb7f6cb6fb7dff07fb692170fb443382faea3f8cfa15893bf98822def9305a69f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f4ea3e47f4d53b27f4985f28f43ab31cf4063ffcf3f7ad9df3b5d1abf2d2750bf2721ab8f1b3c92ff1585dc2f110d2ecf0cb414af09436ceefced22eef8f5aa1ef56e089ec49cb77eb937f53ea52f08fe9b49d18e9b0e5b2e98d012ee90c618ae6c9add1e6b6c017
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x800000040000002000000100000008000000400000020000001000000080250400000000400000010000000800000040000003649420000000000000000400000020000001b24a10000000004000000200000010000000800000040128200000000100000008000000400000020000001
  | 6, 1 => 0xd9250800000000400000010000000800000040000002000000100000008000000400000020000001
  | 7, 0 => 0x8000000c0000000000e10000030800000000400000060000000000b0800002840000242000012100000000080000004000000a000000300030800000000000000000000000000000080000004000000a00000050000000800000040000002000000100000020000001400000000000001
  | 7, 1 => 0x800000000000008000000300000028000000c000c2000000003000000180000010000000a000000200000028000001000000060000001004a0800000001400042000000004000000280000004000000200000000000002000000100000002000000100000010000001000000020000000
  | 7, 2 => 0x4a0800000000c000000200161000009080000000080000002000a100004a080000000000000002000000200000008000000400000080000003000000000008400000c2000000001000000080000010000000400000010000000000000000000002000000100000020000000c00000020000005
  | 7, 3 => 0xd925080000000000000000000000280000000000000000000020000002000384000000000000000200000000003840000000040000000000000000000004000c200000000100000020000000800000060000005000000000000004002c200000210000000020000840000000080000003
  | 7, 4 => 0x4a0800000000400000000000004000000180018400002c2000016100000000200000010000000200000040000002800000000000002000000400000008000000400000060016100000000080000014000000600000050000000800484000000000000000000000000000000c01282000000003
  | 7, 5 => 0x20000000400000060002100004a08000000010002420000000020000000800000140000008000000300428800000001000000040000002000000080214400001c200000a10000000008000001000000000000000000000100000004000000a0000001000000200000014000000a0002100
  | 7, 6 => 0x200000014000000800000000000001800284000000004000000300000028000000c002c20000000030000000000000040004200000000300000010000000400000020000005000000000000000010a20000000030000000000000040000002009410000050800000000400000080000004
  | 7, 7 => 0x8005840000000020000001000000200000010000000a0000003004a080000000100000000000000500000020000001000000080000001004a08000000004000000200000050000002800484000000004000000000000008000000c0000006000000400000008000000800000020000001
  | 7, 8 => 0x1800000000000002000000200000020000840000000020000000000000200000000000c2000000001000000000000008001420000000030000000000000080000000001610000000010000000c0014200000210000000028000000c0000002000000100000028000000c00000020002100
  | 7, 9 => 0x100000002000000100070800000000400042000000004000000280000004000000600000000000000000000000000000000000000000018000000c000c2000000000000000000000008010a2000000001000508000000008000000a00000010000001000084000000000000e100
  | 7, 10 => 0xc0000002000000100000000000001400000080000001000b0800000000c000000000000000000002000000000000002000000100000018000001400000080000001000b08000000010000000600000040000001000584000014200000000400050800000000c00000000000004
  | 7, 11 => 0x9080002504000000002000000400000008003840000000020000001000000080000010000000a000000100000008005840000000080000001000b080000000040000008000000100000018000000c000c200000000300000028000000c000000a000000100000008000000400000000000001
  | 7, 12 => 0x180000014000000400000000000000800000000000006000000100000008000000c001c200000000100000028004840000000080000001000000080000000000000600000030000000800184000000000000000300000018000000800000020002100004a0800000000400000020000005
  | 7, 13 => 0xb080000000040000002000000500000000000000400000020000005000000080000004000000a000a100000000000000010001c20000000030000001800000040004200000000200000000000001000000000000000000000080000008000c200000000500000028000000800000000000003
  | 7, 14 => 0x70800000000400000060000000000000000048400000000800000050000002000000040000002000000100000020000000c0000002000000100030800000000c00000020000001000000180058400000000000000010000000000000140000002000000100000018004840000000020000001
  | 7, 15 => 0x38400000000a0012100000000080000000000c20000000040000002002144000000006000000500000000000000400000020000004000000280028400000000800000000000000800000000000002001610000000010000000c001c2000000002000108000000004000000a0000002
  | 7, 16 => 0x2000584000000000001610000010800025040000000000000003000000180000004000000400000000000000800384000000004000e1000000000800000040000000000000400000028000000c000000600000020000000800184000000002000610000000008000000400000020000001
  | 7, 17 => 0x18000000000000000000003000000200000000000000200000050000002800000040000008000000300000028000001000242000000003000000080000014000000000000050000002000284000024200000000000000020000000400000020000001000b0800000000c00000020000001
  | 7, 18 => 0x484000000002000000000000028000001000000020000000
  | 8, 0 => 0xc000000200161000000002000000100000006000000500000028000001400000000000003000000000038400001420000000030000002800000000000008000000300000018000000400042000000000000000200000000000000a000000400000028000000000000000006100
  | 8, 1 => 0x1800000000000002001610000000018000000c00000000000001000000280000010000000200000040000001000000000000006000000000000000000000800000060000005000000200000000000000000000040000001800000140000002000000300000000003840000000080000003
  | 8, 2 => 0x8000000400000060000000000000000000000000000600000010000002000000000000000001210000070800000001000000000000001000000180000010000000000000000000002000484000000000000610000000008000000c00000060000005000000280000004000000a0000003
  | 8, 3 => 0xc010a200000000000000018000000400000000000001000000000000004000000600061000000001800000000000002000000200000000000000400000080000000000000000000008000000000000000000002800000040000000000000000000018000001000000000000001
  | 8, 4 => 0x20000000c001c2000000001000000000000010000c20000000000009080000000040000006000000300000008000000c0000004000000000000018000000000000000000000000000180000004000000800000040000002800000100000000000000000000018003840000000060000004
  | 8, 5 => 0x1400000020000003000708000000000000000a001210000000000000000401282000000000000000280000000000c20000000040000000800000000000002000000000000020000000c000000000000040000000000000100014200000000400000000000001000000020000005
  | 8, 6 => 0x100000002000000500000000000000400000080000001000000200000004000000800000020000000000000000000006000a10000000028000001000000000000003000000180028400000000000000010000000800084000000002000000000000000000000000000000002100
  | 8, 7 => 0x16100000000080000004000000a0000001000000200000000000000800000000000001800000040000004000000500000020000000400000000000003000000080000014000000200000000000000800000100000008000000000000000000001400242000000003
  | 8, 8 => 0xa0002100000000100000014000000000000050000002000000140000008000000000000020000000000000020000004000000180000000000000200000000000000000000040000006000000000000000000000400000020000005000000000048400000000a0016100
  | 8, 9 => 0x2000584000004200000000000000000000000c000000a0000000000000080000010000000600000040000000000000080000000000000200000008000000c00000060000000000000100000014000000200000020000000800000080000000000000300000000000000400000000000001
  | 8, 10 => 0x28000001400000060000004000308000000004000000200000010000001800000000000006000000100000018000001000000000000005000000080000000000000a00000000000002800000000000006000000200000000000000c0000006000a10000000008000001000000020000004
  | 8, 11 => 0x100000008000000400000050000002000000000000002000000500000000000000c0000000000e10000000018000001000000060000000000000200000008002c200000e100000000200000010000000600000010000001800000000000006000000000000010001840000000020000000
  | 8, 12 => 0x80000008000000000000000000000800000000000008000000000000028000001000000060000004000000180028400000000a0000005000000280000000000000000000030000000800000000000000000000400010800000000c00000000000000000000200000008000000a0000001
  | 8, 13 => 0x100028400002c200000000100000008004840000042000000001000908000000004000000a000000000000028000001000000080000005000000280000000000000800000010000002800184000000000000000000000000000000c0000006000000000000000000000000000060000000
  | 8, 14 => 0x80000014000000a0000001000508000000004000000800000000000001800000080000000000000000000000000840000000000000002000000280000000000000600000040000001800000080000004000000500000008000000000000020000004000000080000004000000a0000005
  | 8, 15 => 0x40000008000000100000018000000c000000000000000000001000584000000000000000000000000000001000000020000005
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 29 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 147 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 147 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_912 : ∀ i, 912 ≤ i → i < 924 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 912 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 924 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))))))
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
private theorem z8_736 : ∀ i, 736 ≤ i → i < 747 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 736 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 747 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 (range_split z8_384 z8_400)) (range_split z8_416 (range_split z8_432 z8_448))) (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split z8_512 (range_split z8_528 z8_544)))) (range_split (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))) (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split z8_704 (range_split z8_720 z8_736))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732512398695249477789705865216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99453__k11_aux

theorem PEqualNP.Outside.V_meta_99453__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249477789705865216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732512398695249477789705865216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99453__k11_aux.upper, PEqualNP.Outside.V_meta_99453__k11_aux.lower⟩
