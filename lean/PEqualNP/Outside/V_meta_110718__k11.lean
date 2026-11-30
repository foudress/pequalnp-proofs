import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110718__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000ff000000f000000000000000fff0f000ff000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcccff000000f000000000000000fffcfcccff000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfcccff000000f0a0000000000000fffcfcccff000000f0a0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(24, 88), (28, 60), (28, 92), (44, 60), (44, 108), (52, 60), (52, 116), (56, 60), (56, 120), (72, 88), (76, 92), (76, 108), (80, 88), (84, 92), (84, 116), (100, 108), (100, 116), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 28, 28, 44, 44, 52, 52, 56, 56, 72, 76, 76, 80, 84, 84, 100, 100, 104, 104, 112, 112]
def r2sG : List Nat := [88, 60, 92, 60, 108, 60, 116, 60, 120, 88, 92, 108, 88, 92, 116, 108, 116, 108, 120, 116, 120]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [83683888086104, 57296280639548, 92687079599192, 114590472748120, 48500052875324, 83752335988844, 92480115850328]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 3
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x97a03289121937fe0a43c5a3
  | 5, 0 => 0x97a03289966cf63a6946ba645f149de40db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000000888888880000000404040404040404040404040404040400000000000000002222222222222223010101000000000101010100000000088880000888800008888000088880004400440044004400440044004400440020202022222222202020202222222231111111111111110000000000000000
  | 0, 1 => 0x2222222200000000222222220110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x324045324432104
  | 5, 0, 0 => 0x32404326905736805326405732605
  | 6, 0, 0 => 0x732605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fc07b1f8003fe18078c38f3983e7fcff0fffe00
  | 0, 1 => 0xfc0f9f060
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4fd2fb3f800154bc8faebbf7dafefe86e0bfff55
  | 0, 1 => 0x6c0a94040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [24, 26, 28, 28, 30, 30, 34, 38, 42, 44, 44, 46, 46, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 96, 100, 100, 100, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [88, 90, 60, 92, 62, 94, 98, 102, 106, 60, 108, 62, 110, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 88, 90, 106, 92, 108, 94, 110, 88, 90, 114, 92, 116, 94, 118, 98, 102, 108, 116, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [94687762594904, 63970994837564, 92687079599192, 114547754820204, 85959982864994, 110183866720884, 110287619512428, 123378207580788, 50707699227708, 64005489317948, 85959982733420, 59572881747004, 110149641200236, 110321845033076, 92480145875544, 114547754817644, 85891531694680, 81613747403864, 86011522340962, 123593664261208, 59503791986748, 59503926204476, 48500085252668, 90409974250584]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 156
  | 6 => 680
  | 7 => 469
  | 8 => 31
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2e285668
  | 4, 0 => 0xf5f874fad57859d6b235dfd9526e2b41460d1c6945e4dbd81f6bb6ce170bb606
  | 5, 0 => 0x4e67fc5f4c92487d4c52a41a4adc87014a42f2f84a21f5c543eae31343b18ba74230c452409af7553fa7b2af3f7a3e633bcbfcfa39e093d439137c32386740fe37507ccf37283c3e3655bec6364d16de323b31332fb49c8a2f14fbc72b79875f2b594ac32b2ae9e62ab0686e2a9477f02841eb6827c04b8525f93356217fd8cc20e8ee7e209f23411fabde9b1f9ac83a1eaa14701b9d3ab119f47d9418b4de66189f34821864379f1848159917eca65e17ea5d3b15ef4af215e0572c15aa862012e6f51b1113a1d90e54cf660c993a650c2b8efd0a5cef3c095c88f7094d881b07fbf52e07866bbe062de3ee04f2f4c303a67d0e038e191c0249304401f1d434
  | 5, 1 => 0xb143839dac5b9ecaab8a1d14ab5c859fa8e42093a2034c14a1316531a0a4a27b9f4c30919cdd35b29cd628ea9b77f9bb9add5b6b9a56138c98ac7adf97ef9c669761d2c796fc57c0969884249524b038930c761791b8df51904e91bb8d00ad2c8b70a91089b1b2338733e14a85727afa7de9d0667d7f95a57d45c24f7cb99cf9799a7924787c92fe7447933a7422dbaf7408bbe972e99d2f719c74d06f2c823a6e43d2fb6e393d946b2bdaea69adc0c368e7dab0659706a964baa95b64a3c20362dd7f795d9fc8cc5d072c585ca8c02e584a3b5b5605427e5602f68055d94cbd554cb07e54f49a985443b44d52bc6f1a51a0a0bc51724e1450705b3f4edea2b5
  | 5, 2 => 0xf543b30cf2c35685f0f953aaeec0024febb95f02e73bd560e7289fd2e6bf8d03e379d447e343e180d8713acbd83c99a0d804597fccccd086c6bbba3cc628b355c5d2591ac4ad874bc46ee762c18673a5c0e80e6ebe261c29bc5cfb52ba9faca8b66d9041b526458bb45ace54b3084a2b
  | 6, 0 => 0xe5a2de30e248a7c0e03985c0da5ad360d3145d60c5ce9010c314cc80c0335310bea9c0f0bd32a630b8d008f0aff89330aef4eaa0ab41a410a8683d80a78df9b0a5cef3c09f83ecc09f4b87309b1db8a095fa7c50958b3ba092dc55f08e2786a08963fe50882b917082545b3081aeb27081a52b907caba3f07bc14dc078b5911073847540732ab5807134d8d0700e3e806ede68606d8859f06650df2065a84dc05e36e0f05bc87f80543e5aa050d18b604c943520498196d047666af046f34010468d2ef03f96b9703e930ee03d05b45031a7c8c027e5a270225e0d801c01a3c01854bd8016c72290143df5f0114de3f00cbe17400a5dfc9002746f900155dcd
  | 6, 1 => 0x219322a32154fb91212b5dd420fe9bc520ddc44420b6c2f5207ab5ac1feeb0f31f77e8301f463fa31f376cbd1e5437cc1ddb90521d8758a91d2c59ea1c461be81c2bc06f1c2891c31c0b19221bf5ac191aef4a4c1a71d09019fc05a619ad0497193a235b19159d5f18ade30d18a850d91854d755184f1bc11844b2d517ba4306175c2cf916fa709f16f0d63b16bc315a168a6388167973b115ae68ab15862f0b152b71d7152555da151c240b14f1ec2113f4a35413da15a113af853a139518471385010213253a0f12d8fba212d27c27127a0ff21247134c11fe3d4010bc67091098bae010878fbf0fc922630f40e3860eff1ce60eed5f840eebedc10e85be27
  | 6, 2 => 0x337424b832fa5dd432bafb16329ae0273200b2f431f0808c31de57bb31b07c4d31ac904b3184b5be30eb131530b94ba530b41c5a30ae39102fc1da362f9fab5c2f0393302ec1d5302eab1a3c2da4644c2d7929e82d7586142cfce37f2cda0ac52cc3c1982cb58ccd2c82416e2c0177932bf9c17e2befbad92b4a50722b015c802aea75282ada863a2aaccb3f2a42cf752a39445f29fde48329bb16d02964e243294f8acf291283f028fcf2dd28f207ff28d656f72863fb7d27f0bd0d27da73ff27991f2c2739f2332716621826d28772269b283026975621268ac8e8262b47442578a1af25562c7024ddc68924c69edb240df046233de51b224acb5b21d2abfb
  | 6, 3 => 0x475ac5a9474656e6471cad2346e0a7094680ee264645a58a461e92e745fdd79c45a6dc2e45401ed1453e2feb451d1db644a7e5664489e323444cda2b43a8d455437285a342b5ae7a424bac2242441fdb41f3a39a41c5dc8841bde484418144484121995a40fae1fb3ff3800a3f788ff43f7519563f2607f73ea10e203e5895b13d948fdd3ca30ebe3c3abecf3c1c02be3becbc013bcd920d3b6e52063b4c772c3af9775b3a8e465f3a7e9e0539ec8fe939852191397a70bc393050543921cfd338f94b4338872c16382652e537c11af037b7ba7b375c4e8536d4404636be057336b38e343679d2a835d9f8ad358e30ff34a85299347ff0b933d09a12338e24cd
  | 6, 4 => 0x5ddc9eee5d8f436a5d66dc2f5d6600e35d52575f5d430ae55cfdafe35c9c2cef5c8451245bea21ea5ba8e8495b444cf05b05ab825af7cb505aceffa25ac185c95ab7abc85a0beb8b59a0abf75954b16958fe1c3058ee77995750b6415632bb7054df2c9754c670e05461fda0543b6ea653bcdbce5357c26452e532ef5204903b517172365136754b507eb97a506d937b50554c6a504330a5502473d54fa056004f44f4744ee379324e788ae24d9f31bd4d85463c4d0639b44cf413954cbf0b6a4c83e0a24c44b3424c3308834bf3050a4bf2c1bb4bf0c7c74bb92e1f4b8d275e4b8503e54b6c15e74b2d017d4900c2cb4868f7ee481596cb480256e0477af12c
  | 6, 5 => 0x75709bcf74de8ea374ce4352737e5fcc724c759f721a0e6b71983db8718581e5715cd9c4712ef3976f9acdde6eba2b2a6cf758856cee397c6c6420ea6c0413df6be170976b69b9de6b548a8d6aee0d646a7bee376a4915726a405e476a2871d26a26b4596a1f481b6a044e9769e5cc8b69c2b5f869adc0c369a24d0368c35df868bce00b6849ff396806fd8b6799bf7266e4770a66b39ffc6682f560660a535f65e5625465663c1564dc81ba64bbfc76648fa24863c26452635662846323e8d7631cdc0f62dfd53662d1ff4862ae0dc661debaa26156366c60e4173f609cc6b16085a5105f92606a5ef9baca5ef32e045e77038f5e599a065e4b9d785e44190e
  | 6, 6 => 0x8db446c38d9daa6a8d5c9d228d5677038d338e168ca34a0e8c190c3f8bc45b038b8fc3a28b4afc448aff0ddc8ab772918a9c7efc8a3ba5cb89d4136288e6c68788c20dac8897312787ef4b9386e016d68697050f8624e5e28615718b842d292e83d5236583bf4b8b839dc3bc838676d08329b9df830400a18237f2c6821e6d848091dd527f7a085d7f395fc77f2473e67eeb1ef57ee17a9a7e88cce17ce8bac87c757d437c4e97457bfc9e267b8c46a27b85f3307abe86a97a316eaa7a1ffb3a7980dfff796fb63d795e54e27943c0b0791b433877c76deb77a71eac779d40537755d4e97750d66b76ed449b76419c4c762181d175e2316575dd976675b97cee
  | 6, 7 => 0xa946a215a801055aa707a062a6dcdf6fa67f4ff8a63a6412a5fb77a3a54f493ea4b8f73ea4acdd4fa44baa91a419e321a34ea9a8a2dce593a1bf123ca18f65e8a12621cfa0f577b9a0a85cc29ffb16db9fe2d8ea9f9761479f8a0f859e848f539e0857f09de0ea719d708fe79d1d2cf69cb0224b9c2753329aa81bb79a901dc099d428c69965d78d98ac7adf98a94a61989a2e39987292e79805960297143fec96ad947a96936fea96156641953f47199522219b94b020b694ab91fb949c423793d37cc3931383ab930c761792b8d4b192a9e909922112ff91ea93f791e802e191dad5e391b6db609187228b91765cc78f9f5df38eca77a08ea78b698e198950
  | 6, 8 => 0xc3492693c2a01362c1da2ecbc1c54706c1252e24c0cf7e10c01c3244bfed86b6bfa908e4bf6eca4cbf5bb6b7bec03082bd523ab5bc96405abc91411dbba2fbb4baf48f8bba566ec2ba08a041b9ff9010b9632a1cb914ba90b90a09aab8fdd46eb88e145bb846f939b7ad71a7b74a0f86b61131ecb5f6a8a7b5036401b4e5af18b42dabe9b42b6e9cb3987220b388e562b3452113b3084a2bb2f5a52ab2c9d40bb2c1e5b4b24c487eb2001227b114f753b0d09245b09cf43aaff0aef6afdd4d9faf978172af67c9a0ae82ffbaae5a0ed7ae49701fae000ae7adabef4fad876613ad562b79acc86646abe7c392abc77453abb7279eab4ff8b5ab376153a9ea5253
  | 6, 9 => 0xe5e17b5fe48a5c06e3f05d8fe349209de33bd752e2bfdb67e27a647ee20b74ade1d20fc0e08c9402e07fe4dddfcc617adfc8dca6df973d65df35980cdf0011fedeb89cf4dea3f8bfdcfcbf68dc6afcc6db8f1166db52008fda1bcd4ad8f2a98ed8c4adf1d86c0038d83a38c8d804597fd802ed69d76eff4fd72e6351d5b316a2d53f521ed5010f32d4c63cf8d415f45ed4032e91d2f2f7e6d2cdceced0d077f2cfc355d0cf097fc5cf075bc8cec8715eceb07367ce742a27cd9fc495cc59c50dcbcea106cb751f13cb68b53ccb5f323acaedfe52ca675508c9dcc0d1c8d0765dc7524398c716e3bcc6997f02c584b60bc52c80dac4773d59c445a433c3a3c821
  | 6, 10 => 0xffacbb95fed51197feb976effdfd1678fd6eef63fb72993ffaca3ef7fa2f605cf8fc6708f867c2aaf8092262f7c41dc8f73262e7f633cc50f599aab5f4d17982f4a6660ff3199c8cf2463800f0ac0551f0981ca0ef3a51bcef1d8f74eeb431d6ee401293ed97bdd5ecbd6e9dec85db2eec37419debe5d100ebcdc74eeba90e73eb929688eb57ec3deb1b58c4e90c0443e8f13bcde8cff973e782ffe7e66b5f7c
  | 7, 0 => 0x172d88ac17283753155e1731152c5aa3144e907413cbf96113943d7f137e2ecb135a9b8512c0e35012973aff123974e011c85c0c117af30d10878fbf0f20d1730efd75760ecb19330e490a050e436fe20dca56e40da9c9430c40ff800c4005c00bd32a630b6188e20b25bf7a0a938d500a327ad409f82c6209e7263909c265dc09762d5709615ee0089617100882b9170794ed700781c491071d21b106d7971f055a1b1504f2e5a004d12f0d049f48d60466d66f0463a45a04366f070316f38a02d62cac02835bf0027dc1cd01f0010901e6be4e01c7ff4d01c528e901a9e21f019c8785018c6305014dfc2d0140702801402a800137bf310114de3f00d4baa7
  | 7, 1 => 0x311f799e2fc06cbd2f5ea74c2f0393302cdfff612cd9162c2cc3c1982c9bad6c2c690e3e2c6831372c5e8a222c4833e82c380f682bf13c5f2bd66c622ba868c62b54ef422b44cac22a5c44e62a39445f2a2ba17d29d2ccb62931a5d02863fb7d281c3bf827a045e127880699264e529725aae48e24ddc68924c13b36245dc33523bc7ef6233f9c36233de51b2324558d22c93a50228edf1321f199762179567520b6c2f520b372792090c5c7203af5be200c9c051f805d221f376cbd1ed68e981e8d187c1de2ed221d40a1221d3d21e41d255e2c1c8918191b1afe1d19619ca718f7081b18d513c618d2a0641859c27e1852fa801820cd5217d70c3017902b24
  | 7, 2 => 0x53faf9e853a1b5eb537a413b52cdd72252bfc12f524bf2445204903b51b0da78516064bb5158ad9e51153c505081da9d4c85397e4c7350274c5a6c824bf761d74b2625794b190a204b0e70d64acd833e4ac202144a7dafd04a1c771849cd29f5499a879c49224acd490c0d944900c2cb46ea03a54676502945cf79b5457bc46143d1572342bc306841ab32294139701340e3b666407821cf4060cd443f8a73d53e4a685f3e37d6be3d9a91213d42e7623c6834f63c4fa2bc3c273cf53af0d4fa37dcc7a337c11af037a85a7a36f7585836819051365b9890355814d834e3af23346e123f33c4c5c0337acd99328f65fd3153caf331523b0d314a071031446ced
  | 7, 3 => 0x74c9b2df74ab5cc873433617721a0e6b72174bb9712ef39770b157ab7066f41c6f414a886e4464dd6dc2807d6cc6031d6c2ad2486be170976b69b9de6b3ea2116a11a53969b22ce76932d35d691225c6690404ca689436d16806fd8b6800646466fc4dc366e4770a656f8fba653fcf456518832964eceb3f64cb427864ac8de563fab46e63d7ceae635d6ed16355645762db9e1e628b70e06268720861e818836162ab4d61005508604f3aa15ef32e045d398ce35d33b3275bf5b3735bd7b8c25b026ecd5a127f7659cb3a355886f161584036be58201a9757d034a057bd0fec576f6dfb574cf218567c295554ff1c0554c670e054bdfc71548e0b2554603c75
  | 7, 4 => 0x8ec3cc988e7fbdbb8dfbad718d5c9d228d371d438cf730ee8c43d89d8bea5e268bcd310f8a8e20288a55ecd689ed5c888941b43988e6c6878870eb76880a3f8a87b8e07c876be14985b57d7184c724e884b8640684aa8c6a847f7004835f59f68359bfd3834d6fbf8329b9df82e910058278c05381fb04ab8133e82b811887658091dd52800dd8067fa9dd417ef6c07f7d9312507d8f16eb7d1f60087ccd608e7cb03c9e7c947bb97bbcf7f87b416ea17b2117a27b06fc347b06f89d7abe0cf77a0f381a79efcf5c79c4844179b598c778e57a4178e2848e78b9c1ef78573f39780f72a278007b5c77c76deb767c59ef7660c4f27647cbd0752075a774f6c620
  | 7, 5 => 0xb880a235b7ad71a7b7750becb4e41767b3a874afb341fe74b20db8ccb1c59d02b1b367f7afb03a38ae67cb16ae5a0ed7adb1ba19ad2d25c6abe7c392ab42f076ab24a5cdab05adefa8b67a7ca89a8e76a830f0c1a7806d0fa6f0c377a6db6515a6cd1ff1a5fb77a3a5a5dcd8a569b95aa4eaabe4a4a4584aa47674b4a44baa91a419e321a3f7ddfea3e0b82aa343728da2d977f6a2c2467fa180fb5fa13169269fe2d8ea9f5ef7b89ef6676a9ea5623e9e07f5a89df742b69dceacd39cb0224b9c6f45449a3efea19a32b88498ab529e981b0a1597caafea977dc47896626dda9629d1cc94badd4c935abf1a9354786091edaff891b0bc1590e323368fc70028
  | 7, 6 => 0xed7520efebf2c17beb742a06e9e002d0e90c0443e799f2e6e7841418e6c168d1e3d08fdfe2591e0ae2581fd4e1dc530ee165d964e07a1317df59dcfadafbbabcdaf1a1ceda1359d9d9e19269d9d76163d6936ff5d66b36d5d60fd588d5a02b4fd53f521ed4a0e108d3d7c4ecd2f2f7e6d2df40cfd277d193d1d3b3b4cf097fc5ccd35fddcb650cfacb5bca6fcaad8994ca6240ceca4a2773c9dcc0d1c892c33ec7524398c688fd4fc6446f98c60e059fc4fce27dc4b9451ac4476d03c3a3c821c2ec6b33c2765c4dc23d42a8c194e057c18317a7bfaf091bbeae75cfbe4fd587be389abebdc06d85bd79160cbc7a7f75ba95a499ba72ac8bb97f67e5b8f16927
  | 7, 7 => 0xffa47019fecddf3bfdfd1678fa16b9e9f995bff5f96b7769f91d3824f910d293f63bef3ff513bbabf377d9c8f2c8f493f2c8ac3ef2142e80f0f13330f0f01bfbf0e2ae38f01d488eeffcd755ef963df4ef1d8f74
  | 8, 0 => 0xffa47019ef1d8f74d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a6db6515a2731a4ea17fd5a89ea5623e9629d1cc91edaff88a8e20287d93125077c76deb6b3ea21163fab46e635d6ed154c670e04900c2cb45cf79b544996c483b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d24
  | 9, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa0155540001555400015554000155540002828282800000000280028000000000044444444000000004400440000000000aa00aa00aa00aa00000000000000000154000001540000015400000154000002a2a2a2200000000282828000000000055555555555555550000000000000000
  | 0, 1 => 0xa0a0a000a0a0a000a0a0a000a0a0a00155400001540000015540000154000002828000000000000282800000000000050005000000000005000500000000000a8a8a88800000000a8a8a8880000000141414141414141414141414141414142828280000000000282828000000000044444444000000004444444400000000
  | 0, 2 => 0xa8a8a888a8a8a888a8a8a888a8a8a88800000001555555555555555555555556a802a802a802a802a802a800000000044444444444444444444444444444444a8a88888a0a00000a8a88888a0a0000141414140000000014141414000000002aaaaaaa800000002aaaaaaa8000000054545444545454445050500050505000
  | 0, 3 => 0x8888888888008800888888888800880000000000000000015555555555555556aa800002aa800002aa800002aa8000050005000500050005000500050005000a0a0a0a0a0a0a0a0a000a000a000a00111111111111111111001100110011002a222a222a222a222a222a222a222a2250500000505000005050000050500000
  | 0, 4 => 0xaaaaaaaaaaaa0000000000000000000151515150000000014141414000000002aaaaaaaaa802a80000000000000000000000000555555555555555500000000aaaa0000aaaa0000aa000000aa00000111111111111111100000000000000002aaa80002a8000002aaa80002a80000055005500000000005500550000000000
  | 0, 5 => 0xaaaaaaaa00000000000000000000000000000001555555540000000155555556a802a802a8000002a802a802a80000055550000555500000000000000000000aa00a000aa00a000a000a000a000a00154000155540001555400015554000156aaa8000000000002aaa80000000000005050505050505050505050505050505
  | 0, 6 => 0xaaaaaaaa00000000aa00aa000000000155555554000000000000000155555556a2a2a2a000000002a2a2a2a0000000055550000555500005050000050500000aa00aa00aa00aa00a000a00000000001401540154015401540154015401540148888888888888888888888888888888d5550000555500005555000000000000
  | 0, 7 => 0xaaaa0000aaaa0000aaaaaaaaaaab41414141414141414141414000000002a222a22000000002a222a220000000055005500550055005000500050005000aaaaaaaa00000000aaaa000000000001111111110101010111111111010101002828282aaaaaaaa82828282aaaaaaaad5005000550050005500500055005000
  | 0, 8 => 0xaaaa0000aaaa0000aaaa0000aaab4141410141414101414141014141410002a802a802a802a802a802a802a802ac4444444444444444444444400000000aaaaa0a0aaaa0000aaaaa0a0aaaa000111111111010101010101010101010102a802a80002a802aaa802a80002a802ad5005000550000005500500055000000
  | 0, 9 => 0x8888888800000000808080800000000155555554000000014141414000000002aaaaaa2000000002aaaaaa2000000004444444400000000000000000000000000aa00aa00aa00aaaa00aa00aa00aa0111111111010000011111111101000002222222222222222202020202020202050505050505050500000000000000000
  | 0, 10 => 0x8888888800000000888888888888888941014101410141014101410141014102aa222222a8000002aa222222a80000055550000555500000000555500005555aaaaa0a0aaaaa0a0000000000000000155540001540000015554000000000002828280028282800282800002828000050505000505000005050500050500000
  | 0, 11 => 0xaa00aaaa00aa0000aa00aaaa00aa0155111111551111115511111155111112aa800002aa800002a8000002a800000555555555500000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa155540001555400015400000000000002222222222002200000000000000000050505050505050500505050505050505
  | 0, 12 => 0xaaaaaa00aaaaaa00000000000000000155555400000000015555540000000002a2a2a2a2a2a2a2a00000000000000005555555555555555555500005555000088888888808080808888888800000000015401555555555401540155555555562222222000000002aaaaaaaaaaaaaaa80000000555555550000555555555555
  | 0, 13 => 0x8888888888888888888800008888000155511111555111115551111155511110282828282828282a8282828282828285544444400000000554444440000000000aa0aaa00aa0aaa00aa0aaa00aa0aab414141414140000141414141414000002828282a828282802828282a828282800550055005500555555555555555555
  | 0, 14 => 0xa0a0a0a00a0a0a0aa0a0a0a00a0a0a0a01555554015555540155555401555556aaaaaa22aaaaaa2000000000000000000000000005500555555555555555555aaaaaaaa00000000aa0000000000000111111110000000015555555400000002aaaaaaa80000000280028000000000055005500550055005500000055000000
  | 0, 15 => 0x22222222222222220000000000000001555555555555555541414140000000028282828000000000000000000000000555555005555550055555500555555000a0a0aaa0a0a0aaa0a0a0aaa0a0a0aaa01555400015554000155540001555402222222222000000222222222200000005550555055505550555055505550555
  | 1, 0 => 0xa0a0a0a0a0a0a0a0a000a0000000000111111111555555551111111155555554282828282aa82aa8282828282aa82aad55555555555555555005500000000008888888888880000888888888888000000000000000155555555555555555556aaaaaaaaaaaaaaaaaaaaaaa8000000055555555550055005555555555005500
  | 1, 1 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000151115111111111115111511111111112aaa8282aaaa8282aaaa8282aaaa8282850500000505000005050000050500002222222200000000222222220000000155555555555555554141414141414142aaaaaaaaaaaaaaaaa802a802a802a8055555050555550505555505055555050
  | 1, 2 => 0xaaaaaaaa00000000aa00aa00000155540001555400014140000141402828282828282828282aaaa8282aaaa80550055005555550055005500555555a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a9540154015401540154000000000000000000000000000002aaaaaaaaaaa800050505050555555555050505055555555
  | 1, 3 => 0xaa00aa00aa00ab555400015554015555540001555401562222222222222222aaaaaaaaaaaaaaad555555550505050555555555050505000aa00aa00aa00aa00aa00aaaaaaaaab55555555554155400000000000000002aaa80002aaa80002aaa802aaaaa802ad5555500555555005555000055550000
  | 1, 4 => 0xaaaaaaaa00000000aaaaaaaaaaaaaaaa00000000000000015555555400000002aaa8002aaaa8002aaaa8002aaaa8002d5554444555544445555444455554444aa88aa88aa88aa88aa88aa88aa88aa8941414141400140014141414140014002828282800000000282800000000000044444444545454544444444454545454
  | 1, 5 => 0xaaaa0000aaaa0000aaaa000000015510000155100001551000015510000222222222aaaaaaa800000000000000055505550555055505500550055005500aa00aa00aa008800aa00aa00aa00880014141414141414141414141400000002aaaaaaa800000002aaaaaaa8282828280550055005500550555055505550555
  | 1, 6 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000001555400000000000155540002aa82aa82aa82aa82aa82aa82aa82aa8555500005555000055555555555555550000000000000000aaaa0000aaaa0001555555555555555554000001540000000000000002a802a80000000002a802ad0505050505050505050000050500000
  | 1, 7 => 0x8888888888888888a8a8a8a8a8a8a8a8000155540001555555555555555555562222222222222222aaaaaaaa222222205050505000000000505050500000000000aaaaa000aaaaa000aaaaa000aaaab5401540154015401540154015555555682828282aa82aa8282828282aa82aa854544444444444445454444444444444
  | 1, 8 => 0x88888888888888888a8a8a8a8a8a8a8b55555511555555115555551155555512aaaaaaaaaaaaaaa80002aaa80002aaa80005555000055550000000000000000aa00aa00aa00aa00aa008800aa00880155555555555555540000000001540156828282828282828282828002828280000000000050505050000000005050505
  | 1, 9 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a000a0011111111000000001111000000000000000000002aaaaaaa802a802aaaaaaaaad0505050505050505000000050000000a0a0a0a0a080a080a0a0a0a0a080a08155515550000000015551555000000002a802a802a8000002a8000002a80000055555555550055005500550055005500
  | 1, 10 => 0xa000a000a000a000a000a000a000b41414141414141414101410141014102222222222222222000022220000222255555555500050005555555550005000222222222020202022222222202020215555555401540155555555540154015402a802a80000000002a802a8000000055545554555455540000000000000000
  | 1, 11 => 0xaa888888aa888888888888888888888911111111115511551111111111551156aaa00002aaa00002aaa00002aaa0000444444445555444444444444555544440000aaaa0000aa000000aaaa0000aa0141414141415541554141414141554156aaaaaaaaa8000002aaaaaaaaa80000044444444444444444455445544554455
  | 1, 12 => 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaab5511511155115111551151115511511282828282aaaaaaaa82828282828282855555555555555555050000050500000aaaa0000aaaa0000a8a80000a8a8000155111111551111100000000000000002aaaaaaa80808080aaaaaaaa80808080d5555500555500005555550055550000
  | 1, 13 => 0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a1515111115151111151511111515111122222222222222220000000022222222540054005400540054005400540054000000aaaa0000aaaa0000aa000000aa0155415401554154015541540155415402aa828282aa82828282828282828282800000000505050500000000050505050
  | 1, 14 => 0xaaaa0000aaaa0000aaa00000aaa0000111111111111111111111111155555556aaaaaaaaa802a802aaaaaaa8000000044444444004400444444444400440044a0a0a0a080808080a0a0a0a080808081555555554141414155555554000000000808080aaaaaaaa80808080aaaaaaaac4444444555555555555555555555555
  | 1, 15 => 0xaa000000aa000000aa000000ab555555541414141555555554141414148888888888880000888888888888000505050505555505050505050555550500000aaaa0000aaaa00aaaaaa00aaaaaa04044444040444440404444404044446aaaaaaa800000002aa82aa80000000050505050505050505050505040404040
  | 2, 0 => 0x8888888888888888080808080808080941414141414000014140000141400002aa82aa8000000002aa82aa80000000000000000000000000505050505050505000000000000000000000000aaaaaaab555555555555111000000000000000028282828282828282aaaaaaaaaaaaaaa80000000000000005050505050505050
  | 2, 1 => 0xaa000000aa000000aa000000aa015541554154015401554155415401540222222222aaaaaaaa222222222222222555555555555555505050505050505050a0a0a0a0a0a0a0a00000000000000014141414141400001414141400000000222222222aaaaaaa800000002aaaaaaad4544444545444445050000050500000
  | 2, 2 => 0xa0a0a0a0a0a00000a0a0a0a0a0a0001414141400000000141414141414141428282828282828002828282828282800505050500000505050505050000050500a0a0a0a0a0a0a0a0a0a0a0aaaaaaaab55540001555400015554000141400002aaaaaaaaaaaaa80000000000000000055005555550055555500555555005555
  | 2, 3 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a014141400141414001414140014141402aaa80002aaa800028000000280000004444444444444444554455445544554400000000aaaaaaaa00000000a0a0a0a154015401540154015401540110011002aaaaaaa800000002a2a2a2a0000000055444444444444445544444444444444
  | 2, 4 => 0xaaaa0000aaa00000aaaa0000aaa0000151115111511151100000000000000000888888888888888888008800880088055005000550050005500000055000000aa888888aa888888aa000000aa00000155555555555400015554000155540002828282828282828282aa82aa82aa82ad5555555000000005555555500550055
  | 2, 5 => 0xaa00aa00aa00aa00aa0aaa0aaa0aaa0b11111111111111110101010000000002828282828a8a8a8a828282828a8a8a8d5555555505050505050505050505050aaaaaaaa00000000aa88aa880000000141414140014001414141414001400142aaa80002aaa80002aaa80002a80000055445544000000005544554400000000
  | 2, 6 => 0x222222220000000000000000000000001414141410101010141414141010101282aa82aa82aa82aa82aa82aa82aa82a8050005000500050005000500050005000000000a8a8a8a800000000a8a8a8a951111111511111115111111151111112aaaaaaaaaaaaaaa800000002aaaaaaa80000000555555550000000000000000
  | 2, 7 => 0xaaa00000aaa00000aaa00000aaa1555555540000000111111110000000008888888888888888808080808080808555555555050505000000000000000000a0a0a0a2a2a2a2a0a0a0a0a2a2a2a2b55555555540000015555555400000002aaaaaaa800000002aaaaa800000000011111111111111111111111100000000
  | 2, 8 => 0xa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ab111111101010101111111110101010100088888800888888008888880088888d4445444544454444444444444444444a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaab41414141400000014141414140000000282828282828282828280000282800044444444454545454444444445454545
  | 2, 9 => 0xaaaa888800000000aaaa88880000000155555555555555540154015401540156aaaaaaa80002aaaaaaaaaaa80002aaa80550000005500000055000000550000aaaaaaaaaaaaaaaa88888888888888880001414000014140000141400001414002a802a802a802a800000000000000000000000555555550505050555555555
  | 2, 10 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaab551155115511551000000000000000022a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2d5055505550555055505550555055505aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a1555555551111111155555555111111100000282800002828000028280000282d4540000545400005454000054540000
  | 2, 11 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa01540110015401100154011001540110028282aaaa8282aaaa8282aaaa8282aaad55500000000000000000000000000000000aaaaaaaaaaaa0000aaaaaaaaaaab55555555555555555554000000000002aaaaaaaaaaaaaaaaaaaa2222aaaa22254545454444444445454545444444444
  | 2, 12 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa155555555555555555555555541414142aaaaa802aaaaa802a802a802a802a8055555550555555505555555055555550aaaaa0a0aaaaa0a0aaaa0000aaaa000000000000000000004444444444444446a802a802a802a80220022002200220055555555555555555555555555005500
  | 2, 13 => 0x202020202020202020202020202020355555555555511115555555555551112a802a80280028002a802a802800280005000500050005000500050005000500a0a08080a0a08080a0a08080a0a0808111551155115511551155115511551156aaaaaaaaaaaaaaaaaa82aa82aa82aa855545554555455545554555455545554
  | 2, 14 => 0xa0000000a0000000a0000000a000000155555555555555555555555511111112aaaaaaaa2222222000000000000000055555555555555005555555555555500aa00aa00aa00aa00aaaaaaaaaaaaaaab55555555111111111111111111111112aaaa2222aaaa222222222222222222250505050505050504040404040404040
  | 2, 15 => 0xaaaa000088880000aaaa00008888000000000000444444440000000044444446aaaaaaaaa2a2a2a2aaaaaaaaa2a2a2a50500000505000000000000000000000aa00000000000000aa0000000000000000004444000044440000444400004446aaaaaaaaaaaaaaaaa2a2a2a2a2a2a2a55555050555550505050505050505050
  | 3, 0 => 0x151515151515151511111111111111112a8000002a800000000000000000000055554444444444445555444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x440410002000040b078010000e0602000802068301000500008160a0020000409040010000603804008000301408034
  | 5, 0, 0 => 0x44302b0a001400111502828005000a40e141409d4000603898280050004404090a001400061002828255000900c070505140011118280622500084400a0f8014001e0887438145000440c1b0d00d40e0209034100060004404190c001400110105c1e005000580c1505051400060384c24005
  | 5, 0, 1 => 0x180e3a1c801400111c0600022500044701804001400210384810005000186e141400d400060382828365000440c1b018894220206830280060001c6a340a00140006050cc282f5000440c320a001400290382862275000c00e120a0bd40002078505c005000a45a0a0400142202050b006226
  | 5, 0, 2 => 0x180e0b05001400060382410005088081a1c0a0018001d0e0505c005000180e1221001400110e8643800500018820a0a0014001120060280050001c14141f8bd40030038f8282f5000186e0a0200d40006038f424005000186e0a1880d40037118282803500018243c040014003b03848282c5
  | 5, 0, 3 => 0x440c4b05051400071184810005000180e12250014001e0301c243a50001840120a09540011038d092485000dc14142380d40c0706830100060004404460a001400110103c0022500044040f0400140029050508a275000c00e0a220bd4000603814100050010c0e0d04001400061b86c28035
  | 5, 0, 4 => 0x18aa0709001400110382828545000440e182988940006100283e2550001824330a0bd4005203828282f50004404510a001400110114028005000440e3424089400061b81428035000180e122780140007270d028485000447018188014004d0102828005000c00e0a1793140012041148e005
  | 5, 0, 5 => 0x18400a12965400110703028005000180e1204095400110105c14005000440c070a16140007040e48e00500044040f188014003b0382858225000180e05020014003b03828102c5000180e122b801400061b82828035000180e352b00140030038285e225000380e12040014003003828102f5
  | 5, 0, 6 => 0x180e1231801400061002810255000c00e0a188bd4000605050c42550004470180a0014000603848285c5001840c07090014003003850502f50001c1414300b14000605050be00500044bc020780140030038481000500044ba1c0a0014002903828285c5000440c142d801400072d028282f5
  | 5, 0, 7 => 0x440c0736851400063601c240050004430143580140029039a828275000180e14348014001d0384810005001a00c37050514001101028ce225000780c070915d4001e038481047500198040a04001400211002828255000440c3c0a1954006403848102c5000180e081c80140006100284a225
  | 5, 0, 8 => 0xc00e0a0a0bd4001e0301c10395000180e0b0780140006039dc28005000182433040014001107850ec005001843c0603849400110102828755001d00c200505140030050508a2f500018e60a0a00d400720301c240050001814710a00d4001138028de2c500044dc1d0e001400110103c28005
  | 5, 0, 9 => 0xc02a0a0a0bd40006039f8107d50001c243a238014001e390180e125001f0041204001400110301c20005000782202078514001101050f6005000186e0a0d00d4001105050f4005000180e123c801400110e850f0005
  | 6, 0, 0 => 0x440c020785000c000881c143a238018000603a10141417b044040a0a00058037000440e0a4191c00c00088185a6a0a0018001103028de450030003c11390180e0a600044f8020785000c00410440c0705051800061d9c01414003001020603828282f6000180e370905000c0040018400a0f801800110301c0a140030002206038a0007f6
  | 6, 0, 1 => 0x440c070921800c000301c1e14170018001e0881c460a0a30000e141411c5c006088180e0a1600c44e00089901414228b18001103224143101b000220603a28286560004512230505006c0008a200e1800089800110e81c38140030002c810301c141460004510070c02000c00088180e870a00180007052188e2e0030002206038510a006
  | 6, 0, 2 => 0xc20050504aa110301c1a0c0a001c001103248141400300122110301c1414600078220a0a1148ec00089b83a0705001800110e82838140030004207050505c0060004442200505000c00088180e900a0018008f1481cd414003000220603a3814006000440c1b0a00006c0008a340e144600180006038d428280030000c070522c5c006
  | 6, 0, 3 => 0x180e12040e400c00088180e0a13889800110301c14144d30000c07051c428006000440c07050204ec0008854141423801800114c81c141400300022980102828006000180e0a0a25c00c00088c00e0a0a001800061481c24080030000c3b050508a006000440e0a0a25800c00088180e144a801800110302828940030002207498d028006
  | 6, 0, 4 => 0x78220603a8828c00030ec0ea10a001800110388c241400300022060382940006000440c0a0a27c06c0008a780e0a0a0018009d0881c1447003001380603848002260001c1431238b800c000881c14340a0018009c0301c24080030000c0a1e0505c006000440c0a4191400c000301cfc120a0bd8001103028289b003000221d050508a006
  | 6, 0, 5 => 0x29c3c060384828c00088180e1455001800a90301c141400300000060384874005000440c890d85006c000f0440c070908980011030e028280030003c110301c24086000440c0a0a2a000c00088482845238018000603848002f26300022060384c140060029d4c060382828c0008a940e0a0a001800115228c040a0030000c073982828006
  | 6, 0, 6 => 0x440c2d050504ec00088180e1f1400180011032c8141401b0000c200505162006000440c075800044c29038081414000bdc00110301d60080030002207050515e0060004548ae0382800c00088180e0a002b580011032b038140030000c890384810006000180e120400058c0008819560a0a001800800301c24080030003c110301c36146
  | 6, 0, 7 => 0x440e0a0a2ec00c0008819740a0a0018000603ae4282e003000220603ae024006002743c110301c50c00089900e0a0a0b1800060380824080030000c071aa2828006002dc0e0a0a2d800c0008818700a1880180011032d4381400300102060a828282f6000180e90430b800c00088180e311c8018001e08818bc0705300168115981c14146
  | 6, 0, 8 => 0x88180e0d0e05000e000f0440c075f829800113e00828280030017c113201c14146000440c071f0c400c005e8440c07050018000603851782e00300022060386450006000440c07350c400c000881c1447001fd800061d81c141400300022060e87028006000440cb50a1e000c000f0440e0a0a11d80006038289c490030011e290382828276
  | 6, 0, 9 => 0x446007050505ec0008819860a0a001800110301c14531130000c07090005e226000180e0a430b800c000301d203117001800113802828001630000c3003828282f6000180e12040005ec00088c02a0a0a001800110301c141461300022062f01c24006000440c076085000c00088740e0a0a001800060384828c0003000226403828de2c6
  | 6, 0, 10 => 0x440e120a11c00c0008818143c2480180c0701048280017b80022060391050006000440cc90505000c000301c144e00089800071a82828470030000cc81002828006000180e14140b800c00088180e0a6380180006038289c080030000c3b03828de006000458c020505000c000881c141462b118000603a402414003000220e0384828006
  | 6, 0, 11 => 0x440c072305000c00030ec0e0a0a0b1800115a874381400300022210382810006000440c076605000c000301d141417121800110301c1e00113000220603a883e006000440e282380044c00088180ecb0a001800110301c1e080030002207040a08e0060019076070505058c00089f0040a18801800066501c14140030000c071a87028006
  | 6, 0, 12 => 0x440c0a1e02000c000f0180e0a040b98000a0a1148e2e0030013a110301c14006000440c070534c00c00030289c3c0a001800d20302828d100300022880386062006000440c0705051a0c00088180ecf0a0018000711828282e003000220603850502760001876070533800c00088ec0e0a0a0b1800060382828cd00300022210382800226
  | 6, 0, 13 => 0x440c071e82800c000f0440c07480518000603880141412b001b2290382828006002000c200500044c00088180e0a6c001800110307028d7003000220603b5828006002000c200502000c00088180e120a09580011038288ed50030002206050f000226003500c070905000c000f0180e0a1708980011038507247003001000605050c4006
  | 6, 0, 14 => 0x440e340a00090c00268180e0a0a0018000603a88282e00300022071f0508e00600045ba070505000c00088180e0a6e0018009c0301c2431003000220705051b6006000440e6a0a11c00c00408180e120a0bd8001e088c00e0a0a30014806038d4140060020042200505000c00088180e0a1889d800110301db4140030003c060384810006
  | 6, 0, 15 => 0x440ee30505000c00088180e510a001800110301ca0140030440c070102800e27000180e1b0a0b800c00089f0bc02050018009d0f0440e0a23b001c20603828280060001d2014238b800c000301c242e0008980011700081414003000220603829be006000782207050d028c00088180e0a6f0018000603848102e00300022060386850006
  | 6, 1, 0 => 0x180e0a090e800c00088180e4914001800110302866140030000c5e038285c006000180e0a043a000c00088180eb018801800111801c2414003001ce110301d14146000440ce60382800c000881c320a238018001103860280029b0003c110301c14146000440c077285000c00088180ee40a121800060384830080030003c110301c24316
  | 6, 1, 1 => 0x440c074512490c00088180ebc00089800110382828eb0030002207090d028006003640c070905000c00088180e085e0018001e088180e0a37b00022ea0102828006000440c077485000c110380824180a001c0006038dc1400113000220705390282c6000180e370502000c0008818d41422801800110301c141f12b00022071182834006
  | 6, 1, 2 => 0x797a110301c14c000301d144e0a121800110301d16280030000c07050b9da006000780c3b0382828c1103008140001889c00110306414450030180e120c050002f7000180e4e0a0a000c00088180e120a001800110328dd80a0030010206038f8282f6000c00e0a0a0005ec000f0440cb50e051800110382888470030000e0a0a11c5c006
  | 6, 1, 3 => 0x7822060382874c000301c1414170958009c03848284700300022060386c34006000ec0e0a0a00058c0008818400a0a0958001e088180e0a41b000220603a289022600078221d0382828c00088180e1237801800110301d14082430000c07090c4002f6000440c077707000c00088840e14140018001103828284713b000220603a4cac006
  | 6, 1, 4 => 0x44cc020505000c00088180e0f1880180011051148e001130002207188a08e0060004414082291c00c00088187814140018001e0301c2828173000226403848282c6000440e230500044c000881c460a04001800111801c7c1400300022060385072006000180e0a270c400c000f0180e0a430b98001144060284500300022067787028006
  | 6, 1, 5 => 0xe120411c00a00088740e120a001800110301c7c140030002207580508e006000440c073505000c000881814142289d800110322878142430002207798508e006003c80c070905000c00088180e1705001800810301c144417b0000c0705051e2006000444207050c400c00780440c0705001800800308028280030003c110384828476
  | 6, 1, 6 => 0x2743c110301c14c000301d201417001800110301df0140030002206050f062006000780c07050c45cc0008bdc0e0a0a001800110301c14f6003001ea0603828282f6000440c0a7a11400c000301c248617001822060102818140038002206038284a596000440c705805000c00000186e0a0a00d400110301c243a00300022060384906006
  | 6, 1, 7 => 0x440c07053f400c00088180efc0a001800110302834450030002206580508a006000440e0a0a3ec00c00089f0040a0a001822200102830140038002207051248e006000440c07053e800c00088180e1905001800111801c14440030006007050505c006000440c075100044c0040018400a18801800067c81c1414003000220603a8810006
  | 6, 1, 8 => 0x2040c07050bc98c00088180e14821218000603828290317b0000c070902050006000440c070505204c000301c1414170018009d088180e1200300202110301e00146000180e120a0bc06c000880814147f80180007090508e0017b0000c07090c45c006003f80c07040a000c000301c6e141400180011031540e0a0030000c07052805c006
  | 6, 1, 9 => 0x440c07050504ec000301c6e0a188018001e088180e0a3fb00022060382a12006000180e0a378b800c000881c148b23801800110383c284700300022060382a10006000180e7e0902000c00088180e861400180006038285c0056b0002206038a20e006000440cb50c87000c00088180f060a001800068281c14080030000e0a270508e006
  | 6, 1, 10 => 0x440c070543400c0040080141423801800110388c28280030003c06038d41414600044143c0a11c00c000f01c1414238b98000610028280012b000220603852190b6000440c078505000c00089f014143b0018006403828282e1630000c070903010006002700c070905000c000890c0e180a001800110301c62bc0030000cb50e0505c006
  | 6, 1, 11 => 0x2040c07050205ec00088180e8a18921800110301d6014003001380603850720060001a1c070902000c000301c143a17001800110304866140030000c070520c5c006000782206038a044c000e81c141417001800110301c24003fb000222d050508e0060007822060382050c0008850504523801800112901c14140030003c110301c24146
  | 6, 1, 12 => 0x4414312291c00c000f0440c070a0e580000088e03014002800220603852260060004624070505000c00088180e0a0a44580007090508e2e003000220603828ce22600046200a0a43c00c06038481814000bdc00110388c14310030000c074504810006000180e370d85000c000880814140019d800810301c142f113000cc060382810006
  | 6, 1, 13 => 0x180e932705000c00088c00e0a00089800000301c10390028000c070505236006000440d1a0505000c00088c00e0a040018009c0301c243a0030000c078c82828006000440d180382800c001481c1414178b1800110301d20001130002206038522e006000440c074802000c00088180f160a001800110301e2a1400300022078a0508e006
  | 6, 1, 14 => 0x440c079085000c000881a1c0c0a001800160301c241400300240060382828006000180e0a2705000c000881a3e1c0a0018001e0301d20141730000e0a090208e006000440c5e038a000c000881c28bc23801800110301c291e00300022070547428006000180e120a0005ec000f0440c071f0518009d0301c142e00300022068e01c14006
  | 6, 1, 15 => 0x440e8a0a11c90c0008828683c0a001800061b82828450030000c070a0e4002f6000180e120411400c000f044f80205051800111081c14140030003c110301c320a6000440c0705050b8c000301c14dc17001800110301c1e1400300022070a0a08e0060018422060382800c00088180f2305001800119101c14141630002207052188e006
  | 6, 2, 0 => 0x1a50070905000c0008c9c0e0a0a001800810301c24080030010006100282800600044c807050b044c000301c142e001fd800f50308014140030002206038280126600044c8070502058c000f0440c07051118001e0301c14141730013a1e088180e126000440c070549400c000301dca1417001800110349014140030440c020903028007
  | 6, 2, 1 => 0x440d2f0505000c00088180e1297001800110301e5a140030000c0796048280060001a56070505000c0000044040f0a0014000603a4028e800300022060382828756000440c079505000c000f0440c070515d800113e0082414003000220603864240060007822070511c44c0008ca40e0a0a00180006038f8280017b0003c110382810476
  | 6, 2, 2 => 0x440c074821800c000301c502e00089800110301cfc1424300022020c07028006000180e08140b800c000888c141422801800110301cfc143eb000220603cc814006000440c070911000c000301c141498cc18000603848282e0030003c9c0301c24146002040c070a0a05ec00088740e0a00089800110e81c140800300022060382800e26
  | 6, 2, 3 => 0x44bc070511c00c00000780c07090214000603850722e0030002206038526c006003f80c070502000c00088c00e141400180011034d429340030003c110301de6146002040c07050c45ec00440180e120400180011031b00e0a0030002207013b814006000180e0a0a4cc00c000881c2447000898001e088180e311430002207090208e006
  | 6, 2, 4 => 0x440c071f11000c00088180e149d8018001e088180e0a24b00274060382828006000180e3e0a0b800c00088c00e0a18801800110301c28280030003c110301e2c146000440c070521800c00088180e9018801801390301c141400300022060382a70006000440c07510504ac00088185a0a41801800110301c14009bb00022060385178006
  | 6, 2, 5 => 0x4414142291c00c003e008141417001800110301c153d0030000c070c8285c006000780c070513828c000881c460a0a001800060393828002430003c0603848282f608818301c0a00006e00088180e8a0a1218000603828fc1417b0013a1e0301c142e60007822068e01c14c000301c14081c80180011390180e0a0030000c0709050013c6
  | 6, 2, 6 => 0x440c071d0a000c00038281047170018007c0301c24080030002207050527e006000180e0a220b800c004081c1414238bd8001e088840e0a0a30000c07090527c0060007822060382916c000f0440c07078518001e0881c282823b000003003828282f5000440c070a1ec00c0030878220603829800110301c2449003000226403850502c6
  | 6, 2, 7 => 0x4442070905000c00088180e1245801800110301e8414003001fc0603851780060029c0c070905000c000881d2014238018001e40018400a0a30000c07054245c006000782207050c48ec0008818142b0a0018001103210141401b00022060385282006000180e4e0905000c00038288e2e000898000603a18502e00300022060382a80006
  | 6, 2, 8 => 0x2000c200905000c000881c2431238018009d088180e280030002206038e400226000440c070551400c0008819d41c0a0018001e0301c24141730000c07054345c006000440c07040e400c000301c622817001800110701c141400300022062f01c14006000440c070551000c0008808140f0a001800110301e86140030000c070905178006
  | 6, 2, 9 => 0x180e901700044c000f0180e0a090218000603a40102e0030003c110301c28bc6000180e120400090c000301c2408001f5800110301c7c0011300022060385c1e006000440c071f02000c00088180ebf0500180006038289c4f003000220603d1c28006000180e141caf000c00088180f4614001800110382828470030000c07798505c006
  | 6, 2, 10 => 0x44f8020500044c000301c1414a4001800113e00814080030003c110301c28286000440c070485000c000f0440c0705219800060384828009830000c07051245c006
  | 7, 0, 0 => 0x440c07051f82800700078220603828301470007822060382a96147000191207050505c007000440c070505294007000440cb50382800227000440e0a0e0508e007000440c070505001497000180e0a0a0b8002c7002000c07050505c007000440c070c05000487002d03c110301c141470020022061002828007000454c06038282800700001020603828282f6000440cb50382810007
  | 7, 0, 1 => 0x440c200102828007000440c0a0a115a2007000440c0a0a5388a00700000220603a4028006000003c110301c143160023c0c290382828007000440e0a0a1148e007000440e0a0c050002c7000000c07050b8002260004548065181c14007000440c0745028284870007822060384828007000000c07050205c00600045100603828620070053422060382828007000440c070505298007
  | 7, 0, 2 => 0x440e020506028007000440c07a802828007000440c070906028007000440c070952c28007000440c070505001307000440c0a0e0508a007000440c070505162007000180e20050505c0070000022300382828006000440c077702828007000440c070500090227000440c07090505c007000440c070502000487000469e060382828007000440c070503028007000180e02050505c007
  | 7, 0, 3 => 0x440c070504810007000440c07050516c007005482207050508e007000440c070528828007000440c07050518a007000440c071b82828007000440d0e0382828007000440e8a050d0280070000022060384862006000440c0705052a2007000180e0a0a0b8002f7000440c0705051d0007000440c0749a2828007000791e110301c14147000002207050d028006002042207050508e007
  | 7, 0, 4 => 0x440c290382810007000440c0705554280070023c22060384828007000458c060382828007000440cc80382828007088180e020504828008000440d540382828007000440c070506c2800700044c8060385050007000440c890382834007000440c07050500053700044f80603850500070040422060382828007000440c070504800227000440c074502828007000440d530382828007
  | 7, 0, 5 => 0x27022060382800227000440c0705051a2007000003c110382828476000440c073802828007002702206038281000700044c806038286200700044f8060382862007000440c07498702800700000226403828282c6000462007050508e007000440c070505001567000440c070a0a000037000451007050508e007000440c2903828002270000022065a87028006000440e93050508e007
  | 7, 0, 6 => 0x440c0705020002c700200220603828100070029c3c110301c14147000000c07052185c006000440c07ac02828007000440c07050c400037000440cb5038505000700000221d0382828006000440c07050005e4c7000780c07050505c007000440c070507028007000440d570382828007000440c070540028007000000c3b0382828006088180e0a0c05000038002dc0c07050505c007
  | 7, 0, 7 => 0x440cb3038282800700200222103828280070023c2206039a828007000002207090508e006000440c07050508a007000440c0705052b6007000000c070a0a05c006000440c890382800227000440d5a038282800700046b2060382828007000440c0705050f0007000440c0705000582270020022060382800227000451006050508a0070020422300382828007000440c890382810007
  | 7, 0, 8 => 0x440c0705050015c7000013a110301c14006000440c077702830007000440c070a0a0010b700045c0060382828007000000c07050c45c0060007822a60301c141470020422060382828007000440c0701028002270007822060382828287000440c070102810007000440c070a0a000487000440c0a0a1166800700045480603a4c14007000180e0a0c0505c007000180e0aa58505c007
  | 7, 0, 9 => 0x4548060385050007000440c073f04828007088180e0205050002f8000440f5d050508e007000440cea0382828007000440d05038282800700044c8063802828007000440c070905050007000440c07480282800700044c807050508e00700044f807050508e007000440c07050005e227003f822060385050007000440c0705020002f7000440c07050c400487000440c070505180007
  | 7, 0, 10 => 0x2702206038505000700000220603828007f60001912071b828280070058022060382828007000440c07450500048700046be06038282800700044c806050508a007000440c070903028007000440c07af02828007000440c0705048620070023c22060382828277000003c110301c14146000440c290385050007000440d1003828280070004510060382828007000440e0a0a11c00037
  | 7, 0, 11 => 0x204220603828282f70020022060385050007000440d0e0384828007000440c0705052c4007000000c071a828280060007822060382800227000000e0a0a11c5c006000440c0705052c2007000440c0a0a114000370007822060382810007000440cb50387028007000440c2903828620070035022060382828007004043c110301c141470007822065181c1414700078220603a2814147
  | 7, 0, 12 => 0x440c07050601000700046c80603828280070007822060382a0014700046c6060382828007000440c07050b800227000440ca30384828007000440e0a0a11c00487000440c074504828007000002206038a000226000440c07050205c0070000022060382050006000440cb5050702800700000220603848280060027022060382862007000440c07052182800700044cc060382828007
  | 7, 0, 13 => 0x44c8060382828007000440d68038282800700044f80603828280070036422060382828007088180e200506028008000180e0a0a0a05c0070059c22060382828007000440c07050d02800700598220603828280070007822060382828457000440d65038282800700000220603850720060020022060382862007000440c300382828007000440c070506000227000440c070105050007
  | 7, 0, 14 => 0x440c07ac04828007000440c07050513e007088180e0a0c050002f8000454807050508e0070007902110301c14147000440c0705051fe007000002206038f828006000440c07055ac28007000440c07ae82828007000002206039a828006000440c0701028620070007822065981c14147000440c0ab50508a007000440d690382828007000440e0a090508e007000440c070a0a0002f7
  | 7, 0, 15 => 0x20422060384828007000440c070a0a2d8007000440c07590282800700000227c010282800600044c80603828282c70000022060386414006000180e0a0a0b801307002702207050508e0070007aa4110301c14147000440c07050c4002f7000440c890386c28007000440c07090508a007000445207050508e007000013a1e088180e0a6000000c07480505c006000440c070505000037
  | 7, 1, 0 => 0x180e0a0a0b96c0070007822880301c14147000440c1d03828280070007822060385050007003c822060382828007002002207050508e00700078220603a4c14147000440ca30102828007000440c29050508a007005b822060382828007000000c07050505c006000440c07b682828007000440c070505000257000440c5e0382828007000180e0a0a0b9d0007000454806050508a007
  | 7, 1, 1 => 0x22060382828276000440c070505000677000440c070a0a05c007000440c07055a828007000440c070505000487000440c070a43050007000440c07052185c007002040c0705050002f70000022070511c00226000440c0705050007d7000002207050208e006000451a060385050007000194607050505c007000440c5e03808140070054822060384828007000180e8a050505c007
  | 7, 1, 2 => 0x456a1d0382828007003f8220603828280070004510060384828007002002206050508a007000440c07055c828007000440c07055c428007000440c074984828007000440c070c05050007000440c07a58505000700078220603828620070000138060384828006000440c0705052e0007000180e931a82828007000440c0705050010b7000440c0705052de007000440e02050508e007
  | 7, 1, 3 => 0x5d0220603828280070000000060384810005000440c07050526200700000220603ac028006000440c07050a000227000440c070506062007000440c070502050007005cc2206038282800700000220603bcc28006000440c070504828007000440c07050505e037000440e0a0a11c002f7000440c07050c45c007000003c110301c24146000002206038c450006002042206038f828007
  | 7, 1, 4 => 0x44c80705050002c7000440c074502892007000440c07bc0282800700204220603828880070007822640301c14147002040c07050505c00700078227c0301c14147000440c07055dc280070027022060382828007000440c070505072007003482206050508a007005d822060382828007000440c290382828007000440c070505001757000440c070539028007000180e0a0a1145c007
  | 7, 1, 5 => 0x22070a0a08e00600044f807010282800700044c806038482800700044f8060384828007000180e8a0513828007001a022060382828007000440c07bc82828007000180e90050505c007000000c0705138280060007822060382828037000782207050508e0070020022060382828007005480c07050505c007003d422060382828007000440c07050f828007000000c0709050002f6
  | 7, 1, 6 => 0x440c0709050000370027022060382874007002200c07050505c007000440e0aa58508e007000440c0705050017c7000180e93050505c007000440c07bd82828007000440c070102828007000440c0705052f40070000022210382828006000440c071a82828007000440c074502800227000440e0a0a11c5c0070000022060382916006000440c0745028100070000022060383c28006
  | 7, 1, 7 => 0x440c0705050ec007000000c07090505c006000180e0a430505c007000440c0705050006570005822060382828007000440cef038282800700548220603bcc28007005f4220603828280070007822060382828487000440c0705050002f7000440c070a0a1780070000100061002828006000002207050c48e006000440c070505206007000003c0603828282e6000440c070c07028007
  | 7, 1, 8 => 0x440d7f03828280070020422060382800227000440c070505208007000440c07053cc280070020422060382810007000440c0705052d80070007822060382824147000440c07480505c007000440c07050c450007000440e0a0a11e1e007000440c070905000487000440c0709050007d7000440c0705052fc007000440c070511400227000440c07050208a007002700c070504828007
  | 7, 1, 9 => 0x440c0745050500070004700060382828007000440c020505000037000440c07050505c00700044520705050002c70007938110301c141470000022060385050006000440c070505218007000002206038290c006000440c079602828007001f00c07050505c0070007822061481c1414700274220603828280070007822060382828007000000c0705048100060000022060385178006
  | 7, 1, 10 => 0x440c070505001817000440c070503c28007000440e0a0a0a08e00700018520705050002f7000003c110301c14226000440c0745028620070027022060384828007000003c110301c1408600000220a0a1148e006000440c070905072007000440e0a0a11c00c470000022071182828006000440c07aa85050007000180e0a09050002f7000440c29038482800700000220603a2828486
  | 7, 1, 11 => 0x180e0a090505c007000440c07050527c007000440c07050c48a00700204220603850500070000022062f01c14006002743c110301c14007000440c070560828007000440c07010482800700078220603828282f70000022060384800226000440c071682828007000440c070a0a08a0070000022060384810006000180e0a0a0b800487000440c0705050013c70007822060380814147
  | 7, 1, 12 => 0x440c070505178007002743c110301c14147002700c07050505c0070029c22060382828007088180e0a0a000580380020422060382862007000440c07051382800700044f8060383c28007000440e8a050508e007002002206038283e00700044f8060382800227000180e0a0a4c45c007005482206038505000700044f8060382810007000440c0709050002f7000002207050508e006
  | 7, 1, 13 => 0x440c07050505000700078220603828282e7000003c110301c282860039c22060382828007000440c074985050007
  | 8, 0, 0 => 0x88180e0a0a00090e000301c1414170018220603828280001b844c8060382828007089f00c070505000e00088180e120a0018001e088180e0a0a304510060382828007088180e930505000f52088180e0a0a001d02110301c14140038440c07050508a007088180e0a0e05000e110328c0e0a0a001c220603a28141400380022060382828006
  | 8, 0, 1 => 0x110301c141414001c001103828284700300022060382862006088180e0aa585000e110301c141417001c00110301c282800307822060382828007088180e0a0a0005ee110301c040a0a001c00110301c140011300022060382810006400440c070505000e9c088180e0a0a001c22061481c14140038440c070504828007
  | 9, 0, 0 => 0x22060382828006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c007f3c1f3fe03f803fe03f038000001e000000003019001c007f0000000000003c003f00000003de00ffffffc00000
  | 0, 1 => 0x3c7803de3c0000003fc03f00000003c000000000001e0000000033ffc003bc7883debc00000003de000000003339c0
  | 0, 2 => 0x3f7ef3fffe003fffffffff1c007f3c1f00003366f339f2003c0033f9fc03800003de80ffc0003fffc0003f7ec3de3c
  | 0, 3 => 0x663339f20000003fffff003c003fc03f000078001e3c03bc78801e3c003366f0193200337ef33ffe003c0003c03c
  | 0, 4 => 0xffff8000000003800003de80ffc07f000000003fffffffc0e03f803c003f003366c00000e000003fe03f1c00003c1f00
  | 0, 5 => 0xffc000000000003fffc0003f1c00003c1f3fe03f80000000000078001e3c03c000fc00ffe000003fe000fc43877c2143
  | 0, 6 => 0xffc0003c1f00ffc00000003f03800033ffc0e03f8003c03c1c007f001e00e043f8403e7cffcc990cc60de03f803fe000
  | 0, 7 => 0x1fc07fc01fff03bc7883de80000000333fc01c007f001e3cffc0003fe000003060b339f0fc7ffffc217f0000783c1e3f
  | 0, 8 => 0x1fc07fc01fc0003c7883debce3ff80c3e0c0003366f339c0e3bf803ffebf0030608318b01c3f80fc1f000000003c1e3f
  | 0, 9 => 0x31880ffc00003de80fc00003fffc0000000000000e3ff80fc1f3f0030003339f0003366c318b003bc78800000
  | 0, 10 => 0x3339f2003078831ebc0000003f39ffe03f80001fc0e3bff8800000e000003fe000003c7803c03c003c0003de3c
  | 0, 11 => 0xe3c07f03e0ff003366ff39ff003c003c003fffc0000000001fbc07bfc183e03f803c000000006600000003bc78bc2143
  | 0, 12 => 0xfc3fff000000fc00003fff0003bf7ec00000ffffffffe03f003060b339c0e3ffffc3e0ff0000003fffff003fffc01fff
  | 0, 13 => 0x3366f32032003f66fff9fffc438743debc0000003f39c0ffff87c3e1c003bc0003debcfc7c78bc217ce3ff80ffffff
  | 0, 14 => 0x3838743de83ffffffc3ffc0fc3fffc00000003f80ffffffffc0003c00000000003fffc0ffc000001e001c007f3c003f
  | 0, 15 => 0xffcc99000000ffffffc3de80038000000000fc3fff3fff3fffc387fc21c3fc3fff03ff000000003339f2ffff87ffe1c3
  | 1, 0 => 0x3bc78801e00003ffff339fffc7f87fc2143fffffffc1f000033003339f200007fffffffffffffffffc0ffc07f3fffff
  | 1, 1 => 0xffff803fffff003366f33ff2fc7f877fe17fe003803c2003ffc0000cc600ffffffc3debcfffffffc1f3fe3bff8bffebf
  | 1, 2 => 0x3fffc0003f1fc07fc01e80fc43877c3fc3e3ffffc3e0c003bf7ef3fffe1c007f3c00000000003fffff03bfffc3debf
  | 1, 3 => 0x3e0c0e03f80ffe03f003366fffffffffc78bffffce3ff80c3e0fffffc7f800000e03f803fe0fffc3fff3fe03f
  | 1, 4 => 0xffc0003fffff0000003fffc0e07f807fe07fe03fe6fff9ff1c337fff3fff03807803debc03800003c000003f7ef339fe
  | 1, 5 => 0x1fc07fc01fc00033003f203f003fffc000001fbc7fbc1f3f1c00663c1f3ffc43877c2140ffc0003fffc3e3ff80ffe1c3
  | 1, 6 => 0xe03fffffe03f003f8000003f1fbc7fbfdfbfe03f803fffff0000003fe03ffffffffc003f003f80c0000003bc7883c03c
  | 1, 7 => 0x3366f3fffe1fc07fffffff003366fffff2fc40003c2140ffc3ffc03fc01c007f3c1f3f03bc7f83debf003366f3f9f2
  | 1, 8 => 0x3366ff39f3fc3fffffffffffffffc01fc01fc07fc000001c007f3c193fffffffc0000003bc7883de3c000387400003
  | 1, 9 => 0x3bc7883debc000000332000003fffc3e0ff03bc7880003c03b07883debc1f80003fffc01c00003c003fffc07f3c1f3f
  | 1, 10 => 0xe0438040204003bc78831ebc003366c019c0ffc0783ffffcffcc180cc60cffff80ffffc0e3c00003e0c01fbf7fc00000
  | 1, 11 => 0x3366f339f2003fe6f339f2003f003fe03f003fe6f339ff1fc07f001fc003bff8c3debcffc0003fffff003366f3f9f2
  | 1, 12 => 0xfc43877fffff00337eff3fff03bfffc3debcffffffc3c03ce03f8033e03e003366c00000ffc0813fffc1fc3f803fff3f
  | 1, 13 => 0x3bc78bfdebf003f66f3f9fe003366c0003200007e301f3e1fc07fc01f001c3c7f3fdf3f03bc7883debc003c7880003c
  | 1, 14 => 0xe03f803fc03f003366f339ffffc07f3fffc0003300f339c003b06083deb0fffc78bfffc0fc7fffcc003f003fffffffff
  | 1, 15 => 0x3c000c000c0ffc3877fffc3ffcc800cc60d03bff883debf1fc07fc3ffc0ffc0990c0601ffc0003fdf8003bc7883deb0
  | 2, 0 => 0x3366f0214203bc0003c03c1f80003fdf800000003c214300000000003fffffe6c0000003bc78bfffff00000003debc
  | 2, 1 => 0x1c007f001f001f807f3fdfbf003ffff339f2fffffffc2143fc438740000003bc0003de80003fffc0003f003f66c3c03c
  | 2, 2 => 0xfc43803c214303800003debc03bc7803debc03807883de80fc43877c217fe03f803fe03cffffff0000001fc07ffc1fff
  | 2, 3 => 0x1fbc7f83debcfc03873c2103e03f8000003c003366ff3fff003fffc0003c1c007f3c1f32ffc00033ffc0003366ff39f2
  | 2, 4 => 0xe03c003fe03f00337ec00000ffcc990c060d0000783c003f003366fc003fffff803fe03f03bc7883fefcffc0003fffc0
  | 2, 5 => 0x1c007f3c3f7f003366c3188003bcf983debdfffc7883debcffc0003f3fc003bc0083de80e03f803fe03f1c00003f3fc0
  | 2, 6 => 0xffc000000000fc43067c2142e3fff8c3fefc03bc0083c080003f7ec0003e003366f339feffffffc0003f003fffc00000
  | 2, 7 => 0x1f807f801f80ffc0003339c0ffcc9900c60cfffc78800000fc4f9f7c214fffc0003fffc0ffc0003fff00ffcc990cc600
  | 2, 8 => 0x3fc78c3defc0003067339c2ffcc9900c60000337ef339f203bc7883debf03800003debcfc43877c20030033e7f339f3
  | 2, 9 => 0xe000003ff9c0ffffffc3e0c0ffc07fffffc0e03f8003e000fffffff339f2038078801e80e3ff80c00000003ffffc217f
  | 2, 10 => 0x1c3ffffc1f3f1c337fc00000fc73e7ff39f3fc43ff7c3f7f1fbc78bfdfbcfff366fffff21c4007400140003f0033e03e
  | 2, 11 => 0xffffffffff3f0000663c193f1ffc7fc3dffce000000000001fffffc01fffffffffffe000fffffffff9ff03b366f3fff2
  | 2, 12 => 0xfffc7fbffffffffffffffffcfc3fff3c1f3fffbfffbfffbfe3bff8bfe03f0000000cc60d1c007f301932ffffffffffff
  | 2, 13 => 0xfc40810c0001ffffe6ffffff1c00783c1f3c1c00073c0103003c6083d8bce3ffe6f3f9f2ffffffffdfbf1fbf7fffffff
  | 2, 14 => 0x3cfffffffffff2fff366c00000ffffff3fffff1c007f3ffffffff366f339f2e03fe6f339f203bc788318b0
  | 2, 15 => 0xe033003fe032000c9900000dffff7efffffe003c000000000000003c00001fc019000600fffffff3fffee3bff883debc
  | 3, 0 => 0x3bf7ef339f2000000000000e03366fff9f2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9d15ff3d5f3ff23fab3fea3f4ba85097de9424e244f339d09d15ff28152b9015ab3d4a3f6fea54f7ffd4ffffffeab5eb
  | 0, 1 => 0x4b3c7817de3cd23dab3fca3f42280017ca14090050155e146fea54f7ffd44bbc7897debc4b285017de1424e244f339d0
  | 0, 2 => 0x6fff7ef7fffe0015ab154a3f9d15ff3d5f3f24f366f339f266fe6cf7fbfc4ba85097de94ffea54ffffd46fff7ef7fffe
  | 0, 3 => 0x24f366f339f2000000154a14d23dab3fca3f091478155e3c4bbc7897debc24f366f339f22df77ef77ffe423c2817ca3c
  | 0, 4 => 0xffffffeab5eb6fea54f7ffd4ffffffeab5eb0015ab154a3ff23fab3fea3f24f366e231e2f23fab3fea3f9d00543d5f14
  | 0, 5 => 0xffea54eab5c00015ab00002b9d15ff3d5f3ff23fab2aa02b9915fb3d5e3f90d5abfd4afff22a003fea14b44387682143
  | 0, 6 => 0xffea54ffffd4ffea54eab5c06fea54f7ffd4f23fab3fea3f9d15ff3d5f3f295678557e7cdb0c990cc60df23fab3fea3f
  | 0, 7 => 0xdc054c015c04bbc7897debc2de254f77fd49d15ff3d5f3fffea54ffffd424f264f339f0b457af68216b9915fb3d5e3f
  | 0, 8 => 0xdc054c015c04bbc7897debc62ea00c2a0c024f366f339f2fbbffbbffebf24f264f339f09d00543d5f149915fb3d5e3f
  | 0, 9 => 0x24e244f339d0ffea54ffffd4ffea54ffffd424e244e231c062ea00d7ead424f264f339f024f366f339f24bbc788294a8
  | 0, 10 => 0x24e244f339d009b478975ebcb4f7efff7bfff23fab2aa02bfbbffbaab4abf23fab3fea3f4b3c7817de3c4b3c7817de3c
  | 0, 11 => 0x62ffabc2a0ebb4f7efff7bffd23dab3fca3fffffffeab5ebd6a987aa8183f23fab3fea3f24f366e231e24bbc788294a8
  | 0, 12 => 0xff3fff2ab52bff2a543fff146fff7ee2b5eaffffffffffff24f264f339f062ffabc2a0eb24e244f77bd40015ab00002b
  | 0, 13 => 0x24f366f339f2f6ffeffffbffb443877d6b57b4e244ff7bd466ea04c2a1c04bbc7897debcb4562c68216862ea00d7ead4
  | 0, 14 => 0x4ba9d397de976fea54c2b5c0ffffffeab5eb000000154a14ffea54ffffd424e244f77bd4ffea54ffffd49d15ff3d5f3f
  | 0, 15 => 0xdb0c99088409ffffffffffff4ba850829480ff3fff3fff3fb4c387e821c36f2a5402b50024f366f339f2f6eb87eaa1c3
  | 1, 0 => 0x4bbc7897debc24f7eff339fbb44387682143ffffffffffff24f366f339f2000000154a14ffffffffffffffffffffffff
  | 1, 1 => 0xffffffffffff2df376f77ff6f67faf7feb7fb00383282003db08100cc604fffffffffffffffffffffffffbbffbbffebf
  | 1, 2 => 0x15ab00002b0dc054c015c0b4438768214362ea00c2a0c06fff7ef7fffe9d15ff3d5f3f000000154a144bbdfb97debf
  | 1, 3 => 0xf23fab3fea3f24f366f77bf6fffe7cfffffc62ea00c2a0c0ffffffeab5ebf23fab3fea3fff3fff3fff3f
  | 1, 4 => 0xffea54ffffd4000000154a14f27fab7fea7ff6ffeffffbffbdf7ffff7fff4bbc7897debc4ba85097de9424f76ef339fa
  | 1, 5 => 0xdc054c015c0b037ab3f6a3f24f7efe231ebdfbdffbfdfbf9d15ff3d5f3fb44387682143ffea54ffffd462ea00c2a0c0
  | 1, 6 => 0xf23fab3fea3f0015ab00002bdfbdffbfdfbff23fab3fea3f000000154a14ffffffffffff0000000000004bbc7897debc
  | 1, 7 => 0x24f366f77bf60dc054d55fd424f366f77bf6b442046821402dc254c035c09d15ff3d5f3f4bbdfb97debf66fb66f7fbf6
  | 1, 8 => 0x24f366f339f2ffffffffffffffffffeab5eb0dc054c015c09d15ff3d5f3fffffffeab5eb4bbc7897debc000183000003
  | 1, 9 => 0x4bbc7897debc24e244f339d00015ab00002b4bbc7897debc4bbc7897debcffea54ffffd49d15ff3d5f3fffffffffffff
  | 1, 10 => 0x2042004020404bbc7897debc24f366e231e2fffe7cfffffcdb0c180cc60cffea54ffffd462ea00c2a0c0ffffffeab5eb
  | 1, 11 => 0xb4f7effb39fb24f366f339f2f23fab3fea3f24f7eff339fb0dc054c015c04bbc7897debcffffffffffff24f366f339f2
  | 1, 12 => 0xb443877d6b57bdf7ffff7fff4bbdfb97debffffffffffffff23fab3fea3fb4f7efea31ebffead5ffffd5ff3fff3fff3f
  | 1, 13 => 0xdbbdfbbfdebf66ff6ef7fbfe24f366e231e20d157e355f3e0dc054c015c0df3dff3fdf3fdbbdfbbfdebf001428000028
  | 1, 14 => 0xf23fab3fea3f24f366f339f2ffffffffffff24e244f339d04bb87097deb4fffe7cfffffc9015ab08002b24f7eff77bff
  | 1, 15 => 0xc000c000c0ffebd7ffffd7db0c990cc60d4bbdfb97debf0dc054c015c0990091080401ffea54ffffd44bbc7897debc
  | 2, 0 => 0x24f366e231e24bbc7897debcdfa854bfdf94000000000000000000000000ffffffeab5eb4bbc7897debc000000154a14
  | 2, 1 => 0xd0054001500dfbdffbfdfbf24f7eff339fbffffffeab5ebb443876821434bbc7897debc24f7efe231eb66ff6ef7fbfe
  | 2, 2 => 0xb443876821434ba85097de944bbc7897debc4ba85097de94b44387682143f23fab3fea3fffffffeab5eb9dd5fffd5fff
  | 2, 3 => 0xdfbdffbfdfbfb40387282103f23fab3fea3f24f366f77bf60015ab00002b9d15ff3d5f3fffea54ffffd4b4f366ff7bf6
  | 2, 4 => 0xf23fab3fea3f2df77ee235eadb0c990cc60d9915fb3d5e3fb4f7efff7bffffffffffffff4bbc7897debcffea54ffffd4
  | 2, 5 => 0x9d15ff3d5f3f24f366f339f24bbcf997debdfffe7cfffffcffea54ffffd44ba85097de94f23fab3fea3fbde254ff7fd4
  | 2, 6 => 0xdb0810088400b443066821426bfe78d7fefc42a80082808000152a00002a24f76ef77bfeffffffeab5eb0015ab00002b
  | 2, 7 => 0xd8054801580ffea54fbbdd0db0c990cc60dfffe7ceab5e8b4478f68214bffffffffffffffea54ffffd4db0c990cc60d
  | 2, 8 => 0x4bfc78d7defc24e346f339d24b08100084002df77ef33dfa4bbc7897debc4bbc7897debcb4438768214324f3e7f339f3
  | 2, 9 => 0xf6ea44fffbd4ffffffeab5ebffea54ffffd4622a0002a000fffffffbbdfb09805080148062ea00c2a0c00015ab00002b
  | 2, 10 => 0x9d15ff3d5f3fbdf7ffea35ebb4f3e7fb39f3bd57ff7d7f7fdfbc7cbfdfbcfffb76fffff6044004400140623f2a37ea3e
  | 2, 11 => 0xffffffffffff9415ef3d5b3f4ffc7cd7dffcf22a002aa0000dd5ffc015ebffffffffffffffffffffffff6ffb76f7fff6
  | 2, 12 => 0xffffffffffffffffffffffffff3fff3fff3fffbfffbfffbffbbffbbffebf0000000442049d15ff391d3bffffffffffff
  | 2, 13 => 0x900081080001ffffffffffff9d147c3d5f3c94018728010342bc6897dabc66fb66f3b9f2ffffffffffffffffffffffff
  | 2, 14 => 0x1428154a3cfffffffffffffffb76eab5e2ffffffffffff9d15ff3d5f3ffffb76fbbdf2f6ffeffbb9fb4bbc78939cb8
  | 2, 15 => 0xf23b223fea36000489000009ffff7efffffe423c280280289000003d4a14090010000400fffffffffffffbbffbbffebf
  | 3, 0 => 0x6fff7ef3bdfa9015ab28002bf6fb66fffbf6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 387 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 387 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 387 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 387 then wireAt i else 0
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
  | 5 => 22
  | 6 => 156
  | 7 => 117
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9a6d391ec1c9e14c2a01362b45d851dae6cac9e9fc3a03a9f6004588e7fbdbb8479141b8439ee927a4c56f7747d220368bce00b548979474a898980405ccc5c1a99eeac16bc315a11aae1470e40b8740c06a02d052e6bee
  | 6, 0 => 0x576f6dfb567c2955535ce44952c2457752bfc12f4fdbdaef4f17640c4b8d86624b190a204a615bb447fcbcbd453b49204334d93e431e97c842eed2534248c291405ccc5c3f4e9aff3c6f9c3f3a3dfe0f38fcd82b365b9890338114e02fc848f02fa9f45e2ee10ead2d9a06992d067e762c9eafd329d6956929bc494728dd5a3c25e8426c25caa8b224aaf934201d9abd1f452d6f1f06b81a1c041e2e1bbb85481aa8db961a6f502b195fde39186c999314e06d24135a9b851153ebd410c8d72c0fe812150e38d4a70a6925bb0a2d34da09d961f1089489c90874540d085937f60794ed7007881e84055a1b150466d66f01dd47f201019dd00089da0f001a638d
  | 6, 1 => 0xb4c04578b2f6880cb18c431bb014063faf15b857ae748729adb1ba19aa61eab4a8fa9763a71e6a79a6373036a4a4584aa3f7f8e7a3caf214a2731a4ea17fd5a89f2a828b97485f9596d0482a9552d5ca9533eaae951acbae94a7ed8c942787089342e80592a5c4eb9139af718e7fbdbb8e4758008d4c6ee48bcd310f8b738a1e898d27b58870eb76877d39f0841df70c8404f1af819d810d801ab3497faddc097e2bf2d77e11a8427cb03c9e7bbcf7f87a4c56f778a8109f76247ba474456ae073f04d456de46d6d69a2da986813a07e678991346761157c675c2a5a6743cc3a64a801fd63e4ee5860417bb55ff0fe0b5f52bc075f3167bf5c9efb3a5a37fc6d
  | 6, 2 => 0xfb4e2d32f66db0a2f44ef174f0336fabef734c5bebc705a7eb7152b8e9ac5f76e2591e0ae165d964e0526e59df5f29b3da2062cdd6d70d58d6936ff5d5a02b4fd4b5fc6bd37497c9cd3272a0c68ff2f5c5867deac4476d03c16cc48bbe38bcdfbbff809fba74b951b853d2d5b643e510
  | 7, 0 => 0x736c9ba36f94e5976ea1a0f16d735e8e6d38145a6bf9df746907988e665bfb1963cf378262dbf2dc60c2163860b05f565f4485975bf019505afcd4aa5935d57358a9a9fa556cd20e535ce449518334905112c3334e7d85284d692e1b4ba1121f4b8d8662454d151e44996c48426030084078192a3f9ec7c03b20f4e13aed81a63981a7e7381eb33c2fff5b602faee1db2ebb9d352da8f3832d6f681829bc494728dd5a3c24842722215748bd1c67b0a01c041e2e1be848351bbb85481b746bfa1aaed1961a883671183a16db15acb30314e06d241440d944112cbf770f192bae09ff9d2609ec042b08f8bf8505e3d82c032d96ed02a8f7710216094901c1bd2e
  | 7, 1 => 0xfdf176e9f9b51f86f50bcaa8f0744a7ce4ab3588e3b7f0e2e2a8999be0379701df5cf050d37497c9d22c1972d138d4ccceff988cce5d6c26cce14829cbfa0de6c8b3a20bc7c05d65c397601dc22b865ec0eb7501b94790bcb6f810d4b61921c9a81ae39ba7279ef5a4920aa0a3ad564da285c887a2731a4ea17fd5a8a09663129f2a89539ae9032498ad6a4697924a5097485f9596e8fc5294d0b4fd9364db3e931acb369295e2a291a29dfc9111c02f8d4c6ee48cf196cb874aa1a1824633c481867e847e13d8c27a612d6978a8109f74da41bc
  | 8, 0 => 0x60b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2840000000000001840000c01000003840300062000000840000121001130080300d0200c0038803000a2009130080048c0200c130080058c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2024247401624405413210
  | 6, 0 => 0xfecceeccccceccece9dc9c986bba898
  | 6, 1 => 0x99ecc2feecceebd9ceeeebebfbfc59ee
  | 6, 2 => 0x898eeec8ecffceceeee8fcce8ceeeeec
  | 6, 3 => 0xceccebfe8ffe1ceebecc9cccccecbecc
  | 6, 4 => 0xcebbece9ccccc8889ececc8ccfbb
  | 7, 0 => 0xfeeeeeeeeebeeeceeee9e9eeeffeeeee
  | 7, 1 => 0x9cceeeee88eeeeee9eecceeee8eeeeef
  | 7, 2 => 0xeeeeedebeeccefeee88ebbeeeecedeee
  | 7, 3 => 0xee8e99eeeeeeeeeeeebbe
  | 8, 0 => 0xeeeee
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 156 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_672 : ∀ i, 672 ≤ i → i < 680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 672 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 680 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))))))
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
private theorem z7_464 : ∀ i, 464 ≤ i → i < 469 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 469 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 31 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 31 → Z 8 i = true := (range_split z8_0 z8_16)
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
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 52, 53)] (by decide +kernel) (by decide +kernel) low_126

def target (x : Fin 7 → Bool) : Bool := (340266725142188274805514040326936854528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110718__k11_aux

theorem PEqualNP.Outside.V_meta_110718__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266725142188274805514040326936854528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266725142188274805514040326936854528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110718__k11_aux.upper, PEqualNP.Outside.V_meta_110718__k11_aux.lower⟩
