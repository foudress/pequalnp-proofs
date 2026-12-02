import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128987__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x33f333f333f333f333f333f333f333f333f333f333f333f333f333f333f333f3
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0x5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff5050ffff
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xb3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3b3f3
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xd0d0f3f3d0d0f3f3d0d0f3f3d0d0f3f3d0d0f3f3d0d0f3f3d0d0f3f3d0d0f3f3
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x50ffff0050ffff0050ffff0050ffff0050ffff0050ffff0050ffff0050ffff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf033f300f033f300f033f300f033f300f033f300f033f300f033f300f033f3
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xaaaa333300003333aaaa333300003333aaaa333300003333aaaa333300003333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfafaffff5050fffffafaffff5050fffffafaffff5050fffffafaffff5050ffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00333300003333ff00333300003333ff00333300003333ff00333300003333
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0ffff00f0fffffff0ffff00f0fffffff0ffff00f0fffffff0ffff00f0ffff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x80d0b3f380d0b3f380d0b3f380d0b3f380d0b3f380d0b3f380d0b3f380d0b3f3
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfafaf3f3d0d0f3f3fafaf3f3d0d0f3f3fafaf3f3d0d0f3f3fafaf3f3d0d0f3f3
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffaa333300003333ffaa333300003333ffaa333300003333ffaa333300003333
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffaffff0050fffffffaffff0050fffffffaffff0050fffffffaffff0050ffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff033f300f033f3fff033f300f033f3fff033f300f033f3fff033f300f033f3
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffab3f380d0b3f3fffab3f380d0b3f3fffab3f380d0b3f3fffab3f380d0b3f3
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(2, 0), (2, 6), (14, 6), (10, 8), (14, 12)]
def r1sG : List Nat := [2, 2, 14, 10, 14]
def r2sG : List Nat := [0, 6, 6, 8, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

def isoMv_28 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 14, 15)] (by decide +kernel) (by decide +kernel) low_14

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (2, 6), (3, 7), (21, 5), (16, 20), (18, 22), (19, 23), (21, 20), (21, 23)]
def r1sG : List Nat := [2, 16, 3, 17, 2, 3, 21, 16, 18, 19, 21, 21]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 5, 20, 22, 23, 20, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8a1670c087f6a35c71cc08d45adfae01435130c2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055aa0000ff0000a000a0f000f0cc00ccaa00aa0000ff
  | 0, 1 => 0xf000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5218453274532645324432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x193e48fcac40c40335e6c035
  | 0, 1 => 0x3bf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x593a00f80a60ff0b30a6c07f
  | 0, 1 => 0xf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5a7c90e0539a42a1b35f802e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_28

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_28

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
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (21, 5), (16, 20), (17, 49), (21, 20), (21, 53), (48, 32), (48, 49), (48, 52)]
def r1sG : List Nat := [16, 17, 21, 16, 17, 21, 21, 48, 48, 48]
def r2sG : List Nat := [0, 1, 5, 20, 49, 20, 53, 32, 49, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd6ebbf24d24b466a9f0353f577ec0a57407602212f4ed8fc
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4400440044004700030003000300000cc000000cf0000000300000cc00cc000000033000000330000c800c800c800ca2002200220022
  | 0, 1 => 0xc000c000c000e2000000220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x320943268432674360543240432104
  | 5, 0, 0 => 0x32604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe246400064e03ff1d876
  | 0, 1 => 0xe6c76
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa66c21e68f4378df956
  | 0, 1 => 0x64d50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdd81e049531db19e4b506e330617c059
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

def isoMv_58 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

def isoMv_60 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53

namespace S_31
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (2, 6), (3, 7), (21, 5), (14, 6), (10, 8), (24, 8), (11, 9), (25, 9), (11, 15), (14, 12), (28, 12), (29, 13), (14, 15), (16, 20), (18, 22), (19, 23), (21, 20), (28, 20), (21, 23), (30, 22), (27, 31), (29, 31), (30, 31)]
def r1sG : List Nat := [2, 16, 3, 17, 2, 3, 21, 14, 10, 24, 11, 25, 11, 14, 28, 29, 14, 16, 18, 19, 21, 28, 21, 30, 27, 29, 30]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 5, 6, 8, 8, 9, 9, 15, 12, 12, 13, 15, 20, 22, 23, 20, 20, 23, 22, 31, 31, 31]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa6bfd622
  | 5, 0 => 0xeea19148de2a5e55cd39c9f0b9d2b8eab9aca26ca4249164a3a4acb095a5cc9d7de578b17ddddbc86f4a11386009783e4f6731104ec3efbf435fc70c27b9bfe124b073f4
  | 6, 0 => 0xe39fa026b41bdfa3a78f0814974979bd92b4184b7f26f0c7599be9b2564c935634c45f932c3561912583c69914e17f6b
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f0f0f0f0a0f0a0aaaaaaaaffff0000ff0fff0fcccccccca0a0a0a0
  | 0, 1 => 0x50505050ffffccccffaaffaa555555550f0f0f0f00003333ff00ff0033333333
  | 0, 2 => 0xfffff0f0fcfcfcfcfafafafaf0f0c0c0afafafaf00550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x1a4315a8d2442d5c99048a34840b51a641228d260c54660920a31048b51a4c17ab92122d46d0916a34858b549824528c46091526220ea3314245
  | 5, 0, 1 => 0x9091675
  | 6, 0, 0 => 0x70d26091809304875a8d26091869a1824600d2622140349820500d2122d4693048b60392609146999824600da60914034982c5
  | 7, 0, 0 => 0x3498245
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x26b6bbc7830378f0603589c6cffd9495ebffefec69adaa508040
  | 0, 1 => 0x942c101ffffffffcfff64a7639321c3e7e0000003d0ffc0272ca4a
  | 0, 2 => 0x3fff5657fdf5f5ff3f9d9bc78301af4fbf8060013
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffc3c3a4f8307499c6cffc0001c07fc3fe688587499060
  | 0, 1 => 0x16cc121ffc42c3a4ffb60b663930001e1e003bd3f80ff80032ef4f
  | 0, 2 => 0x3fff8787fff0f0ffff9f9ffc42c3a4cfb78b60093
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 5 => 47
  | 6 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf2c4d105f1194ad2ece58adee5db76aae05b7550dc94bc9bd24e4f26bf55ea1abc3c7ca5ba896e2facc34811a9e72701a8623fd1a23928b7a0d8d4239acea3769921a6d794d5184d8f9570a78b2aac9d887f5fa987ebbdf285947f53841bdc9e802ccc167f95d5887d3098f76c6f13c16c6d7dca6808ddca678271715e2e0e3052b9fb644aa0e6ac4933ff6e472e25f73b31ee1f2a8fa6f1281ec7262515df971f16380d1b4f0df7142c985d08417fda07433e02004cc024003e5578
  | 6, 0 => 0xea902df2e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afaacb8ff09dcd98c68fd54a877f5dffb9723d966c62f72036569c8b9034b0cb8f258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5021010610180101c110000004000020a10100001000030e10100000c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x466146011b2649b1a798766154131210
  | 5, 1 => 0x677ab19cc353740
  | 6, 0 => 0x4c4473144174c4441147644
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (2, 6), (3, 7), (21, 5), (16, 20), (17, 49), (18, 22), (19, 23), (19, 51), (21, 20), (21, 23), (21, 53), (34, 32), (48, 32), (35, 33), (34, 38), (35, 39), (35, 51), (48, 49), (48, 52), (50, 51), (50, 54)]
def r1sG : List Nat := [2, 16, 3, 17, 2, 3, 21, 16, 17, 18, 19, 19, 21, 21, 21, 34, 48, 35, 34, 35, 35, 48, 48, 50, 50]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 5, 20, 49, 22, 23, 51, 20, 23, 53, 32, 32, 33, 38, 39, 51, 49, 52, 51, 54]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 17
  | 5 => 318
  | 6 => 259
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff276860fbbe5e61e0930450ab06f3ea9f1249f393c0ee9e92c7526c819d23d0804e791e7141b84b6dac3a5f48b0c9943bd8d8162a4a492425663f7e17a80a65097593bf
  | 5, 0 => 0x2ec039192c5a69f82b66a2db2aee4bc92aa580042a55eff029b4d32328a42038282aa7352741e69c2716285726cc8870262d2af225dff1a225bc273a25b22e89256c081b2515fea524b4692322f0795f22b25769228afe402188102320e107121ff852aa1fde1f051e65c3d21db739981c8b57ba1bfdc43b1818dd251635af2f15bdd65d14aae8071483df7714381136137d3d2412467b4a118b1f1d10fbeec910f1d9f410d7a64f10c1c1ec10773ac50fe127090fc6f3640f3266b10f31ae2c0e1da1900d67cf620d0ceea50c8ccfdc0bcbad050bc98e2a0b7c1cf108f96f7a06286fec05f5125704a667a50246cc45016c922e015ba87a00d8a9b90031a0a8
  | 5, 1 => 0x695c9b03684e794167ba10b06798c319664ece7c6511c49064f790eb6393a52e6278a84f622b6eff607bccb6603318a86018e5035e4d0ad35c3790925b25076f5af4f1825adcd6fc5933722a5708cc1356b769bc5577e03b53a3f2ff5396b4285389bf5a5339791d5337137652bebc645275f09f50a067ed4e58678e4e37ea7f4bc00de94ba5da444aa7bd6e488a72014882c8b043a3956341c941e5418c2a68417c0895410f561540952ec2408bd6f33d6401d43c52b27f3c4a1a673b8f843d3a99b9af38d4a9e43807dc0c37eda86736c8e324368dfa69356a32e53559c2763503d3593473742833dede7b33c359a5329418b8304074ec302641472f5ee271
  | 5, 2 => 0xa06734049713ce8c970a76bd96324259960d2c3995e2b2459588ee1094b880289474cd53945a99ae940885de9211dbba91c255c691a822218f0f97828ea467df8e8a343a8e860bee8e3342a88e1e0c1c8e0c0c068e03d8778df1d8618d0c9a338c6a2ec48c46f3438a4af6148a3b357b8a2414b58a2101d68969af738930e572872489c986e0aef285a0246f858728e4837f56e7829a1c3981e87bc281ce481d81c2718480cf00268094a91580157e757fe7a4ac7f2681d57de3d0bc7be4219c7bb903da79ebcb4579d197a077ef6f84779f618a75640c547549d8af746f557374535969743925c470ec785370c17eb0700dcaa86efd17bd6bd7b1e46aad20fb
  | 5, 3 => 0xd807cf50d7f1f6b6d7e09c59d406fb6cd3ecc7c7d2ff8acacff53c47cf84ff6acf626708cdcecd63cc9bca8ccc860053cc38d61ecc1ea279c7e72408c7be11c7c6d6711dc6317941c6123ee7c56e2f5ac551f509c4ba3de3c281578ac22c4a52c1f96daec0a1ad8fbfd304d0be1f7352be053fadbd15ddc3bca30611bc6ed4b2ba7d977cba1fc414b94d7219b8cb0750b823fe3fb65348bab52b5c25b511d02cb36e4b59b3529809b3386464b2b6305cb0261a32aeea590dad18ecbdac44c238ab340f4da9be2e05a8b3e2a5a8b28696a6a4295fa6494d25a62f335fa5fe5cc8a5d0f613a5882a4ea52d3158a34be279a2a04335a1ee787ea0dd3c66a0c4e4df
  | 5, 4 => 0xff419536ff276191fe0675effdb93c9ffd57b597fc9692c0fc792f15fbc0e648fba6b2a3fb901ab8fad63ee9fa7f5e99fa0b2f90f9f0fbebf9bb9f7cf9a16bd7f96e662cf8fa7ca5f8ecade4f8e04900f75bdc30f65e911ff4e43a9bf2f83e4ef29699b3f20428e6ef768f0ceec746bdee4bc340ee388230ee318f9bedb440b9ec563131eade6856eabcb022ea623ca5e9e6352ee9051274e8eadecfe793b512e7878000e722b5f0e71fcb8be6d2923be59b5ebbe5812b16e53c92c6e4da3be4e4c0083fe49589b5e30bbbcbe03e7338df7d442edf4c84aadc7e75c1dc711226dbafef4fdb8b58ded9c1d522d9a7a17dd8a1bf30d835f070
  | 6, 0 => 0x2aa13bac2a8721e62a3791d22a28e49a29e018d5299088c1284bd6bb26f831bc2666bb4725cd91e92485f879236f9800236d2b7b2352f7d621ce839f2182bb76216887d11e286fb21bda94ab1b58d5fa186a9eb3183709d6180b7bd417fcb7531760dd5a16ea88c31617511115704800153da8bc14a6b2341438113613d1ffbe13c0a56113a671bc12c3ee3b12bc9db9128b312f1249c6e81093c78c1085cab81081c7760ee6e7850ed4e76f0e9757710cb0f0eb0b0410e409b478de099a45390835f1940728131f066ea6de05c2aad8045e3732024a52df0211824901e5f44701a7245e01505f720124d1700100cf5e00d5415c00d1709f0096414b003c1023
  | 6, 1 => 0x6ed249926ebff4bb6e98fec86ddf7d246dc196a76cf22bba6beba3996b56a6106b454bb36b2a80c26adaf0ae68c866b268111a2b674ff75466643a2465a3174d6553873963a4733163069edd61f5ebf260db8044602887c15f12804e5c3790925a81e5cb5a3bd4ed59a155e65996289b58d505c4588575b056baafed568436f9567cb6dc566a035454cfd6d553a251f44f577b814f3d47dc4dd5ab314ae1062c49a9e39044f99c16446534ef4398d2f4416dcc4a40c6c33940952ec23f020b743d22f5d73d08c2323cbba7903c7becc63c6c177c3c61b9213b40c2c03a99b9af3993e2b938ecd9a8355327d82f7892332e91394b2cc3c8fe2b43d1ba2afc17e6
  | 6, 2 => 0x954c8cce9519b073941ee1eb936795649256e27991e8c0fb91a8222191225c2090aa027290217cb18ffb421a8fd40b788f1cbef18f028b4c8e5b9c1a8e4168758e0c0c068df1d8618c5f2bff8c44f85a8a68fb878a3fc4498a3b60988603f16f856379f18544b8f782112b26811e803b8118f01380acfaac809ef1338092c7077fcce0a17e36a1b87df95a5e7dc654b37dac210e7d3837877ce8a7737ca93c367c89c1b17c80eb007c7dae347c315aec7be4219c7b7038157a847ae57a37419579ebcb4579d197a079c3580e783eeb3e7824b79974e14ff774c71c52744373fa742a57f473a32292738251237332c10f70c17eb070618b636fbbb0286f149ea9
  | 6, 3 => 0xfa7716b0f8c743faf891144bf7d9c7c4f6c914d9f51c34d2eedb2de7ed43ddedece08e9decb5009bec090fb3eaa6bd03e9b0a380e9576554e7eb93b5e7878000e6835d86e5da9ff9e55b1352e540dfade2a8d418e114841ce0fbf411e0ba0062db0f5843d70844bdd619ae6fd46cce68d42de288d3806238d26faf4dca21c25cc8be71d0c5933e73c53e9485c224e873c1bbf05bbfb70f65bef1a836be98f3a0be4f6e8cbe053fadba7d977cb9c2216cb8d0b775b8148454b6e92f98b57fe6b7b2b6305cb1095055aeadde77acfc0ebfa96ded2ca5dffeaaa542467ea538f599a52812d9a26e0e1aa2103d09a0dd3c66990c6155963660d195f8d0d39553dd50
  | 6, 4 => 0xff1c5b1cfc6186b5fab4a6ae
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d18c2a344e67d0cec227b801ee236d2b7b2352f7d61249c6e811927a6110d1578a1081c7760ed4e76f0893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000aa0000ff000000550000f000f000f000f05500ff005500ffff00ff00000000f0000f00f0000fcc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xa500a500a500a5cf00cc00cf00ccd000d000d000d0ff000000ff0000dc00dc00dc00dcaa00aa00000000dd00cc00dd00ccf000f300f000f3
  | 0, 2 => 0xff00f000ff00f0aa0000000000000f000f000f000faa005500aa00555500aa005500aa0f000c000f000cfa00fa00500050aa00ff000000ff
  | 0, 3 => 0xcc00fc00cc00fc0000ff000000ffaa00aa00a800a8ff00ff0055000055000000550000f0000000f00000aa00a000aa00a0ff00cc00ff00cc
  | 0, 4 => 0xf0000000f0ff0000000000005500550055005500000000ff000033003300330033ff00aa00ff00aaff00aa00000000ff00ff0000000f
  | 0, 5 => 0xaa000000aaff00ff000000fff000c000f000c00000330000003300000000ff00aa00000000ff00ffaa00ff00aa00fff000ff00f000ff
  | 0, 6 => 0xff00ff00550055aa008800aa008850005000500050ff00ff00cc00ccaa00aa00a000a0fa00fa00fa00fafa00fa00000000a000a000a000a0
  | 0, 7 => 0x5500500055005000000000aa000000000000fa00faaa00aa00aa00a00f0000000f0000ff00cc00000000aa00bb00aa00bb00000000ff00cc
  | 0, 8 => 0xff00550055005500000f0000000f00005500000055ee000000ee0000ff00ff00050005aa00ff00000000ee00cc00ee00ccff00f000000000
  | 0, 9 => 0xcc00ff00cc00ff00000000aa00aaff005000ff00508800cc008800cc55005f0055005fff005500ff0055ff00ff00110011a800a800a800a8
  | 0, 10 => 0xff00fa00ff00faff00ff005500ffe000e000e000e0aa00aa000000aaaa00aa00aa0088ff00a000ff00a0ff00ff000000aaa0000000a00000
  | 0, 11 => 0xaa00aa00aa00ffc000cc00c000ccaa000000a00000ee00cc00000000fa00f000fa00f000000000ee00eeaa00aa00aa000055005500500050
  | 0, 12 => 0xf500f500f500f5ff00ff00000033ff00ee00ff00eeff00550000000011001100110011aa00a800aa00a800000000ff00f0ee00ee00ee00ee
  | 0, 13 => 0x550055005500ff55005500550000ff00fc00ff00fcff00ff000000f055004400550044ff00ff00500050aa00aa00af00affa00f000000000
  | 0, 14 => 0xaa00aa00a00000aa008800000000ec00ec00ec00ecdd00dd00dd00ddaa00a000000000ee00ee00000000ff00ff0000005555007700550077
  | 0, 15 => 0xff00ff00f000f0fc000000fc0000ff00ff00a000a000000000550055aa00af00aa00af550055005f005faa00fa00aa00fa05000500050005
  | 1, 0 => 0xa000a000a000aff00ff00ee00eeff000000f00000fc00cc00fc00ccff00ff00ff0000fa00aa00fa00aaff00ff00ff00ccff00ff00fc00fc
  | 1, 1 => 0xfe00fe00fe00feff00ff00f00000ff00ff00ff00aa000000000000ffff00ff00aa00aaff00ff00aa0000ff000000aa0000fc00fc00fc00fc
  | 1, 2 => 0xff00ff00ff00f0ff00ff00fa00fafa000000fa0000000000000f000f03000300030003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x305011440305011340301071240c1105014050110074030c010f403050e0740305090740c05090a40605010740c0d010a40c050b0a4030509044030801074060501044030201004
  | 4, 0, 1 => 0x30e07154
  | 5, 0, 0 => 0xc050023245182605012550c050107245030023151e501000a151e522210501075030107151e5200c050100503051f001e5030c050e005030c0509005030c05011d51c0c05011b503171a011951805010716517050107165
  | 5, 0, 1 => 0xc323101305030501292f52e0501251e5030c05012950501291e2a5031805011950c262d01005032805010750c0023152a50500231e2a5030501072c50c0501002b50c0107152a50501071e2a5030129151e503280100275
  | 5, 0, 2 => 0xc05010a045030501073b53a0c0501255030c05013950100151e2a50c05010038518260501075172605010750c0100152450501001e245370c0525235182605013650c05010a355340c05013350c05011000503171a01255
  | 5, 0, 3 => 0xc0541010a52e0501291e503171a0023517401a01005171a01000a503171a010752e0500231e52e0501071e5030c05013f50c0501073e5370c05011b50c0501003d5030c050423503220501045030c050b255030c05013c5
  | 5, 0, 4 => 0x31705010753a0c0501075030c0104155030501041e5031705013651c0c0501005030501074550c0544010a53a0c050136518260100155430c0501005050129421e5030c0d01255370c0125155370501251e5030c0100125
  | 5, 0, 5 => 0x3a0c01001553a0501001e5034a05011b5490c05010050c0605012550c05010a4850c050716235171a01002a5220501071652e2805010052e0c0501005470c0501005030501074650c0501042a518262d010052e0100151e5
  | 5, 0, 6 => 0x26054f010050c0501254e5034d05012550c2605011b5340318050750305294c1e50c0107161553a0c2d01005050107161e50c263201305030c0519235400c05011950c05010a195030c05014b50c260525235370c3205015
  | 5, 0, 7 => 0xc0501192a5050100541e5030c0501535400c050125503520501075030c0119155030501191e5183a05010750c26050723522260501075510501001e50c260125155260501251e50c050116505370c0501005030c0509255
  | 5, 0, 8 => 0x400c0501075030c0125155030501251e5260501291e50c05010a3650c260023155260500231e5035705010750c260107155260501071e5560c0501005030c05011b50c0500234e50c0501074e50c0555010a52e170501005
  | 5, 0, 9 => 0x260100151e50c055c01075030c5b01505560c0501045030c0e00155030c05332350c0100154e50501001e4e5030c2d012550c0501005a5031705015950c050116045030c05292350c0501290a5030c050158503220501075
  | 5, 0, 10 => 0x400501001e50c0501362a5030501290750c60010a155030c01071550560010a1e5030501071e51c0c0501255260501002c5210c0501255030c05015f5030c013615503055e001e5030501361e50c054101165030c05015d5
  | 5, 0, 11 => 0x210c05010752e0c0501255470c05012550c2d01000a50c0501292a5030c2d01075050110001e5030501041b5030c0133155030501331e5030c0501625030c2d01365030c0129155030501291e50c050100615400c0100155
  | 5, 0, 12 => 0x2e0c0501075030c0801005032d01001e5660c050100503650501075031705072351805010a07517261a01005174005010751705010a0750c310501255640c0501255030107153b50c05010a635030100151e50c260501045
  | 5, 0, 13 => 0x30c05010456a0c05012550c31050107503180107155031701071550c0501294250c050116305030c05016950c680501075210c0100155210501001e5370c0501255030c67013552e0c05012950c2d01002a52e0c0500235
  | 5, 0, 14 => 0x370c05010750c050a30235030c05016e5050142001e5036d05010756c0501001e5031a0100465030c05592350c05011625503182d01075030c05016b52e0c01001552e0501001e5180501072a50c0501003e5170501072a5
  | 5, 0, 15 => 0x30c05294c505010a301e50c32010a305030c0159155030501591e50c050a25235710c0501005030c05091b5370c67050150c260501195030c0501705170501002450c310100155310501001e5370c0500235030c05016f5
  | 5, 1, 0 => 0x31805010450c010a2515505010a251e503170501045510c05010050c0574010a50c05011973503054f01075030c5b01305030c051b2350c05010a1b5560c0501075370c0100155370501001e5030c32302350c057201255
  | 5, 1, 1 => 0x305011b1e50c0575010a50c0572010750c050100545030501071b5033201301e50c0525232a50c010016155050100161e503220507235030c05011950305004c1e50c050a072352205010a075030c2523155030525231e5
  | 5, 1, 2 => 0x30c0723155030507231e5032201071550c010a071550c05012524505010a071e5030125151e50c3205014e5030c01307850c2605013650c05011b2a50c060501005030c05017750c3201302a5030c011b1550c050136765
  | 5, 1, 3 => 0xc720100155057201001e50c0507232a5220501072a5030529231e50501290a1e5030c05017b50c0125152a50501251e2a5030c05017a5030501791e50c2605012950c000a2315505000a231e5
  | 6, 0, 0 => 0x7f340c0501006030c7e0501006030c050125356030c5b0501006000c0501004e57d030c0501006030c050023156030c320500236030c0501075060c0501000a1560c320501000a6030c050107156030c320501076030c0501007c603170c050119603220c0501006
  | 6, 0, 1 => 0x30c32010015603320501001e603280501001e6030501001e2f6030c050129006030c0501001e6000c0560010a580030c050100600030c05010750c056001000a6030c050100076030c05600107600030c0501365030c050100366000c26010015500260501001e5
  | 6, 0, 2 => 0x3056001001e6030c050100786030c850501006030c84050100683030c05015960c050100152a60c320501002a6030c820501006030c67050100600030c050133503180c050125603170c0501256030c05010033681030c050100600030c050129503050100151e6
  | 6, 0, 3 => 0x3170c0500236180c0501000a603180c050107617400c0501006170c0501000a603170c0501076030c880501256030c0100153b603180c05013660c056001002a6030c050100876030c05010704600030c010015500030501001e586030c0501006030c600100156
  | 6, 0, 4 => 0x3180c010015603180501001e60c880501000a603170c0100156030c88050107603170501001e60003180501075000317050107503180501000760317050100076030c05010063634030c0501256030c890501006030c05410107600030c2d0100503650c0501006
  | 6, 0, 5 => 0x30c050159534030501001e6030c0501005960c880501002a6030c88010015603880501001e68b030c05012568a030c0501006036d0c050100603180c2d01006030c05013025634030c0501076180c0501002a6170c0501002a6002e0c05010050c32310501006
  | 6, 0, 6 => 0x30c050107256030c054f010068b030c05002368b030c05010768e030c05010068d030c0501006030c051a0125600370c0501005000c05010a305030c0501008c67f030c0501256030c0500302360c0501000a306030c05010730603220c050125634030c0100156
  | 6, 0, 7 => 0x7f030c0500236034a0c05010062e030c0501006030c6705012567f030c050107600030c320130503220c050023603050100301e6030c320100306220c0501000a603220c0501076030c0501251e600030c0525235000c05010a255030c0500252360c0501000a256
  | 6, 0, 8 => 0x30c012515500030501251e50c0501000a076030c01002515603050100251e68b030c01001568b030501001e6030c051a002367f030c0501336030c0574010060c051a01000a6030c051a0107600030c05011b5030c5b05010760c050100302a6030c0501001b6
  | 6, 0, 9 => 0xc05607201006000c0501252a5030c0500231e603220c010015603220501001e60c0501000a1e6030c0501071e60c260501001560c050100252a6000c05000a2350c2632050100600030c05072350003220501075000c05010a075030c0500072360322050100076
  | 6, 0, 10 => 0x30c010715500030501071e5030c01000715603050100071e60c051a01002a60c2605600100637030c050100603051a01001e6030c050100916030c050100906220c0501002a6030c8f0501006030c0575010067f030c0100156030c0501291e67f030501001e6
  | 6, 0, 11 => 0x30c0501002f6030c0501002c60c0501001e2a6000c0500232a5000c0501072a5830317050100600030501291e5030c9205010060c050100072a622210c050100603050129001e6030c0100151e600030c002315500030500231e5000c01000a155000501000a1e5
  | 6, 0, 12 => 0x370c0501255370c05010025603170c1a010062e0c0501001e6030c0501003b6180c260501006000c0100152a5170c260501006000501001e2a5000c050100245030c01001587600030100151e593030c0501006030c320501006030c320560016030c280501006
  | 6, 0, 13 => 0x30c054401006030c0501251b6034a0c0501256030c054101006030c0501004660003171a0100503170c050100694030c050100683030c0501256002e0501001e500030c0501045030c050100456030c0501000460c2688050100600182605010058a030c0501076
  | 6, 0, 14 => 0x220c260501006030c05010019683030c010015683030501001e6000c26050125503054f01001e60c2605010025637030c05012563403180c05006030c050100486000c0501071650c050100071660c2605010030683030c050023683030c0501076030c057401256
  | 6, 0, 15 => 0x30c05600125603570c05010060c260501001e6000c260500235000c2605010750c260501000760c26051a0100634030c8805006030c050125156030c3205012562e030501001e603520c050100603171805010068b030c3205016183a0c050100600030c0501195
  | 6, 1, 0 => 0x30501001e27600030c0501255030c050100256
  | 7, 0, 0 => 0x30c056001006030c050100156030c320501006000c26050100583030c0501006000c0501002a500030c010015500030501001e5030c0501001e600030c0500235000c0501000a500030c0501075030c050100076030c051a010067f030c050100603220c0501006
  | 7, 0, 1 => 0x30c0501255030c0501002568b030c0501006030c05010030634030c0501006030c88050100603180c050100603170c050100600030c0501005
  | 8, 0, 0 => 0x30c0501005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ea47840a0800e081ff82b7ffc00007bc1d73d1c6a1a7d6c
  | 0, 1 => 0xf2f969ffe3efc000001e17fcacf471a8680003ff1d6e007040
  | 0, 2 => 0xf0bfe50000003ff1f7e04fd59fd81537fe3efc3400001e8035
  | 0, 3 => 0xcf471a87a00d434f8c9ff8282f08141001c10000fa91ffffff
  | 0, 4 => 0x7840003cb0526007fca30b8e57edffbbf60001ff8035
  | 0, 5 => 0xd00127fe00d400e080000000003ff7001fffc3dfafa1ef075
  | 0, 6 => 0xffc149869f5b0000001ff8e350d3820069f5b0340000007040
  | 0, 7 => 0xf08141001f52000fad81a7d48f087c57fe000034fad8007fff
  | 0, 8 => 0xf2c14987a00d4090023807f48ffc14987a00033dfefbe10000
  | 0, 9 => 0xcf471a801f5b3c2ff941e8c35ffc15bf97ff6fff01041a7c64
  | 0, 10 => 0xfdbff77fe0adc00e0801a00240d3eb6785ff2bff0048007040
  | 0, 11 => 0xd3ebe87a00d400e0819e8000003ea4001fdf434fa91e58000
  | 0, 12 => 0xf2f969ffe0003ffffffe58000308041069f5b000ff959eff7d
  | 0, 13 => 0xf2c15bf960a0bffffffff8000f2c149ffe000034fffe000000
  | 0, 14 => 0xd382006800033dfcebff8eb700000067a0003ff0023e58293
  | 0, 15 => 0xfff820601f903ffe0800002930f7ebef963efc34fad9e58293
  | 1, 0 => 0xd06967fffdf7c2e0819efe75ffffe5069f5b3fffffffffe75
  | 1, 1 => 0xcf7fbefffc103ffffdc000035fffeb67fff523c2fa919efe75
  | 1, 2 => 0x1ffffcafffeb6001f520001f7e61018a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5836807c16e0298ede14f92ffffe48050fda3f385c60ba6d6c
  | 0, 1 => 0x4f231ef0bcc2986d61f07f80ee1f582e92403b87d614ff6ff
  | 0, 2 => 0xfe3ff82c1240167121eb5ed13a509762c02403fcb720bfc97f
  | 0, 3 => 0xce173803e01fd74dac1ffdb80a00940501da0170dac1fc7fb0
  | 0, 4 => 0x600387c124028b252600368031e8e7fe9ffb3f49201ffc90f
  | 0, 5 => 0x500367ff25fe98ed6003804f001b76000dbfd7fdaff4ff6ff
  | 0, 6 => 0xffedc9ae1b482882521ffef305d36b07f9fff3fc9200086460
  | 0, 7 => 0xa209480009000006df8ba6d605804807f1240177dade0036b0
  | 0, 8 => 0xfaedc980e003c0b0027b06f00ffe481aff240378de61fc4900
  | 0, 9 => 0xcfd73f80091b3e8ff209c2c30a3c94ffd7fe4fffb306986c60
  | 0, 10 => 0xff3ffe7ff6ffe18cce0ba496c5d36907e1ff83ff92d8006400
  | 0, 11 => 0x5d36bfc3098c160da01bc4900fe3ff800099f174da01459290
  | 0, 12 => 0xa6fb79fff253ffcfff9f5c90020c841ae1b580006de1be6f7c
  | 0, 13 => 0xa2c97fd164a03f8ffe1ffc970a209487ff6e4174dadffc4900
  | 0, 14 => 0x5d36802e1240338dce1ddbeb35c24806f92403ff92274792df
  | 0, 15 => 0xfffff8741fa03ffdac00012935df6b7d164a7d7cdaf8018003
  | 1, 0 => 0x5904867ffbdf3e0ff01dc7eb0ffffc07e9ffb3ffff61fffff0
  | 1, 1 => 0xff3ffe7fffe03ffffd800007ffff6b67ffb403e0da01dc7ef0
  | 1, 2 => 0x1fffff0fffffe7c1fe0000001e23810f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 149 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 149 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 149 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 149 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 5 => 208
  | 6 => 217
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x518c533e4eae918e4e7101904ccd42af4a7b291d49841e574947a7b548cf6ace48af5d5347fe1e6f468250f4451f143f3fa334e33e6c27083e4624383cc4043f3c8adb583c778dfa3bd91e993b40c2c03974e07035c85379329d73f3324de3df3217f7b031eeb5a130d2d2b92cc1ee642b43d1ba2b32089827b801ee25046dbf24c6ddc1236d2b7b2352f7d62298c30e1fbfbf531e2da31e1c41ce671c18706717b9423b16ea88c316272be615f2d63e156d98451225cd2c11927a61113aa25d111a234f10d1578a1093c78c1081c7760fbb1d040cb403ca0cb0f0eb0bf730850ab156110a97226c09b478de099a4539045e373203a39479033abe2901956e55
  | 5, 1 => 0x9bb1d3f89b2c89f198c532f298bfa3c696f365309639c92e94cf060b93e856549256e27990c6411790b401358fa34e4a8f1cbef18f028b4c8e69d4458e5b9c1a8e4168758d2711818ca6ec3b8c2a344e8a5b0e5e89cff6c588a5ee63885206a2876a7830864426f981f9508681d8f9627ffbdd637e47f7d37e36a1b87cc9b6c57c435b027c315aec7b830d897b7038157b26855a7a62361e7860846176f964a4763acd9d746fff82743d6be16f5d7c956f0dec816ee5a3856ebd3c3a6eb4fc006d6cc1456cf22bba6b7acde46b3d3de66b3d15f669b2a50568111a2b678766a0674ff75465e97d195aedabc0595aa6a757a2fca9579ceba0567cb6dc555bc3f3
  | 5, 2 => 0xe2a8d418e25311a7e17ca09de1626cf8dcab91a3dc1578eed9f00b22d851d1dfd818a8f8d80c2a5bd72a615ad619ae6fd4b5edc8d3cdd285d3b39ee0d34b6981d25fd694cfa1ef83cd33dc4ecc7ec2d7cad0e089c9c02d9ec92a959fc89ac96fc7034005c50cfc40c346c10dc1b8699dc16b277bc131fe94c0912a16bfb70f65be9bd267bbc0772cba5e2504ba12ffb4b7e60ccbb77c56d2b6e92f98b6a3e79fb59fecddb513c08ab3e68840b0e96bdcaf5dab68af580819af4377c3adf650b7a9fff9b7a8ef46cca6f05636a5e2e6eba542467ea52812d9a417527ba28eb24fa2747eaaa26e0e1aa1cf9611a177e6ef9dd8ab199d4672639d2c3ebe9c724763
  | 5, 3 => 0xfd31d626fc6186b5f8d6a4f7f7c5f20cf6d6b13ef6c914d9f672e826f483a934ef252866ebdef9c8eab65959e9ac7055e91e897be79e3ee7e4113c14e3a5b14b
  | 6, 0 => 0x5468cfd85246f9234eae918e4e181c254973cb5a47cf14f8479e5ac5477f15a444a985df44608fe243e863083f1df3553ed527903e9797923e5066413d7cca673d69cb3e3aa3c6ac39f23b44396baf1137f33d3e37b848e4379e153f375c925536a95e29362910ed35c8537932abd2bd31d366d82b4844bd2b02e9f02932dee3286f410227b801ee2659db2825dd97ca25046dbf24cce4df1fbc2dd31c0f70781b3fc826177d485b1616116912c3ea3911927a61111a234f10d1578a10aca41e10710c500ffabc5e0fe011240fa80a5c0f7a2c460e50dca60ca1288b0c29fa380a5e13fe0893e084059a60b2046f0bf6046d0e89041d7e750322b61c00804d26
  | 6, 1 => 0x94214f8293d1bf6e928aab7391f62c1391484bc790f8bbb38dfb50e08d2711818d251d198cef5f288c2a344e8bf2a1508885b5d187e8588e87ac8133869f6fdc863cd907861e251484f7d11f84d010b88289d7c0826b6df982092a6e81b750a681ac4a31802b286e7fc5eb4d7fb17ead7cd87af27cb26194792c266a78d1490b75a9ceb27325903172c2b7ec7036e84f6edab9be6ec086196e2182756e1126bb6e01e2966de3f2776d263ee76c5436476b7acde46b70d9b567d0cec2663d229664ee17b563f25c0d63cc237f62457c0660769a715fd736de5f214d135c3ee5cd5bef55b95b32eab85acf0d6c57227ddb56438df555bbd1f4551d18f75496adee
  | 6, 2 => 0xdd9e58cadd1e0fa6dbfaeb30d90ff314d8f9f269d8c06300d891550bd887ca38d797c291d3461684d32be2dfd2bf3f61d1cd36f1d182bf82d12b9335d0205544cf4fe8d5ce35c959ca141635c7af0354c5095a34c4a0223fc1ead472c1d0a0cdc1975700c16b656ac05ab27fbf98b147bf413fccbdf6ae64bde63789bc67f6b4bc5f6c20bc45387bba2e0454ba154586b437223bb14e5d99b1452999aff00714afbb20acaeff706dac3a71beab525bfcab07f9e6aa84bb06a974081ba912d827a82ef62ba6bd2373a6a2efcea5e2e6eba3f876e6a3e41fb8a3c9ec13a3b891b6a1722eeaa0c7f1789e3895129adf2fac997e9dea970843d39661eed39553c75a
  | 6, 3 => 0xff936efeff793b59ff3c613efea998f5fc39995ffb295814fa5cabccf7570b67f365db08f150752eeff69d78ede69525edb8bde4ecf14e68eca80af9ebabc705eb919360e9a5e9c5e96a037fe4ecff9ee2ec55e1e25e28a0dfe6ef12df4f67d6de1e2226
  | 7, 0 => 0xf150752eba2e045482092a6e6e21827555bbd1f444608fe23ed527902932dee32659db28
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x411000c10206102061000e100000030210241102c8100021000a1008010284100c0100c01020000080100c51020a1020e102c01010000200001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x7906e7342c02d410a0ea0852841cc520c8308820
  | 5, 1 => 0x186212c8e10850c0b46871a26085264ae0e50421
  | 5, 2 => 0x49a08984c2818e932d0b8003131dae80da130100
  | 5, 3 => 0x54eb5460841e889b1e4184014280d0ca6b08211
  | 5, 4 => 0x8e212a1c0820c09ad8ea20c720cc41843109066
  | 5, 5 => 0x81c832018890a283cd8e2d220a202e02c2942480
  | 5, 6 => 0x5c288820e2119c103430
  | 6, 0 => 0x384f40a027939413843038c0771dc9000e70a020
  | 6, 1 => 0x704213b40039c210bc2709c013906109c2039ce7
  | 6, 2 => 0x3c8279b0e139ce1080213842121c2930421384e7
  | 6, 3 => 0x4982149a6108427582273802101c2101c2d68421
  | 6, 4 => 0x20c3109c2009a079510794d873cd960980d08010
  | 6, 5 => 0xb4e9398107106138021804070366c3d10708420
  | 6, 6 => 0x418221380273c8140a26c084a1600e1
  | 7, 0 => 0x7084e1384e7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 318 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 318 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 259 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 259 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 48, 49)] (by decide +kernel) (by decide +kernel) low_58

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (2, 6), (14, 6), (10, 8), (24, 8), (14, 12), (28, 12), (16, 20), (18, 22), (28, 20), (30, 22), (24, 56), (26, 58), (28, 60), (30, 62), (34, 32), (48, 32), (34, 38), (46, 38), (42, 40), (42, 58), (46, 44), (46, 62), (48, 52), (48, 56), (50, 54), (50, 58)]
def r1sG : List Nat := [2, 16, 2, 14, 10, 24, 14, 28, 16, 18, 28, 30, 24, 26, 28, 30, 34, 48, 34, 46, 42, 42, 46, 46, 48, 48, 50, 50]
def r2sG : List Nat := [0, 0, 6, 6, 8, 8, 12, 12, 20, 22, 20, 22, 56, 58, 60, 62, 32, 32, 38, 38, 40, 58, 44, 62, 52, 56, 54, 58]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 7
  | 5 => 29
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe67622b1c1d61870adaba78b6712e3405a12cf9632e840dd0cc14746
  | 5, 0 => 0xfda217eafab0aa91fa5da689d77b1e53d0f31148c7a31cb7c6330426b6cffbabb4e095199fed75619a44a59193787a548c8fef7d89fbf85978657e98762fdc18741428676fec06cc6bc2d2fe5c0cc67b5520dbb9420539b536864a9731ccba4d28e1c4102543ba5624cca6a3226651e713804650
  | 6, 0 => 0xeffd9163d1229a47b88e7d9fb0c2758fa92b752485d3f3cd616ad6cd5f32b75e5e1e4c774e683ff43460b32e1a3d9d911a38d81402274ca8
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aaa0aaa0aaa154011001540110028282828282828280055005500550055aaaa8888aaaa88895554000000000002a802a802a802a805050404050504040
  | 0, 1 => 0xaaaa0000aaab5555555400000002aaa80002aaa80005500550000000000888888888888888801400140014001402828282828282828000111100001111
  | 0, 2 => 0xaaaaaaaaa0a0a0a15401540140014002a8028002a8028005550555000000000000a000a000a000a000000015401540000000002aaaaaaad555555500550055
  | 0, 3 => 0x15555540155555402aaaaaaaaa802a805555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6b16a4188294104a84188e14188c54188a44188204
  | 5, 0, 0 => 0x69e815ab9a12a15a70b16ae685735684ab92b4455915cd3ac8ad0ad3156b0ab22c1a55915c369c2b0684ab500c412a386d3155c15a5eae6ac8a5
  | 5, 0, 1 => 0xe1b4a456882b4ab4e15c55c36840ad0b169571c2b7ab4ab2455cd5a48ae6d8ab5688e15ab9b52ad5c5591eae1b4295
  | 6, 0, 0 => 0x386d0955da684ab6034255c572e684ab6039a15a540e0956f5734255919cd384ab6034412ad40e69c2b50342c2ad40e695645761a12adaee684ab6
  | 7, 0, 0 => 0xe684ab5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8fcf80f8fcf80c8ccc8f070307ffffffff0200000f8fcf80c8ccc8
  | 0, 1 => 0xfd005dfff0000f02ffa20f80000cfdaa5d0000000f3733370000000
  | 0, 2 => 0xfffccc80f8ccc80c8fce80f80000f070307000fcf8000fffffff0307
  | 0, 3 => 0xffafffaffffcf8fcaffea
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcfffcaa0f0005cccfcc50f0f0ffacff0cfa0f000af0f0f058ccf0c
  | 0, 1 => 0x5f00ffffff000fa0ff00af0f000cacaa0c50c0f0ca33303305300f3
  | 0, 2 => 0xfffffccaf0f0c0ae0f0c0ffcf000003000300000f00000ffffffff0f
  | 0, 3 => 0xff0fff0ffff0f0fecffcc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 4 => 3
  | 5 => 38
  | 6 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7414b212d5c2d172321f993
  | 5, 0 => 0xf6a6e839f64d55eef347856df18e07f4f000ae98e276f2b0e04aa215ddf667acd759293ad14ec233ca011d10c643154fad9b8ff1ac1fffb29dd492579bf2f7f891954e3a915cd8777205c58969386e266636bf3862865e7d5bfc8bb44a70dfc0487f2308482ccf6f42cf0c204182c6d03b0dd74531c95a622a9f4d6117c52d8717b655ee15384fb3119b0c630d4f12330c99170a05dbbfc9
  | 6, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeac872f5e8b9f5ec8ea4e5cfaca21300479e7b792b9c0899408159b5297d2307bf4a8681084a759e843ee011902957f7c720b8053b12ad22850c99170a01faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x41103c8103c4103061030e10302103000020a103000010000300000c4100c1101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100
  | 5, 0 => 0xc56b2a69466466444864467666540232
  | 5, 1 => 0x2412b6
  | 6, 0 => 0x323323246336634334233
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (2, 6), (3, 7), (21, 5), (14, 6), (10, 8), (24, 8), (11, 9), (25, 9), (11, 15), (14, 12), (28, 12), (29, 13), (14, 15), (16, 20), (17, 49), (18, 22), (19, 23), (19, 51), (21, 20), (28, 20), (21, 23), (21, 53), (30, 22), (24, 56), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (34, 32), (48, 32), (35, 33), (34, 38), (35, 39), (35, 51), (46, 38), (42, 40), (43, 41), (42, 58), (43, 47), (43, 59), (46, 44), (46, 47), (46, 62), (48, 49), (48, 52), (48, 56), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [2, 16, 3, 17, 2, 3, 21, 14, 10, 24, 11, 25, 11, 14, 28, 29, 14, 16, 17, 18, 19, 19, 21, 28, 21, 21, 30, 24, 25, 26, 27, 27, 28, 29, 29, 30, 30, 34, 48, 35, 34, 35, 35, 46, 42, 43, 42, 43, 43, 46, 46, 46, 48, 48, 48, 50, 50, 50]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 5, 6, 8, 8, 9, 9, 15, 12, 12, 13, 15, 20, 49, 22, 23, 51, 20, 20, 23, 53, 22, 56, 57, 58, 31, 59, 60, 31, 61, 31, 62, 32, 32, 33, 38, 39, 51, 38, 40, 41, 58, 47, 59, 44, 47, 62, 49, 52, 56, 51, 54, 58]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 31
  | 6 => 607
  | 7 => 985
  | 8 => 299
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9ff3e67f0b89d84e36e83ecdf092518d2866842b9d0b8acb251b738a4899814a2ff17439c6489df91a3b17291262c628aaf25e877cb72c477c0c6b5667ab46a6421621263a3dd026100b81b57cb2fe9534e83744482e2534329a924388318d727818dc71f70ba5d1f314d9a1cb0fc1516507c2810c135dc05aad1f9
  | 6, 0 => 0x1d4b3bbb1bfdf2541b747ab71a190b4419ffa78917c3a69d178d617e1708ff1516cb04aa168561ee16754f001603466915ec3cf4158a6e8a156d853f147427dd1400c12f13482b5e12af6c851267e1be1248a11511efecd411274d23110c79011044220f1004b54c0fa53f230f47b66e0f468fe50f0723220e46c09b0d8463c70d5e83790d213aee0cca5b8f0cb431cf0ca3b5de0bccdd8b0ba7f0c70b231d290b1419d90ae3b0660a3fef1409a7e2cd09839f5f098061070942b70108635ee1079dc4e8073807f0072b874506f8095306c31f250687c99b068345e50498a6dd03ecc48203c1d79e034537ac01949d8e00970b64006244bc004dcc30003983bb
  | 6, 1 => 0x3ffd5c943f7e6b503f73e4f73d6089e83cf59fa73c97b1a23be9d49e3bcfa0093af777873a9b6ad839feb07539fb5db83977f38b383a77d136e641553654698f34a4eb573357f6ef334f4b8433049af532f9c3b4329039f6327b201f319e4bcd311e522f311816903030beb52f19cddd2ee8cbde2e8e9e7d2e0e27082dc04a192d7869a22d4ed0932a9652ee2a4f350e29f473a129b6793629b56a21298daf6228d82d2228b08f2d2791efa1275a0e7f26ff6e5d261957d7243024e22417a42e23a53f7823599487234953f3230caaff229e705a2283336222725c4621e5bb42209b5dd3205d5b6f200a15c71faa53541edeee741eda56131e14f4d51dd9bd55
  | 6, 2 => 0x5610b32655f28404559c0afa5532c42f54e468db549158c554761e8b54703f9a5427cfbd5409510f53319f33528a2a08520bf1f551bee76f51278ed850a59ec850a17daa50974e52506210e75061fe0e4fd3c4de4f85d0be4f8270bd4f1097324df309fc4db7e2be4db5e3764cb19c2c4c73adc54c58a61e4b5c0cb54a6ca5344a0de7e64a08c08b4971ec70495345634931c4c848737032484bb05447852ce0473265e84707790446e5253646e4515146a72acb468d23fb4671c686456d4dbb4555b0fb4546b16c450fb0de444d540a43dfafd843a66a4d434af58643253c5142de58b442d9c053429e41fd41fed00541f1f9294120d677406493374034b735
  | 6, 3 => 0x7020915d6fe98c426f3fa6fd6f1b37de6eeb5bdc6e3cbd376e043c1e6dd94f3a6dc7d5696dbfd48f6d3049b76c0465986bc66b2d6b6dfd9c6b5b7b406b3f9cd46ae3bb9169a24dc168b9e66b67d06b1e6744bb9866427f5765cb661464937611640d757a639bfd766386f8c1637dd59062e53e71621440fd61eeb3da61d80f3061b428b66146de9d60a05d566024e6cc602167ff5e6a35095e498fb65e41f3575e0b954b5dfe1ab55db6e07d5db3ccab5da858db5d013caf5ce704d55b49d8815b18a40e5b0621b25a3605d15a2df66b5956b601593459cd5912af5458cda01a5816730e57b0af525739aadf5738c89657333aac571940a056ef620a564852af
  | 6, 4 => 0x8b6f8f5f8b392fdd8b30229c8a3daa5789d009e789cc0be388f5172d88b71cc28892e051878e82d6860c086c84bbfa3f84a1f565849fc79684075be38401eb20831e5a5a830677ff8296401f8274852e80df35c78022c1217fc528e97f7fc9267f707bdf7f405c637ebfb6277e9216c57de341247db8e7097d910eeb7d5973207d56143e7d1219947c344bf57c0b4faf7bee887e7bdfce387ba061757b7dc8c77b3832d67b1216037ae169ca7a1b27d478e3bdaa7840ce977808bb4f77401dc676db8c4b76adc76575be51af75717c26754b75e27509b5ab74e8cf9f745170c374297a2b7397e2387364daac72f04f2a722375c470fa02a4709f4137708793b1
  | 6, 5 => 0xa39c88c5a2ff1743a2d1122ba26b1effa25ae2bea24bd05aa219dcb6a1a0f165a143bc1ba1089a83a0e7ceffa0caa0189fc578369f7d33079f55f36b9d30def79c8dd01a9c4138ae9c18e74f9bdd91c59b77bf609b4c2a139b27dcd09a8808849a0a5bc499a5241a998a71489948ba8d99428cac99179fc898f04cfc98ddcaa098b6bf8b9783ff35970ccba4955cffc695259cea9504f7d594c70af8948c8cf8938dc2bc932599599308ca27927bb89d927202de923c277791c547299180cfe5910948219051e829903bfae08fc5d56d8f96905d8ee932258e38a9828defe0e48d9486138d8ff2cc8d37f1918d1c941c8cf897fe8ceac1a68cb8c27c8b8de4ab
  | 6, 6 => 0xbfdcfc05bfcadd86bf9f019abf666da2bf4b9453bf27ec29bef8e3c5bef29f87bea16f70bd4824cdbcb629cbbc691f45bc39d56abb836975bae9cff8bac981a3ba6ed4b9b95c6a06b931e345b903f315b8ce435ab7b1a1beb6e03558b6396c22b617068eb58bb16bb55105a1b5165039b474b0cab3fd7d39b3db174db3b5a2cdb2af332eb258eb63b24db15bb1f97e39b12b29d5b10f849ab0a8cc00b0142e15afe94131ae65ea58ae4c15e2ae295cf7adcf7427adb569b6ace329a8aca685adac59af4cac420587ac146625abf19a83aa14d430a9a12856a989727fa852714ea7d958c3a5c1ad00a507e2e2a4f45d4ca4e1e686a4dea877a3fa2576a3ef2ec3
  | 6, 7 => 0xd873e9cfd87014bfd82f887dd69c7eefd581c8ddd55ba823d55324bed54c9a81d521ad9dd4c9ad21d4a83640d35d9348d2dff55cd2a5d36ad26435e6d1c0e224d12fc961d0aa0518d076d979d053618bd0425244d0203714cf9fe4c3cf64d69ccf34be5fcf2569d9cec1f621ce4cef78cd997d95cd8addbacd2cb4f0cc5e608ccb287210cab22979ca5a1dacc9c0c485c9b6a5e3c9995479c9683370c959e7b6c9410db5c93ead2bc915bab1c8e24c18c8de12b7c84ff1fec7e568fcc7358ee6c723f55dc6912979c68c931bc5de625bc5893a07c581faa7c4ca0a58c43070dbc28a9bcec280091bc24b2f0bc1cf5a0cc10820e4c0c9252cc0b5521bc074ba6b
  | 6, 8 => 0xf2323363f22803f4f1b2c03bf19ed5eff1701c09ef7727a5ef43a6fbef3e15c7eeb193b9eeace534eddb106ded7b6333ed2150faecb73138ec24c627ec23bed0ea41573de9d26d90e9cf7b64e9bc24cae8e16311e880f709e859cfb9e8130eade8118df5e7b36819e6fc12ede6f1d87de6d12609e6b6a718e68a060ee64a994be5fb66f2e54a1c88e512aff2e4e2e5e5e407aa48e39955eee339482de305bad3e2c3b4e5e283b555e22032ebe1d2aa66e14b170ee0fab65ae0f1960ddfed5a42dfc26d5edf3a5626dec89ad8de417ab5dd26cdecdbcbcaa6dbafc56bdb4002cadadf9f98da657908da12d913d9ebfdafd9e2dd62d8e6f50dd8a0bdb0d8886d67
  | 6, 9 => 0xffe950a8ffcc8133ff10e480ff09a572fec4a205fe9be3d6fe2c5478fded9a48fde247a2fdbd37b7fdae2d85fda28674fccdb276fc7398a8fc539f13fb2ddc00fa351dbff9df3762f9973a58f903b8f9f8fb8b5ff8d39dbaf6644ec9f654fe0bf5a0b63ef4b7de46f46b5a0ff42c8a9bf3803ce8f3190e73f24c59b8
  | 7, 0 => 0xe499dbe0d5e83790d2ccb870d1a20270d16ec7b0ce1239a0cd494d50cd48c5c0c86d19d0c3154750c2d1daa0c00178c0bd00f4f0bcb627f0b84a54b0b1419d90af1588d0a200d4a097f4255095537f908d21a8508bd92c0089e50d0086df8bb084617540835910107793dee070b6e2706d33f7406b6b959069a0df006675ff6065bbb96064fcace05ab6a7705a82a2b05a7c76305640497053be41f0532d23704e3ea0204d064d1049176ec04710008043b15610407e4e403f5a3180351243e03274eb402e65fec02a877cd028e484802213183020165f701dfe0b3018c5de9015f401000e24e89009d282a009978f500918f1c0069d022005394b1003983bb
  | 7, 1 => 0x1eb1f0a11e8931f11e4adf571e0ce4ec1de8a87b1daf8ff81da4e0dd1d6c46091d05f3ec1c9476741c6686f61bde7d8b1b50f3c41adb9ef91a6bf0781a181d6d19f58fc0196c97d41929eff619045873181b6ec817ca4d58178afc101760c7b51714a0de16f8c3a616a0d74d163d204d1586e4e01585bdc915653d6814c64409149a4ea1146dd678145b541c14157e5113fda56313deb8c613ad7a421357233a133bd655130eaf3312ed65f812e6d71512935df61288b0461267e1be1194d57e11881a5e112ec5f510987933108dfb0010886d161082e40b1067de2d105c4fa710449474101cf3100fd2311f0f47b66e0f4449ac0eeac9300e6190cb0e5684bd
  | 7, 2 => 0x2d903f452d7eac952d7454d32d365a682cc994be2cbb319d2c8eb4552c60eef42c33d7192b411ce62b08aee72ad2a9b42a6bb0532a556fe22a4f350e2a1cd3222988c78b29836bb12961a8832959b20128e13c0c2898a3ce283c9c4b27bf8f032791efa126f630db26f3c2d426c65b7f26b56114268b8afd260e7d4425fd7cc625fb5ca025db175725cd4ba5257d279f255eaa50251b9d9724efa82f24cde72424b39988245dbecd2452fef12414ac9723efb985238685eb237b121b2346b737234439c92343ced922ed363622e5baf622725c46223fc74c222383cc220e8aa621fcd0dd21ea349621d28361219c09a22133656e20a83bda1fd4e8051f11e318
  | 7, 3 => 0x41953c0c414e706241055e2c40e06b1a403aa2ec3fdde7cb3f5076ed3f3f11bd3f313b653e82574c3df6acf93d98ed6f3d03c2b33cc314d03c4e2a8a3b22fa393aa0418d3a75749a3a6372fa3a2919be39a5cdfd3977cb6c38f9f1d038edfd5c38c5ae493899b8e138610513380d240236e6415536c90eb036aa31883620a030359ae37e35747c403572de9c34b3185b34a7e73e34824e4b34451313341c5d5033ba3607339c10c5339a8ea9339a4d6d32e8b81232a1c46d3227dcef31e1e8f431b6f59e311656bb30d3ff15306a22ed302c87ea2fa75c792fa0d4092f840f8b2f6289282eb3210d2e73ac012e65c3952e51c96e2e1f778a2dfa3a6b2dd5e411
  | 7, 4 => 0x529decf75271f78f520bf1f551e1ba9751d54e5151a3c9f05142489f5135c4a85102dbdc50fabb2750f4e59f50d9319f508168075047ce894f4280084f0a25424f0a1a614eb232304e240b844de1bf624d2885244cc3be474bd0eb074ba266b94b8f344c4aee95694ae179954acace284a7deab249ec05f449ca78f449b03c2b495345634935d2714879a973485d290d4859eb604819470e47ef23c547a37985479792e1473c5cb24680f1ff467e11b74623f1104597e229457ce102451f459644e3171544a7958744699b1c43e863f143a1de0c436f320742dd4d4942a5c7fd4292c41e42496c59423d3c4e420c4f2c41be98b941b7690441a44b1d4197cdb1
  | 7, 5 => 0x60d35735608f820d5fdd15045fafe5d65faa2c4f5f83829a5f59a4cd5f16df6a5ede3a695eb0a15f5e74deda5e3814425e33dae15e1161035df298bb5dd47c0b5dd366985d97f1e35cb8464b5cb715065bd98c4f5bc6de3d5b7c89cb5b6f09f15aca5d735ab8a9c85a5f46385a24817b5a1fd28259b7ce7359b62679598b2bff58acce975874c9ef5830905d5813abce58039e4a57f295f25790cf045725223656dc016156d1a6d056aa4098567c05d556186cc355eaa36555e3028455ac70c555aa677b5539a68b5532c42f54f4c9c454a15c7d548cc5b5547db4535478803b542a9fec53f7379a53dc75bd538f338b538a35da537ad372535d66b75332a6d7
  | 7, 6 => 0x6e804f296ded4b716de2735a6dd70a656dc9e3346d7b8cdc6d72199c6d4f0de56d3049b76cfa59176cb44e0f6ca5bfe46c9140786c873f416c42b8326ba2e3c56b9ca6a46b78b4ba6b1fb7016ac5e7666ab49fc66a6356dd6a2d755669c1e80369b46fdc69b06abd697efa2a69716f0568ff83c268fcf56368ca237d689eda7668377a7467e20fe067a1484c676e9c476769aa1e675e66dd672e5981671277b566ff9a2666dcb78966c0728d66704cbc65cca1a3655534b065542bc0654c14636539ae4664f5aced64e21f4364a6aa8e63fa268d63d8096f63b72ebb63ae5c0963668026635ccb6462ef45bf628c736e623567bb61c7627361ac3cee611e6025
  | 7, 7 => 0x7e7ba7e07e5eb0787e2ed4767e2a12b67de5e2f37da917f67d6e825a7d68d6d77d0b4e037bf200327bdfce387ba061757b38ee6a7b248c767b09e3c77aa9aad87a831aff7a5716df7a451b037a2be2bb79a9ddf4795984b57956335e79524ef179200ff078f4340478accc34788c2ff5786dfc59784d1d88784cf58a7836797477dbdffd763327937613d0ac75a2edc77588598474f44fdf7480d2477438a398741f22697419a07b740c8849739742df73944620737229507357c9947319f25872dc9b3e722375c471ebea7c71e57b59717d774a7128b0c3711b87ca70f7a15070e4db9b708db2d5708a5737707381e2703567c26fd9346f6f8e9e8c6e9fdaee
  | 7, 8 => 0x92ce46f592bd2e2e92baeec892646ea391e1923691b3d82e9180cfe5912940e290962ebf908d554b9007b8408ff1b1598f8ae5e98ed298248e032ec18d9ebf6c8d9225708d7e646a8cfc5fa38c8b20b28c7cbb378c491a168c3afb688baa2aad8b55b5f88b52631d8a962e7d88d6051288b5fc048869664f87e29fff87b698fb87a221e2870d7b5f86eeafff86c5e43386819cfc864773ab859d96c68574e552844d2e4584075be383dbb22d83c51d2483324e8f8277192481d2d0d8817986fa8167be348130b740812d517a8127829e80d3e75480b4f6378048c2d5802e8dfd7fcb0c4b7fb81bdb7f8b9f887f821f9d7f2619507ec9c7b37eb814087e831f97
  | 7, 9 => 0x9edb5df39eab00239e672afb9e58602e9e56811f9df418fa9de77efe9dd6d0349daa7bcd9d7c221c9cd4d4749cd214c59c6f382f9c6d66999c3c10989c18e74f9c029e899be75a369bdd91c59b6f9ad19b6c59759b27dcd09b045d659ae20b659aa049789a8d7d6a9a84bbe69a59886c9a43ff869a3d974f9a25efa499428cac99179fc8990ffb6b990e95b298a20661989affd69836ef2697fa955c97e41072979e9579974998829747c8749716c0be96d8c6539694eff2964c72dd96150b84953aeabf952d57ed9507779f94ad78179481e9869466acaa945f6d9c94412ab393f1ac0093e29c4493d352ba939314a6938b73e29341301993380fcc931cfb56
  | 7, 10 => 0xb46a988ab4265a72b320141eb274a0a9b1ea3e9eb1918fb0b1514e89b02ea413b00e18b2afbef88aafbbda67af96e521af6a54ceaf552038aeb5b1dbae49084eae1bfba2adf95653adb0dd5dacc491bdac6a27a0ac2c1e29ac2a5629ab42051eab1cd5c8aada1574aad28419aab59f25aaaa4cddaa82d705aa0b2f28a9faaec3a9744f92a8cc5a0fa80cd805a7352dc1a71daad5a7153f15a6ddb1b8a6d49e51a6768364a582b17ba57ee11fa4d35194a4bc2e99a4b7b929a497a2f7a428ac48a39c9fa5a307e057a3045da6a2d8c486a219d787a19e83e6a1937491a18ed7a9a0fdb8f1a0cf4f11a0230024a01eb416a017d7709fb4079d9f67cab99efdaaf7
  | 7, 11 => 0xc9f3d846c9e8e892c95b1a9dc8f8b2c0c8e928adc8e42245c87a937dc7e4a5b2c7d0e849c722c4afc6d99631c673f56fc62abf24c5f38594c52094e9c4cf2a05c47bb400c45b15b3c405f0aac3161243c22b236ac1009540c08d3a5ac083fda1c06ea26fbfcadd86bfa287cabf4cd366beab9042be9e61dcbe715530bde6a956bd4cae9ebbb190d4bb386982bb35131dbaffa66bbad83093ba7dee50ba3e134fba35e8acb9c476c0b9720104b93e8312b8db78a7b8d80bcbb8ce435ab8bd4e66b8b4c543b893cf1fb88ec8b7b7d2bcfab7984b7bb7901f62b765a26ab7401fceb73d5cbeb6ba5908b657f013b5ff4747b59e2c06b58df277b4bbb986b46b6fb3
  | 7, 12 => 0xd853c8cdd83420ded8291b17d825c4b2d74e1571d6c25242d697a97cd6769ea1d5fede1cd5fe0fffd5fbe00cd5ba5b61d5a576d8d57fac65d57f7a4cd55324bed4c9ad21d4a6262ed470aa0dd466f399d430d163d42e0e53d3fcff7dd3eac63ed3571d07d30500dbd2b65212d28c47b6d24d8852d248728ed21b65e2d1aafba8d16ca0bed1256833d10c1a82d103d0bcd0f86a60d0eb8f21d0203714cff609b7cfb83305cee27a34ce4aed5fce361821ce317d5ace07748ecdaffc61cca51854cc51631ccc4c6a16cbacd557cb877e07cb7d8f0bcb7d4e04cb76685acb69ce5ecb4f5e73cb349801cafc3a61caea07e8cadd4cc8ca9f525dca867fc3ca546425
  | 7, 13 => 0xe77177a8e7566ab9e75621b1e6e489dbe6d3c175e6c7ab20e66072a9e62b425de61c5f1fe5eae77de5dccf07e5d4d3dae5ac919ce5a0141de59d96b3e3f252bee3ac7695e30daae8e30baba0e2f9a903e2d89e1be2cbffe1e2a3a791e29aa3b0e1e94c04e1c1fa4ce112bdb2e054a0c7dfed7db2dfb96348df85cadedf51b9fede9849e3de8ede08de7d5890de49630fddc18e54ddab454add27bf43dd0967ecdcdbb855dc9dbdeadc93395fdc8e32f7dc53f17ddc3aed60dbfcf2f5dbd2e899dbc31d8bdbace4cedba1d926db96031edb94eee6db73afb5db5079e6db1db9b8daf13c0cdab341a1da46e11dda34e9b4d99d9646d8d386a4d88225c5d85c64d4
  | 7, 14 => 0xf8d39dbaf8a778f9f848f742f82aba96f821a1bdf7c46fa3f795dc06f789927af7771c07f7568747f6b5bc52f690dbe6f66b780df66671a5f644b462f5ece40cf582842ff56e4c46f524d273f4a6bcb5f4a423e9f48492a0f4782ca3f3eb797df3dbc5eff375d4f4f34b22e2f2d6ebbff2b10a64f2372064f1fe0360f1de31ecf1af66a1f165d328f04df3e5f047ce9cefdaafc1efafc2ddefa703a7eee43796eeb4623aee894606ee803053ee064d01edf34286ed2cc7bfece2a26cec452a34ec41d777ec4191a9ec20b13cebf3a490ebea4874eb9e1ad9eb7e1f2aeb222eefea5edef2ea4976adea2ee938e95e1494e8bab8e2e881f5cbe85a7ff3e818f2fa
  | 7, 15 => 0xfffc5d35fff69ef7ff945926ff57afedfef815ebfede9f94fe9be3d6fe24198cfdeaed64fdbecd86fda28674fcbedbcdfcaa14ddfc9a83c2fc8bca0cfb88fb78fb50f6a5fb2abd33fb185e60faea6e76fa4e962dfa00f519f99c3aebf98fd556f93c4d6a
  | 8, 0 => 0x30797d6f30452eee2faf50962d505d862c9d909e2b3aadc32ad2a9b4292e66d92781934226c74c06268e2ccc24f1d90e2358f6eb22d42c94225227cd21f40ce01f96edc61f28e87e1eaec2be1dbf2e791d291e511d0c61251cc1ea541c1a73291ae554351a28899f19e4b477180f157b179ba568178028051728990216ed244d168319a4147be17a141f8fdd140ddc3213b478a212b53745126ac74e11c9fc591147c85c10dfc44d107a54a00fff73020f970d4b0e49fc2e0de1f81f0cd4669f0c5bdf350bedd9ed0af1fed60a4a180909efeca509d69a710907828d07793dee073b438306d33f7404e466b6031fab5e02c7e1c6028b04db01dd076b00f26ece
  | 8, 1 => 0x6983d67d679e3ab867712e0c67360e8c655be55d64ede01564bb1a686438425e6430b85d63ff7f4763d8096f61b0ce8d608a602b603fd0125f938c875e4e7aea5a24f22f595bb8d458bcfd2355da718055c46a9953d9ee5053ad13b652652dd5509cfade50556e95502df8bd4fed6a864fc5f4ae4e828a574e2dd3f54e240b844d2885244cd3f7294c1021324bba97004b550f714716cec646f3f1d646e757da45d1eda14514c0b444aae8624307780a42de074341e4c453400015073fd89f2f3eca17bc3c8ae61d3c79d3023bcc4b8e3a2919be3a1aa6c237a8b67b36aa157736209e153578c84e34bd92e333dbc03533ac49493263f9b831c32ec330c2219f
  | 8, 2 => 0x9b0132a198a6ec6897e41072977c745d95f2f054958aec459552255f94ea21509408740b93a06ffc92e1305c91ffdd07917f8e9790dec3a290c13cd38f95124e8ed4acb68dbf9f568cac4f718c27a7848c0b847c8b9a7c8c8ac1d32889941c668911bc248726336287052ecb86ac8c4885a3bc0f859d96c684fccbd184d2c17583b31a7d836a9b7e83490ab082fc96368128f3f3810644fc8077f719804dee4d7dd7bdf57dc3c7c37db0481d7c3a52057b2a9c047ac297f579200ff078ba6f2e75b7bbb0759045d873e927a173d320ba73a4843a739f2b397391a15171e9018971e3fb216ef35e706d7ee3416d7b8cdc6d16df326afb3f026ad542766986998d
  | 8, 3 => 0xd304bc80d2eeb599d2598addcff609b7cedaf033ce904c00ce1b7673cdef810bcd52d7cdcccd458fcca5cfb7c9d81675c972257ac7abb727c70cbdc8c66c1ee5c5825014c52d073fc5164b1ec4d9d7b5c3753fb4c2d474bfc18ac36bc1522335c060a091bfa4fd38bd15572dbb553d6fbab4727ab9a8c71bb96ac126b940c30cb7aa7e56b7794bf6b750509fb5e0fc76b535655eb467ab42b3c7f7b0b399a266b19e29acb0316723af99e6ccad7136f2aaea7c7eaabb0592a99d0106a9536d8da8fc3611a8aceb64a7de7870a6ea9da8a6cb0c5fa6bea662a61c3eeda558841ea3bd12ada3ac4ce7a0c6aa12a08ce91fa039bc459befd61a9bce994c9b87d20b
  | 8, 4 => 0xff0a3806fdf4a2a0fcc46471fc327fb3faa3a2ccfa359d84f98cef47f7a272fef3caa704f1de1c4aed6973f8ec9f0221ebe13684eb406b8feb0c2808e9f6ba3be7baf5ffe72b167be6f9921ae6918e0be68b8cd2e62388c3e45de151e2182b15e1edd638e0b0bd65df0b1436ddb2f137dd44ebefdc9be9a1db27b5cbd9e2caf7d7c3a15ed7a6873cd7621756d71460e3d6fa1347d6a4388cd65b2656d6494dafd6363344d5be2d13d533aff5
  | 9, 0 => 0xf9554771f92dd199ee12c54de5f2c308d43a869fc09075edc02871debc1d1430ba47a138b749d50ab03b1c5f8ff96af68f8b65ae8061f03262a89ff75d017f5144efaef63ef2c9303e51fe3b3d084ce7358f846f242a74e0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f0f3f3f0f0f3f3cccc3333cccc3333fffff0f000000000ff00ff00ff00ff00f0f00f0ff0f00f0fccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffaa0055ffaa005500000000ffffffffff00ff33ff00ff33ffffffff00003333f0f0c0c0f0f0c0c0ffff333300003333f0f0f0f0f0f0f0f0ccccffffccccffff
  | 0, 2 => 0xffff0000ffff0000ffff000000000000ff00ff0fff00ff0fc3c3c3c3c3c3c3c30000ffff0000ffffaaaaafafaaaaafafffaa0000ffaa0000aaaaaaffaaaaaaff
  | 0, 3 => 0xffaaffaaffaaffaaf0a5f0a5f0a5f0a5ffffcccc00000000aaaabbbbaaaabbbb33333333333333330f0ff0f00f0ff0f00f0f0f0f0f0f0f0f5555555555555555
  | 0, 4 => 0xfffff0f03333000033330000aaaa8888aaaa8888ffaaffaa00000000ffaacc88ffaacc88ffaaf0a0ffaaf0a0aaaaa0a0aaaaa0a0ffffffff00000f0f
  | 0, 5 => 0xafafafafafafafaff0f0fffff0f0ffff0000f0f00000f0f0ffff0f0f000000005555505055555050ffffffff0000ffffcfcfcccccfcfccccc0c0c0c0c0c0c0c0
  | 0, 6 => 0xffff00000c0c0c0c0c0c0c0c00000000ffffffaaffaaffaaffaaf0a0ffffffff00005555fffafffa000000000055005500550055fffffcfc00000000
  | 0, 7 => 0xffffaaaa00000000ffaaffaaffffffaa00000000ffffccccffffcccc0f0f3f3f0f0f3f3f0f0f0f0f0f0f0c0c0000333300003333aaaaaaaaafafafaf
  | 0, 8 => 0xffff0050ffff00500005000500050005fffafffafffafffaf0a0f0a0f0a0f0a0ffaaffaaffaacc88fcfcfcfcfcfcfcfcf0f00000f0f0000000000f0f00000f0f
  | 0, 9 => 0xffffc0c0ffffc0c0ffffffff0000cccc0f0f0c0c0f0f0c0cffffaaaa000000003030333330303333ffffffff0000f0f000000000ffffccccffffffff00550055
  | 0, 10 => 0x5500000055fffffffff0f0f0f0f0f0f0f00000f0f0ff00ff00ff0fff0fffffeeee00000000f0f0e0e0f0f0e0e0cccc0000cccc00005555555555554444
  | 0, 11 => 0xfca8fca8fca8fca8ffff0f0fffff0f0f0f0f00000f0f0000c0c0ccccc0c0cccc555555555555505000550050005500505555444455554444ff00ff00ff03ff03
  | 0, 12 => 0xffaaffbbffaaffbb0303030303030303fffff0f0fffff0f0ffffffff0000ffaaffffffff000003033030303030303030ff00ff3fff00ff3fffff0000cccc0000
  | 0, 13 => 0x50005000500050ffaaffafffaaffafccccc0c0ccccc0c000000000ffffeeeeffaacc8800000000ffffffff0055000000000000ffff0f0ff0f0f0f0f0f0c0c0
  | 0, 14 => 0xffff000000550000ff00ff11ff00ff11ffaaffaaffafffafffffffff00110011ffffffaaffffffaaff00ff00ff00ff3300000000fffafffaff00ff05ff00ff05
  | 0, 15 => 0xaaaaaaaaababababcfcfcfcfcfcfcfcffcfcccccfcfcccccfffffafa0000000000003f3f00003f3fff00ff03ff00ff03ff00ff00ff05ff05abababababababab
  | 1, 0 => 0xffff3333ff00ff00ff00ff0f0000ffff0000f0f0ffff005500550055005533770055337700000000ffeeffeefffffcfcfffffcfc0f0f0e0e0f0f0e0e
  | 1, 1 => 0xccdcccdcccdcccdc03033333030333333f3f33333f3f3333ffeeffee00000000aaffaaaaaaffaaaaffffffff0000fafa005500550f5f0f5faafaaafaaafaaafa
  | 1, 2 => 0xf0fffff0f0fffff8888cccc8888cccc555555555454545400550055005000505555555550505050fffff0f00000f0f0ffffcccc0000ccccffffc0c000000000
  | 1, 3 => 0xcfcf0000cfcf0000f0f5f0f5f0f5f0f5ffaaffaaf0a0f0a0ffffffff0000fcfcaaaaaaaaa0a0a0a0ffaaffaa0000ffaaaaaaababaaaaababffffcccccfcfcccc
  | 1, 4 => 0xfffffafaffffffff00003f3faaaaaaaaaaaabbbbccddccccccddccccffff0055000000000000ffff0000cccc00000000fffffcfcfffaf0f0fffaf0f0
  | 1, 5 => 0x55000000550000ffaaffaafca8fca8ffffffff00000505ffffffff00050005ffaaf0a000000000aaaabfbfaaaabfbfffff0c0c000000002222333322223333
  | 1, 6 => 0x5555545455555454f0f0f1f1f0f0f1f100550f5f00550f5fffff0f0f00000f0f0055004400550044ffff0c0cffff0c0cfffff0a0fffff0a0ffff0055ffff0055
  | 1, 7 => 0xaaaaaaaaaaaaafafffffffff00500050ffffffff00000055ffaa0000000000000f0a0f0a0f0a0f0ac0d0c0d0c0d0c0d0afafaaaaafafaaaaffffffff00001111
  | 1, 8 => 0x101010101010101fcfc0000fcfc0000f0f0f0f0f0f0f3f30000cccc0000ccccffffffffcccccccccccccccc0000ccccffaafca8ffaafca800000000ffffc0c0
  | 1, 9 => 0xffffffffffffcccc3333333333330000ffffffffffaaffaaffffffeeffffffeeffffeeeeffffeeeefffffffffcfcfcfcfcecfcecfcecfcecfffffffffffff0f0
  | 1, 10 => 0xfafafafafafafafaffffaaaaffffaaaaffffffffffff00000000000033333333eeeeeeeeeeeeeeee0011001100110011f0f0f0f0c0c0c0c00000fafa0000fafa
  | 1, 11 => 0xf0f0f0f0fffff0f03333333330303030ffff3030ffff3030ccccfcfcccccfcfcaaaaffffaaaaffff000000000000ffff000000000f0f0f0f3333303033333030
  | 1, 12 => 0xfffff0f0fafaf0f0ffffffff0c0c0c0cffff00000f0f0000ccddccddccddccddffff0000ffff0f0ffffffffffcfcccccf0f0f0f0f0f00000a0a0f0f0a0a0f0f0
  | 1, 13 => 0xf0f0fcfcf0f0fcfcffffffffffffffaa0000000005050505fffffffff0a0f0a0afaf0000afaf0000ffffffffffeeffeeffffffff0f0f0f0fffffffff30303030
  | 1, 14 => 0xfffffffffcfcf0f00000000000003333ffffffffaaaaaaaa0f0f0a0a0f0f0a0a0000fcfc0000fcfcfffffafafffffafaffffffff33330000fcfcf0f0fcfcf0f0
  | 1, 15 => 0xf0f0f0f0a0a0a0afffffffffffafffafffffefefffffefeccccccccc0c0c0c0fffffffffafafafa0000555500005555ffeeccccffeeccccffff0000f0f00000
  | 2, 0 => 0x3030303fffff0f0fcfcf0f0cccccccccfcfcfcfcccccccc0c0c0c0c0f0f0f0f0c0c0c0cf3f3f0f0f3f3f0f00505050505050505fefefefefefefefe
  | 2, 1 => 0xfcfcfcfcfcfccccc03030f0f03030f0fffffffffc0c0c0c0fcfcececfcfcececcccccfcfcccccfcfffffccccf0f0c0c0fefeccccfefecccc0000000055555555
  | 2, 2 => 0xcccc0c0ccccc0c0caaaaaaaaaaaa8888ffffccccfcfcccccfffffffff0f0c0c00000111100001111ffffffffcccc0000fffaffaafffaffaafffffffff0f00000
  | 2, 3 => 0xffaa0000ffaa0000000000000f0fffffffffeeeeeeeeccccccccffffccccfffff0f0ffffc0c0fffffffffffffafafafaaaaafafaaaaaaaaaa8a8aaaaa8a8
  | 2, 4 => 0xc0c0f0f0c0c0f0f03030000030300000ffffffffffffaaaaffffffff03030303cccccccccccc0000aaaaaaaaaaaaa0a0fafa0000fafa0000ffeeffeeffeeffee
  | 2, 5 => 0xffffffffffffc0c0ffff0303ffff03030000000000550055aaaafafaaaaafafaffffffff0f0f00000f0f0f0f0f0f0000aaaaaaaaa8a8a8a8f0f0a0a0f0f0a0a0
  | 2, 6 => 0xfefeeeeefefeeeeeffff0000aaaa0000fffffffffffffcfcfffffffffefefefe00000303000003030000050500000505fffefffefffefffefffffffafffffffa
  | 2, 7 => 0xf0f0f0f0a0a0a0a0ffffffffffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x5034120100285806090280142e160185000a070a808020050500c0c0100281c06140004d40e030100424a0708824021050383c120100280c04010003940e0d0481400a0c018240a0050380c160500282806090400140e030301400a040180802005
  | 5, 0, 1 => 0x5806020080140e030100036a0a01824021c50380c040110a88006020080140e1f0100400a070b878020050e80c120500281c06020080140e030481438a0304814000e50b80c280007281c06000d86940e030280032a070180802185
  | 6, 0, 0 => 0xe85c46090080180e1f008bc321360380c5c000d8b58581701800361960385c060115865854030006c321360385c06291400183a1701818020060b80c02000c89d8401701804001960b00c001b1306580e0303000361360385c06060089582e0d04804000e60b89046090080180e171102402006
  | 6, 0, 1 => 0xb80c12000d8dd80007018240a0050385c0629000d982e1f04804003560001c2e030a00140e0304808020060205c06010c06580e1706824021c60385c0609008498181701824021c60385c6809008018661701804001960b8c81201000c58601701804001960385c06020080180e170182c021c6
  | 6, 0, 2 => 0x1e058060b0086183a1706824020060385c1601000c582e1f04804003e61e85c1201000c58781601804003b60385c0601000e980e0304814003960383412000d84d8180304800361360385c3e090087180e1701824023860385c1a09008958181701824022560385c3e2f0d86580e030580036136
  | 6, 0, 3 => 0x1e0580641140018060900800264962402402001884d80e4704804003160385c88010011982e4522004000e60b8583e0117865854170182c020060b00c16010004d80e1721824020060b80c8428000dd8064100800800e60b80c02000c8fd82c0304820001b60385c3e290006582e1f05804000e6
  | 6, 0, 4 => 0x1e058060b2880182e4512110020060385c06090094182e03048003649627858060b008018901704800363162700c12010004d80e170f824021260b80c12011583982c0304820003960b87c480b0080182e03008009a0e62600c12000d84d80e0304800961362500c12010c04d82e160182c001b6
  | 6, 0, 5 => 0x385c060b0096582e0329004000e60385cb0090080182e0300800323761505c06090c06d82c0304860361360384412010015d8780a01824020061e00c1251001258ac032a804001360385c2a090080183a170f82c020060395012010004d80e170f824023860b87c12000d8dd8a6170194802006
  | 6, 0, 6 => 0x1e05806090018980e1730824020061e05806060080180e0320804244060b00c12010c0e583a1701804004d60b00c10010006580e3c3000c160060b890be090080180e5e018a4005d60385c065c0006580e1701824025b60385c12010016980e17018044a4d60385ca8090006d87816018044a196
  | 6, 0, 7 => 0xb80c02000c92580e0304804381362405c02000c8c580e030c06c321360001c06010006940e0334004001360385cce09008718980300800321360385c0614001998401701824021260380c12210d84d80e6501904301b63205c3e09008018c61701824020060205c060100065878161182402006
  | 6, 0, 8 => 0xb88cd6090080180e0314800321360b87c022f0c8398060b00800260e63505c1201000c580e17019a0001b60385c022f0c8c582e0304804006962605c06000d86580e1701800961960b00c1251000e58781606824020060385c06060086182e1f00800323760e85c06010c06583a170194802006
  | 6, 0, 9 => 0xb87c1201001c580e6501904022b6038f00668288018940304804001360385ce0090080182e2404804006f60385cdc090080180e3c01904da0063280c82010009d8406501904020061505c06010c06580e2204804001360b00c02180c84d80e1701824381b62705c06010006582e0304804006c6
  | 6, 0, 10 => 0x385c1a090086180e6001824003960605c0609008618941701824001b60b8580609008718a6170180400196038548201001018e8170f824020060385c44090006d808170f804001960b85806180d86580e7308824001b60385ce4090080180e3c01824a21c60b80c16000d839840030080032136
  | 6, 0, 11 => 0x1e0583e0b0080180e0304804701360b8580629000658541701824001b60385c3e09009e182e7704804003160385cec090080180e5e01800365d60385cea0900801806090006c263760380c16011284d8940317004002d62405c3e090080180e0304804241361e00c16510003982e1f120045e196
  | 6, 0, 12 => 0x380cfc001b04d80e033e8a0001363e05c06010006582c0304804007b60385cf4090080182e0900800623760f8240200098f980e1701824241b60500c1201000e580e173c824020060b858440900801806090c06c260e60e80c16010004d840170a824020060380c02210c84d80e032880032396
  | 6, 0, 13 => 0x1e05806093f0018781601804004d60200c12000d84d8941f04804001360b87c12000d8f982e1f04804008261505c06421400183a170182c001b60b00c84280004d80e1701884361962f05806010017585403058040013603a04060b2880180e1701824701b60385c06010020180e1701824027f6
  | 6, 0, 14 => 0x385c44010006580e7308804001960b80c1201129259081704804003160b85806011086580e0320804304060205c1201000c580e0304804b21361e074060b2880180e170a824022160b858060b0089580e1701804381960205c44090080182e1601824021260385c12010020d82c030300400396
  | 6, 0, 15 => 0x1824a2001c83980e1701804304d61e058060b140018781601804301961e05806520080180e1504804001360b80c12010c09d8401701824021860b00c1601000e58081701824021260385c060600801854170f824001b60b07c12000d84d82e16019f8003660b858067d14001854030480400856
  | 6, 1, 0 => 0x380cb8000c84d8060900800268760385c06010906580e1701824280060385c2a090006d82c1f04804003960b85806090096580e1743024020060180430190983980e0301004004060385c0609028018081701804421961505c0601000658060100064263761500c12180d84d82c0d0480400396
  | 6, 1, 1 => 0xb80c12010e03982e1f00800323e60385c128f000c580e650f904001b60385c06280023980e1706824020060605c06090080180e03048011a1360b80c301b0c83982e8c0f804001960380c12510e0e580e1704805163164500c12010004d80e1704804008960b80c001b0c8dd80e170480510316
  | 6, 1, 2 => 0xb80c52000c83983a0304944003964905c06090080183a170f804001964880c12010004d8c81f04804001360385c460b0080180e1706818020060387c001b0c84d8181701818020061e05806510006582e160a8240200627a4006410080189e1601804001960200c02000c84d920170182c02006
  | 6, 1, 3 => 0x385c1a0b008018bc0300800ba0e60605c060b00801808170a82402006018240200099a580e17018012c1961505c3e010006582c1f00800321360385c06012c86580e1701824029560385ca809008e182e2204804000e60385c1201002518081701800361960385c060900a4d80e170f81802006
  | 6, 1, 4 => 0xb80c16011283982e2411024020060e85c06090087182e160f800361960b80c12010903980e1701824029960b00c1228000e581817068240200603a602e03000658540300860321360380c121c0d84d89c0300800321361e058060b0006d80e650180036976038f0c003000658064214000260e6
  | 6, 1, 5 => 0x2407c12010004d80e090006c621362500c12000d84d83a0304800361360b8240200188f99381701824020060b80c02210c83980e0305804301360399406010006982e8c04804003160385ca80900a6d80e0300800761360605c3e090080180e170a804001960b87d34090080180e032080400406
  | 6, 1, 6 => 0x387c12011784d80e1701908280060385c0609008ad8540304800361360385d3c01001bd80e9d04804001360385c06010013583a1704804003162605c060b0080182e4519110020060385c06000d8ed83e090006c260e60b80c12010009d8401701824020060b80cfc001b03982e033e8a0000e6
  | 6, 1, 7 => 0x385c3e091786d8000701808020050b8580601000ed82e0304804b20e60385d3a090006d854030480400a260b80c12010028580e1750110020060399406411086d854170480400316038f0069f0006582c0900800621362405c3e090006d80e17018011a196038f00651000ed80e170181850006
  | 6, 1, 8 => 0xb80c12010029d8780328800320e60b85412010003982c0304800363960b80c12010c12594c1701824020060385c060900a9580e1f20804004060b85812000d8c580e0314000cc1360385c12a4000c585403210a0001360b858060b0086183e2404800361365185c1201000c583a170182c02256
  | 6, 1, 9 => 0x1507c12000d84d80e170182400a860e80c02000c84d80e170f804004d61e0583e010006580e6520804003160380c129b0d84d82e1f04804002761005c3e0900801860170182c020060380c02250c84d80e6511104020060b80c02000c9a580e170f824021060b8583e09008bd80e173382402006
  | 6, 1, 10 => 0x505c06090080183a1701800361960380c02004b90180e6501904021261500c02000c84d80e170182402aa60388c12010004d83e0100064260e60b85806280019982c03008004c1960e85c06090096580e172a024021860380400191884d8940300800321360380c0c010004d952170180400196
  | 6, 1, 11 => 0x1505c06000d86580e0305804001360b00c001b0c84d95a1701824020060385d3a01000658781d01944001965605c3e09008018781601824021c60b85806011286582e1f0006c320e62405c3e010006580e0300848321363285806410006d80e170006c323160385c06060006d82e225582402006
  | 6, 1, 12 => 0x5a05c06090080180e170480400b3603ac806010017580eb108824020060385c06290013580eb00480400af60b85802000c8c582e1601818020060383412010004d80e1757024020060600c12010004d83e2400800321361000c82010010180e0320804007b6038f00606288018ca160182c02006
  | 6, 1, 13 => 0x385c06280013580e0304805261361e05806280006580e1701ad8020062605c06520080180e1706824001b60380c0441008018181701824001b64900c12010004d8781604804003160385c2a090084982c0300800323960b87c48000d86580e170480400b563281006410006d82e161182402006
  | 6, 1, 14 => 0x5c05c06090080189e1601904020060380c00960c84d82e0300800760e640858060b0080182e160182c020061507c02000c84d80e3c06824a20060b80c1601000dd8183c01824a20060385c060900add81201000c4260e60380c029b0c84d80e0320804424060385c067e0013587816019f800196
  | 6, 1, 15 => 0x4805c06010006583e9a04804001360385c06090012d80e1f0580400136039942a410080182e090006c620e60b80c12010012582e0304804422761005c0609008858901704804003160385c069b0d86580e17018a4301960b8581a0900801878160182c022560b80c16010c03980e1701825261b6
  | 6, 2, 0 => 0x1000c12010004d80e0320800364065e85c3e090080182e1f5e004001960385c3e0117aed808170182c020064e00c12010004d80e1700ae8003160385c46010006582e1f048045e0e60385c3e015c86580e4522004001361202402001884d80e1500800321360385c1201178c580e8101904da006
  | 6, 2, 1 => 0xb87c4809008bd83a170182c021864205c3e090080182e0305804004961e05806090096582e0314000cc0e60e85c0601000ed97c1704804003160380c12011584d80e3c018240a0060b80c12180d8dd80e03008009a1361202488010004d80e1722910001b60b89012000d8c5806090080026276
  | 6, 2, 2 => 0xb8588a440080180e1701824561b60385cdc09008498ca0320800360e60385c06000d93582c0320804004060b89012440006d8781601800361960b80c1201003018540900800621360b80c12000d89d82e160f82c020061005c06090006d80e170182402bf60385c1a0100065818170180400196
  | 6, 2, 3 => 0x6180c12c20004d82e1601804004d60b80c0c010003982c03048044a3960b8c83e010006580e0329004001360385d82090080180e0303144003960385c06014986580e3c01944004d603978062e0080182c030480438396018003619098398661701824001b60b87c12010012582e0300894320e6
  | 6, 2, 4 => 0x380c1651000e587a170f804001960385cea09008e180e6501808020060380c12005404d82e0304800363f60385c0609008719641601804001960baf01201000c580e1701b14020060b88c1201000398a6170182c020060200c82010010180e030400032c460b8580609008ad82e0100064620e6
  | 6, 2, 5 => 0x580300800321360b85806520080182e0300860323760e85c0601128658081701824022b60385c06290006589e0320804000e6038341251000e582e2400800323160baf01244008018180304944003960b80c16010003980e8101b18500060385c06060087180e170a82402186
  | 7, 0, 0 => 0x1e05806090080032e070182402c20004dc004a0b80c120100301c2e0300800326671505c06090006c26e172287c480900801c0e030480036131cbb200e1701824022172b01c06090086026e070b80c1201128e5c78170b00c02000cb81c2e030480400c771505c06090080036e560385c060900a4dc2c0304804001b09b8000e171102402006
  | 7, 0, 1 => 0x1e0742e03048a000e00018240200098dd82e0300800321307381d9617019480200703ac82e030080032e070b80c12000da5dd02300b80c1201003b280e1701824001b70e85c06090080072e6501824820100039c0e0317004500009b800781601824021860387c12010004c5ae070b87d920900801c0e1701824020026b9580e170180536197
  | 7, 0, 2 => 0x6181cca032080400e3c01824020009839c000304804301307305c060117800320e70385c0641008006ce070b80c840b00801c2e16019f802000cb9580e1701824301b7000102e030480442c0304804001909839c002a0b80c12010030000e03210a0001360399406090080026e000397806010017582e160180450000cb81d98170f82402007
  | 7, 0, 3 => 0x6501c2e03210a000e000b80c12000d8dd80e1704804003137b81c06090080026d0703b2c06090080026e170b00c02000c8d9c0e0304804da0009bb3c0e17019a0020070001c2e03058044ac000380c125c0004d9900701824020009b81d021701824022170385c06090006d9ce2a01824aa010004dd9a070f824020009b8000e170182402126
  | 7, 0, 4 => 0x1500c12010004d88e3c0b80c12000d839c0e650190402000db8002e0304860360e6000742e030580400c0701824020009b51c00174607c120100305c060969804003770001c2e030088432c0304804500009839c0e170f82402006938000e1701824023860b80c12000d8641ce070b80c12010c101c0e3c0b80c12d1003b0c0e030080032137
  | 7, 0, 5 => 0x380c84090086026e000385c067e000d9800070b80cfa28003000781601824a20060380c02000d86426ecf0385c060900895c0e651e00c1251003b582e0300800320e76401c2e030480036e00278580609008019aa070b80c8428003800080304804001366681c2e1f0480036e070b80c001b13065c00170f82402001f30a80e030080032137
  | 7, 0, 6 => 0x102e030480036c650b80c12010c039c0e1701824027800381c7803048044a1370385c060100065b4e000e85c3e090080180e172a02402006cb8002e1601908500060385c06090006db0e073285c064214001c0e8101824020009b9942e0304804003773e05c06d70480400e070180400192e84dd86070b80c001b0cb8000e1f0480036136
  | 7, 0, 7 => 0x385c06090006dbce076e85c060900801c002a0b87c12010030002c1f04804001360001c2e0304804b2c074085c06090006dc0e650f824020009bb2c2e1601824020071e07406090080026e070b80c001b0c975c2e0304804006607381c3e0900800621370380c12dc0080026e0701805b6000c84dd86071e05c060912b9302e032102402007
  | 7, 0, 8 => 0x38f02e030580430e070182402007004dc0e170f824001b18b800540304804301360013806090080026c07018b81201000b5d94070b80c02000cb8000e3c3000c120062b01c2e030480442e070b80cfa0900861c0e5e01824020009b8a806090080032137038f02e030080076ed50385c3e090006dc2e036f82402001bb8a82e030080032137
  | 7, 0, 9 => 0x7101c2e030480400e170b00c02000c975c0e6501b18120100381c2e0304b84001b72b01c2e030086032e000b8583e090006d82e160190812010c381c2e0304820001b7039942e1f0480036e070182482000d84dc2e1601804001b0cb8f03a1701824001b70380dae090006c26e2a1e00c12010004dc0e811e00c125100381c3e092200400137
  | 7, 0, 10 => 0x385c12410080062e2a0182402280004dc0e177280c02000cb8f02e160182402257039782e030480036e070182416010004dc0e1704b90020018b8000e3c01944001960001c2e150480400c810b858060900801c3a1701b5c120100381d021701908500070385c3e9d0480400e4f4805c060900801c0e170182c020009b81dc6170182402007
  | 7, 0, 11 => 0x2401c2e090080062e000b80c02180c8398541701b5c120100385806d704804001377401c2e030480400e077385c060900801c0e3c0b80c822800385c06090006c4c0e70b8583e090080062e1701824020016839c0e0304b44020009b81cca1701804001977301c2e030080032e070b87c12440006dc00170180400191bb0002e0304804420e6
  | 7, 0, 12 => 0x1c3e010006426c076585c060100065c0e1701804da000cb81d62170f824020076401c2e030080032e070b80c120b0006dc0e170182410001cbb340e170f804001970385c06017580032eea0385c3e0900801c6017019081201003ba40e0304804001370001cca1f2080400c3c0b80c02000c839cca170b07c120100380c12010006c260e7
  | 7, 0, 13 => 0x3a0406c60480400ee90385c06090006dc0e3c01824165100385c2c0304904001b703ac02e1f0480400e070b80c02000cb51c2e1601b5c12000db85c060114000320e703b582e030580400e170b07c124400801c78160182402001cb81c2e030480400857038f02e030594400e810205c060900801cbc170b00c120100381c9e170182c02007
  | 7, 0, 14 => 0x3a042e030080032e0701bc012010004dc2e0300800323607381c2e030480400407328102e1f0480400e56038f0060928801c0e1701824301b09b85c2c030482c020070001c2e1f0006c32c070b80c84010c065c0e0377824020009bbb80e170f82402007000102e030080032c070b80c1201003b5dd8070b87c120100385c067e00800320e7
  | 7, 0, 15 => 0x618a806090080026e070190402000c84dc781d0b80c02000cb81c06d700800321370380c12010004de6e070b87c02000c8c5c0e1701824520100380078160182c020060001cca03008012ec073287c220900801de44c0b80c1201003b540e170f80400197038f02e030089432e560385c064214001de2070b80c12000db81c06090006c262d7
  | 7, 1, 0 => 0x5c0642140001cc2a0b80c1201000b5c2c0304804001316b81c781701824006270001c06090089426c560387c12010004dc0e6501824022109b81c2e030080032f47038f02e030300400e070b87c460900801c0e170182402181cb8002e160f804001960385c06080080032ecb2985c060900801c0e650b87c02000cb800780304944000e6
  | 7, 1, 1 => 0x12806090080026c070190402280004ddaa070b80cd00100381c2e0320800361977b81c2e030480400e070b80c1201003d9c0e1701b5c001b0cb8003a0304804001366681c2e090080062e2a0182402000d84dc003c0b07c120100301c2e030480470d973e1942e030480400e071e05c460900801c0e5e018240200203bd40e170182c02007
  | 7, 1, 2 => 0x6401df0030480400e000e85c06090006d8002a01824020009b0000e170182c021860385c067d0480400e070b80c12000dbe9c00070b80c02001db01c2ef90f824020070007c12010004c1cccb0b80c120100039c001601824020013305c2c0378024020072b01c2e1f0480036e073285c06091086dc000704804003109b01ccaf80182402007
  | 7, 1, 3 => 0x5c3e090006c1cc170190812010c039c00480b87c120100301c2e0304944003970b80c02000d8641ce170b00c820100065c0e3c0b834120100385c2c036b80400197060f02e030480400e070b87c120100101df60701824020009b8000e1704800363166a81c06090006c26e070b80c001b0c999c2e032102402001bb81c2e9e0480400317
  | 7, 1, 4 => 0x1e05806d70480400ecf0385c060900861c002a0b80c12000db0002c0304800361360001c2e9d0480400c073280c12000d84dc003c0e80c12510032042e0304804000e703bf42e030480400e000b85806090089580e0304805f80009b81cca1701824022570001cca032080442c070b80c12014db65c2e0300800325d0739942e160182402217
  | 7, 1, 5 => 0x385c060100065fee070182402180c84dc541701825a60100381c060100064262d77d81c2e030480036e1601825a6010004dcca1d0b80c12010038003e2404804001361e05c0609008941ce073285c440900801c0e1f21024020009bbf80e170f824020071e05806092080400e070b80c02180c84dc00070b87c120117b3540e170480400317
  | 7, 1, 6 => 0x3285806090080026e070182402008084dc0e17019f416010039580e172a024020070205c06420480400ec3038f02e0304861cca170f82402000739280e1701824020070380e00090080026e036b824020009839c0e3c01824021809b8a82e0304805840070005c2c090080062c073285c1201000c5c2e1f04804003107385c2c032080450007
  | 7, 1, 7 => 0x380c12011780026e070182402003104dc784c0b80c1201003800781601824500062f05c0609008001ce070b80c12180d865c0e1704910020018b8000e17018a000666328102e030480442e070b80e040900801c0e1701bc002000cb8002c0304804003960005c3e240480036c2a3285c060900801c98170182402000cbb2c3a170182402007
  | 7, 1, 8 => 0x1cca032080036c001507c12010004d8ca170b00c12000db81c2e0304800370170385c3e7d0480400e070b80c840100065c0ef201824020009b81c2e0300c100019703b582e032900400e074085c060900895c000701824029b09b01c2e0300800330370b80c12410006c1ce1701b5c12000d839c0e650b80c120109385c3e0922004000e7
  | 7, 1, 9 => 0x399406416980400e070b80c122f0006dc00070b80c02250cb1580e170f804001970385c06091480032e810e85c060900801c0f060b80c12010039942e1f12024020070b8583e420480400e073285c060110865c0e17018260a0100385c060905804000e70001c06090025826c070b9143e4400801c0e3c0b87c160100385c3e240480400317
  | 7, 1, 10 => 0x380da6010006426e070182410000d84dc2e1601c00120100381de41701824001b71e05c2c030480430e070b80c12010041dd94070b80c12014db8f03a1701824022570385c060100065f4e200b80c120100101cca0401824020009b81c2e0304804007b70380c02004b86426e072780c12010004dc2e160182402180cb8000e030006c32136
  | 7, 1, 11 => 0x1942c032080400c170b00c120100405c0e0304954020009b81c2e0384824020070001c2e010006462c070b80c1201000e5daa0701804001909b81c2e03210a0001370001c2e030300400c072f05c060100175c2e1f12024880100381c2e0304804306676181c2e030580400e070b80c02000cc21c0edd0b80c12000db8003a170180400196
  | 7, 1, 12 => 0x39942e030480536e001505c0601000658060900800262d0738002c0300800321360399406010006426e170b00c120117801c0e170181802001cb81c781701824fc0070b858060900800c4e650205c06090006dc0e3c0b80c020026b81c2e1f0480400bb70001c2e230480400c070190812280004dc00170f804001907301c2e0300800324d7
  | 7, 1, 13 => 0x385c06017e00032e070b80c120110901e1a071e05c060900381c2e0386024020070385c060900861b2efb0385c060100065daa070b80c001b0cb8c0781701824020071500dae090080026e073280c820136801de4170b00c12010038002e1f5e024020060385c06098580400ec803994064100801c0f0a0b80c120100381c2e1f2f82402007
  | 7, 1, 14 => 0x7401c2e030480036e560380c12000d84dc0e0304804001342b800ca0401904020060001c9e032080400c560385c060900895c3a1701824160100393c2e1601824020070001c2e030580400c000b85806000d8658e63d0b87c120100381cca1701800361976181c06090086026e1701bc0120100039c2e451907c1201003b200e1701824029b7
  | 7, 1, 15 => 0x8801c2e030480036e071e05c06010c065c0e3c0b80ca40100381cca170a8240200703a04ca032080400e070b80e1e0900801c0e17018240200873800781601824001b60385c060b0080072e170b00da60100065c00070b8341201003000181701824020062701c06090080026e000b87c48010006580e170f824001b09b81c2e1f2100400197
  | 7, 2, 0 => 0x385c06090080226e074085c060936801e24070b80c02000cb81c2f110f824020070380c12010004c80e650b80c120110839c0e175007c120100385c2c0321024500070385c1a090080072ef20205c060900801c18170182402001cb9580e1704804003170b80c8201000641ce070b80e000100065c2e036b804001907381c78170182c50007
  | 7, 2, 1 => 0x5c1201000c41cc1701904022800039c00070b80c029b0cb0002e320f824020062500c12010004c5ae651e058060900801c0e3c01824020009b80c12d300800260e70385c3e090080072e000385c060900a4d8ac2a0b80c120100381c2e0320804da0070385c06c60480036e0001824001b098398ca170b00c02000cb8002e03048044a0e6
  | 7, 2, 2 => 0x380c84090006c26e650205c060100065c0e4f0b80c02000cbb2c781601824020070397806010006426e070b80c84c614001d94070b80c12010c39580e1701824023873280c12010004c1ce2a018240200098b5e28070b80c12010038000e030482000c462705c06090080026e070182002000c84dc0e1701824001b20381de4170180400197
  | 7, 2, 3 => 0x6b1302e030480036e070b9081201000c5e1a0701824020009b9942e0304800360e70380c1201000d826ecf0385c060900c59c000701904020020305c2c0304804004070e85c06420480400e071e00c125100065d9e070b80c16010038000e170f82c02006000f42e1f0480400c078a85c060900801c0e3c0b80ca2000cb81c06093f00400137
  | 7, 2, 4 => 0x6181c2e033e82400e071e00c16010004dc78170182402001bb81c2e03049f8001b70b87c8409008001ce000b80c12010c0dd8001d0b80c120112b01c2e1f04804005770001c2e03048a400c5603994064100801c0e033e824020009b81c2e0300c5c00197039782e030006c32e000385c8a44008018001712024020018b05c06090080032377
  | 7, 2, 5 => 0x802e030480400ce90380c02000c84dc0e17018b812000db85c070004804000e70005806090006c4cc3c0b80c12010c039c0e170f804001909b81c2e0304804006670385c06010006588ecf0385c3e0900801cac0701804001909b8a82e0321024020070b00c84090080026ec3038f02e0305801c2e03048043019073a0478160182402007
  | 7, 2, 6 => 0x1940641008001cc070b87c22090006dc002a01824001b09b05c060900802020e78801c2e030080032e000385c06010013582e030480450001bb81c2e033e824001b70005c48092200400c070b80e32090006dc0e1f04804001909b800781601804001966401c2e030480430e073285c060900c61e28070b80c16010038002e030480400276
  | 7, 2, 7 => 0x1500c12d30080026e1701824022f00039c2e0304804006207381c2e0300ae4001972b01c2e030006c32e170b00c127e00801c2e160190812000dbb0c0e3c0b87c120078d01c2e030480400e070b80c1228000e5c08170182402002039782e160180400197038f03e090080026ec30385c06010c065c0e3c0b80c16000db8000e1701824022b6
  | 7, 2, 8 => 0x385c06010c064baef23e05c060900801c2e0304c7002001bb81e361701824020072501c06090080026e041e05c060900801c0e170f824001b0cbbc82e0304804000e7000102e030480430c2a0182402c20004dc0e1701b1802000cbba40e1701800361970b87c48420480400e040b80c120100065c000300800321307300066170182402006
  | 7, 2, 9 => 0xb80da601000641ce000385c06520080187816018241601003c740e0304804001370399406422080400e070bbe006090006dc90170f824020018b93c2e0304804000e70005c06000d8641cc3c0b858060b00801c0e170f825c80100381c2e0300800324071519406090080026e074085c060900861c0e3c01b18120100385c2c033e82402007
  | 7, 2, 10 => 0x3c803e090080026e2a0385c06090006dc2e032102450000738f02e160f824020070385c07020480036e070b87c12010047dc0e170182402008f38002e0304804003f61e0742e030480430e170b07c120100065c90070b87c12010038f02e0304804004970380c02510006426e070190802000c84dc0e810b80c12018c381c2e031480400197
  | 7, 2, 11 => 0x39942e030480644e07018240200098e5c0e17018b8020020381c2e0304904301b70385c06090006cbae070b80c84000d865c0e0304804001351381ce61f04804001370385c1201000c426ed62605c060100065d94070b80c12fc0039282e0304804001370385c07210480036e650b80c02000c839c0e170f824020033381c06090006cc4137
  | 7, 2, 12 => 0x9281c2e030480036e072287c12010004dc0ed601824001b09b81c2e033e804001970385c3e0900801b2e0701824025c0004dc0eb00b824020018b81c2e0304b6c001b7039cc2e1f0480036f0d0385c060100065e48070b80c120100381c2e031700400197038f006091400026ec30385c0609000e5c0e1701824020047381c2e0300c8c00197
  | 7, 2, 13 => 0x38f03e110480400ec30380c120009b11c2e1601824001b09b81c2e0304800363970b85806012880032e170b00c840100065d86070f824020009b94c781701824020070380c12019380026ec80385c060900c89c0007018b8020016b000581701804001960385c06090006e4ce070b87c220100065c002a01804001909b05c06090080036377
  | 7, 2, 14 => 0xb85806090080072e0321024020009839c0e177c00c02000cb800781601824022560380c12010c04c5ae071e00c1251000e5c00070b87c022f0cb1cc2e160f82402007038f02e1f0080032e000380c16010004d80e172287c12000db8f02c0321024020070b80c1201001001ce170b00c12000d989c2e169007c120100381c2e031700450007
  | 7, 2, 15 => 0x7a81c06090006c26e070b80c127e00199c0e170182402006c381c2e6001804001970b8588a1f0480400ed60b85806090006dc0e3c7c00c120100381c2e03048a0006670005806090400400ccf0380c12010004dc00070b80c16000db01c2e0304ca0001b77485c060900801b2e3c0b858060914001c541701824aa0100381c2e03008004c197
  | 7, 3, 0 => 0x385c1201000c55ee070b87d3c0900801daa070b80c1601003b280e1701824032970380c022f0006426e073285c06410006dc2e03049f8020007385c064204800360e7038f02e033400400f1d0385c060100065c0ef23280c82010038a80e1701804001971505c06090080188e1601824020009b11cac2a01824020009b9782e0300800320e7
  | 7, 3, 1 => 0x380c12000d86426e002600c12010004d80e730f84412010039580e174e824020070385c060900801bce070b8441201000c5c00170b00c160100301d02170182402007039942e030580400e070b80c001b0c84dd94070b87c120100381c781701824021c76781c2e030480036e073280c12410006dd86071e00c120009b8000e3c0182ca2006
  | 7, 3, 2 => 0x1202e090080062c070b80c12dc00801c3a170182402000cb8300e1701824020070385c06016d80032e073985c3e0100065d9e071e00c125100381c2e030480438007038f006090006c26e3c0b80c160100039c000701824301b09b01c2e0317800361970385c3e220480400e070b80c001b31065c0e179007c02000cb85c067d04804000e7
  | 7, 3, 3 => 0x385c22092200400e002605c06090006d82e1601804001909b81c2e0300800323973285806092080400e070b80c022800175c0e1704804001918b8002e1f04804003769581c2e030080032e070b80c0c0900801c0ecb0b80c16010038003a1701824021869281c2e030080032e070b80c02000cca9c0ed601804001909b8002e030480400496
  | 7, 3, 4 => 0x3cc02e1f0480400e070b80c120109101c0e3c0b80cfc000cbcbc0e1701824020070399406090086026e079705c060900801c0e170f824020096b81c2e1f0080032bb71505c06090080032e160182402000c84dc78170f82402000739580e170182403227038f02e031400032e0701824032c0004dc0e3c0b824020018b85c3e0900800320e7
  | 7, 3, 5 => 0x6a81c2e030486036e070182402003304dd86070b87c02000cb81c06010006426c471500c84090080026e070bcc43e0900801c0e1701a7c02000cb81c2e0300800ba367150f02e030480400e3c0b00c12010004dc0e172287c02000cb81dac1701800361976401c2e1f0480400e001505c0609008618001601824021809b05c2c03008bc00197
  | 7, 3, 6 => 0x1e05c2c030480036e000205c3e0900801800170b00c12180db194080304904020071505c0609008a000e070b80c1201004c9c0e650b80c12180db8580609008a000137038f02e03058044ae170b00c12000d865cca4c0b80c12010038000e172a024020060393c2e032080400e07018b812000d84dc0e810b80c16010039580e030480536137
  | 7, 3, 7 => 0x380c12010004db2ecb2605c060900801e6a070b80c1201003bd40e0300800321379a01c2e030480400e074085c3e0900801cac070b80c129b0db81c2e0304804240070385c06090080266e3c0e85c060b00801c78170f8901201003b582e1601804001970385c3e0100064bae1701b5c1201000ddc0e1701824001b33385c3e240480400197
  | 7, 3, 8 => 0x1cca032080430c073985c1201000c5c2e0304800366207385e401f04804000e73285c2c030480430e000380c1251000e580e03008003213203b3c0e1701804001970385c0609008e000e3c6b058060900801c0e1790024020018bb0c0e17019a0020070b80c12000d84c1ce1701804a2000c839c2e0321004001907381cca032080400407
  | 7, 3, 9 => 0x6181c78170180032ec30380c12000d84dc0e179b00c02000cb81c780300800321373285c0609008004ee203285c060900801c000701804301909b05c2c0304804006670385c064214000cce0701824001b1304dc0e1701824001b6cb9cc2e1f04804000e77a81c2e030006c32e3c0e85c3e0900801c0e651e00c82010038000e030480442136
  | 7, 3, 10 => 0x2b01c2e030580400e303285c060900801c004c0b80c02000cb01c2e4504804003171501c06090006c26e070b87c12410006dc0e1701824001b16b81c2e039b82402007038f02e0304801a8e3c0b80c122800039c0e3c0b80c12012cb81c3e0900800271f7039942e030480456e040b80dae0900801c2e030480400390738800e170182402007
  | 7, 3, 11 => 0x1c2e030480438c070b87c120100119c0e033f004001909b81c2e15048040040701824020009b101ce070b80c820100101cca040b80c12010c385e401f12024020070bc81181f0480400e071e05c06000d865c00070b80c301b0cb30c0e1704804003170b9143e09008001ced60b80c12000d839c0e03008a0001909b8000e17019a002006
  | 7, 3, 12 => 0xb8580609008005ae000b80c16010003980e1701824021c1cb81c062e00800321370005c2c030480442c070180400191b04ddaa070b80c02180cbce00e1701824020070385c06090006db4e073280cfa4100801d862a0b80c120100381c060920804004072b01c2e030480652e730b87c480900801c0e1701824020079b81c2e0314800325d7
  | 7, 3, 13 => 0x2e16018043019603a042e03048a000e073285c06010c065c0e17019f8001b0cb8000e7308824020060b85806090006c4ce000385c0629000659940701824020009b81c06096d80036137
  | 8, 0, 0 => 0x2b01c2e0304904020082b01c2e036b824020087a81c78170182402008003ec0e1701824020076181c2e030480400138003540e1701824001b77a81c2e0304804001980000054170182402006000002c0304804001360001cca030480400137000002e1f04804000e6000000e170480400316003540e0304804001370001c2e0320804500070001c2e0304804010870001c06096980400137
  | 8, 0, 1 => 0x4480e1701824020070005c060920804000e70001c2e0380024020070005c06d704804000e70001c781701824021876a81cca170182402008038f02e0304804001980001c2e0304804301970005c2c0304b4c02007039942e0304b4c02008000002e1f12024020060001c2e1f21024020070385c06090080036138000002e1601824001b60001cca1701824001b76a81c2e0304b4c02008
  | 8, 0, 2 => 0x385c064204904020080385c06426b824020080385c060900800323680001c060904004001372b01c2e030480400d980001de4170182402007039942e0304804da0086401cca170182402008000000e0300800321360001c2e03048045e0070001c2e030480400627643540e1701824020086181dac170182402008000000e650190402006001942e1601824020070001c2e030480401017
  | 8, 0, 3 => 0x6181c2e0304804001987d81c2e036b8240200800000781601824020060001c2e1f0480400137001580e030480400137000002e1601804001960001cca1701804001970001c2e0321024500070385c06420480400668003540e17018040019703a04ca1701824020080001c2e0369804001970001c781701824a200700194081701824020070001c9e170182402007000000e170180036196
  | 8, 0, 4 => 0x5c060969804000e72b01cca1701824020080385c06d70480400138000002e0304800360e60001c2e0304804004070385c07006b824020080385c060900800325d82b01c2e0304b4c020080385c060900800361980001c2e03630240200700000060900800260e6651580e170182402008001580e1701824001b76181c781701824020080030c0e170182402187004400e170182402007
  | 8, 0, 5 => 0x1c2e033e824020070001c2e038c82402007004340e1701824020076a81c2e0321024020080001c2e0317024020076501c2e0321024020080001c2e03049f8020070001c2e0321024001b70001cbc1701804001970035898170182402007001942e0304804000e703bc82e036b82402008038f02e030480400398641580e1701824020080001c060900944001370001c06420480400137
  | 8, 0, 6 => 0x1c2e0304804002670001c2ef80182402007000002e0300800320e66781c781701824020080001c78170f824020070001c2e1f04804001970385c060900800262d8003a40e170180400197001580e1701804001970005c2c0304804a20070005c2c032102402007039942e0304804a2008039942e0321024020080001c78170182c020070001c2e1f08824020070000054030480400136
  | 8, 0, 7 => 0x1ce6170f824020070001c2e0304800366270001c2f200f824020070385c06096980400138038f02e030490402008038f02e036b824020080001c2e0304904021870001c2e0304800361370001c2e0304804005d70001c2e0300944001970001c2e0321004001970001c2e039082402007004740e170182402007000a80e17018240200703a042e0321024020080001c2e600182402007
  | 8, 0, 8 => 0x2b01c2e0304804a20082b01c2e03210240200867b0c0e1701824020080030c0e170f8240200703bc8ca1701824020080001c06090080026c470385c067d04904020080001c2e450f824020070001dac1701824001b70001c781701824500070005c2c0304804001370001c2e030480400397039942e030480400138004940e1701824020070001dac0304804001370001c2e0304805b6007
  | 8, 0, 9 => 0x1c060900800321376181c2e030490402008003d40e1701824001b76181c2e036b824020080001c2e03008003213703b2dac1701824020080033c0e1701824020070001cca0304904020070005c060900944000e70001cca1701904020070005c064204804000e7003d40e030480400137003582e16018240200703995ac170182402008000000e170182c020060001c2e0304ca002007
  | 8, 0, 10 => 0x1dac1701804001970385c060969804001980001c781701824001b77a81cca170182402008000000e1701824301b60001c0609008a0001370001c2e0304800361972b01c2e0304805f80080385c060920804001b80001c2e0304ce4020070030c0e3c0b80c120077d9580e1701824020080001c2f3601824020070001c78030480400137000000e0304804301360001c2e03008bc00197
  | 8, 0, 11 => 0x5c060900800260e7001580e1701824029b70001c2e0304804006676a81c2e030480450008000f02e1601824020070399478170182402008000002e1601824021860001cca1701824021870005c2c030480400197039942e0304804001982b01c2e0304804001380001c062e04804001376a81c78170182402008003540e170182402187039942e0304804004086a81c2e030480400198
  | 8, 0, 12 => 0xe170180430196003582e0304804000e70001c2e030480036267000a80e0304804001370001c2e1f04904020070001c2e0304804002d70385c0642048040013803a04781701824020080385c070021024020080030c0e0304804001370001c2e030480400d972b01dac170182402008003d40e1701804001970005c2c03048045000703b2c78170182402008039942e030480450008
  | 8, 0, 13 => 0x1c2e030480400977003280e170182402007038f02e030482c020080001c2e0300800323676a81c2e0304804001b8000a82e03048040013703b582e0321024020086181cca1701824020080001c2e033f004001970001c060900b6c001370001c2e03008a0001970001c2e030480400da76530c0e1701824020080030c0e1701824001b70001c781701804001970001c06090080036137
  | 8, 0, 14 => 0x3200e1701824020077a81c2e0321024020080385c06426302402008003340e170f82402007000f02e0304804000e7000002e0304804300e60005c060900800320e72b01c2e030480450008000000e170190850006000002e030480400376000000e3c01824a20062b01c78170182402008001580e1701824021870005c2c0304804001b72b01c2e030480400198039942e0304804001b8
  | 8, 0, 15 => 0x67b540e170182402008003540e170f824020070001c781701824022570001d021701824020070001c2e0300800325d7038f02e032102402008000000e170f824001b60001c2e0321024021870001c2e0300800361970385c060900944001980385c064204804001980001c2e030480400d470005c0609008a0000e70030c0e170180400197000000e1f04804001360001d96170182402007
  | 8, 1, 0 => 0x1c2e0304904001b70001c2e036b824001b70001c2e1f04910020070001cbc1701824020070385c06090080026c480001c2e0304b840200703bc9ac170182402008000002e160f824020060001c2e0304820020070001cca170f824020070001c06092080400137000f03a1701824020077dbd40e1701824020080001c06d704804001372b01c2ef801824020080001c2e1f0480400317
  | 8, 1, 1 => 0x6181c2e032102402008038f02e0304804001380001c2e030480430137000000e170f804001960385c06090080032138003a40e1701824020070005c060900800360e70005c2c030490402007039942e0304904020080005c2c036b82402007039942e036b824020080001c2e0304b44020076a81c2e036b824020080001c2e030482c020070385c060920b4c020082b01c2e0304804001b8
  | 8, 1, 2 => 0x1c2e030480400fa7000000e030480036136001580e170f824020070001cca1701824022170001c2e0320804001970001c2e036b80400197038f1ac17018240200803b582e0304804001980001c2e0378024020070385c0609008a0001380001c060900800262d7
  | 9, 0, 0 => 0x6a81c2e030480400e070b80c12d300801c00070b80c12000db0000e0304804001360385c06092080400e070b80dae0900801c00070b87c120100301c2e0304804001b76181c2e030480400e070b80c120114001c0e3c0b80c12010038000e1701824021860385c06090080032ef50385c060900801c0ed60b80c120100381c2e030480400137
  | 9, 0, 1 => 0x70b80c120128801c0e170190812010038002e0304804000e62b01c2e030480400e000385c060100065800170b00c120100301cca170182402007
  | 10, 0, 0 => 0xe170182402006
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff80000000000e081f07c1e0c0e00006390e00003fe08400000000003fe07ff207fe0001f7bf07c0d575e3ffee390e4d6d401a686d3749c6c
  | 0, 1 => 0x4ffffd3296400001fffffffff03fe07ff207fe03ffffe000000000038207c1f078303f0004000000000038207c1f0783038fffb8e43935b5
  | 0, 2 => 0xfc0017ffffb292bf000400000000003ffefff207fed47e08581c072a8a03ffe800004d6d401f7a6d3749d7d000007fffd3292001a7a6d3749c7d
  | 0, 3 => 0x3ffa7fffd7ffb3fe097f07cbe0d3fffff800000000001a686d3749c6c1c0011c6f1b292bfe0840f83f2a8afc7df83e0f87cfffe59792c8b6393
  | 0, 4 => 0x7fffffab287000471bc6ca4a0069a1b4dd271b00ffe800000000003ffa7fffd7ffb00e081ffff5eac8000001b4dd22123ffffe000001535
  | 0, 5 => 0xfc7df9bedfa7dfc0fffbf07c1f5f5038200000048203f1f7e000000000ff82164b22d8a0bffffe0000135b5fffffe3f0fcfefc0e081804012080
  | 0, 6 => 0x7ffffb292b81f7a0e0381535000007fffffffb80ffe9ffff5eac8fffff80000486440ffe8000000000fc005800028004fffffe000000000
  | 0, 7 => 0x7ffffb79b800001ffff5ffecffffb0000000003fffffffffffffffc7df83e0f87cfff1f7e0f83e1f3f00000000000000001a686fb7e9f7f
  | 0, 8 => 0xfc0017ffffb292bf00160000a001303ffa7fffd7ffb00e081f07c1e0c003ffa7fffd7ffb38fffbfe7f9f5f5000007c1f03010001f7a000001535
  | 0, 9 => 0xff8217fffffab2bffffe0000135b5fc7df83e0f87cfff1a6c000000000000001c0f030103ffffe000012080000007fffffffffffffe0000a0013
  | 0, 10 => 0x48000000047ffffff07c1e0c00382000000482000ff81ffcbfffbffffff80000000000e081f07c1e0c0e00006390e00003fe59792c8b6393
  | 0, 11 => 0x3ffa7f9fc7d793f1f7fffffedf7ffc00103e0f828280fffb8040135b5ff965e4b22d8a0bf00040000a0002ff965e4b22d8e4c0ff81ffc87ff8a
  | 0, 12 => 0x3ffa7fffd7ffb070004018060a0aff8217fffffab2bffffe0000135a4fffff800000000000000703c0c04003ffefff207fed7f00058e4380000
  | 0, 13 => 0xfffbffff5fffde38206390e4820000001fffffffff03ffa0000000003ffffe0000a0002000007ffffb7dfc0e081f07c1e0c0
  | 0, 14 => 0xfc00100002800080ff81ffc81ff8003ffa7fffffffffffffe000020002ffffb7fffffffb80ff81ffc81ff80000007fffd7ffb00ff93ffc81ff91
  | 0, 15 => 0x69a1b6dda79bbfffff8fc3f3fbfe3ffeff9fe7d7d7ffaec000000000007de80000054d40ff81ffc81ff8003fe07ff22ffe4c71a6c6db769e6e
  | 1, 0 => 0x7ffffb29280ff81ffc81ffb503ffe8000048203f00160000a0013fc005800028004c00001ffffdfffdffffffffffffffff1f7e0f83e1f3f
  | 1, 1 => 0xe3ffee390e4d6d470004018060a0afc0011feffb292b8fffa000000000fc69b1b4dfa71bbffffe0000134a4fc00583e0f87cfc01a686d3749c6c
  | 1, 2 => 0xfffff83e0fcfefc0fffa0c03135b5ff965e492258647f0016000000000ff965e412058203fe084000012080fffff800004d6d7fe084000000000
  | 1, 3 => 0xfc00163f0f8282bfe097f07cbe0d303ffa7c1f078303ffffe0000135b50069a180d0201000ffe80000135a40069a1b4dd271b3fffff8fc3f3fbf
  | 1, 4 => 0x7ffffffbbbffffe0000015350069a1b4dd271b3fffff8e43b35b7fc00580000000000fffa0000135b5000007ffffffffc0e081ffff5eac8
  | 1, 5 => 0xfc00100002800080ffe9fe7f1f5e4fffff8000000447ffffe0000a001303820000000000001f7a6d3749d7dfc7df800000000000000613448848
  | 1, 6 => 0xff965e4b22d8e4c0e081f07c1e0c0fc7df80002854dff1f7e000001535fc005800028004ff1f7fffffedf7fff8217fffffab2bf0017ffffeca5b
  | 1, 7 => 0x69a1b4dd275f7ffffe000000000fffff800000004400000000000000007da03e0d07cb00e081804012080fc69b1bedfa79bbffffe000000000
  | 1, 8 => 0x1c001002008080b80001fe7f8c040038207c1f0783000fffa0000135b5fffffe390e4d6d78fffa0000135b503ffa7fffd7ffb000001fffffeaca
  | 1, 9 => 0xffffffffffffffc7000471bc6ca4afffffffffd7ffb3fffffffffffffffffffffffffffffffffffe7f9f5f5e3ffeff9fe7d7d7ffffffffffeaca
  | 1, 10 => 0x3eba7f5fd7f3b3f1a6dffffede6effffffffffb29280000071bc6ca4ae3ffefbddf6f7f4700040000200020382060100482000fae80000134a4
  | 1, 11 => 0x38207fffffab2870004703c0c040fc0017ffffb292b8fffb8e43935b503ffe9b4dd6f7f4000000000135b50000003e0f87cfc7000471bc6ca4a
  | 1, 12 => 0xff8217f5fd7a323ffffe0e0381535fc00103e0f8282bfffff8e43b35b7fc0017ffffb7dffffffffe7f9f5f5038207c1f0301000e08060341a0c0
  | 1, 13 => 0x3ffefc1f07d7d7ffffffffffffee0000000a0280c4fffffff07c1e0c0fc0011bedfa292bfffffffffdfffdfffff83e0f87cffffffe703c0c040
  | 1, 14 => 0xfffffff9fe7830000000000000000fffff9b4dd271b3f1a6c0f83e1e2e03ffe800004d6d7ffaedffffffeeefffff9c6f1b292b8e081fe7f9e0c0
  | 1, 15 => 0xfc7df8340d070b3fffffffff5ffecfffffffffffffff8fffb804012080fffffff5fd7f3b00e592000012191e3ffefffff7fff7f0005f07c0c040
  | 2, 0 => 0x6018282bfe085fe7f9e0c0e3ffee3f0fcfeff8fffa0e0381535fc7df8380e054d47e085f1fc7eacafc14580a0280c4f8fffbff7fdfdfd
  | 2, 1 => 0xe3ffeff9fe7d7d471f7e018061f3ffffffe0100482038fffbfe7f9f5f5e3ffee390e4d6d7ffffff07c1e0c0e3ffeffdff7f7f40000192c8b6393
  | 2, 2 => 0xe07dee390e054d401a686d3749c6cfffffff9fe7d7d7ffffff07c1e0c0000000000000003fffff8e438000003ffa7fffd7ffb3ffffff07c0c040
  | 2, 3 => 0x3ffa000004d69000000000001535ffffffbddf6f7f78fffbfffffffffff8217fffffab2bfffffffffffeee0069a7f5fd371b001a686d3749c6c
  | 2, 4 => 0x3820601004820000000703c0c040ffffffffffb79bbffffe018060a0ae3ffee390e0000001a686d3748848000007f5fd321238fffbffffdfffd
  | 2, 5 => 0xfffffffffffab2bf0005ffffeca4a00000000028004c0fae86d375bcecfffff83e0f8282bf1f7e0f83e0a0a0069a1b0dc2519000001f07c0c040
  | 2, 6 => 0xe3ffeffdff7f7f7f00046d3748848ffffffffffffffffffffff7fdfdfd00000000000000000512000000111e3ffefffff7fff7fffedfffffffee
  | 2, 7 => 0x3820180d020103ffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffd6e89000012ebbff47dbffffe2dd3eb94e3bd3fffcf15ba24000093fc07fe007fc012830ff47da0f0fe373c6b94e442c095a68ed3359c6c
  | 0, 1 => 0xb6535ffecd0024c00000a45dbffff93fc3ffe007fd3ffffff5ba24ef4f4b22c7d1f6c42c3fb74f5ba24ef4f4ba2c7d1f6fc3c38ffffae539ffff
  | 0, 2 => 0xfe5107ffff80003f94415ba24000093fc3ffe007fc3d5cbbfa5d1d1fbf01aef800007fffc95b6eed3359f6fb65107fecd0000095afeed3359cff
  | 0, 3 => 0xb7fda7fecd7fdb00e827f4311f063ff73c56e890000097b6eed335ff6f1c8c3946b1bbd3ed7cf00b825f0f0b45d382e0903c3f6a59712cca6393
  | 0, 4 => 0x29176fc3c07000051ac60000256183b4cd44082dff695ba240000b77187fecd44082dfc61ffb35f060256183b4cd64183fffff5ba240f0f
  | 0, 5 => 0xb57dbbbecd67dbd2ebbff47dbffff01a2c000007c3c3f974f5ba240000da92444b3298243fffff5ba25fffff773c6bf4f442c10c8b1a451910b0
  | 0, 6 => 0x2917680002814400a02000000000029176ffdb2dff69ffb35f060fffffd6e8918e4fffff95ba24000048025801328024fffcf15ba240000
  | 0, 7 => 0x29176e71b000000a4111ff6cfffda56e8900003fdcf1fffff10b0b4dd382e093bd3ed174e0b8240000008c3800003bd3c95a68ed3359f6f
  | 0, 8 => 0xfe5347ffff8024000006000000003ffffe7ffffffff00e821f4311f060b7fda7fecd44083afcf1fe7fbf0f04a0007d1f6800000030e000000f0f
  | 0, 9 => 0xff73c7ffffc42c3fffff5ba2510b0b451002e0900003fde695ba240000088c3940b0bbd3ffffff5ba25f0f00000029176c42c3fffff5beee0093
  | 0, 10 => 0x25800000024ffffffffffff0f04ba2c540807c3c24ff01ff801ff0fff7be56e89000012c8b1f47db90f0e25106b94e000036a59712cca0090
  | 0, 11 => 0xa3f187f8cc7c183f974fffffe0f0fb451002e09000010c8b1a451910b0da965c4b329824120090004ca0090da12444b32802424ff01ff801ff0f
  | 0, 12 => 0xb7fdbffecd7fdbc5030e018040f0ffff3c7fffffc3c3fffff5ba25ff6cfffffd6e8903c3c22000502c2e04093fc3ffe007fd3ff9441fff3c0000
  | 0, 13 => 0x480240013280242dff6fffb35ff6fe373c6b94e442c000000a45db9cfcb771856e8900003fffff5beee0000000002917683c3d2e8b1f47db10b0
  | 0, 14 => 0xfe51056fbb800024ff07ff801ff03b7fda7fecd7fdbffffff5bae60003fffda7ffffffdb24ff01ff801ff4f0000029176ffff24ff07ff801ff03
  | 0, 15 => 0x2569a3b4cd67dbfddfffafd3d1fbfeb73c7f9fec42c3ffef95ba240000008c3800003bd3e4ff0fff801ff0f93fc07fe007fc0cd5b6eedb359f6f
  | 1, 0 => 0x29176bbd3e4ff01ff801ff0f01aef800007c3c3f94d75beee0093488e780132bbf7c00000a4519fffcfff3c7fffffc3c2d16480b8240c0c
  | 1, 1 => 0xeb73c6b97ec42c05230e01804ef4fbcdd396eb9bbd3fdfff95ba2400006d69a3b5ffe71b3fffff5ba25fcfc480258013283e7db5af8ed7ff9cfc
  | 1, 2 => 0xb5fff82e097fffc858f0ac13110b0da965c4b329824120096004ca0090da965c4b3298243ffcf15ba25f0f0ff73c56e89442c3fdcf15ba240000
  | 1, 3 => 0xf65106bf4f000012e8b7f47dbf0f3b7fda7fecd7c183fffff5ba25f0f02569a3b4cd64182dff695ba25ff6c256dbbb4cd67dbffdcf1fff3d10b0
  | 1, 4 => 0x29176ff3f3fffff5ba24ef4f2569a3b4cd7fdbfadcf1ae5fb10b0fe535d6e890000006bbe0000110b00000029176fc3c3ffcf1ffffff0f0
  | 1, 5 => 0x480000013280002dff69ffb35f060fffffd6e8900c0ffffff5ba240003b7f1856e890000097b6eed335ff6ffe51056e89000001230e41204ef4f
  | 1, 6 => 0xda92444b32982412e9b7f47dbf3f3480e78013283e7ff974f5ba240f0f480240013280243f9441ffffe0000fff187fffffc183f94d7ffffe0093
  | 1, 7 => 0x2569a3b4cd67dbffffff5beee0090fffffd6e890024ed94415ba240000b45d202e0903c312c8b1a45db10b0b579a3becd671b3fffff5ba246303
  | 1, 8 => 0x100418020000c0fa9441fe7fa00004ba2c7d1f6ffffc048b00000110b0ffffffffcf442c38dcf10a02110b0b7f187fecd7c18000000a45db10b0
  | 1, 9 => 0xffffffffffc42c07230e51ac60000fffffffecd7fdb3ffff9ffffffffcff7be7ffffe73f3fffffffffff0f0e3f3c7f9ce7c3c3fffffffffff0f0
  | 1, 10 => 0x6febe7f5ffff3f3fde69fffff9c6cffffffffff8000000000000c2ef4fe77be7bdcf673f020006000c200034ba2c7d1c6442c006ab800001fcfc
  | 1, 11 => 0x4ba2c7d1f6fc3c07230e51ac6e040fed107ffffb81038fcf1ae539f0f025effbb4cd7fffc0000000001ffff000000000003c3c7200051ac6e040
  | 1, 12 => 0xfff3c7fffffc3c3fffff5ba240000fe51056e8900003adcf7ae5fb10b3fe5107ffff83c3fffffffffff10b04ba2c7d1f680000068b0e4311f0f0
  | 1, 13 => 0x4ba2c7d1f6fc3c3ffffffffffff6c000000000000c0ffffffffb35f060b45103becd00003ffffffff3dfffcfffffd6e8903c3ffffff5bae6e040
  | 1, 14 => 0xfffffffffffc3c00000000000ef4ffffffffecd671b2d16480b8240c0c01a2c000007c3c3ffef9ffffffcfcfffffd6eb980003afcf1fe7fbf0f0
  | 1, 15 => 0xb45d382e0903033fffffffffffffcfffbe7ffffff3f38dcf1ae53910b0ffffffffffff3f002196000006393f773c7ffcf442c3f9441ffffe0000
  | 2, 0 => 0x3c3fffcf1ffffff0f0e373c6b94e47eff8dcf10a0200000b45d382e09000017e8b1f5fdff0f09014180a0000c0fbfef9ff7fffcfc
  | 2, 1 => 0xebf3c7f9fec42c05030e018040f0fffffffffcf442c3adcf1fe7fb90f0e37ffeb94e47efffdcf1fffff10b0ef73c7fdffc42c000000004ca6393
  | 2, 2 => 0xe25106b94e0000095a68ed3351020ff73c7ffffc42c3ffffffffff10b0008418000018c0fffffffff3c0000fffda7ffffffdb3fffffffffe0000
  | 2, 3 => 0x1aca000007fdb000000000000f0fffffffffcf673f38dcf1ae5fb10b0fff3c7ffffc42c3fffffffffffcfc6f69a7f5ffe71b095860ed3359060
  | 2, 4 => 0x43a2c691467c3c020000502c20000ffffffffffe71b3fffff5ba240f0fe373c6b94e0000095a68ed33590606e4107f5ff80003dfff9fff3dfffc
  | 2, 5 => 0xffffffffffc42c3f974fffffe0f0f00000001328024c97af8ed335fcfcfffffd6e8900002d174e0b82400002569a3b4cd641812c821f47db9060
  | 2, 6 => 0xef7be7fdffe73f3f9441ffb340000fffffffffffc3c3fffffffffffcfc000c38000003c3c00106000000303ffffe7ffffffff3ffff9ffffffffc
  | 2, 7 => 0x4ba2c7d0c464183ffffffffff9cfc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 314 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 314 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 314 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 314 then wireAt i else 0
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
  | 5 => 28
  | 6 => 1429
  | 7 => 3227
  | 8 => 814
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe1e2ea60e1656550c98ecbb3c97b9abfc8373744c178162baa95c92ea087fc9b9fa15a5d99a736069929b0f68ad97f978870f103822e759978ffad7c53c741104d0bc2943cf59fa72f85125b2f35483923f2dc57237557471dc3c3331c24fdfd19cc438211b74f190753958205b03fdd
  | 6, 0 => 0xa6a0c190a25844809eed1ef09d61b6709cf589909c47607094c3178093a5cff08d7f62e08d1c1a908c89a8c08c070ee0889d26708265c8d07c90399079f61fa07793dee075585dd073b43830728c5210722e32e0718d7bb06b1ddd3067eff1d0678a510064fcace062fd90c05f3752405ca50b205a60b08057a2f1c0574ec3c054a814e051da24704e466b604b3a788049b402c048acab80471000803f1ee4303b590c803a9ed5e039c296f031fab5e0316cb9d031378e003038c5302f4eecb02a877cd02a534e2028f2a15026fbc420238e736021a88b70149a7c5013b890c01236b3600f8abef00d834e400b936850090f864004c81e6001d64b000142a83
  | 6, 1 => 0x14362cda14230f8813f8326f13f2ead713ecf13913c8b1df137c1ddb1374ab17136c252b132a059c130eaf3312e6d715124bc2b311d1c4a611a9344b116923371164c34011551837110e901310f5210c10ebd90b10de114410cf988410cb4a3310a1db74108d56fb107a54a010722828104bbf22104494740fb71aff0faf23b10efd143c0edeaeec0e49fc2e0e33c7b90e210ba20e0cbe500dff82120dc001ce0db59adb0db32e660d892b870d875dbb0d5c30610d587b960cee65510cea3ee90cbe85750c5af5070c3b8fae0c3154750c0d4d2f0c0bba520bf673dc0be6965e0bc24eb10b9c4c600b8dbacc0b7126830b2877de0ab1918c0a7be4ba0a72df13
  | 6, 2 => 0x20929a792083434b2077a718205182b82050e3be1fe5a0601fc111e31fa329071f21d40d1f17b8bd1e8c28661e6309661e6099bb1e4adf571e2ec04c1e06cafd1df0c5e11df05e2f1de8a87b1de15c4a1ddd0f901dccc0fc1dab14c21d885ac21d4a39ee1d22afa81d216c371cdd36731c89f04f1c7d73901c6528f71c62a6bd1c4478291bfb37ae1b43bbaf1b42a1711b06eb1a1afba9e41ae554351a8ad6861a25df461a24b22719f0853419a4c687197a19361874228417e7234017bc030f17ae2e4d1780280516e1a58416d3029116cdfe9e169c5c17167792e51660dbfc16597d2316159fab160be53615a93e811568391a155c002a14f3b877145b541c
  | 6, 3 => 0x2b95dbd02b8ad2742b86667e2b83a60f2b3f77e12b3aadc32b3163af2b2cf5852ae71fba2a7cdb4a2a03ee7a29f8f75029e680dd29e0509c29bcb7a129b8787e29630bef2948d415293f63c52916daf8289ee267288899a12884ead1286fdc4628638cdd2813617a27add7e8275f9c69275b9205271635dd26f1b5a526ed46ef26df838426cda16726bef43726261d7226063cf025c887c425be06ea259d9ae0259ae1112520faee24f7fe9d24b8a0c524594b70244bec26241c1024241394c323a8da942373e1a223587306230c5b472302f5de22e5baf622d4d290227c8dde21f40ce021b3b542213c6a4a20eca7c220e568b420bf76ee20bd7cfc20ac9402
  | 6, 4 => 0x39586dc13943fdaf393630d938e02c0f38d5ce74386a73d93860a14c3800ffea37ec5b7937c8003637b0eb93377b881b3754c7eb37178ada36a6dd22368d4bcf363d972936369b9135d4876335a65652355255273509d95d34d2fb3134bd92e3347195483419aea833d88edc33963604337c4f8e3316199232fc7e7c32f58a5332b99430329d493732685642323ceade319ad693318eff243145cebc30cefd9230c7312930a7ed74306b57a530298883300cb76f3008d22f2faf50962ee181f42ecbf7252e5574d52e35aa632e32691e2d83b4092d5369da2d0ab1f02d073bcd2d05118e2ce88eff2cd12be92ca7cc942c9400102bedc5d12be6d1a82bd43950
  | 6, 5 => 0x44690c9c4459c9ea44504dfe443e78e943b2804d43aebfc643a5743a43a1de0c43834bc3434551584341fe9b428b92a6424195f542294c464200105841f0302141b1ddc7419260b741826078417a81cf4126cadd40ee748b40cc510440a741a8402e56613f3f11bd3f313b653f29b9333ebc14573eba6e693ea34f7a3e9e695b3e91306c3e90df733e65c8583e5f9c3b3e242ad43e1d34483df477883d45543c3d02b9c43d01d3cb3cd5bcbf3ccb2b353c9a73003c6c3f823c4391903c331bbc3bf02aee3bce38183bcc4b8e3b6b2d463b1a939b3b0363163af4b34d3af1ee1a3af157ad3ad26cd13a8e51153a61e50f3a34683139bddf0e39b75c5f398219fe
  | 6, 6 => 0x4ee4194c4edff29b4e9fef134e944b3c4e87b43a4e6b8d664e240b844de1bf624dc98a5c4dafad7f4d3a061c4d0adf614ced0b304cd01e9a4ccbf8324cc6026d4ca3c5b04c8462754c8365a34c50d89e4bfbcd8a4bd0eb074b94a9374b7315414b6fed294b6882954b4d31944b045b6c4afed89d4afa6c404ae179954a8f67f84a8dda194a540a0349e4f61d49ae59e9494f35ab48fcf0ff48facd0148bfad1f48a22a3748893a7a4858f25147f4ce6947e656a247ddfff847dc9e1547d0d1a147a7018747a37985478bbf94475645d346ca3d114680f1ff4668f82b4664d2f445f7fc1c45f62df145c9271445c47e2a45543e7244f7173444e4af3f44dbe6ee
  | 6, 7 => 0x5afe46525ae0fa705a7715a35a737f755a4057de5a03b37759effd26595b411159452be6592b136c58bcfd2358aad990589ad2b15882479e58696f1a584f6e46583bb030581e652957cd9a1557c8fdb757a97b62575af0295712abc35709032b56a4b3c25667c0825602dcce55ff9d9555f83d0f55e3028455a88e4555a092c8558c0fd25582396b552f2e6d54f4c9c454af237854a15c7d54853d72547405055456e36154083c6f53f7379a535f914953353561530bbee552f4931a52e64f7e52af49ad522a864951efd2ea5176c61551551b20512221de510a117650fc577850a2dad3504483b24ff26d774fe63be84fc9220a4f9c0d5b4ef0e4ea4eed922d
  | 6, 8 => 0x64f5aced64eb336364e165af64d98de264d7174b64ba1bf664b360cb6455e258644c955b642c2a2764201dfd640d966a63ff5d0463e4ecad632b41c662f6c82162cd6ef362b9d8a962a28c706242053b6240567961f7800d61db8c1561d91fd661b31afe61a5316f611f8b6660c835746066f3d7602b4efd600bda016009f2ef5ff77c7c5fdcb2f35fc3552a5fafe5d65fa2cb2c5f3c4d2a5f1c9e2a5f16df6a5f0ecd915ef0c1ed5ea128205e751aee5e3814425e21646e5e177c725e08a1fa5dab634b5d97b4845d78b3585cfeddbf5cb15bad5caa58165ca6322c5c9ac87d5c6d2c3d5c63d1545c096dd15be80f765bb4b87e5b8793a55b4fc5ce5b1f2c0e
  | 6, 9 => 0x701948b76fc9808d6f91a6b86f727f816f6425ba6f61f8ea6ef9d6806ef681ae6ee0e0036edb50496dda7da66dc9b1f96dadc4296d9c833b6d9b8b716d94d6746d5caf486d52afa36ceb68816c3d69046bf9ec0e6be5c0e26bca71ef6bb95e6b6ba22ebc6b88a61e6b4f55bc6b3ae2d26b26ccef6ac8d9036a5bd7436a53a82a6a1cc26069df00fb69a9f8f369a4fecf69904ec968ea44c068d6e3f068c0e87868ba0c9668b35b726882ee0d685e82d86825c36e6802df8b67f9bf3e67e7c90367cdf8e167ae2a066759eba7674aa668672e7b7c670a9adc66fb596066edd0ee66d05812669dac84668cd2c66647dd92661467a16583d399653d59ad65333af3
  | 6, 10 => 0x7d8e09817d68d6d77d3819657d02a9027cf92a927cb729807c9e430c7c2cfebf7b91d9b57b5a6a577b4845a57b3b493a7b31fcdf7b086d6b7ab6d2f37aa901b87a6f5a9079f1ee4479c0e72879aa329279a9ddf4798b7a12794458b579200ff0790eb1ca78f23c8978eb4ea278cb254c78c7d28f78b3dc667871eb027846fe1e78425a95782cad85782415f177d6596377a38e1f76f3061276e22c5476be3ca37681873f7672de65761d308b75e880d375408cf174e5290f74ab3be674a416de748183b57475778b74391d8f742353cf73bf5a697397d8a3737b23d47314c9f171e57b59716db0df713c9a2170c7a0b870c44dfb70b02e3b703567c2702be287
  | 6, 11 => 0x89b22b018999b2438953a5b989207eda88ea9da388d2152e88733ad888554c98882b9467881f883d88061fe88805db5f87d687b2878602d78751775886baeae886a9c528867fa25e85daf65585bdff90855998d28551f092854e1d10851f2d3a851e652984fccbd184e139508446d210837a8c6f833bb76a832e4de48305193682c8f40382a09260828dbfe6828af9988272df2482705f948260a47b823172d881aacd8b814693ed80fe47ff80cf9fd380c43fa6806c967d8045d127802d6abc802d17478003b4907fe779b67fc0b61d7f85c0f17f39b5777f37a2787f244a597f04dc867ef032df7e72e9b57e7152427e11cb8f7e0587877e001ce57d9c6e8c
  | 6, 12 => 0x9466acaa943a784093ff390693f1ac0093ca2cf293954bec9391693f93638ffa933cb47193380fcc9325110e931bf0c192d5c5e692cfde1a92a69b20922aa031919efd68919dd147919bed7b915efa7b915b644d9101083b90fd842490f6fb2090e1964290b3caf9907b7f5d905bd6168ff1b1598fd5924e8fb5df208f6ec6de8f6a7ab58f6534668f508dfb8f2e72e58f107a598ec6abd08e93579a8e33b0768e2b0c5f8e0032848dd452ce8d5541328ceb93af8c82584d8c73f4aa8c5ded188c0b847c8be733438bd8232b8b7662808b5e4aef8b21deee8b0fcf348b0abef88a9d16c48a8c3d068a7a9a9d8a5bf1058a5041d08a2e19598a28818c89fd17fc
  | 6, 13 => 0x9dc051689d7ba7379d5e40bb9d43c2f59d13f6189d0e682e9ce633969cca8f8c9c9297bb9c78d10e9c4dd17d9c44b5839c122df99bd9fc039bd62d219bcdb1869b9b45a39b4a63a69b1ed29b9b0608079afff91c9adfff9b9aa59b5e9aa205309a842a6d9a75c6029a59886c9a1cf83199ed90dd99e47e9199bfb86499b553cb995a17439954d9bd99385e90990cccb598c09a8698b74f8d989affd69862b27f984b286397d832cd97a78488979a14f1972f10bc972a7c9e96866d0b965150ae96350a4a963162899610904e96053d6d9602e23c95f3ca5195b73f28956a18639552255f954abca9953f18d29517691b94cc126c94b925a594b1cd8f94702243
  | 6, 14 => 0xa964a63fa94d8750a8fc3611a8cc5a0fa84dbdf3a82b5118a79973e6a77c3ffea6b4c085a691012aa68a63d8a67b8ad8a66e22c0a6645fd1a6512ef0a64a79dda6362bc6a5ff7a0fa5e717a5a5dd8462a59a5c9ea555a64ea47d430ba4764439a4755572a471706ea4647bb4a451d956a430facca3e6c2cda3e1164da30f4518a2c2dc51a2b09a1aa270bc82a22d8b46a203d315a1f7c6eba1dcf61ba1b0bddba19b9044a19a14e6a166c7c6a15af154a13783a5a0f3d190a0e14f34a09b7969a068cfeea0277cc1a013624f9fbd1c339fa7a67b9f9759039f94aa4b9f8ffee79f6cd22d9f55a7269efdaaf79ed629319ed45b8e9eb63d339eb5ddb99e7f541f
  | 6, 15 => 0xb55ace8db53b688ab52a1dc5b4e801bdb4ddad8db4854b3cb4747f8fb4458a1bb41355afb3e19a7db3c98677b3b54960b369e4f5b2fa2c5db2d43ff2b2c42d7bb295c506b23f77e6b1cc19b0b1a27f24b09983d9b0735eeab06e2521b04c36d4b00d48f8b00b435cafab00b4af6ca13faf6bb60eaef8575eaee8852baed09104ae9485beae58ca3bae4fac10addaef00adc37930ada75d31ad34a4a4acf5d050acf597a2acb5a665ac77abfaac1ef04fabc3faa2aba183a1ab99d814ab8bfbb6ab8765cdab771350ab42051eab384e13ab310f05aae6e9b2aac34d69aab9e976aab7a393aa9b79a9aa8a5cfeaa6ea393aa1a439aaa118b94a9af70d1a98b5c93
  | 6, 16 => 0xc0b340a7c09075edc08d3a5ac07f381ec07e302bc060a091c05fca4bc021bcacbfc50611bfa4fd38bf9dfb78bf1e3cdbbeff635cbef19421beee04c0be6a2ddcbe1fb40bbdeeee03bd598183bd279bb1bd15572dbce783c6bcbc907cbc6bfe07bc695cbdbc48fb30bc0be5d9bba68f4ebb60cd99bb2650b0bae513d1bae3eb25ba8ec7d2ba50baeeba421075ba2d674eba0e68efba04a7adb9d941c8b9d2e626b976e7ccb9719e2ab96982a3b9695cedb94b06fbb9422c5fb87f3c95b839b000b7cf5a5ab71c01a3b6d53026b6c37c4eb6a60560b6a2ce3ab676911bb635f090b6153f18b5e1a8aeb5d3d4beb5cf4c60b5af4be4b5a7ca9ab5754c53b569172a
  | 6, 17 => 0xcd736896cd70b1c9cd56c814cc61ec24cc528a84cc3c097fcbc50cd5cbb7367dcb897ca4cb7ead67cb74888acb7135cdcb58071bcab42ac5caae937eca6d8d00ca345165ca01e845c9f5c6f8c9e681e5c99e2a16c99be2c9c9890522c973c199c9441253c9317577c90fa1e4c8f91e14c885b61fc87cad4bc8749c69c827eabec8245490c803b5f7c7dbf01bc7d0e849c7636435c75cace6c720a11cc70cbdc8c6d99631c6c1cfb2c684a872c58686dfc5237affc4cb29b1c4c111bbc4822f0ec4494e70c3ba7026c3b3b1e9c36c3c6dc326e12ec3161243c2f81fd9c2f32f9ac2d474bfc26f0fe0c25f196dc213a687c1f2a3d0c176fd74c150c920c0cd3770
  | 6, 18 => 0xd9f9fb5ad9e7b3acd9cc9570d987ca57d923d301d8f8f86bd8d2444dd856e61fd80cac5ed7d1bf2bd76a273fd76774add7621756d731c031d6769ea1d6708a27d65a7f96d6558282d635b37fd5f6b48ed5d9407bd57c0ec4d4fe8f5ed4fb332dd4f92264d4f240c0d4d1b38dd4ad8e16d47f6a74d46ed2a2d429749dd40cb338d3dc439fd3b9c55dd2834135d2643e44d24da9f0d1d8b352d1d39d99d169122dd10c6695d097bdcdd077163ad043a26dd03afe56d02834fbd027d924d01a2abcd010247bcff18e81cfcd6a68cf994254cf61d17ccf54d149cf46edafcf330d3bcf2ee1d2cebbb213cebb2c51ce513842ce1dc8c9ce1b7673cdd1de6ccda7723e
  | 6, 19 => 0xe4984d55e494ac88e445cbaee3e6d3d7e3c99959e3945234e376b9bde2f18bdde2f0fe61e2d0ce68e2c7ae1be2b61d88e26bee07e234cb9fe218f3dde205c197e1b8bf47e18acd31e18978a6e17ac4dce14aec65e103af6be0f303e7e0e9fe1fe08b6078e07d32b2e0280a45e01030f2dfd62c36df7b4fdcdf695100df37acb4df1a8438dea5caa2dea293c9dea289b2ddffa301ddeed723ddab379add446c2add32663fdd2d5014dd2400f6dc71d337dc3aed60dc266eccdbe06c38dbdeb655dbcd1d99dbc9e218dbc78eb0db7868cbdb6894bcdb382d48db117a40db0dd160db0a3b32db078307daff9bebdae03706daaa069cda9c7996da67ba7ada3cbbac
  | 6, 20 => 0xeefb2430eeb73f32eda9ca0bed886f62ed795a84ed437c93ec956b82ec8faf72ec8bfccaec4582deec452a34ec35e0eeec227727ebe74499ebbab5cceb9e1ad9eb9cda82eb0c2808eafd6f8deaf1d324ead85204eac139f2eabe0f5aea840e19ea8142f2ea4f1827ea43782fea2fe7c7e99e9fb0e987f37be92f85eae91d038ee8d72dc3e8c33dfee87fffcce848b8b0e803160be7f7099ce7e47600e7d05ea5e7bbed33e7a88687e77575aae771bc43e75f607fe75e9919e749c85ce7299130e6f299dae6e743a3e6a89c44e66fb587e66aa1d9e6232a42e5b4834de5a8788de59a4bdce580f6c7e57667b4e55b07dae5298d9fe4e004dee4cca1b0e4b9c0eb
  | 6, 21 => 0xfc48bce7fbe63620fbaf0b0dfb73d67ffb4d49d3fb0d44f9fb064a41faac8e15faa90a06fa953d29fa4105b9fa307aadfa14b28bf9f61ecef9eba6c6f9dd4d09f9b644cff924ee16f91f6502f8b88cecf85db49af828deddf790e489f765cf57f7340bb8f6f0178af6d03a18f685e050f5ece40cf5e24043f5dedc51f5a67af9f56f445af52a0d03f524d58ef4eac901f4ae915ff4274364f3eea38ef3613bbcf36073fbf316a783f30c8ec9f2e76623f2ce945ef2b250cff25b3195f2529cbbf22d6898f216356bf1ecd2b4f1d497c3f1bfa95ef1954d76f145765ff0f44e37f0e0ba06efea6790efbc1374ef8239f3ef7540d7ef73f2caef35dcc5ef05c247
  | 6, 22 => 0xffdd78bdff93d40bff50132fff257d34ff1e1831fedbf6e0fea970dcfe6b7671fdf9659afdf4a2a0fde58679fdd38bf0fd9113c2fd6c36aafcf71076fcc93d0ffc9a83c2fc8c96b5fc813e75fc6aae66fc516273
  | 7, 0 => 0x620bd3c060a4b7205f764e205f6b71805eac08505dba0bf05b2eac505a60b080583d11105411f1e05406a460533fba60519782504fa6d9d04f49b1c04ddb57304dbe27c04c847ab04c05c35049fa28c0499b2c104715e1604670a8d043d33b903eb852803e0152903d080a803afd081039a82b70371beab0359d33603038c5302e42d5302714fc4025a201d0254e4e002463e470233d514022445db021cc56902120cf80208de2902038aea01f5c96901ed75bf01c3552d01bda42401bb2cb601b60d1501b419a60195105a018e690b013b890c0129179e0118105d00ed4cdb00d64fc300bcc8890095b9cd0048bc1c0025265100161144001528ba0010041b
  | 7, 1 => 0xad79ab60accf95f0acc9fe20aaa5a0f0a9cd3050a9c486d0a75aa570a5db90d0a4a18090a49c2db0a3a77c00a3643350a2d480b0a2632930a1c88f40a0f27a80a0eeb570a02080a0a01adfb0992a5ce098a34cd097b206e09691cef09646595094b711c093db6800931d26308e5089808cb9ce108c04d1d08be319b08a584ed0895d519088ec9d50864153d0828fed7081475360812e9d207fc058607f8a01807cb813407c6446507b0971c07a1618d07983db6078c5152076f88b2076d5b7e074e33b20742b3f4073f3580073b4383073325e007318e47071ebcc60719ce8206dd0edc06d1977a06d133fa06a947f10694c2350674bcee065df0bb0635b73c
  | 7, 2 => 0x1142a669112ba951112b6c90112565b211073eed10f31c5810e7a1df108cbea2105e35951056c74b104dd56b103915950ffd599a0fe353f70fcf05c80fb89c5c0fb172a50fa21c940f5e8c8c0f52683d0f232de10ef98ba80ef2837c0ee1423c0edaafd50ed4fd100eaaa57a0e79731a0e68f5ce0e61175a0e41de8b0e2d42160e26dbd90de050250db766cd0daeef0b0dabd4840d4c56d90d3c03aa0d31a8270d28ff130cfdf2310cd3e9650cc68fdc0c9328990c7d955a0c58bb520c3025590c0fe2340befff770bd38b9f0bae5b370ba8a9e60b87a54f0b7a8be00b70e1e80b66943c0b5d6d290b56d81a0b49210b0b2d9dd90b0eb0c30ae4e73e0adb1bc3
  | 7, 3 => 0x169c5c1716936a43168319a41682538b167ebc1d167616ca165c505516541029161b6076160e528215ff8a8015dbd96f15c25ea715c20c2115bf0bfb15b4c0a715b2eedb15aaf6f5157fbb2e1576c63c15613a26155cc957155737d0153d41e0150a5ed514c1c47914bee2c51482dc6f1469760414611ae1144ddb3d1425b19a1425a526141f8fdd1419704e13f3fba013e34d8013c8b1df13ac2e7a139e8f96138bc72e138b29e31370e8061332ca011304211c12f5bc5712e220cf12dd98a1128091f1127f9ba212724685125667471229b7271227f09d122391de1205153611c9fc5911b4999e119a20571182c6e9117ddf40117544351168de381158bc8d
  | 7, 4 => 0x1b0c122d1b04528d1b01564c1aa51f3a1a939d131a8dde0a1a82a1991a76b50e1a742d531a528cec1a506ed41a28899f1a23412a1a0fd8341a0397ba19f1274919ed676819e4b47719d6702619cd5f5419b45c241999832f19814002197d46511972931919657ed5195ca644195878141957081119324a89191c88071907eea118f4e10a18b26e2218aea8d4189eabce18917f94186b8f5c185ae160182077a4181b9df317f65a8a17ec8ed517e4f71b17e17fa417e0543f17c4103717c0c8c917948f0e17919cb61783d36c1769b970176707ad1747ce40172babbb17289902170706f51700e99016f534c416f4db1e16c7550716c4ecbb16bdefe116a7a1ad
  | 7, 5 => 0x1f25c4b81f21d40d1f181ed11ec8cee61ebc9cbe1eb906901eb4212a1eabde4b1ea89fbe1e9a33da1e85d81f1e82e74f1e78bd001e6e6ef41e6d8bf11e4065cd1e282b9f1e2227861e0ab7b81e0058df1df5c4f81dd933891dd9276e1dbf2e791dab14c21da432d71d815c911d7550671d6b2e411d64beba1d5b21981d29ee631d2962ec1d1ff9bc1d134ea11d0c61251cf35bee1cf1c0e41cc999b01cbc6c011c9fa8fb1c9f7e3f1c857ee71c8277381c71cf231c6ef0421c54452b1c37ab3d1c0377111bf318101bdca4671bd9fed91bb8628c1bb5a1481ba9074c1ba767941ba123781b9b06e31b8240731b6db4001b6b542a1b5aa7ce1b5236211b23c71b
  | 7, 6 => 0x23da46b823b2167023a8da9423602ca3235dfc27233bab092320811e2305e8be22f2275b22ef836722b12ef022a940eb22a39c5a228611c7227e53e82278eb6c225d60d42254b62c225227cd22272e9b21da3c2021d8207721b82f6421b3b5422195a69b218a645621701c6821677a51213cfb6d213b8299211bb97221125065210940e420fb4f1320f9197320eba2fb20dc7ec920d83d9920d4f75e20d1d0a420b14afe20ada890209a73f820977a6d208e6f2320814bc42070a08e2059c65c2038101b202b40b22016bee32013111e1ff874121ff483da1ff2deee1fe205301fde3fe01fd17d591fcef5c61fce16b31fcadddc1fb5a0c21f6c42611f4ee6cd
  | 7, 7 => 0x29c9501129bfe79b29b7a5ed295b00a22920d6ee291f14fd291ac24328fd6a1228f8e7e628e8dcd028e6c93828e07b2128d581f528c7a1c428c6e80f28c3a7c328b95824289f0ccc289b9dc2289b69732885da4d287632fc2875d1322841347c282ec36b282e0aca281969c527c003a927bc613b2787b39d27872db92761c81c2737a5c4273446c72726dd472716b42b26f1b5a52689b1962678a3112624995025d1e1fb25c7bf3b25c5d19325bbaabe25b7586925a4549625897d4e257d5d3625492096252ce78025271dcb25171e0724ecb71b24d5ba0324c8e15624c34e4424bc32c924a4de90246a0b8a245634cc242a74e0241f0d4c2403499023e95a46
  | 7, 8 => 0x2f244e602f0e601e2efdf94c2ee6a1a12ec3c8822ea15e5e2e80ed852e6630772e5caaff2e46958b2e2cb24b2e1d68462e1488072e11824d2de25a1b2ddbe4da2dc672312dbec5b62da45fb02d54bb0d2d505d862d4ca52a2d343e7b2d0b08af2cfd4cb22cf45da32cd48a3e2cbfb75d2cba5f7d2cafca952ca651be2ca409f32c9c3fd02c93efd32c35d6762c2b87f02c20af0d2c13df762c002f4b2bfc03b82b93415e2b8ad2742b75cd092b6d142c2b55b7142b4d82e32b3e9fc02b32a9b92b3290202af131462ae3339f2adf7d9b2ad5ea142ad101ba2abf74ef2abdab9c2a9ff2af2a9ac7da2a861a0b2a7f3f4d2a3c183b2a20277c29eedcbd29ebfa57
  | 7, 9 => 0x33e033d933de028e33da108a33c2021433c1281c33b8069c33b3dc6c33b2c29e33ae285833a9acd5338c9ad2338929b9337098c0335b424c3344a17a333fecef332b6cf033161992331102a833102a5c33036e7132f5b1f632c4c0d932acc09d32ac8e8132998b1f327c88293276ea7c32681bf4322004c132176792320d88f231f3ad7631e20a56318eb2df316e3c87315dcac2312ec516310838fd3107d3ae3106a48c30fab30230fa2b0830f8fd8130f28d1230ec4ec230dd2abe30da716d30c2219f30b655e0308ead5a30640fb2304cf6a4303247ff302f8f992ff39f242ff00c9c2fe8cc2c2fb4080e2faf50962faa7f832f9ebac62f8b2d892f3d7c16
  | 7, 10 => 0x38c4dd7b38c12eb938879a07387cf5323872f20838650d4237e2cda037ccf07c37c08b4037a336f5378ac532376cca45376a4f6937655348374701c637410a95374100aa373557a1372231663720ad3f371be02136e370cd368d4bcf36756b8536727dff362670f83622fc1e361b2b2135e7bfcb35d968a535c4726635ac22d835a1263435907712358f846f35823129357c77593578c84e3574f6883564cd08355f5546354c0f9d3545db6c3537df6e3535d36d3532e67c3509393735017f8434ff8d1634ea9d8534e70c1f34d143a234c3851934b3dda734aeaf243490cfe2348ee9a33477943434647388345c48993457b9423434cfff340c055d33f8b6f9
  | 7, 11 => 0x3d1bf2473d1bc8603d084ce73d0524233cf963813cf2ea2c3ceaa2313cd921923cd54ec73cc98e253cb7623b3c83af333c7bdb083c771e663c5fea2a3c4b2c0a3c32dd7e3c30dda73c2cf4da3c1fe1e43bfbc27a3bed95723be02c023bd43d0c3bd23dc43bc37a773b9777a23b7827f33b6671ed3b5e08753b388d2d3b211b733b1a4b523b0ed6ec3af2d57a3aefec363ac470493ab865803aaab1e53aa265f23a9deb413a9bc6573a70e42a3a5731083a48df3c3a46f6ad3a2a98543a1fbb533a046aa139f7320a39c2e4c239bb472c397c92923976307c3946c7173944bdf93929bb1a3928b26a3923c936391f6c3e39049e3638f267cf38f0c30138e99df9
  | 7, 12 => 0x434b0b844328f2a34317b3a042fc4e1d42f9159c42bfc82842b870d042ad9456429bb670426dd9344266f78e4258c7cf424b72b2424092b3423f8f0e4226eed8420c355541d7fe4d41ce3aea41bbd4fa41842d45416326a2415d928b415d2d3c40fd5c8940eda65a40e406e840c8eea34086c91e40811af0400c1e22400008423fe0c39e3fd6cf663fcfecc43fc6f07c3fbcee743faa646c3f96f1e83f5b35893f36e8fe3ef2c9303eca76ba3ec4f5c93ebb1d233eba6e693eadf8b13e51fe3b3e4848ff3e4585ef3e2a98cc3e294fff3e2424c43e066e433e0301fa3defb9ad3dead34f3dd895033dc8296e3dbc044b3da22b0c3d7b3eea3d71fd593d35d18c
  | 7, 13 => 0x4798a9824793c308478d5981478cd288477294e64758bef7474faf6847462177473a6d92470552fe46f8474e46f5e80846f3f1d646da15bd46c5dd0646b0993046aab0fb46a5aa93469f48884696f8e6464f4da14646e00c462ec233462698db462101e545e42abb45de9edc45dd1c1545d1eda145ca501645c9271445bd00e645b799a445b5059c45b2bcb645a4de7d459ded53459a7aba4591ff1b458c1b084566e49145661be6453f5dcf451526ee4508ab2444efaef644d8eb5a44b0b53e44ad12d04488eff6445383ff4430796e43ff470e43f9cac343f9671443f8662a43c5ff0c43bdd24743b50de243a70ae543a5743a437f917b43665c364358c7ff
  | 7, 14 => 0x4c42ef004c2e2dab4c2af8504c1021324c07482c4bf1bf454bddeb9a4bd380b74bafb81c4ba363834b9c124d4b9779ef4b5a26174b550f714b45bfcc4b4480574b36c4a04b3414874afcfe734ac781234ab096b74aacdde34aac3dc34a97a0934a8e4a264a553b434a07ce474a058ddf4a04c69849c137dd49b6faac499c20a5499b52454993a7f0497e8ab7495c4e39495a2b5d492a2f2d4926880b4921b5a3491357a7490b118a490997204902b95548dcf39548c7cd2948c6f34248b7e81148acad09489e7dbe4894d02c488f51064887d501486b9cc54869a69c4860daab485e935b4852601f480895304804f0f947dc3ca447c65c0e47c2ddf347c09368
  | 7, 15 => 0x520551e451fb152a51f0381351db4f1a51ccfdab51bb968e51aadc6b50fcb6f250fc577850fc017750c215eb50b9f53e50af34d550a37433508bf315507c18da5073a02550448b1c50429db5502eaa455013ea854ffb3acc4fec4b764fddcc1c4fa683184f968dac4f8a3cb44f84e4414f83d5dd4f6fc6d44f69f5e04f5a6fd74f47ef4c4f419c344f25ad804f09552f4f0819274f03a1c94ee29ddf4ed160d14ebf4acd4ebdb7684eafe4014eabf50f4ea7c3e84e944b3c4e828a574e5a8cf94e2ff7f04e1a56484e11b4ea4e10be834deb64974da940f24d7c1ea04d5415874ce69ba94cd3f7294cb2d9fd4ca0b7c64c9ad3b34c980e0e4c5402c04c4a69b7
  | 7, 16 => 0x56125a74560a5f2a55fdc57d55f8209255e758a955e3586255e1749655ca845455a84b8e559bb9255582580355784b9c557784d6556da6c755676c7a553eb09b5529dc49550f9dbf550d954955093e2155073dee54f23c2354cd266354920a80548e179a547f701d547405055456a21a54552b865431b23f541b196953f5d5fa53d9ee5053d6fdcd53c48b9553bdcf45539e25065385715653763c0d5359b3fb53505252532862f0530f7a3a530dd69552f5f8e752f219fd52d27e1452b8d9aa52af49ad52ae215d52a0cc4052996d67528cf0845288c9f2528577355270f6e45266b94252652dd5525dc762524b30b652368d01521c231652131f6c52084b2c
  | 7, 17 => 0x5bb9c0fe5b96d7675b6d297d5b60eb4b5b26af105b212d615b1b4a615b04d3015b0237715aef23a75aeb2e685ae7c1bf5a9fbe915a96d7c95a757c235a656b815a5617695a47d4065a24f22f5a1effc55a06035559da571959d8d2e559d2e092599470e7597460c8595bb8d4595af484594545ac591d26b759166efa58fc5c9c58dd2e8f58d6963f58c2ef5958b5a95e58aad99058a0143c58612ef15843bffe58304ff0582edf4d580aba22580558f457f655b757ef772a57e9e41857cefdf257a917155789f01b578258d057712c1d57106ce85702d8b156f51c3656d73f1f56d1b67056abf8c1567f93a356691898565e118d565a3d7756590b955633f86a
  | 7, 18 => 0x6092d946605ea918605c2bfe603fd012603482b5601bb43c6013f4556009f2ef5ffed7895fe54eea5f8feac15f8fd8525f8f11515f7d4ca35f66e6445f6459b65f4b8f225f48864b5f30f9f45f165cf25f0fe0325f0d19ab5f014e9d5edf85f55ebaaa545e9230975e8b96fb5e88f3ec5e656a0e5e6437225e54362c5e4e7aea5e3f5ca45e35d72c5e0044cb5dee6b6b5dd275755dcb1cfa5dc5933f5dc0c5455db8f9435daaf8da5d4631575d3d8c4d5d37922c5d2de73a5d0c7e285d068fe35d017f515cf4f2e35cf326195ca38f0a5c90af7e5c8704475c8048ac5c7c04cf5c7639715c5f8e3d5c4617e25c1db9e85c1389b15c0102275be7e2d45be6621d
  | 7, 19 => 0x65c078d8659a5792658fd5736564da556562eed7655c4e5a654e154f65448fd7653bb5a9650c780064f1c4cb64ef0a7e64a5af076473bef56459fc4764499c76643c9fe56438425e6435c48a6430b85d63d0608263a5989263a5592a639d7a81639a5bfb6397fc7263965c28634e7c64632afeaa632a33a46322425c63071a0762fec6b962e1c29b62e1216e62ddcc1362bc2e5c62b9d8a962adb27b62a89ff76272417f6245d479622d0e096226b0da6224af8a620866096205d88361f7222a61e6b51f61d9161e61b0ce8d61a59074616dfee361597ca7614a3f2d6142791d6131a70f611e7923610ca97860fd5a8260e5b79460dd91ac60d6c195609ba710
  | 7, 20 => 0x6991695b69904ec96986998d696a7a826967b77269627b6269548d24694eff3a6936cf3e6930df5d692e705169273a41691e016968f56dca68e6746468e057d568ddca6368badc8d689777d8688509b668832f49683ff35c67fcab5667fb7ce467f8c41b67d6a2c867d461c167bd3c8767adb0e3679e3ab8679b211f67967091678d779c677efbbb676e54196756ee6f67550f01672e7b7c67270ffe6722ad00670425a966f87fdc66c18c7966adcb036684cbfb667cc29c6678e4496673126166606e58665c40e96658320f6653a3d9664bccff664adcf2664606fd664169d96640f86d65ef78c165e93dc065dc2b3565d33ede65cda52a65ccde6465c2ec67
  | 7, 21 => 0x6d939a626d85bf006d8340c86d7ee3416d6cbf2a6d42e0626d025b646cfbca986cee2f236cdf4af96cdc10756cd4c4926ccf66e66cb4bf456cb455396cab47e96c936a8c6c6b07056c3d6c836c1cce2b6c195fe56bf616126bf497796bee9c076bee0e686bd541576bb1a9576bad69396ba70ca76b73aeec6b58ac7e6b5844706b54a6466b447d356b298e046b25c63c6b21f2666af2f3f26aefe1a56ad97ffd6ad963c86ad5748f6accd4e26ac0491a6aa680f36a8773836a7bb2e16a55e1356a51184f6a4247fd6a38ec4f6a22bee66a161b426a0f01a36a0ced6c6a0822086a03c48169fdfe6a69de091c69da458569cae70769c1909169be6e3d69bc6b26
  | 7, 22 => 0x722b99a17206812871fe46de71ece1b871cee00e71cce27e71afb5527199924471874d1a71541dde71347e7f7114f9d6710fb1627108289170f6939870e8ab9670e551cc70e3dc6970db175f70cd5ae470b1858c70a8fe567098f8c17090df7c707dcbb870694de3704a659070397887702d5a3d702759d9700bae0e6fec830e6fc2e55f6fc2e2136fbc3fd26f9d17036f987e2f6f93c2616f926de26f847fa16f7dd52e6f7696206f6d0f5f6f508a4a6f4eac076f43ea976f28c94c6ef35e706eec8df16edfe1eb6edf7c9c6ebac4046eb17b956eac48236e991aae6e74d7686e73d1506e6656486e3d60666e1b776b6e07b1dc6dc9b1f96dbdca856db9340f
  | 7, 23 => 0x7777aedc776cef35775c0194773a9c7c772b419d771e70057711717b770f7f0d76eef22276e595be76e2cb0276d3771076d0c1e376a8ae2676a6eed2768b9554767a2845766a83c4766667f9765f42f5760329bf76010ff075f001ec7590c5d1755f4484755497e5753c1a0575201c537506c33e74fd500874fb6bb774f8aee274e4177e74df0af474d9cfda74bf559d748d27b1747d87ae747aa90c74730a657440f11774391d8f74197fa673ff5c9c73c4e75773b701af73b11193739f2b39739c80e8738b1b16737f8d32736b23c9734c9f7673122590731187ea73030c0972bc21e472ab5f4f72a6417172a6222272a38d9d727d876d7238611e722f6230
  | 7, 24 => 0x7d3b9cc07d291a647cdffbd57cc4c3b07ca027e27c9f7e7c7c98098d7c85f1297c7227b97c4862047c2395e47c1ebfe47bd8a2127bcf9d887bac4d1a7b8cbbd17b8055d47b7c8fb07b43b31d7b2ee3df7b2a9c047b0259c67afcd7057afac6a87ad120b07acc2fde7ac3e1087aade3e47a8d2c777a6bf5b27a5ac6337a591e0f7a5120837a3f234f7a2269da79fd2fbd79fca01379ef6f1079c53e60797a41607976ef16792a76d37922799579125abc790cff8978fb876978f708f978da634478cad25778c8bc0078ba6f2e789e7b0c78826ff67862d689785ddb12785978f07846c68b782bfc567803e34177f91bf477dfd53c77c666a777c1b63177af7d44
  | 7, 25 => 0x828ac9e38253a06c823fe56f823ec6e4823c15fd8236f38f8235416c8232e66481cce06b81a6e3df819c32b2819b4b0881975c23814c09da8147aab08146daf58128f3f3810ac0a180f9bccb80b7cd1180a4e2c78077f719806c43f7806943d18066a3058061f03280583af6805199b48050a21c80500fae8032d812803070bd80231ba08017021c8012f3f17ff270917fca39d47fb1a60d7f8349fe7f7cb5047f6c93bd7f45c3837f295a5c7f1dbf9e7f18940b7eee8de77ecd50c87e9e811e7e9642097e71d2907e6fdc217e24589d7e1ec8e37e151cff7df44e697debd82b7debcb257de22fbb7dc7732a7dc1594a7d9e80da7d6e9ad67d5b202e7d4a419d
  | 7, 26 => 0x8838fbc388352eca8820d24187d4997b87c248c387ad23a387a82a1f875b92a9874f8de9874a584a87444bb0873aef4c87299de4870c485c86d62f9686c8433f86bb989c86b4b2d786b369b786b129c286a9e43f869f7617865fd91e865f7def86519f6a86453eb985fefde185e61f5f85cf5b4385c4ffd985c3ded685b1d8b385ae8a6385a4cbd1857544508560a92584f3169584d2c17584c9baf4848eec4d845b963e845084aa8428a1a9841e33b984135e9583f484c783b647ca83b377ea83b3418683b31a7d83a64b19839db7c28394a9d4838cae8a8369a809836650848363c3f6833c7e9483114e2f83079e2782f7c97582de378c82910ce7828b485b
  | 7, 27 => 0x8cdcc8df8cd297818cbb13f68cba23848ca9d19d8c9493468c8473f68c839dfd8c78ef728c76a0dc8c764e5c8c6c2dc88c6c29718c5fd6378c3f5d9c8c0b0fa78bd6858c8bd60d088bd1e93e8bbf8e4a8ba351498b90331e8b34a47b8b33bd8c8b2f2b7f8b226ac38addff2e8ac1d3288aac706d8aa2abe88a9de2f18a7a9db88a70cca28a6f105b8a5ac2328a5161848a304b448a224c288a1656d289cb9dc289c21aea8997b887897ebe328952d794894e9e1a89295ab48928487389148cd388c3bb4f88c355e788b87acb88b703e688b702eb88b59c8a889d2f59888b0dc6888486d1887b0991885f34ee885bec338856635b88522a6488505af7883d2e4d
  | 7, 28 => 0x925becf9924e31199249b3269231eb739228b90e91ffdd0791fc3d6d91ecb7d991d7069f91ce723291b901cf91b813ea915985fb910a122a90b4006f90afc033906c05739061903f903e54b59033b524901c386b8ff96af68ff3586c8fb464b68facd3798faa2cc78f8c10978f8b65ae8f7b5de48f70e3568f6f7fe28f6ded998f6a7ab58f69047f8f577a9f8f533e868f4ddcde8f4be6f88f2f8aec8f295bc48f10fff38f042eb78f006ca28ed88acd8ed0cc8d8ecc8e8d8ecbd7548ec7b0ec8eb6e2ca8e9215948e6a768d8e6302838e5c4e468e5910f58e3d634f8e29d7d78e26e5f78db99b488db72a9c8d8425078d7d71178d7869e68ce6acb38cdd34a3
  | 7, 29 => 0x974a5a39973e3696971f8fb6971329b99705120b97003c2b96fce5c696d01321969c8921967933609677bd2a965c958996305e1095feb81b95f2f05495ec69ca95dce18f95d69c0595c7433b95c31af8959bf2999575de8b9553881e95522fc3954d6df6954c1bfa954a07bc9540ad169529772395225003951f691794d8a18b94c496b294a95f5e9495692c9492ddb2947b455e9437159c9413414f940baf2d9408740b93ff390693d89eaf93d7cc4393cfe37993c13e9b93a98caf939c8143937ec4bf93593a8c934ff48a934f2dc493384e8a930bf36e9301392e92fb6e8992e53e3792e4a40692ddd80692b6846892953efd929274fd9281b4d39274a528
  | 7, 30 => 0x9c69df519c6395789c31e4e49c14133a9c13384c9c0945a09bea9eb89bd4a9df9bce6d3a9ba462de9b9a956b9b9703f59b89171a9b65def89b4c72869b2dce579b0590289b0132a19aee5c629aeb76b19ae4fffe9ad9e68b9ad2e1509acff7469abae1599ab8455a9aa006b19a67f3379a5e5fd59a56ee569a4707359a1aac1999e092e299c9a77399c93a3e99bcd2b799ba47d099ad2ed599a8312299a4bb02999b87279976ff8e9972845b995d02aa9937be1a990b8d2698f5fe4c98f04ae198c6cc9598c30bb098a41970989b05a998762bcf987437cd983b3f25982a83cc98267747980f33cf9805a3e197fafd0c9783268b977abe1e9773f4429754ba51
  | 7, 31 => 0xa1d1a3aea1c22db6a1b60c82a18b31eea16e18cba1607947a14a8c27a13bd84ba101dc92a0cfbfc5a0b0d0eba0a58af5a093d74aa0855b69a06bbb55a06a0ba9a05bb1f0a03f4d48a03a73baa006866a9fbfd4439fbed9729fa9b2ac9f9f4eb09f892c1d9f7bf9f09f7a2af59f75beff9f4784239f1dec7a9f1b26d59ed629319eb2adcc9ea8ad009e99c5e79e98d0a69e8cf9ac9e4ff7719e3bb3879e33d4ec9e2dbe589e2d3ac79e0ef4d69dfb72369df7d4cb9deb9d439dcdc3749dbd72449db4d2679da9a9399d8462029d5eeb2d9d4e037f9d3f16bb9d3e8f329d1ecbc39d1c0c8f9d17cb689d14bd429cf729b79cd5fbe69ca6e41b9c8009d79c755d78
  | 7, 32 => 0xa697cd48a685b79ea66aaf8fa65cb2a4a63f4fafa6365dcfa61c9cc9a5f1ecc4a5ae4bb6a5a64e1fa574db23a5592595a55408e8a54714f0a53cfe2da52dfb19a50155e6a4fe0e27a4f94880a4f8a110a4b1ae6aa4a067c7a4923716a46da3d8a4626ff5a455c670a42ac53aa406231da3d41e4da3c6d6c3a3b74bbea3ae941aa3a86329a3a80bb9a39fc079a38da818a37df0daa375a935a3731f65a3698c9fa33be304a33b69c5a317fe4ba3104856a30914bca2e3ac9ea2e072faa2dd25e5a2d4e431a2abd7d4a293f09fa28a69a4a2845a4ea26fa34ca26c1df5a26ac316a2553695a241a4fda236ebc4a23614c8a21667e8a214873fa207c741a1f93736
  | 7, 33 => 0xab08b705ab04c9ddaaff06abaaf7e2b6aadb85f3aa687f22aa4980a1aa452991aa25f412a9f55f67a9f47719a9e57dcaa9c34916a9c2e99ca9b25c38a9925c3da9907e58a966e066a96554f9a9536d8da944cd73a9310977a930a090a91417a0a8d17e70a8d0e661a8cf7d20a8866956a86f31f2a8648d5da862bd1da85b9c23a84a90f6a84315e6a837e8f9a8255610a80a6233a7ff01ada7e1d616a7de7870a7db6d6fa7b0650ba79fb3c7a79d2202a79b69aca78974f5a778c454a76b4f4da765d7faa75add60a74b4787a74520ada73369e3a721479da715035ca7147ac5a7070867a6fefc75a6ea9da8a6e8ab3aa6df396ca6bea662a6aeed54a6ae84b7
  | 7, 34 => 0xb05f3adcb05bdff8b03b1c5fb0316723b0154818afec201eafebb45aafe9653dafdef203afd5efccafb22933af8ad50eaf88ed45af7e5c2daf788dd1af5a27acaf470c66af3327ccaf25680daee9412baedd696eaedbeef0aed822e5aeacd1bbae7a07f8ae43e66cadf763e5adf473f8ade71943adcd7a96adbb5be8ada685f3ad74bff1ad71661dad444677ad433354ad09eef0acf6fa26acbf819aac86f3eeac8550d0ac5e9f2eac3c988dac23c6c8ac203c81ac11c4d5ac0970d1ac08d977ac08012babe1faf9abd61055abd18288abbbc2b9abbb3886abad731daba7945fab9c9261ab7b52adab6b67d5ab65e7feab647f1bab4e691bab49c28aab1e8c8b
  | 7, 35 => 0xb52ab44db4c69b10b4bd3eacb4b7c983b4b27f72b49eb14fb467ab42b448d8a7b4122ae2b3d1d119b3bfa749b3b30757b3842a74b369e4f5b3686ebfb3562109b3520c41b34d471eb33dffa7b313de72b301dfb8b2f9fb01b2f88354b2ea0eb9b2e664a6b2c17783b2bc2bc8b2a9c6eab2a00218b29c2d66b28b6e56b27d87b3b275c1e6b26a3914b269e62db25d20cfb25c76edb23ccd8fb2178744b2069b61b1f1e989b1d2d40ab1b90588b1b5d2d5b1a60c98b19e29acb19131d9b1838f47b177d426b176d427b165fce9b165918ab15d9913b1513812b1406cdcb1251953b1200722b0df3a84b0d34201b0c810ccb09a7092b08e6291b08687b5b07148bc
  | 7, 36 => 0xb9a1b450b9858bbbb985498cb954389eb941dd1bb93a9098b9244151b9238bb6b91f90c3b91637dcb91374ccb91232bfb8b0f5b1b8ad8c6db89bc33ab87677fab85802fcb82ebfcdb7fafb32b7d3b0e4b7c0a8dbb7aa7e56b7a8f6efb791368db78a874fb77e2effb7794bf6b758a4ccb75215e4b749d50ab73ff736b737b8cab7141b79b70b5daeb700cc5bb6fea666b6fad8c9b6fa6d05b6ed26d6b6e2d1dcb6bfb898b6af85aab6967739b66db2f5b65b783fb6547e81b645a547b63e8ff7b62871f1b60754e6b5e1844eb5e0fc76b5ca4c10b5b77e2ab5b461f1b5902909b58d74c5b57154edb54f7a5ab54ea20eb54a1540b5449823b53b688ab539d552
  | 7, 37 => 0xbf7e8ccdbf74493ebf65910ebf654938bf653cc4bf52f044bf48c4b4bf1361a9bf12365abeb8ab0abeb770adbeb019d9bea7fb84be6e7b3dbe4929dbbe381453be22d424be16890ebdbc3f11bdb9d175bdb59ca2bdae04d1bd9047cbbd78731bbd68c1f4bd5c6ceabd569d44bd481cb7bd16353ebcfe4169bcf80b4bbcf03cf9bc885194bc878051bc7ca571bc6bfe07bc5e3305bc57fc22bc4e049dbc3b9256bc354baebc1d1430bbecc5edbbe6e79bbbbb418cbbbb2494bbb4f983bba81d9ebb92d206bb4d3c44bb49c479bb30df81bb05c3b9bac15411ba47a138ba2fc850b9fd6210b9fb3ed2b9f6f76eb9dd9279b9cdd598b9ca7d3ab9c6ad7bb9a8c71b
  | 7, 38 => 0xc4e571b1c4dff209c4bdb8aac4b85152c4a909ccc4828b8bc46e9559c46975e9c442d85bc43bc065c42e7276c406c3f6c3c143e6c3ab3cffc3970a15c38bd864c368bb42c362bf09c3248b03c319e2a8c3101f35c2bf92a2c27935c8c23da4f7c226f413c2136405c1fec366c1fd94bec1fb6626c1d9b175c1d5699ac18ca6fbc18ac36bc1789fd8c15e556dc158b17ac1522c87c1438dfbc124aa0ac1212994c1200313c11b76cfc10c93d2c0e86e36c0a7fd53c09075edc086c0b1c06f00ecc05c88fac0532c96c05095c6c0324461c02bb23ec02871dec0250ef6bfe5d187bfcdd77abfcca165bfba1f09bfb0bb14bfad3a07bfa4fd38bf8fc338bf851e63
  | 7, 39 => 0xcaf0ddcccae8157acae7dc61cad347decabe2c2bcaac0d7dca809efaca04774ec9fb10a3c9f8ee7ac9d7625fc9d2406cc9791836c93615f1c932e57dc928a34fc90b667ac8f98b0cc8f6461cc8da031cc88c5676c87c4895c86fcb15c861da35c85530b0c85246a6c83d4d94c825829cc7f170b4c7b58e37c75c52b8c758fffbc746e14dc72a8082c703088cc6f09ebdc6d9a3e1c6af14d6c69e7be3c690441dc66f5291c66c1ee5c66b8835c6357f08c6303997c629c73fc6073181c5f87b2fc5e58297c5d82793c5d2f840c5c197f6c5945edcc58f2ee0c58dfe2bc58686dfc5825014c5627f99c55fe387c5545aadc53b428bc532c1fdc522215ec4f17c22
  | 7, 40 => 0xd062548ed0390299d036d7eed008a737d00843b7cff18e81cfe51cc6cfd785f5cfba9652cfb93b24cfb6afd6cfacdd5dcf73c5f6cf65523ecf5cb84dcf47fcefcf1ee104cef74cf6cedaf033ce9c234ace846d20ce7c1fbfce6c81c8ce6b0b63ce1ce117cdefb0f9cde07ff1cdd100f8cdc18071cdabf6d2cd721b3acd6d5593cd58f545cd52d7cdcd4d64d9cd4223a3cd18a10accffafb3ccf7e195cce560caccd15045ccc52a17ccb29ddfccaf2f41cc86101fcc7a28d9cc6e980bcc684041cc5e9a47cc5dd503cc5cc0d2cc5b0663cc4e89a5cc32a41fcc2a050dcc0378cbcb957383cb914436cb879ef1cb7c3922cb50d9e6cb5012d4cb394cabcb147ab7
  | 7, 41 => 0xd4e60e6fd4dfb9a3d4c3eee7d4a7688bd4426872d43a869fd40a27d4d40806fed3eb1e9ad3e6f896d3d3e2c2d3cbe778d3cb818cd3c51035d39eec29d37f1829d379eceed3787394d36f0100d36d52f2d35e178cd35d4250d35944dbd342f70ad33e04d2d338bdb8d32eacd9d31e59f0d2f274dfd2d4b27bd2d2968ed2bab13fd2b04a79d2a6e32cd27cb6d4d257e8b9d23b9873d21d77dcd21a4e1cd207a687d1f4f67fd1cce4d6d1be6ed7d1bac628d1a0f434d19abbccd1967357d18613e3d157595fd1566dadd150698fd13a2985d130e37ad12fe387d10ff778d10ba971d0fc2f1ad0eb3043d09297b6d0884855d07a6884d06fa9abd06f0e94d0649f16
  | 7, 42 => 0xd95b6233d959f241d95402cdd94f481ad94ee49ad9400c93d93d87e6d9393f92d9176245d8efac19d8ed43cdd8c624d8d8c3bfbfd8b7b395d8961c4ad884a5c7d85d2fefd8513566d80f767ed7fb9027d7f17e9ad7ed1838d7e768cfd7e15ad0d7db0a89d7c3a15ed7b1ac46d7ad4458d7899138d7781e3dd74cb44dd745f84bd73f0427d734ab98d73241fad71e836ad716699ed71460e3d6e7a459d6e2b88bd6de9e40d6ddf43cd6d828a2d6a04de8d69eb6ddd69896cdd687bc3ad6827ea1d62f68fbd62d8121d61a90f7d61a4d78d60e0d7ed5e6dcbdd5cae496d5b41e40d558a97bd533aff5d5220327d51f7162d51790ead4f171c4d4f0f799d4e7262d
  | 7, 43 => 0xde1ab4d7de165839de0555efddf7daf6dde9042cddde2f58ddc3876dddafdfa1dd6aec7fdd41475bdd3dc04edd29ad5edd22f5f6dd1a83a5dd06e3d7dcfb68a8dcf66048dcdb69addccf3521dcb3f3d5dca3e333dc990143dc7fca96dc7f5e9bdc797160dc7360dbdc56894adc52b190dc20ac21dc15be7adc018a2adbff3966dbaaaeb5dba4c9b0db61de09db43c94ddb3dab48db27b5cbdb24685edb1385b9db0d61cedb08856fdaf3b57ddae3d806daaa069cda7c2b47da7ab10fda61dd2cda53f26ada50817dda4931d4da2fc246da2eb777da211020d9fa4268d9e0ee8ed9d3059ed9c9b650d9c9159dd9ae803cd9a61628d98f9349d98d4285d95bb36b
  | 7, 44 => 0xe398d376e38f2d78e37f5dabe37e735ae364a704e35d3fd8e32ad76de3106e12e30df211e2d452cfe2d1c9bae2d0f16ee2b96760e29557f5e277a43ce27552aee2744767e24c29f7e244b55ee23a18e3e2364cfce1fa81cde1f74cd8e1f35799e1edd638e1e4d452e1b5ea2ee1ae5cb2e1ad3903e1560784e0dc783ce0b0c46fe0addcd6e0a9b7dee06f8279e068b406e05e00c5e057fc0ce04ec53ee04d6edde043c6e3e00dbdb6dffb16f0dfdf702fdfce52b2df99d6a4df8c7657df8942cadf88288cdf604d6adf4f26fbdf382235df138139df130c3cdf0bc77bdeeb28eddee4c313deb1fadbdea768b3de7f0b8bde53bb01de4dbcd2de463863de265a86
  | 7, 45 => 0xe9840b59e97494e8e95e0499e94505a7e9429d5be93dfe96e93d90ece935373ae92b2c46e9060583e900042be8e13f4fe8cf8ba4e8cb42f1e8b32ee1e851780de818e661e7e5d496e7deeac6e7c7a543e7c060b3e7bc1e00e7baf5ffe79dfa21e74840b9e72b167be6ed781be6cd35a2e6c9bcbee6c57e21e6aaed47e67125ffe65bb776e6334511e626c786e60e1965e60977cee6029dcae5f2c308e5e1b3ece5e191b6e5d66b20e5b41e25e59a4bdce542f83be53c0412e533ba15e50cd6afe504fe09e4db98e8e4c24696e4c12274e4a90531e4a63fcce4966ad9e48f5f95e47a9b6ee46f7636e45de151e4247936e414a759e405ac2be3dc344fe399e8fb
  | 7, 46 => 0xeee2b68feedfda63eedc5c93eea663e9eea3fb69ee9542c7ee94a449ee8ca3acee8127b1ee80ce0bee6e0f60ee60f2f9ee36c9a5ee28865dee12c54dee091011ee0296c1edf6151dedf00c4cede6024ceddbee4ded7f06eced75d9f5ed6973f8ed26731fed25ffc0ed115675ed105b43ed07d4adecf958ccecf6989eecc5cb2aec6e369fec6b1808ec563e80ec5256e7ec19f343ebfea1f0ebd9b4cdebd55bcdebd032e7ebbd167bebaed3bfeba52384eb9e1840eb755e19eb5bbcf8eb584f55eb4c0913eb44c916eb406b8feb3d04aceb076764eaf82623eaf008fdead47602eaa78c21ea4bc40bea431485e9e08265e9d791d3e9a95c5be9942c9ce984f115
  | 7, 47 => 0xf37209e4f36d449cf367d1f7f366db9cf353e2dff32a4c71f3201a90f3117e40f2df8832f2d7cacef2afb1f4f2a525acf280ddebf27b317ef25261f5f24ca666f22de2fdf21bf636f21939acf20fcb3bf2002040f1f95734f1d06b38f1ce1097f1b3849bf1a6f290f18e4e24f1784439f170600af16191faf1411580f131d1caf127f201f12222e6f101fc6ef100029ef0f8695ff0f73096f0c49457f0be3d76f0b6b375f0a5f076f09b91cef0857a5ff075dfa9f06840fef05e0487f0546a64f04f03a7f041e202f02d76b9f0296f4defbc7647efb0ea66efa7138cef95be8def8bcdfbef7db586ef57b8faef3a1ca1ef335fc1ef19a4d0ef015542eeea3911
  | 7, 48 => 0xf9042433f8c23d46f8bf77a1f895c760f880c6d4f855973ef84eb846f833943df82e5cddf8272205f81aa65df80fa0d3f7f28f48f7e23b98f7c6d136f7c43d1bf7a84e94f7a3d856f79cbb55f7813a1af75b3d8ef739e369f7228f30f713d73ff6f4ac3ff6f4507cf6af865bf6a9cb55f65aaaaef657f758f656d538f651af0df642186cf635a2a4f60c94a5f6085d71f606d993f5f16f3af5e05daef5b4f1e4f5ae1a73f58fe05cf51b09f5f517e2e5f50dc04cf4d2a7daf4c930adf4c296b8f4b303e2f49f418ef46fc605f469dc77f4468a17f42435d0f41c0488f4168d58f4081177f4037259f3e6b4a2f3dc3983f3caa704f3a77070f3a1c7bcf3733036
  | 7, 49 => 0xfdf0164bfdeac4ccfdcb3383fdb57673fdaefc54fd93ab53fd90ee05fd8afa16fd87d69ffd676c26fd5d2e3bfd536d0dfd4eb25afd3f76d3fd3ce5b2fd03f230fcff4c17fcfad091fcef1659fcecae0dfccaddc6fcc3aa8ffca84566fc71364efc3bbf7bfc38425bfc37fc8cfc2c86cefc20dd5afc0ef661fc0ca519fbec75b6fbdae3c7fbdaa587fbc7ad2efbc1bc8dfbb3721efbae863cfb9c1d90fb795988fb3e6e67fb31eed1fb2f82bafb2e4632fb0a0772fafd96fafaf397f8fad792e2facfb439fac3d065fabee51cfaac740bfa9321d7fa44015bfa37f49ffa04de59fa0187f4f9c44b15f9b38880f9611aa0f9554771f92dd199f9208f7cf91c22e6
  | 7, 50 => 0xffff0634fffea3a6ffdc7f40ffc58e99ffc10572ffb3f673ffaa18f5ff88b94fff86098aff58e3f3ff3d1588ff38101dff083ac1fefbb8fcfef2921bfed227d0fea4321afe971ab2fe8c9768fe7e7e7afe7ddfebfe69f639fe5df694fe554becfe236c5afdfce37afdfcb7e4
  | 8, 0 => 0x13ec0a33133606d9131d3b5412fd05a512d88d1712c7ac7e12a036a6128177ed126f593f122bc8a911f546a611b6e00f116093e1111d5c611106cdc710eee49c10bcd6ce10af5719109989db108a8de81026e8da0f52f7e70f1c517e0ecd7e060eccb7400e9187990e62c7b30db3a33c0d4c5b2b0d359d660d31a8270d2e3d660d2c2e290cda57470cc838990b8bbf6b0b15b6280ae68dfb0a9f6c030a5133e109c8d28f08cb2a350858d4330801277907f0d02407a389060790ca2a07852a5a07695452075d3abb07540f0806940e5505a02dba04e56c6204be9b5d0499b2c10402104d03e57276021cff93020fff7e01c0cf2f01737d8800f8abef002f4827
  | 8, 1 => 0x249d63ef2492319723fc0e4423d4986c23937e852238b79e2232fccd220a9a9b2209c14921da3c2021a9023c219525c6212bd5322085ba6f1feab86f1fbe639e1f505e561eb180c41da0f8bb1d8af6f41d43fbd41d42c60e1d22f2e51c7f660e1c4478291c3bd1d81c1160c61c02e4e51b9b06e31b3be7891ad3e37a1a6beff41a52295d1a51558f1a4426601a3039c419edd2a919b15e6819959b0d196926bf1917953718bc18ae18b98c20189246be1867ad141803566017c0281517a9689617948f0e178b09961742223f17416487172371541703b38d16c885cc167ebc1d167506e11568bc1b14f312d414c25be714755aa7147387c8144456111439cce4
  | 8, 2 => 0x3d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cf2ea2c3ce83b323ce7d84a3cc117773c5cd0913b9517d93b8c25f93b6b92a33afc16493a9cdd1a3a4a87f9387f886f386dc6753860df7e382614fb380b1a5e37fc88ca376a4f6936fa74a835db239334d1c21a34bca48e33e83ed833c0c9003354954533513a603265f79931b30d7c315f0dca313507a630a6803d307f0a653069bd2d3044248c303ac8283028a97a2ff1212a2f21b87a2f1583e82ee5f83b2ea7d59d2dbb214e2cf45da32c8995d12c33b3742b5379482aa950482a5066c529e93d172990644b2900b4f728f2496d28a5bcb4276f815f259565192572009525029ba3250036df24ba3ed6
  | 8, 3 => 0x4f4e6d214f1c75a54f01e97c4ed13bb34dcff4e94d2e4be94d1671054cfebf194cae6cf64c8d80f44c6125d84c50a0f34be20cd84b43cfa04b36c4a04b0d46544a93910d4a258bc54a0c99e049e5240849c137dd48bfad1f48be36e948a30f48479295b94749554c470ecdb246d9577146cd9c50458b61604541e848452bb7f64488eff64433319843cfd02243cc419643cb072843a4cbbe436b49e542ed440f42a809fe41b4675841a234a6419260b7417604ab414c6349412582f0411da5b740fd5c8940f62fdf409f8ab4409e34a43ff1a89f3fd242ec3fc0243e3f643da43f521ef63f1911403eb72f933e0da1cd3e0800243da3a9703da141243d9f9c85
  | 8, 4 => 0x630363cc62a89ff7620d6f8d61fe3406619f6a4560f5b64260c081b7603ddda460364b426013f4556001d5a75fecffb25ebd6c475e6214035e4f53365e471a635db7a25f5daaf8da5c5597f65bf8a09c5bc1505f5b8b47325b8a9b545b7badac5b5cf9ab5b1760205ab5abb15a9a33625a910ab559bf3e1358652e3d572b3dcc56cff38d56cdce4e56b41d9756a65876567ab1f456713ef9564fc878562852a05619d07f55fdc57d555e780a552f3dc755239fa454bb11625400b90d53fb90b353d94335533d435d532b31af5325690852d41b9452b2351451bfab7251a2f1b5516466395123e0195111b384509f8ca3506e3a1a505960925046c4424f85907a
  | 8, 5 => 0x7673e45e764d3db5764401fc75a337077596bf2d75910ad37584e27374e1c74f749a204b745985b3742c1b0373f742fa73be14ec73793d24733d135672970f857278be20712a2db970e422b070694de370227bd6700149d46fef2b266f9675c96f36b6b86f1f7e7a6ee55b736ea4acc46ea16f056e8f07bc6e3ca8b56d97aec66d42739e6ce0bd3b6cd46e566bf5ec266bf2d3266be3cd786bbf6b7e6b58cb236b3d020a6af4746f6aeac5db6a866f276a75398c6a314b076a20792e6a0e5a806999900369904ec9694152886940e6c4690b81846874221a685bd80f67af13ba6722ad006716b47367108e52655e0be16502a58764d6e24c644d152063716914
  | 8, 6 => 0x8cb80d3c8ca877188c8fab938c5ba5cf8b659dc48b3625d88a7a9a9d8969c355895dd9a188f2ca4188c8f86088a3b6dc8875e2ba881c49d687abe57287a84624877f470c86bb27768646d6de861a5c8185db428985b3ccb1857f377784d0ab2d84135e958402ce3784013fe783974926838f9fac8260f229824f20f6824ebd7681f4635f81a2fbbd8124f5e7811ec7de8112770580b185228045d12780067e947f82a65d7f2d59fd7ed5e67c7e67abc27d57e2b57c40e7c27c1b05047b9abeb87b7c8fb07b4367897af98ef17ab727867a98c0657a7938dc7a51c3047a076bf279fc07f67985c097797a41607937382478e4f5a2779b444e76b73a4776abcfae
  | 8, 7 => 0x9de491ff9ddb52d89dc6e8679d717a869d3b975e9cee05e09c6b500d9c4dfd449c26fc249c08a19f9bed4a379bea8a5f9bca85189b8b7f669b4c7f429b237b579a80d3c49a31aaa69a02cdee99f9d8c3999e3acc99661cd89839f57d97b3be8397a2ad88979476b89790a9e097181da9967edfc8960bbbd995cb9afe95b97c5095a70165956af0e495546bd09542aab194ffe11f94dbd1b49492ddb29452b81d94213f909406f9df93080b4c92a9353792a47a8492953efd928a05769244de8392427637923c767590943691903af60b902d5b0c8faa1b9f8f9730f68f66a91b8f0950aa8ef8c9ee8e5c135a8e349d828e3118c78d8425078d4f66ca8d29a281
  | 8, 8 => 0xb41a71fab401a675b3ef6d88b35ff266b275c1e6b1f1f8aeb19f34c8b1838f47b141b29ab0b06ff8aff87daeaf8e44b8af359018af0a244eae9fb3e9ae08364cadf473f8adb8d1c0ad70b361ad1f9a1cacd99b96aba7945fab8e1314ab858806ab75d046ab7128a0ab5552aaab08b705aa70fe3da96bd003a92e1f67a91c00b9a906a98fa8fdcabba8f48ae1a888922ba837e8f9a7d65a1ba77db8c7a7787976a7697e48a7420870a70cc526a65d0717a64e8b36a648124ca643b4c5a59a5c9ea57263d1a54e664ba4c9dd97a4c92733a3bebdf8a304b735a26835d3a1ea2ffda156df12a0bdc985a022680c9f9b20929f57d0349ee8568d9e34edaf9deb9d43
  | 8, 9 => 0xc9123a57c90dcec6c8bac5fac88323f1c7b80108c74aa3c2c6dc9e7ac6579413c6457565c638f60bc629c73fc613a061c58557c3c5547d17c492f2f4c3827a75c33bcbb0c2157f87c1ad5ec7c169a7a0c1645d2cc11b76cfc0edcc81c09467eac088584ac026c9e4c02126d4c016ba9bbfd6d0e9bfa320febf75efa6be769f18be2c3e52bdf4d4f6bd880469bd541193bd4946fdbc41653bbb32f41dbaa031c9ba7a062eba427f45ba322c81ba2b822dba11faf3b9fc0058b9c192a0b9a45e1db981579cb9653685b93140c9b8db3bf4b806c79fb800f691b7f96484b7ba7b55b7b328feb7acf0edb6e02c80b6b375dab5f481dbb5c668b8b5bdd37bb536f93d
  | 8, 10 => 0xddce86eedc5b1b28dc06615adb7c6105db0d61cedae1e332dabcacbbda70651bda5e734eda067d68da02dafada025fd3d9f67adfd99ad6ebd963f390d80e38fad7fdd228d7cf11d9d7c1c93cd753c3f4d749a837d7000549d69e5019d676da41d58f793dd5053b33d4b4a79ed48d31c6d45050ead428db12d4034cd6d3f99519d3f12e28d3ba0645d358ca24d2c7c583d271ba71d23eabb7d20f18d0d175aa0ed11942a1d118e234d0bc3a17cff18e81cf7791e2cecbf8a6ceb7c1d8ce63f497ce16f6e3cddc3d11cdc8ba32cc3c097fcb78c448cb694c08cb41d630cad7f953ca965058ca93785dca8c625dca5896e9ca3cd449ca1e5d15c9ad816cc98e47ff
  | 8, 11 => 0xf029aa86ef2e9b0feecba126eeca28f2eeb98278ee9b0dd6ee18b783edacebaceda087bded71f1d3ed070007ed03ec8becfedf3fecf3ebfdece124ddeccf062fecc677f9ec85e6b5ec663512ec58a0dbec4ae460ec01c0ebeb373cc0eb1c83beeacf38b1eace13c6eac36ef1eaa4dc92ea5d6b67ea5d0618ea36d74ae9e3dfc4e9877a69e8f3ed30e892c0b4e78c552be7311744e7125d9fe6c3db03e6a45857e6527f1ce604fcffe5f93c5de5685c65e5563db7e4ee680be4e004dee4386609e3cc9162e3a3bb46e3412cc1e286305de27df1c3e2760958e1f09bdde1c02f6ee183f5d5e042b81de03fa7b4df1b03fdde7c5035de2570bcde139a83ddf5fcc6
  | 8, 12 => 0xfffdfc59ff89d50dff652815ff33d146ff257e59ff123350fee73185fee14d72fdb187fafd1304b1fcf71076fcd4c3e5fc4e4806fbadfa39fba0a51cfb236d54fb1f7172fabb6945fab21684f8ec2452f8437cc5f8350b36f80fa0d3f8037aa5f7af6be0f779aaaaf75ba0adf6b00b97f63e7977f542c7dcf4da989ff4c886ecf4b6683ef42e45c1f3c7c4c5f36e4cfcf303e5cdf29bf981f26d989ff24622c7f2084b3af1dccc71f198da04f179c596f0715766f071128b
  | 9, 0 => 0xfe971ab2f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172b40748eeb158ad0fa4234630a0e187959437159c8302b3d677cbd18269904ec94e31041e46d95771448b58423ba45360196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x30a6480c60c000000a00881800001828290400000000000080000060a18406000000000000c006480c05183001183140e306000000000000e00000c103880c000000000003000c50080e30600000a418a4060000105048820008602c609818010c510c1303000000000000bd921016215018008629060981f64c4058c54060000000000002000000000000bb26402c64a03000544200a303000000001420000000000084000060a1805181f60c9058c8406000324a00460c0000000000010000022840901000c143006303
  | 1 => 0x60824410000000001840000c498a621830000025002208002320b18a60c0062501028c180000290829040000050109206002180501c60c00001050188200060a182018180118324c8306003108a98a60c000000603880c000000009084000d532084306002286298260c00654c8210c18008600c0518300000000c81000000000188208003150c210c18000001c09103000005010520800000828044100000016414820000010a4210400000500c5206000000102440c00000c503880c000018a62101800000540a203
  | 2 => 0x3288480460c0000100038818000022840901800000081220300228a018a60c000180e048c18006498a861830010c0180e306003006282460c000000001840400002286090180000310c52030022aa018a60c000000201880c0060a18601818000041504208000006a00440c003550c214c18006c90807183000d921484306000008600c4060000016424818000010005104000000080e2030000000000014003250c028c18000018a01101800c543006306000000001c202000000000003000c0192091830000002812208
  | 3 => 0x140702460c0000002018820008c29262983000000540a2080028a8a19260c000000001840c0064990091830000025012208000000401c40c00650c5028c18000000086080800000000e100002306481460c003150c028c18002a8a80718300000304062030000000188202000011503880c000021807101800c90381230600000010244100060109028c18000018a86101800000000000b000004a02440600000c132080c0000182051040000000012101000006080c41000000c0008818000000040080000c543002306
  | 4 => 0x300440c00430d4018c18000022a05101800c50080a30600310a098a60c000010502882000002886090180180514c93060000048920410000180a048c180000028429030000042402208000b26a01460c00008d4048c18000001c09101801893140a306000b00a81c60c000011431480c000000407103000c9058c8306001900b19260c0000000000000000021860901800000200620600000030244060000109240820000029028904000d543084306003008481c60c0000114304820000021801101800c901812306
  | 5 => 0x190a019260c0000000000024000020a42104000003540a208001b24201460c0046485038c18008602c62983000004300220600000608244060032515038c18000022803104000003040a20300282a418a60c00460c9008c18000021007101800d91500e306002320b18260c0000000310400000002c609040000052105203003286480460c0000000028420000002c60901801150180e306000008000440c00000c501880c0000218041030000045402206002128a81c60c00000d404880c00ca1920918300119058c9306
  | 6 => 0x3008480c60c00000c504880c00a4a2860983001192148430600218a418a60c00000c502880c0000000608818010c500c53060028a8a18260c0031402048c1800002128410400180454c9306000000020a210000014032481800a6a8084983001883140e30600000a298241000314d4048c18000022a05104000000500e2030000060a104060036485048c18000029260904000c902812306003286082460c000000202882000c2a120318300119324c830600300a6a1260c00620d5104c180000280849040000042002203
  | 7 => 0x3128281460c00000080088180084a90629830011831402306003286282460c000010801880c008c98a0118300000324c8203001928619060c0052514314c18000018a84101800000180a208000008a9084100036484048c18000001407101800000008110200292a018a60c000011432080c00c418a62183000000500a20600000a418241000460c9314c18000012882904000952500e306000000302441000460d5028c18008a8140718300000520c1203001926400c60c003050c008c0c0000024031040018831406306
  | 8 => 0x22a0101c60c000008521080c008600407183000000280620800000a29904060031016314c18000010207100800d92040e306002306080c60c000011432480c006480407183000d91040e306002120100c60c00614c9320c180000182849040000040412208000000000001a0046141314c18000020004103000020180e306002306081c60c00464c9008c180084804071830000045085203000008601440600000090208180064a90629830000042084203000000a81440c0060145424c18000001009103000554300e306
  | 9 => 0x22a6281c60c0000806028c1800a0a2864983000c54300e306002306081460c0042402028c18000020a01101800002010920800230a299260c0050109324c18000101407183001893150c306000008281c406000010130480c006280c071830018831412306003006481c60c000010c10480c006499001183000002050c201001aa8610260c003250c008c18006aa182098300019058c530600000001082000043002018c18000000c05101800d920406306001920100c60c00450c9304c18000020203104000001040e203
  | 10 => 0x228a019260c0000114300818008c82c8698300000454482080010a4201c60c00354d4028c180000210051018000e35012306001926299060c0000109048820000012860904000d92500e3060018a8618860c00600d5214c18008c928071830000010406203000040302460c0043002028c18008a2906298300180454c5306000004080c40200624c1028c18006c90a0118300115520c53060030064a1860c0000054048820006480405183000d91040a30600290a018a60c000000a04880c0000202051040000203812306
  | 11 => 0x1b24082460c002150c210c180062988051830000005881201001920102460c0036441048c18000000000007000551500a3060030a6410860c000000202880c0000282641018008532484306002306481c60c000008503880c00649a80918300000414062030018aa620a60c0031406028c1800c019205183000c5324c43060028aa021260c0006416424c1800031a8091830000042406208003286280460c00460d5104c1800c212a071830008542484306000320b19260c000010103880c006281407183000c5424c4306
  | 12 => 0x10a4202460c000005002882000c018a0718300119214023060018a6202460c00000120288200000202031018000020006208000008618a406000014131080c006280c091830000a350123060000084814410000010502880c00a0a2862983000993500a30600000400244100000055048820000021020901800c503812306000008a102402000010c21480c008c8a8071830000050091208000040502460c0000105140820008c192031830000021402203000002082440600460d5204c18000010209100800001040a203
  | 13 => 0x1920301c60c00500c9314c18008628064983000002140a2030032a8601c60c000010c038818008c99203183001090180e306002808498a60c0036548314c180062814091830018032406306000008081440600460c5310c1800c6a120718300118504c9306000000302440c00604c9320c18008c98a621830000050085208002306280c60c00460d5210c180062a2a071830018831402306000000b18a40c006150d018c18000002c649030001a520c530600292a418a60c0045540324c1800c018a861830018d4140e306
  | 14 => 0x828904100060115214c18006c90a0718300180424c9306001920501c60c0042406028c1800030140718300119520c5306000002a014406006250d028c1800848140718300145500c9306001928499060c003250c018c18004202c429830000002812206002324080c60c00460d5214c18000022a609040000021508203001320b18a60c00460c5028c18008a99207183000c94300e306002326281460c0046481038c1800c098a86183001803140a306002286498a60c0045509038c18000002c429018000021412203
  | 15 => 0x8681440c0000085210818000018a03103000003050c206000000010a21000001040488200000218409030000000041103000000b10a40c00000c901881800000002088400000520c120600000a6a1240c00000c53108180000212071030000000012103000006498240c000000002840c00002180310300000414c5206000006a02440c000000043040c00002286490300000001091080000062a1840c000014831481800000000308400000000c1108000006281c40c000000003840c00000a807103000000080a206
  | 16 => 0x18a20600000002044040000298809030000000108103000008400441000000000084200000202031030000043402206000000000420600000c9430818000012a62103000000280e206000008a81c40c0000000210420000022a62903000002540e20600000001022100000006038818000028a6490300000424062060000000010210000000041040c000018a641030000031481206000006281440c00000c40488180000000828818000021412206000000002021000000c9028818000019264103000004040e206
  | 17 => 0x6a81440c0000115214818000000084084000001540a206000006480440c00000002004200000212421030000035485206000006081440c000000031040c0000082201018000025006206000004081440c0000141424818000020a07103000004040a206000004201c40c0000002018818000022a2090300000304c0203000008498a40c00000001404200000182201018000042402206000000301440c000000024442000002120510300000404c9206000000021220600000c5210818000029080903000002140a206
  | 18 => 0x8a99240c000004003880c0000218209030000053109206000000020220600000c800881800001a8011018000020412208000000001c20c00000c8018818000000004083000004100a208000002a014410000010c21081800001a8429030000030402203000006a01440c00000c8038818000018a091030000030412206000006490840c00000c9048818000000064081800000010d103000002081c40c0000115304818000010809104000000540e206000008601440c000010501881800002286090300000324c5206
  | 19 => 0x6081c40c000008402882000001080910300000058c82060000086080406000014131481800000a80510300000000c9103000008a0144100000115204818000020a051030000000002101000004280c40c000000020440c000020a64903000002100a20600000000902100000000410420000002a03101800000590d206000006001c4060000114314818000021a629030000005901206000008619040c00000850388180000102031040000035006206000000010a206000004100880c000010209103000002500e206
  | 20 => 0x4081c40c000010100880c0000082091030000000012106000006000c4060000085008818000021a011018000010006203000000b20a40c000010c31081800000aa07103000000000a106000006a88240c00000c1420820000022a05103000002040a208000008a90840c000010d03880c00000a8071018000000041101000006080c40c0000149314818000000080884000003240e206000008618040600000c8028818000002c40903000001040a206000006201c40c00000d52048180000218429030000000090108
  | 21 => 0xa00c406000010d038818000002a07101800000000610600000600244060000141324818000018a011030000031485206000008680c406000011532081800000aa051040000052105206000002002440600000c9204818000029a8290300000514c8206000004a00c410000011501880c0000282641030000035484206000000000420c00000c4028818000010203103000002140220800000a4a0240c0000109320818000021240903000005150920600000000a2210000014843481800001a8409030000032012206
  | 22 => 0x6490a40c0000145304818000021262103000004248520600000a2a1a40c00000c401880c00000820910400000430c4203000008098a40c00000c1214820000018801101800004140220600000840144100000144324818000022a621030000035006203000006201c4060000095104818000018a6090300000434c9206000000010820600000c91048180000212649030000042441206000004a82441000000c821081800001aa0310180000058c1206000008400c410000005400880c000021a031030000042012208
  | 23 => 0x21220c000000031441800000004088300000000c1106000000020a20c00000004304180000000648830000000101106000000018820c0000000214418000000064083000000010d106000000008220c000008502882000002126090300000000c0101000000a824410000014c4148180000288849030000000041100000004280c41000000c404880c0000000248840000052505206000000020020c000008504882000002928690300000000c010600000a498240c000005503880c00000820510400000324c4206
  | 24 => 0x30040c0000000200818000000084106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1c060440402c0f0400703c0c0380d030090080202c0a0240801c060140400c0200400
  | 6, 0 => 0xac2a0a4150a00609c2603c2509023088210801f0281e074070700a06c1a0641805c160541404c12
  | 6, 1 => 0x11845110430c8421041a1003f0f83d0f03b0e83903c380dc020d8350d0330c8310c01c0bc2e0b42c
  | 6, 2 => 0x168591601505c1515c561545414c521440f140500084f138431344c12c0b0080f128490a04811c1a
  | 6, 3 => 0x1b8431b4021b0241ac6a1a40f1a00f19c661946418c6106c620ac520b0611805f1780f174021705b
  | 6, 4 => 0x20c820181b204801fc7e1f44b1f0740080f1ec7a154790fc7812c771d8751d0730707203c711c06f
  | 6, 5 => 0x81724c922449003c2c23c8e23474230171b88b1b4632288901c272200221c8605c2c2142305c84
  | 6, 6 => 0x1c8a403ca3288a11aca027c9e068702749c26c9a02c2c2646805c17260972589511c9216c7a2501b
  | 6, 7 => 0x238b003caf01837054610b0150e4ae2b82c2b4172b0020b0272ac792a8a92a0a71d85c10ca629449
  | 6, 8 => 0x2fc8e048be0c839074471082b2f4bc2ecba2e4b82dc650842c2c8b62d4b42ccb21948718c7f2c402
  | 6, 9 => 0x68070e4170980f0b02b320c71d4c62f0c5310ad03c0f30cb53086102c7f0b0c1018820b038258c0
  | 6, 10 => 0x18b7360d7358d503c682f8d4184d31d41b3489909c47168d1340cf3384720ccd330cb1a0ca1b8c9
  | 6, 11 => 0x38c3221c40388e10680705c1705c1e0f8e037c4b1541510091120de3741c370db028da0a031068d9
  | 6, 12 => 0x3cc423c8f13c026318153bc5c3b8ed01c0f3b0eb21c0f3a8993a41d2b41b3a02739ce6394e42b40a
  | 6, 13 => 0x3e42503ce63e0610c46139cf711c990e4280a00f3d8f509cd00700a1409136c523d02c2f0222781b
  | 6, 14 => 0xfc4703ce712ceb2b101400ff0a0e0008172b4ad3f82c27455094fd3f0313ec561a0fa04cd805c17
  | 6, 15 => 0x3c6e06816185070f834354ed1fd060e4021d1050b00a4107505c0f05cb10f89a0084205d0305502
  | 6, 16 => 0x1741d068bd2f90c1f0564206a43017098ae0c83942c07429093084036c6339c2317c8d1d1081a415
  | 6, 17 => 0x5c8d2886e2f1172644845915451132b8394489f44440008b53f067440fb0b0fc43c7503d0e1850d
  | 6, 18 => 0x19075488a4055212b51f11c174752047d1e29d1d0fd1c154ae0491b2391a2f5194607c1202c3d064
  | 6, 19 => 0x3908a498870fd0429926210101b81c4946d4900f0b00a070b827c061bc42228b50b1230741b08443
  | 6, 20 => 0x1552d468421bd2c4ac390b06306c062e00f2041a4a9292a9281b8be3b88a1008a0cc1705c8b49c43
  | 6, 21 => 0x264360fc7535099331354d5342ac021e4fa120750e47c4cd32028654c530141302f92f4b52e284a0
  | 6, 22 => 0x4fd3e4f53c0cc282d4874ec324e9390e4f4068892c8a207860354150542801d381c01649d3707536
  | 6, 23 => 0x5204400947078de5185251544074c150d420e41a42075504744a0174cc02269400d86305d3e09432
  | 6, 24 => 0x551535495105c1b0741709c02044390714e39d5053d4e53428530930286552d4a42c0205c174c149
  | 6, 25 => 0x5c2c5740f1f15c56c65568ad47959561575580f2b41a12c8a01c0f05c605540f184601849904916
  | 6, 26 => 0x3c4ad59d4359965279642dc1d0c9632f48a2d1625840f06d401400f099404740f03d6057d5e39c1a
  | 6, 27 => 0x5c00f5bd6e53d4d10d6d05d4f1a16c5ac0f2656a1841a2441b048172f8174108a268e406d6908d68
  | 6, 28 => 0x8d7c1c05c5ed7a03c2c275791840a195785dd535d9752d43901c47211745cd7205c1c5c45239c36
  | 6, 29 => 0x1017061c6106c640542c2c5861c985089842f82660cd51b582104a705d55605805fc1a2b17e32d7d
  | 6, 30 => 0x5bca7008283018802c810686e1b48133d551ac8a02cad05ca21540205c2c2081a05d6703c1741ca4
  | 6, 31 => 0x1815008366446e03d7d06c020289a6402c05d8f6385463440228f4084156318b6282c47d8903d1f
  | 6, 32 => 0x36d990fc1706987265986199761c1c2b4b56585f239956506964c4106817068366486e2ac4705c0f
  | 6, 33 => 0x3ac1c40c273059f01c3239158264876799d0d817671274944766d9b084d20e4b70e440028060e59a
  | 6, 34 => 0x5da76980f1bda5690291bc6b65d65099a36880205d2703c733b9a11d4185008e158a23d017109a0
  | 6, 35 => 0x6b0170aca23cd7336c8c0540f4bd2d228fa008a6009ab0004b265aa0fda94cda812c3922802018be
  | 6, 36 => 0xf0f86d1b30289a05d9f2286312c170741c674b50081a6c8c66c47e36074154066c08a66daf6b9ad
  | 6, 37 => 0x2441b6a0b95548e2a5a405d0d0089e6e94205db92890805db8544301d0136ddb61ac9d1088a061b5
  | 6, 38 => 0x4588d59c170b04918442055c06fc2805dbe1f89a01dbd624026f1ab05cbe05c3c0a8be6ec0f6a01c
  | 6, 39 => 0xd81737875719c51848e7110656442268810b00a2a01711c580b1b205c6801da170cbf03dc270402
  | 6, 40 => 0xb1cc72c021586d0b02c0a01757d8f3040b5a867728a4724c97200727c6e02c0f008151741571ceb
  | 6, 41 => 0x2e0420fc657497005468154c605c2a0b0e702843745d02f00f73cc62e47e7380f58d0d7344801861
  | 6, 42 => 0x3046f765d83adc475dd61b82c1b9d51b48903c8f05d7305c0f38c02750160b0a449dd320d6d09c81
  | 6, 43 => 0x239dd05ddc0e4433dc15054280680a76dda3548172d8522844029ca1598e01c3b05c610289914868
  | 6, 44 => 0x8910d8e12ddf3e0e50dc87168893cc397785715cc12d40622861
  | 7, 0 => 0x19ed229ec03c8a1bdeb789ea7a4d97a1e7799e5228d37900b0685603de37883110c1a7840a78031
  | 7, 1 => 0x235f9155e07e1f77d9e605df57d0de7ccd31d5f2019f034df1794311e8be7900b7a9f0159e87bdee
  | 7, 2 => 0x21dff229fe7888d7f41a794327f07a2a9f203deb7ede47e8310a40f7946e070297400f149e00704b
  | 7, 3 => 0x7f81c81c1b08c8a15a068160105e0401e037d41515a0208cae02a010680b02c1c02c6f7a20005c21
  | 7, 4 => 0xe5af8561484c8a22a12366118042c0561083e0e05c1a8360c82cd303caa7c20a02a091a0751a208
  | 7, 5 => 0x79dea01d031e87a2341c8721b86a147a1f88649103c0f8600285e161a1e47945203dfb1e81c6bc1a
  | 7, 6 => 0x229f8140aa02c1a8841a7c1ec05e2087c42158d92aa1e228618740678ccd7821a0288d7a80202903
  | 7, 7 => 0x7898e8a80f0a4b88a62889c1c2a9e27940b31a131e80b1a1ba8688a89815894078908a88e222f80b
  | 7, 8 => 0x86a307c0568b81c78a2f12e2e22a138b4d378a2c071e52a9e083a27191e88161e34e2b170647ac1c
  | 7, 9 => 0x8d40a191e9009f20b1e234c0b2887a05df21ac8a08e347a8158cc178c9e48c46e185a57a9fd0a48a
  | 7, 10 => 0x8e85602e1f10a39860748b1eb7b5e87900286a020c4170a1e403c02228158e02383a3418e3763a36
  | 7, 11 => 0x700b03c1c068161d0aa8501a8408a8f40f34c157d24083e3f8fa3d7f80f85e3c8ec1583e187f868
  | 7, 12 => 0x9164406a137e1e58ec8a235ba0698e90e420186884daf05c8a228178781534e4108c0f7ec0f791e4
  | 7, 13 => 0x9287a02c02791e234e2f06a498c4178081a921e71940a02e4702cb87881a8d8f48ec312e2468147e
  | 7, 14 => 0x29e60080b7aa1f7903f9465078a0189c0b93c172a8389382c81c7a6e9ee2aa4d7dc0a9324b22817
  | 7, 15 => 0x87e4234cf08506e7b9e42640b0e40a1a07585e53792251e848071e5949f00c5e87aa2e7b41c0a40f
  | 7, 16 => 0x2a2195a552287a1d1278b1e38683102c179500a741f810df0029d01ac1a056123641c029e079110
  | 7, 17 => 0x83c1b90c8a8f42109de47a80f0181703c0b03e587b87a03c8a95c4a78a04789e185e301922f02920
  | 7, 18 => 0xc46d03c31970258bde22e1211e80f8065b0680a8f48a788a296a3189daf0680f964d3070317c1e5
  | 7, 19 => 0x8161f02a630548796e6205c319842484e529825f7f81a23417979e31b88a801fd974642286e1a1ea
  | 7, 20 => 0x3c1c9a1e099c0f9981522a5b39c8a8da4c0701786a657800b1ac0f780177c017990178504385c02
  | 7, 21 => 0x5406839e5851f283c1706a139aa698b80a8f81a9080b69c0f0c4177921c8d80a81dea8da0e03c0f
  | 7, 22 => 0x9ba6d7ec1a029e58301a0547a2b4aa1d00a22a2e7f66c056197aa439ac8a228152280f790172041a
  | 7, 23 => 0x74031742524b81c87e2a7fa3591273929fb22a4f9ca7103e707ee1479d111f87a06a4089e6f1d61c
  | 7, 24 => 0x7840a7c80f9227678a7986a4d0c64d2a8317c02378a78796778f1333193279e7603c17070029d674
  | 7, 25 => 0x79e3596e270a40b1c0020280a9e44310c170682184df66ea7a02c17949ea072137a9eb03e743488a
  | 7, 26 => 0x1e9e205e8021dfe9fc322a815879399fa7d8e1e090c0b82a7c8f875054232280722a2e069f12e27b
  | 7, 27 => 0x70177d01c068b802c028a2700c48a0284303e7598e178a0d322a857b6848b00aa0e8202a817960e
  | 7, 28 => 0x7c81702de402e6ea19e78a81c03dfb7b4077d6790701c96c1705e0e028075181c0e07403c1c03c1a
  | 7, 29 => 0x90caa7ae6f02a1f02c0b3641a10c0b03c0fa28e79e5e606a8922a881a22a8300a6bc0f7a26e22a87
  | 7, 30 => 0x2e1302cbe029ba158d508c8d40c077a01c799e50a40f925d0504248d80f7fa3602e8b1480a81417
  | 7, 31 => 0x80f84e9005df69a87a0c5e2a3e449c1500688aa386f0688aa364d7a86f0684281e1105e8c03c23
  | 7, 32 => 0xa51ee7907a2a81c7ede52b6100561794293069f27b8751d47403c1705c0ba4a9179029100508065f
  | 7, 33 => 0x7b4170c67d7f01a12de5365f002e14788aa095afa54028386f1e9e49701c1e86f7c21307275265e4
  | 7, 34 => 0x868313181a98c480543101c1785c430081c790652a815a65e47829881c0f01e302a839a5caa1ea96
  | 7, 35 => 0x3c0f83a4f03df02a9e485a0e02e1f07162a69ea06c8a9920f03e9a89cd91ea208f48a3d02c87c1c
  | 7, 36 => 0xc46d02de2069ee0089922a9ca6de609c0f39e12a5c0b804022de2774238792138f4d30fc0f829ea
  | 7, 37 => 0x2288a01c31068992361ca75e5069f07e20101c9106e01070310540b0b02402a133ac237a9e46ea6e
  | 7, 38 => 0xa808a9aa3ca7caa851af0286b838171b88a5c2011b48a8da9e22a4883e2b8708a3044302e7d79456
  | 7, 39 => 0xa900a34e1f7b6147948105c0a84e1aa8e1302aa202e0e6ea4f7c2362a9f0a540b1eaa140e4e18de4
  | 7, 40 => 0xa96250721a9c8d30b22e9d1d005de905c7a03c5c03c0b1583185c567ede707289804171be437a80f
  | 7, 41 => 0x8dc15789e29e24d1f8390086e33e34a9c810566f0c46405443a5dba22aa60720e9c0068fe3406a13
  | 7, 42 => 0x3ded7ca1c02aae228560280f02c0a1a27d60ead055e795aac8a2ab03c0b03c8aaa81caa6a896e27
  | 7, 43 => 0xac5e49b9baac01a8f41a8b2af1400a0fc8a06a1203e272aa838e8152281ca3cf384d56069ba02c8a
  | 7, 44 => 0x84c170b0481080b7a80a28855228297b4f48040b03e7d7c2b202a02805fe799f022a790541c02deb
  | 7, 45 => 0x840b8520300a638681a069e234c1a22ab52282302eb4ace4d0b0387e01d054b82aa3505c2502de5
  | 7, 46 => 0xae40b0540f03eb8806b7a44aa8ee8902e5b6bc439040a99c1c812ab7e6435a006862b60080f1bdd0
  | 7, 47 => 0x79c0f96e91236bb05de401de29f03f03c8a069e8ae80b7adaf05c0a7e03202c020681702c0f1ea01
  | 7, 48 => 0xa4c170544000a60742bc1e80f02c0289e3e7c8751b84a8d8318da1785234091ed1bde58508d34c8a
  | 7, 49 => 0x280a789962285286829a5a6a03c1a0550305e36009e2ad2607a8172288a0181a0680b03e600680f
  | 7, 50 => 0x1921a1948103c240708a89e1e02e1483a272a9e26641222aac2640785ebd070632a80a069f00729a
  | 7, 51 => 0x2e43b00aa34c3112c17921e2afe1a1e80faf9e48520e228d3054d3158c60b015788aa854028b864
  | 7, 52 => 0x281c0c4d9789033480a0181703c1578068818179aa1402c316bc179300621c7a071e203de487848
  | 7, 53 => 0x84a4378a6e8f5fb101e6054310b1eaa1a0505de78ce1234e8c06c74009f08fcc602c4b0688a78a1a
  | 7, 54 => 0x1c0206dba109fb85eb4330be01a14b0c170688a02e1a3481584e1784e89928026eac2b040f849f1
  | 7, 55 => 0x792178ec0679c8a1587403c0b02c028048a90c0a0a6271b417b16c485c438148a0c62779406a2a0e
  | 7, 56 => 0xa2091b1c1aafa0c85df2b1ab9028020720f34cd33d00f0b2681e9e50c468868437c02985e4702caa
  | 7, 57 => 0x1a1e2b207c0080f7a9e5229e37ac290561179e0a03e279924faaaa02a80f64c0b8da61a90d903ded
  | 7, 58 => 0x8487405daf7a81a87eac90e130281c069ba0c45205e88741f0235e2018e76bc3e84a28071e6229fe
  | 7, 59 => 0x91c0f0080a03c0f10e761e9f6172c1789ea34e130280b7880ba00151e8b5069e508c1c2a88a05417
  | 7, 60 => 0x2280bb2c7a84c0a90c1788eca0727f03c8a0a40b6bc0a806137a88a072c92b5e20e6ab0680b0540b
  | 7, 61 => 0x5e36069e502e1478a957887a2284a1d407b30d99b8290188a1e80b195ed82de5289f6140d98ba17
  | 7, 62 => 0x229f21081c071e01e8740c41b1d6148282397649780257cc310c6171d0150c8a97c01a85c0f0c5ea
  | 7, 63 => 0x729f8b00203ecf1e1e2a800f03ece985d0a2c12788aeae40f858317aab902832b3417076170081c
  | 7, 64 => 0x70b510cb82280fa147a844cc89e12b444202e1705c067a08d9240b01ed003c0f1a24e028067880a
  | 7, 65 => 0x851ea8d064b4caa7a9e56bc7a03ed2365ff84c178d43103c1a97c1503de58383f14a0105c9939e16
  | 7, 66 => 0x85c0f02c7a1bc0a9126403e48974aa1a2d40da147c01c03c0f08df0a8c8a1e9e484c3105e608d903
  | 7, 67 => 0x9540f79de203c0b3669505eab818171e8317f282029e42aa0e958d9a021e05ea91b815b55ea7940f
  | 7, 68 => 0x1704b140028e01c780d500a43895ea1e8d322a0e1a08a05ed687c2c788aa84c177a41718c022aa13
  | 7, 69 => 0x5e3d0a644788400fc027c9d07988a0e21a815e900856834022aa48ab01a89c8a7940b03c4839e27
  | 7, 70 => 0x7944379dea84caa7e6178041715ad805c0a7a9d0a106803e3db2df88d80f0c6d779ed42f80a02c39
  | 7, 71 => 0x228747c1ed8400a03c15b100b791e60560221e3f34dff9680a0f815aac0b2b42c85e897c0d399de5
  | 7, 72 => 0x1b47a9c8263d06390c1a228028f61387c0f8684383e360a456b65d07fa0e84df86ea6e03e3d05416
  | 7, 73 => 0xae456070916e8150b1f1009e29e00b03c02070bd81de50702990c0a2a81a7d4027ee021b9af0c5e0
  | 7, 74 => 0x70680081a7b4021ac0b79e6c1d1e205de23640f05deaa100f8140fa747a2280f1920505c7a1e9ed
  | 7, 75 => 0x7c0751840605c7a2281a2f80f03c8a7901cb50152040f05dee86ad40080a05e37122b607205789af
  | 7, 76 => 0x742632a84388429795e534c7aae5e6101ba03c6e2ba1c7b60c02a4a01c8a1e8561bc1c0701c2361a
  | 7, 77 => 0x723a88c0f7a80f03c9a05c1a02a1734de479a9a05e5b1ea76070751940b79017945f0a266005c8a
  | 7, 78 => 0x355d0789e2b39a58b81c008d901a860280b1e9f07b5e234e338041b03c0b7a015b68681ea1ab2682
  | 7, 79 => 0x228aa03de40c84002de034e17185e61a04805c171921406a48229f000a27195af0081502e0e08821
  | 7, 80 => 0x5e277aa4a7e0aa0721f8688d01adba0de278636998828780203c0b23402068642a80a7ca9d05e1c
  | 7, 81 => 0x229e67920e89e552e00f05c680287a2340234e137b87a93dfe7880200845b181a7ac173648134c68
  | 7, 82 => 0x5c061b63f02c1c05c1a1a0528f4f4056418a205b741783e1392adc08caa6e8aa848d30b2740081a
  | 7, 83 => 0x284203c1c185d0055f01948a8b9e22641a7c01c8f01784a73a08420688a0722e7a8563560f9206e
  | 7, 84 => 0x2464c2281503c0f2a81a06a1f0c6917c1e67ca2e0d9ea7980f2b5f0a25e2072aba74aa7ba6c9d23a
  | 7, 85 => 0x1faad10dba90c311d0707ac4810c7a8ec15a3ee0b7decb78170287a056ab8423d1a40b05cd3185ea
  | 7, 86 => 0xb99e434ae539c0a0544bb91e621c0f84ee3b8a1a05644796a20280a7a9d07fae102eb07c22784c0a
  | 7, 87 => 0x7bae934e6403e8079c0f8764336443894b82a88a06a96ba2817a80ab2cb802ee77d41aa548d1e9f1
  | 7, 88 => 0x5c4203cad7b40b794c61d2a0029f08f6613240606e0f97eea7c2648169101c0f03c3e0705c05e0b
  | 7, 89 => 0xc5e005c0f0288e0c48a831a50a62abac480288d1ba321e9af1b41a2348a02a9179de40e45201c0b
  | 7, 90 => 0x2280f0c80f7aa8812a5c158430680b7421cbb5f51e81c0c5f897e14246bebb1d0848061ac150f9e6
  | 7, 91 => 0x8b80b054811d40f05c8d3662e03df87c1a703dcd03c0a86ad17ba2c2a899055af869e3029e899002
  | 7, 92 => 0x8b8869e51b8ad2b8aa0948a1e85cb061c29a3d1848a2340f8d40a1eaee794a2889af1e875804d5
  | 7, 93 => 0x10c1a05c8a7900203e440c5f11d402a84070a40f2f80f070177f47505e609b8287da2d78a1419213
  | 7, 94 => 0x7941702e6884e1f7820e93e5a2aaaa03c8a880152a86402de0009e48ea930728905c2c9980f03c7a
  | 7, 95 => 0x789e26bceb2280b268b702a7a8140f05c21100b879a0e228170c40202a1f7888a7921702cb59682c
  | 7, 96 => 0x9cc07910d902c0b0ca9fa21e5b9c159b8be35442800437981c0e2340c61789cd20c41a02df2bbde0
  | 7, 97 => 0x2e170088a40de48da3c100172281c9bc682a8177c88a072469fcaa79c8a868318040f8da162e01a
  | 7, 98 => 0xbc1e684619054d30722221e0f0085c85c1c7f8aa7c0027a831795e67adba69c941e8f481a0410c0f
  | 7, 99 => 0x2283105c0a1e8aa7d4e703c237a85690caa05de503c0b1485606aa981407aea130faf1084027d402
  | 7, 100 => 0x9189475791e2072f2a04327f8f41d40b8141cbba88828020a42ca2c3f03c0a1b874
  | 8, 0 => 0x83e5b070aabede2be41a0681abe88abe6f8bde9cbda5b95ef4072f5bcde5056f422af3af2890700b
  | 8, 1 => 0x6af40700b072f7bda177941c85effbcef5bf88aaf2fd8141a2281ca529406af9af257bf25702c0f
  | 8, 2 => 0x2caaaf01a3648abd2abbd00b7c01a0287abcefa071eabcef922b009225703de406abc2aa57af08a
  | 8, 3 => 0x7ee0fc09f836612072170280b1eafa056ffc040f22a94be6fa0708abe6f5068d3bf694869ea87c0a
  | 8, 4 => 0xa5257a526e7eeff2281a7925734efb1e88abfc0b10af3a501a03c7ac041c06a9c02c17bdc1c8f657
  | 8, 5 => 0xbf01abd2ffa501c0080f95c1a0701cbcc1abd01c072bc02ef602e5b22817a701aaf2f7bd817056fc
  | 8, 6 => 0x2c1caf2f7be2f6bfeffa52fa96c1506af978af7072f607205796368f41a83c1a22af502e1702efd
  | 8, 7 => 0x7d41abe01a0c6febe81cbe6ab069e503e9402e9c05c1a02c8a02c157c2f40721702e9cbcc0b0c69c
  | 8, 8 => 0xaf2f7072f6a501abdef602c31a51e80688ac08427e00bc00be22afc1a0be0681c95ef3bde6ebd81a
  | 8, 9 => 0xabcbd63dbf657a501c069e20c694bf30095e57af1e49201722af506a8906afd06af90681cbf80f
  | 8, 10 => 0x8f41c83e48bf01c02c0abee362281a072f4069f5364152a9e403c0bbcc7a85eff796bc0688a0680a
  | 8, 11 => 0xbec1a34e1a7e00bbf81a8d8aa06a578165700afabfde2af1eabe21f7a301a701caf2fabf0d9be657
  | 8, 12 => 0xbd6fcbf236bf41a06af8c001a06af6be212af1e878afc07257a72f7bdaf895efe22affaae9405e17
  | 8, 13 => 0xc02f8072f302de2072feaf00baac8a34c1c00a5ba52fe06aabbdef6aae941e80f2a80b02f0295e94
  | 8, 14 => 0x2eabbfc1a071e27941ca52ffbe00bbe81cbe21702ef97c01a0708a02f0006af79b9fbbd03185ef4
  | 8, 15 => 0x5689bf5e8af01cbf80fa7300bfa17aadeaaae1fa508aa51e53641c02c7a95efb7d64802efe8141c
  | 8, 16 => 0x7e2fd7eef602c1c22afbbdef602c1aa500b03c1a22afcbee1f06a57c0300bce4805701be41abd5f0
  | 8, 17 => 0xbec1c2280b02c1c02caa22afc7941c1e81502af802c8a366bc070aa02c31a52bc0701aaf2f5c0a6e
  | 8, 18 => 0xa52ff05e171a03102a36beefe0681a072fbaf017bf01ca247abfef8be7007925b072f80088a84af7
  | 8, 19 => 0x229f0a52f3c063d83de20c6fb02f00af08a95c8a072f8bf81ac007a8141ca729caf2fe7d6bcaae57
  | 8, 20 => 0xa26f386afba72fc2ab0006817af01abeefa02ef9228be95c1cbfaf7bdaab07205bd6f4aaefd95e94
  | 8, 21 => 0x7e01505415069e2072f5072abbeafd84af90701a05468bd6fd87c0b9b9fbbd2fd02c0bc09f8068d3
  | 8, 22 => 0xbec1c95c31072f5922fd06b000681a0701a0540baf2f80700f05e9485de20701a95c1a056fb02b02
  | 8, 23 => 0x6abc3641534de586a9402af5bfafd072f51e8aa02efdaac1abf8157aa9487e5707236c001a0681a
  | 8, 24 => 0x2efa78af995c1a03c8a07257795e806af4bf294bcf0184aff0c41cc001a02c0b072bc7d5e2bd01c
  | 8, 25 => 0x3c8abfc1506abc0547a02c0b06815a700b
  | 9, 0 => 0x7015054150541a05415054150701a054150541a0701a0541a07015
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 7 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 10 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 11 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 12 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 13 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 14 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 607 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 607 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_976 : ∀ i, 976 ≤ i → i < 985 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 985 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))))))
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
private theorem z8_288 : ∀ i, 288 ≤ i → i < 299 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 288 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 299 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18445253082268873715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128987__k11_aux

theorem PEqualNP.Outside.V_meta_128987__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445253082268873715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445253082268873715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128987__k11_aux.upper, PEqualNP.Outside.V_meta_128987__k11_aux.lower⟩
