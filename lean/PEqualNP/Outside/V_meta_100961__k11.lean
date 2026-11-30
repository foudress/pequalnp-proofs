import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100961__k11_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfc00f000f0000000fc00f000f0000000fc00f000f0000000fc00f000f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffff0000cc00000000000000ffffffffffff0000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffff8080ffff8080f0000000f0000000ffff8080ffff8080f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffff0000fc00f000f0000000ffffffffffff0000fc00f000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffff80808080f000f00000000000ffffffff80808080f000f00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffff8080fc00f000f0000000ffffffffffff8080fc00f000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (14, 30), (14, 46), (20, 28), (22, 30), (24, 28), (26, 30), (26, 58), (36, 44), (38, 46), (40, 44), (42, 46), (42, 58), (50, 58), (52, 60), (54, 62), (56, 58), (56, 60)]
def r1sG : List Nat := [12, 12, 14, 14, 20, 22, 24, 26, 26, 36, 38, 40, 42, 42, 50, 52, 54, 56, 56]
def r2sG : List Nat := [28, 44, 30, 46, 28, 30, 28, 30, 58, 44, 46, 44, 46, 58, 58, 60, 62, 58, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [28648140319772, 46240057924652]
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
  | 0, 0 => 0x7fe00f83e18e73cc31f975ac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff0afc3ebffffecf7fb75ac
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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

namespace S_122
def pairsG : List (Nat × Nat) := [(16, 80), (18, 82), (24, 88), (26, 58), (26, 90), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 80), (64, 96), (66, 82), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106)]
def r1sG : List Nat := [16, 18, 24, 26, 26, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 64, 66, 66, 72, 72, 74, 74]
def r2sG : List Nat := [80, 82, 88, 58, 90, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 80, 96, 82, 98, 88, 104, 90, 106]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81476238073936, 81544689111136]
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
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_95
def pairsG : List (Nat × Nat) := [(7, 71), (12, 28), (13, 29), (14, 30), (15, 31), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (64, 80), (65, 81), (66, 82), (67, 71), (67, 83), (68, 84), (69, 71), (69, 85), (70, 71), (70, 86), (72, 88), (73, 89), (74, 90), (75, 79), (75, 91), (76, 92), (77, 79), (77, 93), (78, 79), (78, 94)]
def r1sG : List Nat := [7, 12, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 72, 73, 74, 75, 75, 76, 77, 77, 78, 78]
def r2sG : List Nat := [71, 28, 29, 30, 31, 79, 80, 81, 82, 83, 28, 84, 29, 85, 30, 86, 31, 87, 28, 88, 29, 89, 30, 90, 31, 91, 80, 81, 82, 71, 83, 84, 71, 85, 71, 86, 88, 89, 90, 79, 91, 92, 79, 93, 79, 94]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [82562412649552, 29752501424156, 82528251433031]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc9b9266a
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0888888880000000088888888ffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31cc73c3c339368daccccad400003ffffc0ffc00ff000fbe0f8003fc3f06018c0c08c7ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35cd73c3c339769daccccad6b7adfffffdeffc00ff550fbe8fa157fc3f56158c0c08c7ffffeaaabe1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 24, 28)] (by decide +kernel) (by decide +kernel) low_122

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(7, 71), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 80), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (70, 71), (70, 86), (70, 102), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110)]
def r1sG : List Nat := [7, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 72, 72, 73, 73, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 78, 78, 78]
def r2sG : List Nat := [71, 28, 44, 29, 45, 30, 46, 31, 47, 79, 80, 81, 82, 83, 28, 84, 29, 85, 30, 86, 31, 87, 28, 88, 29, 89, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 44, 100, 45, 101, 46, 102, 47, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 80, 96, 81, 97, 82, 98, 71, 83, 99, 84, 100, 71, 85, 101, 71, 86, 102, 88, 104, 89, 105, 90, 106, 79, 91, 107, 92, 108, 79, 93, 109, 79, 94, 110]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82580061446224, 62737044085804, 84899561885767, 24524519578960, 84985477995591, 82700319612999, 14539189530140, 47395218660410, 47344687999020, 84890283362144, 83803658198352, 28923035069724, 82708642025568, 46514752138592, 84779622420508, 73903961021511, 47396228714554, 82708910465104, 84894577280848, 82528251433031, 60710290739280, 84907462182736, 83804127112476, 84847335255136, 23420712984144, 82695740346464]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 13
  | 6 => 351
  | 7 => 1253
  | 8 => 742
  | 9 => 50
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc51dd51fa0207fd491cef8f48e4331437afc79286882a7d540cdd5fa3df116b624946d1121a5da691bb61dd90f50b1a00783b261
  | 6, 0 => 0x199d22291973f4e718fe09c618cb63ae18a4f2b01899f4d2188d9ff318792c7c185fb09f17f6bf5a17d7e818178d71b8177abfd515eb2fb415b7a10e1596114a14ffec7a14d22e84143be2c91430cdc813fd840713d38f3b13b59c1512f8242c11d7c64d11cc910d11bfa18010add75910a379d91081457e105136df101026180fca9b900fbb9c320fa8b2f00f937abf0f865a3d0f8157ff0f126c620dc085b70db9a5e10d9e17d10d3930c50d1ef11c0c8712ea0c3c65bc0c28f2e30c14b7660b6ff06f0b6fcb420a455a0e08d0c58a079d6c240698b26206639c3506061b6505e6393d051611c104f4ad30042536ec03eb20ac02c804d9025c5a980159bde8
  | 6, 1 => 0x4525d655438b0cb643792963434c1daa41ff1ca341463b4940b9d19e3e2444953d08c6953cf8df193adf37463ad6a2213aacb4163948ccd7385d3e193846918c379b993737843ee8378053da373e35c3373dc0c4372444e73701c37136b561d6368fd34c362c13cc34f2d1b234e3dcaf34819b0633e6088d31c857b6319ed99730d6b87e30ca69863076662f2ed93d622e45ec472da90bdd2d92a3ce2d405aef2be14bdc2a3484b72a231946292b24b828eef70c27853c9a275ead37269131aa268d8667262a7433252c62dd23ce812123c6f6a122b6b02f2281a7012266ce1e21e9184021b2f0d120ca383220768d38200866b01e344ad11e09e8df1db284aa
  | 6, 2 => 0x64706d4763ec987c630250e162be3d85622ff57561c26f6f6123558460972b8f6035d844601dfd165f4d35705f1cf7b05f0cfc2a5e8ce9ad5e0f80d65e0cd01e5d88dc4e5d5d4f485d0bcef95baa33105b6682215a84da6e5a75ad375a56ee935a553e3459cf9bcf591270ca58f7e10d57c9586b57bcfeb45788a95d57859260574614eb5721f430571d5d4c5681c5d35579cc3c54ebdcaf54147d7a54066a2553e4e1ca52ea86175191480d5135427b50ba42844fd564e74ef395974e62d4584e119b9e4dd6712c4c3fea364c3112cf4c1e56634bf1aee64b9ba3ea4b82280d4b2faac74ab86ccc4aafe9264a219f00483f270245b7fdf545757cdc45425920
  | 6, 3 => 0x8f881c218f417b398eb548b88cf2e96d8cdb9e198b740e4d8b063fe68a452c3189ccfdcc8966404f86b108058595328a8573d6478378537782faf1d080ae2e8b7ec592867df9aa277d12215b7d00d4167c7e62af7c6b488c7b5f82a17b2d85857b26f3a778ec004178c8d2e6789afcba7880efc6786ef1a877495ff276c3445a768c974d766e88ec762a9ca075ae733375a4644c756753ca719e039b70551e07701c89ad700816366ee381486e450de56dfad40d6df612796d4ec5e76d07de986cc874e96bb7b2c26b785e0e6ab6432e6aaba6826a8bc5a769a7b6d1694e8b3a688f37eb67575c0b674c864167325fff65f606df653db4786528927565029d7f
  | 6, 4 => 0xcd491dc2ccfe0460cbfb0e66cbdd043fca889f4dc8698170c6782cb2c65b12bdc2e87bdfc1ba8556c0ff3682c001035dbfce9f72bc26b25bba683543b96108cfb807b833b6abe16ab57adba9b5768b85b4ec3902b4dead53b3056855b2dabd56b213c428b1c02771b19bac48b05ec419afa18480aee4fa2badf4fb33ac9832e5ac0054b3aba36734ab2e4898aadf5d83a82daafda7eeed23a6b3a0d2a6a272ada60bf3dba54fc23ea16ed9d9a0a5a9f9a0a5a08b9f1912399ef6f8729dc423759c3db37b9b69fad99ad337879a10d6989928b301977e74529745840e963ab99995dbedb894d354bf948c9cda92e8a074925b8a3892448f87922952098fedb6f0
  | 6, 5 => 0xfe89edd1fcc73906f7ef1309f6c3ef18f3f694c6f3f33e53f3dc98bbf2c62e8ff2622141ef0d5e0cedf16a53ec173cdfe4ff81bee42792d0e1a06740e15be786e0ed13e1dfee9539dec3d910dbef28cdd829c5ced723a554d6eb52b2d6686236d666dcafd5f3be8ed3043c17d2cc6ac5d12d4ba0cff09ee3cebdc6aa
  | 7, 0 => 0x8b20ca8089a90f10897378e0891d3ec085d631f0854c5ae0846faa108439c0e080ed280075b23c2072f7f9a06eb86ba06c00467069ee059067fba650679547206702c4b065dcafe064302cb061b55f705f4b6be05def4ab05adbcb6057cac94054c2f7505362ebb0508f76c04c8ed3704c274a204b838b304a619a8047e33be046c6643045ad5920453a7160439375003e9481203daa9df03c5c9eb03b4ae7b039d8bc803688d6502f6ee5302dd727602d6b59702bc342702af43b602a5da070285c8da0268c7ad02225ac90218019b0217f6ea01d9bbc601c0a2e701844485016b7ff10159bde80104198300e3454100d83764005a07ef002483ea00097612
  | 7, 1 => 0x109bab8d107ee145106f59aa10315fad0f8507840f7888db0f1efc4f0f03be340ee0f71e0e9ae28d0e586b1a0e2613790e150fb00e02eb100e0131d90debac260d6683470d65691d0d3721ed0cff68d80cebf57e0cea597a0c902a490c8712ea0c7697f70c703de10c52304c0c22cb6f0c18f2de0c0fd0530c0222b40bfe21200bda75390bb75b310ba6353d0b9faaee0b918e6c0b6c7e5f0b4507a70b37ca880b0c56a20aec1de60ac65b250ac3c2f00a731c6f0a67eaaf0a4627ff0a43a2c80a35e04f0a15f3e70a10275909edd5f109b6fb42098bc15f098867910969881f0959526e09380fd40935c21c092e377c090857150905453508ff049108c5f60d
  | 7, 2 => 0x1a2fb73819fed26a19cfb57319bff7991939f47c19230430190d62d619011df918de6b0e18b8204618a3421d188ddd57182d10ee1823ad111816310318110f5d180fca3c17f36915179f56e017643bc3175808f016fa15e016f4d72516e8ff5b16d9da46168b241c166030cc162a77ff162174ac15f90cac15ed6a7615c9631715b7a10e152e3375150382cc14e560e0149998d0149703f3149189b6146ac20b14415da41414971e1400bf6413f7d32513f42cec13ecef1313b59c1513a9910b1385109f13593a4e1320877212c267c9124b489e12373fbc1234443f1217d21811ed677b11dcad8f11a2e8ee116886d5115dfe311101aadf10cb24df10c61fff
  | 7, 3 => 0x2354caa7231afa2f22ee679722bfdaee22bed4602277646122533643225040322217890721e8668921d7624f21743e492141864720ef212b20d44a1520bfad6f20b904b820ae554020a9d5a320a3fdbf20924aed208cfc25205b4efb2048d8cd20404435202fec44201b7f3d2014f6c61ff036351fdd55ed1fa1abf61e502afe1e4bb9171e22fe391e17f8351df2033f1d74b63d1d172a851cf51ab41cd9d5571cd19f961cbc460c1cadccc41c9ac4421c98c68b1c7cdbcc1c60800f1c5c82561c1b4f211c0f84c21c0c404f1bf684ce1bf5e1041be0f1111bbca6341bb5f8361b84f9731b697d621b436b241ae869901ad056141ac9a5c51abab8251a8dba78
  | 7, 4 => 0x2b03cfe62adb17f52a9d14172a994cca2a7f57d22a23f4e02a23497e2a1bc42929e3487529dbb78d29d8b8d129c92c4f299b334d2931c02929018c1128da5ab328c575b728a985ec2899f5ac2891e9e2281857b927db75e527daf61927c4e8ca279a93582763609f2733fa0826dda5a626c432ac26bde4b626b8d8fd267a268c266ebc602634f4c4262a7433261edfee261e37b42604191425fb628a25f6fac725dedf7425b8ea7e25b7daa925771f2b256374a1254f165725444ead253a3e04252993fe251ff9a024d8077c24d1ae5b24b2ba81249ed592248f15d7247d0fd32457c97323dea53123daaaca23d66c01239e6b4b238fa2e9237f6d08237cdf75
  | 7, 5 => 0x3633f7123619a3e635e429ae35d8f16f35b5916a35a094a8357a787a3524c514351f4d2534fe19b334dbcbf634b1ebf234a6bbf3347febe2343c79b934169700341521d833abf1fe328181fc32607e9c323481533204fa4d31fd01b231cb1f3231752b673164e7e8313b15c13109063e30fd7c3030fc9c9530de91cc30c1874830ba657c30166e862fa1bc442f934d092f30353c2f2ce4cc2f2788eb2f24dae12ef0477e2eeb9d9e2ea2529b2e5e87332e2d98992df7d7e62dcef4e22dbddca92d7ec1e82d457aa52d3c4e342d2583f22d10bf462d0125432cd3970b2cc7021e2c5edd722c0bc31d2bf013192bc18b0f2bba257a2ba14e5f2b57f9062b45ab80
  | 7, 6 => 0x4193f4d4417fc094415f7a8a40ace5ed4084be1e40383abf3f9a5c103f8ec7693f66c3a93f4904683f0028873efa2cc43ec585cf3ea6761b3e9267dd3e7b3bf63e7a01c23e47ef593e43a00d3e0eeced3df663cb3dd4e5803da1925e3d87d9ec3cf995223cabcc2d3c763adf3c338dad3c1464d73bf33cf83bdd40a63bb7bdcc3b9633de3b8dcaae3b8770e43b5a5acf3b1b696c3b0cf8683b0067963afa2f403adfe3693aca88cc3a98b8af3a6dfa2b3a15bdcf39f0f12a39f0b0df39c9e25339c157c73966426b395d73d238fe7c8638d1d5df386169bc384b60d238087fa737fe88c437c081193752719f3730aaf536f1a53636ae235836aa83bc366f70bd
  | 7, 7 => 0x4daf738d4da34dc14d974eeb4d66e6e34d32f97f4cafc42b4c999c884c63f2f74c2ad3174be803844bcddd2b4ba9c4c84b9ba3ea4b82280d4b7864174b4f885c4b4903c74ada54534aa167104a77870c4a0af35749df62f149c38200499f4b434991c11b495d7fa1493db084489aa3a848788c294852973348471d16481ce81547be38d747abc88e478518f7472c79c2467018b6466fb4c24666328c4627f4e746168c2a45f9c4884598f8e7457ec83c448c9cec448c154e446036eb43f9addb43c02be143a3e104438a343e436df6ca43558a7e434e2aa44343825842a3cf6d4286ca784234e402421b482841ff68cf41ee1c4e41c9faa241c98f554195e459
  | 7, 8 => 0x577cac4657070c4f56fc613d56cf2e8f56b4d74f56b3e7e0563011c7560b054655d15a3455b2637e5595cf5455645e64556324d5554930445533c8e4551f4622550f262354f180ab54c5c3a1546c81005463fdb55442c4755428944e5422d80d5410e65d54096d665406d17553e2c52953ba0d835340aefa533f4b5652bef0ce52b4673a5295d0d45270df81526d246d52351872522f72ed515f63465156c23f513cafa551326014505c8c795025c54b50186e9d4ff417044fe997fa4fdab0ff4fc130dd4fad27fb4f9ad1f84f794c924f7935564f3dc68f4f2eb7bd4e924c5f4e851d114e50438c4e0cadc64e08ec434df4c9844deb8f024de81f684dd8066a
  | 7, 9 => 0x61e3f17d61e3510b61d0533a61c4ca0961b2090b615093096107235260fcf78960b0a06660ad96c660641f3f600d08be5fe8db155f57bf115f0cfc2a5ef28c9d5e84028c5e6720a05e21f32a5e0501665dfd2e695dfc1d035ddd122b5dd1ec855da366f15d87af1c5d448e255d378f395c6f7e7f5c6f06355c64ed535c5ebee25c09abb45be9bf4c5bdf3d865bc1c96e5ba7b3515b6d81d35b5bdba75b37ca5e5af582115adb56825aaf4dde5aaa0b085aa9b1995a9addfb5a85d80d5a51b0685a3f1ea55a25d20559fde2ca59e6eac659775ad4596bc943593190ac5922ea865921303959091d7258ff789358ee55845821f3d658024fba5801c42a57c7afeb
  | 7, 10 => 0x6d501f986d1e52536cf2899a6cb63a036c9e0db56c8448876c3955c36c0ef7276b68de716b606f4e6b12ba756b04a4196ac6aa1c6ab8e6676ab70fe66aaf79396aa1c1416a9942516a31dc946a28163869dc7ee569da8a646971b3f86965fb58694e8b3a68c9207468bb24ff68afb552682b067e67fe436467f50e0767cdcc3e67ab6d59678cc44f67479495673ef015670bb15e66e9484066b815de665459e066028f3c65a3f96a65953af2650b8bc764f20fea64e7d4c564e4a61b64c9de656474118e641f140363e7f16763e67dd563abe7b7638863a86370652b636a3fe263686534630f96c5630a18df62feb19d62d1bbfe6252acaa625000bf624e8709
  | 7, 11 => 0x7b4e4f277b4e07a07b205a2c7ae9533b79f31e1879a807f87956009f795538f878e6336778d1f4b4787ce40777f5cd5477d0a0647713c9a176f2570576a18abe76547652760bd12475d8b59375ae762f75997a1075969a3f758df98c75801ada754e146e752e34e67495ee7c7481677e747e6c5c744c28c0744b2fc673af0b6073a2ad45739859d4738713bb7318b350725cb80172226be571ee1d667114574c70f2bb8470f0696570e0224b709b34bc708c04e0703d20ac701d973e700816366fea429c6f5fd4b16f0d31046edb41df6edad0276eb3f09e6e93a4626e8020a86e7d88a06e7d7d3d6e43f5286e295eb96df8c5416de78ef06d9e77176d8d4b05
  | 7, 12 => 0x875bae168744ca7f86f7343186e9adc286e0833686a76ee986a6bff6868e905285966c7e859514ce856969d58496e31e848f9194848e986f847892e4842ce847840eb8c683b5fb2483b3d10983ae5f9e834e727a8340ba068334e44f8320314983134f6282e797e482c7909582af60f182729e02822613d1817ed13281600d3d8159c9f081141d2980b0623380980f6f80799b188031dae57f0d5c5f7f0181c57ebd748f7e991f327e6a34f27e5bbcb07e1641fe7dd476297dc3de7e7d89fc987d7fd5b67d58310d7d4702197d439d357d367cb37d1f84c27c8bd1457c23b9497c14b8b77c0960437c09507f7bf5e21c7bf58cb67bd4fcb57b6994847b605707
  | 7, 13 => 0x971f81a5971b8fdd96db472e965daa899637b73d95738f3a95661f0695100f3094e31450948a098a93dbdd1893da54a19393c6f5930bb793927a8eef91f1b59091bb27d091945fd9917042219163212f9113a2ba90fc68cc90e1406c90e07a219079741d907002a79066cae39041c92b901e67d38ff1716e8fab00b18f7a7b728f4736618f3b64ba8ebddac68e756af48da4a5348da15e9c8d5841f38d391bff8d1c1ad58cd964bb8cd53edd8c6299ca8bf5056b8b4deea98b34b7658a543bd989ba255089b5f810898c180c897912928977fe138959ec9e88f3d1a288dc4f8288c3331f88beec06887a3a62884a06e78822531b880cee8687f8a54687df43fd
  | 7, 14 => 0xa76b286fa7699ab9a74ba7daa7474a8ea6c46e54a66ecf14a6319fd8a620425ea5efafb7a5eb437ea5df2d46a49e2640a465844ca46037bda42dfe1da3e7e7a7a38b0130a31ddd0da3190697a2feb719a2f70621a2d4b0bba28f9fb3a1c4a359a17419bfa1237ddaa0d8e4b1a06b009d9fabd1cf9f9ed0dc9f727f629f7181e09f3ab2489f215fbd9ef5815a9ee672889ed6162b9e9ddfd89e2688a59e1e2fe69dfe9e7c9dede79d9dd8ccc79db3b2ca9d94ea5e9d1992669cc5a1d89cc42ee09c1dcc969b92527f9b02a3d69afabf3e9a63a1d99a552cae999572f69969f8b999664168993a6305991a769d98b731ef981dae7297bb0c7997807e099773cb09
  | 7, 15 => 0xb7a1f54db78e6097b777c4cfb754e947b6fad843b6abe16ab5f12616b5c72fceb5a4d64fb55bb435b54488cab530286ab4ac0da2b48a66c7b42bb93eb398956eb3839ff3b36f3e4eb34e9dd2b2df2d80b2b73e45b2a1d77eb2846bcbb25cfa5ab253f4acb22f5b1eb1f69d32b17be717b111bd77b0e19e3dafdf39f1afb0dd90afa095e0af7c2f46af750a15af311aadaf2f93d3aec2a81dadc0bf04ad89a750ad87244fad7b7eb6ad3a037dad06c62facf8b329acc4bd5cac9d4b7eac523555abd1ae2faba36734aba17a17ab4a57d0ab392a54ab267fe8aab8e90baa1d5a1caa10cf39a9c4022ca9be5ca7a92d2baba92cf8e1a89574a1a81e35a8a7df69cc
  | 7, 16 => 0xcb84bd7ecb214f4fca8cb4aaca260dbac945605bc9363893c8b49109c8af9a56c8a1028ac8425451c7ac80f8c72e71cbc6f5f05bc69f804ec5eadf37c5c6048cc56630fac5464492c535b4d6c5134f11c4f63761c4b81831c47e3942c3246cf4c1ef4465c1e6d52bc1bd966dc17e92afc1609695c10ff2eac0eda9cac047c27ec033dd35bfce9f72bf83f7c1bf2f091cbf16cc31bed8990fbeb062d7bdd2b3b4bd95d262bd816734bd67066dbcbe8b6abc9bd09cbc7c18cebc6486b8bc50956abc346a2ebc21c0afbbc3745abb7b8236bb5b3ba3bb3418a8bb33d263ba7e2584b9509c4ab9388b3db8c36772b89a4bd5b88be143b88b3d03b7e32fddb7d04792
  | 7, 17 => 0xdb38df51db2f55cddb2d59dedaa84752d9ec8cf9d9c529f5d99397fcd972d370d969bdaed9541a87d8ab8c6dd7b78622d79fc674d7377236d72631afd723b091d70b5b35d6fc854ad6cf9d79d66a4724d63f6913d633f60ad5f297e5d5efd82ed5723b89d4eb6a13d4b8aee9d46da0e1d40b140fd3984e2ad2f06e18d2d081b0d2b03036d1a91410d17678aed144a0a0d120e6c4d0f9b3c2d0dc7e4fd0d549f5d0af28cfd0a2f2ecd0797279d0563805d045cd86d0457926cfb91ec9cf007eb0ced100d5ce522e14ce4ff5bace474e05ce3f13f1cdef5c5ccdd53e1bcdb5eb8acd97494dcd679067ccf20270ccbd1ea0cc88d239cc669e25cc5c9d4fcbedf5bb
  | 7, 18 => 0xf0c94cbff0b3b958f0af8180f0ab1446f09c7637f02d2684eff34a12efd2e299ee5e5101ee232b98edb65947ed8889f2ed565736ecd489f7ec953893eb693e5beb31f22aeaf63e44eabc9283eab87239eab46117ea3aa59be9109f27e8dda7fbe892bc86e7e61875e7aefbcee75607c9e65869afe5abbc3ae58bbf71e5661d35e55f3bdfe4d7559fe48b1455e3fe676ce3f0f065e3a2571ce2326e0de223b97fe1b23c2ee15be786e13c0a65e123dac1e11b01c6e0cbc117e0277a65dfa6d682deea97d0de6ff57cde3f7263de309afcddf1c139dda7b50cdd8c6fafdc8abbcedc6b6999dc3e8f5edc3a1f75dc18f796dbef145fdb57c61adb4eb506db4036e2
  | 7, 19 => 0xff68985bff4b6576fec60661fe21d7a1fd6dcdf5fd3b8b21fcc17a59fc8aa7f1fc5978d2fb763187fb0084e5f9ceb346f99d1572f90254e1f8e4b3acf8d54773f8b26794f8876c37f8652d4af7f40dc3f79fce03f72cb833f7215584f5ef83e5f588df73f55246cef4fa931af4f61812f4a87c20f417d57ff3c09ea2f3a0b23af3977d39f3942c50f342bbfbf19ff405f0f98832
  | 8, 0 => 0x10ac6474100673930fd78a7a0f4b63b70f3fa5900f3ad1d20f0eb80d0ebf39420e1b74d10dcb36fc0dadfa5a0d3268a60cd5cba30c5d09e50c51f0e90c0d30c80bfe0a830b0c56a20b0609310abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d1091c800908f35af2089092cb0833f08107c4f17b078c2302074f616d074f5184072f7f9a0703f3cf06f85203069910f8068a02260650719205576b5804d92638048b09aa0430c5bf039fa6b5030b9f2e02c61e3b02b569a202b2e7c002aad2c5029f3d03025d084f01701e9d0163536b011ae94c00cfb35b006724390028e6e60027446100097612
  | 8, 1 => 0x22cbe4a5224ab559216a7a5e211ed87820fe59dd20d44a15209f67772073dbac20413c611fdf7d941f598dcd1f3737ef1f233dd11ec5cdd51e4a28f41da0ad9c1d29cf891cf51ab41c60800f1c4397801b7a5e6c1b2c93f61ac0a6871a9c5f011a69146e1a512f1a1a19358c19adf713198c7073194af0fa19056fde18f6971718d249fc1884162218734bb317beeb921783eafc16bebe4f168f19c11634e8be15ecdf7b15b7a10e1526407d14e4c63814675938144d75e413e03d4013b6b7da13b0aa69139e092c1398ef5013741cbf13525e1413172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc10fb98ac10cf47f7
  | 8, 2 => 0x3271372f326090e2322fe9df321af5983158e5f73157935130f8a76830ef0df930ba657c2f2a78582f2788eb2efa42272eeb9d9e2ee480802ecb0af82ecb07db2e8161812e5e87332e5ad0f42e4d59812e1d54c32dc2dfc42d7ec1e82d137bb42d0125432cf9bc572c76797b2c6d94d32c54b4db2c1b908a2c07c3d52b7b79682b7606152adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929cf964b29c146902977ee9b28e43b1e28775138285ea28a283e128927b71d742770017727335ae826c574dd263c19f42629e4ba2617efd52603f20d25dedf7425cf8ed225b8ea7e258b089325050bbd24582c8423d66c0123c8f7f1237cdf752337f35b
  | 8, 3 => 0x451c491b451304ac44a1f9124424224d43ef3faf4328eb01431145a442a966054291700b4273a13c423aaae841dca50e41ce8a67416b83fa4127055140cb005240bb7374404f1c0b404bf1993fa2db913f6bf1183ea9d6383e70b6583dd5d1c13d4653de3d421e443cecc7523ceb48163caadeff3c82caf53c5a87423c5548163c47a3c83c1a0eb13b6203c23ac240543a9af68e39def1f939c157c739a40a0839a231d3392da8b6392c4c5d38b59803386f3fd63758d8c136b8da2f3670394336650291360eea82360b263135d682b2357b3705351f4ba5351f28e7351a71ab34fa3e9534a6bbf3348ca959343d60ba3415ef4933c66001330fd5ca32f7a626
  | 8, 4 => 0x57b36da45726bd8c57071c3856d70d6f5679e50d5648323b5627727b55ca6f1f5562169954faa4b6547a381d5464510053580fea533f4b5652f4ce4052d9dbb352d7e4e85288adbf5287781551b693ab5193eedc5148bef54ff417044fd860234f82f77d4f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ddd2f934d8b8bdc4d2c78994d1f0d0a4c976bcf4c5c6bea4c3413564c197ce34beff0934bda97b44bb054c54b68370a4b4f885c4a65c9ba4a46c8134a3e12424982a83a493fdda94881287347f169e847bc103e47b97a1f47aeab8247aa86504763d5124747e7a84732c7a14719203d46710d20460f732745d30e8d45c4a49d454ab35b
  | 8, 5 => 0x670c27f966a00faf668492776633c4bb65c297b665a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d018564f452d764bf7039648b31c7641f1403640b0b2163edca6b63e0daa36379968f632cf89862fb681962df2e226256236e6252acaa61c4ca0961ba2ea661aab76f615fcb716145551e611f4c9560de9ed7606bdc575fe8db155fdbcaf95f42f66a5f0aed525ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645dd1ec855d2578a05d16d8ca5cf92bd15ccd19515c99a7b05c19f3645c09abb45be9bf4c5b104e755abc8ed05ab1743c5aaf22835a85d80d5a659f515a3189ca5a04d7e2595bcad858d9d41758afec95582b812f
  | 8, 6 => 0x7be7163e7be06ce07b6994847b560a617b4f81ea7b34b1e67b0410d47a72d5957a4a86af79413ee2789c2ad6781bbe887761408c775fe21d771805597703944876f5200b7610422375ae762f75a33844757993917506df3b744b2fc67433b9e774202eff73f5bfea73effae773c806ee739aba4d723112c2722f1a60718bd788716e180b70c409cc709007b3702538916fe72bac6e9f6f316e99fac66ddf9bf86ddf391b6dc9ac696d9071996d0443e06ce1db266ccba2d86c3fb0cc6c2af9786be756ea6bd100ab6ba380d86b6945db6aad1ab56aa6156169dfb63469a020e9698745fb696c7d4d689a8b936820446d67fe436467c38335679d2e7c67893318
  | 8, 7 => 0x936e5d7d92e0a5cc92b76c1d925f47ca92251e7690bdf7528ed83cbc8e53f6198dbb17a38d7d2b808d6196138cf9d90f8cb3aece8ca131358bf9ac1f8bf8ef468bd5dd3d8b44b64e896abc1d88f3d1a288d9bf08887fc3178836d17687d44ae6878bfb77873abcfc869920c385e9baae85d3cf8785a5fba68595705b85618e7784a4eb0983f51b858379858d8338b34d8319792382912c538245fc6c81ae02be8198f29281825f1680f8674380bf2f298059a252800163fe7fdacc907f19460a7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7ddf8e827dc3de7e7dbe67387d8efbe07d7af2fe7caee35a7c64df8a7c5b23ec7c29ac4f
  | 8, 8 => 0xac6a2aeaac0707d9ac03c689abd1ae2faba938e9aba72f48ab5143c1ab24231eaa2928b5aa0ea173a9dcb0daa9c4022ca9b5990ba9a9ef92a850758ba8249728a7d6ccb2a7699ab9a707e295a69ea38aa6762c30a637c91aa6132c8fa5e1048ba5979a20a54897d8a53e5d47a408e3d7a390573ea250b03aa1798e48a11191f49fe86e8d9fabd1cf9f3ab2489ea809f79e3da5289dfe9e7c9ddc40279d99e6009d88b8ae9d5b548d9d1ccf2c9cf9dcd99c8471599c2db8489a6fb1559a24df7599f353819958e45c98a02c339856c76d9832770f980b9786974b55c3971b78fa96bfd52d9676bde99625d4d495beaa3695b9b45395a5e4029575775e93ef512a
  | 8, 9 => 0xc57678aac56e85b2c541960cc4fea445c4c3a943c401c7bcc31a71ffc249bed2c23db30dc1a17268c01f313fbf6fd654be9151c1be3cff8dbe33af47be137c31bda79e73bd343ab3bd29a123bceb6dddbb73ec4ebb314856bb004d94bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b9a197a3b94a71c2b91bb9acb917cd8fb91526ddb8df7cc3b8aa9a25b88be143b87c35b6b777c4cfb7304f88b6b87180b6ad522db64c94f2b64ac61eb428e0a8b398956eb38bd90ab36f1e86b3491b5db3294770b29d1a79b2846bcbb2840b19b12b8a76b110a28cafe6373aafb0dd90afb0ccd5ae9a4c6fadeac070adb40031ad59fbe6ad414d38ac857047
  | 8, 10 => 0xe79942e3e7919837e7529919e739ea6be62d067de60659a2e5b9d19ce5b3348ae567925ae5439b84e4ee52bee48b24f7e3db6be9e39c45fae24d3f82e1daa23be1b418c1e18cd7c5e11b01c6e08c5b21e02ff8c6dffc3c88dff6d8e6df752a01deea97d0dd836026dd2676c2dcdb46dbdcae7700db8df0b5db22e5a3dadfddefdac79d07da3bba91d980a4dad909a4cbd8a058a1d76b586dd64c5e49d5a17579d54d50f2d4f91132d4029aa7d303e22ad2ef6187d18f0176cf7e006acf2bfc21ce077de0cd8669b3cd3d5fe9cd221a8ccd087d4bccbd1ea0cbf453a8cb9ed109cb4cccc0caa8a944ca6f605dc8aa0be9c7ac80f8c6b13515c669b9e1c5abd254
  | 8, 11 => 0xff42f187feda9194fe9888c1fdcbb131fd95197efcd07d12fc481500fba4bd59fb97cd91fb443382fa8ae9a3fa61561cfa15893bf7f40dc3f60d202bf50052a3f4a87c20f43ab31cf37db4a2f3481209f2d80fa1f2cdd8a2f2721ab8f16dda4df11ca230f0e506c5f0c94cbfef602a22ef56e089ef463ff4ee5c5056ed235708eb9a0147eb937f53eb693e5be98519f3e955a311e90c618a
  | 9, 0 => 0xfbb07c3ffb97cd91f4ea3e47dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa179779a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4f82f77d4d8b8bdc4328eb013f2081f13dd5d1c13d421e44343d60ba31caa44b2efa42272eaf12402a92cbe4227957f719d9378515d593211467593813753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f000f000f000f000cccc8888cccc8888cc888888cc888888ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000ccc0ccc088808880ccc0ccc088808880ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0aaaaaaaaaaaaaaaa0000000000000000cccc8888cccc8888cc008800cc008800fc00fc00f800f800fc00fc00f800f800c0c0c0c080808080c0c0c0c080808080cccc8888cccc8888cccc8888cccc8888
  | 0, 2 => 0xcc808080cc808080cc808080cc808080cccc888888888888cccc000000000000cccccccc88888888cc88cc8888888888ffffffff00000000ff00ff0000000000cccccccc88888888cccccccc88888888f0c0f0c0f080f080f0c0f0c0f080f080cc00cc0088008800cc00cc0088008800ffffffffffff0000ffffffffffff0000
  | 0, 3 => 0xcc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00ffcccc8080cccc8080cccc8080cccc8080ffffffffffffffffff00ff00ff00ff00cccc808080808080cccc808080808080
  | 0, 4 => 0xcc00cc00cc00cc00cc00cc00cc00cc00a080a080a080a080a080a080a080a080ffccffccff88ff88ff00ff00ff00ff0033333333333333333333333333333333cccccccccccc8888cccccccc00000000fffffffffffffffffc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cc88cc8888888888cc00cc0000000000
  | 0, 5 => 0xcccc0000cccc0000cccc0000cccc000055555555555555555555555555555555ffff000000000000ffff000000000000ffffffffffff0000ff00ff00ff000000ccccccccccccccccccccccccccccccccfc00fc00fc00fc00fc00fc00fc00fc0000000000ffffffff00000000fffffffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 6 => 0xcccccccccccccccccc00cc00cc00cc000000ffff0000ffff0000ffff0000ffffff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff00ff0000000000000000000000000000000000ffffffffffffffff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fffffff8888ffff8888ffff8888ffff8888
  | 0, 7 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0cccc8888c0c08080cccc8888c0c08080ffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a08888888888888888ccccccccccccccccff00ff00ff000000ff00ff00ff000000cccc888888888888cccc888888888888cccc8888cccc8888cccc8800cccc8800
  | 0, 8 => 0xcc88cc8888888888cc88cc8888888888fcfca8a8cccc8888fcfca8a8cccc8888ffffaaaaffffaaaaff00aa00ff00aa00cccccccc80808080cccccccc80808080cc88cc88cc888888cc88cc88cc888888ffffffff88888888ffffffff88888888fcfcfcfc00000000fcfcfcfc00000000cc80cc8080808080cc80cc8080808080
  | 0, 9 => 0xffffffff000000000000000000000000cccc8888cccc8888cccc0000cccc0000ffffffffffff0000ffffffff000000000000000000000000ff00ff00ff00ff008888888888888888cc88cc88cc88cc88ff00f000ff00f000ff00f000ff00f000ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 0, 10 => 0x77777777777777773333333333333333ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccccccccccc8888cccccccccccc8888ff00ff0000ff00ffff00ff0000ff00fffffffffff0f00000ff00ff00f0000000cccc0000cccc8888cccc0000cccc8888333333337f7f7f7f333333337f7f7f7fffffffffffffffffffffffff00000000
  | 0, 11 => 0xccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0a0a0a0a0a0a0a0a0a000a000a000a000cc888888cc888888cc888888cc888888ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffff80808080ffffffff80808080ffffffffffffaaaa0000000000000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 0, 12 => 0xcccccccc88888888cccccccc88880000fcfcfcfc88888888fcfcfcfc88888888fffffffff0f0f0f0ff00ff00f000f000f0f0f0f000000000f0f0f0f00000000033333333333377773333333333337777a0a0a0a0a0a0a0a0f0a0f0a0f0a0f0a0cccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000
  | 0, 13 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0aa55aa55aa55aa55aa55aa55aa55aa55fffffffffffffffff0f0f0f0f0f0f0f088888888888888888888888888888888ff00ff00fa00fa00ff00ff00fa00fa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0c0f0c0f0c0f0c0f000f000f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 14 => 0xffff0000ffff00ffffff00ffffffffffffffaaaa8888ffffffffaaaa8888aa88aa88aa88aa88aa88aa88aa88aa88ffff8080ffff8080ffff8080ffff8080ffff0000ffff00000000ffff0000ffff33337777333377773333777733337777fff0aaa0fff0aaa0fff0aaa0fff0aaa0cccccccc88888888cccccccc00000000
  | 0, 15 => 0xfffffffff0f00000fffffffff0f00000ccccccccc8c88888ccccccccc8c88888ffffffff00000000fcfcfcfc00000000ffffffff00000000fff0fff000000000ffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000
  | 1, 0 => 0x33777777337777773377777733777777cccccccccccc8888cccccccccccc0000ffffffffffffffff00ff00ff00ff00ffaaaaaaaa88888888aaaaaaaa88888888cccccc88cccc8888cccccc88cccc8888fffff0f0f0f0f0f0fffff0f0f0f0f0f0a0a0a0a0a0a0a0a00000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 1 => 0xff00ff00ff00ff00fc00fc00fc00fc00ffaaffaaffaaffaaff00ff00ff00ff00cccccccc88888080cccccccc88888080ffffffffffff0000f0f0f0f0f0f00000ffffffffffff8888ffffffffffff8888cccccccccccc8888cccccccc88888888ffffffff88888888ffffffff00000000ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0
  | 1, 2 => 0xaaaaaaaa55555555aaaaaaaa55555555fcfcf8f8cccc8888fcfcf8f8cccc8888f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c08c888c888c888c888c888c888c888c88ffccff88ffccff88ffccff88ffccff88cc008800cc008800cc008800cc008800f00ff00ff00ff00ff00ff00ff00ff00fcccccccc88888888cccccccc88008800
  | 1, 3 => 0xff00ff00f000f000ff00ff00f000f000f0f0f0f0f0f0f0f00000000000000000fcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8ffaaffaaffaaaaaaff00ff00ff000000333377777777777733337777777777770f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffffffaaaaaaaaffffffffaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 1, 4 => 0xccccccccc0c08080ccccccccc0c08080ffffffffffffffffcccccccc88888888cccccccc888888880000000000000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffaaaaff00ff00ff00aa00ffffffffcccc8888ffffffffcccc8888cccc888800000000cccc888800000000000000000000000000ff00ff00ff00ff
  | 1, 5 => 0xfcfcfcfcfcfcfcfcfc00fc00fc00fc00fc00fc00f000f000fc00fc00f000f000cccccccccccccccccccc00000000000003ff03ff03ff03ff03ff03ff03ff03ffcccc8888cccc8888cccc8080cccc8080ffffffffaaaaaaaaffaaffaaaaaaaaaacccc8080cccc8080cccc0000cccc0000fff0fff0fff0fff0ff00ff00ff00ff00
  | 1, 6 => 0x33ff33ff33ff33ff33ff33ff33ff33ff333333333333333333ff33ff33ff33ff88888888888888888800880088008800333333337777777733333333ffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00fa00ff00fa00ff00fa00ff00fa00ffffccccaaaa8888cccccccc88888888cccc3333cccc3333cccc3333cccc3333
  | 1, 7 => 0x3333333377777777333333337777777773737373737373737373737373737373ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffffff00000000ffffff0000000000333f333f333f333f333f333f333f333fffffccccffff8888cccccccc88888888ffff00000000ffffffff00000000ffff00000000777777770000000077777777
  | 1, 8 => 0x8888888888888888cccccccc88888888cccccccccccccccc333333333333333388888888888888888c8c8c8c8c8c8c8cc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ccccccccccccccccccc0ccc0ccc0ccc0ccccc8c8cccc8888ccccc8c8cccc8888ffffffffffaaffaaff00ff00ff00ff00ffff0000ffff0000cccc0000cccc0000
  | 1, 9 => 0xcccccccccccc8080cccccccccccc808033cc33cc33cc33cc33cc33cc33cc33ccffff8888ffff8888cccc8888cccc8888ff00f000f000f000ff00f000f000f000aaaaaaaaaaaaaaaa00ff00ff00ff00ff99999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ffcccc8880cccc8880cccc8880cccc8880
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0afafafafafafafaf0000000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc888800000000ffffaaaaaaaaaaaaffff0000000000008c8c8c8c888888888c8c8c8c88888888f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 11 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffffccccccccccccccccf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a00000aaaa0000aaaa0000aaaa0000aaaaf0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0ff00ff00aa00aa00ff00ff00aa00aa00
  | 1, 12 => 0xffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000cccccccccccccccccccccccc00000000
  | 1, 13 => 0xfffff0f0ffffa0a0fffff0f0ffffa0a0afaaafaaafaaafaaafaaafaaafaaafaaffffffffccccccccffffffffcccccccc88888888888888880000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaafafafafafafafafafafafafafafafafffffaaaacccc8888ffffaaaacccc8888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 14 => 0x44444444444444444444444444444444fafaaaaafafaaaaafafaaaaafafaaaaafffffffffffffffff000f000f000f000ffff5555ffff5555ffff5555ffff555500005555000055550000555500005555ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000888888880000000088888888aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 15 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffaaaaffffaaaaffaaaaaaffaaaaaaffffffffaaa0aaa0ffffffffaaa0aaa0aaaaaaaaafafafafaaaaaaaaafafafaf80808080808080808080808080808080ffffffffaaaaaaaaffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 2, 0 => 0x555555550000000055555555ffffffffffffaaaaffffaaaaffffaaaaffffffffffff0000ffff0000ffff0000ffffffff0000aaaaffffffff0000aaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa77777777777777777777777777777777eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffaaaaffffaaaaffffaaaaffff0000
  | 2, 1 => 0xff00f000ff000000ff00f000ff000000ffccffccffccffccffccffccffccffcc55505550555055505550555055505550ccccccccffffccccccccccccffffccccffffeeeeffffaaaaffffeeeeffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000
  | 2, 2 => 0xfafafafafafafafafafafafafafafafa00000000000000000f0f0f0f0f0f0f0fbbbbbbbbbbbbbbbb33333333333333335f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffff0000ffff5555ffff0000ffff5555ffffffffffffffffcccccccc00000000ffffffaaffffffaaffffffaaffffffaafffff0f0ffff0000fffff0f0ffff0000
  | 2, 3 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffaaaaffffffffffffaaaaccffccffccffccff00ff00ff00ff00ffcccccccccccccccccccc0000cccc0000ffffffaaffffaaaaffffffaaffffaaaaffff888888888888ffff888888888888ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 2, 4 => 0xffffbbbbffffbbbbffffbbbbffffbbbbcccccccccccc0000cccccccccccc000022222222222222222222222222222222ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffcccc0f000f000f000f000f000f000f000f00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc333333333333333333333333ffffffff
  | 2, 5 => 0xcccccccccccccccccccc8888cccc8888ffff0000ffff0000fff00000fff00000ffffffffffffccccffffffffffffccccffff5050ffff5050ffff5050ffff5050f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 2, 6 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccc44444444cccccccc44444444cccc000088880000cccc000088880000ffff3333ffff0000ffff3333ffff0000ff00ff0fff00ff0fff00ff0fff00ff0faaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ffffff00ffffff00ff00ff00ff00
  | 2, 7 => 0xfcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ffaaffaaffaaffaaffaaffaaffaaffaaffffffffa0a0a0a0ffffffffa0a0a0a000ff0fff00ff0fff00ff0fff00ff0fffaaaaaaaaaaaaaaaa8888888888888888000000000f0fffff000000000f0ffffffc00f000fc00f000fc00f000fc00f000ffffffffaaaaaaaa0000000000000000
  | 2, 8 => 0xffffffffffffffffff00ff00f000f00055555555555555555500550055005500f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f300000000aaaaaaaa00000000aaaaaaaaffaaffaaaaaaaaaaff00ff0000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcfcccccfcfcccccfcfcccccfcfccccc
  | 2, 9 => 0xaaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa2222222222222222afafaaaaafafaaaaafafaaaaafafaaaaffffffffffffffffcc00cc00cc00cc00ccccddddccccddddccccddddccccdddd33003300330033003300330033003300bbbbbbbbbbbbbbbb0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 2, 10 => 0xffffff00ffffff00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa004444444444444444ccccccccccccccccaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffff00ff00ff00000055554444555544445555444455554444ff33ff33ff33ff33ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 11 => 0xffffffffffaaffaaffffffffffaaffaaccccccccddddddddccccccccdddddddd33333030333330303333303033333030ffccaa88ffccaa88ffccaa88ffccaa88ff88ff8888888888ff88ff888888888833332222333322223333222233332222ccccc0c0ccccc0c0cccc0000cccc0000fffffffffafafafafffffffffafafafa
  | 2, 12 => 0xccccccc0ccccccc0ccccccc0ccccccc01111111111111111111111111111111155555555505050505555555550505050ccccccccccccccccccffccffccffccff00ff00ff00ffffff00ff00ff00ffffffff88ff88ff88ff88ff88ff88ff88ff88fe00fe00fe00fe00fe00fe00fe00fe00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 2, 13 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ccccc8c8ccccc8c8ccccc8c8ccccc8c830303030303030303030303030303030ffffffffffffaaaaffffffffaaaaaaaaccccccccccccccccccccccccc0c0c0c050505050505050505050505050505050ffffccccffffccccccccccccccccccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 2, 14 => 0x5f5f5f5f000000005f5f5f5fffffffffffffffffffffffffaaaaaaaaffffffffffffaaaaffffffffffff0000000000000000ffff00000000ffffffffffffaa88ffffaa88ffffaa88ffffaa88fffffafafffffafafffffafafffffafaffffaaaaffffaaaa0000000000000000ffffffff333333333333333333333333
  | 2, 15 => 0xffff0000aaaa0000ffff0000aaaa000000ff00f000ff00f000ff00f000ff00f0babababababababababababababababa03030303030303030303030303030303aaaaaaaaaaaaaaaaaaaa0000aaaa0000cccccccccccccccccc88cc88cc88cc88fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccfcfcfcfcfcfcfcfc
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f88808880888088808880888088808880ffffffffa8a8a8a8ffffffffa8a8a8a8ffffffffffffffff3333333333333333ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffffffa0a0ffffffffffffa0a0
  | 3, 1 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffffffffffffffff0fff0fff0fff0cccccfcfcccccfcfcccccfcfcccccfcfccccccccccccc0c0ccccccccccccc0c0bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 3, 2 => 0xcccccc88cccccc88cccccc88cccccc8800555555005555550055555500555555ffffffff00000000ffccffcc00000000ff00ff00ff00f000ff00ff00ff00f000ffffffffffffaaaaffffffff000000000000000000ff00ff00ff00ff00ff00ff0000333300003333000033330000333388888888808080808888888880808080
  | 3, 3 => 0xafafafafafafafafaaaaaaaaaaaaaaaa00fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f0f0f0f0f0f0f0f000f0f0f000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0aaaaaaaaaaaaaaaa00aa00aa00aa00aa00007777000077770000777700007777
  | 3, 4 => 0xffff0000aaaa0000ffff0000aaaa000f000f000f000f00ff00ff00ff00ff0000ffff0000ffff0000ff000000ff00ff33ff33ff33ff33ff33ff33ff33ff33ffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 3, 5 => 0xffccffccff88ff88ffccffccff88ff8800000000000055550000000000005555aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0fffffffffffffffffcfcfcfcfcfcfcfcfffff0f0fffff0f0ff00f000ff00f0000f0f0f0f0f0f0f0f0f000f000f000f0000000000000000003333333333333333
  | 3, 6 => 0xffff00ffffff00ff00ff00ff00ff00ff5555555555555555444444444444444433333333333333333300330033003300ffffaaaaffffaaaaffff8888ffff8888ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffaaaaffffa0a0ffffaaaaffffa0a0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 7 => 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0cccccccccccccccccccccccccc00cc00ffffffffffffffffffffff00ffffff00bbbbaaaabbbbaaaabbbbaaaabbbbaaaaeeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffffaaaaaaaaff00ff00aa00aa00ffff4444ffff4444ffff4444ffff4444
  | 3, 8 => 0xffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc88888888fffffffffafaaaaafffffffffafaaaaa00000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffff000fffff000fffff000fffff000
  | 3, 9 => 0xffffffff55555555ffffffff5555555500003333000033333333333333333333ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffff0000ffff0000ffaa0000ffaa00005555555555555555000000000000000033333333333333333333000033330000ffffffffff000000ffffffffff000000cc88cc88cc88cc88cc00cc00cc00cc00
  | 3, 10 => 0xb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3aaffaaaaaaffaaaaaaffaaaaaaffaaaa3322332233223322332233223322332200cc00cc00cc00cc00cc00cc00cc00cc5555555555555555ffffffffffffffffff0fff0fff0fff0fff00ff00ff00ff00ccc0ccc0ccc0ccc0cc00cc00cc00cc00ccffccffccffccffccffccffccffccff
  | 3, 11 => 0xcc00cc0000000000cc00cc0000000000aaaaaaaaaaaaaaaafafafafafafafafab0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0ffff5555ffff5555ffff0000ffff0000cccccccccc00cc00cccccccccc00cc00aaafaaafaaafaaafaaafaaafaaafaaafeeeeeeee00000000eeeeeeee00000000cc80cc80cc80cc80cc80cc80cc80cc80
  | 3, 12 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c88aa88aa88aa88aa88aa88aa88aa88aa4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4cff00ff00ff00ff00f000f000f000f000ffffffffffffffffffccffccffccffccffffffffffffffffffffaaaaffffaaaa00000000a0a0a0a000000000a0a0a0a0ffffccccffffccccffff0000ffff0000
  | 3, 13 => 0xffffaaaaffffaaaaffffaa00ffffaa00fffffffffffffffff0f00000f0f00000ffffffffc0c0c0c0ffffffffc0c0c0c0aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae33773377337733773377337733773377aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 3, 14 => 0x4444000044440000444400004444ffffffffffffffffffff0000000000005544554455445544554455445544554455555555555555555050505050505050ececa0a0ececa0a0ececa0a0ececa0a0000000ff000000ff000000ff000000ffccffccffccccccccccffccffccccccccbbaabbaabbaabbaabbaabbaabbaabbaa
  | 3, 15 => 0xeeeeeeeeaaaaaaaacccccccc00000000fffffafaffffaaaafffffafaffffaaaacccc8888cccc88880000000000000000ff00ff00ff00ff00ff00f000ff00f0000303333303033333030333330303333300ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000ffffffffa0a0a0a0ffffffff00000000
  | 4, 0 => 0x55555555555555555555555500000000ffff00ffffff0000ffff00ffffff0000000000005555555500000000ffffffff00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000f003300330033003300ff00ff00ff00ff005500550055005500ff00ff00ff00ff
  | 4, 1 => 0xf3f3f3f333333333f3f3f3f33333333300ff00ff00ff000000ff00ff00ff000088888888888888888888888800000000ccddccddccddccddccddccddccddccddf0fff0fff0f0f0f0f0fff0fff0f0f0f0cfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabb333333333f3f3f3f333333333f3f3f3f
  | 4, 2 => 0xababababababababababababababababff00ff00ff00ff00cc00cc00cc00cc00a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2ff00ff00ff00cc00ff00ff00ff00cc00ee00ee00ee00ee00ee00ee00ee00ee00fff0fff0f0f0f0f0fff0fff0f0f0f0f054545454545454545454545454545454ff00ff00ff00ff00ff00ff00ff000000
  | 4, 3 => 0xcccccccccccccccccccccccccccc0000f0fff0fff0fff0ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000ffffaaaa00000000ffffaaaa00000000ffaaffaaffaaaaaaffaaffaaffaaaaaaffffaaaaffffaaaaffff0000ffff0000
  | 4, 4 => 0x33333333333333330000000000000000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaaaffaaffaaffaaff00ff00ff00ff00ffff03ff03ff03ff03ff03ff03ff03ff03cccfcccfcccfcccfcccfcccfcccfcccf0055005500550055005500550055005533303330333033303330333033303330
  | 4, 5 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff0000000000000000cccccccc00000000cccccccceecceecceecceecceecceecceecceeccffffaa00ffffaa00ffffaa00ffffaa00000000000000ffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 4, 6 => 0xffffffff00000000ffccffccff00ff00ffccffccff00ff00000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc
  | 4, 7 => 0xf0f0f0f0f0f0f0f0ececececececececececececececececff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0
  | 4, 8 => 0xfffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffffffffffffffffafafafafafafafafffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffffffffffff00ff00
  | 4, 9 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000ffffffffffffffffffaaffaaffaaffaaffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa000ff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000
  | 4, 10 => 0xffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffff0000ffffaaaaffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000cccc0f0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff00000000
  | 4, 11 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000fcfcfcfcfcfcfcfcccccccccccccccccffffffff33333333ffffffff33333333ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff0055005500550055005500550055005500
  | 4, 12 => 0xfffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fffafffafffafffafffafffafffafffaeeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffffffffffffff0000fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00
  | 4, 13 => 0xfffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1003c0e0600050000400c0205c0050001003c0e0580050000401c0604c0050001401c0e0540050001401c0e04c0050000400c120440050400f0380d0000c60000400c0602c0050000400c0a0240050000401c060200050000401c060140050000400c02004005
  | 6, 0, 0 => 0x3003c0e0bc29001800010030a0270b80060002d0b00e0ac1e00180000c2a0841e0a40060000400c2809c26001800010030940e04c0060001401c0e078240018000100303c0e08c0060000400c220841e001800010030640604c0060000400c0a038130018000100303c0e0800060000400c0e07c1e001800010030741c06c006000100100f0381a001800010030640e04c006
  | 6, 0, 1 => 0x400c0f0383e0018000402d03c3c0ac0060000400c2a038130018000103d00c060dc00600003050060782400180000c0f0f02b0a40060000400c0e0ec1b001800010030e80e04c0060000400c19038390018000100303c0e0e0006000040183707836001800010030d40e020006000330100303c0e021800010030640e04c346000330100303c2b0c9800010070ac1e0c4006
  | 6, 0, 2 => 0x330100303c0e1398001340303c0e04c00600033010031300e12d800010031280e0200060000400c491202b001800010030640e0540060000400c0f038470018000100303c460380060000400c450182b001800010030640e1100060000400c130701b001800010030e80e10c0060004200c0f1040e0018000100303c0e1000060000403c07038130018000cc0403c3f0ac366
  | 6, 0, 3 => 0x401c060ac2e0018000100303c0604c006000330100303c0e15d8100100f038560000c70000400c0f038430018000402d03c0e154006000330100303c1d07180000c0f0201c0a40060000303c0e1542900180000c540382b0780060000314c0e0ac1e00180000c0f038520a4006000040381306c360018000100303c0e1440060000400c0f038130018001400303c0e0204f6
  | 6, 0, 4 => 0x400c220381e1858000100303c0e1100060004200c0f1801c0018000100303c0e0580060000400c0217c1e00180001003018371780060000303c0e174290018000105c16c0e04c0060000400c0e0ac1b1658101680303c0e0ac0070000400c0e0681b0018000100303c1204c00600033050070382b07980003c0e020360a40060000400c0f038241658000100303c5804c006
  | 6, 0, 5 => 0x400c0e0ac6e0018000100303c6d1100060000400c0609c6c001800010031ac6a0ac0060000400c190f02b001800010031a4270780060001401c0e0ac680018000cc0403c0e04c3660000400c0f03867001800010300640e0bc0060000400c0f1980e0018000cc03050060ac1e600003194640ac1e0018000cc0400c0f04c1c60000400c0f0386300180001003130620ac006
  | 6, 0, 6 => 0x33010030a0270798000100303c0e04c5960000400c2809c750018000107403c0e0bc0060000400c190201c001800010030640e1540060000403c0e0ac1e1cd80000c140182b1a0006000330100303c0e06980000c0e04c1b0a40060000400c0e1c81b001800010031c4020ac0060000400c0e1c01b00180005007038370780060001000c0f038700018000cc0400c021bc1e6
  | 6, 0, 7 => 0x400c2809c68001800010030e80e1540060000303c7d0386c00180000c7c0182b07800600033010031300e021800010030640e1740060000400c7b03808001800010031e80e02000600003050060dc1e00180001019038080d8006000041e40f1e0130018000500e0ac1e1dc0060000400c3a0f02b0018000100303c3c0200060007600c0f03860001800010030d40e0ac596
  | 6, 0, 8 => 0x400c2a038840018000100303c0e20c0060408203c0e0ac00031c100b40f0382b0008170000400c3f0ac1b0018000cc0303c0e04c2960000400c0f0201c0018000100303c0e1540060000400c4c038130018000cc0400c0f0387260000400c0f0385200180000c0f2002b0780060000400c0f0fc240018000400f0380d07800600033010030a80e1b18001fc0303c0e1f8006
  | 6, 0, 9 => 0x400c060dc0003180400c0f2302b1a00070000400c0f0381800180400c0f1b40e1380070008b00c0f038600018000100303c0e2280060000400c0f1381c0018001340303c0e2280060008900c0f0386000180001003220020ac0060000400c0f038870018000100303c0e2180060000400c0f0084400180001003038132140060000400c0f0a013001800050070382b1b0006
  | 6, 0, 10 => 0x3050020ac680018000100f0741c0d80060000400c0f2580e00180000c19038080a40060000400c2a2541e0018000100303c94070006000330100303c620ad800010030381d06c0060000400c93038920018000100f0384e0d80060000400c910ac1e001800010030640e2400060000400c8f0841e001800010032380e0200060000400c0f0388d00180000c140182b1b0006
  | 6, 0, 11 => 0x400c0f0f02b1658000100303c3b0700060000400c0f1b4132798000100303c0e0040060000400c0f27409001800010032700e0ac0060000400c0f0389b001800010060ac1e1dc0060000400c8e0384e0018000cc0400c0e0201b60000400c270789a001800050070ac1e0700060000400c060dc1e0018002640400c2a0840060000400c0f2600800180000c0f0382b25c006
  | 6, 0, 12 => 0x306414038080018000100303c0e2a40060000400ca8038130018000cc0400c190381360000400c0f038a70018000100303c0e298a560000403c0e0ec36001800010030381306c0060000400ca4008130018000100328c0e0ac0060000400c0e11c1b0018000f41401c0e0ac0060000400c2809c6c0018002880303c0e2840060000400c0e020a00018000100327c0e020006
  | 6, 0, 13 => 0x400cae0386c001800010021bc1e0d8006000032a8140182b001800010030383906c0060000400c0f0681c0018000100303c0e12c0060001003c0e2b41e0018000f403050060ac006000330100303c0e07580000c0f038080a40060000400c0e1b0ac0018000100303c0e2ac006000140182b078360018000100327c6a0ac0060000400c0f038551658002a81401c0e0ac006
  | 6, 0, 14 => 0x40f4030a0270018000100303c0e2d0006000330100303c0e11d8000101901c0e0140060000403c0e0ac361658000102809c1e0d80060000403c0e0683600180001003018372cc0060000400cb2038080018000100303c0e2c4006000040f4030086f0018000100f038b00780060000303c0e138290018000cc0400c0e0ec1b60000400caf0386c0018000100303c2b070596
  | 6, 0, 15 => 0x403c0e1c8360018000100303c0e2e80060000400c37078310018000103d01c060ac006000b903c0e0ac1e0018000cc0400c0f0383960000303c13070290018000102a0386c0d80060000400c0f1c81c0018000101901c0e0200060000303c0e180b8001800010030a01e2dc0060007f00c0f0381300180000c140182b1780060000400c06078b600180001003018372d4006
  | 6, 1, 0 => 0x400c060dc2e0018000402d03c0e0ac5960000400c190741c00180000c0f0381a0a40060000403c0e2fc360018000100303cbe0700060000400c190384e001800010030f02b06c006000102f40f0382b0018002f0070382b0780060000400c280dc1e001800010030081e2ec0060000400c0f0f024001800010030640e02c006000040c00e0bc1b0018000cc0400c4c1882b6
  | 6, 1, 1 => 0x330100303c3c0ad8000100303c0e1380060000400c0630c1e001800010031300e12c00600042010030a80e0018000cc040c00f0382f60000403c3f0ac360018000100303c0e02c0060000400c220386c0018000cc0400c2a0841e60000400c061bc1e0018000100303c0e3080060000400cc103813001800010030385506c006000040c00f038c00018000100f01c0e020006
  | 6, 1, 2 => 0x3050060ac00031800050070382b07800600033010030fc2b06d800010030d40e1540060000403c0e074360018000cc0400c0f0385560000400c0f038c80018000cc0400c0f038c760000400c0f038940018000100303c0e078c66000330100303c3f0918000100303c0e3140060000400c0f03857001800050070382b0000c60000400c0f3101e001800010030d43c0ac006
  | 6, 1, 3 => 0x330100303c3b071800010030640e1c80060000400c0f038cf001800010030381e3380060000400c0f0e41c0018000cc0400c060dc1e60000400c2809c00031800010030e80e0ac5960000400c0f038cd001800040cc0382b0780060000400c0e0accb0018000100303c0e32800600003050060ac1e0018000100303c470700060001401c060ac1e001800010030382b078c96
  | 6, 1, 4 => 0x400c0f038720018000100303c0e3500060001034c0f0382b0018000cc0400c0f0384b600003050060acb30018002880303c0e1800060000400caf0841e0018000100303cd207000600003050d10ac1e001800010032b8210780060000400c060dc680018000cc0403c0e0ec3660001401c0e0acb30018000100303c2b078d060100303c0e03400031c00010030841e2b0006
  | 6, 1, 5 => 0x10030e8d90ac0060000400c020dc680018000100323c0e1b00060000400c060dc6c001800010031a4370780060000400c0f1541c001800050070382b0b80060000400cd82602b001800010030640e0740060000400c0f038be0018000100335c3707800600003050450382b001800010030642b070d660000400c0f354080018000100303c3c154006
  | 7, 0, 0 => 0x400c0f038e60780070000400ce503c0e0ac007000330100303c0e0fc2b7000e400ce30382b1a000700099010e203c0e0ace170000400c0e3801e06c0070000437c0e0ac1e3780070009903c0e0ac360a400700004064060ac1e0d800700000010030640e04c0060000403c0e3742b0d80070000400c0f1b41e0909e70000400c0e3706c06c0070000400c0f038db0900070000403c2b07036368007000040f4030640e0ac007
  | 7, 0, 1 => 0x400c0f0382b2fc0070000400c3a0ac1e0700070000403c0e0acea0d80070000400c0e36c2b06c0070000400c0f038a604c007000030500e0ac1e280007000040f403064060ac007000990100303c0e0dc0070000400c0f038ad078007000043a40303c0e0ac0070000400c0f0201e0700070000400c0f038550780070000400c190ac1e0703470000400c0f038372d40070000400c0e0ace806c0070000439c0303c0e020007
  | 7, 0, 2 => 0x400ca40081e0900070100316c0e3d42b0780080000400c2a0ac1e0700070000400c0e09c6c06c007000043d00f0382b3cc0070000400caa0640e0ac0070000400c0f038f20780070000303c0e0ac293c40070000400c0e0acf0280007000043bc0303c0e0ac0070000400c0f0381e2d80070000400c0f0382b3b80070000400c6d0ac1e06c9e7000ed0100303c0e0200070000403c0e0ac36000ec70000400ceb03c0e090007
  | 7, 0, 3 => 0x403c0e0201e0d80070000400c0f0382b3f000700033010030640e078247000040640e0ac1e0d83470000400ceb0382b06c0070000400c0f0382f3ec007000041705b0382b1b0007000fa0100303c0e090007000f900c0f190f807800700033010030382b0788570000400c0e0782406c0070000403c070ac1e070007000000100303c0e0740060000303c0e0acf70a40070000303cf60382b0a4007000330100303c280ac1e7
  | 7, 0, 4 => 0x403c1e0901c0d8007000040e80e0ac1e0d8007000100104a0382b0780070000400c19038370b8007001040100303c0e0ac0070000400c0f039031b00070000303c0e0ad020a4007000103e80303c0e0ac0070000400ca80381e0900070000303c0e4046c0a400700099010031ac0e0ac007000044000303c0e0ac007000330100303c0e3fc247000043f81901c0e0ac007000fd0100303c0e0ac0070000400c0f1b4f8078007
  | 7, 0, 5 => 0x400c0f0382b4340070000400c0f1040e1b0007000bc00c190382b0780070000303c0e4301e0a40070000442c0303c0e0ac0070004d00c0f0ac1e0700070000400c0f0382b4280070000400c0f03909078007000040f40303c0e020007000040f4030640e0ac3470000400c0f039080780070000400c0f0ac1c41c007000044190503c0e0ac0070000400c192602b0780070000403c0e0ac360000c70000400c0f038130b8007
  | 7, 0, 6 => 0x400c0f03827000ec7000330100303c2b1b01c70000403c0e0ad140d80070000400c0f0385d078007000043d00303c0e0900070000444c0303c0e0ac007000040f40303c24070007000000cc0400c0f0380860000400c0f03912078617000040f4030e80e0ac0070000400c0f03808090007000fa010030382b06c00700004444031240e0ac007000044410f0382b0780070000400d0e038271b0007000040a80e0ac1e0d8007
  | 7, 0, 7 => 0x11d0100303c0e04c0070000403c0e0ac3641c007000040f4030ac1c06c0070000400c0e0ac0806c0070000400c0e0ac1e4700070000400c190391b0780070000400c190386f078007000044680303c0e0ac007000044640303c0e0ac007000330111800c0f0382b7000040f4030a80e0ac0070000400c0f45c0e04c007000040ac1e0701b0d8007000990100303c0e1580070000400c0f0ac684580070000400c0f0382b454007
  | 7, 0, 8 => 0x303c0e0ad240a40070000448c190382f078007000330100f0382b1b03670000400c0f0ac68488007000040f40f038240d80070000403d210841e0d8007000ed00c0f038601b00070000400c4a0382b0b80070000400c0f0381e4800070000400c0f0380847c007000044780303c0e06800700099010033040e0ac0070011d010030d40e0ac0070003300c0f0382b1a0297000043d0030382b06c007000334740400c0f0382b7
  | 7, 0, 9 => 0x100303c0e04c006000330100303c0e0900c7000044b00303c0e0ac0070000400c0e0ac68214007000030640e0ac290000c70000400c1903c0e020007000040f40303d210840070000400d2b0ac1e4a80070000303d290ac1e0a40070000400c190acb30700070000400c190382f1b00070000400c0f4a0210780070000449c0303c0e0ac0070000400c0f039261b0007000000100303c0e11c0060000400c0f038ff494007
  | 7, 0, 10 => 0x44cc0f0381e0900070000400d320382b078007000330100303c0e3801e7000420100303c0e0900070000400c0f038e04c40070001901c0e0ac1e0a4007000044c00e0ac1e0d80070000400c190182b1780070000400c0f0392f078007000044b8190382b0780070000303c2b0b81c0a4007000040f40e0ac1b0d80070000400c19038680900070000400c0f008560780070012d00c0f038600780070000403c060ac1e0d8007
  | 7, 0, 11 => 0x303c0e0ac1e4e8007000330100303c0e36c2b7000040640e0acb30d8007000a20100303c0e0200070000303c0e1a82b0a40070000400d390382b07800700033010030382b06c0c7000041705b0ac1e0700070000400c19038c30780070000303c0e0ac290013870000400c1903937078007000034d80f0382b0a40070000303c0e1b0240a4007000040f40303c060ac0070000400c0f0382b4d40070000400c0f038134d0007
  | 7, 0, 12 => 0xf0382b0b8360a40070000400c0f0391b0000c7000030382b1b01b0a40070000400ceb03c0e11c007000f903c640ac1e0d8007000330100303c0e09c6c70000403c0e0ac840d80070000400c0f0386f0000c7000044780303c020ac0070000400c0f038130009e700042010030382b06c0070000400c0e0ac1e4f0007000044600303c0e0e40070000400c190382b04c0070000303c0e0ad3b0a400700099010030642b070007
  | 7, 0, 13 => 0x400c0f038370b800700033010033ac0f0382b70000400c0e0aca00000c70000400c9f0382b0000c70000400c0f4fc0e0ac0070000448c0303c0e020007000330100303c0e0782470000400c0f038750900070000303c0e0acff0a40070000400d0e09c1e0700070000400c0f03931090007000100b4190382b078007000990100303c3c0ac0070000400d3e03c0e04c007000030640e0ac1e0a40070013d010030640e0ac007
  | 7, 0, 14 => 0x400c0e0ac7506c0070005000c0f038e00784f70000400c0e04c1e06c0070000400c0f50c0e0ac007000100100f038560780070000400c0e0ad3106c0070000403c0e0ad420d800700099010190382b0d80070000400c0f1806c0700070000400c0f0382b0740070000400d410082b0780070003301003290020ac1e70000448c0f0382f0000c70000303d400381e0a40070000400c2a0381e000617000f90f40303c640ac007
  | 7, 0, 15 => 0x7f00c0f0381e090007000a20100303c0e0ac007000ed00c0f1801e0700070000400c0e0ac1e214a070000400c0f5202b070007000044380e09c1e0d80070000400d470382b0780070000400c190382b518007000000100303c0e0e4006000333e80400c0f0382b70000400c0f5140e1b000700099010031e80e0ac0070000f0382b0d8295100070000400ce30082b1a000700033010030382b0781b7000990100303c0e3e0007
  | 7, 1, 0 => 0x400c0f038e01a0007001500cc0400c0f0ac1c7000000cc0400c0f0383b6000040f4034380e09c0070000400c0f0394f0900070000400c4a0381e0900070000400c0f038245380070000400c0f038272100070000400c0f0ad4d0700070000400c0f0394c1b0007000330100f0ac1e0703670000400c0f0391b0780070000400c0f0394b3cc0070000400c0f0386c5280070000400c0f038240014970000400c0f0386f078007
  | 7, 1, 1 => 0x400d510381e090007000330103d00c0f0ac1c7000000100303c0e1100060000400c0e00837078007000100111e03c0e0ac0070005000c0f0381e0904f70000403c0e1806c0d8007000330100303c0e0ac0870000400c0e0ac1e2800070000400c9f0382b07800700003064140382b0000c7000990100303c0e1540070000400c190382b3dc007000332640400c4c0382b70000400c193d80e0ac0070000400c0f039370000c7
  | 7, 1, 2 => 0x400d570381e090007000ed03c0e1801e0d80070000400c0f038560b80070000400c0e0ad4f06c00700019050070382b078007000042f40303c0e0ac0070000400c0f038243cc0070000400c220382b0780070000400c0f039375580070000303c0e0201e0a40070007f00c0e0ac1e06c0070000400c0f3600e04c0070000400c0f0382b5540070009900c0f039540900070000400d530382b0780070000400c0f0382b548007
  | 7, 1, 3 => 0xed0f40303c0e180007001500cc0403c0e0ac3670009900c0e0ad5406c0070000400c0f0395e0780070000400c0f038680900070000400c0f0381e5740070000400d5c03c0e0ac0070000400d5b03c0e0ac0070005000c0e0ac1e06c4f7000040f40303c0e5680070000400c0f0395907800700099010030382406c0070000400c060ac1e280007000100b40f0382b0000c7000100b43a0382b078007001580100303c0e04c007
  | 7, 1, 4 => 0x3064140382b0780070000403c0e0ac360008170000400c0f038c30780070000400c0f0382b11c0070000400c0e5901e2800070000400c0f039370780070000400c0e0ac1e58c0070000400d62038271b00070000400d610382b0780070000403c0e0ad600d8007000330103d03c0e0ac3670015f0100303c0e04c0070000400c0e0ac1b3cc0070000400d0e0381e2dc0070000f01c0e0ac1e0a40070000400c0f038fb090007
  | 7, 1, 5 => 0x13d0100303c0e0ac0070000400c0f03967078007000f900c9f1902b0780070000400c191b40e0ac0c70000303c0e0ac2941c0070000400d3e039560900070000400c0f0382b04c0070000400c0e0acfb06c0070000400c190382b3c0007000990100303c2b0700070000f0381e090360a40070000400c0e0ac6806c0070000403c0e0acb30d80070000400c0f0386c5980070000400c0f0382b594007000100100303c0e04c007
  | 7, 1, 6 => 0x400c0f5141e5b40070016c0100303c0e0ac0070000e0ac1e06c360a40070000400c0f0396b078007000044403d03c0e0ac0070000400c0f0396a090007000990100303c0e5a40070000400c0f0386f5080070000400c195a00e0780070000403c2b1a01c0d800700003064140182b078007000331080400c0f0382b7000f90100303c0e0200070003d00c0f038240a4007000420100303c0e04c0070000400c0e0ac1e280347
  | 7, 1, 7 => 0x40f40303c0e0ac59700033010030640e0dc1e70000400c0e0ad6a06c007000045cc0303c0e0ac0070000400c0e0ac6c214007000045c80303cdb0ac0070000400c0f0ac1c0017170000400c190ac2e0700070000400c0f1b4680900070000400c0f0381e5c00070003d00c0e0ac1b0a40070000400c0e0dc1e06c007000990100f0382b0d80070000403c0e0ad6f3cc007000040f40303c0e5b80070004200c0f03860078007
  | 7, 1, 8 => 0x400c0f0382b3dc007001760100303c0e04c007000e438c0e0ac1e0d80070000400c6d0ac6806c0070000400c0f0386002000700003064140382b078347001750100303c0e0ac0070000303c0e0ac1e5d00070000400c190386a0ac0070000400c0f4840e04c0070000400d360640e0ac0070000400c0f038080a40070000400c190386c0900070000400c0f0382b5180070402d03c0e0ac1e0009e8000330100303c0e04c1e7
  | 7, 1, 9 => 0x400c190382b3fc0070000403c0e0ad7b0d80070000400c0f0382b0e40070013d0100303c6d0ac0070000400c190397a07800700099010032380e0ac0070000400d79038270780070000400c0f03808084007000040640e0ac2e0d8007040f900c0f0382b0000c80000400d0e038370780070000303c0e0ac840a40070000303c140382b0000c7000f90100303c6a0ac007000330100303d780381e70000400c0f0382b5dc007
  | 7, 1, 10 => 0x400c19038dd0ac007000330100303c0e0ac3b700033010031280e0ac1e7000044140f0381e090007001800100303c0e0ac0070000400d7f03c0e04c0070003d03c0e0ad6f0a40070011d0100303c3c0ac007000331fc0303c0e0ac1e70000400c0e0ac1e5f80070000f050070382b0780070000400c0f0397d0900070000400c0f0841e5f000700000010030a8210780060000400cb20382b078007000e40f40338c0e0ac007
  | 7, 1, 11 => 0x1850100303c0e0ac007000330100303c0e0acf37000990100303c980ac007000044780303c0e0900070000400c0f0386c6100070009900c0f038135500070000400c0f0382b110007000332640400c0f0382470000400d830382b078007001820100303c0e0ac0070000400c0e1581e06c0070009900c190382b0a40070000400c0f039810ac0070000400d3e3600e0ac007000000103003c0e0bc0060000400c0f03813044007
  | 7, 1, 12 => 0x400c0f039890780070000400c19038371a00070000400d2b0ac6806c007000332640400c0e0ac1b7000040640e0ac363680070000400c0f0382b3c000700099010030381306c007000000100303c3c0ac0060000400c0f039880900070000400c0f0ac1e61c007000330100303c0e04c0070000400c0e0acb3280007000044140e0ac1e06c0070000400c4c0ac1e0700070000400c190382b3a80070000400c0f0386f618007
  | 7, 1, 13 => 0x400c191300e0ac1e70000400c1907824070007000041300e0ac1e0d80070000400c0f0398a078007000990100303c0e46c0070000400c2b0781c2140070011d0100303c0e1540070000400c1903808078007000990100303c0e1bc0070000400c0f038e01b00070000303c140182b0780070000400c0f2740e04c0070000400c0f38c0e02000700004478030382b06c0070000400c0e0b82406c0070000400c0f038131a0007
  | 7, 1, 14 => 0x403c280ac1e0d8007000046380e0ac1e280007000330f40303c0e0ac297000330100303c0e0dc1e70000400d8d0ac1e280007000040f4031300e0ac007000043880303c0e02000700003064140382b2cc0070000400c0f6302b0780070000400c0f038f83a0007000040f40303c0e1c80070000400d8b0182b07800700099010030382b280007000990100327c0e0ac0070003303c0e0ac1e0d82970000400c0f3fc24070007
  | 7, 1, 15 => 0x44600303c2b070007000040f40303c280ac0070000400c0e0ac1e648007000040640e078240d8007000990100303c0e5780070000403c0e0bc1e6440070000400c0f038f86400070000400c190382b078857000040382b078850d80070000400d8f03c0e0ac0070000400c4a0382b1a0007000330100303c0e0ad6a7000000100303c08070006000000100303c0e1540060000400c190182b0000c70000400c0f0386c090007
  | 7, 2, 0 => 0x40f4030640e0900070000400c1948421078007000990100303c0e4dc0070000400c0f0397a07800700003654190382b0780070000403c0e0ac2e0d80070000400c0e0ac6c06c0070000400c7a0381e090007000040f4030382b2140070000400c0f3a8240700070000400c0f0086f0780070000400c0f1b40e0200070000400c190382b41c0070000400d940382b078007001930100303c0e0ac0070000403c0e3fc240d8007
  | 7, 2, 1 => 0x400c0f6680e1b00070000400c0e0ac856640070000400c0f0382b66000700033010031300e0782470000403c2b1b01c0d80070000400c2b3a81c06c007000040f40303c0e65c007000000100f038080d80060000400ca403c0e0200070000400c0f0386053c007000990100303c0e3706170000400c0f0382b6580070009900c190500e0ac0070000400c0f0382b3fc0070000400c020ac271a00070011d0100303c2b070007
  | 7, 2, 2 => 0x400c0f008680900070000400c0f038135bc007000330100303c0e1581e70000400c0f038441a00070000403c0e0ac365100070000400c0f0901c0000c70000400c0e0ac1e6780070000400c3a0382b0000c7000330100303c0e6742b70000400c0f0a027078007000102080f0382b0780070000400d9c0382b0780070000400ccc0382b0780070000400c1966c2b0780070000400c190182b0780070000400c0f038080000c7
  | 7, 2, 3 => 0x400c0f0391f0900c70000400c0f039a10900070000400c0f1b46a0ac0070000400c0f0382b6800070000400c19039640780070000400c0f3801e0700070000400c0f0ad9f0700070000400c2a0382b0000c70000f0382b1a0360a40070000400c0f3706c0700070011d0100f0382b0d8007000040f40303cd50ac0070000400c2a0ac210780070000400c0f038130240070000400c2c0382b0780070000400c0f03808558007
  | 7, 2, 4 => 0x303c0e0ad7b0a4007000330100303c0e0b82470000403c0e090360000c70000303c0e0ac290017170000400c0f50421078007000f900c191902b07800700033011a200c0f0382b70000400c0f038080004f70100303c6d038e0078008000332640400c0f038137000100100f0391b0780070000400c020ac6806c0070000400c2b0701b0000c7000040c00f0382b0bc0070000400c0f038371a00070000400d210386c06c007
  | 7, 2, 5 => 0x400c0f078240700070000400c3a0382b0780070000400c190ac1e6a40070000400c0f0381e6a06170000403c0e0ac3669c0070000403c0e3706c0d80070000400c0e0ad1f06c0c70000400c0f0384e0000c70000400c0f09c6c0700070000400c0e0ac1e698007000040640e0ac1e694007000100100303c3c0ac0070000400da40381e5280070000400c0e68c1e06c0070000400c0f03808078007000330111e00c0f0382b7
  | 7, 2, 6 => 0x46b00303c0e0ac0070000400c0f038130700070000400c190182b07834700033010030382b0b81b70000303c140382b2cc0070000400d210a821078007000040382b06c360000c70000400c2a0382b0780070000400c0f03915090007000100100f0382f1b00070000403c0e0ace80d80070000400ceb03c2b0700070000400c4a038560780070000403c0e3801e0d80070000400c0f6ac210780070000400daa0382b078007
  | 7, 2, 7 => 0xcc0400c0f0fc2b60000400c0f0a80e1b00070000400c0f0382b6b80070000403c0e078240d8007000040f40303c6d0ac9e700033010030642b0781c70000400c0f0391b0b8007000fa0100303c2b0700070000403c0e09c6c0d80070000400c0f0386f0b80070000400c8e038240000c7000030500e0182b0780070000400c2b0781c06c0070000403c6d0ac1e0d89e70000001003018370780060000400c0f039ad090007
  | 7, 2, 8 => 0x400c19038371b0007000040f40303c0e090007000046d00303c0e0ac007000046cc0f0381e6c80070000449c0303c0e090007000100100303c0e154007000046c40303c0e0ac0073e80400c0f1b40e0ac0080000400c0f039b00900070000400c0e0ac2e280007001500100303c0e0900070000400c0f0384e0780070000400c0e0adad06c0070000400c0f0382b41c0070000400c0f038561a00070000400daf03c0e04c007
  | 7, 2, 9 => 0x400c196e40e0ac007000046e00303c0e0ac0070000400c0e0adb006c007000040f403290020ac00700033010190382b07836700150010030382b06c007000fa0100f0382b0d80070000400c0e0ac1e6dc0070000400c0f0382b6d8007000040382b0781b0d80070000400c190381e6d40070000400c0f0ac080700070000400c0f0382b1540070000448c0f0382f0b800700004290020ac1e0d80070000400c0f038131b0007
  | 7, 2, 10 => 0x46f4070382b0780070000400c0f039bc0900070000400c0f039370b8007000040f4032a00e0ac007000041700303c0e0200070000400c0f0386c2dc0070000400c0f0382f408007000330103d00c190382b700000010030381306c006000041705b0382b0000c70000400c0f039bb0ac0070000400c0f0ac1e6e80070000400c8e0381e090007000040f4030382b06c007000330100303c2b3a81c7000042a00e0ac1e0d8007
  | 7, 2, 11 => 0x4440190382b078007000fa010032380e0ac0070000303c0e0ac1e7044f7000990101901c0e0ac0070000400c4a0382b1b00070000400d0e038270000c7000047005b0382b0780070000400c0e0ac1b6640070000400c0f6fc1e090007000043d00f0382b0d80070000400c0f03964078007000040f40f0ac1c0d80070000403c0e0ac080d80070000400c19039be078007000030505b0382b07800700003064140382b0b8007
  | 7, 2, 12 => 0x400c0f0390104c0070000400c190182b2cc0070000403c0e0ac1e6940070000400c0f0386c6c80070000400c190ac68070007000330100303c020ac6870000400c0f0382b7080070400400c0f0382b000ec80000400c0f2601e0900070000400c0e0a0270780070000400c0f038dc020007000100b40f0382b0b80070000400c0f03802020007000330100303c2b0700c70000400c0f038132fc007000330100303d210386c7
  | 7, 2, 13 => 0x330100f0382b0d80c7001c50100303c0e0ac0070000400c0f0380809c0070000403c780ac1e7100070000400c980ac1e06c0070000403c0e0ac36001c370000400cd303c0e0ac0070000400c0f038080003470000400c0f039480200070000400c9f0382b3a0007000040c00303c0e180007000043880303c0e0ad71700033010030381e0901b70000400c0f0ac1e6a4007000420100303c2b0700070000000c0f038080a4006
  | 7, 2, 14 => 0x400ca40086f078007000e40100303c0e020007000420100f0382b0d8007000330100303c2b0781c7000990100303d400380070000400c0e07824280007001c900ce30382b0780070000400c8e039c80000c70000400c0f0382b71c0070000400c190dc1e070007000040640e0ac680d80070011d0402d03c0e0ac00700004638190382b078007000990100303c0e7180070000400d0e038270780070000400c196342b078007
  | 7, 2, 15 => 0x403c0e0ac750d80070000448c0e0bc1e06c0070000303c0e3801e0a4007000040640e0dc1e0d80070000400c0f0381e6d40070000400c8f0382b078007000420100303c0e3700070000400c0f0381e56800700004730190382b0780070000400c0f038371b00070000400c060ac370780070000400c0f03824001cb70000400c2a0382b5800070000400c0e1bc1e06c0070000400c0f0381e7280070000f0382b1b0360a4007
  | 7, 3, 0 => 0x303c0e36c2b0a40070000400c4a0ac1e0700070000400c8e039c8078007000040f4030640e0dc00700003064140381e090007000990100303c0e0200070000400c0f0380806c007001cf0100f0382b0d80070000400c7a038370780070000400c0f0381e7380070000400c0f6e40e0ac0070000303c0e0ace80a40070000400c0e0bc6c06c0070000400c0e0ac1b001cb7000330100f0382b0783670000400dcd03827078007
  | 7, 3, 1 => 0x400c0e3701e06c617000990100f01c0e0ac007000100b40f0381e0900070000400c0e4dc1e06c0070100303c0e2302b0780080000400c0f039d10780070000303c140382b0b80070000400c0f0385f0780070005000c0f0ac1e0704f7000420100303c0e09c0070000400c0f03808000617000040f4030d40e0ac0070000400c0e1a02406c00700004050070382b078007000330103d00c0f0382b70000400c0f039d01b0007
  | 7, 3, 2 => 0x400c0f038271d40070000400c0f0396e0780070000400c0e7401e7500070000400c0f03808001717000760100303c0e0ac0070000400c0f0382f000ec70000400ce30182b0780070000400c0f038561b0007000041280e0ac1e0d80070000400c190ac1e0c4007001d30100303c0e0900070000400c0f45c680900070000400d0e03c0e0200070000400dd20ac1e0700070000400d570ac1e0700070000400d8f1300e0ac007
  | 7, 3, 3 => 0xf0ac1e070360a40070000400c0f0382b75c0070000400c140182b0780070000400c0e0add606c007000030500e0082b0780070000400c0f03864020007001d3010030382b06c0070000400d170ac6806c0070000400c0f038ff1b0007000991340303c0e0ac007000fa00c0f0382b0a40070000400c0f0381e754007000100b40e0ac1e06c0070000400c0f0381a0780070005003c0e0ac1e0d84f7000ed00c0f03860210007
  | 7, 3, 4 => 0x403c0e0acfb0d80070003d00c0f0ac1c0a40070000400c0f0dc1e0700070000400c0f038f70900070000303c0e0ac080a40070000400c0f3d80e0900070000403c0e0ac680d8007000046380f0382b0780070000400c0f038c01b00070000400c190a02b0780070000400c0f038dd1b00070000400c0f0382b768007000330100303c980ac1e70000400c0f6342b0780070000400c0f039d91b00070000400c0f039d8078007
  | 7, 3, 5 => 0x403c0e0dc1e0d800700033010030382b078a07000330100303dde0382b7000990100303c580ac007000040c00f0382f1b0007000044f80e0ad560d80070000400c0e0acf706c0070000400cf60382b06c0070000400c0f039dd090007000330100303c0e1bc1e7000041e40303c0e0200070000400c0f039020900070000400c0f039121b00070000400c19038ff090007000047700303c0e0ac0070000400c0f039db1b0007
  | 7, 3, 6 => 0x330100303c0e0bc6c70000303c140381e0900070000400c0f7902b1a00070000400de303837078007000330112303c0e0bc1e7000047880303c0e0ad7170000303c0e0ac2978400700004460030640e0ac0070000403c0e0ad6a0d80070000400c190182b0b8007000047800f0382f0780070000400c0e0ad0206c0070000400c7103c0e0ac0070000400c0e4046c06c0070000400c190ac6c0700070000400c0f039df1b0007
  | 7, 3, 7 => 0x400400c0f0382b0008180000400c0f4a41e0900070003300c190500e0ac1e7000330100303c0e4dc1e70000400c0e0ac850000c7000030500e0ac1e06c007000040640e0ac6c0d80070000400d62038270780070000400c0e0ade606c0070004200c0f0382b0a4007000330100303c0e1a02470000400c0f1581e0700070000403c6d0ac680d80070011d010030640e0ac0070000400c0f038273ec0070000400c0f0382b794007
  | 7, 3, 8 => 0x1038c5b0382b0780070000400c0f038240013870000400c2a0382b0b80070000400d290ac1e06c0070000400c0f0386f1a0007000330402d03c0e0ac1e70000403c0e1581e0d80070000400d680381e06c007000044780303c2b0700070000400c0f0b8240700070000400c3a0382b0b80070000400c0f0381e1c8007000990100303c1307000700033010030382b1a01b70000400c7a1a42b0780070000400c19038240000c7
  | 7, 3, 9 => 0x400c190381e090007000044780f0382b0d80070000403c0e0b8240d80070000400c0e1b02406c007000890100303c0e0ac0070000448c0f0382f1a00070000400c19038271b00070000303c0e0adea0a40070000400c0e0ac1e2140070000400c0e09c1e7a4007000990100f038130d80070000400c0e0ade806c0070000400c0f0393b0900070000400c2b0b81c06c0070000400c0e0ac682800070000400c0f0ac1e79c007
  | 7, 3, 10 => 0x400c0e0acff06c007000330100303c0e0acf770000400c0e0dc1e280007000330100303cf60382b70000400c190181e090007000040382b0b81b0d80070000400c0f038dd090007000031280e0ac1e0a40070000400c0e0ad3b06c0070000400c0f0adec0700070000400c0f039970780070008b0100303c0e0ac0070000400c0f038ff0900070000400c0f0381e7ac0070011d010030e80e0ac0070000400c0e0ac1b001387
  | 7, 3, 11 => 0x403c0e090363680070011d0100303c0e0ac0070000400c7a0ac1e0700070000400c0f038db0200070000400c19039ee0ac1e70000400c0e3742b06c0070000400c0f03824000ec7000040642b0781c0d8007000ed010030a80e0780070000355c0e0ac1e0a40070000400c0f038ea090007001ed00c0f0386007800700003064140382b1a00070000400c0f0394c078617000fa010030640e0ac0070000400c0f039371a0007
  | 7, 3, 12 => 0x400c0f038240000c7000000100303c0e1380060000400c3a0381e090007000040382b06c363680070003300c0f0500e0ac1e700033010031302b0781c70000306414038370780070000400c190381e0903470000400c0e0ac1b000ec70000403c0e0ac6c0d80070000400c0e0acea06c0070000400c0e7c41e06c0070000400c0f0382b7c00070000400d3e03937558007000047bc030640e0ac007000100b40f0382b1a0007
  | 7, 3, 13 => 0x400c1e0901c06c0070000400c0f0382b7d00070000400c0f68c1e070007000000100303c1d070006000330100303d680381e70000400c0f03914090007000041705b0382b0b80070000400c2a0381e0900070000400d0e0a0270780070000400c0f0382b69c0070000400c0f0acee070007000041e80e0ac1e0d80070000400c0f039f30ac0070000403c2b3a81c0d80070000416c0e0ac1e7c80070000403c0e3e01e0d8007
  | 7, 3, 14 => 0x403c020ac680d8007001f80100303c0e0ac00700042010030640e0ac007000330100303c2b0b81c70000403c2b070360000c70000400c0e0ad1406c0070000400c0f038271b00070000403d210386c0d80070000400c0f0382b7dc0070000400c060ac27078007000040f4031ec0e0ac0070000400d0e038270b8007000107d80f0382b078007000330104c0382b0783670000400c0f0382b7d40070000400c0e0ac1b0000c7
  | 7, 3, 15 => 0x400d210841e06c0070000400dfc0382b0780070000400c0e0ac1e06c0070000400c0f0181e0900070000400c0f0381e7ec00700000050070382b0780060000403c0e0ad1f0d80c70000400c7a038270780070000400c0e0ac1e215fa7000040381e0901b0d8007000330100363c0f0382b70000403c0e68c1e0d8007000330100303c0e1b0247000047e40303c0e0ac0070000400c0f3d42b1a00070000400c0f0381e090007
  | 7, 4, 0 => 0x330100303c0e3742b70000400c0f0adb0070007001500100303c2b070007000000100303c0e0ec0060000400c19038b30900070000400c060ac1e06c0070000400c0f0386f1b00070000403c2b0781c0d8007000330100303c0e0acff7000040f40f038080d80070000303c140382b1a0007000330100f0382b0b8367000fa0100303c0e0ac00700033010030382b1b01b7001040100f0382b0d80070000400c0f03808001fd7
  | 7, 4, 1 => 0x400c0e0ac1e8040070000000c140182b078006000330100303c0e0acea70000400c0e0ae000000c70000303c1403837078007000042380e0ac360000c70000400c0f0382b7fc0070011e00c0f0382b0a40070000400c0e0ac6c280007000f900c0f1901e0900070000403c0e0adad0d8007000047f91003c0e0ac0070003301003064060ac1e7000047bc0303c0e0ac0070000400c0f0ac1c000d67000043880303c0e04c007
  | 7, 4, 2 => 0x330100303c1e0901c700033010030e80e0ac1e700003064140382b1b00070000400c0f0382b1380070000400c19038370000c70000400c0f039371b00070000400c0f0382b8100070000400c0f0382b80c0070000400c020ac1e8080070000400c0f039420900070000400c0f0a821078007001500100f0382b0d8007000f900c640ac1e06c007000330100f0382b0d8da70000400c0f039c80000c7000041705b0381e090007
  | 7, 4, 3 => 0x400c0f0381341c007000330100f0381e090367000190382b078360a40070000400c190182b1a000700033010030ac1e0701b70011d0100303c0e0ac5970000400c0f039c8078007000100b40f0382b1b00070000400c0f0ac1d07000700000010030086f078006000420100303c0e0ac00700033010030a80e0ac1e70000400c0e0ac1e800007000042380e0ac1e0d80070000400c0f0382b8140070000400c0e0ad4206c007
  | 7, 4, 4 => 0x400c0f03824000817000000100303c0e0ac5960000400c2b0781c280007000040640e0ac1e1dc00700000010030a0270780060000400c190382b5a80070000400c350382b0780070000400c0f0381e8200070000400c0f03960090007000330100303d210841e70000403c980ac1e0d80070000400c19038370780070000400c0f0382b81c007001500cc0400c0f038247000048180e0ac1e06c0070000400c0f1bc1e070007
  | 7, 4, 5 => 0x400c0e0ac1b0008170000403c0e1bc1e0d80070000400c0e0ad6006c0070000400e0b0ac1e06c0070000400c0e7406c06c007000330100303c060ac1e7000990100303c0e3800070005a0100303c0e0ac0070000400c0f0ac1c001cb70000400c0f8281e0700070000400c19018370780070000400c0f0382b824007001500cc0400c0e0ac1b7000420100303d210380070000400c0f038b3090007000330100e0ac1e06c367
  | 7, 4, 6 => 0x400c19038560780070000400c0f039d70900070000400c2b1a01c06c0070000403c0e0ac36001cb7000040f40327c0e0ac0070000400c0f3701e0706170000400ca8039d107800700003064140ac1e0700070000400c0f4dc1e0700070000400c0f0382b0ec0070000400c2a0382b1a00070000400c0f03a0c078007000040382b078a00d80070000400c0e0acb306c0070000400c0f1a0240700070000400c3a0382b1a0007
  | 7, 4, 7 => 0x400c0f83c0e0780070000400c0e0ac2e2140070000403c0e4dc1e0d80070000400c0e0ac1e838007000330105c16c0e0ac1e70000400c0f0ac1e4589e70000303c140382b1b00070000400c0f03839078007000100b40f0ac1e0700070000400c0f038370000c70000403c0e1a0240d80070000400c0f0380d0780070000400c19038370783470000400c0f038e0834007000333e40303c640ac1e70000f0382b0d8290000c7
  | 7, 4, 8 => 0xf0382b078360a40070400400c190382b1a00080108200c0f0382b0000c8010030b40f0382b0008180000400e120082b07800700033010034380e09c1e70000400d0e038271d4007000040382b1a01b0d80070000400c190382e0900070000400c0f0382b8440070000400c0f0386c5f000700000010030a80e1b00060000403c0e3701e0d86170000400e100382b07800700099010030640e04c0070000400c0f0386c6a0007
  | 7, 4, 9 => 0x400e190e80e0ac0070000400c0f01837078007000048600303c0e1380070000400c0f0382b85c0070000400c0f03a161b00070000400c0f038560000c70000400c0f0acf70700070000400c1935c2b0780070000400c020ac6f078007000000100303c0e1c8006001d30100f0382b0d80070000403d170ac680d80070000400c0f038370780070000400c0f03a150900070000400e140382b0780070000400c0f03a131b0007
  | 7, 4, 10 => 0x400d0e038271a00070000400c190182b1b0007000330100363c4c0382b70000400c0f03a1f0780070000400c0f0399d0ac0070000400c190acea0700070000400c4c0381e0900070000400c19038372cc0070000400c0e0ac1e8780070000400c0f261370780070000400c280ac270780070000400c198742b078007000100100303c0e0ac5970000400c0f0382b8700070000400e1b0382b0780070011d8680303c0e0ac007
  | 7, 4, 11 => 0x400c0f0382e0900070000400c280ac1e06c0070000400c0e0ad568840070000400c190381e2d80070000400c0e0ac1e2b00070000400c190ac1c0000c70000400c0f4ac2b1a00070000400c194840e1b00070000400c19038372d40070000400c0f0381e2ec0070000400c0e078242140070000400c0f0381e8800070000400e1903c0e0ac0070000400c0f0a01e090007000330100303c2b1a01c70000400c0f03856078007
  | 7, 4, 12 => 0x400c0f0381e6122770011d0100303c0e0900070000400c0f038245100070000400c2a0382b1b00070000400c0e0ae268940070000400c0e0ae240000c7000044600303c0e0900070000400c0e0ac2e06c0070000400e230382b0780070000400c0f1b0240700070000400c3a0382b1b00070000400c0f038274080070400400c0f0382b3ec0080000400c0e3fc2406c0070000400c0f03a220780070000400c190082b1a0007
  | 7, 4, 13 => 0x400c0f038372cc0070000400c0e0ac1e8900070000400c0f6ac0e1b00070002d03c0e0ac1e8a40070000400c0f8a02b0780070011d010030382b06c0070000400c0e0ac1b5100070000400c0f5040e1b00070000400caf0382b0780070000400c0f039f009000700004460030382b06c0070000400c0f0382b7b0007000000100303c3f0ac0060000400c0f0acff0700070000400c190ac1e0700070000400c2b1b01c06c007
  | 7, 4, 14 => 0x400c0e0901b0000c70000400c0e018370780070000400c0f039d81a00070000400d210a80e1b00070400400c0f1b42b1a0008
  | 8, 0, 0 => 0xe400c0f0382b07829002000010034d80f0382b0780080000400c0f0382b0799100200000033010031300e0ac1e7000043880303c0e0ac000320000100303c0e0786c090008000ed0100303c0e0ac2e002000010034f80f0382b1b000800000010031ec0e0ac1e001c002640400c0f0382b000e180000303c0e0ac27078290020000122a00c0f0382b078008000990112300c0f0382b002000010030b40f0382b0b80080000400c0e0ac1e0701b002000000040f4030640e0ac007
  | 8, 0, 1 => 0x400c0f0382b07a2c002000010036900f0381e090008000000100303c0e0ad1f031c000100303c0e8ac2b0780080000400c0f0382b3fc1e0020000000400c0f0382b68400700000010030381e0901b001c000000400c0f039a30780070000400c0f1b40e0ac000320000100f0382b0782e0d80080000400c0e0ac1e1b01b0020000100303c6d0ac21078008000000100303c020ac68001c000100303c0e0ac56078008000000100303c2b07000031c000000400c0f4840e1b0007
  | 8, 0, 2 => 0x303c0e0ac1e0a400186000000040f40303c0e0200070000403c0e0ac1e0da2d0020000100303c5b0382b0000c80009900c0f0382b078290020000100f45c0e0ac1e0d8008000043880303c0e0ac1e002000000330100303c0e0ac2e7000000100f0382b0d800031c000100303c0e0ac2e0900080000400c0f038dd0ac1e002000010032900f0382b0000c80000303c0e0ac1e06c290020000100303d790382b078008000990100303c0e0ac130020000103d00c0f0382b0b8008
  | 8, 0, 3 => 0x10032380e0ac00031c0000d0e03c0e0ac1e0a4008002310100303c0e0ac1e002000474040f40303c0e0ac0080000400c0f0382b8c01e0020000000400c0f0382b6b40070000403c0e0ac1e0d8da0020000100303c6d0382b0780080000400c19038780ac1e0020000100303c0e4041e0900080000400c0f0382b4481e0020000100303c0e8bc2b078008000040f40303d170382b002000010038b80f0382b078008000000100303c2b0781c001c000100303c0e0addb078008
  | 8, 0, 4 => 0x100303c0e0adb0001c000400400c0f0382b1b0008000500100303c0e0ad310020000cc0400c0f0382b0bc1e8000005400400c0f0382b001c00010034f80f0ac1e0700080000400c2d03c0e07824002000010030640f0382b0b8008000000100f0382b07836001c000123400c0f0382b0780080000400c0f0381e61024002000010032900f0382b0780080000400c0e4042b0781b0020000100303e330382b078008000e400c0f38c0e0ac1e0020000100303c0e0ac1e8c8008
  | 8, 0, 5 => 0x44f80f0382b078360020000103d00c0f038db0ac00800000010032380e0ac1e001c000100f0382b078360009e8000990100303c0e0ac360020001080400c0f0382b1b00080000400c2d0382b0781b0020000105c00c190382b078008000330100303c0e0ac1e072000000000100303c0e04c006000ed0100303c0e078240020000100303c0e0ac1e8d4008000000103d00c0f0382b001c003e4990100303c0e0ac008000331400400c0f0382b07a0100100303c0e0ac21078009
  | 8, 0, 6 => 0x400c0f0382b07a02002000000330100303c0e0782470000000c190382b07829001c003e40400c0f0082b078008000040f40303c0e078240020000103d00d3e03c0e0ac0080000400e3603c0e0ac1e002000010030640e3702b0780080007900c0f0382b07829002000010030640e0082b078008000040f40303c0e0ac0027a0000100303c0e0ac1e41c008000040f61a00c0f0382b0020000100303d2b0382b078008000ed010030382b0781b0020000100303c0e3702b4ec008
  | 8, 0, 7 => 0x41700303c0e0ac000320000100303c0e47c1e090008000500100303c0e0ac680020007240400c0f0382b0780080000400c0f0382b0bc6800200000033010030382b0781b70000400c0e0ac1e0901b0020000100303c0e68c2b0780080000400ca403c0e0ad42002000010030640e0ac27078008000040f4030382b0781b0020000111e00c0f0382b1a00080000400c0f1300e0ac1e0020000000400c0f2602b078007000990100303c0e0ac210020000100303d210382b1b0008
  | 8, 0, 8 => 0x400c0f038dc0ac000320100100303c6d0382b078009000047000303c0e0ac1e002000010030382b47c1e06c0080000400c0f0382b8e01e0020000cc048dc0303c0e0ac1e800000010030382b078a0001c002640400c0f0382b001388000000100327c0e0ac1e001c00010034f80f2602b0780080000400c1903c0e078240020000400400c0f0ac1e070008000000100303c0e46c1e001c000100303c0e0ac1e214008000000100303c0e1bc1e001c00011b300c0f0381e090008
  | 8, 0, 9 => 0x44440303c0e0ac1e002000011e200c0f0382b078008000041700303c0e0ac1e0020000000400c0f038680900070000400c0f03a3a0ac1e0020001340400c0f0382b078008000100100f0382b078360020000123900c0f0382b0780080000403c0e0ac1e550360020002640400c190382b0780080000400c190382b0781b0020000100303c0e0bc21078008000000100303c0e0bc6c001c000000400c0f0382b001cb7000000112303c0e0bc1e001c000cc0400c0f039010ac1e8
  | 8, 0, 10 => 0x400c0f0381e090003860000000400c0e0ac6806c0070000400c0f4842b0781c0020000100303c0e0ac2e3dc0080000400ce316c0e0ac1e0020000000400c0f038dc0786170000000c190500e0ac1e001c00264043880303c0e0ac008000000100303c0e4dc1e001c0001003064070382b0780080000400c0f0382b09c00032000040040f40303c0e0ac00800033010030b40f0382b07a0000103d00c0f0382b5500080000400e3b03c0e0ac1e0020100100303c0e0ac1e0000c9
  | 8, 0, 11 => 0x2312640400c0f0382b002000010030382b0781b000e18000040f40303c490382b0020000100303c0e0ac2e0d8008000990100303c6d0382b0020000100303e3d0382b078008000000402d03c0e0ac1e001c008f00400c0f0382b078008000004f40400c0f0382b001c000100303c0e1801e1b0008000000100303c0e0ac13001c000100303c0e3702b078008000002640400c0f0ac1c001c003e40400c0f0382b0b8008000333b40400c0f0382b07a00001003438190382b078008
  | 8, 0, 12 => 0x330100303c0e0ac1e0920002640400c0f0382b0000c8000330100303c0e8fc2b07a0000100303d280382b0780080000400c0f0382b06c000320002640400c0f16c0e0ac008000330103d00c0f0382b07a0000100303c0e8f82b1a00080000400c0f039010ac68002000000990100f0382b0d800700099010032900f0382b0020000100303c0e0ac270780080000403d210382b07836002000010034f80f039370780080000074c0400c0f0382b001c000000400c0f45c2b1a0007
  | 8, 0, 13 => 0x990100303c0e0ad070020000100303c0e0ac1e4880080000400d0e03c0e0ac00032000010039040f0382b07800800240010030640e0ac1e002000010030b40f0382b1a0008000000100303c0e0acf7001c00011720f40303c0e0ac008000000100303cf60382b001c000107900c190382b0780080000400e1203c0e0ac1e0020000cc0400c0f0ac1e070008000990100303c0e0ad560020000100303c0e0ac1e4580080000400c0f0382b1802e0020000103d00c0f4840e0ac008
  | 8, 0, 14 => 0x2420100303c0e0ac1e0020000100f0382b078680d80080000400c0f0381e091b2002000040043880f0382b0780080000400ca803c0e0ac1e0020000cc0400c1903c0e0ac1e8000330100f0382b078360020002640400c0f0382b0780080000400c0f0382b46c1e0020000100303c0e0ac1e06c0080000400c0f0382b1bc1e0020003e40400c0f0382b3a0008000000100303c0e0ad02001c00010032900f0082b078008000000100303c0e4046c001c003b40400c0f0382b1a0008
  | 8, 0, 15 => 0x400c0f3540e0ac1e0020002640400c0f038780ac0080000400c0f0381e09036002000000330100303c0e0ac6870000400c0f0382b1a024002000010034380f0382b0780080000400df603c0e0ac1e0020000103d00c0f0382b1a0008000103e40303c0e0ac1e0020000100303ce30382b0b8008000500100303c0e0ac6c0020000000303c140382b0780070000400c0f0382b0bc6c0020003e40400c0f0381e0900080000448c0f0382b0bc1e0020000cc040f40303c0e0ac008
  | 8, 1, 0 => 0x400c0f0386007824002000010030382b0781b0d80080000400c1945c0e0ac1e0020000000400c190382b0000c70000400c0f4840e078001860000400403c5b0382b078008000043880303c0e0ac2e0020000000400c0f4a42b0780070000400c0f0382b07a290020000100303c0e3702b0786180000400c0f0ac1e072440020000100303c0e0ad370780080000400c0f90c0e0ac1e0020000000400c0f5a00e078007000041e40303c0e0ac000320003e40400c0e0ac1e06c008
  | 8, 1, 1 => 0x41e40303c0e0ac1e002000264041700303c0e0ac0080000400c0e0ac600781b0020000100f0382b07836918008000000100303c0e1a82b001c00010030640f0382b1a00080000400c0f9140e0ac1e0020000100303c6d0382b0b8008000000100303c0e0ac004e1c000000400d3603c0e0ac0070000400c0f03821078240020000000400c0f0386c0900070001000c0f0382b1801e0020000100338c0e0082b0780080000400dcd03c0e0ac1e0020000000400c0f0ac2e070007
  | 8, 1, 2 => 0x100303c0e3742b001c000100303c2b0bc1e0700080000400c1903c0e0dc1e0020000100303e480382b078008000990100303c0e3702b0020002640400c0f038020ac008000000100303c0e0acff001c0091c0400c0f0382b07800800000010030640e0ac1e001c00010030382b0841e06c008000000100f0382b0b836001c000000400c0e0ac6c06c0070000400ca403c0e0ac2e0020009000400c0f0382b0780080000448c0303c0e0ad4f0020000000400c0f0382b4ec007
  | 8, 1, 3 => 0x100f0382b0d8da001c100100303c0e0ac1e0006190000400c0f038ff078240020002640400c0f0382b09c008000000100303c0e0ac003b1c00010034f8190382b078008000000100303c0e0acea001c000100303c0e4042b1b00081400400c0f1b40e0ac1e0024000100303ce30381e0900080000400c0e0ac1e06e250020002640400c0f0382b000348000002640303c0e0ac29001c000000400c190182b078007000500100303c2b0781c00200001003039d00ac1e06c008
  | 8, 1, 4 => 0x44600303c0e0ac1e0020000000400c0f0382b0000c7000000100303c1e0901c001c000000400c3a0382b078007000333e40400c0f0382b07a0000100f0382b0781c0d80080000400c0f1280e0ac1e002000010030b40f0382b1b0008000000100303c0e0201e001c000000400c190382b078347000043880303c0e078240020000112300c0f03860078008000e42640400c0f0382b0020000100338c0e0ac1e06c008000500100f0382b078360020000107900c0f1b42b078008
  | 8, 1, 5 => 0x400e4a03c0e0ac680020000000400c2b0781c06c007000990100303c0e0ac1b0020000100303d680382b078008000000100303c0e0ad14001c000100355c0f0382b0780080011d0100303c0e0ac1e0020000100303c6d0381e090008000330100303c0e0ac1e0da000010e200c0e0ac1e06c0080000400c0f0382b0797c0020000000400c2a0382b078007000ed0100303c0e0ac6c0020000103d00c0f0382b0700080000400c0f0382b079a8002000010030382b0781b924008
  | 8, 1, 6 => 0x100303d210841e001c00010035880f0382b078008000000100303c0e0ac1e001c000103d00c0f0382b1b00080000400c0f0381e090000320000004d00c0f0382b0780070000400d3e03c0e0ac00032000010031b40e0ac1e06c008000000100303c0e0ad07001c000000403c0e078240d8007000990100303c0e0ac00186000010032900f0381e0900080000400c0f03a130ac1e0020000100392c190382b0780080000403c0e0ac1e1b0360020004b40400c0f0382b078008
  | 8, 1, 7 => 0x400c0e0ac1e06c000320000100303c0e0ac1e7c80080000400c0f4042b0781c00200000c0f0382b078290024c800099010034380f0382b0020000100303c0e0ae16078008000000100e0ac1e06c36001c000100303c0e079560900080000400ca40382b0781b002000010df00c0f0382b0780080000400d3e03c0e0ad560020000cc0400c0f0382b0841e8000000cc0400c0f0382b1b1c000100303c0e0ac6c090008000044400303c0e0ac1e002000000040f40303c0e090007
  | 8, 1, 8 => 0x400c0f0382f078001860000100303c0e0ac680d800800000010030640e0acb3001c00010030b40f0ac1e0700080000493c0303c0e0ac1e002000010034f80f0382b0780080000400c0f038270786c0020000100f0382b078369380080000400c0f0ac1e07000936000010030382b0795606c008000f90100303c0e0ac680020003e80400c0f0382b0000c8000000103d00c0e0ac1b001c000105c00c0f0382b0b8008000000100303c060ac1e001c000400400c190382b078008
  | 8, 1, 9 => 0x400c0f0382b09c2e002000000040f40f0382b5bc007000000105c16c0e0ac1e001c00264041e40303c0e0ac008000fa0100303c0e0ac1e0020000cc0400c0f38c0e0ac1e8000040f40303c0e4042b0020003b40400c0f0ac1e070008002500100303c0e0ac1e002000000f900c0f1902b078007000000100303c0e0ac84001c00010030640f0382b1b00080000400d2b0382b0781b0020000100303c0e0ac1e7a40080000403c0e4042b078360020000100303c0e3702b0b8008
  | 8, 1, 10 => 0x303c0e0ac2f0782900200001003038780ac1e06c008000000cc0400c0f0ac1e071c000100392c0f0382b0780080000400c0f0ac1e0901c0020000100303cd80382b07800800000010034380e09c1e001c000103d00c0f0ac1e070008000100100303c0e0ac000320000100303c0e0ac0807800800010010030e80e0ac1e0020000100303c2b0781c944008000ed0100f0382b078360020000100303c0e1e01e090008000000100303c0e0ad42001c0001003065210382b078008
  | 8, 1, 11 => 0x100100303c0e0ac1e0020000100303c0e0ac1e884008000000cc0403c0e0ac1e0d9c000100303d410382b07800800033010032900f0382b07a0000100f0382b078240d80080000400c0f0ad1f0781c0020000100303c0e0ac2e06c008000041700303c0e0782400200001003038020ac27078008000330100303c0e0ae3007a0000cc0400c0f1b40e0ac1e80005000c0f0382b07829002000010030382b0788506c008000ed0100303c0e3701e0020005600400c0f0382b078008
  | 8, 1, 12 => 0x420100303c0e0ac1e0020000100303c0e3701e0900080000400c0f03802078240020000100303dab0382b07800800004170030382b0781b0020000100303c0e7b82b0780080000400c0f4840e0ac000320000000400c0f0382b580007000000cc040f40303c0e0adc00010030640f0ac1e070008000040f40303c0e0ac240020000100303d210ac2107800800000540330100303c0e0adc00010034380f0a02b078008000ed0100303c0e09c1e0020000100303ce30382b1a0008
  | 8, 1, 13 => 0x400c7a03c0e0ac1e0020000100303c0e09c1e090008000040640f0382b078360020000000400c0f0ac68070007000040f40303c0e0ad1f00200001003038dc0ac1e06c0080000400c0e0082b0781b002000000044400f0382b0780070400400c0f0382b0780027a4000100303c0e078240003480000403c0e0ac1e0da520020000100f0382b47c1e0d80080000400d0e03c0e0ac2e0020000000400c0f0382b2cc0070000400d210a80e0ac1e0020000000400c0f0382b000817
  | 8, 1, 14 => 0x330100303c0e1e02b07a0000100303c0e40c2b078008000f90100303c0e0ac6c0020000000403c0e0ac680d80070000400ca403c0e0ac680020000cc0400c0f1300e0ac1e8002540100303c0e0ac1e002000010030382b09c1e06c0080000400c0f0382b079d40020000100303c2b0781c000e180000494c0303c0e0ac1e0020000100303d210382b078008000040f4030640f0382b0020000100303c6d0382b1a00080000400de30640e0ac1e002000010030382b0781b000348
  | 8, 1, 15 => 0x400c0f03a570ac1e002000010034380f0381e0900080000400c0e0ac1e06c001860000125600c0f0382b0780080000400c0e0ac1e06c007ea0000100303c0e078244940080000400c0f0381e09000186000011230f40303c0e0ac0080000400d0e0382b09c1e0020000125500c0f0382b078008000000100303c0e0ad7b001c000100303c0e0782406c00800000010030640e0ac2e001c000100303c0e0ac6c0d80080000448c0f0382b078360020003e40400c0f038f8078008
  | 8, 2, 0 => 0x400de303c0e0ac1e0020000000400c4c0382b0780070003d00c0f0382b078290020000cc0400c0f038dc0ac1e80000400c190382b0781c0020000cc0400c0f038020ac1e80000400c190382b078a00020009640400c0f0382b0780080000400d0e0382b0781b002000010032380f0382b0000c800050010030640e0ac1e0020000100303c0e0ac1e9600080000400c190382b0bc1e0020000100303c0e0ad260780080000400c0f0382b8981e0020000cc041700303c0e0ac1e8
  | 8, 2, 1 => 0x400c0f4840e0ad600020000000400c0f038ff09000700000010030640e07824001c000100303c0e0ac1e9100080000400c8e03c0e0ac1e0020000000400c0e0ac1e2140070000400c0f03a5d0ac1e0020000cc0400c0f0382b09c1e80025c0100303c0e0ac1e0020000100303c2b0781c0d8008000000100303c280ac1e001c000100303ce30382b1b00080015f2640400c0f0382b0020000100303c0e0ae5b0780080000400c0f9680e0ac1e0020003e40400c0f0ac1e070008
  | 8, 2, 2 => 0x400d3e03c0e0ac2e0020000011d0100303c0e0ac007000990100303c0e04c1e0020000cc0400c0f0382b0781b80000400c0f1b40e0ac6c0020000000400c0f0382b5100070000403c0e0ac1e0d8290020000100303c0e3702b1a00080000400c0f0382b5301e0020000100303c0e0ac1e528008000000111800c0f0382b001c000000400c0f0ac6c0700070000400c0f5140e0ac1e0020000100303c0e0ac2f0000c8000041700303c0e0ac680020000000400c0f0382b0b8007
  | 8, 2, 3 => 0x400d0e03c0e0ac750020000100303d170381e0900080000400c0e0ac1e0b81b0020000000400c0f038240000c70000400c0f0382b078a000200000c0f0382b07829000e18000049780303c0e0ac1e0020000100303c0e0ac271a0008001762640400c0f0382b0020000103d00c0f0382b1800080000403c0e0ac21078360020000000403c0e0ac6c0d80070000400c19039010ac1e002000010032900f0382b1b0008000044780303c0e0ac1e0020000100303c0e0782e090008
  | 8, 2, 4 => 0x30640f0500e0ac1e0020000126100c0f0382b0780080000400c0f038270841e0020000000400c0f038271b00070000400e6003c0e0ac1e0020000000400c0f1b42b0789e7000ed010030640e0ac1e0020000100345c0e0ac1e06c00800000010030382b06c00031c000100303c0e0ac1e5980080000400c2d0640e0ac1e0020000100303e5f0382b0780080000400c0f38c2b0781c0020000100303c0e37021078008000000100303c0e3706c001c000cc0400d0e03c0e0ac1e8
  | 8, 2, 5 => 0x100100303c0e0ac2e002000010df00c0e0ac1e06c008000000cc0400c190382b079c00010030640e0ac1e090008000003e80400c0f0382b001c00010036900f0382b07800800000010030382b0781b001c000100303c6d0ac1e0700080000001003290020ac1e001c00010039880f0382b0780080000400c0f039010ac000320000100362c190382b0780080000400c0f0382b1a01b0020000000400c0f0381e090007000f90100327c0e0ac1e0020000100f38c0e0ac1e0d8008
  | 8, 2, 6 => 0xed0100303c0e0ac00032000000043d00303c0e0ac0070000400c0e0ac1e06c0027a0000100f1b40e0ac1e0d80080000400c0f0382b07a4e002000010030b40f0382b0000c8000040f4e200c0f0382b0020000100303c0e7902b078008000000100f0ac1e07036001c00010032900f0ac1e0700080000400d3e03c0e078240020000100303c6d0382b6b40080000400d0e03c0e0ac680020000000400ca80382b0780070000400c0f0381e0900027a0000100303c0e0acff090008
  | 8, 2, 7 => 0xcc0400c0f0382b031c003b40400c0f0382b0780080000400c0f0382b090000320000100303c0e07824002278002630100303c0e0ac1e0020000100f0382b079560d80080000400c0f4840e0ac2e0020000105c00c0f0382b1b00080000400c0f0382b079840020000100f0382b078360000c8000042900f0382b07836002000474100100303c0e0ac008000f900c0f0382b07829002000010034f80e0ac1e06c0080000400c0f03a3e0ac1e0020000100303c0e4042b078008
  | 8, 2, 8 => 0xed0100303d210381e002000010030640f0382b0000c8000000cc0400c0f0382b079c000000400c0f0382b1d40070000400c0f0382b078240020000000400c19038370780070000400c0f0382b09c6c0020000400400c0f0381e0900080000400c0f0381e550240020000100362c0f0382b078008000043880303c0e46c1e00200400c2d03c0e0ac1e0009e9000001080400c0f0382b001c000100303c0e3702b1b000800000010030640e0ac68001c000cc0400c0f45c0e0ac1e8
  | 8, 2, 9 => 0x100303c0e0ac68001c000100303c2b0781c0003480000400d210382b0781b002000010030640f0182b0780080000400c0e0ac1e06d2a0020000100303cdc0ac1e070008000001400303c0e0ac1e13dc000100303d210381e0900080000400c1903c0e0ac1e0020000100303c0e0ac6c06c00800033010034f80f0382b07a0000105c00c0f0ac1e0700080000400c0f0382b0ba58002000010032900f0386f07800800010010030382b0781b002000010030382b0795406c008
  | 8, 2, 10 => 0x400c0f0e80e0ac1e002000010034f80f0382b1a0008000000100303c0e0dc1e001c00010030640e0ac1e0d80080000400c1903c0e0ac1e0d20000cc0400c0f0381e0900080000403c0e0ac1e0d8000d20000000400d3e0382b5580070000003c0e0ac1e0d829001c000100303c0e3d42b0780080000403c0e3702b078360020000100f038020ac1e0d80080000400c0f0ac270781c0020000000400c0f0382b3ec0070000400c0e0ac1e06dd4002000010034380f0382b1b0008
  | 8, 2, 11 => 0x400c0f03a640ac000320000100303c2b0781c0006180000400c190382b0841e0020000000400c190382b1b00070000400c190382b0dc1e0020000108200c0f0382b0780080000400c0e0ac1e1a01b0020000100303c2b0781c06c008000000100303c6d0ac68001c000cc100100303c0e0ac1e8000e40100f0382b078360020000100303c2b0781c48800800033010030382b0781b0020000100303c2a0382b078008000000100303c0e0ad6a001c000100303c0e07868090008
  | 8, 2, 12 => 0x400c0f0382b0ba66002000010030640f0382b2cc0080000400c0f0382b078f700200001003064e30382b078008000000100303c0e0b824001c000100303c0e9902b0780080000303c0e1e02b078290020000cc0400c0f4840e0ac1e8000990103d00c0f0382b0020000100303c0e0ac360000c80000400d0e03c2b0781c0020000100303c0e0ac1e2dc008000000100303c0e1581e001c00010039280f0382b0780080000400e6503c0e0ac1e002000010030382b8981e06c008
  | 8, 2, 13 => 0x400c0f0381e0901c002000010035880f0382b1b0008000000100303c0e0ac6c001c000100303c0e4042b0b80080000400c0f0382b0dc1e002000010030646d0382b0780080000400d0e03c0e09c1e0020000000400c190ac1e0700070000400c0f03827078001860000100303c0e0782452800800000010030382b0b81b001c009a00400c0f0382b0780080000400c19038060ac1e0020000100303d450381e090008002670100303c0e0ac1e0020000400400c0f0382b1a0008
  | 8, 2, 14 => 0x400c0f039d00ac1e0020000000400c7a0382b078007000000100303c2b3a81c001c000100303c0e078245b40080000400ca40640e0ac1e0020000100303d210382b1a0008
  | 9, 0, 0 => 0x100303c0e0ac270780080100303c0e0ac1e0003480100303c0e3702b0780080100303c0e0082b0780080105c00c0f0382b0780080100303c0e1e02b0780080100303c0e0ac1e0004f80100303c0e0ac1e558008000040f40303c0e0ac0070100303c0e0ac1e0000c80000403c0e0ac1e0d8007010032900f0382b0780080100303c6d0382b0780080000400c0f0ac1e070007010e200c0f0382b0780080100303ce30382b078008
  | 9, 0, 1 => 0xcc0400c0f0382b0780080100303d210382b0780080400400c0f0382b0780080100303c0e0ac1e550008010034f80f0382b0780080100303c0e0ac1e0009e80000400c0f0382b0780070100303d170382b0780080000400c0f0382b0000c70100303c0e0ac1e0b80080000400c190382b0780070107900c0f0382b078008010034380f0382b0780080100303c0e0ac1e0006182640400c0f0382b0780080100303c0e0ac1e06c008
  | 9, 0, 2 => 0x100303c0e0ac1e0d80080000400c0f0382b1a0007010030640f0382b0780080100303c0e0ad1f078008000330100303c0e0ac1e70100303c0e0ac1e0900083b40400c0f0382b078008010030b40f0382b0780080100303c0e4042b0780080000400c0e0ac1e06c0070000400c0f0381e0900070100303c0e0ac1e1b00080100303c0e0ac1e0700080100303c0e0ac2f0780080000400c0f0382b0b80070100303c0e0ac1e1a0008
  | 9, 0, 3 => 0x100303c0e0ac210780080000400c0f0382b1b0007
  | 10, 0, 0 => 0x400c0f0382b078007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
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
  | 0, 0 => 0x3f000000000ffc00000ff007f8000000000000000003fe00e0007000c0c380c08fc302381000000003ffffffffff00000000000000003ffffc00000fffffc00ff00000000000000000000003fe00e0000000f003f0f00e0300381ffffffffc000000000000000000
  | 0, 1 => 0xffff80003f0003ff000ffc003feff007f8000ff0000ff0003fc3ffe000700000f0f000f00003c03e11ce60e73000000000000000000000e0007000000380000fc000380ffe00000000003f0000e00003fe0000000000f00000f000030038100e0007000f0f380c08fc3c3381
  | 0, 2 => 0xc00000c00fc30038100e0007000f0f0000000000000000e0007000c0c3f0c08e0302381000000003f0003ff0000000000000e0007000f0f3f0f0ce0302381ff00000000f00000f00003003ff00e00000000003f0000e0000380000000003fffffffffffffffc00
  | 0, 3 => 0xe0f80f83c00f0ff00f3fc03cfe01ce60e7338cccb8cccae3332b9900f8007c00c0f3f0c0cfc30338100ff807fff00ffff00fffc03c0000007fffc0fffc00fff003ffc010000000000f0f000c00fc3c3381ffffffffff0003ff000ffc003fe0000000000f0f000c0000300381
  | 0, 4 => 0xe0f80000000003f0000fc0003e01c00000000c00000c0000300399ffff80703f0003ff000ffc003fe1f078f83ff0f0c0f0f303c3cc1e00e0007000f0f3f0f0c00000000ffffffffc00003f0000fc0003fee000700000f00000f00003c03e100e00070000003f000000000000
  | 0, 5 => 0xf0f000000fc3c3000e319f18cc73334733351cccd466000000003ffffc0000000000000000000003f0003ff000ffc00000e0f8707c00f0f3f0f0cfc3c33e1fff80000000003f0000fc0003feffffffffc0000000000ffffffffff00700000f00000f00003c03ff
  | 0, 6 => 0xe0f8707c000003f0000fc0003e0ffffffffc00003fffff000003ff1ce600003f0003ff000ffc00398ffff80000000000000000000000000000003ffffffffffffffffffe3fff1ffff00ffff00fffc03c0000ff807fffffffffffffffffc0100e000703fffff80c08ffffff81
  | 0, 7 => 0x1c000e0000ff0000ff0003fc3ff0000000000f0f380c08003c03811ce60e733fffff8cccaffffff991c000e0000ff0000ff0003fc39900e0007000f0f3f0f0cfc3c33e1000000003f0003ff000ffc0000000e0007000f0f380c08e030238100e0007000f0f380000fc3c3380
  | 0, 8 => 0xe0007000c0c3f0c08e030238100e0007000fff380cc8fc3c33811ce60e733f00038c000ffc003980000000000f0f3f0f0c0030038100e0007000c0c3f0c08fc30238100e000703ffffffffffe03023810000000000fff3f0ffc000000000000000000c003f0c0000300381
  | 0, 9 => 0xe0007000f0f000000fc3c3000000000003ffffffffff00000000000000003f0003ff000ffc003fe00e0007000c0c3f0c08fc3023e1ff0000003f000000000ffc003fe1ce600003f00038c000ffc00398ff000e0000ff0000cc0003fc3ff
  | 0, 10 => 0xff1fff8fff0f0c0f0f303c3cc1ee000700000f0f000f00fc3c33e100e0007000f0f3f0f0cfc3c338100007fffff0003ff000003ffc01000000003f0003ff0000000000000e0007000f0f000000fc3c3381ffffffffff0f0c0f0f3ffcffc7efffffffffffffffffff00000000
  | 0, 11 => 0xe000700000f003f0f00003c03e11c000e00000000000000000039800e0007000c0c380c08fc302381ffff80003fffffff000fffffffe000000003f000000000ffc00000000000003ffffffffff003003811ce60e730000000000000000000ff000e0000ff0000ff0003303ff
  | 0, 12 => 0xe0007000f0f3f0f0ce030200000e0007000fff3f0ffce0302381ff007f803f0003ff000000003fe0000000000ff0000ff000000000ff1fff8fff0f0c0f0f303c3cc7e1c000e0000cc0000cc0003303ffe0f8707c00000000000000000000000000000f0f3f0f0c00000000
  | 0, 13 => 0xe0f8700000f003f0f00fc3c03e11ce6718cf833378c335e30cd798ffffffffc0ff0000ff0003fc3ff00e0007000c0c380c08e0302381ffe600003f0003ff000e30003fe1c000e0000ff0000ff000330399ff00700000000000000000003fe1c000e0000cc0000cc000330399
  | 0, 14 => 0xffffffffc0fffffffff003fffff00e000703ffffffffffe3332b811ce6007038c0c38cc08e3302399000000003ffffc00c00ffffff8100000000000003fffff000003ffff1fff8fff0f0c7f3f703c3cc7e1ce60e003fff038ccc0ffffc39900e0007000f0f3f0f0c00000000
  | 0, 15 => 0x3ffffffffff003fc00000e0007000f0f3f0f0ce03c23810000000000fff3f0ffc00000000000000003fff03ffff000000000ffff80003f0003ff000ffc003fefffff07c3f0003ff000ffc003feff007f803ffffc00ff0ffffffff0000000000ff0000000003fc000
  | 1, 0 => 0xff1fff8fff3f3c7f3f703cfdc7e00e0007000f0f3f0f0cfc3c3000ffffffffc0fffc00fff003ffc0100e0007038cccb8cccae030238100e0007000f0f3f0c08fc3c3381ff007f803ffffc00ff0003fc3ff1c000e00000000000000000000000ff807fc0ff0000ff0ffc03c00
  | 1, 1 => 0xffff8000000003f0000fc0003feffff8e733f0003ff000ffc003fe0000000000f0f3f0f0ce03023810000000000ff0000ff0003fc00000e000703ffffffffffffffff8100e0007000f0f3f0f0ce030238100e000703ffffffffff000000001c000e003fcc03ffcc000330399
  | 1, 2 => 0xe319f18cf8cccb8ccca1cccd46600e0007000fff380ff8fc3c3381e000700000ff0000ff0003c03e100f8007000c0c3f0c08fc302381ffff80703ff0f3ffc08fffc33ff00e0000000000380000fc000380ff00007fc000fc0000f00003ffe00e0007000f0f3f0f0ce0000380
  | 1, 3 => 0xff0000003f0003ff000000003feff007f800000000000000000000ffe07ff000fff3f0ffce03fe3ff1ce60e733f0003ff000ffc00000ff1fff8fff0f0c7f3f71fcfdc7e00ff8fffff0fffff0ffffc3fc001ce60e733ffffffffffe3332b99ff000e0000cc0000cc0003303ff
  | 1, 4 => 0xf0f3f0f0c003c0381ffffffffc0f0f3f0f0ce030238100e000700000000000000000000ffffff803fff03ffff0ffffc3ff1ce60e733f0003ff000ffc0039800e000703fffffffffffc3c33810000000000f0f380c08000000000000000000fffc00fff003ffc01
  | 1, 5 => 0xfff87ffc000003f0000fc0003feff000000000003f0000000003fee0f8707c00f0f000000000000000007fffffffffc0ffff03fffc0100e0007000f0f000c00fc3c33811ce60e733fcccbffccae3332b990000000000f0f000000fc3c3000ffffff803f0003ff000ffc003fe
  | 1, 6 => 0x1f07fffffffffc0ffff03fffc1f1f078f83fffffc0ffff03fffc1f00e0007000000380000e0000380ff1fff8fff0f0c0f0f3ffffffff1ce60e733800038c000e3000398ffe600003f00038c000ffc003fe00e0007000f0f3f0f0ce03023811f078f83c0f0f00f0f3fc3c301e
  | 1, 7 => 0xff1fff8fff0f0c0f0f31fcfdc7eff07ff83ff3f0c0f3f303cfcc7e1c000e003ffffc00cc000330399000000003fffffff000000000001f078fffff0ffc0f0ff03c3fc1e00e0007000f0f3f0f0ce0302381fffffffffffffc00000000003ffff1fff8fc00000000001fcfdc7e
  | 1, 8 => 0xe0007000f0f3f0f0ce0302381e0f8707c3f0f0c0f0f303c3cc1e00e0007000c0f3f0c0cfc303381e007f003fff00c0ff0303fc0fe1e0f8707c00f003f0f00fc3c03e100e0007000f0f380f08fc3c3381ffff8e733f0003ff000ffc003fe0000000000f0f000000fc3c3000
  | 1, 9 => 0xf0f3f0f0cfc3c33811f07f07c3ff0f00ff0c03fc301f00e0007000f0f380c08fc3c3381ff0000003f000000000000003fe1ce60e7300fffc00fff003ffc0103e181f0c7c3c783c39e0f0e787ffff800000fffc00fff003ffc0100e0000000f0f380c00fc3c3381
  | 1, 10 => 0xff007f8000f00000f00003c03ff1cff8e7fc000000000000000000ff007f8000ff0000ff0003fc3ff00e0007000f0f380c08000000001ce60e733ffffc000000000000000e0007000c0f3f0c0ce0302381ff007f8000ff0000ff0000003feff007f803f00ffff00fffc03c00
  | 1, 11 => 0x7ffffffffc00ffffffffc010000000000fffc00000003ffc001ce60e7338fcfbfcfcee3332b99ffffffffc0f0f3f0f0cfc3c33e11c000e0000ff0000cc0003fc3991ce60e730000038ccca000003991c000e0000cc0000cc0003303991ce600003f0003ff000e3000398
  | 1, 12 => 0xfcfe7e7f3ffffffcfcefffffff9e0f8707c00f0f3f0000fc3c33e01c000e003fcc0000cc0fff30399ffff80003ffffffffffffc003fe000000003f0003ff00000000000fffffffffffffc00000fffffc00000000000000000000000000000e0f8707c00f0f3f0f0c00000000
  | 1, 13 => 0x1c000e003ffffc00ff0ffffff991cff8e733fcccbffccafff32b99e0f8707c3fffffffffffc3c33e100e0007000000000000000000001ce60e733fcccbffccae3332b991cff8e7fffccffffccffff33f9900e000703fffff8cccafc3c33811c000e0038cccb8ccca00330399
  | 1, 14 => 0xe018700c003030703041c0c10601ce60e7338ffcb8cccae33feb99ffffffffc0000000000000003fee319f18cfffffc73335fffffc66e319f18cc000007333500000066e0f8707000f0c3f0f08fc3c23e100e0007000000000000e03023811ce60e7338ffff8cfffe33fff99
  | 1, 15 => 0x1fe78ff3ffcfcf8fcfbe3f3ef9f1ce60e733fcccb8cccafff32b991ce60e003ffffffffffe33303991cff8e7ff8cccb8cccafff33f990000000000c00000c00003003811ce60e733ffffffffff00000000ff007f803ffffffffff003fc3ffe000700000f0f3f0f0c003c03e1
  | 2, 0 => 0xe319f18cc00000000001cccd4661ce60e733fffff8cccaffffff99000000003ffffc00000fffffc001ce60e733ffffffffff00000399fcfe0e7338cccbfcccaff332bf9ff1fff8fff3f3c7f3f71fcfdc7efcfe7e7f38fcfbfcfceff3f3bf91ce60e733fffff8cccafffffc00
  | 2, 1 => 0x3f000000000ffc00000fffff07c3ff0f3fff0cfffc33ffe319f180073300733301cccc066e0f8707c00f0f3f0f0cffffffe11ce60e733ffffffcfceffffff99e319f18cc703047333500c0c466e0f8707c00f0f3f0f0cffffffffe0f8707c00000000000fc000000
  | 2, 2 => 0xffe67ff338ffcb8cffae33febff000000003f00ffff00fffc03c001fe78ff3ff0f0c0f0f303c3cc1ee3fff1ffff33ffff33fffccfc66e319f18cfffffc00000fffffc66ffffffffc0f0f3f0f0c00000000ffff8e733fffffffccaffffffff000000003ffffc00ff0fffffc00
  | 2, 3 => 0xfffffffff8cccb8cccae3332b991c000e003ffffc00cc0ffffff991ce60e733ffffffffffffffff99e0f87fffc0fffc00fff003ffc01e0f8707c00f0f000000fc3c30001ce60e733fffffffccaffffff9900e000703fffff80c08e03023811ce60e733fffff8cccae3332b99
  | 2, 4 => 0x1fe78ff3ffffff8fcfbffffff9f0000000000f0f3f0f0cfc3c30001c060e03380c080c0c2030308181ce60e7338cccb8cccae3332b99e0f8707c3ffffff0f0cffffffe100ff80003f0003ff000ffc00000fff87ffc00fff3f0ffcfc3ff3ff1f078f83ff0f0c0f0f3ffffffff
  | 2, 5 => 0xe0f8707c00f0f380c08fc3c3381000000003fff0000000ffffc000e0f8707c3ffffffffffffffffe1e30071803ffffc00330fffffc66ff007fffc0fffc00fff003fffff00007f8000ff0000ff0003fc001ff007f8000ff0000ff0003fc3ffff007f8000fff000ff0fc3ff3ff
  | 2, 6 => 0xe0f8007000c0c3f0c08fc3023e11ce60e733fcccb8cccafff32b99e018700c00f0f3f0f0c1c0c10600000000000f0f000000e0302000000000003ffffc0f0f3fffffc00ffff807fff0003ff00fffc003fe1ce60e7338cccb8ccca00000000ffffffffff0003ff000ffc003fe
  | 2, 7 => 0x1ce00e7000fff3f0ffce0332399ffff8e733fcccbffccafff32bff1c000e003ffffffffff0033039900ffffffc0fffffffff003ffc011ce60e7300c0c380c08e0302381ffffffffc0000000000ffc03fffff00000000000000000fc0003fe1ce60e730000000000000000000
  | 2, 8 => 0xffffffffff0003ff000000003fee319f18cc70000730001cc00066ff07ff83ffff0c0fff303ffcfff1ce60e7300000000000e3332b991ce60e733f0003ff000000000001ce60e0038cc038ccc0e3330399fff87f8000ff03f0ff0fc3fc3ffe0f8707c00fff3f0f0cfc3ff3e1
  | 2, 9 => 0xe0007038cccb80c08e3332b811ce60e73380c080c0c2030308181ce60e733fccff8cccafff33f99ffffffffc00003f0000fc0003e0e3f9f1fcc0f0f3f3f3dfc3c33e71f0780003f00000f00003c0001e1fe78ff3c0000000000000000001ce60e7338fcfb8cccaff3f3b99
  | 2, 10 => 0xffff80003f0003ff000ffc003fe1ce600003800038c000e3000398e018700c00f0f3f0f0cfc3c33e10000000038cccb8ccca00000000ffffffffff0003ff000ffc00000e018700c073334703041cccd460ffff8f83ff0003ff000ffc003fe1ce60e733ffffffffffffffffff
  | 2, 11 => 0xffff8e733fffffffffffff32bffe3f9f1fcc0f0f3f0f0cfcfcf7e71f000f803f0f0c000f003c3cc1e1ce600703ff0f38cc08fffc339900e000703fc0c3ffc08e03023811c060e033f0f0c0c0c203c3cc18e000700000f0f000000fc3c3000ffe67ff33ffffffffffe33febff
  | 2, 12 => 0xe0f8700000f0f3f0f00fc3c33e103018180c703040303100c0c406e300718007333473335000cc066e0f8707c00fffff0ffffc3fffe1ffffffffc0fffc00fff003fffffffff80703fc0c3ffc08fff023fffffe0000380003fc000ff0003fe1ce00e7000ccc380cc8e0332399
  | 2, 13 => 0x38ccc800000e3332800e0e0707000f0f380f08fc3c33e11f000f80000f00000f00003c01e1ce60e733ffffffffffe3332b99e0f8707c00f0f3f0f0c003c03e1e300718000330000330000cc066e0f8707c00f0f3f0f0cfc3c33e1e0f8707c00fff3f0ffcfc3c33e1
  | 2, 14 => 0xe3fff1ffc0000000000ffccfc66fffffffffffffffffffe3332b991ce60e733fffffffffffffffc00ffffffffc0000000000ffffffff1ce600703fffff8cc08ffffff99ffe67ff33fffff8cffaffffffff1ce60e7300000000000000000001f078f83ff0f0c0f0f303c3cc1e
  | 2, 15 => 0x3ffffc00000e333280000007f8000fffc00ff0003ffc011fe60ff338cfcb8ccfae333eb9f00078003ff000c0f00303c00c001ce60e7338ccc800000e3332800e0f8707c00c0c3f0c08fc3023e1fff8707c00f0f3f0f0cfc3c33ffe0f8707c00fff3f0ffcfc3ff3ff
  | 3, 0 => 0xff807fff00ffff00fffc03c0000e0000000c00380c00e03003811ce00e703ffffffffffe0332399ffffffffff0f0c0f0f303c3cc1effffffffff0003ff000ffc003ff1ce60e733ffffffffff003303991ce60e7300ff0000ff0003303991c000e003ffffffffffffffff99
  | 3, 1 => 0x1ce60e733fcccbffccafff32bff000000003ffffc00ffffffffc01ff007f8000fffc00fff003fffffff007f83c0ff0c00ff3003fcfffffffffffffff03ffff0ffffc3ffe0fff07fc0f0f3fff0ffc3c33e1e000700000f0f3f0f0cfc3c33e11fe78ff3f8cccb8cccae3332b99
  | 3, 2 => 0xe0f8007000f0f3f0c08fc3c33e1e319f18cc0333473335000cd466000000003ff0f3fff0c00000000ff0000003f0003ff000ffc003fe1ce60e733ffffffffff0000000000007fffc0fffc00fff003ffc011f078f83c000000f0f30000001e0000000000c0c380c0800300381
  | 3, 3 => 0x1cff8e7ff8cccb8cccae3332b9900007ffc00fff000ffc003ff0011ce60e7338fcfbfcfceff3f3bf9fff800003f0003ff000fc0003feff007f8000ff0000000003fc3feff007f8000fff3f0ffc003fc3ff1ce60e7300ccc800cca00332801ff1fff8fc000007f3f70000007e
  | 3, 4 => 0x1ce60e73000003fffff000003990000007fc0fffc00fff003ffc01ffffffffc00003ff000000003feffff8f83ff0f0fff0f3ffc3cffee0f8707c00f0f3f0f0cfc3c33e11ce60e733fffff8cccaffffff991c000e0038ccc800cc0e3332b991fe78ff3f8cccb8cccae3f3ef9f
  | 3, 5 => 0xffff80703ff0f3fff0cfff023ffe319f18cc0000000000000000661ce60e7300cc0000cc0003303991c000e003fffff8ccca003fc399ffffffffc0fff3f0ffcfc3ff3ffff007f803f000000000ffc003fe00ff807fff0003ff000ffc00000000000003f0f0c0f0f303c3cc1e
  | 3, 6 => 0x7fffc0fffc00fff003ffc01e319f18cc03030703041c0c10601f078f83ff00000f00003c0001e1ce60e733fffff80c08ffffff811f078f83fffffc0f0f3fffffc1e000000003f0f0c0000003c3cc001c000e003fffff8cccaffffff991ce60e7338cccb8cccae3332b99
  | 3, 7 => 0xff07ff83c0ff0000ff0003fc3ffe0f8707c00f0f3f0f0cfc0003e0ffffffffffffffff000fffffffe1ce60e733fcfcf8cccae3f3ef991ce60e7338fcfbfcfceff3f3b9900ff80733f00cbff00affc028001ce60e733f0003ff000e3000398e018700c3ffffc70304fffffc60
  | 3, 8 => 0x1ce60e7300f0f3f0f0ce0302381e0f8707c00f0f3f0f0ce03023811ce60e733ffffffffffe33feb9900ff807fc00003ff00f000000001ce60e7300000000000000000001ce60e7338cccbfffffe3332bff0000000000000000000ffffffffff0000003ffffc00000fffffffe
  | 3, 9 => 0xe319f18cfffffffffff1cccd4661f078f83ff0f0c0f0f303c3cc1efffff0003ff003fff00fffc03ff000000003fccc800000fff32800e319f18cc0000000000000000001f078f83ff0f0c0000003c3cc00000000003ffffffffffffc00000e0f80070000003f0000fc0003e0
  | 3, 10 => 0x1f078f83ffcf0c0fcf303f3cf9f1ce60e7338ffff8cccae33fff991f078e033f0c080f0c203c3081e0000707c00f0f000f0c003c3001e319f18cfffffffffffffffffffffff807fff0003ff000ffc003fee0f87000000003f0000fc0003e0e0f87fffc0fffff0ffffc3fffe1
  | 3, 11 => 0x3f0000000000001ce60e7338ffcb8cffae33febff1f000f8000cf0000cf00033c39fe319f18cfffffc00000fffffc00e0f8000000f0f3f0f0cfc0003e01ce60e7ff8ccff8cccfe3333f990000000038fcfbfcfce00000000e0f8000000c003f0c00fc3003e1
  | 3, 12 => 0xff807c3f00f3ff00cffc0300000e00e7300cccb80ccae0332b81e0f8707c0030f3f030cfc0c3060ffff800000000000000000003fefffffffffff0f3fff0cfffc33ffffffffffffffff8cccaffffff991c000e000000000000000330399e0f8707c3ffffc00000fffffc00
  | 3, 13 => 0x1ce60e733fffff8c000ffffff98ffffffffc0ff0000000003fc000e00070003ffffffffff003c03e11cfe0e7f38ccfbfccceff333b991f07ff8fff3f3c0f3f703cfdc1e1ce60e7338cccb8cccaffffff9900000f83c00f0c000f30003cc001c000e7300ccc800cca00332b99
  | 3, 14 => 0xe018700c0000007030400000060fffffffffffffc0000000000000e319f00c073030733041ccc1066e319f18cc0330000330000cc0661c000e0000fcf000cc0fc3f339900007fffc0000000fff00000001e0f8707c00fffff0ffffc3c33e11fe78e733fcccb8fccae3f32b9f
  | 3, 15 => 0x1ce60e7300f0f3f0f0c000000001ce60e733fffff8cffaffffff9900e000700000000000000000000ffff80003f000000000ffc003fe1f078f83ff000c0f0f303c00c1e00007fffc0000000000000000001ce60e733fffff8ccca000000001c000e003ffffffffff00000000
  | 4, 0 => 0xe319f18cc733347333500000000000000003ffffc00ffffffffc00e319f18cc0000000000ffffffffe319f18cc00000733351cccd4661ce60e733fcfcf8fcfbe3f3ef9f0000007fc000fc0000f00003c0000000f83c0fffc00fff003ffc010000718cc0fffc00fff003ffc01
  | 4, 1 => 0x1f078f83ffff0c0fff303c3cc1e0000000000fffc00fff003ffc0000e0007000c0c380c0800000000e0f871fcc0f3f7f0f3dfc3cf7e1ff007f8000fffc00fff003fc3ffe0fff07fc0f0f3f0f0cfc3c33e11ce60ff3f8cfcf8ccfbe333ef991fff8fffff0f0c0f0f3ffc3fc1e
  | 4, 2 => 0x1ce78e73ffcccf8fccbe3f32f99ffff8000000003f0000fc0003e01c060e0338cc080ccc203330b99e0f800003f0003ff000ffc003e0fcfe0000380003fc000ff0003f8ff007f803fff03ffff0003fc3ffe318718c003330703341c0cd066ffff80003f0003ff000ffc00000
  | 4, 3 => 0xe0f8707c00f0f3f0f0cfc3c3000ff007fffc0fffc00fff003ffc01ff007f8000cc0000cc0003303ff1ce60e733fccffffccffff33f99000000003f0003ff00000000000000000003fffff8ccca000000001ce60e733fcccbffccafff32b991ce60e733ffffc00000fffffc00
  | 4, 4 => 0x1f078f83c0000000000000000001ce67ffff8ffff8cfffe33fff9900000e7300ccc800cca003328011ce67fffc0fffc00fff003ffc01ffff8003ff000fff003ffc00ffee0f8707fc0f0fff0f0ffc3c3fe10000718cc0333400335000cd4001f078f803f0f000f0f003c3c01e
  | 4, 5 => 0xe0f8707c38fcfbf0f0cff3f3be1fffffffc3ffff3ffffcfffff3ff00000000000003fffff00000000e0f8707c00000000000fc3c33e1fcfe707c38f0f3fcf0cff3c33f91ce600003fffff8c000ffffff98ffffffffc0000000000000003ffff007f8cc0ff3400ff5003fd7ff
  | 4, 6 => 0x3ffffffffff00000000ffff80003ff0f3fff0cffc003fe00ff807fc0000000000ffc03c00fffff07c3ffffffff0cfffffffffff87ffc00ff0000ff0003fc3ff00000000000003fffff000003fffcfe7e7f3ffffffffffff3f3bf90000000000f0f3f0f0cfc3c33e1
  | 4, 7 => 0xff0000ff0003fc3fffcf87e7c00fcf3f0fccfc3f33f9ffff80003f0003ff00000000000e0f8707c3ffffffffff00000000e0f8707c3ff0f3f0f0cfffc33e1fffffffff8fcfbfcfceff3f3bf9e0f8707c3ffffff0f0cfc3c33e1ffffffffc0f00000f00003c03e1
  | 4, 8 => 0xfffffffffffffffffff003fc3ffff007f8000000000ff0000003fffffe7fff38fffbfcffeff3ffbff00f8007c0000f3f000cfc003000fffffffff8ffcb8cffae33febffffffff803ffffffffffffffc3fffffffe7f3ffcfbfffceffff3bfffffffffffffffffffffffc003fe
  | 4, 9 => 0xfff87ffc3ffffff0ffcffffffffffff8000000003ff000000003fe00ff807fc000000000000000000ffffffffc000000000000000000ffffffffffcccbffccafff32bffffff8e003fcc03ffcc0fff303ff0000000000fffc00fff00000000ffffffffff0003ff00000000000
  | 4, 10 => 0xfffff07c00f0f3f0f0cfc3c33e1e00070003ffffc00f00ffffffe1000000003fffff8cccafffffc00e0f800003fffffffffffc0003e0fffffffffffffff0f0cffffffe1e0f8707c000003f0f0c000003e1000000003f00fc00000ffc03c00ffff80003ffffffffff00000000
  | 4, 11 => 0xffffff8000ff0000ff0003fc3ff000000003ffffff0f0cfffffc00fff87ffc00f0f3f0f0cfc3c33e11f078f83fffffffffff03c3cc1ee0f8707c00f00000f00003c03e1e0f800003f0003ff000fc0003e0ffff80003fffffffffffffffffee3198000070000730001cc00066
  | 4, 12 => 0xff007f803ffffffffffffffffff00000000073334000001cccd400fffffff33fffcbffffaffffebfffcfe7e7f00f0f3f0f0cfc3c33e1ffffffffffffffffffffffffc00ffff80003fff03ffff0ffc003feffff80003fffffff000ffc003feffff80003fcccbffccaffc003fe
  | 4, 13 => 0xff007f803ffffffffff00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x494aa4a57ffffd20000fffffcaaff207f9012ff0095ff0257fc3ff64e8327409f0f3a0c08fc3c33a19295494abffffffffff48000154494aa4a57ffffd20000fffffcaaff20000012550095550255543fea4f0521009f053f0f00e83003c1ffffffffe4aaae4aaaf92aabe01
  | 0, 1 => 0xffff80003f5553ff550ffd543feff207f9012ff0095ff0257fc3ffe420721009f0f1b0f006c3c03e13ce61e7320888a0888a82222a0164e8327409f0f3a0c08fc3c33a1fff000001b5553f5550ed5543fea420521000f00090f00203003c164e8327409f0f3a0c08fc3c33a1
  | 0, 2 => 0x6468121009d051a0c00fc3403a124e0127009f0f320808c8202201a4f0527809f0f3f0f0ce83023c19295494abffffffffff48000154a4f0527809f0f3f0f0ce83023c1ff20521012f50095f50257543ffa4f00000095053f0500e81003c0dbdfedefffffffffffffffffdfe
  | 0, 3 => 0xe4f80d83c95a5ff05a3fc168fe03ce61e7338cccb8cccae3332b9924f8127c09c0f3e0c0cf830338100df806fed00ff6a00fda803c0000007fffc0aaac00aaf002abc016468323409f0f1a0c00fc3c33a1fffffffffffffffffffffffffff2420121009f0f1a0c0068300381
  | 0, 4 => 0xe4f80000095053f0500fc1403e03c20121010c40084c4021310399ffffd2783ff5f3fff5cfff563ff1b078d83f60f0c0f0f303c3cc1ee4f8727c09f0f3f0f0cd8283341fffffffffffffffffffffffffffe420721000f00090f00243c03e1a4f0127009d0d3f0d08c8202341
  | 0, 5 => 0x4048202409f0f120000fc3c30a0c319e18cc73334733351cccd466000000003ffffd2000048000000dbdfedefffffffffffffffffdfee4f8727c09f0f3f0f0cfc3c33e1fff800001b5553f5550fd5543fe6d6ab6b540000000000b7fffeabff20721012f50095f50257d43ff
  | 0, 6 => 0xe4f8727c09f0f3f0f0cfc3c33e1b6b55b5a800002dffff00000355ffff80003f5553ff550ffd543feffff80002400024a00092800200000000001b5551b55506d5541fec3dfe1efed22ff6a22fda88bc0000df806fed00ff6a00fda803c006deab6f57fffffa0c08ffffffab
  | 0, 7 => 0x3c201e1012dd0095dd0257743ff64a0325009f0f3a0c086c3c03a17deebef77fffffacccaffffffbbff207f9012ff0095ff0257fc3ff24e0127009d0d3b0d08ec3423e1dbdf80003f5553ff550ffd541fe24e0127009f0f3a0c08e830238164e8327409f0f3a0c08fc3c33a1
  | 0, 8 => 0xa4f0127009d0d3f0d08e83023c174e83a741bfff3a4cc8fc3c33b17deebef77fffffacccaffffffbba4b0525809f0f3f0f0c683003c1e4f8127009d0d3f0d08fc3423e1b6f55b7abffffffffffe83023d5929049481bfff3f5ffc48000154a4b0121009d053f0d00683003c1
  | 0, 9 => 0x9295494aa4aaae4aaaf0000000064e8327409f0f320808fc3c32a1dbdfedeffffffffffffdaaabd54000000001b5551b55506d5541fe24e0127009d0d3b0d08ec3423e1ff6a80003f5551b5550ffd543fe7dee80003f5553ac440ffd543baff203e9012ff0095dd0257fc3ff
  | 0, 10 => 0xdb1fed8ff62f2c4f2f713cbdc1ee468723409f0f1b0f00fc3c33e1e4f8727c09f0f3f0f0cfc3c33e1929536b57f5553ff550482abd55db956dcabffffffffff6d7fc1fe6468323409f0f120000fc3c32a15b4fada7f60f0c0f0f397cffc3efffffffffffffffffffdaaabf55
  | 0, 11 => 0xe4b0721009f053f0f006c3c03e13c201e1010cc0084cc02133039964e8127009d0d3a0c08fc3423a1ffffa4a57fffffff550fffffffe494a80003f555120000ffd540aab6b55b5abffffffffff683003d5ffffffffe4aaae4aaaf92aabe01ff205f1012ff0095ff0257743ff
  | 0, 12 => 0xa4f0527809f0f3f0f0ce83023c1b6f05b781bfff3f5ffce83023d5ffb57fdabffffffffff6d7fc3ff9200490012ff0095ff0000001541b078d83f60f0c0f0f303c3cc1e3c201e1012dd0095dd0257743ffe4f8727c00a0a240a0c902832018090404809f0f3f0f0c48000140
  | 0, 13 => 0xe4f8721009f053f0f00fc3c03e13ce6618cf866678c665e3199798fffffffff6ffaedffffb7ffffff24e0127008c0c380c08e0302381fff700003f5553ff550ef5543febe205f1012ff0095ff0213303ddff20721012f50095f50257d43ff3c201e1010cc0084cc021330399
  | 0, 14 => 0xb6b55b5a800002dffff00000355bef75f7bbffffffffffeb332bdd3ce6127038c4c38cc48e33123996d6ab6b57ffffda0c00ffffffab494aa4a564aaac9555092aabd549b17cd8bf60f0c5f3f703c3cc5e7deebe903fff53accc0ffffc3bba4f0527809f0f3f0f0cc8202341
  | 0, 15 => 0xdb956dcabffffffffff6d7fc1fee4f0727809f0f3f0f0cec3c23e19295494abffffffffff480001549295494abffffffffff48000154ffffc94abffffffffffffd543fefffff27c3ff5f3fff5cfffd73ffff6affb57ffffdb5ff0ffffffff4900248012ff0000000257fc0aa
  | 1, 0 => 0x9b17ed8ff62f2c5f3f703cbdc5ee4f8727c09f0f3f0f0cfc3c33e1ffffffffe4aaae4aaaf92aabe0134e41a7238cccb8cccae0302391e4f8327409f0f3f0d08fc3c33e1ff207f903ffffdb5ff06d7fc3ff3c201e100088000088000220201924ac92552ff0095ff092803d54
  | 1, 1 => 0xffff80003f5553ff550ffd543feffff9e733fdddbffddafff76bffa4f0527809f0f3f0f0ce83023c1dbdfedeff6ffaedffffb7fffdfefffffffffffffffffffffffffffe4f8727c09f0f3f0f0cf83833c1b6f55b7abffffffffffc8202355beb51e103fdd53ffdd0693303dd
  | 1, 2 => 0x518ca8c678cccb8ccca54ccd532f6e87b741bfff3b5ff8fc3c33f5f6207b1012ff0095ff0243c03f524f8127009c0d3e0c08f8302381ffffb2743ff5f3ffd58fffd73ff64e80000095053a0400fc1403a0ff20006fd255ac9555f25557ffea4f0527809f0f3f0f0ce83023c1
  | 1, 3 => 0xffb500003f5553ff5506d5543feff207f9000aa0000aa0002a8201fff07ff81bfff3f5ffced7fe3ffffff9e733fdddbffddafff76bffdb1fed8ff60f0c5f3f717cfdc7e00df8defed0aff6a0afda82bc00bef75f7bbffffffffffeb332bddff201e1012dd0095dd0257743ff
  | 1, 4 => 0xe4b0725809f0f3f0f0c6c3c03e1ffffffffedfafffafaffababfc1a4f0527800a0a240a0c80202201ffffff903fff53ffff0ffffc3ffffffffffffffffffffffffffffff6fd7b7ebfffffffffffc3c33f50080004009f0f3a0c0848000100000000000000000000000000000
  | 1, 5 => 0xfff87ffc1bfff3f5ffcfd7ff3ffffb000001b5553f55506d5543fee4f8727c09f0f360a0cd82832010007ffffe4aaac0aaaf02aabc0164e8327409f0f3a0c08fc3c33a1bef75f7bbffffffffffeb332bdd6468323409f0f120800fc3c32a1ffffff903fff53ffff0ffffc3ff
  | 1, 6 => 0x1b07fffff6afac0faff03ebfc1f1b078d83f60f0c0f0f303c3cc1e24e0127008c0c380c08e03023815b0fad87f60f0c0f0f337dfdcbe3ce61e7338cccb8cccae3332b99ffee80003f5553bd550ffd543feacf256792dfafff0f0cea322bc1524d292689f0f12f0f3fc3c30b4
  | 1, 7 => 0x5b0fad87f60f0c0f0f317cfdc3edb07ed83f63f0c1f3f307cfcc7e3c201e103ffffda4cc0693303999295494abffffffffff480001541b078deff60fac0f0ff03c3fc1eedfaf6fd6dfafff0f0cfababfc1242012103ffffd2000048000201490aa4854000000000017cfdc2a
  | 1, 8 => 0x24e0127009d0d3b0d08e83023c1e4f8727c12a5a245a5c9169721f24e0127009c0d3a0c08e8302381e427f213e4f00c9af0326bc0fe1e4f8727c09f0f3f0f0cfc3c33e1e4e8727409f0f3b0f08fc3c33e1ffffdf7bbfffffffffffff76bff494aa4a56dfafd20000febebca0
  | 1, 9 => 0xe4f8727c09f0f3f0f0cfc3c33e11b07f27c36a5a00fa5c03e9701f6deab6f56dfaffa0c08febebfa1ff2000003f5551b55506d5543fe3ce61e7320888a0888a82222a0127e193f0cec3c783c39e0f0e787ffff80002400024a0009280020064e8323409f0f3a0c00fc3c33a1
  | 1, 10 => 0xff207f9012ff0095ff0257fc3ff3cff9e7fe488ae4a88f92a23e01ffb57fdab6ffaedffff257fc3ff64e8327409f0f3a0c08d82833013ce61e733fffff2888aca222a0124f0127809c0f3e0c0ce8302381ff207f9012ff0095ff0257fc3ffff207f9009aa5120aa0482a8201
  | 1, 11 => 0x494afffffffffd20aaffffffcab000024a540aaac00000002abc00bcf65e7b39fcfbfcfceeb332bd9ffffffffedfafffafaffebebfe17d203e9012ff0084cc0257fc3bb34a41a520000028ccca00000311ff201e1012dd0095dd0257743ffbef700003f5553ff550eb1103dc
  | 1, 12 => 0xfdfefeff7ffffffcfcefffffffbe4f8727c09f0f3f0f0cfc3c33e17d6a9e103fdd51a4cc0fff743bbffffc94abffffffffffffd543fe929500003f5553ff55048000154ffffffffffffff6aaaffffffeab494aa4a564aaac0000092aabc00e4f8727c09f0f3f0f0cd8283341
  | 1, 13 => 0xff6affb57ffffdb5ff0ffffffff3cff9e733dccdbeeccafbb32b99f6fd7b7ebfffffffffffc3c33f524e012700080820080880202201bef71e733fdddbffddaeb332bdd3cff9e7ffdccffeeccffbb33f9974ec3a763fffffacccafc3c33b13ca41e5238cccb8ccca61330399
  | 1, 14 => 0xc018600c013030703041c0c10607de63ef33affcb8cccae77febbbfffffffff6ffaedffffb7ffffffcb5be5adfffffd73335fffffcee821141088000005333500000044e4f8727009f0d3f0f08fc3c23e12460123000000000000a03022813ce61e7338cccb8cccae3332b99
  | 1, 15 => 0x3fe79ff3fecfcf8fcfbe3f3ef9f7deebef77fffffacccaffffffbbbef75f5abffffffffffeb3303dd3cee9e7778cccb8cccaf3b33f992420121000c00080c0020300381bef75f7bbffffffffffca222b55ffb57fdabffffffffff6d7fc3ffe4b0725809f0f3f0f0c6c3c03e1
  | 2, 0 => 0x4108a0844000000000014ccd422ffffffffffffffeeeefffffffbbdbdfedefffffff6aaaffffffcaab6b55b5abffffffffff48000355fcfe1e7339dcdbfcdcaff372bf9db1fed8ff73f3c7f3f71fcfdc7efcfe7e7f39fcfbfcfceff3f3bf97deebef77fffffacccaffffffbb
  | 2, 1 => 0xdb4a80003f5551b5550ffd541fefffff27c3ff5f3fff5cfffd73ffc319e180073310733301cccc066edfaf6fd49f0f3f0f0cffffffebfdfefeff7ffffffcfcefffffffb8311c188c603045333500c0c446e4f8727c09f0f3f0f0cfd7d73ebe4f8727c09f0f360a0cfc3c32a1
  | 2, 2 => 0xffe67ff33affcb9dffae77febff0000000009005120000480000003fe79ff3f68f8e0f8fb83e3ee1fc3dfe1efef33ff7b33fdeccfc66494aa4a57ffffd20000fffffcaaffffffffedfafffafafdaaabf41ffffbef77fffffffddaffffffffdb4aeda57ffffdb5ff0fffffdfe
  | 2, 3 => 0xfffffffffceeefceeeff3bbbf997d6abeb57ffffda4cc0ffffffbbfffffffffffffffffffffffffffe4f87fffc0aaae40aaf902abe01e4f8727c09f0f360a0cfc3c32a1ffffbef77fffffffddaffffffff24e012703fffffa0c08e83023813ce61e733fffffacccaeb332b99
  | 2, 4 => 0x7fefbff7ffffffafcfbffffffbfc0d8606c09f0f3f0f0cfc3c31e018060c03300c080c0c2030308187deebef77ceeef8cccaf3bbbf99edfaf6fd7ffffff0f0cffffffeb00df80002d00536a000da800000fff87ffc1bfff3f5ffcfd7ff3ff1b078d83f60f0c0f0f327d7ccbe
  | 2, 5 => 0xe4f8727c09f0f3e0e0cfc3c33a1494aa4a57ffffd20000fffffcaafffffffffffffffffffffffffffcb4ae5a57ffffd31330fffffceeff207fffd2ffac95fff257fffff00007f9000aa0000aa0002a8001ff6affb576ffac95ff0b7ffffffff687fb41bfff1b5ff0fd7ff3ff
  | 2, 6 => 0xe4f8127009d0d3f0d08fc3423e17dee9e733fdddbacccafff76bbbc098604c09f0f3f0f0c5c0c11600040002009f0f120000e83020805b4fada7fffffd2f0f3fffffcbeffff804abf5553ff55fffd543fe3ce61e7338cccb8cccac2222b11ffffdb5abf5553fffffffd543ff
  | 2, 7 => 0xbef05f781bfff3f5ffce93323ddffff9e733fdddbffddafff76bffbeb55f5abffffffffff693303dd00957fffc0aaae4aaaf002abc013ce61e7328c8cb88c8ae2322b81246a92354000000000092803e01ff6800001b5551b5550fd5543febef75f7ba4aaae4aaaf82222a01
  | 2, 8 => 0xfffffffffffffffffffffffffffc319e18cc73334733351cccd466ff27ff93f6ff0c9fff327ffcfff2c62163100000000000a3332a89bef71e733fdddbffddaca222b553ce61e1038cc438ccc0e3330399fff87f901bff53f5ff0fd7fc3ffedf876fc1bfff3f0f0cfd7ff3eb
  | 2, 9 => 0x2ce2167138cccb80c08e3332b893ce61e73308c8a0c8ca83232a193cee9e777dccffacccafbb33f99ffffffffedfafffafaffebebfe1e6f9737c89f0f3f3f3dfc3c33e51b0780003605000f05003c1401e3fe79ff3e48a8e0a8ab82a2ae017cee3e7739fcfbacccaff3f3bb9
  | 2, 10 => 0xffffa4a57fffffff550fffffffe3ce600003844438c440e3110398c018600c097071f07047c1c11e01084084238cccb8ccca40000110fffffffffffffffffffffffffffc118e08c473334703041cccd462ffff8d83ff5f5fff5f3ffd7cffe3ce61e733bdddbbdddaef776bff
  | 2, 11 => 0xffffdf7bbfffffffffffff76bffe5f8f2fc49f0f3f0f0cfcfcf7e31b028d81760f0c050f003c3cc1e7deeb2743ff5f3acc48fffd73bbb6f512703fd5d3ffd58e83023d519068c83760f0c0c0c203c3cc1ae468723409f0f120a00fc3c32a1fff77ffbbffffffffffef7febff
  | 2, 12 => 0xe4f8723409f0f3f0f00fc3c33e103018180c603040303100c0c406c3116188873334733350c4cc066e4f8727c09f0f3f0f0cfc3c33e124207fffc0aaac00aaf002abe01ffff92703fd5d3ffd58fff563fffffe00003b5553fd550ff5543fe3ce01e7018ccc384cc8e1332399
  | 2, 13 => 0x842042138ccc900000e3332888e4e8727409f0f3b0f08fc3c33e11b000d80120f00050f00143c01effffffffffffffffffffbbbbfdde4f8727c09f0f3f0f0cfc3c33e1c300618002330011330044cc066edfaf6fd6dfafff0f0cfebebfe1f6f87b7c1bfff3f5ffcfc3c33f5
  | 2, 14 => 0x414aa0a54000000000096ccfc22ffffffffffffffffffffbbbbfddfffffffffffffffffffffffffff2420121000000000000255542ab7deeb6f57fffffacc48ffffffbbffeefff77fffffbdffaffffffff7deebef764aaae0888a92aabe019b97cdcbf6afae4faff03c3cc1e
  | 2, 15 => 0x84204213ffffd20000eb33288800007fb540aaac00aa0002abc013fe61ff33acfcb8dcfae373eb9f00078003e4000c0a00302800c003ce61e7338cccb0888ae3332a89e4f8727c09f0f3f0f0cfc3c33e1fff8727c1bf5f3f5f5cfd7d73ffe4f8727c1bf5f3f5f5cfd7d73ff
  | 3, 0 => 0x4a802549005120000da803c0024e0121008c04380c00e0300381bef55f7abffffffffffe93323ddfffffffff6afae4faff93ebfe1fffff92103f5553ff550ffd543ffbef75f7bbffffffffffeb332bddbef75f7bb6ffaedffffa3332bddfffffffffffffffffffffffffff
  | 3, 1 => 0x3ce61e733bdddbbdddaef776bff494aa4a57ffffd20000fffffcaaff207f9012ff0095ff0257fc3ffff207f93d2ff0c95ff3257fcffffffffffffffffffffffffffffffe4fd727e89f0f3faf0ffc3c33e1e4f8727c09f0f3f0f0cfc3c33e13fe79ff3fccecf8ecebe3b3af99
  | 3, 2 => 0xe4f8327409f0f3f0d08fc3c33e18211618cc0222453335000894449295494abffffffffff48000154ffff80003f5553ff550ffd543fefffffffffffffffffffdaaabf55000036b540000000000002abc01120509028000000f0f30000001424a0125008c0c380c0860300381
  | 3, 3 => 0x3cff9e7ffcccefceccff3b33f9900007ffc00aaa000aac002ab0013ce61e7339dcdbbcdcaef372bf9fffd00003f5553ff550fd5543feff207f9012ff0095ff0257fc3ffffb07fd81bfff3f5ffc6d7fc3ff3ce61e7320888a0888a82222a019215490a8000005f3f700000054
  | 3, 4 => 0xb6b55b5a800002dffff000003550000006fc000ac0000f00003c00b6b55b5a800002dffff00000355ffff8d83ff5f5fff5f3ffd7cffef6fd7b7eadfafffafaffc3c33e13ce61e733bdddbacccaef776bbb3c621e3138ccc984cc0e3332b993de69ef378cccb8cccae3f3ef9b
  | 3, 5 => 0xffffd2783ff5f3fff5cfff563ff0000000000000000000000000003ce61e7330cc8a8cccaa3332b997da43ed23fffffaccca6d7fc3bbfffffffffffffffffffffffffffff6affb57ffffdb5ff0ffffffff00df806fed00ff6a00fda803c0000000000120500050500141401e
  | 3, 6 => 0x494affffe4aaac00aaf92aabc01c319e18cc53234723251c8c94601b078d83f60f0c0f0f303c3cc1e7deebef77fffffa8c8affffffab5b4fada7fffffd2f0f3fffffcbe09028481760f0c0000003c3cc0a7deebef77fffffacccaffffffbbbef75f7bbceeefceeefe3332b99
  | 3, 7 => 0xff27ff93f6ff0c9fff327ffcfffe4f8727c09f0f3f0f0cfc3c33e1fffffffffffffffffffffffffff3de69ef37ecfcf8cccae3f3ef9bfcfe7e7f39fcfbfcfceff3f3bf900df80632d00db6a00ada802800bef75f7bbffffffffffeb332bddc95ae4ad7ffffd70304fffffcea
  | 3, 8 => 0xbef75f7badfafffafafea322bc1e4f8727c09f0f3f0f0cf83833c1fff77ffbbffffffffffef7febff0095004a8000024a00f0000000034a41a520000020888a000002013ce61e7338cccb9dddae3332bdd0000000000000000000255540aaff6aa4a57ffffdb5550fffffffe
  | 3, 9 => 0xd39de9cefffffffffff5cccd576120509029205000f0f30141401efffff2103ff553fff50fffd43ff494aa4a57ffffd20000fffffcaac319e18cc4222442225108894001b078d83f60f0c0a0a303c3cc0adbdfc94abffffffffffffd541fee4f8127009d0d3f0d08fc3423e1
  | 3, 10 => 0x3f279f93f6cf0c8fcf323f3cf9f3ce63ef778eeef8cccae33bbf991b078c03360d080f0d203c3481e0000727c00a0a000a0c00283001c319e18cdf7775f77757dddd5feffff806fff55ffff55fffd57ffee4f8721009f053f0f00fc3c03e1e4f87fffc9fafff0faffc3ebfe1
  | 3, 11 => 0x80900000095053f0500480001403ce61e733addcb9dddae7776bff3f201f9012cf0085cf02173c39fcb5be5adfffffd62225fffffcaae4f8404809f0f3f0f0cfc1403e03ce61e7ff8ccef8cccfe3333f999094484a39fcfbfcfce48000150e4f8121009d053f0d00fc3403e1
  | 3, 12 => 0xdf806c2d00f36a00cda80300024e01e7308c8cb80c8ae0322b81c0d8606c0930f37030cdc0c3060ffff8000365502df550b7d543fefffffffffffffffffffffffffffffffffffffffffeeeefffffffbb2c2016100000000000021330289edfaf6fd7fffff60a0cfffffeab
  | 3, 13 => 0x7deebef77fffffacccaffffffbbfffffffff6ffae4aaafb7fffeabf6b57b5abffffffffff6c3c03f53cfe1e7f39ccfbecccefb333b991b07ed8ff62f2c0f2f703cbdc1e7deebef778cccb8cccaf7ffffbb00000d83c00a0c000a300028c003c201e7310cc8884cca21332b99
  | 3, 14 => 0x801040080000005030400000040ffffffffffffff6aaafdaaabe01c319e00c073130733141ccc5066c319e18cc633245333514ccd4667c683e3419fcf1a4cc0fd3f33b900005b5a80000000aaf00000001e4f87b7e89fafff0faffc3c33e13fe79e733ecdcb8fcdae3f36b9f
  | 3, 15 => 0xbcf65e7b29f8fbf8f8eca222b41ffeefff77fffffbdffaffffffff64e8327400a0a20080890283201ffff80003f5553ff550ffd543fe12078903e4000c0f0f302800c1400007fffc0aaac00aaf002abc017deebef77fffffacccadaaabf11beb55f5abffffffffff48220355
  | 4, 0 => 0xc319e18cc733347333518889444494aedeffffffd20aaffffffcaa4108a0844000000000035ddd4aac319e18cc000005333514ccd4663ce61e733acdcb8dcdae3736b9f0000006fc000ac0000f00003c0000000d83c00a0c000a300028c000000618cc022240022500089400
  | 4, 1 => 0x9b07cd83f6ff0c9fff303c3cd5e00006defc0aaac00aaf002abc0024e0127008c0c380c08c0202301e4f873fcc9f2f7f0f2dfc3cb7e1ff207fda92ffac95fff257fc3ffe4fff27fedf0fffaf0ffebc3fe13ce61ff3f8cecf8ccebe333af991b4f8da7f60f0c0f0f393c3fc1e
  | 4, 2 => 0x3ce79e73fccccf8eccbe3b32f99ffff80002d5053fa500fe9403e03c261e1330cc088ccc223330b99ffff80003f5553ff550ffd543fefcfe0000395453fc540ff1503f8ffb57f903fff53ffff06d7fc3ffc318618c033330713341c4cd066ffff80003f5553ff550ffd543fe
  | 4, 3 => 0xe4f8727c09f0f3f0f0cfc3c33e1ff207fffc0aaac00aaf002abe01ff207f9012ff0095ff0257fc3ff3ce61e7339ccdbacccaeb332b99db9500003f5553ff5506d5541fe108408423fffffaccca48000110ffff9e733fdddbffddafff76bff7deebef77fffff2888afffffeab
  | 4, 4 => 0x1b078d83e40a0c0a0a302828c003ce67ffff8eeef8ceefe33bbf9900001e730088880088a002228013ce67fffe0aaae08aaf822abe01ffff8003ff555fff553ffd54ffee4f8727fc9f0fff0f0ffc3c3fe10000618cc0222400225000894001b078d80360f000f0f003c3c01e
  | 4, 5 => 0xecfa767d39fcfbf0f0cff3f3be9fffffffc3ffff3ffffcfffff3ff9295494a800002dffff000001546468323400000000000b43c32a1fcfe727c39f4f3fcf4cff3d33f97deea4a57fffffac440ffffffba242012100000000000000000201ff207f9cd2ff2495ff5257fd7ff
  | 4, 6 => 0x1b5551b555048000154ffffc0483ff5f3fff5cffd543fe004a80254000000000092803c00fffff6fd7ffffffff5cfffffffffff87ffc12ffa2d5ffcb57ff3ff000000000000009555000000154feff7f7fbffffffffffff3f3bfd00000000095051b05006c1401e0
  | 4, 7 => 0x12550095550255541fefcf87e7c19fcf3f4fccfd3f33f9ffff80003f5553ff550da800354f6fd7b7ebffffffffffd8283355edfaf27c3ff5f3f0f0cfffd73ebfffffffffdfefffefefffbfbff9e4f8727c3ffffff0f0cfc3c33e1ffffffffe4faaedafafb6bebfe1
  | 4, 8 => 0xfffffffffffffffffffffffffffb6205b1000000095ff000000355fffe7fff3bfffbfdffeff7ffbff00d8006c0900f36000cd8003000fffffffffeffefdfffff7ffffffffffffdabffffffffffffffc3fffffffe7f3ffdfbfffdeffff7bfffffffffffffffffffffffffffff
  | 4, 9 => 0xfffafffd7ffffff5ffcffffffffb6b50000000002df5500000035400df806fe400ae4a00f92803c006d6ab6b54000000000092aabe01fffffffffffffffffffffffffffffff9e103fdd53ffdd0fff743ff0000494a80aaac00aaf00000000fffffffffffffffffffdaaabf55
  | 4, 10 => 0xfffff27c2df0f3faf0cfebc33e1ed6af6b57ffffdb0f00ffffffeb59ceace77fffffacccafffffdbaf6fd494abfffffffffffc1403f4fffffffffffffffafafffffffeba4b05258000002d0f0c00000341004a80256d00fd20000da803c00ffffc94abffffffffffda800354
  | 4, 11 => 0xffffff9036ff02dfff0b7ffc3ffc9dae4ed7ffffff0f0cfffffdeafff87ffc09faf3f0facfc3eb3e19b97cdcbfffffffffff4bc3cd5ee4f8727c00f0a2d0f0cb43c33e1f6fd00003f5553ff550fc1403f4ffffedefffffffffffffffffffec3198000071110731101cc44066
  | 4, 12 => 0xfffffffffffffffffffffffffff4108a084473334200001cccd422fffffff33fffdbffffaffffebfffcfe7e7f29f8fbf8f8efe3e3be1fffffffffffffffffffffffffffffffc9003fff53ffff0ffd543feffff80003fffffff550ffd543feffff88423fdddbffddaffd543fe
  | 4, 13 => 0xffb57fdabffffffffff482a8355
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 617 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 617 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 617 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 617 then wireAt i else 0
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
  | 6 => 80
  | 7 => 683
  | 8 => 367
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbc0f1ababb7b8236b9f44aeeb72e4e36b3a0530ab2d9ff5cb2543663af311aadaaa5e883a71d9f10a38b7b3da337385fa2cc6d9d9e628a4e975bfb369576406d848a0ddc7a193e5479dbecd37923f449791d589170425a696f0b996a61e3f17d6070f7885ff9473f5eddcfe05cb52d155a50113558c8859358c0880a55f1f0d7547897df53d1aa1f5156c23f500f70394a2178aa42a3cf6d425a916b40b313ba3f2916b53e9267dd3d0805a23c8e6b783bf33cf83945415c374003cb36fb0f12342c55b92ca4b8d92b80620d24f74fc124d8077c2492db05221789071fa072d41ec7fd361d2c09041bda37d719bd0a9006c004670681092805730ba203d0530a
  | 6, 1 => 0xfe23d549f8876c37f11927f1ee7dcdf0e65b5935e4298911e219e260dc18f796d690940ed3aa2fe6d043bda2ce522e14ce3f13f1c8425451c07b6d12bc49cdf3
  | 7, 0 => 0x12210860120d0f3e11ef46d711b5688e117e74511145afce11279cb410f0ded710d0e74110cdc72d10ac6474103fa6c0101631ce0f9bb3750f944e600f3ad1d20f352e630f00ef090e657e930e3a65150e2f667c0e262e370db22c3a0d69f8b30cb37f490c51f0e90bf9682a0b9cd77b0b20270b0b0c561d0a6e173a091783d608ff05a508d25643082364b407fdaa74079c6dbe077c03980758499e074f51840703f3cf06ec4776069eaa15065e0f15061dbf06060a6a3f05e505e705809f5705576b5805315133052e909a04bc7839048b09aa0430c5bf03bc41f303864bf002df34f902b569a20241e29601c1d4af01701e9d012c01f600fc454700ddacaa
  | 7, 1 => 0x224850102203a0be220049b5216f96e62116864820e55250205bea2e200418631fb56d7a1faa8cc91f83d1e61f39f1401ec5cdd51eb1f2a41e9c7e4d1e99c3001e1359b71d63285b1cef15081cb7cc3f1c76082a1c71e4881c70dd7c1c234b381bf9dfd31bc4a2331aa030a61a8af6b419f6988819d9ebef19a372361964fc9e1964f5ac195f3bea193520121931313f18fa936918780cfb1874ded018734bb3185335d21838238b17e3a58a17bf34b41749637516fee69616aed34e16a86d3f169dd27e165ad6cc163e723d160187df15383566146759381403919013f3707213e02f6313b0aa69137d159a13525e14132cab82130cb9c812b5571312aa5528
  | 7, 2 => 0x35d2ac5934d3c21a3493d50e3433f14833abb71a335a973e330fd5ca3305f1ec3272b1403249a4e731e4291431df1fd5310fd74a30f8a76830885a0730096b342fc63f272fb9dcdc2ec2fd5d2e8bd2fe2e2af0ab2dc2dfc42dc2b55f2d9f33e42d6bd8602d2626e52c76e7bc2c6000622bb7946e2ba56a5f2b87e9732b46e2812ae907422a5c92ff2a1f1904299da0842993a3d4295b615628ab0abf28727a44285ea28a284cfbd9283e128928124cda27fca41c27b71d74278a8ea8278a5c5026cf67d326b72d6c2690bff9265d76572650a4c8260f2fa525fbf885254d36b0249f76b32409cb5223f4142323981680231151c222fe1ce922cbbd57228d49a2
  | 7, 3 => 0x4aad0a2c4a83d2404a4638e34a1cc89e4982a83a4981728e49632c64494aa0a148eba98648e27d6448d1af4748585c8b47bc103e4763d512468b8dc1460049f445d30e8d45553f884543d72d44ea75fb44acb6814434ab204424224d43258224429614b6426a40324238d4a8421c01e741f503d841ebe01041dca50e41c1df4a414c2a24411993224062af313fe620f33f9cedd33f710af23e64f3fa3e5784fc3e2400eb3e0c274e3d7fd1de3d64600a3caadeff3c94d2bd3c7aba583c766e513c5a87423c0b48e53b7ba0d23a13611739a231d3399419c3398eef70397f4c6d38b4604b389f2402386319d0377cb48e3757743e36e9b4de367e9fd23652973f
  | 7, 4 => 0x5d81b6995c8581a55c6626a65c4423e25c19f3645bf685265b3480da5ac5551e5a659f5159a76ea159328e735913636a58d2fcee58d12854585f81d557b3b76857b36da457896fd057628f5556d2ddef5679e50d5627727b562127cf55c2746d55a4030454ab2a7e548979ee53f79ead53ba1c825392541d536a91e253580fea52d7e4e8529eb81251cf51f151588a9150966fb1508cb8124ff47d504fbbe0534f82f77d4f8194784ec417a04ea8df604e9d84f34e8b8b504e6f646e4e04f6154ddd2f934db3d8414d7ce0cc4d51dbb64d3320ad4d2bcbe84d0eb2024cd089404cc975b84c76b6584c5c6bea4c350c634bda97b44bd606374bb054c54af49238
  | 7, 5 => 0x759330d2754a326c72ba791d72562a0c722f1a6071bb6861712429de70c4adda70c409cc709007b3706079157036c2df6f63ad416e0351376dc9ac696da735336d9071996ba380d86ba0e55a6b181bb96af397156abb62e46ab67ff26a5d6d8d69aae2a56981ab5c6938c5786889e0736880bd9d68510034683716da679e9220679d2e7c6748e19f672a9d2f6602c52a65a550f9653df48664f452d764ccd9fd64b2fce3647e4f74640b0b2163e0daa363d7187c63d02d076351347a62fb681962ccf2c4627501436212ade961c30af8617e618d60fd27c860c2b5c85fe2f2035fd6473d5fc444005f58cc9f5f543a115f12dd3b5f0aed525e542e935dd1373a
  | 7, 6 => 0x8b4205528b27892e8abe55c88a6c67b389b93b5d89aeb17089a81592899abba38955c375890b578788252de2881bae09880948ff87e640478739ef878698f625861c2e0f860e251085d32e1385ad787d85820d048534539584948c6384931988846045eb84238e7183ff06fb83bdb7d7837e504a8338b34d8303c5de82649a2081f9df8781cfd0f981ae02be81a40185807d561d800163fe7fefb15a7f570ff07f19460a7e09bf007deab6337ddf8e827d78da657d6d98b07d0d2faf7caee35a7bd969347b2df68d7a33cbf27a08e9ba79e71b7f799c2c06796f77757903b2ed78975718787d4dbb78273e6276ec3a3b76d780d6768628ac762969c775c153f8
  | 7, 7 => 0xa4cde5cda4a9a228a454e127a408e3d7a2fbb8eea20951b7a13bc272a11191f4a0b572eaa0a1e15a9ebae6bd9e23f2969d693aad9d3f32d69d1ccf2c9d16fe069ccda7509cbee8b19c6c5b109c542b6c9c4501d19aba76649a9a9c9d9a6c5c909a5a1d33998be1649958e45c98e36a1298c5d58397fff7a597acbdb1979656a297457b0a96918482964f252a95ac90399555e7ed94717728937441ff91d9e5f4919a97cf9191fd1d91594fe8913fc5b29114064c90e176189004c8ca8fe4f7088f5a0e178ef38f198eac1c1c8e4a8ecf8e2cdb3d8deb1aab8dbee48b8d86b0a18d6196138d44168d8d37705c8d03730c8cb3aece8c5bedf68ba4d5568b96d484
  | 7, 8 => 0xc8677298c7778c84c75404f1c7300d8fc71ad989c669b9e1c579d2b2c57678aac5602b4ec506b13dc412c2bac403b7dac3f6374ac1ee7b23c0e461f9bfd66a53bd8f8998bd5deb7cbd3a3532bd343ab3bcb9d0f1bc57628bbb65c3acbace1b3bb9bf6210b9a197a3b91d7abab8df7cc3b8c43766b7abe818b7a087e6b7599c14b73af671b739b4d9b6b87180b69bac16b67cc0c3b5371cfab226ed13b1dab064b12b8a76b1189584b076beafb061e6a8b03607c1b02a3ea1affadb47aef18a41ad414d38aca1dc05ac65e7a8ac20b071ab5ee949aafa63baa9a9145ba964a337a8d6578da890d603a88a8f0ba637c91aa6076445a5b70c88a53e5d47a4d55030
  | 7, 9 => 0xe84fa8d4e804970ae7ff7344e7a246dae73c13c8e739ea6be668c321e62de608e567925ae51bf545e4cb9d88e4b06ecde43165f4e42b15fce426e8e3e2e238b9e2a5312be2989782e24d3f82e2134819e182da1be08e32fbe01c9ac7df752a01debad3e1de83f0e0dd8a017bdc3ecb7bdc31a644dbb82133db8df0b5db8b9fa6db89aee9db80ec10db640746daf1cd85dac79d07da4d867dd8bcdf0bd7c9d0fdd7bd0ddcd6c89731d6899badd67b275fd64c5e49d5be59ddd500061ed4d75b0cd3c7b23dd3a750bdd14c61b5d146d3add109af34cffe75a4ceaaa3afce85770acd88a925cd3d5fe9cd221a8ccc63f5ddca6087f4c8bc96b5c8b0bf57c8894caf
  | 7, 10 => 0xffdf9f6aff54216afef47aeefeeafb53feda9194fe9888c1fcef2995fcd4e632fc86c718fbc1fe0ffbb3eaeffb97cd91fb48ea22faee8263fadceeacf9ff19d6f96935f7f905cab7f78849f3f713aa55f6e9a8adf6e335e7f6d24ef4f6819ca5f64e45d9f6103414f494334ef477ebd1f3e928d1f3709640f2a610a9f21c923fef03871eee5c41c7ee545ea6ee4424d3ecb0f16cec3446d8ebc13645eb5b6847ea43a18ae95de944e875cb50
  | 8, 0 => 0x1c21cf931bfa5e071b5837d81b23c1681aea0a4d1ab270b81a8a871e1a80a4a91a017ca419d9378519cec221179e9253166637bb165c071915d5932115c9f8f4143b447a13d5d67113b9b299137f559c13753dcd134c04e3121250461203cd3d11984aaf1134d98b113370610fccaf800fc3b1df0ebc67fb0e0eabe20e0815b50dd52f760d82bce40c773f860a944c7d0a7c280e09d68ccf09cffd8209b19a3509362f25090539cd07db97c8072b4421060e483705dedabf057b545f0542e9eb053879fc04c063540455b2390449746d03b7b6530335e21d02364b0c0207384501dbcf080177affb0149a9e5012c952501203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x40c7e7073ff68f7c3fb6052e3f3c68383f2081f13ef803273e8e344a3d5b38783c72e43a3bef7fd43b7a38d33ab903833a93fdb63a5d6d8d3a3de66b3958a0f338e13390375cae6737599ab23674907335758c3a353ad8eb34f24128340a2dc331e4c1ee31cd2cc231caa44b31b98c5b2eaf12402eada9342de250752dbc729b2d8692982d4e2c012b6edaf12b61d0852ac29ecb2aa02e0c2a03bd0c29d9da5e29bd37e2299e18fb298a64c928c93b4a281f543527fb74ab27dc96a026e82b0126404a9024ebbc022406283b23771c9922fecb41227957f720e76f1520d53b2f1f6c42e51f1de2f31dedaf2f1d6cc1251cca14431cb620801c4f9d401c429a3b
  | 8, 2 => 0x6ecbe70b6dbc6b376db13d6a6bdfc9916ba28d866a49ed7c69f7689d6992b6f76905f1de687be4eb67372ecf6673a3f3652ae40364fe0ced649c97a1628e8b8f61ea5a3f61cbcfb860b4fdac5ffebdc45faa0f485dfdfb1f5d9313835cd9d4965c4f4d0e5b642e405ad63cb1586cdc5d5843cc14582c6ced56f6dacc56cab36256bc14ea5628883b55eec6f455b0691a5534d3d1548865cf53f686ff53a138d553064a725259d3f651e8ca485169f3c250a5f51e4ea4dd984d654bd94999d4f84979bcf248729a87485d335648262bfc465f8381455186bb4518904744fac76444bce07c44474d23440ef9374319324343007ac441bedf3841063c8740fbaa51
  | 8, 3 => 0xa44f8f04a4219285a02f27be9ed6f20d9e9534d49e7fde839e6b37349d74f3089cc2dcc39b27299199a889eb9980045f99601a5b99563c299953801d988a940b96d0746a9422854893676f2d92e93b1e92271bc39222e770904481bd8d4cfa1f8cf5db518cbc55858ca08ee28bbd1c568a5c00318a4c21108a31c075887d9a7e86ca8c4985096e7584cb225e847d64f57f3218677df89e587dc5044a7cd1c3137c5139427bf5a68f7be69e977b9511f57b71e4607a915ed178684b4e77cb5356768099a475835276757c98e97546e97a748f851c7432ac4a73ce2ab6737eae2a735d925172973ea3712eded3712464306ffb47d66ffad12e6fe334a96efb5b9c
  | 8, 4 => 0xc9819739c93813c2c807aeddc749d4ecc6961c3bc666052ec5d12534c5bc8b76c3c94e1ec2f82f95c28895cfc1c961a3c1905420c1162fb5c0b1d38bc0847af0c05ae385bf932072bf5373f7bf203be4bf043721be46a967be351768bcb2b5c1bca76cc7bc493651bbec2fc5bbe65413bb8c1028ba304ae5b8d96746b8c5c946b893fc46b6074455b5f3d32ab54ee1f2b5416367b3f98d29b2f317fab1c03c6db1b9b89caec60e88ae13f666ad8c860fad5b52d7ad3efc7bad2b887fac905a35ab623f55ab2c30bbaa913bfaaa8f5ebaaa179779a9167427a8b166afa87d0737a854886da787170ba6c36e48a641cd3da5b90342a595d4a4a58c2264a4c972f6
  | 8, 5 => 0xff175aa7ff1600c5fbb07c3ffb7f6cb6fad91c3ef4ea3e47f4d53b27f4063ffcf4062968f3e99500f3b5d1abf0ca0198f08bbb4af023cf4bea6b2033ea52f08fe9c11186e6c9add1e2a438f4e145aa89e079795bdf995cf2def13f23dd4e61d9dbe4cf51da3e4308da1a38e2d85ec19bd7202886d6d9413cd6d774dfd5785759d4950c5cd3360f72d3261dd9d2ef3c3dd292fa8ed0cad57ccf539ec1cd75390eccaea0ebcbf8a2e1cb0bf4d2caea6e3dcad798a1cacc134fcaada87d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2000002081c01008020000002008000000802001040c20810000180200000020080401008020100400000040100000030040200818410208207004000000000010000000002008004103
  | 6, 1 => 0x80200000040000800018020100400000080000802000000600804010300001004000000800008020000004000040100000001040e00800000100001004000000c010000002000040000c0100
  | 6, 2 => 0x802000000000004010380200000040000c010080201004002081800018020100402008040100
  | 7, 0 => 0x2000000000800020000200000000080004000040000000008000000000000100002000000000000000000000004000000000000008000300008000042081c0103000040000c000200004
  | 7, 1 => 0x80000c000080001000000000400018000200002000000002000010000600000000080004000080000c000100001000020000400020000000002000000000800040000800010000080004
  | 7, 2 => 0x1000008000400002000100000000010000400000000100001000020000c000080000000000000c00000000100002000080000800010000200010000000001
  | 7, 3 => 0x30040c000240103000060001000008000200004000000001000010000000004000200001082060000c000000001000000000800020000000000000040000000010000600000000000001
  | 7, 4 => 0x60000c00000000200000000040000000008020600004000080000000020000c0002000000000800004000080001000000001000008000000008000080000000040000600004000080004
  | 7, 5 => 0x20410300008000000002000010000800004000200000000020000c0000000000000200000000180004000000000400020000008204000100000000000000800004000080000
  | 7, 6 => 0x800004000080001000020000c000080001000060000000020000000008000040002000010000800004000200004000060000800018000100002000100002000010000800010000080001
  | 7, 7 => 0x20000000020000400000000100002000030000200000000080000000020000c0000000040000400008000000001802040000400008000100000000040002000010000000000000100001
  | 7, 8 => 0x400004208180000000020000400008000200002000040000800000000200008000000003000080000400008000400003004080000000010000400010000000000000020000c000180001
  | 7, 9 => 0x800000000800000000080004000020000c000080000000000000400018000100006000020080000040000800000000200004000080000c0002000010000400008000180002
  | 7, 10 => 0x10000000000000000000400008000100008000000000000040000400000000000003000080000c000004103000080001000010000000000000100002000010000000010000200001
  | 7, 11 => 0x40002000030000800008000080001000080000c00008000300008000040001000040000800004000000000000020000400000000300002000040000800048020000004000080000
  | 7, 12 => 0x8000040001000028020600010000000001000080000000008000400002000100000800010000000010000080001000000000400010000100002000100000000000000000004000000001
  | 7, 13 => 0x80000000000000400002000100002000000000800004000000003000040000000018000100004000040002000010000800010000080001000080000c0000000000000000000000000001
  | 7, 14 => 0x400000000000000000020080000010000200004000080001000080001000018000000008000080002000000000800000000200001000080000c0000c0103000020000c000080002
  | 7, 15 => 0x4000000000000020000c000000004000080001000008000400008000100000000020000200000000080001000000000400010000100000000000000800010000000004000200001
  | 7, 16 => 0x8000040000000000000000004000080000000000000400020000000000000100002000000000200000000100000082040000000000000000002000100000800040000200004000180003
  | 7, 17 => 0x2000080000800010000200004000080001000000000000020000400008000040000000010000600000000080004000000001000018000100000000000000000010000200000000200004
  | 7, 18 => 0x800000000200000000080000000020000400002000040000800000000400000000080004000020000c000080001000020001000020000100000000040002000000000000004000080004
  | 7, 19 => 0x2000100000000040000200004000180001000020000000000000000000000000000000000000600010000000000000080000800008000400008000000000000048020000000000200001
  | 7, 20 => 0x8000100000800010000000004000040100000020000000008000000000000000000800040000800000000000001000020000000000000100000000040002000040000800010000080001
  | 7, 21 => 0x400000000100000000040000000040000800000000000000
  | 8, 0 => 0x8000000000800030000600000000200002000040000800000000100008000000000800020000800000000180000000000000400018000200006000040000000000000400010000200000
  | 8, 1 => 0x40000400000000000008000000000800020000800008000180001000080000c000200001000040000c00008000000008000100000800000000600004000100000000020000c000200000
  | 8, 2 => 0x8000080001800010000200010000080004000000000c00020000300008000040001000000000000010000000000000020000c00010000100004000080000000010000200000000080000
  | 8, 3 => 0x8000080000800030000200010000080000000040000400018000100000000000001000010000000010000080004000080001000010000100006000100000800010000000010000080004
  | 8, 4 => 0x200008000200001000020000000018000300008000080001800000000800000000180004000020000800008000100002000000002000000000800000000080001000000000c000200000
  | 8, 5 => 0x4000100000800000000600004000100000000040001000008000400004000100000800040000200000000200002000000000400020000200000000000001000040000600004000000003
  | 8, 6 => 0x8000000000000040000200010000080001000020000800008000400006000040001800040000200010000000001000080000400020000300000000000001800030000400010000000001
  | 8, 7 => 0x400000000000000000020000400000000200002000040000000000000000004000080000000080000000000000400000000100000800040000600010000100004000080000c000080001
  | 8, 8 => 0x40000000030000600000000200004000020001000000000400008000040002000000000200010000180003000060000c00008000100002000000000000000000200000000200000
  | 8, 9 => 0x2000040002000030000800000000000001000000000c00010000100006000040001800030000000004000000004000000000000008000000004000080001800000000000000000000004
  | 8, 10 => 0x8000000001000040000200000000080004000040001000000000100000000000000000010000000004000000001000020000400000000400002000000000800010000000010000080001
  | 8, 11 => 0x4000000000000020000000018000400000000100000000040000200010000200004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 351 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 351 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1253 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1248 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1253 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_736 : ∀ i, 736 ≤ i → i < 742 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 736 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 742 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 (range_split z8_384 z8_400)) (range_split z8_416 (range_split z8_432 z8_448))) (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split z8_512 (range_split z8_528 z8_544)))) (range_split (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))) (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split z8_704 (range_split z8_720 z8_736))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 50 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 50 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920937861379806819136378503168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100961__k11_aux

theorem PEqualNP.Outside.V_meta_100961__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937861379806819136378503168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937861379806819136378503168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100961__k11_aux.upper, PEqualNP.Outside.V_meta_100961__k11_aux.lower⟩
