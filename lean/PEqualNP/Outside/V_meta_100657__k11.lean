import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100657__k11_aux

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
def goal_122 : Nat := 0xcccc0000cc000000cc00000000000000cccc0000cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xeecc0000ee000000cc00000000000000eecc0000ee000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfcfcf0f0cc000000cc00000000000000fcfcf0f0cc000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfefcf0f0ee000000cc00000000000000fefcf0f0ee000000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (50, 58), (50, 114), (56, 58), (74, 90), (82, 90), (82, 114), (88, 90), (98, 114), (106, 122), (112, 114), (120, 122)]
def r1sG : List Nat := [26, 26, 42, 50, 50, 56, 74, 82, 82, 88, 98, 106, 112, 120]
def r2sG : List Nat := [58, 90, 58, 58, 114, 58, 90, 90, 114, 90, 114, 122, 114, 122]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [55088633764410]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5820cea5
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280004040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000140014001400140014001400140014020200000202000002020000020200005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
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
  | 0, 0 => 0xceecddff0f2a67066ffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff4f6aeffffffd2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (42, 58), (43, 59), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (57, 59), (57, 121), (73, 89), (74, 90), (75, 91), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (98, 114), (99, 115), (105, 121), (106, 122), (107, 123), (112, 114), (113, 115), (113, 121), (120, 121), (120, 122)]
def r1sG : List Nat := [25, 26, 26, 27, 27, 42, 43, 50, 50, 51, 51, 56, 57, 57, 73, 74, 75, 81, 82, 82, 83, 83, 88, 88, 98, 99, 105, 106, 107, 112, 113, 113, 120, 120]
def r2sG : List Nat := [89, 58, 90, 59, 91, 58, 59, 58, 114, 59, 115, 58, 59, 121, 89, 90, 91, 89, 90, 114, 91, 115, 89, 90, 114, 115, 121, 122, 123, 114, 115, 121, 121, 122]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [56192457136698, 132058321599066, 62893109434682, 91478967270002, 55088650606906, 91376292346457]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc3be905831529b91
  | 5, 0 => 0xbb366a0c9aae62556e277c323a117fb728ca754521df8d6d
  | 6, 0 => 0xcd1a0691a8c1c4c7a4247e8892263c09599af9dd569c0c2d41e4e9c02020335517019fdc0d530b18
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000f000f000f000f000f000f000f000f00e0e00000e0e00000e0e00000e0e0000f0f00000f0f00000f0f00000f0f0000e000e000e000e000e000e000e000e00c0c0c0c000000000c0c0c0c00000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0x3030303030303030303030303030303f000f000f000f000000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0000000f0000000f0000000f000000c0c00000c0c00000c0c00000c0c0000f0f0f0f000000000f0f0f0f00000000f0f0000000000000f0f000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 2 => 0xf0f00000f0f00000f0f00000f0f00000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x290204188204
  | 5, 0, 0 => 0x1452200a32b42055310732a98b3815431200a92a0e65
  | 6, 0, 0 => 0xa2a0f20301432ace0600ca809c0c050cad40180a1b10703006541e206028683c00c050ca77819432a0e07380692a0e06
  | 7, 0, 0 => 0x1432a0e06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x358cdd967e0fe0000c7307e1fcc03e379ff83f8fe7c1c01f07f06c001f83ffffc000
  | 0, 1 => 0xf9309e0071cc1c00037cffdfff00c0381f000f01e7bff003fe0f8000fe001b3d87fe
  | 0, 2 => 0x1f01c060003ff007ce33e0780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x759cdd967ffffe515e735febfffffffffffffffffff9cd7faff9eca07fabffffe515
  | 0, 1 => 0x6110980079cd7e015fffffffff9cd7faff9eef67ffbff283feaffca0ffaa7bbd9ffe
  | 0, 2 => 0x35f005463280500
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92d30b51
  | 6, 0 => 0xb25c85777dacd9be60d528e8595bf14b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (60, 62), (60, 124), (68, 100), (70, 102), (74, 90), (76, 108), (78, 94), (78, 110), (82, 90), (82, 114), (84, 116), (86, 94), (86, 118), (88, 90), (92, 94), (92, 124), (96, 100), (98, 102), (98, 114), (104, 108), (106, 110), (106, 122), (112, 114), (112, 116), (120, 122), (120, 124)]
def r1sG : List Nat := [26, 26, 30, 30, 36, 38, 42, 44, 46, 46, 50, 50, 52, 54, 54, 56, 60, 60, 68, 70, 74, 76, 78, 78, 82, 82, 84, 86, 86, 88, 92, 92, 96, 98, 98, 104, 106, 106, 112, 112, 120, 120]
def r2sG : List Nat := [58, 90, 62, 94, 100, 102, 58, 108, 62, 110, 58, 114, 116, 62, 118, 58, 62, 124, 100, 102, 90, 108, 94, 110, 90, 114, 116, 94, 118, 90, 94, 124, 100, 102, 114, 108, 110, 122, 114, 116, 122, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [59503927253562, 85959984954980, 116780936356978, 94687758804058]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ba35069
  | 4, 0 => 0x381eb0090dfff109
  | 5, 0 => 0xc5f5ba4f970731d7950394407aa3c4b93ff120032a7b50a913f44d4c
  | 6, 0 => 0xfb022fcedfd3f7a5d37497c9afb03a3874fd95824900c2cb31348069
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a151514141515141415151414151514142aaaaaaaaaaaaaaa8000000000000000550055005500550055005500550055008888000088880000888800008888000155555554000000015555555400000002200000022000000220000002200000054545050545450500000000000000000
  | 0, 1 => 0x2222222222222222222222222222222311111111111111111111111111111112aaa80002aaa80002aaa80002aaa8000005500550055005500550055005500552222aaaa2222aaaa2222aaaa2222aaab55555554000000000000000000000002a8000002a8000002a8000002a80000000000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615424304
  | 5, 0, 0 => 0x273c5502731550247b5524735a6029735502463550824735
  | 6, 0, 0 => 0x2d7ec560024735502d47f562d47e5a702d97e56082d47e602d47356
  | 7, 0, 0 => 0x2d47e56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 32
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
  | 0, 0 => 0x373bdcef000dfef7fbfffffff0000338e0f383cf0006c01b03fff0003fff00000000003c00dfec0000
  | 0, 1 => 0xf27909e4240361bd86f6ff03fc0ff03cc71f0c7c30fff93fe4fc3ff00000000c03800e003c000003ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6f73bdcef3ffffffffffffffff96aeb38e9f3a7cf591ed47b53fff96affff5481a546953ffffffe5aba
  | 0, 1 => 0xa2610984241767bd9ef6ff93fd4ff53cc7160c5830a6e12b84ac3ff96ae5ab0c83a54e953c000001a545
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x94d04b5212beed89
  | 6, 0 => 0xc9dcc0d147cb630814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8010080100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 102), (71, 103), (73, 89), (74, 90), (75, 91), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (81, 89), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 90), (92, 93), (92, 94), (92, 124), (96, 100), (97, 101), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 114), (112, 116), (113, 115), (113, 117), (113, 121), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [25, 26, 26, 27, 27, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 46, 47, 47, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 57, 57, 60, 60, 61, 61, 68, 69, 70, 71, 73, 74, 75, 76, 77, 77, 78, 78, 79, 79, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 92, 92, 92, 96, 97, 98, 98, 99, 99, 104, 105, 105, 106, 106, 107, 107, 112, 112, 113, 113, 113, 120, 120, 120]
def r2sG : List Nat := [89, 58, 90, 59, 91, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 109, 62, 110, 63, 111, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 59, 121, 62, 124, 63, 125, 100, 101, 102, 103, 89, 90, 91, 108, 93, 109, 94, 110, 95, 111, 89, 90, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 90, 93, 94, 124, 100, 101, 102, 114, 103, 115, 108, 109, 121, 110, 122, 111, 123, 114, 116, 115, 117, 121, 121, 122, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [95791585835610, 124482064376946, 51811522599482, 101530635229530, 33223039146554, 87063808261732, 62893109434682, 86995355002201, 101289242999386, 95894260759154, 118022737585266, 67204902708282, 95920431195225, 66204529285434, 117884759729266, 84924914350692, 94756092467556, 60608186833466, 118108704037220, 117781814731865, 50707715938618, 30147168068697, 95792458250841, 60608086169914, 101530534566234, 101289008118362, 124482066397810, 87124203955289, 67308336280122, 51811655967802, 60607614772282, 51811739853882, 60607748990010, 51811522992442, 118022955689074, 30147706971194, 132179521853754, 95791582176346]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 8
  | 4 => 33
  | 5 => 210
  | 6 => 1361
  | 7 => 2948
  | 8 => 1148
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0008554d9b6e9babdc5aef7aff31b2190ce60345809585e53e71b4801a43635
  | 4, 0 => 0xfccc5fd4ec2052dadaee9febd0e5fcc1bbb276ffb8ecf9deb4cabcc8b37e9f63b23ebe92aa0349859f1a5f6794a7f1f9927125568626d8aa8577e9998304dd2877c8732876ff724167502b406287d7b55ee8e1285cb1a6305631d5e15466fde150e426d44beb29a345b4e95a3508dc601ea9507713c91caa10d6bca10606b1a80369e5ef
  | 5, 0 => 0x4b9610e848d9448d47fcbb39474664a144941b6844313535435288853ce3fc613c1c0efd3bd2416b3b8b26e7362de67b35d08b07341dfcf9339f6585338f2807310236723041039c2fdc90bc2f6ceaf12d456ba72c77a2572c37ef672bce1b072b8080d02a672afb29a4d497282e5fff2799fa9e261cf609261a307e2535935921c909142196f97f20e8dc9920b84cff2027a91c1f8037d11d97f7241c876b2b1baebb341ba96e58183643c11728b91a16b46a61157e6c87156d26d1112d172710349a120f8369850e33602e0c9fc4130c3ddc190bc6853c0b48819a0ae6eb0509de31ae09662fe809505af40909b60e080bdcd506dad06006d8908c05cd75fc
  | 5, 1 => 0x990bac5b98bd2e9197b479f79649726e93b6d1698f3534dd8e2138348dccd3038b8928488b78eaca88a8fef387623e24873d995387328a5b86f47c6a86b2d72385e3f07183ed72a4833b576b83266308830b6a2c7fb88d7a7f9fb56c7f52452d7e83a2a77ca6fca07c3958637a899c6d7a73a3097a0276a7782ca92677b692d675d1e7a97447b1e872b479e4703141836c44d7626beea5e66844db2466ea532865defabc6541122d644d876f633f028d6292a8e860d66f1d60878f2e5ec2534f5d1d4a1e5ce79162596cd162591d2398577cdae0576126c155cc9f2c550493e553e0b9374f8bcef54f72836a4f2322e34f047bbe4e5dce784dc2c7744db0d95d
  | 5, 2 => 0xe3e87ea8e2bc948ce113181ce0691f84deffb043dd2a05dedc9f5aefdc5b6358da48efe9da13fb67d98dc6c9d8ac14a8d7e313c1d4ee15bdd4d61205d49d0f71d2782195d052f58ecfd54669ce926addcdcbe0dbcd759eaecd4bd096cb8654fdcab39fc6ca24b939ca024e99c95c1740c8426fcdc7a203b0c6090d6ac49da868c3c82bafc360946ec24fe86bc14665afc07da662bfcc82a8bd6caa20baf50acfba93a7fcb9ec4f4eb970bbdfb8ac13feb4046e4caedea93cac86dd5dac00cde0aabff91caab7fe49a9bb1b83a96dd199a92fd496a91e1b4fa82dc089a6c94ba0a5b80005a493684da1cb95e4a081ac689ea3c5dd9d738caa9b52e068994b7ea0
  | 5, 3 => 0xfda7f039fad325a5f7d7d2a0f671e973f4189694f38ef19cf354c6d6f04d70abee0b450dedbe010feb7259b4eb3fdceaea757fb6e6bc5ab7e653f1ede5657ad4e4c2f5f7e466422e
  | 6, 0 => 0x9ce0d3709cb885009a901a90975479b091d497308f5e705089300d20863b3ff086092a9085c2a2e0850552b0827447f0808b99c07ea117407c58ba507b39d8e07aced20079ff10e079a016a070b92be06f496e506ee78d006b27c8c067903de0641cbc4060ea40705e4faf905c06f230534373504d3840004d1722704865a17047c4d1004790e15046594af0463eb0a0453b61d04426fbe042b23930425aabe041cb5240413ea6d03eb20ac03ae4eb303aa6b8f02f59843029db88302710a8a026ffac80235f1fe01e58f5c01e21a6a01c849e001c6b55201b1e652017cc558014ea2d2011f1a86009542ef008e1edd0075262d00651a65003fdc580025a6db
  | 6, 1 => 0x19670732193aa8f418c60c86185988f81839b5c217f6bf5a17e2cd7f17b1a06717806ee016ed304816eaee8416acae3815a4d4271564e4db15501d37150ba98914f0bd6f14eae92314e6531a1486977c147cd179144d4ba113f8598a13f0988113d2d9e813a4e03213a0ea8f133b91511333a42e1310615012f62ab6125e7385121c7c2511cc76e711a5445e11a1af1e1190ee16117d7ccd116679a4112d1727111b822710d64df3106faacf1063bff30f8edcc90f1860cc0f16fb550de37d680db140450da7dbd80cfe3da50ce9e3d20ce315090cdef9430c7c13100c67659d0bfaf50c0bf165560bad2a6a0b160aae0a9b498e0a336b660a2f024c09d210e4
  | 6, 2 => 0x25f16a1725a4073f259fccc7256e8ff32554cb7b24d2b392249ca57b246bc92e24576de8243a279324331a0c242b6d1823d299f723c328a6232f8d6f22e2d36522c319ec22b3a2d022640763222c3471221e16f921fe232b21fc2f7521f4776621ed58d621b7d722213c20d7210a1b2f20c68e73206f75b41fe900291face7001f8dc9211f2a9ac91ed3bd641ec90da51ec6c5841eb688061e504ba01dfe42be1ded351c1dde851e1dd61d341d97f7241d8307a81d7b9eeb1d7b666a1d4bc0e11cc891d01cb8861f1c8990af1c876b2b1c7f7e491c62f8a41c081f9b1bff80f41b9e96bd1b77dd1e1adf24fd1a9fec761a9458241a52eedc19e9b31319ded225
  | 6, 3 => 0x328f698332836c8131c3d7d831bd5b1231b1163930522351305046db302f142f2fd4abda2fc46e5c2fbccc882fb42a582f7f51f92eae53812e71df732e69cbf72e52ea262e46e5562e32cac32dccece62db2f07e2db1fa702d6f445b2d19f15c2ceade952cac41d02cab792e2c6866752c5aabf92c2dda752bffe83f2b628c232b6109312b4d10002b25f3822afe22fe2ad3714d2ace788c2a9cff042a640d212a3f65d929c433a4299f92eb298cfacb297bc57c291a03c9289227f5287c92862869864f27f67b6c27e2a5c327dfe03827c0f9822753fe0f270efaa7270d9af626ac2c2a268827dd26876dd8265faba3265b572326479b93260a110525f9be63
  | 6, 4 => 0x3dde24393dce6b9b3d70cff63cc953333c8f49153c7b55673c55b1c23c2d6d2a3bc2e1743b49bbed3b46e0e33b3ea50c3b2a9b943b03cd293ad69e413aa615583a9adec63a7b6a573a6eb0d13a6b58ee3a57c29039fb191839d1572739a00e4b396569a03951b17b390bcc2938a93bf7383c0aeb383a8972380d5cdb37f5fb6e37ea9a4a37dbcef537d9cf363794270f3768ac973759d6423707df013701c37136f0d71836ca029936b1cc88368246b0366fd6a236638e15363c1c943607c31f35f7530835e32a0235acea1635a915c735689f3d351c3c1b349a6f16348c609e3456281e34517734343ddd1c342a54a234053ad833d8c03e3382d4ae334eba02
  | 6, 5 => 0x490631db48e29e3748d366fe48c4ff6148a5ed43489342624887c52e487e1c314831da7347bf107e47bdd9e4477d0a9c4776b1534775ee5c4766413c473dd5be46d9b8fa46bc004846b41d8346ad7cad469a05ec4659cb22465861a24620ca5f45f6e4ef45c51652458ce17f457ec0b645308275452e3c1844f1da7b445c918a442f1a90441b9c84437b82444320af3f42dcd0e742befc8f42bca44b42798ee74270a254426bf7814268dc254232ada64231879e4226e9924216f23041f8eb4d41e34521418f44da41405d84410153aa40f01ed340cf6af040b76d7a406b17814032a002400c9c8b400170b13fe62b543fba22c13f38c6973f09caf53e57c30f
  | 6, 6 => 0x5555a49954cf660f54711ccb5439c86f540e400654005e5a53b69466538e2391534e42d1530e708c52fe330e52df9f5a529c5f8c528541ea525f0d07522f309251e9256751b69f645175f18651637a745135ed5c512770955100fc8c50de3dbd50dad78050a7b4cb50a57f16509be469504c369f5014696a4f828ed94f1f152f4f1e886e4f11c8ed4ed421e64ed388a14eaafcba4e9dbc8c4e5d17a64e30a5f04e2461d54db9959a4d9787324d4634064ce904d24ce779a24cafd5224cad93404c96ab504c953afa4c861e9f4c2c8c934c1573b74bf38a434bcb15654b90a4104b830dc74b5a40f14b0544ed4b02ac024aa5fac04a722e714a0da06349106f11
  | 6, 7 => 0x62d8219e628b6c5f6273bf0f626e7605623f4930623697af62231d9f621727f061797dc4617534e66148a8e1613ec604613c120660e7c7b360cc0fd16084e1806077cc4a605e5b326026fe095fdc88e85f34755f5ec0473e5eb0be4f5e8aacd15e84da7c5e55f9ae5e4e5a3f5dbc0a4b5d5f96a35d3febd55d1ed61c5cfef36f5cf97a5b5cf1ad3e5cb767f15ca5c0405c819b625becfe4e5b98ae1f5b744e935b2cf0bd5a93c1df5a901e635a7851315a74356b5a5d507d598ee60f5960bc74594311d458c2443558a68a0e589889245845787a57dcf6d1572f107a57141ab5570c6b08568b232d566e542856429a75561d888555f1665655d237a555b13f1d
  | 6, 8 => 0x6ea17d276e9c1e8a6e97317b6e07327d6df6f4ff6de139446dbd0f0b6dbc29346d4f10836d13cdef6d00fab06cf3ce956cba3d756cb2075a6c9e4cbf6c7582416be762126be73f656be3239f6bbe70c56b1993346aea88ea6a716c326a309ba36a0a8ade69efa3fe69ed578e69cc4a926979630268ad12bd6861faa66860374a6829fa2e6807925567fa116167d53a0b67d056d067b9f27f67aa412767789f8c676bc1a2674b7ae5672b6edb6729436866b1177c669505e7660fbd1a65c0bd2a657d2e3a6540bb34652b54966527d8426515ab0864f5034c642a49b8640e400c63ca23f763a8534c638ea1b2637f57816373ea69633b786263277822631db8ed
  | 6, 9 => 0x794915c479338047789afcba787a733e7866427b784495017802b35a77e4c45777cc19e677c5e18b77b692d6774f1a727704611e76e0827276ba0cb97613aa5575e2df4975ce25ea7578bc9c756cf263754ae385753583a47526b2bf7525c714752128087511f16274d1bb3874c17b16747d4e3d7425986d741a191f73ffffd673f1e25e73f0efc972e207f472d7044472ce9b87729b01b2727b8fd27244487b72166df171ecaa1071ec04df71e3324471b9c74071b8af7471a81dd57154b370710b64df70b26b9f70aa29c67099c48e70314183701fac837009635a7002a95e6ffd165c6fe3dd9d6fa0baf46f8715ef6f6609b36f5c767a6f1c74b16ed6f30b
  | 6, 10 => 0x8498876f84737339845818ae83be50c983897628836b2d9e8361a0fc835edb71835b9844833fe8aa82b83b4f820cdccf81fee29a81c62de6819caf0d81531d5e80fd4add80fbd89a805a8623800b7c407fc6f6717fa4bcb37f87e1a37f54d1e87ef752cd7e8833e67e7cb85f7e6cac5a7e3ab7357e2160d07e09186f7df1358a7de437d37db85dc07d84a7b17d6c540f7d5575007d4d1dc77d44675f7d3228027cbf41307ca986e17b4929e07b3473677ad772747aa4ea557a806a937a7c996b7a75647d7a42825a7a3859a67a32842c7a2d37507a13624c79cd74b179cac38c79af6fc6799b9cfb797fe9ee797c42907976ee7e7967365679640b89795c0ff3
  | 6, 11 => 0x93405fee92fd99aa92d84ac29281f36f922df47891e5d7f2919dd6be918796dd91267ab39122d6d390952a70903abf629027f8df9026a7a18ffe184d8f9fde388f7fd28d8f7841cf8f4150148eef38848eceddcd8e43bce68dd4b2688dc84e748d96acd98d6c38678d3facb18d1c4c9c8d0099bd8ce709b18cdb9e198c9852738bdb09aa8b4baf758afb6b4f8a2d2f7689df3c3689d79ba989b192da89ad9a9b89a129608962e8958945856f89142f9c890e09fe88412aec87e619cb8763092e87517cb086a10851865e3c678630333b86166edc85d1471385c528b98589192e858214c6855c73318548e40f853bfdba84fbe60a84ee62b484a4ab7a84a402d3
  | 6, 12 => 0x9e69065f9e1f32069e1be2129dec5c3a9db8fbdf9d696e769d588c439ce7130c9cd2b4c79c40f05e9c2060879bbb8cbe9bac10fa9b9f7c389b962c629b7bd4e49b58a68b9b29d4d19b13f4c89b0223519ac2ff709abcffb89ab2eb6d9a584fad99daa2e899baa38e9988c66b992ded629902747498faa8eb98eafeac98ae370b988a4dde980ff68597fd266c97b985e697b460aa977d9be1974035479738412b9729722c96f7709c96b42c8796a5ab3996a21f20967f799496785fb7965048c59631302095d2d8e495ce396d9582e5289561f12d9505888294e6c8a594bf4f89946f975a94480fc0944033fb943f74859416bf989410bc4b939bd7319353cb26
  | 6, 13 => 0xabf0bca9abc28b4bab8ed6edab78c38fab338153aaf7b49faac8f081aab41244aa4ca419aa100c7caa0712cfaa044d44a9f3ffa0a935000ea91fb01fa91d72fea8f09d58a8b137f1a895137ea879ff00a872ddc7a814996da7fe8cb0a7ccdb34a7436e64a6af55eba5dad07ea5b325daa574e3b9a56f6adaa4a64133a469b6f1a4416bbaa43c6942a38273fda3625099a31f8dcaa26e0f41a251c4a0a1d8c65ba1c1f898a1c0cea7a188500fa175e028a1744eb6a16d0681a159b8f2a15280b4a1373b57a0fba3d5a0bd2ef5a081ac68a07187f1a05d39e1a03d4d79a038174b9fd797259fc0c42d9fa92b9a9f98d7fa9f8be6599f4b4a0a9f43e4c09eb92d7e
  | 6, 14 => 0xb7e914f9b7b98f21b7ad1addb798594bb7305a57b6746f94b66f50f3b65bea3db5b9c429b5a5cd0eb588bfa5b4f4d58db4dbc6c7b4d5e9d6b4c8ab06b4b3c42eb4a0b5d6b484353cb461ca33b402af8fb37d4853b330f0e9b32de9fdb322f903b2f695dbb2bfa1f8b2536edab21a17efb1f8874db1d22397b1c2bb03b1c02771b1a7c703b16b8073b169cf96b14498f3b14341cfb078b7f5b03e0186b032468eb00a81ecaffd4384affa1342afa17c8aaf9aed8caf918876af1ebb04aeff87bcaefd03b2aee45d3eaee3acd3aea33699ae6e4c42ae4c8d17ad91b5cdad90c75fad83dd49ad37dcd7ad31a9fbaced3afaacd771dfac8058ceac79994bac592e61
  | 6, 15 => 0xc23c05efc21ccd1cc1cca1cec18e893ec18e6182c187d3e2c153cc40c1433f83c11ed75ac0dd9491c0a1405bc08ab8c1c0898a52c06a13a9c067cfb8c009b375c0029eaebfe663bdbfd490a2bf814107bf6c4c7abf5f408abf446e33bf3da5a3bf38e649bf2e0c2ebf191d62bed0df7ebec6be75be7f4daabe5203cdbdf8c20abd58f4f8bd4fa6e4bd3c3391bce90048bcbaba89bcab8960bc61aec7bc46b902bc230078bbdce0babbbb924dbb513b82bb38011abaf73eb6ba8b4b9eba5d81d2ba202625ba1a5619ba02045cb9f8ae9fb9f19445b9ef5774b97d2174b96108cfb9533af1b9450f5eb912e660b8fd3e9db8aec7cab89ebdf3b850695bb7f66e54
  | 6, 16 => 0xcbb9cd70cba6c32dcba404cbcb2fdb58cab14746ca1b0b9cc9e8f563c9d5d309c9b9eb56c9439cb4c8ee55d6c8da89a8c8a8db8ec89b2f05c899007bc87d8d5ec85a166fc85693b8c7ff3d66c7e005e5c7d0d428c76fc60fc75fffb4c75b8147c755bbecc7437137c73ca54bc72d0399c714a005c6f4f36dc6d96467c67d4cc8c60a8e65c5f4c25bc5d889f0c5cf0c20c5c9496dc5c17de4c5b90befc59bf5b0c5898617c4ea6010c4decf0dc4c9ac2dc4a4b1b5c4919557c46b4bb3c4496a15c405e489c3f6f3a7c3a8607ec368f419c358b69bc3577abec349f439c33b92f8c33307d4c3306028c3285121c30401abc2f80519c2f5623ac2f4e961c2ce4e53
  | 6, 17 => 0xd9655566d960959ad8d62860d8ceede8d864823bd855abe6d8088143d7d9f294d77a0d56d77441ddd755e02bd748b71ad6e8eeb3d6a4eb6bd65053dbd63e032cd63d5dcfd62ec34ad5c057f2d59a1703d539b2c0d4f9a493d4d4f10bd4c30969d48c598fd43dd14fd3e2b594d3ce6df6d3bc8a5bd2cb7ae0d267419dd2665c2ed24490aad1ef4e40d1ecdbc2d1e93464d1df8b0ed19af623d17802f0d10ed3a8d1014615d0f02f3bd0d524d2d0bcd9d0d0a34751d076db8ed03ec016cfd4a4cbcf8ef8eccf84cd64cf72ec32cf364fcacea03bfdce28adb5cdbde71fcd2ead3bccdcdf74ccab3dd9cc7e77eccc5064d0cc4207c1cc36af7dcc05250ccbdd043f
  | 6, 18 => 0xe3afffeae3a798c8e38078dce34217c4e322bf36e3157cc8e2ff3c26e2f4c0f1e2d8c7d6e2bd823fe2b3ffe4e2aaff8ce29ac4aae2441306e23b3ef3e2312430e21b5ac6e19cbecfe18c8151e1812170e1321d97e1311359e0ce2113e0b32b4ee0a272b6e0673f11e06711b4e05d2cebe050451bdf687a1bdf59a15fdf4548b4deefb598ded9f9dddeca413fde72926ede6e76a8de2670e6de211312ddb913f9dd8c5e42dd7ba09ddd4e67a4dd111b69dc7f1ec1dc71062cdc6419f5dbf92181dbcd7b5cdb99bdb0db955535dae61827dacd5293dacd0affda85646ada613f44da44bdc5da38032dda06c552da04e15cd9efb407d9eba793d9c8c102d982fc02
  | 6, 19 => 0xef4c1a07ef06e5a7eecbcde0eeb372fbeea976f8ee7c6c2bee67d3e4ee4af9d0ee3b2b41ee20c12aee1c2cb4ede4d075eda968e4ed11cee2ecc688bbec79dfd0ec75b25fec261583ec2076f8ebc22e38ebb4e700eb72e0c9eaafa2a4ea4fd9d1ea092a48e9c1e7f7e98f1806e9680186e9588eede92b2ef3e90fec45e90c9996e8fd0373e8dffbfae87286f7e86216e0e839ab62e824142ae8106a64e7f845f5e7ac0757e76ce2fde74f12ace704dad0e6e12b12e6c69066e6c0ebf6e6b38365e65e05c3e6575dace6355d37e5f2eacce5c28fe9e5834501e57eef48e4f419a2e4f32b28e4b04cc2e4a865eee4791643e469ef2ce466422ee42fb8f1e3bad233
  | 6, 20 => 0xfbbe0e4afab44df6faaa7578fa9a7e07fa827722fa805e35fa7f0f1ef9c86727f97db229f97212d2f9317988f91739c9f8fc93e9f8d22f5bf8c48a09f8af0fa3f8a87676f880a269f81fd9aaf7ec239bf7880ec2f74b0d6af6df2d6cf6dc4931f6c8dcc4f6594e0ef63c6b87f5e6eb4df5d78a13f5a222f7f4d70340f4c6125ff490ecd5f40cd23cf40a4630f409b2def3fa08b2f3db74fef3bbc866f3765b33f35ae2abf357ae59f3284a41f30a1fe1f2e23436f2d1635ef2c574c6f2a0018df29c8539f2965fc7f2036e3bf20238acf1fff08bf1a38a6ff151f458f14951c0f117b025f1103f0ef0de5299f0a2c604f01d48bdefe0c809efc71741ef72f422
  | 6, 21 => 0xffc15951ff675fbfff57df3bff2d3127ff202515ff057560fe4402bcfe07a393fdd5a8a1fd80ec4bfd66c467fd58ce12fd0d445bfcbc012efc8ff7dbfc6f02e6fbcb52fc
  | 7, 0 => 0x5356f3f0534e27e0530861a052a474c05115a860508f76c04e2684b04e05b2604d04f75049c212e045ad59204149159040352d803d8d98203ab2eb5039d8bc80392df6f038ed979038237f1037b8987037872b203652a72034829b8031333420308928502ff5ee202fecccd02f6ee5302ed7fe902e3c52702dd727602d6b59702c62f3202c3a51a02c0323a02a8b17402869e590285c8da02670a5e02608f56025be685023d17c1023088800209e45301da584001d9bbc601c8edaf01c7c30c01c1d4af01c0a2e701adefc001a020d9016d24be0151c799014b17eb0145ee08012e84250104198300c27d4b00bd337000b040de009cca1d005c8f530026efe0
  | 7, 1 => 0xa5779500a35e04f0a16b86a0a15f3e709f56c9e09ecdd2d09c7034909c213df09a901a9098f4acd0983d093095681530947328e09148d1e091053d108ff05a508f56b6408b4f0a308b20ca80891d3ec088a5947087b508f0877c89808756717085c46f5085c2a2e0858b50d0854b3340802870e0800c97f07dca6b807c812d807c502a807b3f6a507afb533079ebdd6079798d60778739c075b52c50758499e074bbdc20748f837073dcaa5072f7f9a071d76d30706b2c406f497cd06eb86ba06e6a5af06d3b6a906cb4f9006be0edb069311150681b6bf0650a42c0629357b060dadcc06059bde05f64e7405d5d5b505b0d54a05936841055d923e05566afd
  | 7, 2 => 0x11ed677b11af082f11a581a2119b4df51190ee16115dfbf9115c0b7811452137113255d91129b4bb1116dee61100ace410fa400110e8bd1510c2f50510711859103f057d101d8e9e101631ce0fc744db0fb4034e0fa5401f0f77f4100f3ec5f50f1eed950f0a59680e7fe8620e393a150e18e35e0e150fb00de4d8cc0da7dbd80d4d055b0d41ee770d3044cc0d2a74c50ca660d80c88061b0c7697f70c72c9d30c58f4850c52c6710c451f2e0c33e2950beef12f0bda75390bbba5cf0bb963950bb16cc90b802fe30b7535f20b4e86960b4507a70b3b99760b37ca880b2a34c60b1545f70b0bcbd80ae790840ae101ee0ad5a8130ac65b250a91bd830a7485a1
  | 7, 3 => 0x17b81d9317b4472e179f56e0178e88c91784a5ec176dceee175e0d31175808f0173e0bcc1727e3de172286eb17219a4d1720c0661706d02816fe21c316f4d72516e688bb16e0664516d9da4616d4325316ba2c22166030cc165ad6cc163d5819163044fe161db57d15ff762c15f5d88b15efc27f15e8342015e7beba15e1007b15c96317158ea45c15533e6a152fb4ee152e337515245098151ebffa14f1262514e9bf2214a27132145506421443a93313f0988113db80c413d5a2bc13cca60e13b644a213a5768b139202bd137d159a13675ed81361064e13525e141335302c130fd46b12cdc20112a98643128721a61268faa0122b43041217d218120d0f3e
  | 7, 4 => 0x1cf51ab41cdae5cf1cd9d5571cd5ccc51cd1546f1cbc460c1caf01861cadccc41ca899fe1ca124e21c9b82401c8e841f1c71e4881c1b4f211c135e181c0f84c21bf686361bd7173a1bc966091baa94c31ba487b41b93884a1b77b3c31b71347e1b6db82a1b675cdf1b4ae3291b112b631aefe2661ae869901ad32a771abab8251a8af6b41a82b8fc1a7a907b1a62c6ea1a57d96b1a565cc819f6988819edad7f19e3636419dea58d19d4989619a4fbc219a3b79719a0df1f199e9be8198ad642197d745f197966591919e2161910df2a190ee44f190d62d619011df918e4ea4e18c96e7718c30b6f18879ead1885cd5418755d3d1815c0da17f3691517bf34b4
  | 7, 5 => 0x227764612271615e226e5fe42262fb7b22508b892238671a22290fc9222105b1221dd0b421f97daf21d7fe3c21cc120b21b6d0cc21af3d4421a1d7c62192358f2174f911216f51192158a4ee212fed4420ec656720d44a1520cb555720b904b820ae5540208cfc252086e9f0207ba2a3205b4efb20312733200418631ff036351fe900291fd811c61fb56d7a1fb278471fb1783f1f60509a1f5c86281f53c7001f0d534a1ef58d7c1ee4a5a61ed3e9f51ec9a6f71ec773911e6fda161e6a2cb51e4bb9171e42d59d1e40eba91e26eaf61e106b711df8bd821dcce8281dbcaf411d821bb21d76ae9a1d54a8761d47c8c21d207d1e1d1043301d0e612b1cfffb46
  | 7, 6 => 0x2829122c28025eef27b71d74279ef905278b7ca527805611277d11c12763609f2757fe68274327e3272ca48627240e7a2703bee126dddf6726c083d6267a268c267858ab26668a43263ee7db263be1662604191425fbf88525fa37ad25ea264325c8bcd825c134f6259602d1258e4f992543d5b8252c5761251ff9a0251c576524ed4d1b24c6e28524b2ba8124a7126b249ed592248f15d724743063246cacb8246bc92e245979bf244f18fe243a279324115f1d240d4f0f23daaaca23d66c0123ca3ab323a126b0237c2733236e2908234d7525234cbabb233f98fe233bb589231e03d8231d34e322ee679722de9fba22c8616a22bed46022bcc22e22b4a6cf
  | 7, 7 => 0x2d6574822d4b4a562d4a41062d458a992d3c4e342d2404f52d0bae422cf997152cd3970b2cc6e9a02cc663a72c98fdbc2c8aa4522c6d3bcb2c5edd722c46766c2c0395712beec9102bbc8b712bbb73a52bb276332bb254ba2ba14e5f2b9662fa2b92157d2b895bc02b60a86c2b57f9062b4d2cc72b4bddb42b45d55d2b4175362aff62512ae9ebb22ae907422adb17f52abb391d2aafe87f2aacedf72a6230c02a5c92ff2a4ad5c02a23f4e029ffda8d29e34875297bc57c294ccd72293cc1c1293a71f92931c02929118cb729018c1128fb3b4428e9e73f28e7344628c747de28b34ca628a985ec28a5e6ce289ed4942899f5ac2891e9e22879f2b5285c4dd9
  | 7, 8 => 0x328181fc327dfa05327d376f326242f332607e9c3233e70f31fa49f931e7888831b1172131667a2a3151dea3312906ef311bc6c130f8a76830d78cf930cc821c30c1874830be633530bb446530b1fb2c307f41a03056d5993043c9653029bc5c30166e86300855542fe11d9c2fd41c552fce003c2fc5c9d62fae21812fa440a72f9746aa2f929ca02f622c852f5f6fd42f591bec2f4f3ae72f4da7b62f3605002f2ddf572efc0c8a2ee22eff2ed47f692ec3067e2eb0408d2ea2529b2e5aef112e30869a2e2d98992e1b1a982e1b004c2e0a8a5a2e08965c2df55b692dd1e7c02dccece62dc2dfc42da88bcb2d9f7a2d2d993d4d2d920e5c2d8fa4172d84f1f1
  | 7, 9 => 0x38153caa380bdca037f5fb6e37ed4d1737e6fc0437e6f41937d726b937af075b37754f5e376dc589374b704537472b90373c43c53734ec3337246ae4370cfcf836f73e8c36c2c61036b1bf2b36ae2358368c4a3b367e9fd2367e3a4736601ed0365c1b03365aa9d43652973f364a85543621d650362166ce360c2dc63607575c35dbc0e435bc405d3582d5673580e82b352a871635223f6635146f9134c2984734b1ebf2347ab70e3441319e3416267d3407c4b833cd87bd33b233f733a2557d33a0c5fd339a8ba23382ae1f337f06c1336bcf1033534b413352c396334bd9f533488212332092d7331534613312508032d8423c32bdc41632b82aad328d535f
  | 7, 10 => 0x3e86b4693e80882b3e5784fc3e43a00d3e2400eb3e02b9c43dfc73db3df1af803ddbb10b3dc114fa3dbcd7213dab0aa53d8a41553d6d90453d45f12b3d459d153d42acdb3d306db33cf65b663cf23fa03cef58803cabcc2d3c97c1f93c763adf3c7613233c40632e3c3a86213c2cc8ec3c26095c3c185e733c01a6cb3bdd40a63bbfd1513b93fa653b8dcaae3b49bbed3b000f0e3af7f12a3ae77a163a7ddcbe3a292a323a15bdcf3a12801f39d4aad939ab11f439a780e43976a0a93971f254396d524c395d73d2395cdeed395642ba393dcc743927368d39092d62390150a338e602e4388af8173878e26b386f708b386169bc38548d833832967a382d9bbf
  | 7, 11 => 0x4598f8e7455f45b645570b5645553f884552fee7454e73a6454c242044f1f74244f1bd3d44e90a1544c5664a44b8bfaf446036eb445e0ad8445677d744376a154417dafc44046dfa43eb0c7843d6d2d543c44e0143c02be1438d9ffd4365acc6434e2aa4431a00594316f3cd42bf322f428bfec1425cbab8421a610e41e6734e41e127b141dca50e4160afa8412ec8844128b858412490f74108e50440f555e240d2088b409dd7e74080d437406ff8b6406732c9405a00c3404389864019330d400170b13fcc8e133fc7ecea3fa462ac3f66c3a93f61959f3f20301d3f1d89ce3f0ca2f23f0028873ed61ff13ed3e4373ec9dbe13ec5cc633ea76fab3ea2494b
  | 7, 12 => 0x4be2eb4c4bd606374bbd02394ba1a81c4b9e033e4b96cca04b7fd6344b4a51b34b1be2924b0544ed4af7ca634ad662074a80849f4a77870c4a6df7934a3d83934a122ea249dd75b749b2314149b20cd049a2a26949967818498c6bec497b0600496638ed49640b98494dc8ea493c1125491614e1491384b748e36a4a48d1a1fe48a6f855488435bb4873e2ea485b9b8f485aadf0484b38dc48471d16483e998a483386db481161ba480d3d3747f4ffc147c2e0ae47bfe51347bec5694793b53d478b049c4776b23b474270e2472c79c2472b46ac471f10cd46ec3db946ab16ab468e74ce4643079e46343317462622b545f52fd445eb763a45cf858c45a58257
  | 7, 13 => 0x512a4ed8511a28bf51187d61510e3f3a510595cf5100fc8c50ee1b6150a57f16509dcead5091884c508cb812507963dd5033f4515020cc434fe4f54c4fd59d154fd24aa64fd0fd9e4fce385c4fcd1ab84f85a9594f794c924f30de944f084cb34edfaee24ecd5d2c4e6491014e2650954e13807c4e0528624e04f6154deb8f024dd4226b4dd2f6ac4dcfdff64dcb5e094daf51624dac8f334d9e9b624d9dd3c94d9b1f0e4d849ff84d745a754d68931f4d5727714d568f574d005ddb4cfd8d2e4cdeec904cd089404cbf4ce24cb0d6d94cafc42b4ca055284c84b7a04c83a5fa4c5cf5284c44d5cc4c37c6724c33e35d4c30b8a94bfd3b3c4bec6c984be80384
  | 7, 14 => 0x568b717456887ab056832d61566fec9356468ad1563cbfc755fdf48a55eca32755cf124055bf85aa55be50ef55a24069559d3ab455884650556ef3b35561a41a55601229555b6abc554ca5bc5540c7ae5504e78254ff352254ff0d6654c5c3a154b9a3ca54a85da1549851f05497707f549072755476faa3546ab4455465cdfe5462dc165442c47554323c22542b18a75422d80d5410e65d53fe502253b93c0053b74a9a53a4f46553877f185336fdd75312c76f52e892b352d7e4e852bede4352b0fb3c529eb812529265b75275974e521ec529521abe455205269551e964c251d1e6ce51b27c0b518db77e5185f6d3517d8ba0517d032a5165e34b513b055c
  | 7, 15 => 0x5bc4bcc95bc1c96e5b8b3dc95b50d13e5b2f385c5b1afdf35ae63bb05abff3265aa9b1995a9d9cf05a82492a5a6aa0d55a6a8b695a659f515a5679105a4f1bf45a3f1ea55a3bb7835a25d2055a1bef285a04736659fde2ca59df87b459d3124059b96e7759b0721d5998ce0d5973576b5971588e596e5c37593190ac5913de8958e63e3958c2443558ad262f586b5a9a584c301f5830b5a3582e95fb5821f3d6581ea6435810bbf357ef206b57d852a857ccd25a57bbc01057b1f5d2576a25dd5738a9f5572a3662571f670657105f875708b2f557070c4f56f8a74456d92d1d56be6d8f56b52cfd56b5173b56b3e7e056b3893556a319c9569d4a9c5690d60d
  | 7, 16 => 0x61f330ba61c4ca0961b207b2615faeaa61534d43615284dd610e0eaf610723526105ed1760df4a9160927ba8607aee0f6066503d606293f3603d677f603392ad6026668c60171ebd601628c45ffcddea5fbf91bb5f77a7ea5f722f0b5f04d23c5f0410315f02e4255ef28c9d5ec709475ea905645e83809f5e7a70745e77ec1a5e2cc5b25e2af37d5e21f32a5e087dba5e0501665dfd2e695ddd22a35ddd122b5dc8f5745dbf7c615d94d46e5d8b50955d85382e5d557ca95d39c2345d2a089a5d2251fb5d2039a05cdf973d5cc5affb5ca815a85c74f67a5c6f7e7f5c6f44e05c6f06355c5f392f5c5e381e5c5971995bfa40e15bf9ce315be9bf4c5be1c1aa
  | 7, 17 => 0x68c8a28a68bb24ff6884795d684f5148683eb3896810395f68055a7e67e87da767dfa94067da7d6667be211367ae4f0f67938b9067789f8c6770f19467626fc16760548a675cdf69675af30367429e446714e3fa66fc8cd366efff2b66e9484066c92d04667c5d7c66545b966620dbfc66028f3c65f834e665e403f765a3f96a65919b1e653b971b653645846522b22b64fab74e64e7d4c564cfb05664cbb4b26495105d6482279c6477d9f76451957a6444381b6412c20e6401096263e67dd563d7187c63d279b5638adff963598c06630a18df6303950a62edcbef62e8ab4962d1bbfe628ff35b6275a1f86236c44d620cbce16205ebd86200f11861f799d6
  | 7, 18 => 0x6e68de6c6e295eb96dff6f096dee6d9f6de78ef06dd71ed96d33b51a6d25bd346cfe579d6cf3ce956cf2dada6cf2899a6cec92016ca2f2a26c90cb956c8448876c4c33a66c4729b16c35f3ef6c1d2efc6c0ef7276bfb4b7e6bf1c49f6bd4e7c86bc38fa46b9f19b56b7f01cc6b7c8a826b6e44a46b47c2456b34f9f16b2fd4496b2975c86b12ba756af5956d6af397156adf05166add70fe6add04ea6adc34cb6ac05b686ab70fe66aab08bc6a7750716a70e4696a5d6d8d6a40c5b76a19099f69fb154c69d17f0b69b6262069944ca76989a0f66983752669745b96695656b36937a9b769352f2a6931d896691f128668f996fa68e6710468e44eaa68c92074
  | 7, 19 => 0x735aef7773528da1734dd0547347d38f72dc285772d1149972bce2ca72b66a1272962d19727c2282725d13127251f0aa72395a887219f05b7212f91971f9328571d703ac71d1ec5d71bf5a4971b9222871afdf0e7199e6aa718fe5f4715f0c54713c407e710157bd70f2bb8470ec57cc70ce1c1070b1481870abd6ca709007b3708f8134708c04e0708b22fa706e71057063380a705eae6e7047e444703d20ac7037742d7036803570303bef7014f6927014b70e700a19c56ff9f4c36fea429c6fe36aab6fe18a426fc74e8e6fb99b076f2940706f0d31046ee65a116ee49ddb6edfc3786ed9ebf36ec677196ea37a076e9712276e9649436e93a4626e6c0d69
  | 7, 20 => 0x77f6ef0277f5cd5477f3687c77cd98d377be71ec779c153b779a698277919002776d562d775bb9297759e1837756b3d07747599877189268770022c676f2570576e76e2a76e2099a76cf6a3a76cb073e76bd7eba76b79a6b768628ac76497d33761e32787609b9cf7603029975fc96b075f169c575e9fdec75d861e675cfaff675b65fd375a999bc758df98c755880e17553ffb375517b82754b7675753cd87c7516bf667511f16274ffc07c74fa5bd474ef8f1a74dd188574bbd4ba748ce2ca747e9d507473effc746f70fc746f14e6746eb095744b2fc6743ee0ce74371f617415c86473f21ba573f1e25e73a42ebe73a2ad4573803e2a736600f473631c91
  | 7, 21 => 0x7c93a6d87c8e66227c5a822b7c4bf31e7c4a36d27c3eca207c35fc257c06d0a07c049b887bd4fcb57bd3be817bcf65ff7bce67de7bb75a647bb24fc07b92d5907b7562417b6994847b4e4f277b4e07a07b4357b27b35e3317b303ff87b2246947b205a2c7b15ac507b0f8c157ab75ba97aa4048c7a9af9cf7a7d51517a7bde1f7a618aea7a4dbe1a7a36134c7a1ba1b77a0d4db779fba61679f6d08479f31e1879a807f879945916797c42907978e7bc796f10ab79604e49795538f87951ed087946ba38792b006d7923b56e790b437178e78dc078cfeaa478c5d11c78af36c1789757187890eee778819ebb786ac26e785591a8783dceec781831677806fab3
  | 7, 22 => 0x8266625e82649a208255a15a82295fee8215a08082125c3081e2ca1681d3c32f81c1eef58195ac7181834a0a818078c38168d1ec816145a2815e45788159c9f081531d5e8142ead8811764368110468180d03c6780b5fa6480b062338096d1e380761e00800b7c407f9eb9e17f9565377f4a576b7f34ac6f7f20a91b7f16c98d7f1601b17f15ce817f0d5c5f7eeebb767ee2ae6c7ee1933e7ebd748f7eb5a29b7eb189157ea4659b7e9e6abc7e6cc9217e4c2e467e25f20f7e1cc0b37df9b7d87df65ff57dd0fff87dab24af7d990a207d86201f7d7f39fa7d71db577d475ee27d3ddfc77d34599b7d2b15527d2177ed7d0305217cfac94a7cf7ad927caee35a
  | 7, 23 => 0x8754db4c8750cffc872c744a8715f0ed86e9adc286d4761386cc72ee8698f625868b433b868ac88b8687d54986815118865fa3068647bd1d8645f2558644c27a85fcbcd385d9911b85d7c70785cc5d7085caad4c85c7d2a285c77d6f85ad787d85894642857a9b808567524b856331c08550838c8539a407851b1d07850b4e9e84e61be584e4168c84b70d6c84a6760584a2a973848f9194847892e484554d61841b1ca48406884283f258eb83d8973a83b5fb2483b573f683b3d10983af9dc383ae670a83abaf398374101e836a57f8836042e583517c8583337b938327345183134f6282ef922682b6e304829df336829bc4ac8294d1fc8285c69182688dbc
  | 7, 24 => 0x8d31ab898d2a907c8d1a424e8d126c0d8d01ff228ce6217b8ccaae4e8cc4c84d8cbb457b8cafb00e8c9d484d8c8f94688c5bedf68c53b7df8c4661908c3351a28c1c911a8c1bf0918c0fcc978bee0bd78bc1e06c8ba885288b9dba548b9bc9e58b7186288b6ea78d8b41456d8b313f378b2f42268b1197d98ac96ee18a9f34e18a4cadd08a3a558d8a344baf89fc154189f3052f89e0e4fd89d827e989c1a69789ad9a9b898c180c896d434e895177728949df09893ffff389260e2888eb1ddf88dc4f8288db1f0e88bb8eed88b09445886a1e118850a225884a06e7880cee8687ff8e7487ef607b87bc9a8487bc1b07878ee184877c792e876543ae875bae16
  | 7, 25 => 0x920fd1ec91e1bce691df1a0991d10b0191c827d0919a97cf91945fd99181ceca9176e2909172b724913f8f67912ca47d9113a2ba9110daea90fb7e4b90f0952e90d4009890cb445290779954906d0b109066cae3904022009031877b9020fabe901edd428f9cdb348f58542e8f4736618f3c76f18f0e14ce8f0439188ee76eb08ee547f88ed7b53c8ec5cd9a8eb24bdd8e8f31768e7adc4b8e7650ab8e6aeefe8e51afca8e4e612b8e4095808e26bfae8e2683a38e2367cb8e2235c08e1d882c8e112fb38e0bc07a8de4625f8dd132278dc931fe8dc0145e8dbefc988db185918d96acd98d61ca3b8d5f112a8d581d288d4c72af8d44168d8d32f1478d321c79
  | 7, 26 => 0x998ff080998c1a00997b641d9964da9a993a6305991a769d9915963698f6b6c898f279c998ef21e698dcbe0e98d1428798cd057098b731ef9886f9ef9885e98e987ee210985a6d169823d743981f8bc497d5e878979656a29736c0d697248a299705111196ec295d96c9855e967d9921966c1a7096165ce195a69de295981966957ed42b9574a01095738f3a95060fa894e8dc5894c06ab994b4569094b35c5a94640375944781f6940a3f2193f2783893e2e94093b4f316937bc7e4936f50929347b7de933652cc9334d6a19303171f92ec477e92ec2a6d92da636592cbdb9a92a4fcfb927c3e88926ace639267466c925870179257759d9254013c9248a434
  | 7, 27 => 0x9e6d2d9b9e6b8d929e69065f9e32ebb99e26c4749e18a1319e176ecb9e103f359e0b91d79dede79d9dec55739ddb5bdd9dc450069dbfc3e49dbd96649da4174a9d94ea5e9d8d93ed9d833d0d9d7852c19d56dcac9d2583679d1992669d1299bd9cf785229cdb8c079cd746069cc7ef319cbc98229cb6c4159ca0039b9c8253ef9c5450049c0cd8479bd8e9f99bc9c8119bab27c59b9549589b8fb2109b7673659b1c88cf9b0e5f319b0d9c679b0985389ac3053b9ab5ef7f9a8db0ae9a5d01ff9a552cae9a53094c9a4de6499a41e8169a383f6a9a1ae87b9a1892b099ffa31e99d853fc99d39a8b99baf1f699ae648c99a96ef699a7df6a999ffc31999572f6
  | 7, 28 => 0xa32828f2a31f8dcaa3120dc9a2d71065a2d4b0bba2ce2b32a2c9a55ca2c36ba9a2afe7d0a28f9fb3a2754b28a264db11a23c6f93a2323327a1ff4b3ca1d88848a1d567b1a1d49452a1c4a359a1be52efa1bba7cca1b8e86da1afdf36a1af4b50a17419bfa16164ffa0fd57dfa0ea9daaa0d8e4b1a0c97d86a0c6f477a0c698b2a0c3b027a0a2db3ba081dd63a07187f1a060c9f4a05aed1ea0399540a02cd5eda020cf0b9ff826e09fe893649fc0c42d9fadbcd99fa572169f9db1289f7e5b969f73db939f6fe8009f49d5a09f44893b9f2837459f22f3a69f22ad409f059b0d9ef5ef599ef5815a9ed0b86f9ecbd49d9eb668fa9e88e1079e7e74ea9e7870f0
  | 7, 29 => 0xa8dc3fafa8dbced6a8b65b9da8b2df49a89a937aa872fa8ea86a9815a84c7657a83468d0a830697da82e5aaba7b9e47fa7ac2d15a7501816a7158c16a7149313a7017182a6f4aca9a6d67604a6a2b598a699e0a7a681b707a67bea5ba66ecf14a6572f44a640357ba638dc61a626a7f1a616e4bfa610798ba60d302aa5b3599ea58ed908a5894e32a586cc79a537e67ba51066fda5034202a4e76e44a4d55030a4d3afe8a4c9cd0ba48eb513a46d194ba46153e0a46037bda458f83ba450281ba44f2b4aa447573fa443ff5ca40dcb03a40bee79a401d783a3d3bf86a3c7c2c5a3c6529da3bfc2f4a39daa41a391dc37a385af78a38273fda378b4b9a357bc29
  | 7, 30 => 0xadc0bf04ada54cd5ad7a26fead5da6dcad5428b2acd84cc7acc838f7acbd1471aca577b9ac9d4b7eac93430fac748b5bac65e7a8ac5d5acfac5bd2c7ac2ccb35ac262f19ac16f3faac124d99ac04fcddabccc289abc9fcfeabb50135aba64ea0aba17a17ab8d39dcab40e85fab392a54ab339e1aab2b35feab13033faafffa6caaf7b587aae116caaad820a4aabce0f0aa9420a4aa5256f7aa5056b2aa4ede5daa27aa72aa200ceeaa1d5a1caa1062c2aa0b4670aa06d6bfaa048108a9de09e9a9cc75e1a9c9db72a9c19100a9bafbb2a9ab0dcea9862eeba975b853a9713cbba96e0869a95088d8a9472e0fa9430d46a92d13a9a923a5e6a8f88e46a8e27163
  | 7, 31 => 0xb3ce7facb3c5a68db3bdce26b397465bb390fb10b37d1e77b3532f07b33107d2b32718a8b3269d65b2f4e5c3b2df2d80b2cebd69b2b73e45b2ab3aa7b2855cf6b2754e97b27258d5b25bfc39b2115aa0b20d161fb2050e1db204cb97b1e492b9b1bb3335b1a56d88b19fc955b1935d20b17be717b16681aab12d927fb11c225ab0e1f19db0b93c27b099e289b096b845b091e1dab0728432b044a1abb0062f0caff6235baff3f7a7afdf39f1afddf874afa095e0af95b2a8af940c39af7d8e39af7c2f46af67e2a1af5c0aa0af4ca8e9af476e04af461ef1af44ccefaef9a38eaec80526ae42d19aae322b3fae1cc239ae0157b3adfccce3adf88a58adde392f
  | 7, 32 => 0xb9e16fceb9b17a84b98d5ddfb9821a74b966b376b94cd0e8b9375b9fb930ac0ab922e946b8f24769b8d73c9cb89a4bd5b87582eab84bc6d0b84b57f0b846c6edb84159ecb84044e4b8364a28b7f81430b7dea3f0b7d86cd2b7ae08a2b7a2d396b78e6097b789a7bfb754e947b739b4d9b730d39fb72c1aa2b7103733b710088cb6d0dfbbb6a478edb67b7475b671c717b660bfc9b655f301b63c00ebb5ecfbc9b5c9bb84b5c738d6b5c72fceb5a4d64fb5a44ba1b5a174f8b57b861fb56e394bb55bb435b5582c3eb54488cab5438b37b532e75fb5179399b4e46663b4b13997b4acccbbb48c70acb43c4017b41b8889b4098ec8b3f98d38b3ec02b1b3dd09e5
  | 7, 33 => 0xbfd91259bfcc71d9bfc28efcbfb78c9abf96f89dbf7ad17dbf74741ebf5f408abf3f0888bf33a383bf2e94b3bf16cc31bf0d2c90bf0c4115bee2242abeb062d7bea80c7dbe80d422be72843ebe6838b1be66af3bbe65871dbe5a94e1be3316a8be006b84bdc78934bdc054e3bdbbc94abdb112e4bdb05b7abda6d551bd8c3613bd67066dbd4fa6e4bd0af0f5bcf85c74bcf25bdabc8f75a7bc8f5deebc73cebbbc53f60abc346a2ebc1030f8bbe8538dbbe35f9bbbe2090bbbcb0e11bbc864ccbbc3745abb89f185bb4a9145bb3418a8bb1884c3bb0557aabace1b3bba980720ba92a23bba8f6825ba6e2ac0ba2a447dba286b0cba1a5619ba0ae387b9f8178b
  | 7, 34 => 0xc5bbbe75c5afee9bc59c36dbc59b4121c56630fac55a2346c555c0e3c5464492c537b917c5330afec5321e52c52ebadcc518cedfc5032641c490a242c41bf71ac4198dc8c3ede37cc3e25d53c3b495f9c3af1d8ec3aba13ac37c0453c3246cf4c31dbbbfc31497b5c313fc70c2f96f19c2f8ab36c2f55353c2c60f4ac2c02331c295c503c285137dc25eee5fc24e5a2fc22a08b0c207bf66c1e6d52bc1e2b7e8c1d2ac37c1afb151c1ab411ac18604b2c17e92afc16f202fc15d3254c11c134cc1141562c10e56efc0f75b16c0e12976c0c99b53c0b38eddc07bc80fc05b6139c057779fc04f9ca4c047c27ec03aa46bc0295ca1c0116838bff94b15bfed5b53
  | 7, 35 => 0xcb308965cb2fdb58cb214f4fcb1f9ddacb1e4658cb176c72cad31befcac3a190ca9d12e7ca932b89ca8e7499ca76502aca3f92b3ca3d48dbca0ae725ca0578e5c9dbe0cfc9bb3a42c9af3318c98e3e2dc945605bc934f044c91b24fdc8ec387fc8c84686c8bc9a67c89ee897c871f6cbc86f33eac861f688c8395986c832d635c81c2891c813aa97c7e56ff2c7d6f5bac7b4df4bc7adb006c7a59af4c79e39aac793c55ac77d6521c76e04fac7383d11c73333b9c731dc37c7267023c708bd0fc6f4f36dc6eca803c6ebced0c6e5d93ac6e1bd74c6df67a9c6db6c58c6b2796bc6adc326c67ed741c65abf1ac62e0a1fc61e73d1c5d9fc4ec5cbca26c5c6048c
  | 7, 36 => 0xd030d76ad02833bad0100f4bcffcd5c1cff52c35cfeefdebcfd87c68cfcce651cfb91ec9cf8088dccf7d6142cf5d67b2cf52e168cf4d4a37cf4492f0cf363497cf188632cf135dd6cf03fb04cf007eb0cefcf6b9ceecc8c8cede042cce973472ce860bb7ce85770ace7f95aace7c4248ce6fb730ce500fd2ce2d735ace2483ecce143b7dcdfde050cde4a846cdd59e19cdd53e1bcdd1fc9ccdcaa175cd96c8f0cd8b25c9cd886acdcd3d5fe9cd37f8cbcd2dcdf1cd203388ccfe52ceccd5d24dccb0237dccab3dd9cc88d239cc6838f7cc669e25cc6544b9cc5064d0cc478247cc3ff22ccc1f4056cc057ca9cb8aa3cbcb82671bcb8040fecb505e02cb48f4f9
  | 7, 37 => 0xd5669d3bd545c405d5411c2fd515bb5fd4fb3dc9d4cce216d4ac1907d4980fead46a1c4fd43ee6d4d42dbc0fd42cda16d4149cced40d082cd3fe8630d3e96be5d3cffe8dd3c8e790d3b13f3bd39c51fed3984e2ad395ba5ad3628d8ed2deebe0d2c8d0b7d29dcab1d27663d3d275bea4d2665c2ed2514c02d24c4994d242b111d240b5b8d20e7e9bd202a09cd1fb5ae4d1f036bad1d9204fd1bdbd06d1b12bfdd19027c3d1833311d16bcd99d168923cd13e5980d12462ecd1172375d10ed3a8d0f9b3c2d0edb2b5d0e5cc5ed0e5aa67d0d19668d0cf9e62d0b97efcd0af28cfd09a947fd09a36e9d06dac55d066fb3cd0563805d04e8caed04b88d9d045cd86
  | 7, 38 => 0xda706628da6dc7f8da328475da222d67da17b84ad9ec8cf9d9c5ebe6d9bea2ced999447ed98405e5d969bdaed9541a87d951f17bd94f2bf0d9242fc8d8f92d75d8d973fcd8cbd1d6d8c49050d8b3a6c1d8a943e7d8540ed5d823e535d818a4a0d803b2e6d7eff94dd7b762f6d79fc674d786c149d755e02bd74ef546d74b9fccd7444a92d739dc77d7244ef1d723b091d71d3c72d719afd9d71006a7d70c6e5bd70b250fd6f36b0fd6e674d7d6cee20ad6cb5601d6bf8ec1d6a4eb6bd6867c52d682427ad67fb7add66a4724d64c5e49d633f60ad63069a2d6037abbd6024525d600ba5dd5fe0f03d5e7c505d5d34a53d5d2f3f6d5882a16d582a74bd56d569b
  | 7, 39 => 0xdfc13122dfb58e84df92c7fddf7e4a35df358e02df305dd9defa8b5edeea97d0ded807dddebbf3e3dea88205de92ec96de5a3219de50faa1de1a2cf5de1a2c0dde096a95dde397fcddbed13bdda7b50cdd99ddf7dd8dea65dd8c6fafdd749ccbdd6a2629dd596074dd455094dd41dc4add2a1c6bdd2554b7dd1c8e0fdd1950dedd191330dd0b76a4dd008157dcd3cf97dcc2863adca2d6f0dca01165dc77b289dc7605b3dc730046dc71b133dc4734e7dc420a23dc2f9540dc198727dc185a64dbf01d07dbef145fdbc71397dbbbd8b2dbb49797dbb46fdbdba99926db955535db8b9fa6db57c61adb503990db3988a3dae8fa02dac952a4daa84752da78f9f4
  | 7, 40 => 0xe49b19a4e48f85b7e48cc53ee485ba91e4802607e453c108e44e0aebe44dda14e44924d3e441dd62e43e99c8e43dce63e3e840e8e3e03c29e3d9d697e3ccad07e3c85480e3bb37c8e3aa4360e3a2571ce37b7936e36d6b55e36cade1e358d785e358905ce3408276e31cc7fae3006fe2e2f15916e2a5312be29b2344e293de15e2443485e22c6feae22c363be2279065e2225662e1e899f6e1e569f4e1ab3b5ce1a96f2de1776341e13de105e11b01c6e10476d7e0f8803fe0e9f8b1e0dd078ce0d70fe5e0cbc117e09103c2e0877466e084a31fe075f5ffe062fcdbe02fe6a6e02ea024e0277a65e01c9ac7e01bdd19e0164fe5dff0c459dfdf8bdfdfdd4bbc
  | 7, 41 => 0xeaae415dea9cd0eaea75664aea67d144ea5ac554ea530b0cea4dbb54e9f51c55e9f496ade9f35729e9d6bf0ce9d2a346e9c8c069e9a35f3de96eb876e95de944e92f0392e8eb90d0e8d9930de8bdf12de8b96856e888135ce863052ee857eb01e8555ecde84dec09e83f33b2e83bfeede824142ae7f9ecdfe7e1bd1ee7d186bee7c94e67e7c77049e776c717e772088ce74bdd42e74541a6e744fa7de712377fe6d0fdd1e6cb2dc4e6af0601e668c321e65905a8e6311454e603d098e602ac70e5fdd998e5e99108e5d3c32de5b49553e5abbc3ae592816be563cd62e54fd431e528374fe51bd518e500e72fe4f43369e4d7559fe4d6357ee4b3fc33e49fc335
  | 7, 42 => 0xefe5ee33efd50b66efc020d8ef538f17ef222639ef1f004cef102628eefe3d26eed74627eecbb1d5eec41471eeab2706ee9f484bee78ff41ee6b25a6ee5ea42fee587d50ee543b65ee5264fbee50e382ee23b6ebee0f2c2aee090cfeedfd3c9bede0a3acedcfb3f3edb5ee6dedb54efbedb4ffc6edb1d2a7edaa811feda63b9ded8598dfed853575ed828e9eed784389ed4a3ecaed42f901ed3a476aed36b700ed11cee2ed0991efecc82698ecb0f16cec8630b2ec75b25fec4c176cec4aed53ec1a5c24ec0c0acfeba62559eba172a9eb7388ebeb72e0c9eb6b3dcfeb50b2f4eb477ce2eb395937eb1ba777eaec18d4ead661aceab89a10eab87239eab46117
  | 7, 43 => 0xf5ef30d3f5d07cd1f5aa601df5a78aebf59c2682f590d538f54faaddf54c801ef53ae9b1f51fe72bf51b9b1bf4dc7dbaf4d1d519f4c4b163f4b52652f49da2f7f496adaaf494a606f48dc47df47e2e88f47c8197f477ac20f47418e3f46e1d1ff4045b02f3c522d2f3a93316f38b7a51f3872a06f3667e36f325161cf30e905af3077764f2f19ae5f2ef5589f29d48ebf291af77f2840f3ff25253aef23ecf1cf23d4da3f223f13bf2168d1bf1ee5b8bf1a46b17f1814993f180fe26f1707b7cf11a2739f117b025f106132ff0cb14e4f0ca90eaf0b490b9f0b3f493f0b138d6f0a4b23ff0980234f08c9a89f0850ae1f040f900f014d348f008d9a9efeb3a30
  | 7, 44 => 0xfb4c1dc1fb48fb2efb44f4a7fb449628fb1b8d44fb0291e7fac4b549faab7d3ffaa4297ffaa06856fa72eb9afa6d2ca9fa6b5027fa0434e2fa009b7ef9edf692f9e8ef85f9d49f2af9bce6f2f9bc3bd3f9a47232f9946afaf972b67df9573119f928661ef926833ff91d2114f91739c9f90fd2bdf8c43025f8adcb76f8a1eedff87f3635f8744e11f86e9ce7f860be5ef85763bff855826cf8534844f84ccdccf84907b6f822de5cf80b89c9f7ec2881f7ec239bf7c53387f7aedcd5f7ae3510f7a652a3f78a13eaf771dbe4f76ec7a4f766e720f72cb833f71b6b13f6be1b59f6ba9977f6b5523af6b2d1c5f6851e78f635287ef622c0f7f617cac1f5fc8564
  | 7, 45 => 0xff7f6ccdff79cee1ff68985bff5f177aff469c05ff3fcb85ff3a73d5ff3887e2ff369054ff3346a6ff26c921ff0ccf6aff0ad47aff057560feff169ffef49eacfee102d9fedb5971fec11671fe8e9fb3fe8323fafe5d0d34fe483483fe3e28e3fe2f1eb1fe1ca0f2fddd083afdd56a8efdd433f4fd9c6aa0fd9b6b34fd8d0b63fd7c9b4cfd701dd3fd5d2f32fd58f673fd3cf676fd3b8b21fd0886c5fcee666cfce54cf1fcd3c5d1fcc3d6bdfcc0926dfcbf687cfc792c06fc72c2dbfc702532fc6ebbb2fc6db308fc6ba056fc67ec09fc60b832fc5b1017fc5b0708fc5978d2fc29c4fafc098cb2fc09642efbdb7062fbcc198dfbcb52fcfb9fd784fb7822e1
  | 7, 46 => 0xfffeb9c9fff9a920ff8fa5b0ff8e5b83
  | 8, 0 => 0xd1f0d050ca67d530c96cc030c8c6ab90c5d09e50c3965cf0c0d30c80bfe0a830bec28f30b907baf0b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609b19a350958a75709362f25090539cd08f56b6408acfdab089092cb0833f08107d6e69c07a4118e074f616d072f7f9a0706b2c406f8520306eb5efe06d3b6a906b831c806a7e25c068504fc0636a78e0542e9eb05133d1404d92638048b09aa0437229603c5ab72039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d0302670a5e02364b0c021425eb0207384501dbcf080151f42a01203cb5011ae94c0028e6e6
  | 8, 1 => 0x1b7a5e6c1b5611741afe2ed51ac0a6871a8e34071a8a871e1a69146e19d9378519cec22119adf71319532120194af0fa191da051190c087619056fde18f6971718d249fc188bc8eb188644d0182316f1179e92531795e897168f19c115d1728715c9f8f41526407d14e4c6381499daaf1472a59a13e03d4013d5d67113b9b2991398ef5013741cbf136e7e0313525e1413172ba712afea6012859ef0127e084312125046120d0f3e12034bf411f56dd811aa665d11a74fbc1134d98b1133706110fb98ac10cf47f71088948f107bd7e21046f544100673930ff72b020fd78a7a0f8b0a810f3fa5900f011b9a0ebc67fb0dcb36fc0dc84fe20dadfa5a0d7d6c86
  | 8, 2 => 0x2adb030f2a92cbe42a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb2993b03c292cd5a028f77bf628e43b1e28d33cda28c93b4a28c111d328b34ca6286ba29d283e128927b71d74279ef9052770017727335ae8264ef7d72629e4ba2603f20d252c39f925050bbd24c6e28524bbdf5924adcced24582c84243a279323d66c0123d4433c23c8f7f12386ef392337f35b22cbe4a522628db6224ab559224177ba22081eaf21b11340211ed878210bef7d20e76f1520d7c66920d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f233dd11ebe6d631e7a9e281dc4a91f1d6cc1251d29cf891cf51ab41ceb37d71bfa5e07
  | 8, 3 => 0x36b8da2f366502913621d65035d682b235c8138a35a915c7357b3705352c5bc1351f28e73517af45343d60ba3415ef49340a2dc333fa8a6f3380ffa7337f06c1335439d7331bd8e232b0d2f1327bf05332624d2e326090e2321af5983209bee431f62cad31e4c1ee31caa44b31b1172131a90883316461b0315b8c3831579351313616a930f8a76830ef0df930be63352f929ca02f407caf2efde7d02efd20052efb36e42efa42272ee480802ed6cecf2ecb0af82e8161812e1d54c32de250752dc2dfc42d8fa4172d85324f2d5db3a82c76797b2c6412602c54b4db2c15bd4a2c07c3d52be60a062b7606152b6edaf12b61d0852b57d14a2b1fd4852ae1f8ba
  | 8, 4 => 0x4273a13c426ce242422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404bf1993fb6052e3f565a033f4c73e93f3c68383f2081f13f0e12cf3ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583dc259163d6e44253d4653de3d421e443cecc7523cd658e83cc69ad73bef7fd43b860e3b3b833cf43b772aa23b6409d33b6203c23b256fed3ae77a163acd677c3ac240543ac0c3fa3ab903833a4adc8f3a292a3239b9f0063958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b3828b64038066d963804dfb937db8c59379bce513799a41a378e462f37839df337599ab23758d8c13740a3f836c21e23
  | 8, 5 => 0x52d9dbb352d7e4e852c743405288adbf528823fa528778155259d3f651e8ca4851b693ab5132e2df5030d8994fd860234fb656414f3dc68f4f23b3f54f18fda44ef8d9b44ee79c974db846f84d654bd94d625a1e4d5b0f1f4d4d1ae64d1f0d0a4ceeee9e4c197ce34beff0934b7de2204b79a6c14ad6c4c94a80849f4a20993149f9435049f6a9c14982a83a493fdda948c49ed0488161e448812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84732c7a14729fcca46a00c7e467d24f346710d20465f8381462e36a1460f732745c4a49d454ab35b451c491b44cc331244a1f9124464ac9d443d19be4340ea8c4328eb01431145a442b3a25d
  | 8, 6 => 0x5fe8db155f9c88fb5f8fb3395efb95e65ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d5a6afc5d2be6265d2251fb5d220a4f5d17cb925d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c6f44e05c5f392f5c09abb45be9bf4c5bc117205b104e755b03cc9f5ab1743c5aa50f235a85d80d5a659f515a5db14f5a4f1bf45a3189ca5998ce0d58d9d41758afec955843cc1457d4acff5759a0dd5709eed657071c3856cab36256bc14ea566fec9355d71e3d55c416e955802c59555817c9554b8737551bf51d54faa4b654e7127f54e22ead5497707f544945c953af9a6d536d36bc52f4ce40
  | 8, 7 => 0x6e99fac66def1a866ddf9bf86ddf391b6dd143dd6db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c3fb0cc6c2ba4d06c2af9786c21c35c6c0355d96be756ea6ba28d866b6945db6ab65cf36aad1ab56a9ca6ba6a43e0666a08f33d69a020e96990f2506905f1de68cac9576845dcd767faecc967c3833566b03c9966a83bea66a00faf66963696668492776633c4bb66337e2b661c891c65cf86ba65ac0cb865a9e55465a3f96a6589e6d0657e3cb165386bc564551b2863c0dad36388f31c62e4a824629d57ab6256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e615fcb7161437d3a610435b360de9ed76068b107600ff45b5ffebdc4
  | 8, 8 => 0x7a915ed17a7d51517a72d5957a5260d57a4dbe1a7a4a86af7a00961c79eed83c79eac4a479925e6378bbf1df789c2ad678684b4e7824a817781bbe887801612177f911f877808246777bd8b37761408c775fe21d7703944876f5200b769239d8768084537665f6b47656ba3b763fb6b175df2cbd75ae762f75a33844759e061875799391756a51b37546e97a75091c447506df3b74b531aa7470eef1744b2fc67433b9e774202eff73fcdb2e73f5bfea73f2d57473effae773d65445739aba4d736600f472f0848b7238ba20716e180b712eded371246430709f29e0709007b37014b70e6ffb47d66fefbffa6fed42076fdfd4706f08a1796efb5b9c6e9f6f31
  | 8, 9 => 0x878f7c00878bfb778754b390873abcfc873a781286b0ee8f869920c38679d8ee866762fa863e8dca85618e778529b7e684f45e3c84a4eb0984554d6183f51b858379858d8335bccb82ef922682912c53825ef9ea81a96b4a81a0fddb81825f168166b8128135f7ea811449ba80f8674380bf2f2980a4cea98096d1e3808328c38080963d80761e00805cdfa18059a2527fc58d287f4e6f717f4caa8d7ee8f9c37edf79a77eb1fcf27e6cc9217e439ce07e3282a17e29b6107e22d36f7dbe67387cc8d37b7caee35a7cacc4a47c5cd0ed7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d4
  | 8, 10 => 0x969dce769631d63d95f6170295a5e402959819669575775e948b2054946db52f943c37c09430861d93ef512a93ed392e93b4f3169388c7ab93808039936e5d7d9354b5ac92e0a5cc92b76c1d92586433924c0e4492251e76916cbbed913ca0a890f3b9b090a7af9c904481bd9016997d90063eec8fd5b8278f7e85b78f0439188ed83cbc8ebfc4d98e51afca8dbb17a38d8d8c8c8d7050208d217f1f8cf9d90f8cf5db518cbb457b8ca08ee28c11d1b58bfe1f158bf9ac1f8b44b64e8b411db18b313f378b1197d98af104c38addefd28abc432d8a80765f8a59084f8a4cadd08a31c075891d8b738916220788e0c85d887fc317887d9a7e8836d17687d44ae6
  | 8, 11 => 0xa7325707a7149313a69ea38aa6132c8fa5979a20a54897d8a51d260fa4c18116a4b1058ea493f4f9a445f1fca3d3bf86a3bc95ada390573ea34944c9a2dc573ea2bcd0bba2b5914ca2856c09a250b03aa22ad984a1f93924a1b8c0b1a1b7ccb9a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849f7083209f586b5d9e7fde839d99e6009d88b8ae9d74f3089d5b9bb69d5b548d9d4346a79c702a6a9c5f7a039c5450049c35912b9c2db8489b2729919abe4f199a6fb1559a6434249a1ae87b99f3538199eba47299e605dd99d191d899b0d3c299563c299953801d98a02c339856c76d97c1956c976cea5a973ed5bb973e1753971b78fa96bfd52d
  | 8, 12 => 0xb55cf615b54ee1f2b4e46663b4ca53c9b3a73663b398956eb36f1e86b359fd8cb3491b5db3294770b2eae545b2b08fa7b2aee19fb2716118b270e6dfb21132e4b1c7f7b8b1b9b89cb1969067b1935d20b1835a13b074c118afe6373aafb0dd90afb0ccd5af807fc0af29480eaf262ccdaf22ab5caec42586ae42d19aae320383adeac070ade48d5aadb40031ad512624acfa78fdac88f15aac857047ac6a2aeaac0707d9abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa179779aa048108a9167427a90c755aa8adeb37a89c5e09a87d0737a83468d0a82ce72ba81a4110a7b45779a7451c10
  | 8, 13 => 0xc57e8c6bc577fa23c57678aac56e85b2c541960cc520b378c4fea445c4c3a943c3edbbc0c397ce49c35c2706c31a71ffc2f82f95c267a10bc25eee5fc25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c18d666cc0b1d38bc0847af0c01f313fc007f3c7bf932072bf258e37bea0b357be91cc00be9151c1be3cff8dbdadf2e6bda79e73bd919daabd0b56b6bceb6dddbcb08eaabca76cc7bc61b383bc1bf5eebbec2fc5bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba5dd02cba193071b9c254c7b9a9397fb9821a74b91eec95b917cd8fb91526ddb8a6039ab89cf869b87c35b6b7f3667ab77b7096b777c4cfb6e81122b6d8d75bb655f301
  | 8, 14 => 0xd4f48d21d4e71ac7d4a1fb70d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3e62795d395ba5ad382f9b6d3803890d35e22d2d3261dd9d303e22ad2f20251d2e7ae7fd2cc32a8d220727dd2093797d20329e7d1d1994cd1bae1c4d170931fd134612bd0198869cff9bd74cfeaf2a6cfe6e6c3cfe6bf07cf7e006acf56029bcee4c0d7ce88a557ce2f4783cdfdc547cdd866edcd94c6eecd8669b3cd75390ecd6a2309cd3d5fe9cd1adb1fcd087d4bcbf8a2e1cb9ed109cb0bf4d2cb078035caada87dcaa8a944ca6f605dca247a61c9ebfcccc93813c2c8056c20c7d6cdfec7b2b977c7a1eb60c74fc98cc749d4ecc6ff1725c665ab70c647bb61c5abd254
  | 8, 15 => 0xe43e99c8e3e7eb29e3db6be9e39c45fae3006fe2e2699555e1f7d916e1b418c1e15a8946e11b01c6e0ad28e6e02ff8c6e0197569dffc3c88dff6d8e6dfdf8bdfdfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd999779dd4e61d9dd2676c2dcae7700dc73032bdc730046dbced63cdb9cc1d4db9571fcdb22e5a3db1011a3da67937eda3bba91d9997548d980a4dad96314cbd962ace9d92f797bd909a4cbd8bf007fd866e599d76b586dd7575791d74a8cf3d744e4e4d7244ef1d714b7dfd702bf77d6a4eb6bd64c5e49d6069045d5a17579d56e1b5dd56a2110d54d50f2d513ef94
  | 8, 16 => 0xf16dda4df1585dc2f1551f9cf0fa02bdf0ca0198f0c94cbff09436cef062e301f02010b5f014d348efbf048eef83ac5cef463ff4eef0d408ee48f08aee43f5cfedc22ff3ed560f72ed529dd5ed4cb68ced407379ed235708ec4d3744ec49cb77ec02065cebd29a6deb9a0147eb937f53eb6e52dfeb693e5beada512aea5ac554ea35bd9ce9f35729e9ece1f0e9b0e5b2e98d012ee955a311e90c618ae87f2d23e857eb01e8509b6ce7c3012de7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6ede709e6c9add1e6b6c017e682d354e646e807e61bc707e60659a2e6004226e5b3348ae548998ee5443967e5439b84e4fa4eb6e4ee52bee4c69a9de45009ed
  | 8, 17 => 0xffdc5800ff59cf87ff4ee851ff42f187ff26a433fea82cddfe27bbcafe1aa226fe02d276fde618fefdae81a5fd7c02acfcfd74c7fbdf11d5fbd7cab9fbb7c077fb6d6566faea3f8cfab63cc8fa8ae9a3fa3b72c5fa15893bfa0434e2f9cf5244f98822def9305a69f889789af855826cf8213c27f7e6f7f4f7705476f6d70d67f6ba45b7f65a6128f61b22a4f617cac1f60d202bf5e2e823f5d284e5f5b7f4c5f5a78aebf54c801ef518ded3f50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f42190f3f412b20ef3481209f2d80fa1f2d294c6f2b86089f29d48ebf2806609f2355aabf2301733f22eb883f1c13b9f
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a71f529ca11191f490a7af9c904481bd8cbb457b85e9baae7be7163e6aa6156163e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcf0f0fcfcf0f00000000000000000ee00aa00ee00aa00ee00aa00ee00aa00ffff0000ffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00eeee0000eeee00000000000000000000ee000000ee000000ee000000ee000000fcfcf0f000000000cccc000000000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000000000000000fcfcf0f000000000fcfcf0f000000000ff000000ff000000ff000000ff000000eeeeaaaaeeeeaaaa0000000000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffff00000000ffffffff00000000ee000000ee000000cc000000cc000000
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000cccc000000000000cccc000000000000ee00aa00ee00aa00cc000000cc000000ffff0000ffff0000ffff0000ffff0000ee00ee00ee00ee00cc00cc00cc00cc00eeeeaaaaeeeeaaaacccc0000cccc0000fcfcf0f0fcfcf0f0cccc0000cccc0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 0, 3 => 0xcccccccccccccccccccccccccccccccceecc0000eecc0000eecc0000eecc0000cc00cc00cc00cc00cc00cc00cc00cc00fefcf0f0fefcf0f00000000000000000eeee0000eeee0000eeee0000eeee0000eeeeeeeeeeeeeeeeccccccccccccccccee00cc00ee00cc00ee00cc00ee00cc00cccc0000cccc0000cccc0000cccc0000
  | 0, 4 => 0x3030f0fffffffff03030f0fffffffffaaaa0000aaaa0000aaaa0000aaaa0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eecc0000eecc0000cccc0000cccc0000ff00ff00ff00ff000000000000000000fefcf0f000000000fefcf0f000000000
  | 0, 5 => 0xaa00aa00aa00aa00aa00aa00aa00aa000000000000000000ffffffffffffffffcccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaa0000000000000000fffff0f0fffff0f00000000000000000ffffffff00000000ee00ee0000000000ee00ee00ee00ee000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 6 => 0x33333333ffffffff33333333ffffffffff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000faf0f0f0aa000000faf0f0f0aa000000f0f0f0f0000000000000000000000000fefcf0f0fefcf0f0fefcf0f0fefcf0f0aaaaa0a0aaaa0000aaaaa0a0aaaa0000
  | 0, 7 => 0xf0f0f0f0f0f0f0f00000000000000000fcfcfcfc00000000fcfcfcfc00000000fcfcf0f0cccc0000cccc0000cccc000055555555555555555555555555555555cc000000cc000000cc000000cc000000ffffffff00000000cccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffcfcf0f0cccc0000fcfcf0f0cccc0000
  | 0, 8 => 0xeeee0000eeee0000cccc0000cccc000033333333333333333333333333333333eeeecccceeeecccc0000000000000000ff000000ff000000ff00000000000000ee00ee00ee00ee00ee00ee0000000000ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000eecceecceecceecc0000000000000000
  | 0, 9 => 0xff00ff00ff00ff00cc00cc00cc00cc00fefe0000aaaa0000fefe0000aaaa0000fefef0f0aaaa0000fefef0f0aaaa0000ee00ee0000000000ee00ee0000000000ffffffffee00ee00000000000000000000000000ffffffff00000000ffffffffcccccc00cccccc00cccccc00cccccc0011ff11ff11ff11ff11ff11ff11ff11ff
  | 0, 10 => 0xffffffffeeee00000000000000000000aaaa8888aaaa8888aaaa8888aaaa8888cccccccccccccccc0000000000000000fffff0f0ffff00000000000000000000cccc0000cccc0000cccc000000000000aaaa0000aaaa0000aaaa000000000000fefefafaaaaaaaaafefefafaaaaaaaaaffffffffffffffffff00ff00ff00ff00
  | 0, 11 => 0xeecceecceecceeccccccccccccccccccffff0000ffff0000ffff0000000000003333ffff3333ffff3333ffff3333fffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00f000ff000000ff00f000ff000000ccccc0c0ccccc0c0ccccc0c0ccccc0c01111ffff1111ffff1111ffff1111ffffeeee000000000000eeee000000000000
  | 0, 12 => 0xee00cc00ee00cc00cc00cc00cc00cc00aa000000aa000000aa000000aa000000ffcc0000ffcc0000ffcc0000ffcc0000fefef0f0fefef0f0000000000000000000ffffff00ffffff00ffffff00fffffffcfcfcfcfcfcfcfc0000000000000000ee008800ee008800ee008800ee008800ffffffff00000000ffff000000000000
  | 0, 13 => 0xff00ff00ff00ff00ff00ff00ff00ff11ffffff11ffffff11ffffff11ffffffffffffff00000000ff00000000000000ff000000ff000000000000000000000011ff33ff11ff33ff11ff33ff11ff33fffffff0f000000000fffff0f000000000eeee0000eeee0000eeee000000000000ffffffff00000000eeee000000000000
  | 0, 14 => 0xffcc0000ffcc0000cccc0000cccc0000ff00000000000000ff00000000000000ffffffffff0000000000000000000000eeeecccceeeecccceeeecccceeeecccc33ff33ff33ff33ff33ff33ff33ff33ff0000ffff0000ffff0000ffff0000ffffffffffffffff00000000000000000000fef0f0f0fef0f0f0fef0f0f0fef0f0f0
  | 0, 15 => 0xfefefefefefefefe0000000000000000eecceeccaa00aa00eecceeccaa00aa00eeeeccccaaaa0000eeeeccccaaaa000000000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ff00cc00ff00cc00ff00cc00ff00cc00fefef0f000000000fefef0f0000000001133ffff1133ffff1133ffff1133ffff
  | 1, 0 => 0xff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f0000022220000222200002222000022220000cc33cc33cc33cc33cc33cc33cc33cc33ee00e000ee00e000ee00e000ee00e00000000f0fffffffff00000f0fffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaff00ff00ff000000ff00ff00ff000000
  | 1, 1 => 0xaaaa8888aaaa88888888888888888888ffffffffff000000ffffffffff00000003030f0f03030f0f03030f0f03030f0fffff0000ff000000ff000000ff000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffff0000ff000000ffff000000000000ee00ee00ee00ee00ff00ff00ff00ff00cccccccccccccccccccccccc00000000
  | 1, 2 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c011ff11ff11ff11ff33ff33ff33ff33ffffff1111ffff1111ffff1111ffff1111f0f0f0f0fffffffff0f0f0f0ffffffffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a000000000ffffffff0000ffffffffffff33333333cccccccc33333333cccccccc11331133113311331133113311331133
  | 1, 3 => 0xcccc0000cccc0000cc000000cc000000ffee0000ffee0000ffee0000ffee0000ffffff00ffffff00ffffff00ffffff0000000f0f00000f0fffffffffffffffffcccccccc88888888cccccccc88888888f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaaa000000aaaaaaaaaa000000
  | 1, 4 => 0xffffffffffffffffffffffff00000000aaaa0000aaaa0000ffffffffffffffffff00f000ff00f000ff00f000ff00f000eeee0000eeee0000ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ffff11ffffff11ffffff11ffffff11fffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 5 => 0xffff0000ffff0000ff000000ff000000ffffffffffffffffff000000ff00000033333f3f33333f3f33333f3f33333f3fffff0000ff000000ffff0000ff000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccc0000cccc0000cccccccccccccccc33330000333300003333000033330000cccc8888cccc8888cccc8888cccc8888
  | 1, 6 => 0xcccccccccccccccccccc0000cccc0000ee00ffffee00ffffee00ffffee00ffffcccccccccccc0000cccccccccccc0000fcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0aa00aa00aa00aa000000000000000000ee00ff00ee00ff00ee00ff00ee00ff00ffffffffeeeeeeee0000000000000000f0f0f0f0f0000000f0f0f0f0f0000000
  | 1, 7 => 0xffffccccffffcccc0000000000000000f0f0f0f000000000f0f0000000000000cccccccccccccccccc00cc00cc00cc00ee00ee00ee000000ee00ee00ee000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffeeee0000ffffffffeeee0000ee00ee00ee00ee00ee00aa00ee00aa00
  | 1, 8 => 0xaa888888aa888888aa888888aa8888883030f0f03030f0f03030f0f03030f0f0aa880000aa880000aa880000aa880000eecceecceecceecceecceecceecceeccffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f000f000f000f00000ee00ee00ee00ee00ee00ee00ee00ee00ff000000ff000000ff000000ff0000
  | 1, 9 => 0xeeff0000eeff0000eeff0000eeff0000ee00eeeeee00eeeeee00eeeeee00eeeef0f0f0f0f0f0f0f0ffffffffffffffffaa008800aa008800aa008800aa0088003333cccc3333cccc3333cccc3333cccc333333ff333333ff333333ff333333ffccccccccffffffffccccccccffffffffeeeee0e0eeeee0e0eeeee0e0eeeee0e0
  | 1, 10 => 0xffccffccffccffccccccccccccccccccff00ffffff00ffffff00ffffff00ffffaaaaaaaaaa00aa00000000000000000000ff33ff00ff33ff00ff33ff00ff33ffffff0000ffff00000000ffff0000ffffcccccccccc00cc00cccccccccc00cc00fffff0f0fffff0f0fffff0f0fffff0f0ee00ee00ee00ee00ee00ee00aa00aa00
  | 1, 11 => 0xaa88aa88aa88aa88aa88aa88aa88aa880f0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0c0c00000c0c00000ffffffffcccc0000ffffffffcccc0000aaff0000aaff0000aaff0000aaff0000ffffffffccccccccffffffffcccccccc0033ffff0033ffff0033ffff0033ffff0000ffffffffffff0000ffffffffffff
  | 1, 12 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0c0c00000f0f0f0f0c0c00000ccccccccc0c0c0c0ccccccccc0c0c0c0eeee0000aaaa0000eeee0000aaaa0000aaaa0000aaaa0000aaaaaaaaaaaaaaaaee00ea00ee00ea00ee00ea00ee00ea00ffffffff00000000eeeeeeee00000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 13 => 0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0aaaaaaaaaaaaaaaaaa000000aa000000aaaa00aaaaaa00aaaaaa00aaaaaa00aaccccffffccccffffccccffffccccffffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeeeee00000000eeeeeeee00000000ff00cc00ff000000ff00cc00ff000000
  | 1, 14 => 0xee00ee00ee00aa00ee00ee00ee00aa00cccc0000cc000000cccc0000cc000000aaaa0000aa000000aaaa0000aa0000003333333300000000333333330000000000ff00ff00ff00ffff00ff00ff00ff00eeee0000eeee0000eeee0000aaaa0000ffffee00ffffee00ffffee00ffffee00ff000000ff000000ff00ff00ff00ff00
  | 1, 15 => 0xffff0000ffff0000eeee0000eeee0000fcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ff0000000000000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffee00ee00ee00ee00ee000000ee000000aaaa0000aaaa0000ffff0000ffff0000ff00cc00ff00cc00cc00cc00cc00cc00
  | 2, 0 => 0xffff0000ffff0000cccc0000cccc0000aa00ffffaa00ffffaa00ffffaa00fffff0f0f0f0f0f0f0f0f0000000f0000000fefefefe00000000fefefefe00000000ff00cc00ff00cc00ff000000ff00000000000000ffffffffffffffff00000000cccccccccc00cc00cccccccc00000000eeccaa00eeccaa00eeccaa00eeccaa00
  | 2, 1 => 0xeeee0000eeee0000eeee0000eeee0f0f0f0f0f0f0f0f0000000000000000fcfc0000fcfc0000fcfc0000fcfc0000ffffccccffffccccffffccccffffcccc1111111111111111fffffffffffffffff0f0f0f0f0f0f0f0e000e000e000e000ffffff00ffffff000000000000000000ffffffffff00ff00ffffffffff00ff00
  | 2, 2 => 0xffcc0000ff000000ff000000ff000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e011ff55ff11ff55ff11ff55ff11ff55ffeeee0000eeaa0000eeee0000eeaa0000eeeeee00eeeeee00eeeeee00eeeeee0011111111111111111111111111111111ffffffff00000000cccc000000000000eeee0000eeee0000eeaa0000eeaa0000
  | 2, 3 => 0xcccccccccccccccc8888888888888888ffffffffffffffffccccccccccccccccaa88aa00aa88aa00aa88aa00aa88aa00cc88cc88cc88cc88cc88cc88cc88cc88fe00fe00fe00fe00fe00fe00fe00fe00555500005555000055550000555500000000ffffffff00000000ffffffff0000aaffffffaaffffffaaffffffaaffffff
  | 2, 4 => 0xffccff00ffccff00ffccff00ffccff00ffcc0000ff000000ffcc0000ff00000000000000ffffffff00ff00ffffffffffcccc3333cccc3333cccc3333cccc3333ffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000ccccccc0ccccccc0ccccccc0ccccccc02222aaaa2222aaaa2222aaaa2222aaaa
  | 2, 5 => 0xff00ff00ff00ff00cc000000cc000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0eeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f000000000000000000000fefe0000fefe0000fefe0000fefe000011115555111155551111555511115555aaaa0000aaaa00000000000000000000aaaaaaaaaaaaaaaa8888000088880000
  | 2, 6 => 0xaaaaaaaaaaaa00000000000000000000ffffff0000000000ffffff000000000011113333111133331111333311113333ffffffff00000000cc00cc0000000000aaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000cccc000000000000f0f0f0f0f000f0000000000000000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
  | 2, 7 => 0xeeeecccceeeeccccaaaa0000aaaa0000aaaa8800aaaa8800aaaa8800aaaa8800ff00ff00ee000000ff00ff00ee000000ffffffffffffffffeeee0000eeee0000fffffff000000000fffffff000000000eeeecccceeeeccccccccccccccccccccaaaaa0a0aaaaa0a00000000000000000ffff00000000ffffffff00000000ffff
  | 2, 8 => 0xff00ff00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000aaff00ffaaff00ffaaff00ffaaff00ffaa00aa00aa00aa00aa00aa0000000000eeee0000eeee0000aaaa0000aaaa000055555555555555550000000000000000ffff0000ee000000ffff0000ee000000aaaaaaaaaaaaaaaa8888888888888888
  | 2, 9 => 0xffffffffee00ee00ffffffffee00ee00ff11ff11ff11ff11ff11ff11ff11ff11aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa00eeaa0000eeaa0000eeaa0000eeaa0000eeee0000eeee0000ee000000ee0000000000000000ff00ffffffffffffffffffff00ff00ff00ff00ee00ee00ee00ee00
  | 2, 10 => 0xff00ffffffffff00ff00ffffffffff55000000550000005500000055000000ff00ff00ff00ff00ff00000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffeeff00ffeeff00ffeeff00ffeeff00eecccccceecccccceecccccceeccccccf0f0f0f0e000e000f0f0f0f0e000e000cccc0000cccccccccccc0000cccccccc
  | 2, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000ffccffccffccffccffccffccffccffcceeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaa0000aaaa000088880000888800000000ffff0000ffffffffffffffffffffff00ff00ff00ff00cc00cc0000000000cccccc00cccc0000cccccc00cccc0000cccccccccccccccc3333333333333333
  | 2, 12 => 0x3333333333333333cccccccccccccccceecceecceecceeccaa00aa00aa00aa00ff00ee00ff00ee00ff00ee00ff00ee000000ffff0000ffff0000ffffffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00000000000000ffffffffffffffffffff00ee000000ee000000ee000000ee0000ff00ff00ff00ff0000ff00ff00ff00ff
  | 2, 13 => 0xcccccc00cc00cc00cccccc00cc00cc00cccccccccc00cc00cc00cc00cc00cc00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaa0000aaaa0000aa000000aa000000cccccccc33333333cccccccc33333333eeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaffcc0000ffcc0000ff000000ff0000001111ffff1111ffff3333ffff3333ffff
  | 2, 14 => 0xcccccc00cccccc00cccc0000cccc0000ff00ff00ff000000ff00ff0000000000ffffffffffffffffee00ee00ee00ee00eeaacc00eeaacc00eeaacc00eeaacc00ffffffffcccccccc0000000000000000ff00ff00ee00ee00ff00ff00ee00ee0033cc33cc33cc33cc33cc33cc33cc33cc00ffff0000ffff0000ffff0000ffff00
  | 2, 15 => 0xffffffff0000000000000000ffffffff11ff000011ff000011ff000011ff0000f0f0f0f000000000f000f00000000000fe00f000fe00f000fe00f000fe00f000fefef0f0fefef0f0fefef0f0fefef0f0ffff0000ffff0000ee000000ee000000eeee0000ee000000eeee0000ee000000f0f0f0f0f0f0f0f0e0e00000e0e00000
  | 3, 0 => 0xfffff0f0ffff0000fffff0f0ffff000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ee000000ee000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaaa8888aaaa8888aaaa0000aaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff000000ff000000cc000000cc000000
  | 3, 1 => 0xaaaa8888aaaa0000aaaa8888aaaa0000eeee8888eeee8888eeee8888eeee8888cccccc00cccccc00cc00cc00cc00cc00f0f0f0f0e0e00000f0f0f0f0e0e000000000ffff0000ffffffff0000ffff000000ff00ff00ff00ffffffffffffffffffffffffffffff0000ffffffffffff0000ffccffccffccffcc0000000000000000
  | 3, 2 => 0x55005500550055000000000000000000cccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00fff0f0f0f0f0f0f0f0fff0fff0fff0fff0fffffff0fffffff0000000000000000022222222222222222222222222222222
  | 3, 3 => 0xffffffff00000000ffffffff0000ffff0000ff000000ff000000ff000000ff00fefefefeaaaaaaaafefefefeaaaaaaaa333333333333333333ff33ff33ff33ffaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc0000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 3, 4 => 0x3333333333330000333333333333000011001100110011001100110011001100ffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccaa00aa00aa00aa00ffffffffffffffffffffeeeeffffeeeeffffeeeeffffeeeeeeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeeeeeeeaaaaaaaa0000000000000000
  | 3, 5 => 0xffffffffffffffffcccccccc00000000fefefefefefefefefefefefefefefefeffffffffff00ff00ff00ff00ff00ff0055505550555055505550555055505550ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccccc000000cc000000
  | 3, 6 => 0x3030303ffffffff03030303ffffffff333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000ffffffffffffffff000000000000fffff0f0f0f0ffffffff00000000ffffffffffffaaaaffffaaaaffffaaaaffffaaaaff00ff00cc00cc00ff00ff00cc00cc00eeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa
  | 3, 7 => 0xff00ffffff00ffffff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc88880000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 3, 8 => 0xfffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccffffffff33333333ffffffff33333333ffff3333ffff3333ffff3333ffff3333aa00ff00aa00ff00aa00ff00aa00ff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000
  | 3, 9 => 0xaaffaaffaaffaaff00ff00ff00ff00ffaa00a000aa00a000aa00a000aa00a000fafafafafafafafafafafafafafafafa33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeee00ee00ee00ee0000ff0fff00ff0fff00ff0fff00ff0fff
  | 3, 10 => 0xaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000cccccccceeeeffffeeeeffffeeeeffffeeeeffffff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffff
  | 3, 11 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc0033333030333330303333303033333030aa00aa00aa00aa00aaaaaaaaaaaaaaaa0000ffff0000ff000000ffff0000ff005555444455554444555544445555444400000000fcfcfcfc00000000fcfcfcfcffffffff0000ffffffffffff0000ffff
  | 3, 12 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ff33ff33ff33ff33ff33ff33ff33ff33ccccccccccccccccccc0ccc0ccc0ccc000ff00ff00ffffff00ff00ff00ffffffffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 3, 13 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccccccccccc0c0c0c0cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaff00ffccff00ffccff00ffccff00ffccf0f0f0f000000000ffffffff00000000
  | 3, 14 => 0x1155115511551155115511551155115555555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa5555000055550000000000000000000055555555550055005555555555005500fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000c0c0c0c0000000000000ffff0000ffff0000000000000000
  | 3, 15 => 0xfffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc0000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffaaaaaaaaaaaaaaaa0000aaaa0000aaaaddccddccddccddccddccddccddccddccffffffffeeeeeeeeffffffffeeeeeeee
  | 4, 0 => 0xffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee00003333333333ff33ff3333333333ff33ffff00ff00ff00ffffff00ff00ff00fffff0f0f0f000000000ffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 4, 1 => 0xeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa00000000ffff000000000000ffff0000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffff000000ff00ff00ff000000ff00ff00aaaaffffaaaaffff0000000000000000ffff0000ffaa0000ffff0000ffaa0000
  | 4, 2 => 0xccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000aaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfeeffeeffeeffeeffeeffeeffeeffeeff
  | 4, 3 => 0xffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc00000000ffff000000000000ffff00000000
  | 4, 4 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffffcccccccccccccccccccccccc88888888ccccffffccccccccccccffffcccccccc3333333333333333ffffffffffffffffcccccccccccccccccc88cc88cc88cc88
  | 4, 5 => 0xfc00fc00fc00fc00fc00fc00fc00fc00eeeeeeeeeeeeeeeeeeee0000eeee0000ffff0000ffff0000ffff0000cccc0000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300
  | 4, 6 => 0x333333333333ffff333333333333ffffffccccccffccccccffccccccffcccccceeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333aaaaaaaa22222222aaaaaaaa2222222233003300330033003300330033003300f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 4, 7 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f0cccccccccccccc00cccccccccccccc0055555555555555554444444444444444ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303ee00ee00ee00ee00aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00
  | 4, 8 => 0xffff0000ffff0000aaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffffffffffffffffff0000ffff0000fffff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa
  | 4, 9 => 0xffff0000ffff0000ff000000ff00aa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff
  | 4, 10 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f0ffffccccffffcccccccccccccccccccc22222222222222220000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550f0f0f0f0f0f0f0f0f000f000f000f001111111111111111000000000000000000ff00aa00ff00aa00ff00aa00ff00aa
  | 4, 11 => 0x11111111555555551111111155555555f0f0f0f0ffffffff0000000000000000ffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff00000000ffffaaaa0000000055555555555500005555555555550000aa00aa00aa00aa00aa000000aa000000
  | 4, 12 => 0xffffffffffffffffff00ff0000000000ffaa0000ffaa0000ffaa0000ffaa0000ee00ee00aa00aa00ee00ee00aa00aa00aaaa2222aaaa2222aaaa2222aaaa222233333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222
  | 4, 13 => 0xffffff00ffff0000ffffff00ffff0000cccccccccccc0000cccc0000cccc0000ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff3300000f0f00000f0f00000f0f00000f0f
  | 4, 14 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000f0f0f0f0f0f0f0f0303030303030303000000000cccccccc00000000ccccccccccccc8c8ccccc8c8ccccc8c8ccccc8c8ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc
  | 4, 15 => 0xaa22aa22aa22aa22aa22aa22aa22aa22f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0000ffff0000f0f00000f0f00000eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 0 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00
  | 5, 1 => 0x11111111111111113333333333333333aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff0000000033337777333377773333777733337777f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaea
  | 5, 2 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000cccccc88cccccc88cccccc88cccccc88eee0eee0eee0eee0eee0eee0eee0eee000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffff0000cccc0000ffff0000cccc000000000000ffffffff00000000ff00ff00
  | 5, 3 => 0xcccccccccccc0000cccccccc00000000ccccccccccc0ccc0ccccccccccc0ccc0fffcfffc00000000fffcfffc00000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0033ffff0033ffff0033ffff0033f0f0f0f0ffffffffffffffffffffffff
  | 5, 4 => 0xaa00aa00aa00aa008800880088008800cccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f000f000f0f0f0f0f000f000f0aaaaffffaaaaaaaaaaaaffffaaaaaaaaff003300ff003300ff003300ff003300
  | 5, 5 => 0xcccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff5544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccdddd
  | 5, 6 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffff00000000ffffffff00ff00ffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00f000ff00f00011110000111100001111000011110000
  | 5, 7 => 0xffffffff33333333ffffffffccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffffff0000ffff0000cc000000cc000000ffffffff00000000ffaaffaa00000000eeeeeeeeaaaaaaaacccccccc00000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffffff00000000ffffcccc00000000
  | 5, 8 => 0x22002200220022002200220022002200aaaa0000aaaaaaaaaaaa0000aaaaaaaa0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 5, 9 => 0xffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0feeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
  | 5, 10 => 0xffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000ffff0000ffcc0000ffff0000ffcc0000aabbaabbaabbaabbaabbaabbaabbaabbeeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 5, 11 => 0xff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00ccffffffffccccccccccccccccccccccccfffcfffcfffcfffc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0fff00000fff00000fff00000fff00000
  | 5, 12 => 0xf0f0f0f000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa000000000000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000
  | 5, 13 => 0xff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cca2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 5, 14 => 0xcccccccccccccccccccccccccccc0000f0f0f0f0f0f0f0f00000f0f00000f0f0fffffff0fffffff0fffffff0fffffff0ffffaaaaffffaaaa0000000000000000ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffaaaa00000000ffffaaaa00000000
  | 5, 15 => 0xffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000ddddddddddddddddcccccccccccccccc0000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 6, 0 => 0xffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff55ff00ff55ff00ff55ff00ff55ffffff0000000000000000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 6, 1 => 0xff00ff0000000000ff00ff00ffccffcc00000000ffccffcc00000000fef0fef0fef0fef0fef0fef0fef0fef00000000000000000fffff0f0fffff0f0ffffffffffffffff333333333333333333333333333333330000000000000000ddddccccddddccccddddccccddddccccffffccccffff0000ffffccccffff0000
  | 6, 2 => 0xf0f0f0f030303030f0f0f0f030303030ffff0000ffff0000aaaa0000aaaa00005555550055555500555555005555550000000000fffff0f000000000fffff0f0f0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00ff00ff00ffffffffff00ff00ffffffff
  | 6, 3 => 0xff00ff00ff00ff33ff33ff33ff33fffffffcfcfffffcfc0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffcccc00000000ffffcccc00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000
  | 6, 4 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cc00cc0000000000cc00cc0000000000fffcfffcfffcfffcfffcfffcfffcfffcbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffaaaaaaaa0000000000000000
  | 6, 5 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff000f000f000f000f000f000f000f000fffaaffaaffaaffaa000000000000000000000000555555550000000055555555f0fff0fff0fff0fff0fff0fff0fff0ff
  | 6, 6 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0f
  | 6, 7 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 6, 8 => 0x550055005500550055005500550055fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 6, 9 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0000005555000055550000555500005555fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 6, 10 => 0xffffffffffffffffffffffffffff0000cc00cc00cc00cc000000000000000000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fff0fff0fff0fff00000000000000000
  | 6, 11 => 0xffffffff00000000aaaaaaaa00000000cccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000
  | 6, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffaff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3001038c0d0200030300102cc0a0040530240801cc060040530100100cc02004003
  | 4, 0, 0 => 0x30100040040241e0741c4024020440040101b0040040300d0480040240c068074034190600040240c0440e405c020580040500d0540040500d04c0040240c0440b40240c0480740240a044054010100040540300f004004
  | 4, 0, 1 => 0x241404c0740500a004004024250200040902308821402406044054024040440340800207c00403402060004050040040e40300d0680040240207c1c40100f0040540801e0740040340207c00405006004004050040040b4
  | 4, 0, 2 => 0x2414054074
  | 5, 0, 0 => 0x905004068075000040341b060005000090c41e07400500004034180c00050001405c2d04c0050000c034180bc0050002408c1b07c21500009050040440e50002e0101706c2d50000c034180002c50000908c0207c2b50000407c010a00550001408c2a07c2950000c0602809c005000140340607c0050000406001098005
  | 5, 0, 1 => 0x1706c020b40050000c0341f0f00050000908c1e0ec0050000408c1e0e800500009008180e40050000c0e02d0a00050000908c1e0740050001405c0a0b40050000405c1b0dc0050003608c1b07c3550001706c0a0b4005000340303307c005000140100d04800502423088080002160000406c2d0003250000c034180a0005
  | 5, 0, 2 => 0x140101000400500009010180fc4550004408c180a035500009010180fc0350001408c4307c3550004208c1b07c415000090502504c00500014010230e8405000090301f0fc0350000c0f81f0a02b5000090303d0a00050000c0e0160a00050000c034100600050003405c0207c0050001405c020b40050001405c0a058005
  | 5, 0, 3 => 0x909419060005000041380d060005000041340d0600050001408c4c07c4b500023008181280050000908c021240050001405c2d1200050000905025054005000040f82311c005000090500a044005000090c40207c005000090101e07c1c500004060010a00550000c03428118005000140340606000500009018180143f5
  | 5, 0, 4 => 0x905c19060005000140f82304c0050000403418158005000140100d068005010230782d00035600009010470fc55500004034180a0545000040801e07c00500009030250480050000408c531483550000c1440d07c00500009140230882150000908c1e13c0050000c034180f00050002e0300d07c2850000c05c0f058005
  | 5, 0, 5 => 0xc03428174005000041701b0b40050005b034180a000500004034180980050000c0341f0980050000c0345a0a0005000090081f0143f50000901010044055000040602609c0050000405c2d164005000090300f0440050000408c5807c5750500408c2d0d44060000905c1e074005000140102d0c80e5000140340a07c005
  | 5, 0, 6 => 0x2e050170282d5000090081f0fc0350002e024230641850000901033060005000090781d0003f50006008c0a07c055000140902317c21500009064180003f50000908c19174005000090940207c0050000c1440d0600050002e0300d0602850005e08c0a07c3550000c07c010a000500009050130fc5550000908c02060005
  | 5, 0, 7 => 0xc034180980050002408c180982150001405c0a0dc0050000903025068005000090301f01c2c50000908c0207c645000090501d0fc4050000d07c2818c005000140340a06000500009028180143f5000090103d098005000090102311c6250000c0340f07c005000040e0160980050002e024230781d50000908c61060005
  | 5, 0, 8 => 0x408c6907c3550000408c6807c0350000908c1819c00500009094020600050000405c1b0580050003608c18098355000090502304c6250000c060010a00050000403418198005000090943b1980050000c0341f1980050000405c1b0b40050000c0343b0a0005000091942304c0050000c0341d0a000500009030180fc0b5
  | 5, 0, 9 => 0xd060261bc0050000908c181b800500009064180e40050000c05c10058005000090301801c2c5000090101b044005000140100f0040050000905c020600050000d0602818c0050004208c180984150006d08c180a06c5000090103d0a00550000c0340f0600050000908c181ac0050006a08c0207c0050000903033060005
  | 5, 0, 10 => 0x908c021680050000908c0a0880050000908c020580050000c034181980050000905004048075000140343b0bc0050001405c0605800500009030180fc0e5000170282d1c8005000140341d0bc0050003408c0a07c7150000c05c1b0b40050001405c190b4005000091c002060005000090781d0e40050001405c060b4005
  | 5, 0, 11 => 0x905006044005000040341b07c0050002e024230081850007608c180a07550000c0341f0bc00500009008180003f50000c0341f0002c50000908c0217400500004034740600050000c07c2809c0050002e0100d06026500009050040440b500009030100440050000908c1e1cc00500004034261740050000908c2213c005
  | 5, 0, 12 => 0x7a034180a00050007908c0207c0050001706c2d1bc0050000c0f85a0a0005000090100f044055000141700a0b40050000908c1d1e0005000171600207c0050000405c2d11c0050000908c0a1dc005000230781d12800500023064181280050004408c530a03550000908c180200050000405c1e0b40050000c0341f0a0005
  | 5, 0, 13 => 0x40343b0980050000c0341007c005
  | 6, 0, 0 => 0x90502320c1f0018000502408c0a07c0060000c08c1f0a0820018000d00408c1f1c42c60000903023060810018001783608c1f0a0356000342002307c281c58000241408c4307c00600009050230281f1fd8000241408c7e0740060000903025060000b18000247a05c180a000600009050230781d0018000240408c7d0600060007c1780408c1f0a18000240c08c181ec006
  | 6, 0, 1 => 0x5e01023220280d58000b809010180983f600009010231d05d0018000240c07c3c0143f60000921c8607c280158000d00408c1f0bc7160000901023060850018000502408c1f0f0216000140d823060280d58000244408c180a00060000905023210280018001a80c08c1f0002c60002e0240408c261758000240c094180bc006000600101707c28015809030230583b0a0007
  | 6, 0, 2 => 0x903011060280018000240408c1823c0060008e1d823060280018000240c060282340060000903018098390018000240407c720fc0e6000090102506c180018000240c08c180a0416000092302307c2f0018001a80c08c1f0bc006000090500a0b4000fd8000240406c8b07c0060000901074060000fd80019423074281280060008a0101707c280018000b8090508908c1f6
  | 6, 0, 3 => 0x2e0241408c0a0b58001a80408c1b07c006000340102307c281c5800050041440d07c0060002e0240408c74061800030180a04a0003f600009030490a0000fd8000500408c28244006000140100d0603c0018000240c094180a000600009010180f0050fd800030230a05d128006000090502307490001800024230602618c0060002e050040341f0a18000500405c0f058006
  | 6, 0, 4 => 0x5e08c1f0a06f0d58000240406c1f0003f60000903023060980018000d00c05c1f098006000090301825c280018000b80c08c180a04a60002e0240c08c490a18000241408c1f25800600009254230281f0018000240425018098006000090302307c930ad8000240c08c0f07c2b6000040f82306c1f0018000502405c1f0a02160000408c1f0a0920158001780408c28118356
  | 6, 0, 5 => 0x903017060000b1800050362681f0a03560000908c1f0a0630ad8000249d08c0207c0060002e0240408c1b07d800270090302307c286000090102306c9b0018000000c034180a0005000090309a060280018000d00405c180980060000403423060260018001784408c1f0a035600009050170181f0018000240c08c1826400600060010230a0460158000241401025048006
  | 6, 0, 6 => 0x9050230281f1c58000504208c180a0416000090504f25c281558000503608c1f0f035600009030170602f0018000240c05c1b07c00600009010a006c1f0018000241408c1f04c006000090302327c280018000102408c180980060000901018198390018000102306c2d00035600009050170641f001800024141402317c2160006008c1f0a06f0158000249e08c0a07c006
  | 6, 0, 7 => 0xa60b80901023061800024a508c1b07c006000090302507c3c0018000b8092900408c1f6000090101706c18001800050a308c1f0a00060001408c1f1204a001800024a208c1b07c00600009030180a0a100180901023018180000570000903028118050fd8000502408c281182160000905c0a07c720018000240407c590e400600009030230781f001814010230282d000357
  | 6, 0, 8 => 0x90302302818001800024ac08c0a07c00600009050ab08c130018000001405c0a0b40050002e0240c08caa0a180002414028460e40060000905023018460018000240c08c1f11c0060000905023028370018000240408c1b2a40060000905023028a800180029c0408c1b07c356000140d81707c280d58000240406028014076000090301f0a0050c98000000908c19060005
  | 6, 0, 9 => 0x5e0101f0a0350fd8000d00c2c01f0a0006000092bc230281f0018000240c0941006000600014034180a06f001800024180a06f0143f6000090500403c11001800024ae08c180a06c600009030230a0ad001800050230281812800600009010180a0050c98000000908c1e0740050000406c1f0e44a0018000241408c0a1240060007c0503608c1f0a18000242301802060006
  | 6, 0, 10 => 0x91e8180a0000fd8002e40408c5807c00600009050232e0b7001800024232d81f1c80060000908c0a118720018000d00408cb50a071600009010b4060260018000247a08c28174006000090300f060390018000503608c880a0356000140902307c212cd8000241408cb207c006000090302306c460018000241408c0a07cb160000908c1b0281f0018000241408c19118006
  | 6, 0, 11 => 0x140100d168280018000240c08c1f1982b6000140101f1283f0398000240408c1b2f4006000141082307c3c1058001800407c280143f6000090502307c150018000240408c1b0b40060000c08c3a060280018000241408c0a07c0060000908c1b07c4f0018000241408cbc07c00600009050bb0281f0018000240408c531480060005e0102307cba0d58000242303c1818c006
  | 6, 0, 12 => 0x930c230281f001800024143080a07c006000340301703c1f0018000500c05c0f0b40060000908c1b07cc10018000242306c1f30000600009010180a0bf0fd8000503608c281183560002e0247a08c180a18000240408c22000216000090500407c3f02d8000240408c18098716000090302300818001800050040341f09800600060010be07c28015800024142180a07c006
  | 6, 0, 13 => 0xc08c180984a0018000240c094281180060000901023060c70018000240c08c4909800600009030180a0c600180002414094060600060000c0341f060280018090100d060280000570000919423074c5001800024143101d0e40060000903023168000b1800024140101f25c0e60000908c1b0081f0018000240c08c180000e60000908c1b0606f001800024180a03918c006
  | 6, 0, 14 => 0x9050233381f0018003342e0240406c1f6000091e823060cc0018000241408c0207c00600009010230a0cb0018000248008c1809800600009030230a0ca0018000240408c1b058006000090102306cc90018000240c08cc807c0060102306c1f0b4000d5c000502407c280843f60001408c3a13c281558000245008c1809821600009030231682f0018000504205c1f0a0416
  | 6, 0, 15 => 0x9194230742f0018000d00c08c1f0a0716000090500607c000fd8000242333c1f1bc00600009060260e46f0018000500405c1a0b40060000903017040180018000246508c1d0002c6000140100d0a05d001800024040a05d0143f6000090102306c5a0018000240405c1e07c0060000908cc4074720018001800408c1b07c0060003405c1f0a0630018000247a08c18158006
  | 6, 1, 0 => 0x1405c0a07c2d0018000240c08c2f1740060002e0241408c0607d8000240408c18098006000090501907c000fd8000302307c281282b600009344230081f0018000b8140100d0602860001405c0a07c4a0018000240c060000fc2c600004094180984a001800024140101f2840e6000140101f004280018000241408cd007c0060000903023174000b1800024230641f060006
  | 6, 1, 1 => 0x141082307c413558000504208c28118416000090281f1c8000fd800024230602835000600009010860602600180002404034180980060000908c1e07c1d0018000240408c1f0a0d36000090102306cd20018090500408c2d00040700009030180bc000fd8000240c06c1f0003f60003401023060281c58000240405c1f11c0060001401051034180018000b8090500a07c396
  | 6, 1, 2 => 0x2e0240c08c180bd8000301707c28360006000090101b060000fd8000b8090302306c1f60000905023028d7001800024d608c1b07c0060000408c1f1644a0018000240408c1b17400600009010c2060260018000b809050230641f60000c0f823060280018000241408cc41cc0060006a03023060280018000b809030230602c60000408c181984a0018000246508c1d0a0006
  | 6, 1, 3 => 0x901018374260018003700408c160980060000908c18198630018000503607c280d43f60000905023028b50018000240c060660e40060000905017018180018000240408c1e1180060002e024230281f1c98000240c08c2817400600009194230ec28001800024141700a07c006000090101706c4600180002423060db1bc006000da050230282d0018000242307428364006
  | 6, 1, 4 => 0x14010233841f039800024140281f0143f6000140100d03c1f0018000500408c1f0e80e6000cd024140281f00180005023028461280060000905023060130018000503608c1f2e8356000093802306c1f001800024230781f1bc0060002e0240c08c180a18000240c08c1837c0060000903023060ba001800024140281f3780060000905c1b07c6f0018000b8090102306c186
  | 6, 1, 5 => 0x14090232f4280858000241413c280fc55600009010e706c1f0018000500408c882e8356000090102311c46001800024040985d0e400600009030e6060280018000240408c1b394006000340301707c660018000240c08ce407c00600009030a0060280018000b80901023060e3600009050233881f00180001025034180980060000903023078180018001780408c1f098356
  | 6, 1, 6 => 0x340102307c3c1c58000242307c471bc0060000908c1b07c480018000240c08ceb06000600009030233a8490018000302303c18128006000090102339018001800050173a40a07c006000090302303c49001800010170602612800600009030250603c00180002423040020600060000903023040160018000247a08c180980060002e0240c0941f0a1800024e808c180a0006
  | 6, 1, 7 => 0x92bc1f0a0210fd800024140282d0e4006000093c4230081f0018000b8093c0230602860006a0302307c3c001800024043bc1809800600009050230182d0018000500405cc40b40060000901074060390018000240c08c181580060000903023060ee0018000240408c183b40060002e02404060260e58000241408cb23b00060000405c2d060260018001800408c1f098056
  | 6, 1, 8 => 0x9010233d8f50018000100d07c281c80060000908c490a0630018000241408c190b4006000ac108e707c28001800030180a039128006000090102306cf40018000240c124280e40060000908c1b1186f0018000109406c1f128006000090502307c480018000101706c5807c0060000905023028ec001800024143cc2307c28600009010233c81f00180029c0c08c180a0356
  | 6, 1, 9 => 0x908c183e0280018000240c07c260143f600009050233dc1f0018000502408c1f09821600009178230281f001800024230282d1c8006000141082307c281d5800050233101d12800600014010171d02d001800024140101f01c2c6000141081f0a0410fd8000240c08c1b0b4006000230602818c4a0018000d00405c1f0a07160000908c1b028180018000240417018098006
  | 6, 1, 10 => 0x90101e07c000fd8000240c08c10174006024230603b09800085c000241408c180540060000905023018160018000240c08c183f00060000905023028180018000240c08c183ec006000090500422c1f0398000240406026378006000090101b07c39001800024040941815800600009050040941a001800010170601609800600009050233e81f0018000b8093e40408c186
  | 6, 1, 11 => 0x140100d074280018000b8090101706c1f6000090101b07c3f0398000d08005c1f0a000600009050230281f1058000240c08c1831c006000041e42306c1f001800024233fc0a07c00600009050040603f02d80005004034180980060000901018098050fd800024043f8180980060001405c0f0b46f0018000240c040180003f6000cd0240406026001800010fd08c1f0a0356
  | 6, 1, 12 => 0x1020500408c1f0a1800024140101f0fc0e6000140100d0ec280018000240407c470003f60001401017404280018000101706c2d0a0006000090501707c130018000240c05c180f000600009050234001d0018000500a07c4a0003f60002e0240c08c100618000242306c0206000600023060261bc4a001800024140940a07c0060002e0240408c1e07d8003440c0f81f0a0006
  | 6, 1, 13 => 0x10810823060260018001780408c0f07c356000cd0b809030180a18000240441c970a05560002e0240408c1f11d8000240c08c1f4180060000903105060280018000110408c1b07c0060006a030230a0460018000241408c020600060000908c1f11c13001800024140281f25c0060002e050230281f1298000241408d000ec0060000940c23060280018000d00408c28118716
  | 6, 1, 14 => 0x90302307c2b0b18000240406c1f000326000091e82303c180018000241408c0a07c4b6000140d82307c260d58000240c07c284243f6000090509a0281f00180002414018180003f6000090301f0a00001d8000500408c2d0d40e600009010b70a0050fd8000241408c06174006000090101b118000fd8000d02307c281bc716000600302306028001800024140101f0fc406
  | 6, 1, 15 => 0x90302307c2f0ad8001780407c280e43560002e0241408c060618000241408cb807c0060010c0100d060280018001800408c0f07c056000090101706056001800024140303307c0060010b024140101f0fd809010230583b0980070002e0240408c1b1198000241b07c6f0003f6000090500a4281f00180003023060661280060001401018004280018000240c08c49198006
  | 6, 2, 0 => 0x90102306026105800024230281f43c006000090101b07c004398000b80908c1b07c6f6000090500a07ca10018000241408c1f1ac0060000908c1e0281f001800024044341f0a02b603023060160a0000d5c000241408c131180060000c1b423060280018000240c2181f0a0056000090302507c260018000100d060280000560000905c1b0281f0018000240c0945a0a0006
  | 6, 2, 1 => 0x90102306cb70018000248707c280143f60000406026128000fd8000240c08cf60a0006000600101f0a0390158000240408d1007c006000090101706c2d0018000241405c0a07c006000090108606028015809010230081f0000370000408c261744a0018000241408cf72d40060000901011060260018000240408c1b07c2b600009010180988d0018000247a060280e4006
  | 6, 2, 2 => 0x9030234001f00180002404060970980060002e01023060261298000240c08d1307c006000090302306112001809030230281f000057000090303807c280018000100c0341f0a0006000090300f07c050fd80002414308bd0a0216000090101f044280158000502408c0f07c2160000c08c18444280018000240408c1e0b40060002e0500405c0f0b58000240c08c12060006
  | 6, 2, 3 => 0x945c2307c280018000241408c0a22000600009030231683c001800050040340f060006000090100f060050fd80002404060dd0a00560000908c1e0081f001800024044581b07c0060001408c0a0b44a0018000241408c1f45400600009030250a05d0018000240408c1f1640060000905c1b0081f0018000240c08c180a07560000408c740604a0018000240408d14348006
  | 6, 2, 4 => 0x9050170081f0018000251b08c1b07c00600009030230611a0018000241f0a0630143f6000000100d0602600140002404268180980060000408c1f0a1190018000504208c1f0984160000c08c490a04a001800024230611818c0060000908c1b028460018000506d08c1f0a06c6000140901f0a0390858000240408c2d11c006000340101f0a0710fd8090102302818000057
  | 6, 2, 5 => 0x905023028460018000500403c2d00032600009050230291f0018000240408c9f0980060001408ce10281f0018000500405c100b40060000908c181586f0018001780407c280d4326000090102306d1e155800050230281f0e800600009030e7060280018000248708c1b07c00600009030230611d0018000b809030250602860000908c580081f0018000240408c1b470006
  | 6, 2, 6 => 0x141b42307c2808580005023028c91280060000908c77074280018000d0042801f0a0716000090302306120001800024230280206000600009194230743c0018000242306c1f1b80060002408c1f0a0720858000102306c1f1280060002e1a80c08c1f0a1800024140181f0e40060240c08c0207c00015c00024141c00a07c0060000408c3a41c281558000241408cb607c006
  | 6, 2, 7 => 0x9030180f0000fd8000242306c021180060000901023490280018000240c08c3c174006000090501907c3900180002423060630002c60000908c1b0b46f0018000240c08d230a12260000905023060480018140102307c2d0d40e70000002423008180014000240c060390002c60002e0240406c1f0fd8000504208cd20a04160001405c0f0282d0018000240c08d210a0006
  | 6, 2, 8 => 0x908c1b07c630018000252708c3b0980060000949823074280018000500405c0f0dc006000140d82303c1f0d58000240c08c1824c0060001408c1f0a125085800030940602812800600009030180bc390018001780408c1f148356000090301b07c390018000240c08c0f060006000090502307c6e0018000247006c0207c006000090501f04c000fd8000100d060281c8006
  | 6, 2, 9 => 0x90302306128001800024141c00207c0060000905023008460018000240406c180e4006000090d823060260018000b8090502307c136000340301707c000b18000b809030230603c600034200a007c280018090100c08c180000b70001401017040160018000246505c1d0a0006000090281f0e472001800024230602f18c0060000905004060070b1800024230181f1c8006
  | 6, 2, 10 => 0x9030230612d001800050040f823068006000340101f0a0714b1800024230602818c006000140d81f0a0390d58000d00c05c1f0bc006000094ac230281f0018001800408cb70a005600009010231a41f0018000240c05c28174006000090109406c1f0018000240c0940f07c006000090502334088001800024230641f1c800600009030230612a0018001800408c1f015296
  | 6, 2, 11 => 0x90301f198050fd8000500408cc40e80060000901018158000fd8000240c08d3006000600009010231585d0018000504239c1f0a0416000340101706c1f0018000500405c1b0b40060000408c3a060260018000b80903017060286000090502502818001800024230612f09800600009030230612e001800024140288b07c006000090500c07c3f0398000241408cc4074006
  | 6, 2, 12 => 0x14010170b4810018000503e08c0a07c0060001408c1f4d0280858000102408c1b07c006001330240c08c180018001a81408c0a07c006000090301f0143f4a580002414010180fc0e60003608c1f0a0720d58000241b0281f0003f6000090102306c1f1fd8000102307d320a0356000090941f0a0630018000504207c281053160000c0342307c280018000241408cc40ec006
  | 6, 2, 13 => 0x9011070a03f1558000240c06028000076000141082303c1f1058001e82306028128006000090101b0b4000fd800024040602631800600009010180143f4a5800024140281f0003f6000040341f060260018004d80c05c1f0a00060002e0242306c0a07d8000240c08c1f0000360006021c2307c280158000b809010230605660000901023061350018000500408ce907cb16
  | 6, 2, 14 => 0x140d81f0a0350c98000240c0a05d3180060001408c0a0b4000d58000241b0081f0003f600009030180a0000c98000241405c1f1200060000901023060001158000b8090102306c2d60002e0241408c0a07d8000241408c0a26c0060006a030ab07c280018000240c08c530a000600009010230600000d8000242307cdb18c006001380102307c280018000d00408c1f1c5376
  | 6, 2, 15 => 0x90500207c000fd8001a80c08c5a0a00060002e0242306c0207d8000240c0941d0a00060013b0302307c28001800024140101004400600009010234e8180018000d00408c1f0987160000908c0207c180018000242301818000056000141081f0a0391058000240c0941809800600009050230b4130018000250c08c0606000600009050a00281f0018000240c08c1f0ad396
  | 6, 3, 0 => 0x9030b407c280018000240c0943b0a0006000090302307c590018000240c040180e40060001408c0a0a81f0018000240c08c180a02b6000090101e07c390018000253d08c1b07c00600009010233c8880018000240408d3c07c03600009050230285f0018000241405c0a060006000140101f0a0270018000301f0a04a0143f600009030180a0004398001a80c08c1f098006
  | 6, 3, 1 => 0x90502317c4f0018000103e08c180980060000406028128050fd8000240408c184fc00600009010230613e0018000241408c0a2a40060006a01023060260018000240c0e0180a00060002e0241408c0207d8000100c034180a000600009010110602801580029c1408c0a07c356000140100d07c000b18000507608c1f0a07560000908c10060630018001082307c281c8416
  | 6, 3, 2 => 0x903023124000b1800024142242307c0060000908c183b46f0018000240c08c180014260002e0240c08c5a0a18000241408c4612000600009504230281f0018000500408c3a5005560000905023061150018000240408c18164006000140281f0e44a001800050230181f128006000140100d07c2f0018000240c0941f198006000090102306c1f1c58000240c08d00060006
  | 6, 3, 3 => 0x140100d07c280018000240408c1e4780060000c08c180bc4a0018000302306c1f12800600009030231242f00180002465074280003f60005e0102314c280d580002404094181980060001408c1907c4a001800024140101a0fc5560000908c1b0282d001800030230604a0002c6000140d82307d440d58000240c08c1f50c006000090101f11c390018000241408c1f020006
  | 6, 3, 4 => 0x919423074df0018000242306d4807c0060000903028174000fd8000000405c1b0b400500009050230282d0018000240406c460e4006000092002306c1f0018000502307c2851c35600009518230281f0158000240408c740600060000901023064180018000240408c1b0dc0060000901023061430018000240408c18514006000230281f1c84a0018000245008c1b07c216
  | 6, 3, 5 => 0x1490504208c1f0a18000241b07c391bc0060000c08c180a04a0018000240408c1e074006000090302312428001809010230781f00035700014010170282d0018000102306c1812800600009030170602600180002404398180980060000905006060390018000240408c1b1240060000905023028bd00180002404280180980060001405c2d0742f0018000b80919423074286
  | 6, 3, 6 => 0x905023028c900181408c0a07c2d00035700014010230e8550b180002414010460fc0e60000c0941f0a04a00180029c0408c1809835600009194233ac1d001800024042ec1b07c0060000908c0606072001800024a508c1809800600009010235281f0018000242306c020b40060002e0240c060280fd8000240c08c1f0f02b60002e0240c08c281758000240408c1b07cb16
  | 6, 3, 7 => 0x9010c206c1f0018000241408c0a168006000090300d07c28001800024140101f0c80e6000090302503c1800180001018098391280060000903023068180018000506008c0a07c006000cd0b8090500a07d8000240408d4b060006000090d0230081f0018000241408c020b4006000090108606c1f00180002414010234784060000905023028160018090102307c47000357
  | 6, 3, 8 => 0x92900408c1f0018090100c08c180000e70006a0302307c930018000500405c2d0000e60000901017060660018001a80c08c0f07c006000140103e168280018000d00c2801f0a0006024140102307c35101c000254e08c1b07c0060000405c0f0b4720018000240c250180a000600009030230614d0018000d00408c0f07c71600009030230614c0018000241407c6f0fc0e6
  | 6, 3, 9 => 0x908c1813c260018000300d08c180a00060001408c1f0a1571058000240c08c18558006000145542307c280d58000241407c480003f60000903023061540018000240405c1f164006000a60240408c180018000255308c0207c00600009050235483b001800024145440a07c0060000901017060004a580003023540281280060014f050231301f0018000d00408c1f0a0756
  | 6, 3, 10 => 0x2403023060280018002280408c1f0a03560002e0241408c1f1218000240c2c0180a00060015b1800408c1f0a18000240c2ac5a0a00060001408c1f568280d58000240c08caa0a00060000905023028d20018000241408cc413c0060005e0102307c350b18000d00407c280e47160000903023564280018000d00c05c180a000600009094180a06300180002414010230a1586
  | 6, 3, 11 => 0x91e8230602f0018000247a08c1b07c0060000903023574180018001800408c1f0142c600009050170284600180002414028180003f600009010230615c001800030250341f0a00060000408c1b1a01f0018000241408c0a174006000091e823060000b18000240408c470005560006a08c1f0a063001800050040341007c0060000908c18098c00018001780408c1f0bc356
  | 6, 3, 12 => 0x10230b418098000d5c001780408c1f0a03560002e0240406c1f0e58001800408c1f0bc0560000405c1b07c2d00180003023040181280060000908c1b07d610018000241408c1f0a16060000408c1e07c4a0018000240c08c5a0980060000908c180ec660018000255e0102311c006000140102357c1f0d58000255e08c1b0740060000405c1b07c4a0018000240c08c281182b6
  | 6, 3, 13 => 0x903023125630018000247a08c180a00060000908c180f0630018000240408c1f1e0006000090301703c180018000240408c46164006000090501f04c390018000240c0603c0e4006000600102306026001800588340102307c286000cd0b8090101809980056c090301f0a03f60500408cc40b4000d5c0002425060261bc006000091102314c280018000b80905023028186
  | 6, 3, 14 => 0x408c1f11c4a0018000256508c1b07c0060000919423074260018000241439c0a07c006000090301f0143f0b18001800408c1f0a00560000408c1f0a1640d580056c09010180a03f6000090105c06c1f0018000502408c1f0842c60000408c1f0a0d81c58003680408c1b0b40060000908c181986f0018000241408c0a394006000090102306cd70018000504208c1f530416
  | 6, 3, 15 => 0x340301707c3c0018000242307c131c8006000090301f0bc050fd800090af08c1f0a0216000140902307c2f085800024650102306800600009050250742f001800024233101e074006000600108607c28015800050040602809c0060000903023061400018000242307c591bc006000090102306cb50018000240408c1f5a0006000090500408d670a18000241408c1d598006
  | 6, 4, 0 => 0x14010235ac280018000240c060260003f600009030235a85a00180005004034180002c600009010180143f0b180908c0a0081f0000570000905c180a06300180908c180ec280006c7000090101b07cde001800024231d01906000600009030230985d0018000256908c1d0a000600009030b4060280018000241408c062a000600009030233101800180408c1805826000357
  | 6, 4, 1 => 0x102307c160a035015c0005023018181280060000908c0207c000158000106d08c1f0a0056000140100d0602f0018000240c0941819800600009010180bc050fd8000240c08d6d060006000090101b07c050fd800334090101b07c0060000903023018180018000102306c4612800600009050250ec2f0018000241405cc4074006000090102327d6c0018000301707c160a0006
  | 6, 4, 2 => 0x906c0a07c390018000241408d6e0bc0060000908c1b0181f0018000b809030230602660000905023028f4001800024d608c18098006000142500a07c4a0018000240c08c180a07160000901018158390018000500c0341f0a000600009050230b4480018000246508c0a07c00600009030fe07c280018000502408c1f0a021600009010233d8260018000240c08c18460006
  | 6, 4, 3 => 0x408c1f44428015800024142f4280843f60000908c1b0641f00180005004034180a000600014090c207c28085800010173a41b07c0060241408c1f04c000d5c001a80c08c1f0a02b600009050233885a0018000242307c285c00060000903023060c50018001a80c08c1f1980060002306c1f1bc4a0018000240c08c7406000600009030235bc280018000102306111098006
  | 6, 4, 4 => 0x140d82307c350b18004204208c1b07c00600009010235d018001800024232c81f1c8006000090102306cec0018000500408c2d5cc2c6000090102303c770018000257208c1b07c006000090101b0b439001800024140281f0e40060000905c180986f0018000241408c0607c006000090500408c1a1898000500405ceb0b400600009010250985d0018000241408c285c4006
  | 6, 4, 5 => 0x1401023220350b18000503608c1f0bc3560000906c0207c390018000242303c02060006000145d82307c280d58000240c08c0f05800600009010251d0180018000240c08c1b07c0060000901023174004a58000240439c180980060002e0241405c0a07d8000b809010250602660000901018198000fd800024140281f0fc0e600009050235d41f0a58000240408c66174006
  | 6, 4, 6 => 0x9030bb060280018000240c0941f0bc006000090502304c001558000240c08d770a00060000c094180a04a001800024140102d0fc0e60000903023168930018000d00c05c281180060002e0240408c181998000240c08c0f1680060001405c0a0b4280018000240c0941f0002c6000091e82304018001800050041700f0b4006000090101f164000fd800024230281f1c8006
  | 6, 4, 7 => 0x90500a118000fd8000240408d7907c0060000901023060e300180001094060261280060000903086060280018000240c034180a0006000090102306c1f1058000d00c08c1f0a075600014410230281f0018000240406d7807c006000140d82307c280d58000240c05c18198006000090102348c264898000240c08c180a00060002e0240408c1f165800024140081f0e4006
  | 6, 4, 8 => 0x140917d07c28085800050040341f0f0006000090302507c280018000240c07c110a0006000091942303c1d001800024231682818c0060000406c1f128000fd8000240c308180a0006000090301f0a08d0018000257c08c1b07c006000095ec230081f001800024230297a07c006000090302317520001800024040941b07c006000090515e08c13001800050040e02d0a0006
  | 6, 4, 9 => 0x90300f060000fd8000240c060dd0a0006000dc03023058280018000240406c1f25c0060002e0102306c1f1298000240408ccf07c006000090302303c5d0018000240408d1407c00600009010170985d0018000241408c1f5f80060002e0241408c0a119800024040c41e07c0060000908cce07c72001800024a208c1f164006000090500a07c000c9800024230081f1c8006
  | 6, 4, 10 => 0x908c1f11c0800180005004034100600060000901010060050fd800024230081f000036000090101b07c3f00d800024140281f0010e60001408c1f04c4a001800030230603c128006000ac1082307c2810580002423061800a0006000091941d0a0390018000504208c1f1042c600009030231243c001800024f008c180a00060500408c2d0d4550b1c000500408c1f0a17f6
  | 6, 4, 11 => 0x9050170282d001800024140103d0a0006000090302307cdb0018000d00408c1f5507160000c0940d060280018000502408c1f60421600009010171d0180018001780c08c1f0a03560002e0240c08c0f0618000504208c1f0bc416000090302354028001800024042681b07c00600009050230281f0ad8000b80901017060266000090102306c1f15d800050040e0160a0006
  | 6, 4, 12 => 0x90301712428001800024140101f0fc4560000908c1b6101f0018000504408c1f0a0356000093e40408c18001800024140101f0fc036000090602818c000fd8000240408d102f4006000090302306183001800024230a05d18c0060000908c0a07c590018000240408c18608006000140103e07c280ad8000000c0341f0a00050000905023028b70018000240c0a05d0e4006
  | 6, 4, 13 => 0x1870100d060280018001800408c1f1ec0560002e0240c060280e5800030170b4180a0006000600302307c280158000504208c1f0a0416000094302302818001800024230281f41c0060001408c1f0a1860018000240408c1836c006000092bcc207c280858000258508c1f0a00060005e01023060280d5800024143101d0003f60000c05c180a04a0018000240c4141f0a0056
  | 6, 4, 14 => 0x9010230781f0018001800408c180a0056000090102314c2600180001023060561280060000905023074001018000240405c1b07c0060002e0241408cc4075800024040602600007600009030ab07c280ad800024144580a07c00600009030ef060280018000b80908c180a0636000090501d0a1880fd8000240408c2d164006000090101b07ca10018000242302818000056
  | 6, 4, 15 => 0x9194230a0730018000247a094180a0006000090302316866001800024180986f0003f60000c1b42307c28015800024040985d3180060002e0d00c05c1f0a18000240c08d520600060000908c0207c59001800050040342811800600009050230291e155800024230985d1bc006000090305c060280018000240c08c100600060002306c0a07c4a0018000240408c1b07c646
  | 6, 5, 0 => 0x2e02423060261bd8000240408c1b220006000140f8230742f0018000240c0941007c006000140341f0a06f0018000240c06028378006001890d0230281f0018000102306c2d1280060001408c0a07c4a00180003017060160a00060000903023061630018000500405c2d448006000090302307c260ad8000243608c1b07c0060000903023168280ad8004cc2e0240c08c186
  | 6, 5, 1 => 0x5e0109a07c280d58002b04205c1f0a0006000140300d060280018000240408c180982b600009030180a0050fd8000240c3f8180a00060001409023060280858000241407c480e4006000cd0240c06028001800024231d0181bc0060018a0502408c1f0a18000b8090500a07c3f60000908c185146f00180408c18058280d405700009030230618100180002404060260010e6
  | 6, 5, 2 => 0x9030236342800180001023061110a0056000090107006c1f0018000240408c1b118006000090118c06c1f0018001780408c1f0f035600009030230600002d8000240408c1b47c0060000408ce106c1f00180008c1b0081f1280060000901038060260018000102306c1f0e80060000962c0408c1f0a1800024232c8ec1c800600009010250ec260018000242306c06060006
  | 6, 5, 3 => 0x9010ab08c470018000101703c1b0b40060001408c0207c4a00180002404218b70a005600009050940281f0018000247a08c180f00060000901023311070018000102306cc91280060000903018198000fd80002414028180e40060000908c1f120720018000241408c0606000600009010230618f00180002423028ec1c80060000901023638180018000240c08c66174006
  | 6, 5, 4 => 0x140d0170281f0018000248708c180980060000908c0a06072001809030230581d0a0007000140101703c2d001800030231682812800600009050250181f0018000240c08c1b0600060000901023008180018000b809030230606660005e0101707c280d58000240c08c1f0a19160000905023064180018001800408c1f0f00560000903023061900018000242306c1f1bc006
  | 6, 5, 5 => 0x24040985d0003f6
  | 7, 0, 0 => 0x90500408c181580070000964c2307c2830000700009050a508c180a0007000140109407c2f128007000091940408c1f0bc00700009010af08c0f07c00700014010230e828118007000140102307d340a0007000090d00c08c1f0002c700009010235b41f1c8007000090102347818098007000a71780408c1f0a0357000090500408ceb060007000090500408cea124007000140102303c1812800700009051920101f0a0007
  | 7, 0, 1 => 0x90502306c0a07c007000090102307c281c8717000090500f07c391bc0070006a0500408c1f0f0007000000102306026128006000090500408d950a0007000090102303c1b07c007000090502307c28120007000da0500408c2d098007000090500c08c46640007000090508008c1f650007000140301f0a039128007000090500408cc44780070000905023220281bc00700009050230bc461bc007000090500407c990003f7
  | 7, 0, 2 => 0x90102306026000217000090d00c08c1f0bc007000090515e08c0a07c0070002e024140101f25c287000140103e08c1f0f0007000090500407c286600070002e0240408c1f098727000a70500408c180a03570002e0240c08c180a00070001408c1f0a0631280070000964c23060281bc00700009050042a0280e4007000090500408c0f07cb17000090500408c1f001977000090500408d960a0007000090505007c280e4217
  | 7, 0, 3 => 0x2e024143e40408c1f7000090502307cf80a0007000140119d0f82307c0070001408c1f0e8281bc0070240408c1f06026000358000090500408c2867000700014010230681f128007000090100c060280e4007000092b00407c280e4007000090102303c461c8007000090508007c280e4007000090500408cb509800700009010231d01f1c8007000090500408c1f66c007000096680c08c1f0a0007000090500408d990a0007
  | 7, 0, 4 => 0x19f0500408c1f0a0007000091940408c1f0a000700162024140102307c287000090500407c26378007000140102307d4c12800700009030230401f06000700009050042ec0f07c00702414010233101f000358000090500408c460000e700009010230601d09800700014010180a03912800700009010230602818c0070002e024140102307c9970000905004124280e40070000901023060286780070000408cec0a072128007
  | 7, 0, 5 => 0xc08c1f0a0721280070002e024140109a07c287000096880408c1b07c007000090102508c18098007000096680408c180a0007000090500408da107c007000090500408cea07c007000090500408c1f001a07000090d00408c1b07c007000090500408c1b0b4007000090500c08c1f3f000700009050230a0461bc007000090500408cc4074007000140109407c28128007000090500c08c1f3ec00700009010af07c280e4007
  | 7, 0, 6 => 0x90d00c08c1f0a00070002e024140101707c2c700009010232a0281c8007000091402307c281c8217001080240408c180980070000908c0f07c6f1c800700009050042180f07c007000cd024140101f0980070000905023028180a0007000000240c094180a0006000095180c08c1f0a0057000140102309846128007001a50240c08c1f0a0007000090101b07c280e40070000901023690281c8007001a30b8090500408c1f7
  | 7, 0, 7 => 0x140102307d541280070000901028118391c8007000090500c08c1f31c007000092002307c281c8007000090500c08cbd0a0007000090502307c6f0000e7000090500408c1f1882c7000da0240408c1b07c007000000d00408c1f0a0716000090500408c2869c007000090102307c2836400700009010230603b098007000093581f0a0720003f7000090500407c260143f7000090500408c1f698007000095180408c1f1ec057
  | 7, 0, 8 => 0x408c180a07212800700009051ab08c1f0a0007000001a80c08c1f0a00060000901023124281c8007000090500408c1f4a8007000090500408c2d204007000090500408daa0a0007000090500408c183f00070002e024140101707c2f7000090102307da91c80070000930c0408c0f07c007000090500408c183ec007000340100c05c1f0a0007000090500408da80a0007001890d00408c1f55000700009050043080f07c007
  | 7, 0, 9 => 0x94d80c08c1f0a00070000954c0408c1b07c0070002e024d608c1f0a0727000090500c05c1f0f000700009050230604f0a00070000905004040180003f7000090500408daf0a055700009051ae08c0a07c007000090502306c0207c00700009051ad08c1f0a0217000095180408c180a00570001408c1f0986f128007001a50240408c180a0007000090500408c1f6b0007000090514e08c0f07c007000090500408c10174007
  | 7, 0, 10 => 0x90500407c286cc007000090500407c280fc0e7000096c80408c1b07c007000090502306028300007000d1050040f81f0a0007000090510308c1f0a000700009050040281f0003f700009051b108c1f0bc007000090500408db007c0070000901023060261bc007000090501f0742f0003f7000090500408c1f4b40070002e024140101f0a0a170000907c280e46f1c8007000093441408c0a07c007000000240406c1f0003f6
  | 7, 0, 11 => 0x90500408c286d8007000090500c4141f0a000700009010bb07c281c8007000090102307d07500007000000b8090102306c1f6000090500408c1f001b57000090102306c1f1180070000905004118000fc2c70500c08c1f0b428000358000090500408c1f0a1b47000090500405c180f0007000090503607c280003f7000090500408d3007c007000090102306026000557000a7050042681f0a03570002e0241401023040187
  | 7, 0, 12 => 0x905004220280003f700009050040bc460003f70000949c0c08c180a0007000a70500408c1f0f0357000092740c08c0f07c0070002e02414010230281f700133024140102307c007000141800c08c1f0a0007001080504208c1f098007000cd0b8090500c07c287000140102307c286dc00700009050230181f0600070002e0241408c1f0742f7000090500408cec09800700009050a508c1f0f0007000090102307c281c8007
  | 7, 0, 13 => 0x9010c207c281c8007000090102307db81c8007000093440c2ac1f0a00070006a0500408c281180070002e02414010231182c7000090501f1bc000fc2c70500408c2d06028000358000095780408c180980070002e024140d82307c287000090503608c1f2e8007000090500408c3c2a4007000090500c08c5a0a0007000000241408c1f04c006000141800408c1f1ec007000000240c08c180f0006000090108607c281c8007
  | 7, 0, 14 => 0x90102306c1f6f8007000090500408c1f6f4007000090500408dbc0a0007000140101703c1f128007000cd0b80905004060287000140101f0f03912800700009010233b0286ec007000090507a08c0f07c007000091780408c1f098007000090501f13c970a0007000140103e08c281180070000905025060281bc007000090500408c1f418007024140102d074280003f8000090502307c286e8007000090500407c286e4007
  | 7, 0, 15 => 0x90302307c280d4057000090502307c1d37c0070002e02414010232202870002e02414010230bc467000090501f0bc6f0003f7000097000c08c1f0a00070000408c1f26472128007000090500408c882e8007000095786508c1d0a0007000090500405ceb07c007000090515e08c0f074007000141800408c180a0007000140110408c1f0a0007000140101f0e8280003f7000140302307c66128007000096fc2307c281c8007
  | 7, 1, 0 => 0x97100c08c1f0a0007000090500408c1f70c007000090500408c1f5cc2c7000090500407c000b10e70006a0502307c281bc0070002e0241408c1f1bc2c7000092740c07c280e40070015b0240c08c1f0a0007000090302307c286ec007000090500407c284243f7000090500407c280000770002e024140100f07c397000140101703c1f0b4007000097080408c1f0a005700009051c108c1f0a0007000090500408d1e500557
  | 7, 1, 1 => 0x90500408c1f0a1c770000905023718281bc007000090500408c1f0ac2c7000090500405c282a4007000090100f07c720003f7000092b00408cf60a0007000092742307c2818c007001080504208cd20a0007000000240c05c180a0006000140f82307c281bc007000090100c08c18198007000140306d08c1f0a0007000090500c08c3c118007000091400408c1b07c007001c50500405c1f0a0007000a70500405c1f0a0357
  | 7, 1, 2 => 0x408c1f06026128007000090507a07c280e4007000090500407c000fc0e7000090502307dca1bc0070000901023060280d4057000090500408c1f098417000090500c08cd20a0007000090500407c2f0010e70002e0241408c1f0bc6f7000093440c08c1f098007000090500408dc907c007000093440c08c5a0a00070002e0500408c1f0e8287000090502307c28720007000090506508c1d0a0007000140102307d40128007
  | 7, 1, 3 => 0x2e02414010230a0467000090500408c1f0bc2b7000090500408cdf118007000090500408c0f35c0070015b0240408c180a0007000090515e074280e4007000095180408c1f0f0057000090500408cba11800700009051cd08c0a07c007000090500405c46640007000090500408c287300070000972c0408c1f0a00070007c29c140102307c2870000408c1f0f07212800700009050d608cec0a0007000090500408cb70002c7
  | 7, 1, 4 => 0x90500408cbd0f000700009050a508c1f7380070002e0240408c0f07c727000090500c08c28174007000140101f0984a0003f7000a70503608c1f0a03570500408c180582800035800009050041700f07c00700009050042181f0a005700009050040941f098007000da0500408c0f0b4007000a70240c08c180a000700009050040945a0a0007000090502307c4f0f000700014010233101f128007000090302307c000142c7
  | 7, 1, 5 => 0x242306c0a07c006000090102307d070002c700014010235b41f1280070002e024140102307c0e7000090500c05c28118007000090302307c2f000057000090500428028118007000093440408c18098007000090500408c0f2d4007000090500c060280003f7000000240408c1815800600009050170281f0a0007000090102307c28740007000090502307dcf1bc007000090500408cb70bc007000090516508c0f07c007
  | 7, 1, 6 => 0x140102307c2812871700009050230603c1bc007000090500405c1f3ec007000090500c08c1f4480070000901023060000142c70002e0241408c1f0a06f7024140102d0a0000fc558000090502307cdf1bc007000a70500408c880a0357000090502307cba1bc00700009051d308c1f0a000700009748140101f0a0007000090102307d831c8007000090502307c3c300007001d10500408c1f0a0007000094300408c180002c7
  | 7, 1, 7 => 0x957823074281c8007000090500408cd20a041700009050d608c180a0007000090500408c12060007000094300408c180bc007000090102307d070bc0070000405c1f0a072128007000094300408c1b07c007000093c41408c0a07c0070002e0500408c1f0984a7000090500408cf60a0007000090302507c180a0007000090500403c1f378007001890d00408c1f0a0717000090500405c1f3f0007000091e82307c281c8007
  | 7, 1, 8 => 0x405c1f0b4281c8007000090500408ceb1180070001401023061110a0007000cd024140100f07c007000140102303c4612800700009010230602f000057000090500408dd43b000700009050a007c281bc007000090501707c4f0a0007000090102306c1f000057000da050040b4280e40070002e0241403023060287000090500c08c1f0a075700009050040401f0e4007000095180405c1f0a005700014010231d01f128007
  | 7, 1, 9 => 0x2414010230281f000058000090302307c28000057000090500408c5611800700009050042d4280e400700009050a508c28118007000090500408c4675c00700009050040e01f0a0007001d6024140102307c007000000240408c1b0b4006000090500405cbd0a0007000090102307c28164007000000241408c0a07c006000140102307c28754007000090500403c1f0143f70002e0240407c280e4727000090500408cb70a0007
  | 7, 1, 10 => 0x1080504239c1f0a000700009010fd08c1f0a0007000090501707c28300007000090500408c0a0b4007000a70500408c28118357000090500408d1e1542c7000090502307d1818c007000090500408d0007c007000090508708c1f0002c7000090500408d1307c0070000905004218b70a0007000140102307c2876400700009050230b41d0bc007001d80101707c281c8007001330b8090500407c397000090500408c18448007
  | 7, 1, 11 => 0x90508708c1f0bc007000090500c39c1f0a0007000094300408c180a0007000090102307d070a0007000141800408c1f0f000700009050233ac1f1bc0070000905017060281bc00700014010232a028128007000090102307c2876c007000141402307c281282170001408c0f07c6f128007000cd0b8090500407c3c7000090500409428174007000090500f0281f0e4007000090500c08c1f468007000090500408c1f768007
  | 7, 1, 12 => 0x9050232f428000217001890d00408c1f0002c7000090105c07c281c8007001890d08008c1f0a00070002e024140102307ddc7000090100c08c490a0007000140102811839128007000142002307c28128007000090102306028000057000da010230b4281c800700009050e008c180a0007000140101703ce907c007000090500408c5a0f0007000090502307c561bc00700009010230401f1c8007000090500408d1e0bc557
  | 7, 1, 13 => 0x9051e008c0a07c0070002e024140101f0fc2c70000977c0408c1f0a0007001330b8090102307c72700009050230a0a91bc007000090502307dde0a0217000090500408c1846800700009010232d4281c800700009010ae08c1f0a0057024140102307c351542c8000090500408c28774007000140102312428128007000a70502307c281bc357000000242306c0207c006000040302306028128007000ac0102307c28128007
  | 7, 1, 14 => 0x97880c08c1f0a0007000090500439c180a0007000090500408c184740070002e0241401025060287000090517208c0f07c007000093582307c261c8007000090515e08c281cc0070500405c1f0b428000358001890d00408c1f0bc007000090500407c28784007000090500403c2d0e4007000042bc2307c2812800700009050230282811800700009050230280207c007000090302307c280002b7000090302303c1b07c007
  | 7, 1, 15 => 0x90500c07c390002c700009051e608c1f0bc0070002e024140101f0bc3f7000090302307c180f0007000090500408de50a0007000090500408c0f3b0007000090101f0a0de1c80070000905023119901bc007000090502307c287900070000978c0c08c1f0a00070001407c280e46f1280070000908c0f0281f1c800700014010170b41d0a00070000408c1b07c28128007000090511b08c1f0a0007000090102307d631c8007
  | 7, 2, 0 => 0x90500408c1f550717000090102307d811c8007000090500408cfc11800700009050d608c1f26400700009050230281f0000e7001080504208c0f07c007000092740c08c1f198007000090500408cfb118007000000241408c0207c006000090500408d1e0a0557000097a0140101f0a000700009031e708c1f0a0007000141800405c1f0a00070001408c1f0e84f0a0007000090508708c1f0a0007000090500408ca9214007
  | 7, 2, 1 => 0x90502313c28118007000090500c08c0f07c007000090101f0a0720143f7000090500c07c3c0003f7000090500408dea07c00700009050872181f0a0007000090500408c18480007000095180408c28118057000090102303c1b060007000090500439c1f0a0417000097a42307c281c80070002e1a8140102307c287000cd0240407c281c800700009030230602818c0070000408c2811872128007000090502307c630002c7
  | 7, 2, 2 => 0x90502307c287b0217000140102307c28128007000090502307c2f18c00700009010233b0720002c7000090500407c2810531700014010bb07c28128007000090102307d07570007000090500c08c1f24c007000090500408d210a0007000cd4cc090500407c007000140309407c28128007000090500408deb07c007000090500408cd20f0007000090500c07c2f0e4007000091940c08c1f0a00070002e050040f82307c287
  | 7, 2, 3 => 0x2307c281bc72128007000140108607c28128007000090500408c3c17400700009050042501f0002c7000090500408dee0a0007000092b00408c1f530007000090502307cfc1bc007000090500408d230a1227000090502307cfb1bc007000000240c08c5a0a00060000905004060390002c7000091780408c0f07c007000090102303c2d1c8007001890d00408c1f0a0007000090302303c180a0007000090500408ded0a0007
  | 7, 2, 4 => 0x90500c08da80a0007000091940408c180a0007000090500406c1f0e4007000090500408c0f060007000090503608c1f098007000090301707c180a0007000090500408c1f7bc00700009050040603c0003f70002e024140302307c3c7000090302307c720002c7000095182307c281bc05700009010233b02f1c800700009050d608c1f0f000700009050043b0280e400700009050230a046300007000090500408c2d0000e7
  | 7, 2, 5 => 0x90500405cd20a0007000090d00c08c180a0007000090508008c1f550007000090302307c2f1c8007000140102307c28248007000140101f0e9f10a00070240408c1f060280d405800009050042501f0bc00700009050232f4281bc00700014010c207c28128007000090302307c28001f07000090500408c1824c007000090500405c3c11800700014010940602812800700009050040602f0e4007001080504207c280e4007
  | 7, 2, 6 => 0x93440c08c1f24c007000091780407c280e4007000090500408c1f7dc007000090500408c1f7d8007000090500408c0f07c4170002e024140102307cdf70006a050a508c1f0a0007000093440c08c0f07c007000090500408c1f7d4007000090500408c1f001f470002e024140102307cba7000090500408c1f7cc007000090502307c2818c007000090500408c88098007000090102303cff07c007001f20240408c1b07c007
  | 7, 2, 7 => 0x90500c08c1f4b8007000090500408c184a8007000000246508c1d0a000600009010af08c1f5b0007000090500408c184a0007000090501707c3c1bc007000090102307d901c8007000090500408df907c007000090500407c810e400700014010170b428000557000090117b08c1b07c007000140d00405c1f0002c7000094307a08c180a00070002e02414010230603c7001f80500408ce907c0070000901023060720002c7
  | 7, 2, 8 => 0x9010230602f1c8007001081082307c281c800700009050043ac1f0003f70002e024140301707c287000090102306c1f1c8007000090102307c727e8007000140100f07c4a0003f70002e02414010a007c28700009050d605c1f0a0007000090500405c2817400700009010233b0281c800700009050040940f07c007000141402408c1f0a0217000090102307c18158007000da0240c08c180a0007000090102306028001f07
  | 7, 2, 9 => 0xa70500407c280d43f7000090500405c1f448007000090102307c7b1c8007000000240c08c28174006000090500408c184b4007000090500408dfb0a0007000090302307c281c80070000901023060282a400700009050042501f0a0007000140102408c1f0002c7000141800408c28118007000090500c08d3007c007000cd0b809050040a0467000140d00405c1f0bc007000140102307daf0a0357000140102307c3a098007
  | 7, 2, 10 => 0x2e0241401017060287000090102307c811c8007000090500403c1f25c0070002e0500408c0f07c4a7000093442307c2818c007000090502307c287f400700009050040a0a90003f700004090af08c1f0a0007000140102408c1f0bc007001890241408c0a07c007000090102306c1f12800700133024140302307c007000090500407c280e4417000000240c060280003f6000090500408c184b800700009051fc08c1f0a0007
  | 7, 2, 11 => 0x96c80c08c180a0007000090500408c1f5580070002e024140102307c5670002e024142942307c287000094300408c10060007002010500408c1f0a0007000090500408c1f4d4007000141802307c281bc007000090102306c1f0b4007000090500408d30060007000090500407c28800007001ff0500408c1f0a0007000cd0b8090501f0a06f70009d0302307c281280070002e02414010233ac1f7001fe0500408c2d0a0007
  | 7, 2, 12 => 0xb80903023060286000090302306028118007000090500407c050fd297000090500408c28814007000090520408c1f0a0007000a70500408c1f2e835700009010230401800005700009050e005c1f0a0007000140102307d831280070000905023168281bc0070000905004119900003f70000901023060281c8007002030b8090500407c287000090102306c1f000037000140100d08c1f0a0007002020b8090500408c1f7
  | 7, 2, 13 => 0x90102307c281c8417000140102408c1f0a0007000090500c08c1809800700009050042680f07c007000145782307428128007000090500405c1f468007000090500a07c280003f7000090500408c1f0a07f7000090500408c1f00209700009050042ac230680070002e02414010230a0a97000098200408c1f0a0007000140102307c2881c007000090500408e0607c007000141e82307c28128007001330241401023060007
  | 7, 2, 14 => 0x90500408e0d07c007000091940408c1f0f0007000090500408c1f000457000090500407cfc0003f7000090102507c281c8007000090500408e0c0a0007000090500407cfb0003f7001360500405c1f0a0007000090500408c1f82c007000090107a08c180a0007000090500408c1f0000370002e02414010231199070002e0500407c280e44a7000090101f098391c8007000148282307c28128007000090500c0a0460003f7
  | 7, 2, 15 => 0x14010243081f0a000700009050d608c281180070000903023061be0a0007001e30102307c28838007000090501f13c280003f7000090500406028000077000090302307c280012270002e0241408c0a07c287000095180407c280143f7000090500408d5d07c007000090500407c990e4007000090102348c1809800700009050230f0461bc0070000407c281c84a0003f7000090102307c770a0007000140109407c3c128007
  | 7, 3, 0 => 0x212024140102307c0070002e024140102307cfb70006a050042ac1f0a0007000090500408e110a000700014010230401f128007000090500408c530a0007000090502307428001887000093582303c1f1c800700009050042f4280003f700009050ab08c0a07c0070000905023348281bc007000090d00c08c1f0f0007000090500408e1007c007000090500408c1f83c0070002e02414030230a0467000090101703c1b07c007
  | 7, 3, 1 => 0x90500408c1f0a216700009050230281f120007000090501f0a0c00003f7000090502307c6f002157000098500408c1f0a0007000090101f25c281c80070002e0102307c281c84a70000984c0408c1f0a0007000090302307c160a0007000091400c08c180a0007000090500408c46448007000090102307d230a0057000140105c07c281280070002e024140102307cfc7000090102303c1f43c007000090500403c1f284007
  | 7, 3, 2 => 0x91940405c1f0a0007001d80102307c28860007000090500c07c280010e700009050180a06f0003f7000090500408c1f0ad397000090104208c1b07c007001330b8140102307c4a700009050040a05d318007000090500408e170a0007000140105c07c2d0a0007001890d00408cb50a00070002e0241408c1f13c287000094980408c1f0a000700014010232d42812800700009050230a05d1bc007000090500406028000327
  | 7, 3, 3 => 0x90521a08c1d0a0007000090121908c1f0a0007000140101f0a0de128007000092540408c1f0a000700009050233ac0a07c00700009050e008c28118007000090102306c1f1640070001408c0f0281f128007000090500c08c1f0a02b7000000241408c1f120006000140102307d63128007000090302307c5a0a0007000090102307c991c80070002e02414010232f428700009050170a0461bc007000090500409418098007
  | 7, 3, 4 => 0x140102307d81128007000090500408c1f1c42c7000140102408c1f0a0217000090500c08cb70a0007000090102306028874007000090508008c1f0a071700009050040941d0a0007000090109a07c281c80070002e0241408c1f0a0c07000093581f0a0391c80070000901023870281c8007000090d00c05c1f0a00070013b0500408c1f0a0007024140102307c2d0000e8000090502307d121bc007000090521b0102307c007
  | 7, 3, 5 => 0xdc0240c08c180a0007000091780408c1f148007000090500408c1f4fc0070500407c2d0a0000d43f8001890240408c180980070002e024140101707c3c70000905004060280010e7000090500408d1a1180070002e0241408c180a06f7000090101707c720002c7000cd0500407c28128007024040302303c1f000058000090500408cb71ec0070006a0500408c1f0980070006a0500408c5a0a0007000090100c07c280143f7
  | 7, 3, 6 => 0x149024140102307c287000090500408c1f164007000141800407c280003f7000140102303c2d1280070000905004040180e4007000090500408e200a0007000090500408c1f0bc717000090500408c180a02b7000090500439c28118007000095180408c1b07c007000090503608c0f07c007000140103e08c1f098007000140101f0a04a0143f700009010233a41b07c0070000987c0408c1f0a0007000090521e08c1f0a0007
  | 7, 3, 7 => 0x90502307ced1bc007000090500408c0f220007000090500c08c1f001427000090500408e220a000700014180042f81f0a0007000000241408c0a060006000093440c08c1f198007000000240406c1f0e40060002e0241408c0a07c007000094300c08c180a0007002210241401023478287000090302307d070a000700009050042d01f0a0007000090500408ceb0b4007000090101707c2f1c800700009050040943b0a0007
  | 7, 3, 8 => 0x90500408d00060007000090505008c1f0842c7000090102307c2889000700009050040281f0e4007000090102303c1b118007000090500408c0607c007000092780408c1f0a0007000093440c08c1f0a02b7000140302307c4a0002c7000090500408e230a000700009030230602800005700009010231d01b07c007000090501f0742f0e4007000090502307d1a1bc007000091942307c1d0a000700009050040e0180a0007
  | 7, 3, 9 => 0x90500408c288a00070000905004118390002c7000140302307c2f128007001f80240408c1b07c007000090508008c1f0002c70002e024140102389c1f7000090503607c280e4007000090500408c1f4600070002e050600102307c287000090500408e2607c007000090500408d6e0a0007000092b80c08c1f0a0057000090122508c1b07c007000090101f0a0a11c8007000090500408d6d07c00700009050e707c281bc007
  | 7, 3, 10 => 0x90500408c0f47c007000090500408c490002c7000140102303ce107c0070000901023040181c8007000090500408c1800142700009140af08c1f0a0217000090505008c1f0bc2170002e0241401023168287000090302307c28174007000090100c08c180002c7000092b00408c1f0002c7000090500408c1f0a0717000098a40408c1f0a0007001080502307c2855c007000140102303c1f0e8007000090102341c180a0007
  | 7, 3, 11 => 0x91940408c28118007000140102307d90128007000090508008c1f0bc007000090500408c0f118007000098b00408c1b07c00700009050040f0460003f70000908c0f06c1f1bc0070022b0500408c1f0a0357000090500408cb5550007000090500408c1907c00700014010230604a0002c7000090500408c1f50c007024340102307c2f000058000090301f060280003f7000090500408c1f8a8007000090500408c1f514007
  | 7, 3, 12 => 0x908c1f0742f1c800700014010233b028128007000090500408e2e07c007000090508708c1f1ec007000090100c08c180bc007000090500408c93118007000092b00408c1f0bc007000090100c08c1b07c00700014010940a04612800700014010245f41f0a0007000098b40408c1f0a00070000905004220280e400700009010af08c1f0002c700009050040bc460e4007000090500c08d1e0a055700133024140101707c007
  | 7, 3, 13 => 0x90500408d1e20455700000024140101f0fc0e6000090d00c08c28118007000090522f08c1f0bc007000140102303cc912800700009010230281f1c80070000908c1f0a063300007000090501f0e46f0002c700014010230602f1280070000905004348280003f7000140102306c1f128007000090500c05c1f09800700009050230282d0a0007000090500408c490bc00700009010ab08c1809800700009050230281f000297
  | 7, 3, 14 => 0x140102307c7b1280070000908c1f41d800a00070002e02414010230f0467000090501f0f06f0003f7000140101f0e8280e40070000901023118720002c7000140123107c28128007001890d00c08c1f0a0007000090d82307c281c8007000090500408da40a0007000140302307c28128007000090102307d320a00070002e0240c08c1f0602870000943004094180a00070002e026300500408c1f700009010af08c1f0bc007
  | 7, 3, 15 => 0x90500405c18098007000090500408c288d05570002e024140301f0a03f7000090500408e331180070005e0102307c2812800700009050d607c280003f7000090502307c931bc00700009050040a05d0003f700009051e608c288c8007000142501f0a06f128007000090501f0bc391bc007000091942307c281bc007000090102506028000057000090505008c1f0a0217000090508708c180a0007000090502303c1f1bc007
  | 7, 4, 0 => 0x90500408c490a0007000140103608c1f0a0357000090500408c1f6a400700009050a508c1f09800700009050235201f0a0007000091940c08c180a000700009050a508c5a0a0007000090100c08c180a00070000901023220281c8007000092b00408c1f0a000700009010230bc461c8007000090500c08c0f060007000090500408e3507c0070002e0241401023348287000090508008c1f0a0007000140102307c81128007
  | 7, 4, 1 => 0x90102306c1f000357000a70500408c1f09835700009050503081f0a0217000090500407c3c0010e70002e0241408c1f0f06f7000140102408c1f604007000090101f41c970a00070000908c1f1bc720002c7000090500407d120003f7001890d00408c180a000700009050235d40a07c007000090500408c288dc007000140102306028128007000090100f07c391c8007000090502307cfb300007000090523608c1d0a0007
  | 7, 4, 2 => 0x90500408d4b07c0070002e024140123808c1f7000090500408c1f0a0b1702414010230281f0003580000408c1f0e8281c80070002e02414010180a03f7000090500408c1f0f02b70241408c1f0742f0003580002e024143582307c287000090500408c262a4007000090500408d2e118007000090500407c390000e70002e02414010230a05d7000000240c08c1809800600009010af08c1f0a00070000905023060fb1bc007
  | 7, 4, 3 => 0x90500c060280e400700009010230a0461c80070002e024140102307d127000090100c0941f0a000700009030233b0281c800700009050e007c280003f7000140101f09839128007000090500408cb70f0007001080504208c1f530007000090500c08c1a07c007000140102307c28128417000090523608c3b0a0007000d10302307c28128007000090502307c2f1cc0070000908c1f0bc6f1c80070002e02414010170a0467
  | 7, 4, 4 => 0x148ec0408c1f0a00070023a0500408c1f0a0007000090500408c1f8e4007000090500407d1a0003f7001330241401023118007000090500c2501f0a0007000090500c08c1f53400700009050230602818c007000090502307d2e1bc007000090500c08c1f530007000140102507c2812800700009010af3081f0a00070002e0240408c18098007000090112b08c0f07c007000090500408c1f6f80e7000090302307c3c000057
  | 7, 4, 5 => 0x9050040341f0a00070002e024143802307c28700009050040940f0600070023c0500408ce907c007024140100c08c1f0000e8000094300408c180f0007000090102307d070f0007000090500408c1a06000700014010175b41f0b4007000090102307c720000e7001f20240c08c180a0007000090500c08c26118007000090500403c8b07c0070002e0241405c1f0a06f70000905004478970a0557000097100408c282a4007
  | 7, 4, 6 => 0x240409418098006000095180408c1f098057000090500c08c1f5580070002e024140102307d1a7000090500405cb70a0007000140101f25c281280070000905004250180a0007001330241408c1f1bc0070000408c1f09872128007000090500408c18530007000090500c08c1f550007000a6024140102307c007000090500408c1f8f4007001461800408c1f0a005700009010230603c0000570000908c1f0a06f1c8007
  | 7, 4, 7 => 0x9051bf08c1f0a0007000090500408e4007c0070002e02414010e707c2870006a0500408c0f07c007000000240c08c1f0a02b60000930c0408c1f0a0007000090301707c28000057000140d00c05c1f0a00070002e8fc090500407c287000090100f06c1f0003f7000090502307c4f0980070000903023060281c8007000140d0042801f0a0007000000241405c0a07c006000090500408e3e0a0007000090500408c1f6e0007
  | 7, 4, 8 => 0x92b00408c1f3d4007000092740c08c490a0007000090101f0a2421c83f7000140102354028128007000090500408c1f5304170002e024146480407c287000da0500408d6d0b4007001c50500405c2811800700009050049041f0a0007000097100c08c28118007000140102307c99128007000140103e08c0f07c007000090500408cbd0980070006a0500408c1f24c007000090514e08c1f0a0007000092740c08c1f0002c7
  | 7, 4, 9 => 0x92740c08c1f0bc007000090500408e430a0007000094300405c180a0007000090500408d1e0f0557000090502307c26300007000090101707d070a0007000a70241408c0a07c00700009050230742f000557000090508708c1f0f0007000140900c08c1f0a0007000090302306028128007000090502307dbd1bc00700009050230281f060007000093582307c28678007000090500408c18550007000090500c2c01f0a0007
  | 7, 4, 10 => 0x9030230b4180a0007000091940407c280003f7000140101707c4a0002c70000905023060261bc007000090502307c6f918007000090500408d590a0007000090101706028000057000140d00405c180a00070002e0240408c0f06c1f7000090507a08c1f0002c7000099140408c1f0a0007000090500405c1f001427000140100d08c180a0007000090524408c1f0a0007000140109a07c28128007000000240408c18198006
  | 7, 4, 11 => 0x90d00c07c280003f7001890d00408c1f0f0007000090507a08c1f0bc007000140104208c1f0a04170002e024140101f0e42c7000140101707c2d0002c700009050042ac5a0a0007000090500408caa0a0007000140102307e4a128007000000240408c1f164006000090524908c1f0a0007000140102307c28920357000090500408cb50a071700009050281186f0003f700009052470101f0a03f7000090515e08c1d0002c7
  | 7, 4, 12 => 0x90503608c1f5100070002e024140101f0f03f7000090502307c28940007000090101f1c8000fc2c7000090502307c3b198007000090102307c2893c007000092740408c1b07c007000090515e08c1d0bc007000093582307e4e1c8007000147080408c1f0a0357000090310d08c1f0a0007000140102408c180a000700009010239341b07c007000140101707c2f128007000090500408c1f930007000090500408e4b0a0007
  | 7, 4, 13 => 0x9050040a0460010e70002e0241408c281186f70000901025060281c8007000090500408c1f94c0070002e050042501f0a04a700014010250341f0a00070002e024140101f0bc397000090500407c28948007000140101707c2d0bc0070500408c1f0b4260003580002e024650102307c287000091940408c1f37c0070002e024140102303c1f700009050230281f448007000090500408c1f002517000090500408c0f26c007
  | 7, 4, 14 => 0x90500408c46002557000cd0b8090500407c267000140102303c2d000357000090500408d230a0557000090500408d5d060007000140101f0a0a1128007000091780408c530a0007001a50b8090302307c287000090500408c1f950007000090500405d1e0a0557000090500408c102a000700009010233b0991c8007000090508705c1f0a0007000d608c1f0a0721280070002e024140102307c937000092740c08c1f0a0007
  | 7, 4, 15 => 0x90302307c991c8007000090502307c3c18c007000090102306d1e07c007000090500408c5a098007000090100c08c10060007000090500c05c0f07c0070000901023958180a0007000da0500408c2d0002c70000949c0408c1809800700009050042800f07c007000090500c07c3c0e40070002e024340302307c287000141800408c1f098007000090101f0bc720003f7000090302306028001227000090500408c281182b7
  | 7, 5, 0 => 0x9030230a046000057000040f82307c281c8007000090502307c2851c007000090500408cb50002c7000090501f0a06f0010e7000090515e08c1d0a0007000090508008cb50a0007001890d00405c1f0a0007000090508708c1f960007000140102304018128007000000241408c0a1180060006a0102307c281c80070002e0240408c1f1c82c7000140125707c28128007000090507a08c1f0a000700014010230e828000557
  | 7, 5, 1 => 0x25a0500408c1f0a000700009010233b03c1c80070008e0504208c1f0a00070000901023060280006c70015b024140101f0a03f70000408c1f0e9070a0007001a50b80901023060287000090520a08c1f0a0007000da0500408c2d0bc007000000102306c1f128006000090500408c1f9640070000903023060160a0007000090501707cfb1bc007000090502307c661bc007000090102348c180a0057000090500408c2d448007
  | 7, 5, 2 => 0x90500c08c1819800700014010230281f128007000090500408cb50bc00700009050043bc1f0a0007000090500405c0f060007000090500c08c1f500007000090505008c1f60421700009050040603c0e4007000090102306c1f000217000090502307c6f0012970002e0240408c1f0bc72700009010230401b07c007000098d80408c180a00070001408c1f0742f128007000090502307c281bc2b70000996c0c08c180a0007
  | 7, 5, 3 => 0x92b04208c1f0a0007000090500408c46001427000090302307c18098007000090102307c266ec00700009050a508c0f07c007000090515e08c3b0a0007000140101f0a04a0025e7000090500408c1f0a25d700009050232dc281bc007000090500408c4958c00700009050042501f0f0007000090102341c281180070000901023060991c8007000090500407cde0002c7001d80500405c1f0a0007000090500408c28970007
  | 7, 5, 4 => 0x9050231d01907c007000141082307c280d4217000a70500408c0f07c357000090500c08cc407c007000000240405c18098006000cd024140101f0002c700133024140101f0003f700014010231184a0002c70002e024140102307d2e7000090102306c1f074007000097100408c1f098007000140d82307c2812800700009050a508c1f24c007000090500408c1f97c007000090302307c3c1c8007000091080c08c180a0007
  | 7, 5, 5 => 0x90500408e64118007000090500408c1007c007000090500408deb2200070000908c0f06c0a07c007000090500c07c260003f7000090500408c0f2a4007001c50500408c283d0007000090500408c2898c007000090526208c1f0a000700009050049841f0a0007000000240c08c0f060006000090500407c2f378007000090500407c050fc2c7000090501707c2818c007000090500408c289800070241408c1f0ec280006c8
  | 7, 5, 6 => 0x14010234783a0a05570002e0240408c1f0a0727000090102307cdf1c80070000943023060281bc007000090500405c1a07c0070000908c1f41c281bc007000cd024140101f0bc007000090102307cba1c8007000140102322028128007001080240408c1b07c00700014010230bc46128007000090500408e6507c007000090500408c1850000700009010af08c1f604007000da0500408c2d0a0007000090500408cd2098007
  | 7, 5, 7 => 0x90500c08c1f4600070001408c1f1bc4a0002c700009050043ac1f0e4007000a70240408c180980070000908c180a06f000057000140d00405c1f0f0007000090500408cb50a0007000140100f07c3912800700009010230603c1c8007000090502307c6f001427000090302508c1f0a0007000090500407c2f0143f7000099980408c180a000700009010173b0281c8007000090500c08d6d07c007000090516508c1f0a0007
  | 7, 5, 8 => 0x2e024140302307c26700009010a007c281c8007000090500408d6a168007000090302307c289a000700009050d608c1f098007000140126708c1f0a0357000090500c08c1f0a0717000090508708c28118007000095180c08c180a0007000140103e08c1d0a0007000090500408c261740070005e0102307c2800035700009051e608c2f11800700009050042d0180a0007000090500408cc4060007001330b8090500408c1f7
  | 7, 5, 9 => 0x240c060280e4006000099ac0408c1b07c007000140102408c1f0f00070001408c1f0bc6f12800700009050049a81f0a0007000090500408c06060007000a70500407c280e4357000090500405c26118007000090500c08c7407c00700009010230681f11c007000090102303c1b0b4007000090502303c0a07c007000140101707c160a0007000090301707c281c8007000090526908c1f0a00070000905004060260003f7
  | 7, 5, 10 => 0x241408cc4074006000091780408c1f0a035700009050043f81f0a0007000090500408e402d4007000090102507c1809800700009051e908c1f0a0007001890d00408c28118007000cd024140101f0a000700014010230a04612800700000024230602818c006000090500408d6d06000700009050040a0a90e4007000090500c08c0f118007000090500408e6e0a0007000090526d08c1f0a0007000090500408e6c0a0007
  | 7, 5, 11 => 0x600102307c28000057001a5026470102307c287000095180408c0f07c0570023c0240408c1b07c00700009010233ac1f1c80070000901017060281c80070002e02414010230602670000905004119900e40070000408c0f07c72128007000090102306c1f1bc007000090322508c180a000700009030230602817400700009050233ec461bc007000099bc0c08c1f0a0007000090500408c180a07170000905023478281bc557
  | 7, 5, 12 => 0x908c0f06c0207c00700009050230181f0a0007000090102306c1f000557001080504208c1f0002c7000090500c08ca80a0007000090503408c0a07c007000140102307c4a0000e7000090102307c561c8007000092942307c281c8007000090500408c0f0b4007000090502303c1f13c007000090500408c74060007000090500408d6f0a0007000090501707c261bc007000090500408cec0002c70002e02414010281183f7
  | 7, 5, 13 => 0x90500408cec0bc007000090500c0a0460e4007000098b00c08c180a0007000140101707c289cc007000090102306028000bf7001890d02307c281bc007000a70102307c281c83570001408c1f0a06f128007000090500408c1f0000b7000090500a07c280e4007000090500408c0f2f40070006a0500408c1f0a02b7000090500408e720a0007000096881408c0a07c00700009050239c4289c0007001082b04208c1f0a0007
  | 7, 5, 14 => 0x90500c08c490a000700009050230a04618c007000090502303c1f300007000090102307c18001297001080504208c1f0bc007000da0241408c0a07c00700014010173a41f0a0007000090500408c1f0a2757000090500408d7407c007000090515508c1f0a00070002e024140101f0a032700009050040a0469d000700009010230a0a91c8007000092b00c08c1f0a0007000140102405c1f0a0007000000d00c05c1f0a0006
  | 7, 5, 15 => 0x92bc0c08c1f0a0007000090500408c1f9e0007000090505008c180a0217000090502303c181bc007000090502307def1bc007000090500407cfc0e4007000340102307c280d40570018a024141402307c287000090500407cfb0e4007000091780408c1f0002c7000091800408c1f0a0057000090500407c289dc0070001403023060281280070002e0241407c281bc3f7002760d00408c1f0a0007000090502303c1f304007
  | 7, 6, 0 => 0x99f00408c1f0a0007000090517208c1f0a0007000092280408c1f0a0007000090508008c180a0007000090302306c1f0a0007000090501f13c280e4007000090500408c1f9ec00700009050049e81f0a0007000090502303c0207c007000095180407c280e4057000090500408c1a11800700009030239e41f0a00070000901023119901c8007000095780408c1b07c007000090502307d5a0a00070000407c280e472128007
  | 7, 6, 1 => 0x90500408cec0a0007000090301f0a0000143f70002e024140101f0a10e7000140902307c28000217000090502307df51bc0070000905004250281180070002e025d20500407c2870000908c0a07c281c800700000024140281f0003f600009050042f4280e4007000090500408d4c11800700009050049f41f0a000700009050042dc280003f70000002423060261bc006000092b00408c180a0007000091780408c1f0bc007
  | 7, 6, 2 => 0x140127e07c28128007000096c81408c0a07c0070000908cec0a06f1c8007000090500408c1f1042c7000093440c08c1f0002c700009010239e4180a0007000090500408c0f05800700009050230681f1bc007000090501f0a039300007000090500408c0f32400700009010af08c180a0007001080504208c1f0a00070500408c0f07c2d000358000090500408c1b07c007000092740c08c1f58c00700009030230a0461c8007
  | 7, 6, 3 => 0x90500408d541180070000943004060280003f7000090500407c28a00007000090101f41c280003f700009050048c41f0a0007000090500408d5f07c007000cd0b8090500403c1f7000090500408e7f118007000090500c08c1f0a000700009050180a0391bc007000090302306028000357000090102307cfc1c8007000094300408c28174007000090500c2ec1f0a0007000090102307cfb1c8007000092b00408c1f0a0417
  | 7, 6, 4 => 0x90528208c1f0a00070000908c1f13c281c8007000090500439cd20a000700009050040941f0002c70002e758090500408c1f7000090509407c281bc007000090101707c991c8007000090500407c000fd427000000b809050230281f600009050230281f118007000090500c05c1f19800700009010230a05d000057000090502307d4c1bc00700009a040408c1f0a00070002e02414010232dc287000141800408c0f07c007
  | 7, 6, 5 => 0x140109407c26128007000090500408c5a24c007000140d00405c28118007000091940408c1f09800700009a0c2307c281c8007000090500c2181f0a0007000a70500407c280d4327000140101f128000fc2c7000091780408c1f0a0007000090500408c1f0bc417000090500408c0f16800700009010180a0000143f7000090100c094180a00070002e0240c08c1f0a0057000093440c08c1f0bc007000090502408c1f0a0217
  | 7, 6, 6 => 0x90d00c08c1f098007000140101f0bc4a0003f7000090500c3081f0a000700009011ae08c1b07c00700009a100408c180a000700009050042ec180a000700009050040941f0bc00700009010233101e07c007000dc0500408c2d0a0007000090500408d770a000700009344044341f0a000700009010232f4281c80070001401025060281280070000905023098461bc007000090500408c1f204007000090500408c1f598007
  | 7, 6, 7 => 0x2e0240408c180a0057000090116908c1f0a0007000093440408c1b07c00700009a180408c1f0a0007000090500408c1f0f07170002e024140102307d427000140102408c28118007000da050041702d0a0007024420302307c180a0008000090108c08c1f0a00070006a0100c08c1f0a00070000908c1f0a0c01c80070002e0250c01023060287000090502307d541bc0070002e0240408c1f41c28700009a140408c1f0a0007
  | 7, 6, 8 => 0x9050a508c1f0a02b70000905004478280fc55700009010233fc1f0a0007000090508707c280003f700009050230281f6f8007000090302303c1f060007000090500408e8807c007000141800407c280e4007000140d01707c281bc007000090101707c3c1c80070000908c180a06f1c80070000905004218180a00070000905004034180a0007000090101707c180980070002e0500408c1f1282c70000905004a1c1f0a0007
  | 7, 6, 9 => 0x9050f008c1f0a0007000090500408c0f348007000140902307c281bc007000090500c03c1f0003f7000090500407c110a0007000090d00408c180980070002e0500408c1f0bc4a70000905004a241f0a00070000905004308180a0007000090500407c28234007000000240c08c18198006000090500408c5d4800070008e0240c08c180a0007000090500408c1f0a0417000090102307c28590007000090500405cc407c007
  | 7, 6, 10 => 0x9050d608c0f07c0070002e024140101707c267000090500408c0f174007000cd0b8090101f0a0727000090500405c1f0a0717000090505008c1f0f0217000da0240408c18098007000090501f3ec6f0003f70002e025e80500407c2870002e0241421c2307c287000140302307c3c128007000090502307d800a0007001890d00407c280003f7000090500405d6d07c007000090505008c0a07c00700009050040941f0a0007
  | 7, 6, 11 => 0x92b00408c1f0f000700009050238401f1bc0070000908c1f0602818c007000cd4cc2e024140101f700009050040f0460e4007000090508008c1f0f0007000090500405c7407c00700014010230b428001737000090500403c180003f70002e024140302303c1f70000905004060dd0a0007000094300408c18158007000dc0500408c160a0007000090500408c28a28007000600102307c281c8007000090301f060280e4007
  | 7, 6, 12 => 0x2e624340102307c287000090500408c490f0007000000240408c261740060240408c1f058280000580000901023264461c80070002e0500408c1f0a04a700009050230400607c007000140102307cdf128007000090500c08c66118007000140102307cba128007000090500408c1f04c007000090500405c0f118007000090500408c1f0a28c70028b0500408c1f0a0357000090100c08c180f00070000901023168281c8007
  | 7, 6, 13 => 0x90500408c1f264007000093582307c720002c700009050f90102307c007000090500408c1fa3c00700009010af08c1f0f0007000090501f0a0630003f7000140102307c3a500007000090102307e8e1c80070000002404060260003f60000905004348280e40070002e0241408c1f3ec6f7000090500c08c1f60c00700009050233101f07400700014010230603c128007000090500408c28a34007000140d82307c28000357
  | 7, 6, 14 => 0x90500408d40118007000090501703c1f1bc007000090500408c1f36c00700009050040681f0003f7000092740c08c180a00070001401025034180a0007000090501f0f0391bc007000140102322028000357000141780408c1f0a03570002e024140102303c187000140301707c2812800700009a440c08c1f0a0007001890d0042801f0a0007000090500408d500a0007000140102307c28a4000700014010a007c28128007
  | 7, 6, 15 => 0x93582307c2f1c8007001a3024140102307c00700000050040341f0a00060000903023060280006c7000094301408c0a07c00700009050d607c280e40070000908c1f2646f1c8007000095180408c1f015297000090500408e1c0a0007000090502307428a4c00700009010ec0a0720003f7000090500408db0348007000090500405ca80a0007000090529208c1f0a000700009050040a05d0e4007000090505005c1f0a0217
  | 7, 7, 0 => 0x95180408cb70a005700009050230681f04c00700009010234f01b07c0070500408c2d07428000358000090508005c1f0a000700009050230281f00005700009010230a05d2a4007000000b80901023060266000090500408c1860c00700009010230f0461c8007000090102306026118007000098d80c08c180a000700009050e008c0f07c0070002e024140301f0a0397000090503608c1f0a0357000140301707c2d0a0007
  | 7, 7, 1 => 0x14010170602812800700009011cd08c1b07c0070500407c2d0a0000d4328000000241408c0a0b4006000090500405c490a0007000090301f0a0720003f70500408c1f0b4280d4058000090507a08c180a0007000090500408c1f928007000090500408e9407c007000090500408cc4118007000000240408c74060006000090100c05c180a0007000090500c3bc1f0a0007000092b00405c1f0a00070002e0241408c1f0a0637
  | 7, 7, 2 => 0x2e0240408cec0a0727000090500407c28a5c007000142942307c281280070000903023478180a0007002960500408c1f0a000700009010af05c1f0a0007000b90240408c1b07c007000090502313c28000557000090502307d401bc0070002e02414010230681f7000090500408c0f3940070000905004098460003f7000090500408e950a00070000901023348281c800700014010233ac1f128007000090500407d120e4007
  | 7, 7, 3 => 0x90500c08c1007c007000000240c08c490a00060002e024140102307d4c7000090302307c288600070000908c1f0f06f1c8007000090101706c1f0a000700009050046742307c00700009010230401b0600070000908c1f060261bc007000090500408d6d1180070002e02414010180a039700014010170b4180a0007000141800408c1f0a005700298024140101f0a0007000090500439c0f07c007000140102307c56128007
  | 7, 7, 4 => 0x90500408c2811871700009010180a0720003f70002e0240c08c1f0a072700009a640408c1f0a000700009050042ac1f0a02b700014010230a0a9128007000093582307c281c800700009050233101f1bc007000090503608c1f0002c7000090500c1701f0a00070000908c1f41c4f0a000700009050043bc180a00070002e024140109407c28700000030230602812800600009010230a05d1c8007000da0500c08c2d0a0007
  | 7, 7, 5 => 0x90500408c74118007001330b8090500c08c1f7000140129c07c28128007000090502303c1f120007000090500c08cb50a000700009010170a0461c8007000090102307c2843c00700009a6c0c08c1f0a00070002e0241401023098467000090501f0986f0003f70000903023060280002170000903023040180a0007000090500c08d5207c007000090500408dde0a0557000090500407c28a6800700009050e007c280e4007
  | 7, 7, 6 => 0x9030230601d0a0007000090500c08c1f58c0070002e024140102307d547000090500495c1f0a0007000092bc2307c28000217000090102307d121c8007000090500408c880002c700009050235b41f1bc007000090500407d1a0e4007000140102311990128007000099d80408c1f0a0057000090503608c1f0bc007000090517608c1f0a000700014a740408c1f0a00070240c08c1f06028000358000090102306c0a07c007
  | 7, 7, 7 => 0x90500408c880bc007000090500c08c1f604007000090500407c260010e70002e0241408c1f0986f7000090302508c180a00070001408c0a07c281280070002e050340101707c287000090500408e9e0a0007000000240408c1b07c0060002e0240408c180a0727000090502307c281bc717000090500c07c283780070000905004170180a0007000140102407c280003f7000091400408c18098007000090500408c10060007
  | 7, 7, 8 => 0x140102307c3a0002c7000090500408c5a0a02b700009050234784f0a055700009052a008c1f0a0007000091940408c0f07c007001080240c08c180a0007001330b8090500408c187000cd024140301f0a000700009050231d01f1bc00700014030230a046128007000090500408c1f0d40e7000090500408e9f0a0007000095188708c1f0a00570241408c1807428000218000090502307d451bc0070000905c1f0a06f1c8007
  | 7, 7, 9 => 0x140102307cfb128007000090500408c1858c007000090100f06c1f0e4007000090500407c280025e7000090102307ea11c800700009030230603b0a0007000141800408cb70a0007000090500408c0f3d00070500408c2d0a0000d4558000090500408c1f0982b7000090505008c28118217000090500c07c280143f7000093802307c281c8007000090502303c461bc007000090500408c0a07c007000140109403c1f128007
  | 7, 7, 10 => 0x9052a207c281bc007000092b00408c28118007000090102307d1a1c800700009050040941007c007000090d00c08c0f07c007000090500c08c0f0b4007000090500408cb7098007000090500406028378007000090508008c28118007000090503608c1f0a0007000140102307cfc1280070002e050040902307c287000090502303c0a060007000141082307c280004170001401017060160a000700009010237501f1c8007
  | 7, 7, 11 => 0x92740c08c1f0f0007000090500408ea60a0007000090302307c18198007000cd02414010180a000700009010e707c281c8007000dc0240408c18098007000090500408c186040070001408c1f13c28128007000090302307c26000057000090302307c28a94007000090500408dea2f40070241408c180ec28000218000140102307c28a92a37000090502307c3b0bc007001460102307c28128057000140102307c3a0bc007
  | 7, 7, 12 => 0x90500408c1faa40070000964c0408c180a0007000090500408ea80a0007000090504208c1f0a0417000090102306c28118007000090102306c0207c007000091940407c280e4007000097800408c1b07c007000090302307c28300007000090500408c880a000700009010af08c2811800700009050232a0281bc007000090502307c4fa9c0070000905004060280143f700014010232f42812800700009050043f8180a0007
  | 7, 7, 13 => 0x90500408c180000b70000905023124281bc0070023c0240c08c180a0007000090507a08c1f0f00070000901023060260000570000905023018180a0007000090502307d2f0a00070000903023060281bc007000092b02307c281bc007000090101f264720003f7000090500408c1faa80070001408c1f0a0c01280070000905028118391bc007000094300408c18098007000090500c07c660003f7000090102307d07098007
  | 7, 7, 14 => 0x14010233841f0a0007000090502307def300007000090d02307c2818c007000092bc2307c281bc007001f20241408c0a07c007000090102307d9b1c8007000090102306c1f0000e7000090302306028000557000090500c08c180002c700009050ab08c1d0bc00700009032ab08c1f0a0007000140102307c3a0a0007000090515e08c1d0f0007000090d00c07c280e4007000140101707c3c1280070001408c180a06f128007
  | 7, 7, 15 => 0x92740c05c1f0a000702414010230b43b0a0008000090102307c26174007000090500408c0207c00702414010230b4001542c80002e024140302307c6670002e024140101703c1f700009050042ec28118007000090500c08cec0a00070000908c1b07c281bc007000090500403c1f0fc0e70002e024140101f0f0397000140101707c2d0f0007000090101f0e4720002c7000090500408d8d0a0007000090500c08c1f640007
  | 7, 8, 0 => 0x908c281186f1c80070000905004218281180070002e0241486c0408c1f700009050230281f1c8007000042501f0a072128007000090101f0bc391c8007000090102303c1f1c8007000090101f0f0720003f7000090505008c1f084b37000090101f060260003f7000090500408c1a0b4007000090500c08c180bc007000141808708c1f0a0007000140d00407c28000327000090500c08c1b07c0070002e0240408c1f264727
  | 7, 8, 1 => 0xcd0b8140101f0a04a7000090507a05c1f0a0007000090500408c7d07c007000090500408c18640007000140101703c2d0a0007000090500408c1f0000e7000090500c08c1f1ec007000095780c08c180a0007000090500408c1fac0007000090500408eaf0a000700009052ae08c1d0a0007000090502307c28ab6ac700009050043101f0003f7000090500408d1e098557000090102307c931c8007000090508708c1f098007
  | 7, 8, 2 => 0x90500408eb207c00700009050230281f128007000090500407c286203f7001080504208c180a0007000090500c08c1f204007000090500408c1b060007000da0500408c2d0f00070240c08c1f060280006c800009052b108c1f0a0007000090515e05c1d0a00070000905004308281180070002e024140102307d407000090100c08c5a0a0007000091780c08c1f0a000700009050bb07c281bc007000090500408c1f0a1917
  | 7, 8, 3 => 0x9050230281f0b4007000090500408e4d07c0e70002e02414010233101f7000090500c08c180a0007000090500408cb50f000700009052b508c1f0a0007000090508607c281bc00700009010231d01f06000702414010230581d0a000800009ad00c08c180a0007001890d00408c1f0980070002e0240408c1f0f07270002e0240408c1f060267002b30500408c1f0a000700009050045b41f0003f7000140102316828128007
  | 7, 8, 4 => 0x133024140101f0e4007000090500407c289083f700009050041d01f0003f700009050c207c281bc007000091780408c180a0007001080504208c1f0a0417002b702414ad82307c2870000905004094180002c7000090500408c1f0004070002e024140101f0983f70240c08c1f0b428000058000090504408c1f0a0007000090500408c181ec007000001780408c1f0a0356000090500407c281c43f7000140110408c0f07c007
  | 7, 8, 5 => 0x90102307d2e1c8007000000247a08c180a0006000090500c07c260e40070000905004094180bc0070000c08c1f06028128007000090302307c490a0007000090500c08c1f0a041702414010230583b0a0008000090302307c280010970002e02414010235b41f7000090500407c3c378007000140102307c28208007000090500403c460003f700009010232dc28000057000090500408c18204007002b80500408c1f0a0007
  | 7, 8, 6 => 0x2e0240405c1f0a0727000140103e08c1f0002c7000090500c0941f0a0007000090500408d1e07c0e7000090500407c3c0143f7000090302307c283600070240408c2d06028000058000140101f0a04aae4007000090502307c2618c007000cd024140101f0f0007000091940408c1d0a0007000da0500405c2d0a00070006a0500408c1f0002c70008e0507608c1f0a000700014010230f046128007000090500405c1007c007
  | 7, 8, 7 => 0x90505007c280843f70002e024140102303c467000090500f07c6f0003f7000090102307ebc0a000700014aec0408c1f0a0007000140102334828128007000090500405cb50a0007000001800408c1f0a005600009050049f81f0a00070002e02414010231d01f7000090112b08c1f0a0007000140102408cbd0a00070010b024140102307c007000140301f0a04a0003f7000090500403c1f000327000090500408c1fae8007
  | 7, 8, 8 => 0x90100c08c281740070000905004060282340070000905004060260e4007000140103e08c1f0bc00700009052bd08c1f0a000700009050d608c1f938007000090500408c180a041700009050042801f0a071700009010233b0261c8007000093440c08c180a0007000092740c08c28118007001890240408c1b07c007000090307608c180a00070006a0500408c1f0bc00700009050042a0280003f7001330b8090500405c1f7
  | 7, 8, 9 => 0x905004124280003f7000143582307c281280070000905004094180a00070028b0504208c1f0a000700014010230a05d12800700009050042501f098007000090500408d83118007000090100c060280003f7000092b00407c280003f70000905004044180a0007000090501703c0a07c0070001408c1f0f06f128007001330240408c1f1c8007000093580c08c1f0a0007000090508007c280003f7000090500408ebe0a0007
  | 7, 8, 10 => 0x9052c108c1f0a000700009010af07c280003f70002e02414010232a028700014010170a046128007000090500403c1f0010e70002e0241408c0f07c6f7001f20240408c18098007000090500408c1fb00007000090507a08c28118007000090500c08c1f260007000140102307c28afc007000090500c07c970a000700014010180a04a0003f70002e0500c08c1f0a04a7000090302307c261c8007000090500408cec264007
  | 7, 8, 11 => 0x2e024ac0102307c287000090500408c1f24c2b7000090504208c0a07c0070000921c2307c280000570002e024140102811839700014b100408c1f0a000700014010170b4281180070002e024142002307c287000090500408c1fb0c007000140102307d1212800700014012c208c1f0a0007000090500c08c1f264007000090500408c0f07c2b7000090101b07c280003f7000090502335c1d0a0007000090102307d061c8007
  | 7, 8, 12 => 0x502408c1f0a0216000140d00405c1f098007000090500408dc60a00070000905004060970a00070002e0500408c180a04a7000090502304006060007000140102307ec61280070000901023060261c8007000090500408c0f2dc0070002e0241401023124287000090d00c08c1f198007000090500405c0f0b40070001401023324289cc007000090102307c28b140070002e0240403023060287000090502307d831bc007
  | 7, 8, 13 => 0x92b80c08c180a0007000090500408c1f72800700009050233100a07c0070002e024042bc2307c2870014f0241408c0a07c00700009050802801f0a0007000090102307dc31c8007000090302303c1f0000570001405c1f0a06f128007000090500408cec0f0007000090500408da12dc0070000901028118720003f7000000240c07c280143f6000090500c2681f0a0007000090102303c1f1640070240408c1805828000058
  | 7, 8, 14 => 0x90502307c4f500007000140102408c1f098007000090102306026128007000090500408ec807c0070002e0241407c280e46f70001405c1f0b4281bc007000090500408c182640070002e0240408c1b07c28700009178042681f0a0007000143802307c28128007000090500408c46b1c007000090500408cd253000700009010af08c9f0a0007001080504208c1f0f0007000097100408c26118007000090500c05c1f0002c7
  | 7, 8, 15 => 0x90500408c1f73c0070000005004034180a00060002e0240408c281187270000002404060280143f60000905004268180a00070000907c281bc720003f7000095181408c0a07c007000140102307d1a128007000090500417028118007000090500c05c1f0bc007000094300408c0f060007000090102303c1f41c00700009358233b0281c800700009010ab08c1b07c00700009050233a40a07c007000090500408c10118007
  | 7, 9, 0 => 0x340102307c2800071700000024140281f0e4006000090500408c1fb28007000090500408cc40b4007001330b8090500408c467000090500408c1f0a2c97000000241408c0607c00600009050042dc280e400700009050044580f07c007000090500405c180002c700014010e707c28128007000090102303c18000057000091780408c1f0f00070009c024140102307c28700009010230b418098007000090500407c281c52c7
  | 7, 9, 1 => 0xda050230b4281bc007024040302307c160a000800009050230401f1bc007000090500408c9f0a000700009052ce08c1f0a0007000090500408d63118007000090110d08c1f098007000090500c07c28284007000090500405cec0a0007000090500408c1f0a2cd70002e024140102307c287000090301f0a0390000570000905004b301f0a000700009050a508c1f0002c7002cb0500408c1f0a00070002e02414010bb07c287
  | 7, 9, 2 => 0x90522508c0a07c00700009031cd08c180a0007000090101f0a0720010e70002e0242307c281bc7270002e024140108607c287000090102306c5807c007000000240c08c180002c600009050040a04637800700009b3c0408c1f0a0007000a70500408c1f0d42c7000090500405c180bc007000090505c07c281bc007001080504205c1f0a0007000090500405c1b07c0070000908c1f0a063000057000090502303c0a118007
  | 7, 9, 3 => 0x1f80241408c0a07c0070000943004060280e4007000090101f41c280e4007000090500408c7e07c007000000241408c1907c006000090500c08c10060007000090500408c0f47000700009050232d4281bc007000090500408d8111800700009050a508c1f0bc007000a60b8090500408c1f7000090500408ca90002c7000090500408c1e07c007000090500408c1fb400070000408c0f06c1f128007000090511b08c0f07c007
  | 7, 9, 4 => 0x2e02414010c207c28700009050040a0460143f7000a70500408c1f0bc357000090500408c1f0f0417000090d00408c1f0a0717000090500408c1f120007000093440c08c1f0f0007000090500407c390014270000935823060281c8007000090500408c0f478557000090102307c281c82b7000090508708c0f07c007000090500408c1fb44007000cd024140102811800700009050230284c07c007001330b8090502307c6f7
  | 7, 9, 5 => 0x90500408ed40a0007000090500408c740b400700009010232dc281c800700009b4c0c08c1f0a0007000090512708c1d0a000700009b480408c1f0a0007000090500408c2f2a4007000090502307d631bc007000091780405c1f0a00070000905004060282840070000901023750ec1c8007000140101f0e44a0002c7000000240c08c180bc00600009010180a039000057000090102306026001227000000240c08c1b07c006
  | 7, 9, 6 => 0x1890d00408c0f07c007000140101f0bc39128007000650102307c281280070015b025460102307c287000090502307d811bc007000140102303c1f128007000140101f0f04a0003f7000090500c08c0a07c00700009050040941f0f0007000091a80c08c1f0a0007000090501f0a0de1bc007000090502307c28b5800700000024230281f1c8006002d5024140102307c007000090522c08c0a07c007000090500405c1f204007
  | 7, 9, 7 => 0x90500408c1f0a2da700202024140102307c007000090512708c3b0a0007000090501f0a06fb64007000000240408c1b060006000090501f0a06f0143f7000090500c08c460002c70002e0240408c1b07c00700009b600408c180a0007000090500408c1f0a2d77000cd0241407c281bc007000140102307c9312800700009050ae08c1f0a06c70001408c281186f128007000090102306016098007000090500408ceb07c007
  | 7, 9, 8 => 0x2e02414010232a8287000090500c08ea60a0007000090102307c72001427000a70500408c1f0a03570000905004478280e45570008e0d00408c1f0a0007000092740c07c280003f7000090500408c1f11c007000090508707c280e4007000091783608c1f0a000700009b4c0408c180a000700009050230601d0bc007000340302307c281280070002e024140100f07c3f70001401023b6c2d0a000700203024140101f0a0007
  | 7, 9, 9 => 0x908c1b0281f0a000700009b740c08c1f0a0007000090500408c282a40070000408c1f1c84a0002c7000090500c08c880a0007000340101707c28000057000090502307c28b70007000090500c08c2f118007000090104208c18098007000090500405c1f0a0417000090500408c1f240007000090526708c1f0a0217000090500408c0a060007000091e82307c180a0007000000240c08c180a0006000090502303c2d1bc007
  | 7, 9, 10 => 0x90507a07c280003f700009050040941006000700009052de08c1f0a0007000091780408c880a00070000905004a701f0a0007000090503608c180a0007000090d08008c1f0a0007000090502307c4f0002c7000090500c03c1f0e4007000090500408c282b4007000095180408c1f0142c7000090505008cbd0a0217000090500408c1f1c5377000000503608c1f0a03560500408d6d07c2d0003580002e0500408c1f0f04a7
  | 7, 9, 11 => 0x9050ae08c1f0a0217000140302307c3a0a000700009050230281f000357000090501f3ec391bc007000095180408c1f0bc0570002e0249d0302307c287000090500407c3f1542c7000090515e074280003f70240c1d82307c180a00080000408c1f0bc72128007001890d00407c280e4007000090500408cbd0002c7024340302307c1d0a000802414030230b41d0a000800009050230603b0bc007000090502303c1f18c007
  | 7, 9, 12 => 0x90500403c180e40070000901023478281c8557000090102306c2d0a00070000921c2307c281c800700009010af08cbd0a0007000090500408cbd0bc007000146b44208c1f0a0007000000240c0941f0a00060002e024140102307d83700009052e008c1f0a0007000090102303cec1c8007000090502307cc00002c7001080504208c28118007000090500408c1b118007000090502307c28b7c007000090502307c4f0bc007
  | 7, 9, 13 => 0x90102307e4e1c800700009050230612f0a000700009050042500f07c007000090500408c1f0a2e270002e024141e82307c287024340302307c3b0a000802414030230b43b0a000800009050230606f0002c7000090500408c1f098717000090500c08c28118007000090500c08c0207c007000093582307c991c8007000095180408c18098007000090500408d010a0007000090500408c28b84007000140102307d2e128007
  | 7, 9, 14 => 0x91780408c2811800700009050233b0281bc007000090302303c1f1c80070002e0241457823074287000090502307c2f3000070002e02414012e507c287000090515e08c1d37c007000090500408c1fb90007000097800c08c180a00070002e0500405c1f0a04a70000905004b8c1f0a0007000090502307d901bc007000090101707c261c8007000090500407c282fc3f7000140101f0a1b3128007000090500408c7b118007
  | 7, 9, 15 => 0x9050040401f0003f7000090500408c1f000297000090500405c1f264007000095180408c1f0a00570022b0d00408c1f0a0007000090500c08c1f0000e70002e0500405c1f0b42870000408c1f0a07212800700009050230602f1bc007000090500408c81118007000090502306c1f1bc007000090501f0a03918c00700014010230e8180a0007000090500408c1fb98007000090500408c1f3ec0070000002404060260e4006
  | 7, 10, 0 => 0x908c1b0081f0a0007000090500408eec1180070500408c1f0b4000d42c8000090122508c1809800700009010230602617400700009050040681f0e4007000090528308c1f0a0007001330500408c1f12800700014010230b428bac00700009052ea08c1f0a0007002e90241401023ba0287000090500407c28002e77000092540408c1f448007000da050040b4280003f7000090502307c4f0a00070000908c1f3ec6f1c8007
  | 7, 10, 1 => 0x90505008c1f098217000cd0b8090500407c2c7000090302307c66000057000090502307c28bb4007001330b8090500407c3f7000091782307c281bc007000140d00405c0f07c007000090102303c181c800700009050042d4280003f7000140302307c2612800700009518042181f0a0057000090500408cbd0a0007000093582307c3c1c8007000090502307c7b1bc00700009010ec0a0391c80070002e0240407c281c83f7
  | 7, 10, 2 => 0x90508008c1f098007000098b00408c180980070002e02414010230401f7000090500408c5a0002c7000090500408c1f104d57000090502307c28304007000090500408c28118417000090302307c00015297000090301f0a0391c8007000093440c08c28118007000090500408c180000e7000090502307c283000070500408c1f0b42f000358000090102307c28bb8007000090502307c811bc007000141800408c1f0002c7
  | 7, 10, 3 => 0x91784408c1f0a0007000090101f060280143f7000cd0b8090500407c2f7000141082307c28bbc007000090507a08c1f158007000090515e08ceb0740070000908c1f0a0631c8007000090100c08c18098007000090507a08c1f3300070002e024140105c07c2870000905023060281bc007000092b00408c1f0980070000905004098460e4007000090500f0281f0003f70002e36814010230b4287000090500408c0f07c7f7
  | 7, 10, 4 => 0x2f30500408c2d0a000700014010281184a0003f7000090102307c28bc8057000090302348c180a0007000090500408c1fbc40070002e02414010232d428700014010230602612800700009050040942811800700009050230081f0a0007002f00500405c1f0a0007000090500408c49098007000141800408c1f0bc0070000905004308bd0a0007000090500406028318007000140102408c0f07c007000140100d07c180a0007
  | 7, 10, 5 => 0x2e0241408c0f0281f7000090501f098391bc0070002e024140102307d637000090500408c28328007000090502307c281bc41700009010230600001529700009010180a0391c8007000093581707c281c8007000090500407c28bd03f70000949c0c08c1f0a0007000090500408cc807c007001890102307c2836000700009010af08c1f09800700009010230681f1c800700009050362681f0a0007000090500408c5a0bc007
  | 7, 10, 6 => 0x90502507c281bc007000090101f0a072bd800700009bd40c08c1f0a0007000090503608c1f0f00070000905004268880a0007000140101707c28838007000090500403c2d0003f70500408c1f0b428000358000090109407c281c8007000090302307c180002c70002e024140126a07c2870002e024140101f0a0de7000000504208c1f0a04160000905004280b50a0007000090102307d4c1c8007000140101f0e8970a0007
  | 7, 10, 7 => 0x90302307c180bc00700009050239340a07c007000090500408c5f000217000090500c07c000fc2c7000141800408c1f0a0007000090500405c10060007000140102407c280e40070028b0500405c1f0a0007024140101f0a000084328000cd0b8090500407c287000090500425c281180070002e0500408c281184a70001407c281bc4a0003f70000901023098461c8007000090102341c280005570002e024140102307d817
  | 7, 10, 8 => 0x14180042181f0a0007000090500408c99118007000090102307d541c8007000090102306026000357000090500408c880f0007000000240405c1b07c006000090500408efb07c007002fa024140102307c287000090102307c28be4007000090500c094180a0007000092b00408cd20a0007000092741408c0a07c007000090500408cd20002c7000090502307c28be0007000090500408ef70a0007000090500408e2707c007
  | 7, 10, 9 => 0x90500408c5d0002c7000090508708cb70a00070000908c1f0986f1c8007002fe0500408c1f0a0007000090500408c1fa38007000090500405c0a07c007000340101707c281c8007000090500408cd20bc007000000240c08c10060006000140102307efd128007000090500c07c2f0003f7000090500408c1f0a2fc7000140d00408c1f0a0717000000240408c1e07c0060002e024140102303c2d7000090501707c1d0bc007
  | 7, 10, 10 => 0x3010502307c28c000070000905004060000fc2c70006a0500c08c1f0a00070002e024140302307c2c7000140102307c66128007000090500426828118007000090100c08c1f0a02b702414010230681f00035800009050d608c1f0002c7024040301707c28000058000090501f25c281bc007000140101f0a04a0010e7000090102307c28bfc0070002e0502307c281bc4a7000090502307c2835000700009010233b0180a0007
  | 7, 10, 11 => 0x90500408c2f174007000098c0140102307c00700009050043b0280003f700009050230291e07c007000140303e08c1f0a0007000140102307c281282b7000090500405c460002c7000090102307c72002097000a70240408c1b07c007000090503605c1f0a0007000140102307c3a0f0007001890240c08c180a0007000090530308c1f0a0007000092540408c0f07c007000090102306c1f060007000140102307c4ac08007
  | 7, 10, 12 => 0x90502307cdb1bc00700000050230281f1280060500408c1f05828000358000140101707c280dc007000140106d08c1f0a000700009050040602f0003f700014010232dc281280070002e024140302307c2f7001080504207c280003f7000090502307c28c14007000090302307c28003047000090500406c1f0003f700009050d608c1f0bc007000090302307c180a0007000040902307c281c8007000090502307c991bc007
  | 7, 10, 13 => 0x2e024140102307d907000090101f264391c8007000090501707c6f0002c7000090500408cd20a0007000090500c07c660e400700009050e008ca80a00070000905004c181f0a00070006a0500408c180a00070002e02414010230602c700009050230281f00021702404030230b4180a0008000090509a07c281bc0070000c08c1f0a04a000057000090500405c880a00070000901023479070a0557000090500405c2f118007
  | 7, 10, 14 => 0x9050230281f0740070010c01023060281280070002e420141082307c287000140101707c283600070000408c1f41c28128007000090500407c810003f700009050040a0a11180070002e024140102306c1f7000090102306c1f448007000091780407c280003f70002e02414010233b028700009358230a0461c8007000090502307c6618c00700307024140102307c287000000240408c1f11c006000140103e08c180a0007
  | 7, 10, 15 => 0x90503608c880a0007000090500c08c1f2e8007000da0500408c280dc00700009050d608c1f0a0007000090500408c1f0480070000408c180a04a000057000090501707c2f1bc007000090500408c2817400700009c200408c180a0007000d11a80c08c1f0a0007000140102307c4a001427000092780408c0f07c007000140101707c3a0a0007000090500408c1f002157000140102307c284940070002e02414010230602f7
  | 7, 11, 0 => 0x92b00439c1f0a0007000090101f060260e400700009c30140102307c287000090500408c0f07c717000091780408c1f2e8007000090500408c28c2f0a7001080241408c0a07c0070002e024140102307c7b700009050048e02307c007000140102307d110a0007000090500c08c180f0007000090500408c100b4007000090500408f0907c007000090500408d6a07c0070002e024140302307c287000090500c08c1f37c007
  | 7, 11, 1 => 0x90500c2801f0a00070240c08c1f0ec28000058000092740c08c1f0980070002e024140102307c81700014c402307c28c3c007000090500408c1f448007000090501f0a0a11bc007000090302307c661c80070002e024140102307ce37000090101703c1f1c800700014c380405c1f0a0007000090530d08c0a07c007000000240408c1b118006000340302307c28000357000090101f0f0391c80070002e0245e0102307c287
  | 7, 11, 2 => 0x90500408c1837c007000090500408c1a000557000090500408c182e8007000090500408c0a118007001e30302307c28128007000090500405c1f0000e700009052a008c28118007000090500408c1fc48007000090500407c281043f700009c440c08c1f0a0007000091940408c1f314007000000241408c060600060240408c180742800005800009050230742f11800700009030ab08c180a000700009050043101f0e4007
  | 7, 11, 3 => 0x90302307c28c5800700009050045b41f0e4007000090503608c28118007000090507a08c1f098007000090526b08c0a07c007000090500408c1fc540070240403023060160a00080000905023040181bc007000090502303c0a0b400700014010234782812855700009050e808c1f0a00070001421c2307c28128007000140102307c28c500070002e0241401023060287000090131307c281c8007000090500408c1f0a0757
  | 7, 11, 4 => 0x90500408ce407c007000090500408c1fc680070000905004280180a0007000090500408c1fa840070240408c180ec28000058000090502307c2f9c0007000092740408c18098007000340102307c28c64007000090515e08c1d09800700009051ad08c1f0bc007000090102307d401c8007000140101707c2612800700009a440408c1f098007000000242306c1f1bc006000090500408c1fc600070000905004c5c28118007
  | 7, 11, 5 => 0x140101707c2d098007000090d00407c280143f7000090500408c0f2a0007000090514e08c1f448007000090505008c0f07c217000090500408cbd604007000090500407c280e4717000090500408ca96400070002e024d10302307c287000090500408dd407c007000090500c08ceb07c007000090500c05c180a00070000905004398180a00070031dc70140102307c2870031b0500405c1f0a0007000140302303c1f128007
  | 7, 11, 6 => 0x90500403c460e40070002e024143c02307c287000090508008c0f07c0070001408c1f3ec6f1280070023f024140101f0a000700009010233101f1c800700009050041d01f0e4007000090500408c1f0a31e70023c0241408c0a07c007000090500408c0f0dc007000090515e01023068007000090500c08c1f158007000090500c08c1f3b8007000090102307c28909f0700009050230281f1bc0070002e024140101f098397
  | 7, 11, 7 => 0x90502303d4807c00700009050230281f00055700009050231186f0002c7000090101f098720003f7000090100c08c0f060007000140109407c4a0002c70000901023888281c8007000090102306028c58007000092b00408c0f07c007000090500408c10058007000a70500c08c1f0a0357000091940408c1f0002c70008e0d00c08c1f0a0007000000500405c0f0b4006000090502307c28c7c0070002e024140102507c287
  | 7, 11, 8 => 0x90500c08c282a4007000090500408c0f1240070000905004094180f00070002e0500407c281283f7
  | 8, 0, 0 => 0x189024140102307c26002000420140102307c28128008000090500408c1f0a000c820000241496c0408c1f0a0008000090500408c1f0a21d002000025460500408c1f0002c8000da024140102307c3c002000000090102303c1b07c007000090500408c1f05828002000024141400408c180a0008000090500408cc907c280020000240408c1f264281c8008000090500405c0f07c28002000024140102307c28a90008000140102307c1d0a04a002000024140d00408c1f0f0008
  | 8, 0, 1 => 0x90500c08c1f0a000016000024140102307f210a0008000000241408c281186f001c00000140109407c2812800700009050048942307c000b2000000090500407c2f0e400700000024650102307c28001c00000090500408c0f07c00700009430140302307c28002000000090500407c3c0003f700009050340101707c28002000024140104208c1f0a000800009518140102307c2f002000024140102307c5a0a000800000024140101f0e4000b1c00024140102303c0a07c008
  | 8, 0, 2 => 0x9518140102307c280020000002e024140102307c3c7000000240408c1f1c8000b1c00024140102307c3c118008000090500408d6d07c28002000024148b00408c1f0002c8000140102307c281bc4a00200002414010233a41f0a000800009050048942307c2f002000024140102307c28c0000800009050040902307c28002000000090d00c08c1f0a0007000da024140101707c28002000024140102307c289cc00800009051e6010230a046002000370090500408c180a0008
  | 8, 0, 3 => 0x9050040302307c2f002000000090102307c2f1c800700108024140102307d4c002000024148b00408c1f0bc00800009053220102307c2800200002546050042181f0a0008000090500408c1f348280020000500408c1f0a04a00055800009344140102307c280ae000024140102306028000058000090102307c281ca18002000024140100c08c1f0002c80023c0500408c1f0a04a0020000250c0500408c180a0008000090500408c1f41c28002000024047342307c281c8008
  | 8, 0, 4 => 0x108050041082307c28002000024140102307c28bc8008000090500408c0f07c0003a0000002e024140101707c287000090500405c1f0a0460020000515e0102307c28128008000a7024140101f0a0000fe0007e0090500408c1f0a0008000090500407c180a0000fe000024140102307ee80a0008000096c8140101707c28002000024140102307c28174008000090500408c0f0a04600200002414010ab08c1f098008000090500408c1f6bc28002000024147800408c0f07c008
  | 8, 0, 5 => 0xa7024140102307cba0020000b8090500408c1f060288000090500407dbe0a0a100200000133024140102307c00700009051e00101f0a039002000024140d00408c2811800800009050040302307c28002000024141400408c1f0f0008000090500408c1f000350b2000000090102307c281c800700009c94140102307c2800200002414010230a30b118008000090502303c1f0a06f002000024140132408c1f0a0008002e9024140102307c28002000024140102307f230a0008
  | 8, 0, 6 => 0x97800408c1f0a072002000024141400405c1f0a000800000024140102306026001c000b8090500408c1f098008000090500408c1f0a0001c6000024140102307ce50a0008000090503408c1f0a06f002000024140101707dbe0a0008000090500408c1f0a000622000368090500408c28118008000090500408c1f0a327002000000090500c08c1f098007000090500408c1f0bc000d60000b8a7024140102307c28800189050340102307c28002000024140102307c28c98008
  | 8, 0, 7 => 0x96c814010230a04600200002414010233b0281c800800009430140102307c3c002000024148680408c1f0a0008001f2024140302307c28002000024140102307c280032a8000d10500408c1f0a04a002000024140102307c2800035800009012ab08c1f0a072002000024140102307c28ca400800009344040302307c28002000024140132808c1f0a0008000090500408c1f0a24200200000009050040a0460003f7000da0241408c1f0a06f00200002414010234781f500008
  | 8, 0, 8 => 0xb8090502307c281bdc00024140302307c28128008000090502307c281186f0020000241401023b6c1f0a0008000090522c0102307d83002000024140102307f2c0a0008000096c81408c1f0a06f00200002414012b608c1f0a000800189024140102303c1f0020007c8090500408c180a0008000090500c08c1f0a072002000024141402307c28000218000090500408c1f0a32b0020000002e02414010230a0467000000241407c281bc000fdc00024140102307c3c000058
  | 8, 0, 9 => 0x2414010232dc28001c000249d0500408c490a0008000090500408c1f0a2ad002000024140100f07c280003f80000971014010230a0460020000249d0500408c1f0002c8000090500c08c1f0b42800200002414010236f82811800800000024140102307c280adc00024140101707c28000058000090500408c180a072002000238090500408c1f0a000800009430140101707c28002000024140102307c283d000800000024140101f0a000439c00334090500408c1f0a0008
  | 8, 0, 10 => 0x9050340101f0a0000fe000000090500408c1f001427000000250c0102306028001c00000090102307d070a00070002e024140102303c1f0a200002414010234781f0002c8000090500408c2d060280020000241408c1f6f8281bc0080002e0271c0500408c1f0a20000249d0500408c1f0bc0080000905050010230a046002000000090302307c28000057000090500408c1f0a03508600002414010230602812800800189024140101f0a039002000000000241408c0a07c006
  | 8, 0, 11 => 0x9cb8140102307c280020000249d0500408c1f0a0008000090500408e4d07c280020008ac090500408c1f0a0008001890240408c1f0a072002000024140102307c000842c800009cb4140102307c28002000024d60102307c281c8008000090500408d1e07c2f002000050047342307c28128008000000500408c1f128000b1c00024141402307c281bc008000090500408e5607c28002000024140110d08c1f0a000800009050042ac2303c1f002000000090102306028000057
  | 8, 0, 12 => 0x24140102347828155c00000090508708c1f0a00070000943014010230a046002000024140102307c991c8008000090500408c1f074000b2000024140102307c2f0002180002e024140d00408c1f0a200002414010230602800122800009052360102307c280020000241496c0c08c1f0a000800009cbc140102307c28002000024140102307c280006c8001a50b8090500408c1f0a2000000140102307c2f128007000090500408c1f0a2eb002000368090500407c280003f8
  | 8, 0, 13 => 0x96c8140101f0a0000fe000001890d00408c1f0a0007002f3024140102307c28002000000140102307c2812800700000024140302303c1f001c00420092b00408c1f0a000800000024140101707c26001c000241401023060160a000800108024140102307c000b200002414010234781f0a0008001f2024140102307c3c002000024140102307c1d0bc0080002e368090500408c1f0a200002414010230a04600005800009050420302307c28002000c74090500408c1f0a0008
  | 8, 0, 14 => 0x9518140302307c280020000b8090500408c0f07c008000000b8090500407c280fdc00024140101f0a0460003f8000a7024140102307c260020000241408c1f0a06f000058000090500408c1f0f072002000024140104208c180a0008000090500408c1f06026002000024149980408c1f0a0008000090500408c1f0a000086000000090502307cfb1bc007000090500408c1007c280020000250c0502307c281bc00800108024140102307c2f002000024140103608c1f0a0008
  | 8, 0, 15 => 0x90500408c1f0b43c0020000b8090500408c1f0a0468000000241408c1f0a063001c00024140102508c1f0a0008000090502303c0a07c28002000000000240408c18098006000090500408c1f1bc000b2000000090500c07c280e40070002e025b20500408c1f0a2000024140102307c3c128008000090500408c1f07428002000024042ac2307c281c8008001330b8090500408c1f0a2000025460500408c1f1ec0080002e0241491c0408c1f0a2000000090500408c0f060007
  | 8, 1, 0 => 0x9053310102307c280020000000905004060280e40070002e024140101f0a03900200000009010233b0281c8007000090500405c1f0a072002000024140101f6f8280003f80000002414010230681f001c00024140102307c2f1bc008000090500408c1f0a268002000024140322508c1f0a0008000090500408c1f0ec28002000051e00102307c28128008000090500408c1f000550b2000024140102307c28cc000800009518140102306028002000420090500408c1f0a0008
  | 8, 1, 1 => 0x905004894230602800200002414010230602817400800000024140102309846001c000266f0500408c1f0a0008000090515e0102307c000b2000024140101707c28128008000000240c08c1f0a072001c00024148b00c08c1f0a0008000090526b0102307c28002000024141400407c280003f8000090500408c1f0a0002fe000024140102303c2d0a000800000024140109407c28001c00024140102307c2f000558000090500408c1f0a3320020000500408c1f0a04a838008
  | 8, 1, 2 => 0x9050ac0102307c28002000024140102307c2800055800000050340101707c28001c000000901023060281c8007000090522c01023060280020000b809050500102307c288000090500408c1f0a000ab20000b8090102307c281c8008000090515e0102307c2f0020008f009050042ec1f0a0008000090500408c1f2dc28002000024140102307c281bc008000090500408c1fccc2800200002414010ab08c1d0a0008000090500405c1f0b4280020000b8090500408c1f6f8288
  | 8, 1, 3 => 0x9050041082307c3c002000024140102306c1f0a0008000090102307c180a000016000cd4090500408c1f0a000800000050040902307c28001c0002414010239e41f0a0008000da02414010230b4280020007c8090500408c2811800800009050042bc2307c28002000024140102307c28920008000094300408c1f06028002000cd0090500408c1f0a0008000090500408c28118a90020004cc2e024140102307c008000000241408c1f0986f001c00024140100c08c180a0008
  | 8, 1, 4 => 0x9a10140102307c28002000024140102307d1c0a0008000090500408c1f2042800200002414ad00408c1f0a00080000905004cdc2307c28002000024d10500408c1f0002c8001f20241408c1f0a06f002000024140133608c1f0a000800009274140102307d6300200002414010230a0461c8008000090500408c1f0a000bd2000024140101f0a0000143f800009430140101f0a0000fe000024145780408c1f0a000800009051c20102307c28002000024140302307c28000358
  | 8, 1, 5 => 0x8e024140302307c28002000000090500405c0f07c00700000024140101f0f039001c0002414010230b428118008001890500408c1f0a04a002000024140104205c1f0a0008000090502307c281bc72002000adc090500408c1f0a00080002e024140102307c28016000024d10500408c1f0bc00800009518140102307c3c00200002414010230a046128008000090500408c1f0a31900200002414010234781f0a05580002e0250c0500408c1f0a2000024140102306028000358
  | 8, 1, 6 => 0x338024140102307c280020000250c0500408c1f15800800009518140101707c28002000024140107608c1f0a0008000090504208c1f0a00008600029c090500408c0f07c008000da024140102307c260020000241408c1f0b4281bc008000090500408c0f07c1800200002414011ae08c1f0a000800009050048942307c3c0020000241408c1f0a06f128008024140104208c1f06028002400024140d00408c1f098008000000240408c1f26472001c00000090500c08c1f198007
  | 8, 1, 7 => 0x9050239c41f0a06f002000000090500408d6d07c00700014010ab08c1f0a04a002000024140101f060280e4008000090500408c0f07d12002000024141400408cbd0a000800108024141082307c280020000240408cec07c281c8008000090500499c2307c28002000000090500407c260003f70000002414010233101f001c00ce4090500408c1f0a000800009050040302307c3c002000000090102307c3c1c8007000090522c0102307c3c002000000090102307c18098007
  | 8, 1, 8 => 0x90500408c1f0a000106000000090500408c0f1180070000002414010231d01f001c00024140100c05c1f0a000800189024140102307d5400200002414010ae08c1f0a0008000000240405c1f0a072001c000002e024140102307c2670000905004108230a046002000024140102307c2611800800009052360302307c28002000000090500408c1f0a0717000090500c08c1f0a0001b2000024140102307c990a000800009274140302307c2800200029c090500407c280e4008
  | 8, 1, 9 => 0x9050042942307c28002000024140302307c280002180000002414010232a028001c00000090505008c1f0a0217000090500407c281c8000fe000000090502303c1f1bc0070000951814010230a046002000000140302307c28128007000090504208c1f0a06f00200029c090102307c281c8008000090102307c180a07200200002414030234781f0a000800009274140102306028002000024140102307c3c000358000090500408f210a04600200002414a440408c1f0a0008
  | 8, 1, 10 => 0x9050500102307c26002000000090500408c490a00070002e0500408c1f0a04a002000024140302307c1d0a0008000090500405c1f0a0000d6000024140102307c288d0008000090500408c1f0a2180020000241408c1f0a06fc0000800009ce8140102307c28002000000090100c08c180a000700000024ac0102307c28001c0000009050040a0460e400700000024142002307c28001c000241401023478180a00080002e7c8090500408c1f0a2000024340102307c28000058
  | 8, 1, 11 => 0x241407c280e46f001c00420090500c08c1f0a0008000000240408c1b07c28001c00024140101f0b4280003f8000090529b0102307c28002000cf0090500408c1f0a0008000090500408c180a00008600000009010af08c1f0a00070000905004894230a0460020000241401023040180a00080002e024140102307c281ca000025460502307c281bc0080018a024140102307c28002000024140102307c28cec008000000500408c180a04a001c00024140101f0a04a0003f8
  | 8, 1, 12 => 0x1080241401023060280020000b8090500408c1f0b428800009050040942306028002000024148942307c281bc0080000905004030230a046002000884090500408c1f0a0008000000240408c2811872001c00024148b00408c28118008000090500408f3e07c2800200002414010230281f0a00080002e024140102307c2812a00002414010230601d0a00080033d024140102307c28002000024140302307c3b0a0008024140102307c180a0000d64001f0090500408c1f0a0008
  | 8, 1, 13 => 0x90500408c1f09800016000024140102307c28a9400800108024140102307c28106000024140100f07c280e4008000140102307c2812800a8e000025a20500408c0f07c008000090500c08c1f0a06f002000024140d00408c0f07c00800009430140102307c26002000024140102307c4f0a0008000000242307c281bc72001c00024148b02307c281bc0080000964c140102307c28002000024140111e07c970a0008000090500408c180ec28002000025b2050e008c1f0a0008
  | 8, 1, 14 => 0x90500408c180a00015600002414012ab08c1f0a000800009050340101f0a039002000024140104207c280003f800009cfc140102307c280020008f0090500408c180a0008000090500408c1f204001560000241401023060281bc008000090102307c281c99e00200002414010230a04600035800009bc0140102307c28002000024140102307c28300008000da024140102303c1f002000024140302307c2800055800009274140102307c3c0020008f0090500c08c1f0a0008
  | 8, 1, 15 => 0x96c8140102303c1f002000000140102307c3c128007000da024140101f0a039002000a2c090500408c1f0a000800009274140101707c28002000024140102307c280000e8000090502307c281bc000d600002414ca02307c281bc008000090500408c1f0a293002000624090500408c1f0a0718000090500408c1f0a20e0020000240408c0f07c281c800800000024140100f07c000fdc0002414010234781f0f000800009053400102307c28002000024145780c08c1f0a0008
  | 8, 2, 0 => 0x24141e82307c28001c00024140102307d230a0008000090500405d1e07c28002000024140102307c1d0f0008000090505e0102307c28002000024340102307c281c8008000090500408c28118f4002000000092740c08c1f0a0007000000b8090500408c0f07dc0002414d040408c1f0a0008000090515e0102306028002000025460500407c280003f8000090500408c0f07c4600200002414ad00c08c1f0a0008000090500408c1f0f0000860000b809050041082307c288
  | 8, 2, 1 => 0x90500407c2811839002000024140102303c1f6f8008000090500408c1f0a000c2a000024140101707c280002180000905004d082307c28002000024140102307c280dc008024140102307c2d0a000016400000090515e08c1d0a0007000096c8140101f0a039002000624090500408c1f0002c8000000500405c1f0a04a001c00024140102307ca80a000800108024140102307c3c002000624090508008c1f0a00080002e025460500408c1f0a2000368090102307c281c8008
  | 8, 2, 2 => 0x9050040301f0a0000fe000000090101f0a0720003f7000090500405c1f0742800200029c140102307c28128008000090502307c28ab46f002000d10090500408c1f0a0008000140102307c180a04a002000024140102307c490a000800189024140102307c2f002000024d10500c08c1f0a0008000090500408c1f0a000426000024140307608c1f0a0008000090100c08c1f060280020000002e024140101f0a039700009053430102307c28002000000140101707c2d0a0007
  | 8, 2, 3 => 0x2e90b8090500408c1f0a2000000da0500408c2d0a0007000090500408c1f0f06f002000024d10500408c180a00080000002414010230401f001c000249d0500408c2811800800108024140101707c28002000025b20102307c281c800800345024140102307c280020007c8090500408c1f098008000090500408c1f0e8280020000b8090500408c1fba0288000090500408c1f0a0d8002000024141400408c0f07c0080002e024140122508c1f0a20090500408c1f06028000219
  | 8, 2, 4 => 0x90500408c1f09872002000001330b8090500408c1f700014010234781f0e8280020000241408c1f07428000218000090500408c1f0f000156000000090500408cb50a0007000090530e0102307c28002000624090500408c1f0a00080002e024140100c08c1f0a2000024140102307c28d1c00800009050d60102307c280020000002e0240408c1f0a07270000905004d182307c280020000b8090522c0102307c288000090102307c2811872002000024140101f6f8280e4008
  | 8, 2, 5 => 0x90500405c1f0a06f00200000014010230a04612800700009c6c140102307c28002000024145780408c1f0f0008000090500408c1f0984a002000053100102307c28128008000090500407c28000350fe0008f009050047342307c00800000024140101f0a0de001c00024140102347828118008000000241408c0f0281f001c00024140134808c1f0a000800009050ae0302307c280020000249d0502307c281bc00800009050042ac2307c000b2000024141400407c280e4008
  | 8, 2, 6 => 0x91400408c1f0a0720020000b8090500408c1f0a035800000024140102303c2d001c000241408d1e07c281bc008000090500405c1f0a00015600002414010e008c1f0a0008000090500408c0f07c0001600002414010230a046000218000090500408c1f0b426002000000090500407c280143f70023c024140101707c280020000240408c1f0a0726ec008000090102307dbe0a0720020000250c0500408c0f07c00800000334090500407c28001c0002414010ab08c1f0bc008
  | 8, 2, 7 => 0x34a024140102307c28002000024140102307c289c000800000024140302307c2f001c00024140101f0a03900005800009051ad0102307c28002000024143582307c281c800800009d24140102307c28002000420090500408c28118008000090515e0101707c280020000250c0500407c280e4008000090502307c281bc0008600002414031cd08c1f0a000800000024140302307c000b1c0002414ab80408c1f0a0008000000502307c281bc4a001c00024140102307428118008
  | 8, 2, 8 => 0x420141082307c28001c00000090500408c1b07c007000140102303c1f0a04a0020000b8090500408c1f0bc00800009344140102307c3c00200002414b600408c1f0a0008001080241408c1f0a06f002000000090500408cec0a0007000cd0b8090500408c1f0a20000274b0500408c1f0a000800009050047342306028002000000090500408c180002c70002e02414012b608c1f0a20000b8090500408c1f0002c8001fe024140102307c280020000241408c1f074281bc008
  | 8, 2, 9 => 0x90500408c2811800156000024340100c08c1f0a0008000000245e0102307c28001c00024145782307c1d0a00080023c02414010230a046002000024140103e08c1f0a000800009050041082307c2600200002414010230a0461bc008000090102307c281c800016000000090500c08c1f0a0007000091a8140102307c28002000024140102307c00084b3800009052d30102307c280020000250c0102307c281c8008000090500408ceb07c28002000000090500408c180bc007
  | 8, 2, 10 => 0x24140d00408c1f07428002400024145780408c28118008000090502307c281bc00156000025460500408c1f098008000da0500408c1f0a04a0020000241408c1f0a06f002ac80023c0241408c1f0a06f002000026dd0500408c1f0a000800146050600102307c28002000000090500408c180a00070002e024140102307c28002000024140102307c28bbc00800009274140101f0a0000fe000050340102307c28128008000090500408c1f0a34c002000000090500408c1f204007
  | 8, 2, 11 => 0x9050048942307c26002000000140101f0a04a0003f700301024140102307c28002000024140102307cb50a000800000024140102507c28001c00024140102307cfb0a0008001f2024140102303c1f002000024140111e07c280003f80018902414010232d428002000000090500407c260e40070002e0249d0500408c1f0a2000368140102307c2d0a000800000024140102307c28105c00000093440c08c1f0a000700009051e00302307c28002000024140102335c1f0a0008
  | 8, 2, 12 => 0xb8140102307c28129c0002414d380408c1f0a0008000000240408c1f09872001c000500408c1f0a046128008000090522c0102307c26002000024140101f074280003f8000090500408c1f0a000a8e00029c140102307c28000358001b20500408c1f0a04a0020000b8090500408d1e07c288000090500408c0f07c72002000024147800408c180a00080031d0b8090500408c1f0a2000024140101f0a0000843f80034d024140102307c28002000024145782307c281bc008
  | 8, 2, 13 => 0x90500408c1f0a000d420000b8090500408c1f074288001c5024140102307c2800200029c090500408c1f0a0358000090500408c1f000054a6000024140101f0a0391c80080000934414010230a0460020000240408c1f0a072001f08000090500408c0f07c2d002000000090500408c1f26400700108024140101f0a0000fe000024140102307f4f0a00080002e024140102307c28086000024140102303c1f12800800009050046c42307c28002000024140100c08c1f098008
  | 8, 2, 14 => 0xa7024140102307c000b2000024140101f0a06f0003f8000095180408c1f0a000016000024140102307c180002c8000141400408c1f0a04a002000024140101f0b4280e400800000024140101707c2f001c00024140102307c26000358000093441408c1f0a06f0020000241449c0408c1f0a0008000090500407c280e44a0020000b908024140102307c288001f20240408c1f0a072002000024140102348c180a0008000140102307dbe0a04a002000000090500405c1f0002c7
  | 8, 2, 15 => 0x2e8f0090500408c1f0a2000000090500408c100600070002e024140102307c281be0000240408c1f0a072128008000090500408c1f77828002000024140102307c288c8008000a7024140102307c2f002000624090500c08c1f0a0008000090500408c1f0602f002000024140101f0a0000fc558000090500408ceb07c1d002000000093582307c281c8007000090500408cec07c28002000024140135108c1f0a00080023c024140101f0a0000fe000026f50500408c1f0a0008
  | 8, 3, 0 => 0x10c0500408c1f0a04a002000024040302307c28000058000090500408c1f0a000c1200029c090500408c1f0a0008000090500408c1f06028002000000090500408c0a07c007001d80240408c1f0a072002000000090502307c1d0bc00700189024140102306028002000024145780407c280003f80002e024140102307c28156000000000240408c1b07c006024140100c08c1f0b428002400024140104208c0f07c008000090102307c2d0a072002000050042502307c28128008
  | 8, 3, 1 => 0x905004d4c2307c28002000024147800405c1f0a000800009050041081f0a039002000025460500408c0f07c008000cd0b8090500407c28002000024140102303ce907c0080002e024145780408c1f0a2000024145780408c1f37c0080000905004734230a046002000000090500408c460002c7000090500408c1f0a1ec0020000500408c1f0a04a00005800000024140d82307c28001c00024140135208c1f0a000800009c20140102307c280020000241408d1e07c4f0a0008
  | 8, 3, 2 => 0x140d00408c1f0a0000d6000adc2e024140102307c28800009050048942303c1f002000000140102307c3a0a000700009050600102307c2800200002414010230b41d0a000800009051cd08c1f0a06f002000000090502307c6f0002c7000090500408c1f0a1120020090500408c1f0b42800035900000024140100f07c39001c090500408c1f07428000059000d11a8140102307c2800200002414030ab08c1f0a000800000024140102322028001c00000090500408c2f118007
  | 8, 3, 3 => 0x9050040302303c1f002000024140102307c28c58008000000240408c0f07c72001c00024148b00408c0f07c008001e30500408c1f0a04a002000000090500408c28118007000090104208c1f0a072002000024140108708c1f0a000800014140040902307c28002000027110500408c1f0a000800009518140101f0a03900200002414010ab08c180a0008001f8024140102303c1f0020000249d0500408c1f09800800009053100102307c28002000000090502307c2f1bc007
  | 8, 3, 4 => 0x9050048942307d2e0020000240408c0f06c1f0a0008000090500408c1f09800086000000090500c08c180a00070002e024140302307c28002000624090500408c1f0f00080000964c1408c1f0a06f002000025460102307c281c8008000000500408c1f0984a001c00024147980408c1f0a000800009d50140102307c28002000024140102307cfb1bc008000000241408c1f0a06f001c000b809344140102307c288000090500408d1e07c26002000000090500408c1f0000e7
  | 8, 3, 5 => 0xda024140102307c000b2000024140d00408c1f0bc0080002e024140102306028002000024048942307c281c8008000090500408c0f07c000d60000271c0500408c1f0a0008000090502307c281bcc0002000024140102307c1d098008000090500408c1f0a063002000024140102307c28678008000090500408c2d0a000156000024140d00408c1f0002c800009050040301f0a0390020000241401023d541f0a0008000000240407c280e472001c00024147800408c28118008
  | 8, 3, 6 => 0x90500407c280e4000d6000024140102307c28c2c008001a5024140102307c280020000500408c1f0a07212800800000024140101f0003f0b1c00024040302307c281c8008000090500408c1007c180020000262c0102307c281c8008000da024140102307c2f002000024140102307c2800356800189024140101707c28002000420090500408c1f09800800009344142942307c280020007c8140102307c2812800800009051e008c1f0a06f0020000259a0500408c1f0a0008
  | 8, 3, 7 => 0x1080241401023348280020000006a0500408c1f0a0007000000b8090500408c1f0b1c00368090500408c1f0a0008000090500408c1f118000b2000024140102307c261bc008000090500408c2811800c2a000d5c090500408c1f0a000800000024140101f0bc000fdc000500408c1f0a04ac3c00800009688140102307c2800200002414010ab08c1f0f000800009050340102307c28002000025b20500408ca80a000800000024140102506028001c00025460500408c1f0a0058
  | 8, 3, 8 => 0x133024140102307c2800200002414d640408c1f0a00080000951814010232dc280020000241491c0408c1f0a000800000024140302307c3c001c00024140102307c28003588000090102307c281c8000d60000002e024140102307c2f7000090500408c1f22028002000024140102307c2f118008000094d8140102307c280020000240408c1f0a2421c8008000090500408c1f098001560000500408c1f0b42812800800000050040f82307c28001c000b809050047342307c288
  | 8, 3, 9 => 0x14010233241f0a04a002000024140102307c2855c00800009050042501f0a04a0020000500408c1f0a2a41280080000002414010230603c001c000241449c0408c180a000800009050500102307c000b20000b8090500408c1f0f000800009274140102303c1f0020000002e024140102307c287000090500408e4d03c1f002000024140102307c28118008000090500408c1f0a11f002000624090500408c28118008000090500408c1fd6828002000024145780408c1f098008
  | 8, 3, 10 => 0x15b024140102307c28002000024140102307c286ec008000140104208c1f0a04a002000420090500439c1f0a0008000090500407c28000350ca000024140102303d1e07c008000090500408c1f0a035016000024147000408c1f0a0008000099d8140102307c28002000024147800407c280003f800000024140301707c28001c00024140100c08c1f19800800009140042bc2307c28002000024141400408c1f0bc008001890241408c1f0a06f002000024d1050042ac1f0a0008
  | 8, 3, 11 => 0xa70245e0102307c2800200000009050a508c1f0a0007000090500408c0f07c00086000024140102307c280006280000905004d702307c28002000025460508708c1f0a00080002e024147800408c1f0a2000000090500408ceb07c00700000024140101706028001c00000140102303c1f1280070002e024140101707c28002000025c40500408c1f0a0008000a7024140302307c28002000024140102307f5b0a000800009274140101f0a039002000024140302307c180a0008
  | 8, 3, 12 => 0x9430140102307c2f002000024140111e07c280e4008001460500408c1f0a04a00200029c090500408c180a00080035d024140102307c28002000000090500408c282a4007000090500408c0f07c1d002000024140102307c000142c800000000090302306028001800000a70500408c1f0a035700009430140102307c000b200002414010ab08c28118008000140102307c2812a73002000024d10500408c1f09800800009050500102307c28002000024d10500408c5a0a0008
  | 8, 3, 13 => 0xda024140105c07c28002000000090500c08c2811800700009050040941f06028002000050048942307c28128008000000241408c0a07c28001c000241408c1f0a06f9c0008000dc024140102307c28002000024140109408c1f0a0008000090500407c280e400086000420090500408c0f07c00800009050ab08c1f0a06f002000024140102307c2f00005800000024140102311990001c00000140101f0a0391280070000905050010c207c280020000249d0102307c281c8008
  | 8, 3, 14 => 0x90500408c1f0a000d86000000095180408c1f0a0057000140100c08c1f0a04a002000420090500407c280e400800009053600102307c280020000000408c1f0a072128007000148b00408c1f0a04a002000024140102307c2800005800000024140102307cfc001c00024140102307c28d7c00800000024140102307cfb001c000250c0500408c1f0a0008000090526b0102303c1f002000024140102307c280035e800009010234781f0a072002000024140101f074280e4008
  | 8, 3, 15 => 0x241408c180a06f001c00024140102307c280017380002e0241408c1f0a06f002000024140122f08c1f0a0008000000241408c1f0a0c0001c000240408c1f074281c8008000090500408c0f07c00156000024140108008c1f0a000800189024140101f0a0000fe000000090500408cbd0a00070023c024140102303c1f002000024141400408c1f0a0218000090500408c0f07c6f0020000b8090500408c28118008000090102307c281c800086000000090502307c4f0a0007
  | 8, 4, 0 => 0x90500c08c0f07c28002000025e30500408c1f0a0008000140102307c28128000d6000024140102307c9b0a00080023c024140101f0a0390020000255e1940408c1f0a000800009788140102307c28002000024145780408c0f07c008000090500407c280e46f002000024140102307c280002b8000090500408c0f06c1f0020000b989024140102307c288000a7024140109a07c28002000420090102307c281c8008000090500c08c1f0a063002000000090500405c1f0f0007
  | 8, 4, 1 => 0x24140102307c1d0a0000d6400000cd0b8090500407c287001f2024140102307c000b2000024141940408c1f0a0008003010241408c1f0a06f00200002414d880408c1f0a0008000090502307cfb0a06f00200002414010235b41f0b4008000140102307c2d0a0000d6000050042ac3e08c1f0a0008024140102307c280003508640029c090500408c1f0f00080018902414010a007c2800200002414011e708c1f0a0008000090500407c280e400156000024140102307c180f0008
  | 8, 4, 2 => 0xa7024140101707c28002000024140101707c180a000800009430141e82307c280020000240408c1f0a072000558001c502414010230a046002000024140102307c720002c8001f2024140102307c2f0020000500408c1fcb0281280080023c0240408c1f0a072002000024140d00c08c1f0a0008000090515e0101f0a039002000024140102307c281cc008000090102307c281bc72002000000090500408c5a0a0007000090500408c0f06028002000000141800408c1f0a0007
  | 8, 4, 3 => 0x9050500102307d8100200002414d8c0408c1f0a0008000095780408c1f0a072002000024d10500408c1f24c008000090500408d1e0a000156000000090500408c3c118007000090500408c1f0a0a9002000024d10500408c0f07c008000090500408c1f128000b2000000090302307c180a000700009050340102306028002000024140102307c2f1c80080002e02414010ab08c1f0a200002414011ae08c0f07c008000da024140302307c28002000024140102307c28001f08
  | 8, 4, 4 => 0x90500408c1f0a07200200029c090500408c880a0008000000241408c1f0f06f001c00025b20500c08c1f0a0008000090500408c1f0b42f002000050041082307c280003580000905004d44230a046002000d90090500408c1f0a0008000090500408c1f119900020000240408d1e07d070a000800000024140102334828001c00024140102307c2f128008000da02414010230602800200029c090503608c1f0a000800000024140301f0a0000fdc00024140102307c2d0002c8
  | 8, 4, 5 => 0x189024340102307c28002000024140102307c281280080009d0500408c1f0a04a002000000090500405c28118007000090500408c1f0a30f0020000249d0100c08c1f0a00080000002414010180a0000fdc000002e024140302307c287000090500408c1d0a000156000024140302307c2811800800009d94140102307c280020000b8090500407c280003f800000024143582307c28001c00000090500408c28174007024140102307c280003515640002414010230a0468c8008
  | 8, 4, 6 => 0x366024140102307c2800200000009050e008c1f0a000700014010234781f0a04a002000024d10102307c281c8008000090500c08c1f6f828002000760090500408c1f0a0008000000241405c1f0a06f001c00024140102307cbd0a0008000a702414010230a046002000024145780408c1d0a0008000000b8090500408c180a1c00024140102306028118008000090500408c1f0b428002000024140107a08c1f0a0008000096c8140102306028002000000090500408c1f448007
  | 8, 4, 7 => 0x9050041082307c2f0020000241401023061be0a0008000090500408c1f0a00048a00002414010239c41f0a000800009050047342303c1f0020000500408c1f0a04a00021800009050500302307c2800200029c090502307c281bc008000090500408c1fd9c28002000000090500408c1f468007000090502307c180a06f002000024140104208c1f0002c8
  | 9, 0, 0 => 0x24140102307c281bc008420090500408c1f0a0008024140102307c1d0a0008024140102307c28000218000140102307c2812800702414010234781f0a00080249d0500408c1f0a0008024140102307c28000358024140100c08c1f0a0008000090102307c281c8007024148b00408c1f0a0008024140122508c1f0a0008000090500407c280e4007025460500408c1f0a0008000090500408c0f07c007024140104208c1f0a0008
  | 9, 0, 1 => 0x90500405c1f0a0007000090500408c1f0f0007000090500408c180a00070b8090500408c1f0a0008000090500c08c1f0a000702414010ab08c1f0a0008624090500408c1f0a0008024147800408c1f0a0008000090500408c1f0a0007000090500408c1f0bc00702414011cd08c1f0a0008000090500408c1f0002c7024d10500408c1f0a0008024145780408c1f0a0008024140102307c280005588f0090500408c1f0a0008
  | 9, 0, 2 => 0x90500408c1f098007024140102307c280000580250c0500408c1f0a0008024141400408c1f0a0008024140102307dbe0a00080002e024140102307c287024140102307c28118008025b20500408c1f0a0008000090500407c280003f7368090500408c1f0a0008024140d00408c1f0a0008024140102303c1f0a0008000090502307c281bc007000090500408c2811800729c090500408c1f0a0008024140102307c180a0008
  | 9, 0, 3 => 0x24140102307c2d0a0008024140102307c28128008024140102307c281c80087c8090500408c1f0a0008
  | 10, 0, 0 => 0x90500408c1f0a0007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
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
  | 0, 0 => 0x73ffbf8f000000000001980000066a19800ca0ffffc001ffff0000000000000707f03e001ff87f003fc3ff1c00003f7c000000000000000000000000019800000ffc0000000000000079e000007ffffffffffff8000000000
  | 0, 1 => 0x1cfdf03f7ff7ecdf7fdf7fe39fbe07effefc00000000000000000000003c7fff9e00700003e0000007f000003ff1ccd903f7f35a000000000001f8000007ee19800fb0fffffffe00000003ffffffe00000000000000000000003de
  | 0, 2 => 0xf1f87e7800000000000000003cf000000033000000cd400000001ef7f8003fffe0007fffc003ff00fc000003f7000007987bc399b207efe6b403cf000f7800001cffefe3c079e001ef0e66c81fbf9ad66fbf2abff
  | 0, 3 => 0xf1e03c7bc6c01e7f9e7bc00000078f00019bcf000ffc03c000000f1800001e61ef0000039ffdfc780000000001c00003f7c000cdf78007fe39fbe07effefc03cff3cf7803c000000f1833001e61ff8000001e3c00000f3c003de
  | 0, 4 => 0xfffffffffffff0e000187fe38000066c80019b2c000ce400001cffefe3fc7fff9fff7ffffc00000007f003fc0000000073f83f8ff1f87e7fc000000078f000003cf000f7b83f81f000ffc000000000000000000000007effff3c00
  | 0, 5 => 0xcc000003350cc006506720000000000001fffffffffc03c7800000000079fe78000e66c819b39ad0000000000ff0007fffff8f0000000001fffff000000019800fb000003f000000fdc00000000000e66c819b39ad66cb32ab39
  | 0, 6 => 0xff0e1fffffffffe18061fffc1fc0f8007fe1fc00ff0003ffffe000000000000000007f800000000007fffc000000000000000000fdf87e7e720000000000000000000000000001cffefe3ff7fff9fff8e000019b200066cb322b39
  | 0, 7 => 0x73f83f8f000000000001e3c00000001e3fffff000000000f1e0000079e001ef719937e64c6529934cd54c6000000000000000000007bdfffff0000000003cff3c003ffffe301f01c0381e0600f8000001e3c00078ffff3fde
  | 0, 8 => 0x1c00003f7c00001e78007bdfe1c3f8708727fc300c308473c780fdff1b0000000000700003e0000007f0000000000fc000003f70cc007d8001c1fc000000001fc00ff0003ffffff000ffc0000000000007ef01e3dfbe0000000000
  | 0, 9 => 0xe0fe07c003ff000007987bc38000066c8001fbff000ce4700000cd90003f7fff9f9c807e00000000066003ec000fffff80003f70000000000000000fffffffe0000000ffc03c000f1ef180079fe61ef7f81fffffe04799ffc13c00
  | 0, 10 => 0xfffff83f7c000000000000039830066ce0919b2cc28ce403c780f1ef1b00000000007f8003fffe00000000000000000003c7800001e780000038000066c80019b2c000000733640cd9cd6bf7fffdf9cfffffffffffffff003fc3ff
  | 0, 11 => 0xfde03c7bf7c01e7f9e7bdfe000ffff8001ffff000003ffffff0e1fffff861ffe108000001e01e0678fc3f3fc0e00007c000000fe007e07fe00000078f781803cff0cf7b8fffff020fffcc821ffe000e0000000000066fbc00000
  | 0, 12 => 0xf0000003c6000007987bc00000000000019800000ce780001ff1e0003ff9e001ff8e00039ffffc780000000001ffff83ffffff01fffff80001e3ce7ff7fde0000000000030000000c1033001841fffffffc00000007fffc00000
  | 0, 13 => 0x1f01f83ffc00f01ff807801ffffffffffffe67fffff003ffffe00000003f80000000700003e0000000000000000ff0ffffffc39f33ff867801fe00000000001fffffcf000700000fdf000337de000007ffffc000000066fbc00000
  | 0, 14 => 0xe00007fc7800001e78007bdc000000000001fc00000003ffffff00000000000000000e78f01fbfe3666fbfcf3ffff0ffffffc39fffff86784201fff00007ffe0000fff003fffffffff00000000000000000039fc1fc7fefc3f3fff
  | 0, 15 => 0x1cfdf73ffffff000000000001fbc000066a19bcffbcce473c780cd9000337dfe799c800003fffffffffffffffff1ccd90336735acd96000673c1e00f80078c1fc00f30ffc7000000000003f7fff9e007fffffe1c3fff990c3ffc00
  | 1, 0 => 0xe0fe07c003ff0fe000007fe00000e7f07f1fe3f0000f807000000c100033040000108ff80c01c3e31800c3ccfde0000000003f00cc007c07fe01ffffffffffe0000030ffc73f7c0fdffdfb36599559cf07f03e0000007f003fc3ff
  | 1, 1 => 0x1cc18033670480186614631ffffff8000001ffffffffffffffe300101c0380006000ff8003e0000007f000003ff0000073f83f8fc1f07c77c1fe000f8000001ffff00000003f000000fdc3f801fe1ff8078f01e3de3600f3fcf000
  | 1, 2 => 0x73f83f8f01e0786781fe07fffff811fffff0cf087fc083ffff0207fffe083ff800003ffffffff8fc3f3fff1c0000336730acd9664567200000fffffffe0000fffffffc3860f1ef1b3f860187ef7f810fe1c2041990c010c00
  | 1, 3 => 0x3c7800000000007bdf8000ffef8001ffef000ffffff81ffffffc3fffffe1ff807ffc00000387fffffffff00f1e0306304801e7f9e63000000e7f07f1fe3f0fcf00073ffe0cd9ffff3659fff9c8e66c8000000066cb32ab39
  | 1, 4 => 0xffffffffffffffffffff80038000066c8001ffffffffff80001f000fe03f801f81ff8e00001fbe0007fffc003ffe0fe003ffc00ffe007f8001c7ffff8107ffffc10fffffc00001cfe0fe3f0641915900000039fc000078fc3f3fe0
  | 1, 5 => 0xff0007fffc000fe000007ffffffffffffffffc00000fffffffff0e10fcff8601e610ff8003e0000007fffc003ff00f1e73ffbfeff1fffffffc00000078f000003cff3cf7bfc001f0e10003f860000108060c01e3d82400f3f0a3de
  | 1, 6 => 0xf1e03c7bc6c01e78007bc01fff00007fff9800fffffc03c780f1e0000079fe79ef0000039fc1fc7f8ffff3fe000cc000003350000000000001fc000007fe19800ff0fffffffe0fdffdf8000000000000003800000078fc3f3fe0
  | 1, 7 => 0xfff1e7ffffc6c00000000000000000000001e3f000000003c780f1ef1b00001e61ef007e00000000066003ec3ff000000330330af1f87e7e40399b2066ce6b59b2ccaa003ffffe0fdf0003fffffffff807e000001fb866003283ff
  | 1, 8 => 0xc1803063048cd8661467200000e0707f1fe030fcf080000000c18000336180019c807ef01e3dfbe66f3fef3ffff00003f7c000ffff8007fe00000e7f07f1fe000fc0f807007c0fdf003807de01c000f80001ffe00000ffc00000
  | 1, 9 => 0x1f00003ffc000cdff8007fe01fbe00007efd9800fbeffc00001cfe0fe3ffffffffff80600000018206600308339fff1e7c387c6cfe1879e043fe1fff870873ffc300cf08403c79fffffffc079fe79ff8e00001fbff8766fbfe3bff
  | 1, 10 => 0xe0ffe7fc7bffc01e7f9e7bdc1ffff8007ffffc00fffffc733640000cd400000000000f87fc1ffe1cf80ffc33c00ff0007fffc00000007ff80001e3c000078c003cff3cf7bfc001fffffe3ffffff9fff807e000001fb866003ec339
  | 1, 11 => 0xcd803063358cd86654673fffff000000001c0f03000000001cfe0fe3c0780001e07ffffc1e3c0007fffffffde1f00003ffc000cdff800673fffff078f78d9ffffffff787fffe00e1fffc0061ffe00007ffffffffff80003fffff
  | 1, 12 => 0x70003f80f1f87e7fc00000007800001e3f0fcff0003c780f00f030079fe79e00e000019b200066fbc003391c00003364000cd966556720198000007ea19800fa0fffffffe0000000337dff7c00706603e0019a87f003283ff
  | 1, 13 => 0x73f83f8ff1f87e7ffc399b2066ce6b59800000ce4700640cd9002b36580159c807ffc1e3dfff80f3ffffde1cfd903367f7acd967dd7fe39fb207effef59beffbaffc73f7c0000000337dff7c00707803e0000007f003cc3ff
  | 1, 14 => 0xfc000003350cc007d87fe000000000000003cf000f78700000000000336580019cff870c00000007f0c030c001f01f83ffc00ffe007f87fe3800007ef80019bef000ce7fff01fffffdc3fffff61fff00003e0000007f003fc3ff
  | 1, 15 => 0xff0007fffc000cdf78007fe00000e7ff7f1fe3f0fcff83fc001ffff0003f80000000701903e00065019000d40c61fcdf83fff35fcdffe57e7201f8000007ee19800000ffc700000cd90003fffe001fff07803e001e3000003cc3de
  | 2, 0 => 0xff0007fffc00001e78007bc01fff00007fff9800fffce400001cfe0fe3fc000001f00e7ef800000007efffffc00e0f007c003c60fe000007fe00000fffffffffffffff00003c780000f180079fe78000066001e3d9a866f3f283ff
  | 2, 1 => 0xfdf00003f7e00007df001fffff180f80e0000000000000001cffe0003c7fe001ff7ff8f3ffffe367ffffcf3ffe3020fc080081fffffffffe00000e7f07f1f8000f80f83fff81ffffffc00000000007fffffe001ff87fffffffff
  | 2, 2 => 0xe00007c000000fe000007fe0000007e07e1de3f0fcff83fccffffff32bccffe6be000e000019b200066fbc003ff1cfc003f7ff70cdf7fd87ffc6041f81001026410041003ffffe00000000079e000000e00001fbe00066cb0003ff
  | 2, 3 => 0xf1e03c7bc6c0186614631ffffffffffffe03cff3cf78033000c18cd4336199419c8078c01831e3400c33ce3de00fc070003ff0fc007f87ffc6000f993000064d300031803fffffff00000001fffff8ffffc1ffffffe6ffffff39
  | 2, 4 => 0xe0fe07fc7bff0ffe7ff87ffc0000f8000001ffcf000ffc00001fffffffc07fe01fff80070c1e3c1c980f3c30fdefffffffffffff01e78007bc00000078f0000000000000003c000f1ef1b0079fe79ef0e66c801839ad660832a821
  | 2, 5 => 0xe0fe07c003ff000000007bc399b2066ce6b58320c8ac80733640fdfcd6b36599559c8000039fc000000000000001c00073ffc000fdff8007ffc664df810194a6410355000700000cd900000000000000e66c819b39ad00c3000318
  | 2, 6 => 0x1ccd9033640000000000001fffc000000001ffffff00038c387f0200e4cc820186007ffffc000000000003cc0001ccd90336735afffffffffffe000ffff800003cf00000000001c000fe000000000000e66c819b39ad66cb32abff
  | 2, 7 => 0x1cf1e03f7fc6ccd9600067239800066ce0819b2cc20ce783f8000000003f801fe1fffffffffffffffe6fbc003fffffe000000000fffffff80039e3c07eff8d803cff3cf78700000cd9cc280000000007f80000001fffffffc00000
  | 2, 8 => 0x1f01f83ffc00f01ff807ffffffffffffffffffff000ffc7c07e0fff003f37fe01f9c80660000019a866003280001c00003f7c000cd96000673c664df993194a0000000003fc00000000003fffe001ff8e66c819b39ad00c330a318
  | 2, 9 => 0xfffff80003f70ffffffffffc7fc1f8107fe3fc10ff1ffc000000cc0cc2b36419159c8e66c800019a866cb32ab391c00003364000cd960007fe3800007ef80019800000ffc000000fff003fffffffffff07f03e001ff866003ec3ff
  | 2, 10 => 0x1f01fffffffff01ff807fffc0000f8000000640000031b83f81f000ffc3f800000000e66c819b200066cb32ab39fcfe07ff7fff0fff7ff87fe01e3c078f78d99bcff3cffc000000000fc03c7e1f9ff00000001e3de3600f3c003de
  | 2, 11 => 0x1cfdf03f7ff7ecdf7fdf001c1ffcff8f7ff9ffcfffcffc733640cd9cd6b37df9559c8e000019b200000c300031800fff80003fffffffffffffc1fc0f8007fe00000f3000003c000f1e0000079fe61ef0078f01e3de367f0c030c21
  | 2, 12 => 0xff0e1fc38439301e7f9e7bc01fbc078f7ef99800ca0ce783f01f000fdc3f801f61ff807ffc0001fff80003fffff1ccc003367350cd966506720000000007ffffffffffffc700000fdf000007de00000707f03e001ff800ffc03c00
  | 2, 13 => 0xf0000003c6001e7f987bc01e3c000078c00000f30f7873f7c0cd9cd6b37dff7d9c8e000019b2000660000033900f1e7c38439301e7f9e042399b207effebd9beffaefff80001ff1e0003f800001fff1ffffe041fffff0c3ffc21
  | 2, 14 => 0xf0003c7bc6001e78007bdc1fc0f8000001fc00ff0003fffffffffffff3001f61ff8e780019b3e3066cb3cc3fffffff83c7bc6c0000000001c1fc000007ee1fc00ff0fff803f9ff1e0e73ff9e198108fff001fffff800ffffc000
  | 2, 15 => 0xfffff8000000000000007fffe000ffff800067ff0000000000000000003c001f80000000038001fc07e003f03ff1c00073ffff8ffdfffe7ffffe000ffff80019800000ffc700000000000337de001ff8000039fc1fc7e0f80003e0
  | 3, 0 => 0xff0007fffc000fffffe7ffe3e03ff8007fe003ff00ffff8007ff000003ff80001ffff07f03e001ff866000003ff00cc00330335acd9065567239830066ce0919b2c000ce4733640cd9cd6b30019419cf00003e00000000000003de
  | 3, 1 => 0x1cc1803364000cd966146723983007efe0919befc28ffc03c000f1ef1800001e61ef0000001f8000078fc3f3fe000fff80003fffffff8007fe3e03f07ff801ffffffffffffffffffff0003ffffffffff07ff3fe3dffe0000000000
  | 3, 2 => 0xe03207c000ca0000000000001e3c078f609003cff3cf7803c780f1ef1b0079fe61ef00660000000006600328339ff01fffffc00fffff807ffe00000e7f07f1ffff0fffffffff81fffffffc0000000000e060801821896608020821
  | 3, 3 => 0xfffff80000000fffffff80001fc000007fe00000ff000073f7c0cd9cd6bf7fffff9cff870fe1c21c9ffffc33c211cfdf03367f7ecd967df673ffe00fffff8c1fffff30ffc03c780f1ef1b0079e000007ffffc603e0380603008019
  | 3, 4 => 0xff0e1fc384000fe18061843c0040f80001006400040003fc001ffff0003fffffffff807ff01e3dffe00f3fff3de00cc000003350fffffffffffffbefffffefdfffffbeffc73f7c0fdffdfb37df955ff8e7ef819b39ad0000000000
  | 3, 5 => 0xfffffffffffff01e7f9e00039fbee7fffffffbffffffffffffff000ffc3f801fe1fff01903e64065299340d54c6e0fe07c000000fe000007fe01e3c078f78d803cff3cffc73ffe0cd9fffc0001ffe000078f01e3de3600000003de
  | 3, 6 => 0xff0e1ffffffff0e000007fffe1c3f8708727fc300c3ffc73f640cd9fde80000000007ffffffffffff8000000000000007fffffff00000007ffff9b2ffffe6b5ffffcaafff83f800000f183f801fe1ef0e7ef819b3fbd66fbfefbff
  | 3, 7 => 0xe0ffffc003ffffe007f87fffffffffffffff9b2ccaace47337c0fdfcd7b37df95d9c8078f01e3de3600f3f0a3de00f1e00003c6c000079e0003e03f07ff801e03fffff003ffffe301f01c0381e060000e7fc819b3ffd66cb3feb39
  | 3, 8 => 0xfffffffffff8f00000000000003c078f001803cf00cf7bffffff0e10e4fffffffe10ff870ffffe1c9ffffc30fff00fe000003ff0cc007f8673fffffffffffffffff00000383ffff000ffc3f801fe1ffff80039fc00007fffc003e0
  | 3, 9 => 0x1fcdf83fff35f01ff80780000000000066019800c80ce473365cff9ff7ff7f9fdffcff870fe1c21c9ff0c3ffc21ff0007fffc00fffff8007fe3f9bf07ffe6bf9b2ccaace473f7c0fdffdfb3001f61ff8ffffc1ffe03f80ffc0fc00
  | 3, 10 => 0x1ccd90336735acc10041042399b2066ce6b5fffffffce400001fffffffc0000001ef0e7ffc1fbffffe6fbffffffe0fe07c003ff0fe007987fe00000e7f07f1ffffffcffffffffe00000003fffffe000007ffc1ffffff80003ffc00
  | 3, 11 => 0xff0007fffc000fff80007ffffffffffffffe0000f30f7bfc001f0e10e0ff8601861080660000019a866cb32ab3900fff80003ff000007ff801c660cf993184864d331431800001cffeffbc0000001ff7ffffc0001ffffffffffc00
  | 3, 12 => 0xff0007fffff8ff1f87e7fc1fffc3f870ffe7fc30ff3ffc03c780f1ef1b00781e79ef0f80fc1ffffff80ffc03c00ff0007fffffffffff8007fffe000e7f07f1ffffffcff83ffffe301f01c0381e0000ffe7fcbf9b3ffd7fcb3febff
  | 3, 13 => 0x1fcd903fff35acdffe5567201e3c078f78d803cff3cf0003c780f1ef1b00001e6000000000000000000ffc03c001cfdf03f7ff7ecdf7fdf67239fbe07effefd9b2cfbafff83ff9f000fff3f801ff9ff80000000000007ffffffc00
  | 3, 14 => 0xe3026fcc980853269822801c664df993194a64003503187f37e0cd9cd6b37ff95f9cf18003e64c0000000000000e3326fc000ca032699aa98dfffffe7f07f1fffffffff8000000000000000781e1800007ffc0001fff8000000000
  | 3, 15 => 0xfff1e00000000fffffff801fffff000078c1ffffffff787c0000fff003c07fe01e00706603e001fe87f003f83ff00f1e03c7bc6c01e7ffffbc399b2066ce6b40000caa00383cf9ff1ef3b0cf9fef9ef7ffffc1fbffbf7fffffffff
  | 4, 0 => 0x7fffffff00000007fe39fbe07ef80019beffbeffffc387ffff0e7ff86018610f07f03e001fffff003fc3ff0000000000000fffffffffe39fbe07effefdffffffffffff36400000003fffffde007ffffc603e0000703c0c01f
  | 4, 1 => 0x1cfd903367f7acd9665567200000ffff80000000000ffc73f7c0fdffdfb07c1f1df00078f01e3de0600f3fcf3de1ccd90336735acdffe57e73c0000f8007fe1fc00000ffc73ffe0cd9fffc0000000007f8003f9b20007fffc003ff
  | 4, 2 => 0xf1e03fffc6f01e7f9e7bdffffffe6cfff400000000007f37e0fffcd7c0000000007f8003fffe0007fffc00339ff0007ff80000ffff8007fe3f9bf07ffe6bffffffffffc03ffe0f1ef1f0079fe79ef0ffefc1ffffbfe6fffeffff
  | 4, 3 => 0xff0007fffc000ffff8007c1c1fc0f8007f01fc00ff0ffc0038600000e4c000018600007ffc1e3dfff80f3fcf3de1ccd90336735aff967fd7ffc1ffcf8007fe1ffcfffcffffc001ffff0003c7fe001ff007ffc000000000003ffc00
  | 4, 4 => 0x1ccd90336735acdf7fdf7fe39fb2066ce6b59b2cfbace7fffffffffffffc7e1f9ff0007ffc0001fffff0c3ffc2100f1e03c7bc6c01e7f9e63001fff078f78d803cfffff7bfc387f0e10e4ffffffffff8078f01e3de3600c33ce3de
  | 4, 5 => 0xf0070003fe0f0007f87fc39fbe07effefd9bef000ffffc001ffff0003fffe001ef707f03ffc1ffffffc3ffffffffffffffc000fffffff80039fff066ce6f59b2ccbace780001fffe0003fffe001ffff8703e1c21c87f0c030021
  | 4, 6 => 0xff0e1fc387ffffe18061843c1e3cff8f78d9ffcff3cffc73f7c0000fdc337dff7dff80000000000007f0c030c211ccd900304312cd96655043c01c0f8000721fc000c008400001cffeffbfc7e1f9fff0e66c819b39ad7ffff2abff
  | 4, 7 => 0x73f83f8fffffffffc001e3c078f78c003cff3cf7b8cc9bf32632940186628637ffffc19b39ad7fffffff39fffff80000000ffe7ffe001fffff18008021fffffff00403f000000fdc330019419c80660000019a87f003fc3ff
  | 4, 8 => 0xffff8007fe399b2066ce6b4032c00a003fc001ffff0003fffe001fff07f37e001ffaff003fd7ff00f1e03c7bc6c01fff9ffbdffffffffffffe0000fff00000001ffe1fe7fc7e1f9ff08e7ef81fbf9ad66fbfefbff
  | 4, 9 => 0xfff80003fff00007f8000019b2000066b59800caace7fffffffffffff37dff7dff8e66c819b39ad66cb3fff3900f1f83c7bc6f01e7f9ffbc399b207effefd9b2ccaafff83f81f000ffc3f801941ff800000000000000000003ff
  | 4, 10 => 0x7ffffffff1f87e7fc1ffe3cfffff8d803cff3cf787030400c10c480000000000e66fc19b39afe6cb32bf39e3020fc08008132699aa98dfffff180f80e01c0003007f8c083f02002040000000000f80c81ffe00500ffc02800
  | 4, 11 => 0xe3020fcc98ca5320802098c00000fffffffe0000000003ffffffffffffc0000000007f870fe1c21c9ff0c000021fccd97f36735aff966557fffffff00000001ffffcaa0038cc9bf3260000c9a66aa6300660000019a86600000339
  | 4, 12 => 0xffffffffffffffe007f8001f8000fe6c8001ff2c000ffc03f000000cd433001f619c8e060819b218966cb020b39ff0e1fc384393fe00060043c1fc0f8007fe1e000ff0ff800001cffffe3fc7e1f9ff07f860be1c21897f0c020821
  | 4, 13 => 0xfffe07fffc000ffffff87fe01e3c078f000003cf000f7b83ff9f000ffc3f801fe1ff8078f01e3de3600f3fcf3defcfff7ff7fffefff7fff7fe00000e7f07f1fe3fffffffb83f81f000ffc3f861fe7ff807ffc0000038000000c000
  | 4, 14 => 0xfffff800780600e0781803dfffffffff8001ffff000ffffffffffffcd680000000000000039fc1fc7f80c030c200000003c7bc6c00000007bc01830078f789803cff2cf787fc7e0ffff1bc07ffe7fef0000f01e3c00600f3c03000
  | 4, 15 => 0x1ccc100307352cc1065167200000ffffff1fe3f0fcfffc00001cfe0fe3fffe1f9ff0ff8003fffe0007fffc03fff1fcdf8337f35acd97e5567200000e7f07f1fe3fffcff83fc001ffff0003c7e0001f00e7ef819b39ad66cb32ab39
  | 5, 0 => 0x73f83ffff1f87e7fc1fe000ffff8001ffff000ffffc001ffff0003fffe187fffff8f3ffffe367fffc003ffe0ffffc003ff0fe007fffffc1e00f8007fc1fc00ff0ffffc001ffff0003fe58001fffffffc60000380703c0c01f
  | 5, 1 => 0xe3020fc080081fe1806184239fff066cffff9b2ccaace7fc387f0000e43f86018610ffffffffc1fff8000000000ffffffc003ff0fffffff801fe7cff8709f6ffc303d708400001cfe0fe3fcfe7fbff30e7ef81fb3faf66fbfefbf9
  | 5, 2 => 0xfffff8c07c070000781803dfffff00000001fffffcf00003c600f1ef1a0079fe71ef007e001f81fbf66f83efbff1f001803840030018001801c1fc0f8007fe1fc00ff0f7bfc0000f1e0003fffe001ef000003fffffff80000003ff
  | 5, 3 => 0xf1e03c7800001e7f9e00001e3c078078d803cff3cf7b83ff800000003ffffffe00000003ffc1ffff8fc3f3ffffffe07ffffff0fe007f87fffffff000c80a01c0f030067fc007ffff000ffffe007ff800003fffffffffffffffff
  | 5, 4 => 0xcc000003350000061063001e3c0000000003cff3cf780007e0000003c000001e007ffffffffffff80000003ff000007fffffff00000000000000007f0001fe3f0fcf00073ffe0cd9cd6b3659fff9cf00703e0001c87f000303ff
  | 5, 5 => 0xf1e03063c6801e7f9e7bdc1ffcff8f7ff9fc00ff0fffffffffffffffc07fe01e000f80fc1ffe007800000000000ffff3f83ffff1f87fffc1c064cf983194864c335431b8cc9bf3263294c1a068a600079f41e3de7680f3fdf7de
  | 5, 6 => 0xe0fe07c003ff0fffffffffe0000000000001fc00ff0fff83f81f000ffc3f801ffffff00003ffc1fc7fffc3f3ffffffff80000000fffffff80039fbe07effefd9becfaefe783f81f000ffc3f801f81fff18003e0400001904000000
  | 5, 7 => 0x7ffffffffe18061ffe01e3c078f78d803cff0cf7b83f81f000ffc3f801fe1ffff8003fffe00000000003defffff80000000ff967fd00039fbe066ce6b403cff3c00000001cfe0fe3c0000001f07ffffc00000007ffffcf000
  | 5, 8 => 0xc000000310cc0004004238000066ce6b59b2c000ce403ff80000fff00001ff8007ffffc00000007ffc3ffc001ccd903367fffcd96655673fffff00000001e3fffff00383f87f000ffcff801fe7ff8e66c819b39ad7fcf33af39
  | 5, 9 => 0xff0007fffc000ffe78007ffc1fc0f80066a1fc00ff0ffffffffff1efff00000000000000039fc1fc7f8fc3f3ffffffff80000070fffffff801c664df993194a64d3355003ffffffffffffc0000060000e7ec81fb3fbf66fb3efbff
  | 5, 10 => 0xffffffffffff000000000003e03f07ff801e03ff00000073ffe0cd9fffffffffffff8078f01e3dfff80f3fcf3deff00003364000ffff800673fe000ff8f0001ffff000ffc7f3660cf9cd6f36799579c8e7ec819b3fbd00003cc3de
  | 5, 11 => 0x1f01f83ffc00001ff807801c1fc0f8007fe1fc00ff0ce7fff81ffffffc3fffe001ff8f80fc1ffe00780f3c03000fffff83c7bc6c01e7f9e7bdc1ffcffff7ffe000000000000001cfe0fe3c07e001e00700003ffc00007ffc0003ff
  | 5, 12 => 0xfffff800000000000000000399b2066ce6b59b2ccaaffc0000000000003c7e1f9ff0718003e64c6429934cd14c60000073f83f8ff1f87fffc1ff9b2ffffffbe0000000003fc387f0e10e4ff86018600707f03e001ff87f003fc3ff
  | 5, 13 => 0x3ffc00f000000000001fff00007ffe03fffff0007c0780fff003007fe018000e0608198398d66c8322b21000007c3843930000000043c1fc0f80078c1fc00ff0ffc03c780f1ef1b3fffffffff800000000000000f3fcf3de
  | 5, 14 => 0xf1e03c7bc6c01e7f9e7bc00000e7f07f1e0000fcf003fff81fffffffffffffffffffe6cbffff9ad0000000000fffff83c7bc6cfffffff80000000000000000000fff000733640cd9cd6b3e5f9759fffe6c800000007ffff2a800
  | 5, 15 => 0xfff80003fff000079e001fffff00000001fffffff084033000cd9cd6b30019419cffffffffffe360000000000e3f3effcfbced01e7f9e7bc0000000000001fffffffffc03ffe0000fffc0001ffe000f80fc1ffe00780ffc03c00
  | 6, 0 => 0xfffffffffe00000fff37f5fe3f0fcff987ccfe0fff32bc07fe6be007f800000000000000000000e0fe07c003ff0fe007f87c0399b2066ce6b40000000ce7ffffe0fff003fffffffe000f80fc000000000ffc03c00
  | 6, 1 => 0x7c003ff000000007ffc1ffc00000001ffcfffc00003f01cfe0fffff7e1fffff80000000000007fffff3fffffffffffffffffe18061843fe1c3f870872600000000038fc79ff3ef1b0cfbfe79ef7ff8f3fffe0007ffffcf3ff
  | 6, 2 => 0x70380383f1f87e7841fe000ffff80019b2c000ce78cc81f3263280c9a66a063000003fffffc780000003ff0000000003f8ff1f87e7800399b207ffe6bf9b2ccaace7fff81f000ffc3fffffe1fff07f03fffffffff003fc3ff
  | 6, 3 => 0x1f01f83ffc00fffff867843ffe3cffffffde0000000003ffffe00000003fffffffff80000000000007ffffffc00fff1e00000000fffff9e000399f3066ce7b79b2ccebce4000000000fffc000000000719937e64c6529934c000c6
  | 6, 4 => 0xc07c070000000003e000000000000064d335531bffff9fffffff3ffffff9ff8078f39ffdff7f8fc3f3fe000f00000000000000798001c1ffcffff7fffffffffffffff3e7fcf9cf6ffe799d79cfffffc19b39ad0000000000
  | 6, 5 => 0xffff97ffffffaffffffd7fffffffffffffffffffcaafffffc780f1ef1b3ffffe79ef0e66cbfffffffe6cb32abff1f01f8007c0000007800001f9ff2fe6cfff4000000000000001f32632940000000630f80ff9ffffc7f8ffff3fe0
  | 6, 6 => 0xffffffffffffffdfe7f7ff3fffffe7f07f1fe3f0fcff83fffffff1efff3fffffffffffffffffc1fffffffffffff00f0003c03c6c01e079e7bdc1fc0f8007fe19800ca0ce783f81cfe0fe3fffe1ffff000000000000000703c0c01f
  | 6, 7 => 0xfff1e7fffffeffffffffffffffff00000001e3f0fcf003ffffffffff1b3fffffffffffffffffff9ad7fffffffffff0e18c0040100e00000003ff9b2066ce6b5ffffcaace7fffffffffffffffffffff07ffffffffffffffffffffff
  | 6, 8 => 0x300680c98005006980280001e00e7f07fdfe3f0fffffbffffffcd9ffebfffffffffffffff9ff3feffffffffff9fffffffffffffff967fd7ffc1fc0000066a1fc00ff0ce783f8000000003ffe1ffe007e7fc819b39ad7fcb3feb39
  | 6, 9 => 0xf1e03c7bc6c01e0786781fffffffffffffffcfffcffffffffffffffc3fffffffff801934000065280000d5400ffcd97fffffdfffffff7fffffffffffffffffffffffce7fffffffffffffffffe79ffffffffffffffff8fffffffe
  | 6, 10 => 0xffffffffffffffffffffffe01e00000078c0000000000383f81f000ffc3c001f81f07ffffffffffffffffff3fffe0fe07ff83ffff1f87e7fc1c1fc0e0007f01fc00ff0f83fc387ffe1fe7fffe1f9ff0f07f03ffc1fff8000000000
  | 6, 11 => 0xfffff80000000cd9665500001e3c000000000000000003fffffcffeffbffffffffff0078f39fc1fc7f8ffffffe0fcff97f367ffacd96655673fffff066ce6b59b2ccaace7fffffffffffffffe1fffffffffff9fc1fc78000000000
  | 6, 12 => 0xffcd97ffff35acd96655673fffffffffffffffffffff7bffffffffffffffffffe1fffffffffffffc7fffffffffffcff900000000ff967fd001f9ff2fffcfffffffcffffff83f8000000000000000000707ff01e3de367ff3fff3de
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcff7ffbffbfefa15d567d68e1d807aa5eee1bd45db0ffffea51ffff55c2a5740015af87f03ea97ff87f517fc3ff7da943ff7d570895500056ae15007aa5aae1bd45530fff3fdff0ab4aa3fdfffffea57ffffffffffffd4aeab3eb5
  | 0, 1 => 0x7dfdf3ff7ff7edff7fdf7fefbfbe7feffefd12aaa8ead73fdff0ab4aa3fdfffffea5785403ea96ab87f5154c3ff7dedd3ff7f77a895544556ae1f807aa5fee1bd45fb0ffffffff0ab4aa3fffffffea5385401ea96ab86f5154c3ff
  | 0, 2 => 0x8a56bc2a82a8ff1f87e7a808b428050a0000afcf530529c3b00f54bddc37a8bb61ffffd4a3fffeab87fffd4c3ff70fc03d52ff70dea2fd87fefbdba7fefeef5bfefdbafff3fdffeffeffbfdffffffff3ef6e9ffbfbbd6ffbf6ebff
  | 0, 3 => 0x45f1e2bc7bc6c57e7f9e7bceb5287fafaae1bfcf530ffd03c00a50af1815a8be61ef7ffffffffffffd4aeab3eb57da943ff7d570dff7a987fefbfbe7feffefdbfeffbeffdc3e00f54bf5c37a8be61ffa2d0a15e3ca302bf3d4c3de
  | 0, 4 => 0x300803d52d570080000056a791202e6ca2a19b2c420ce73fdffeffeffbfdffffffff7ffffe1569547fffffffd4a8a56bf3f83f8ff1f87e7fc0eb5287fafaae1bfcf530fffc3f81f54bffc2a0015815afffffe1569547fffffffd4a
  | 0, 5 => 0x30cc015127350cc826506720000000000000ad4553052917c780a14a0315f9fe78a51e66c8b9b39ad448a222a31fffffffffffffa95d567d6bfffff855a551ffffffff529c3f00f54bfdc220015015a9e66c8b9b39ad66cb32ab39
  | 0, 6 => 0xba0e1fd7ad7f3a818061d6be1fc0faa5ffe1fd45ff0ffffffff0ab4aa3ea57559e007fd4a215680007fffd4c14abadebd7ba7bdffdfa7f7ef314ad78550551f42b0acf003ffffffffffffffffffffff9e66c8b9b39ad66cb32ab39
  | 0, 7 => 0x8a56bf3f83f8fa158567d419feff855a551feffffff52b3fdffafbefbbfdffffffef619937464c6529934cd54c640a002942946056a2a987bdfffff855a551ffffffff529d6a50301f01c0381e0600fe7fbff5f7df77fbffffffde
  | 0, 8 => 0x7da943ff7d570dff7a987ff741c3a870872750300c3085f7e78ffdff5f225554195af85403ea96ab87f5154c3ff70fc03d52ff70dea2fd87ffe1fc080005501fd45ff052bffffffffffffea57559f5abafef1febffbe44a2aa32b5
  | 0, 9 => 0xf0fe07d52fff0fea2ff87ffff528af7ea2a1ffff530deffffff5efdef7ffffffffbdb87e0000015006f517ec14afffffffffffffa95d567d6a000007aa5aae00000000ad517c50af1ef1815f9fe61ef4781fe156804790ae813c00
  | 0, 10 => 0xfffffffffffffa95d567d6a799302e6ce2b19b2cc28ce517c78af1ef1b005154194a7ffffffffffffd4aeab3eb545a142bc7946057e7a987bc791202e6ca2a19b2c420ce7fffff5efdef7ffffffffbdfffffffffffffffffffffff
  | 0, 11 => 0x75fde3fd7ff7cdfe7fde7ffff528ffffaae1ffff530ffee97af50e1ae7ea06159e10c52b5f1f41f47f8fc3f3fc0f0fe07d52fff0fea2ff87fe8be3c578f78d8afcff3cf7a095af0020aa3c802159e003ed4a015280006ffbd4c14a
  | 0, 12 => 0x70f803d52fd70dea2f987fe611002a24a2a19904420ce7d6a51ff5f55c3ff9ea61fffffffffffffffd4aeab3eb50f57f82ad2a8f015d5678019fefff7ff7fdf42baacfad1c3a00f54bd5c37a8ba61fffffffe1569547fffffffd4a
  | 0, 13 => 0xf01f82ad000f015d0078011eaff855a551e42baacf003fffff0ab4aa3fffffffea5785403ea96ab854000002b58f07fc2ad028f215d067801fffff855a551ffffffff529f6a50ffdf55c37fdea61fffffffe1569547fffffffd4a
  | 0, 14 => 0xf5a947fd7d570ffe7a987ffe150080000001fd4553052bffffffffffffea57559f5abefcf1ffbfebe6ffbfcf3ffbf0ffd6bd439fa95d06784200ad70000551e0000acf003ffffffffffffea57559f5afd7f5fffd7ffffffd7fffff
  | 0, 15 => 0xfffffffffffffa95d567d6aebfbc2f2ef6b9bfcffbcdedf7e785edde5737fdfe79bd800001ea96ab82b5154c3ff3ccd91736735acd96655673e1f00faa5fae1fd45f30ffffffff0ab4aa3fffffffea5452b5e0141547900c2b3c00
  | 1, 0 => 0xf0fe07d52fff0fea2ff87ff14ad7e7f07f1fe3f0fcff80e020050c10442204000010a5780d4b55e31ab5d7ccfde70fc03d52ff70dea2fd87fe000007aa5aae00000000ad5f7f7cffdffdfb375dd5ddef87f03ea97ff87f517fc3ff
  | 1, 1 => 0x3cc9817367158cd96614673ffffffffffffffffffffffcc020010010040200000000ffd4a3fffeab87fffd4c3ff8a56bf3f83f8ff1f87e7fc1ff528ffffaae1ffff530ffdc3f00f54bfdc37a8bf61ffa2f8f15e3de362bf3fcf3de
  | 1, 2 => 0x8a56bf3f83f8ff1f87e7fc11e07f855a011e42ba04f003fead3ffff57c7fffeae3ffc52b5fffd7ffff8fc3f3ff53ccd91736735acd96655672000007aa5aae00000000ad6e8387a5aa5b8ea0601874a45010e0140041900c010c00
  | 1, 3 => 0x45a142bc7946057e7a987bdfb528ffefaae1ffef530ffffffd1ffffffc3fffffe1ff80000000000002b5154c14a45f1e0387384c57e7f9e6b514ad7e7f07f1fe3f0fcff80f37ee5cd9ef7f3659ddf9c9e66c8b9b39ad66cb32ab39
  | 1, 4 => 0xffffffffffffffffffffffe791202e6ca2a1bf6d530defc3f81f54bffc3fa8bfe1ffbed4a1ffbeab86ffbd4c3fff0fe040002a80fea2ff8295e5fd7fab5fffffd55fffffe295afcfe0fe3f8761d9fd0452b5f9fc1fc7f8fc3f3fe0
  | 1, 5 => 0xffa947fffd570ffffa987ffffffffffffffffffffffffee838750e10e4ea06018610ffd4a3fffeab87fffd4c3ffcff7ffbffbfeff7fffffffc8b428578f28c0afcf530f7ae820150e10442a06000010a2f0e15e3da342bf3f4e3de
  | 1, 6 => 0x45f1e2bc7bc6c57e7f9e7bce1fd77aa5ffffbd45fffffd17c78af1ef1b15f9fe79ef67fbff9fe9fc7fbffffffea30cc0151273508800440462e1fc07aa5ffe1bd45ff0fffffffffffffffea57559f5ac52b5f9fc1fc7f8fc3f3fe0
  | 1, 7 => 0xfff9e7ffffd7ca95d50656b14ad78550551fe3f0fcf50117c78af1ef1b15f9fe79ef387e01ea97fb86f517ec3ff8a56bd3b83b8ff1f87e7ec0799b22e6ce6b59b2ccaace7ffffffffffffffffffffffb87e01ea97fb86f517ec3ff
  | 1, 8 => 0x34c9817167158cd8661467314ad7a070571f4030acf080d22405c59454336188419cbafef1febffbe6ff3fef3ffffa947fffd570ffffa987ff14ad7e7f07f1fe3f0fcff803407c0a940038055401c000780a0156800000ae800000
  | 1, 9 => 0x7fa943fffd570dfffa987fee1f967aa5fefdbd45fbeffe295afcfe0fe3fdfebffff5186400a8938a86641308339ba58a5438691ca818506043741d7a870873f50300cf08517c78ff5ff5f15f9fe79ffbefef9ffbffbf6ffbfefbff
  | 1, 10 => 0xf5ffe7fd7fffcffe7ffe7ffe1fd7faa5fffffd45fffffcf33645cd9cd6a2451115188783fc156814780ae833c00ffa947fffd570a95d00056a8be3c578f78d8afcff3cf7bffffffffffffffffffffffb87e01ea97fb86f517ec3ff
  | 1, 11 => 0x34cd817167358cd86654672eb528000a00001c0f03002a295afcfe0fe3fc7e1f9ff07fffff5f7df77ffffffffde3f89417bf5150cddf210673fffffd7df7ddfffffffff78295ae00a0aa3c006159e00002b5dea97fff80002b3eb5
  | 1, 12 => 0x8a56bf3f83f8ff1f87e7fc114ad7c7d07d1fe3f0fcff0117c788f14f0315f9fe79e53ed4a0bdba8a86ffbd4c37b3c89017365150cd96210672e1f807aa5fee1bd45fb0ffffffff0ab4aa3fffffffea5787603ea97bb87f5176c3ff
  | 1, 13 => 0xcaf6bfbfabfeff7fafffffc799b22e6ce6b59b2ccaace4f22645cd9456b36588559ca2fbfd5e3df77abf3ffffde7cfd93f76ff7adfb6fdd7fefbfba7feffef5bfeffbaffdf7f7c0a94a83b7fdff7ca5787c03ea97eb87f517cc3ff
  | 1, 14 => 0x70fc03d52ff70dea2fd87fe8b428578f28c0afcf530f78f22405cd9454336588419cdd070e0140141d40c030c000f01f82ad000f57ffa9fa94fb5287fefaae1bfef530ffffff51fffffdc3fffff61fff85403ea96ab87f5154c3ff
  | 1, 15 => 0xffa947fffd570ffffa987ff9fefff7ff7fdfe3fafcffd3fea51ffff55c3fffea61ffe01903420465019104d40c63fcdf97bf735fcddf657e72e1f807aa5fee1bd45fb0ffcf22405cd945437edaa61bdf87c03ea97eb87f517cc3ff
  | 2, 0 => 0xffa947fffd570ffffa987fe61bd72a24f7bf9904eefce6295afcfe0fe3fc7e1f9ff07ffffe1569547fffffffd4af0f807d52fd70fea2f987fe000007aa5aae0ad45530ffd17c78af1ef1b15f9fe79ef3af6a1febfbb86ff3f6c3ff
  | 2, 1 => 0x54b00002a0e0000547000eb528180f80e0100a0000573e851effe5583dffea61ff7ffcf3ffffebe7ffffcf3ff82020c008008176aaab8a9514ad7e7f07f1fe3f0fcff83fffd1ffffffc2a5755815afffffffffffffffffffffff
  | 2, 2 => 0xf5a947fd7d570ffe7a987ff14ad7e7f07f1fe3f0fcff823c4ff0ab4223c857449e003ed4a1ffbeab86ffbd4c3ff7dfd43ff7ff70dff7fd87ff04041801001024010041003fffff0ab4aa3fffffffea53ed4a1ffbeab86ffbd4c3ff
  | 2, 3 => 0x45f1e2bc7bc6c45c7716739ffffffffffffffffffffffcd33405c59cd4336199419ca278c15a35e342bd37ce3def0fe07d52fff0fea2ff87ff86408d193084064d3110318015aef54bfffc000159f5a9feffcbdfbdefe6efbbbf39
  | 2, 4 => 0xf5ff47fd7fff0ffe7ff87ffeb528ffafaae1ffcf530ffc00000f54b55c000000015aa2d3ad5e3cb71abf3d7cfdeffffffffffffffffffffffe8b428578f28c0028a000a5117c78af1ef1b15f9fe79ef1c2648a18318d4408222821
  | 2, 5 => 0xf0fe07d52fff0fea2ff87fe799b22e6ce6b59328c8acc5f7b74ffdfddeb375d955dec52b5f9fc1fc7d0ac2b3ea0ffa947fffd570ffffa987ff042458010110a4010245000f22405cd945422450001189e66c8b9b39ad66cb32ab39
  | 2, 6 => 0x3ccd91736735a8914445463fffe8855a5501ffffff052a0818700200a0c8020186007ffffe1569547fffffffd4a3ccd91736735adfb6edd6f7ff528ffffaae1ffff530ffe295afcfe0fe3e856159f503e76c9fbb7bbd6fdb76ebff
  | 2, 7 => 0x7df9e3ff7fd7ccdd771677a799202e6ce2a19b2cc20ce7c3f81f54bffc3fa8bfe1ffffffffffffffffffffffffffffffc2ad2a8ffffffffa94fbf3c7feffaf9bfeff3cffcf33645cd9cd6a245111518ffd4a215680007fffd4c14a
  | 2, 8 => 0xf01f82ad000f015d007801ffffffffffffffffffffffcfe27e5efd457f377c85f9c986600a8939a866413283397da943ff7d570cdd721077b8664dd193194a4092245213fea51ffff55c3fffea61ff9e66c8b9b39ad66cb32ab39
  | 2, 9 => 0xfffffffffffffffffffffffe5fc1fab5ffe3fd55ff1ffce33245cc9cd6b36499559c9e66c8b9b39ad66cb32ab397ca903f76d570dfb6a987fefb5287fefaae1bfef530ffc00000000000015a8aa60a5787f03ea97ff87f517fc3ff
  | 2, 10 => 0xf01fbfffd57f015d007d6b80400d0810840644111031bc3f81f54bffc3fa8bfe1ff9e66c8b9b39ad66cb32ab39fdff47ff7fff0fff7ff87feebf3c7faffaf9bfcff3cffe295afcfe0fe3fc7e1f9ff022d0a15e3ca302bf3d4c3de
  | 2, 11 => 0x7dfdf3ff7ff7edff7fdf7ffebffcffaffff9ffcfffcffdf7b745eddcd6b7fdfb75bd9e4480b9b28a866cb1083390056b80002a8f56a2fffa95e1fc0faa5ffe1fd45ff0ffd17c50af1ef1815f9fe61ef22f8f15e3de3600a2a83294
  | 2, 12 => 0xba0e1d4384393febaaf9ad6ebfbc7faffef99b8eeacef7c3f01f54bfdc3fa8bf61ff802b5c000154780002b3c003ccd017367350cd966506720000000000000ad45530528340500a940000055400000787f03ea97ff854002b02b5
  | 2, 13 => 0x45f142bc7bc6057e7f987bc8be3c578f78d8afcff3cf79f7f7c5edded7b7fdff7dbd9e4480b9b28a866cb10833945f1e1695691c57e7f9e2d6fbfbe7feffefdbfeffbefffd6a51ff5f55c3ff9ea61ffc12b5e004154790042b3c00
  | 2, 14 => 0x45f142bc7bc6057e7f987bde1fc0faa5ffe1fd45ff0fffffffffffffffffffffffffbe7c81fbb7eb86fdb7cc3fffffffebefbeefa95d567d29e1fc0faa5ffe1fd45ff0ffed43f95a550e72a5141981087aba0156954000aeab0000
  | 2, 15 => 0xfffffc2ad2a8fa95d5678011e028855a000042ba000002295af0aa0aa3fc7e1f9ea0787f03ea97ff87f517fc3fffffffffffffffffffffffffff528ffffaae1ffff530ffdf6a50ffdf55c37fdea61ffc52b5f9fc1fc7f8fc3f3fe0
  | 3, 0 => 0xffffffffffffffffffffffe1e03f7fffaafe02ba00fad7c2a2ff54b55fffa8aa7ffff87f03ea97ff87f517fc3ff38cc91732735acd92655672799302e6ce2b19b2cc28ce4f33645cd9cd6b36599559cf85403ea96ab87f5154c3ff
  | 3, 1 => 0x3cc9817367158cd96614672fbd387fefeaf1bfefd38ffd17c50af1ef1815f9fe61ef452b5f9fc1fc7f8fc3f3fe00056b80002a8f56a2fffa941e03f055a001eafff53f52bfffffffffffffffffffffffafff3febfffe54a2ab32b5
  | 3, 2 => 0xc032068408ca020001201088be3c578f78d8afcff3cf7917c78af1ef1b15f9fe79ef186600a8939a86641328339ffa9fffffd57fffffa9ffff14ad7e7f07f1feff5ffffabffffffffffffea57559f5a9c0608a1821894408020821
  | 3, 3 => 0xfffffc2ad2a8ffffffffa9400ac0000055000000ac0003fffff5efdef7ffffffffbddd070ea1c21c9d40c030c213cddb17367b5ecd96757673fff28fffffae1fffff30ffd17c78af1ef1b15f9fe79ef3ad4a0603e038060380801d
  | 3, 4 => 0xba0e1d4384393a81806184300040800001004000040003fea51ffff55c3fffea61ffa2fbf15e3df762bf3fff3de30cc015127350dea2ed86f7fffbefffffefdfffffbeffdf7f7cffdffdfb7fdff7dffbefef8bdbbdaf44aaaa3a31
  | 3, 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe11917464465299344d54c6f0fe07d52fff0fea2ff87fe8be3c578f78d8afcff3cf78f37ee5cd9ef7e245159f18a2f8f15e3de362bf3fcf3de
  | 3, 6 => 0x300803d52d570080000056b741c3a870872750300c3085f3f64fddbfdea24515155afffffffffffffd4aeab3eb58a56bfffaffffa158567d6bffdbaffffeef5ffffdbafffc3f81a50afb83fa8bfe1ef3efef9ffbffbf6ffbfefbff
  | 3, 7 => 0xf0febfd52fffffea2fffffffffffffffffffdbbeeefef4f737c5eddcd7b375d95d9ca2f8f15e3de362bf3fcf3de0050a0000280c00005060001e03f055a001e02ba00f001d6a50301f01c0381e0600f9e6fc8b9b3ded66cb3bab39
  | 3, 8 => 0xfffffffffffffa95d567d6a8b43c578f28d8afcf53cf7bfffff5af5ae7fffffffeb5ffd7affffebf9ffffd7cfff30de015127bd0cc82770673fffffffffffffffffffffffc3f81f54bffc3fa8bfe1ffffd4a39fe8a807fffd4c3ea
  | 3, 9 => 0x3fcdf97bf735f895d447c62619802a24e6a19904ca0ce6fb7efdff9ff7ff7f9fdffcdd070ea1c21c9d40c030c21ffa947fffd570ffffa987fe7f9bf2f7ee6bf9bbecafce5f7f7cffdffdfb7fdff7dff8780fc156800780ae803c00
  | 3, 10 => 0x3ccd91736735a8914445462799b22e6ce6b5bf6ddbadec00000f54b55c000000015abefffdffbffffeffbfffffff0fe07d52fff0fea2ff87ff14ad7e7f07f1feff5ffffabfffff0ab4aa3fffffffea5002b5c000154780002b3c00
  | 3, 11 => 0xffa947fffd570ffffa987ffffffffffffffffffffffffee838750e10e4ea06018610986600a8939a866413283390056b80002a8f00005678018660cd193184864d331431800000e54a558000000015a7ffffe1569547fffffffd4a
  | 3, 12 => 0xffffffffffffff9fd7e7febf5fc3faf5ffe7fd75ff3ffd17c78af1ef1b15f9fe79ef0780fc156800780ae803c00ffa947fffd570ffffa987fffffffe7fa7f1fffffffffa9d6a50301f01c0381e0600ffe7fcbfbb7ffd7fdb7febff
  | 3, 13 => 0x3fcdd17bf735acddf6556728be3c578f78d8afcff3cf7917c78af1ef1b15f9fe79ef000000000000000000000007dfdf3ff7ff7edff7fdf7fefbfbe7feffefdbfeffbefffc3fa9f54bfff3fa8bff9ffc52b5e1541547fbfd7ffd4a
  | 3, 14 => 0x83026c089008520490228018664dd193194a64d3355318ff37e5efdcd7f377d95f9ce19023464c2101024800084c3326e8c98ca532699aa98dfffffe7fa7f1fffffffffaa295af0aa0aa3fc7e1f9ea0002b5c000154780002b3c00
  | 3, 15 => 0xfffffc2ad2a8ffffffffa95fffffd7df7ddfffffffff783c07e0ab4003c057401e00787f03ea97ff87f517fc3ff45f1e2bc7bc6c57e7f9e7bc799b22e6ce6b5122888a8c717cf9af1ef3b1df9fef9ef7ffffffffffffffffffffff
  | 4, 0 => 0x3d52d570000000056afbfbe7feffefdbfeffbeffee838750e10e4ea06018610f87f03ea97ff87f517fc3ff8a56bc2a82a8ff7fafffa94fbfbe7feffefdbfeffbeffffffff0ab4aa3fffffffea53ad4a0603e0380703c0c01f
  | 4, 1 => 0x7cfd93f76ff7acd9675577a000007aa5aae00000000ad5f7f7cffdffdfb67d5f1dfaa2f8f15e3de362bf3fcf3de3ccd91736735acd96655673e1500faa5aae1fd45530ffcf37ee5cd9ef7e245159f18ffd4a3fffeab87fffd4c3ff
  | 4, 2 => 0x45f1e2bc7bc6c57e7f9e7bdfffffffffffff52baacfad4ff37e5efdcd7e257511f18ffd4a3fffeab87fffd4c3ffffa947fffd570ffffa987fe7f9bf2f7ee6bfbfffdbfded17c78af1ef1b15f9fe79ef3ffefdfffffbfeffffeffff
  | 4, 3 => 0xffa947fffd570ffffa987ffe1fc0faa5ffe1fd45ff0ffc0018600000a0c00001860022fbfd5e3df77abf3ffffde3ccd91736735adfb6edd6f7ebffcffaffff9ffcfffcffffea51ffff55c3fffea61ff802b5c000154780002b3c00
  | 4, 4 => 0x3ccd91736735adfb6edd6f6f9fb22e6cf6b5bf6dfbadeffffffffffffffe7f5f9ffa802b5c000154780002b3c0045f1e2bc7bc6c57e7f9e7bc8beff578f7ddeafcfffff7ae838750e10e4ffaeabe6b5a2f8f15e3de362bf3fcf3de
  | 4, 5 => 0xc0f607952bfe0f6a2ff87fcfbfbe7feffefdbfeffbeffffea51ffff55c3fffea61fffd7f5fffd7ffffffd7fffffffffffffffffffffffffffe799b22e6ce6b59b2ccaace7fea51ffff55c3fffea61ffdd0702a1c21c8540c030021
  | 4, 6 => 0xba0e1d4384393a818061843ebf3cffaffaf9ffcff3cffdf7f7cffdffdfb7fdff7dff800000000000000000000003ccd91634631acd96655253601c0a820872150000c0086295afefeaffbfc7e1f9ffa1e66c8b9b39ad6fdb76eb7b
  | 4, 7 => 0x8a56bf3f83f8ff7faffffd48be3c578f78d8afcff3cf7b0cc9ba3263294c9a66aa637ffffebdfbdefffffffff7bfffffc2ad2a8ffffffffa95fffff8d5ad53ffffffff52dc3f00f54bfdc33209d41de986600a8939a86f5176c37b
  | 4, 8 => 0x56a2a98294799b22e6ce6b5122888a8c7fea51ffff55c3fffea61fff87f17ea97ffaff517fd7ff45f1e2bc7bc6c57e7f9e7bdfffffffffffff52baacfad6295afdfe1fe7fc7e1f9ff0befef9ffbffbf6ffbfefbff
  | 4, 9 => 0x56b80002a8f0000567800619922a24e6b59904caace7ffffffffffffffffffffff9e66c8b9b39ad66cb32ab3945f1fabc7bc6f57e7f9ffbc799b27eedeef59b2ccaaef7c3f81f54bffc3fa8bfe1ff80000000000000000000000
  | 4, 10 => 0x8a56bfffafffff1f87e7febfff3cfffffaf9fffff3cffce030450c10c4a2040104109e66dcb9b39afe6cb32bf3982020c008008132288a8884eb528180f80e01c0f03007e08083002002048020082000780e8156800500ae802800
  | 4, 11 => 0x82020e84884a1200802090914ad7fff5ffff42b0acfad7ffffffffffffea57559f5add070ea1c21c9d40c030c21fced97f76f77affb6edd7fffffff855a551ffffffff52b0cc9ba3263294c9a66aa63186600a8939a86641328339
  | 4, 12 => 0xffffffffffffffffffffffff9520feedaae1ff6d530ffdc3f005449ed437a8bf61bd9e4688b9b29a966cb128b39ba0e1d4384393a818061843e1fc0faa5ffe1fd45ff0ffe295afcfe0fe3fc7e1f9ff05d060aa1c2189540c020821
  | 4, 13 => 0xffff47ffffff0ffffff87fe8be3c578f78d8afcff3cf7bd7ff9ff5ffff3ff9fff9ffa2f8f15e3de362bf3fcf3defdfff7ff7fffefff7fff7ff14ad7e7f07f1feff5ffffabc3f81f54bffc3fa8bfe1ff80000000000000000000000
  | 4, 14 => 0x75a94080780600e0781803dfffffffffffffffffffffffffffffffffffea57559f5ac52b5f9fc1fc7d0ac2b3ea0000002942946000000005288be3c578f78d8afcff3cf793fc7eafbef1bd5fffe7fef0280f0142800600a2803000
  | 4, 15 => 0x38cc115327352cc9265167314ad7fff5ffffe3f0fcffd6295afcfe0fe3fc7e1f9ff07fd4a3fffeab87fffd4c3ff3dcdd1737735acd9765567314ad7e7f07f1fe3f0fcff83fea51ffff55c3e7f4a01fabefef8bdbbdaf66ebbabb39
  | 5, 0 => 0x8a56bf3f83f8ff1f87e7fc1ff528ffffaae1ffff530ffffea51ffff55c3fffea61fffffcf3ffffebe7ffffcf3fff0febfd52fffffea2ffffffe1fc0faa5ffe1fd45ff0ffffea51ffff55c3fffea61ffbad4a0603e0380703c0c01f
  | 5, 1 => 0x82020c0080081200802080079bf72e6cf7bf9b2ceefce6e838750e10e4ea06018610fffffffffffffd4aeab3eb5fffffffffffffffffffffff743c7a870972f50302c7086295afcfe0fe3fcfe3fbff13efef9bfbbfaf6ffbfefbfb
  | 5, 2 => 0x75a940c07c0700e0781803ffffff855a551ffffffff52917c70af1ef1a15f9fe71ef3c7e59ff97fbf6ff97efbff0a001802800030018001801e1fc0faa5ffe1fd45ff0ffffea51afbe5183fffea61ef000001ea96ab800000002b5
  | 5, 3 => 0x45f1e2bc7bc6c57e7f9e7bc8be3c578f78d8afcff3cf7bfffff0ab4aa3fffffffea5452b5fffd7ffff8fc3f3ff5ffff47ffffff0ffffff87feeb528080e80a01c0f03006ffea57ffff55cffffea67ffc52b5fffd7ffffbfd7fffff
  | 5, 4 => 0x30cc015127350cc826506728be3c578f78d8afcff3cf780002e0000003c000001e007ffffffffffffd4aeab3eb5000003d52d570000000056b14ad78550551fe3f0fcf500f37ee5cd9ef7f3659ddf9cf85703ea96bf87f5157c3ff
  | 5, 5 => 0x45f1e2bc7bc6c57e7f9e7bdebffcffaffff9ffcfffcfffffffffffffffea57559f5a8780fc156800780ae803c008a56bf3f83f8ff1f87e7fc18264cd183194864c335431b0cc9ba3263294c1a468a6222f9f55e3de76abf3fdf7de
  | 5, 6 => 0xf0fe07d52fff0fea2ff87fe0000000000000ad4553052bc3f81f54bffc3fa8bfe1fffd7f5fffd7ffffffd7ffffffffffc2ad2a8ffffffffa94fbfbe7feffefdbbeefaeff7c3f81f54bffc3fa8bfe1ffc1000200400001004000000
  | 5, 7 => 0x3d52d570000000056a8be3c578f78d8afcff3cf7bc3f81f54bffc3fa8bfe1ffffd4a3fffeab87fffd4c3fffffffc2ad2a8ffffffffa94fbfbe2f6ef6bdbfeffbedee295afcfe0fe3e856159f507ffffe1569547fffffffd4a
  | 5, 8 => 0x300c0141043108800040042791202e6ca2a19b2c420ce4015a80000aa300001598007ffffe1569547fffffffd4a3ccd91736735acd96655673fffff855a551ffffffff52bc3f87f54bffcffa8bfe7ff9e66c8b9b39ad66cb32ab39
  | 5, 9 => 0xffa947fffd570ffffa987ffe1fc0faa5ffe1fd45ff0fffffffffffffffea57559f5ac52b5f9fc1fc7f8fc3f3fe0fffffc2ad2a8ffffffffa958664dd193194a64d335531bffffffffffffea57559f5abe7ed9ffb7fbf6ffb7efbff
  | 5, 10 => 0xfffffffffffffa95d567d6a1e03f055a001e02ba00f000f37ee5cd9ef7f7edbfffbda2f8f15e3de362bf3fcf3deffa9457bf5150ffffa986f7ff528ffffaae1ffff530ffcfb3665cf9cd6f36799579cbe7ec9fbb7fbd6fdb7eebff
  | 5, 11 => 0xf01f82ad000f015d007801e1fc0faa5ffe1fd45ff0ffffffd1ffffffc3fffffe1ff8780fc156800780ae803c00fffffebefbeefffffffffbdfffffffffffff52baacfad6295afcfe0fe3e856159f507d5403ffd6ab87ffd54c3ff
  | 5, 12 => 0x75a94000500000805000000799b22e6ce6b59b2ccaace6295af0aa0aa3fc7e1f9ea0619937464c6529934cd54c68a56bf3f83f8ff1f87e7fc1fffffffffffff52baacfad6e838750e10e4ea06018610f87f03ea97ff87f517fc3ff
  | 5, 13 => 0xad70000551e0000acf0003c0780ab400300574018001c2648b98398d64c8322b2100000141041100000000043e1fc0faa5ffe1fd45ff0ffd17c78af1ef1b15f9fe79ef00000000000002b5154c14a
  | 5, 14 => 0x45f1e2bc7bc6c57e7f9e7bd14ad7e7f07f1f42b0acfa83fffffffffffffffffffffffff6ebffffbbd54aea22ab5fffffebefbeefffffffffbc00000000000000000000000f33645cd9cd6b3e5b9759dfff6ea15691057ffff6e94a
  | 5, 15 => 0x56b80002a8f0000567801fffff855a551ffffffff528c33005449cd4332099419cfffffffffffffd4aeab3eb5c7f3eebcfbced77effbefbc0000000000000ad45530528015ae0000aa3c000159e000780fc156800780ae803c00
  | 6, 0 => 0x56a2a9829514ad7f7f17f5fe3f0fcff903c4fe0ab4223c057449e007fd4a2156800054ae800000f0fe07d52fff0fea2ff87fe799b22e6ce6b5122888a8c7fffff0ab4aa3fffffffea50780fc156800780ae803c00
  | 6, 1 => 0x3d52d570000000056bebffc850a5519ffcfffc52bebfafffebffffffebfffff80000000000002b5154c14afffffffffffffa95d567d6b741c3a870872750300c30871fc79af3ef1b1dfbfe79ef7ffcf3ffffebe7ffffcf3ff
  | 6, 2 => 0x8a56bd2b82b8ff1f87e7ac1ff528ffffaae1dbbe420ef70cc91a3263280c9a66a063000001ea96ab800000002b58a56bc2a82a8ff1f87e7a80799b22e6ce6b59b2ccaace7fffd1ffffffc3fffffe1fff87f03ea97ff87f517fc3ff
  | 6, 3 => 0xf01f82ad000f015d007801fffffffffffff52baacfad7fffff0ab4aa3fffffffea500000000000002b5154c14afff9e42ad280cfffff9e294799f32e6ce7b79b2ccebce40000000000000000000000619937464c6529934cd54c6
  | 6, 4 => 0xc02c070000000002a0000000000000244111010bffff9fffffff3ffffff9ffe7fbffdffdff7f8febf3ff440f000000280056a2f98295ffffffffffffffffffffffefb3e75cf9cf6fb6799d79cfffffebdfbdefd4aeab3e31
  | 6, 5 => 0xffffd7ffffffaffffffd7fffffffffffffffffffffffffffe79afbef1b3ffffe79ef1e66c9fbb7bbd66cb32abbd05014000500000005000001f9ff2feedfff55228acaad400000a102108000000004247abff9fe9fc7f8febf3fe0
  | 6, 6 => 0xffffffffffffffdff7f7ffbfffffe7fa7f1ff3fafcff83fffffffffffffffffffffffffffffffffffffffffffff40f0a2bc2bc6c57e2f9e7bde1fc0faa5ffe1d904ee0ef7ebfafcfe0fe3fffebffff50000000000000030140c00a
  | 6, 7 => 0xffffffffffffffffffffffffffff855a551ff3fafcf503fffffffffffffffffffffffffffffffffffffffffffff30080040040100800000003ffdbaaf7ee6b5ffffdbadeffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 8 => 0x300680890005004900280195ed7f7f57fdfeff5fffffbffffffffffffffffffffffffffffbffbfeffffffffffbfffffffffffffffffffffffe1fc0aa24f7a1fd45ff0defebfaf0aa0aa3fffebffea57e7fcab9b3ded7fdb7feb7b
  | 6, 9 => 0x45f1e2bc7bc6c51e57867a9fffffffffffffffffffffffffffffffffffffffffffff80091400004428000091400fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 10 => 0xffffffffffffffffffffffe81e00528578c00000a00a53c3f81f54bffc3e281f81faffffffffffffffffffffffffafebfffafffff9f87e7febe1fc0e2a07f01fd45ff0faae97afdfe1fe7fe7e1f9ff0fd7f5fffd7fffd4ac2b3eb5
  | 6, 11 => 0xfffffc2ad2a8feddf777a108be3c050a5018028aa0c003fffffeffeffbffffffffff67fbff9fe9fc7fbffffffeafcff97f76fffaed9677577bfffffaf7ef7bfdbbeeefce7ffffffffffffffffffffffffffff9fe9fc7d4aeab3ea0
  | 6, 12 => 0xffedd7ffff77aeddf65577bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcff942242a8affb6ffd295fdff7fffdfffffffdffffffc3f810000aa02a001580007afff35e3df767ff3fff3de
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 872 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 872 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 872 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 872 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 181
  | 7 => 769
  | 8 => 442
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcb54d075ad645546143d59fb
  | 5, 0 => 0xe8bc9a01be8f7221a6e4a14f9172e5948d9d8c4664c258c45dfc17c9589e5e353a9530e423054e3719ded2251197cd830b6c6d02
  | 6, 0 => 0x5573ea5d531e286451d9a7c151ad9ca64eb3adeb4df095834d21f2fd49ca3ab34961bdcb474062f947334390451fede0434a315242c5b63140c015b43f91e78d3db8981a3d5b49d43c185e733c140ca73939fe253541882b321f6464316da87631667a2a30ec18d52f7127be2f11dd3f2e33597f2e22f9592e14d65c2bbb9a742a58bc312a286c3b2a19271929cf49fa2861a910278c8bec275e0c1725bcc28e2464581123ef9b3e2371a1f6211536431febeb151ee4a5a61eada4721d133b191c8b9ca21a34613e19e36364193c87581814f6f714cd8bd913d5a2bc121078ef11578d5310b8965f10afc9cf0b7535f206b1292205029b5702869e59017e5159
  | 6, 1 => 0xa0ac3cb4a013eafe9f059b0d9ed9663a9e731fde9e13b4569c806e5c9a5a05829a4de6499856ccb09785756a9763877b96d9ed329536e06b940a3f219383b22890ee38c18f5154598e75521a8af9847f8a8531b2893ffff3891d517588fe086e8880aca48812c7b0873d5d368698c7918647d490850b4e9e84903f5f83f6a4e982f3c59a80a21bf27f1601b17a8902437a88077e7a03db13794dc1dc7684993c74a4f223747d7b4871fb1f467184d76670e8a8fa701b967b6d4bc7756c5c75936be9e2d76b2fd4496afbbeb769e64a1568e3c37e68cff4156886243d683eb3896760548a6635b4ac64fab1405f1e1af65e83809f5c8901e459f50ef4558b55a3
  | 6, 2 => 0xffd3d37dfb0bffadf9f6c907f75af70cf6216fb9f57f18a3f325161cf09d7c7eedd30829ec2ab592e9fdaedbe87d227be6842c30e5ec08d8e546c071e08dbd31dcd45cbcd9d79070d88ec0a7d5b8fad9d4fb3dc9d1cfe89bd13e5980d00bcb61cff52c35cede042ccec49cddcdb22691cda74cf9cc64c6cacb1f9ddac73333b9c0b345fabff35fbfbf557c39bcc5d477bb665cb0b5c200ebb55aab0db500b272b3e64c38b21d3a96ad5dad20ab7d2b82aab446dcaa391842a85e994ea83468d0a81978aba7f8547ea5d3e692a5bbb6eea296240f
  | 7, 0 => 0x182592c016e0cb6b16a43b1a15decb081499daaf146ac20b1443e5c614351d6613f7d32513a9910b12cee1cc12373fbc12344f221224450011bef23910e7060f10a1038e1090d493107bd7e2106e8c7810609285103489f20f9e0ce50ddfc2d80cd582ae0ca67d530c51f0e90c3bfefa0b9916730b20270b0a6e173a0a4627ff0a448bfe0a27a3d709f9386e0986335a0975d7d209380fd408c240fe08ba34af08b6721c07f001d107c3f6b607b708d8076ca8b506e2624606b831c806702c4b04f27c6e04e6f83804c274a204bc78390406ef9303ccfee4037143a702c3ed500286d2bd01ed0a580166800600e3454100ddacaa00ab292d00774d640013caee
  | 7, 1 => 0x2a9d14172a52b62929ec03e729689b0728f77bf628727a44283e128928370b7227b702182795f4ba27848d5326cf67d326bde4b6268b5817265d76572636069326256a5225b728c22592bbe82549b7ea24fe82e8249f76b323f4142323bd7fd623b7bffc239b7b1523622185231151c222b3a1fa228b1eb22272cfa3224177ba221f48e121fd997521811b9d21462e5920e5525020d7c669202c29fd202c095d2014f6c61f546afd1f370ef21ebb9ef31e9c7e4d1dd37b561dcbd4a91d248cc71ceb37d71c4c0ebc1c0acd051bf5e1041bf0d8bd1a44a1e4193520121931313f1925f70c190c087618f7261518c6294d188644d018780cfb183977af183573b7
  | 7, 2 => 0x3da1925e3d79f0be3d53b7463d0d0d823c799cf33c6e50853c58ab683c1464d73bf9ddf13bee5ee53b772aa23b5af21b3b3bf7503af8c42b3abf5c353aafa0d53aa6996f3a6e72be3a5a8dcf3a13611739b588833918c5e2390fc926390a1faa38095fd83804dfb936e9b4de36c6481136b87602361e670235d2ac5935ab76f535a915c735758123352c5bc1348bc674347febe2341521d83347d5dc330fd5ca32b0d2f132958d9432698501321c08643202a67730e893b3309f5c53309e618e3042d829301a35232f2ce4cc2eecde952ea7b6542e44bd4a2e1788322df7d7e62dc2b55f2c76e7bc2bdfc8002bbb2e692b6264c42b57d14a2aeb6d2b2aa9d01f
  | 7, 3 => 0x562a450e55e5f96d55d71e3d55662b08554b8737551f4622551bf51d545cc9b35402e19b53f4d42852bef0ce527c34605277d338525990e151a930b251664bac50dcb16350833f6350705f925030d8994f3dc68f4f39a49c4f18fda44e6d26c04e2a1afc4e0d03524ddd2f934dcababa4d8676594cbfb1264bd466e34b65898a4b4d3a7b4b0369744a20993149f6a9c149d14abc48eba98648d1af4748a074f047690df2470492d14646ab72452fd3f844fc48b044e89d0944e537dd449cab7f43f0a5d142158be141ac323141665d3f413e9ec7410fde8f40b084f1409b8bc2409b4a5c406abf2a4062af3140040a6c3f565a033f341a963f0e12cf3e9706b4
  | 7, 4 => 0x6bcc5de36bc287d06b71051d6b5e07266ad46cb36889e07368631a7e67ed2e82679e9220679d2e7c67719d056769073666cce62466991e536602c52a65b1479c65a07173657fefb36534f21a64e4a61b6484a65263e0daa36374073062ccf2c462c3733962369c91621c3cdc6039df885fe8db155fd6aac35fd6473d5fbe7b1f5f8fb3395f57bf115f1c13215ea479365e7a48b85dd98a345d2738d75d01ad505cdb3aea5cbea7345c8581a55c4423e25c19f3645c09abb45bea40a25bd210fe5b8e76315b5bdba75a85d80d5a29214e59ed4b4759cbb913598fc8a5593b8456588f44ed57c8cbfa57903a0257836091577cac46567d76b85660e576564b7952
  | 7, 5 => 0x82c7909582af60f181f6aa928191f8fd817ed1338141899c8135f7ea80b868b7808e49ac800163fe7f98ff3b7f7740317edf79a77e5895597e36f1407e1a41d17e0913087d6c15fc7d58310d7cf4007c7c56eef57b3c6fc47b35cfc17b2cdee67ae5581c7929a61478e72dcc78b9629277dab3ce77808246774daf85764e4dc375ae762f759e0618759330d2757ec6317567283f754a76b37431651f742064ef73fcdb2e734c64ea731e70dd7318b3507302a06d7261ed79722a8a6e7228215c717cb6c070fde9246fa1b7316eb8d1a76e748d076def1a866de910696d3864836ce9a7256c85ab036c5c75936c543ca86c2ba4d06c15e9156bdbbe3f6bd85afb
  | 7, 6 => 0x96a4174196908a209631d63d95757676953d68bf953208b394b8725693da54a193abcbd19388c7ab92581d02923e8a8f911ba78c9114064c90faa97290f27a0090a7af9c90907c53905fae46905fa62a8ff1716e8fdbb7558f212ce38eef412e8eec82708da15e9c8d6196138d0967c28ce575f98cb722778c5688328bcf54e98bb14a158b4205528b411db18b05909f8afb01f28aa2b39f8a6c67b38a0e8f9289aaf21e89a8159288e0c85d88b7e00c8899a3e987e642ab87e6404787b4eac28754b3908706894b86b9a16186a6bff6868e905286394e9585325e8684f45e3c849fbc26846045eb84408b86841b593183bdb7d783bda70983a1def08395fa12
  | 7, 7 => 0xaff01394afb0dd90af29480eaf12edf9aef18a41ae320383ade64524ad71511cad3c9579ace75973ac52b293abd1ae2fabc4f88babc06816ab965530aafa63baaacc2962aaab4b85aa69b3e6aa66fef0a964a337a93de178a90c755aa728727da71f529ca717279ba6b3d68ea5b70c88a4cde5cda48c7509a45b35b2a3e96239a2f4d02da2ed63c6a2d128c4a2410fa2a1cdfa4aa1732308a13bc272a11191f4a0b572eaa01408eb9f43deac9f28fb8b9ee8402f9e937c8b9e57715f9d8adec59d693aad9cc06a8a9c6c5b109c542b6c9a9a9c9d9a9081629a8f70539a757b5a9a3a2cdd9a1f044199eba472999e74a498f0df74988348d297b68f5e97acbdb1
  | 7, 8 => 0xc639282cc58af705c577fa23c57678aac506b13dc49e94e4c45af3f8c3418c63c33fdbf7c25b691bc1ef4465c1816788c16ce0f6c1609695c158b9cac0b3ed53c07bc497c03691f8bfe8a022bf9eb5febf055f88bebb03bdbe28080dbdd8f3b1bdb64b1ebd816734bd0f724abc09c92fbb4021c0bb18f567bb0ccadcba7e2584ba417da3ba21ccb0b9e1e8c2b9d697aeb9c542bdb89cf869b8160f6db80f6085b7dca10fb7a1f54db7a087e6b777c4cfb7599c14b7551651b6e288a1b678c9cab5f12616b5ea2d8db5cf45d4b53d267fb40f1e9bb40281c5b3a760c3b398956eb350a29bb2de4f3db21132e4b1e2dbb3b151df95b03607c1b02433eaaffadb47
  | 7, 9 => 0xd92f797bd8c02ba6d74fbb92d72631afd6c73fa4d6aa6eaed69e9c4fd676759dd63ff00fd6377cd4d62ee011d5c22955d57d0288d4fca1f7d4faffb6d4f9c91cd4e71ac7d4d75b0cd4c3fe82d4a27a0dd3ec7744d3e62795d3ce8abdd3bef083d3014440d0a00e0cd09f043ed0070b00cffe75a4cff9bd74cff89383cfa4cb5dcf7262f4cf1008b0ce7fff8fce5dcd96cdd866edcd78b763cd679067cd221a8cccf611f9cce96a17cbc0b069cb5a5184cb30ed25cae3e5e9cab28e00ca8bab1eca6dabcfca4f05faca3e3972ca3cff01ca3701a0ca2fd9bfc9ebfcccc9b7449fc9544dabc86a130dc7dde41ec7d6cdfec76de763c671ebdfc661a852c647bb61
  | 7, 10 => 0xeb693e5beb5b6847eaf3ab7deaeedd06ea9f905bea898081ea86bbdde973ebefe8e85597e8d49d57e87d227be835be74e804970ae76fbce9e76e486de70272e5e6d02b6de6b42733e5eb0704e5d574bbe5ba54d6e574d706e512fc49e4cb9d88e42b306ce41beb4ae3d20e2be38db4d9e37f4679e2e25028e2d2a4e7e2646d41e2269ec9e1f6455ae1d1f484e13c4d92e13c0a65e123dac1e0a6ace1e06f1641dfcc4edcdfc005fcdefaa3cade6f68a2de635fcdddf25f6fddd6be4add746627dcc77d80dc9f5b07dc56c7bfdc3ecb7bdc1e7956db9571fcdb8828b0db80ec10db4e918ddb126aabdac3ef8bda925f1dda208f12da05f54ed9c529f5d962ace9
  | 7, 11 => 0xffe094c3ffdf9f6affd52eb8ff873e38ff27f417fef5b678fde618fefd9364acfcef2995fbdf11d5fbb3eaeffba9e25dfb9b0fd5fb7b65c8fb3647f0fab63cc8fa66c5d8fa0eb0fff9ff19d6f9fde3c6f9c1622cf900ad81f8fc3ab3f8b10098f7b1fd97f7610cd8f746a627f6d70d67f6819ca5f6787feaf66c47fbf64e45d9f61b22a4f5a8419df55246cef4a87c20f4737d4cf441931bf4182a96f3e928d1f2d5091bf270447af264f621f22eb883f22a66b7f1b34fb0f1558e16f0e3e862f0c94cbff0af8180ef7bc3b0ef505835ef1e6526ef085f30eefdf988ee5c41c7ee5922bdee4b3756edc6e58fed7f06a7ed37ed8ded046030ebe9a055ebbf6fd7
  | 7, 12 => 0xffed5e5c
  | 8, 0 => 0x24ebbc02248ae7172406283b22a83ace227957f72272cfa321bca9592174613621462e591e6c691a1dedaf2f1d12c60c1cca14431c4f9d401c0acd051b23c1681aea0a4d1ab270b818668b02183573b717beeb92165c071915ecdf7b15dc6f6415d5932115837862143b447a13753dcd11f2fca40fc3b1df0f3ad1d20f0eb80d0ebf39420e0815b50dd52f760c995b070c773f860c6a0e1c0c61d3620c51f0e90bb5404509d68ccf08f35af2088e2d4807db97c807c4f17b074f5184069910f8068a02260674480d060e483705dedabf05c70dc8053879fc04c063540449746d03b7b653034fb32f02aad2c502259117017be39a00e34df100ddf2a300274461
  | 8, 1 => 0x4b68370a4b53c2cf48729a87475dbbe84719203d45f21165455186bb4518904744fac76444bce07c446b0d1e43007ac4429c681a41f729fd41082a1641063c8740fbaa51404f1c0b403c12c63ff68f7c3f96d4a93ef803273eaffdf93e95daab3dd5d1c13dd234a33d79f0be3d5b38783c82caf53c5a87423c4fa8a53a5d6d8d39b5888338e13390386f3fd6375cae6736a4a3bc36703f89360eea82360b263135758c3a353ad8eb34fa3e9534f24128346eef69330fd5ca32f7a6262eaf12402eada9342e5ad0f42e4d59812dbc729b2b44983c2a709c1529c14690298a64c9294880552946da2728775138281f54352795f4ba26e82b012592bbe8254a64ef
  | 8, 2 => 0x698745fb696c7d4d687be4eb686b79bd6820446d67fd978d679d2e7c670c27f96673a3f365a07173658d4dec653f8376650d0185642c250c640b0b2163e0daa363794d07632cf89862fdb38362df2e2261cbcfb861acaf40611f4c956119ebcc60e2837260b4fdac60800df66067bfc35faa0f485f0070025e7a48b85d9313835c4f4d0e5c19f3645b75e7395b642e405abc8ed05a718fc259ae2624599a7f1259140b1a586cdc5d57897d1857273c3756f6dacc56e8bb2356b3b5c6563eb45255ca6f1f5531749d548865cf547a381d53a138d551fdb13b5169f3c25146eedb4f67b15a4f47666b4f402cf04ea4dd984ddd2f934d8b8bdc4c976bcf4b8bd086
  | 8, 3 => 0x9501a085926d21cf923e8a8f92271bc39222e77090ca03d590bdf7528e6174548d6196138d0fc2b58c564a1f8bd5dd3d89aaf21e890870db86ca8c4985e9baae8533b15685096e75848e7339847d64f5847427a684515c62838f1173833507758245fc6c814747358065600a800163fe7fd0a08c7f3218677e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137ba151157b9511f57b4906297b0689127ae5581c7a73dcc5796de2c778e8b0d577666fac76104223758352767432ac4a742490e173c806ee723112c2722f1a6071df654070c409cc703826c0701cc08b6ff842d26fe334a96ecbe70b6dc9ac696dbc6b376be59fe46bdfc9916aa615616992b6f7
  | 8, 4 => 0xb94a71c2b8d96746b8acea46b893fc46b7304f88b6b87180b68da774b64c94f2b5f3d32ab31d631cb2fefee4b2f317fab1c03c6db12b8a76b0ba412eaec60e88ae13f666ad2b887facade3f4ac905a35ac03c689aa57ed2ba9dcb0daa873edcca85be6eea854886da8249728a7d86a90a7d6ccb2a7c9a9c0a787170ba729c84aa71f529ca6c36e48a4df6420a4c972f6a4bc5e18a46f7ccda34e479da31aba40a2816e63a11191f4a02f27be9f8dc5079f665d639e937c8b9e87d3649e6b37349e57715f9e2ebeaa9d7dd3be9be8037b9bab54569af4a6149a24df759a1f04419980045f980b9786971576b396d0746a9676bde996598bf095cf9faa9510fdda
  | 8, 5 => 0xd9572f2ed8a178c2d8a058a1d85ec19bd70629ebd6d9413cd56ac50dd4faffb6d33ae6d7d3360f72d2ef6187d2ef3c3dd292fa8ed20732cdd1866965d12c9509d0a58c92d0a04b2ccfe18f39cfa4cb5dcf3c511ccf2bfc21cd2c68a3cd221a8cccf7257bccf611f9ccaea0ebcbf52518cbc2a3a1cb644391cb4cccc0cad798a1cacc134fc9544dabc92832a7c88e04d1c78ef939c6961c3bc65c11b6c5b466f5c57106b6c550af1cc401c7bcc3fbbc62c3c94e1ec28895cfc2838668c1c961a3c1c2c016c1a17268bf203be4bf043721bee9bc69bed389eebeaa9bedbe46a967be28080dbe137c31bde04f65bd29a123bc493651bbe65413bafd5248ba6412ea
  | 8, 6 => 0xff87ae4aff27f417fdf36a02fdcbb131fc481500fbb254fcfbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fad91c3ef9ebca26f6b1a46cf649ea54f6318ff3f5fca222f589f083f4d53b27f3f7ad9df3e99500f3b5d1abf2d2750bf284aa95f2721ab8f1b3c92ff1714c2bf110d2ecf0cb414aef56e089ed046030ecdca221ebbf6fd7eb5d2db6ea52f08fea35130de9c11186e79942e3e6593239e5b9d19ce4f1973be48b24f7e42de242e2b31bb3e2a438f4e1daa23be10884fde052c65fdfb9ecf3df752a01df4c7c1bddcd5c28dcdb46dbdbcd82d2da3e4308d9ce1a0cd98aad38
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1d4164c03009847059301000011c164c0300
  | 5, 0 => 0xdc105043010036104104c04011c164c03000041098104c040104260413010041098104c0401d4164c030000000c02048000098410413010047059300c000000300802000037041410c040000164c0200
  | 6, 0 => 0xc03208000000320d420100000c83108040000430c820100000c8300800011c164c030000000c435080400000008010200000981048040000320c420100000c835080400003010420000000003004000000304c020000000c030480000004104120100000000000000000164c020000000c83108040000000c0100000001a3008000000018c020000000c830080000001050420100000c830080000002604120100000c835080400003210c20100000c83008000000300c820000000123008000000320c0200
  | 6, 1 => 0x9830080000003000a20000000163008000000320c020000000c84308040000150c0200000001a3008000000300c8200000009810480400001050420100000163008000000154c020000000543008000000301042000037041410c040000300c4201000001a3008000000320c020000000c831080400003000a20000000123008000000410c0200000008530080000003000a20000000c43208040000320c020000000c83108040000260c020000000d810480400002604120100000d43108040000410c0200
  | 6, 2 => 0xc03108040000310c820100000c83108040000300c820000000c83008000000300c420100001941048040000150c020000000c432080400003000220000000c8430804000026041201000010c32080400001050420100001153008000000350c020000000023008000000320c020000000c843080400003604120100000163008000000068c020000000c03048000000320d420100000593008000000300c820000000c01508000000260c020000000c830080000003604120100000c4320804000030080200
  | 6, 3 => 0xd81048040000204c020000000163008000000000c010000000c03048000000164c020000000c00088000000320c0200000001a3008000000320c420100000c83008000000300c820000000c43208040000320c020000000c830080000003210c201000000630080000006504120100000c03108040000310c820100000d43108040000028c020000000c03108040000430d420100000c43008040000320c020000000953008000000320d420100000063008000000430c820100000c0320800000000080100
  | 6, 4 => 0x543008000000320c020000000c835080400000008010000000c83008000000320d420100000c83508040000300c820000000123008000000350c420100000d43208040000400c0200000000a30080000003510c2010027041410c0400003010920000000c02008000000048c020000001941048040000430c820100000d81048040000200c020000000c83508040000048c0200000009810480400003604120100000d810480400003210c20100000c00188000000320c020000000c83008000000068c0200
  | 6, 5 => 0x310c820100000d810480400003210c20100000c031080400003210c20100000d81048040000000c010000000c83008000000300c420100000c83008000000300c4201000000e30080000005604120100000981048040000350c420100000c83108040000068c020000000c432080400002604120100000163008000000000c0100
  | 7, 0 => 0x28400000000000000000000000840000000010410100000000000040000000121000000000320400000000080100000000043040400000001610000000000000000000260412010000000000008000000041101000000000000000000000610100000000000000000320c0200000000002840400000000000000000001504000000000c0100000000030040000000000000200000000000000000000c01000000000410400000000006101000000000000000000000000100000c0310804000000080100
  | 7, 1 => 0x3204040000000c010000000002004040000320c0200000000032040000000000a10100000000000080000000c01000000000310404000000002100000000020040400000000e101000000000000000000000000100000000284000000000c010100000001044040000000c4101000000005840400000001410100000000000080000000000020000000300400000000002100000000000000800000000e10000000000000040000000c01000000000000000000000000000000000005840000000000e100
  | 7, 2 => 0x200000000000000000000000000000000000000000000000001000000020040400000000000000000000584040000320c420100000000000000000164c0200000000000000000000000000000000000504040000000c010000000000284040000000c8100000000000000400000000e1010000000300400000000104100000000001840000000000000100000c0310804000000006101000000030040000000008010000000003004000000000000000000000000008000000000001
  | 7, 3 => 0x28400000000000000000009810480400000000000100000000484000000000000020000000000000000000000000000000030040000000000000000000000584000000000000000000000008400000000000002000000005840400000000000200000000000000000300c8200000000000000400003210c2010000000430404000000000000000000000000400000000000000000d4300800000000054100000000000000000000000e10100000004104000000320c020000000000000000000000d4101
  | 7, 4 => 0x30040000000000000100000003204040000000c01000000000038400000000006101000000020040000000000000000000000584040000000000020000000000008000000000002000000000000000000001210100000003204000000000c810000001043008000000000c010100000000084000000000000000000000310404000000000001000000030040000000000210000000000000000000000c0101000000010440400000010410100000000584000000000121000000000430404000000000000
  | 7, 5 => 0x48400000000000000000000000000000000000000000000001504000000000c01000000000000008000000006101000000032040400000008010000000000084000000300c4201000000003840400000001410100000000000040000000061000000000320400000000000002000000032040400000000000000000000000000000000c410100000003204000000000c0101000000030040000000000000000000000000000000000c010000000003204040000000d41010000000000008000000000001
  | 7, 6 => 0x320400000000104100000000032040000000004110100000000000040000000161000000000058400000000054100000000035040400000000610000000002004040000000000010000000310404000000054100000000032040400000000000000000c83108040000000c010000000000000000000000c810000000000000040000000c810100000000000040000000d4101000000a30080000000000e1000000000058400000036041201000000002840000000000000000000004304040000000c0101
  | 7, 7 => 0x12101000000000000000000000210100000000384040000000c010000000000584000000000c01000000000104404000000000000000000030040000000008010000000543008000000000c4101000001a3008000000000c01000000000310404000000104101000000032040000000000000000000000384000000000c010000000003004000000000c810100000d81048040000000c01000000000000000000000000000000000043040400000000e10000000000000040000320c0200
  | 7, 8 => 0x30040000000000e10100000000484000000000801010000000000000000000000002000000000000000000004110100000004304040000000000010000000500404000000014101000000000000000000000610100000003204000000000c8100000000041040400000000a10000000003004000000000c01000000000048404000000000001000000010440400000000000200000000000040000000c01000000000410404000000000002000000000840000000001210100000163008000000000c0100
  | 7, 9 => 0x2840400000000610100000000484000000350c420100000004104000000000000000000000200404000000006101000000000000400000000000100000d43208040000000c010000000d8104804000000006100000000005040400000000000200000000000040000000d4101000000032040000000000e101000000041040000000000000000000002004000000000000000000000008404000000000002000000043040400000000000200000000284040000000c010000000000000080000000c0100
  | 7, 10 => 0x584040000001041010000000000008000000000002000000000000800000000610100000000000040000001141000000000048404000000080100000000000000800000000e10100000d810480400000000000100000000084000000000801000000000000000000000002100000000002840400000010410100000c432080400000001210000000004304040000000541000000098104804000000000000000000030040000000000e10000000001044040000000000010000000000004000000080100
  | 7, 11 => 0x84000000000021000000000000004000000016101000000000000400000001410100000003504040000000000020000000300400000000000000000000041040000000000610000000000000040000300c42010000000000004000000000000000000004840400000000000200000003204040000000000020000000410400000000000000000000000000400000000a100000000000000400000000a1010000000000000000000000001000000032040000000000e1010000000008400000000104100
  | 7, 12 => 0xd81048040000000000000000000300400000000012100000000000000000000001610000000000000000000000d41010000000000000000000000000000000030040000000000000100000c830080000000005410000000000184000000000d41010000000320400000000000002000000015040000000000a10000000000284000000320c020000000000384000000000c81000000000300400000000000000000000000000800000000000200000000000080000000c81000000000200404000000012101
  | 7, 13 => 0x32040400000000000200000000484040000018c020000000c83108040000000c010000000000000080000000c410100000004104040000000c81010000000000008000000000000000000000000800000000000000000000484040000000161000000000300400000000000001000000000000000003604120100000000284000000000c01000000000000008000000016101000000000000000000000e100000000000000000000005410000000003204040000000411010000000300400000000016100
  | 7, 14 => 0xc0310804000000000002000000000000800000000000000000001504000000320c4201000000000840400000000000000000000000000000000c01010000041410804000000000002000000000000000000000000000000000000040000000c010000000000000000000000c0100000000005840000000001610000000000484000000000c41010000000000000000000041101000000000000000000000000100000000384000000000c810000000000000080000000541000000000300400000000000000
  | 7, 15 => 0x30040000000000a1000000000104404000000000000000000005040400000000210000000d81048040000000c010100000000000000000000c0100000000004840000000000210000000002004040000000000010000000300400000000002101000000e30080000000000000100000003004000000000000000000000050404000000000002000000020040000000000000000000000000040000000c8101000000032040000000001610000000000000080000000000010000000300400000000000002
  | 7, 16 => 0x320c420100000123008000000000c41010000000320404000000012100000000000000800000000000100000c830080000000000a101000000000000000000000a1000000000000000000000000001000000030040000000000e10000000000384000000000c8101000000031040400000000000100000002004000000001041000000000000000000000006101000000000000800000001210000000000284000000000c810100000002004040000000061000000000430404000000000000
  | 7, 17 => 0x840400000008010200000004304040000000161000000000200404000000002100000000002840000000001610100000000000080000000000010000000028404000000000000000000000000400000000a10100000000000080000000c010000000000084000000000000000000000300400000000000000000000030040000000000000100000000000000000001041010000000000000000000006101000000000000000002604120100000002004000000000c8100000000010440400000000e101
  | 7, 18 => 0x3840000000000000100000000000000000000c010000000003004000000310c02010000000058404000000000000000000000000000000000000200000000000000000000c010000000c8300800000000006100000000035040400000000000100000000000000000000c01000000000000008000000000002000000003840400002604120100000003204000000000061000000000000004000000041101000000000000800000001610000000003204000000001041010000000038404000000104101
  | 7, 19 => 0x48404000000006101000000000000800000001610100000003204040000000c010000000004104000000000c010000000c0304800000000054100000000020040000000000e100000000041040000000000000200000000000000000000000000000000320404000000000000000000000000000000001210000000003504040000000c4101000000020040000000000e1010000000000000000000000002000000003840000000000610000000000000000000000c81010000000000004000000000001
  | 7, 20 => 0x80000000021000000000410400000000000000000000003840000000000e10000000000284040000000c81000000000000000000000012101000000030040000000000000100000000000000000000c410100000003004000000000d4101000000001840400000000a10100000c8310804000000000000000000000000000000008010000000000000080000000061000000000000000000000000000000009810480400000000000100000000584000000000c81010000000058404000000002100
  | 7, 21 => 0x31040400000000000000000003204040000000c0100000000043040400000010410100000000384000000000c410100000000484040000000000010000000300400000000000000000000000000000000000000100000003004000000000c81000000000000000000000104101000000000000800000000a1000000000000004000000000002000000004840400000000610000000003504040000000c41010000000430404000000000002000000031040400000000000100000981048040000000c0100
  | 7, 22 => 0x3104040000000c0101000000002840000000000a10000000000484000000300c42010000000320400000000002101000000000000800000001210100000000584040000000c810100000000284000000000c41010000000000004000036041201000000000840000000000a10000000000000080000000121000000000000008000026041201000000000000400000000210100000c8300800000000002100000000032040400000000000200000c83108040000000c01000000000300404000000000000
  | 7, 23 => 0x32040000000001610000000000484000000000c01000000000000004000000000000000000000000000000000000000000000000000000000c810000000000000040000000c01000000000058400000000000001000000000000000000000a10100000000000000000000c810100000000000040000000000000000000000008000065041201000000032040400000000e1000000000150400000000000002000000030040000000000610100000000000040000000c81000000000058404000000000002
  | 7, 24 => 0x12100
  | 8, 0 => 0x4000000000001000000000000000000000000100000000584000000000411010000000000000000000000001000000000000400000000000100000000000000000000541000000000000004000000000000000000000000000000000e10000000000284000000000c0100000000000000000000000000100000000000040000000000000000000000004000000000001000000000000400000000000100000000084000000000000000000000320400000000000000000000001840000000000a101
  | 8, 1 => 0xc81010000000018400000000000001000000000000400000000000000000000000040000000d410100000000000000000000000000000000000004000000080101000000000000000000001610000000000000040000000000010000000000000000000014101000000015040000000000000100000000384040000000000010000000058404000000104101000000000000000000000000000000000484040000000000000000000000004000000000000000000000000000000000e100
  | 8, 2 => 0x2101000000000000000000000000000000000000000000000121010000000000000000000016101000000000000000000000000000000000000000000000000010000000300404000000000000000000000000000000000000100000000000000000000000010000000000000000000000000000000000000400000001210000000000384000000000000000000000200404000000000001000000031040400000000000000000000000000000000141010000000000004000000012100
  | 8, 3 => 0x184040000000c81010000000048400000000000001000000000000400000000000000000000000040000000000000000000000004000000000000000000000000400000000000100000003004000000000801010000000000000000000000000000000000000400000000e1000000000300400000000000001000000005040400000000000000000003204000000000000010000000000000000000000001000000000000000000000000100000000000040000000000000000000320400000000000001
  | 8, 4 => 0x3104040000000061000000000038404000000000000000000000000400000000000100000004104000000000000000000000320404000000000001000000000000400000000000000000004104000000000000010000000000000000000000001000000000000000000000a1000000000000000000000000001000000000000400000000e100000000010440400000000a101000000031040400000000000200000000000000000000000010000000038404000000006100
  | 8, 5 => 0x400000000a10000000000000000000000000010000000000000000000000001000000000000400000000a100000000000000000000000000100000000084000000000000000000000058404000000080101000000000000400000000000000000000000040000000021000000000000000000000000000000000005040400000000000000000000384000000000000010000000000000000000000000000000000000000000008010000000000084040000000121000000000000000000000000000
  | 8, 6 => 0x100000000584000000000000020000000000000000000054100000000000000000000000000100000000000040000000121010000000150400000000000001000000002840400000000000000000000000040000000c4101000000000000400000000610100000000000000000000c010000000000000000000000c810100000000000000000000121000000000000004000000000002000000000000400000000000000000000000040000000021010000000000000000000000001
  | 8, 7 => 0xc81010000000000000000000000002000000000000000000000000100000000084000000000000000000000000000000000000001000000000000000000001610100000000000000000000000010000000000000000000000001000000030040000000000000100000000084040000000000000000000000000000000000000000000030040400000000000100000000284040000000c8100000000000000000000000000000000000484000000000161000000000018404000000000000
  | 8, 8 => 0x4000000002101000000000000400000001410100000000000040000000c81000000000320404000000000000000000000000400000000000000000000000080000000000010000000000004000000000000000000010440400000000000100000000000040000000000000000000048404000000054100000000041040000000000a10100000000000040000000000010000000000000000000016101000000001840400000000000000000000000000000000c41010000000000000000000000000
  | 8, 9 => 0x1840400000000000100000000000000000000000000000000000004000000000001000000030040400000000000000000000000040000001041000000000000004000000000000000000000000000000000000100000000584040000000000000000000000004000000000000000000010440400000000000100000000284000000000c010100000000384040000000000010000000300400000000016100000000000840000000000000000000000000000000000000010000000000004000000080101
  | 8, 10 => 0x10000000000004000000012101000000000000400000000000000000000000000000000000000000000000000000000041101000000003840000000000000000000000000040000000000010000000000000000000016100000000000000400000000e1000000000000000000000000001000000030040000000010410000000000000000000000061000000000000000000000000000000000015040000000000a10100000000000040000000061000000000320400000000000001
  | 8, 11 => 0x310404000000000000000000002840400000000000100000000000000000000000000000000320404000000000000000000000000000000000000000000000000000000000161010000000000000000000000000000000010440400000000000100000000384040000000000010000000300400000000000001000000030040400000000a1000000000000000000000000000000000000000000000000000000000000000040000000c810000000000000000000000000000000000008400000000000000
  | 8, 12 => 0x40000000c0101000000000000000000000000100000000484040000000c01000000000000000000000000000000000000000400000000000000000001044040000000021010000000000000000000104100000000002840000000001610000000000000040000000000000000000048400000000000000000000000840000000005410000000000484000000000c0100000000000000000000010c101000000000000000000000e10100000003204000000000061000000000000000000000000000
  | 8, 13 => 0x4000000000001000000031040400000000610100000000184040000000000010000000000004000000012101000000005840000000000000000000000000000000000000000000000000008000000000001000000002840000000008010100000004104000000000000010000000038404000000000000000000000000000000001410100000000000000000000021000000000000000000000000000
  | 9, 0 => 0x1000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000100000000000040000000000010000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 50 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 210 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 210 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1361 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1360 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1361 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672)))))) (range_split (range_split (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752))) (range_split (range_split z6_768 z6_784) (range_split z6_800 (range_split z6_816 z6_832)))) (range_split (range_split (range_split z6_848 z6_864) (range_split z6_880 (range_split z6_896 z6_912))) (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split z6_976 (range_split z6_992 z6_1008))))) (range_split (range_split (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088))) (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split z6_1152 (range_split z6_1168 z6_1184)))) (range_split (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264))) (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360)))))))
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
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2912 : ∀ i, 2912 ≤ i → i < 2928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2928 : ∀ i, 2928 ≤ i → i < 2944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2944 : ∀ i, 2944 ≤ i → i < 2948 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 2944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2948 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split z7_1600 (range_split z7_1616 z7_1632)))) (range_split (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split z7_1696 (range_split z7_1712 z7_1728))) (range_split (range_split z7_1744 (range_split z7_1760 z7_1776)) (range_split z7_1792 (range_split z7_1808 z7_1824))))) (range_split (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))) (range_split (range_split z7_1920 (range_split z7_1936 z7_1952)) (range_split z7_1968 (range_split z7_1984 z7_2000)))) (range_split (range_split (range_split z7_2016 (range_split z7_2032 z7_2048)) (range_split z7_2064 (range_split z7_2080 z7_2096))) (range_split (range_split z7_2112 (range_split z7_2128 z7_2144)) (range_split z7_2160 (range_split z7_2176 z7_2192)))))) (range_split (range_split (range_split (range_split (range_split z7_2208 z7_2224) (range_split z7_2240 (range_split z7_2256 z7_2272))) (range_split (range_split z7_2288 (range_split z7_2304 z7_2320)) (range_split z7_2336 (range_split z7_2352 z7_2368)))) (range_split (range_split (range_split z7_2384 (range_split z7_2400 z7_2416)) (range_split z7_2432 (range_split z7_2448 z7_2464))) (range_split (range_split z7_2480 (range_split z7_2496 z7_2512)) (range_split z7_2528 (range_split z7_2544 z7_2560))))) (range_split (range_split (range_split (range_split z7_2576 (range_split z7_2592 z7_2608)) (range_split z7_2624 (range_split z7_2640 z7_2656))) (range_split (range_split z7_2672 (range_split z7_2688 z7_2704)) (range_split z7_2720 (range_split z7_2736 z7_2752)))) (range_split (range_split (range_split z7_2768 (range_split z7_2784 z7_2800)) (range_split z7_2816 (range_split z7_2832 z7_2848))) (range_split (range_split z7_2864 (range_split z7_2880 z7_2896)) (range_split z7_2912 (range_split z7_2928 z7_2944))))))))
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
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1148 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 1136 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1148 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560)))))) (range_split (range_split (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704)))) (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 (range_split z8_832 z8_848))))) (range_split (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 (range_split z8_976 z8_992)))) (range_split (range_split (range_split z8_1008 z8_1024) (range_split z8_1040 z8_1056)) (range_split (range_split z8_1072 z8_1088) (range_split z8_1104 (range_split z8_1120 z8_1136)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (338937256604440720456479323717262901248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100657__k11_aux

theorem PEqualNP.Outside.V_meta_100657__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338937256604440720456479323717262901248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338937256604440720456479323717262901248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100657__k11_aux.upper, PEqualNP.Outside.V_meta_100657__k11_aux.lower⟩
