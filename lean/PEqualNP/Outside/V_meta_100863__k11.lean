import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100863__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffcccccccccc00cc0000000000ffffffffcccccccccc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000f0f0f0f000000000fffffffff0f00000f0f0f0f000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffccccccccfcf0fcf000000000ffffffffccccccccfcf0fcf000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffffffafa0000f0f0f0f000000000fffffffffafa0000f0f0f0f000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffccccccff00cc00ff000000ffffffffffccccccff00cc00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcccccf0f0f0f000000000fffffffffcfcccccf0f0f0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000fff0f0f0ff000000fffffffffff00000fff0f0f0ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffefeccccf0f0f0f000000000fffffffffefeccccf0f0f0f000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffeeccccff00cc00ff000000ffffffffffeeccccff00cc00ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffa0000fff0f0f0ff000000fffffffffffa0000fff0f0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffcccccfff0fcf0ff000000fffffffffffcccccfff0fcf0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffeccccfff0fcf0ff000000fffffffffffeccccfff0fcf0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(2, 66), (10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 66), (64, 96), (72, 74), (72, 104)]
def r1sG : List Nat := [2, 10, 10, 32, 34, 34, 40, 40, 64, 64, 72, 72]
def r2sG : List Nat := [66, 42, 74, 96, 42, 98, 42, 104, 66, 96, 74, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79208460738626, 79311036629600]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

def isoMv_116 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_116 : Lower dom_116 roots_116 goal_116 5 :=
  lower_iso isoMv_116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050, 32, 36)] (by decide +kernel) (by decide +kernel) low_106

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 80, 81)] (by decide +kernel) (by decide +kernel) low_116

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050000, 8, 24)] (by decide +kernel) (by decide +kernel) low_106

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 24), (9, 25), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (32, 96), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (80, 81), (80, 82), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 3, 8, 9, 10, 10, 10, 11, 11, 11, 16, 17, 17, 18, 18, 19, 19, 32, 33, 34, 34, 35, 35, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 50, 50, 51, 51, 64, 64, 65, 65, 65, 72, 72, 72, 73, 73, 73, 80, 80, 80, 80]
def r2sG : List Nat := [66, 67, 24, 25, 26, 42, 74, 27, 43, 75, 24, 25, 81, 26, 82, 27, 83, 96, 97, 42, 98, 43, 99, 42, 56, 104, 43, 57, 105, 56, 112, 57, 113, 58, 114, 59, 115, 66, 96, 67, 81, 97, 74, 88, 104, 75, 89, 105, 81, 82, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45128452950570, 80483581040721, 79380276273474, 12315019712554]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd717d1f4739f5dad41e4e9c037f61ac420203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0ac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00f000f000f000f000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xa5436269543606546280654736065432106
  | 7, 0, 0 => 0x5436206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff999fe59bfe0001e0079e3f30001ffffe0000f001fe001fc000fc001f8003fc0e3999c659b8afffe1ff861c0cfffe000000000
  | 0, 1 => 0x1fffffffff0e39fffff9b8af03ffe07ffc03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5ff9bbfedbffe224be04f9e3f38925ffffe0120f491fe901fc9c4fc0abfa8affc1e3999c659b8addb41fb061c0cffff552575243
  | 0, 1 => 0xaada8adbc9f3dfffff9baab03f540575003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x86d829fa
  | 6, 0 => 0xdf0605d7cd1a0691b25c85777dacd9be60d528e8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x17
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 80, 81)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(2, 66), (4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 42), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 42), (34, 98), (40, 42), (40, 44), (40, 56), (40, 104), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 66), (64, 96), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 34, 34, 34, 40, 40, 40, 40, 48, 48, 48, 50, 50, 50, 64, 64, 68, 68, 68, 72, 72, 72, 76, 76, 76, 80, 80, 80, 80]
def r2sG : List Nat := [66, 36, 38, 70, 24, 26, 42, 74, 28, 44, 30, 46, 78, 24, 26, 82, 28, 52, 84, 30, 54, 86, 36, 96, 38, 42, 98, 42, 44, 56, 104, 52, 56, 112, 54, 58, 114, 66, 96, 70, 84, 100, 74, 88, 104, 78, 92, 108, 82, 84, 88, 112]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83657612204116, 44041874056234, 83778979782692, 55036082395178, 44196559984682, 37410514687012]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 12
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd53f521eadb1ba19abe7c39293a27af190c14e078870eb764900c2cb365b98902f228575233de51b0794ed700114de3f
  | 7, 0 => 0xef1d8f74c9dcc0d1c4b9451aafb03a389f0900429629d1cc7435522363fab46e635d6ed14900c2cb44996c4834e3af2317d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000044444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000
  | 0, 1 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000155555555414141414141414141414140282828282828282828282828282828280000000555555550000000055555555aaaaaaaaaaaaaaaa0000000000000000015401540154015401540154015401540002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 0, 2 => 0x155555555555555555401540154015402aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550aaaaaaaaaaaaaaaaaaaa0000aaaa000155555401555554015555540155555402a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x3882a4ad8e31192b6410620b18ef1882b63906e0ad8e4199ab641c831058831198b641c820a990718829641c831198a4188206
  | 7, 0, 0 => 0x7188295b00e4185ab641c831056e720c41581ce4b0c415bd4e41882b7392831056e7990620adcf220c415b810720c416390711056e5390620adce41c0415b80e41882b6
  | 8, 0, 0 => 0xe41882b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffc00000fffe3f8c72312fffffffc00000f001f803fe0000fc0078001ff00e380003f1f0e0001c0738dced0000000000000
  | 0, 1 => 0xf001f803fe0000e380003f1f0ef1c7fffc0e0f1fffe0003ffffffffe000000000f03ff87ffe00f0ffe07fc01fff0001fffffffff
  | 0, 2 => 0xfffe078001ff00e39fffff1f0e0ff80783f1ffefffff803fe000ffc1ff83ffff00e39c073fdfeffffe0003f1f0e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8925fffd20a46edb43f0c72312ffffffff69acff491fa03fe5304fc097a097ff02e384917f1f0e124bc0f38dced8925244800000
  | 0, 1 => 0xfdb5fe4bfe530af3d6d5ff1f0ed1c7b6e80e0f176da0002df5b9ffff244a49089b03f685f6800f0b6e05fc01acf0000dbb5b6f76
  | 0, 2 => 0xffffb7eadfff9af3dfffff1f4e6ff8dfb7f7ffefffffe4bff5b9ffd1ffa3ffff03e7bc9f7fdfefffff6d5ff9f8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 6 => 15
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74cbfa0de6c9dcc0d1b07a5041a419e3218329b9df74da41bc721a0e6b6806fd8b66e4770a47d0e34d20b6c2f51f376cbd17bcb80914e06d24
  | 7, 0 => 0xa6db65159eb586be6b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699183a16db112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd422232170a
  | 7, 0 => 0x5949232a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 5 => checkCutEntry dom_116 roots_116 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (40, 42), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 74), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 81), (80, 82), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 40, 41, 41, 41, 41, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 65, 68, 68, 68, 69, 69, 69, 72, 72, 72, 73, 73, 73, 76, 76, 76, 77, 77, 77, 80, 80, 80, 80, 80]
def r2sG : List Nat := [66, 67, 36, 37, 38, 70, 39, 71, 24, 25, 26, 42, 74, 27, 43, 75, 28, 44, 29, 45, 30, 46, 78, 31, 47, 79, 24, 25, 81, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 96, 37, 97, 38, 42, 98, 39, 43, 99, 42, 44, 56, 104, 43, 45, 57, 105, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 66, 96, 67, 81, 97, 70, 84, 100, 71, 85, 101, 74, 88, 104, 75, 89, 105, 78, 92, 108, 79, 93, 109, 81, 82, 84, 88, 112]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [56139905115178, 84727510491202, 88292332935252, 84761435576401, 53967611781156, 45300366579754, 83777888134496, 84882132834385, 88060574442580, 37410514687012, 45145699402282, 79380276273474, 88180363764848, 55036099238186, 45410943386208, 84882786377764, 75897061780034, 76085602167392, 12314058957866, 11210252166186, 83623703961922, 45145697690666, 56140867064868, 74861974202946]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 105
  | 7 => 751
  | 8 => 536
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x96ba33f8943a00cc930748218cdb9e19872b4a828663cd8c83a23af97e5a35e57cedcac67c78adc878aeb1e6789afcba75fb8f0572800a8c721c5fa4720da31a6642c81d65f1e3e562261fb261a8e2ee61065e8d5fa8e1ee5d54dc6b5b8c226b594311d458a7c04d5730dc3751a26e80505119d74e629fe14be347d44afe4458493464f148599ce047f800f2478f415142fb352c3c6aacd03a70486739f66c5637738fb73701c371351868d6343b4e01336ec9d7319fc5e02f8f9a762da9c48b2d0b17eb2be4a78b292163b725084e8d23a08c9b1bbef4701ad9329917f6bf5a152dae9a13e001bf09b857060513977f04741fbf0451184902ec52fb0134681e
  | 6, 1 => 0xfebe455cef422d6becd0168bebc75e12ea77d4fee704dad0e59fc452e3f04649e0fa35e6dff9b114dfe4a5fddf4548b4dbe594d2d6ef451bd58ea666d041f235ce0f74d9cb79fc85c529e63ac453d5f1c405e489c26e164cc1485d1dc0d5dfb7beecb552bee53df8bda66f66ba243dc3b96108cfb1c02771b17cad53b14419bcb05efe73af55e4faacb5683daa8d92eaa8540746a5542e77a2a45512a0d014fd9773462e
  | 7, 0 => 0x131c28821247350612378f8011bc4585116886d5115b7150113ef71310f0ded710d0e74110c2f5051091d7ea107ee1450fa5fd120f6004aa0f4c529b0e9ae28d0e657e930e3a65150e262e370e150fb00dd129210d683f020c110c300ba052fb0b85f5980b37ca880ac3c2f00a5fd68b0a35e04f0a15f3e709e8b8d709e815d909cbe13e09873cba0929abb708b11dd40891d3ec087b508f08496d1807b3f6a5076cf04a07392e7e0703f3cf06a874ac05b0d54a05a0570105356f3f049c212e045ad59203b4ae7b032ae22402d6b59702c0323a027217340217f6ea018444850173efe301701e9d01520e140151c7990127e6140104198300ed565700a61875
  | 7, 1 => 0x25fe02b425b64e9e2559c8a32525f79c251ff9a0246cacb8245a8f772409cb5223daaaca234d7525233bb5892335644722ee6797227764612264a4d9222e29c82192358f21743e4920ae55401ffdbfd21fb56d7a1fb278471f951b0b1f83d1e61f5c86281f0ebbb21f051b731e40eba91e22fe391e15127d1e107f421d9c75821cbc460c1c98c68b1c71e4881c2ddfdb1c2ac9171c270ef51bd7173a1b6ff8e11a3cd7d119a027c118f07d3e18d90b4118b82046188ddd571885cd54185335d217f2add517dcf0d8179f56e01779615f175f864b175e0d311749637516f4d72516d2a805162664671622a10b15e1007b158ea45c15611b6713fdc177133f340b
  | 7, 2 => 0x390150a338fb62d737754f5e37738fb73752719f372418d3365c1b0336269e4a3601a232353188ad3504a78034126f5e33a2557d33754981332fb37b3315346132f95b23328181fc323d584731d099fe31932a86318250eb315b24cc30c18748307d7e7c304603d9300cc5472f6a5a242f54374e2f3605002f3496002ee83a8a2ea2529b2e62bb862e5488252de1a7bd2da28bf22cc663a72c8d27402bebff812bd80c312b57f9062af0ac1f2adb17f52a838c2529e3487529c92c4f299da0842904cf2529018c1128e7344628e4f5a428c747de28a985ec289969d028799b522877ab412839bed828115a8227e6ad5c274327e3272ca48626d21f0126041914
  | 7, 3 => 0x4d974eeb4d7ce0cc4d6c88044d191c6d4cafc42b4ca12d4d4b4d97c54afb74aa4a77870c4a50ca294a39303b49ddea4d498c6bec48471d164842a79c483633aa4819dac648171bd14800f8fb47c0e88a47b536f447670017475dfe18472b46ac4702792d46eb99b4459860934588bb0045553f8844ff4dfa4474265b442856a0436df6ca434e2aa442ea6715428bfec14283469f426d23c94234e40241ee1c4e412ec8844128b85840d2088b404389863fedb9963f8ec7693f66c3a93ec585cf3ea2494b3e466f023e0eeced3dff59f23dc122773dbcd7213d6d90453d45f12b3d306db33cf23fa03cbe34743c9a4dfb3c09677a3b6da7023a3f04ee395d73d2
  | 7, 4 => 0x68c8a28a683716da6834ef7c6747949566e94840662b945f654ca8196482279c64271bc16403b65763f6989a63686534630a18df62f2ad8e61e7721761b207b2619bbb0c60c2b5c85fc99ec35f5746985f2e7e875ec709475e0842b65dc02c935d557ca95d378f395c6f06355be1c1aa5bc1c96e5abb34795a9addfb5a5319465a170aed59df87b4593190ac58d2377058af979e57ef206b57b3b76856b3e7e0566de4245596417f54ff352254adaf955452cfc05410e65d53d021ab5392541d5374d844530a146a52fb25a8523ac7af521f59f751bb169f5127d96850da0ef250d1b4cd505c8c7950447e7d4ed1598f4ec1225c4ebf7f264deb255e4dce6082
  | 7, 5 => 0x7ca54b707c8ff06e7c71808a7c5a822b7c09507f7c06d0a07bf4613e7b643d287b3c52347b205a2c79f31e1879decae479bc33b4796f77757923b56e78c5b32378804a33787564597708dc6a76ba0d1d754e146e7548cfc9744c28c073dba243737a60f972dac8d272cd55e772b15712728b6a44727c2282725f7168721be5d971bb686171a4de58713c407e70e52afe70bbaed6708c04e070607915703e3a6a6ff9f4c36f18b6bf6f0d31046f0912c56ed607c66e93a4626dd47e7a6dcc89e26d92bfd56cfe579d6cf638bd6cf2899a6c5f0b096c38ee186c30ddd46bca70646bc2002f6b34f9f16b12ba756b0090816acca3e36a09992e69a3cd406931d896
  | 7, 6 => 0x9191ea2f917a4b4e9162ab09912e894791238f3e9113a2ba8f6d02cd8f5a87fa8f4736618ef38f198ea8c5748ea328cd8dea01ac8dc931fe8d289ce68cadea3e8c85d2718c6025ef8c2d8d838be6761c8bca37bb8b71a47189f3052f898c180c8943d5b0892ffc6e88dc4f8288b31da288a91eb6883da61f880948ff875bae1686953e18867e3c678639a29f861c2e0f859514ce859142d4852758b6848f9194847892e4845e76be8373914583337b9382d337da828287ca827eba5a82649a208255a15a8215a08081c1eef581b2137381a4018581141d2980b062338090e31c806297bd803e2e717f570ff07ebd748f7ea358697e836c017d0d2faf7cff4c06
  | 7, 7 => 0xaa9420a4aa908ed3a9e134e3a9db4af4a92d2baba88f0d86a833fadca7f529a7a7a959eca74ba7daa71f4004a6eefa16a6b7216ca681b707a60106a0a586cc79a56f79faa4dddfcfa4b31deca497090fa49337c9a44775c2a3e62296a3b43106a30fcab5a2d7f20ba2c9a55ca1e98882a1805d3ea0c6f477a0c698b2a05b11ed9fa7d0499f7181e09f5e27cd9e2701e89e176ecb9e0341399d16fe069cfce74e9c8253ef9c5df35e9b92527f9b78c7539b7673659b56ddee9a552cae9a383f6a99867da3994f053598935c5e984822e496e4dc7b96c8486895ffada995519d4a946084ed9402932593cbe0d29329b46892c9bbad9248a434920711b691e919b9
  | 7, 8 => 0xbf57f4fcbd3de92cbcb49530bc7cbc86bc346a2ebc21c0afbbe8989fbbd88bbfbbc3745abb907953bb83c426bb34bab4bace1b3bbacbd0f8b8f8f515b6d3c395b5e996d6b55e57c8b55bb435b54488cab53e23dab5371cfab530286ab50de9bfb50cda0bb4eaa2aab47928f6b3dd09e5b35a91ceb3370593b27c0e72b23aac22b2115aa0b20a6775b2050e1db17cad53b175cb60b13fee63b12eba5eb0273f51afb28417afa095e0af9c5338af78afc3af750a15af52cb6aae322b3fae319715adf88a58ade460c9adcaebecadbbb5eeadadf519ad166f31ad06c62facc2a15dac9d4b7eac82173dac65e7a8ac5bd2c7ac132a3dabd12954ab739c09aad9a13c
  | 7, 9 => 0xd3cffe8dd3bf3db6d39f0defd322fe80d295f810d28a48fcd1e59b74d0dc7e4fd0916c12d045cd86cfe00e55cf765337cf007eb0cee5fbffce4da72fcded4e43cd2dcdf1ccfc7b30ccccd2a2cc8bc1fbcc669e25cc5c9d4fcc446739cbb81a26cbaf31f0cb37e1d1cb214f4fcad384d9ca483f32ca432e3ec9f7080bc945605bc8d006c4c8897a0ac7d6f5bac7adb006c77a0287c7778c84c71ad989c61e73d1c5d810bac5687563c56630fac55a2346c5464492c537b917c5330afec5321e52c5186684c43be9b6c4198dc8c3aba13ac39c7124c37688c2c352c8ffc3246cf4c1dcdf04c1d8c557c1ae50e5c1894602c17e92afc0f11e14bfcc71d9bf6b2bae
  | 7, 10 => 0xedbdd211edb1d2a7ed4a3ecaecc37b31ecb0f16ceca9b022ec0c0acfeb8c765feb0dc16deae07d5bea55b66ae9dfdecfe9d2a346e984d8d0e8b96856e8a85c02e8551ca6e7d97a98e7014dfae6aac222e69d1a69e618b202e5f107d1e5d3c32de5abbc3ae56bc6ade485ba91e475ed45e4205b86e3e5fccbe3e3aaefe3d9d697e3aa4360e2279065e08e32fbe02fe6a6e02ea024e0268d43e01c9ac7dfd7dfabdf75648ade50faa1dda7b50cdd3d3700dd17d239dcc2863adcae06e2dc198727dc08d4c8dbef145fdbb49797db357291db2e107ddb18d9e7dac56bb6daa84752da89dfb6d9ec8cf9d82d9777d6c89731d633f60ad545c405d40d082cd3e17c61
  | 7, 11 => 0xff4bb2c3fee102d9fedb5971fed7e13afe39f8d2fe1ab7c0fdb14dcafcec1601fc792c06fc6db308fc67ec09fc5978d2fbc92630fb48fb2efaa06856fa06cc4ff9b12052f94e73fef8e60afef8d54773f874c9fbf860be5ef85763bff84c5da8f5e99d22f53ae77ef4f61812f4959a9af494a606f48dc47df46e1d1ff44badfaf447d024f3f85725f23e7812f1ee5b8bf06eead0efeb3a30ef80ee1cef63cd83ef55f99ceefe3d26eea4a29dee5d5774ee573222ee0f2c2aedc161b4
  | 8, 0 => 0x22643afd211ed87820e76f1520d53b2f20d44a152073dbac1ee09f861ebe6d631d6cc1251d29cf891cf51ab41ca7503e1c92f1f71c21cf931bcad3701a80a4a91a69146e19056fde179e92531783eafc168f19c1166078f41526407d14e4c63814d87607144d75e413e03d4013b0aa6913741cbf13525e1412f6841612afea601297dbf812621fea12034bf411a74fbc1134d98b10cf47f7105fae6e100673930e5087eb0e1ba54d0dadfa5a0dac57240c5d09e50bfe0a830b0609310a1fa6d609362f25091c8009090539cd072f7f9a0703f3cf06e1b5240681adb4039fa6b5030285c302c61e3b0207384501701e9d0163536b01203cb5011ae94c00672439
  | 8, 1 => 0x41a5e610416b83fa4129e34b411db98440bb7374404bf1993fb6052e3fa2db913ea9d6383e8e344a3e70b6583c72e43a3c47a3c83b6409d33ab903833a9b4ae0394fb8b4392c4c5d38fa1ff638bf936638b598033758d8c136650291351f4ba534a6bbf3348ca9593415ef493380ffa7331bd8e23271372f326090e231fa58a8316461b03158e5f730f8a76830ef0df92eeb9d9e2ecb0af82ecb07db2e8161812e33970b2de250752dc2dfc42d85324f2d3767d92d137bb42c54b4db2b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b28e43b1e28d33cda28c111d327dc96a027b71d742603f20d25eb3ab625cf8ed225050bbd24b7414724582c84
  | 8, 2 => 0x5e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c09abb45be9bf4c5bbbe13e5b5f44915b104e755aec5f875ad63cb15a659f515a4f1bf45a3189ca59f643b959e3bf54595bcad858afec95587c401156d70d6f56bc14ea566fec93555817c95464510053580fea5320374052f4ce4052d7e4e852c74340528778155259d3f651b693ab5193eedc4fd860234ef8d9b44d7b386b4d5b0f1f4d2c78994bda97b44bb054c54b8cf7014b7de2204a80849f48c49ed048812873485d335648262bfc47b97a1f47aeab82479eb2bf4750e8494747e7a84729fcca467d24f3465611ed454ab35b451c491b44e8ce4a44a1f91244542e9c431145a44210a9cf
  | 8, 3 => 0x7761408c7718055976f5200b7656ba3b75ae762f75799391755088bc7546e97a744b2fc673effae773d65445739aba4d736600f472f0848b72ddcc4d71d18b377168e670709f29e0709007b3702538917014b70e700d6a296ffb47d66e9f6f316ddf9bf86ddf391b6d7021b16ba5f3e66aad1ab569c6793a69a020e96990f250694327da6845dcd76734e6cc66a00faf6633c4bb66337e2b65cf86ba65c297b665a3f96a6589e6d0639ff5ea632f3cb562e4a8246256236e6252acaa61c4ca0961ba2ea661aab76f619d587e6176ff93615cecf961437d3a60de9ed75ffebdc45fe8db155fdbcaf95f09e6af5ed814615e7a70745e76f40d5e46c38d5e292997
  | 8, 4 => 0x924c0e4492251e76913ca0a89089b0019016997d8fd5b8278f0439188d7050208d2ca4e58bf9ac1f8b313f378b1197d98a59084f8a31c075887fc3178836d176879fc4ff873a781287229b29869920c38679d8ee863e8dca862c0e7884554d61843c13038379858d8366f5eb8335bccb82b4986e82912c5381a0fddb815e91d780f8674380a4cea980761e00805cdfa18033a9f38028538a7f4e6f717eb1fcf27e64327c7e5546467e439ce07e29b6107dbe67387caee35a7c5b23ec7be224367b6994847b560a617b4f81ea7b34b1e67adff66a7a915ed17a8977857a7d51517a4dbe1a7a4a86af79fcbc3978bbf1df789c2ad67824a817781bbe8877d54625
  | 8, 5 => 0xae97cbcaae42d19aadeac070adb40031ad512624ac857047aba938e9aba72f48ab5143c1aaab0016aa2928b5a8836763a87d0737a7b45779a7451c10a69ea38aa6132c8fa5efcd55a5979a20a53e5d47a4dddfcfa44f8f04a3a5a005a2dc573ea2856c09a22ad984a1f93924a1893cd7a1227608a0580e3aa01ea3699fdffdca9f9d36f59eece7d29e80c2f39e7fde839d99e6009d74f3089d4346a79cf57c319c8471599c702a6a9c5450049b2729919abe4f199a1ae87b99f3538199e605dd999d40fd99563c299953801d9856c76d97c1956c97a08bf09749932f973ed5bb971b78fa9570bdbb94be327a948b205493ef512a93bd7363925af4c59250f5f5
  | 8, 6 => 0xcfe6e6c3cf7e006acee4c0d7ce077de0cdfdc547cd6a2309cd1d64afcd1adb1fccb1442ecb9ed109cb510693caa8a944c9a9074bc954b4f9c93813c2c87414b8c8056c20c74fc98cc665ab70c50d2899c4fea445c4c3a943c4852277c44606acc397ce49c28f7a3bc24a4dcbc2054b3fc1c7c6d9c01f313fbfa849dfbe9151c1bdadf2e6bcfc50b1bcfa3e40bceb6dddbcb08eaabca76cc7bc61b383ba7e2584ba09eb20b8df237ab8a6039ab816bc4ab7f3667ab7687b7fb6e81122b6c71285b655f301b4e46663b4ca53c9b4c678f3b3a73663b36f1e86b3294770b2eae545b2de2e72b2aee19fb270e6dfb1b9b89cb1969067b1835a13af93f7f8af29480e
  | 8, 7 => 0xef463ff4eef0d408ee573222ee43f5cfed529dd5ed4cb68ceb9a0147eb96dffceb6e52dfe8083267e7ab06f8e7919837e6c9add1e6b6c017e6666fb2e5b3348ae591dc4ae5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e2699555e11b01c6e00c7aa9dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469deea97d0ded08536dd2676c2dcae7700db9cc1d4db17a115db1011a3dacbd15ada67937eda3bba91da117184d9997548d980a4dad92f797bd8bf007fd76b586dd7575791d744e4e4d64c5e49d6324223d5a17579d56e1b5dd553ab03d4a2d4acd4950c5cd46d5c29d3e96be5d395ba5ad303e22ad220727dd1d1994cd157a9bfd134612b
  | 8, 8 => 0xfeda9194fea82cddfe27bbcafe1aa226fd95197efcfd74c7fc53be82fbd7cab9fa3b72c5f9eda84ff88aecd1f855826cf8213c27f7e6fda7f7705476f5d284e5f4e5aef1f4abbd70f2d80fa1f1551f9cf0ca0198f062e301efd70c9eefa22a00
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c2f82f95b777c4cfb398956eb34acaf8aa83b7faaa179779a4f402a5904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfefeccccfefeccccfefeccccfefeccccfffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fffffffffafafafaf0f0f0f0f0f0f0f033333333333333333333333333333333ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffaaffaaff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc00000000ffffffff00000000ffffffff
  | 0, 2 => 0xfefefefefefefefef0f0f0f0f0f0f0f0ff00ff0000ff00ffff00ff0000ff00ff0000000000000000ffffffffffffffffffeeccccffeeccccffeeccccffeeccccfffafffafffafffaff00ff00ff00ff00fafafffffafafffff0f0f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 3 => 0x55005500ff00ff00ff00ffffeeffeeffeeffeeff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffffffffffff0000ffffcccceeeeccccffffcccceeeeccccfffffffffefefefef0f0f0f0f0f0f0f0ffffffffeeee0000ffffffffeeee0000ffffccccffffccccffffccccffffcccc
  | 0, 4 => 0xf0f0f0f0fffafffaf0f0f0f0fffafffafffefffefffefffeff00ff00ff00ff00ffff0000ffff00000000ffff0000ffffffffffffffffffffff00ff00ff00ff00ffaaffaaffaaffaa0000000000000000fffa0000fffa0000fffa0000fffa0000eeee0000eeee0000eeee0000eeee000000003333000033330000333300003333
  | 0, 5 => 0xff00ff00ff00ff00000000ffffffffffffffff00000000eeeecccceeeeccccffffccccffffcccc0101333301013333010133330101333300000000000000000f0f0f0f0f0f0f0ffafafafafafafafa0000000000000000ffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00
  | 0, 6 => 0xffff0000ffff0000ff000000ff000000fffffffffafafafa0000000000000000ffffffffffaaffaa0000000000000000fffafffafffafffaf0f0f0f0f0f0f0f0cccc3333cccc3333cccc3333cccc3333ffaaffffffaaffffff00ff00ff00ff0000000000050505050f0f0f0f0f0f0f0fffffffffffeeffeeff00ff00ff00ff00
  | 0, 7 => 0x50005000500050f0f0f0f0f0f0f0ffffffffffffafffaf0f0f0f0f0f0f0f0ffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccccc00cc00cc00cc0000003333111133330000333311113333fefefefefefefefe0000000000000000f0f0f0f0fefefefef0f0f0f0fefefefeffff00000000ffffffff00000000ffff
  | 0, 8 => 0xffffffff00000000f0f0f0f000000000f0f0f0f0fffffffff0f0f0f0ffffffff00000000fafafafa00000000fafafafafffffffffafafafaffffffff00000000ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333fffafffafffafffa000000000000000001010101010101010f0f0f0f0f0f0f0f
  | 0, 9 => 0x5050505050505050505050505050505ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000fffffffffffffffffffafffaff00ff00ff00ff00cccccccc33333333cccccccc33333333fffffffffefefefe0000000000000000000500050005000500ff00ff00ff00fffafafafafafafafafafafafafafafafa
  | 0, 10 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000003333333300000000ffffffffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeee
  | 0, 11 => 0xfffffffffafafafafafafafafafafafaaaaaffffaaaaffffaaaaffffaaaaffffffffffffeeeeeeeeffffffffaaaaaaaaaaaa0000aaaa0000ffff0000ffff0000ff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff000000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 0, 12 => 0x5555555500000000555555550000cccc0000cccc0000cccc0000ccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaffff0000aaaa0000ffff0000aaaa0000ffffccccffff0000ffffccccffff0000fffafffafffafffaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 0, 13 => 0xfffffffffafafafafffffffffafafafafff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaaaaaaaaaaaaffffaaaaaaaaaaaafcfcfcfc00000000fcfcfcfc000000000000000055555555ffffffffffffffffffffccccffffccccffff0000ffff0000ffffffffccccccccffffffff00000000ccccccccccccccccccccccccffffffff
  | 0, 14 => 0xffffccccccccccccffffcccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffff000000000000000000000000
  | 0, 15 => 0xffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffff00000000000000000000cccccccccccccccccccccccc00000000ffffffffeeeeeeeeccccccccccccccccff00ffffff00ffffff00ff00ff00ff00eeeeeeeeeeeeeeee0000000000000000ffffeeeeeeeeeeeeffffeeeeeeeeeeee
  | 1, 0 => 0xfffffffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaa0505050505050505000000000000000001010101010101010101010101010101
  | 1, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000fefefefefefefefefafafafafafafafaffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fffafffafffafffafffafffafffafffaffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 1, 2 => 0xffaaffaaffaaffaafffffffffffffffffffffffffff0fff0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaacccccccc00000000cccccccc00000000ffccffccffccffccff00ff00ff00ff00fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffff00000000ffff000000000000
  | 1, 3 => 0x550055005500550055005500550055ffeeffeeffeeffeeffeeffeeffeeffeeffff000000000000ffff000000000000ffffffffffff0000ffffccccffff0000ffffff00ffffff00ff00ff00ff00ff0000050005000500050005000500050005fffafffafafafafafffafffafafafafaffffffffeeaaeeaaffffffffeeaaeeaa
  | 1, 4 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000fffffffffafafafaaaaaaaaaaaaaaaaafffafffafffafffafafafafafafafafaccccccccccccccccffffccccffffccccffffffffffaaffaaffaaffaaffaaffaafff0fff0fff0fff0f0f0f0f0f0f0f0f0fafafafafafafafaffffffffffffffff
  | 1, 5 => 0x33333333222222223333333322222222eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa030f030f030f030f030f030f030f030faaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaa00003333000033330000ffff0000ffffffccccccffccccccffccccccffccccccffffffffeeeeeeeeffffffff00000000
  | 1, 6 => 0xeeeeeeeeeeeeeeeeffffffffffffffff0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffffaa0000ffffffffffaa0000ffffccccffffcccc0000000000000000fefafefafefafefafefafefafefafefa
  | 1, 7 => 0xffff000000000000ffff0000fffffffffffafffafffffffffffafffaaaaaaaaaaaaaaaaaaaffaaffaaffaafffefefefefefefefefefefefefefefefe000000000f0f0f0f0f0f0f0f0f0f0f0faaaaffffaaaaffff0000000000000000ff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 8 => 0xcccc0000cccc0000cccc0000cccc0000fffcfffcfffcfffcff00ff00ff00ff00ff000000ffff0000ff000000ffff0000ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffaaaaaaaaaaffffffaaaaaaaaaaffffffffff000000ffffffffff000000ffff0000ffffffffffff0000ffffffff
  | 1, 9 => 0xffffffffffffffffcccccccc00000000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffccffccff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaa00000000555555555555555555555555000000000000ffff0000ffff0000ffff
  | 1, 10 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff5532323232323232323232323232323232000000001111111100000000111111110000000000000000ff00ff00ff00ff00cccccccccccccccc0000000000000000
  | 1, 11 => 0xffffff0000000000ffffff000f000f000f000f0f0f0f0f0f0f0f0f00ff00ff00aa00aa00ff00ff00aa00aaf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaa11111111111111111111111111111111ffffffffcccc0000ffffffffcccc0000ccffccffccccccccccffccffcccccccc
  | 1, 12 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffffffeeeeeeee0000000000000000ccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccff000000ff000000ffffffffffffffffffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffff000000ff00000000000000000000003333333333333333
  | 1, 13 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffffcfcffff0000fffffcfcffff0000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 14 => 0xffff00ffffff0000ffff00ffffff000000003333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaaffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc88888888ccccccccffffffff00000000fffffffffffffffffff0fff0ff00ff00ff00ff00ffffffffff00ff00fff0fff0ff00ff00
  | 1, 15 => 0xffff0000ffff0000ffffffaaffaaffaaffffffaaffaaffaa03030303030303030f0f0f0f0f0f0f0fffffffffff00ff000000000000000000ffffffffffffccccffff0000ffff0000ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaa
  | 2, 0 => 0xccccccccddddddddccccccccddddddddffffffffccccccccfcfcfcfcccccccccffff0000ffff0000ffff00ffffff00fffffffffff0f0f0f0fffffffff0f0f0f0000033330000ffff000033330000ffffffffffffffff0000ffffffff00000000ffffffffffff0000fffff0f0ffff0000ffff0000ffff0000ffffffffffffffff
  | 2, 1 => 0xffffffffffffffffff00ff0000000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff00fa00fa00fa00fa00fa00fa00fa00faffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffff00000000ff00ff0000000000ffffffffffaaaaaaffffffffffaaaaaafff0fff0fff0fff0fff0fff0fff0fff000000000ffaaffaa00000000ffaaffaa
  | 2, 2 => 0x5500550000000000550055ffffccccaaaa8888ffffccccaaaa8888fefefefeaaaaaaaafefefefeaaaaaaaaffffffffcccccccc0000000000000000fffefffefffefffefffefffefffefffeaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550055005500550000000000000000f0f00000f0f00000f0f0f0f0f0f0f0f0
  | 2, 3 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffeeeeaaaaffffffffeeeeaaaaffffeeeeaaaaaaaaffffeeeeaaaaaaaaf0f0f0f0fff0fff0f0f0f0f0fff0fff000000000555555550000000000000000
  | 2, 4 => 0xfffffffffafa0000fffffffffafa0000ffffccccffffccccccccccccccccccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeefffffffffcfcfcfcf0f0f0f0f0f0f0f0fefefefefafafafafefefefefafafafaffffffffffaaffaaffffffff00000000fffaff00fffaff00fffaff00fffaff00000000ff000000ff000000ff000000ff
  | 2, 5 => 0xff00ff33ff00ff33ff00ff33ff00ff3300000000eeeeeeee00000000eeeeeeeeff000000ffffffffff000000ffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcccccccc88888888cccccccc88888888ffffffffccccccccffffccccccccccccff00ff00ff00ff00ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 6 => 0xffffffffaaaaaaaaffff0000aaaa0000000000000000000000ffffff00fffffffff0fff0fff0fff00000000000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000ffffffffaaaaaaaaffffaaaaaaaaaaaa00000000050505050000000005050505f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 2, 8 => 0xffffffffffffffffcc00cc00cc00cc0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff00ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 2, 9 => 0xff00ff00ff00aa00ff00ff00ff00aa00ffffff00ffaaff00ffffff00ffaaff00fefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaafffffffffefefefefffffffffefefefefefefefefefefefecccccccccccccccc00000000333333333333333333333333
  | 2, 10 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffffffff00000000cccccccc00000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fff0fff000000000fff0fff000000000
  | 2, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f0000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff0000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff00ff00ff00ff00ffffffffffeeffeeffffffffffeeffee
  | 2, 12 => 0xfffffffffff0fff0fffffffffff0fff03333000033330000333300003333000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f033333333000000003333333300000000f0f0f0f0f0f0f0f0ffffffffffffffff000f000f000f000f000f000f000f000f
  | 2, 13 => 0xff000000ff000000ff000000ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffcccc03030303030303030303030303030303fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffcc
  | 2, 14 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffffffaaffffffaaffffffaaffffffaaffffff00ffffff00000000000000000033333333333333330000000000000000ffffffffffffffffcccc0000cccc0000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 15 => 0xffffff00ff00ff00ffffff00ff00ff00fffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc00fffffffffffffffffafafafafafafafa
  | 3, 0 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000ffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0
  | 3, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x281014090f80180a040f0243a0060e01436030500180a0401868120060c81430030500180a030b824220060a8140803010258081605024180060a8140814018298081305024100060280c24090880180a04010242000607810060e068318080b05024100060281006070300180a040180802006
  | 6, 0, 1 => 0xa81444030502581e2914028120c60200c4e090400180a1b0202820006028104c0a0480180a0405808120060200c2e090400180a24050242223602810160a0480180a0305024182560781408030102580a04120243a2360288814090800180a1e050242200602888060a0080180a030508440006
  | 6, 0, 2 => 0x281006091880180a0418028120060281014091788d82a050200c0e0a607810500a0683180a0301024220060a81436040182980a04018481200617010060a048318082405024102360a8145a040182980a0409818120060207814090400180a040182858006028100e0a0800180a0401824562a6
  | 6, 0, 3 => 0x2810260a0080180a0401818123a60200c72090400187003050241800602810160a0080180a241b82812236028100606048d980803010241000602810480a048d582a050200c6809602050060a0400180a03050cc18006028100c09080a980a320502422006028100606008a982a050c00c14216
  | 6, 0, 4 => 0x781006482382580803230248a0062201408030302580a04050241843602810060a0610980a04018081200602810480a0490582a050204c14096028100609200018440305024100060281006091f80180a04018f812006028f46e0a1e00180a0401828760060a814080b0502580a040a09014006
  | 6, 0, 5 => 0x200c68090400180a04058243a0060200c14090613580a0426028120060a81408030b8258300305084100060281006060490580a180200c2e00602888480a0480180803038281000602810640a04801808030512c1800602810060a0492980a031a024220060d810060a0400180a040502492006
  | 6, 0, 6 => 0xa04120d0120060200c0c09040a982a050207814096078a4060e0483180a2201818120060293814090600180a0b050242200602860081e05001838050a00c14006
  | 7, 0, 0 => 0x14085b048303a0070015c0a0401828780070001408480302420007000140824048303a5a700014085304874200070001408032411c120070015c0a5901828125870015c060a04844100070001408030515812007000140828050241800700154a80401828180070001406370514c1200700010060a04830a400700014060a2882422007001400a04018243a007000540a0401828124f7
  | 7, 0, 1 => 0x700a64018281200700014c603240281200700014080305024c4007000000a18018284200600014480a04830225a70001414530484022007000540a041e89014097000540a0401984120c700014082405024c00070001408032f828120070001408030503418007001400a030502422007000540a0401828125e7001740a040182812007000540a042e00c1409700014060a2980422007
  | 7, 0, 2 => 0x15408033602818007000540a0401838120c7001ac0a04018281200700014120c0e840220070001408030b82812007000143604018281200700014d403048303a007000140803048740023700174d2040182812007000140803051a01800700014080304874ce00700014060a29844cc00700014060c008742200700014b60a048302200700010060a0499410007000147a030487422007
  | 7, 0, 3 => 0xa04018d012006001cc0a040182802007001a40803048303a00700014080303828120070015c0a04058281200700014060a048440023700014080339024180070015c0a29018281200700014080303024187170003c08033082418707001540a63018281800700014060a04844ce0070001430040194c3a007001bc0a040182802007000540a043700c120c7000540a6d0200c14097
  | 7, 0, 4 => 0x1a4060a04830220070001408740502420007000540a0401828f80c7000140803051ec120070003c080324028127070000c14092f044100070003c0803070241870700014f40a04830220070001430040182800797001cc0a04050242000700014f0770200c1400700014080304830ec00700014060a049d4220070001430030514c220070001408033a02802007001bc0a040502420007
  | 7, 0, 5 => 0x14088a448303a0070015c0a0401a20120070021c1e0401828120c70001408030302418867000140803429201200700014083d1202878007000140884048303a007001a408030520c1800700014088201828120070001408030502400817000540a04019200c097000140803050250000700010060a04820007f700010fc030502410007000540a040194c121d700014b20305024187d7
  | 7, 0, 6 => 0x15080a04830220070015c0a0449028120070003c0803051f0187070000c900a048441000700010060a2882410007000540a04018281279700014069104830220070007120030502418007000140803478300200700014083d01a3c120070001408034702812007000540a030514c12117000540a044680c140970015c0a0401a30120070003c08030511c120c700014088b1202812007
  | 7, 0, 7 => 0x25c0a0401828120070003c083d018281270700140080305024100070001408034b02418007002542a050200c121d7002500a04018281200700014086401828020070015c0a041402812007000540a03048303a11700010060a298041000700014088f0483020007001540a0401a1418007001540803498303a00700015140a4483022007000000a0401818122a60001408032402878007
  | 7, 0, 8 => 0x54de050200c14097000713a5b050241800700010060c0087410007000153803050241800700010b60a048301000700154060a4983022007000107a0304874100070003c0a0401838120c700014083d4d8281200700014086405024200070001408030502534007000140899018281200700010480a04830105a70001014530484010007002600a0401828120070003c08030503002707
  | 7, 0, 9 => 0xc140c008441000700014080a04840002a7000f4060a0484410007000540a0401828129f7000540a04019d01409700010120c0e84010007000140803472441200700054e6050200c1409700014089e018243a0070000c6e0a048301000700014305901828a6007002542a05018281211700014080305004002a70003c080a04830207070015c0a0405004200070015c0a04018281a007
  | 7, 0, 10 => 0x15c0a770200c1400700028120c08044100070001408035202812007000540a6301828120c7000153c030502422007000540aa30200c140c70001408a2140281200700014080a048305e5a7001a8060a04830100070015c0a0401a841200700010060a04820002370001452032402812007000145203070241800700014b2030503002587002802a050200c1409700014b23d0182812587
  | 7, 0, 11 => 0x540a0401a3c120c7000140803050255e00700014080304ab83a007000000a04058281200600014087e1202812007000140803048315a0070001408030502558007000140803050255600700014060a04831540070015c0a045480c14007002a00a0401828120070006008030514c100070029c08a6048303a007000140803050254a0070003c0a04019200c09700014b20a0483020587
  | 7, 0, 12 => 0x2dc2a050200c1409700010069104830100070001452030503002007000540a043200c1409700014523d0182812007000140803048316c007002d5680a0483010007000540a04018296609700014060a04ab8220070005408030514c12087002c80a04018281200700014088b0181812007000140803050240036700014b2030502418b1700014080358028120070029d4c0a0483022007
  | 7, 0, 13 => 0x54ae050202812107000140803050257a0070001406bc0502422007000540803048303a08700014082824028120070001408280702418007000140803048317600700014520a04830200070001408033094c1200700011140a44830100070001408030502400ba700011080a0483010007000140892240281200700054ae050200c140170001408b90502418007000140803052e012007
  | 7, 0, 14 => 0x1006482302410007000140803240281a0070001408030703418007000700aa901828180070001408030714c12007000118803050241000700014083d120243a00700010060a6182410007000000a04098281200600015840401828120070030408240502418007000700a77018281800700300060a048317e007002f80a040182812007000540a0401a14120c7000540a0401828122a7
  | 7, 0, 15 => 0x14080a04831980070032c2a050200c140970001408036502812007000147a24050242200700014060a638304000700014080305024003a7000140803050259200700014060a0483190007000540a0401828780c70015c0a18018298e0070001408c605024180070000d8a0a0483010007002542a04018281208700054060a048302208700014084805004200070001408032f83812007
  | 7, 1, 0 => 0x1408d4018281200700014060e048302200700014080305005a600700014080305025a4007000540a041eb44140970001408030102812007000140828050300200700014083d140281200700014080301024007f70015c0a040182906d07000113c0305024100070001408240502400237028100648050259e0080001408032428412007001cc0a0467028120070001408cd0502418007
  | 7, 1, 1 => 0x14080305025ba0070001006dc0483010007000540adb0200c1409700014300401829b4007003640a18018281800700010060a1082410007000540a2901828120c70001408033e0303a00700014083d018281a007000140803053601800700014483705024185a700014080307025ae0070001408030502400357000540a0401829ac09700015aa04018281200700070ae9d0182812007
  | 7, 1, 2 => 0x1006bc05024100070003c5203050241870700014ee041e80c1400700014300449028180070001006e105024180870001408030487400797000540a0401920140170001406480302422007000140653048742200700014088d018243a00700014060a3e0302200700010060a04ab81000700014080305031c0d0700010060a04831be00700014080a068302000700014080304831bc007
  | 7, 1, 3 => 0x14087a0502418007000540a0449028120c70038c0a0401828120c700014080a04b5c20007002540a0405024200070001408c41202812007000151622018281200700014060a048440079700010060a0493c1000700014080305025c400700014ee0405030200070001408030535c02007002540a040182802007000151a030502422007000540a042402812107000540a040182812da7
  | 7, 1, 4 => 0xa040185c1200600010060a04ba810007000140803048753e00700010060a04831d2707000540a041e80c1401700014d403740281800700014080305025ce007000107a2405024100070001408030502400e6700010066104830100070001408030539418007001cc0a04018243a007000540a0414028120c700010060a720301000700014f004018281200700010060a0497810007
  | 7, 1, 5 => 0x10060e04830100070001408f0050241800700014080305025de00700014c603048303a007001cc0a030502422007000540a040503002107000540a04018281a0c7000540a041e828121070001408030502400ee700140aa04018292600700014060a04831da00700014089e12028120070001408032402906d0700014080305025d8007001bc0a03050242200700015d6030502418007
  | 7, 1, 6 => 0x14080305031ec0070001408f50182812007000540a0401a84120c700014300442028a600700014080305025e800700014083d050245e0070015c0a0401829e60070003c0828050241870700010060a04831e40070001408f1050241800700010dc03048301000700014060a04a7c22007001100a0401828120070001408034794c12007001a408037402818007001b408030502410007
  | 7, 1, 7 => 0x15f603050241800700304ae0401828120070001006480302410007000140803598243a0070001408037d028120070001006530487410007000540a045480c140c700010060a048208a007000140803241181200700010060a3e0301000700014080305031f2007003e00a040182812007000540a770200c140c70003c080305034187070003c08030514c1270700015ee030502418007
  | 7, 1, 8 => 0x14b2030514c1258700014060a59824220070000c1453048441000700014088b0182802007000111a0305024100070015c0a031b82812007000713a03050300200700015fc040182812007000713a3d018281200700014080304831fa0070001408240502418fc70003c0803048303a7070015c0a04018043a0070015c0a042d82812007000540a040182812d770015c0a0412028125a7
  | 7, 1, 9 => 0x14060a04832060070003c080305034180070015c0a6a01828120070003c080305025ae7070015e0404018281200700014088b0502420007000540a040182812607000713a0a04830200070003c060a04830227070015c0a030500422007000000a040f0281200600010060a048200079700016020305024180070015c0a04048742000700014b2041e89014097004000aff01828120c7
  | 7, 1, 10 => 0x1bc080305024100070015cd20401828120070001408030514c400070001452280502418007000000a0412028122360015c0a04018081200700014080a04ab0200070001408031e0303a00700014068504830220070001408038302818007000160a030502418007000140803050055e00700014080305024004170015c0a0a048402200700410080323824180070000c120c0e84410007
  | 7, 1, 11 => 0x14086e1202418007000145203050341800700010060a04a7c100070001452030514c120070001006740502410007000540a18018298e0c7001cc080305024100070025c2a050200c1409700014060a1e030220070029c090b050241800700429820401828120070015408030533c1800700014450901828120070005528050200c1409700010060a04822100070001408030541c12007
  | 7, 1, 12 => 0x147a241b828120070001408030502401117004280a04018281200700054ae050200c121d70015c0a044502912007000145203048303a0070015c0a0442028120070018c060a0483010007000540a0401c40120c70015c0a0401a44120070001408a201828120070015c0ab55a0281200702810070f2402812008000140803870241800700014080a048421a0070001408030543012007
  | 7, 1, 13 => 0x140913018281200700014080a04840007f70001408035e0181200700014520305025ae0070001414092f0402200700054ae05018281211700154ae04018292600700014085b240281200700010068f0483010007000700a1801828a600700014080305004007f700014082424028125a700014060a04c4822007000540a044580c1409700054389d01828120c700014060a2f00422007
  | 7, 1, 14 => 0x1408030502401187000140803070241800700014d4032402812007000140803051581a00700014082805034180070001408280514c12007000140803050262e007000162c0401828120070015c0803050041000700014064805004220070001408038a82812007000140803030249e00700010c803050241000700010060a598241000700014080304b683a0070003c08030502419147
  | 7, 1, 15 => 0x14060a04c70220070046c0a040182812007000140828048303a0070001408030514c1a00700014080a6c03020007000700a840502418007001400a040182802007000100685048301000700010060a04820002a7000140892048303a00700016340401828120070015c080a048401000700014900a048402200700014060a04b6822007000640a0401828120070001007190483010007
  | 7, 2, 0 => 0x10060a1e03010007000147a031b828120070029cae045302812007000140803918281200700014080a04841ba007004880a04018281200700015240a0483022007000140921018281200700015680a04832400070047c0a0401828127f700010060a048323d1d700164060a0483010587001400a040502420007000000a040a00c1400600014083d018043a007001a408032402812007
  | 7, 2, 1 => 0x146e0a048302000700014080305004ce00700014060a04c9422007000000a040180812006000140803582141200700014082805025ae007000147a030500422007000140824050253e007000700ac4018281200700014080c008742000700014500a04830220070001408039202418007000140803068303a00700014083d04874200070001406370503002007001cc0a041202812007
  | 7, 2, 2 => 0x14080a04840ce00700014088a240291200700014140c0084022007000540a049400c140970049c0a040182812007000540a0401828127f700014060a0683022007000147a0a0484022007000540a043f00c140970015c0a0401b84140970001408842402812007000540a0305024bc1170001408031a0281200700014ee0401828a600700014080324244120070001408030514e4c007
  | 7, 2, 3 => 0x165404018281800700014080b018281200700054ae040182812087000540a032402812117000540a0401828a209700014080304b5c3a0070001408030539c020070001406a10483022007002540a04018243a0070015408032402926007001540a044202818007000a4060a0483010007004a40a0468828120c70001430040514c20007001400a180200c1400700014080305035ae007
  | 7, 2, 4 => 0x540a041e80c121d7000140803049803a00700014092f0502418007000540a040514c1210700010060a048225c00700010072d050241800700055820401828120c7000140803050265800700014060a04b5c2200700054a0050200c14097001400a040182a560070001006480500410007002540a0305024220070015c0a040198412007000540a0401828a60170001406720483022007
  | 7, 2, 5 => 0x14080305024193670015c0a043700c12007000540a031b828120c700014085b4782418007000700a0370828120c70015c0a040183812007000140824050241935700010060a9a03266007002800a04018281200700010900a0484010007000540a0401830021d70001264030502418007000540a042d828120c7000140803050266200700010060a04b68100070001007300502418007
  | 7, 2, 6 => 0x1408039c02418007000540a6a01828120c70001408130182812007000540a040182812237002542a050200c1401700015ee0a04830200070029c08a6240281200700011240a0483010007000540a0401828126770001409370182812007000540a030503002117000540a3d0182812117001bc0a040181812007001a43004018281800700014060a0498022007000540a04048303a107
  | 7, 2, 7 => 0x713a030514c12007000107a0a0484010007000167404018281200700054d20401828120c700014080305026720070001408030520c1914700014300401a44180070015c0a0401828f8007000540a180200c14537002542a050202812107000107a0305004100070003c0a0401828127f7000540a0a04830201170001408033a0181200700010500a04830100070015c0a1b0200c14007
  | 7, 2, 8 => 0x140803522841200700014060a4183022d07000140637050f0180070001408039e028120070005408032402812087000700a6e0182418007000540a0401a44120c700014080a04832760070001006a10483010007000540ab55a028120c7000140803240245600700014080b05024007f7000140803418303ad07002dc0a04018281200700010140c008401000700010060a0683010007
  | 7, 2, 9 => 0x540a04018298609700014080a048328600700010060a04b5c10007002540803050241000700010060a49832840070001516030502422007005040a040182a800c7000000a2201828120060001152030503010007000140803050267e007000540a0445029120c7001dc080305030100070015c0a030487422007000540a0442028120c7000147b3e0182812007000140803050327a007
  | 7, 2, 10 => 0x1408bc05024200070001408030503290007000140803050049e007028100648050268e00800014443d01828120070001408030302419357000140803240381200700014060a048328c587000140803050268a00700014080303024002a7000114c0a04832880070001408035e028020070032c0a040182812007000540a046200c140970001430044f00c1400700054aa0401829260c7
  | 7, 2, 11 => 0x140803050269a00700054080a04830200870001408030502624007000540a044f00c1409700014080305024194c70052c0a6401828120070001408030517802007005280a0401828120070015c0a63018281200700014080a0493c200070001408030552412007001cd4e045302812007000540803050300208700054083d0182812087000140803309f01800700010060a0498010007
  | 7, 2, 12 => 0x14080304874007f700014083d0183812007000000a1b0200c140060015c0a0401a3c1200700014086104830200070015c0a04a78281200700014080a0497820007000143004018295c007000169c04018281200700014080324028f800700014060a0484400ba700014083d120280200700070a80305024180070001452030502418007000140803308300200700014083d0198412007
  | 7, 2, 13 => 0x14060a04844007f70015408030554c1800700014082450824180070015c1e04018281270700014da04050242000700014080e0483020007000540a040182812ae700012a40a04832a2007000000a040181c140060029c0950050241800700014300401af01400700014da040182802007000140803070300200700060060a6383010007000554e0453028120c7000540a040182842097
  | 7, 2, 14 => 0x1408032401802007000140803298043a007000540a04ac828120c700011160305024100070001408a91202818007000540a0401af0140970015c0a0401a1412007005600a0401828120070055eac0401828120c700014080305026aa007000140803050263800700274060a04832a80070015c08030487410007000140803288243a00700010060a4183010d07
  | 8, 0, 0 => 0x2810060a04832b40082b8140803050265600802810070b050241800800014080a0600420007000140803050341800700014083d05024200072a8140803240281200853810060a048301000800014083d018280200702810060a048304000802810060a9a0241800800014082805024180072b8140803050240058802810060a048323c0080200c140944830100082b81430040182812008
  | 8, 0, 1 => 0x1408a90182818007028113a3d018281200802d74080305024180080281006910502418008a08140803050241800802810060a048328c00800014ee04018281800702228060a0483010008000540a040192014097028100648050240200802810060a04b3c18008000140803508241800702812b80305024180080200c14090602000d080280c140906046b60080200c14090604010008
  | 8, 0, 2 => 0xaf810060a04830100082a814080a048302000802810060a04830007d82b81408030502422008028113a0a048302000802810480324028120082a8140803050300200802810060a04832bc0082a814083d01828120088215c0a0401828120080a83c0a0401828120c800014080305025ae0070a8140803050258e0c8002540a0401828120070e01430030502418008028113a030503002008
  | 8, 0, 3 => 0x5381408240502418008608140803050241800802810060a04832c4008b081408030502418008000540a04050241810702810060a068241800802860080324028120080e01408030514c1200802810480a04830005a802810060a04832c0008000540a040182818017000540a041e80c1409702812120303024180082b8140803050252600800014080305024c00072b81408030502410008
  | 8, 0, 4 => 0x2810060a0483284008028111603240281200881014080305024180080e014060a0483022008029dc0803050241800802810480a048302000802810060a93024180080281006e80514c120082b814080353028120080001430030531c180070a816ac0401828120c82a814300401828180082b814080305024007f80281048030503002008028107a2401828120080e0140803048303a008
  | 8, 0, 5 => 0x2860080a04830200082b81408030302812008000713a03050241800734814080305024180080015c0a04018243a0070a9540a0401828120c8028111424050241800802810060a0600400588028107a030502400588ab814080305024180080001408030520c18d07028600803050300200802860083d01828120082b814b20401828120080a814089d01828120c8800540a0401828120c8
  | 8, 0, 6 => 0x200c1409060217e00802812c6030502418008028100648050241000802811163d01828120080a8140803048303a00802810060a04830560080a814080305024180182b81408035a028120080015c0a0305024220072b814090901828120080280dd00a04830220080a81408ff01828120c80a81408030514c120082815c0a040182812008028101409060400058800014088b0182812007
  | 8, 0, 7 => 0x2a81408030524c18008820140803050300200802810060a04831d200882014083d0182812008b38140803050241800802810060a06006cc0084a8540a0401828120080e014b20305024180080a814082401828120c802810060a04830016580a814060a04830220082b814080305024007082b814080305024ce00802d900803050241800802810060a0483000b180281006480502526008
  | 8, 0, 8 => 0xa814080305024185880281006e80503000d080e01406b4050241800802810060a0600410008028107a03050241000802810060a04832a80080a814300401828120c8029a8080305024180080281006a6240281200882014080a048302000802810060e05024180082a83c0803050241800802810060a0600422008028107a03050242200802812d2030502418008b401408030502418008
  | 8, 0, 9 => 0x5381408a6050241800802810070f05024180082b81408030520c12008b581408030502418008b50140803050241800837c100a0401828120080781408030514c120082b8156a04018281200800014080305024007f700014087e01828120070296408032402812008028101409060401000800014060a04978220070e010060a048301000802810140906040220089481408030502418008
  | 8, 0, 10 => 0x3040803050241800702964083d01828120085395c0a04018281200807814060a0483022008001400a0401828120072b8140803050251200802810060a0483000fc80001408030514c020070281006e105024180082b814080305024005a80015c080305024100070001406480502422007078140803048303a00800014080305144120070200dd00a0483010008028104803050f018008
  | 8, 0, 11 => 0x2964080a048302000802810060a04832d80080a810060a048301000802810060a04831c000802810060a04832b600802810140906042b4008000140803060043a00700014085b050241800700014083d018243a00702d7c090901824180080ac100a0401828120c8028100648050240070802810060e048300070800014082405024185a700014080a29824200070296408030503002008
  | 8, 0, 12 => 0x2b81408030502400d08028121203050300200802810060a2382418008000147a03050242200702812123d01828120080a81408030502418088b681408030502418008438140803050241800800014080906074200072b8140803050242000853814090905024180080281136030502418008000140637050241800702810060605030020080a81408030502418118028107a030302812008
  | 8, 0, 13 => 0x28107a0305024007082a81408030514c1200800014300401828a600702810060a04832400080200c140906020011d802db808030514c12008028113a030514c120082b814088a0182812008000141409060402200702812120a048302000800014d403050241800700014080305024002370a814080305025260c8028100c0a048302000800014080305024ce00700014060a0600422007
  | 8, 0, 14 => 0x140803488241800702810060a06006c4008000156ab405024180072b816be040182812008000540a0401828a60970281006480520c1200802812a00305024180080a814080353028120c82a8140803048303a008b881408030502418008028101409060400070802ad40803240281200802dc008030502418008001a4080305024180070280c140906046de00802810060a0600400708
  | 8, 0, 15 => 0x7810060a04830100082a81408030520c180080200c1409638301000802810060a0483001748000540a0401824181d7028100609060043a008028100648050251200802810060a048300173800014088a05224180070e014085b05024180080a814b20401828120c82a814060a0483022008000140884050241800702810060a04dc81800802810064805024005a80001006480502410007
  | 8, 1, 0 => 0x540a03050241811702810068505024180080a814090901828120c80280c1409060042200802dd4083d0182812008a08540a0401828120c80001408c401828120070015408030524c180070001408030530c1200702ad40803050300200802ad4083d018281200802810060a04d4c180080a814080305026800c80281048030514c120080a814080303028120c85381408032402812008
  | 8, 1, 1 => 0x280c140906044cc0080286008030514c1200800010060a060041000702950080305024180080281006480502400d08000107a03050241000702548060a048301000802810060a4183002008028107a030520c120080281006480502420008028100776050241800802ad4080a0483020008028104803048303a008002542a050200c140972a814080305224180080a81408035a028120c8
  | 8, 1, 2 => 0xe29c080305024180080281050030502418008028100778240281200802ddc080305024180085381408030503002008028600803048303a00853814083d01828120080001014090604010007028111403240281200802890060a048302200800014089e01828120070a814080305024187080e016be030502418008028101483048302000802810060a2982400588a595c0a040182812008
  | 8, 1, 3 => 0x2a810060a0483010008028101409060400165802de8080305024180080281006e8030241800802810060a048328800802274060a0483010008000140803050255c00702810066c05024180080281006bc240281200802860060a04830220080029c08a60502418007000140803050841200753814080a0483020008b08540a0401828120c80a814080368828120c8bc81408030502418008
  | 8, 1, 4 => 0x3795c0a04018281200802810060a04830011d807810060a04830007080a81408030520c120c802810060a29824220082b81408036702812008000140803050249e007ab8540a0401828120c8bd8140803050241800839a9c0a0401828120080001408035e028120078201408030514c120080a8156a0401828120c8028121203740241800807814080303028120c800014080370828120c7
  | 8, 1, 5 => 0x286008030503000d0800014083d12028120070e15c0a04018281200802810060a04830013580a814080305025120c8078140803050241870802d7c0803050300200802d7c083d01828120083995c0a0401828120080280c140906044017d800014080305024bc0070a814080305024185a802810060a2982410008000540803050241808702812f80305024180080200c14090600410008
  | 8, 1, 6 => 0x280c1409060441000800014086e018241800702810060a04d1c1800800014da0401828120070001408030702418007028a4060a048300070802860088a018281800802df80803050241800802964060a048300058802090060a0483010008028100609498303a00802860b203050241800802d7c080a048302000802810060906074100080aa9c0a0401828120c882014060a0483022008
  | 8, 1, 7 => 0x2b81408640182812008000140803051f0180070281006a105024180080281006a6048303a0080296408030514c120080a814088a01828120c802810060a048305e0080200c140906020005880298c080305024180080c010060a04830100088f95c0a0401828120082b814080374028120080a81408030502418d080280c140949830220080200c8c0a04830100080a81408030502418108
  | 8, 1, 8 => 0x140803050240079700014060a29824220070281212030514c1200800014088d018281200760010060a04830100080280d4c0a048302200802dfc08030502418008029640803048303a0080a95c0a0401828120082801408030514c1200802812a4030502418008948540a0401828120c80281006060514c1200802811200305024180080001408032401812007000140803298243a007
  | 8, 1, 9 => 0x2e080803050241800802810060a06830007080e014080324028120080280c0c0a048302200802810060a298240070802d580803050241800802810140906043020080001406090607422007281540a04018281200802964082401828120c802964060a0483022008378140803240281200802e000803050241800802810500a04830007080a816be0401828120c80281006bc7402812008
  | 8, 1, 10 => 0x280c1409060440070802e14080305024180080200c1409498301000802813083d018281200802810060a0600401738c181408030502418008000140803050253e0070001408033a028120070200c140906022a2008001cc0a040182812007028100609060740070880014080305024180080200c1409060441000802c24060a0483022008001bc0a04018281200782010060a0483010008
  | 8, 1, 11 => 0x2890063705024180080e014080a04830200080200c153404830100082a814080374028180080200c1409064781000802ad408030514c120082b83c0a04018281200802810060ac394c120082b8140803050258e0080e014080305030020080e014083d0182812008028130c03050241800802810060a04b5c0070839814083d018281200802810060a048300071800014c6030502418007
  | 8, 1, 12 => 0xc4814080305024180080003c080305024187070015c0a0401828020070281006e805030020080200c14090602266008028107a037402812008000140864018281200702810060a04830008680281007880502418008000140803052cc1200700010060a298241000702ad40803048303a0080200d4c0a048301000802810060a29a0c120080a81408032402812008028a408030502418008
  | 8, 1, 13 => 0x2424060a04830100080280c14830483022008028100609448303a0080200c0c0a048301000800014080342824180076c8140803050241800800014080305024002a7028100646050241800802810060906074005a80015c0a0405024200075381408030514c1200802811d00a0483020008000100609060741000702ad4060a0483022008028100683048303a0082c810060a0483010008
  | 8, 1, 14 => 0x2b814089d01828120080a8700a0401828120c8078140803308241800853814060a048302200802810060a04830011480a814080a04830200080280c14094483022008000140803050f01800702811170901828120080a814080305030020080280c140906044005a80a814083d018281200800014b20305024185870200d680a0483010008538140803048303a0080000c14090604410007
  | 8, 1, 15 => 0xa814080374028120c80281006bc0514c12008000145203050241800702810060a04830017d802860088405024180080280c14090604400d08028111403048303a00807814080324028120080280c140906040220082a95c0a0401828120080e014080347824180080281006090607400d0802b00080305024180080200c1409060200070802860080374028180080281006090607420008
  | 8, 2, 0 => 0x78140803050300200807814083d0182812008000140848050242000700014080305025b40070e0153a0305024180082b814082401828120085a810060a048301000802e2c08030502418008078140803051f0180080001408032402802007c50140803050241800802a28060a048302200802810060a4183000d0802d7c08030514c1200800054ae050200c140972b81408030502402008
  | 8, 2, 1 => 0x14089205024180070200c140906020005a80281048b4050241800807814080a04830200080281212240502418008c60140803050241800882014080303024180080200c14830483010008
  | 9, 0, 0 => 0x2810060a0483020008538140803050241800802810060a04a241800802810060a04830005a800010060a048301000702810060a418241800802ad40803050241800802810060a04830007080281006b4050241800800014060a048302200702812120305024180080281006060502418008000140803048303a00702964080305024180080001408030514c120070281006a60502418008
  | 9, 0, 1 => 0x2810060a04830020082a81408030502418008028113a03050241800800014080a0483020007000140803050300200700014083d0182812007078140803050241800802810060a04b1c1800800014080324028120070a814080305024180080015c0a0401828120070281006e805024180080e0140803050241800802d7c08030502418008028111403050241800802810060a0483000d08
  | 9, 0, 2 => 0x2810060a04a4c1800802810060a048301000802810060a0483022008820140803050241800802810060a048300058802860080305024180080281048030502418008000540a0401828120c7
  | 10, 0, 0 => 0x1408030502418007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xff800fc3ffff7e1f9e7ffffffe00000007ff80ffc03f00000003fffffff000000000007c000007ff80001ffffc00000007ff800000ff00000007fffe000ff8ff800000007ff80ffc03f3ffffffc0fffc0f03f0e0781867ffffff8000000000000000000
  | 0, 1 => 0xffffffffffffffc000000000000fc0fc000000007ff80ffc03f00000003f0003f0fc0f1f87e79838e38e71c78719c719b8ce2ca07fff1c000ff00000007fffe000fc0fc000000007ff80ffc03f00000003f0003f0fc0f1f87e79fffffff80000001fffffffffff
  | 0, 2 => 0x7fc7fc00000003ffc07fe01f9f000ffe001fe007ffff00003fc0000003ffffffffffffffffff80000007fc007e1ff1fbf0fcf307ffffc000ff00000007fffe000fffffe00000007ff80ffc03f01fffffc003ffff00001fffffffc003fffff807ffffffc0000ff
  | 0, 3 => 0xf8000e3fff00fffffff80001fe0fffe38001fe0000000ffffc03e07e07ffffffff000fe007f81fc000007fffffffffffc0000000000000fff00fc3fe3f7e1f9e60ff8ff800000007ff80ffc03f00000003fffffffff8fc0000007c000007ff807e1ffffff0fcf3
  | 0, 4 => 0x7ffffc00000003fff37fffffc0fffff8001fe0000000ffffc03e000000003ffff00001fffffffffffff8007f80000003ffff0007fff1c00000000000000000000000001c7000007ffe600000000000003fe00000ff8fc00000003fffff8007f81e000000f030c
  | 0, 5 => 0xfff00fffffff80001ffffffffffffffff8000000000000000003ffc03f0ffffff87e79fffffff803ff81e000040f030c0000000fffffffc003f801fe060ff8ff80000000000000000003e000003ffc0000ffffe00000003ffc000007f80000003ffff00
  | 0, 6 => 0xf80000000000000000000000000ff8ff800000000000000000001fffc7000000000000000000003ffffe00000001ffe03ff00fc07ffffffc0ff03ff03c01e06180fffffe001fe0000000ffffc03e00e00ffffffff000fe007f8183fff8e0007f80000003ffff00
  | 0, 7 => 0xf800003fffffffc003f801fe060fffff800000007ff80ffc03f01fffc738e3ff8ce38cdffffe500000000000000000003f0fc00fffffff000ff03c01c081e06180ff8ff800000000000000000001ff1ff00000000ffffdffff7f83ffffffff8000000003ffffff
  | 0, 8 => 0x1ffffffe00000007ffffffffffc1ff1ff00000000fffcdfff17f03fe3fe7ffffffe0000000000007ff800fff00fffffff80001fe000000007ffe0781f8703c0c301fffff00000000000000000007c01c01fffffffe001fc00ff03
  | 0, 9 => 0xf8038031c70f1cc000c8003a020000ffe00001ff8000000003fc00000000000000fffffffffff83ffffe0007f80000003ffff00ffffffffc000fc00fc381e06180ff8ff80000000000000000003e00000fffc03ffffffe00007f83fe3fe71c78719fff9bffe2fe
  | 0, 10 => 0x71c71cffffffff8e33719c5940e38e39ff1e1fe7fc7eff3fbec0000003ffffffffc0f1f87e7980000007ff807e000000000000071c71cff8f0ff3fe3f7f9fdf7ffffffe00000007ffffffffffc1c71c73fe3c3fce38cdc67165038e38e7fffffffff1fbfcfefb
  | 0, 11 => 0x7fc7fce38f0e33fff37ffc5fc0ffffffc71fffff1c66ffffffc1c71c73fffffffe38cdc6716500000007ff80001ffffc0000000000000000ff000000000000000fff0000000000000000000003fffffffffc0000ffffe0000007c000000000000000000000000
  | 0, 12 => 0xf8e38e30000000071cc8e63a6a000000000001f800000fc3f3cc1fffc738e3c38ce38cdffffe500000007ff80001c7198000000f800000fff00fc3ffff80000000fffff9c71e1c671c66e338b281f81f8000000000000000000003fff8e71c78719c719b8ce2ca
  | 0, 13 => 0x7fc7fcfffffffffff37ffc5fc0fc0fc000000007ff80ffc03f01c71c73fffc38ce38cdc6716500000007e0007e000000000000f8e38e3ffffffffffffffffffff000001ffe00007ffff00000000000003fffffff0000000000000000007e0007e1fffffffffff
  | 0, 14 => 0xfff00fc3f03c7e1f9e7f03f03ffffffff8000000000001fffc738e3ff8ce38cdffffe5000000071c00001fff9800000007fff1cffffffff8e337ffff940fffffe00000007ff80ffc03f01f81f8000000000000000000000000000000000000000000000
  | 0, 15 => 0x71c71c00000000000000000000e38e39c71e1c671c66e338b2be00000000000000000000000000000007e0007e000000000000071c71cfc000fc3f03c7e1f9e60fffffe001fe0000000ffffc001c71c70000000000000000000038e38e7fff87f9ff1fbfcfefb
  | 1, 0 => 0xfffffffffffffffffffffffffe0fc0fc000000000000000000001f81f800000000fff01fffe7e00000000000000000003f0fc00ffffffffc000fc3f03c7e1f9e60e38e39c71ffc671c66e338b2be00e00c0000000000000000007c01c018038780600004000100
  | 1, 1 => 0x3ffc000000000ff8ff9c71e1c67ffe6fff8bf81c71c738e3ff8ce38cdc6716503f03f000000001c70038c00c807ffffce38ffe33fff37fffffc0fff001f81fff87e078fffffcc0000000000000000001f87e00038038000000001ffe038c00c8
  | 1, 2 => 0x7fff1cffffffffffffffffffe0ffffc000000007ff80ffc03f01c71c73ffffffffffffffffff838e38e7fffffffc719b8ce2ca0000000fc000fc0000000000000fff000001fe0000000ffffc001f81f800000000fff01ff807e00000007ff8000000000000000
  | 1, 3 => 0xf8000e31c7001cc71cc800006a0fffe39ff1fffe7fc7efffffec0000003ffc0000000000000007c000007ff807e1ffffc000000ffff800000ff00000007fffe01f00000638e00398001900000041ff1ff38e3ff8cfffcdfff17f038e38e7fffffffc719bfcfeca
  | 1, 4 => 0x7ff800fffffffc00007fffe000000000001fe000000000000001ff1ff38e3c38ce38cdc6716503ffffe71c78719fff9bffe2fe0000000fff00fc3fffffe1f9e60fffe39c71ffc671c66fffff281ffff800000000fff01ff807e03fe3fe7ffffffffffffffffff
  | 1, 5 => 0x71c71c03fff03c0e0301804100e38e39c71e1c671c66e338b2be07e07ffffffff000fe000181838e38e7fff87ffc719b8ce2ca071c71ce38f0e338e33719c5940fffffe001ffff80000ffffffc0000003f0003f0fc0f1f87e79838e38e7ffffffe00000000000
  | 1, 6 => 0x71c71cffffffffffffffffffff000001fffffff8007f0000003fffe003ffffc00fffffffff8000000000000000000000000000071c71ce38f0e338e337f9fd940000001ffffffff1c660000003e00000000000000000000000003fe3fe71c78719fff9bfffefe
  | 1, 7 => 0xf80000000000003ffff80000000fffff9ffffffffffe6ffffff81c71c73fffc3fffffffc6717f83fe3fe7fc787f9ffffbfffefff81f81ffffffffc003f801fe060fffffe00000000000000000001fffffc003fc0000001ffffff838e38e00000001c70038c00c8
  | 1, 8 => 0xfc000003f03c00000000ffffc0001fe0000000ffffc03e0000000000000ffffe000000000000071c00001c7198000000071c71cff8f0e33fe3f719c5940e38e39fffffc671c66e338b280000003fffffff000000000007fffffffff80001fffffffffff
  | 1, 9 => 0xffffffffc000fc0000000000000e38000001fe0000000e3388001ffe000003fc0000001ffff807c003fffff807ffffffc0000ff071c71cffffffffffffffffffe0e38e39c71e1c671c66e338b2be38e38c71c3c731c732398e9a83fffff8007fffe00003ffffff
  | 1, 10 => 0x71c71ce38f0e338e33719c5940e38e39ff1e1fe7fc7eff3fbec1c70003ffffc00e38cdc671007fffc718007f80038e67ffff3507fc7fc038f00300fc301e0419f1c71c600000000038100c04100000000003fc0000001ffff8000000000000000000000000000
  | 1, 11 => 0xfffffff00000003ffffffffffff00003ffffffff8007f003fc0c0001c73ffc03ffe38cc00006503f03f000000001fffe3fffcff071c71cffff0e33fffff19c595f1c71c600e1e018038100c04100000003ffffffffc0f000000000000007ff807fff81e3f0fcf3
  | 1, 12 => 0x71c71ce3fffe3f8e33719c5940e38e3800000000000000000000000003ffc03ffffffff87e7f800000000000001f81e3f0fcf30000000ffffffffffffffffffe0fffe39c71e1c671c66e338b2bffffffc000000000000000000000000001fff81e07e1c0f030c
  | 1, 13 => 0x71c7ffe38f0fff8e33719c5fff1c71c600000000000000000001fffffc003fc0000001ffff80038e38e71c7ffffc719bfffffff800000fff00fc3ffff80000000e38e39c71e1c67fc7eff3fbec00000000000000fffffffffff83f03f07e0007e1fffe3fffcff
  | 1, 14 => 0xf800000fff00fffffff8000001ffffffe001fe0781f8703c0c301c71c738e3ff8ce38cdc67165038e38e7e0007e1c018380e0c20000000fc000fc38030701c185ffffffe00000007ffffffffffc1ffff80003fc0000001ffff8003ffc000007f80000003ffff00
  | 1, 15 => 0xfff00003ffff80000000fffe39fffffc671c66fffff2be07e07ffffffff000fe007f8183ffc000000000000000000000f800000fff00003ffff80000000e38e38001fe0000000e338803ffffffc003fc000000007818003fff8e7fffffffc719b8ce2ca
  | 2, 0 => 0xf8e38e3fc000fc3f1fcfe7fbee0000001f8001f87e078fc3f3cfe000003ffc03ffffffe00007f83f03f07fffffffffe03ff00fc07fffff000ff03c00007fffffff000001fffffff800000000003e000003ffc0000ffffe0000007c000007ffffffffffffffffff
  | 2, 1 => 0xfffffff000ff000000000000000fffffe00000007ff80ffffffc0001ff38e0038cfffcc00007f038e38e7fc787f9c719b8ce2ca0000000000ff000000000000000e38e39ffffffff1c66e338b281ffff80003fc00fff01fffffe03fff8e00000001c719bffffca
  | 2, 2 => 0xf8000e30000000071cc800006a0000001ffe01f871c66e0383081c71c73fe3c3fce38cdc671650000000000000000000000000007ffffcff8ffff3ffff7fffffe0ffffffc71e1c671c66e338b2be00038c000000000000000000000000000000001ffe03ff00fc
  | 2, 3 => 0xfffffffffffffff8e33719c595ffffffe00000007fffffffffffffffffc000000000000000000038e38e71c7ffffc719b8ce2ca071c71cfffffffffe3f719c5940e38e39fffe1fe71c66e338b281ffff800000000fff01fffffe7c71c718000000000000000000
  | 2, 4 => 0xfffffffffff30000001f000001f8001f87e078fc3f3cc1c71c738e3c3fce38cdfe7f7d83f03f000000001ffe03ff00fc07fc7fcff8f0ff3fff37ffc5fc0fffe39fffffff8000000000001ffe0038e3fc00fffcdffff8000003ff800007fe000000000ff
  | 2, 5 => 0x7fffff000ff03c00007fffe180e38e3800000007fc7eff3fbefffffffc0000000fffffffffff838e38e71ffff1fc7f9f8fe3ce0000000fc000fc38030701c1840000001ffe01f87e078fc3f3cc1ffe003ffffffffffffffffff838e38e71c7ff19c719bffffca
  | 2, 6 => 0x71c71cfff000038e3300000000000001ffffffffffffffffffc1ffff800000000000000000007fffffffe0007e1fffffffffff000000000000003f03c7e1f9e60000000001fe000000000000001ffffff8e3c38ce38cdffffff80000007e0007e000000000000
  | 2, 7 => 0x71c71ce38f0e33ffffffffffff000001c70000071c660000003ffffffc0fffc0f000000000007ff1ff180000001ffe67ff1dfdf800000fff00fffffff80000000e38e39fffe1c671c66e338b2be00e00c000000000032000e8083f03f000000001fffffffffff
  | 2, 8 => 0xfffffff0000000000007e1f8000000000001ffff80000ffffffc1c71c73fffffffe38ffc67fe5fc003ff80000001ffffc0000fff800000fff00fc3ffff80001e7ffffffe000000001f8703c0c300000003ffffffffffffffffff80000007e0007e1f81e3f0fcf3
  | 2, 9 => 0x71c000000ff0000000719c4000fff001ffffe0071c66ffffc001ff1ff38e3c38ce38cdc671657c000000000000000000000000ff1c71cfffffffffffff19c5940ff8ff9fffffffffffeffffbfc1ff1ff3f0003f0fc0f1f87e79fffffff81fff81e07e1c0f030c
  | 2, 10 => 0xffffffffffffffffffe0000001fffffff8000000000001ffffff8e3ff8fe38cdc7f1e703fffff8000000000003ffffff0000000fc000fc000000000001ffffffe001fe007ffffffffffc1ffe000000000000001ffff8000000000007f80000000000000
  | 2, 11 => 0xffe07e0fff00003ffffffe01f9f03f03e00000000007f003fc0ffffe003ffffff0ffffffffff983ffff07e07ffe1fffe3ffffff0000000000ffffc000000000000000001ffe01ff8000000000000000000003fc0000001ffff8003fff8e7fffffffff1fbfffffb
  | 2, 12 => 0x7fffe0ffffffffffc07fffff9f00000007e000001f870000003e001ffc0000000000000000007c000007ffff801ffffc00000007e07e0000ff003ffc07fe01f8000000007ffe078000000000001f81f83fffffffffffffffffffc0000ffff807fe001fc000003
  | 2, 13 => 0x7ff800000ff00000007fffe01fe38e39fffe1fe7ffffff3fbefe000003fffffffffffff87e79fc0fc0f81fff81e0001c000300fffffffffffffffffc07fe01f9ffffffffffffff80000ffffc03fffffffffc00000000000000003ffc007ffffffff81e3fffff3
  | 2, 14 => 0xffffffffff00fc3fffffe1f9e7ffffffff8001f87fff8ffff3ffffffc73fffff8cfffffffffe57fffc000000000000000000000fffffff0000000000000000001ffffffff8000007e07800000001ffe003fffffff000000000007ff03f07ff807e1ffffffffcff
  | 2, 15 => 0x7ff800fffff00000007fffe01fffffc1ffffe007ffffffffff01fffffc0000000000000000007fffffffe07ffe1f81e3fffff3ffff800ffffffffffffffffe01ffff001ffe00007ffff00000000000003fffffff00001f87e007fffffff1c78719fff9bffe2fe
  | 3, 0 => 0xfffffffff8f0ff3fe3f7f9fdf7ffffffe001fe007ff80ffffff00000003ffffc00000000000007fffffff1c7ff19c719bffffcafffffffffffffffffff8000001f000001ffe00007fffffc3f003e000003ffc0000ffffe0000007fffffffff80001fffffff00fc
  | 3, 1 => 0x7fffffffffffffff81e3f0fcf3ffffffffffff003ffffffffe01ffc0fc1ffffffffffffffc03f01f81f83fffffffffff1fffe7f83f03f07e0007e1ffe03ff00fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3b6cb6dff951fc3ffff7ebfde7fffffff6db556ffffd4ffe43fe124924bfffffff4920095242e7d249247ffa2001ffffc95270047ff800492ff4809255ffffe015ffcffd6db556ffffc4ffe03fbbb6db680ffb80f03f0e0781867ffffffc9244495249524090a3
  | 0, 1 => 0xfffffffffffffff6daa6d5b1ff4fe4fe56db556ffff80ffc03f256db6dff9267fafc0f1f87e79878e38e71c78719c719b8ce2cacffff9edb6ffdaa9a77fffff044fc0fc0492444afff80ffc03f04492497f0047f0fc0f1f87e79bdb6db6800000016dbfed5b7a3
  | 0, 2 => 0x3ffcffdb69a2b77ffea7ff21fe79246da925fe90492544a9228c0000001b6dddb56db56dfb7ae2db6d96ffd2afe1ff3fff5fff36fffffccb2ffca2db77fffff445ffdfff4d3556ffffc4ffe43fc16db6dc002efff00001b56c7fdc003ffdb6805bfb6d500000ff
  | 0, 3 => 0x300006124900255658800000fabfffe7bb65ffb45b4ffffffe8f607e07f6db776a000fe007f81ff6db6d7fffffffffffdbf6f5c9b2cb2dfff55fc3febf7e9fde77ffdfff6db556ffffd4ffe43fe7a69a6bfffffffffafcdf372e7db6db6fffaafe1ffffff5fff3
  | 0, 4 => 0x6fedfec24922257fff7fff6ffcffffffbb65ffb45b6ffffffe8fe924922490cdb5924a895242e7ffffffedb7fed56dbffffffa34ffff1c8208882208224812104d492491df688007ffef2549c006820823fe10000ff8fc4a130002492490005501e000000a000c
  | 0, 5 => 0x24900255248000000b8f6db6dadb6eedaedb54dab63fc6cb2cb7fed57f0ffbfffafff9e249a490035701e000040a010c0000000492554800015800de005ff8ff9041010449244902028bfb6db6bfff324affffe4a938063ffe496db7fed4492afffff00
  | 0, 6 => 0xfa49248db644002db7f92a4e015ffcffd249112549244902028b3fffe7a492224a8208920484137ffffe534d553bfff13ff90fe1492492fc0aa03ff03c13448189ffff7f965ffb5534efffffe8d4006005249552000076003f80effffdfedb7fed56d3ffffffa3
  | 0, 7 => 0x900000359655588001d800de03dfffffd6db556ffffc4ffe43f93fffc73aebfface79dfffffe50892492ec008ec1681e3f0fca364d34d2000aa03c014081602187ff9ffb241012449254902428cffb3fb49248895ffffdffdb7fc092492fffa2000924024090a3
  | 0, 8 => 0x8492492b6daab7d248025400b8ffdbfda492444afffffffedffcadb0db00000000b6dcd6ad15157ff3ff7fffffffb6d136ac8fe47ff80024988255248048120b8224924b236cd22c8dd393e4ebdbfffff2082220892489204851600180124b2ea44000ac006f00
  | 0, 9 => 0xd0038031860d188000c8003a028492b6e924896f924ab2549ffe124924a492224a249564a938077fffff6db7fed56dbbfffffa26a49248fc011fc12b43a4a96a17ffdfff249112549254902428e400000cd3400d74922000002e97fe3fe73cf973bfff9bffe2fe
  | 0, 10 => 0x8f9e79effffffffaeb375dd5bd3f7df7fff9f3ff7fc7eff3fbee56db6dfffffffffd2f1fd7e7fc0000007ffaafe0924012048501f3cf3dff8f1ff3fe3f7f9fdf6d4924900000000136af2549c003c71c73fe3c7fceb8cdd6756d4fdf7dfffffffffff5fbfefeff
  | 0, 11 => 0xaffe7fef7dfaf7ffff37ffc5fc1f7df7fc71f7fff1c66fbbebfe7efbeffffffffffbaedf77d7f850410477da2001df7bc95270046db000492ff4809255b7ede008fff0000011000000009024003ffffffffff324afffff6adbd1fd249244920000124950000000
  | 0, 12 => 0x706186100000000514c8a22a42024924a00023f800000d8363cd3df7c738e3c38ce79dfeefbe545041047ffa2001d7598842200fa49248fff55fc3ffffb6adea0dfffff9c71f1c679e66f33cba89f81f809248895db601b5007e27fff8e71c7c719c719bccf2ca
  | 0, 13 => 0xaffe7fefffffffffff37ffd5fccfd2fc0db6cc4afffabffc9ff23c71c73fffd38cebacdc6716502402407e499fea924012a485c70618616db776d5f7ddbfefefbf6db6dbffe89207ffffb56de8e56db6dffffffffd92a1b56c7f8892492fe008fe1f93eff5fff3
  | 0, 14 => 0x9124925fff55fc3f4bc7e1f9e7b03f03fb6dbbb500054003600c3efbc738e3eface38cdf77d65152412473ca0001fff98952200cffff9effffffffbef7fffffbc4fedfee493556ffff80ffe43fe9fc9fca492224a9240120005042492494924449400000000000
  | 0, 15 => 0x8f9e79e9248892a082240101049ebae39d75e9c673cefe779f2bfb6db6a492224a924a80000000892492fe008fe1b014360d8f39fbefbffe499febf83e7e1f9e68fffb6e925ffb5124abffffe8c7cf3cf64820248920a9204851cf9e79effffaff9ff5fbfcfefb
  | 1, 0 => 0x7b6db6d6db776d7ffffffffffe6fc9fcb200012049250902428c9f93f81b24cdb5fff51fffe7e21b6c002492aa40492aff5ff00ffffffffe499febf93e7e1f9e71f3cf3df7dfff771c66ebbab2b400e00c410204200020000800e0018010030600400004000100
  | 1, 1 => 0x26c06c024922257ffc037e00b87ff9ffbef3e5eeffff6fffcbfc3e79c73aebfface38cdd7756513f03f01249112bf7c03ee00fc6fffffcefbffef7fff7ffffffcafff24bfa5fff87e4fbfffffcc0492001200452024051f87e0013e03e01249112bffe03bf00dc
  | 1, 2 => 0x4ffff1cefbffef7bef7fffffbdcffffe56db556ffff80ffe43f03c71c73befdfbdefbdfdff7ef078e38e77dfbf7bd759baeeade0000000fc011fc1200024090a0afff24bb25ffb05a4fbffffe8cdf93f96d248ad5fffa1ffc87fc2492497ffe649492400000000
  | 1, 3 => 0xb0000e31450014c6188000006abfffe7bff5fffe7fcfffffffee0000003ffd1000492000000007f6db6d7ffeeff5ffffdb56f50ffffa48db6ff482db7fffffe0120000062080021000100000004bff9ff3befffbdfffcdfff57f47df7cf7fffffffdf5bbfefede
  | 1, 4 => 0xc7ffc92fffffffdb6d5ffffeb80924000925fe90000004a92002bff9ffbcf3e3cef3ccde6717537ffffe73cfd73bfff9bfff2fe1124925fdb55fc3f6fdfebffe79ffff3df7dfff773ceffffff299ffff80926a895fff01ffc87e17fe3fe77dfbf7bfffbfffeffe
  | 1, 5 => 0x8e9a69a03fee03c0e8301c04183e79e7be71e1e679c76f33cbaf606c07e4db324a000ae000181c78e3cf7bef87bfd759b8ce2de9fbefbff3cf8f3bce3b799e5d6092492400176df800004a921714db6497f4957f0fc9f7fafff9cfdf7dfffffffffb65536ad8ff
  | 1, 6 => 0x1f3cf3dffbf7ff7fefffffffffb036035b6dbbb50007f001bc03fffe923ffffd20fffffffff80212480024922000492ac9527000f3cf1ceb8f1eb39e377f9fd959db6d35ffffffff7def6fdbd73edb6db64900240924a920485197fe7fe77cf9f7bfffbbfffefe
  | 1, 7 => 0x7a4924800000002db7f92a4e01dfffffdffffffffffefffffff83c71c739e7c39debacdc6716f1ffe7feffcf9ffbffffbfffeff580d80d49255480003f801fe061f7df7f041112541044902428d1ffe49524bfd2024957ffffd1c7cf3cf5b6d55bfd7513ae80de
  | 1, 8 => 0x1000000fc000003f03c1204800effffcbb25ffb05b6fbffffe8de9249212491000b6dfe4a9380252490475d22001cf3bc9527001f1c71cff8f0e33fe3f739cd951f3ce39fffffd675d66ebbab2b1b6d24bfffffff6db56dfb7ae7db6db6fffa2001ffffed5b7a3
  | 1, 9 => 0xffffffffe499feb692a6c1b1e60f3c000925fe9010422ebba8035fff6df6dbff6ab49f7ffffd19c001b69248012bb6d500000ff8f9e79effffffffbef7f7fdfbd1f3cf3defbf5eff5d66ebb8b79c18618430c1c311c732398e9a809249280019b6a000036ad8ff
  | 1, 10 => 0x8f9e79ef3cf8f3b8e33719c5941e38e39df1e3de77c6eef3bb6a3e78823ffffd20ebacdd775003bffc30a497fa4069aefffff212ed86d8039e20340fc301e0418c08208000000000028100404000000001249dd2024956dfb7800892492c8000481201424090a3
  | 1, 11 => 0x3924b6d00000002492a4812147300003fb6cabb50007f001bc0e2001e7adb402dfcb28800006f1bf27f29249112bfffe3ffb4ff0f1c71cefbf4e33bef7f3bcf95c18618400e1c018038100c0412524924bffffffffd2f0dd362e48926dbff688ffffa5e3f0fcff
  | 1, 12 => 0x8f9e79ee3ffee3f8eb371dc59d3f7df7f249112549054902428c4492497f2447f5fd2f1f87e7f8892492a4008a41681e3f0fca342490006db776d5b6d5b7edeb99ffff3de79f1e771c66f33cb2bfffffff6db324ab6dff6adbd1800000000db300a0360c0f030c
  | 1, 13 => 0xf1c7bfe38f0f7f8e33719c5ffc186184008100100200000000016db6dc002ef6a00001b56c51878e38e71c79f7bc719baeeadefec96c8fff77fd7ffffb7edeb83e79e7bc71e1c67bc7ef73dbac00000000000000249564a93801bf27f2fe499febfffe3fffcff
  | 1, 14 => 0xfa496dafff44b7fffff92a4eb8ddb6db400154078168703c0c303e79e73befffbdebacdd7756f47cf3cf7f24cff5d4193a0e8d21124925fc011fc3e0387c1f1e6f6db6db20001205b6ffb56de8f9ffffcb6dbff6ab6d57ffffd063ffe497ffffffedb6afffff5c
  | 1, 15 => 0x6db44001b6d592a4e019fffe39fffffd677deffffff2b206c0692db752a0005e00378063ffe494924449400002409000ffffffffffcc92bffffdab6f471f3cf3db6dffb551466ebbaa0bbb6db680dbb80a02d0e07818067fffcf7fffffffd759beefade
  | 2, 0 => 0x7165965fc011fc3f17cfe3fbe72b6db6ffdb77fffe978febf3ffe924923ffd1095ffffe4a93ae53f93f97fffffffffe03ff48fc05b6db7000aa03c0000495215ffdb6db5fffffffedb544a92173fb6db6bfffbadfffffedf93ae7d249247ffbbb6bffffdbf6f5c
  | 2, 1 => 0xfffffffdb6ffdaa492a6d5b1464fc9fca492444afff80ffe43fca001ff29a4029ddb68800007f47cf3cf7fe7cffdd719baceada8492492db6ffda8000025490019fbef3dffffffff7defeffbf799ffff81b6ffdb5fff57fffffe25b6d86000000014d3bed5b782
  | 2, 2 => 0x300006100000000410800000431618619ffeabf875d66e93ab483e71e73fe7cffdebacdd7756f4adb6dbc9244495201424090a37fffffdffbffff7ffffffffffe1f7df7fc71f1e771c66f33cbaec00038c41000421042000001091201201249112bffe01bf005c
  | 2, 3 => 0xfffffffffffffffefbb7ddf5fffffffff24911255b6ffb56de8dedb6db40000000924a920485187cf3cf71c7dfffc719baeeade9f9e79efffffffffebf77dddbd1e38e39fffebfe75d66eb3ab699fb7f809248895fff57ffdbfe3830c308000000020840401021
  | 2, 4 => 0xaeda6dafffffffffff337ed4b9f6db6dbfc823f87f27cfc3f3cc3cf3cf78e3c7fce38cdf67d7ddbfb7fbdb6d55bffff43ff90ff2ffc7fcff9f3ff7fff37ffd5fd9ffff3dfffffffe5944dab6379bffe923beffd20fffdfffff8000002db800005be000000000ff
  | 2, 5 => 0x47ffc92492ff4bc9255ffffe18365965a00000005b47eb52da8dedb6db52491000b6dff6adbd1878e38e71dfb71bc779f8fe3ce0104104fc011fc3a030741d1a52b6db6ffffbbfd7e978fc3f3cd1ffe001b6ffdb56db57ffffae078e38e75d7bf59cf3bfbfefca
  | 2, 6 => 0x8f9e79efffcc92baeb35094504000000049266daa49004a921719ffff800022000924012048503db6db6fe008fe1fdbfff5fff3112492500000002d03c5a169470924925fffffffa49004a921703cf3cf78e3c38ce38cde67975c2492497f6ddffe924012a485c
  | 2, 7 => 0xf1c71ce38f0e339e77f3bcf95f492491f7c88007beff2549c03bb6db680ffb80f036080500063bf0ff09249112bffe67ff15fdb8006dab6d00b7f6daa00000b91f3cf3dffff9e775d66e338b294006004000000000032000a8093f03f01249112bffeafff27fc
  | 2, 8 => 0xfffffffda499daad93e7e1f946000000000066da800004a921703c71c73aebd7ace38dfc677e51c001b680000001249500000a3b80036db6d00b436daa00001e6d4924900000000016870140c004492497f6ddff5fdbf7ffffff800000036008b60d80a1b06c50
  | 2, 9 => 0x47df000492ff4809255f7fde019fff411ffffe9077defffffc00fff3ff7ce3c3ccf3cede67975fffffffc9244495249524090a3ffdf7defffffffffffff7fdfbd7ffdffffffffffffffeffffbfcfff3ff7f8247f8fe4f9f87e79b52492400db300a07e1c0f030c
  | 2, 10 => 0x8492492fffffffdb6d5b7edeb80000000db6eedaa49004a921703e79e7b8e3eb8fe38cdc77167009249280000000000024090a38492492fe499fe9200024090a0ffff6da925fe905b6ffffffe8d0db60000000000249576adb80024924036dffb6a924012a485c
  | 2, 11 => 0xffe97e8fff66257ffffffe4ff8b01b01a00000000007f002dc0ffffedb7ffffff0ffffffffff9bbffff2fedfffebfffefffffff0492492000bbffc000025490b900009256da016fa490000001710924001249dd2024956dfb7806ffffdfffffffffff7ffffffff
  | 2, 12 => 0xe7ffff2ffffffffffd5ffffff9d49249007e880001f870140c02e001ffe490024a924a8000051ff6d9247ffffa41ffffdbf6f0027f27e06dbff6d7ffc07fe91f9092492407fdc078090002800309f81f81b6dddb5fff57ffb7fe4c0000fc920049400150000003
  | 2, 13 => 0x5b6800000bb48000006d5b001fefbefbfffebfe7ffffff7ffeffffffffffffffffffffffffffe40d80d01b660140001c000300fffffffffffffffffea7ffb1ffffffffffffffffffffffffffffffffffffff324adb6a9204851ebffedbfffffffffb7efffffff
  | 2, 14 => 0xffffffffffddfebfffffebffe7ffffffffdb77ffffffcffff3ffffffd73fffffacfffffffffe57fffd244924400124952409000eedb6da0248802809020000001ffffffffc911257f27cb42d28f1fff24bfffffff49201b56c2e7ff6ff6fffbbfebfffffffffff
  | 2, 15 => 0xc7ff800fffff481b6d5ffffe01fffffd1ffffedafffffffffff016db6dc002224a00001204851fffffffffb7fff5fdbfffffff3ffffedaffffffffffffffffeb9ffff491fff98007ffffb56dc0216db24bfffffff6d251fd7e2e7fffffffbefd7bffffdbfff2ff
  | 3, 0 => 0xfffffffffcf9ffbff3f7f9fdf7fffffffffffffffffffffffffe1248003ffffd20492009524007fffffffdf7ffddefbffffffebfffffffffffffffffffffffffff6db491ffeaa907fffffd7fc02e000922db40000db6a80000007ffffffffff75bffffffffb7ff
  | 3, 1 => 0x7fffffffffffffffedf3fafcffffffffffffffdabfffffffff47fff6ff5ffffffffffffffdbff2dfdbfdffffffffffff1fffe7f93f03f07e499febffe03ff48fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 397 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 397 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 397 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 397 then wireAt i else 0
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
  | 5 => 1
  | 6 => 89
  | 7 => 915
  | 8 => 647
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb827c070
  | 6, 0 => 0xbd4a7aa0bce18dccbc5819fcbb564fa5b878ea9bb7475a27b122341ab0cfbc15abd12954a7287ff0a6789243a5c3bba6a2248bc0a0bd73ee9c696d6b8ffe208c8bca37bb8a40f1268848f5f1837391457c609c6c78e77e5a77ba2e747424d5466d92bfd56c3b3ed0684fff4e66b312ae6371d02562d3e34d5fdbb7ae5c4808005bb1971b59fd5def54b5594554423f9a52156d804bec5cb1490f44fa4702792d3d4b0fe63b8ad5a136d2d65a359eb86232af7688315407142e4448f12df589dc231657a41836442517e4f23c16ed646b131c28821131a3fa102c18bb0f4435e50e7bbb700cd928c5098917900944bef209045ede03b05eec0370393600adb868
  | 6, 1 => 0xff681380fb269130f84c5da8f52eadc8f3f85725f2bfdd2cf260d003ef738f73ea936afbe4d84ca6dfd7dfabde52286ddb81f286d7c7f8d9d4beed01d32b4c10d21db516d090d974d059d573cd708399cc4c08f4ca748690c413f2ecc129aa01bdf986be
  | 7, 0 => 0xdac57240d2eb4f20d1c85c60c9dd05f0c7697f70c51f0e90c33e2950b4507a70b20270b0ad0f4b90a91bd830a8682730a5779500a106d0709f9386e09f56c9e09ecdd2d0975d7d2093deaba08ff991c08ff05a50898c72f085d631f0854b3340822785407afb53307847ea5076ca8b50758499e06eb86ba06e2624606b831c8067b72fa06774d0f06702c4b0653c13a062261d5060dadcc05e56fe505a4cc090573648d0508f76c04c274a204bc78390488472a047e33be04311bd203f20bed03d63cb303ab2eb5036ac1880369e46e034829b803436add02e6c1d80285c8da026759ff025be68501d9bbc601cb171101c0a2e700e3454100ddacaa00957acb
  | 7, 1 => 0x1e0a49531e01f7391dd37b561d54a8761caf01861cadccc41c1b4f211c159b971c0afee41bf5e1041bd8fca61b8667f21b4ae3291af33dff1ad317441abab8251a42a17d1a2f8b2919f698881931313f190d62d619011df918fa936918485866182bcf83181c0ca317f82e6017de050d17c1adc517bf34b4175808f016658c1a166030cc165ad6cc163d5819152e337514403d95143cdd4213a6280e139f8e6f137d159a13675ed813525e14134569fd130fd46b12f79db51297dbf81295148f124f981e12468c3812373fbc12344f22120d0f3e11ed677b11cfb3ee1198e55d11949130119315e1115dfbf910b7f35f10a1038e105fae6e100cd41a0f944e60
  | 7, 2 => 0x3084f21b2f3b37e52f30353c2ebf4c122eae8b412e71f55e2e2d98992e1eaf742e08965c2dce62892d81fb0b2d3c4e342cf997152cd3970b2cbc75032c46766c2bdfc8002ba14e5f2b87e9732b03ffa72ae907422acf5be02a81916a2a5c92ff29ab40a1296063cd2931c02928b5ac202891e9e22879f2b528727a44283e128927805611276fbca326cf67d3268b5817265d765725fbf88525c134f624b2ba8123f4142323c3d3e623bd7fd623a126b022fa8dcb22cbbd5722bed460222105b1221f48e1221d024921f97daf21811b9d2141864720b3177420917237208cfc252086e9f0202c095d2014f6c61ff036351f4709081e9c7e4d1e6a2cb51e4bb917
  | 7, 3 => 0x42d1484942bf322f420c42fc412de94d407d2a90405a00c3403b1c193fbaa9753f61959f3ea0d5ee3e70278a3e64f3fa3e60d2653e5784fc3e2400eb3d2f48c03c6736603c1464d73c0b48e53bc964ca3bc6ce883b9c97af3b8dcaae3b4aeb913ac20c3b3a98b8af3a676995393e2975393dcc74393070e1384608913804dfb937ed4d1737ea356937d726b937535db6373c43c537246ae436e9b4de36b1bf2b36823e5536633b5d3652973f3642a918362166ce35d2ac5935ad2d643582d5673535c06535284d1a34fe19b334b1ebf233a87e5b3394978f338ad1503382ae1f32fc7c1032607e9c321c086431fa58a830e893b330e2f8b830cc821c30be6335
  | 7, 4 => 0x55a240695476faa35463fdb55442c47554340bc05422d80d541c01f05402e19b53f4d42853ab03fa539ee276536a91e252ffcd5b52f5349d529eb812522f5c7a51ff286251faa842518effe45172d670511a28bf50ffbcde508cb8125052a9ec5025c54b4fd0fd9e4fc893494ea8df604e924c5f4deb8f024dcababa4daf738d4d9065bf4d4045134d11f1314cdeec904c83a5fa4c1f5fb94bf7bf074bec6c984bda97b44b4b224f4af7ca634add0e754ad4bf8d4a80849f4a3d53c24a1e2fb049dd75b748c7247a48a7e7ea480d3d3747575b0e461875a545d30e8d459003fa4575c7ca453a480944c5664a449cab7f446036eb4434ab204417dafc4316f3cd
  | 7, 5 => 0x6819602567f8662167dd3c0867a26e0d67506bad66c92d0466a570c9662ec62464e7d4c564e4a61b649f9cbd63e67dd563e0daa3639ff5ea632f3cb562f6364962e3bf6262d1bbfe62ccf2c4627501436201cc4d61ff91fb61434150612fa23b6118014a610e0eaf6026668c5f57bf115f4173ee5f0625af5ef28c9d5e7a70745e5e39bd5e4d2a625e2af37d5e0501665ddd122b5d6411ef5d2738d75d1647795ce7a7d85c33a1f05c19f3645be9bf4c5bd90eab5ae63bb05a3f1ea55a25d2055a0cd13059fde2ca59f643b9598fc8a558e63e39587c4011585f81d55821f3d6571f670657070c4f56b3893556996fef56887ab05644c5d055e5f96d55d71e3d
  | 7, 6 => 0x7c8e66227c14b8b77b6690d07b4e07a07b3c6fc47b2246947a9af9cf7a8977857a36134c7a33cbf279f6d08479d5109f78af36c178975718783dceec7763229c77210dc9768628ac7679e2cb7635c7567609b9cf758df98c7567283f7548ba4d7538d0a17533679173a2ad45736600f4731551ac72b66a12729ab36a72723b4772562a0c722a8a6e720bcf6a71d703ac7168e67070abd6ca706e71056f61bd9c6e295eb96df22b9e6de78ef06da1d0876d835fa16cb71cf26c8448876bf1dd566ba5a53a6b9f19b56b828e3b6b7f01cc6b4b6bdd6af397156a5d6d8d69fc764669c6793a69a1ff3169745b9668f996fa68ca457668c9207468c12fd06889e073
  | 7, 7 => 0x8f0e14ce8eec82708ee289038e112fb38d43f40c8d31ab898cea8bc68ce6217b8c5bedf68c3f7de58bcf54e98b1197d98b02c9b08ac96ee18ab5742a8a8a0eb68a6c67b38a43d42989a81592894eb3d188f805f588de689b87ef607b878ee18486c2390086b926c886a4b7d68698f625867a8758862eae2a85c1d6c3852c864884d3cffb84d1ef858422344c841b1ca483f258eb83b60a8a83af0ef98395fa12837e504a836a57f8833ce7a08327345182cf0947823e0c4581d3c32f81ae02be816145a28159c9f080e6c360809a22397f22958b7f16c98d7e36f1407e0913087deef83a7dd0fff87d870b357d6c15fc7d2cd0197d13eaf27d0061bb7caee35a
  | 7, 8 => 0xa1b1e8b9a17419bfa0fc0317a0d0ad3b9fd19a899f8d98769f473ef19f0023059ef5815a9ee33ce79e28e6169e103f359dede79d9d94ea5e9d693aad9d2c109c9d1eedb49d1cd3b69d1992669d16f8909ce760869cbc98229c5450049bd8e9f99bab27c59b680f909b096bbb9abc16a09a8f70539a76712c9a757b5a9a4e8b9a99d39a8b993a6305991a769d98d14287983e43a2983266ba97acbdb1979656a29752cf479726fb0a970770f096ffd3bf9699d7ee965eaf39958aec58957ed42b94e862f894be327a949f996d93d14b0e93921dff928f72799254013c9250f5f5923e8a8f919a97cf9113b1af9110daea90faa9729063591e900d9bf08fe4f708
  | 7, 9 => 0xb5100330b4287031b398956eb374fb76b357b0b5b34acaf8b309e63fb2e6f780b2e488ceb2df2d80b2b73e45b29efa65b1ea7882b1a32fb5b17be717b096b845b083ae49af39fd97af12edf9aecd5a69ae999dc1ae86b496ae42d19aadc0bf04ad8d2de5ad3ce00bac93430fac2d1129ac124d99aba21d90aba17a17ab53afa1aafffa6caa7b3ef3aa1d5a1caa06d6bfa9f54c86a9cf8fa6a9adfe84a960340ea93de178a8c8c70fa8b2df49a868787fa7beda6da6f7308ba6d67604a681b100a67bea5ba66ecf14a668c145a640357ba637c91aa5efcd55a5475634a4f402a5a4d55030a4d3afe8a46037bda3b10deea2d4b0bba28f9fb3a1f05e96a1d88848
  | 7, 10 => 0xc49e94e4c47e3942c465a25dc31dbbbfc2cff149c2cd0c77c2b50eb4c2a30e25c28f7a3bc1ef4465c18604b2c1816788c1609695c120a13bc0d2d6c5c0c41093c0ad2d79c0ad224fc04b1454c047c27ec03691f8c033dd35bff9f808bfb8d8f8bfa849dfbf40bc43bf0d2c90bebb03bdbe8be309be6838b1bdb64b1ebda6d551bd816734bd67066dbd5d6366bd339cbebc9c0c5fbbf8801ebb08f23ebae5d9d9ba98be81b9b17a84b9a197a3b97e3405b930698fb908a40ab9042b79b8d0c4b4b89f86c5b89a4bd5b88be143b7ae08a2b7a1f54db777c4cfb7599c14b739b4d9b736e016b6c626e1b6c19e31b655f301b653d341b5c9bb84b5a4d64fb5a174f8
  | 7, 11 => 0xd7b762f6d79fc674d74b9fccd72631afd723b091d6fde017d6dfe4e7d6724d8dd4f9c91cd4a2d4acd46a395dd42cda16d3c5372bd39c51fed3984e2ad3641df7d350b9d6d31ed56bd31eb0b6d2f411f7d2ba8ec5d2847799d1b12bfdd168923cd12d17d1d10f2d3ad09a36e9d02833bacfb91ec9cf81ad46cebd5b67ce860bb7ce85770ace3ec4abce2061b1ce143b7dcdf784aecde4a846cdd1fc9ccd679067cd3d5fe9cd27f3c5cbc5e90bcbc0b069cb1388dccaf61bb6ca8e7499ca82e4d1ca6dabcfca413250ca31ef17ca0578e5c9e741a6c9c5d4fdc9911ba5c96a27d9c8bc96b5c87414b8c861f688c6db6c58c6ac3bd8c57678aac5411131c4ffd09c
  | 7, 12 => 0xe87e4c4ee804970ae7c77049e7911db5e776c717e6e25abfe6d02b6de6af0601e6904ae3e668c321e6422b07e5fdd998e5eb0704e5e7e021e55f3bdfe4802607e459506ae453c108e3e840e8e3c85480e32084a6e2bad37ce2a5312be29b2344e2443485e20e9720e208b0c0e1d4d8ede1bae64ae11b01c6e0f8803fe0c3e70de0277a65dfcc4edcdfc005fcdf6a9961df108b66debbf3e3dea88205dd777b33dd1950dedc9f5b07dc71d6f2dc185a64dc16dd87dbf4f892db57c61adb17a115db126aabdae8fa02daca731edac952a4da9b2f8cda880b28da6b6eeed9c529f5d969bdaed962ace9d9541a87d9521e35d8c02ba6d8726130d8465216d7fcaa73
  | 7, 13 => 0xfb449628faa106b5fa72eb9afa03ea7bf9fde3c6f9f3480af9dc8960f9ceb346f9a9375ef986b781f9477ba4f946e153f8b10098f84907b6f7efff24f7b43823f7aedcd5f72cb833f713aa55f6bee892f6be1b59f64e45d9f5ef83e5f5c285e8f5aa601df5a78820f559bdaaf49dd205f4216b0bf3cf99bdf3077764f2f92d24f2f19ae5f264f621f1f919cef1a50e6ef10f8f43f105b191f0934123efc08131ef505835ef2bee39eefdf988ee5ea42fee587d50edaa811fed828e9eed688ed1ed0991efecdf4bdaecd6a87febbf6fd7eba62559eb8e4cddeb81f638eb7e8b1eeb7388ebeb5b6847eab87239eab07953e9f30323e9a35f3de95de944e8c2d4b1
  | 7, 14 => 0xffdf9f6aff68985bff5e4a71ff3d0c90feda9194fec11671fde618fefdacc1effd9c6aa0fd8d0b63fd3cf676fd3b8b21fcef2995fcd3c5d1fccd9adefc6ebbb2fc29c4fafc09642efb914d86
  | 8, 0 => 0x15ecdf7b15c9f8f4143b447a13d5d6711398ef5013172ba7127e08431212504611f56dd811aa665d1133706110fb98ac1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0ebc67fb0e6e27760e0815b50dd52f760dcb36fc0dc84fe20c773f860c6a0e1c0c0d30c80abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c1565089b0806089092cb0833f08107db97c8074f616d074f518406f85203069910f8068a022605dedabf053879fc04d92638048b09aa0455b2390449746d04372296040b579703c5ab72030b9f2e02b2e7c002aad2c5029f3d0302364b0c01dbcf0800e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x31f62cad31a90883315793512efb36e42ee480802e5ad0f42e1d54c32d5db3a82d194d4a2c76797b2c07c3d52b7606152b6edaf12adb030f2a709c152a4383fa2a03bd0c29c14690299e18fb298a64c92946da27292cd5a028f77bf628c93b4a2770017727335ae8265163082629e4ba254a64ef24ebbc022406283b23c8f7f12337f35b22e9472922e2f89f22cbe4a522a83ace2272cfa3224ab559209f67771fdcceb81f6c42e51f598dcd1f233dd11e9031351e4a28f41dedaf2f1c726da01c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1ac0a68719cec221194af0fa191da05118f6971718d249fc182316f117beeb921795e897165c0719
  | 8, 2 => 0x4732c7a14719203d465f8381462e36a1460f732745c4a49d455186bb45189047451304ac4506208844cc331244bce07c43007ac44273a13c41bedf3841579f7d4127055141063c8740fbaa5140f5ba4240c24e17404f1c0b3ff68f7c3f565a033f3c68383ef803273edf9d383e95daab3d79f0be3d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53bef7fd43bec44403b772aa23b6203c23acd677c3ac240543a5d6d8d3a3de66b379bce51378e462f37839df3375cae6737599ab236b8da2f36703f89360b263135fd664935d682b2357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f32c6f13132624d2e321af598
  | 8, 3 => 0x5ec4e5225e1b5cf35dfdfb1f5d9313835d2be6265d17cb925c99a7b05b642e405abc8ed05ab1743c58d9d4175843cc145709eed657071c3856f6dacc56cab3625648323b5628883b55802c595531749d551bf51d54faa4b654e7127f54acda40549491a2547a381d53af9a6d5398c6f2536d36bc530624a652d9dbb35288adbf528823fa51e8ca485169f3c25148bef55146eedb4fd261444fb656414f67b15a4f47666b4f3dc68f4f23b3f54ee79c974ddd2f934d654bd94d6518eb4d4d1ae64d1f0d0a4ceeee9e4ca88dbe4c976bcf4c197ce34beff0934b8bd0864b68370a4b1a6c944ad6c4c9498803884982a83a493fdda948f2133348729a8747aa8650
  | 8, 4 => 0x769239d87610422375a338447583527674b531aa7433b9e77432ac4a74202eff73f2d57473c806ee731551ac723112c271e3484c716e180b712eded3712464306ff842d26fe334a96fdfd4706fc23a426f7703606efb5b9c6def1a866dc9ac696ce1db266ccba2d86c7230226c3fb0cc6c2af9786c21c35c6be59fe46ba28d866b6945db6a43e06669f7689d69f47773698745fb696c7d4d68cac957687be4eb686b79bd67c38335670c27f966ef426166a83bea668492776673a3f3661c891c65ac0cb865a9e554658d4dec657e3cb1650d0185640b0b2163e0daa3638c7ff9632cf89862af0649623d59bb61ef8f4561ea5a3f611f4c9560e283725f007002
  | 8, 5 => 0x8e8a72468dbb17a38d8d8c8c8d6196138d217f1f8cf9d90f8cf5db518cac0e998ca08ee28c564a1f8c2c63ac8bd5dd3d8b44b64e8af104c38abc432d8a80765f8a2c30a989aaf21e891d8b73890870db887d9a7e8870e3ea87d44ae6878f7c00878bfb77873abcfc85618e7785096e7584a4eb09847d64f584515c6283f51b8583a7510f8245fc6c81825f168166b812814eb243813494a080bf2f298059a252800163fe7fd0a08c7fc58d287f3218677e66cd0b7e22d36f7e1a41d17e1902957d7af2fe7cd1c3137cc8d37b7c5139427bf5a68f7b71e4607b0410d47a73dcc57a72d59579eed83c79eac4a479925e63796de2c778684b4e775fe21d77039448
  | 8, 6 => 0xab8343f3ab74272caaa5def9aa913bfaaa8f5ebaa9dcb0daa9950cc8a9167427a854886da8249728a81a4110a787170ba7325707a637c91aa54897d8a445f1fca3bc95ada390573ea2bcd0bba250b03aa1b7ccb9a0cdf1f59f7083209f665d639e87d3649e6b37349e57715f9d88b8ae9d7dd3be9d5b9bb69d5b548d9d1eedb49c5f7a039c2db8489af4a6149a6fb1559a6434249a24df7599eba47299d191d898a02c33980b9786971576b396c7ac3d96bfd52d969dce7695f6170295dafd7595cf9faa95a5e4029575775e9430861d93ed392e936e5d7d92e0a5cc92b76c1d9292db5692586433916cbbed90bdf752904481bd8fb8059a8ed83cbc8e9eb3de
  | 8, 7 => 0xc57678aac550af1cc541960cc520b378c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc25b793ec23db30dc1c961a3c1a17268c13ca045c0b1d38bc0847af0bf932072beaa9bedbea0b357be46a967be3cff8dbda79e73bd29a123bcb47917bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba6412eaba5dd02cba193071b9a9397fb94a71c2b917cd8fb91526ddb8fca74cb8d96746b89cf869b87c35b6b7304f88b6d8d75bb6b87180b5f3d32ab55cf615b359fd8cb2716118b12b8a76b0ba412eafe6373aafdf0f0dafb0dd90aec60e88ae13f666acade3f4ac905a35ac88f15aac0707d9ac03c689abd1ae2f
  | 8, 8 => 0xe1daa23be1b418c1e1424fc0e052c65fe02ff8c6e0197569dfdc66f4df3041e7dd999779dd4e61d9dcdb46dbdb9620ccdb22e5a3da3e4308da1a38e2d9ce1a0cd962ace9d8a178c2d8a058a1d85ec19bd714b7dfd702bf77d6069045d56a2110d4faffb6d4a1fb70d4029aa7d3803890d33a43c5d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d1866965d170931fd12c9509d0a58c92d0a04b2ccfa4cb5dcf2bfc21cf2a06eace88a557cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb4a5d35cb0bf4d2cb078035cad798a1caada87dca30b375ca247a61c92832a7c88e04d1c7b2b977c78ef939c749d4ecc6ff1725c6fce2b0c6961c3bc5abd254
  | 8, 9 => 0xfbfa4a8afbb7c077fb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa551912fa15893bf9cf5244f98187cef9305a69f7e6f7f4f6ba45b7f6b1a46cf65a6128f60d202bf5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d294c6f2d2750bf1c13b9ff16dda4df110d2ecf0fa02bdf0cb414af0c94cbff09436cef02010b5ef56e089eda38237ed407379ed235708ec49cb77ec02065ceb937f53eb2abf7bea35130de9ece1f0e9b49d18e9b0e5b2e98d012ee955a311e90c618ae87f2d23e8327a9ee7b46f4be7a23e5ee7484ecae646e807e60659a2e6004226e5b9d19ce548998ee5443967e4f1973be48b24f7e39c45fae2b31bb3e1f7d916
  | 8, 10 => 0xff4ee851ff42f187fe02d276fdcbb131fdae81a5fd7c02acfc481500
  | 9, 0 => 0xfbb07c3febbf6fd7d292fa8ecbc2a3a1be137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x6c12a4040000000c000000380000008000000078830480800000018000000700000007853008100000001154122026c102409193008100000001254122026c1024080000000000000001540e2020000000c0000000c000000303895202000000000000000d2a03101300122020000000059048808000000400000005
  | 6, 1 => 0xa0000001caa05101000000062a004404000000040000004008952020000000c000000100000001858c1202000000078530081000000043040a2024a92840499050811b0409020000000500000002000000080000001800000030000000a000000080000001800000060000000e00000000000000080000000
  | 6, 2 => 0x6000000060000001c0000004000000030000000600000019320a1023040e2026080c4040000000f004a90100000000000000100000001400000028585420200000010000000180000002800000004a82c4040000000c000000000000005
  | 7, 0 => 0xb014404000000240003082000000040010220800000014b24a101365002020000000200000024000508200000002000000120000000400000050000000a00000010000000280000003e54c82020b01c4040000001c00808820000000900000011014008080000000800000030000001400018410000000100081104
  | 7, 1 => 0x14000000080000003800000090000001206008808240510100000005000000058132080a1a86101000000068682440400000021b0011010000000100000000000000100000000000000026a9a84058143080800000050081220200000006000000140060082611152020000000a00000020002088200000002
  | 7, 2 => 0x30244040000000c0000000808162020000001200000001b280101000551028aa2840400000004000b0810000000984a1040400000008000000500000003000000140000001c0007082000000020901c404000000240000001000000000000000c00000000000000280000004000822080000000c000000385812202
  | 7, 3 => 0x282080000000c0000001000000096a9a84051500880824071010000000300000002000384100000003818122020000000a0030040800000038541220200024209953208080000005000000040b014404000000200000002164802020000001200028408000000380000001001282041405480b008a90102812202
  | 7, 4 => 0x14000000100000001018c92020002c208140548080000002808c12020000000800000008000000100000009000000100000000c00000040000000500000004000000282c09101000000020901c4040000002400000044540a2020000001400000008000b082304c020200000014000000080000000e0095202
  | 7, 5 => 0x20000002400090810000000100000014000000252a071010000000900000003853208080000004800000090101440400000028b28a101038c92020008220800000025b28a1010000000400000006000000240000005000000030000000a000000061a8610100000003608144040000000c0c4a90100000002
  | 7, 6 => 0x6c12a4040001841004071010000000500000002000000140000001000000050000000c000000062a0b10100000007c022a4040635480800808826210d2020000000200000004000000480000001000000120000000400000008000000800000002000000240c01101000851020002420800000010000000485812202
  | 7, 7 => 0x141600880800000018000000700000006000000140000002000061028aa28404994508080000003800000010000000a163048080000004800411040000000400018411320a1010000a1040000000600000021aa0710100000009000000100000002400000030000000a0000000600000008000000080000002
  | 7, 8 => 0xc0a184040000000c0000000848952020000001000000021b28a10100000000002282040e028809920910116494202000142040003840800000018000000a0000000600000004000000480002102000000020000001800000020180a20200000010000000080000004000000020101440419450808000000280000005
  | 7, 9 => 0xa000000281c0910101802202000822098843480800000018004110400000004000000200000001800000030000000994028809284a901464c8202000000140000000c000b0820000000800000012590488080000004b65002020000000c000000170264101018122020000001200000028000000100000008
  | 7, 10 => 0xc000000062a8a1010580a202070144040000000400000010000000a000000120000002400000010000000a6c828404c5028809aa09101058022020000000e02038808000000500041104000000120040440800000050180a2020000000ac5008809b04a9010000000101024404d8204810000908200000002
  | 7, 11 => 0x2022080000001800000010000000a000000020e04880800000050000000a60980404000384100000000000000090000000400000024004a081164802020000000a550288080000001000000030000001519050808000000500000002000000040604880800000028000e1040000000c00000004042a90100000003
  | 7, 12 => 0x602350808000000465002202000000121631480800000028000000a86a18404000000100c0b1010000000300000008003004110040901000000030000001588304808000000080000003000000121405480800000018480a20200000012590508080000004e009520200000010c9320808000000100000002
  | 7, 13 => 0x9014404000000240000004000000010000000515038809b04a901000c81020000001200000018000000480000006010244041615480800000028000000500000002942548080c05101365142026a0144040000002a2a0310100000007001022080000000c2c071010000000a00024205014008080c0110100000003
  | 7, 14 => 0x20020441000000010000000500000012000184080000003000121040000000909420808000a082038c120200000006000000200c0110100000004000000140000000400000018000000a000000060000002400000020001210400000012000000200000001818c12020000000200000020000000180016102
  | 7, 15 => 0x101440400000008328a1010000000a0000000a0243480800000018000000500000012160188082c6a101000c010200000008c93208080000002654c82020000000400000024000000126514202000000100000001800000040080e202000000109905080800808820000000a0000000400000010000000500000002
  | 7, 16 => 0x8a8244040600880b1086901304c0202c0a184040000000c0000001250952026c01440519320808002a081000000060000000400038410b24a1010000000a000822080010440800000020000000100000006000000182c091010000000a000000040005840800000014340a2020002420800404410000000180000004
  | 7, 17 => 0x1215028808000508236414202ca0244040000002000000050000000a0101c404000000070a64101354d4202000000021500880800000010000000900014204000184100c051011651420200000012000000200007081000000036c12a404000000040000004000000030000000581320808002088236414202
  | 7, 18 => 0x600000024000000080000001000000100000002800000008000000ac221a404000000182c05101000000070000000d190508082c8690100000008c022a40400000004000000180812202000000040000002800000048000000200000006160088080000004800000000701440400000024000000230412202
  | 7, 19 => 0x242080000002404071010008110400000012000000080000000800000000502c404160188080c071010000000a0000000c000000210040901620c120200000002000000000000001000000032c8284040000001c0000004b24c8202000000140000000c0000004800000060001c2040040441000000008000000a
  | 7, 20 => 0xc20855038808000000080081104000242040000001000000040000000900000010000000140000002000000090000000200000018000000100000008000000041603880800000014050020200014208160288080000001054162020000000200000018000b08200014102001822040000000c000000505015202
  | 7, 21 => 0x42040000000c0000003000000010000001402048808000000180014104002122040002841024051010000000200014208000000240000000800000036ca004041904880800000030000000100000004000000040000005000000070020a204004044100000002800000040000000600000014000000100812202
  | 7, 22 => 0x8aa284040000001c00000030000000100000004000000040464901000161040b01440400000008000000300000002001802080000001c0000004800000020000000400000000000000400000009000000020000001800808820000000700000012000000261284101364122020901440400058408000000000000001
  | 7, 23 => 0x6a9a8404000000042c09101000161040901c40400000004000b0820000000400000004004304080000001b1412202002022080000000c144a901000000082c9004040000001c000000080000002000000060025440814649010181220200000014060388080000004800000080112a40595320809b00910100000003
  | 7, 24 => 0x140000000800090820000000400000012000000240000000000000036a804404000284102c0910115412202000000140000002800000050000000900000004000000040000001800000050000001400008410004088200016104000000100000840b004a901001011040000c20800204410000000400041104
  | 7, 25 => 0xe000000080c05101000000060b192404000000080000001000000056ca284040000000c0000003000000090321a404000000280000005620c12020000000c000000240c011016210d202c2990404000000280000001800000014a12a404594508080000000c64c82020000001400000025aa0510100000002
  | 7, 26 => 0x100005841014031014641420200000006000000040000004018122026a0244040000001800000026541220200000014000000281c051010000000a4c824404002044100405101000000020721a4040000000c0000004b6414202c022a40400000008000000480000003000000060e0088082c4a9010000000a
  | 7, 27 => 0xc418240400000020000000500081104000000040000001c00000018480a2024ca2840400000028b20a101000000010001c2058d05880800000010280e2020301c40400000025320a101000000056a82c40415018808040910100000006000000120000000400000050000000700000010000000082c0110100000001
  | 7, 28 => 0x584080405101000000020ca2840400000024000000080000002000000020000000c2c0310100000001c012a404000000080000001800000010000000a802048082a071010000e104
  | 8, 0 => 0x1c2040000840800800810008510200000014000000240000004800000040000420400000008002a8810000e10200014204000000100000001000000090000c2040000000c00000020000000500000010004344080064081000d5102000042040040440800000048000e102000000040001840800860810000a104
  | 8, 1 => 0x2c208000000040009082000000030022a20400018408004a88100114102000000120002840800000048000000a0000000a004044080000004800000020001c2040000002400408820000000400000004000084080020881000161020008220800000024006408100012102000000060000000c000708100016102
  | 8, 2 => 0x12000284080003081000c91020000000800000008000108100000001000000100004840800050810000000a00182204004044100000002000000010002c204003504080001081000000040018220400000008000000080000003000000140000000c000a8810000e1020002c20400038410000000480000004
  | 8, 3 => 0x180204003004080000005001091020020a2040000001000000050000000300000008002004080000000800c91020000001400354408000908100015102001282040003840800000018000000200000008000484080009081000000030002c2040005440800808820000a102000242040000000800030810000000a
  | 8, 4 => 0x12000000100000002000161020000000e00008408004088100000008001022040000001000090810000000800000012000484080000001000141020020020400048410000b0820000000800000010000284080000001000000020002c20400048408000000200016102001aa20400000010008a8810000e102
  | 8, 5 => 0x1200000010000a08100000008000aa2040031440800000020000000200202208000000240064881000000020000000800420408000000180000003000000120000000800000020000000a0000000c0003840800000020000a1020000000600000008000000480000004000000040000001000000048000a102
  | 8, 6 => 0xa0000000c0000002001011040001c2040000001000640810004110400014208000384080042881000c11020000000400000028000000200101102000000020000002400000048000e1040008220400154408000308100006104001022080043040800000010000610200000012000000040009081000d5102
  | 8, 7 => 0x21a204000000240000005000000020012a204000000280086081000061020001c2080000002800000050000000300228204000084080000002000000030012a204000000280086881000000040002c2040000000400010810000000a00000014000284080007081000000080000000600000010000000500000008
  | 8, 8 => 0x100000002400808820000000600000008000284080000001800000020000000800324408000508100055102001a82040001840800000010000000a001822040000002800010810000000a0002c20800000010000000100000004000042040000000400000008000000a0000001200038408000000100012102
  | 8, 9 => 0x1200028410004a88100000002000000120001840800000020010d1020021220400000010000908100006104001022080020040800000018000000300024204000000100000004800000040000000600250408000908100000004000000140000000400000018000e1020002a20400420408000000200000003
  | 8, 10 => 0x14000284100000000801001020000000c0000002800070810008110200000004000484080009081000161020000c208001044080000001000811040000000800058408000708100014102000000020000000c0003081000000040001420400038408008488100105102000242080000000c000000500105102
  | 8, 11 => 0x200000024000108100000002002102040000000400000018000000a0000001000000008008088200016104001002040004840800628810000000300000000000000080062881000000040002c2040000001000000050011510200000012000000200000005000000040000000200000008000000100000009
  | 8, 12 => 0x120000002400050820000000a0019020400000010000708100085102000242040005841000030820008110400000002001544080000005000000060000000400000024000508100006102000000120000000400000008000000100000002003544080005081000021020002c2040000001c000000480000004
  | 8, 13 => 0x140000002400000020000000300000006000384100000000800000030002c204000084080000000800000040002c204000000080000005000000090000000600000024008a881000c010200228204000000040009081000000040008220800000010000000200000009000242080035040800000040000a102
  | 8, 14 => 0x1400000010000108100055102001282040001841000868810000000a0010220800000010000908100000009000000080005440800000020000610200000002000000280064881000000040002c2080002840800000038000a10200000004000000100020882000061020000000a00008408000508100002102
  | 8, 15 => 0x2c2040010441000010810000a1020001c20400000010006088100041102000000080000000c0000004800161020001c204000000280000001800000090000001200000008008488100006102000142040040440800050820000000700000008002004080000005000061020000001400000024008608100000008
  | 8, 16 => 0x12001044100000001800000040001c2080000001000000020000a1020020220800000028004a8810001610200004204000000080000002000021020000000c004504080040881000000020002c2040000002000000018000000400024208000000240000002000000030002820400000010000000100016102
  | 8, 17 => 0x4204000000280000003800121020000001400000004000000500000001000000000000002400070820000000a0000000200018408000000480000002000042040000000800050820000000400000012003504080060881000c51020000000400000004000b081000000090000000e00250408000b08200000003
  | 8, 18 => 0x24204000484100000002000000090001c20400048408000708100000009000000100010441000828810000000a000000020000002800428810000a1020000001200000010008a88100000008001802040001840800000040000000100014204000000200000002800161020000000800000028000908100000009
  | 8, 19 => 0x10220800000020000908200016102000000060000002400000050000000a00000012000000040000005000121020000001400028408000000500000009000000080003841000000008000e10200000004000284080000004800021020000420400400408004a881000000020018a20400000010000108100000003
  | 8, 20 => 0x240000005000d41020000c20800000004008408100006104
  | 9, 0 => 0x1000000010000000200000004000000080000001000000040000000400000008000000100000002000000040000001000000010000000200000004000000080000002000000020000000800000010000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 7 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 8 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 9 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 10 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 105 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 105 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 751 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 751 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 536 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 536 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920937012756076193203873644544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100863__k11_aux

theorem PEqualNP.Outside.V_meta_100863__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937012756076193203873644544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937012756076193203873644544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100863__k11_aux.upper, PEqualNP.Outside.V_meta_100863__k11_aux.lower⟩
