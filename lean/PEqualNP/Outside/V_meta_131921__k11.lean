import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131921__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x8833883388338833883388338833883388338833883388338833883388338833
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x9999333399993333999933339999333399993333999933339999333399993333
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x3333333300330033333333330033003333333333003300333333333300330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xfff0fff00ff00ff0fff0fff00ff00ff0fff0fff00ff00ff0fff0fff00ff00ff
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xa833a833a833a833a833a833a833a833a833a833a833a833a833a833a833a833
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8899883388998833889988338899883388998833889988338899883388998833
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa055a0ffa055a0ffa055a0ffa055a0ffa055a0ffa055a0ffa055a0ffa055a0ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb33bb3388338833bb33bb3388338833bb33bb3388338833bb33bb3388338833
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xafffafffa0ffa0ffafffafffa0ffa0ffafffafffa0ffa0ffafffafffa0ffa0ff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x333033300330033033303330033003303330333003300330333033300330033
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xbbbb333399993333bbbb333399993333bbbb333399993333bbbb333399993333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa899a833a899a833a899a833a899a833a899a833a899a833a899a833a899a833
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xab33ab33a833a833ab33ab33a833a833ab33ab33a833a833ab33ab33a833a833
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbbbbb3388998833bbbbbb3388998833bbbbbb3388998833bbbbbb3388998833
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xafffafffa055a0ffafffafffa055a0ffafffafffa055a0ffafffafffa055a0ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xabbbab33a899a833abbbab33a899a833abbbab33a899a833abbbab33a899a833
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (3, 11), (9, 11), (10, 11)]
def r1sG : List Nat := [2, 8, 3, 9, 3, 9, 10]
def r2sG : List Nat := [0, 0, 1, 1, 11, 11, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x68659dd021e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1443aba9e2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3803e1c3e0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (17, 1), (3, 19), (17, 16), (18, 16), (17, 19), (18, 19)]
def r1sG : List Nat := [2, 3, 17, 3, 17, 18, 17, 18]
def r2sG : List Nat := [0, 1, 1, 19, 16, 16, 19, 19]
def mpG : Nat := 0xff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdc7a437185cde0b66163f89b
  | 3, 0 => 0x85cde0b67b147c0a2ef3eba12468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000a000a0000f30003a0000c000c5000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13228882
  | 3, 0, 0 => 0xa2d599a8f1a66c3
  | 4, 0, 0 => 0x18d3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf45e0b5454abab
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8ce0737c8c837
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (8, 40), (34, 32), (42, 40)]
def r1sG : List Nat := [2, 8, 8, 34, 42]
def r2sG : List Nat := [0, 0, 40, 32, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [46360581636096]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x62d9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7280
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(8, 0), (12, 4), (8, 40), (44, 36), (44, 40)]
def r1sG : List Nat := [8, 12, 8, 44, 44]
def r2sG : List Nat := [0, 4, 40, 36, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [48568228380672]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_11

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (3, 11), (3, 19), (9, 11), (10, 11), (17, 16), (18, 16), (24, 16), (17, 19), (18, 19), (25, 27), (26, 27)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 3, 3, 9, 10, 17, 18, 24, 17, 18, 25, 26]
def r2sG : List Nat := [0, 0, 1, 1, 1, 11, 19, 11, 11, 16, 16, 16, 19, 19, 27, 27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc0100ed186753f2049f520c837f3d1dc
  | 5, 0 => 0xfe59022bc60a764c9dfa85c56a603d982543baa605d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303f0f0000e0e0e0e8080808f0f0505f000f00c0c0c0ca0a0a0a
  | 0, 1 => 0x5050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32184628746254432104
  | 5, 0, 0 => 0x62074625105621075621085062184621045
  | 6, 0, 0 => 0x62104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5a9afe10f7fd0064ff13c98aa56552fc
  | 0, 1 => 0xad03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1ffe40f1fcf1e0fe43c1a0f1e0f1fc
  | 0, 1 => 0xe03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc98ce0ffa4f3b19f27bfa63d5ae1594cb9141e8c1bc9e2a9ff375079d277db19ad1e5af5edf49f837f4917d
  | 5, 0 => 0xe0c836d4dfc18511de06fcd5d6c30d039d824dfa9d277db17ce430df7ca810b7747c911a6a5fbd6e5ca6efbe551e2d114dec476039a06135256ff9441a9db4f60650cdc4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1004001080861010000000004108006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x17590b408
  | 5, 0 => 0x36db4d2492692
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (17, 1), (12, 4), (21, 5), (9, 13), (12, 13), (17, 16), (24, 16), (21, 20), (28, 20), (21, 29), (25, 29), (28, 29)]
def r1sG : List Nat := [8, 9, 17, 12, 21, 9, 12, 17, 24, 21, 28, 21, 25, 28]
def r2sG : List Nat := [0, 1, 1, 4, 5, 13, 13, 16, 16, 20, 20, 29, 29, 29]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf43165aee3941092
  | 4, 0 => 0xdc9a0b92d7564fbbd1c462c8931e10558658056664a36d5b5dceed5d57a08a914ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000222222220c0c0c0e2220000808080833003300c0c0c0c22222200
  | 0, 1 => 0x330033444444473333300c000c0000003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x716c4721b421644a21647216472964726342168472654
  | 5, 0, 0 => 0x72164
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe51ab6469da94284356bb961ab6
  | 0, 1 => 0xa949527fff912006b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe03876061f800e1c3860f9e3860
  | 0, 1 => 0x79f1e27fe0e18007f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (3, 11), (8, 40), (9, 11), (9, 41), (10, 11), (34, 32), (35, 33), (35, 43), (42, 40), (42, 43)]
def r1sG : List Nat := [2, 8, 3, 9, 3, 8, 9, 9, 10, 34, 35, 35, 42, 42]
def r2sG : List Nat := [0, 0, 1, 1, 11, 40, 11, 41, 11, 32, 33, 43, 40, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 3
  | 4 => 26
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7d5c7f84d0c6f83226bd32a
  | 4, 0 => 0xf90b99d8e3c20cb6e3443c2bdd7ddee5db984efbd9b2194bd28056b2d27c8c12cbef9e57bbba077aa6707a58a3d018118604eeea802877137f92c8017751a7d85c275ef0575ad51c55749f6c4b5faed740002ab53ea4b75f2906bf9c2095ce891f539d1d0fce1e70
  | 5, 0 => 0xfaf1cf88f14aad25bda03d2abaa424b4b4f5a5f55e0d94a054429f0f4f517d914d45e48736835fef2139d2cd126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0050500000505f0f00000000b0000000b0030300000303f0f0000000fc0c00000c0ca0000000a00
  | 0, 1 => 0x5000000050040400000404f0f00000c00a0a00000a0ab0b00000b0b8080000080800f0000000ff0f00000c0c
  | 0, 2 => 0xf0a00000f0ae0e00000e0ea0f00000a0ff0000000c00a0a0000080800000000303f0c00000f0cc0000000c00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5090ca41988203
  | 4, 0, 0 => 0x29c03429c2b438592441d8342c60c429c2f428549411c2c4105894284c9429c2e469c2c429d63441c2a428409441c264
  | 4, 0, 1 => 0x40589441c20429d4342c420429c354286a943d02c429cc3441c3342b0694
  | 5, 0, 0 => 0x20e16216e70b14053b06853860c529c2c1a80a70a90a70b12a53d82c5014e13200a162500538408589c2c5
  | 6, 0, 0 => 0x29c2c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7ab323f8000ea03abe15fc540c8
  | 0, 1 => 0xc48b301fc00cdc33f8c143857f15
  | 0, 2 => 0xf7fbfdd3b7710030500eaffff100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7c1223fa839f05abfeafa5429d0
  | 0, 1 => 0x4080000ffc2ddcfffe950183fff0
  | 0, 2 => 0xf7f2ddcbf7f9f0b74000fe7c2950
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 4 => 23
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xed377dd7e9cf9693e1b2107cd5cfd886d0ea6063bc5bab33ba27dbcbb3259888a8ff6ce3a4de4ea9a25de86f983c99278b9b63d77da013c77651d6b56800d64c53cfba324144b9063869959f256ffa8a12b841120edadb010cb37862
  | 5, 0 => 0xde0dcf38c26cf6d0bc0e117bb9e75b0cb1a546b7a82f04c78d81998788bebc24859934fd7b039cff4c77250b3869959f1ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100021000a10080100000000610000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x46544c9d1034ca040
  | 5, 0 => 0x2090490492
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (12, 4), (8, 40), (9, 13), (9, 41), (12, 13), (44, 36), (44, 40), (44, 45)]
def r1sG : List Nat := [8, 9, 12, 8, 9, 9, 12, 44, 44, 44]
def r2sG : List Nat := [0, 1, 4, 40, 13, 41, 13, 36, 40, 45]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [48568228380672]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc80ebdd480b37b3d7fefc1c26d6501a24800e4e83a35fac6
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc30300000303cc000000000303000003030cccc0000000330000003300c0000000c00222200002222
  | 0, 1 => 0xcccc0000c0c003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x924043408424074320642540432104
  | 5, 0, 0 => 0x32404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc3be03c4e03fff1032
  | 0, 1 => 0xf1000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15d2bca2d4ea37894272
  | 0, 1 => 0xff087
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
  | 4, 0 => 0xb012f50ba69388dd90d2d7500f07b674
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_44

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_19

namespace S_31
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (3, 11), (3, 19), (6, 4), (12, 4), (7, 5), (21, 5), (7, 15), (7, 23), (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (17, 16), (18, 16), (24, 16), (17, 19), (18, 19), (21, 20), (22, 20), (28, 20), (21, 23), (21, 29), (22, 23), (25, 27), (25, 29), (26, 27), (28, 29), (30, 31)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 3, 3, 6, 12, 7, 21, 7, 7, 9, 9, 10, 12, 14, 17, 18, 24, 17, 18, 21, 22, 28, 21, 21, 22, 25, 25, 26, 28, 30]
def r2sG : List Nat := [0, 0, 1, 1, 1, 11, 19, 4, 4, 5, 5, 15, 23, 11, 13, 11, 13, 15, 16, 16, 16, 19, 19, 20, 20, 20, 23, 29, 23, 27, 29, 27, 29, 31]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 7
  | 4 => 32
  | 5 => 133
  | 6 => 95
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0829141c37d15d0b8df4fb5a05163dd9e8d1b75836b38884d9d9ffa
  | 4, 0 => 0xf7a85bf8ed9d4ffae682227bdf4c10fad7370373d583b0f7c8f1cb02c4fdd996c3e779a7b864d283a64c4485a2ab6236a0c190f79b155dd290f9de4c8e0fe2618833a51f83721c4673d91a29691fe806677f4ada613b30385a79cf695567220550b331794dfe051940151b7b357fe13c19a45d5a18306c8b1178b33f0fb46ad7
  | 5, 0 => 0x868ff40382f79f147d08d5bc7c5b3b617952a7dd7648ca9375611ce6729114cc71977da96d3e2ec76b545d88694aa847680159ab664f053e655976f965282cab5bde0d5c5bbb5b6b5af3740955f250f25418a7e053f9558e5247e95e4e0d99244b54c8214a633190496aa04246ab0059443663223e6be6ba3db32a173d04bf103c51ab543b232f5a3b12b7d23a01aa8036872eec362528f83513018233f1d7df321cf2b23212176b2ae9b5832a2d5f9d27f697e525a8edd42569bf0d250c9bfa237433ba2011e0171d85073f1d27e42c1b45fe0a1a5f2cda1903dddb16ac27f013d2b198137757221361463c0ac1b0090251d21802440df001e25eb00012adcd
  | 5, 1 => 0xeff04801eeb28c62ee689a30ed9d4ffae87c6c5ee5bb8f5fe51c6864e500698be239d1a4d977a263d8a69a3cd8977634d4268c8ad3f9f4f4d201ca2dd03b0044ce6463bdcba11ecbcb10f365c8b3cb16c866fc1dc57fe867c42fab1bc1da80dbc15454a7bfe9b057be7f1274bd044252b83e3e13b6117d05b36e1e54b2cf89b0b100a3dab0d40c44aedbe17dae865694ace01ad8ac5ac6bdaa5a1d73aa30400aa93965b2a5e9aecba23f4737a106df13a0167d889f554b4c9efbf0759c78908d9be8cf229b34aaeb9b27df769831c5ba95b6fd7c942dc0fb90f326d4901ec13e8fb882f38f90a6278e7a46388d1fcca989f9085987abee59873d8e5e86e9e3e2
  | 5, 2 => 0xfb186d94f95af481f926e1dcf333b5c6f1a68b75
  | 6, 0 => 0xaf59c7e4af19960bac73ffd9a9e72701a98a03eea61d87c4a25fa3a0a096d74e9fc365fe9ee863539b6bd82d966897d6943d07ff9064177789d7050f887f5fa9856553c98508766b82dce6948033d1dc7f95d5887d809bfb7a04c1c17946c296778f0ba97772e76975ff193a6f8e2f9b6d5a53076612c5fe656abff2610083b85e2e0e305c7ca20055e50f085497ea3253b9c9234e9ea6914c6898454244d7423511189232e588bb30b117c62f9e77af2d8b7e212d2c60c42be8f02a2b00d0ed27b9bfe1264e27fc251e67732493e57c2338967d1e69702e1e50c9741e076a3a1b578f6c140e0e1b0d8b2f160a03e2b50752e6ef042f0bce0325436800dfd255
  | 6, 1 => 0xffae031bfd9f3052f414f67ff1bb96bbf18a4c6decad2571eb156179ea34135ae77019f5e75593cbe6a1530fe109231ee05b7550dd7da8b0dc6c9a6dda6fb8e6d96ae784d8d3f1efd6c55152d36f260fcf3dcdf1cce2aacdcbc68da4c8b3cb16c2e94eaec079b776be7f1274ba91efa4b68f7f5fb464f8acb0493d5f
  | 7, 0 => 0xfbf04f5dea902df2e39fa026e0fa09f4b98e8086b762f0afb41bdfa3aacb8ff09a98d01992b4184b258c480e14e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcfc0000330033fcfcfcfc555555ffa8a8a800ffccffccaaaaaa0003030303
  | 0, 1 => 0xffffff00aaaaaaaaf5f5f5ffff00ff00f0f0f0f0ccccccccffaaff00a8a8a8a8
  | 0, 2 => 0xf0f0f0ff5757575755555555aaaa000000ff00ffffff000033333333fefe0000
  | 0, 3 => 0xeeee0000eeeeeeeef1f1f1f1fcfca8a8aa88aa88f5f5f5f5ffaa0000000000ff
  | 0, 4 => 0xeeeeee000000eeeeffff55550000ffaaffffffcc005500ff0000ffffffff1111
  | 0, 5 => 0xf0f5f0f5f0f0f5f5ffff0055ffffff55aaaaaafffca8fca8fefefefe0000aaaa
  | 0, 6 => 0xffffccccaaaaa8a8f0f3f0f3000000aaaaaaaa8855555500ffffaaaaeeeeeecc
  | 0, 7 => 0x11111111aaaa888800005555ffffffaa02020202ffaaffaafdfdfdfdff00ffaa
  | 0, 8 => 0x3333fffcfffcdddddddd00550055ff55ff55ffeeffeeffffeeeefffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20220c1091060838130a0431820a10c101066080803
  | 4, 0, 0 => 0x1e147064181c5014240828141814504404147014182c2114042428e4184050841e08281418280834183450141e087004183450441828080416280864042c5044
  | 4, 0, 1 => 0x122c51b4182c5044186850140430a0843230508404147184185c501400082813240838e41e0870841828a1641e0829541e0838e4182808841450413412305084
  | 5, 0, 0 => 0x182c50e44a2c714224d460b2a450a89182c71151e3028a02a3058a2a61490c145402a0182c50e51e0858a2aa3058a286d478c16048a8b3e287135182cf0a02a4861d1439490c3828728f18287005
  | 5, 0, 1 => 0x4a3058e22a3050e1085460b143932a518145155243058122a0010b1405060b3e28aa8c162808454a3059522a3028a1c05460b1439228c163809150a2871426a8c60b1405460514550a89181450e5
  | 5, 0, 2 => 0x241451526a3c9020a39490c34548a8c0a287285243148a10a48595224d46051450aa8c16388a85182d38a1ca305942a45410c0a390a82162871854a3028a1ca48605140546051450429204307005
  | 5, 0, 3 => 0x186850e42a3c60a1c21560c1628aa8c3428aa151e3058a08a086051c51458a2a4d0a8f182c52b5242870826a3c6051455478c0e28729218a850e5182871410a6460b1c45478c16548a9218687115
  | 5, 0, 4 => 0x24305082aa3058a5661528c3428728c16388985243058a56a9458a1c4d528c3428aa8c16287045243028e0ca006051405090c0e2872ad182c50e54a2c51526a0060b0245160c1628729218287165
  | 5, 0, 5 => 0x1e3058a66a3c6171439478c162992b1182c5015003c1051c83058a0255460b60280a920430295518685142aa2c50e26a1458a28549a9218bc50e5181450e30a2460b1455490c5c287292182c5045
  | 5, 0, 6 => 0x1e30d0a1ca0848b1439490c0a29b2a5182c50e5182c50130a0060a2821078c3428aa8f042c50152431a8a1ca4810c1c21528c1628aa9234287135182870042a3058a1cd1461a1438a2923428a935
  | 5, 0, 7 => 0x2431c8a1ca4850e004d493a18284280182c5044323058a2aa486391455460a1c500292042c5015703058a1ca30b8a1c61410b14380ab7182c5015243058a66a486171439490c1629928c1628aa85
  | 5, 0, 8 => 0x514389a151e2c50e0caf060b1405458e224d0a92182873b5
  | 6, 0, 0 => 0x3058e22854792181450e6243058a1cfd800c16287185004860a1c014792182c7116243028a1c21800f042c50e5240860b14558000182c5014463c60b1439890c162873e6243058a1cf59e12182c50e6243059e1455890c16287066
  | 6, 0, 1 => 0x4858e224d400c0a287145250860b1439800c1638a115824860b14398792182c5016182c50e2a85878c1628701662486051439890c0a287156464860b1439800c0a287215182cf1f14399892182c711680486051439890c1638a916
  | 6, 0, 2 => 0x24e86051439989216287136242c50e2a4d8943182c50e6002c50e2685493a182c7116243058a1d11860b1438a1564a4860b1439800f181450e5250c60b1455800f182c71154a4860b145580120a287135243058a1c05928c16287156
  | 6, 0, 3 => 0x624860b14559b9216287136002c50e284d400c1628aa15002460b1439401218287085182cf0a1c858792182c5156003c60b14055d0c16287216243028a1c0187b1182c50e61e3058a1c558012181451552430d0a1c558012182ca915
  | 6, 0, 4 => 0x3058a1ca15b92182c5156242cf0a1c4d800c1628a155243058a1c61860b3c2871461e4810b14399d0c16287146009460b14394012182c50151edc60b14398025182c5155043058a1c85800c16287015004810c0a39478c16287186
  | 6, 0, 5 => 0x93a182c5156243058a1d1d890c162871b6003c60b14554012186850e525186051439890c521450e61e3059e1439810c16287146004861a1455490c171450e6783c60b143980121628a935746460b1439890c17145156
  | 7, 0, 0 => 0x3c60b14394012162871356e4860b1439800c16287145624860b1439890c16287156003058a1c854792182c50e6004860514394012182c7115240860b14398012182c5155243059e1439893a182c50e6
  | 8, 0, 0 => 0x12182c50e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7f2e14000ca40410e7f2e7f97935b9be7032001003f35bfbef1b29190606034601a
  | 0, 1 => 0xfffff94686ca47e7ce7f6e7f9fe213e10ac7e0c7e02914a9ae5fbadf94680c801e64
  | 0, 2 => 0xc7e0c7f97f37fe19be4d6e060c6ca40410077b07bd7fffc04105bad5946bffec0410
  | 0, 3 => 0xbf7b01042fdeefefdc7e4c7e0b9fc81e6418001e9b39fdb9f83fbad0104000001ae5
  | 0, 4 => 0xbf7bb90600002faedffffe164c0003fb6effffffffc11481ae50000fefbffffd0512
  | 0, 5 => 0xc7f2c7e071f839f83ffff01247ffffe59b1b291fbf78e839f64fffbffff400007a6c
  | 0, 6 => 0xffffa7bd46ca41e74c7e9c7e4000001a641b291f9f3935b8102ffff1f9f2fdeefefd
  | 0, 7 => 0x4084404086ca41e740000e060fffffff7e180918063eeb7ff7ee7f6e7f9fe213fb6e
  | 0, 8 => 0x5842bffdbffefe4d6e6f9c11480081fcd6f862fffffffffffffbfbf7ffff9ff5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8fe180039c079ffff8fff80039c079fff18fe183fc63f860ff18fe180001c001f
  | 0, 1 => 0xfffffe183fc63fe7cd7e7d7e7fe803e820d7e0d7e02b462b860ff18fe183fc63fe60
  | 0, 2 => 0xd7e0d7e7c039c019f00e70060ffc60104005ff05f7ffffc104052e751e7fffe01040
  | 0, 3 => 0xff1804103fc63fe7cd7e7d7e0fffe3fe60ff18fe1835f9f5f83ff18041000000079f
  | 0, 4 => 0xff18fe1800003ee3cffff0470c0003ee3cfffffe180039c079f0000fbefffffc11c3
  | 0, 5 => 0xd7e7d7e0f5f835f83ffff0470ffffff9e3ff18ffffffc63fe60fff8ffff00003ee3c
  | 0, 6 => 0xffffae183fc63fe60d7e7d7e7c0000061cff18fe180039c0000ffffff9f3fc63f860
  | 0, 7 => 0xe70060ffc62b86000000060ffffffe7c000000073fc63fe7cfffffff8fe803ee3c
  | 0, 8 => 0x51e7fffe3ffe0adffae78c039c0183fae7fa68ffc63fe7cffffff9f3ffffffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 72 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 72 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 72 then wireAt i else 0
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
  | 3 => 7
  | 4 => 65
  | 5 => 281
  | 6 => 259
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc4fdd996b8b97ae388583aa6677d4c4a4253558c1be2976b175e2078
  | 4, 0 => 0xfd307e32f5cc0007f41f7551f37ed054ee6f5527e548dd8bc637d391c3815dd4c2819838c2319ffec1ae833ab91745dfb7aa3b46b3c6c914b22e60d4b1a7c104adb569c3abe21146a9c30936a95cceba99571a40933dacac8f90a6278d8d6eb38c14e3e387abee59834c477479eae87579cdf44c7774c50474b10e30744ec35d739e98e770aada9d708040e1703a7be86f226248671491195b0a9c0c5325e43e4cefc9fb4a94c8d3429fd44b3c06a9523b65176b391dc8a5362528f8332d1ba22ed48d512c2935322a3596ce2891c5b32872f9d92823019f2321cf142144bf53200433812000de2c1f758c69140e0e1b093100a7064ef1510502f7ad032e8665
  | 4, 1 => 0xfeaadc8e
  | 5, 0 => 0x32770a1531ba74a231499c6c301d6415300c76b82e29f9062da2906d2d9b403b2c91409a2c4148602a7db65b2a7565d629a8a19d2785bc0026b5479224f7b86723e8ea94234758ad2148784c212d379f1f3073e81f16380d1e14c3041ca3262c1ae126f51ac2ffc51ab5c2641a841e1c19ef8e7519bb68021782968c16b6ce9316a6c2e416a03819154562c51527956414fbbb4614f56a8b14e17f6b144dd23714392a99141f80e3140e0e1b1321bbed12a81bdc11e73742119afb31114b02f70d32a0dc0c3ac9150b04105609b3068008beeedb085113440757cdab06f84af306aea4560401f7b5038974f503397cbb032e4c67022a06d2017533e60000b8a9
  | 5, 1 => 0x7340a9097225db9b718c9959714949bb6f5060256e33bd0c6d63f1cb6d155f576cf0a4c86c37d5ca6b3d5be36b263aa4689e92d6684073cb6804c3ed6782115b669ec374651ba783640f8e8a63f3ec2f63e9e6d1638f2f5c633f9436628f69c0623f7186612db6235f698f5b5f5706465f1997215da21d455d4d58b95c2241f15c0f2bf25a80babe5a796a8c588d1bdf57eef644547379355332da9e5299f353519b05274f4a9cf74ee3b7fa4e93bfc04d5d1a8f4c8ec1674b94619e4b4469644ac2208649d55d0648fdad43446e60fc4460c0dd42ecdd4e41f0a538412bfc883f4a59033cf96d553c3888bb3b7e550e3b0825803a7c349538443108381491ad
  | 5, 2 => 0xb68f7f5fb41bdfa3b2558033afc8a75baf6b8448af1c354cae8e567cab639f16aa63d97aaa13e140a990c47ca98a03eea618f7caa5a4e658a46ad70ea33c57eda164670a9fc365fe9f8c7c889f79acb89c86de229c4917899a98d0199a037dab998a024698b3bfd59785e30f970c960a96f16c4c96d676bb966691b995932069951e9e1c92c56ed492b4184b9243ca0d91a54a78913f0ffc906d59ad901dbe878f6d94118f1d9bd78e6344938e60e0038e22da7f8c414fcb87ac557e857755e284cd2095820975448078dc8b7ffc9fb27fdeee917e0eddf27afa3a727848365477bf59bc76f70c6476a966e3762a470f756faff57503f9d3745b28fa7455d5c7
  | 5, 3 => 0xec63db9eeb10c7a7ead2f831ea902df2ea0858fae97c8b6be7dc32d3e75593cbe6f9b17ee68d1dd0e63cf5aae5a0970ae4bcd0e0e46cd8a6e45fadcde40fb593e3d93edde2ee4063e1c6850fe1c67ca0e0fa09f4e0513940dff9ac67df880400de4f4b36dca6d1acdc01b693db72e8f3dac5a24cda990fddda89d9f0da6fb8e6da4917a3d9e1c4d2d9b0a63cd760da58d6c55152d6519669d1df60bad01a823ecf95c43ece954b70ce42915bcdf71ee9cd2b1ecdcd208598cacf78dcc9061393c8cacf08c7b10c70c4f174fec46092cec454cf24c41e0c58c40533fec3e6f924c3550988c305114ebd358ca0bc70ffb9ba1b872db8d920d4b7ea2265b700ed1a
  | 5, 4 => 0xff279f43feda91cbfe0544c2fdcf2c26fdbef88dfd6f0053fcb1624dfbf04f5df954bc53f904c419f79d1715f763577ef6f65b19f51b6497f4b773fcf28583b0f1dfda7df18a4c6df165293ef1153104f11341e9f0324f2af00ddb61ef42c677ecece0a8
  | 6, 0 => 0x4141d1a03fd137863f47ba243e49a4933b7e550e3b1e5a1b39fbe7e936c5f93c3676010234b1055a3414ebf133d80d653376a2e03326aaa632d3405c2e71161b2cde55712c50a23e2c4f21532b6dc8682a7c12ed25bdec562515df97220db2d12200a8ef21c99be521c6893b205f4d0c1f16380d1e754a051e50a10f1e3bac671e2551cb1bcfb3d31b7fbb991b2ce8521ac2ffc51a491668195030d218805d771830653d1773a969162a946a15fb06b4151f25271463a74f13f52d3d133b7c6413195c25118ae2df0fc43c170e36b0570d9b2fd10c5ebf740b57e293090f78e1090f6918055409fa03732ac5029803a602665f5e01d1cfb7019d2ee6001d64ce
  | 6, 1 => 0x7f482aa17d7561ab7d2e058d7cfbddfb7cab4ef27b72526d7aa7b0167a260b4f79317d5978a547bc770f4e3f764585d5752947177423910d736c0bfb7308fdf9712a8d656f92c96d6f89a1c16f5060256ec079dc6e28a4d16caf61d76bf2120f6ad94e756643e494648bc13a63f4caac62f7203662c36fa26061f1ed6011f9b35fb16aad5f2238325c3817095b4f406c592d4ba458e6f25c58c26794573d806456c7e66c5606e488547a4f5e54132c32522a38b6515a3ada4fb7294a4f6731104e94281c4c67d2ee4c17dab44ad7f59e4a71bb224975830c482fa5e947dfadaf47bdfd5c472e25f7466d415d44b8659c44686d62431deb01428d03544188c1e5
  | 6, 2 => 0xc522e6d0c4ba6a74c13b0927bfe4b3a3bf7000e0bf431b9abd447109bce62531baa62ab4b9fd5ffdb9ac9224b799c159b762f0afb6ae09a1b53566ecb331484eb2b1ba1eb1ed5575b115a250b0ad104ab066581eb033639bade2fa2fac3d6788abc93a66a99b710ca84eabcda583720da252f922a18c6593a10ee01aa0d53b08a0bb6216a09b4a5b9ff48b659fd341cf9e13164a9d5a4f729d4bf3ff9bb2576299ac7deb992a284c989ce8d7989598a59546424993efc7929398e02490d2f4fd9069c14a8f5b40ab8d14c11b8ce78f5388dc941687cc21bc863508a885c51cad85a091e584691f64840e858a839f2b3c82ab42da827ceef680f7dc487f5dffb9
  | 6, 3 => 0xfb03fd2ffae097c5fab030a6fa9d9133f9818a2df9777f19f7af5776f72b4324f6949d76f62828bdf609668af51082ecf4642a65f414322bf2b12500f2389a8ef1e8a254f1c76e83f1063df3f071ae4ceef18982eea19148ee3af611ee22fab7ee193378ed2257f0ecfb3426eba9b53beba23326eb523aece9a3dbc4e9812080e6db8a4ee6bcd30de5e78604e5a139cfe5514195e4063d6fe38c33f2e213913de20eb7c4de79b842de17f42ad8f0e129d8344ba8d6950074d55cb1a2d4affca1d33acc35d1ea9a3cceef2316ce8987c6ce52c4face39eca0cd89c22acd39c9f0cba2ea2ccb3a316acaf1409bcaea9644ca3a6bcec9ea7394c9b67325c76a4542
  | 6, 4 => 0xfed8b612fe82795bfd09d6a6
  | 7, 0 => 0xe269044ad5d7a2ceceef2316c3e14ac6a78f08149dcd98c6974979bd8fd54a877f5dffb962f7203659ebe1ec599be9b2569c8b90564c935634b0cb8f2c35619124f7b86721a8620b202fbf561f16380d1e29e5df090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1020110000100324800004898040105400c93002aa0064980254c0008c020280192600c1400c9300000000308085891300c012a6000c60000324852000010a0110000080018804000001420241400c9300001802010100085300800000000000216400c930000020429018010021480c000000420340324063000010a0710000100324808000010020285400c9300001002010080080008804000710040291214c0300
  | 1 => 0xc05100000c0018800000018020600000851030000003081800003004080020804400000180e2000019201100000123248000000004206003244120000000000010000202880000000042000000040102000000000180091008800000801c400000080e2000000007081000c90188000000014204001040a200001800110000000000000002098040000000c910200000070818000001840000000042040034402200
  | 2 => 0x182200000000e10000000050800000031440000001802000000041100000004088000000324400006080440000414c9200001a04090000101324800002081c40000324c12000010260100000c10288000060014400002040e20000004031000000a038800004080c4000000085100000000000200100314800006080c4000034041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x141840608080
  | 4, 0 => 0x2a10314184c2922218304203c28e0c30685183030b1424308101c286
  | 4, 1 => 0x3668c8c30104081020201081408612483051a5c28814481960a14200
  | 4, 2 => 0x1c
  | 5, 0 => 0x5e796865cb562b543428652a13a70c5d22612952234485020227cf1d
  | 5, 1 => 0x4835a8d0acc8b86edd9b60a25aa628d0f1e4c9998564c4f053cc08a4
  | 5, 2 => 0x1215f147af131e6278f1e0aecf1e52f049e0a35dba4685caf2e7829e
  | 5, 3 => 0x6ef42a65f0e14152142a41aac6a680d5f891ae03b870adb0d6c998a4
  | 5, 4 => 0x7419c1e4835f0e7cf82c704782c67a151c51a9998988990855414506
  | 5, 5 => 0xb1a4ac3aed4aa54a8a2f6c791ab9078a3a3c3533f48fdaa16a89b9e
  | 5, 6 => 0x3c5d49e6b3133a0a825a62875ea13c4a5208ed49858f1c49e8c786bc
  | 5, 7 => 0x8691e460c986b1934190d58b0e9d1aecb8d92b67853c9e74d0a797af
  | 5, 8 => 0x260a7869e3c75b2040dd7a33c793306278f2a1a468bc
  | 6, 0 => 0xad56aa262bd9d5aac58a146ad0d466369b37499e524c35dd21b486af
  | 6, 1 => 0x74bd7b35e359d2a5510b3a5495a35f4ac44134abaf62ceba64d597b3
  | 6, 2 => 0x74cd223ab61ab31a897851af18b15ec58a91aeea5466cd353a698bd3
  | 6, 3 => 0x674978d44bd252aabc68d434ac5789506af1a357b3ae34491b15e244
  | 6, 4 => 0xa4999a2b0c533366cc6a245650855f5d8a266bdad56b499d878359a2
  | 6, 5 => 0x1a26c33b34988db3618b363615af5ece252ac36baf1abcbaf66bd9a6
  | 6, 6 => 0xaa36952a4c6aba5ef14af62ec6c46692ba25e991226a8aaa6448888d
  | 6, 7 => 0x48cc6b3ae9abd30a999b3b3657b163546d7b1618afab5d5a9b1614d6
  | 6, 8 => 0xc6924
  | 7, 0 => 0x132f1a993334cbd9af4c993261a9932666999a6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 133 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 133 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (3, 11), (6, 4), (12, 4), (7, 5), (7, 15), (8, 40), (9, 11), (9, 13), (9, 41), (10, 11), (12, 13), (14, 15), (34, 32), (35, 33), (35, 43), (38, 36), (44, 36), (39, 37), (39, 47), (42, 40), (44, 40), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [2, 8, 3, 9, 3, 6, 12, 7, 7, 8, 9, 9, 9, 10, 12, 14, 34, 35, 35, 38, 44, 39, 39, 42, 44, 42, 44, 46]
def r2sG : List Nat := [0, 0, 1, 1, 11, 4, 4, 5, 15, 40, 11, 13, 41, 11, 13, 15, 32, 33, 43, 36, 36, 37, 47, 40, 40, 43, 45, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 34
  | 5 => 194
  | 6 => 124
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd1230832ab909b44
  | 4, 0 => 0xfd4e4da7ee8a996debd4fce4e9cb8551d8245ecad4b50a08d3300fefcbd6d5cbc9ddf7b6c6fb4c96b4c116f49f128bfa9d2472569c2d36309723d7c7949b98ba90d6e9578c7277337fcb85887dedeac07b6facf87a4fbeda7803ec4c6c89f76564129f86406fc0843e46383035bb92473218f194298a85e126a90c8d24cb71c5246d3e0213677e6a
  | 5, 0 => 0x3e56338c3e2c55fa3c7645433c69b5b13c585fcf3abe382d386450d23491e433325108062dba4b2a2da146092d63bf892c9775942b8624c12afcb5a42a8ea8492896847927c5ad6c268742f624e5917423c63ae123b34e4f21fc0d53210f31811e1788b31d5b1b9c1a223166193c250618d3664118800812186a2b7e17af08311732911e171b592b16c3b2061661ba111564369a14ed553213c9c7a71318d4f812f41e7d1265ac17125cc2a511c6c89d109819f80fa56be00ebb393f0e4895e20cc016160c6afb1a0c3f1e4f0b2b70020a6183870a350da909c0e0870987f2510985cd8207e345bf07d831ab06c357a105a7afd804778513038961d70062d542
  | 5, 1 => 0x9efa73199c3b80e995ae6629955e51ab8d814a6b8d370e4a8ce7936e8cb0735e8a2e856689f1812e8711431285f0ea7985f09013851fb90683fa5e508120467b7d07a9c77b5aea337afe3234748c9cb873bbc5ab6f130c416ec688d96e72b8436e6c5e046e1be4a36c7d25506c1544d96c126d106b9134b169f6f6d869942f48688b6ab866b0c00b65ea03ec611226aa5f5a376a5e495eb15d0a21225c67dcca5b0cfeae5a3c27a15898a80e582f2b4557b80b315651907d554cccb053a00431536ee55d504383644fba26e74fb1a4e84c294425496a51f5492f087e48b73eb0487265d74763cf67465417d64547e9ee44ed9d2244157d884114bc403ee1754f
  | 5, 2 => 0xfa20fb5ff8fd902cf823fef6f6f39cd5f67f5264f5994604f4f6d91ef28fafe0f1eae2d4f086384dec10465bec028cdeeb185a3deadb5605ea0a7ef8e9059872e8bd0804e7889100e6bb71eee43552a9e045b025dde585b8dd516dedd8d053bcd4d9f305d2cfb92dd16b0ea6d0917d70d038e5ccceecd0dece4803d2cd32fa36cce3594bcb9b85fdc6ee3f2ac648e11ac37f4a49c2fa7688c048468bbca2d123bb25fc78ba642cbcb9fb581bb999cc26b8670a48b8027a06b7dbb970b796333bb5fe1ea8b5bec95eb371c3aab2d2688ab1371403ae17d08fadd16468a9901b34a9834fbfa8eff44ca84da43ea7125984a4bddb01a49a2b4da25181799f461f91
  | 5, 3 => 0xfc547eb3fb0707bf
  | 6, 0 => 0x69c506b4697f6c8360e36d716068775b59b5b70158611359577b06f95623313e52708fe24fe9bb7a4f45f8dd4f36a8fa4de44dd34cfa1b324c294425496a51f54775d63647669837465fa40c4617139e45dc8d81449ae759431312cb42be05b73d9fbbbf3c699caa3c188d413950ebeb36dbc1003602a4dc315a125c30db267130ce91d3302f8ce23029c4c72ec51a402c46dc782a8e380129ce8d8628e2ba7d23f7e92423941d5b1f7033c91e8492181db20a2419fcdcbd19e066be180a09ea180605f117a5396a16bb06c915ea2fbc14abc5461318d4f80ffda3820e7023560b71dc290ab4adc309c790d606a6168f0641460f053fdb7b0514ee4f0311d782
  | 6, 1 => 0xfdc9ee30fa8f7d6af71d06d6f1ebed43efb05c7bec224d2aec10465be8457dafdf139509deaec489de5a4849da61b561da270f2ed8b4f5cdd08351f3cd6708c2cb75f03dc7510272c71db7fcc4e3c794c275257cbec4a0cdbe9b5de4b9f2cb64b9c1e864b999cc26b98a0a69b751b9acb5d131f2b51216cbb37fd439ac515e29aa5426cca9834fbfa892be35a835d8cba7a8cba9a3f6691ea3ae23709fbe80ec929275c38bed52b38b1456c4887ea62e84db3f77835ab7bd823f9d0e80538a1c80245e7f7c1ba1ea7b0c15be7ab5273678fd1a207533efca741dbda073774c1c724760cc71f6c4626eef96c16ba2a17c
  | 7, 0 => 0xfd188c86e9475e4de2354b11ddfd62dfd975ad84d0d157b6a7be4e7696aaf7858e289d6d8151f4be7bde9db26bca2ef067219c703c6da0a33c08d02316f3d7c0058fe465
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfc0000fcfc555500005555ff000000ff00cccc0000ccccabab0000a8a8fc000000fc00cccc0000ffccaaaa0000aaaa
  | 0, 1 => 0xcfcf0000cccc030300000303ffff0000fcfcffcc0000ffccaa000000aa00a8a80000a8a8030300000000ffcc0000cccc
  | 0, 2 => 0x545400005454a8000000a80003ff000003ffff000000000000000000ffffffff00000000f0f00000f0f0aa550000aa55
  | 0, 3 => 0xffff000000ffffff0000fc0000000000ff00ffcc00000000003300003333aa880000aa88ff000000fc00003300000033
  | 0, 4 => 0x555500005500ffaa00000000f0fa0000f0fa333300003333f0ff0000f0ffffff0000ccccabab0000abab00ff000000ff
  | 0, 5 => 0xfcfc0000fc00aaaa0000a8a8550000005500ffff0000ff00f0f30000f0f3fefe0000fefeff000000cc00aaff0000aaff
  | 0, 6 => 0xffaa0000cc88aaaa0000aa00ffff0000f0fffca80000fca8000000003300fffc0000fcfcffaa0000ffaa000000003333
  | 0, 7 => 0xffff0000ccfffcfc0000a8a800000000ffaaffff00000055fcff0000fcffffff00000033eeee0000eeeeffff0000ffcc
  | 0, 8 => 0x3000000030000aa000000aa554400005544ffff000000aaaabb0000aabb005500000055fffc0000fffcf0f50000f0f5
  | 0, 9 => 0xf0f00000f0ff000000000303aaaa0000aafff0f00000f5f555ff000055ff00000000ffccccff0000ccff00ff000033ff
  | 0, 10 => 0xffffee0000ffeeffff0000ffaa000000005555ffff0000aa00ff000000aa00ffff0000aaaaffff0000eeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x284066080803
  | 4, 0, 0 => 0x243010a4243010b4181c5934243011642430015424301064185010041808013424442104101400e40a3c00e41a3038b4101438a4101438b40a10509410143864
  | 4, 0, 1 => 0x101c020410141004187038b40a1c08043e082004241c5984243058e43c301004041001d4185038b4187010040a1c01b4243011a418643804240801841a142174
  | 4, 0, 2 => 0x1a1422141a301004
  | 5, 0, 0 => 0xa4420036a48384168149050410528528442285241410416a48291089d428708289aa60a4420b5249420040a14384164d4294221922920a082165441518400a48284005551110819029c0a442065
  | 5, 0, 1 => 0x248c20640ac4884164d48840081829f22103205241578400a88884168146850e1172920a4422d5584810400a482ab080146855410029c0a4420b50aa48840ca30a11082d4a23080102920e105205
  | 5, 0, 2 => 0x248c20b40a7c8841681491108a05a922211b2056a8c20040a482b4080142a922105a85321c20050a4420066a482001c8142940e10328528445a450a1000e26a7c2a3080159050e10028d18143805
  | 5, 0, 3 => 0xa4420660ae829108014294080072922210598510148b900ac4a11082d5c29221002b70a442005243038200a442004075490508847285281c20a5244542440a14a07082d4e052210d2ac52442005
  | 5, 0, 4 => 0x3c1410400a1488400f54291082d82bc0a4420053e4420040a4829108a140080a1c020c384420b50a8c20026a88884508148840c809a852204200524142061ca482bb080149050e110a920e114205
  | 5, 0, 5 => 0x241488486a14884167549050e116a9222105c25250410400a482c008015f910801028822100205248c22840a7c884508149057c1002920a1050e522105a026a48284163942910818ea920a456a45
  | 5, 0, 6 => 0x1a1c20040a5088416814685041002920a8c20653e148840ca488845119490522122aa60a44024544148845aa486070081621108010285288c2005243028200ac5311082d4a110819028c0a1c0135
  | 5, 0, 7 => 0x3e1c20040a4828708a1490c0a1c32880a4420b5248c02440a302940e01491192105a9f22012205221142026a4829150914291080242920a100475241518416a7c291082d4405221032b50a8c2005
  | 5, 0, 8 => 0x1a1438416a488845a8149059810029e0a1c20050a4422d26a4888496814a1108a10285221259353e1488400a486050e29512308010292181438b5441488450a342870819401218080205221004a5
  | 5, 0, 9 => 0xa0820026a14880487546850800728c381438050a1000e12a482910935490c0a1cd291009101353e8c20040afc291080149050e00c29222105a05241518450a48605003946850e10529f0a442285
  | 5, 0, 10 => 0x244432440a14884504d493b0801028522192135284402440a1438400754012181c5a1c221002050a508845aa4888434814902080102a62210020524143842ea1c200404d429108689a85284424b5
  | 5, 0, 11 => 0x24445a440a4828208195305221032920b3c20050a1c20626a1488b484d4287080272940e1002050a5088434a14a020801491108a1028c22105935461002026a482a300914f85220122a922100205
  | 5, 0, 12 => 0xf850e1002920e103205
  | 6, 0, 0 => 0xa648291082d890c0a4420b6241518400818f85221002062414884500180120a4422d524169110801a892221002060048291092d49050e1000e624c4884008191120a44206624302910819988522100136a0482910801910522100206
  | 6, 0, 1 => 0x48384008156120a4423660048291086940120a0820050014384004d490522100186584829100919885284420062445c8400818905221005460a45c84004d80122201220524464840081800522012135241488400c191120a4420b6
  | 6, 0, 2 => 0x44154910801a8920a4420b60015491080140120a4432450a44200404d96220a4420060a508b9080189310a4420b60014a11009169920a4420065848287080180222210020518702910801a8920a44206624c42910819890c0a4421a6
  | 6, 0, 3 => 0x48287082d4294221002060088291081968220a4420066298291080180120a1c2065004829116914905541c2006708829108018005281c20053e4829108018905221004260048611082d401246100205007c884008140120a442285
  | 6, 0, 4 => 0x24442001681890522105a06004829108d94291080059361a48287080180110801013524148c9080180120a1000e50049891082d510522100306001488400c14911080032060088291082d4905221032060a442000c4d80120a1c20a5
  | 6, 0, 5 => 0x2414884508180052210593558482910819a8920a44024600482a30801401f0a44200524148840cb580122210320524c429100918294221000b600148840c4d4014221002050a5088400199612221002060014884007549410a1c2006
  | 6, 0, 6 => 0x1814884004d8005284420b52558291080189110801046600486050e014005284420654544291080196120a4420b644c4291080189050e082006a248287080189310a1c200600202910801401222105a05aa482910801891108a00206
  | 6, 0, 7 => 0x1814a11080189050e100206704829108018f92221002062414884015d8905524420060048884508149052201220644488840081890c22100206241488400b5800d0a1c2005
  | 7, 0, 0 => 0x584829108018905221000b600488840081400522100135241488400198905221002060088291080140120a1c200524148b9080180120a440245a248291080189310a44200644482910801890c0a4420060048291082d40120a442065
  | 7, 0, 1 => 0x528442005
  | 8, 0, 0 => 0x120a442005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffe1f5f99e263f90fe4aaefa1b50660194f90e040aefffff0661d9c
  | 0, 1 => 0xaefa1b50001e0afffe1f5fffffff0001c0806601940000000fffa1b5
  | 0, 2 => 0xf99e061000000006f1fbff900000000fffffff0000d78c1e00091c29
  | 0, 3 => 0xfff01b5fffe040000fe4afff00000005e4a0661d9cf90e0400000000
  | 0, 4 => 0xf99e242ff60000d7ec1f45105e4ad7fc1f5fffa1b50661f9e06f01b5
  | 0, 5 => 0xfffe0400660194f90e242ffffe4ad78c1e0ffffdfdf90a00006f1dbd
  | 0, 6 => 0xff6a1940661c08fffc1f5ff6e1d40005e4afffe1f5ff6ffde0005e4a
  | 0, 7 => 0xfffa1b5fff0194000ffdefff0021fffe1f5fff0000aefbdbdfffffff
  | 0, 8 => 0x1e0a0660194f99e263fff01940661d9c0090021fffffffd79c1e1
  | 0, 9 => 0xd78c1f50001e0a0661dbdd78e3e3fffe3f7000ffffaefa1b506f5fff
  | 0, 10 => 0x1b5ffffffffffffde000e263fff1c08f901c08fff1d9cfffbdbd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7cedf01990263fc4ff10a44a510fe7ff90e44ed10a44ed10e66fd9c
  | 0, 1 => 0xbc7b710183120fffffff0fc4ff10e44fd10e64ed901831200fc4b710
  | 0, 2 => 0x180060e44ed101bb12effc41200000edfffff1200c78c9e0e5dfd73
  | 0, 3 => 0xfff12effffff10000ed10fc4120003b48efe44fd10fc4ff1003b00ef
  | 0, 4 => 0x1990200fe61200c7ac9ec5bb5aefc7bc9effffb710fe7ff9f03b00ef
  | 0, 5 => 0xe7ced10e66fd901800200fffff10c7bc9efe7efdfcfc4b710e7ffdff
  | 0, 6 => 0xfe6b710e66fd10fffdbefe64ed900004800ffcfff0fe6ff9c00048ef
  | 0, 7 => 0xfffb7ffe7ced90000ed9cfff1263e7fedfffff12efe66fd9cfffff10
  | 0, 8 => 0x1801200022008c1800200fff128ce7ffdff0190063ffcfff0c79c9e3
  | 0, 9 => 0xc78c9ef000000fe66fdffc78c9e31bb02ef000ed10a7fa5ff03b48ef
  | 0, 10 => 0xeffe6ff9cfffff9c0000063fffff10fc4ff10fffff9cfffff9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 4 => 21
  | 5 => 294
  | 6 => 293
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdd516dedd9b34207d1cf7256c3676b4cc10675c5ad7e19d99bd81e7589bb32b284d60109720144356c00a9a654a8576752cabc9f4f2c90b948614f294166c94438ef716529f2562e257a65f119d447be154c9263
  | 5, 0 => 0x3a92623237602a7e371896cc3713b6e03685d17935a2d59335385a853418bfb73328f44830b0a52a2fb931af2cc102a62c75b3c32b3ae9632a367ad32941a79428934235282fbf5827396d182314e16021cebffc205ddc1920297a531ee5d9171e7eca201e2128a91be856001b8af34b1ae8e49a1a7fc5861936d6101816d87e172f4eda16f3d7c015aa106a14ef6d5d1432c0e912f3181e1291553612238e281187b91710579be10f8615460f421ec80ec586f80e10540d0e06c0870c9317580c678d7c0b871e880b71dc29091e23a408191b47078830fc072dd9e505ff9bda05b1d428058fe46504f26344035bd33d016b864101203f5a00f165ec000774ea
  | 5, 1 => 0x77dfb502772e5358770e328a76d82f2c722ba3597155c10c70b0f400705073216f4c49796ed965846e46a12a6db1a77b6d7b1e896cfeecdb6cce0bb16c1f69296affe4996a5e69246a51b0296a11d46469359069682df6cd67d91b4266c565356626dace65b7778765b5905364f23adc6407865b632cefb463102b1960df8e6f60039c575e430b1d5b3f2d405b2b533e5abb75ce5616c69854711a4d5453842c51c8fc594de44dd34d2c5bc04d043f824cfa1b324bf90b6248dd25c248bdf19b489b5622487c8a2747462b534706c8ee46c46a1e469c4de0465fa40c448d110c44363c404400bb1b42cbe79e4262523c421498853cedc31b3ba04c273b576e79
  | 5, 2 => 0xa7ca56b8a6ff5e77a6b3baa5a686f294a6834854a507abdea39daec0a16a9caaa1246baea0b57cc7a06b4a2aa01b56b29fbe80ec9edc4f859e184a1e9d446fa69cfdfb3c9cd733829c069ffa9930d30098e8429298ac17c698745de3975e400096aaf785954fc74a9464901493df07839070eab38fc078538e6b7d0c8e289d6d8df48f2b8d7e08278d1040fd8cd86f6b8c322c8f8c221adf8b9a07e18b7d4dd38b1456c48aa2ac9f8a18a34c89cfbf5d88255db786e6d345865d60178514404582faf3bb823f9d0e81b4667c8150208380bcb7fe7fbe94af7f9aff607f7ab9b77d501a1f7cc86b287cb60fff7bde9db27bc25c7f79d81b247912c815789bb2b6
  | 5, 3 => 0xd9ca1768d98186fad975ad84d92bc5dfd875e647d6f2c080d66cd3afd608b042d51358c8d510cc02d450a32cd36225c6d3199558d10a2f1bccbb5f47cc7d2e51cc6a28b0cbce4914caa23d79c859f033c790afb3c7110009c6f62a88c6eeec94c6536da5c5ea423bc598fc8ac5188fc0c3943823c2c6cc47c16191f5bfe9a7acbf4b77e2be8e4a66bd4a186bbd2c4681bce3fa0abc33177bbb3c566fba469564b9c1e864b99cb93cb9844959b95abca0b4d30745b4c9828eb4a4ecd9b3b49c65b2ce9005b1ef0574b0b2cfa9ad675019acf24c17ac29d0b5ac05cc31ab8713d2ab8006afaac41488aa5426ccaa4c35eda937d6dfa8e2a209a892e13ea84a61fa
  | 5, 4 => 0xff49e286ff13b545fd188c86fc8a108efa49179df6408d4cf52b6572f44de0cdf2513181f035c5f9efb81920efb05913ef9ccd54eeb8b239eeac0a28eea3818fede5ef2beca90b5aeae57a55e7b08ef1e7330572e69f2c6ee6504001e4dc99f1e4b3ca62e47d88b3e3bda8dce25ecfa3e14ec12fe0ed3e26df93b781ddfd62dfdde121acdd93261adcd4c551dc867b60dc3ce2dcdae6cf8d
  | 6, 0 => 0x36e414cd3683c5ab3654b14c362a5f5635ad773a35067a0534c0d03033ec86d53327536c30e710b82f3d66202ece6e812deb890a2d8b4cfd2d532f8b2c24e0c22ac1145c2a156ae129d739eb27ff330127edfdde26e19bf926cd203e26aa7e12264c1469246b0ba323ad793f23a286aa22bc7a4a21de4b0821c360112145af8f1bd883b61bb76bd81adf15d31aa42405194c08321925c12417fe1360176629e41720d1bf16b4c83a14bc681a12550207117b9b0a115886ef112d08c50f49110e0e5476780d8eb3d30d8a78630ad9cf6709e86dfb09bd6021097b227808e11f6c08a447d608034788067ca0970628cfec05427a1e0352024a0244b8650103ca99
  | 6, 1 => 0x7855a1387649e0077620d9db759fbe6d73d2db887167d63b704d23287031f6106f37cccb6dfce96c6d13ab906cee0d7a6ce020e06b6a5fa76b4aab856affe4996975341167cac91067af9bf86743c27a66782f3e643bcb12626ee82d6199633c60e5074d60dbd0d860b4f629605025a95f507eba5e850c2e5dd3d9705d8703125d3beb405cee5e055ad4bfe95ac8c95f59f7904e57d6a2ba5580c95554ddcc1a53f20a7f53e31fd3532edde450e2a41a4d81105f4cf6d8ee4c7768a74b8a6aaa4970cc8e476d35a8460f770545e89c5645812a0a448d110c443e8d7143aa6ef03f84ea353f42ac8c3d88d41d3b576e793b3b2d463b28c1d23adc66a737397a4e
  | 6, 2 => 0xa7be4e76a6f35e4da617fd35a5994a44a568b28ba3f6597aa3a686d7a025f3389fa9b1759dfb7ec59db35b619d0893a99cf15aac9a96359898fa57c198c5d9dc9846f39b9774e46f975c592f96ac9161958f6af294d83cf5934b6f319292661f928d035a9213db80915af28d9082ffe2901184768f977ff88f3ecf978ed9ff178ebfa1028eb098a68e7b60388d9cd6c78d1813138b68f1f68a37eba78a2872cb8a2530878a1b0e4089bd03a788a6b89787ba674d8790866d87659d58870a39e186e3004082352505819f81f97fa40e6c7f3856a27e779eeb7e6ba8617df55b907dd631057cf4cfdc7cb1d1a97c8fff5c7c3a39737b34c34d7a2ae742794e7baa
  | 6, 3 => 0xdcbcbfbbdca57dcadbed0874da8bdfaed8bda17ad7c2ee4fd73226bed6b34f7ad69f8b11d628af5ad4683e24d42323b2d3ae3228d2098596d1e22b2cd0d157b6cfd813ffcfc0bdb8cf99e309cf73437fcf0cd2a7cef53eedceafcca6cdb1577bcc33711ecc05a3fccb17515ecaa52767c970225dc90b51ddc8a5e75ac7b615e3c74965d9c73e9d99c5880267c1d923f7c16191f5c06a36b3bfbf85dbbdcaf761ba9e9dc5b9c6c625b83c4765b79f8e82b784616ab6cca5e6b6522288b56b9880b2fcac0fb2de7331b24fb8c1b0b497b9af174ebcae962dd4addacaa9ad40e772ac6dc0fdac10d837ab087c5aaa5e4b1caa5c1919aa0e7879a82e3c32a8076183
  | 6, 4 => 0xff34a24cfe6d716efe2ebeb0fd31b98dfb6b3818fb1f86a4fae6c8c2fa8c0fccfa629f43fa30de8bf8ccb0aaf69f542df5ac6498f5a92930f518ad3cf4241e2af389fb4df0fe842df0960363f07ad64bee03d179eba23452e97c2679e78ca2b5e7827e65e4de95fbe36264dde34654cee1e8a0f2e1ccd6d3e14790c3e124b113e0fdd664df321008df16e2f0deaa2c1ddd60eb97
  | 7, 0 => 0xec19ac9cdb303c9fd37ae575cec1e1d5cb56f506c859f033bcaa8a54a2db35a4983672417f3856a25f9ec3ff578aea253f42ac8c3b576e792c66de4114f99a1c14de6d040bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x420c520000000c81040000000005000280e200000000000000204802000031480200000080e2000000000004003148120000048c520000320062000030480200000008010400000000010031484200004008520300344842000021480200000000a10200340852000040085200002104020000210802000040084200d12000a30000210022000032084200802400e3000000000002002100a200002100e200
  | 1 => 0x180e20000320022000031402200000000a100002040a2000034480200000000e10300414c8200002000a2000000000003002040e200000180a20000240022000000002104000080a2000004880200003200a200003140a2000032480200000008510300000c010300000c5104002400e2000032402200002000e2000000006103000000e104003440a200000440a20000400c92000000002103000000a104
  | 2 => 0xe10000000c510000000c91000000080100000004110000404c5200003240a20000304022000020406200002140220000214c82000000006104003040a20000424c52000000006100002140a200002140e200000004010400324c520000000841000034081200003240620000314c12000020006200000000c10300000851000020402200000080620000204c8200003208020000000841040030406200
  | 3 => 0x8110000000c1100000000210000000c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1222448021e3868c16284880e182840608080
  | 5, 0 => 0x509d1264a74f24168ce224280f9e3428e9c1e54d9a32608972c54a13
  | 5, 1 => 0x36ccc0248c98ac5e6182f405d70d5aad61b4cad59d5244d9d5434ea9
  | 5, 2 => 0x5845b3f7c6c53e7a49c3778452bb749dc9270dcf366aada114e9189b
  | 5, 3 => 0x8c6dcac1a8094582808a33a6d2c2791129b4a82191230a0c0726579b
  | 5, 4 => 0x3d2891e42810926cfa0975a79c2624acd3405248a33cfcf3f90811c7
  | 5, 5 => 0x98fc92266ac8b22448a3372c0b9a565611e652d82c2ac8da23cc891b
  | 5, 6 => 0x56f0e0a574a8c83c808d09e912b224d163f41394b442f1e1225108cd
  | 5, 7 => 0x3f10e24aa091d42e4489f88517317244a1b234e7255c79c121445292
  | 5, 8 => 0x22f469db46ec916d61e9190e5cd73a60ec834446d64871b91469a88d
  | 5, 9 => 0xcb65e6cf27
  | 6, 0 => 0xa34495f3c46f46366eda56c44bd1b774eab6cc99518d72e176d6de1e
  | 6, 1 => 0x237afb68c45e172585b176cdaf113b7b0b6c074bde2e6ef1122e5936
  | 6, 2 => 0x22455dfc171362246c8b63a6e891437a8d172d8eb62f4489bb8f1e1b
  | 6, 3 => 0x2f7505cb8f1b17b8f10d1be5cbbcbeb0bdebf8709b437af46797f09e
  | 6, 4 => 0x7844b9bc18efbc37831debd79b36c24489dbeaf017785ee97365db5f
  | 6, 5 => 0x7970ddbc372fd16c5d920c05f0dfb85cbb6c25cbe1bc5cbe0c45cb97
  | 6, 6 => 0xc170b976d8133658f0eb9417309d4a5ceb624f30603ad9b5c2f7de3c
  | 6, 7 => 0xc45db36a274b9d3d85b176cb31e1bd870c678d8be02ef0bb9bd1b0dc
  | 6, 8 => 0xc377197418b0ac4b871de6cac91db85ee3cba98da0a2dae5c42ca8a5
  | 6, 9 => 0x6236da89d
  | 7, 0 => 0x366cb9b366cdb636d8d972e6cdb62e6cd9b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 194 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 194 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 124 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 124 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (3, 11), (3, 19), (8, 40), (9, 11), (9, 41), (10, 11), (17, 16), (18, 16), (24, 16), (17, 19), (17, 49), (18, 19), (24, 56), (25, 27), (25, 57), (26, 27), (34, 32), (35, 33), (35, 43), (35, 51), (42, 40), (42, 43), (50, 48), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 3, 3, 8, 9, 9, 10, 17, 18, 24, 17, 17, 18, 24, 25, 25, 26, 34, 35, 35, 35, 42, 42, 50, 50, 58, 58]
def r2sG : List Nat := [0, 0, 1, 1, 1, 11, 19, 40, 11, 41, 11, 16, 16, 16, 19, 49, 19, 56, 27, 57, 27, 32, 33, 43, 51, 40, 43, 48, 51, 56, 59]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 21
  | 5 => 86
  | 6 => 67
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1e9540d4
  | 4, 0 => 0xe769a3f3dbacb9cbdb453b18d3d93590c772e25dc3458ad3b85f676c8f078110895b2c2d887675297fe48e046a3bccce605699185a10be9145e44d08417e0daa288a1cae24cfedd31f2398f01d11ac0f0af72767
  | 5, 0 => 0xbb87542bba79df97b8475872b4df9dd1b1f04de6b1df0ee7ab5f41ffa3a17829a32de262a32bdf82a2cd5ada9e3d16699a1900e199d1156794a610249054c1e3900ccfb28f2055418eff6df98d2499a4869091ac84e5d0f284d25559833f65ee7cf98b677ce84c687be05e297532675f7268dc1f7264202372579d20720115156e5a87dc6d6274d868cd19de68bbdadf646cdcb06232e20f5ae584b95a5490585a4cfabb57976b8656ae031f54eaf03d534bb37652f21bb64e235f5547b8baa94586913d3ffa78e53d280b613c9cdc5e377bb67e35ae4cb32cf2bfea24e8c204206e72631b616a0d183877c70d6372bf0a5270c90874a9a6083148e205bb7c08
  | 5, 1 => 0xfe9586a1fe2e07eefa4462eff8e44062f6c20266f454351ef404d759f0c824e9f0b6e5eaea5baf33e778ff23e71fdfa5e3c65ffad822a201d31070efd2764d1ecfd8dc8fcea46fedcca314aec637479dbc0ff7d6bb8c2aba
  | 6, 0 => 0xf43b0172f1098be0efef908cee6432c6ec490353e9201473e7ec2142def8c4acddc13115dceac13fdb824017d83b7632cdef792acdeaa29bc6ba47ddc614ac58c4539c56bf94ae4dbf8fd7bebf67a6ecbb83fd10b5f8d179b1e83acfb1857134a864ed40a7bb222fa60b8ae6954069f6903d756d8f8041d08747e9818663251d81729c4977d3bd13766ca3b67348ebdc7344154d710c2c2b6cd59d715a1c091959ec11cf567e93b0518fca974bc13e3c47f8c452435f83e03e7591563e70bac739e345da38685b0e34996d14304c3f95303b009626c90c9926c4360a2476f5f61c2b91e017bf90de12948b9b1227ae880e5af45c0911589f090c8210029e0a34
  | 6, 1 => 0xfdd207b7fb0b6ed7faca85f9
  | 7, 0 => 0xff13f26acf7e460ec5e73fc9bc640ccdbc5f363eb5f0be629113e543796760865bafac8c3d5622630d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303c0c0c000c0c0c00f0f0f0f00000000f0c0f0c0f0c0f0c505050f0505050ff0f0f0f00050005c0c0c0c0c0c0c0ca0a0a000a0a0a00
  | 0, 1 => 0xf0f0f000c0c0c00005000500050005f0f0f000f0f0f00a0a0a0a0a0a0a0af0f0f0f0c0c0c0ce0e0e0c0e0e0e0cf0a0f0a0f0a0f0af000f000f000f00
  | 0, 2 => 0xf0f0f0f0c0c0c00f0f0f0f0f0c0f0c003000300030003f0e0f0c0f0e0f0cf0f00000f0f0000909090909090909f0f0f0f0000000f000000003030303
  | 0, 3 => 0xf0f05050f0f0505f080f080f080f08f040f040f040f04e0e0e000e0e0e0050505050505050500f000f000f000ff0f01010f0f0101f0e0f0e0f0e0f0e
  | 0, 4 => 0xf0a0f0a0c080c08808080808080808e0e0e0e0e0e0e0ef0f00050f0f0005f0f0f0c0f0f0f0cf0f0f0f08080808f0f04040f0f0404a0a0a0f0a0a0a0f
  | 0, 5 => 0xf0f0f0a0f0f0f0ab000b000b000b00505050005050500000000007070707f0f0f0f04040404101010101010101f0f0f0f0c080c08000000f0000000f
  | 0, 6 => 0x404040404040404f030f030f030f03c080c080c080c08f0f0f0f0e0e0e0ea0a0a0a08080808b0b0b0b0b0b0b0b202020202020202a0a0a080a0a0a08
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x154040415321242c904042c80434448040420101043c8040414100e42c800742c4040408d04c42c8280414900741480c7414418041440434
  | 4, 0, 1 => 0x158040414400745c8040458b04041410154
  | 5, 0, 0 => 0x93201314534418c514d24101624c8307514d2010d4584805b514d20181457c86c7514d78131454dd05b514870131402c8040414d601314b4c16da514d2001d4564804c5
  | 5, 0, 1 => 0x15396669694c804c52cd1013145101328515f20c1d512013285153741316234804c515f05b69539c804c514d22599452250405148281014590804c516320101453493075
  | 5, 0, 2 => 0x1483001d4b7c805b5005101010d3c804c514d21b1d454c89aa51480401d4534130e52cd20c1d4520c1e8514404c014584804c52cd201014534405b5148040a1624c131a5
  | 5, 0, 3 => 0x14d2416d5304c6905153b8c1d4534806d52cd2413145241328544d201315320132c52d32259940148007434804c41454db1da516320631457c131a52d3307696b4c805b5
  | 5, 0, 4 => 0x14d101014b34805b514805ba1453413155153232c54b2013285148060a14014904042d321b1d401480434ad3201314b7c804c514d201c145201180516f20101453490665
  | 5, 0, 5 => 0x14d10c1d5734804c52c804c01532016d0558b34131744c80735
  | 6, 0, 0 => 0x534805b50132013105153d88307600b34804c5005201328514d201326614d20131b615378804c60054c86c750057c804c500b4c83075153201d4c615360804c615320c987615320c6c761531083076
  | 6, 0, 1 => 0x15320c1f1614d22504c615310805b62d320132662d320131b616334804c62d310804c61532253076d0b4c804c600014804040054c16da5153248307600b4c131a5005201300515304c99a615304c6da6
  | 6, 0, 2 => 0x2d322504c6153248066615324805b615304c1da600534804052d324804c600534404c51532016f7614d201300614d201307615320132a614d2013286153201c8c615394131a615320130e600b4c805b5
  | 6, 0, 3 => 0x2d3201307615320133760224c804c515320131560054c8966514d20118c6153d8804c616f34804c60054cc1da515323230762d320133360057c805b5153225066615322505b62d320131060053483075
  | 6, 0, 4 => 0x1532016c7600534904c558b4c804c6
  | 7, 0, 0 => 0x15324804c60054c805b500b4c804c5153201326615320131b615310804c60054c131a500534804c50054c83075153201307615322504c6
  | 8, 0, 0 => 0x54c804c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1dd735f8445003ff000007fff37efffe669cfff844007ff88a32800ccb18
  | 0, 1 => 0xfc22280060844007f0fffcd01cccb7cffe228cbfff77df73ef77ff661e278a
  | 0, 2 => 0xffe22801fffcdfbc00064087ffffffff03ff0200708839bff00032800eeb9a
  | 0, 3 => 0xfc7ff9279f789fbbf1f9bc5fe1ddf18fc666906678761d7c0ffc497fffffff
  | 0, 4 => 0xcfa008c807000193ffeefbef83ff811ffffffffff800193f1ffe0881eccb7d
  | 0, 5 => 0xffbffffc00388e2bf099a41001fff9bffe228020008820bff8023201e00065
  | 0, 6 => 0xfc622803987bbe6b3e802327ffddf7d038000c8073baff8006658c01cccb7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54d5753f56551583ff54140779f47e054c4713fffaaea0eacaa2b0559dc760
  | 0, 1 => 0xff3f8fc02080e00ffcffff055ddc77cffff8fc156771d83befe3fe669e07a0
  | 0, 2 => 0xffff8fc1ffff1f804305c0ff79fc7e0f23ff081feddf78fff5414f8000381f
  | 0, 3 => 0xf67ff187de7d1f8334f03d0559dc760544471066587e17fd9ffc61f7dfc7fc
  | 0, 4 => 0xefbf8fc156551582aeee3be793ff843ff3fffc1ffff1f83c8ffc2055fdc77f
  | 0, 5 => 0xffbffff99a781e815011c400000381fffd50500a888e20ffffe3f00060001f
  | 0, 6 => 0x1bbfafefeacaa2b07fffc7fcabbb8ec1fffffffc024410e559dc760
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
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
  | 4 => 39
  | 5 => 167
  | 6 => 195
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd85a58dfd7a7be3f4d403e6eec8bb82d2764d1ecd7c3259cadf1b5bb5d94a0cb02cf529af0d23e9ab6f5c2d9ef63b25925e5ba59259851691ec6f388f74f74888c27ed180e2878d7eb237ce6cb6160460a7881e567e93b05487d1a7541a5b6f40b7e6183d1e895d3c250f1237ebef8a376bc382323f9aa73204ebfc253d640b1e8aeb941cf456811a297e2b13fa3c4c116d787c0848de5002f52d0b
  | 5, 0 => 0x581b4b7254edb8d254becfbe50e360ff4dd749cb4c1250dc482630e146fd9b9846902560467be4b7413af6e7404b23213fdd23573d9581993d8a7e9e3d124b013c604b6c3c29fd9d393d3eaa38dd82a03804c3bb36e309223456455234353bbb332db00932ab765b329a2e742fa8fe252b31ab2629c5960a27882bf825ddf9e12551b650253c66e625247409251f9d7a21162beb2106125321013bc41f8d2e931e03d84a1df125b31b8897351b4d4a9917bf90de17bcd0bc1799ede5176a357f13fa3c4c11b1885811515eae0f0260ba0e60bc6f0df1a8a10bf82df10ba2497b0970e87a088bcf9a0886f90b081183ec03e03fc303db69340173d9d800db2c7c
  | 5, 1 => 0xc23122cac1ef3172c19f429abf573d4ebbf4ca63b82ab85eb647e139b42f0f3eb3b99276b25dc41eb24c851fb1d262d3b1a11cdab1591820b15103f8b06b75e0ad32a242ab07b4d4a824ded4a668c7f6a3cb5463a328d169a19b04a49e7c99909a84959d99ac9363993aa51b94b85f89932930899179596a9113e54390044e1f8f9ee2da8f73fa238ebe778c8db4eef98b482fe987e2532585ffff6385565d8d8515a6e08267bfab7bf4df697967608678ffa5ac78c159567788de6776ec582073ef141d6f2d18d16c3a7a656b9a0ca06525170164d62f5660c3122b600756335f0ddbe85c5b867e5bafac8c5b0eee2e5ad4bc605a7a674459f7ce8f59f2f800
  | 5, 2 => 0xfeeff2c6fd6cf158f95967f4f90edd25f42321b9f223f341f064ff2fefc03b52efbb64c3e88cecfce6abcdc2e6245e7ee5cff3aee4d0807fe292339de1cc03b7daf0dba8d8c216e2d8901839d83b7632d7b86e93d7574a9bd6440ce0d6146af8d2ad4b35d1f5f0bfd1dd9fc2d1260eb6cf7e460ecd363325ca1c9840c5e7f1edc5e73fc9c5710869c5039231c4c02caac399a3f2c37f636fc24164b4
  | 6, 0 => 0x53f5649553f08e0653de03915096e8204db527d74c2eb4744c2c264e4a25c114480b13b746fc9e734677704443e5a6ea42ab7d4b3f6af7753de9876c3d5622633d45a29b3ce606333c55fb053aa69dd83a9ef4f8396d0f6e385ec8e5380242eb378eeb7934c550773483af6e345281273416765831a80ded3107eeb33060454f2f4793972f3f7f6f2e8b16512df7e5342d2ec19c2c4877812b7939922aeca92929dfe90324bd8a78240767322055be2e1f65d2121c2d5a561c2883c71bc5544f15ba0beb15862d3b134e83c4125ffa7210e5f5460fb6f6d10f0260ba0e310d2b0bbb60490a625f7c091720e507e169e407b94d5506b4a15706a72c5f0447e247
  | 6, 1 => 0xa62f7472a5a38837a576a76fa312ef80a30e18f1a30732c0a15648f7a01711039f150c9a9db359149dae82859d513c9f9d1f6fec9c1bdd469bdfa12a99fe81f0997712ac96d7e0f396800abe949eeb8494177c4093621e3d92e607d592cc13e3925c6e2e92590b099257979f907948c58ff3dfb08fef09218be91fc38980914585ffff63812576f37eb9f2877cdff2217c4cd73c7bb0036675b96b537493c4e07218fd216d380ad06b26dd0e69e6686e69e39a5d6978f236670c46a464a3b82661acb03860855670604c94185f90f1ee5f4421ba5edd3ff35dd032dd5d6d0d235cf4d2525b25c00458f63c6558f1d003571e089156fd873c56167cdf54a8fd25
  | 6, 2 => 0xfd61eb87fc9147a8fc4496c0fba20aa8fb78e50ffb2b1550fb02aea3fab0dc02f61500dbf5abd86bf40edb8cf0dd32ccf0dc2aa3efa8af33eac8395dea01995be8c92918e7a8f980e5ece2a2e59d0667e4880f70e3671ea8e0fe902ae021f484d930ae0fd929f383d88f1b14d7735298d717dc14d6572792d64c046bd5fe7452d50c53cbd2dbdfc6d2ad4b35d2a3c54dd2502e8fd0fd7416d0c36bd4ce1d5439cdf081aaca1aedeac84a408cc75c9e4cc6d05b76c59e75ecc5700b44c51c6662c3c051f7c0b515ecbffd4df6bd59f062bc5f363ebb78fa15b960281ab66647b1b453c10cb2a3e9edb09dbbcfb038cdb0ae30fcbfac88a463ac2d6267aa1a58f5
  | 6, 3 => 0xff8168a2ff7f26a1fdd9a87e
  | 7, 0 => 0xff8168a2ebb17d13e4fac21be292339ddf9b2bafdd329d31bb341e12a967b5099d544d899374a8b289a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de4638bc0343cbfcf3104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a0510000000008400006490240200324022010018a40900000c9214804000919240200048c5200002006490080000018408002088040000104022000000c05100800002004000000000000940440630000102201000008100880000629004040031480200000244010100084200802028019260281400c9301000000000185900324c04004000c404002000620042a0064980800812008020a801926034032406301
  | 1 => 0xa00110000041028800006888040000400c520000000408800009101880400010144020020406200001020110080041018800000000c20200044062000002203100800000084080080992402000180a2000018a20100000c5008800008098a40000104402010000403100800003144080000100204000000a1000000000001000d1008804004080c40200414c920100192031008004002880000010144000000000001
  | 2 => 0x2088080000104400000008020000000c5100000002008080000204404000010a202000000a101000000308000000324404000000420200000851000018a2090000040018800000100c4000031406200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1018411203c70b1a30005061020b0e18509101c3050a101800400080
  | 4, 1 => 0x1c388061c00c
  | 5, 0 => 0x2a591212e3c720407cf973c74e1b24683913064c172c54a130e1c392
  | 5, 1 => 0x5a9c99f22b0b2952ad51134a49a32ea0f274c451972e81287485d0a3
  | 5, 2 => 0x34a889724a90116a4959124453342e1d9a7408191162b98073a857ae
  | 5, 3 => 0x78ed4876480b9760a943a2ee5807705ce37465cb196870bb656c9819
  | 5, 4 => 0x8506030801cb912c5cea93cfda910ed4e912e843be7a614872ed1e95
  | 5, 5 => 0x10d4b23c5e0a3
  | 6, 0 => 0x8b1e34c8b1d44c8e822a7912e2ca932239e8e9c89e91215478d16232
  | 6, 1 => 0x97162bb2259045229e749229cf47509e3916479aa73c1cf4c9b1d507
  | 6, 2 => 0x409d0074e788bb993e7273c9d4285046645512a2a08e453a88c9e335
  | 6, 3 => 0xe58f4d3d3da9e8b34f076a46628991a6289881a879aa0f169a7a244
  | 6, 4 => 0x7679abb0e9cf488d1e44b2d1d3878f1d9203cd5aaa6a9e3354f122b5
  | 6, 5 => 0x649c3a74f3142a8eee3480f1d3b58f190484f3a7358c1d3a78cd664a
  | 6, 6 => 0xa1446
  | 7, 0 => 0x9d01122448912281020229c8912281020409c891
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 3 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (17, 1), (12, 4), (21, 5), (8, 40), (9, 13), (9, 41), (12, 13), (17, 16), (24, 16), (17, 49), (21, 20), (28, 20), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (44, 36), (44, 40), (44, 45), (60, 52), (60, 56), (60, 61)]
def r1sG : List Nat := [8, 9, 17, 12, 21, 8, 9, 9, 12, 17, 24, 17, 21, 28, 21, 21, 24, 25, 25, 28, 44, 44, 44, 60, 60, 60]
def r2sG : List Nat := [0, 1, 1, 4, 5, 40, 13, 41, 13, 16, 16, 49, 20, 20, 29, 53, 56, 29, 57, 29, 36, 40, 45, 52, 56, 61]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 2
  | 4 => 128
  | 5 => 489
  | 6 => 294
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7f09f5645a5ad528
  | 4, 0 => 0x8a3887f284c95b7d823dd9798225170c8101786d7eb9bc737bbf4d8c78bf3364777765f4750e85be7142bb5b6db724b26972291d685614c365c7496f622fd29e5fb33ed65fa5b8285f272b775ec8b6205e8e071c5cfbe67a5b18087a5abf3abd5a5953f8590ed874573568605213a2fc4e0d77e84c6eeb3c4bd0cc2b415864c43b2981823a03882238e0fdff3297cd592c3b12f029d442cb2990543428014cd3274b47e726ee6d762673ac4c26143ed625f67d6725ea3d951b4b526b19c1e97718d6328d18d515fc17853dba171da50615b86e1414e0f94914080bcb0d0cd6530b781e4107cc2e4506c9ff820643577105998ac903e92880013b1d5900ab98ed
  | 4, 1 => 0xfba7fa77fb299c06f83faeaaf7cc0f2ff7a2b905f79bbff0f6ab1c37f588b45af3da3156f2880a63f1e30db4f1bd2a5befe0350fed379ff8e452b8c9e4264669e3df67d7e1677936e127cf7cdf2acd79de493166db177265d944f0f0d589fb3bd4b503f0d0843363cede099acc0cd3e3c9a788f2c8d3d9b2c8035880c7bbea88c79bb31bc67ae93ec652f637bfe3d41ebf57c0bfbc93a469bb9cc8e7bb7fc115b92dac5bb914e9eeb6e074e3b466daa6af5e391fada535d7acdc410babd86631a79b98fda6e9308ea6251bc2a2dfb52ba12f52e29ce9f79f9c38a4f29ba457d19a341d6a9a2400d099b9371698c4e94c9719586c962a80d193f146998d725c00
  | 5, 0 => 0x199b7a7918ce456318ba632d16a39067169199a6161baf1d15e856d71411248e13910c481367dfa0133433a812dbcc411268c0be122c788211cdc7ca11b3fdf01193c97311209ddf10f8502810bf1fa30f7752330f21d0cc0e47204e0dfba7f50d9cf73d0d8da47a0d6f728c0d6b25a40d64d7280d62f8e60d0e71fd0ce946700cd052730bd754a20b32c6cf0b13a06b0a1c8e860a105bd4098448750977acc508eb9966086a0b4b0849fb5208290f7807d3b0170774ff5f0743171b073b010806c9ff82064b4e4405ec9d8c05b29f35056e4f4d0429d1060425bb1104192ac503c451b90359aec1030e69630180eac0015338f0008e1410005e0546003d11f0
  | 5, 1 => 0x39cb3e4138b2bc823898200337c890db374bd85f36bfc5003513348234ccc65a347a857334669697342290c93389e1ba31ed082a31e8ee4230f8817130b8f6d930b7226c30a92b2e2fac42852f8cff892f66cfe62f5b2bd52f349eed2ed5ee352e9befde2e77ad332e1943d42d75a4bc2d4848ec2b784ecb2b5546532b032cdc2afc68632a4c577b2a4b15b62825bfc727f5a75d27b07a2824469cbc2312171622d537d0229f95bd2203b75d21e2c53d21b1452221050bec20544fc71fee27001f9f7b951edf2e461e57ae251e17a40a1dfb0b3b1db690c51d62cfd81d5e059c1ca8e4481bde04401bc0a5f81b79e5081b61f5401b27f6e91a25034b1a213561
  | 5, 2 => 0x5353413d52694ce152021f36516006ec50ed53ee50e8bfce4fc573794fb83edf4f5b7b764f235b2f4f08a7674ee061224e61a3284e2f0e754e101cfd4e0d77e84e0282484d88b51e4d6030dc4cd41d7d4bd0cc2b4ba629404ba5b6524b53de234aef1ed84a03fc8548539a3c4689bf06459640de4594e0b9458ba7c2450a2d7f44e4ee3144aaf3c8449b5bc64445ac4743a8c50543221cf442f70c72426cf3df41ca2d2141a6179f41902eca41646966415864c440b633d63fe561fe3fab61433f8d81643ea21b4e3e681cf73e538c033e4d87653d98742d3d82df3f3cefa4523c9d8fd83c6f90e33c656f913bb7a69b3b158df33ae433fc3a94086e3a053c98
  | 5, 3 => 0x7c469bcb7aca43357aaf436779307ca27876e492781b43ff76d077ef76a6b99575bfc382752d4e937517cdda7501c24774d87a6674b91d227493cc32747f1ecb735964f572f984f7720864f5718022f16df616216c5ba22a6a3e74f769d1bf9069694f9c694e40d4684bd21b67da18df65c7496f63e5faef63d88dfa634799d06301d7e462c774b461c1332d60728b375f9b9f5a5f8514335f4259b05e96a4275e43f3565e1b6f145d9b48db5cb6b81d5abf3abd5a85680758c2c6fd586eac49582a17ee578af45b57395e0956e64a7656a0aefa569a3c5456524dc656517f1656276a8855b4f8105510f59254fcb24c54a84f8e549e0194546e51375464033d
  | 5, 4 => 0x9c847dab9c402ab29bb208479ba77ba39b6ccc9f9ae059c79ac2608d9ab6674f9a8933119a69739a989d728c988f7d0c97f6cdfd9743d59d94a8c44e93f1469993b661939394a72d92c3da0b92bf431391d4b2c09102468e90dd3d48903f9ae98ff266398fde84458f9bc8388f8176448ef97ef78ef562e58b5bc1cd8b3300fa8afee9828ae5cac58abfb0088aa6ed9b8a6a4fc689c6920d89b06c45894a162a88be02cb88af91ae8773c0888703adf586f57aa586ab6d73860f258f857c5dea84ec2ea78485e9ff83ecf85283d5b76983bbc74e82a05fc8827a9ce67fcf9b1f7e8f50c57e2207d17e033d667dfb17617db26dec7d614d2f7cbb6ff67c52a508
  | 5, 5 => 0xbe6585ebbde03df0bd09913cbcb446a0bc6778f2bbdb99afbbc1417aba16a55db914e9eeb79335e5b781e1acb633d4ddb5254638b4f237cdb4e9ced8b4cb9e62b36511dbb3445b57b2d8fe7cb0dfb7cfaf7648c1af23e67caf1d9145aeea3562ae56697bae471e91ad3a29c7ace0e588acd19f27ab478e66ab447149ab225252aac970b1a9a98d54a9922973a8a185baa88419afa6e8a351a6694127a5a1fc78a597ae7ea50cae9ea436f995a3edf0dea3e36942a3b393dea37a814ba27da98aa1c8e06da048092fa02d4c40a01fb9ef9f8c34b09f5765769f51203f9eac57609e9d4b659e68a8449e0d82cb9dcf03a39db7f1b39d8b64689cf060489cd9d481
  | 5, 6 => 0xe1ccab77e127cf7cdfd38485df8fffbadefdfa91ddcdc90adcaa7879db98293bda616c31d9c8bd22d9b01984d95168ccd9176a75d910d761d85c032fd7c60fbcd7a145efd769d06bd478dab1d41e7cdad32a780fd31b5b21d1c21e45d1bc72e2d1b62c11d18accfdd12a18b2d10a0a73d0d20906d0d00c1cd05e9904d045f5a7cf683ee1ced4c182ce6f8f41cdceb5a7cd41bbeecd0c6da9cc962d78cc8b952ecbb852faca8a4f64ca70858aca512183c97ba73dc86458fbc78c4bc7c70ad184c6597ed7c62bfa26c5b7e750c5b2ca0cc3f79baac36b884bc2cce36ec26e32b6c240d00fc234345fc1e21f57c1a82100c17fbc9ac12b96e4c03186f9bea92526
  | 5, 7 => 0xffaad520fed5ddd5fc2531d9fbc6a60ffaa50d48fa86b4bbfa6c9fa0fa2fbeddf75ea2e8f67fc2d0f5f3af71f55a08faf4b7de4bf47da22df47d156af2f4b397f287e9aff240f670f2304c6af08ec2bdefc034a5ef23fd59ef18e3f6eeb6ab84ed710b64ec24d236eb1caa69eaa575dcea83fb5ae996c2cbe787ba6be70d4c0be60c1fe6e4a7dcb4e47a5e80e3f3525be3c7f611e38ff4a4e303e145e263fd54e1d7e9f5
  | 6, 0 => 0x43008fa742e5c3df42871327424d14d041b0659941a6179f4149bbcb413f45b740bda86c404a676a3e681cf73b158df3399ca66b393df5b33903f75c3848117737bbfe1837a3a935358d480d34d9a281343d686b31bc29e330ead9672f8f29322efcc05d2ed2432c2d299f7e2c9b71eb2c02c2dc2baa31592b1ef9ae2af4f3c32a00157628f2ca8b283f5fd5270d52a326afe35026460bbe2515ed7321bc99d521232dd120cbf61c1bde04401b5fb91f195f7430145aaf3b144895ee121598db10f606ea0fc70a410fc4edaa0d5c65d20d14f4620ca791a00abea6d008f8b390086a0b4b071568b505cb228a04c36f2001fcf090018aaa500003e16b00006513
  | 6, 1 => 0x77f4537676b8825076ade48575f1a610747577fd744bcd4e7445d9ac736bdd5f705bef6e70235e056ed843656e66862c6b9766d06b3e973e6b0b5371682a3e60672b1cfe6711cf2a6685bbcb66096fec657c412f6504854a63d88dfa61c1332d5f3e9b105ee01e1c5e540abd5dcf7d955cfa4a59567a3ffc559928b05474130d546d3160532abcb751b16e51513621b14f81cdeb4e2ffb6d4d74c1dd4c77f6af4c06e7864bcce92f4b29f2c94a9ddf6a4a93dc0f49ca3bc9494068f649066a9f48cb8ba947b36e1147275ab24703bd39470002204637ada745ab9a48449839e4444e756c444645a14441741443e2c35c43bf601d43bc545e43a8c505438ca306
  | 6, 2 => 0xb447dafcb3df100eb2b79cd3af7648c1af2a4383aeea3562ae1b9b5cae1a988cad8e852dacbd2288ac092051abd57362ab5134f3aaf972f6aad4dba4a7b0f6fca6e0c42ea6821376a648151fa5e25b97a4d17b18a44567b9a3491945a11a66dc9f6683e59d0094709c25a7509ad404d69a3a15e09a0f4b379852f4fe9816f00697d04698976864ab9744333994dc7046938a29819380c0119360afdc90b5a53b8fe465688ed0f6788e9d0f008e72be008c7e9ded8b84ec7a8b14505d8aec3d6b8a37a29d894840bd88e9900588af91ae881a756a857113ac8538e25f827b89de81d6f8c081357f02812471ca7dffc10e7df505407d1812c87b80e0d179443514
  | 6, 3 => 0xe6a9fc4be68852d7e66ffdf4e4f948cde46d508ee3c1d732e335c3d3e1c47c2de1c2782ee185b838e054aec2e02f146adff51e1cdf8fffbadf5c6f0ddea8d90cdd59c1a7db02d8fada6a29ebda69793ed9e33cefd8677c85d7f91da1d7c60fbcd7bf1f4ad614e71ed5cb093bd5bc71e4d5b63666d57c380fd3798aa9d234bf31d210ff83d1205bcad0d00c1cd02f1cc8d024a320ced4c182cc7a8dbbcc3269eecc003137ca77e055c979af31c85e8718c7a5af52c72d62cfc70ad184c6597ed7c2be4c71c25a2d39c17980f9c164af82c0ca2c5ebf6964e8be12207ebd4d74f1b8c06905b8be70f9b764b8d0b70e598cb61bbbcbb5e1bd74b5810d73b4e69fc1
  | 6, 4 => 0xff18b6cdfed5ddd5febc13fbfe6b3c8cfdca179bfdc735aefcafe76cfc3f9204fbf13dc3fbdcfa7dfb7e49c5fb444b6efb439ac1faa50d48fa778897f9419e08f908b37af77bc060f71871dff6b9c127f68c5e80f67fc2d0f64c7153f62dadc8f5f3af71f4a6a8c5f47d156af3ab496ff34c98b7f3129a60f2f4b397f204cb47f1fa7d4df10fecfaee1b43fde8865fd0e7aeb8d4e7146636
  | 7, 0 => 0xed0bf776e8865fd0e3c1d732e335c3d3e054aec2d3b21256cc9e836fc927feb7c7ac3e4dc50133acc2be4c71b9bca21da323d1d6938a2981788d0285782e51cd77f4537675f1a6106888f6dc653667d8390efd9136487f0130ead9672f8f293226460bbe1944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c3333333300000000ccc0ccc0ccc0ccc2222200022222000cccccccc004400cf0003000300030008888888888888888000000033223300
  | 0, 1 => 0xc00cc00cc00cc00c00000003333330000cc00cc00cc00cf33333220000000088888800888888033333333330033008888888888888803300330033003300
  | 0, 2 => 0xcc88cc8800000003030303030303000ccccccccc000c00222222222222200000000000cccccccf3223300332233008800880088008803333000033330000
  | 0, 3 => 0xcccccc0000000003020300030203000c0ccc000c0ccc003333330033223300c0c0c000c0c0c001111113311111133cccccccccc88cc00330033003300330
  | 0, 4 => 0x8000800080008001111111111111111cc88cc88cc88cc8b0303030300030000ccc0c000ccc0c022112211221122110c0c0c0c0c0c0c0f333333300000033
  | 0, 5 => 0x4400cc004400cc303033303030333c0c0c0ccc0c0c0cf322330000000000cc88cc88cc88cc02020202020202020ccc8cc00ccc8cc03222300032223000
  | 0, 6 => 0x888888cc888888cd111133311111333c8c8c8c8c8c80003033303330333033c000c0ccc000c0ce222202022222000c0c0c0c080808002222202022222020
  | 0, 7 => 0xc0c0c0c0c0c0000222222222222202088888880888888830303020303030200c000c000c000c03232320032323200c080c080c080c083333333000000000
  | 0, 8 => 0xccccccc0ccccccc3333333333333000c0c0c0c0c0c0808222222222222000084848484848484870303030202020200c0c0c000c0c0c00333033303330333
  | 0, 9 => 0xccccccccccc0ccc30303030303330330000cccc0000cccf33333003333330000880000008800030303030313131314444440044444403333333322220000
  | 0, 10 => 0xcccccccc40404043333333333330000cccc0c0c00000003222322232223222c8c8c8c8c8c8c8ca222000022220000000000cc000000cf333111133331111
  | 0, 11 => 0xccccc800ccccc80000000000000333300cc000000cc000333333223333332288cc88cc88cc88cf3220000332200004400440044004400303030313131313
  | 0, 12 => 0xccccc0c0ccccc0c3030303020002000c8c8c8c0c8c8c8c3333333300002222ccccc000ccccc0030313031303130318c888c888c888c8b333333333333300
  | 0, 13 => 0xccc0ccc000000022330000223300000c4c0c4c0c4c0c4f222000032220000c0c8c0c8c0c8c0cb333000022220000c8c80000c8c80003333000000330000
  | 0, 14 => 0xcccccc00cccc8800000222200002222808880888088808b000300020002000000000004444cccf300330033000000cccccccc00cc0003333333330303030
  | 0, 15 => 0xcccccccc00cc00cc00033220000332200880088008800891111010111110100c0c0c0c08080808000033300000333cc00cc00c000c002323232323232323
  | 1, 0 => 0xcccc4040cccc4043333220033332200cccc4400cccc440010101010101010100cc00cc00cc0003320332033203320c0cc0000c0cc0003333333322222200
  | 1, 1 => 0xcccc0000888a32300002323000088888c8c88888c8c302030203020302cccc0000cccc44473330300333303000ccc00000ccc0001010101010101010
  | 1, 2 => 0xc000c000c000c000000033223322cc00cc00cc00cccf333001133330011ccccc0c0ccccc003300332233003322cccccccccccc888a323232300000000
  | 1, 3 => 0x80808080808080b030303030203020cc88cc88cc880003333333333332200cccccccc0044004400000000033003300c000c000c000c3333330022222200
  | 1, 4 => 0xcccccc00ccccc003333200033332000cc00c000cc00c000000000000000033cccccccc800080000003232000032320c0c0c0c0ccc0ccf333333333333030
  | 1, 5 => 0xcccc8888cccc888b333030333330303cccc0404cccc0404303030303000300cccccccc8888888b3033303330333030044004400440044000000003330333
  | 1, 6 => 0xcccc00cccccc00cf333333303030303ccccc8c8ccccc8c8000000011111111000000000c0c0c0f333333322002200c8c0c8c0c8c0c8c3300330022002200
  | 1, 7 => 0xc0c00000c0f200320032003200ccc8ccc8ccc8cccb333333333223322ccccccccc8c8c8cb333333320202020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3020130201003
  | 4, 0, 0 => 0x608160b415080714406020b0d41207111340607040d40612021140607090d407010d0e406100f01408070b0e406070b0d40c08070b40a06020440a0602094080701004060502044
  | 4, 0, 1 => 0x6120204420081b0141f08020b406081e0b40612020b406081d014150802144061c0201406081b1a41906020140602040d40608160940610011840308070141708070b4070b0d134
  | 4, 0, 2 => 0x200807264061b0b0d420080121408020b1340625020b40807041340608240b40608020440608012340608020940610072240802010e408070b13406081a2140608020b40807010e4
  | 4, 0, 3 => 0x20082d014060b210d4122c071140612112141f081b0b40608282a4062b020141202011340612022a4061224014062902014080204134060828274060824094061202014061202274
  | 4, 0, 4 => 0x2008070b4081b0b1341f080b21406081b04406081b0941508070b406340b0d4060833014081b010e406071a0d40608243240608310b406081b3040607112f406081b0b406080b2e4
  | 4, 0, 5 => 0x1512020143808070b40608092140807260e40801210e41508020442008073741f08071a42c08070b406080b2141512070140608023640608352a41508020b42007010d4150807044
  | 4, 0, 6 => 0x122c0201408071a1342008070140608021a406080b40406083f3e406081b3d406083c0b406080b3b40608340b4150828014080b2113406083a2a40608390b4060804214060802144
  | 4, 0, 7 => 0x6121e1140608454440612014040602012f40610084340608420b40a06020b4061d010d41f070b0d406080b4142008020140605020b406083f30406080440406120226406082d0b4
  | 5, 0, 0 => 0x6070b0d4060839014d510083901135064c0839015062508070b50612081e015000612071140610340201506100824265384c08070150607010d4b50610084a01506100807495480607010d50647081b01546150807015
  | 5, 0, 1 => 0x65008012154f061002015060802010b506080702045064c070b0d50807264d1350801214d1354c0807261354c08012113506100801405061002013b50610084e015060802264d51008022613510251707115064c0802265
  | 5, 0, 2 => 0x64c08013b5101707010d54615080201508020152135060802522a5551008012150610082d015060834014d510083401135061008542750807010b135060802014450610532a0d5064c08340150608240152506082d01515
  | 5, 0, 3 => 0x65c08070b55a0807011351f1008070b506075b520d5065a08020150612070201506080752595064c080749506100801585560607260d557100807265560601210d5064c083c0150608013b4d51008013b1350807522a135
  | 5, 0, 4 => 0x120807011350607010d5e5061208072a5065008022651f1007010d507010d5d13506120802015060828070150610080141506100502015060801404d50602010d5d510080140135064c08014050608521121506080201045
  | 5, 0, 5 => 0x561508070150608070b515560634010d5001f08070b4640608070150663081b0150610086201506100845015061008542a5062b08070155606081b0150610086121560060802015064c082d01550080726135065f0807015
  | 5, 0, 6 => 0x66a084201515630807015060869020150607010d515064c0801415066807010d5060502014d510050201135064c05020152006080701506082802015061026210d50667081b0154c1f08070b506100866015060865070b5
  | 5, 0, 7 => 0x64c250711506076e010d5061008016d506102502115060752260d5060152210d5060842014d506086c02015064c084201506106b010d50a0602014d50a064c02015100807010e508690701135600608240154c1f07010d5
  | 5, 0, 8 => 0x61008023051008070b135064c08070b5061008740150608073751506080701735061008613b5600672070150610081b265710607010d5061008020b556150802015000608070b40a701002015100802016f510250711135
  | 5, 0, 9 => 0x61034260d54c0807010e5067708070150608071b0b5064c07010d50c4c0807015061008160150607010d76510080730135061002010d5064c080730515630802015000807010e4061034750d5066a07010d506100807375
  | 5, 0, 10 => 0x6083507015060807017a50663080726506630801215000608020b4064c08070950a107907015061008020450608075b5250006080704400060807094480608072a515100807265480608020150608785221515100801215
  | 5, 0, 11 => 0x6081b010b5064c08073750807015d1354c08070b135061024010d51f080701515060802015d5060807017e5064c081b265064c08020b50610075b7d515080701525061008077c5063401520d5061008017b50008070b134
  | 5, 0, 12 => 0x4c1708070150610820201507010d4d135560608390154c07010d135063481010d5800608070b51510080226510170802015064c08160157f0610020150602010d4d51008532a1351002010d135064c08532a5064c02010d5
  | 5, 0, 13 => 0x1f100802015560608013b5061008262150687080701515080201525068608012150685080701556060834015060802017a5066308022650610082a8450607010d83500060802044065007010d5170807014d556060802265
  | 5, 0, 14 => 0x68a0801215151008540150663080140506100839265064708070b556060801405151008014056006081b0150608070b2150608020189506083a07015060752110d500061202014060802015e50608070151506080752885
  | 5, 0, 15 => 0x60807018f50608390152506080144215061008342650608010b21506088e0121508070151135061008078d54c1f0802015061008018c5060826214d506100834755068b08070151008262113506080201515064c0826215
  | 5, 1, 0 => 0x66a08020150610081b0b591060807445065a0801215064c08073d50a1510020150608340152556060502015080752261351008900121508015221135560608073e515100502015061008263b50608522a21506080252265
  | 5, 1, 1 => 0x5606250711506083481015122c0807015061208012150a06630201506101b010d5080701761350607260d5d50601210d5d5064c0802015060802017655606084501506100826405060801523b50667083f01506630502015
  | 5, 1, 2 => 0x6940807015065a083901556060807305151007010d5151008530150608070183506930807015060801524050692080701580060807015560608070b560060807265068a08013b5600608012150650082621506120807265
  | 5, 1, 3 => 0x64c1b010d50802014d135100807019654c080201135064c2502015066708070b5061001403b506950807015066307010d506100502265060508070b5060824014d5064c0824015064c081b0b5571008070150006081b0b4
  | 5, 1, 4 => 0x50080701135061008422650634010d5d5061002019a5065008020150a06100226570100824015060807012f50610340199546060807015069808070150a061039015061002019750a0608070b50608690121556060807095
  | 5, 1, 5 => 0xa0608070950610080b215060842015250a0602015259c060807015560608160159b100807015560608532a5560602010d50610251121506630807045064c72070150610080761506050201525151002010d5700608070b5
  | 5, 1, 6 => 0x480608072650a0610014054806080121506930824015061007260d54606080201508075211135061001210d506100501405069d0807015068607010d50608025211506100830215061007750d5066302010d51f10081b015
  | 5, 1, 7 => 0x608070b0d54c1f081b015060801215d506081b01515064c080b21506100801a1506120807115a006083f0150006080b214061008012e50a061207015060853070b5061008789f5066308020450610089e01506102539115
  | 5, 1, 8 => 0x61034010d50607010b0d5a31008020155606082621510170807265101708012150607260d4d51007260d1350601210d4d5064c07260d51001210d135064c01210d506080701a25068107010d5061002260d5061039010d5
  | 5, 1, 9 => 0x64ca50701506630807015000608071a41906080701517080701525100801406f506080701a45600a06020150701520d1350610013b0d50607522a0d5064c08012e5060201520d5060701440d50608077852515100807015
  | 5, 1, 10 => 0x6a60802015600608070b5060834015d5061001400d510170839015061208070b5064c08071a520100807015060807265e5065a07010d5060801215e510081b011351f100807265064c081b015200807015151f100801215
  | 5, 1, 11 => 0x630807011350020080701410080701a85066308020150687080726506850807265600607010d506a70807015150807014d5154c08070150634010d4d51034010d135064c34010d5065007260d5061207010d515100802015
  | 5, 1, 12 => 0x6100711a95150802014d5066907010d5154c0802015060852262151f0807010b515100824015175a080701560060807095204c0807015480608071154c081b011354c1f08072654c1f08012150608072651506080121515
  | 5, 1, 13 => 0x64c0807265064c0801215068a0807015060801217658608070113506100802265061008390156308020113506860802015066a080121510080201a8506100801ac5ab0608070b50610aa013b560060816015061042010d5
  | 5, 1, 14 => 0x610083c015061008013b5060807020b50608014089506100834015061007300d506ad0807015060802522750610070b0d5
  | 6, 0, 0 => 0x600608070159156060807016102517080701600065008072650610aa08070160006120807015000607010d5d506100801219f600061008014055606080701266061008b00701606af1007010d6061007012a0d66006100807016000807015213506ae100807016
  | 6, 0, 1 => 0xab061008020165606670807016ab066a0807016000610250711556060508070160610080702016150610080201600061008420150610080126216000a061002015000610050201506080701522160610080726886150610080701660064c08070160610080726216
  | 6, 0, 2 => 0x5606100801216560608070111606100807240160048060807015064c1007010d6061008020127600061007010d50610250807016064c1008070b6000610080730506100801213b6ab060807014d6ab064c080701600061008070b5560608073f016ab061008072a6
  | 6, 0, 3 => 0x66710080121606250807014d61025080701136064c25080701600061008532a500061002010d5061005080726606102508072a60610050801216061025080201600064c08070b500000608070b406080702014d61008070201136064c0807020165606100807266
  | 6, 0, 4 => 0x6100872070160056060807265005606080121506100802012a606100807019a60a061008072660a061008012160610080701976061008b1070165606085307016000607010d4d5001007010d13506100807015e6065c10080701600064c07010d50667100807266
  | 6, 0, 5 => 0x61008070151600060807015e5061008011121656060807014460a060807015260610075b010d6061008070159656060807010d6af10080701136064caf080701670061008072667006100801216060508070152606af100802016100807012a136064c0807012a6
  | 6, 0, 6 => 0x64c08070151606100807260d606100801210d60610080701b366056060807016004c1f08070150006080701515000610082621506100701210d606100853072660610085301216b206100807016a056060807016065c4c08070164c1f1008070167006080701526
  | 6, 0, 7 => 0x64c0807015000608070176506103407010d60006100802015061007010d7d6b606100801216061008a507016600a06080701606080701520d606b510080701606100701260d6061008071b01600060807522650610080701b4600060801522150608530701526
  | 6, 0, 8 => 0x560608070201600060802014d5001008020113500064c0802015151008070201656061007010d60006100824015061008075b016b80610080701606b71007010d6064c08071b01606ae10080121606100834010d606100878012164c10080701136064c100802016
  | 6, 0, 9 => 0xab061008072667006100853016ab0610080121600560607010d5061008070121656062508070160a061007010d606671007010d606630807020160006500807015066710080730606100507010d6061007010d996000807014d1350610aa0801216004c080701135
  | 6, 0, 10 => 0x6080701214d61008070121136064c080701216b906100807016061008070226606100802012160610080739016ab0608070152606100701110d65606af08070160006080752115061008070188656060807012a6060853690701670061007010d60647100807016
  | 6, 0, 11 => 0x61008012a21606100802012664f0610080701600061007260d506100807013b600061001210d5060807020152606102508072660610250801216560608720701606105307010d69106100807016ba06100807016061008340701606474c080701656060807015e6
  | 6, 0, 12 => 0x610050807016060807010d5d60610085407016064c10081b01606100807019960663100807016000610081b015061025083901600060701520d50610080701406062508070152606af1008012161008070126136064c08070126606b71008070160610bb0807016
  | 6, 0, 13 => 0x6100807420160a0610070201600064c081b01506255a08070160663100802016000663080701556064c08070160610050702016061008072659656061008020160610080201406ab061008071167f061007010d6061008073f016001510080701500061034010d5
  | 6, 0, 14 => 0x70061008020160a060807014d60a064c08070160a0610250701600560608020150a0610080201667100807011360015100802015064c67080701606050807014d6ab0610084201606671008020161005080701136064c05080701606100508020160610085402016
  | 6, 0, 15 => 0x1008070111136064c100801216064c080701116ab061007010d60610080201116000610080726500061008012150a701008070160610080701bd600068608070150610085307016061008bc0701670060807014d6000663080201570064c08070160610250807116
  | 6, 1, 0 => 0xb606100807016001008012113500064c08012150610080701a96000610080226506085307014d61008530701136064c085307016000610083901506100853072a606100702010d60610085302016061008790701606100807010d60a06100824016064c100807266
  | 6, 1, 1 => 0x608070144506100807018467f06100807016060807010d4d6100807010d136064c0807010d606102507010d6000610083401500060807010b506100802010d6a006100807016560608070121600060807264d5001008072613500060801214d500064c0807265
  | 6, 1, 2 => 0x61008077801600061008013b500060807522a50610820807016064c0807010b60006080201525
  | 7, 0, 0 => 0x61005080701656061008070160610080701266061008070121600060807014d5001008070113500064c08070150006100802015064c100807016000610080701506af10080701606100807012a600061007010d506102508070160610080702016ab06100807016
  | 7, 0, 1 => 0x608070152506100807010d60006100807265000610080121506100853070160610080701116700610080701600560608070150a061008070160667100807016
  | 8, 0, 0 => 0x6100807015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe3c463f00000fffd7ec06da14fc00003f8210801b6b580fffff
  | 0, 1 => 0xfe0ac300fffff0036853f0000001b6b5bff25eb01b6b5bff25eb
  | 0, 2 => 0xfc00003f8f118fe0842006da1403fffffffffff018030b8ffe14
  | 0, 3 => 0xfc00003f8f118fe3ec73fffffffe3c463f92529ffffffc07d4f3
  | 0, 4 => 0x3f92529ffffffff8210801f7bdc0600c201c3b9ff00000
  | 0, 5 => 0x70ee7fe3c463f00000ffffffc00d010ffffffffefb1c
  | 0, 6 => 0x1b6b5bf925ebffbe853f8fb1cfe0842006da14fc3404006da14
  | 0, 7 => 0xfe3c04006da1401b6b5bf8f11801c138ffefbdefe3c463f00000
  | 0, 8 => 0xfffffffffff1cfe3c04006da1400750c7f0d01001c3b9c07def7
  | 0, 9 => 0xfffd7eff8fb1c1c007afffffff0036853f9f539fe494a7f6da14
  | 0, 10 => 0xfe08423fffe14e000003fefbdeffbef7806da140000003ffff3d
  | 0, 11 => 0xfffff780001eb0036853ffffff01b6b5b8ffe14fe494a40f2fef
  | 0, 12 => 0xffffc73f00000ffbef7bf000c2ffffc73f8f11801f7bdfffffff
  | 0, 13 => 0x6da1401c3b9f8efa14fe3ec7386da14e3be85380da14
  | 0, 14 => 0xffffb580000c20036853f0000002497afff2400fc36853f8f118
  | 0, 15 => 0xfc368507001eb0036853f925080182b180000e3fe0842007def7
  | 1, 0 => 0xffffc738ffed6ffffcf40104210036853fff5fbe23e853f6dad6
  | 1, 1 => 0x1c0030807de1401b6bdc070ee7e3ffcf78ffef701f7853f82108
  | 1, 2 => 0x28100fffffffc97af8ffe14ffffc73ff25ebffffb58000000
  | 1, 3 => 0x182b1bf8f118ffff853fffed6fc0000000da140034043f6dad6
  | 1, 4 => 0xffffc738ffe14ffc9420000000fc000007001ca01f7bdfffff1c
  | 1, 5 => 0xe3ffb5b8ffef7e3ff8d40704e3fdb6b5bff2fef000000007def7
  | 1, 6 => 0xe3ff853f70ee7fffff7809252901c3b9ff600c2ffbc76bf600c2
  | 1, 7 => 0x38ffe21cafffffffffffffffbef7bf0d010
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6bc563f588a0fffc7e24ec940fd6fafe4a414093b27580a4140
  | 0, 1 => 0x9293d1c0a7740242f87fe588a093b2703ffc9e093b27036f41e0
  | 0, 2 => 0xd962282daf140fff27824ec9c0029dd7f6fc9e093907038ffe00
  | 0, 3 => 0xf9622824ac140b2bfd03efc9e0b2bc501b1363ffff2781b5b0b8
  | 0, 4 => 0x9290501b13629dbf27dadac140696fa82de77c94943a9ff588bf
  | 0, 5 => 0x240d87d350ebfb6bc57f6588a0dbf27824ac150fbfe7824ec940
  | 0, 6 => 0x97b277db136bfb7be202daff5f969057e4ec940b6b05024ec950
  | 0, 7 => 0xb6bc0024ec9d093b2742caf1504940282cef9c092b0543f588a0
  | 0, 8 => 0xfffffe3ffffe0b6bc5424ec880daf1dc6dac1504943a81b5bebf
  | 0, 9 => 0xfffe7e2daf75f1c007ffefffe00022002daf759684d883ffc8a0
  | 0, 10 => 0xfd6e2a3fffea0e9622824ec9d6b7be77a0ec800040007fbffe29
  | 0, 11 => 0xf3fff0000015f202f803effff6b7bff7f0fc8004840081253eaf
  | 0, 12 => 0xf7ffd62dac140b7be763f589f6f3ffd02daf759dbf27dbffffe0
  | 0, 13 => 0x6d622828efe006d4fabe0ec800b6be57b8fc800a3be00385be00
  | 0, 14 => 0xfbfff804001d692b255a4a4140000dd7f6f40a0fd6fa83fff9f8
  | 0, 15 => 0xfd6fafc6001f6002205991360849422983000bfdbd07836fcff7
  | 1, 0 => 0xe7ff823cfffc0ebff881210621242f8036fc1f0a2bf803ffc9e0
  | 1, 1 => 0x1c007db0fce009bb27dd2508a6e3ff827affea0616f800903008
  | 1, 2 => 0x381c0a4156dbd07ff9ffe09f7ffd036f41f6fffffdb6588a0
  | 1, 3 => 0x10221adac150dbf2283ffffe0fd6faa400361f242c063efc9e0
  | 1, 4 => 0xfbfff83cfff40d3d050000001ffff27805001de494fafffffff8
  | 1, 5 => 0xf3fff5baffea7ebff8852508a0fff27db6f4fe7240d82400361f
  | 1, 6 => 0xe7ff87ff58ea7f7fff78003609000181fffc9e0b7bc7636f41e0
  | 1, 7 => 0x80029e4e41c0fffe7fbffc9f6fffe7fbffc9f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 190 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 190 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 190 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 190 then wireAt i else 0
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
  | 4 => 25
  | 5 => 267
  | 6 => 228
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf521829aeec99a23ea5b844ce8fa2a07e7e37651e09a9b9ddc7d68aace6f8f41b700ac50a3ab9c6e9939602b79b6bc8f5b4b84315a6edc14542b9e92517494664a03fc8548539a3c3b158df33563cc102f6078f72825bfc71a1dbf2e178afcee0425bb11
  | 5, 0 => 0x36fb77fa35b5602534d9a28134b483ca33c3e01132e4419e324fbdff3206cabd31394c6a30ead96730a120d2306431562ea458b02c23a49e2b071b2529d8ca36273a49cf270d52a3268720932594ed48255aeae324c23bd42411882223edf0df234aa04922bf8e6e21bc99d521427ebe20cbf61c2011ff711f53417b1ef1044d1dfaa2761a0980821975f96a191de8ac18e9e60b178677f3147a7c8013984eae136590db12d97d7c123dd0c31126828110f606ea0ff49f000fa7d1610eee23ac0e6003f10e40e8740d5c65d20ca791a00c6545970c5b40d80c27a51c0c043cb70abea6d00965f72907b594e005d65b6e03fd243c031b2553011831a00022abd6
  | 5, 1 => 0x788d0285782e51cd77f453767713362476b8825075f1a61075759d7e746e133170fddbb06cfe4af36b0b53716a9bb9f166fc82f566ad7399669efb9f6622a6ac6621603a653667d86504854a63a6ba4662dec525608e9310601127925ed0ee865e44db275dc787d85cd59db85aab58065a1f44a75893029c5507004654455366527fc2845221d82d504427884d75d28347d92ed847d18c7647b36e1147275ab24712da574700071a45e7b01c45b87f49456c2c5044f7b47d4441741443e2c35c426b12b74228ddd94202696241b0659940fdbce53fcf43633f0a35413f00cc063ca731903b180c243a989feb3a63ed5039c82b4a38e83da238a1b82a3759f7d4
  | 5, 2 => 0xb8c06905b6a7d2cab638308bb502c7f0b4f00b48b37fc0f7aee2e241ae95cdc0ac4461baabf9f0bbabc99746aba5c848a9928a7fa9913871a95dc32fa7f981b9a7d45a3ba5955fb9a4353d8fa35ca303a3296dd9a220e69ea1a02c70a0e30c109d7c73a79b5d559f9aea8a1099d9dfd498837da69830cc549817ff1b97e650a6974da19794dc7046936c5d4092d5681391581409912274d1908fbf909003ac318f5f2f068ed0f6788dd189e58aec3d6b8ac13ddc8a5903fc894840bd88e9900585e10cf485ae30b48538e25f8529516984bd8cfb8461cac87f81ee867d5789437cbeda347c8fee157b3b56c67abc2cce79d46dd979485a7a7902f7f178fb772d
  | 5, 3 => 0xf73c04c7f71871dff6b9c127f68c5e80f62dadc8f5772555f543f1aaf33d6921f2bc5fc9f1f59bb1f1d67e34f15e3fc4f15c5c2ef100bd64f0ab03e2f09bc323f0467c5cefce870cef45a989ed0bf776ecdb26e4ec30d88bec2b8ad1e97480a5e92a793ee8004a91e61dbf77e4e6375ce3e339b9e3c1d732e335c3d3e2657f99e1d08481e185b838e09cb756e0467ee3df931cd7de317c73d9e33cefd86beb13d7dfd7b4d7b95473d5323613d42af924d4063ec3d2d6c1bdd24c04fcd168bb2bcdcd228ecd37041acc4be1c5c985f537c927feb7c7ad4639c72d0fefc6fd700ec387b5b5bf0432a7be12207ebdc3ef48bd95a49bbc20f7bdbbfaae96b92ed21b
  | 5, 4 => 0xfe0638befdc735aefcafe76cfc2323b9fbb36f5afb6b020efb48fe7ffb19ee34fa778897fa1be804f8dd4277
  | 6, 0 => 0x4cd6c34a4c65983e4a79e7294a751f1f499f19ae473ecbde456c2c5044460e5c44099ede437d8b7f433ec291419231bb412fc6e540a3b3863f0a35413c4f6d7f3bfb07063b898f423b801f05390efd9136487f013537f89934e41ba734d6177a332976b233054d3b327c7d04327939dc32624a7831a0703c30901a4e2f9ed8a72ec86fcd2e2278742d89c9652d3836de2c3cc1332b9dd52c2b871bff2af96174296fc6632962e93a2695ee6a25a9ce35241d2fd823b7f5d72100ebab1ef1044d1acbddc71a81b71a1944d73e1886e889186b74c0163e719b145db8a3120450360f85a7b30ef334200b8b0e640afefb0505d65b6e03b5e5e90182928b0112603d
  | 6, 1 => 0x9dbadd429aea8a109a220ce599574d2198cb39c294da218192bc0a07928b072691ef97289132a1138e58c91a8cff9f0a8cba4ab68af95795856ec4e78511c4a4848fb5f9817645f3802e4f707f6599de7ebd74a67d366e1d7d0dd7437c198fe07bdf91897aa3c06379dce42379bff56a7985f713788d0285782e51cd77e32820778349ad761bee367430f06f704f405f6cb46a0c6c6881536a00ee9669393e0e6921a5eb68c5b7706888f6dc6877815a67f9105866c80b75653667d864c593d55f542ded5d5700715c2c0a365b9ff6d75b87a1f459e07bb958b4109958afb23055fcae2f53fa00c9524699ac523d81b0500162b64ecd458b4e47719d4d53bf22
  | 6, 2 => 0xdf966d64dda09adcdcbc956bdc1fe8acdab5d8dfdaa42842da226944d8d4ca31d8b6a7a5d857ce59d83c1b22d6396dbcd61d013bd5fe33e3d5faf238d5624329d3b21256d35f95c3d21a5b9ed1df93b0d1191397cf145b7ccd133ccaccbe6076ccb48c12cc9e836fcab9a254c99fd69fc927feb7c7d0788ec7ac3e4dc737c97fc5ba9f02c57e2f84c5351c19c50133acc2a4578bc1ca31ebc13e1e8cc0e48d2fbe1e0e9fb9bca21db79a6cebb750cc4db6ac893fb67a6c83b4d3ee5bb479dde1b3a11441b2546301b1bafcbeb0b46aecad43d585aaff8a01a9550c6ba8c1066ea7305970a323d1d6a2a16d65a0ffbe869ff788ff9fbd8aa89f9677639ed5c823
  | 6, 3 => 0xfffcab18ff343c92fdf10938fb534a36fb48fe7ffad67edcf66afed4f2500e80f24fe464f21735f1f0f135e9f0bb3d21f09884d1f05e867aef50b761ee5bd914ee343dd0ed448ad2ed0bf776eb0c2bfdeaf3f0adeadda77ceaadceb4e822043fe7ad1545e72101e6e708ad03e702f0b4e6804f56e66f4d47e5537acfe4c76770e23bf65ce2065f60e0457f2cdff5a6ef
  | 7, 0 => 0xdda09adcc57e2f84c2a4578bb479dde18cff9f0a6921a5eb66c80b75433ec2911acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x32040800628810000c100000142000001040000070800008d10000080200002104000001081000801020000c2040001840000648800000e102001802000010040800420810000a10200000004c01008000001080000000000819240100234802006490000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2184210800000002080000042008000
  | 5, 0 => 0x70230781872b92069160030075a8094000731404
  | 5, 1 => 0x5cf69201205c0443004682c8ab4f404a6092407
  | 5, 2 => 0x912e48acae71d2022d177a8804a8f08000098187
  | 5, 3 => 0x3b0e03c82701de92451579da785c117824571c00
  | 5, 4 => 0x6dd20b90ae8000d3853205a49901f56c0128bc18
  | 5, 5 => 0x42899040103a00900080bca2001da1004eb0c895
  | 5, 6 => 0x382ec026517a34441c09222403800800134000a0
  | 5, 7 => 0x44af71c0c029685a4242114793c0093812615c7
  | 5, 8 => 0x352b01007600e9
  | 6, 0 => 0x55a421240210872000725c8721c843a22f390e0
  | 6, 1 => 0x39d6701c802b8e72b8eb04c87014883950e3b887
  | 6, 2 => 0x490ef38080380e739ce72662f01d073a480010eb
  | 6, 3 => 0x49ce57108725ee780187212e02100c39d2c39c87
  | 6, 4 => 0x1247245e701c04200042364439d003816461c87
  | 6, 5 => 0x21c84010f539db239ead0480421ce0210e42548d
  | 6, 6 => 0x390e039ce061d49000e0024078bc11b822f390e0
  | 6, 7 => 0x21c08
  | 7, 0 => 0x72108739ce4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_480 : ∀ i, 480 ≤ i → i < 489 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 480 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 489 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split (range_split z5_240 z5_256) (range_split z5_272 z5_288)) (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352))) (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)) (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)))))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 294 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 294 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (3, 11), (3, 19), (6, 4), (12, 4), (7, 5), (21, 5), (7, 15), (7, 23), (8, 40), (9, 11), (9, 13), (9, 41), (10, 11), (12, 13), (14, 15), (17, 16), (18, 16), (24, 16), (17, 19), (17, 49), (18, 19), (21, 20), (22, 20), (28, 20), (21, 23), (21, 29), (21, 53), (22, 23), (24, 56), (25, 27), (25, 29), (25, 57), (26, 27), (28, 29), (30, 31), (34, 32), (35, 33), (35, 43), (35, 51), (38, 36), (44, 36), (39, 37), (39, 47), (39, 55), (42, 40), (44, 40), (42, 43), (44, 45), (46, 47), (50, 48), (50, 51), (54, 52), (60, 52), (54, 55), (58, 56), (60, 56), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 3, 3, 6, 12, 7, 21, 7, 7, 8, 9, 9, 9, 10, 12, 14, 17, 18, 24, 17, 17, 18, 21, 22, 28, 21, 21, 21, 22, 24, 25, 25, 25, 26, 28, 30, 34, 35, 35, 35, 38, 44, 39, 39, 39, 42, 44, 42, 44, 46, 50, 50, 54, 60, 54, 58, 60, 58, 60, 62]
def r2sG : List Nat := [0, 0, 1, 1, 1, 11, 19, 4, 4, 5, 5, 15, 23, 40, 11, 13, 41, 11, 13, 15, 16, 16, 16, 19, 49, 19, 20, 20, 20, 23, 29, 53, 23, 56, 27, 29, 57, 27, 29, 31, 32, 33, 43, 51, 36, 36, 37, 47, 55, 40, 40, 43, 45, 47, 48, 51, 52, 52, 55, 56, 56, 59, 61, 63]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 15
  | 6 => 95
  | 7 => 101
  | 8 => 35
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7287c8c
  | 4, 0 => 0xcc2f8eed
  | 5, 0 => 0xe7f68fc6e7040d4dcc5dd17daedd000eaec1503ca4b7e9359d4e9e63937744399345375c57fc3f574d39a37346c600952fb8d2042001e03f19a6f3ee
  | 6, 0 => 0xa0eb6c4d9e3fc3be9db8a1379dab64c99d07088c9c81fb169c4651189aaf59b390672e7e8f7d3f358d3c4a758c545589893ca7da87cc9ada866e39e28624b8d685c1a73585653e2e7e54c2c8762e68c175f5bbda7325d6826e71bbce6b3356a96b331ff668a3e7675a26eda05925e9c158afb7f34f37da5e4d39a3734cad02654418a12f3b3a508c38c4b17a374316fc36e6240430a05f422e0215962d71676528a576662850cbf72752012b24979b83216eb1d720fc5a0e20765c632009ce721e5704281d63f1c818da50a1166cf55c1324e9aa108144270ffbfffe0fbbb5120f89a8350e98ea110cbf84090bb787c606f0c8e406ef63f5061498c605123b6e
  | 6, 1 => 0xfdfa08a7fd78f0d2f8df4316f6d18dd0dead5b91d932fd7dd57a701ad51b7b5fd440b030d013ac54cda0f288cc5dd17dcc29bcdbcba49ca0ca060e54ca05d7a1c8e9b557c7c04ba4b9a08370b792a617b3d7fc43b1ac8a70b162b54aaea6682eadf4acefa7c9a470a774fa01a6bbc524a4f9bf18a41a642aa1d9e057
  | 7, 0 => 0x93af3a309323bdfe92f6b09392b1663591cac90e900c104f89a6aaae88b42818861b739b85d444687f318cae7f0835e17a762aec7a3e7980781e311078130aa371740d8f6ec662b46b331ff668950cfd67b86005668c788063cb509c5fb986bf5f1d34eb5add230d58d5755351bee0f34e3913c14e2130b14d9deeb74cad02654ae809a448a24256464a487a44753e7a42cf888941c7939f417ae7e73d80133c3b3a508c35e4f449347b363130c08bd62e0215962d494c55293859352752012b25268f5822fac333225f9e291fa9b9161f8c66fe1ec106fc1c92106b151b48d3138eec7e106602d20d4e55230d2a11440c6465da0bd7b45a09193e1a026929af
  | 7, 1 => 0xfbc33c2ffb51fce2f9e83ecaf2b654eef0327157e550134be4b55a7bdead5b91d994259fd884ba12d799fff3d72ad921ce423197c97e144cc92b194cbe620e8cbd4686eeb9c48415b792a617b6187b80b5092253b38787d5ae55d511ad466984ac0704f6aabd1be4a6c7661ca41a642aa17ec2289f2750fc9ed42a8b9ea8900c9d07088c9cebfdea99b00c5c985daf7298032c55
  | 8, 0 => 0xfc2e2d00f46969daedb87e68eb7d2b56e884d77cdb3264edda067d68d7455584d205b6aacad7f953ca65a18ac82a4e78c19b3599bebd2cbbbe620e8cb6498d71aa46866fa5ef21d79cb25e1d99d4553f90761323861a5c81857f37776fb38f0867e36ec26131850560965ffb5bfedc6457c4634827018cbd12a155e4106602d20ff3ab090670b57b0544cdf6
  | 9, 0 => 0xf61649e1b158ad0f8302b3d63e51fe3b3ddfa6723ba45360196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0055ffff0055f0f0f0f0f0f0f0f0aa55aa55aa55aa55f000f000f000f000ccccccccccccccccffffffff00550055fcccfcccfcccfcccaaaaaa00aaaaaa00
  | 0, 1 => 0xf0f0f0f5f0f0f0f5ffffffff000000ffffffaa55ffffaa55f0f0f0fff0f0f0ff555555ff555555ffffffffff00000055ff00ff00ff00ff00ffffffff00000000
  | 0, 2 => 0xff000000ffffffff00ffffff00ff00ffaaff00ffaaaaaaaaaaaaaaaaaaaaaaaa55aaaaaa55555555aa555555aaf0f5f0f5f0f5f0f5ffff0000ffff0000
  | 0, 3 => 0x550055005500555555555555555555ffffff55ffffff555555550055555500ffaaffaaffaaffaaaa00aa00aa00aa0000ff00ff00ff00fff0f0f0faf0f0f0fa
  | 0, 4 => 0xffffffff000000aaf0faf0faf0faf0faffff5555ffff5555f0fff0fff0fff0ffffffffaaffffffaa00ff005500ff0055aaaaaaffaaaaaaff000000aa000000aa
  | 0, 5 => 0xff55ff55ff55ff55ff005500ff0055005500550055005500ffff5500ffff550000000055000000550000aaff0000aaff0f050f050f050f05ffaa5500ffaa5500
  | 0, 6 => 0xffffaa00ffffaa00000055ff000055ff00aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x840c04
  | 5, 0, 0 => 0x82460d35209183494e2460c053891832d484110c5520944301424060c552093c301422460c05389303014824c0c0520d183154824c0cb528918301481c60c55
  | 6, 0, 0 => 0x902510d463962460de6207183799620918301f609018369f62091832d760902460de621624f0d460962460d4621d2460dc62076c60da62060d42d963962460c06209603517638930351762165460d46
  | 6, 0, 1 => 0x20718351960902460d463891830176223183019621518351760081832d9520918301762060de6626209303857620930350062162460dc621044369f62102510de62162510d4621018315f62091838606
  | 6, 0, 2 => 0x2152460d462259035196209303520621b2460cb63962460e169d62460d4621098379962161832d962162460e162091832dc6225903799620918371762060d46626389183797600824c0c052102510d46
  | 6, 0, 3 => 0x2091837a2621624c0de62106c60c562282460de6209183857609018379962962460d462072510d460906c60da620718369f62232460cb62072460de60872460d4621624c0c0621d183799620918301c6
  | 6, 0, 4 => 0x20918384062282460d46090183519620930301762072460d46216183719621d18351962091837aa62100d4a59621044379963891838576389183500621018350569c918351760082460cb52106d10da6
  | 6, 0, 5 => 0x2060c0799638918352062252640d4621624c0e162162460cb6210443519620918302b62162580d4639624c0d4620930379762252640de600e2460c0520918352260084060c552060c02d96
  | 7, 0, 0 => 0x8749183518894918379972252460deb5c84060de65f720918351e5dc841b2510d4721018351a7dc022c2460de62106c60da7dc841b2460de70906c918351c02102660d462072460d47dc840990351e72091835005dc858918351c7
  | 7, 0, 1 => 0x2101835197dc03962460d462162460e151c0209183797622518351e65c86c918351770084060da7d8020918300b60024091835188589303517721d58918379c02102640de60082460c05d88589183520700818350065802162460dc6
  | 7, 0, 2 => 0x82460c079886c91835007008589183858858918301770089460de658842f183799721618350065c87562460d4720918351781c8949b860de72232460d45dc858918352b72252460d465c000818301952252460d4b5c02102510d46
  | 7, 0, 3 => 0x86c9183018840918379f70089460d4658858918351f7210bc60d465c240918351f72076c918351c0216183019622526e18351c88c918350070082460d42d88589183797700e2460d45d885860d479972091838545dc858918300b7
  | 7, 0, 4 => 0x2235860d465c85af2460de72256c918379c858918301e70088c918301802322460de60002091832d4840944351f70085860de658842f18351f70082460d4c58020918385762106c60de65c0210983519621090351e65c84260d46707
  | 7, 0, 5 => 0x22358918301c859b2460de70085891832d885af2460d472256c918351c858918385772162460de71c859b2460c0700858930351884060de67072102460d47dc021090379962162460d42dc02072460d4600842f183b58e5891835177
  | 7, 0, 6 => 0x88d62460de700824c0d45d8021d2460de60082460d48188b0918351e7
  | 8, 0, 0 => 0x841b18351a72106c918351f800840918379970084091837ad7000209183517600840918353072102460d479982102460d47ad80002102640d4600840918369e70088d62460d470002162460de600841b2460de700859b2460d470002252460d4600842f2460d47
  | 8, 0, 1 => 0x2106c918351e800021090351960002252460de600842f2460de700858918350070002322460d460002101837996000216183519600841b18351970000082460c050002106c60da600840918351f700894918351e700858918351770084060d479970002091835006
  | 8, 0, 2 => 0x2162460c060084060d4670700858918351e7
  | 9, 0, 0 => 0x21018351962102460d465c840918351a700840918379802162460d462106c918351c840918351e7
  | 10, 0, 0 => 0x2102460d46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc011fffff00491d735f0c1fc0c1f8005c0111d0a21c089d23420c0100c0100adebdfa10a2a1ae5ffffff010a200081ffffffe11a2e1be50000001ce591c418
  | 0, 1 => 0xd735f1c1fc0c1f81ffffff0000001ae5ffc011fffff1c499d735ffc1fc0c1fe5ffffffe31a6e3be7ffffff0000000081fa3e20fe104fe10affffff0000000000
  | 0, 2 => 0x1df0000001ae5fffe20ffffffe51afa3feefe104ffb6e0001ce1ce591de7c0000111ce591c499ffffeee31a6e3b66d7f5f1c1fe2c1f81ffc000fffff00410
  | 0, 3 => 0x5c011010a200081fffe31e31a6e2183fffe31ffffffe59bfffe20e31a6e2102fa3feefef5dfff7e0000001c0001c00805c1df01efb01ef5d735fec1fc0c1fe4
  | 0, 4 => 0xffffff0000001a64d735fec1fd9c1ff4fffe31fffffe2593d7f5ffc1ffbc1ff5ffffeeffffffff7e05c01101efb004910001df1ce591defd0001ce0000001a64
  | 0, 5 => 0xfffe31ff1a6fe18bfa3e20fe104e2102fa3e20e2104e2102fffe20fffffe251200001100000000810001df000001daed28ca013e0263e00bfa3e20fef5de2512
  | 0, 6 => 0xffc000fffff1c418003fff00000e3be70001ce00e5901e74
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc139fffff011c3c731f0c9fc0c9f80e378b5fc5c7fc9a3c03080c8400c8800a4a98ca5228a5860ffffff129d712183e4b98ced628ed860e4b98cfde38fd860
  | 0, 1 => 0xc731f1c9fc0c9f83ffffff128101279ffff9bdffffffd9e3c731f3c9fc0c9f9f1b4673021c70279fffffff1281012183f83e84fe400fe820ffffff1281012000
  | 0, 2 => 0x73000000079fffff8cfffffff860f83ec6fe400fee3ce4b9cefde38fde7ce4b9bdfde38fd9e31b4642021c70261cc771f1c9fc7c9f83ffc108fffff01040
  | 0, 3 => 0x34031001c7001831b4631021c702183ffffbdfffffff9e31b4600021c702000fcbfceffe38ffe7ce03884fc400fc82007c17b01bff017dfc731f2c9fc0c9f9c
  | 0, 4 => 0xffffff128101261cc7b1fac9ff8c9fdcffc739fffff031c3c7f1fbc9fffc9fdfffffcefffffffe7c07c13901bff011c3e4b9fffde38fdfff000042000000061c
  | 0, 5 => 0xfb7eb5fe5c7fe9a3f80600fe400020001806000200002000ffc708fffff0304000003100000001830038f700000fcfbf384e053600736023fc8708ffe3803040
  | 0, 6 => 0xfff98cffffffd860000673000000279f04814a01a380165c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 51 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 51 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 51 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 51 then wireAt i else 0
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
  | 5 => 66
  | 6 => 611
  | 7 => 1001
  | 8 => 389
  | 9 => 41
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf3ca0504f32d8e05f2745928f1d3ea6be7e441d7e6b05253d9bf9e8bd1bc19f7cb4afda6caea20b2ca170e22c19b3599c08a8c3cc00c6e7ebf10cfc7bdd2d8b1b5c7f058b5a82bdcb522d5c6b44653e3b34359e1af18c052a41a642a9b4a97189af329b498471ee997869751923f5fba88cdca9584228f6a7e59e5837229abc969fbf267664f3b045d4a26685bbd010e5b11e47958e3cc9558d70a8657701bca502713245003c61e4f574ced4e2130b14c028eb249c3387d4873ffc645412a3a3ec5028e3d91130a3aa7193237080953364ed4763432c898332ce0a530a05f42289cdaae27c058cb230eecdd1a1757be195e22e1131b31b0124f6a360ec49c00
  | 5, 1 => 0xf6e165a9f489fb58
  | 6, 0 => 0x18b71c4c18a83b8e1831b0b41779271717552ed117379a8d166c707b15ca3f90156753ba155c635b14292831132d9aa012a155e4128af9ab11d53a7e11719df210c17ab2107f3a770efe139c0ec49c000e83d0930d619b900d369e9c0d2a11440c5a1cb90c2a23330c1eabf30b5722b70b000d2f0aeabc6f0a56ccb709d188d2096393df095563440952c7e209480392092a3de808c86ed507b14062072c892806fc26040670b57b06131d1c060d890b05ddbe5a057d1819054c2c58050fe37f04a9ced603f1548403d201c103b403320361a179030db38902d7814f028bb6430276915b0262fe690192eb070191e3220114e53100a5827f00670043004c8bf3
  | 6, 1 => 0x2da14ef72d25e9102ccac28b2c66e1d22be3d30d2b6a39592b49dca02b2e8b2429cbf41a298d03a4298abd74298090de29385191291c3a2a289cdaae27fc84fe27c058cb26d4f9c126d4960f268bb69525d3a1022545c84a253e559525285db425268f58252463a123cd200823c79e9e23a9c780236c3327235ec67c232b069022e3d12722cd459d22633bb0223cdded222ed055222ad6f822206d1621ca4b9b21992ecf21897f1020c2b35620b7fb5220acfd2d208a8efc207cd86920420538203535481f2dbf021e3282e01dd52f081d9fb20c1cfc62f21cbb33581bd0b33f1bc6caa31ba6e6d01b7ebbea1a20665719dc2b12198611761961c46319534a17
  | 6, 2 => 0x45131aeb4433cac443f1bb52425b327041c8fd7241926139417ae7e741720480414df1774114d44340b0edf2408fbe4c406fdb2f405e71b5405999614057b9293ec5028e3d91130a3d80133c3d17ffc33ccefd153c46c9e63c151c9b3beb055b3bbd8b053a9af2043a94eb9a3a17498a39d1ef6039532e703921301338a1f939389dffdc37b1a6f037559bcc36e295d2367db76c35e2b9c53567580934e71b0e345aaac033b7e6fa334d6134333f132532c1e60632b9d019327eb8fa32603d58323ae8d9320c613131be316231accdfb3114ae3330c08bd62fe298e42fd5cce62fa2226a2f670b4b2f3f92682f16dd022ea683b32e6310852e59d8942e4c0417
  | 6, 3 => 0x674409ec65c1953365a0c84e649276a0648a1e49644fcfc46428b2b063e049c7635acf09632fd215631fc22f62f4c32c62e896c962d4cf1462535032620a0d145f5fdab55df820a75dbd09885d608cc45d4fb4c65cfc81f05bfedc645be51ac45b9d936d5b141d745af05dc15ae397855990c86d5858e1935827eaa1581de9ed57f1255257c11a5b56553f6356040f6454d1d21e5476a21f53f33c2053d4deda538b28a752f8e232523d447b51b39a0750c319e45065f037500815bd4e21bdb34e008ad04c7450aa4bf64be049579367490b832348a24256486edf1047ab0a8547a1c50b47a0a55d473981df47051b314655c1c845fd10c745f9b6424567ba48
  | 6, 4 => 0x8825b57d87dbf4ef87d7f7fa87236b52871b6d578572697d81e51e2281636cd280a666637fd473667fc580a97f79c4577f3c50067f318cae7f156da37edc84bf7e7a12177e6ab54e7d8e336b7c2500b77bbb9bd77b5ed7ce7b22b5b37ab1eb307a762aec7957f9f57946696978c7f78478240a7177926248776b596c7738cb7276f1df76765c498f7526f27b750b876c74f0ed39741c479673ad2f9e736a3f7e735e476d72e0159972741c877247b6587212956571aebc0f717d69f370ce6c31709eaa21701999d0700e75dd6fb38f086f71fede6ea2e5ab6da63d766ca8f4596beb32206b4ac95b6b44fb0269fbf26769904ec9684aa46f67b8600567851a74
  | 6, 5 => 0xa2b9ba52a2a254c7a1d70153a1a143eba145e7749ff048e79ee9d6a39ed883209e5b35969dccd3d09d6498df9d32b5589cb25e1d9c8a466c9c5e6d229bdab6f29b6078a69af420db9a6688a699b00c5c999dbf5798ac4d6c98471ee99843ca17978b94b2968919e9965bc8979657a52e95fc9b4694d893f894c8abc29492dd2e93e2910b93840a0d935eedaa9357cffb930c846492f6b09392d54acb92bae208922ec4bb9202dc7e91fc390191ac87c89195de979133c34b908e1f13901e91448fd0c72e8f5fa2898f346e288e881c8d8e17de3a8d60f3528d27ff718ce1c6188c9960f58c46916e8c2d03ce8b39997d8a67d32989f229db88f3d6cd88bb197f
  | 6, 6 => 0xbd4686eebb975e1fba8810aeba7ef6b8b9e8e9eab9e6119bb9c66d1bb8eca637b8cb6887b897e32bb84a2a37b7133135b60769bbb571e646b543025ab50768c0b435466ab35a9127b34c7a2cb32246f0b2848c1ab2751bb7b255e6e3b1ae58ccb1a80a37b104db7cafc5e737af83e4a0af1f7650ae42fa21adf7f64fadf287a6adbacfb9acde4dd6ac4e72dcac251fbdabdb53d4abd477afabbf60d6aafed93eaaf7f5ccaabd1be4aaa8d0e0aaa5d4b7aa7a2c2ba9f04fc8a9a905dca95d8494a9412e70a92e0aeca9032beca8cc83f9a8aa7373a82a4b12a7d4afa8a7b0ba45a6014936a5e48862a5da4240a524353ba48ee9cea448051da38993a7a2c29491
  | 6, 7 => 0xd12f78e9d11892ced0fb3992d0dbc648d0c42b50d092831cd077b66ad011d034cff5ed26cec12afdce9e9814ce6a62a9cd9722a4cd865a19cd1f1f5dcd1a7bb9cceb12efcc9991c1cc4836f7cb9bbdc6cb78c7becb6b2a3acaea20b2ca83a4f0ca65a18aca157b0fca0e315fc97e144cc8f7b4fec8acb3fac82fb12dc81b331bc80bc8dec778c476c7780460c5fd5e6bc5f70d84c5d77fc6c5784c94c4e06cfac3e2f799c3d6c514c387b24cc2af0815c20289c0c1fc9f8fc19b3599c1859b13c1338b1fc12607ddc115f409c10a6516c0c8b00bbfd12dbcbfc9cd07bfa607efbf3fcb31bf2d93d0bebd2cbbbe9d3e38be5099bcbe442c7abe13aae3bd8cc937
  | 6, 8 => 0xee915e4fee6e1ca2ee14f989ed6b46b5ed338f68ece0d73dec62164dec3ad689ebe604acebe2c270eb479d66eb081d95eac08ecdeab7ba79ea7e1bbfe9dbc484e98eea4ae8cbcf15e884d77ce797df91e769929de757a0c9e6e30fade52062c2e51701ade5161fbde4dedcabe37515e6e327fc9ae1ebc0b6e17968ede168c071e0b036d4e05ad9f2df1fdcdededdbc76de62629fddebed5addbeb381dcf66c7cdce83808dcc566d3dc25864bdc1e4565db6b9cf6db3264edd98e9741d82ab1a0d7565552d6f81dd1d6f6c21cd66dae59d5dd57ccd5283d6ed2da1650d2cec7d8d2a3a735d278a9afd265ad03d26297dbd205b6aad1c72552d1934c55d18cd86c
  | 6, 9 => 0xffcbf376fe597206fe1c1f8dfda0e869fcc34916fc2e2d00fb964055fb51fce2fb3356d3f9e83ecaf9dce8a2f9a8b337f8eb9f0cf8c4aaa7f876a225f7b91b0ef5f68413f51a0230f4d1b699f480ec5df3e3a3d3f35e5feef35983a9f340a943f323884ef2b654eef28379e5f1df3c0ff1d3ea6bf1984a91f159ac1ff0d41a31efb5967aef9a6027eed91497
  | 7, 0 => 0xed51c0e0ecd8bd50eb3ce750e1170b10dd0f89d0d0b05da0cd559e60c98ae110c76b2fc0c4a18d00c1de1fe0c1b94cd0c122fbe0bc595ac0bb9a7120bb355150b7d313d0a9cd3050a69afb90a5e2d6c0a13133b0a01adfb096393df0956ef760953c412092a3de808ed49b808c58736082b9e3d075c95f30749dc2006e0c14b06ce10a30670b57b0612866c05d92bc0056af0ba0567fa510544cdf6050cdc2204ef3f9104de96e804cdd4b004ba5af10492bd91047e8d15047b87d104623bb2042065c8040313b203d235f9035fde300335143e028e0d2602828f6e027dd2a40249bd200229321f0202217501b6da56015c9944012d7bd200d639f000253bfe
  | 7, 1 => 0x201f91b41fe31a881fd610481fbf3ceb1f6cf3b41f23b0881f13bc761e95b6a01e56cbc31dd64f881dd645d51da5f1851d64beba1ca711891c9385c61c7cb0cf1c6519fb1c34b9c01c166f5f1c0dc0af1b8f4bc21b3926621b2e477c1b1cf3f91af7262a19dee4d419ce14f019a909b8196926bf19689e571914d25c18ff269618ceb74518b4284218a9974318973bc018917f94181f27cb17a447ba173b2ce51699027b1688a78215e3d4b915a0920d15554fd0154ef37814f0be4514ac383414883af01468ad3213b4922612839db91255565b125288081205328f1182c6e91149f22210ac283a109959ad10044b540fd406940f747f2a0f54bbda0eda7d8e
  | 7, 2 => 0x2f7e3d872f66b7c92f2fa5122f0037b12ec8fcf32ebebfd22ea2512b2e43c3c12e12e0fb2dec7b102dc4fcff2d48cd4d2d4072032c6bcc602c4fe0ed2c456d6f2c148a7e2c13baf12be9b75c2a876afa2a77a1e52a71985b2a36f87f29ecb9ad29676491291ea953290c466228ebeb2e28508030284a95c827fe120a27d27a5a27c003a92773e4862732949c2730f4cd27018cbd26d4f3d326be9d04264570c026144d3625f197ff25ea529125a95f1225a1f56d25836aef25613c1524fedbc524eee44c23d4e823236bcd4e22fde98822bd0919227475ac222943e521f0ebfc21701c682134d4a120f3c54720dcd89d20c4fae520b14afe205852be2029d5db
  | 7, 3 => 0x3d138b0c3cafee803ca51e343c7eb0e93c32c66b3bea78c83bb2c4ae3ba453603b7204a93b1fa0fa3b1437703b1257223b119ce33acc03f53aca73853a8e31643a581bbc3a53efb23971126c395184ae3948e7e53947e50c393c29eb38aaebca389c6cc9382ce5f4375cfc813735bf5a36f9e5dd36f1a5a336f03f6536d40a5d36cc818736c3679136817d76363e5dbd362a827436290cfd35ddd68935db1d2535951d4535823129350fd960347ef3a3337f65cc32d4864e32c2068732b9d01932b6afdd324bda94324b5796322dd4a831ceea5331be316231b92a0631b0b551316156cb314bd99931177c4e304e340d2fdd25e22fd90f922fbbd2e12fb2927d
  | 7, 4 => 0x4e0b962b4dd149454d2037214d089c294cfc97b04ce57f6f4cacc4fc4c8b36134c56410d4bfbeabe4bf11e074bef9b8c4b7cf24e4b5b13894b12ef354aae98814a9742bb4a4cd7ba49f28eb049e7b341496d74f548de029a47f983e6474c113d473a6d9246c815c946a52725461dac1d4613b52445dc9cc345412a3a44f124d344e281d044b0b53e446609b64455cb30443d7724440c880443f68b4643bd354f43a00a7f433fa33f43304918432b8d2642e4851042bf27044222f01b41ef8d5a417c5d4241588a44414df17740c01d59409f91b94099c03b3e51fe3b3e19f81b3dfda9d83ddfa6723dccbcab3dc1ee473d5a64e23d481cb73d43831d3d21d168
  | 7, 5 => 0x5c5656585c4b40a05c48820f5c45d3fd5c2749f15c1029815bfedc645bf2c8fc5bc7cc085b11e4795aeb4a255a9cf1fb5a757c235a69b42a5a03245a59ce8f2059a6b3dd5967cb1f5928ae07590cacf0587751ae5862b63e5842b2e65794d92c57520b7f572807ea5710d06856f25adb56c28bb956a2018256882d2e55f262bd55172d9255136f805454445d542a3bbc53c3f8a453c3388e538b28a7537cb1a653471fa9533d603a533c8eaa5329a81552fe5437528536645270ec6c525043505138b86950f42bd550e7afa050dd7dcc5066ae424f700cec4f5a6fd74f1338b14ee8180e4ed591294eaa1ddc4e8225634e7a72fa4e682ae94e5aaf8b4e4ee792
  | 7, 6 => 0x6d6197ab6d074e006cb0550e6c55ce416c3eaf8f6bc7b2ce6bab9a0f6b6b65bc6acfe7bd6a91cf8869ba488d69904ec968cbe03668b193c3682d4ebb67e36ec267851a74675c9966670c829366fc2b5266d864d66604d82465f15376658297b765103fee641fc32a63e93c5863e049c763dc506a636b36826358a8536324bf9062d4ecdc6293ec5a62125aeb61f0d00c61d10b2661bfce0461a3397a611c2717610a6b9f605adc25602bde885fdec53c5fb4db715f6c6d735f13a1b05f084a655f05686d5e8bb1c25e88f3ec5e3900465e31bf615e1f89135df820a75df5006b5dbd09885dad314a5d9e8de65d89a8245d6c25365d1850095d05a0265c5b5390
  | 7, 7 => 0x7ec979357ebb02347eb5102b7e9f7f6b7e941fd07e66fa527def11c17d521e6b7d4b8dba7d1c992e7c3f8c1e7be0e8de7b5ee8917b103aa87a9eb29b7a9de2df7a822e5f7a47174079fb66c579e7095579abf236795752d278ec302a78ebe05e78e3fc54789de8b67890a13f7888ea1c7849d0247811be4a77ee46d777c666a777ad679676e6e41a76e3013076b692d375f7d78c75dd03517571417174bb12fe74b11bcc741f876773e47c15739d6ef2723af4ec71eff3e871941256715e7309715adeae713806d0711aed5170bc0464703930d6702a5c3b702814ac7019dcc16fef05cc6f9bd6eb6f300be06e9f61156e9604b16e83e6036e23ace86dbeec6e
  | 7, 8 => 0x93501530930c846492a7c3ea92352ad991abc49391753aa99134f8e9912fa40490df18dc90543d3890238ea5902116718f14083e8f088a868f03ca238eef9f218eb32b4a8ead3fb68e3c271d8d9a6b3f8d76345a8d4088668c9fdcc18c89107e8bcbafd08b6a2f168b1eee678af32bff8abc626189c7447a8944bb88892619068925f415886e940c88631ccc8794a6e6877cc3d6873d6cca872f2d48862eae4f861a5c81860c2be68604fe9385a804b88599d41d857f377785721f6a850cdfae832f75e08302b3d682ff6ae982d329ba82c9e5be82578df58200dc4781de8ea08153137280f16ac480dba07880b0a3847fd421a17f34c9357f01891c7ee8c297
  | 7, 9 => 0xa2a9a9faa23ed8b4a22534a8a22151bea21c5613a21811dba18a3923a168d47aa11b53dfa07e6740a03a73baa00c0f779fef6c5a9fe80ba59f5dd7f59f2842009ee43e419e73412e9e6f30de9e4ff7719e04ec509ddd9fa89dccd3d09d26e3c19cfa95c69cb25e1d9c963f129c79a6219c0635639b7781649b722fdb9a8bf7aa9a5a55db9a56f3b59a1c8ce89a1bdc969a199fe199b83634998e521e9940d3cb98c4b6c8984b90c497e744e79723cc6896d8cb6496d72ef99691d3cb96834b909664d73096474a85960e384b95caaf4b95aea5ed95a4dbe0959cbdf7957344d0955beb7b951333b794e879569476218d941fa7229400e2b093c5474f93999faa
  | 7, 10 => 0xb0bd8805b0443e12af78aea8af4ebf52af37dfacaf0656dfaecf8e82aeaa630bae8e3c58ae8ba1cbae44786dae0ef082add89541ad6516d7ad4bf448ad00c023acea1909acb62ed3ac4ef3ffac1804c4ab840341ab10a136aaede0d6aaa7815eaa9e496daa764830aa6a444daa46866fa9b862a5a9818b2da96a59e9a82101fba7df1306a7ba6418a7aeaa32a7a821cda79c234da7319a93a704c7d4a675d689a673d83ea63eab4ba63beaeea6375980a5f87e3ba5ef21d7a5da4240a5d302cca5cf2e4da5cc6a95a5c501b7a57de989a57db4c8a560ab03a4e66ccfa419bb41a3c73aaaa3b90a0fa35de210a3572acaa34fd1cea335d7c9a32d150fa31efd93
  | 7, 11 => 0xc0a3c2d1c0783b9dc06ae177c050f8ddc039cb29bfd31a42bf3fcb31bf04b412beac5dc1be54e56bbe4929dbbe36b069be1ca4c3bde751e3bdd6d212bd926250bd8cffe8bd6d1549bcd42f25bca2e28ebc922056bb96819fbb6e97dfbab386c7ba98dc13ba2a892db9cec865b9776341b95c709cb8f95d6bb87b6d95b7d57de9b77bed4eb73f38ddb72f4b60b6d95c73b6aa4e00b6a66bffb691c51ab6498d71b62d6e66b624c32ab5c7f058b59cf503b595f587b57ac8adb50c6621b4d28f2cb4840d22b3d8769db39a0ca5b324fe99b317cf0db3129c5ab2c9e06ab28ec94bb27bbd58b22e5d43b2295fe2b1ce41b3b1abc8e2b193fd03b158ad0fb146c193
  | 7, 12 => 0xd40396e9d3ebfa71d3d3e2c2d35e21b9d33cbd10d338bdb8d28da698d2824f4dd26feb21d1b228ccd11642f7d0eea763d07fa50ecfe7880ecfd6b852cfa62b1ecf5f1faccea39575ce8e225cce6b659dce6a62a9ce333827cdfbffc3cdf80ae0cd3abb51cd2c15e5cd258cd1ccc52a17ccbede5fccae100fccaa6110cc2a050dcb721043cb265c33cb1e07d8ca6c5fc3c9cf444bc9998624c8e2cba9c8b8c183c82d62a6c789b6fac75924f0c7052d8fc6cc81b1c6327169c5cde024c576e732c4775350c42a97ccc3f04a81c3e51636c3e22da4c3821aa5c37fe0f5c37df2b8c35a0575c2ad7502c26e9b1ec20fbb3dc1ac2b21c19b3599c0db0e85c0a411c7
  | 7, 13 => 0xe7964c7ee78ddb80e7295842e71705cde6d7f775e6d5aeade6195402e58ce943e58c9a4de531cb14e52648e8e4b843a0e47abc63e44a5e60e4247b2ee3b9be23e3af3956e3ade435e3887ac5e3866ba8e2d32023e2785dd5e26d9beee206060ce1e53927e1d015a8e19d28aae16bbef4e0cee255e08152e8e07f22d5e0413963df38302cdf0b317cdef54073dea08b8add2587bbdd22cdcfdd1949f9dced4dafdceca95adc46d9ccdc0b8b92dbf60804dba270bddb3264eddb0d9aa6da5dc6deda067d68d9e8b399d982c8fbd97735a8d93d3743d9137c0cd882e421d7e10ea1d78d8d2dd77ba68ed7293679d5d53946d4ff674ed47f7efed46c5b7ad44ab61b
  | 7, 14 => 0xf57ec026f563e839f5467e2ef50c685df4b349d3f4a4c9faf46969daf436058cf4211c37f3cb50c6f3a8a818f35983a9f2c80788f28ad33cf26f01acf26e249ff1e56bfbf1a7b5dbf1411580f1355e12f0d81ed1f0d78073f0d31038f0c49457f060b86ff05ae7bff0296f4defea5e8cef9f5d88eefa0b00eea09446ee985603ee6b6e04ee343295ee00b611edc1daccedb87e68ed9c5f5ded69b08cece31afaec99ef6dec65f72cec65e546ec41fc6cec160347ebfcdc57ebc3d50ceb781bb7eb5c844eeb1b73d8eb116ad0eabefb5eea6be45ee9f1a612e9eaae4fe9827d08e96de7a6e963f38ee8d13bb8e8a1e7e9e884d77ce8764198e86af221e79d5b38
  | 7, 15 => 0xff9ff7b5ff8906a9ff5111d8ff1510cdfef8a7f1fe7023cafe15120cfdb6fa3dfd201151fd0c453afcead73cfcbd4b15fcac7d7dfc398a20fc2cf7f1fbb606f8fa9d703afa2ae4faf9e1e603f9acdf24f9ac9fd4f98630cef97188b5f93a5051f9091736f8ec6e65f8dbc959f8d57332f8c4aaa7f86c0bf7f8697190f800cd8ff8000cb0f7420b39f736251ef721c153f717caa0f6a97ac8f61649e1f60e6587f58ada42
  | 8, 0 => 0x248349f2244d7067241a19e722f2b39022b3913a22805bc7214b274120bd10b4204508b51dad523a1ce606691c8d2d2f1c7f660e1c1160c61c02e4e51b9b06e31b28af1a19b15e6819728323196926bf194d07b4193f069f18ed5c0818daafeb18097fbf1773f9151703b38d169f5cd9169ad4dc159b56a613b478a212c7ac7e12a036a6128177ed11c9fc591157a4901106cdc70f88aeee0f1c517e0eec34c30ed133ec0e532e160dd0f89d0db6ae630d95e17e0cda57470c9500f20c041eab0a5133e109dedc1809703723092808eb08719fb807f0d02407a3890607852a5a05c078cc0451cc9a0426a54103e5727603c134af0327c5450296fcee020fff7e
  | 8, 1 => 0x50ba5f8b509f8ca34f85907a4f1c75a54f01e97c4d2f3c8a4cae6cf64c8d80f44c1b292b4c034b7349dfd61948e4421348a30f4847e5621746cd9c50465f78f8440fed9243cfd022417604ab411da5b740f62fdf408d44064038e3473fd242ec3f643da43d9cd9ed3cc117773c5cd0913a0bdc6338495668376a4f69375c328c36f7f7a035db239335a8333934bca48e32db8bcc32c96d1e32b9d019327eb8fa327c9e7a320c613131c32ec33150d6fa3116eaad30a94148301ce776300d39e9300c253e2ff1212a2fd10e1f2f1583e82f1086872dbb214e2d6782ad2d2b64b72aa950482a9cb8fe2a53615b2a339e2927d93e0027a4a97824c639ab24c4815c
  | 8, 2 => 0x772f6e9576e1ad9c7673e45e7663a7c676374ac775a337077530df3e7414985b72f58c2c7278be2070821968700149d46cb455396c96dad26c8cdfa26bf5ec266bf2d3266a20792e69904ec9690b0d3968f8c50e68866d45686021f667a3692b679b211f6722ad00664b1a336608c4136521bac364bb1a6864af62fa644d152063e020e463dabd5762740fe862125aeb620d6f8d619f6a45611f665760c081b7604bbc7e6013f4555f6ce3e65e6214035e471a635dfdbd4f5cfc81f05b1760205a910ab55a44828158871ddb58652e3d57520b7f567ab1f455e7a0d65516b86d53fc1e26538ed0be5310cae852b23514526f455b51bbbb7551529dc450c1bb7d
  | 8, 3 => 0xa04f7c219deb9d439c535d309bca85189b582d4f9b4c7f429ada27799a8d182a991cda3d98fd6fd7989ed46797de4ccf97941ecf964fc4fc95f9626495cb9afe956af0e494f8991b94ea215092bd4609923c7675913e368f90dec3a290c0e8458f0950aa8ea1b5b78e96f8e18e3118c78cb80d3c8c5ba5cf8c53b6888c48bc2d8c0b847c8b992cb38b1d15ca895dd9a188c8f8608856a09786bb2776861b4d8585db428985cf5b4385b3ccb185a804b884fccbd184d0ab2d84135e95836cb1a6824f20f681d287038130b34b801c3ae37f2d59fd7ec979357d57e2b57c1b05047b84bff87ac3e1087a98c0657a5ac63379ff8fe978e4f5a2776a85b4773a3b4c
  | 8, 4 => 0xcbbcb7cecb78c448cb694c08cb41d630cacb121cc9ad816cc98e47ffc92fe007c8f91191c77d5d96c6579413c5ca4838c5742e9cc4cca2acc3e57ed0c2d474bfc2621cf6c2157f87c1859b13c09a3c09c026c9e4bf942fc8bf75efa6bf0397ddbd95ab3dbd4e9e51bcc844cbbb67486ebb5f66ffbab4727aba53eca2ba421ab1b806c79fb51da5ecb413c523b158ad0fb14a7c74b0bd8805b0b06ff8afabcd08ae6ff2a8ae08364cada97aa9aa7319c3aa70fe3daa6baa8ba9d2705ea96bd003a92e1f67a906a98fa8fdcabba8fc3611a889de48a64e8b36a5dd0329a5c07eeda58567cea4c9dd97a42a80b8a3dc3944a3c73aaaa32c9765a304b735a1f4e361
  | 8, 5 => 0xf8ec2452f8037aa5f6b22f67f63e7977f4c886ecf4643038f2894adcf2437e1defb5a3deef2e9b0feecba126ee18b783edacebacece124ddec663512ebeba476eb8687baeb781bb7eb6b0ca8eb406b8fea7e1bbfea5d0618ea4304a0e9b88a37e9877a69e8a9e5dbe892c0b4e5685c65e50d18f3e07b3ab3e010dfbadffd34dddf5c7d15ddae2572dc851221dbff73e2dab6ff36da76303ada1ba67fd99ad6ebd982c8fbd916e5cfd8fc9c9fd88a44d6d8286997d7c1c93cd7565552d753c3f4d64ef1c4d58f793dd4034cd6d3ba0645d35f5289d358ca24d2e6725bd175aa0ed11892ced111535ad0bc3a17d0ab1f49ce16f6e3cdef810bcd7d2942cd79adfb
  | 8, 6 => 0xff652815ff123350fe09dc14fbcfa734f9a8b337
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb03b1c5fa4234630a0e187959437159c90600b518ff96af68f8b65ae77cbd18269904ec962a89ff75df820a75dbd09885d017f514e31041e46d9577144efaef6448b58423ef2c9303d084ce7358f846f242a74e01957081117a485a0167ebc1d043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xb20b192604000001643480302c019205201800953000e3044ca800b21a80000000000000143cc021a072005041a5010d4000f30064814806810694032500f02c021a07200001400590d3000022a6001c609d930016305003806482c40a018000000000001a0834a0192807193241620500c00a002c64981f6402058c94020f30064814805195001632500fb24002c40a01b041a5010d4000032a0101c609d900816435000000002440102c6540058c9402ec9000b102804595001632500bb26002c60a0276402058c9403
  | 1 => 0x300648146060050540324c0800a0a8086980000550080a30200300868046000000816324c08006480405181801803240a302003008681c60000068d5200c0c006c928011818000020002205000320b1926060020540324c0c000022a07102000c15010d30000102648046060006416324c08006c82c409810000000002105000320b21a6000025402038c10004a928011810001a500c9302001b24a804606000014c00881000c019201181000d90080a30200034a021a6000026414038c10000d28064981800990080a303
  | 2 => 0x102a01926040006814028c0c008c98001180000000000a105000006a004408006550d008c0000001800710200140058c93020021a0101c6000006915300c00006c82c40981800000000000600302868046000025494008c0c006c92a01181000990500e300000000010020a00650c9008c0c000c02c649810019532402303002320101c600000001630081000a0a806498180141058c9303000000a81c40800000c0008810000000407102000d920002303002326a8046000046416204c08008c82c64981000590500a302
  | 3 => 0x300648046060020416324c0c000c02c649818000000000003001b2010146060030402038c00000000000002000002540e20400328648046040026416434c0000ca99201181000c9254023030012a0101c6000036480008c0800001826010200099058c1304002320b1926060046416304c00006c92801181000d535002300001920101460400068d5200c08000102c64981800c0058c1304001000b102606000000202880c00608040718200000058c9203000324a0046060046416304c10000002c609020011905881303
  | 4 => 0x4a8044040000055028808006082c86980000d535002304000000b1824000035481008c0c0000000000000000005881203003028681c6000026416304c0000409aa011818001935002300000040a01c6080032416204c0c000102c86980000c0058c1300001020101460600604c9008c0c00ca21a011800001935002304001828680460000464d4008c00008a982011800005905881302000000a01c4080050416434c00000c02c86980000953240230300302648146060030515008c000000000000010008005881302
  | 5 => 0x1c2080000081028808000012a01101800003040e20400000000042080000000300410000010240101000000588120200000a021a4000000002038800000002c649010000035002200000006a9004040000115300800000012a0710000000500c9203000006480440600000c9008808000021a011000000030402204000004090040600001150088000000280649010000020402203000006490240600000c1300800000002805101000000500a203000000101440400000d50088080000192051010000035402203
  | 6 => 0x1c200000000000840c000000001081000000010d10000000001822000000000300400000000001080000000008010200000001922040000000028408000018001100000000000a103000008681c40000001413248080000100011018000025002203000006081c400000001403880000001aa01100000005050d200000004081440600000d520080c00001820110000000000c1104000008698240000000810088080000192409010000035402204000004a0044040000080008808000028264901800003240a203
  | 7 => 0x100206000000032440c0000000408810000000081103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0315121413100b120a110b100f0e0d0c060b0a090801070600050403020100
  | 5, 1 => 0x1d04030c021b1c1b0b0c19100a01090d0d1a1917181610170200160410020b04
  | 5, 2 => 0x1014
  | 6, 0 => 0x383736351e3433323124302f2e282d2c2b2a2923282721262524232221201f1e
  | 6, 1 => 0x1a23304b321f4a2c494847463a452a4428434221413837403f3e253d3c3b3a39
  | 6, 2 => 0x303922550d3754533f2b5251332c21414f3750322f493c214c4f4e37284d234c
  | 6, 3 => 0x243030285e375d5c5b473d385a382310212822215958282a10144a3057313856
  | 6, 4 => 0x572e25232b68326740282c38375b66651f6463212e3c594562603d6160495f4c
  | 6, 5 => 0x283d664973382c727170284f4d376d41282328596f456e6d5a6c3f646b6a2169
  | 6, 6 => 0x3c463878585a102245102d3029493877764f75211f41746e513e384c45472a3e
  | 6, 7 => 0x49387f276a281f6428237e762e6d214233797c7d107c3c7b10457a405f403879
  | 6, 8 => 0x387d2377383f84102175783137105f1e3e23833a416f257264823a2881802479
  | 6, 9 => 0x6832787b3238622358763528871028863c434c3758644f7e41283d3f23212a85
  | 6, 10 => 0x3f105a70712436383a2e4e502c3321324c1f8024224d282c883085282c104223
  | 6, 11 => 0x8b1e492c413849382a1a0d28383f2238374488408a0d2125288941231f477651
  | 6, 12 => 0x373f28673d8d55554e712841302c5a3f3c6b684c5f21403228608c5928782362
  | 6, 13 => 0x3c45595f103d242e3f4d8e590d24733270226f321421212a0d106d386914213b
  | 6, 14 => 0x231410906b3f6a5c382e4a37237738641f213f238d75513b4525805a108f4f4a
  | 6, 15 => 0x967945383d3f6649212195947293104128326f92213c283f6b215b1f91584169
  | 6, 16 => 0x24223a2c2d9138102996807f282497281e5923383331217f37667f7b6a3f903e
  | 6, 17 => 0x23412745776b6a4b520505752e38452110383c3740887d6f2c1a40103f101a5f
  | 6, 18 => 0x7b9c589b1f28109a994a593e473b7f2872583f642878102171283123982b3233
  | 6, 19 => 0x9d326f
  | 7, 0 => 0xafa2aea0457110611aadac64a8abaaa9a7a2a8a7a6a599a41aa3a2a171a09f9e
  | 7, 1 => 0xbc45b481bb46a8bab9b5acb8b778aea310b6b0b578b44fb3b21e78b17cb06666
  | 7, 2 => 0xc0a9bf10a3a1a0a078b1bebaabb664a0aeb079a245a92c4571ad66b0bdb9a9b7
  | 7, 3 => 0xb7109eb3a9b0b7b0a6a961c245a31ab2baa110a2a3a5c1a1ab9f1a64a371b0aa
  | 7, 4 => 0x9fac1ac9c8b0c77166c361aac045c6a9c5afafa9b3a0b0a366b7a0afa3c4b0c3
  | 7, 5 => 0xb2a778ca1eb545a61a64a545a2a0a9b09f2ca21eb3b6ada6abb398a2b610b166
  | 7, 6 => 0xbfc5cd9eccb7bbb3b566c0b9a9cb79bba264a2a081a8b0a59ea7a01a78a89ebc
  | 7, 7 => 0x78ca10991aad1eb8aeab87bd78aa2ccf1a9eaeb0a9b19eaaafa0a9c69ea3ce2c
  | 7, 8 => 0xb9bdd0a9aab04f1e2ca678649ba9a5b01a45ba1eb1a3a3a4b0b566a2c0af1ac2
  | 7, 9 => 0xc0d2a1cc1ea9cf10c1a3d1c4641ab5b5b081aea9b7a79ea266c0b7b7a9a0b0b5
  | 7, 10 => 0x9ec81ea2aba245aea92cbfb39fb1b4cba9a2aabc789eb6afd3a6afb99bcab91a
  | 7, 11 => 0xa2872ca964a49ea9b7b7b0a3a32ca12cb7b9b0b81aafcfa0baa2acd4cdb0b2a3
  | 7, 12 => 0xbea91a1eb7cdb3bbafaec466aac0a487781acd87a9c679a27cc5bca2a0ad1a1e
  | 7, 13 => 0x10b1b3b679ab71baa287ae81b5b79ea579bacaa1b07810a3a164aa64d3a0aeb5
  | 7, 14 => 0xa910a3d5a4a21ad29fbdb07cada979af2c78a0b7a0b0b5adbdaf7cb910711ab7
  | 7, 15 => 0xbfae10b0c2bb64a9af87b1ba5ba845a74566b75bd07145ce1a46b02c9ea9ac45
  | 7, 16 => 0x5cd2aea2a9a2adcfa3b6bba1d32c451a9ec279a0c9c79910b7aca9b7b0d1a2a9
  | 7, 17 => 0x9e1ab7abc11ab010b0baa9a3a5ceafb7a5b871b771abba71a9c4b7aaa6cd1ab0
  | 7, 18 => 0x6445b966a7b966c1a978b3ada9b678b5d3afa2a964b71078aeb0c9c7b99baea7
  | 7, 19 => 0x78ae10a34579b51ea2c9a3c79f9f7cc7b7644666b2c01aa9a9baa91aa6a0d3a8
  | 7, 20 => 0x711ad3afa6aab5b1bb1ab7a3bea3aca3ccb9a1c2caa1a91a9eb1a678bb9ebd78
  | 7, 21 => 0xc3abb6b2aed3b9a087782cb0d5b3aeb3a39ec3adccc6b0c1c5a0ceb59ec9c7b6
  | 7, 22 => 0xbf1ab6c078b2a2a2a2bab0a5b098a945b1b7ae719e5b6198a2b9ab98a77ca366
  | 7, 23 => 0xb7ccb5b02caa4566aea5a3a5649ea179b9b51ad3bccba9a91a1e45b1bfd4aab9
  | 7, 24 => 0xb09fb3d4a978b61ab7aab045b5cab1b3c246a3d2bca99ea12cb0d1a9d2ba10b9
  | 7, 25 => 0xa9bfa3b51ec3a479aabbb5aa1ab2b0b0a0a279bdc9bd45c7b71eb145a364c15b
  | 7, 26 => 0xbcb1cfadbe9ea2bd78d5669e66a2ba6410a01ab7aa66ae1aa978a9c5109ea1a2
  | 7, 27 => 0xb0b9b7451a79afb9b7b8abab4f2ccaaa2cadc1c39fa3b6a1afa29ea2b7b171ca
  | 7, 28 => 0xb7c6aec5aeaea9d245a0ceb064a09eb3d1b0aa87a9b7aecba0ab87b09ec4a9cb
  | 7, 29 => 0x66d0a9c09e10a51eb6a9a364aa78c2b55ba366a110b56666c0b0d0ada9be9f1a
  | 7, 30 => 0x10b52ccabfaad4a0b7a2b0c4b6bd4571a9b6b387cad3cab5ada0a6879ea3b9cc
  | 7, 31 => 0xaba2b5afada5a9d4a9
  | 8, 0 => 0xd8dddee2e11ae0dcdfd4bbd6deddd4bfd9dcc8d8d6d4dbdad9d4d8bfd7d6bad6
  | 8, 1 => 0xdbd4dfd9e1dc1ad4dbd8d6bbd4d4d4d9dcdd81ddddd7dbd7e3d9e1e1e381ddd8
  | 8, 2 => 0xd7dfbbe110babbded6e2ddd7babfdce3c8bae0e1e0d4d6e0d9dee2debfdec8df
  | 8, 3 => 0xdde1dededad6d4dee2d6e0d8bfd6d6d4ded6bbd6d6dfdddedebabfd9bfbadd79
  | 8, 4 => 0xd9e2e11ae0e0bfd4dabbbfd8bfd87ce0bbdd79d81ae3991abbdfd4c899bad4bf
  | 8, 5 => 0xe3d9d8dec8ddd7bbe1d4dddebbbfdfbbbfdd81d4dee2d8dad9dde01addded7de
  | 8, 6 => 0xddd7d4e1d9dcd6dbd679d61abbd4de1ac8d881dbddbfdfd81adedf7c1abbbad6
  | 8, 7 => 0xbfd9bad9dcdee2dddbbbe0e099c8dfdeddd7dee1e0e3bbd6dddfd7c8d6e1d6e2
  | 8, 8 => 0xe010ddd6df1abf1adedbe37cd6ddd8e3dddde3dee2e0bfbfd4d6bf791ac8bfda
  | 8, 9 => 0xdbd6e1e11abad4bbd6bbbb7cddd4e3d9dcdfe2d7dbd4ddd7babae1dad6ded8e2
  | 8, 10 => 0xdfba7cd4dfd7d8e31a99ddd7d6d4dcd4e1babbd8dfdee2d679d6d8e0ddddd7da
  | 8, 11 => 0xbbbfd9c8ddddda7981d6ddbbe3debbbfe11ac8bbbfddd4c8d6d6c8d9bfdabfe3
  | 8, 12 => 0xe3d6d9df99
  | 9, 0 => 0x79817c798181997979817c817c7c7c8181797c8199998181817c997979797981
  | 9, 1 => 0x7c818199817c7c997c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 6 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 101 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 101 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 35 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (12374672639490893875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131921__k11_aux

theorem PEqualNP.Outside.V_meta_131921__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12374672639490893875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12374672639490893875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131921__k11_aux.upper, PEqualNP.Outside.V_meta_131921__k11_aux.lower⟩
