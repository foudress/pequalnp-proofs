import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100642__k11_aux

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

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffcc00ff000000ffffcc00ff000000ffffcc00ff000000ffffcc00ff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xfffffffff0f0f0f0c0c0c0c000000000fffffffff0f0f0f0c0c0c0c000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffffccc0ff000000ffffccc0ff000000ffffccc0ff000000ffffccc0ff000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffaa00aa00cc00cc0000000000ffffffffaa00aa00cc00cc0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f0f0f0ffffc0c000000000fffffffff0f0f0f0ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff0f0f0f0ccc0ccc000000000fffffffff0f0f0f0ccc0ccc000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff000000ffffcc00ff000000ffffffffff000000ffffcc00ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffaf0faf0ccc0ccc000000000fffffffffaf0faf0ccc0ccc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff00aa00ffffcc00ff000000ffffffffff00aa00ffffcc00ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff0faf0ffff0000ff000000fffffffffff0faf0ffff0000ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0f0f0ffffccc0ff000000fffffffffff0f0f0ffffccc0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0faf0ffffccc0ff000000fffffffffff0faf0ffffccc0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_58
def pairsG : List (Nat × Nat) := [(8, 24), (10, 26), (10, 42), (16, 24), (16, 48), (18, 26), (18, 50), (32, 48), (34, 42), (34, 50), (40, 42), (40, 56)]
def r1sG : List Nat := [8, 10, 10, 16, 16, 18, 18, 32, 34, 34, 40, 40]
def r2sG : List Nat := [24, 26, 42, 24, 48, 26, 50, 48, 42, 50, 42, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [19834732163096, 37460875286576]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80078c07366
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd4afbd2f766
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

def isoMv_102 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_iso isoMv_102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 34, 38)] (by decide +kernel) (by decide +kernel) low_58

namespace S_107
def pairsG : List (Nat × Nat) := [(9, 73), (10, 42), (11, 43), (11, 75), (32, 96), (33, 97), (34, 42), (34, 98), (35, 43), (35, 99), (40, 42), (40, 104), (41, 43), (41, 105), (64, 96), (65, 73), (65, 97), (66, 98), (67, 75), (67, 99), (72, 73), (72, 104), (74, 75), (74, 106)]
def r1sG : List Nat := [9, 10, 11, 11, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41, 64, 65, 65, 66, 67, 67, 72, 72, 74, 74]
def r2sG : List Nat := [73, 42, 43, 75, 96, 97, 42, 98, 43, 99, 42, 104, 43, 105, 96, 73, 97, 98, 75, 99, 73, 104, 75, 106]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817792260704, 38531280494634, 73715113680969]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000f0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500000055000000550000, 32, 48)] (by decide +kernel) (by decide +kernel) low_102

def isoMv_110 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_122 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (9, 73), (10, 42), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 96), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (64, 68), (64, 96), (65, 69), (65, 73), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (72, 73), (72, 76), (72, 104), (74, 75), (74, 78), (74, 106)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 9, 10, 11, 11, 12, 13, 14, 14, 15, 15, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 74, 74, 74]
def r2sG : List Nat := [68, 69, 38, 70, 39, 71, 73, 42, 43, 75, 76, 77, 46, 78, 47, 79, 96, 97, 38, 42, 98, 39, 43, 99, 38, 100, 39, 101, 42, 104, 43, 105, 46, 108, 47, 109, 68, 96, 69, 73, 97, 70, 98, 71, 75, 99, 73, 76, 104, 75, 78, 106]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73697933549636, 73732293550153, 38548575765542, 81515313193002, 73860806755424, 81424579780932, 38548461995558]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4709d5d
  | 6, 0 => 0xb1606fc2a3f1d657855ac9dc7f2c80566bd49741277dd493
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffffffff000000000000ffff00000000cccc000000000000cccc00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0x33330000333300003333000033330000000000000000ffff0000ffffffff0000aaaa0000ffff0000aaaaffff0000ffff0000cccc0000cccccccc0000cccc0000cccc0000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6431c06b643816a643806643910643817066435106
  | 7, 0, 0 => 0x6438106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00000ffff0000fffff00000000000fc0000fc00ff000ffc00000f0f00fc3f0000000fc0000039cccce2cb72ffff000000000
  | 0, 1 => 0x1c1ffff030c430000fffffffff039cfffffcb72ffff000fcf3bce3e0000fcf3bc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dad00000ae6b9252fffff51948240555fc5194fd08ff048ffc048a5f0f24fc3f9252fffff5194279cccce2cb72ffffaaa93ae6b
  | 0, 1 => 0x1c1faaa030c4300005556c5194b7defffffdbf6fffffffffffffe3e0555fcf3bc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8dc04f85
  | 6, 0 => 0xb00286749bd582708166842f51c7c01e39d473da2c92a79021e1bada1a971b4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x564a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (11, 27), (11, 43), (11, 75), (16, 24), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (32, 48), (32, 96), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (64, 96), (65, 73), (65, 97), (66, 98), (67, 75), (67, 99), (72, 73), (72, 88), (72, 104), (74, 75), (74, 90), (74, 106), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115)]
def r1sG : List Nat := [8, 9, 9, 10, 10, 11, 11, 11, 16, 16, 17, 17, 18, 18, 19, 19, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 64, 65, 65, 66, 67, 67, 72, 72, 72, 74, 74, 74, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [24, 25, 73, 26, 42, 27, 43, 75, 24, 48, 25, 49, 26, 50, 27, 51, 48, 96, 49, 97, 42, 50, 98, 43, 51, 99, 42, 56, 104, 43, 57, 105, 96, 73, 97, 98, 75, 99, 73, 88, 104, 75, 90, 106, 88, 112, 89, 113, 90, 114, 91, 115]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [20938555535384, 38839578602080, 38840637069360, 12451700170825, 81514373655136, 90478371090712, 89237125999128, 38531547273258]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x739f5dad61c9809d569c0c2d41e4e9c0249a578420203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000fc0c0c0c000000000c0c0c0c00000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0ac000c000c000c000c000c000c000c0000000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xb543806543a2064382906548270654362065432106
  | 7, 0, 0 => 0x5438206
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
  | 0, 0 => 0xff03f03ffff000000003f0000000000ffff0000ff0000000ff0000fc0fc0000ffcc036e38ccce60f1c7fc0f0f07fffff00000000
  | 0, 1 => 0xcc036ffffcce600e00000000f8fffff0000fffff0e3803f0f0f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa02d036faa00a082827f0a050aa92dffffaa50ff4804925ff2b55fd2fc9055ffcc276e38ccce60f1c7d80f0f07fffff924a0084
  | 0, 1 => 0xeeb7fffffeef650e10249050f8556d2000055aff0e3827f0f0f8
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
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa1c63d9a
  | 6, 0 => 0xdf0605d7d717d1f4cd1a0691c2852d109f9a64967dacd9be6b86be3f60d528e8595bf14b04401c8f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x85668
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (8, 24), (9, 25), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (16, 24), (16, 48), (17, 25), (17, 49), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (64, 68), (64, 96), (65, 69), (65, 73), (65, 97), (72, 73), (72, 76), (72, 88), (72, 104), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [4, 5, 8, 9, 9, 12, 12, 13, 13, 16, 16, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 65, 72, 72, 72, 72, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [68, 69, 24, 25, 73, 28, 76, 29, 77, 24, 48, 25, 49, 28, 52, 84, 29, 53, 85, 48, 96, 49, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 68, 96, 69, 73, 97, 73, 76, 88, 104, 84, 88, 112, 85, 89, 113]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [89254072168544, 89254072162377, 23284231968816]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fffe00003f0000007fe0003c1fe00007f000078787e1e3e0399999c666bfff800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9225fffe95003f402aaaffeac4bd1fe004aff0922f8787e1e3e0799999c666bfffd55548153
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 38), (6, 70), (8, 24), (10, 26), (10, 42), (12, 28), (12, 76), (14, 30), (14, 46), (14, 78), (16, 24), (16, 48), (18, 26), (18, 50), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 48), (32, 96), (34, 38), (34, 42), (34, 50), (34, 98), (36, 38), (36, 52), (36, 100), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 68), (64, 96), (66, 70), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 34, 34, 34, 34, 36, 36, 36, 40, 40, 40, 44, 44, 44, 64, 64, 66, 66, 72, 72, 72, 74, 74, 74, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [68, 38, 70, 24, 26, 42, 28, 76, 30, 46, 78, 24, 48, 26, 50, 28, 52, 84, 30, 54, 86, 48, 96, 38, 42, 50, 98, 38, 52, 100, 42, 56, 104, 46, 60, 108, 68, 96, 70, 98, 76, 88, 104, 78, 90, 106, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [24249958543384, 79354392618564, 48473238280240, 81553212584032, 37444769170470, 22179784829464, 81553076667488, 37701595174954, 48474215159856, 37573619882022]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 31
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x704ea9df
  | 6, 0 => 0xf09a1cf2d37497c9c7524398affe837ba4a4584aa17fd5a89f2c69aa8870eb767bbcf7f877c76deb74da41bc64803cb06085fd585eb6f9ee567c2955535ce4495204903b365b98902f2285752cc3c1982c0bc92f2a39445f29bc494728dd5a3c27436743233de51b1d37a65c1b5ec6e9199158640794ed700466d66f
  | 7, 0 => 0xd37497c9caad8994c9dcc0d1a17fd5a89629d1cc8ed5037677c76deb7435522363fab46e60b05f564900c2cb45cf79b53b20f4e134e3af232ebb9d35183a16db14e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x222222222222222222222222222222231111111000000001111111100000000000000002aaaaaaa800000002aaaaaaad5555555000000005555444400000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00ab11111111111111111111111111111112aaa8888aaaa8888aaaa8888aaaa8888d55555555555555544444444444444440000aaaa0000aaaa0000aaaa0000aaaa000044440000444400004444000044440000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000
  | 0, 2 => 0xaaaa8888aaaa0000aaaa8888aaaa0001555555540000000111111110000000008888888aaaaaaaa88888888aaaaaaaa850505050505050505050505050505058880888088808880888088808880888111111111555555551111111155555556222222220202020222222222020202044444444444400004444444444440000
  | 0, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555555555555555555400000002aa22aa22aa22aa22aa22aa22aa22aa2555555555555555555550000555500002222222200000000222222220000000155555555555555555555111155551112aaaaaaaa22222222aaaaaaaa222222255554444555544445555444455554444
  | 0, 4 => 0x2aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x80c2055018008138b14060030811c501802480c138f600308e50501802030814c06003081485018020308144060080c2050018020304c3c0600920204e2d8020d0c2040600808130b018020308128060092030811d800c20461406
  | 6, 0, 1 => 0x870308118070080c2047018020308148060080ce50f01802030816c060080c2046018021a0c204060080c21d401802020462c06003081385018064308118060180c204501802170c204060080c205601802030865006
  | 7, 0, 0 => 0x80c2394018020308118068480c204e01c8603081380700308138501880e0081380721c0c204e01c80c204e1c0700920308139887c308138076480c204e01de203081380720308138601c80dd08138070080c204e01802180c20406
  | 7, 0, 1 => 0x80c204701880c204e1407
  | 8, 0, 0 => 0x2030813806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c73ff86398c90000007800000ffff0001fffff0000007800000fc000001ff80003f0fc00007f80000e381f87c7ffff000000000
  | 0, 1 => 0xfc0f03ffff807e38c0079c6736fc73ff87ff8c9ffff0079c673603fffffe007ff0073ff86000c90000fffffffff0000fffe00000
  | 0, 2 => 0xfc000079ff8000000007800000ffffff87fffffffff1c7e0783803800001c0736ffff0079fffff00000079c0706e0000079c6000
  | 0, 3 => 0xfc00e381fffc7fffffffe00000e3fcfc79c67feffff0001ff8000000ff8600000ffff0079fff36e38cffffc6736ff8c0079fff36
  | 0, 4 => 0xfffff87c703f0ff81f87ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1c73db06398c9820824f8842226db500016addd924afffe95222fd204923ff9584bf0fc104aff82495e389f87c7ffff924520485
  | 0, 1 => 0xb40f03efb5007e38c24f9c6736fd73db27ff9d9ffffb6fde67b702dfb6dc006a7005392040008100006dbadfb7a924afffe95222
  | 0, 2 => 0xff286dfbffb7a924ab6fc842227df7db077bddddb6a1c760783863842499c2736efbd24f9eefffa28c24f9c4726e30824f9c6332
  | 0, 3 => 0xfdb5ebabfffdfffffffffb56a7ebfcfcf9ceffeffffdb67ffddd1042db0611000ffffffffffffff3ceffffd7736ffac6dfbfff7e
  | 0, 4 => 0xb6dffffffd7e76ff5ff99fafff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 19
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe7bafe93d53f521ec9dcc0d18329b9df7541fa406806fd8b67b02c5963a15aab59c88df7556cd20e4900c2cb47d0e34d20b6c2f51f376cbd17bcb80914e06d24047586ce01993be90114de3f
  | 7, 0 => 0x9eb586be91edaff88a8e20287d9312506b3ea211407e18382faee1db2cdfff612788069917d70c30112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x9130b8c40c829c
  | 7, 0 => 0xd921c068
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (9, 73), (10, 26), (10, 42), (11, 27), (11, 43), (11, 75), (12, 28), (12, 76), (13, 29), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 48), (32, 96), (33, 49), (33, 97), (34, 38), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 68), (64, 96), (65, 69), (65, 73), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 34, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 72, 72, 72, 72, 74, 74, 74, 74, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [68, 69, 38, 70, 39, 71, 24, 25, 73, 26, 42, 27, 43, 75, 28, 76, 29, 77, 30, 46, 78, 31, 47, 79, 24, 48, 25, 49, 26, 50, 27, 51, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 48, 96, 49, 97, 38, 42, 50, 98, 39, 43, 51, 99, 38, 52, 100, 39, 53, 101, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 68, 96, 69, 73, 97, 70, 98, 71, 75, 99, 73, 76, 88, 104, 75, 78, 90, 106, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [91358839070788, 25353781915672, 23283271866928, 38548575765542, 91324279953481, 38840637069360, 38583088197670, 89254309013060, 81557390435936, 81515581628458, 22179801672472, 91324479594569, 91453128978528, 37444921930022, 38548728590886, 91324479320132, 38581945636912, 38676570839082, 81514438476896, 90478371090712, 38547720509482, 81557524328490, 81424579780932, 81428675303499, 48473255123248, 81720733079625, 91453986445360, 23146168725528, 37735836817712, 49577061914672, 81557388412000, 73860943982688, 91324483184196]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 152
  | 7 => 807
  | 8 => 483
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x60c1496d
  | 5, 0 => 0xff17bbe8f61870b7e7bc3c3edf568017d9d5a04ecc35a7ff9641613f91e6826a8ee558c8834653c174032cf16e34f3d14b2b68f938264e670fa293c5
  | 6, 0 => 0x5a9b8e455a93c826599d2bb0540ea5b55329e58d51cc410e4e9cc2e74e585f184dbe428a4ac993354a04ab5d476f422f463ce86045dfce38438f24ff40d877b240c7ccc23e6922c53dbac5273d552bb13cf948513c631f1a35b6741a357e178c3365d8ca331a16a132ad709f32279e1930812b5f307941672fc12ba82ecf15342cced46e2a3aba8428bbb523272e7a4124c6d4af247a994e240076eb22906df31fc67da81d163e291930adba17f6bf5a17c7785a169ac0d713476bbd1083c4f60f2594a30ee0d8770d87aafc0bb502350a4146920a10ee9f0a0a612c09f5661108f7037c044f42d7041fcc3e03eb20ac0229d7b001c2c97001ad378e015b92cf
  | 6, 1 => 0xd9d68d29d97efaaad896a68dd67cc0e2d4ae5fa4cec634a3ce588f90cc992fd2c8ba0071c8237359c53d13adc53ab1d7c4f229a4c46a7b36c405e489c1229f1bc094f760c0372637bfd14a7cbeeb09f8bbad4828ba1f1618b96108cfb8d209f4b7b0db5ab6a4e13ab5768b85b1c02771af8a6babaf7516bda57934919f90e3b59b3618229b1398bb970663f694137eab92b15410921c562f90a1d3cf8ef85bed86d5fe5b83c24afc7fd678f87fac04867c1d80d57c140f7a77a57d8f772a0d0b737c55e0734e8972724630207233f5d56e7e27716dbc665d6b13c86d6978ede4670228116631ae7d6278b65a61538c8e5efe8c3c5d9535075bde2c915aab58bb
  | 6, 2 => 0xfff36d32fe631869fb15463bfa0cb351f7c715d1f61c2864f5f1b3f2f5ef671bf539a604f475c7f7f3cdbffcf0969896efba5103ed149cf3eca4063ae36ba4f1e3577c44e234567ae0c16831df9e8421df4548b4dd75c07edc775de9da35b905
  | 7, 0 => 0x12c0fb8f122a507611925abc115dfe31111164b510f0ded710c61fff109bab8d107ee145106f59aa1066cc86101a060a0fd288970fc78a690fb2c18e0f6004aa0f5e0e0a0ef334d10e6a96770e150fb00e08b8d60da73adf0d783e9d0d634f9d0d5e2c030d5877940cea597a0c902a490befe3130bd989630bcbc8620b918e6c0b37ca880b30fd1d0ac3c2f00ac27edd0a731c6f0a35e04f098f4acd09717e680940c292090bc32607c8a35407bd2048079bf5080777873807689f9506d53432065ea58605e4fe5e055a94d305018f9104c9b6e70481648f047e33be03b66013027f7625024a6857020b2fe501d9bbc60184448501520e1401041983008cadbf
  | 7, 1 => 0x26f7941526e44d4726dda5a62634f4c42604191425771f2b25592b3624a7126b246cacb8245d917e2409cb5223daaaca23a0fb17237b0ade236cd5f922ee679722a62f722179fbd52169b057213c928e2115402d20bfad6f20ae55402024fee31ffdbfd21fd36d2d1fb56d7a1fa8382e1f83d1e61ed15e401e22fe391e15127d1cbc460c1c8e841f1c4519d01c2ac9171c2440a01baa94c31a8ed1bd1a3cd7d11a05dbac19edad7f19a7c30b197640ee18b8204618a60c7a18696a68179f56e0174d791116d7bf321679f3b21656649f165248d915e1007b159a4f2c1536f5a01525436f14ff19c51426747f13fc2c511380f38d1344705e133f340b13093ac9
  | 7, 2 => 0x3a06c17839e2f53039ac2e7f39920fad390fcfdc388b9820386bca8c37b3f19236c9134d36b585e2365c1b0335fecd0835d323af35513a7f351683d834dbcbf633ca805633b070ed33aaa62733a2557d328181fc31400f6730fdd95130fc9c9530c187482f6d5e252eff1bb82ea2529b2e802f4d2e62bb862dd1e7c02d9751912d13142b2cfe0c6a2cc663a72c8965cb2c2992942c09cb8b2bf70fc82bba08b72b03cfe62adb17f52a838c252a695e602a1133ed29f3164c29e3487529cf483329c92c4f29aa786a299da084293cc1c1290b1ed12904cf2528e7344628da5ab328a985ec2822d25f27e6ad5c27daf61927dad9562757fe68274327e327081a18
  | 7, 3 => 0x510ba27b505c8c795053c1a2500285444fdab0ff4ed3e7264e5c30d94df9a1684deb255e4de81f684d974eeb4d32f97f4c9e6bef4bc468224b526d134afb74aa4aa167104a9762b8498c6bec4966a7df496638ed491384b748f1714b488aaf3a485b9b8f48471d164842a79c47d4fca94776b23b46dbfe3246c0e4b84685813f4666328c4634331746168c2a4575c7ca44fde7b244b6d06643929960438943f44387f5ca436df6ca434e2aa443438258433bbc60428bfec141ee1c4e417fc094417fa3d14128b8584058f17e3f8ec7693f4b221e3e0eeced3ced208a3cdabede3c2e3a943bdfaa3d3bae7b9b3b48865e3b1ec6503afaf7193a8e26883a52722a
  | 7, 4 => 0x64271bc163a10d9563686534630a18df6309a56b628166f961f1b53461ecd3a161e7721761d0533a60f3eff560171ebd5fa1511e5f4c0a025ed23b835ec9502f5ebee4765e0842b65de5ef405d9a97c35d7c42285d378f395cf3b5ca5c6f06355bf9ce315bde2c915bc1c96e5bbeda0e5b3c467f5b21f82e5b0e71645a9addfb5a5ddc5a5a518d5359ed6ff659e6eac6595449c559131a6059091d725907a1d55844321257119e30570331b856f9ffcb56b3e7e05648d1e255bcbfe7559d21375566d9d955645e64545a9bac545a7ee95410e65d537e13f9530a146a52f9014652f73cc452f4068052b2bba45283bea751f3d5ae51bceae6513ee1765127d968
  | 7, 5 => 0x75ee525a75b61e1c75ab53c275a839a27596029f754e146e74cdec9b74c24d2f744c28c07447234b742d5f6d741e5e0573cf1318738729f872bf3727728b6a447263c02c71f2eda571bb68617151c98670dd3c9570d40c7e70cca9527093c980708c04e06f5514796ef1ab4c6ecd3cef6ec2d1796e93a4626e81ef256e62309d6df680d76dd47e7a6d772d406d71e4736cf2899a6c79c3e76c30ddd46c27a52b6c0e6cfc6b5c883c6b34f9f16b25600c6b04b8c36a8e92806a77507169837526698111ae68f9e0c3678286006747949566fc8cd366e9484066b49a3c669225b2666ff89a6622f0a9661cab1865fb578f65cb6ba3650b3db364713b0164394047
  | 7, 6 => 0x8a34159e89f3052f89ccbaf589cc9e3289b5f8108986a47989517772892ff27388f805f5884a06e7883da61f87c8eeca878a31d4875bae1686edd94586d2dcde868b433b86887306849c6bf6847892e4845e76be83fff40483bc0cd4838fa9fc836bc0b1828287ca8278271581e5b6b781c5efae81a4018581a393648168d1ec8159c9f08150ff1980fa3ff280d8662980945194809434d17ffcc4f07feaedc87fa543ec7f708b5d7ef8e5e47ea358697ddef6827da77efb7d3b79e17cff4c067c09507f7bf7a0887bbee2427b643d287b205a2c7ad3d4e97ac5a42979c76d9279a3d84e790245a678756459783dceec77805b8c7713c9a17618654276178cb0
  | 7, 7 => 0x9f7181e09f5f6e149eddb0b79ecfa8da9e9fc99c9e9b9b5b9e69d8349e0341399dede79d9dd8ccc79d16fe069d0baa739cc227399cbd756f9caf28c39c9822559c833c3a9c5871cf9beccdd89bdf00a19b92527f9b875ffd9b0e5f319b0d9c679a8db0ae991dcefd98aede14984822e4981dae7297c0d07d97bfb08e972ba97397202e2096e4dc7b96c3850396673857958a33a0957e065d92ee617191e919b991c74ca491c5569d910866ae909417778fe80ac78fc3ac9c8fc2e59b8f89be728f6852a28ef38f198eb62a0d8e09e6348dc931fe8dbe05b38d7eb18d8d5449188cd964bb8cbfa31e8c85d2718c24ff4b8bbaf12b8ad8f9228a891d648a87e849
  | 7, 8 => 0xb40e8a33b3d4c4eeb363f10bb35499ecb30d6536b2ff64dbb2e2f42eb2c32d25b20a6775b1f69d32b0de1c51afe89d7eafa095e0af9c5338aedc33f9aeac7f4fae3c60e8ade8777fadcaebecadbbb5eeadad14daad29ffa9acf5c393ace5c93aac82173dac65e7a8ac574cb8ac523555ac16f3faab22fdfcaaf7b587aa660666aa346c78aa2b5d25aa1d5a1ca94adc12a8001fc6a7a959eca71f4004a6eefa16a6b7216ca66ecf14a6563c48a5ecd2b1a52e01a8a51d4be4a500c3e0a500a71da4c49112a3fbf24ea3676284a323c780a30fcab5a2d7f20ba2ccd645a2c9a55ca2a366f8a26a4718a2587cefa1d49452a1808c45a0deddcba0c97d86a05f3204
  | 7, 9 => 0xc9505111c945605bc8a88f48c811f812c7c4575fc7778c84c71f55fdc61e73d1c5bbbe75c5687563c56630fac510c30fc4f17584c4a1cf13c3246cf4c2cf61aec2ad4645c29a8a82c22a4911c1dcdf04c1daae58c1ae50e5c1894602c17e92afc11b9b0fc0f11e14c0c02312c0659019bfbebc3bbf7ad17dbf57f4fcbe5da3e2bdfe8e3fbd492427bcb8b0f6bcb49530bc8a20bebc7cbc86bc346a2ebbe8989fbbc864ccbb907953bb878fc6bb34bab4bb144307baa00935ba83e1f0ba0d184db80069d2b7fe05cdb7b5fe2fb78a7264b71603e4b633bef0b5f03dbbb5e996d6b5b165e7b5a3bbd3b55e57c8b55bb435b54488cab530286ab50ca888b47b0899
  | 7, 10 => 0xdbef145fdbb721d9db41470ddb357291db2e107ddae8fa02da222d67da010b13d8b711f5d896998dd860e58bd8596e13d85866f3d80e85afd7fe70a0d7cfe505d69cffafd685be2cd62b2b33d4550fcad41d58d6d40d082cd4035e0ad3e17c61d39f0defd2f483e6d295f810d27dc9bcd25b286bd24e403bd240b5b8d2306997d1a91410d15ac8aad0dc7e4fd0b88051d0563805d0497d0ad045cd86d01ebc8fcff07d63cfcce651cfc95142cf8f7048cf765337cf57979ecf007eb0ce9ae0cdce4da72fce4c8b89ce143b7dcd7c0294cd7b9949cd2dcdf1cc669e25cc446739cbaf31f0cb84bd7ecb6777e5cb37e1d1cb214f4fcb03894ccae227fcca15d3d1
  | 7, 11 => 0xf1ee5b8bf1e5d68df1b5788ff19ff405f06eead0f05a6807ef55f99cee0f2c2aee08eb95edb5ee6dedb1d2a7ed8889f2ed418d86ed145c1aebfa5a3aeb446972eb1eb0d8eb1ba777eae07d5be9e0f332e9d6bf0ce9d2a346e97db2a0e8b96856e8a59ddce89f8a0fe8975068e7d97a98e72f4d8be7014dfae6503b9ae604cd1ce5ffc96de592816be5784610e4d20265e485ba91e435a3c2e3d9d697e35a96c8e3351cc2e1db59c8e1a4f3d6e16b7ccee0951d45e08e32fbe02fe6a6e02ea024df95f9bfdf0681a5dedefa8adec6529ade8a0d08de789783de50faa1de495e59dda7b50cdd2b985edd17d239dcc11cffdca9fd68dc203b73dc198727dc154f48
  | 7, 12 => 0xffdea565fe8e9fb3fc821ce0fc6a6169fc64b55cfc4f027dfbc92630fb626c70fb48fb2efb3de12afb2378b5fb0084e5faa06856fa979d7ffa06cc4ff9fb3edcf9f4b883f9b12052f9807218f9573119f8e643b8f8e60afef8b68fc1f874c9fbf85763bff7c64833f7a0f4e2f7215584f6eebc07f68800fcf5e99d22f4959a9af48dc47df4752f4af43e127df40fc289f295e96df273dbfef2523cd0
  | 8, 0 => 0x27dc96a02788a41f26bb18582603f20d25eb3ab625cf8ed225050bbd24582c84237cdf7522643afd212b630320e76f1520d44a15209f67772073dbac1ee09f861d29cf891cf51ab41c21cf931ac0a6871a80a4a91a69146e19056fde17f479d3175364fb166078f41526407d14e4c638144d75e413e03d4013c22d4213b0aa6913525e1412034bf41147512f10cf47f7100673930f4b63b70ea2ab780e5087eb0e1ba54d0dadfa5a0c7be21b0c5d09e50bfe0a830b006cfe0a1fa6d609362f25091c8009090539cd07778738072f7f9a0703f3cf0681adb40570b7a9039fa6b502c61e3b02b1e7b602211b0c0207384501701e9d01203cb5011ae94c00672439
  | 8, 1 => 0x50a4bc874fd860234ef8d9b44d7b386b4d2c78994d1f0d0a4bda97b44bc883e84b9cd3284b8cf7014b7de2204974c04748c49ed0479eb2bf4747e7a84729fcca467d24f3465611ed454ab35b438943f44210a9cf41a5e610416b83fa4129e34b40cb005240bb73743fa2db913ea9d6383e70b6583c72e43a3c47a3c83b20111c3a9b4ae039a40a08392c4c5d38fa1ff63842a06a382406ff37933a55367039433665029135ca05f634a6bbf3348ca9593415ef4933af252d3271372f31b11721316461b03158e5f730ef0df92fed1c872f407caf2eeb9d9e2ecb0af82dc2dfc42dba14ed2d9095e52d85324f2d137bb42b1fd4852a68cb132a65718628e43b1e
  | 8, 2 => 0x6ddf9bf86ddf391b6d7021b16d2938e66ccea5ed6ccba2d86ba5f3e66aad1ab56990f2506921447667fe436466ecf7c46633c4bb65c297b665a3f96a6589e6d065386bc5641f14036342d33f62e4a8246256236e6252acaa61c4ca0961ba2ea661aab76f61437d3a60de9ed75fe8db155fdbcaf95f4c0a025f2c42f95f09e6af5e76f40d5e10b92b5df314645d220a4f5cf92bd15ccd19515c2d37a15c09abb45b5f44915b4549cd5b104e755b0a368f5a659f515a3189ca5a04d7e2595bcad858afec955863acf856d70d6f569d824c54faa4b65464510053580fea5320374052f4ce4052d7e4e852c743405259d3f652307e3351b693ab5193eedc5184b150
  | 8, 3 => 0x873a781286f6d09986b12f5d869920c38679d8ee863e8dca85d3cf8784a4eb0984554d61843c13038379858d82912c5381825f16817a4a49815e91d781544ac580761e00805cdfa17f4e6f717ee6df907eb1fcf27e5546467e439ce07dc3de7e7dbe67387d8efbe07caee35a7c9d6db97c35fc257bf5a68f7b6994847b560a617b4f81ea7b34b1e67a7d51517a55ec897a4a86af79fe75a078bbf1df789c2ad677d5462577a9b5ef7761408c7718055975f5044775ae762f75799391755088bc744b2fc6741e585273e2a59b73d65445739aba4d728000f8726fb1a871d18b37712e11c7709f29e070253891700d6a296ffb47d66f3bee466e9f6f316deb298d
  | 8, 4 => 0xa6ca2c42a69ea38aa6132c8fa5979a20a4dddfcfa3a5a005a35d48d6a2dc573ea23a47c4a22ad984a1f93924a1227608a0580e3aa021173aa01ea3699fdffdca9f9d36f59e80c2f39d99e6009d74f3089d4346a79c8471599b35b8879a1ae87b99f3538199e605dd999d40fd98ede3119856c76d97a08bf09749932f973ed327971b78fa96f806e596bfd52d961097e3943c37c093ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e7691e15be4913b1839909eb9969016997d8f76f72b8e446f9c8e2a5d028e158a828d7050208d2ca4e58d0962348cf9d90f8bf8ef468b313f378af699a08a59084f89e55ab888895147887fc3178836d176879fc4ff
  | 8, 5 => 0xca30b375c9c2ec3ac8056c20c665ab70c610d8dfc57e8c6bc4fea445c4c3a943c4950cafc3b68ee5c39c7c4bc397ce49c2797b39c15b53dbc01f313fbfa849dfbf6fd654bf604b5fbf45b7d7be9151c1bdfb7090bdab94d2bcfa3e40bceb6dddbcd86f7ebca76cc7bc234ea6ba7e2584ba1050b3b9797ea2b8df237ab88bf100b816bc4ab7f3667ab6ec6992b6e81122b574d8fab4c678f3b3a73663b2f97e81b2eae545b2de2e72b2c7bb5ab270e6dfb1835a13aea6f46eae42d19aae0204a9adb40031acf5c393ac857047aba938e9ab5143c1ab31a285aaab0016aa2928b5aa0ea173a990779ba8cdcb30a8836763a86d7689a7b45779a7699ab9a7451c10
  | 8, 6 => 0xeb96dffce956365ee8d3dd55e8975068e86b9dcae8083267e7489cb8e715d5c7e6f73c5ce6c9add1e6b6c017e6666fb2e5e6e061e5b3348ae5439b84e4fa4eb6e4ee52bee3db6be9e267e2dce144e1cae0d994a5dffc3c88df80c0bcdf333469df3041e7deea97d0ded08536de1a2cf5dd2676c2dcae7700dc3c4b8bdb9cc1d4db6181a4db22e5a3dacbd15ada67937eda117184d980a4dad92f797bd8233b4ed8231e8bd76b586dd7575791d744e4e4d64c5e49d6324223d5a17579d56e1b5dd46d5c29d303e22ad220727dd1c2410ad18f0176d134612bcf7e006acf0f4546cee4c0d7cdfdc547cd1d64afcb9ed109cb29cfb9caa8a944ca5fb61aca4e20e1
  | 8, 7 => 0xff8781e4ff350b83fea82cddfe2600bafe1aa226fd95197efcfd74c7fc53be82fbd7cab9fa3b72c5f88aecd1f81e769cf7e6fda7f7705476f5d284e5f5cfbdb3f50052a3f4e5aef1f4d26aa8f4abbd70f43e127df3af6996f2d80fa1f29d48ebf1551f9cf0c136c1efd70c9eefac982cefa70086efa22a00ef463ff4eeeb9debee573222ed4cb68ceb9a0147
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fe0183b01ddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2c45d8fa7b777c4cfb398956eaa83b7faa4f402a5904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d93785158a5a4a14675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00cccccccc00000000cccccccc00000000ffffffffffffffff0000000000000000ffffffffff00aa00ffffffffff00aa00ffff0000ffff0000ffff0000ffff0000ffffffffffffffffff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000
  | 0, 1 => 0xfff0fff0faf0faf0fff0fff0faf0faf0ff00aa00ff00aa00ff00aa00ff00aa00ffffffffffffffffffff0000ffff0000ffffeeeeffffaaaacccccccc00000000ffffffff00000000ffffffff00000000ffffffffffffaaaaffff0000ffff0000ffffffffff00ff00ffffffffff00ff00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 2 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffffa00fa00fffffffffa00fa00fff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000ffffcccc00000000ffffaaaaffffaaaa0000000000000000fff0fff0faf0faf0ccc0ccc0c8c0c8c0ffffeeeeffffaaaaffff0000ffff0000
  | 0, 3 => 0xcc33cc33cc33cc33cc33cc33cc33cc3300000000555555553333333377777777ccc0ccc0c8c0c8c0ccc0ccc0c8c0c8c0fffffffff0f0f0f0fffffffff0f0f0f0ffffccccffffccccffffccccffffccccfff0faf0fff0faf0fff0faf0fff0faf0ccccccccccccccccccccccccccccccccffffffffffffffffffffcccc00000000
  | 0, 4 => 0x505000005050000ffff0000fffff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c00000000000000000ffffffffffffffffcccccccc88888888cccccccc888888880000ffff0000ffff0000ffff0000ffffffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 5 => 0xffffffffaaaaaaaa0000000000000000ff00ff0000ff00ffff00ff0000ff00ffffccffccaa88aa88cccccccc88888888ffffaaaaffffaaaaffffaaaaffffaaaaccccccccc0c0c0c0ccccccccc0c0c0c0fffffffffafafafa000000000000000033333333aaaaaaaa33333333aaaaaaaaffffffffaaaaaaaaffffccccaaaa8888
  | 0, 6 => 0xfaf0faf0faf0faf0fff0fff0fff0fff0ff00ff00ff00aa00ff00ff00ff00aa00cccccccccccc0000cccccccccccc0000ffffcccc00000000ffffcccc00000000ffffffffffff0000ffff0000ffff000000000000ffffffff00000000ffffffffffffffffffffffffffffffff00000000ccccccccaaaaaaaaccccccccaaaaaaaa
  | 0, 7 => 0x33333333333333333333333333333333fafafafafafafafa0000000000000000ffffccccffff0000ffffccccffff0000ffffffff00000000ffff000000000000fef0fef0faf0faf0fef0fef0faf0faf0ffffffffaaaaaaaacccccccc00000000fff0fff0f0f0f0f0ccc0ccc0c0c0c0c0fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 8 => 0xffffffffaaaaaaaaffff0000aaaa000000000000000055550000ffff0000ffffcccccccc55555555cccccccc5555555500ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffffafafffffafaffff0000ffff0000
  | 0, 9 => 0xffffffff000000000000000000000000ffffffffffffaaaacccccccccccc8888ff00ee00ff00aa00ff00ee00ff00aa00ffffffffffffffffcccccccc88888888000f000f050f050f000f000f050f050fffffffffffffaaaaffffffff00000000ffffffffffffeeeeffffccccffffccccffccffccff00ff00cccccccc00000000
  | 0, 10 => 0xffff0000ff000000ffff0000ff000000ffffffff00000000cccccccc00000000ffffaaffffffaaffffff0000ffff0000000f000f000f000f000f000f000f000ffffffefefffffefeffffccccffffcccc00000000ffffffff00003333fffffffffffffffffafafafaccccccccc8c8c8c8000f050f000f050f000f050f000f050f
  | 0, 11 => 0xcccccccccccc8888cccccccccccc8888cccccccccccccccc3333333333333333ffffffffaaaaaaaaffffeeeeaaaaaaaacc00cc00ff00ff00cc00cc00ff00ff00c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffffffccccffffcccc00000000000000000000ffff0000ffff
  | 0, 12 => 0xeeeeeeeeaaaaaaaa0000000000000000ffffffffff00ff00ff00ff00ff00ff00cccccccc33333333cccccccc33333333ccccccccc8c8c8c8ccccccccc8c8c8c8ffffffffffffaaaaffffccccffff8888ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00ff00ff0000ff00ff00ff00fffefefefefafafafacccccccc00000000
  | 0, 13 => 0x33333333ffffffff33333333ffffffffcccccccccccccccccccccccc00000000ffffffffccccccccffffffffcccccccceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffaaaaaaaa3333333322222222fff0fff0fff0fff0ccc0ccc0ccc0ccc0fafafafafafafafafafafafafafafafaffffffff0000000000000000ffffffff
  | 0, 14 => 0xffffffffffffaaaaffffaaaaffffaaaa33333333333300003333333333330000ccccccccffffffffccccccccfffffffffffffffffafafafafffffffffafafafaffffeeeeaaaaaaaaffffeeeeaaaaaaaa33333333000000003333333300000000ff00ff0000000000ff00ff0000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 0, 15 => 0xffff3333ffff3333ffff3333ffff33330000000000000000ccccccccccccccccffff0000ffff5555ffff0000ffff555500003333000033330000333300003333ffffffffffffffffccccccccffffffffffffeeeeffffaaaaffffeeeeffffaaaaccccccccccccccccccccccccffffffff00000000555555550000000055555555
  | 1, 0 => 0xcccccccccc00cc00cccccccccc00cc00ffffccccffffccccffff0000ffff000005050505050505050505050505050505ffffffffffffffff3333333333333333ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff33ff33ff00ff00ff33ff33ff00ff00
  | 1, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffff0000ffff00ffffff0000ffff00fffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aaffaaffaaffaaffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffff0000000033333333000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 1, 2 => 0xffff00ffffff00ffffff0000ffff0000fffffafafffffafafffffafafffffafafff0ccc0fff0ccc0fff0ccc0fff0ccc00000000000000000ffffccccffffccccf3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffccffccffccffccffccffccffccffcc
  | 1, 3 => 0xffffffffccccccccccccccccccccccccccccccccddddddddccccccccddddddddfffafffafafafafafffafffafafafafa000055550000555500005555000055550000ffff0000ff000000ffff0000ff00ff00ff00ff00ff000000000000000000ffffccccffffc0c0ffffccccffffc0c0aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 4 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaafffffffffff0f0f0f0ccccccccc0c0c0c0ffff0000ffff0000ffffccccffffccccaaaaaaaaaaaaaaaafffffffffffffffffefefefefafafafafefefefefafafafa
  | 1, 5 => 0xffffccc0ffffccc0ffffccc0ffffccc0ffffffffaaaaaaaaeeeeeeeeaaaaaaaa00003333ffffffff00003333ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffffccccccccc0c0c0c0ffffffffffffffffff00ff0000000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffffccccffffccccffffcccc
  | 1, 6 => 0xffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffccffccffccffccffcccccccccccccccc000000000000ffff0000ffff0000ffffccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffccffccffccffccccccccccccccccccccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 7 => 0xffff0000ffff0000ffff3333ffff3333ffffffffff00ff00ffffff00ff00ff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffffff00ff00cccccccccc00cc00cccccccccccccccc0000000000000000000033330000ffff000033330000ffff00000000000000000000333300003333
  | 1, 8 => 0xffffccccaaaa8888ffffccccaaaa8888ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffaa0000ffff0000ffaa0000f0f0f0f0f0f0f0f0c0c0c0c00000000000000000000055550000000000005555aa00aa00aa00aa00ff00ff00ff00ff00ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffccccffffccccffffcccc00000000
  | 1, 9 => 0xfffffffffafafafaffffffff0000000000000000ffffffff33333333ffffffffffffccccffffcc00ffffccccffffcc00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffffffffffffafafffffffffffffafaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f0f0f0f0fff0fff0fff0fff0
  | 1, 10 => 0xffffffffffffffffccc0ccc0ccc0ccc0fffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555ffffccccffff8888ffffccccffff8888ffffff00ffffff00ffffff00ffffff00ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcccccccccccccccccccccccc88888888
  | 1, 11 => 0xffffffffffffffffcccccccccc00cc0000330033003300333333333333333333ff00ff00ff00ff00cc00cc00cc00cc00ffffccccffffcccc0000000000000000ffffccccffffffffffffccccfffffffffffffffff0f0f0f0fffff0f0f0f0f0f0ffffffffaaaaaaaaff00ff00aa00aa0000000000fafafafa00000000fafafafa
  | 1, 12 => 0x3333333333003300333333333300330000000000000000003333333300000000fff0fff000000000fff0fff000000000ffff3333ffff0000ffff3333ffff0000ffffffff00000000ff00ff0000000000ffccffccaa88aa88ffccffccaa88aa88fffff0f0fffff0f0fffff0f0fffff0f0aaafaaafaaafaaafaaafaaafaaafaaaf
  | 1, 13 => 0x505000005050000050500000505cccccccccfcfcfcfcccccccccfcfcfcf000f000f0f0f0f0f000f000f0f0f0f0ffefefefeaaaaaaaafefefefeaaaaaaaa00330033003300330033003300330033ffffffffffffccccffffffffffffccccffffffffffffffff0000333300003333ffccffcc00000000cccccccc00000000
  | 1, 14 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa000000000ffffaaaa00000000ffffaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ffffccccffffccccffffccccffff0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffff00ff00ffffffff0000000000000000cccccccc00000000cccccccc33333333777777773333333377777777ffffffffffffffffffffccccffff0000ffffffffeeeeeeeeffffffffeeeeeeeeffffffffccccccccffffccccccccccccccccccccffffffffcccccccccccccccc
  | 2, 0 => 0xffffffffeeeeeeeeccccccccccccccccffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffaaaaaaaaffffaaaaaaaaaaaa00000000050505050000000005050505ccccccccccccffffccccccccccccffffaabbaabbaabbaabbaabbaabbaabbaabb000000000000000033333333ffffffffffff333300000000ffff333300000000
  | 2, 1 => 0x333333330000000033333333ffffffffffff0000cccccccccccc0000aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff3333333300000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccccccccc88cc88cccccccccc88cc88
  | 2, 2 => 0xffffffffffff0000ffffccccffff0000cccfcccfcccfcccfcccfcccfcccfcccf333033303330333033303330333033300000000000000000cccccccc0000000000003333000000000000333300000000000000003333333333333333333333330000000000ff00ff0000000000ff00ffffffccccff00cc00ffffccccff00cc00
  | 2, 3 => 0xffffffffffffffffcccccccccccc000033333333222222223333333322222222aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ee00ee00aa00aa00ee00ee00aa00aa00fffffffff0f0f0f0fff0fff0f0f0f0f0
  | 2, 4 => 0xffccffccff00ff00ffccffccff00ff00000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc00ff00ff0000000000ff00ff00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffffccffccffccffccccccccccffccffccccccccccffccffcc
  | 2, 5 => 0xffffffffffffffffffffffffff00ff00000000000000ffff000000000000ffffffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffffffffccccccccffffffff00000000fffffffffffffffffcfcfcfcfcfcfcfcfffafffafffafffafffafffafffafffa0000000000000000ffffffff00000000
  | 2, 6 => 0xffffffffcc00cc00ffffffffcc00cc00ffccffccffccffccff00ff00ff00ff00ffccffcc00000000ffccffcc00000000ffffeeeeffffeeeeffffeeeeffffeeeefffffcfcfffffcfcfffffcfcfffffcfc03030303030303030303030303030303fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffffffffff0f0f0f0
  | 2, 7 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000fcfcfcfc00000000fcfcfcfc00000000fefefefefefefefefefefefefefefefe0000000000000000ff00ff00ff00ff00
  | 2, 8 => 0xffffffffffffffffffffaaaaffffaaaa00cc00cc00cc00cc00cc00cc00cc00ccfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 2, 9 => 0xffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffffffff0f0fffffffffffff0f0ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0xb06868041950006006070b8594080d038040c0560004c14070081540015018500c0550004c1a07008494000b0181c220550002c200700801400090183c0c0550580c040e008018000b0681c020c50002c1407008014120801808020060200c0e010001580803010040c056
  | 6, 0, 0 => 0x2c5003038040ac000581c021913815800130181c4c1602b0004a130181c02166058340e0e008180ae00058280e01120158000b03804442302b000160d038040c1260002c060f038180ac000580c0e22108158000b01838022002b00016030087c2c0560002c0607008780ac000580c1e070e8158121c018500c1602b800161b0501c02056
  | 6, 0, 1 => 0x4c6607008580ac001a0cc0e010b0158000303804443202b000160700864462a60005416030a0640ac001882c140700865800040181c020602b024100303804000570002c0607008c00ac00058280e01030158000b0181c020017b000062e008642c0560002c0607008b40ac00098b01a07008158000b0181c022b15300016030380452056
  | 6, 0, 2 => 0x2c2007008180ac000580c1e0721815800030a0e0323202b0001603211042c0560002c8007008fc0ac0b1e8340e0100059c120b0185032051f38007a3c038042c0560002c06071d8180ac000580c0e011d0158080b0681c021902b82c0602070040c0570002c06071c8580ac000580c283810015800250580c6e070cb00016031b0046a056
  | 6, 0, 3 => 0x340e010c8c824c040580c04010c815c00030781c323202b00016030386496056058b006020380400e000a80c0e01030158004a058340e010cb00016490501c020560002c3640038040ac000980c0e16108158000b0180802480b302c0647038040c0570002c0e010c9180ac000181c0219190a98000b0181c024502b00016400086488056
  | 6, 0, 4 => 0x2c0607009440ac000580c0e01060158000b019084c1602b00016030385c001660002c06070c9400ac000501c021919015800180181c021627b0001640038040c0560002c0607009380ac000580c6c011f8158000b018680e3f02b000163d01934020560004c0642008580ac000580c0e01260bd8000b0181c022202b02c06070700400057
  | 6, 0, 5 => 0xcb85b0b0c80ac000480cb4060b0158000b2c8340e01093000160700864b01260002c0636008180ac000580c0e22208158005703804ac1602b00016030d01c0c0560002c06140386454c0005954021922015800250580c6c010cb00016031b004480560009416030d01c32c000580c70192a0158000b299000e0102b000060700858a4056
  | 6, 0, 6 => 0x2c06141c0fc0ac000598c0607008158000901988020602b00016031b064420560002c6607008002cc002001c0219190158000b01804321630b000160303804c00560000c7807008002cc0005834040e008658000b018d8025f02b0001603038042c5e60002c064d008180ac000580c0222220158000b160340e01003000ba130181c02056
  | 6, 0, 7 => 0x241603078640ac000586c0607008a9800130181c821602b000160d0d01c320560002c060700800cec000580ccc01000598000b01970b61602b000160300864882a60002c0607008fc54c000580c6c01218158100b018080e010038004a0b0181c02226000202603038040ac000580c3407218158000303804ca1602b000160303804c82a6
  | 6, 0, 8 => 0x2c06070081854c00058280219220158000b0181cd26a02b000160a038047e0560482c0602008002ce000580c2838030158000303804603202b0002603039a4020560000c6c010c8c80ac000580c0e01120a9800340181c2e1602b000061a03864640560000c0e010c858d0c00058340e011f8498000b0183c0e3f02b000160d1b00432056
  | 6, 0, 9 => 0x58280607008180ae000580c34020c8158000b200500e1902b0241003010040c0570002c0607009ac0ac001282c060f038658000b0183c0e2402b00026030085888056
  | 7, 0, 0 => 0x2c06143486488057058340607009582c0580002c36030385c2c0570002006070090c640570002c0e690090c460570002c0607009b0860570002c0670038047e0570002c06070b1bc420570002c0614039a47e0570009416032d01c32167058b00602038040c0580002c06013705888057000200e010c88c64057001b46803038042c0570002c0e0136064460570000c02060b11064057
  | 7, 0, 1 => 0x2c0607009e42c05700020160303804ea0570002c06070c884f005700024160331004320570002cee3303804320570002c0e161f884460570002c060700858ec0570002c0e010b1bc460570002c0607008180a1270000c02750b11064057001d0160303804c80570002c06072b058420570002ce61b0181c020570002c060700858e4057000240671008182c05700070160303804322a7
  | 7, 0, 2 => 0x2c680303858420570002c068000858e4057000241003038040c0570002c321610910460570002cae070090c2c0570002cfe0300858880570002c0e012b058460570002c0607310047e0570580c2807009582c058000941607009f82c2370002cfa0303804320570002c5803038fc4205700020160303804f80570002c0607009ec2c0570002c580303804de0570002cf4030380432057
  | 7, 0, 3 => 0x16030d01c32056000941603038042c8470002c06430b084880570020c16031b00432057000701603038802c057000201633038043205700095060b0181c021970020c160303804480570002c0e010c88cf00570002c58030c884880570000c0e010b208640570584c1a03038042c0580002c580303804ac0570002c060700a04e405700094162c0181c027e7001d01603038047e057
  | 7, 0, 4 => 0x2c02430b1104605700020160303804000570000016031b004320560002c0607031042c057000940607008182c3270002c06070c859100570002cb2030385842057000201603038050e0570002c065a038182c057058d00614038042c0580002c588603804320570002c06070090cf00570002c0607008190a0570002c36030a01cd2057001d0160300864880570000c02192e05864057
  | 7, 0, 5 => 0x2c069047858420570002d1c07008642c0570006c2603038042c0570002c0607469a4320570009416030a01cd21970002c06010ca30880570002c0607458182c0570002c068a03804320570002c0607070047e05700024067100a1c2c0570002c58030090c880570002c060700859120570000c0e010c8c80a2f70000c0e43208586405700020160303804fc05700094160303804dc167
  | 7, 0, 6 => 0x2c060136018880570002d2c03038047e0570002c0607009202c0570002c0695038042c0570002c06070b8182c0570002016030380456057000c40607009b82c4f7001d0161b0181c020570001cd2010c88c640570002d2803038042c0570000c0e0136064640570002c0607498587e057002487807008642c057000940607009d42c3270009416033801c0219700020160303a4432057
  | 7, 0, 7 => 0x2c06070090c440570002d3203038042c0570002c0607310044805700094162c0181c32217000c40607008587e4f700020160303804be0570002d2c0300864880570002c06071a8584205700260160303804320570002d2e010c8588805700020160333004320570009416070c858422370020c1603038040c0570000c0e690090c6405700094167f0181c02167001b406070305842057
  | 7, 0, 8 => 0x201603008fc880570002c060734804ea057000201603038053e0570015c0e010c858640570002c060700a78f005700094e80b0181c021970000c0e161f88464057001d016030380448057001b40e0103058460570000c0e010b1bc640570002c069d03804320570002c0607008fd380570002c580d038047e0570002c0e010c859360570000c04010c858649a70009416030398802197
  | 7, 0, 9 => 0x9416070090c2c2370002c060f03804320570000c321610910640570002c060700a8c2c0570000c0e012b05864057000940607009f82c3270009416a20181c021670002c580d0086488057001b45803038040c057002844a0b03804322370002c0607008fc0a3e70002c060734804f805700020160303804e40570002c0607500040c057000c406010c858884f70002cb203210042c057
  | 7, 0, 10 => 0xd0060700858640570002c0607348050e05700094160303838021970002406710c858420570000432162208c64057002980607009582c0570002c0670038040c057000b00607008fc640570002c06010c8594a9a700094162c0181c024370002c0614039a40c0570001c02161f88c640570024816031b004320570002c06010c9100a3e70002c060700a907e057000706803038042c057
  | 7, 0, 11 => 0x164060700858640570002c0607310040c0570006c06070b084640570002cf43d0181c020570002c580303818420570002c06071c0047e05700094160303804d80670002d5003038042c057000c43603038042c4f70002c0e060b084460570002c0607008654e0570000c02430b1106405700020160303804440570002c06073480400057058340602038040c168000b006010c91064057
  | 7, 0, 12 => 0x94162c0681c021970000d200147858640570002c0607550048616700094100b0181c023f70002c3003038042c0570002c6607008587e0570002c06010b110f80570002406710090c2c0570002c06013a85888057001d01603038040c057058f40607008002c0580002c3603038040a3e70009416960181c021970002c06075490c2c05700020161b01804880570002c7a030385842057
  | 7, 0, 13 => 0x20c160303804be0570002c0601438588805700020160303804400570002c0e010ca144605704820160301004320580002d5e03038042c0570002c060700ab8860570002c060700859040570002c0607008595a05700094100b01804324470002c0607008655805700020160300890880570002c060700aac2c0570009406070c858423270002c66010c8588805700094160303804329c7
  | 7, 0, 14 => 0x94580303804323270002c065a0390c2c057002844a0303804323270002c06013f058880570002c060700acc2c0570000c0e011a858640570004c1a03038042c0570002c060734804e40570002c06010c9100ab27000940e010c858463270002c0669008fc880570002c060100058880570009416030380432a470000c0e0158858640570002c060734805600570002c0607070040c057
  | 7, 0, 15 => 0x2c0607479042c0570002016030380486ba700094100b0d80c0e0170002c060700859720570020c160303864420570002c3633038042c0570002c060700859700570002d2c03038040c057002dc1603310043205700128160303804320570002c06010c8596c057000201603038053c0570487016030a0642c0580009406070090c2c3270002c06015a858880570002c0e010c85968057
  | 7, 1, 0 => 0xc0e060b084640570002c58030385c320570002c060700819380570002c580d038040c057000941603038057a1970002c060721859780570002c0e170c858460570002c0607009a82c05700020160303804322a70002c060700aec2c057000941603038042c7c7000c40607008182c4f700094160303804ea1670002c060115858880570002c06070b210420570002c0666008587e057
  | 7, 1, 1 => 0x2d7e03038042c0570002c06070081948057001d0160303804560570000c0e010c8c80a1270002c580303805080570020c1603038048605700094100b0181c022470002c360334804880570002d7c03008642c0570000c0e752d858640570002c0607008180a3e70002c0e010b210460570002c060737058420570002016030081888057000d00607008580a4f70002c7a0d038042c057
  | 7, 1, 2 => 0xf406070085864057000941603039a4023f70000c0e750b084640570009416030380400167000b0060700818640570002c067003864420570002c069d2d01c320570002c0e013705846057000941603038050e16700000160303804440560002c06070085904ba7000c4162c0681c0219700020160303804980570001c02060b08c640570002c06010b1c8880570002c06014f85888057
  | 7, 1, 3 => 0xc0e010ca14640570001c02750b08c640570002c060700b187e057002841603038047e0570002016c503804320570002cfe0303858420570002c0607033102c0570002c3603330042c05700094160334804324470002c060700865860570002c2807348644605700094160303b08021970002c06c103804320570002c0607009582c0570002d8003038042c0570002c580303804dc057
  | 7, 1, 4 => 0x2c2603038042c0570002c0607548590405700094160303804561670002c06010cb18880570000c0e19208586405700284160300864880570002016030781c320570000c7807008182c0570002c0670038048605700020160303805040570002c06073106442057000b00607009d4640570000cb4070c858640570002c06071c0040c0570002c0614039a4860570002016c70181c02057
  | 7, 1, 5 => 0xc4063c0380432167001d016070086446057058340607008000c1680004c06070090c2c0570000c0e010c859964f700328160303804320570002c060700865020570002c0e430b0844605700094100b0181c020670002c0680008642c0570000c0e8b0c858640570020c160d0380432057000240607009582c0570002c6607008182c0570002c06010cb24880570009416036401c32167
  | 7, 1, 6 => 0x2c0614039a440057000c4163303804321670000c0e170c85864057001d0160303804860570000016030a0e032056000941603038042c7270002c0607008599c057000241603008802c057000941603008587e4470002c06073100486057000101603038043205700094161b0181cd20170002d9a03038042c0570002c060700865980570002c58030390c420570002016030390c82057
  | 7, 1, 7 => 0x2016d40181c020570002da63d038042c0570000c0e010b21064057058340607009b00c0580002c06070090da40570002c060700864440570002c06070090da20570002c0669008188805700020160303805a00570020c060700864640570002c3603038058c0570402c0602038040c05800284161b0181c020570002c060749858e40570002c060707064420570033c16030380432057
  | 7, 1, 8 => 0x2c06076c804320570002c060707004860570e02c0614038182c0580000c0e010c8c9b00570000c0e01370586405700020160a03804320570002c060700b5c2c0570002c06072085904057048700607008182c05800000160303804322a60002c06d603804320570002c060700865aa0570002c060736018420570002c060110058880570002cfe0700858f80570002c0607003102c057
  | 7, 1, 9 => 0x2c06012185888ba700094161b018042c4470002cb203038042cdc70002c7a0303804d80570002c06070c885380570002c580d03864420570002cee0303804320570036c060700858640570000c280734864640570002db403038642c0570002016570380432057000201603038fc4205700020160303804de0570002c0666008182c0570002c0e01360184605700020160301004329a7
  | 7, 1, 10 => 0x2c06070ca90420570002c580d0101c021970002c06073480504057000c40e010c858464f7000201607008fc460570002c060700859bc0570002c140303804320570002c0607008180a6770002d2c0303804860570002016030c884880570002c06076e9042c05700020160303804ac05700094100b0181c027e70000ce00700864640570482016030a004320580002c0601520fc88057
  | 7, 1, 11 => 0x2c06073a96c2c0570002c06010ca9c880570002c06070090d380570002c580d0380486057000b006070c884640570002016340181c020570002c0607548642c0570009416940181c021670002c0e010c88c0a3e70002c060700865c00570002016010c910460570002cf403038040c0570002c060700b7c2c0570001c32161088c64057001fc06070085864057000c4580303804324f7
  | 7, 1, 12 => 0x20161b0181c420570002406e3008642c0570002c06e203804320570002c1a07070043205700095300b0181c0219700000160d038043212605b841a07008182c0580002c060700ab8ac05700094160303804401670000016030781c32056001d006070086464057001d0160303804322a70002016030090c880570000c0e430b084640570000c0e620086464057000941603039a402067
  | 7, 1, 13 => 0x2c06010b20888057000201603480051e0570002c0e013a858460570007006e5038642c0570002c06072b1042c0570002d2c0d0380432057000b006070090c640570002c060700ab8320570002c06070b084f80570002dc803038042c0570002c06073a858420570001c02430b08c640570002c0607008198c0570002c06070090d480570002016590181c02057002841603038040c057
  | 7, 1, 14 => 0x2c060700859d20570002c060734804de0570000c0e0136018640570002c1a0700865380570002c0607008fc0a2f70002c060700ba02c0570002c0607438584205700094160300865484470002c060700859ce0570002c580303804ea0570002dc23d038042c05700094100b0181c3221700020160303890420570002c060700859cc0570000c02752e058640570000c0e0e0086464057
  | 7, 1, 15 => 0x2c06010c9100a2f70002c064320858880570002c58330380432057000201603038046a05700258060700864640570482c0602008182c0580002c0614011a43205700094100b03804322370002c060147859d60570002016070089046057001b41003038040c057000941603008182c447003a86803038042c05700054160303804320570002c060700058420570002016030380562057
  | 7, 2, 0 => 0x2c580303804000570002c0e013f058460570002cb203039042c0570002c5803038050e057000200607008fc640570002c0e69008fc460570002c060700b45040570002c060776004320570002c060203804001670002c0e010005846057000002603038042c0560002c06070c8597805700094100b0181c0243700000160a03804320560002c0e0143858460570002c060734804ac057
  | 7, 2, 1 => 0x2c06690090c880570002ce6340181c020570002c0602008587e9a70402c1a03038040c0580002c6803039a4020570000c0e010c8c80a3e70002ce60303804320570002006010c910640570002cd2010c910460570002c060136064880570002c580303804fc0570002c060700bb82c0570002c06070c859da0570002c0614038650a0570000c0e010ca7064057000b01a070086464057
  | 7, 2, 2 => 0x2cb203039a4020570002c0601032908805700024100338804320570002c060750004320570482c0607008640a3e80002de603038042c0570000c0e010305864057000941603038042c827003c8160303804322f70000c0e010c859e2f070002c3603038040a2f70002c0e0115858460570002cae07008587e05700020160303818420570000c0e010ca90640570002c060700865de057
  | 7, 2, 3 => 0x2c065a03bd02c05700020360303804640570002c580303804be0570002c360303804d80570002db603038042c0570002c061a03804320570002c06012b05888057000941603009f82c4470002c0607008fcf00570002c5803330043205700020160700818460570002c06070b1c8420570002c06161f884880570002ccc010c858460570002c06010b1bc880570002c58030380456057
  | 7, 2, 4 => 0xc0e010c8c9ec0570002c580303804e40570002c5803008fc880570002c5803038053e0570000c0e013a8182c0570000c0e010b1f0640570002c060207004320570002c06010c910f00570000c0e3800864640570002c0e010b1c8460570002c0690348051e0570002c02161f910460570009416037a81c021970002c0e014f858460570002c0607008900a2f700020163d0181c02057
  | 7, 2, 5 => 0x2c060734864a80570002c0607348046a057000201603038648205700094100303804323270002006070089064057000941607348043223700094160303804d81970002c060700a047e0570004c0607008642c057001b40607348040c0570002016032d01c32057000cc0e010c858640570002c0680008587e0570000c0e017c058640570002c680300858880570002c06f70380432057
  | 7, 2, 6 => 0xc0e013f058640570002d4403038042c0570002d5033038042c0570002c0e010cb18460570002df603038042c057003e8160303804480570000c0e69008fc6405700284160700864460570000c0e01000586405700020160303a2c320570002cb20300858880570002c36030b084880570020c1603038046a0570000c0e0143858640570002df203038042c0570002c1a0303804323e7
  | 7, 2, 7 => 0x21fc0303804320570009416030c8584244700094160303804ac1670002c0607008180a2f7058340607348040c0580002016030385c320570482c0607008002c0580000c0e013a859fa05700094165703804321670000cd2010c91064057000941603038587e217001642603038042c05700020160303805f8057000941603038042c6f70002c060700865a20570002c360303804f0057
  | 7, 2, 8 => 0xccc010c858640570002e0003038042c057001b406010305888057001d016030a01c3205700094162c0181c023f70002c06077f8642c057002844a0b0181c023f7000240671348043205700094160303804327870002c060700890f005700020160303805080570002c06470380432057000941607008587e2370000c0e0115858640570002c06013a9702c057058340607008802c058
  | 7, 2, 9 => 0x2c0e01100584605700094162c018043244700020160303804dc0570580c0407009582c0580002c060700866040570009416340181c02167002844a0b01804324470002c800303804320570002c0607498642c0570002c06011a858880570002c06070085a020570002006070081864057000c4160303804322f70002c0e6900818460570009416010c8588823700020160303804c8057
  | 7, 2, 10 => 0x2c0602008182c9a70009416590181c0216700094161b0181c2c2170000c0e010b1c8640570002e0c03038042c0570000c02161f910640570002c580303804400570000c0e014f858640570002e0a0303804320570002c7a03039a4020570002c060700866080570009416030090c2c4470000c0e192d858640570006c060734804640570002c060700c0c2c0570002c06420090c2c057
  | 7, 2, 11 => 0x2c0e012185846ba70002c06070085a140570482c0614008182c0580002c060784804320570009406073480432327000240671008587e0570002c061952084880570002c065a039a4320570000c0e013d858640570002cae07008182c0570002016030380610057058d00602038042c0580002cb203038982c057000200607009d464057000201603038060e0570002c1a030380400167
  | 7, 2, 12 => 0x2d2c030a01c320570002c060700c382c0570002c06070085908827000c40607009582c0570002c060700818f00570002c580700864b00570002c0607008661a0570002c58030380486ba7000941603480051e167002844a0b0d80c0e0170002016070c884460570002c0607008fc0a12700020167f0181c020570002c06060b084880570002c06070085a180570002c06078580400167
  | 7, 2, 13 => 0x941603038057a7e7000941603038046a1670002c7a0300858880570006c06010b110640570000ce2010c85a220570002c5803008188805700094da03038040c1670002c060121a90880570002c0607009b0000570002c02060b110460570002e2003038042c0570002cb22c0681c020570002016030390c420570000c0e010cb186405700284060700864640570000c0e010305a1e057
  | 7, 2, 14 => 0x94160303806281670002cae0700a1c2c0570002c06010ca14880570002c060734805080570002c0607208587e057000940607008587e3270002c06070085a260570002c0607459b82c0570002c065a038587e0570002c0614038640a3e70002c0607009d42c0570002c06070085a240570002c0607008002c4f70002c0607008fd0a0570002016070090c460570002416032d0642c057
  | 7, 2, 15 => 0x2c068b0c85888057000941603038182c2170002c0e010b208460570002c060700c582c0570002016031b004320570000c0e0110058640570002c060734804dc0570002c0607458587e0570000c0e6900818640570002c061920858880570009406010c858883270002c06070085a2a05700000164003804320560002c060734804c80570002c06070b20842057058f41a07008182c058
  | 7, 3, 0 => 0x2c06170c858880570000e36010c85a340570002c3603038050a057000941607008182c2370020c1603038047e0570002c060700c640c0570000c0e69009d4640570002406e5008642c0570002c06070b8587e05700094120338804321670002c060700819aa0570002c0607008002c0570002c580303805040570002c061407004320570002c0718038642c0570002e2e03038042c057
  | 7, 3, 1 => 0x2c060700c7c2c0570002c0607360644205700094163d0181c021670002cfe03039a4020570020c160300864880570000c0e012185864ba7000943603038042c3270002c0e010c88c0a2f700094162c0181c020670002c0e432085846057001b40607009582c057000201603038063c0570002c0607008663a057002844a0b0181c0206700020620303804324f70002c06070085a38057
  | 7, 3, 2 => 0x2416030a1a4320570000c021952110640570002c072100b742c0570000c0e0190058640570002c06010b210880570002c58030390c820570002006070c88464057
  | 8, 0, 0 => 0x20160303804322402c000160303b8c02190b016000000580c0e010b1c80ae000002c06010b0fc88057000001603038053e1602b800da0b0181cd2010c816000000586c0607348040ae000480c0e010c858640580002c0607008642c7c02c00000080580c0e0103015c000b0181e4401030580b0000580c0e013a8642c05800000160333004321602b8001603038043216788160000303804328f0b0c80b0000402c36030380432058
  | 8, 0, 1 => 0x1420b0181c021902b80017250181c02190b0160000b708340e010c8580b0000580c0e010c858b00580000d2007008642c3202c001060b1600c0e010c8160000b0181c02430b2080b000000941603039a4021970002c060734804323f02c00016030380432000b016000250580c0e01030580b0000580e4807008642c0580000c0e010c85864055d4000620b0d80c0e010b01600003038043216220c80b0000580c0e010c85a46058
  | 8, 0, 2 => 0x2c0607008642c5402c00000250580c0e010b0fdc00080580c0e010c8180b0000580e4e07008642c05800020160303804323202c001c203038043216190160006d0580c02190b1100b0000002c360300858880570002c06070090dba1602c00016030101cd2010c8160006d0580c0e010b0fc0b0000580c0e010c85a4c05800070100b0181c021902c0004a310580c0e010c85a0000b2c8340607008580b0000002c0607008658c057
  | 8, 0, 3 => 0x201603039c4021902c000163d0181c02060b016000310580c0e01030580b0001282e50030380432168001b4161b0181c021602c000100b0181c0219028be0000b018080e010b0fc0b0004902c06070c8584205800000160303804401602b800120b0180802190b016000000580c0e69008180ae000580c0e010c858e4058000004a0b0180432162238001603008642c3f220160000b0181c029f0c8580b0000586c06073480432058
  | 8, 0, 4 => 0x2c3603008642c4402c000100b0181e16010c8160012b0580c0e010c8580b0000580c0f2a0090c2c05800024165703804321602c00000080580c0e1910815c00253682c0607008642d0000002c06070090c2cba7000004a0b0d80c0e010b3801240b0181c02430b0160000b0d80c0e010b0fc0b0000402c1a0303804320580002c0607008642d0f02c00016039481cd2010c8160000b0181c02432b0580b0000580c04010c85888058
  | 8, 0, 5 => 0x2c060734804320602c00016961600c0e010c8160000b019680e010c8580b0000580c0e6900864640580002cb20303804861602c00000080580c0e0121815c000b0181e4401218580b000058b0060791004320580009416030380432161fc000161b018080e010b016000000402c0e010c88c0ae000402c061403804320580002c0f22008642c2302c000000b018040c1622015c00fa0402c0607008640b0000002c06010ca9088057
  | 8, 0, 6 => 0x2d0c0303804321602c0001603039c4d2010c8160001c0580c02190b1100b0000002c06070085904057004b4160303804321602c000da0b0181c02060b0160001c0580c0e010b0fc0b0000580c0e010c8599605800094162c0181c021902c002580b0181c02190b01600092058340e010c8580b0001282c06020380432168000941607008642c2302c000100b0181c02190293e000080580c0e010c9e00b0000e02dc203038642c058
  | 8, 0, 7 => 0x2c0607988040c1602c002600b0181c02190b0160012f0580c0e010c8580b0003a070160303804320580002016d30181c021902c0001603008640c1622016000000580c0e010c8145ee000002c0607219042c0570002c072103804861602c000160d0181cd2010c8160000b018043216220c80b000000941603038040c167002480607008642c3202c0001603038042c3f190160000b0181c02190b4b80b0001282c36030380432168
  | 8, 0, 8 => 0xc41607008642c2302c000161b0181c021619016000080580c0e010ca3c0b0000002c060734804860570002c0607388042c3f02c000100b0181c021902a6a000000400c0e010c8c80ae000002c0e690086446057000c41603038642c2102c000000b0181c026c0c815c000303c8802190b0c80b0000482c0671008642c05800070161b0181c021602c000160303aa802190b016000080580c0e01218640b0000580c0407008182c058
  | 8, 0, 9 => 0x2c0607858042c3f02c000160d018043216220160000b0181c02190b4c80b0001280c0e010c858640580002c0607008642c8202c0001603008642c4491816000310580c0e01218580b0000002c06070b0fc420570002dc2030a01c321602c000000b0181c021637815c00250e02c0607008642d0001882c580303804320580000016030100432164d3800160d0181c02161f8160000b0d80c0e01030580b0000482016030380432058
  | 8, 0, 10 => 0x2c060721864821602c000000b1600c0e011f815c000b0d80c0e010b1f00b0001282c0607008640c1680002c070b008642c4402c000000b0181c02193c015c00000581c02161f88c0ae000402c0607008640aba80002c0614038042c3f02c0004a0b0181c02190b0ca000ea0580c0e010c8580b0000002c06190b0848805700020160303804324402c000000b0181c02560b015c00001282c0607009f82ce000482c0614008642c058
  | 8, 0, 11 => 0x1b41603038642c2102c001fc0b0181c02190b0160000b018043216220149f0000002cb203038042c05700000161b0181c2c2102b8001603038043216758160000b6980c0e69008640b00005ccc0607008642c0580002c0607008587e0527c000000b01804861622015c0000058b006010c9100ae000002c6803038042c0570000c0e010c8586405784000100b01a400e010c816000000580432162208c0ae000580c28010c85888058
  | 8, 0, 12 => 0x1603480051e1602b8001603038040c16190160000b9a0b00607008640b0001282c1a030380432168001b41607008642c2302c00017250d80c0e010b0160000b0d80c2807008580b0000000c0e69008646405700070620303804321602c0001603038042c3f390160000805b840607008640b0000580c0e690090c320580002c06e503804321602c000161b0181e16010b016000250580c0e71008642d0000e02c0607008182c058
  | 8, 0, 13 => 0x9416030a01c02190b40001607008642c3f11816000003680c0e01030580ae000586c0607008580a4f80002da603038042c3f02c000000b0181c02b10b015c000b0181c02192b0580b0001282c060700864fc168000241603039a4021902c000120b6980c02190b016000310181c02190b0c80b0003682c06070090c2c058001b4162c0181c021902c00000250580c0e190b085c000b0181c32161f8840b0000580c0e69008651e058
  | 8, 0, 14 => 0x607008587e3202b80016340181c02190b016000038d81c02190b0c80b00000094160303804861670002c06070090c2c3f02c0001603039a40219220160000b0181e54010c8580b00000094162c0181c021970002c0602038642c2102c000162c0181c02191f816000005089416030380432e000580c0e013a85864058000001603038046a1602b80016039a81c02190b016000001282c0e010c85846e000580c0e8d008642c058
  | 8, 0, 15 => 0x2c066603804321602c00016030101c02430b0160000b0680c0e01030580b000059640607008642c058000241603038042c3f02c000161b0181c3216108160000b1600c0407008640b0000580e6c07008642c0580000006010c858883202b80016034801cd2010c8160000b0101c02190b08c0b0000580c02430c858880580002c0607008587e054d40001603039c402060b016000830402c0607008640b0000482c06010ca3c2c058
  | 8, 1, 0 => 0x1607008182c2302b80016030a01c02060b01600031058340607008642d0000580c0f3a008642c0580002c06079c9a4021902c000000b0181c021902849c000b0181c02161f9100b0000e02c0607008ac2c05800000120338804321602b800160303c2c02060b016000090580c02190b1100b0000580c0e01000182c058000001603038182c2102b8004a0b0181e70010c85a001370580c0e010c8580b000490240607008642c058
  | 8, 1, 1 => 0x4f0160303804321602c00016039381c02060b0160000b01a4002190b1100b0000580c0e01030580a4f8002481603038046a1602c0004a0b6980c0e010c85a0000b0181c02b10c8580b0000580d2007008587e0580002c06010c85888055d4000da03038043216190160000b01804321622016770000002c7a03038042c057000003603038042c3202b800000b1600c0e0103015c000b0181c02190b4440b0000586c06070090c2c058
  | 8, 1, 2 => 0x2c3603038042c055d400124080580c0e010c816000250580c0e010ca3c2d0001882c0607008642c4f80002dc203038042c3f02c0016e080580c0e010c8160000b0d80c0e010b015b9000000940607008642c3270002c072103804321602c0000607008642c3f19016000740402c0607008640b0000002c065a038642c0570009416030380486190b4000100b0181cc4010c816000000580c0e010ca140ae000482c3603038042c058
  | 8, 1, 3 => 0x2da603038040c1602c0004a0b0181c02190b1120000b038043216118c80b0000580c0e010ccf82c0580000016030385c321602b800161b01a400e010b0160001c0580c0e01218580b00005cf40607008642c05800070162c0181c021902c0000602038043216190160000b0181c32060b0840b00005b8406010c858880580002c06070c858423202c02c1a030380432060b016400250482c0607008642d0000e02c0e010c85846058
  | 8, 1, 4 => 0x2c0607388642c2102c0000003038040c1619015c00250580d2007008642d0000580c0e010c8594a0580002c7a0303804321602c00016030380486060b0160001b0181c02190b0c80b00079020160303804320580002c580303804320602c000160303804861619016000000580c0e010b2100ae000402c060791004320580002c580303804323202c0001607008640c1611816000004182c0607008640ae000181e7e010c85864058
  | 8, 1, 5 => 0x1d01603039a4021902c00017410181c02190b0160000b0181ce201218580b0001282dc2030380432168000000607009d42c3202b800000b019c00e010c815c01400181c02190b0c80b0000482c0607008182c0580002c1a03038642c2102c0004a080580c0e010c816000000580c2807348640ae000580e3607008642c0580002c063c03804321602c0014c0b0181c02430b016000000580c0e01370580ae000580c0e01030580a9a8
  | 8, 1, 6 => 0x20d240b0181c021902c00016034801c02060b0160000b1600c0f0b008640b0000e00c0e010c858640580000016030390c2c2102b800000b0181cc4010c815c00920580c0e69008640b0000581e16010c8584605800000162c0181c322102b80017280181c02190b0160000b0680c0e01218580b0000002c0e190b0844605700000167f0181c021602b8001603038040c16220160000b0680c0407008642d00b0680c2807008642c059
  | 8, 1, 7 => 0x2d2c03039a4021902c00016e10181c02060b0160000b038043216118149f0000181c0219030586405800000162c0181c024302b800120b0181c02870b0160000b0181c02161f81687000a102c0607008642c05804870160303804321602c800000b03804861611815c000b018500e01218580b0000181c02190b0ca340580002c58030a01c021902c001d40b0d80c0e010b0160000b0a01c02190b08c0b000001d016030380432057
  | 8, 1, 8 => 0x2c060798804321602c00016d30181c32161081600003039c402190b0c80b0000002d2c0303804320570002c061403804401602c00016330181c02190b016000920580c02190b1100b0000002c0607009b00c0570000c0e013a8642c3202c0000607008642cf119016000081882c0607008640b0004902c0607008587e0580002e661b0181c021602c0001603a201c02190b0160000b1600c0e010c8149f0000002c06070700432057
  | 8, 1, 9 => 0x2e8e2c0181c021902c0001603008642c44a3016000000580c0e010c8147ce000580c0f3f008642c05800000100b01804324402b800160391004321622016000000181c3216108c80ae000002c0607008653805700000162c0681c021902b80016030390c3216108160000d0181c02190b0c80b000a282c0607008642c05800000620303804321627b80000080580c0e011f815c000b0181e44010b0fc0b0000181c02190b0c9fa058
  | 8, 1, 10 => 0x241607008642c2302c0004a0b01804321622016000000181c02430b0c80ae00000b0060700864640570002c36340181c021602c0004a0b0181c02161f8160000b1600c0e01218640b0000482c06070c858420580002c074803804321602c0000007008642c2319015c00030a01c02190b0c80b0000002c060700865480570002c0e01218642c2302c0001603038651e16108160000b6980c0e01218580b0000181e16010c85864058
  | 8, 1, 11 => 0xc41603039a4021902c000000b0181c02163e015c00000580c0e38008640ae000002c0607009d42c05700024160303804861602c000da080580c0e010c81600009058b00607008640b000059643603038042c05800000100b0d80c0e0102b80017400181c02190b01600003038043216190149f0000586c0607910042c0580002c06070090d1e1602c0001603038642c2122016000254902c0607008642d0001882c0607458642c058
  | 8, 1, 12 => 0x1603039a4023f02b800000b0181c02000b015c000b1600d2007008640b000a482c0607008642c058000001603038050e1602b800169003804321611816000250586c0607008580b00000094100b0181c0219700000100b0181c022402b800162c0181c021902aea000080580c0e010c8fc0b0001282c060791004321680002c06070090c2c4402c000000b1981c02190b015c000b03804321611815750000580d20070c85842058
  | 8, 1, 13 => 0x160303804561602b800620b018043216220160000b0185004010c8580b0005302c0607008642c05800070160303c2c321602c00006070090c321619016000310580c0e010b0fc0b0000002c06690086488057002481603038040c1602c000100b018080e010c816000d30181c02190b0c80b00005d2c0607008642c05800000160303804fc1602b8001603038042c3fa5016000310580c0e01370580b0000580d20070090c2c058
  | 8, 1, 14 => 0x380b018500e190b0160000b7080c0e01218580b0000181c02190b0c80a9a8
  | 9, 0, 0 => 0x580c0e010c858880580482c0607008642c0580580c0e010ca3c2c0580580c0e010c8580a9a80000c0e010c858640570580c0e01218642c05805b4c0607008642c0580580c0e010c8580a4f80002c06070090c2c0570002c580303804320570002c0e010c858460570580c2807008642c0580580c0f0b008642c0580002c06070c85842057058340607008642c0580580c0e71008642c058
  | 9, 0, 1 => 0x580c0407008642c05800094160303804321670580c0e010c8587e0583682c0607008642c0580002c3603038042c0570002c06010c858880570002c0607008587e0571882c0607008642c0580002c060734804320571282c0607008642c05800020160303804320570580c0f22008642c0584902c0607008642c05805b840607008642c0580580d2007008642c0580580c0e010c8580aba8
  | 9, 0, 2 => 0x580c0e010c8182c0580580c0e010c858640580e02c0607008642c0580002c0607008182c0570586c0607008642c058
  | 10, 0, 0 => 0x2c0607008642c057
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
  | 0, 0 => 0xff003ffc000000000ffffc0000000000000ff000000000000fffffffc00000000000000000000000003fffffff00000e33980fff000000000000fffff000000ffffffffffc000000000ffffc000000003f03f000fff00ffc03ffffffffc0000ff000000000000
  | 0, 1 => 0x3ffff000fff00fff9bf000000038e0000000000e33980fffffffc0000000fffff000000fff00e700000ff00000000000000000003fffffff00000000000fff00e700000000fffff000000000ff003fffffff00000ffffc0e3800e73fffffffe38cce339b2
  | 0, 2 => 0x3f03f000fff00ffc03fe3800e738e38f0ce38cce339b200000003fffffff00000fff980000ff003ffff000fff00ffffff000000000000ff000000000000fff00e70000000000000000000000000000000000fc000fc383cfff00e700000000fffff000000
  | 0, 3 => 0x3ff007c003f00f03f0ffc3e031c7ff18fffff00f1ff3f1fc7cf000000000000000fc000fc383c00000003ffffffffff00ffc03fffff0f800000ff0ffffffc3e3c00000003fe3f000fff00fff9bffc0f0f800000ff0fc0f0fc3e3cfffffffc0000ff000000000000
  | 0, 4 => 0xff18ffffffff00000ffffff000000000000000fff00fc003c00000003ffffffffffffffffffe0000e000000ff0e00c0e03830000ffffffffffff00000ffffffe3800e700000ff0e00c0e03830fffffffc0fc0fff000ff003fc0000f00000000000fc000fc3e3c
  | 0, 5 => 0xe3800e70000000000000000000fff00fffffc0000fffff00003fe0000e000000ff0e00c0e03830fff00e738e38f0cfffffe339b2000000000000ff0fc000fc003ce3800e70000000000000000000e3800e73ffff00fe38cce339b2e3800e700000ff0e38cce03830
  | 0, 6 => 0x3ffff000fff00ffffff00000003ffc000000000e33980fc0000000000ff0fc0f0000000000000000000ff000000000000fff000000000000fffff000000fffffffc0000000ffffffffffffffffffffffffff00000000000e3800e700000ff0e38cce339b2
  | 0, 7 => 0x3f0f07fffff00f03f0f03c1c3e3800e70000000000000000000fff000000000ff0fffff0000000000000000000000000000000000000003fe3f000fff00fff9bfe3800e700000ff000000000000000000000000000fc000fc003c00000003fe0000000000fff980
  | 0, 8 => 0xe3800e700000000e38cc000000000ff18ffffffff00000ffffff1c7ff18c0000ff01c7331cc64dfff00ffc003fffffffff00003ffffffffc0000ff0fc0f0fc3e3c000ff000000000000000fc3e00000000000000000fc000fc003cfff00e700000000fffff000000
  | 0, 9 => 0xfff00e700000ff0fc0f0e03830000000038e0000000000e33980fffffffc0000ff0e00c0e03830fffffffc0000fff000ff000640fff00e73fffffff00000000000ffff0ff00000ff0ffffffc3e3c000ff0000000ff000000000000
  | 0, 10 => 0xff000000000000fff00ffc0000000fffff000000fff00ffc0000fff000ff000000ffff0ff00000ff0ffffffc3e3cffffffffffff00ffffffffffffe3800e700000ff0fc0c0fc383cfffffffc01c0fff000ff000640
  | 0, 11 => 0xfc000e000000ff0fc0f0e03830fc0f0f83ffff00f03f0f03c1c3e3800e738e38ffce38cce339b2000ff000000000000000ffffc0000000000000000fff00ffc03f00000003ffff000fff00ffc03ffffffffc0000ff0ffffffc3e3c00000003fffffff00000ffffff
  | 0, 12 => 0xe3800e70000000000000000000000ff003ffc000000000ffffc003f0f07c0000ff003f0f03c1c3e0000e000000ff0fc0c0fc383cfff00e700000ff0fffffe0383000000003ffc000000000e33980000ff000003fffffffff00003fe3800e700000ff000000000000
  | 0, 13 => 0xffffffffffff00fffffffffffffc0f0f800000ff000000000000fc0f0f83ffffffffc0f0fc3e3ce3800e738e38ffce38cce339b2e3800e73ffff00f0380c030182000ff0000000000fc000fc3e3ce3800e73fe3ff0cfffccfff9bf000000000000000fffffffffff
  | 0, 14 => 0xfff00e738e38f0cfffffe339b203f00003ffff00f03f0f000000fffffffc0000ff0fffffffffffe3800e73ffffffffffccfff9bfe3800e738e38ffce38cce339b200000003ffff00f0000000000000000003ffc000000000000000e3800e73fff8f0ce38cce339b2
  | 0, 15 => 0xfff0f07fffff00ffffff03c1c3000000000000ff0fc0f0fc3e3cfffff18c0000000fffff1cc64d0000f07fffff00f0000003c1c3fffffffc0000ff0ffffffffffffff00e738e38ffcfffffe339b2fc0f0f800000ff0fffffffffff1c7ff18c00000001c7331cc64d
  | 1, 0 => 0xf00000000ff000000fc3e00ffff0f800000000fffff0000001c7ff18c01c00f300033000640ffffffffffff00f03f0f03c1c3fff00e73ffffffffffffe339b200000003ffff00f03f0f03c1c3e3800e73fffff0fe38cce339b2000ff003ffff00f00000ffffc0
  | 1, 1 => 0xf0000000000000000fc3e00fff00ffc0000000fffff00003f000f0003f03f000fff00fffe3ffff00fff8e38f0ce38cce339b200000003f03f00000000000000e3800e73fff8f0ce38cce339b200000003ffff00f00000000000fffffffc0fc0fff00000000000
  | 1, 2 => 0xfff00ffc0000000fffff000000fff00e73fe3ff0cffffffff9bf000f00000000000fff00fc3e3c000000000000ff0ffffffc3e3c00000003ffff00ffff00ffc03ffff00003ffffffffffff00000000000003f03f000e3800e30032fc0fff83ffc0ff0fc0f0fffffc
  | 1, 3 => 0xfc0f0f800000ff0fc0f0fc3e3cfc7fff8c0000ff0fc7f3fcfe7de3800e73fffff0cfffccfff9bf000ff18c71c70f3000001cc64d000ff003fffffff00000ffffc0000ff000000000000000000000fff000000000ff0ffffffc003ce3800e73fffffffe38cce339b2
  | 1, 4 => 0xe3800e738e3ffffe38cce339b2ffffffffffffffffc0f0fc3e3c00000000003fffffffff00003ffff00fff8e3fffffffffe339bf000000000000ff0fc000fc003cfff000000000ff0ffffffc3e3ce3800e73ffffffffffffffffffe3800e73fe3fffcfffccfff9bf
  | 1, 5 => 0xffff00000000000ffffffc3e3ce3800e738e38ffce38cce339b2ffffffffffff00ffffffffffffe3800e738e3fffffffffe339bffffffffc0000ff0fc000fc003cffffffffffc00000000000000000000003ffff00ffff0fffc1ffffff0f800000ff0ffffffc3e3c
  | 1, 6 => 0xe38ffe73fffffffe38ccfffff2fff00ffc003fffffffff00003fffff0ffc0000ff0fc0f0fc3e3c000ffffffffffff00000ffffffffff0ffc0000ff0ffffffc3e3ffff00ffc000000000000000000fc0fff800000ff0fc0f0fc3e3ce00f0e000000f00fc0c0fc3e3c
  | 1, 7 => 0xfff00003ffff00ffffff03c1c3000ff003ffc000000000ffffc0e3800e738e38ffcff8fcff3fbefffffffc0000ff0000f0003e00000ff0000000ff000000fc3e00fc0f0f80000000000000000000000fffffffff00f00000ffffff00000003ffff00f0000003c1c3
  | 1, 8 => 0xe3800e000000ff0e38cce03830e3800e738e38f0ce38cce339b2e38000000000000e38cc00000000000000000000000000000000000ff18c0000000000001cc64d00000003ffc000000000ffffc0e3800e73fff8ffce38cce339b2ffff0f800000ff000000000000
  | 1, 9 => 0xe3800e73fffffff00000000000ffffffffffff00ffffffffffffffff00000000ff0ffffffc3e00e3800e73fffffffe38ccffffff000000000000000ffffffffffffff00e73fffffffffffffff9bfff800ff38e38ffcff8fce339be00000003ffff000fff00ffffff
  | 1, 10 => 0xfffffffc0000000fc000fc3e3ce3800e73fffff0ce38cce339b21c7ff18c71c70031c7331cc64dfff00e000000ff0fffffe03830fffff003ffc0000fffffffffc0fff00e700000f00fc0f0e03830e3800e73fffff0fe3fcfe3f9f3fc0f0f800000ff0e00c0e03830
  | 1, 11 => 0xfffffffc0000ff000000fc3e0003f0007fffff00f03f0f03c1c3000ff000000000000000fc3e00ffff0f80000000000000000000fffffffc0000ff0fffffffffff00000003f03f000fff00ffc03fe3800e73ffc000000000e33980e3800e700000000fffccfff9bf
  | 1, 12 => 0xf003ffff00f0000003c1c000000003ffff00f0000000000000000003ffff00000000000000fff00003ffff00ffffff00000000000003ffc000000000000000e0000e03ffc0ff0e00c0e339b0fff00003f03f000fffffffc03ffff00fff8e38fffe38ffe339b2
  | 1, 13 => 0xff18c01c00f300000000640fffffffc0000ff0fc0fffc3ffcfffffffc0000fff000ff003fc0e3800e73fe3fffce38cce339b203f0007c003f00f03f0f000003ffff0f83fffffffffffffc3e3cffffffffffff00f0000003c1c3000000000000ff000000000000
  | 1, 14 => 0x3ffff000e3800e339b2fff00e700000000fffffe339b2e3800e73fff8f0ce38ccfffff2000000000000000fc000fc003cffff0f800000ff0fffff000000fffffffffffffffe38cce339b2fffffffc0000000ffffffffffffffffffc000000000000000000
  | 1, 15 => 0x3f03f000fffffffffff000ff003fffffff00000000000fc0f0f800000000fc0f0fc3e3c1ffff1ffffff00f1ff3f1fc7cffffffffc0000ff0fffff000000ff8f0ff3fffffffff8fcff3fbefc0f0f800000ff0fc0f0fc3e3cfffffffc0000ff0fc0f0fc3e3c
  | 2, 0 => 0xff8f0ff00000ff0fc0f0fc3e3c000000000000ff0fff00fc003ce3800e738e38f0ce38cce339b21c7ff18c000000000033000640fc0ffffc0000ff0fc0f0ffffffe3f00e7f8e3ff0fe3fcfe339b300000003ffff00ffffffffffff00000003ffff00f00000000000
  | 2, 1 => 0x3f0f07c000000003f0f03c1c3fff000000000ff0fc0f0000000e3800e738e38f0cfffffffffff03f0f07fffff00f00000000000fffffffff03f000fff00ffc03fffffffffffff00f000000000001c7ff18ff03f000fff33ffc67fe00f0e000000ff0e00c0fc3e30
  | 2, 2 => 0xfff000000000ff0fffff000000ffff0ffc0000ffffc0fffc3e3c0000f003ffff00003f0003c1c3000000000000ff00000000000000000003ffff00f0000000000003f0f07fffff00f03f0f03c1c3fff00ffc0000000fffff00003f000f00000000ff000000fc3e00
  | 2, 3 => 0xfffffffc0000ff0fc0f000000003800073ffff00f0380c030182fff00fff8e38f0cfffffe339bf00000003ffff00f03f0003c003ffffffffffc0000fffffffffff000ff000000000000000ffffc0000000038e0000000000e3398000000003ffff000fff00ffc03f
  | 2, 4 => 0xff003ffc0ff000000ffffc0fffffffc0000000000ff003fc0ffffff83ffc0ff0ffffffffffcfc0fff83ffffff0ffff0ffffff00000000003ffff00000000000fc0f0f83f03fff0ffff0fffe3fffffffffffc0ff0fc0f0fffffcfc0fff800000ff0fc0f0fffffc
  | 2, 5 => 0xfffffffffffffff00000ffffc0000ffffc000000000000fffffffc0fff83ffffffffc0f0fffffc000ff003ffffffffff00fffffffc0f0f83fffffff00000000000fffffffff03fff0ffff0fffe3fe38ffe73fffff0cfffccffffff00000003fffffff00000000000
  | 2, 6 => 0xf0003fffffff00000fc3e00fc0fff83ffc000000000ffffc000000003ffc0ff000000000000ffff0ff38e38ffcfffffff3fbeffff0f83f03fff0ffffffffe3f03f0f07c0fc000f0000f0001c000000003f03fff0fff00ffc03fffffffffffffffffff00ffc03f
  | 2, 7 => 0xfffffffff03f000ffffffffffffffffffc000000000000fc3e00fffff003ffff000ffffffffffffffff003ffffffffffffffffc0fff00ffc00000000000000000000000003f03fff000000000000ff8f0ff3fe3fffcffffcffffbf00000003ffc000000000ffffc0
  | 2, 8 => 0xffffffff8e38f0cfffffe339b2fc000f800000ff0fc0f000003cfc0f0f83fffffffffff0fffe3fffffffffffff000fff00ffffff03f0f07c000000000000000000ffffffffffffffffffff000000fffffffff03f000fffffffc03ffffffffc0000000fffffffffff
  | 2, 9 => 0xffffffffffc0000fffffffffc00000f003ffc00000000003c1c0fff00003ffffffffffffffc03ffc0f0f83ffc0ff0fc0f0fc3e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x492ff423ffc022024955ffffc0900809009249ff0480a0481414fffffffe492488a9240092a12bdb6ddd6bfffffff6dbffef7fd4fff440012492445fffff254ac0ffffffffffe4aaab6d55ffffeb24922297f03f110fff00ffc03ffffffffedb6dffada4a0dab53f
  | 0, 1 => 0x659bb6b7ffff330fff44fffdbf49255423ae8020024955e77bc0ffffffff6db6ccffffffb7ebebfffd5f729a69ff8da4a0ca35369248894bfffffff492aa481414fffddf7b6db6ccffffffa76be2db6ffd6bfffffff6dbffffffd4f3c99f7bfffffffebaeeeb3db6
  | 0, 2 => 0xb6daabdff93f99afff00ffc03fe3811e738e38f0ce38cce339b2d34bbd6bfffffff6dbeefffd946dbff6b7ffff330fff55ffffff9248894bfffffff492aa481414fff55e72082080892400822122659bb6b6db6d330fe440febd3ffffd5f732cb2ccdfffffa76be2
  | 0, 3 => 0x4adf045c927622f2765afc3e030c366085249200515f1f15c2c9640b06809249330fc040fc3c3cb6daabdfffffffffffaaffd43fffff4f81b6dbff5ffffffd7efc6db776b7febf310fff55fffbfffc0f0f809249ff0fc0f0fc3e3cfffffffffffffffdb6aadab53f
  | 0, 4 => 0x8810893493b20000048141424922297f03f110fff00ffc03f00000001b6db7756dbff6d5ed4f0090f009249ff0e80e0e83c34000bbffedb6dbba00000dab53ff3c99f7adb6dffaea0e0ea3d36db6ddd680fc0eef000ff003fc06c0f06809249330fc050fc3e3c
  | 0, 5 => 0xf3c99f7a492488a8200082212224988297ffc02209240048142bf1099f22db49ff0e80e0ea3d34fff55e73aebaf4dfffffe77bf2b40a0b809249ff0fc0a0fc143cf7dbbffe492488a9240092a12b63c1967b6db600fa3a4ea329a2f3c99f7bfffffffebaeeeb3db6
  | 0, 6 => 0x659336b7feff330fff55ffffff492dd423ffc022024955ef7fc0fc0c09009249ff0fc0f06c1e1492480901b6dbff5492aa481414fffcc94b6db6ccffffff254ac06db776b40000000b6d55b7ebebfffffffffffffffdb6aadab53ff1891f309249ff0ea8e4eb3db6
  | 0, 7 => 0x3f0f07f6db600f03f0f03c1c3e7933ef648248089240092a12bfffc4901b6dbff5fffff6d5ed49248894b6db6ccf492aa000000659b36b7fe7f330fff44fffdbff3c99f7adb6dffaca0a0ca3536249aa296db6d330fe400fe943f41033423fe0020024944fff980
  | 0, 8 => 0xf3c99f7b6db6ccfebaeea329a20002208492493300000058941d9c3e69849249ff05c5b15cd65db6d00bdc003fddfdb6aa00003ffffffffedb6dffafe4f0febf3f492ff423ffc022024955ffffc024922296d02d110fe400fe803ffff77ef76cb6c4dfffffb7ebeb
  | 0, 9 => 0x9248894a492488a00000000000fffddf7adb6dffafe4f0ee3f36492d5423bec022024955ef7fc0fffffffedb6dffafa4e0fabd3f9a6449480000ccf000bb000240fffddf7bfffffffdb6aaca3536ffffdffbffffffffffffff7ffed92ffd22db49ff0480a0dab514
  | 0, 10 => 0xdb64400124924456dbff254ac09248894adb6dffa480a0481414fff55fff2cb6ccffffffa76beb924009480000ccf000aa000000ffff7ff7feffffdfffffffffff6db776b40000000b6d55b7ebebf7dbbffedb6dffafe4e0febd3f924889480140cef000aa000400
  | 0, 11 => 0xfc0d0f009249ff0fc0f0ec3e34fc0f0f81249288591b0f9160e8f3c99f7bfffffffebaeeeb3db6492f7420924022024955ffffc0249222949009110fed00ffc03f249aa297ffff330fff00ffd43fffffffffffffffffffffffffff00000000924933000000481414
  | 0, 12 => 0xf3891f72082088882000822122db6ffd6bffe4aaa24955ffffc091b879349249ff04ada54bd5d7f40b0f809249ff0fc0e0fc3c3cfffddf7bffffffffffffef7ff641099423ffc022020844eb3d80492ff422491b555492aa92a114f79b3ff6da6dff8da4a0dab53f
  | 0, 13 => 0x6ff7f6ff6db600fb7f5fb7ebebfc0f0f809249ff0d80a0d8343cfe4f8fcbffffffffd2fafc3e3cf3891f739e79ffceb8eceb3db6f3c99f7b6db688f83a0e8321a26dbff6b6db6d330fe450febf3fe7933ef7fe3ff1cfffccfff9bf9248894a492488a24955254ac0
  | 0, 14 => 0xfffddf7befbefcffffffe77bf203f0c04b6db600f03f0f0140c0fdbf7fb49249ff0fedf5fffffff7dbbfffffffffffffeefffdbff3c91f73befbffdebaeeeb3db60240804b6db600f0120a00000000088003ffc022000000481400e3899e73fff8f2ce38cceb3db2
  | 0, 15 => 0xfff4f07f6db644ffffff27cbc30000000092497706c0f06c1e14fff660852492445fffff35cac90000b07e492400a00000028103fffffffedb6dffafedf5fffffffffd5f73befbffdfffffef7ff6fc0f0f809249ff0fc9f5fd7efc0c36608400000001451114c249
  | 1, 0 => 0xd80f0d009249ff06c0f0fc3e14ffff4f812492cc5fffffb56ae8186cc10801c00e300033000640ffffffff6db688f93f0f93e1ebfffddf7bffffffffffffef7ff600000001249200501b0f0140c0e3c19e7befbef0fe3acee339b24b6ff46bfff622f25b5fffffc0
  | 1, 1 => 0x480f0400924022024050fc3e00fff442952492445fffff254aeb6c9f2697f27f330fff50fffe3ff7d11fff8e3cf8ef3ccce339bb24922297f03f110db600da803ff3c99f7bfffcfaee38cceb3db29248894b6db688f0120a000000db6ddd680fc0eef000aa003500
  | 1, 2 => 0xfff44bdd24b6ccffffff254aebfff77ef7febff5dffffffffbff6dbf4681b6db330fff55fd7efc00000001b6db7756dbff6d5ed426d2a2dffdbf11ffff0affc03ffffcc94bffffffffffff6d5ed424922297f03f110fbe00fb803ffd2fffa3ffc9ff0fc9f5fffffc
  | 1, 3 => 0xfe4f8fcadb6dffafc0f0fc3e3cfc3f6f849249ff0fc5f1fcfe7de79bbef7fffff3cfffccfffdbf000aa18c51450b20000018840d000bbd6adb6dbba00000dab514492ff42249000000000092a100fffe4b81b6dbff5ffffffd5efce3811e73befbf7debaeeeb3db6
  | 1, 4 => 0xf3c11f7b8e3ffdfebaeee339b6fffffffffffffffff6fafebf3f00000000001b555492aa000014f7d11fff8e3ffdffbeeee339bfb6daabdedb6dffafe4a0fe943ffff44001b6db775fffff6d5ed4e3811e73befbf7defbffef7ff6f79b3ff7fe7fffcfffecfffdbf
  | 1, 5 => 0xffff4681b6db775ffffffd7efcf3c99f7bdf7dffeeb8eceb3db66db7f6fe492400ab6d55b7ebebe3811e738e3bf5debaeee339b6fffffffedb6dffafe4a0feb53fffffffffffe4aaa92400dab52b24922297f4bf115fff0fffc0ffffffcfcbfffffffffffffd7efc
  | 1, 6 => 0xfbefff7bfffffffefbfffffff624900294001b555db6aa00003ffedf0fdc926dffafe4f0fc3e3f000336b4924933000000dab53ffc9f0f949249ff0fe4f0fc3e3ff7d11ffe082488a9240082212bfd2fffa2db49ff0fc0f0febf3cec0f0e809249f30fc0d0fc3e3c
  | 1, 7 => 0xfff440012492445fffff254ac0db6ffd6bfff6eef6dbffffffc0e3811e739e79f7cef8fcef3fb6db6ddd680b40eea000f0003f00db6ffd6adb6dffa6c0f0febf14fc0f0f800000880900009020280003b6fe492400a0000092a12b00000000000000000000000000
  | 1, 8 => 0xf3c90f01b6dbff5ebaeee93cb4f3c99f7bcf3cf8ee38cce339b2fbe440012492445efbff254ac024922296d02d110da400da803f0002208400000000000010800941011423bec022024955ef7fc0f3899f73fff9ffceb8eceb3db6ffff4f81b6dbff5db6aad8343c
  | 1, 9 => 0xf7dbbffffffffffdb6aadab53f6db776b52492005b7f5fb7ebebffff4d01b6dbff5ffffffd7ed4e3811e739e79f3ce38cceb3db600000000000000024955254ac0fffffffffffffffffffffffffff7811ff38e39fdcfb8ece339be24922297f6ff330fff55ffdeff
  | 1, 10 => 0xfffffffedb6dbbafe450febf3fe3899e73fffff3cebacceb3db60c76e08c61860031471314c249fffd4f01b6dbff5fffffed7ef4fffff423ffd2665fffffffffc0fff55e728a28f48fe4f0e63b32e3811e73aebaf0de3bcfe379f2fc0f0f809249ff0f80e0f83c3c
  | 1, 11 => 0xfffffffedb6dffafe4f0febf3f02d0005d24b600f03f0f0140c3492ff422db4022024050febf00ffff4f80000088092400902028ffff7fb5b6dbff5fffffffffffb6daabdffdbfddffffaaffc03ff3c99f7bffe4aaaa2844eb3da2659336b40000000b6d44b7e9ab
  | 1, 12 => 0x360f06b6db600f01b0f03c1c00000000124920050120a00000000088003ffff33049200481414fff4c04b6db644ffffff254ac09248894bffe4aaa00000481400f1099f23ffc9ff0e88e4eb3db4fff66297f4bf555fffffffcafff3c11f7b8e38fcfe38eee339b2
  | 1, 13 => 0x8810801400a200000000400fd2f5fa09249ff0fc0f5fc3ffcdb655d680000ccf000ff002bc0f3891f73fe7fffcebaeceb3db602d0005c003600f0360a000003ffffcfcbfffffffffffffd7efcfffffffe492488a9240092a12b90088902db49ff0480a0481414
  | 1, 14 => 0x61899633ffff330eba44eb3db66db556300000000b6d55a76be2e3811e73bef8f2ce79ddef7ff2240a02809249330fc000fc143cffff4f81b6dbff5ffffffd7efcffffffffffffffffbeeefbbdbffffffffe492488ab6d55b7ebeb6db776b400000009240092a12b
  | 1, 15 => 0x24922297f03f110fff55ffcaffdb6ffd6bfffffff492aadab5146c0706800000000b4050b42a280ff6f0ff6db600f17f1f17c3cbffffffffffffffffffffffffffffcf9ffbfffffffffafeff3fbefe4f8fcbffffffffd2fafc3e3cfdbf7fb49249ff0fe4f0febf3f
  | 2, 0 => 0xffcf9ffadb6dffafe0f0fe3f3eb6da0b81b6dbff5fffaafd543cf3c99f7befbefcfebaeee339b208244000000000000011000240fc0f3fb49249ff0fc0f0febf3fe3d11e7f8e3ef0fe3ecee339b300000001249200525b5f254ac09240804b6db644f492aa000000
  | 2, 1 => 0x1b07034000000002d0503c1c3fffcc94adb6dffafe4f06c1e14e3811e738e38f0ce79dde77bf203f0f07f6db600f0360a028103fffffffff93f99afff00ffe13fffffffff6db688f9360a92a12b2cb66297f03f110fff11ffc27ff80f0f009249ff0ec0f0fc3e34
  | 2, 2 => 0xfffcc94bffffffffffff6d5ed4fe4f0fc89249ffffc0fafc3e3c01b0f0376db600003f0503c1c3000000009249770480a04814140000804a492400a0000000000001b07035249200503f0f03c1c32490029400000009240000002bdb6f4d01b6dbff56dbfffd7ed4
  | 2, 3 => 0xfffffffedb6dffafe4f0febf3f03c0907b6db600f03a0e030182e7911ef78e38f0cf3ccce339bb02d0a05f6db600f03f0a03c0036dbff6b7ffc0220b6d55ffffeb49277420000000024955b7ebc0410914239e4022020844eb3d80b6daabdfffffbbafff00ffd43f
  | 2, 4 => 0xd92ffd23ffc9ff06c9f5ffffd449255420000000000055002bc0ffffffa3ffdbff5ffffffffffcfdbfffb7ffffff0ffff5ffffff92400948003fddf492aa000014fc9f2f97f27fff0ffff0fffe3fffffffffffedffafedf5fffffffd2f7fa09249ff0fc9f5fffffc
  | 2, 5 => 0xffffffffffffffffffffffffff000336b400000000000092a12bff6fffebffffffffdbfffffffcfffffffffffffffffffffffffffe4f8fcbfffffffd92aad8343cfffffffffb7fffaffff0ffff3fefbffef7fffff3cfffddffffff00000001b6db775492aa481414
  | 2, 6 => 0xda4f8d4bfffffff6d2fafc3e14fd2fffa3ffc0aa0b4955ffffe890088903ffc9ff0480a0481414ffff5ff3befbffdfffffff7ffeffff6f97f6ffff5ffffffffeff0360d0680d8000f0000f0001c0b49a2b97f27fff0fffa0ffd43fffffffffffffffffffaafff53f
  | 2, 7 => 0x6db776b7f03f110fff55ffebfffffffffedb64aaab6450febf2bfffff6b7ffff775ffffffffffffffffd6bffffffffffffffffd4b6d00bdc002488a9240000002b90080903f27fff0492a0481414ff9f3ff7fe7fffcffffcffffbf00000001b6c0220249556d5ec0
  | 2, 8 => 0xffffffffefbefcfffffff7fbfbb4000b800009dd0d80a000003cfedfafdffffffffffffafffe3fffffffffffffbbafff55ffffff03f0f07e492400a02400028103fffffffffffffffffffffffffffffffffffdbfddffffffffebfffff776b52492445fffffb7ebeb
  | 2, 9 => 0xfffffffffff6eeffffffffffeb0120f0236d800000090503c1c0fffeebdfffffffffffffffdefffc0f8f83ffc9ff0fc0f0fc3e3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 332 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 332 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 332 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 332 then wireAt i else 0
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
  | 5 => 3
  | 6 => 95
  | 7 => 966
  | 8 => 746
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xff73a8354107b09e184e52b3
  | 6, 0 => 0x9eeb0d2d9e5410939cf1eb049a9195b0960a36fb95b2a3cc949a6f6893be97b99255aef2920df3678cbfa31e8c54d1df896a180982eb176c7f4408e77ec76eb0790245a6789ab80a76f6a8b6733db0936bec93986657e5bb5bba091b569e12cc5626f87e52defb8452885d725247c91d5084b18a4f929373494ff411460eaa59449634f644223d3743341a853f67855a3d1483b33aebd7b938cd2699373429b4362f1bf935e641c7341a043933530b4d305f99e92adaa16e2aabc54d2a05236b275d5662257bc0712560630c2286bc3c21735bec206e01051f0971301df5ec8119487b191679f3b214705970142a1e8312c0fb8f0bd86c950a3b631105d6ca4e
  | 6, 1 => 0xfbb9981df5688225ed418d86ed3c5822e9344a81e391c077e389984be28da70de2163070e154efdfe0568d4adf893440da39c1dbd9add6cbd159f199cf6d96e4ccc80bf3cbd9385fc8e8dc92c4a6284dc360cc60c34a0c9cc0ed302ab59a0df6b53f0a46b4398df9ab012498a763cdfaa5407afaa2587cefa0deddcb
  | 7, 0 => 0xe262e370e1b81cd0e04d67c0ddfc2d80dd501a00d9fcfca0d85ec200d1c85c60ce5b7c40c7697f70c51f0e90c0f1ef80bb538790b35b8ad0aec1de60a606dbb0a4c4fb20a448bfe0998f671095ced4b08ff991c0891d3ec085d631f08188a68080ed28007e64fbd07b3f6a5079d593f076ca8b50758499e07392e7e0703f3cf06b47e1e06a588730693111506702c4b05f4b6be05b5f86d057d9fd9053fd13904d04f7504c274a204bc7839046c56c7044f8bc2037b8987036ac1880313303702d6b59702b1e7b602a5da0702900e520247ab310217f6ea0210f54d01c8edaf019d61e401701e9d012a4f3300e7463600e3454100a6187500a4a32e002483ea
  | 7, 1 => 0x1cd9d5571cadccc41c71e4881c1b4f211bf5e1041bd8fca61bb5f8361b87cea61b8667f21b6db82a1b556d811afada881acdd90b1abab8251a42a17d19c44b9919a027c1196f8b131931313f190d62d619011df918c949bb185335d217bf34b4178e88c917737659175f864b175808f01749637517352684166030cc162a77ff158a5a4a15432df7152e337515192c5f14e04d83149189b61467593813fbf5b4137d159a13525e141297dbf8124b489e12468c3812373fbc12344f22120d0f3e11ed677b11cfb3ee11a83f7a11427efe111ba5e110d0e74110c2f505105fae6e102d92940ff995ac0f944e600f6354fd0f03be340ed0b87e0e9dc66a0e3a6515
  | 7, 2 => 0x2d3c4e342d1f897c2d121e5d2cbc7aba2c1954252bf013192be83dee2bba257a2ba14e5f2b87e9732aee3edf2acad5e52a97ccdf2a84f4352a6230c02a23497e295b615628d8faf328727a44285c4dd928538302283e1289282aaa3b2814a993276fbca32757f5d6274343c826cf67d3268b58172686edaf25f32dae25de2d2b25c807b9251ff9a024d1ae5b24bed1532490f6362458286723d89a07237cdf7522776461226f8be6226f2978224850102239875a21811b9d2141864720e5525020b904b820917237208cfc252086e9f0205b4efb202c095d2014f6c61f989a2d1f732c101e502afe1e2849d61e164d8a1de50b0d1dd37b561dafb77b1d552482
  | 7, 3 => 0x3d6d90453d459d153c6ac7813c1464d73c09677a3bc25cb53bb7bdcc3b56b80b3b3596cf3ab1f0823a5f686b39c351b3395d73d2393e2975393070e1389ff05237ffac033737adf236e9b4de36e2e5b5367e9fd23652973f35d2ac5935c4d8d835ad2d6435a094a8357a787a34fe19b3346607f8338ca333336560ba331534613300750432efd1de32607e9c323ef60e3233e70f31fa49f931cb1f3231b1172131aae3a5316ec9ce30e893b330e7574830e2f8b830be633530898c3630166e862fce003c2fc3c1782f8cbdb42f6a5a242f3605002f3496002f30353c2edc79862e5863012e4893422e2d98992d9ecf902d8598e42d72c6fd2d62ead42d5eedfb
  | 7, 4 => 0x4d7ce0cc4d599d444d3e1ed84cdeec904cafc42b4c83a5fa4be2eb4c4bda97b44b4d97c54af7ca634aa582d64a50ca294a3c5412497468f2497461a649597aea49509259494dc8ea49485ef2492d725748f312d6484b38dc483e998a483633aa48171bd1471a17ac4661f1fd462bb23745c9e80e45c7f0564563981445608cbd45553f8844a83e89449cab7f446036eb4434ab20442856a0440e2e5c44019ca943c02be14283469f4267da794234e402420c42fc41c1df4a41c196ce41add908412de94d4033e545400d907f3fbaa9753fa462ac3f674cd43f61959f3f3928bc3f0ca2f23f0b15ba3ecaee313ec585cf3eb2e1db3ea0d5ee3e96e1f93e22b209
  | 7, 5 => 0x60c2b5c860ad96c65fd8ab745f57bf115f2c42f95f2610855ef28c9d5e7a48b85e0501665ddd122b5d8b50955d2738d75c5e381e5c19f3645bb5aa935ba7b3515b4549cd5aa9b1995a9eb6445a82492a5a5fb7ae5a3f1ea55a25d2055a11f8265a0cd13059fde2ca59f643b959e5781759c5b10e59775ad4594ce2995821f3d657e148c157b3b7685785f1eb578522c357542c3157258dd656a319c956875f7655e5f96d55deb7e25595cf54552531245476faa35463fdb55442c475543b8d5a53d021ab5392541d537e628e531d996652ffcd5b5278c4a15230629b51bb169f51234980511fbe8b50ffbcde50c52787508cb8125000f1064eddeff44ea8df60
  | 7, 6 => 0x73dba24373a2ad45731551ac72b66a12729ab36a72378e61720bcf6a71e38252719f94327170b81170dfdc7e709b34bc70833a4e706079157047e4446fc629b76fb786d66ed607c66d2938e66c8448876c6df3a36bd7c96d6b7f01cc6b04a4196af397156aeacc3e6acca3e36a96cf486a71d75069745b96694baf0069031bbb68e3348068ca45766861f127683c854e6819602567c2a6fb67a26e0d6770f1946768140267506bad6748e19f673ef01566ecf7c4656251a7654e7b8d65392d3d6507beae6501cb2c64e4a61b649007776401096263e0daa363bab28b62f2ad8e62d1bbfe62ccf2c462750143626fbeda61b2090b618665d9615a5d376105ed17
  | 7, 7 => 0x833ce7a08322bf5c81e943e781c22b92814a9d728110468181039ef480c26a0880b9fb4580b9885780b06233809a2239800a23d07fee75a57f570ff07f16c98d7f0181c57eeebb767eea481e7ecb9a337ebd748f7e9f91a07e8f65687e5bbcb07e36f1407e0913087d0d2faf7caee35a7ca344277c8e66227c35fc257b4e4f277b4e07a07b286e4b7b2246947b0f8c157ab75ba97a33cbf27a33575079fe75a079f6d08479a554e779804da579751757796f77757966c62c793121c778af36c178860f82787a557c76cf6a3a76b37fda768628ac7679e2cb765476527603029975fda0f1759330d27567283f7516bf667497e3b57481677e746f14e6743d0d7a
  | 7, 8 => 0x91e15be4919a97cf91594fe89144f39b913fc5b29127c9dc9126fbd29113a2ba90fc68cc90faa9729063591e901e67d38fe4f7088f7116658f1371988e8552348d4c72af8cdbabea8c7ac9f98c7551018c4661908c3f7de58bd4864e8ba4d5568b7232308b05909f8b02c9b08a6c67b38a222c1b8a1a74a589a81592897430fa896d434e88f93b3988f0527d88ddddb188816c49881bae09880948ff87f5ddf087ef607b87c41d7086a5779886a4b7d68698f625867d885d867a8758864f6fe9861c2e0f85ab3a8684a701bb8492fcc7848f9194846c584a846045eb8422344c841b593183b60a8a83b3d10983af9dc383a36f538395fa12836a57f8835fada3
  | 7, 9 => 0xa5b7b460a56f79faa52edc54a5196083a4f402a5a4dddfcfa41daf15a3673945a3120dc9a2d4b0bba2b7fc6fa28f9fb3a17419bfa106e3f1a0fc0317a0a7792fa03f6afba000b1c99fd19a899fa5e79f9f774de49f1a58fd9ef5815a9ee8402f9e40d3f99de5a7b69d94ea5e9d7261319d693aad9d5e80fc9d46d0fb9d1cd3b69d1992669d16f8909c7cc1539c5cfa4a9c444d279b78c7539b11dea19a7d5cfc9a552cae9a323d879a0adbb499ffa31e99dcb4f399d39a8b99a96ef6993a630598ede3119876011e97cdc9ed979656a297826af9970011f096c8486896a9f456952370f794b4569093e5cbe9938751269329b4689254013c9250f5f5922dcc25
  | 7, 10 => 0xb6348951b5ece8e1b5a4d64fb57f6ee2b574d8fab5371cfab525092eb5179399b50b2473b4acccbbb4a9bec8b48a66c7b3b3a263b39cec44b398956eb3199e44b30c7f63b2df2d80b2b73e45b28eac9cb2496974b1a32fb5b17be717b0e010e0b031eacdb00e470faffadb47aff6235baf750a15ae98a93cae86b496ae59e497ae42d19aae30b330ade1cdefadb2e3d5adadf1bbad3ce00bad3007c6ac5bd2c7aba21d90ab4a57d0ab1e6490aaa477dfaa59f037a9ff5d3ea9e134e3a92902aea8dc3fafa8cdcb30a89ba768a868787fa84c7657a82b1c4ca7f7c580a78f31a8a76b286fa7699ab9a6971700a67bea5ba668c145a651fbc7a637c91aa5efcd55
  | 7, 11 => 0xc5d810bac5c6048cc5ba0898c55a2a10c4fbddbbc45d8fa7c3ec82f8c3376a2fc2cd0c77c2a30e25c1ef4465c1e6d52bc18604b2c1609695c1525f1fc10ff2eac0ad224fc047c27ec03e47a5c03691f8bffa0792bfdf6843bfa849dfbf40bc43bf071140be4ffcfabdab94d2bda6d551bd816734bd67066dbd343ab3bd0f724abcdbee33bcb499b3bc9c0c5fbc8cd5b6bc21c0afbc1796e1bc09f5bcbbefa7a6bbc3745abb1f6992bb119da2bae25455bace1b3bba1050b3b9d3c315b9a197a3b966b376b95c4acbb9042b79b89a4bd5b894dea5b88be143b7ca9ea0b7ae08a2b7a1f54db7a087e6b777c4cfb7599c14b739b4d9b72f2cf1b6c19e31b665f7e0
  | 7, 12 => 0xdb354156db322c43db126aabdaa0fb9dd9ec8cf9d98405e5d969bdaed9521e35d8c02ba6d74b9fccd73a597fd72631afd723b091d633f60ad61e9a62d5f63ab4d48c7846d46a395dd3eace02d3c8e790d3c5372bd3984e2ad39206b0d2abcf64d28a48fcd1d9204fd168923cd10f2d3ad0e5cc5ed0e504acd0791578d02833bacfb91ec9cf121335cf1008b0cf0f4546ce6bcf8ace46616dcdf784aecdd1fc9ccdbe22e3cdbd0c68cdb5eb8acd955fcccd679067cd3d5fe9cc6437cccbedf5bbcbc5e90bcb7526edcb0790c2caf61bb6ca148ff1c99c7949c9911ba5c96a27d9c87af868c873b82fc871f6cbc861f688c71ad989c6db6c58c6ac3bd8c620ae6e
  | 7, 13 => 0xeb7388ebeb5f082aeb22e140ead661aceab87239ea267ae4ea010cc7e95de944e8f0a037e8c6a878e87fa702e87e4c4ee804970ae7e1bd1ee776c717e6904ae3e685ffaae5fe8281e5fdd998e5fd3d0de5e5d6b4e5d3c32de5ba54d6e56d3d5be5661d35e4205b86e3efa473e3ac261ee35afae6e330be7de313e04ce2bad37ce2a2270fe2269ec9e20e9720e18f4f1fe0f8803fe0d06929e0c3e70de0a04c60e07e1902e01c9ac7e0183b01dfdd4bbcdfc005fcdf6a9961de635fcdde409382de1a2cf5dd8c6fafdd1950dedd0150f1dc9f5b07dc71d6f2dc2f9540dc1e7956dc185a64dc16dd87dbf4f892dbe64988dba22632db8b9fa6db57c61adb4e918d
  | 7, 14 => 0xfed42663fe2600bafde20363fd84175bfcef2995fc792c06fc5978d2fc38c45cfc098cb2fc09642efb914d86fb2c27e1fa9bb945fa51a22ff9fde3c6f9ceb346f9a9375ef96a9815f8bf6ecff7cbc771f7aedcd5f7410804f73aca35f72cb833f6be1b59f6ba9977f6a7960af6819ca5f665e77af65f197bf64e45d9f5ffd47cf5ef83e5f5cfbdb3f5aa601df59fceb1f53ae9b1f4c4b163f494a606f44badfaf3cf99bdf2a5904bf29d48ebf264f621f10f8f43f0692bc8efc08131ef4cb20aeefdf988eed78092ee667abeee5ea42fee587d50ee573222ee232b98ee08d674ed861738ed36b700ed0991efecc76811eca9b022ec84cd3dec772b3eebadf43b
  | 7, 15 => 0xffdf9f6affb09ff9ff68985bff3d0c90ff2c0fadff0e9892
  | 8, 0 => 0x127e0843121250461207000811f56dd811aa665d11a74fbc1134d98b1133706110fb98ac1023c85f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e5a47ce0e0815b50df8ccb50dd52f760dcb36fc0dc3730b0d0d0f390ca67d530c96cc030c8c6ab90c773f860c0d30c80b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a332f510a2c15650a165c040958a757089092cb0833f08107db97c8074f616d06f8520306eb5efe069910f8068a022605dedabf053879fc05133d1404d92638048b09aa0449746d040b579703976f4402b2e7c002aad2c5029f3d0302364b0c01dbcf08018e46f80163536b00e34df100ddf2a300274461
  | 8, 1 => 0x28f77bf628c93b4a28c7ba9327b71d742770017727335ae826516308264ef7d72629e4ba254a64ef252c39f924ebbc02247c3e7f2406283b23d8dc0a23c8f7f12374e4992337f35b22e2f89f22cbe4a522a83ace224ab559223364cd20d53b2f20413c611fdcceb81f6c42e51f598dcd1f521a9e1f233dd11e9031351e4a28f41dedaf2f1d6cc1251d48f2521c4f9d401c4f95081b7a5e6c1b3c369e1b23c1681afe2ed51aea0a4d1a19358c19cec221198c7073194af0fa18f6971718d249fc1884162217beeb92179e92531795e8971783eafc168f19c115ecdf7b15c9f8f41472a59a143b447a13d5d6711398ef5013741cbf136fccfe13172ba712afea60
  | 8, 2 => 0x3a5d6d8d3a4ff2593a4adc8f3a3de66b39b9f00639b58883394fb8b438b5980337db8c59379bce51378e462f37839df3375cae6737599ab23758d8c136b8da2f36703f89360b263135fd6649357b370535758c3a353ad8eb351f4ba5351f28e73517af4534f24128340a2dc333fa8a6f3380ffa7330faf9232c6f131326090e2322fe9df315b8c383157935130f8a7682f2a78582efb36e42ee480802ed6cecf2e8161812e5ad0f42de250752d3e919c2c76797b2c6d94d32c6412602c54b4db2c3f58a52b7606152b6edaf12b61d0852b57d14a2adb030f2a709c152a4383fa2a134ad92a03bd0c29c14690299e18fb2993b03c298a64c92946da27292cd5a0
  | 8, 3 => 0x4d654bd94d6518eb4d24897f4c976bcf4c197ce34beff0934b8bd0864b68370a4982a83a493fdda94881287348729a87485d335648262bfc4824f9f147fa03ff47e83f4847aa86504732c7a14719203d465f8381460f732745c4a49d455186bb451c491b451304ac44cc331244bce07c44a1f91243cc671743007ac44273a13c41ee016441bedf3841579f7d4127055141063c8740fbaa51404f1c0b404bf1994005044c3ff68f7c3fb6052e3f465bba3f3c68383f2f8ff33ef803273ebff62d3e95daab3e8e344a3dc259163d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53bef7fd43bec44403b6409d33b6203c23acd677c3ac240543ab90383
  | 8, 4 => 0x66a00faf668492776673a3f3661c891c65bf9eef65a9e554658d4dec657e3cb1650d0185649c97a1640b0b2163e0daa3638c7ff9632cf898623d59bb61ea5a3f619d587e611f4c955ffebdc45f0070025ec4e5225e46c38d5e39d9dc5dfdfb1f5d9313835d16d8ca5c5f392f5c2d31435bc117205b642e405b0107145aec5f875ad63cb15abc8ed05ab1743c5a9e160e59ad0f6d5985c23758d9d41757b36da45709eed657071c3856f6dacc56cab36256bc14ea5628883b5566f34b54c439e7547a381d5398c6f2536d36bc530624a652d9dbb352bb119b5288adbf51e8ca485169f3c25148bef54fd261444f47666b4f3dc68f4f23b3f54eca5aec4ddd2f93
  | 8, 5 => 0x7a915ed17a72d59579eac4a4796de2c7781bbe8877e7dc9d77666fac775fe21d7703944876f5200b769239d8768084537656ba3b765248257610422375a33844758352767546e97a74e40e3c74b531aa74a1af3c7433b9e77432ac4a74202eff73f2d57473f1f2d173c806ee737eae2a731551ac730253f472ddcc4d7289c442723112c2722f1a60716e180b712eded371219ea5709007b36ff842d26fe334a96fc23a426fbcfbd86efb5b9c6def1a866dc9ac696ce1db266c7230226c3fb0cc6c2af9786c21c35c6be59fe46b6945db6af684036a2305c369f7689d69a020e9698745fb696c7d4d68cac957687be4eb686b79bd67c3833567887f66670c27f9
  | 8, 6 => 0x8fac9e2b8f7e68f48f50254b8f2bc7448ed83cbc8ebcff4e8e9eb3de8e53f6198dbb17a38d8d8c8c8d6ad0bf8d6196138ca08ee28c564a1f8c2c63ac8c11d1b58bf9ac1f8bd5dd3d8b44b64e8b0f80e88af104c38addefd28abc432d8a80765f8a31c075891d8b73890870db887d9a7e8870e3ea87d44ae6878f7c00878bfb77873abcfc87229b29866a8faf85618e7785096e75847d64f584515c62843c7a3583f51b858335bccb8324efd282f60cfb8245fc6c80f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7f3218677e6dab6a7e66cd0b7e29b6107e22d36f7e1a41d17d7af2fe7d6c23487cd1c3137c5139427be224367b0410d4
  | 8, 7 => 0xac36fad4ac0707d9ac03c689abd1ae2faba72f48ab8343f3aae6729eaaa5def9aa8f5ebaa9dcb0daa9167427a87d0737a854886da8249728a7da70eca787170ba7325707a693bdeea637c91aa570bcdca54897d8a51d260fa44f8f04a390573ea2bcd0bba2856c099f7083209f665d639eb0b8559e7fde839e57715f9e5286c59dbed3489d88b8ae9d7dd3be9d5b548d9c702a6a9c2db8489b2729919af4a6149a6fb1559a24df759a1f044199563c299953801d98a02c33980b9786973ed5bb971576b395f6170295cf9faa95a5e4029575775e94ba15be93ed392e9247594f920cf37f916cbbed913ca0a890bdf7529073265d904481bd8fd5b8278fb8059a
  | 8, 8 => 0xc1c7c6d9c1a17268c068b8e9c007f3c7bf932072bef6fdbcbeaa9bedbe46a967be3cff8dbe28080dbdadf2e6bda79e73bd29a123bcfc50b1bccc0212bcb47917bc96a868bc61b383bc493651bc25a7b5bbe65413bb6cf243bb57e24fbb004d94baf6b536bac7e909ba6412eaba5dd02cba193071ba0d321fb94a71c2b917cd8fb91526ddb8e99161b8d96746b8a6039ab87c35b6b77b7096b7687b7fb7304f88b6e1f9a3b6b87180b5f3d32ab5c96880b36f1e86b359fd8cb2fefee4b29d1a79b21132e4b1b9b89cb12b8a76b0ba412eb074c118afe6373aafdf0f0dafb0dd90ae97cbcaae320383ae13f666ae0840e0adeac070ad59fbe6ac905a35ac6a2aea
  | 8, 9 => 0xd85153c2d6416443d6069045d4a43cbbd4950c5cd422d79ed4029aa7d3803890d33a43c5d3261dd9d2ffd68cd2ef3c3dd170931fd157a9bfd0a04b2ccfe6bf07cf2bfc21cf2a06eace88a557cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccb1442eccaea0ebcb82b72ccb4cccc0cb22ca65cb0bf4d2cad798a1caada87dca247a61ca0f6bfbc9a9074bc93813c2c88e04d1c7d6cdfec7b2b977c7a1eb60c78ef939c77f12c8c74fc98cc749d4ecc6fce2b0c6961c3bc5abd254c57678aac541960cc51ebd74c42f1e97c401c7bcc3c94e1ec3951c46c35c2706c31a71ffc30c1d85c2938dd3c28895cfc25b793ec24a4dcbc23db30dc2054b3fc1c961a3
  | 8, 10 => 0xf02010b5ef7f5168ef56e089edc89cd9eda38237ed407379ecd2ff23ec4d3744ec49cb77ec06ed34ec02065ceb937f53eb6e52dfeb2abf7be9ece1f0e9b0e5b2e98d012ee955a311e945017fe90c618ae87f2d23e7b46f4be7919837e6dd75bfe646e807e5ca1755e5b9d19ce591dc4ae548998ee4f1973be4c3df4fe48b24f7e3e7eb29e39c45fae37423f2e2b31bb3e2699555e25122e0e1daa23be1b418c1e1424fc0e05891e7e052c65fe02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df3590d5dd4e61d9dcdb46dbdc63cb42dc11c6f9dbfc84aadbed03a1db194a79dab1a916da3e4308da3bba91d8bf007fd8a058a1d886ad6cd866e599d85ec19b
  | 8, 11 => 0xffdc5800ff86af3aff4ee851ff42f187fe120a71fdcbb131fdae81a5fd7c02acfc481500fbb7c077fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9cf5244f9305a69f9073b8ff8213c27f7e6f7f4f7e43a7df7cc7253f6ba45b7f6b1a46cf65a6128f5fca222f589f083f4eb2b32f4ea3e47f4d53b27f4a87c20f42190f3f3481209f2d2750bf29f9c74f2806609f1c13b9ff16dda4df110d2ecf0ec9208f0ca0198f0c94cbff09436ce
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6d292fa8ecbc2a3a1c2f82f95be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa38c09aa6000000000001
  | 6, 0 => 0x300100424802386c82a600000000000500000000018000000000800c010a400000000000300000000008000000001400000000120000000003000000000100015214800000000000a00055002000010a071000000000002000801aa40000000000010032880902000000000040000000004004614520700000000028000000000c00000000040000000005000000000180181354800000000000a0000000003
  | 6, 1 => 0x280000000016386c82a6011c364153000000000001800d90508100000000012000000000600000000018000000001400000000071c36415300000000000280194404810000000001200400d420000000000028019440481000c620240e006240c207001aa0b1000000000000c00c620240e0000000005001aa051000011815481c000000000a0035402200002302a9038000000002000000000020021412200
  | 6, 2 => 0x42a00400000000000600000000010000000001400c620240edd651013040002c4290000000000018000000000400000000038e1b20a9800000000000400429824000000000002000246a1000000a21480238c09aa600000088520000318809038000000000c0000000002006240c207e4b188098380000000024006a82a4000035406200002302a90380194400800008c0aa40e0000000005
  | 7, 0 => 0x182091000000020441c0084824400000000610400000070800000000000c0000000008000010410400000000040000002841000000000000000000005000000000180000000004000000000c00000000030000000000800004004000000000012000000000000000000010000040441c008c004400000080a200000328a10000000000014000002c20e000381520000000030820000000000400000000060003806200
  | 7, 1 => 0x28000041041c006c82a400000089420000000000050000041041c000020820e0000000006000000000380000000028000500c400000000000500000000030000003041c00000000040000000003000000000180000028400006aa0040000038152000000000000000000000080000000006000000000200000820820000040441c00000000020000000001003088a9000000000001400000000020000000005
  | 7, 2 => 0x280000000008000b0044000000104107000000000180000304410000000000000000000060022a8a10000000058400000000000e000000610700000000030000003841000000000000003806200000000000500000000000000018a20800000000030000040082000000000140000000002000000000700182051000000002841c000b0244000000000007000000000100119054800000000000a0000000005
  | 7, 3 => 0x44090000002454800000000000a000381220000000070820000000001800c010a40000000000060000c091000001602880000000aa20e000000a107001826a90200015048800000002420800654022000000000002800000000000000000008000580a200000000508380000000010000000000a00054142000002c011000000041041c000000000200601152000000000002800003144100003024400000000e107
  | 7, 4 => 0x320910000000000004000000000400054122000001c0910000000000014000a90a400000008410400000000010000000000400092004000000000005000002a883800000000000007024400000000000000102051000000020441c008a81440000000000030001c4290000000000000000002c2080005412200000002a882000003044100000000004006008520000000000018000000000000000aa20e000000a107
  | 7, 5 => 0x5000000000280000000008000010410700000000010000005841c000520040000000000020000000005000d9450800000c824400000000c107000000000500000000008000020820e0000000009000000000280000000028004a80c40000054142000002c609000000000000000000000040000081107000000000200000000004000010a200000000000000192031000001a304800000b1824000000000004
  | 7, 6 => 0x3000b100000004104100000000014000008110700318849000000002840000c010a400000000a1000012a0a90000195400800000002420800000551070000000002000020488000000000006000000000a003008490000015324800000000001000000000010000003083800000000140000024200000000000900000000028000a400800004a81c40000204c1200000340a9000011530480000002082080000000007
  | 7, 7 => 0x9083800000000280000000006000000610400000000028001a05480000000000040060105200000000a08380000154410004a200400000000000400000000010000000000c0000000000000000210700000000038000041041c000000000000000000010002c4090000016454800006a80c40000160152000000080882000003044100000000002000000000a00000090838000000000c0000000012000000e107
  | 7, 8 => 0x9083801180088000000000000000080a200000328a10000000000014000b2004000016015200000000000500000000004000020820e0000000001000000000380000000014000002420e0005900200000000000300000000014000020820e000000610000000000050000004841c008aa2840000001041040010a09100000d5054800000020820e000000000100000000028009945080000000000040006815200
  | 7, 9 => 0x28000041041c00000000040025412200000000308380000000020000000001400001141000000000002800c9048800000000001000001011070000000005000000000000000000004004008120000000000010000041041c008c02a4000045500200000000000080000000020000000000e0000000001000000000080000000008002c02a400000000000300000000030000000001c000c8244000000055104
  | 7, 10 => 0x2a0910000000000014004ca0040000460152000000000001800d9054800000100c400000000000500000090820001a400800000020220e003040a20000000000018000e048800000100c400000000000300000000010000040441c000d200400000281520000000000020000041041c00000000020000000001000000000500000000028002c824400000000000500000000050000000000400000000100004806200
  | 7, 11 => 0x2801802148000000000006000000e104003000b1000011830480000010aa40000000000000002c051000000a03880000000000140000000000000040710000000000000000020820e0000101107000000000500000000028004ca284000002806200000006a882000d5048800000b0044000000000001000000000300002038800000000000e0046015200003000b1000000021041000000000060002806200
  | 7, 12 => 0x2c0a9000000020441c00000aa20800000061070000080882000d90548000000000006000000000a00182031000000000001c000000000000000c11040000082083800d905480000000aa20e00654c1200001820310000000000010000001c2080000084104000000000080000000000000502a4000000000002000aa0510000000000000000000000e000000000a000006088200118304800000502a4000042508200
  | 7, 13 => 0x28001603880000000242000040101200000040310000019250800000010220e000000000700000000000000000000400052004000000014107000000000180000000014000b00c40000000c5104000aa609000000000000400000aa20e0020480200000000000200000000008000000000e000000a1070002a0a10000016304800000000000a0000006107000000000000000000028000000000c0026415200
  | 7, 14 => 0x70838000000000c008a81c400000081220000000000018000000000c00001822080000000003000000000500000000028000b02a400000000a1040000000002800004104100000000000000081220000032091000000003041c00c021a4000000000002001284a9000000a0188000000108208000580e200001300910000081018800008a80c4000040101200000324a1000000040441c00c021a4000000055107
  | 7, 15 => 0xa082000064008000000000010000000000a001aa801000000000002800000000040001900200000340a90000000000004000000c20e000000000300000000038000020441c000000000a000000000a00000000050000a048800006aa00400002041520000000000008011505480000000000120000000002000000000200000048410000000000a000001610000000000050000a048800000020820e002040e200
  | 7, 16 => 0x21201100000580548000000108208000390020000000000030000000001c0000000002000000000500000050838001a400800000b200400000010110400000000018000e4008000000000000000000e100000000000280000000014000000001000000c110400000070838000000001000000000000000000000000b00a90000000018400000000000600000000020000000001800000484100084a104000030406200
  | 7, 17 => 0x8208380000058400000000000a000008010400000000028000015441c00c2a1040000000161070000000004800000484100000202208000000000900000000020000004841c00000000000065101204002120510000000154410006ca00400000000000500000000010001601880000608244000000000005000aa8010000094048800000000000800000000000000080883800d940080000000000000030412200
  | 7, 18 => 0x140310000059450800008c02a400006001620000000000018000000000400000aa2080000000001000000b0838010930480000caa004000020412200000000308380115048800000000000a000080620000000000018001a400800000000000e0025095200000000308380000000008000000000200604d520000000808838001604880000000000120061508200000008088380016048800000000000e0000000002
  | 7, 19 => 0x180000000014000920040000624c1200000000000000000000014008c1824000065402200002120b1000000a0388000000000008000000000a000140a900001950088000000014208000000000100000000008000000001400ca024400000000000a000b28a10000006400800000101c400000000000000000000008000000000c000102a4000000000008000000000000000000014000000000e0000006104
  | 7, 20 => 0x500195400800000018a208000381520000032091000000000001c000020820e000001210700000808820000a038800000000000a000000000a001b20a900000c1018800000000000200000d5100003008a90000000000028000010220e0000000006000000000500000000004000a80c40000049002000000407100000004344000000208208006011520000000000038000a05480000000000000000000007
  | 7, 21 => 0x2a03100001094008000000000006000008410000032091000000000001400000000020003806200000000000180094254800006c8044000000000009000006a8820000020441c00010144000000000005000000000400016018800000700c4000000104104001b2011000000020441c0040900400000000000a001aa801000001904880000000000000000000002000000000080059054800000000000c00054c1200
  | 7, 22 => 0x380000000024000002420000000000060000000000800160548000000200200000381520000000000008000003841c0000000002000000000200000000028000001841c0000000006000000000400300869000000000001c0000000000000580e2000002a0310000000000000000020820e0040101200000000508200000000000000101440000000000000002c0a90000019250800000002c2080036415200
  | 7, 23 => 0x28000a2148000003200400000000000500000000028001a30480000000000120000000005000040910000000050410000001420800008852000001409100000000284100000000004000580e20000032091000000001841c00000000060000000000000000000080000000024000020a200000010110400000000018000e0548000000210200000081220000000030820005503880000000000000000000000
  | 7, 24 => 0x44a900000d940080000000000080000100100001820910000000314410000000000000008c9200000324a1000000000001400000000140000000003000000b08200016008800000a824400000008410400000000018000e40080000000aa2080000000006002000a900000004104100000202208000000000600000070838000000000400c021240000425082000000000002800d90488000005024400000000e107
  | 7, 25 => 0x10000000001000000000000005412200000000b0838000e048800000001420e0000101104000000308200016048800000000000600000161040001c091000000000000400c2a10400000000000a0002a031000000000001c000720040000018122000000080882000950288000060824400003048520000000000028000000001c000302440000038062000022a8a1000000005841c0000000014000000a107
  | 7, 26 => 0x2a88380109018800002ca2840000068c1200000146a90000019048800000000000000000000020012a6090000000000014000000001400000000020000009082000000000100000000000000001610700000050800008120080000011aa400000541220000000050820001604880000000000140000000000000aa091000000000000c0000000006000001610700102649038001621480000000000060000000000
  | 7, 27 => 0x3008a900001090548000000000012006010920000000000050001240080000002082080005895200001b28a1000000051441c000000000a0000000006000000000000109038800000b19240000365142000031880903801950088000000000014000000000800000000018000005841c00000000080000000000000000000480000000014000d182400002601520000000000028001904880000001a82000000000003
  | 7, 28 => 0x4091000000000002800000000140000000009000008208380000000014000002420e000000000100000000000001904880000000000140000016104000000000380180058800000302440000049002000000000002001954008000042a00400006541220000000000018000000001400000000140060016200000000a08380180424800004c824400000010410700000808838000000000c00caa004000000000002
  | 7, 29 => 0x40000041041000000000140000000005000000000000000000014000002420e0025500200001328a1000000e054800000001c20800054062000000000004000c940080000000000000002812200001328a1000000000000800c020a40000064122000001c03100000d9008800008c0aa40e000000000a0002c6a9000000000000c00000000060000000004000000000280180414800000a80c4000000000009
  | 7, 30 => 0x2c2000046002200000040510000019450800000000000c0000055104
  | 8, 0 => 0x70800000000840000002002000000085100000000a880000001544000000000014000000000a00000000020000000840000000aa200000000610000000070800000002840000000000080000000000000006a88000000000028000000c200000000000400000408838000030440000001aa200000000210000000808800000000001c000001c20000000c1100000008088380000000000000000c200000000a104
  | 8, 1 => 0x4a880000004504000000200200000000000a000000508000000000004000000000a000000000a0000000001800000544000000202200000000000a00000000000000003840000002002000000000004000000a880000000000000000004200000001510000000628820000003840000002122000000085100000000b08000000000028000000000e000001210000000000038000000001c000001c2000000016100
  | 8, 2 => 0x20000000001400002002000000016100000000a8800000000840000000aa20800000000040000060880000000000000000182208000000000700000000048000000000c000002a200000000e100000006088200000038410000000000a000000000a00000808838000003841c000002c2080000000005000008a08000000048410000000000e0000115100000000b08380000304400000000c2000000006107
  | 8, 3 => 0x90800000000001c00002082080000000007000000b08000000054400000020220800001041070000005080000000484000000192200000000000000000000048000001840000001822000000000003000000000380000000028000000c20000000c9100000000000200000008400000000000a000000000500000428800000020441c0000024200000000a10000000800800000000000c00001822000000101104
  | 8, 4 => 0x48000042440000000000060000000007000008008000000424400000020a2000000080100000000308380000000010000000000a000001510000000400800000000001c00001282000000016107000006088000000324400000000000e000000000500000090800000035440000000242000000015100000000000380000250400000001c2000000000007000000a8800000000000000000000080000012100
  | 8, 5 => 0x20000000000c00002002000000012100000000a08000000000000000002420e0000000001000000508000000000020000000000e000001210000000000000000005040000000000020000100100000000908200000058410000010220e000000a100000000000000000000000000020220e0000016100000000908000000000010000002c20000000d5100000000b083800003044000000000008000000e107
  | 8, 6 => 0x28000000001c000000000e0000000007000000000000000000010000001c2000000006107000000000480000000010000000000a000000000700000000038000041041c000000000000001041040000000002000000000140000102200000000000400000000050000002840000000000140000000004000000000200000058400000000000c000000000200000408800000032441c00001022000000000005
  | 8, 7 => 0x38000000001000001aa208000000e104000002088000000154400000000c2000000006104000000308000000000028000001c20e000001210000000000028000005841c000018a200000010010000000000018000035440000000000140000000004000000a08000000154400000018a20000000000040000000000800004044100000192200000000000000000030838000005440000000000080000108100
  | 8, 8 => 0x280000038410000000000600000000070000000001000000000280000000006000000e100000008a080000000084000000000008000000000700000000028000000000c000000000e000001510000000050800000020441c000000000e0000000004000000000180000054400000001420e00000000070000000002000004044100000000008000000a10400000070800000021440000002002000000000000
  | 8, 9 => 0x1000000184000000000000000000e10700000000010000000000c00000042000000000003000000b0820000005440000000000080000000000000000000200000008400000000c20e000000000a000000000080000038400000000000a000001210000000868800000005841c00000aa2080000000003000000000000000304410000000000e00000c5104000002a88380000018400000020820e0000000001
  | 8, 10 => 0x3082000000000000000100200000000000700000820838000000001c000002420000000000040000000002000000544000000128200000001210000000000020000000000c000000000e000000e100000000a880000004204000000000008000000a10700000000038000021440000002022080000000007000000000200000028400000000000e0000000000000000000200000324400000000000e000000a100
  | 8, 11 => 0x280000028400000021220000000121040000000000800004104100000000008000000000300000828800000004841c0000000014000010d10000000000028000030440000000142080000095100000000000000000000014000000000e000000000a000002a883800000184000000000008000010d1000000084880000003044000000000008000000000700000090800000000001c00000000020000000007
  | 8, 12 => 0x5083800000000040000200200000000000300000000020000000000000000000000000015100000000000500000000014000018a20800000c510400000050820000000001c000001c200000004110000000408800000000000400000000000000012100000000b0800000041041c000000c208000000000200000208800000000000000000000080000015100000000b08000000050400000002c20e0000006100
  | 8, 13 => 0x8008000000354400000000000e00000c510400000000050000041041c00000000080000000007000000000500000008400000000001400000000000000000004000000000000000202208000009410000000000038000005841000001002000000000007000000908000000058400000018a20000000000070000000002800003144000000000008000001610000000000020000000000c000022a200000000000a
  | 8, 14 => 0x1000000000280000024208000000a107000000000380000000028000000000a000000a10400000000018000000001000000000080000000005000000000280000048400000002c208000000000500000030820000000000c0000000000000000000a0000005080000000000080000000014000000000200000800800000002840000000000040000002100000002a88380000058400000002420e0000000006
  | 8, 15 => 0x60882000000084000000014200000000210000000090838000000000c00002082080000000004000000000380000038410000000000e0000000005000000b08000000008400000018a2080000000004000000b0800000015441c00000000000000000007000000000180000454400000000000a000000000a000008a8800000000001c00000242000000000004000008208200000000014000000000800000c1100
  | 8, 16 => 0x1800003044000000000008000000000700000000050000000000c000000000a0000000004000000a88000000000010000000c200000000000200000000010000000000c0000000008000008410400000050800000000001400000000080000016104000000000500000028400000000000c000000a10000000808838000000840000000000080000000007000000000080000154410000000c2000000081100
  | 8, 17 => 0x9083800000384000000000002000010110000000000050000030440000000000000000006100000000508000000000000000000000400001011000000005082000000000140000182200000008110700000608800000003841c000000000800000551070000003080000000000200000000014000000000700000050838000000000c00000000080000002100000002a88000000400400000000c208000010d100
  | 8, 18 => 0x380000314410000000000a00000000050000009082000000584000000000014000000210000000000020000005440000000000040000000007000000000200000000000000002c200000001610000000010800000005440000000aa20e000000e1000000000002000004104100000182200000004110000000000038000000001c00000000080000000007000000000080000000028000000000a0000016100
  | 8, 19 => 0x800800000000001c00001822000000100100000000000280000154410000002c200000000000a000000000300000250400000018220800000161040000000003800000000040000000008000009510000000050800000040441000000000060000095100000000b0800000000000000000042000000000000000008088380000000010000000000a000000210000000608800000045040000000000000000016100
  | 8, 20 => 0x28000000000c000000000a0000012100000000000100000000008000000420000000000030000000003000001544100000024200000000000300000000010000000000c000000000e0000012107000006088200000000028000001c2080000000007000006088000000000008000002a20000000000070000080080000000184000000000002000000000700000050820000040040000001822000000000004
  | 8, 21 => 0x9080000000544000000024208000000000200000000020000000002800001822000000105100000000908000000154410000001c200000000000a00000000010000020441c000020a20000000000070000000001800002144000000000008000000a100000000000500000454400000000000200001001000000003080000004104100000014200000010110700000000040000005840000000000040000000004
  | 8, 22 => 0x9082000000584000000000014000000000300000030838000000000c00000aa20800000000070000009080000003044100000200200000000000300000050800000000001c0000000008000000e1040000000004800000384000000000000000000a100000008008000000000028000000420000000c1100000000908000000400400000012a200000000000000000000050000000001400000042000000000007
  | 8, 23 => 0x210200000001510000000000038000000000c000000000e0000006104000000708380000420400000000c2080000000007
  | 9, 0 => 0x20000000001c000000000e000000000000000000000000000001c0000000000000000000000000000020000000001c0000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000100000000000000000000400000000020000000000000000000000000000007
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 8 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 9 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 10 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 152 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_800 : ∀ i, 800 ≤ i → i < 807 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 800 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 807 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 483 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 483 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920305687546756194585542656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100642__k11_aux

theorem PEqualNP.Outside.V_meta_100642__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920305687546756194585542656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920305687546756194585542656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100642__k11_aux.upper, PEqualNP.Outside.V_meta_100642__k11_aux.lower⟩
