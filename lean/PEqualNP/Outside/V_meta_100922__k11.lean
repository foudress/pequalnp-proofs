import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100922__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfac0eac0f8000000fac0eac0f8000000fac0eac0f8000000fac0eac0f8000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffff0000fa00aa00f0000000ffffffffffff0000fa00aa00f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffff0000f0c0c0c0f0000000ffffffffffff0000f0c0c0c0f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffff0000fac0eac0f8000000ffffffffffff0000fac0eac0f8000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (19, 27), (20, 28), (21, 29), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30), (33, 41), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46), (44, 60), (49, 57), (50, 54), (51, 55), (51, 59), (52, 54), (52, 60), (53, 55), (53, 61), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 12, 13, 13, 14, 14, 15, 15, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 25, 26, 26, 33, 34, 35, 35, 36, 37, 37, 40, 42, 42, 44, 44, 44, 49, 50, 51, 51, 52, 52, 53, 53, 56, 56, 58, 58]
def r2sG : List Nat := [38, 39, 41, 27, 43, 28, 29, 45, 30, 46, 31, 47, 27, 28, 29, 30, 54, 31, 55, 28, 27, 29, 57, 27, 30, 41, 38, 39, 43, 38, 39, 45, 41, 43, 46, 45, 46, 60, 57, 54, 55, 59, 54, 60, 55, 61, 57, 60, 59, 62]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [56139939650598]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000003ffc001fff000f00fc07e03ff03c38e007efe3c0e18761e7c6c3340da765cde
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff9142a5fffe001fff568fa9fe4febfff2bdbced2fefe3c5e59f65e7c6d734bdaf65cde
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(9, 41), (12, 28), (13, 29), (13, 45), (16, 80), (17, 81), (20, 28), (20, 84), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 57), (25, 89), (32, 96), (33, 41), (33, 97), (36, 100), (37, 45), (37, 101), (40, 41), (40, 104), (44, 45), (44, 60), (44, 108), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (64, 80), (64, 96), (65, 81), (65, 97), (68, 84), (68, 100), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109)]
def r1sG : List Nat := [9, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 25, 32, 33, 33, 36, 37, 37, 40, 40, 44, 44, 44, 48, 49, 49, 52, 52, 53, 53, 56, 56, 56, 64, 64, 65, 65, 68, 68, 69, 69, 72, 72, 73, 73, 76, 76, 77, 77]
def r2sG : List Nat := [41, 28, 29, 45, 80, 81, 28, 84, 29, 85, 28, 88, 29, 57, 89, 96, 41, 97, 100, 45, 101, 41, 104, 45, 60, 108, 112, 57, 113, 60, 116, 61, 117, 57, 60, 120, 80, 96, 81, 97, 84, 100, 85, 101, 88, 104, 89, 105, 92, 108, 93, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [84890768662608, 84890450743392, 27819243233360]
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
  | 0, 0 => 0xfffff80000000ffc007ff0ff00e03e07c0ff0f01e39c03cecccc1981b732dffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaafffffa0095555ffd007ff6ff00eabe97d4ff0f05e39c17cecccc398bb732dffff95656cab0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

def isoMv_126 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 80), (17, 81), (18, 82), (19, 27), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 88), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30), (26, 90), (32, 96), (33, 41), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (36, 38), (36, 100), (37, 39), (37, 45), (37, 101), (40, 41), (40, 104), (42, 43), (42, 46), (42, 106), (44, 45), (44, 46), (44, 60), (44, 108), (48, 112), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 80), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111)]
def r1sG : List Nat := [6, 7, 9, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 25, 26, 26, 26, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 40, 40, 42, 42, 42, 44, 44, 44, 44, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79]
def r2sG : List Nat := [38, 39, 41, 27, 43, 28, 29, 45, 30, 46, 31, 47, 80, 81, 82, 27, 83, 28, 84, 29, 85, 30, 54, 86, 31, 55, 87, 28, 88, 27, 29, 57, 89, 27, 30, 90, 96, 41, 97, 38, 98, 39, 43, 99, 38, 100, 39, 45, 101, 41, 104, 43, 46, 106, 45, 46, 60, 108, 112, 57, 113, 54, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 82, 98, 83, 99, 84, 100, 85, 101, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [58373321730342, 64111717719067, 56414783819872, 63871317842716, 86011755126864, 58493580811302, 56414817570912, 23421198819408, 24439222118684, 27587466632219, 27707222400041, 38822598824032, 56414817557542, 86011403522400, 27827833167952, 82683160173648, 24525005416528]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 191
  | 7 => 1568
  | 8 => 1178
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf068e1c4ee12f380cc8bd83ab24bc1ed7d13e43877f4598359554c41495f5770
  | 6, 0 => 0x59dc7314591270ca590126e257bcc39a577445cb549b8b38546f6d42542f1d394d70c40d4a219f0049c1e48f490c364f48fa2b3b462baa9b45fb7eac44885b2543d46071435ee074435eb8b8427e33a040f4d2993d7c85913cc3154b3ca60a5a386e5ce6381cfa11378053da3701c37136a2e2dd368cab0d31f71db430d6b87e30bc59a82d3e3cab2cb808072c0753bf29f756aa2989ee0d291ea26b26b4bc4c259638ff24ce8875242868b7239a4673237b147c23013fdf1f21329a1bde7f8c1b50291017f6bf5a165f8aad15a2d33514d380b114301a2a133958aa1284f98f11bfffe80e993a820d607abd0a5a0e2303f9452f03eb20ac02132b2d01c683f1
  | 6, 1 => 0xa52bb261a4aab3aaa3a85f6da39211fda1d30c39a0270da69f2ba79f9ef1f4589e2a5b499ded41189d41b6a09c6531169bce3e7c975c85fe952e1a639451ff0593a9fa2f92b244809169d37791136fbd8f9958898d34405c8cf978fa8cf7262b8cdb9e198b72df2385f601f484f304bb8301bbaa828063b97d89cc837bba9b5a795e3f357922e6d878fb6111789afcba77919f997714331e770c3ffd76c4344d742ca964715eea2270360f0b7009635a6e95811f6d358b0b6cfa54176bcd5b3c6ab2ee6e6a78230868c0ccc068a447f8685499f76656f069661625106580f12e64e5d3fe612f8797612d65e95e2d25a05e0cd01e5d64a9a35c41d1375a10ffa9
  | 6, 2 => 0xff7095adfed3f6a6fe7751eefdae844bfc9ed519f6f17f3ef6cc92e6f6caf327f4d0a05af3c29820f2e97e2df015c0a3ef260538ee9aa00feca06fdbeba8ba2ce7ac0757e704dad0e508611de4860fe5e409b9d0e31fefe5e196985bdf4548b4dee1cfa0de5f0a98de5d6bf5dde97a67dca80cbfd9f51cdad690940ed3498514d12d4ba0d0282cbfcf230553cbd812c9ca7492b3c97b0b97c9439cb4c8d88206c8d13379c5d58db3c405e489c2dbc266c259b364c1ae28ecc11e2c06c058d8c1c001035dbe7766dab979953db96108cfb70d79bdb53846e3b3149fb2b2ce60c4b1c02771b1639877adf4fb33ac69cf24aab56445a9c8a5b4a67a2001
  | 7, 0 => 0xc51f0e90c3a54940bf9682a0bda75390b6c7e5f0af0cca80a91bd830a8a9ccb0a6e173a0a5779500a448bfe0a43a2c80a35e04f0a15f3e709fcc31209e0a58f09c35263098f4acd09768e8d0975d7d20959526e09380fd40909518d08d2564308c240fe0897378e0891d3ec084f216b0845c539079d593f075b23c2072f7f9a06eb86ba06eb5efe06ea8bbd06931115067fba65067f07280679547206702c4b065e0f1505cdeae705a4cc090562d82e054c2f7504cf7e7604c274a2045ad5920313303703037fac02f837d302d6b59702c3a51a02451e7e0230888001c8edaf01c0a2e7019d61e4017362d000e7463600e3454100c659e60083a7650076f4bb
  | 7, 1 => 0x174672a6173fb09716fa15e016f9ee2416f4d72516db87d5168b241c166030cc165ad6cc163e723d162e6cfb160187df15d145f615809823150e0c8d14fe3c5e146ac20b1447746a14415da41414971e13fc81bd1385109f137d159a1360813613593a4e134c178f134094ce133976fa1338119412b5d2ba12373fbc122a5076120d0f3e11cf74ed11925abc1129b4bb11279cb410ff58311090d493108117201066cc861023f01b1023c85f0fd04d310f8507840f22631f0f1efc4f0f1780f20efe9d130eec12af0ed0b87e0e7231730e2f667c0e150fb00e07e7d70df55ab60d933ef30d5877940d3580300d03cc140cdaac260cd582ae0cd142340ca67d53
  | 7, 2 => 0x2174f911216ea09e20d44a1520cf6a4720b904b820a9d5a3208e22142078754520784d89207819f8205f05c3205b4efb205258932014f6c61f989a2d1f951b0b1f83d1e61f732c101f60509a1f5c86281f545e271f53d4e01f48da541f39f1401ebe1cea1e99ebb21e99c3001e164d8a1d4d007f1d2f111f1cfaceec1cf51ab41cd9d5571cbc460c1cb7cc3f1caf01861cad04911c9ac4421c60800f1c1b4f211c0afee41bf5e1041bbca6341baa94c31b6db82a1b61e0a31ad303bf1ac3bdb21aa030a61a64ce491a1c587a19f6988819edad7f19cfb57319a37236193520121931313f191b9f8b19011df918fa936918de6b0e1837f0ce178e88c9174d7911
  | 7, 3 => 0x2b57f9062b57d14a2ae907422a9d14172a994cca2a6e6cd02a6230c02a5c92ff2a23f4e029e4108d29e3487529872c71293bf0c2291c0d9829018c1128e7344628e4f5a428c747de28c575b728a985ec2899f5ac28727a44285c4dd9282aaa3b2829122c27fca41c27e6dd35279510072757f5d6274327e32709a5b42700756226bde4b626b8d8fd268b5817267858ab266ebc602604191425dedf742557a55d254d36b025444ead252081eb2504c39c24a7126b2449b05c241e76af240b6d2023f4142323daaaca23d89a0723bcf686233bb589231151c222ee679722bfdaee22776461226f8be6226d897322508b89225040322239875a221de1df21af3d44
  | 7, 4 => 0x338cd1a73352c396331534613300750432c06a0632988ce5328181fc325712c73235ea0d31fa49f931ddb2e431d426d331d099fe31cb1f3231b1172131aae3a531400f6731081e6730f8a76830e893b330e7574830c1874830be633530bb44653096061d307ed4c730298b25300dcf042fce003c2fc5c9d62fc3c1782f96fda92f547a8d2f3605002f2ce4cc2f2b60ce2ef0477e2ec2fd5d2ea2529b2e30869a2e2d98992e2af0ab2e1cd4c82e1b1a982df7d7e62dd1e7c02d6bd8602d2d646f2d13142b2d054bb12cdd6e902cd3970b2cd197e92cc663a72c5edd722c4f33532c46766c2c09cb8b2bb5200b2ba205482b92157d2b87e9732b743f682b6f5f9a
  | 7, 5 => 0x3da1925e3d7c85913d6d90453d46296d3d306db33d2edc593cf239d73cdabede3cd1237f3c766e513c58ab683c510c743c1464d73c0b48e53bdd40a63bac22e33b989cbb3b7d12d03b5e58883b161c453ae7903a3adfe3693ab1f0823a6dfa2b3a6769953a3fb75d3a36f2fc39c0a70439b52a9d39a231d3399419c3395d73d2390fc926390150a338fe333738a299ca389862be3881096a38087fa737dc438737ccf3823798d13937754f5e36ae2358367e9fd2366f70bd365c1b03364a8554361b784d35fecd0835f7c69d35c8ed593588fc953582d5673580e82b3524c51435001e8d34c9ae9d34b92a0c347febe23413512933d34bc133a6d63133a2557d
  | 7, 6 => 0x4819e6114800850a47bfe51347be38d747abc88e478518f74776b23b472c79c246fa7c9546dbfe3246ccef2a46aed444466fb4c24653db0b464014534634331746064759459b6cdd45553f884546a41044b5fb63449aec0f44902830446036eb44557dd6444227264434ab2043f8f18043f0fb04438943f4434e2aa442d14849428bfec1428814b94286ca78427d6d004234e40241ff68cf41fd432741f503d841ee1c4e41c9faa241c2214a41665d3f413e9ec74128b85840b0f8cf4062af31405f465d40383abf3fe620f33f66c3a93f521db63f3f760b3f0ca2f23f0028873ea0d5ee3e9e3d9f3e5d2e753e466f023e22b2093e0eeced3dbcd7213db4bf58
  | 7, 7 => 0x513ee176512b010a5127d96850705f924fad27fb4fa81e234f7935564f475a144f3dc68f4f30de944edfaee24edadf1c4ec64ed34eb2eadb4e72a07e4e7144f74e2939474e0cadc64deb8f024d974eeb4d66e6e34cdeec904cafc42b4ca055284c940c4e4c63f2f74c37c6724c2ad3174bef3d264bd606374bc468224bad496e4b96cca04b526d134b4d97c54b4903c74afb74aa4af7ca634af492384add0e754ada54534ac5b9a74a9105ab4a79b4534a476bf94a1c8d4e4a1c659249ddea4d49dd75b74991c11b4982a83a497a9c3e4966a7df496638ed494dc8ea494aa0a1491384b748eba98648d1af4748c54aa348c3ef1c48a6ca16489aa3a848471d16
  | 7, 8 => 0x5b5bdba75b4b4ee95adb56825aaf4dde5a9eb6445a9addfb5a9269665a82492a5a7aa1765a5319465a25d20559e4753359ddbbe259c5b10e59b07fd259af49fa599137605971058e596bc94359328e735913de89586b5a9a5795859a577cac4657211ea656f9ffcb56cf2e8f56a319c9569187ca56832d615675fb8a564a2530563011c755e5f96d55cf1240555573fe5546cdd95533c8e45527a68754ff352254ff0d6654f92f2554c5c3a154bc82a154bc5ae5547a41505476faa35473a4ae54323c2254096d6653e2c529536ed50f531112bd530a146a52f9014652f4068052ea7c5952bede4352bb119b526d246d525274c651aa5b7b5171bdfd5149e0dc
  | 7, 9 => 0x670bb15e66fe5d8366d4b9cc6689b49f665459e0663d16a966366cee661f6e2b65a3f96a658cbf66653b971b64e7d4c564e4a61b64cc8446647e4f74641ece3e63f7f80763d7187c63bab28b638adff963686534630f96c562fa3f2962aa457762750143623532806212ade961f6d1f961c4ca0961509309614341506105ed1760ad96c6603d677f6024a0b25fe8db155f57bf115f4037585ed797795ec9c80b5ea479365e7a70745e0501665e040a535dd1373a5da43b845d94d62e5d81b6995d78e3785d6411ef5d5b06ee5d0687fb5c6626a65c64ed535c5e68305c5e381e5c497c1e5c09abb45c071ca95bf9ce315be9bf4c5be1c1aa5bc1c96e5b72c709
  | 7, 10 => 0x70e52afe709007b3708c04e0706e7105705baf727047e4447043eebd7029b86d7001187e6fd435046fc74e8e6f6e1e206f61bd9c6f4873c36f0d31046ee49ddb6ece9a516ecb3e656e295eb96e0f47026e0bee5c6dff6f096def1a866dc9ac696d9f73646cf2dada6cf2899a6cec92016c99d2e26c64bf5c6c27a52b6c183ada6c0254856bdbbe3f6ba380d86b828e3b6b7f01cc6b68de716b47c2456b2975c86af397156aef6af06adc270e6ab8e6676aa1c1416a7750716a5d6d8d6a1c891469fa57be69d90e1a69cc241969bc5eab69a0eef069214476691a65c7691a3e0b69031bbb6884795d68631a7e6861f127682b067e67d818ff67cdcc3e67479495
  | 7, 11 => 0x7c0960437b92d5907b6994847b63ff1f7b4e4f277b4e07a07b4684477b3f20127b2ffd067b2cdee67b0f8c157b0d64677ac5a4297abdbb327a9af9cf7a9013887a1d945f7a1226477994591679804da5797f6d95796e8fa478e6336778c5b323788f0fd9783066ec77dab3ce777d8509774daf857713c9a176f61fc276de935b76cf6a3a768628ac765476527643762b763e52c07603029975ae762f75ab53c275969a3f759330d275904a58758f6043758df98c758401bd75524612754a326c7516bf66750eb97874ffc07c74bdfad974aa8db57497e3b5747e6c5c743ee0ce73c139c973b3646573803e2a733343767318b35071d4fb0671bb6861713c407e
  | 7, 12 => 0x85caad4c85bd0555858a4b9185325e86851d46a484948c63848f9194847892e48469c0f984554d61842ce847841c76e083fff40483d55b4e83c1538f83bda70983b3d10983a1def08395fa12834dc40282f8317e82bc8c4f82af60f18269d182822613d1821a693f81fd568a81fbde87817ed1328168d1ec816145a28159c9f0814e4b0480fed93180b9fb4580b9885780b06233809a223980761e00803e2e71802f8b5e800721cb7fcaea3a7f7740317f05c65f7eeebb767eeb25197ecb9a337ebd748f7eb5b3787e61588b7e3cba347e36f1407e0ebedd7e0913087dd476297dd0fff87d033f977d01e2cc7d0061bb7ccf0fb37caaac687c27f26a7c0fb8a4
  | 7, 13 => 0x8fe4f7088fd751e68fc3ac9c8f9568fc8f8fbb278f3b64ba8ef542b48ef38f198ee76eb08ec594d28e727eb78df3f5888deb1aab8de4625f8da15e9c8d4c72af8d44168d8d391bff8d31ab898d1a424e8cd964bb8cb3aece8c9d4bdd8c8f94688c4661908b9dc2248b313f378b1613538ad8f9228ac96ee18ab5742a8aa4cf7d8aa159518a75888289f3052f89da4aa7896d434e8959ec9e890b5787890870db88dc4f8288beec0688ba372488afa992884a06e7881bae09880948ff87f8a54687ef607b87e64047878a31d4875bae168754b390874d449f8739ef8786fba0df86e9adc286d5f17886d4761386953e18868e9052868b433b867f2035860989d7
  | 7, 14 => 0x9b0d9c679afabf3e9a9a9c9d9a8db0ae9a552cae9a3e72399a1ae87b99ffa31e99f0740999e74dce99d4481999d4205d99beb85e999572f6996a544a993a6305991a769d98c009e398980c91983266ba97ed280797b63d41979656a29787e5309757991a9753a421974862259725890997202e20971b8fdd971a6f7596c8486896c49876967ac863965f42d89642195196416d5295d1348a95519d4a94b45690946fe80a9451ff05940c91f193f2527193da54a19248a43491f4a8e391c827d091bbdcff91b3dd8a918535209163212f914b90ad911ea9a89113a2ba9110daea90faa97290f27a009094177790864efd90662afa90274c78900cdf748ff1716e
  | 7, 15 => 0xa6f4aca9a6d67604a6c46e54a6b3d68ea651fbc7a620425ea5fb676fa5eb437ea5b7b460a5b70c88a5079c5ca4d55030a4baddcea454e127a450281ba44f2b4aa40fe6ada3fbf24ea3c60b20a37e26e0a3673945a3248fb8a3120dc9a2feb719a2fbb8eea2d4b0bba2cdcad7a2c013dda2b7fc6fa20951b7a1f05e96a13bc272a12ecd69a0c97d86a02c1f6aa00816c69f774de49f6208409f3ab2489f25729f9ef5815a9e6d2d9b9e54c8589e40d3f99e31c7ae9dfe9e7c9dede79d9d1ccf2c9d1992669d12b76f9cf0eb489cc42ee09cbc98229c8707669c8253ef9c5cfa4a9c542b6c9c084eca9be15a4e9bab27c59b7673659b11dea19b0f5f309b0e5f31
  | 7, 16 => 0xb111bd77b0fc4020b0e19e3db0d173beb07fffe4b03607c1aff5525cafdf39f1afa095e0af9c5338af750a15af58abbfaf4ae345af30a67baec5fbf8aeb1f0d4ae999dc1ae8f5244ae46bcf3ae322b3fae320383ae1e1c33adc55c51adc0bf04ad88917cad87244fad5428b2ad06c62face5c93aacd7753bac9d4b7eac65e7a8ac5bd2c7ac52b293ac2beac3ac1622fbabc4f88babb18747aba17a17ab40e85fab267fe8aafa63baaaf7b587aad7c162aaab4b85aa1d5a1caa0b4670a9f41e6da9e134e3a9daa79ba99d8d6aa93de178a92f994aa8dbced6a89e93cfa88a8f0ba84df81ca82e5aaba82b1c4ca8093000a7c9973aa78d31b9a74ba7daa72a4aaa
  | 7, 17 => 0xbdd6c696bda6d551bd8f8998bd816734bd482c64bd3c256ebcb12837bcafb1cdbc7dc022bc21c0afbc1796e1bbd88bbfbbc40b66bb5b3ba3bb46e837bb34bab4baa00935ba7e2584ba282891b966b376b91b8eaeb8d1f8d6b8c43766b8b50851b89a4bd5b894dea5b846c6edb7fd40e1b7d46b43b7ae08a2b7a1f54db792de14b777c4cfb732f888b72f2cf1b6b87180b6925245b67ec999b678c9cab626b41db5f12616b5a4d64fb55bb435b53ff1cab530286ab5179399b506019ab43b05b8b4163192b3791294b378ead8b36dc083b335e757b2df2d80b2de4f3db2c32d25b2b322e4b2754e97b26e81a5b2115aa0b21132e4b1d82ae6b17be717b151df95
  | 7, 18 => 0xc89102e4c871f6cbc861f688c85513e3c8341cbfc7d6f5bac7d6cdfec7adb006c7ac598cc70134b2c6f5f05bc6b48785c69f804ec68757acc639282cc61e73d1c5f8d7a5c5c6048cc5baed76c576bcddc56630fac55a2346c5464492c537b917c506b13dc5054226c4ffd09cc4d19655c4a55fa2c45af3f8c43be9b6c42598aac3b68ee5c3a8c66bc30d82cdc2e14f3fc2d5e48fc2c13aa4c2ad4645c2ac51bfc2a846c5c217ba22c1ef4465c1e6d52bc1dcdf04c1bd966dc19d0f9bc19019f2c18604b2c1609695c1275bc5c0e461f9c07bc497c05b6139c047c27ec033dd35bf9f4a40bf9a88d3bf7ad17dbf6b2baebe86551cbe4ffcfabe388ac1bdfb7090
  | 7, 19 => 0xd2218c4dd1d313d4d1bba3cbd1b51155d1b12bfdd1a91410d0e5cc5ed0a2f2ecd0563805d0298d22d02833bad01cb6e7d0070b00cffa1899cfcce651cfb91ec9cfa4cb5dcf92f234cf8fac33cf8088dccf1008b0cf007eb0ced644e2ce8fa418ce860bb7ce568438ce53fe48ce4ff5bace4da72fce48aed4ce474e05ce143b7dce09ffb6cddc2cc9cdd53e1bcdd1fc9ccd955fcccd88a925cd679067cd1e72efcd0b513bcccb1e18cc5c9d4fcc25bdf9cc0e4df0cc057ca9cbedf5bbcbbc089fcbb81a26cb214f4fcb159846caeb4cdeca8cb4aaca3f3f93ca3e3972ca272c69ca057ca7c9f7080bc9bc49cfc963e4c0c952a32ec945605bc90df1b9c8bc9a67
  | 7, 20 => 0xdae8fa02dad3b4f7daa84752da9c6c3ada8e754bda89dfb6da4d867dda222d67da208f12da17b84ad9ec8cf9d9c529f5d98405e5d969bdaed93f7461d92f797bd9245769d8c02ba6d82b1f97d8034276d7c20fdfd7b2e0cad7adcf63d7885f1bd7547389d74b9fccd72631afd711f0bfd70c6e5bd70b5b35d70669b1d6ecf6dfd6e6c563d6899badd65b3f0fd633f60ad600bbaed5c22955d59440b6d500061ed4fca1f7d4a68fd9d4a27a0dd45d71fcd44bf036d44b26c6d43cf9f3d40d082cd40b140fd403da13d3fd3a5bd3e17c61d3c8e790d3b75591d3a750bdd3a72901d3984e2ad3498514d3140a0bd2fd7436d2c617f7d27dc9bcd276c351d240b5b8
  | 7, 21 => 0xe5d3c32de5cf861ae5a5692ce592816be58477b0e550d445e53031e4e4fa7372e4cb9d88e4a125cde4860fe5e485ba91e3d9d697e35a96c8e2e37376e2e25028e2a5312be2a2270fe29b2344e267e2dce2269ec9e223b97fe2134819e21090ece20e9720e1d46842e1a61f3ee185ceece13cfe9de123dac1e08e32fbe03b31cce02ea024e0277a65dfe566cfdfdd4bbcdfc005fcdf2f56a6df0df2f6df0681a5deea97d0dedfcd84dedefa8ade635fcdde3f65c5de1a2cf5ddbaeedddda7b50cdd99ddf7dd8c6fafdd35b4f6dd191330dd0386cadd0150f1dc9f5b07dc6b6999dc40dd8fdc02a276dbef145fdbbe72bfdb8b9fa6db57c61adb33a2eadb2f55cd
  | 7, 22 => 0xef42f165ef237065ef189e53ef03871eeeb109caee5d5774ee5c41c7ee587d50edb65947edb1d2a7ed8889f2ed36b700ed306d9fed0991efed07d82fecfa02cbecf1a046ecd489f7ec0929b4ebfa5a3aebf02b58ebcdba36ebc656c8ebb32479eba62559eb951f24eb5f082aeb59dbd0eb4bb17aeaca10f1eab159a1ea86bbddea724ce4ea151f54e9d2a346e9c7d1f7e98a8d23e97b99cce963a711e95de944e9109f27e903b3efe9035520e8f0a037e8ba2248e8a85c02e892bc86e84f7ceae81538b7e7ff7344e7f9ecdfe7e1bd1ee7d97a98e7ce666ee776c717e74256dbe6d22a40e6bc9ed9e69c1567e668c321e62ddff3e602ac70e5fe8281e5eb0704
  | 7, 23 => 0xfacff10dfaa06856fa57b742f9ff19d6f9d88315f9c1622cf9b12052f992519bf973ffa9f9573119f94dc031f905cab7f874c9fbf8718d19f85763bff8489a2df7f40dc3f7aedcd5f6d24ef4f6819ca5f6787feaf66daf89f6103414f60933aef5e3b212f59009adf57c2ad2f55daa45f55cc17ef55246cef51d45bdf50333f7f4d7cffaf4d3bca8f4d0a05af4a87c20f4959a9af494a606f48dc47df4737d4cf3e928d1f3b2c976f3667e36f335e1abf2d47587f2c921e4f2bc6806f2b52e0af28da394f28d7bd8f264f621f1d8c3c8f1b5788ff19ff405f0c94cbff0b3b958f0b138d6f0af8180f0980234f0692bc8f05a6807f040f900efd02737ef713e0f
  | 7, 24 => 0xfff8423cffd52eb8ffcfb59fff797c13ff487173ff27f417fe8e9fb3fe36e6a3fdf5f7c2fdaf2c18fd9c6aa0fd7f85defd4ed7b7fd3d3e3efd0886c5fce2295cfcc17a59fc845898fc821ce0fc64b55cfc5978d2fc098cb2fbdf11d5fbc60cf5fbc5e539fb86f4e9fb6fff00fb694212fb626c70fb2c27e1fb0291e7fae01976
  | 8, 0 => 0xca67d530c96cc030c8c6ab90c773f860c5d09e50c51f0e90bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a165c0409de22d109d68ccf09b19a350958a75709362f25090539cd08f35af207db97c807c4f17b078c2302072f7f9a0703f3cf06eb5efe06d9ccff069910f8068a02260650719205dedabf0542e9eb05133d1404e2615e04c063540449746d0428183103b7b653039fa6b5030b9f2e02c61e3b02b569a2029f3d030286ed470225911702211b0c0207384501dbcf080177affb01701e9d012c9525012c772401203cb5011ae94c00ebb03300ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1a9c5f011a69146e1a64ce491a512f1a1a0a904719cec22119adf713194af0fa191da05119056fde18d249fc18734bb317beeb92175364fb168f19c1165c07191634e8be15ecdf7b158a5a4a1526407d1519c45214e4c6381472a59a143b447a13e03d4013d5d67113b9b29913b0aa6913a62290137f559c13741cbf13172ba712f6841612d340b412afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc10fb98ac10cf47f71023c85f100673930fe2df3e0fd78a7a0fc3b1df0f6354fd0f0eb80d0ebf39420ea2ab780e1b74d10e0815b50df8ccb50dcb36fc0dadfa5a0dac57240d82bce40d3268a60d1f0d050cd5cba3
  | 8, 2 => 0x294880552946da27292cd5a028e43b1e28d33cda28c93b4a27b71d742795f4ba2770017726404a90263c19f42629e4ba2617efd52603f20d25dedf7425d7a578254a64ef252c39f925050bbd24582c842406283b23c8f7f1237cdf7522fecb4122a83ace227957f722643afd224ab55921fceae3211ed87820e76f1520d44a15209f6777207588742073dbac20413c61202a4f9d201c7a391fdf7d941f6c42e51f598dcd1f233dd11f1de2f31dedaf2f1d29cf891d2594431d12c60c1cf51ab41cca14431cb620801cad04911c92f1f71c60800f1c4f9d401c4f95081c429a3b1bfa5e071bcad3701b7a5e6c1b5837d81b37b0251b23c1681afe2ed51ac0a687
  | 8, 3 => 0x36b8da2f36703f8936650291360b263135d682b23532c137351f28e73517af4534f241283415ef493380ffa7333debc032ffd8c232f7a62632ebe777326090e2321af59831e4c1ee31b1172131a90883316461b0315b8c383157935130f8a76830ef0df930be63352fed1c872efa42272ee480802ed6cecf2ecb0af82ecb07db2eaf12402e8161812e5ad0f42e4d59812e1d54c32dc2dfc42d9095e52d85324f2d3e919c2d194d4a2cfa0dc62cf9bc572c70379f2c6412602c54b4db2c07c3d52b7606152b57d14a2b1fd4852adb030f2a92cbe42a709c152a6571862a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb2993b03c2977ee9b
  | 8, 4 => 0x4328eb01431145a44273a13c426ce2424210a9cf41f8ce1441f729fd41bedf3841a5e610416b83fa4162137641579f7d4129e34b41082a1640fbaa5140bb7374404f1c0b404bf1993ff68f7c3fa2db913f6bf1183f3c68383ee651823edd560d3eaffdf93ea9d6383e95daab3e70b6583dd5d1c13dc259163d79f0be3d5b38783d421e443d4090303c82caf53c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b5e58883ac240543a9af68e3a93fdb63a5d6d8d39b9f00639b5888339a231d3399a377a3958a0f3394fb8b4394f0793392da8b6392c4c5d38e1339038b59803386f3fd63842a06a37db8c59379bce5137933a5537839df33758d8c136c21e23
  | 8, 5 => 0x52bb119b5288adbf5259d3f651fdb13b51e8ca4851b693ab5169f3c25146eedb50af687a4fd860234fb656414f82f77d4f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984dc8e0544d8b8bdc4d654bd94d1f0d0a4c976bcf4c5ed48b4c197ce34beff0934b9cd3284b8bd0864b7de2204a3e12424a1c8d4e4a1c65924982a83a4979bcf248c49ed0488128734875c71448729a874824f9f147f169e847e2139747aeab8247aa8650479eb2bf4763d512475dbbe84747e7a84729fcca4719203d46a7880d467d24f3466ebc01465f8381462e36a1460f7327455186bb454ab35b451c491b44fac76444cc331244a1f912440ef93743ce3f7143cc6717438943f4
  | 8, 6 => 0x616e6cfb615fcb716145551e61437d3a611f4c9560de9ed75fe8db155faa0f485f42f66a5f2c42f95f0070025ed814615ed797795ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e39d9dc5e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5e68305c4f4d0e5c2d37a15c09abb45be9bf4c5bc117205b642e405b104e755ad971495abc8ed05ab1743c5a7855765a718fc25a659f515a3189ca5a22ecd058d9d41758afec955843cc14582b812f57a264895709eed656f6dacc56e8bb2356cab3625648323b55802c59555817c954faa4b654c439e75497707f547a381d53af9a6d53a138d5536d36bc52f4ce4052d9dbb352c74340
  | 8, 7 => 0x6ce1db266ccba2d86ca5b7746c9dac1a6c7230226c6fb5386c3fb0cc6c3d4dd16c2af9786c21c35c6be59fe46bdfc9916ba380d86ba28d866b6945db6aef6af06aad1ab56aa615616a49ed7c69a020e96990f250698745fb696c7d4d69214476691a3e0b6905f1de68cac957686b79bd67fd978d67c383356789331867372ecf670c27f966ef426166a00faf668492776633c4bb661c891c65b7cff065a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185649c97a1648b31c7642c250c640b0b2163edca6b63e72fb763e0daa363c0dad3632cf898630cd1b062fb681962e4a8246256236e623d59bb61da8d7c61c4ca0961aab76f619d587e
  | 8, 8 => 0x7a7d51517a73dcc57a72d5957a4f05177a4a86af79fe75a079eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe887761408c775fe21d771805597703944876f5200b768084537610422375ae762f75a33844757c98e975799391756a51b375460ab47506df3b74a1af3c744b2fc67433b9e773f2d57473effae773d6544573c806ee739aba4d72f0848b7261ed79723112c2722f1a6071ed8a39718bd788716e180b7168e670712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26fe72bac6fe334a96fbcfbd86efb5b9c6ece9a516ecbe70b6e9f6f316e80cff66def1a866ddf9bf86ddf391b6dc9ac696d9071996d7021b1
  | 8, 9 => 0x86f6d099869920c386870b918679d8ee863e8dca8635074885e9baae8595705b85618e7785096e7584a4eb098494356b848e733984833e2e846c584a845f52cd84554d61843c7a358379858d834f78638319792382912c538269d1828245fc6c81fd568a81a96b4a81825f1680f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677f07cb617ee6df907eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17dc5044a7dbe67387d6c23487cc55b347c64df8a7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d4
  | 8, 10 => 0x9832770f980b9786974b55c3971b78fa971a6f75971576b396bfd52d9625d4d495f6170295ccbce595beaa3695b9b4539579d74f9575775e95244d06943c37c093ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e76916cbbed913ca0a890bdf75290bb5efa9089b0019016997d8fd5b8278f7e85b78f76f72b8f0439188ebcd71a8d8d8c8c8d7d2b808d7050208cf9d90f8cf5db518cb3aece8ca426748ca08ee28bfe1f158bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38addefd28abc432d8a80765f8a59084f896c9c9e891d8b73890870db88e39233887fc3178836d17687d44ae6879cb8be878f7c008754b390873abcfc873a7812
  | 8, 11 => 0xa7d6ccb2a7b45779a787170ba7451c10a7325707a729c84aa707e295a6cdad9ba6c36e48a69ea38aa693bdeea641cd3da6132c8fa5b90342a5979a20a54897d8a51d260fa4dddfcfa4b1058ea4219285a3bc95ada37e26e0a35d48d6a2dc573ea22ad984a1f93924a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f7083209f665d639f3ab2489e9534d49e6b37349e3da5289e2ebeaa9dfe9e7c9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79d1ccf2c9cc887c49cc2dcc39c702a6a9af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f9958e45c98a02c33988a940b9856c76d
  | 8, 12 => 0xb6b87180b6ad522db64ac61eb5f3d32ab54ee1f2b5416367b523ad4db4b78cccb3a73663b398956eb36f1e86b359fd8cb3294770b30751c1b2eae545b2840b19b270e6dfb21132e4b1835a13b12b8a76b110a28cb0def860b0ba412eafe6373aafb0ccd5af3dcd76aedf1bd4aea6f46eae9a4c6fae320383ae13f666adeac070adbaaf93adb40031ad59fbe6ad3efc7bac905a35ac857047ac6a2aeaac4113c9ac0707d9ac040c56ac03c689abb18747aba938e9aba72f48ab8343f3ab623f55ab5143c1ab31a285aaab0016aa9ffc77aa913bfaaa83b7faa9dcb0daa9b5990ba990779ba9167427a90a9eb1a8cdcb30a854886da850758ba8249728a7d86a90
  | 8, 13 => 0xc397ce49c35c2706c31a71ffc2f82f95c2935bcdc25b793ec24a4dcbc217ba22c1d0a481c1c961a3c1c7c6d9c1a17268c0b1d38bc068b8e9c05ae385c01f313fc007f3c7bffa6377bf043721be9151c1be46a967be3cff8dbe388ac1be351768be33af47be137c31bdfb7090bdadf2e6bd930d4dbd919daabd29a123bceb6dddbca839f7bca76cc7bc99bf6dbc61b383bc25a7b5bc234ea6bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9a197a3b94a71c2b917cd8fb91526ddb8df7cc3b8acea46b8aa9a25b8a6039ab873dd03b7f3667ab77b7096b777c4cfb764c07bb7304f88b6ec6992b6e81122b6e1f9a3b6c6f64c
  | 8, 14 => 0xd170931fd136118ed134612bd0cad57cd0a58c92d0a04b2cd00e7b05cfe6e6c3cfe6bf07cfa4cb5dcf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd9824e8cd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77cce12fccccaea0ebcbc2a3a1cb9ed109cb644391cb56f0a8cb4cccc0cb10881bcb0bf4d2caea6e3dcaa8a944ca247a61c9dc7472c96f945ec963e4c0c95ae30ec949d226c8b37184c88e04d1c87414b8c8056c20c7d6cdfec7a1eb60c78ef939c77f12c8c74fc98cc749d4ecc665ab70c65c11b6c6160ec4c5abd254c57e8c6bc56e85b2c567de5cc4fea445c4c3a943c42f1e97c401c7bcc3c94e1ec3b68ee5c3a8c66bc39c7c4b
  | 8, 15 => 0xdfed4645df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536de635fcdde2301cdde1a2cf5ddcd7784dd836026dd55e609dd32efe1dd2676c2dcdb46dbdcae7700dc3c4b8bdbed03a1db9cc1d4db22e5a3db1f1e4fdb1011a3da67937eda3e4308da3bba91d9d7a6ccd9d02d79d980a4dad96314cbd92f797bd90dbaecd8bf007fd8a058a1d866e599d7dd553cd7a8729ed76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd66298f4d64c5e49d5f04245d5a17579d5785759d56e1b5dd54d50f2d5489e97d513ef94d46d5c29d422d79ed4029aa7d3360f72d3261dd9d303e22ad2ef6187d292fa8ed220727dd2093797d18f0176
  | 8, 16 => 0xeee682d4ee9ef714ee573222ee18f3a5ed4cb68cec4d3744ec49cb77ec06ed34ec02065ceb9a0147eb94363ceb6e52dfeb693e5be9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae86d6cd7e86b9dcae815afe5e81538b7e7b46f4be7ab06f8e7a23e5ee7919837e7529919e7484ecae6c9add1e6b6c017e65117a9e646e807e62d067de60659a2e605e7c2e5e6e061e5b9d19ce5b3348ae5439b84e52a3fb8e4f1973be4ee52bee48b24f7e3db6be9e39c45fae38914cee2b31bb3e2699555e267e2dce231d891e1e9a166e1daa23be1b418c1e19a597ce174a1bfe1693461e145aa89e08c5b21e05891e7e052c65fe02ff8c6dffc3c88dff6d8e6
  | 8, 17 => 0xfbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb615ed6fb443382faea3f8cfa7fc083fa61561cfa3b72c5fa15893bf9305a69f9073b8ff886cad6f83aaf27f8213c27f7f40dc3f7e6f7f4f7705476f6ba45b7f6b1a46cf65a6128f649ea54f61bebd9f5fca222f5e3b212f5d284e5f5cfbdb3f589f083f52ca743f50052a3f4ea3e47f4d26aa8f4a87c20f4a756a7f498f3c6f43ab31cf42190f3f3f7ad9df37db4a2f2d80fa1f2d2750bf29d48ebf2806609f2721ab8f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0f93e04f0e506c5f0c94cbff0af7675f09436ceefced22eef8f5aa1ef83ac5cef7f5168ef602a22ef56e089ef463ff4eeeb9deb
  | 8, 18 => 0xffdc5800ff8a339aff42f187ff350b83ff27f417ff26a433ff1600c5feda9194feb4916afea82cddfe27bbcafe1aa226fe02d276fdcbb131fdaf2c18fdae81a5fd95197efd6648a9fcfd74c7fc959272fc566e63fc53be82fc519ce6fc481500fbdf11d5fbd7cab9
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56e80cff66aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d4f82f77d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378515d59321158a5a4a13753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccffffffffffffffffaa00aa00aa00aa00ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fffffffffffffffffa00aa00fa00aa00fffffffffffffffff0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00fc00fc00fc00fc00fc00fc00fc00fc00eac0eac0eac0eac0eac0eac0eac0eac0ffffffffffffffff0000000000000000ffffffffffff0000ffffffff00000000ff000000ff000000ff000000ff000000ffff0000ffff0000ff000000ff000000
  | 0, 2 => 0x3333333333333333ffffffffffffffffff000000ff000000ff00ff00ff00ff00ff00ff00ff00ff0000000000ffffffff00000000ffffffffff00ff00ff00ff00f000f000f000f000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffaa0000ffaa0000
  | 0, 3 => 0xccccccccccccccccccccc0c0ccccc0c0ffffffffffffffffaaaaaaaaaaaaaaaaff00ff0000ff00ffff00ff0000ff00fffffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffff00ffffff00aaaaaa00aaaaaa00ffffffffffffffffff00ff00ff00ff00ffffffffffffffffc8c8c8c8c8c8c8c80ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 4 => 0xf000f000f000f000f000f000f000f000fffffffffffffffff000f000f000f000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa000033333333333333333333333333333333000000000000000000ff00ff00ff00ffffff0000ffff0000f0f00000f0f00000
  | 0, 5 => 0x88888888888888888888888888888888ffccffccffccffccffccffccffccffccffffffffffffffffcc00cc00cc00cc00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000cccc0000cccc0000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffff0000ffff0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 6 => 0xff00ff00ff00ff00ff00ff00ff00fff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff00000000ffff0000ffff00000000000000005555555555555555aa55aa55aa55aa55aa55aa55aa55aa55ffffffff00000000eeeeeeee00000000
  | 0, 7 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0cccccccc00000000cccccccc00000000ffffffffccccccccaaaaaaaa888888880000ffff0000ffff0000ffff0000fffffa00aa00fa00aa00fa00aa00fa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 8 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00ffffaa00ffffaa00aa00aa00aa00aa00fff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccccccccccc88888888ffffffff00000000aaaaaaaa00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccccccc8888888888888888ffccffccffccffcccccccccccccccccc
  | 0, 9 => 0xaaaaaaaa55555555aaaaaaaa55555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffff8888888888888888ff00ff00ff00ff00fa00aa00fa00aa00f00ff00ff00ff00ff00ff00ff00ff00fffffccccffffccccf0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc00000000ffff0000ffff00ffffff00ffffff
  | 0, 10 => 0xaaaa0000aaaa0000aaaa0000aaaa0000fa00fa00fa00fa00fa00fa00fa00fa00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000ff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0fffaaffaaffaaffaaffaaffaaffaaffaaff00aa00ff00aa00fa00aa00fa00aa00
  | 0, 11 => 0xf0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0ccccc0c0ccccc0c00000ffffffff00000000ffffffff0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005ff55ff05ff55ff05ff55ff05ff55ffffffffffffffffff00ff00ff00ff00ffffffaaaaffffaaaaff00aa00ff00aa00
  | 0, 12 => 0xaaaaaaaaaaaaaaaa8888888888888888eecceecceecceeccaa00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0cccc3333cccc3333cccc3333cccc3333fa00fa00fa00fa00fa00aa00fa00aa00f0c0f0c0f000f000f0c0f0c0f000f000fffffffffffffffff0f0f0f0f000f000
  | 0, 13 => 0xffffffffffff00000000000000000000000000000000000055ff55ff55ff55ffffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa555555555555555555555555555555555555555555555555
  | 0, 14 => 0xffffaaaaffff0000ffffaaaaffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffffaaaaaaaa88888888aaaaaaaa88888888aaaaaaaa88888888ffff0000ffff0000000000000000000055ff55ff55ff55ff55ff55ff55ff55fffffffffffffffffff0f0c0c0f0f0c0c0555555555555555555ff55ff55ff55ff
  | 0, 15 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ff00aa00ff00aa00ff00aa00ff00aa00cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffaaaaaaaacccccccc88888888aaaaaaaa00000000aaaaaaaa00000000fafafafafafafafafafafafafafafafaffffffffffffffffa0a0a0a0a0a0a0a0
  | 1, 0 => 0xfaf0faf0faf0faf0aa00aa00aa00aa00cccccccc33333333cccccccc33333333ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fafaaaaafafaaaaafa00aa00fa00aa00fa00ea00fa00ea00fa00ea00fa00ea0099999999999999999999999999999999fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 1 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffcccccccccc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffff0000ffffffffffff000000ffff0000ffff0000ffff0000ffff00cccccccc88888888cccccccc88888888
  | 1, 2 => 0xfffffffffffffffffa00fa00fa00fa0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffaaaaffff0000ff00aa00ff000000ffffffff0000000000000000ffffffffffffccccffffccccccccccccccccccccffffffffffffffffff00aa00ff00aa00
  | 1, 3 => 0xff000000ff000000ff000000ff0000ffffffffccccccccccccccccccccccccf0f0f0f0f0f0f0f00000000000000000ff00ff00ff00ff000000000000000000aaaa5555aaaa5555aaaa5555aaaa5555aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00fffffffffffffffff0000000f0000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 1, 4 => 0xffffccccffff0000ffffccccffff00000f0f0f0f0f0fffff0f0f0f0f0f0fffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffff00ff00aa00aa00aa00aa00aa00aa00cfcfcfcfcccccccccfcfcfcfccccccccff00ff00ff000000ff00ff00ff000000aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff
  | 1, 5 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000fff0fff0fff0fff0ff00ff00ff00ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffaaaaffffaaaa0000000000000000ccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaa
  | 1, 6 => 0xffffffffffffffffffaaffaaffaaffaa55505550555055505550555055505550afafafafafafafaf0f0f0f0f0f0f0f0fffff000000000000ffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaffaaffaaffaaffaaffaaffaaffaaff33333333333300003333333333330000ffffffffffffffffaaaaaaaaaaaa0000
  | 1, 7 => 0xfafafafafafafafaeaeaeaeaeaeaeaeaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0afffffffff0000000fffffffff0000000ffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f00000fffffffff000f000fffffffff000f000f0f0f0f000000000f0f0f0f000000000ffffffffaa00aa00aa00aa00aa00aa00
  | 1, 8 => 0xffffccccffffccccffffccccffffccccfff0fff0fff0fff0aaa0aaa0aaa0aaa0fffffffffffffffffffff0f0fffff0f0ffffffffffffffff3333333333333333ffffffffffffffff000000000000fffffffffffffffffffff0f0f0f0f0f00000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0ccffccffccffccff00ff00ff00ff00ff
  | 1, 9 => 0xffffff00ffffff00ff00ff00ff00ff00ffffffff00000000ffccffcc00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f00000000000000000f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000ffffffff000000000000000000000000
  | 1, 10 => 0xffffff00ffffff00ffffff00ffffff00ffffffff0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccccc0ccc0ccc0ccc0ff00ffffff00ffffff00ff00ff00ff00fffffffff0f00000fffffffff0f00000ffff0000ffff0000fff00000fff00000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 1, 11 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea00ffffff00ffffff00ffffff00ffffffffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0f0f0f0f00000
  | 1, 12 => 0xffff0f0fffff0f0f0f0f0f0f0f0f0f0fcccccccc0c0c0c0ccccccccc0c0c0c0cffffffffffffffffaa88aa88aa88aa88ffff0f0fffff0000ffff0f0fffff0000fffffffffffffffffafafafafafafafaffffffffffffffffffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 13 => 0xf0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccc5555555555555555550055005500550003030303030303033333333333333333ffffaaaaffffaaaafafaaaaafafaaaaaff00ff00f000f000ff00ff00f000f000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffff00000000ffff000000000000
  | 1, 14 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ff33ff33ff33ff33ff00ff00ff00ff0005050505050505050505050505050505cccccccccccc0000cccccccccccc0000aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0af0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffccffccffccffccf0c0f0c0f0c0f0c0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 15 => 0x33333030333330303333303033333030f0f00000ffff0000f0f00000ffff0000eeeeeeeeeeeeeeeeccccccccccccccccffffffffffff0000ffffccccffff0000cccccccccccccccc0000000000000000ff00ff00ff00ff00ff000000ff000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffff00ff00ff000000
  | 2, 0 => 0xffffffffffffffffaaa0aaa0aaa0aaa0fcfcfcfcfcfcfcfccccccccccccccccc00ff00ff00ffffff00ff00ff00fffffffcccccccfcccccccfcccccccfcccccccfe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0ffffffffffff0000ffff0000ffff0000ccccccccddddddddccccccccdddddddd
  | 2, 1 => 0xffffffffffffffff5555555555555555ffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000aa00aa00aa00aa000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f5500550055005500550055005500550011111111111111111111111111111111
  | 2, 2 => 0xffff00000000ffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaa00005555000055550000555500005555f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 2, 3 => 0xffccffccffccffccff00ff00ff00ff00ff00fa00ff00fa00ff00fa00ff00fa00faf0aa00faf0aa00faf0aa00faf0aa0000550055005500555555555555555555ff00aa00ff000000ff00aa00ff00000011111111111111113333333333333333ffffffffffffffffcccccccc88888888ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 4 => 0xcccccccc88008800cccccccc88008800ffffffffff00ff00ff00ff00ff00ff00fafafafafafafafaaaaaaaaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f000005ff05ff05ff05ff05ff05ff05ff05ff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000555500005555555555555555555503030303030303030303030303030303
  | 2, 5 => 0xffff000000000000ffff0000ffffffffffffffffaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0faaa0aaa0aaa0aaa0aa00aa00aa00aa00ffffaa00ffffaa00ffffaa00ffffaa00f0f0f0f0f0000000f0f0f0f0f0000000ff00ff00ff00ffffff00ff00ff00ffff
  | 2, 6 => 0xaaaaaaaaaaaaaaaa0000000000000000ccccccccccccccccc8c8c8c8c8c8c8c8fffffffffffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0f000f000f000f000cccccfcfcccccfcfcccccfcfcccccfcffafafafafafafafac8c8c8c8c8c8c8c8ffffffffffffffffff00ff0000000000ffff0000ffffffffffff0000ffffffff
  | 2, 7 => 0xfcfcccccfcfcccccfcfcccccfcfccccc0fff0fff0fff0fff0fff0fff0fff0fffff000000ffff0000ff000000ffff0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccfffafa0000fafa0000fafa0000fafa0000
  | 2, 8 => 0xff00ff00ff00ff00ff00ff00003333000033330000333300003333ccccffffccccffffccccccccccccccccccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000000000ffff0000ffff0000ffffaa88aa88aa88aa88aa00aa00aa00aa00ffff0000ffff0000ffff00ffffff00ff
  | 2, 9 => 0xff00ffffffffff00ff00ffffffffffff00ff00fc00fc00ff00ff00fc00fc00000055550000ffff000055550000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00ff00ff00f000ff00ff00ff00f000
  | 2, 10 => 0xfafafafafafafafafafaaaaafafaaaaaf0f0c0c0f0f00000f0f0c0c0f0f00000ffffffffffffffffaaaaaa00aaaaaa00ffff0000ffff0000ffff0000ff000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaffffffffffffffffcccccccc00000000ffffffffffff0000ff00ff00ff000000
  | 2, 11 => 0xfafaeaeafafaeaeafafaeaeafafaeaeafff0fff0ff00ff00fff0fff0ff00ff0005050505050505050f0f0f0f0f0f0f0f000f000f000f000f00ff00ff00ff00ff0000ffff0000ffff0000ff000000ff00aaaaaaaaaa00aa00aa00aa00aa00aa00ffffffffffff0000aaaaaaaaaaaa0000000f000f000f000f0f0f0f0f0f0f0f0f
  | 2, 12 => 0xff00ff00ff00ff005500550055005500ffff00ffffff00ff00ff00ff00ff00fff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ee00ee00ee00ee00aa00aa00aa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffffcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdfffffffffffffffffcfcfcfcfcfcfcfc
  | 2, 13 => 0xcccccccccccccccccccccccccc00cc00ffffffffffffffffffffff00ffffff00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000aaaaaaaaaaaaaaaaaa88aa88aa88aa88ffaaffaaffaaffaaff00ff00ff00ff00
  | 2, 14 => 0xfafafafafafafafaf0f0f0f0f0f0f0f000ff00aa00ff00aa00ff00aa00ff00aaff00cc00ff00cc00ff00cc00ff00cc00000000000000000000000000fffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 15 => 0xffffffffff000000ffffffffff00000055555555555500005555555555550000f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555faf0faf0faf0faf0faf0faf0faf0faf000fa00fa00fa00fa00fa00fa00fa00fa
  | 3, 0 => 0xffffffff00000000ff00ff000000000000003333000033333333333333333333ff00ee00ff00ee00ff00ee00ff00ee00ffffffffffffffffccc0ccc0ccc0ccc0f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffff00ffffff0000ffff00ffffff0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff00000000fafafafa00000000
  | 3, 1 => 0xcc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffffffaaaaaaaaff0fff0fff0fff0fff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ffffffff00ff00ff00ff00ff00ff00ff03030303030303030f0f0f0f0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ccccccccfcfcfcfcccccccccfcfcfcfc
  | 3, 2 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f000000000eeeeeeee00000000eeeeeeee00000000000033330000ffff000033330000ffff00330033003300333333333333333333afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff
  | 3, 3 => 0xffffffffff00ff00aaaaaaaaaa00aa00ffccffccff00ff00ffccffccff00ff00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00f0f0f0f0f000f000f0f0f0f0f000f00fafafafafafafafafa00fa00fa00fa00ff0fff0fff0fff0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0
  | 3, 4 => 0xff00ff00ffffffffff00ff00ff00ff0000000f0f00000f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0fffff0f0f0f0f0f0ffff05050505050505055555555555555555faaafaaafaaafaaafaaafaaafaaafaaaffffffffffffffffffccffccffccffcccccccccccccccccccc00cc00cc00cc00000000000f0f0f0f000000000f0f0f0f
  | 3, 5 => 0x3300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cff00ff00ff00ff00fa00fa00fa00fa00aaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300ccccffff0000ffffccccffff0000ffff
  | 3, 6 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000fafa0000fafa00000f0fffff0f0fffff0f0fffff0f0fffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f32323232323232323232323232323232fffff0f0ffff0000fffff0f0ffff0000
  | 3, 7 => 0xffffffffffff0000ffffaaaaffff0000ffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0fa00fa00fa00fa00aa00aa00aa00aa00ffffffffffffffffffffffffff00ff00fffffffffffffffff0f00000f0f00000ffaa0000ffaa0000ffaa0000ffaa0000aafaaafaaafaaafaaafaaafaaafaaafa
  | 3, 8 => 0xffffffffffffffffffff000000000000ffffffff00000000fff0fff00000000055445544554455445544554455445544ea00ea00ea00ea00ea00ea00ea00ea00aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 3, 9 => 0xffffffffffffffffeaeaeaeaeaeaeaeaccccccccffffffffccccccccccccccccaaaaffff0000ffffaaaaffff0000fffffffffffffffffffff0f0f0f000000000aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa00ff00ff00ff00ff000000000000000000000000555555550000000055555555
  | 3, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffccccccccccccccffccccccccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeafafaaaaaaaaaaaaafafaaaaaaaaaaaaa000f000f000f000f000f000f000f000f003300330033003300ff00ff00ff00fff0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 3, 11 => 0xf0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ff55ff55ff55ff55ff00ff00ff00ff00005500550055005500ff00ff00ff00ffaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ddddddddddddddddccccccccccccccccccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc
  | 3, 12 => 0xff00f000ff00f000ff00f000ff00f000ffffffffffffffffaaaaaaaa00000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff00aa00ff00ff00ff00aa000f000f000f000f000f000f000f000f0015151515151515151515151515151515f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ffffffff0f0f0f0fffffffff0f0f0f0f
  | 3, 13 => 0xffffffffffffffffaaaaaaaaaa00aa0055555555444444445555555544444444ccccccccccccffffccccccccccccffffcfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ffffffffffffffffff5500550055005500f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 3, 14 => 0xf0f0f0fffffffff0f0f0f0fffffffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000fffffffffffffffff0c0f0c0f0c0f0c0ffffaaaa00000000ffffaaaa0000000033333333222222223333333322222222ffccffccffccffccaa88aa88aa88aa88
  | 3, 15 => 0xffffffffffff0000f0f0f0f0f0f0000000000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffccccc0c0ccccc0c0f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffff0000ffff0000ffff000000000000ffffffffffff0000cccccccccccc0000
  | 4, 0 => 0xfffffffffffffffffffffffff0f0f0f000000000000000000000ffff0000ffffff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ff0f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffffffffffffffaaaaffffaaaa0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 4, 1 => 0x33303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffff00ff00f0f0f0f0f000f000f0fff0fff0fff0ff00ff00ff00ff00fffcccfcccfcccfcccfcccfcccfcccfccc00000000333333333333333333333333ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff
  | 4, 2 => 0xcccfcccfcccfcccfcccfcccfcccfcccf0055005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55fff0000000f0000000f0000000f0000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffcccc00000000ffffcccc00000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 4, 3 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00c0c0c0c0ccccccccc0c0c0c0cccccccc00aa00aa00aa00aa00aa00aa00aa00aafffffffffffffffffafaaaaafafaaaaa000000000000000055005500550055000000000000000000ffffffffffff000000ff00ff00ff00ff55ff55ff55ff55ff
  | 4, 4 => 0xffffeeeeffff0000ffffeeeeffff0000000000000000ffff000000000000ffffffffffffffffffffcccccccccccc000055555500555555005555550055555500f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaffaaffaaaaaaaaaaffaaff0f0f0f0f0f0f0f0f0000000000000000ffff0000ffffffff00000000ffffffff
  | 4, 5 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaffaaffaaffaaff00ff00ff00ff00ff
  | 4, 6 => 0xf0f0000000000000f0f0000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf0f0f0f0f0f0f0f0f0f00000f0f00000
  | 4, 7 => 0xffffffaaffffffaaffffffaaffffffaaffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff0000000000000000000ffffffff000000003333333300000000333333330000000055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 4, 8 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000000000000000ffff0000ffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff0000000044444444444444444444444444444444ffccccccffccccccffccccccffcccccc
  | 4, 9 => 0xffffffffffccffccffffffffffccffccffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000ffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 10 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000eeee0000eeee0000eeee0000eeee0000
  | 4, 11 => 0xffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaa
  | 4, 12 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000fafafafa00000000fafafafa00000000
  | 4, 13 => 0xffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff88888888ffffffff88888888ffccffcc00000000ffccffcc00000000
  | 4, 14 => 0xffffaaaaffffaaaaffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc0050505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff000022222222222222222222222222222222fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000
  | 4, 15 => 0xffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030ffff8888ffff8888ffff8888ffff8888ffffa0a0ffffa0a0ffffa0a0ffffa0a033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 5, 0 => 0x33333333333333330000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc005555555500000000555555550000000055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00
  | 5, 1 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffccffccccccccccffccffccccccccccffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000f0f00000ffff0000f0f00000ffffff0000000000ffffff0000000000
  | 5, 2 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 3 => 0xffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffaaaa0000aaaa0000fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100300807019404020010180f5010080040603940402001000055010030340c02d40a024070000550100801c0601540400c02004005
  | 6, 0, 0 => 0xc1a0040007814600c1d01c000440b6010030541c00005600c1a004060441460100901c0006c0b6010030680706411601003000110600b6010030540701417601003058010000e60100300413000056010030240701805600c15004000141460100301c130000560100301c120440b60101001c000380b601003008070000b6
  | 6, 0, 1 => 0xc1501c300bc0b6010030b8010b4116010150b02b0440b601003054000a80b6010150a4280440b60100301c2701805601003068010000560100301c260000560101001c000940b601003004000782160102401c0008c0b60101001c0003c0b601003068070781760100801c0e0880b60100300406044216010150801f0440b6
  | 6, 0, 2 => 0xc1501c3e0f40b60101a0200101811601003068010180e60103b01c000f00b60100301c260180e60100305401000056010030ec000e80b60e404020070000e600c15000110e00b60100301c06014376010030d8350d00b60101501c00044336010030680701832601003034280380b602803054070000560100301c000c40b6
  | 6, 0, 3 => 0x1003114260001e60100312c000440b601015128490440b60101502001018116010070000e1200b60100801c0011c0b60100901c001180b6010031142601811600c1501c4410c0b600c15108000440b600c1501c301040b60101a020010001e60100305407100056010150803f0440b6010030ec070180b60100801c0f0880b6
  | 6, 0, 4 => 0x100801c000140b60105801c0015c0b601003158550000b6010150a4540440b60100314c0700005601003024010000560100305400014526010031440701805601003068010180f600c3b01c000500b601003140070000b60e404020070000f600c1501c0013c0b601003068071384d6010030680701825601003130070000b6
  | 6, 0, 5 => 0x10151942b0440b60100309c640380b6010070000f1200b60101501c630440b601003188070000b601003184000380b601003068000785260100306801044176010030546001811601003068060445260101517c5e0440b605407000111740b6010031585c16c0b60100301c001680b60100301c0001459601003140010000b6
  | 6, 0, 6 => 0x1003054070186e60101501c060143c600c1501c6d1b00b6010030040001437601003068010003260100305401014226010151ac000440b601003054060143a61a81501c000440b6010030540700069601003068010186860100801c060380b600c1501c3019c0b601003004270000560100305407018666010080000e0e80b6
  | 6, 0, 7 => 0x1003054760300b601003068070007560101a01c060783c60280901c000380b600c1501c6d1d00b6020070000e0500b60101601c00038736010030ec010000b6010030680107822601003068060783a6010080000f0e80b60100801c001c80b601003068710001160100801c001c00b60100901c000386f6010030ec070000b6
  | 6, 0, 8 => 0x100320c070000b601003054072080b60100314401000056010810ec5f0000b60100301c0004480601003068761fc11601003068010002560107e01c0008c0b60100301c2600025601003054070447d600c1501c06014146010030547c0440b600c1501c7b1e80b6010030687900078601077158070000b60100801c0603c0b6
  | 6, 0, 9 => 0x100801c000380b601003054000448d6010030680701805601003054012301160100301c06078216010150a48b0440b6228040ec070000b601007000112240b6010030d8350380b600c1501c8810c0b6010030540100087600c1501c860440b60100309c850380b600c1a01c06078146020070000f0500b601003210070000b6
  | 6, 0, 10 => 0x1015004000143c600c07000112580b60109501c000440b601015000112500b60100305407018056010030ec070880b60109301c000440b60100309c0c0000b600c1501c000449260100320c2c0000b60100305407244056010032400100011601008004000380b6010030548f000056010030b8070b41e60100309c852380b6
  | 6, 0, 11 => 0x10080040003c0b60101501c0026c0b60100801c002680b60e40400c3b01c0060101a004000783c60101a004060443c60100801c000940b60100301c990000e60100801c0003c0b60100901c000147360100801c002600b60101a020070181e601003054010180560100325c0701811601003054010006e6
  | 7, 0, 0 => 0x100305407000a402dc0400c1528c110e80b701003144070002502dc0400c1a000110e89c70101501c000443c1bdc0400c15184000440b70100328807000a102dc0400c07038220dc0b7010a001c000449f02dc0400c1501c9e0380b70101a020070001e02dc0405407018680f00b7010030540104422275c0400c1501c000149c701003054010000502dc390100305400044527
  | 7, 0, 1 => 0x1015020000443a02dc0400c150000e0e80b701003054aa0a01102dc0305407000a90500b700c152a0070001402dc0400c7e004000440b70e40400c150d800045c0400c4509c110880b701003054360003402dc0400c1a00400078117010a7054070006802dc0400c15000112980b70100301c002942102dc0400c15000320e80b7010030040004437275c0400ca2000110e80b7
  | 7, 0, 2 => 0x10030545f0fc1102dc0400c1501c112c40b70100305407000b002dc0400c152bc000440b7010032b8070442202dc03054071382f0500b701003054071101e02dc0400c151e4ad0000b7010ac1f8070005702dc3901003068070442270101a01c000443c271c0406801000110f00b7010030548f0000e02dc3901003054ab0443a70e40400c0700011165c0400c07044220dc0b7
  | 7, 0, 3 => 0x1003054000443a02dc0400c1501c002e00b7010032dc070000f02dc0400c1501c002d80b702803054000443a02dc0400c15000112d40b7228b405407000b302dc0405407000320f00b70e40400c1501c001a1c0305407000b30500b70100301c002c80e02dc0400c1501c881a00b701015044220e83c02dc0428807000110f00b701003054072440e02dc0400c1a01c00044787
  | 7, 0, 4 => 0x1003054002f83a02dc0400c1a01c060001e701003054070186c02dc0400c1501c001180b701003068070007002dc04000110e8370f00b701003054070183202dc0400cb701c000940b701003288070181102dc390101501cab0443c72f403054070001102dc0405400044bc0f00b70e40400c0709c00039c0400c152ec001a00b72e803054b90001102dc04054070000e0f00b7
  | 7, 0, 5 => 0x101501c000443c02dc0400c01044220dc0b701003018110e83702dc0400c1501c00044c370281501c000443c02dc0400c15308000440b7010810545f0fc1102dc0400c15018112f00b700c1501c1105c1402dc040540801c060440b701003054070180e02dc0400c15304000440b70100301c00044c002dc0400c1501cbf0180b701003068072141102dc0400c15128000440b7
  | 7, 0, 6 => 0x100333400044cc02dc0400c15004cb00011700c15070000441402dc0400c1a0000f0e80b70e4041dc1501c00045c0305407000ca0500b7324030540700068321c0400c15078220e80b7010c7068071241102dc0400c1501c003180b701003288070001e02dc0400c1501c7b0440b701003068070007202dc0431415080000440b7010151d8280443c02dc390100305407044c47
  | 7, 0, 7 => 0x1015004000383c02dc0400c000783a0dc0b70680801c000441402dc03068070000e0500b7010d401c000443c02dcd300c152e4000440b7010d2068070001102dc03054001a03a0500b70101501cd1044d002dc0400ccf01c001a00b70100305400078bc02dc0400c15000740e80b701015020070001e02dc033381501c060440b70e40400c15004001a1c0400c5601c000380b7
  | 7, 0, 8 => 0x1003054002383a02dc0400c5601c000440b7010030543b01c0002dc0435c07000113780b7374033700736c1102dc04068070000f0f00b701003054da044d902dc042b015000570e80b701003054d80001102dc0405407078220f00b7010d7024000443a02dc0400c15000113580b701003068073541102dc0400c07000b21640b70e40400c1501c0e089c0401c06044370f00b7
  | 7, 0, 9 => 0x1003054070d02202dc0400c2e0d4110e80b701003054e30005b02dc043881501c001a073701015004000443c02dc8a2d01a01c000440b700c1a01c000441402dc1501c001a03c0500b7010a701c000443702dce1054b9000110f00b70101501c001d03c02dc0400c07000e00dc0b70e40400c070000e0ddc0400c151d8280780b701003054df0003a02dc0400c15004060380b7
  | 7, 0, 10 => 0x228e8054070001102dce100c152e4060440b70100901c000380b1cdc0400c152ec110880b70100305400044e702dc0400c15398110e80b70100305407000e502dc0400c1501c061d00b701003024070000502dc0400c1501c5c1a00b701003068790005b02dc0400c1501c850380b701003068070180f02dc0439015000110e80b7010070001e0dc3c02dc390100305407044227
  | 7, 0, 11 => 0xc1501c00044141bdc0400ca80ec070000b70e40400c07000110ddc0400c153ac070000b70100301c000d03702dc0400c07220110dc0b70101501cdf0003c02dc0402007000110840b70100301c000382102dc0400c070181e0dc0b70101502407000111bdc04054070008e0f00b7010033a8070000e02dc39010031142700011700c1501c061a01402dc04054e9000110f00b7
  | 7, 0, 12 => 0x1003054f20001102dc3901015000110e83c701003054070188e02dc0400c153c4000440b7010032ec000443702dc04054f0000113bc0b73b8030543e0443a02dc0400c07000111642170102e01c350443c02dc0400c15100110e80b7010ac054070185702dc0431c1501c490380b70100306807000ed02dc0435c0901c060440b70100305407044ec02dc8a2d01501c000446f7
  | 7, 0, 13 => 0x3e403054071e82202dc0400cf801c000440b701003054002603a02dcdd00cdc3dc000440b7010033d8070442202dcc900c1501c11088c870100301c000442102dc0400c1a01c002a40b7010030540016cf502dc0400c1a2a0070000b738403054b90001e02dc0400c56004000440b701003054f40443a02dc0400c2401c000780b701003054003cc3a02dc0400c1501cdf0180b7
  | 7, 0, 14 => 0x10fc054070001102dc0328807000110500b70100333c070442202dcee054070f8110f00b701003054070fc6802dc0400c150000f0e80b701003054070180e3edc0405407100110f00b7010033e8070000e02dc0400c1a01c4e0bc0b7010d7024070001e02dc3901003054010442270e40400c15018110e9c0306807000110509c701003054cb0000e02dc0306801000110500b7
  | 7, 0, 15 => 0x540801c000441402dc03054070000e0500b7010d2054070001102dcf900c070007a0dc0b701003054074001102dc0400c15000250e80b70101501cf40443c02dc040541601c000447370100305407044ff02dc1501cfe000110500b73240301c0004437321c0400c073f4110dc0b700c1501c000c81402dc0400c1a01c002cc0b7228b4288070001102dc03054110883a0500b7
  | 7, 1, 0 => 0xe40405407018110f1c3901003054000783a701003055060443a02dc0400c07000114140b7010030550401c1102dc03000110e8370500b70100340c070001102dc0400d02000110dc0b70101501c002603c02dc3900c1501cab04414700c15000112f01402dc0400c2e01c350780b7228b4054070000e02dc044041501c001a00b70e40400c01000110ddc0400c153ac010000b7
  | 7, 1, 1 => 0xe40400c1501c0042dc043881501c1108873701003144070382202dc0400c1a01c1105c0b70100306807000a502dc0a0540901c000440b705407044220f01402dc0400c1501c002cc6f70101501c0003c3c02dc0400c15000114280b701003054012141102dc0400c1501d090880b701003054070bd0802dc0400c1501cb20880b701003054072207a02dc0400c1501c0041c0b7
  | 7, 1, 2 => 0x43803054071b41102dc8a0107e01c000440b7228b4054070001102dc03054760a0110500b70110d054070ac1102dc0400c07000110849c700c1501c000441402dc0400c070000e3780b7010150b0000443c02dc0400c01000110840b70101501c000943c02dc0400c150010c0e80b7010030540736c6802dc0400c090000e0e80b701003054070189802dc0400c0704c000380b7
  | 7, 1, 3 => 0x1003054073d01e02dc0400c1501c004400b7010e201c00044371cdc0400c1501cab1a00b70e404054070001e0f1c0405407418110f00b701c00044370f01402dc0431c15004490440b701003054010007202dc0400c07001090dc0b7010030540043c3a02dcee00c1501c3e0780b70e40429c1501c00045c0400c1501c852380b70100301c002c83702dc0400c1501c0603c0b7
  | 7, 1, 4 => 0x10030551301c0002dc0301c06044370500b700c15004000381402dc04054070010c0f00b7010d2054010001102dc0400ca201c002cc0b70100901c000383c02dc0400c1a000680e80b70100301c5c0443702dc0400c1501c4e1340b701003054071781102dc0405407000574480b7010030542c0181102dc0400c07444000380b701003054070182502dcdd00cdc000110e80b7
  | 7, 1, 5 => 0x10031f8070006802dc3901003054bb00011701003024070180e02dc0400c1501d190440b701003460000383a02dc03068070000f0500b700c1501c000451702dc0400c15004d50440b700c1501c1e0881402dc04054070010f0f00b701003054004583a02dc0400c1501c003b40b70e40400c1501c000d1c39010030540722011701003054070011502dc0400c1501c004500b7
  | 7, 1, 6 => 0x228b4054010001102dc0400c15474070000b700c15004000441402dc0400c1501c0643c0b70100301c270000502dc0406807000680f00b7010810545f0181102dc0305407000740500b701003054070011c02dc0400d1b01c000440b701003004130000e02dc0400c150b0000780b701003054070451a02dc0400c152a0070000b73e403054070004302dcdd37007000110f00b7
  | 7, 1, 7 => 0x2b01501c0015c1402dc00010030540100005635c0901c000441402dc0400c070001148c0b70101501c004583c02dc0400c15000114880b7010031f87901c0002dcdd00cdc01c060440b701003054070300002dc0400c1501c004840b701003054f70006802dc0400c01000b20dc0b701003054280452002dc0400d1f01c001a00b701003478070001102dc0301c00078370500b7
  | 7, 1, 8 => 0x10810545f0001e02dcf900c1501c881e80b70e40400c5301c001a1c0400d2801c000440b7010030540749c0e02dc030540737c000500b700c1501c002381402dc0400c070fc110dc0b701003498070006802dc0400c1501d250880b701003068070186802dc03054e9000110500b701003054070381702dc044041501c110880b701003054000452402dc043880306801000117
  | 7, 1, 9 => 0xe403054000443a051cdd00cdc01c000780b701003054074b42202dc0400c07001250dc0b701003054000452c02dc0400c070000f0840b7010030541c0000e02dc0400cae01c004ac0b70110101c000443702dc0400c53000110e80b701003054071707a02dc044a80901c000380b701003055290001102dc030b8070d4110500b70e40400c1501d0c089c393e403054070007a7
  | 7, 1, 10 => 0x10030553101c00079c0400c1501c050880b74c01501c000452f02dc0405400044520f00b70101a020070000e02dc040401501c000780b70e40400c070010c0ddc0400c071a0220dc0b70100305401000a902dc0400c152a0010000b701003054072786802dc390101532c000443c701003054070012e02dc0400c1501c1105c0b70100305407000a502dc0400c4504c000440b7
  | 7, 1, 11 => 0x100305401000b302dc0400c1a01c000c80b70e40400c1501c00425c0400c1a14c0700011701003068110883a02dc0414c07000110f00b70e40400c1501c002c9c0400c1501d330440b701003054011382f02dc0305407100110500b70112a024070001102dc0400c1500400044bc701003000110e85902dc0400c1501d320440b7010c70542c1241102dc0400c0736c110dc0b7
  | 7, 1, 12 => 0x4f01501c000453b02dc0400c154e8000440b701003054001a03a02dc0400c07000050dc0b70100301cab0443702dc0400c1501d390440b7228b4054073d01102dc042b0154e0070000b700c1501cf40441402dc0400c1501c000c93770e40400c5101c00039c00010030680101811601003054060445202dc0400c15005360440b7010034d5340001102dc3905407000110f0147
  | 7, 1, 13 => 0x10031f8070442202dc0400c07510110dc0b701003054070014302dc0405436000110f00b70101501c000454202dc0305407000980500b70100347c070014102dc0400c1523c001a00b70114001c000442102dc390100305407170117010030553f0a01102dc0400c1a000112f00b70100301c000393e02dc040680801c000440b701003068070000e02dc154f407000110500b7
  | 7, 1, 14 => 0x1003054010441702dc0400c1509c850440b701003520070001102dc0400c070001151c0b70101a01c110883c02dc03054070000f0500b70101501c490454602dc0400ca201c000446f701003054072446802dc0400c1a01c000445970101501d450443c02dc0401c00044590f00b70100309c000383a02dc040542901c000440b70e4030540701811051c0400c3b01c000440b7
  | 7, 1, 15 => 0x1003054113103a02dc0400c1538c005240b701003498070442202dc0400c0901c001c80b701003068760a01102dc0400c07018111640b700cce068070001102dc030542c000110500b70101501c001a03c02dc0400c1501c000386f701003054f70442202dc0305407000250500b701003054360181102dc0400c1a01c001fc1170000400c1a0040007980400c150001e1480b7
  | 7, 2, 0 => 0xc0901c000381402dc0400c150d8350440b701003538070001102dc0405407000115340b701077054000443a02dc040554c000110f00b7010030540752c1102dc0400c1501d4a0440b7010030ec0717c0002dc0400cf7000110dc0b701003054070186802dc390100314c070442270100301c260000e02dc0401c270000e0f00b70e403054070001e051c0305407418110500b7
  | 7, 2, 1 => 0x1003054005483a02dc810545f000110500b701003054073d0b302dc0400c070001e1640b7010030540100151045c0400d5001c000440b70100301c270180e02dc040680801c000449c701003068070000e271c0400ccf01c0011c0b70e40400c1501c3f045c0406808004000440b701003068010000e02dc03054070010c0500b73740301c000454f02dc0400c150d8000780b7
  | 7, 2, 2 => 0xc1a01c001a01402dc0400c150000e2f00b738403068b90001102dc0400c1a01c001d00b701015020070000e02dc0400c0d01c000380b701003158070006802dc0400c1501c1e08937701154068070001102dc0405407044c40f00b701003054070015302dc0400c15038220e80b701003068070782202dc0400ca201c000380b7010150a4010001102dc03054070010f0500b7
  | 7, 2, 3 => 0x100301c00078374ddc0400c15000115740b70100301c000455c02dc04068070001156c0b701003498070015a02dc0400c07278110dc0b7010030540728c1102dc0400c000383a0dc0b701003054070015902dc0400c15000115600b70e40400c1501c68089c0400c1555c070000b701015004001a03c02dc3901003054072ac0e7010a7055560001102dc0400c1501c005540b7
  | 7, 2, 4 => 0x1003054072fc0002dc0400c1523c110880b701003054010186802dc04054073f8000440b7010ac068070005702dc0400c15580280440b701003054070003202dc0405407038220f00b701077054070181102dc0400c15044220e80b7010030555f01c0002dc39010030540736c11701003288070001102dc0305407001160500b70100305407044173edc0400d5e09c000440b7
  | 7, 2, 5 => 0x1003054072146802dc0401c00038370f00b70100305407078c402dc0400c000443a0dc0b701015004000443c275c3901003054070000570100305400044bc02dc04204152a05f0000b701003054760a00e02dc040540801c000440b70e40400c07000680ddc0400c1a01cdf0000b701003068070008e02dc0400c1501d610440b702803054070000e02dc0400c45000114f80b7
  | 7, 2, 6 => 0xc15000111481402dc033381501c000440b70100301c060383702dc0400c1501c005900b7010030540758c2202dc0400c07000680840b70100301c910443702dc3900c1532c000441470101501c000456202dc0400c1a00406000117010032b8000443a02dc041dc1501c000780b70101501c110883c02dc3901003068000443a70100323c000443702dcdd00cdc01c002a40b7
  | 7, 2, 7 => 0xe40406807000110f1c0400c15004000c80b701003054070016702dc0400ca2004000440b70100301c000456602dc040680801c0003c0b700c5301c000441402dcee00c1a01c3e0440b701007000110dc3c02dc0400c45098000440b70e40400c7e01c00045c0431c1501c491a00b70104509c000443c02dc390100314c070010b701003055650001102dc03054070c0060440b7
  | 7, 2, 8 => 0xc150d8000441402dc0400c1a5a8000440b700c1501c300001e02dc0400c1a01c002600b701003054cb0006802dc0400c07018110dc0b701015020010001102dc0400c15004000380b701003054070196902dc3901003054f700011738403054b90000e02dc0400c4509c060440b7010035a0070442202dc0400c1a01cf40440b7010ae01c000443c02dc0400c07001630dc0b7
  | 7, 2, 9 => 0x1003054e90000e02dc0400c155cc000440b701003068070000f02dc0400c1501d720880b701154054070001102dc0400c155c4110880b7010035c0070001102dc0435c0901c000380b70100305407018683edc0400c1501c1e0880b700c07000111641402dc0400c1a01d6f0440b70116e020070001102dc0400c070016d0dc0b70116c01c000456b02dc0400c5601c110880b7
  | 7, 2, 10 => 0x100301c000783702dc8a010152a0070000b7228b4054070006802dc0400c4509c000780b7010030682c0001102dc0400d7501c000380b700c1501c001a01402dce100c152e4000440b701003068070002502dc0400c2401c000440b700c1501c0004574321c0400c1501cf40446f70100301c270007202dc0405401044220f00b701015018110e83c02dc0306807044220500b7
  | 7, 2, 11 => 0x10a7054000443a02dc0435c0901c000440b70e40400c07044220ddc0400c1501c005e80b700c0709c000381402dc3901003054000383a701001000110dc3c02dc0400d7909c000380b70100301c000457802dc0400c155dc110880b70100301c000457602dc0400d3509c000440b70100301c005c83702dc0400c15000112f05270101501c000455b02dc0400c2e01c350380b7
  | 7, 2, 12 => 0x3b803054070f80e02dc0400c1a01c0043c0b701003054070017e02dc043901501c000440b7010810685f0001102dc0400c1501c400380b701140068070001102dc0400ca201cf40440b701003004060443702dc0400d77000110dc0b700c155f4000441402dc0400c151c4000440b70101517c000457c02dc04054000783a0f00b700c15530000441402dc0400c1501c005ec0b7
  | 7, 2, 13 => 0x1003054073d00e02dc0400c1a01c0003c9c701003114272141102dc0400c1a0040003c0b701003054070010f0c9c390101501c000383c70e40400c15000110e9c0305407044c40500b70100301c110882102dc0400c15000340e80b7010035e4270001102dc0400c150041e0880b75fc03370070001102dc0400c15220110e80b701003054060783a02dc0400c1a01c002680b7
  | 7, 2, 14 => 0x10a7054070181102dc043700801c000440b701003055830001102dc3901003054070180e73240400c1501c00015c0400c010001e0dc0b701010068070001102dc046081501c000440b700c15004001a01402dc0400c15004001d00b701003604070000e02dc7705407000110500b701003054071c82202dc0400c07214110dc0b700c15600070001e02dc0400c5101c000140b7
  | 7, 2, 15 => 0x1003054070458602dc0400d8501c000440b70e40405407000110f1c042b0150040015c0b70101501c000d03c02dc0431c07124110dc0b7010030681501c06079c0405407220110f00b7010d7024010001102dc0400c07000720dc0b700c1501c0e0881402dc04054070181e0f00b701003054076101102dc0400c5601c001e80b701015020070000f02dc0400c1557c2c0000b7
  | 7, 3, 0 => 0x32403054000443a321c0305407620110500b701003054fd0443a02dc0400c1501c0021c0b7010030556a0001102dc0400c070012e1640b700c150040004414275c0461c0801c000440b7010152ec000443c02dc0400c150b0000380b7010030540137c0002dc040553d01c000440b701003054010008e02dc0400c074d0000380b701003054cb0442202dc0400c1501c001d40b7
  | 7, 3, 1 => 0x1003054bb0181102dc041dd1b01c000440b701003054071a01702dc0400c15194060440b7228b4054070442202dc0400c070001162c0b700c1501c110881402dc0400c15000116280b701189054070181102dc0400ccb000110dc0b7010a7054070001e02dcf900c150007a0e80b701003054074180e02dc0301c00038370500b7010030b8010d41102dc0400c1501c060d00b7
  | 7, 3, 2 => 0x100301d900458f02dc042041517c000380b700c4509c000441402dd8e00c1501c0010c0b7010ac054070002302dc0400c1a000111480b7010030547916c2202dc0400c150b0000440b701003634000443a02dc0400c151e4001e00b701003054070002502dc0400c1501c990001170100333c000443a02dc0400c072c8220dc0b70118c024070001102dc0400c07018110dcfb7
  | 7, 3, 3 => 0x37403370070000e02dc3900c1a01c0004414701003054600001102dcf9054070007a0f00b73b803054010f81102dc0400c15070001a00b7228b401c000443702dcc905407000110f0c8701003054072201e02dc0301c00044370500b73b803054070f87402dc04054073f4110f00b701003054070459302dc0400c15001926440b70e40400c5601c00045c0400c7e01c0015c0b7
  | 7, 3, 4 => 0x10e2054000443a1cdc0400c510000e0e80b701003054072301102dc15000110e83c0500b701003024070000e02dc040680801c001a00b7010cf01c000443c02dc0400c152ec000780b70100301c004403702dc0400c15004f40440b701003054004243a02dc0405407000116500b7010031e40016c3702dc0400c15000b20e80b700cae01c000441402dc3901015004000443c7
  | 7, 3, 5 => 0x1003054010000f02dcc901003068070001e70100301c004543702dc0400c15170110e80b701003054072a42202dc0400c152a0070880b701003068070019802dc042041517c000440b701140054070001102dc0400c1a0d8000440b701003054010009802dcf900c1501c061e80b701003054070019702dc0431c1501c2b0440b738403055960001102dc0400c1501d950bc0b7
  | 7, 3, 6 => 0x1010054070001102dc0400ca801c000dc0b701003054072cc2202dc0400c150001166c0b70e40400c1501c85045c0400c1a01c001a00b701003054010002502dc0405407001090f00b70101501c002c83c02dc0400d9a01c000440b737403370070001102dc0305401044220500b700c15018110e81402dc0435c0901c002600b701003054000459902dc0402007000110380b7
  | 7, 3, 7 => 0x1003115340001102dc0400c1501c0067c0b70100305407018b202dc0405407170110f00b701003678070000e02dc390100301c0004421700c01000110dc1402dcdd00d8701c000440b701003054070006602dc0400c1501c000f40b701003054761fc1102dc0400c15674000440b7010030559c0001102dc0400c153dcdb0440b70105101c000383c02dc0400c07000a90dc0b7
  | 7, 3, 8 => 0x100305407001a402dc0400c150000e1480b70100368c070000e02dc0400da201da10440b701003158070005b02dc0400c5101c060380b70e40431c1501c49045c0400c07000b30dc0b700c152e400045a002dc39010030540700072705407018110f01402dc03054000783a0500b70e40400c1532c00039c0400d1801c000380b701003054070190902dc0400c071382f0dc0b7
  | 7, 3, 9 => 0x1003240070001102dc0400c1501c060140e701003054073282202dc041dc1a01c000440b7054070001e0f01402dcdd00cdc004000440b729c1501c000441402dc3900c1501c000381470100306807044c402dc00010030ec070000b601003054010010f02dc0400c5301c000380b7010030543f0443a02dc0400c15694000440b701003024010000e02dc0400c1501c001a06f7
  | 7, 3, 10 => 0x1003288070006802dc0400c1501c5c0780b70100301c000385902dc04054076a0000440b701003158071701102dc0400c150d8000380b7010030680700068271c0400c070012e0dc0b701003054004943a02dc0400c1a004001a00b700da701c000441402dc0400c15000116980b70100301c1105c3702dc0400c15070110880b701003054000445202dc0440415000110e80b7
  | 7, 3, 11 => 0xe40400c07000b20ddc0400c1c000110dc0b700c1501c006adaa02dc0400c1501c116a40b70e48a2d01501c00045c0400c07000ca0dc0b70e4030540700011051c0305407000340500b700c1501c880441402dc0400c1501c000b41e70101a020070442202dc0400c1a01c0e0880b700c1501c060781402dc04054070fc110f00b70e40400c150010c0e9c0400c151a0220e80b7
  | 7, 3, 12 => 0x1003000680e83702dc0405407001250f00b7010030541600400045c0400c15000116b80b7228b4054bb0001102dc0400dad01c000780b700c152ec000441402dc3901003054072ac6870e40400c151e40016dc0400c15000682f00b7010030540701811015c040540801c001a00b70101501c006b03c02dc0400c15580540440b70100309c000a00e02dc0400c1536c110e80b7
  | 7, 3, 13 => 0x100305407045b102dc040540736c110f00b702803054070006802dc046c01517c000440b7010030554c0000e02dc0435c0801c000440b701003068070442202dc390101501c004303c70101501c680883c02dc045b0070000e0f00b701003054000143a02dc0400c152ac110e80b70100301d340000f02dc0400c07000111640b70100301c35045af02dc0400c150d8000440b7
  | 7, 3, 14 => 0x101501c000143c02dc04054072ac110f00b73240400c1500406045c0400c0709c000380b70100305407038c402dc04055b401c000780b70e40400c1501c002a5c3901003054a801c00701003068070016902dc0401c001a0370f00b700c1501cfd0441402dc0400c1501c3f0780b701003054761501102dc0420415000116cc0b70100305400045b202dc0400c151d8281a00b7
  | 7, 3, 15 => 0x1003024070009802dc390100305407000b3701003068076e800045c0400db901c000380b70100301c061a03702dc04068000443a0f00b70100305407001b802dc0333c07000110500b7010030b8076dc1102dc3901003054071382f701003054070006e02dc0433c0901c000440b70e4030540100011051c046d815000116d40b7010031f8000443a02dc0400c1501c110886f7
  | 7, 4, 0 => 0x1003498000443a02dc0400c1a004110880b701003068060443a02dc0400c152ec002cc0b7011bf054070001e02dc0400c0901c0003c0b701003004000445902dc0400c1501dbe0bc0b701081054200001102dc0400c07000110dc6f701003055bd0181102dc0400c15004006600b70100305407001bc02dc0400c1501c060140b70100347c000443a02ddbb00d8701c000440b7
  | 7, 4, 1 => 0x3881501c00044141cdc03144070000e0500b70100801c000440f02dc0400c1501c320880b701003054010000e275c0400c15004001a00b701003288070442202dc0305407001090500b70e40400c53000110e9ce100c152e4001a00b700c1501c002c81402dc0400c0901c000940b701003054791540002dc0400c1a01c110889c70107e01c000443c02dc0400c1501cdb0780b7
  | 7, 4, 2 => 0x1003054e90006802dc0400c15044222f00b700c1501c5c0441402dc040540801c110880b701003054070382202dc0400c0109c000380b70100305407000051cdc0435c0901c001a00b7010031f8070181102dc0400c2e0d8350440b7010153dc000443c02dc0447c07000110f00b70e40400c1501c1105dc0400c1a01c060781170100901c00045c202dc030540700011705c07
  | 7, 4, 3 => 0x229c7054070001102dc037181a01c000440b70e40414c07000110f1c0400c153dc060440b701003054791705b02dc0400c150001e0e93770100301c000c83702dc0400c1501c007140b701003044220e83702dc0449807000110f00b7010030549e0443a02dc0406807018110f00b701003068000783a02dc0400c150b0490440b701003054077100002dc0305407001c30500b7
  | 7, 4, 4 => 0x10a7068070001102dc390101a020070001170e40400c1a01c00039c0400c15004113100b7010031f8070001e02dc3901003054001a03a700c1501c001e9c802dc390100301cab04437702803054070442202dc03054070c0000440b701003000112f03702dc0402007000110dc0b70100301c000383702dc0400c1501d880440b7010030b8070d46802dc0400c4509c000380b7
  | 7, 4, 5 => 0x100301c000443702dc0400c0709c002380b701003054071006802dc0400c4509c000440b70280301c000443702dc0400c153dc000780b70101501c0072dca02dc0400c0801c000380b70101501c000783c4ddc0400c0700011165c9701007044220dc3c02dc041dc15004000440b70101501c9e0443c02dc04054000383a0f00b70101a01c000783c02dc0400cae01c000380b7
  | 7, 4, 6 => 0xc1501dce0441402dc04054000443a0f00b701189068070001102dc0400c1501cf41a00b70101501c007341102dc0400c150040e0880b701003068070003402dc0400c1a01c880440b70e40405407000680f1c0400c150180e0e80b700c1501c3f0441402dc0400c1501dcc01811701003054910443a02dcee00c1501c3e1a00b7010031d8280443702dc8a010150b0000440b7
  | 7, 4, 7 => 0xe403054070010c051c03054071a0220500b70101501c910443c02dce100c152e4110880b701003054071d02202dc0400c5601c4e0000b701003004000383702dc0400c1501dcf0000b722804024070000e02dc0400c15001630e80b70e40400c1501c061a1c040548f000110f00b700c1501c004941402dc0400c1a01c0f0880b701003068bb0001102dd0105407000110500b7
  | 7, 4, 8 => 0xc07000680dc1402dce100cb9000110dc0b70100301c001d03702dc0400d68000110e80b7010ac0540715c2202dc0400c152ec000446f7010d7024070442202dc0400c07000117440b700c15600070001102dc0400c150b0001a00b700c1501cdb0441402dc04055d0000110f00b70100301c1e0883702dc04054070180e0f00b701003054010442202dc0400c15018110e80b7
  | 7, 4, 9 => 0x101501c060443c02dc0400c150001e0e80b7010a7054070000e02dc0400c15005d40000b701003158000443a02dc0305407000050500b700c1501cab0441402dc0400c1574c070000b73e403068070007a02dc0400c01000110dc0b70100309c00045d202dc0400c1501c8e0880b70101501c0058c3c02dc0400c15034280440b701003054074186802dc0400c1501dbe1040b7
  | 7, 4, 10 => 0x100301cdf0003702dc0400c070008e0dc0b70e40400c1501c000c9c0400c5801c000440b70e40400c15044220e9c037181501c000440b70e40400ca201c00045c0400c1501c0075c0b701003114270008e02dc0400c0709c0003c0b7010033a4000443702dc03068000443a0500b7010037581501c1102dc042b007000570dc0b701003054005c83a02dc0305407001d50500b7
  | 7, 4, 11 => 0x105601c000443c02dc0400c1501cdb2a40b737403370070006802dc0400ddd01c001a00b70e40400c15000112f1c3901015020070001170e40400c1501c00039c0400ca22ec000440b701003054072200e02dc0400c0709c000940b70100301c00045dc02dc0400c1a01c0076c0b70116801c000443c02dc0400c1501dda1a00b7010810545f0006802dc0305407764117600b7
  | 7, 4, 12 => 0xd1f01c000441402dc390101501c110883c701003688070d41102dc042b003158070000b706807000110f01402dc0305580004000440b701003054bb0000e02dc0400c1601c000380b701003068070010902dc0405407001720f00b70100306807000b202dc04054070001e0f00b77800305400045df02dc3901003000110e83770100305407001de02dc031f807000110500b7
  | 7, 4, 13 => 0xc1a01c060441402dc047941517c000440b701003790070001102dc0400c1501c980880b70100301c400443702dc0400d180001178c0b70e40400c151d828045c0400c1501c007880b701003068071701102dc0400c15784001a00b70118201c000443702dc0400c1501c2601811701003158070181102dc03054f7000110500b701003054850443a02dc0400c150041f0440b7
  | 7, 4, 14 => 0x1003054bb0001102dc3900c5301c0004414701003054e3001e802dc0400de701c000380b701003054650001102dc3901007000110dc3c701003054070001b02dc0400c1a0540101811701189054070001102dc0405401018110f00b7010030680700011799c0400c000443a0840b700d2601c000441402dc0405577000110f00b70101a01c000444802dcee00c070f8110dc0b7
  | 7, 4, 15 => 0x10030542c0442202dc0400c1501c260001e701003158070001e02dc0400c1501c250880b70100301c002603702dc0405407214110f00b732403054070000e321c0400c157b0110e80b70100305407001eb02dc0400c07000117a80b7010c7054490443a02dc0400c1501c007a40b701003054001c83a02dc0371815004000440b70100301cf40443702dc0400c1501c0f0880b7
  | 7, 5, 0 => 0x1007000110843c02dc04054010001e0f00b7010030680700011135c0305407278110500b700c150000e0e81402dc03068070001e0500b7010cf020070001102dc0400ccf01c000380b70100301c0003c3702dc000100801c000380b6010a7054010001102dc3901003054cb0006870100305407001ee02dc390100301c060443770e40400c1500400039c0400c1501ded0440b7
  | 7, 5, 1 => 0x100305407045f102dc0400c5301c001a00b70100305407001f002dc0400c15018110e8fb7010030b0000443702dc0405407000720f00b70100301c000943702dc3901003068070000f701003054f7000a902dc0400c1501c007bc0b700c1501c00078144ddc0400c1501c640380b70e40400c1501c1e089c0400c15000681480b7010030681500400079c0301c11088370500b7
  | 7, 5, 2 => 0x10030540743c2202dc042041517c110880b70e40400c070001e0ddc0400c07418110dc0b701003054010003402dc0400c15004880440b701003020070000f02dc0400c07018110840b701003054074302202dc3900c1501c001a01470e4e100c152e400045c0400c157cc000440b701003024070382202dc0400c1a01c3f0440b7229f2054070001102dc390100305407000747
  | 7, 5, 3 => 0x37403370070442202dc0400c1501c850780b70100301c00045f402dc04054cb000110f00b7010fc054070181102dc030548f000110500b701003054360006802dc0400c002c83a0dc0b70e4042b01501c0015dc043881501c000387370e40435c0901c00045c0400c15000111489d7054070000e0f01402dc8a2d015000110e80b701003054070187202dc03054000443a0500b7
  | 7, 5, 4 => 0x100301c000389f02dc0400c2e01c350d00b70100301c000782102dc0405407001f60f00b70100301c0043c3702dc03054070180e0500b70108117c000443702dc0400c1a01c680880b700c1501c910441402dc0400c1501c5c0380b70101501c060443c3edc39010030540737c0070e40400c1501c00239c0400df501c000440b70100301c004303702dc0400c07000681640b7
  | 7, 5, 5 => 0xc1501c3e045fe02dc0400dfd01c000440b701003054077f01102dc0401c002c8370f00b700c157ec00045fa02dc8a7e41501c000440b7010c7054071241e02dc0400c1501df80440b705407000110f01402dce100c15000117dc0b70100305407044c405dc0400c1501c004240b7010030680736c1102dc0400c1501c002c80b7010030540101c00015c39010030b8070d4117
  | 7, 5, 6 => 0x101501c000444802dc8a2d01501c060440b70100301c004583702dc0305407018110500b701003054002a43a02dc0400c1a6f4000440b701003054a80003a02dc048041501c0008c0b7010030554c0006802dc0400c1501c0070c0b73e403054010007a02dc0400c1a01c000140b701003054000460002dc04054790005b0f00b700c1501c0058c1402dc0400c157fc000440b7
  | 7, 5, 7 => 0x101501c00046061cdc0400c151e4007a00b7010030b8070b41102dc3901003054073d01170e40400c1532c11089c035a007000110500b7010036b4070001102dc0400c1501c008140b7010030544e0bc3a02dc0400c151e40616c0b70000400c1501c0601580337007000118100b70e4ee00c1501c3e045c0400c07018b20dc0b701003054000460302dc0400c15808000440b7
  | 7, 5, 8 => 0xc1501c000781402dc0400c1582c280440b701003054bb3d01102dc0405407000a90f00b701003054070460a02dc04054a801c000f00b70e40400c1501c00261c0315807000110500b701003054110885202dc0400cb909c000380b701003824070001102dc8a05407000118200b781c03055960001102dc0400c1501c3f0380b701003054071a0c402dc0400c15000b30e80b7
  | 7, 5, 9 => 0x10032dc070000e02dc0400c51004000380b70e4030540704422051c0400c1501c3e1d00b705401000110f01402dc0400c791580016c0b70e40400ccb000110ddc3901003054070000f70100314c070442202dc0400c1a0040701811701003054010010902dc044041501c000380b70100305401000b202dc0305407001720500b70100301c000460c02dc8a2d01501c000780b7
  | 7, 5, 10 => 0x10030560d0001102dc0400c150d8110880b701003054011701102dc0400c15044170e80b701003054070a07402dc04055b401c000440b70e40400c150b000045c041dc151e4070000b70101501c002cc3c02dc0400c1501c190440b70100305407018a902dc39010030540700025701003054a801c0602dc0400c1a3dc000440b701003000111483702dc04054071382f0f00b7
  | 7, 5, 11 => 0x100301e140000e02dc0400c1501c062cc0b701003054003283a02dc0400e1309c000440b7010030680101c00079c8a8481501c000440b7010030540100068275e1100c07000118400b70100301c110885902dc3900c07000110dc14701003054070460f02dc0400c1501cdb0380b701003054010002d045c03054070020e0500b700c15004060441402dc0305577000110500b7
  | 7, 5, 12 => 0x101a020000443a02dc0400c1a0000e0e80b70e4042041517c00045c046fc1501c000440b70101501c1105c3c02dc0400c1501e170440b701003054071a02202dc0400c36000110dc0b70e40400c0901c00039c0400c070000e8580b70100301c000461502dc0400c1501cab0380b700c1501c850441402dc0400d6c01c000380b7010036b4010001102dc0400c15004000140e7
  | 7, 5, 13 => 0x10030540100011015c0405407000ca0f00b700004020070000f02d80400c07000680dc0b7010030554c0442202dcc705407124110500b70e4dd00cdc01c00045c0305407000720500b701003114270006802dc0400c1501c008680b78640400c1501c00045c0400c0709c0e0880b701003054070021802dc3901003054070010f700c07000110841402dc03054010001e0500b7
  | 7, 5, 14 => 0x1003068000443a02dc04054001a03a0f00b7010032b8070006802dc0400c156f4000440b7010031f8070000e02dc04055b4004000440b70e40400c1a01c001a1c0400c150043f0440b701003054070000502dc040541c000110f00b70000400c1a01c0607980400c1501d360780b700c1501e1d0441402dc0400c07000b28700b701003055560001102dc0400c1586c070000b7
  | 7, 5, 15 => 0x1003054076f86702dc030540701811050fb701077054070442202dc0400c1588c000440b70100301c00038cc02dc0400c153dc000380b73b803054071b41102dc0400c07001b80dc0b70100347c070000e02dc0400c1501c008880b700c1532c000441402dc0400c15000112f221701003530000443702dc0305407000118800b700e1f01c000461e02dc04068070000e0f00b7
  | 7, 6, 0 => 0x100301c000462802dc0489c1501c000440b701003688076dc1102dc0400c07044c40dc0b72d01501c000462602dc0400d2601c000380b7010031f8070001102dc040680801c060440b701003068070180e02dc0400d3504c000440b70100314c070010b02dc0400c15004680880b701003054078941102dc0400c15018680e80b701003054070022402dc0400c1501c1e05c0b7
  | 7, 6, 1 => 0x100325c070001102dc03054790005b0500b7010038b0070001102dc0400c158ac000440b701003004001a03702dc0400c153dc000440b700c07000b20dc1402dc041dc07000110dc0b7010030540701800015c0406807000110f00b70101501c000462a8a5c040542901c060440b70e40400c5301c00039c0400c15004db0440b701003054000443a1bdc0400c155808b0440b7
  | 8, 0, 0 => 0x100305401000110500b801003054078b8000380b8010030547601c3e0440b80100305407764000440b80101501c0072c110f00b80100306807000110380b80000400d2601c000440b7010030562d01c000440b80000400c1a01c060440b70100305407000117040b800c1501c000d4110500b8228042b01501c000440b80100305400044680e80b80112a00c1501c000440b8010032d01501c001a00b80100301c000443a0dc0b8
  | 8, 0, 1 => 0x101501c00044680f00b80100301c000442f0dc0b80100305401000280440b801003054078c0000440b801003054dc01c000440b8010e200c1501c000380b80108100c1501c000780b80100305479000110e80b8010030547601c280440b801003054010003e0440b801003054078bc000440b83740305407000110500b8010036041501c000440b80100305407000115180b8000390100314c070001173b80400c1501c001a00b8
  | 8, 0, 2 => 0xc1501c00044370500b80100305407018111a00b8010030560b01c000440b80100305407154000440b80100305407654000440b8010030540101c000380b80100305407000118400b8010030558701c000440b8010ac00c1501c001a00b801003054074d0000440b80000400c1501c0007937701003054078b8000440b80000400c07044220dc0b70000400c1501c9e0440b70000400c150000e0e80b70000400c1a01c000780b7
  | 8, 0, 3 => 0x4054070000e0f00b73740400c1501c002a40b8010031141501c000380b80e40400c1501c00044578010038c81501c000440b80000400c15000110e80b700c1501c000441402cfb80101501c000443c4ec0b83e40305407000110500b8010c700c1501c490440b801003054070002b0440b8010151e407000110f00b8010e200c1501c000440b80003901003054070006870100305407000680880b801003054078c4000440b8
  | 8, 0, 4 => 0x8d00400c1501c000440b801003054070001e1a00b80000400c1501c910440b70101501c000443c7280b8010030540101c000440b801003054070181105c0b8010030680717c000440b838403054072e4000440b8010030547901c060440b80100305407138110880b80100305407001510440b80000400c1523c000440b70100305407001920440b801003054078cc000440b8010030540901c000380b8010ac00c151e4070000b8
  | 8, 0, 5 => 0x2280431c1501c000440b8010031e45601c000440b8010032d01501c110880b8010030540901c000440b8010030681501c001a00b80000405407000110f00b701003054000443a02c9d80123500c1501c000440b8010031141501c000440b80100301c4e000110dc0b801003054e901c000440b837403054dc01c000440b80100305407000118180b80000400c1501c060380b700c2e05407000110500b801003054dc004000440b8
  | 8, 0, 6 => 0x10d700c1a01c000440b80e40400c1501c000443a80000400c1501c060440b73b80400c1501c110880b8010e200c15004000440b80100305407000116800b801003054070000e02cc8800c1501cb9000110500b80e4c90100305407000118228032d01501c000440b80100305407000110c80b80000400c1501c0058c0b7010030547901c000780b8010030563601c000440b80e40400c1501c001241180100314415000110e80b8
  | 8, 0, 7 => 0x100306807018000440b82040305407000110500b80000400c5601c000440b7010030680709c000440b8010030545f000280440b8010153c007000110f00b80100305407000117200b801003054cd01c000440b80100305407000118a80b83b80400c07000110dc0b80105105407000110f00b80000400d6801c000440b70101501c000443c02c9d80100305407019b70440b8010032d007000110dc0b801003054078dc000440b8
  | 8, 0, 8 => 0x1003054070006802e3a801003055a301c000440b80000405401000110f00b70100311415004000440b80000306807000110500b70e40400c1501c000442f8010031441501c060440b8010030563901c000440b801003054070006802c7380000400c1501c005c80b7010ac00c1501c110880b8010034601501c000440b80000400c1501c000780b701003054078e0000440b8010c700c1501c001a00b8010036781501c000440b8
  | 8, 0, 9 => 0x100301c00044220dc0b80100305401000110380b80100305407278000440b8010031141501c002380b80000400c15004060440b70000400c155dc000440b70100306807000350440b80100305407001ab0440b8010ac00c07000110dc0b8010030545301c000440b801003054070001177c0b87800400c15000110e80b80100305407000117480b80100305409004000440b8010030540717c000380b8000390100305407044227
  | 8, 0, 10 => 0xc1501c00044680500b8010d700c1501c000380b8010030681501c110880b82280400c15000110e80b801003054000447a0e80b80100305407000111640b80000400c1501c850440b701003068070001103c0b801003054070b0000440b8010030540717c000440b83740400c1a01c000440b80100305407078110880b8010031441501c000780b85fc0400c1501c000440b80100305407000118ec0b8000390100301c00044377
  | 8, 0, 11 => 0x10030540709c000380b8010810540717c000440b800c151e407000110500b80100306807000110dc0b80100305407244000440b801003054aa01c000440b80000431c1501c490440b70000400c1501c001c80b70e40400c1501c4e0001180100305427000280440b80123d00c1501c000440b80100301c00078110dc0b801003054070007f0440b80e4048f003054070001180000400c07000110840b70000400c15004000780b7
  | 8, 0, 12 => 0x123f00c1501c000440b800003054070000e0500b70100305407000117f80b80120100c1501c000440b8010d700c1501c000440b800c1501c00044146a80b801003054070186d0440b801003054076f8000440b80280400c1501c000440b82280405407000110f00b80123e00c1501c000440b80101501c000447a0f00b8010030540737c000440b80116c05407000110f00b80100305407018000380b83e40400c1a01c000440b8
  | 8, 0, 13 => 0x10030540709c000440b801003054070442202c7380100305476000110e80b80100305407000689040b8010033700901c000440b80000400c1501c06044fb72280400c1501c060440b8010c700c1501c110880b80100305407018111e80b8010030540117c000440b8010032dc1501c000780b8010030680801c000440b80000400c1532c000440b701003054070000e02c9c80e40400cb405407000118010039001501c000440b8
  | 8, 0, 14 => 0x100305407000680f00b8010036e41501c000440b80000400c07000b20dc0b70100305407910000440b8010c700c07000110dc0b83740400c1501c000380b8010030564301c000440b80008a2d01501c000440b79080400c1501c000440b80000305407000110500b7010030556001c060440b80100305407018000440b83840400c1501c001a00b80100305407000350380b80e4ee0100305407000118010030b81a01c000440b8
  | 8, 0, 15 => 0x1003054070003e1a00b800c1501c000441402c9d80e40400c1501c000442280e40400c1501ccb000118010030564601c000440b8010d700c15004000440b80e4042b003054070001180100305407000680500b83840400c152e4000440b8010151d807000110f00b80e40400e45054070001182280400c1501c000780b801003068072e4000440b80000400c151e40016c0b701003054070001e1e80b80100301c000443702c738
  | 8, 1, 0 => 0x100305401018000440b80100305407000110940b800c1501c00044144bc0b8010030540109c000440b80108100c1a01c000440b80100391c1501c000440b80100305407000281a00b80e40400c15000110e80b83e40400c1501c000380b80110d00c1501c060440b801003054070000e0dc0b80100305407000115f00b8010030547601c060440b800c5105407000110500b80100305407000111480b83740400c1501c000440b8
  | 8, 1, 1 => 0x100305407000110dc0b8010030547601c000780b8010031141509c000440b80000400c1501c4e0bc0b701003054070001178c0b80e40400c1501c000781180100305407000116cc0b80118c00c1501c000440b80000305401000110500b7010039201501c000440b86ec0400c1a01c000440b801003054000445b0e80b80100305407000540440b801003054070000e02cfb80000400c1501c002a40b70000400c152a0070000b7
  | 8, 1, 2 => 0x101501c000445b0f00b80100305407044229300b8010030540792c000440b8228043881501c000440b8010032b81501c000440b8010039281501c000440b86380400c1501c000780b80100305401000350440b80100302407000110380b80e40400c1a054070001180100305407924000440b80e40405407000110f00b83e40400c1501c000440b8010030b81501c000380b80000400c1501c002cc0b701003054070d8000440b8
  | 8, 1, 3 => 0x10030b81501c000440b80100371c1501c000440b801003054dc01c001a00b80100305407940000440b893c0400c1501c000440b80100305401000111480b801003054072e4000380b80100305407080000440b83b80400c1501c3e0440b83840400c1501c110880b83740400c15004000440b8010030540801c000440b80100305407000115d00b89380400c1501c000380b801003054da000110e80b89340400c1501c000440b8
  | 8, 1, 4 => 0x400c1501c003280b70125300c1501c000440b89380400c1501c000440b80100305407001160440b8010039481501c000440b801003054e301c000440b80100305407944000440b83840400c07000110dc0b8010030554c01c000440b80100305407000117a00b8010d700c1501c002600b80100305407044220f00b80100306807000111a00b83b80400c1501c280440b801003054070181116c0b80000400c1501c1105c0b7
  | 8, 1, 5 => 0x1003054070001e16c0b82280305407000110500b80100301c00044370f00b83e40400c15004000440b800c1501c000447a0500b80108100c1501c000380b8010030687901c000440b80100305401000110dc0b8228040540901c000440b8010e200c1501c001a00b80100305407044220500b80000400c15070000440b701003054072e4000440b80100305407000118980b80e40431c030540700011801003054000443a3640b8
  | 8, 1, 6 => 0x100305407000113d40b8010030b815004000440b80108100c1501c000440b8010030565501c000440b80100301c000f8110dc0b80101501c000443c3bc0b80100305401080000440b8010030565401c000440b8010030540101c001a00b8010036881501c060440b80100305400044570e80b80100301c00044370500b80100384c1501c000440b8000040680801c000440b70000400c1a01c000380b70000400c15000680e80b7
  | 8, 1, 7 => 0x400c1501c061a00b70100305400124110e80b83740400cdc01c000440b801003054012e4000440b80101501cd1000110f00b8010030553101c000440b8010030540101c000449d80101501c00044570f00b801003054e3004000440b881c0400c1501c000440b8010030540901c001a00b80000400c1a01c000440b70100301c000a0110dc0b80000405407000680f00b7010031141501c001a00b86ec0400c1501c000440b8
  | 8, 1, 8 => 0x10031140709c000440b8010030547901c000380b8010039581501c000440b8010031441a01c000440b82280400c1501c002cc0b8010030541601c000440b801003054dc01c110880b801003054070181115c0b80000400c1501c000446f70100301c00044378700b80100305407001cb0440b8010ac00c1501c0015c0b8010d700c0901c000440b83240400c15000110e80b80100301d90000110dc0b800c151d807000110500b8
  | 8, 1, 9 => 0x1003054000442f0e80b80e4e101003054070001180100301c27000110380b80101501c000443a0f00b801003055e701c000440b881c0400c15004000440b801003054070001e15c0b80000400c1a01c000449c7010e200c1501c110880b80000400c1a004000440b70100337007000110dc0b83240405407000110f00b80101501c00124110f00b80108100c15004000440b8228040540717c000440b801003054070006802cc88
  | 8, 1, 10 => 0x10030540101c110880b80e40400c1501c000443c80100305407018110e80b8010e200c07000110dc0b80100305407000114800b80e40305407000110500b801003054070001105c0b80100305407000114ec0b80100301c00044378400b80125700c1501c000440b80000400c1501c000c80b7010030547901c000440b83240400c1501c060440b80000400c15044220e80b70000400ca201c000440b70100305407018490440b8
  | 8, 1, 11 => 0x100305407000490780b8010030540796c000440b8010032dc1a01c000440b80e40400c1501c000441480101501c000442f0f00b89680400c1501c000440b80000400c000443a0dc0b7010030540717c001a00b8010030565901c000440b80003901003054072ac11700c1501c000445b0500b80100333c1501c000440b80000400c15000112f00b79600400c1501c000440b8000040540801c000440b70000400c1501c000380b7
  | 8, 1, 12 => 0x1003054070000e02c9d80000400c151d8280440b7010039701501c000440b801003054070001e0e80b80000400c1501c000440b7010ac00c7e01c000440b801003054070442202d3780100305401000111a00b80000a00c1501c000440b70e40400c1501c000f81180100300407000110dc0b8010030540901c110880b83240400c1501c000780b80000405407044220f00b7010031141501c110880b80100305407658000440b8
  | 8, 1, 13 => 0x100301c000443702d3780100305479004000440b80100305407000117080b8010030544e000110e80b800c1501c000441402dc080100302407000110dc0b801003054b917c000440b80100305407001b70440b80000401c00044370f00b701003054070440e0880b80100311407000110dc0b8010a000c1501c000440b8010031441501c000380b80e40400c1501c000a01180100305407018110bc0b8011b000c1501c000440b8
  | 8, 1, 14 => 0x125d00c1501c000440b8010031441501c000440b801003054070001e0bc0b80101501c000443c5ac0b801003054070442202cc8801003054000443a02e2180100301c000440e0dc0b80000400c07018110dc0b70000400c15004000380b7011f200c1501c000440b801003054070001127c0b8011b600c15000110e80b801003054072b4000440b8010d700c1501c001a00b82280400c1a01c000440b80100306807000111e80b8
  | 8, 1, 15 => 0x100333407000110dc0b80100305407000116bc0b801003054070001e08c0b82280400c1501c000446f80100305407000114bc0b8010030553f01c000440b80101501c4e000110f00b80100305401658000440b80100305407018001a00b8010039781501c000440b80108100c1517c000440b8010030540709c001a00b80000400c1a01c0003c0b701003054f001c000440b8010032d015000110e80b80000400c1501c1e0880b7
  | 8, 2, 0 => 0x10039881501c000440b800c1501c00044570500b89840400c1501c000440b801003054072ec000440b80100305407138060440b801003054070006802c9c80000400c070001e0dc0b7010030566001c000440b80e40400c15370070001180000400c15004000440b70000305407000680500b73b80400c15000110e80b897c0400c1501c000440b8000e100c152e4000440b70000400c1501c001d00b70100301c000443702cc88
  | 8, 2, 1 => 0xe404388030540700011801003054000443a6d40b83b80405407000110f00b80100305407002630440b80000400c1501cdf0000b7010030540717c110880b80000400c1501c002380b701003054b909c000440b8010030687601c000440b80100305407000351a00b80000400c153a4000440b7010037e41501c000440b8010b405407000110f00b8000042b01501c0015c0b70100305407044228ec0b80000435c0901c000440b7
  | 8, 2, 2 => 0x9940400c1501c000440b800c1501c00124110500b82280400c1501c000380b80100301c5f000110dc0b80003901003054000443a7010032dc1501c000440b87800400c1501c000440b80100305400044220e80b80100305407138000780b80100314415004000440b8010030566401c000440b8010032d01501c060440b80000400c2e01c350440b7010ac00c15000110e80b83740400c1501c001a00b82280400ca201c000440b8
  | 8, 2, 3 => 0xee00c1501c3e0440b70100305407850000440b80100305407000680dc0b8010032d01501c000780b8010d700c1501c110880b80000400c1501c400440b7010ac05407000110f00b89980400c1501c000440b800c1501c000443a0500b801003054070006d0440b80e40400c1501c002ac1180100305407000118200b80e40400c15004070001183240305407000110500b80100301c00044590dc0b83b80400c1501c060440b8
  | 8, 2, 4 => 0x3b80400c1501c000780b8010030b8150d8000440b801003054070006802cfb80000400c1501cf40440b7010039a01501c000440b82280400c1501c000440b80e40400c15024070001180100305407000118580b8010030553801c000440b8010035b01501c000440b8000390101501c000443c7010030566701c000440b80e40400c45054070001180101501c00044220f00b83e40400c1501c001a00b80100305400078110e80b8
  | 8, 2, 5 => 0x10030b81501c001a00b80000400c1501c0003c0b700c1501c000442f0500b800e1f05407000110500b80e40400c1501c000440e89a40400c1501c000440b80003901003054070181170100305407018110880b8010030540709c110880b8010030556001c000440b8010d700c07000110dc0b801003054076e8000440b80000400c1501c002600b701003068070001116c0b80100306815000110e80b8010ac00c1501c060440b8
  | 8, 2, 6 => 0x301c00044370500b701003054070181e0440b80101a05407000110f00b801003054070001e1040b8010ac00c1501c000780b80100301c06000110dc0b80000400c150b0000440b70100301c27000110dc0b80000400c1501c000940b7010030547e01c000440b801003054070442202c9c80101501c000443c3400b80101501c00078110f00b8010030547601c000380b80000305407044220500b70121200c1501c000440b8
  | 8, 2, 7 => 0x10030681501c060440b80110d00c1501c000440b82280400c15004000440b83740400c1501c110880b8010c700c15000110e80b80100305401000111e80b8010030547601c000440b8010036881a01c000440b80100301c000443702c9c80100305407000113300b80100347c1501c000440b80003901003054070001e701003054072e4001a00b8010030566a01c000440b80000400c1501d060440b701003054070001e0880b8
  | 8, 2, 8 => 0xe40400c1501c000380b80108100c1501c001a00b8010039b41501c000440b83740400c07000110dc0b80000400c1501c0043c0b70126c00c1501c000440b8000042041517c000440b70100305560004000440b80e40400c1514c070001189ac0400c1501c000440b80100301c000d4110dc0b80000400c1501c004300b76380400c1501c000440b80000400c0901c000380b701003054000443a02c738010034981501c000440b8
  | 8, 2, 9 => 0x400c1501c004580b701003068070001115c0b83e40400c1501c110880b80107700c1501c000440b8010030567101c000440b80100305407044220dc0b80101501c000443c02c7380000400c1a01c001a00b7010030681501c000780b80127000c1501c000440b8010039bc1501c000440b8010c705407000110f00b80e40400c1501c5f00011801003054079b8000440b8000dd00cdc01c000440b700c1501c4e000110500b8
  | 8, 2, 10 => 0xe40435c03054070001180100305407100000440b8010030b81501c110880b80100301c000443702cfb8011e500c1501c000440b83b80305407000110500b80100301c000443702dc983e40400c07000110dc0b80127300c1501c000440b80100305407044229c80b82e80400c1501c000440b80100305476004000440b80100305407000118100b800cb405407000110500b80100305407000114480b8010c700c1501c060440b8
  | 8, 2, 11 => 0x100306807000110e80b80e40400c1501c270001180100306807000110840b89d00400c1501c000440b80000400c15000111480b701003054072e4110880b8010030b807000110dc0b83240400c1a01c000440b88440400c1501c000440b80003901003054cb0001170100305407000114240b80100306807000490440b801003054070001e10c0b80100305407000b20440b8010c700c1501c000780b82280400c1501cf40440b8
  | 8, 2, 12 => 0x127700c1501c000440b801003054010001116c0b80101501c000443c02e2980100301cb9000110dc0b834c0400c1501c000440b8010030567601c000440b83840400c15000110e80b80003900c1501c00044147010036881501c000440b800c1501c00044220500b80100305407000119d40b8010030547901c001a00b80000400c5301c000440b72b00305407000110500b80100305407368000440b80e40400c1501c06000118
  | 8, 2, 13 => 0x3840405407000110f00b800c1501c00078110500b801003054073dc000440b80000400c1a01c110880b70100306807000110bc0b80100305407000113bc0b8010035a01501c000440b83e40400c1501c001e80b80000400c07000111640b70100305407418000440b80e40400c1501c000d411800c1501c00044147e80b83240400c1501c00044c8801003054000443a0f00b80108100c1501c110880b80000400c150d8000440b7
  | 8, 2, 14 => 0x3240400c1501c000380b80000400c15530000440b70100305407000490380b801003054000a0110e80b80100305407344000440b80000400c0709c000380b73840400c1501c060440b80127900c1501c000440b800c1a05407000110500b801003054000f8110e80b80108100c07000110dc0b80000400c1501c001a00b7010039e01501c000440b801003054000443a0500b8010030545601c000440b80e4dd0100305407000118
  | 8, 2, 15 => 0x10031441501c001a00b80101501c000f8110f00b80100305400044bc0e80b800c157ec07000110500b80e4f9010030540700011801003054070000e0e80b83e40400c1501c880440b801003054010008b0440b801003054070006802c9d80e40400c1501c000443780100305407018110f00b80100305407001250440b80101501c000443c0500b80100305407000117980b801003054070002d0440b80100305407000119e80b8
  | 8, 3, 0 => 0x10a700c1501c000440b801003054070183e0440b831c0305407000110500b8000041dc1501c000440b701015024070001102c7383240400c1501c000440b80101501c000a0110f00b80100306807138000440b80100305407018110500b84f00405407000110f00b83840400c1501c000780b80000400c1501c113100b70e40400c1501c000450c80127b00c1501c000440b80100305407044680880b80100305407000050380b8
  | 8, 3, 1 => 0x1003054010001115c0b801003054dc000110e80b80100305407018280440b80100305407000110140b80100305407000110e80b80e40400c2e05407000118010030b81501c000d00b801003054070001e0f00b8010030547901c110880b80127c00c1501c000440b80100301c00044680dc0b80000400c15004001a00b70100305407000110840b800c1501c000441402c73801003054ea01c000440b80100305407000111340b8
  | 8, 3, 2 => 0x100387c1501c000440b80000400c070000e0dc0b7010033a01501c000440b80000400c15004000449d73b80400c1a01c000440b801003054070003e0780b80e40400c1501cb9000118010031e407000110dc0b80100305407000114200b801003054070001e0500b801003054079f8000440b84380400c1501c060440b8010032d01a01c000440b80000400c1501c0e0880b70100305407000119f40b8010030548f01c000440b8
  | 8, 3, 3 => 0x400c4509c000440b7010035781501c000440b8010034d41a01c000440b80100305400648110e80b801003054070001108c0b8010030540700011a040b83240400c15004000440b80100305401000490440b84c00305407000110500b80000400c1501c110880b70101537007000110f00b801003054fa01c000440b80128000c1501c000440b80100305407000280780b8010e200c15000110e80b8010039fc1501c000440b8
  | 8, 3, 4 => 0x2280400c1501c001a00b8010a000c07000110dc0b80003901003068070001170100305407138000380b80100306807000110880b8010e205407000110f00b80100305407000117dc0b8010c500c1501c000440b80100305407000b20dc0b80000400c07000110dc0b7010ac00c1a01c000440b80100305401000110e80b801003054dc01c060440b80e404204030540700011801003054070181119c0b8010030540700011a080b8
  | 8, 3, 5 => 0x10030547901c001e80b80123c00c1501c000440b801003054dc01c000780b80100301c000443727c0b801003054070182b0440b8010e200c1501c060440b80100305407000113780b801003054000443a02d3780100305407000115ac0b80100305409000110e80b8010030540704c000440b800004054000443a0f00b70100311415000110e80b8010031441501c110880b80000400cae01c000440b701003054070442202c9d8
  | 8, 3, 6 => 0x3b80400c1501c000380b8011b600c1501c000440b80100305407444000440b83840305407000110500b801003054000440e0e80b80100314407000110dc0b80000400c15004110880b701003068070001e0440b80100305407a10000440b80100305407138000440b80000400c15018110e80b70128300c1501c000440b80100305401000110bc0b8010032d01501c000380b80100301c000443702c9d80101500407000110f00b8
  | 8, 3, 7 => 0xc1501c00044148780b80128500c1501c000440b8010030547601c001a00b8010032d01501c000440b8010c500c15004000440b8010e200c1501c0004473801003054000443a02cc880000400c01000110dc0b7010e200c1501c000780b80e40400c1501c0004468800c1501c000443c0500b80101501c000443c02d3780101502407000110f00b8010030540101c060440b8010030557701c000440b80104505407000110f00b8
  | 8, 3, 8 => 0x101501c000462a0f00b800c1501c000f8110500b8010ac00c1501c000380b8010030540101c000780b80e40400c151e4070001183740400c1501cdb0440b83b80400c1501c000440b8010030540104c000440b801003054070442202e878a180400c1501c000440b8010030540901c060440b80101501c000440e0f00b80100346015000110e80b80000405407018110f00b70000400c150001e0e80b7010031141501c060440b8
  | 8, 3, 9 => 0x10034d41501c000440b8010039141501c000440b8010030540901c000780b8010c700c1a01c000440b800004054070001e0f00b70100305407730000440b8010031141501c000780b80100305401138000440b800c1501c000a0110500b80000429c1501c000440b70101501c000443c02cc880003901003054070000e701003054070000e0880b801003054000443a77c0b80100305407018110380b80128800c1501c000440b8
  | 8, 3, 10 => 0x10032d015004000440b80e40400c1501c001a00b800039010030540700011701003054070001e0380b80000400c1501c000d00b70000400c1501c880440b70000400c1501c060780b7010030540732c000440b8010ac00c1501c000440b82280400c1501c110880b8010030557901c000380b80100305407000116d40b801003054070447a0880b801003054070001e0c80b80100305407001630440b8010030545f000110e80b8
  | 8, 3, 11 => 0x1003a241501c000440b80100305401000115240b80110100c1501c000440b8010030557901c000440b80101501c5f000110f00b80100305407000117e80b83b80400c15004000440b80101a0540801c000440b8010030681501c000380b80000400c152ec000440b72280400c07000110dc0b80100301c000447a0dc0b83b80400c1501c001d00b800c1501dd9000110500b801003054070001153c0b800c1501c00045c10500b8
  | 8, 3, 12 => 0x100305407000114f80b800c1501c00044147600b8010030681501c000440b8010034d415004000440b80108100c1501c3f0440b8010030568a01c000440b8010030540717c060440b80e40400c5105407000118010030547901c0016c0b80100305407001720440b8010d700c15000110e80b80100305407000684240b801003054070001e0440b800c1537007000110500b83740400c153dc000440b8010031141501c850440b8
  | 8, 3, 13 => 0x400ccf01c000440b7010d705407000110f00b80100301c00044373300b8010c700c1501c000380b80003901003054010001170100305401000110880b80100305406000110e80b83880305407000110500b8a2c0400c1501c000440b80100305427000110e80b8000f900c1501c001e80b70100305407000689d40b8010ac00c15004000440b8000c900c1501c00044c870000400c1501cfd0440b7010030547601c110880b8
  | 8, 3, 14 => 0x101501c27000110f00b801003054000d4110e80b8010d700c1501c060440b801003054076f8060440b800c1500407000110500b80100301c000443763c0b801003a341501c000440b8a300400c1501c000440b801003055fb01c000440b801003054000443a6440b801003054000443a02c9c8010030547901c5c0440b8010030540717c000780b8010031d807000110dc0b801003054070000e02c73800003054000443a0500b7
  | 8, 3, 15 => 0x100306815004000440b8000043881501c000447370000400c5101c000380b700c1502407000110500b83740400c15000110e80b801003a381501c000440b80001501c000443c0500b700c4505407000110500b80000400c1501c004240b701003054070001110c0b80000400c1501c002c80b7010c700c1501c000440b80100305407098000440b83840400c1a01c000440b801003054010001e0440b80101501c06000110f00b8
  | 8, 4, 0 => 0x101501c000d4110f00b80000305407018110500b70120100c1501c000780b8010d700c1501c000780b801003054070445b0880b801003054a201c000440b801003054076f8000780b80116e00c1a01c000440b80000400c1501c5c0440b70100305407000111e00b80100306807000110f00b8010030540709c060440b800c1501c000441402d378010030681501c000449c80e40400c1501c110880b80101501c000443c02c9c8
  | 8, 4, 1 => 0x3e40400c15000110e80b80100306807001a10440b80128f00c1501c000440b8010030540709c000780b80100305407018350440b80100301c000445b0dc0b801003054000443a0dc0b80e48a010030540700011801003068070003e0440b80e40400c1501c000447a83740405407000110f00b801003054000443a78c0b80e40400c07000110dc0b8010030540d01c000440b80100306807000110500b800c1501c000440e0500b8
  | 8, 4, 2 => 0x1003a481501c000440b801003a441501c000440b80100301c002c8110dc0b8010c700c15004000440b83740400c1501c060440b8a400400c1501c000440b800003054070001e0500b73240400c1501c001a00b82280400c152ec000440b8010030541c01c000440b801003054000443a02cfb80100306807000280440b80100305407000491a00b80113000c1501c000440b800c1501c000441402cc880100305407018000780b8
  | 8, 4, 3 => 0x400c1501c004940b701003a501501c000440b8000044041501c000440b73740400c1501c000780b80101501c000443c02cfb83840400c1501c000380b800c1501c006ac110500b80100305407018540440b83e40405407000110f00b8010030b815000110e80b80100305407000350780b80101501c00044370f00b80000400c1501c3f0440b70100305407000680e80b801003a4c1501c000440b88440400c07000110dc0b8
  | 8, 4, 4 => 0x1003a581501c000440b80102e05407000110f00b801003054a801c000440b80003901003054070010c701003068dc01c000440b80000400c1501c680880b701003054070001e0940b80100305407000119300b801003054b9000110e80b8a540400c1501c000440b801003054070000e0f00b83e40400c1501c060440b801003054073f4000440b800c1501c5f000110500b80e40400c151d8070001180100305407018110dc0b8
  | 8, 4, 5 => 0x100305407000110f00b8010030b81501c060440b80000400c07000680dc0b7010030698701c000440b801003054070001e0dc0b8a600400c1501c000440b801003054070003e0380b8010030540700068a080b801003068074d0000440b8a5c0400c1501c000440b80100305407044570880b80000400c1501cdb0440b701003054070000e0500b8010030540700068a040b83840400c1501c000440b8010030681501c0003c0b8
  | 8, 4, 6 => 0x228042d01501c000440b80000400c1a000110e80b70100305407000110500b835c0305407000110500b80100305407000118780b80100301c00044570dc0b8010d70540901c000440b80100305407000280380b8010e200c1a01c000440b80108100c15000110e80b80000400c1501c000140b70116e00c1501c000440b80000400c1501cab0440b70101501cb9000110f00b83e40400c1501c000780b80100305407044229e80b8
  | 8, 4, 7 => 0x108105407000110f00b80129a00c1501c000440b800c1501c27000110500b80e40400c1501c000445b80112a00c1501c000380b8228c900c1501c000440b80100305407138001a00b84f00400c1501c000440b8010030b81501c000780b8010030680101c000440b83240400c1501c110880b8010030b81501c350440b8010030557501c000440b801003054072e4060440b8010030540700011a640b801003054a801c5f0000b8
  | 8, 4, 8 => 0x10030680901c000440b83240400c07000110dc0b80100305407000ca0440b80100305407044229f40b80000406807000110f00b70100301c00124110dc0b8010031141a01c000440b801003054e301c000780b84380400c1501c000440b8a6c0400c1501c000440b8010c700c150b0000440b83840400c15004000440b801003054070001e7a00b80100305407044220e80b80000400c7e01c000440b700c1501c06000110500b8
  | 8, 4, 9 => 0x1003054dc01c000380b80100305401000110f00b80100305407640000440b80108100c1501c060440b80000400c153dc000440b7010030547901c4e0000b80100305407000112f00b80000400d1f01c000440b701003054072e4000780b800c1501c000441402c9c8
  | 9, 0, 0 => 0x100305407018000440b8010030540709c000440b8010d700c1501c000440b8010030540717c000440b80000400c1501c000780b701003054070001102cc880100305407000110380b80000400c1501c060440b701003054070001102d378010030540901c000440b80000405407000110f00b7010031141501c000440b8010030540101c000440b80000400c15000110e80b7010e200c1501c000440b801003054dc01c000440b8
  | 9, 0, 1 => 0x1003054070001102c9d80000400c1501c000440b70000400c1501c000380b7010030547901c000440b80100305407000111a00b80000400c1a01c000440b70108100c1501c000440b801003054072e4000440b8010030b81501c000440b801003054070001102cfb83e40400c1501c000440b80100305407000110dc0b83740400c1501c000440b80100305407000350440b801003054070001102c9c80000305407000110500b7
  | 9, 0, 2 => 0x100305407138000440b80000400c07000110dc0b70000400c1501c110880b70100305407000110bc0b80100305407000110e80b83240400c1501c000440b80100305407000490440b801003054070001115c0b80000400c1501c001a00b701003054070001116c0b80e40400c1501c000440b8010030547601c000440b82280400c1501c000440b80100305407000111e80b80000400c15004000440b7010031441501c000440b8
  | 9, 0, 3 => 0x100305407000280440b801003054070003e0440b80100305407000110500b80100305407000110f00b83840400c1501c000440b801003054070001102c738010c700c1501c000440b8010030681501c000440b801003054070001e0440b80003901003054070001170100305407000110880b8010ac00c1501c000440b83b80400c1501c000440b8010032d01501c000440b8
  | 10, 0, 0 => 0x400c1501c000440b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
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
  | 0, 0 => 0xff00ff0003f00f07c0001ff83f8fffffffff803e0380f8e07e1cf1bffffffff0000000000078000337000000003ffffffffff00000000000000000fffff000003fffffc003fffffffc00000000001e0000cdcffffffff03f00f07c0001ff83f8fc3c3c3c3803e0380f8e07e1cf1b
  | 0, 1 => 0xcccccccc000000000007800033733330000000000000001e0000cdcfff00000e0000fe0003800003fe3f333c00000000000001e7e00fdfffffffff0000000000000000000000000003ffffffffff00000000000000000fc000000003fe000000000000003f000000000ff8000000
  | 0, 2 => 0x1ff07f1fc1c7e078c393fffffffff000000000ff8000000ffff0000fc000ff8003fe0003ff3fffffffc0000000000fffffffffffff000000000f00000000003f83c3c03c3f8fc1c39f07e001e3f18cccccccc038e600739879c66b37800000003fe39800000fff19a000
  | 0, 3 => 0xf0f0f0f0e00f800000381f873c0ffffffffc0e39801ce61e719acde0000fffffc000ff800001fffc00ffc03fc000fc03c1f00007fe0fe3ffff0000038e600000079c66b373fffffffff0003fe000ff8000ffcffffffff000e000038001f863c6c03fffc03ffc003ff00ffffe001f
  | 0, 4 => 0xff00000000000f00000000003f83fffffffc00003c0000000000fe0ffff000000000000000780003373fffc0003f000000000ff8000cdc00000000038e600000079c6680003c3c3c3c7fc1fc7f071f81e30e40000000003fff007ffc01fffc00c000000000fc0000000007fe0000
  | 0, 5 => 0xc0c0c0c0000e000038001c06306bffffc3c3f03e3fe0f8fffe1cfffffffffffe00000e0003800003c63c003c0000fc0000000007fe0f0300000000e00f800000381f87000330cf30cffe0643fc19e1f185cc200000000e3ff800000381fff0003c003c0000000000000007e00f03
  | 0, 6 => 0xffff03fff007ffc01fffc00ffc03c00000003c0000007e00fe3f0f00000e00000e0003800003c633333030000380000e01e7018cde0000000000000fffffc000003ffc00000003f1c67fe319e18e65321cccc333300719000c64783997374000000038e3f839cfe000000000
  | 0, 7 => 0xf000f000e00f800000381f873c0c00000003803e0380f8000000000f0f0f0f0038e600739801c06306bfffffffc00003fffff000000fffcccc00000000000000078000337003fc03fff03fc3e0ffff801f01c00000000fffffffffffffffffffffc03fc03f03fc3e0ff007fe0fe3
  | 0, 8 => 0xcccc0000000000000007800033733330000000000000001e0000cdcffffff00fff00fffc03ffff83fffc3c3c3c3803e0380f8007018c1a00000000038e600739800000000003fc03fc0fc03c1f00ff801f01cf0f0f0f0000e000038001c06306bffffc3c3803e0380f8e07e1cf1b
  | 0, 9 => 0x33333333038e600739b863994c87f3f3f3f38e3f839cfefe7f9efdfffffffff000e000038001c06306bfffc000000000000001e0000cdcff0000ff000fff003fc00007ff83c3c3c3c00fc0000000007fe0f0300000000e00f800000381f870003fffffffc0fffffffff007ffffff
  | 0, 10 => 0x38e600000079c668003ff30000000003c00001e0000ffcfc00fc000380000700001fe03f0ffc03fc000000000000007e00f0300000000fc000ff8003fe0003ff000000003f03fc3e0ffff801f01cffffccccff8e6fff39bffc66bffb3330000000000000001e0000cdc
  | 0, 11 => 0x3f0000000001ff80003fc03fc03803e000000e07e1cf030000000000000fffffffffffc003c303c30000380000e0007e18f1bcc00cc000380000700001c603308cccfffffffffffffffe1ffff323ffffffff03fff007ffc01fffc00f33333333f000000000ff8000cdc
  | 0, 12 => 0xcccccccc000e000038001c06306bf3f3c3c000000000001e0000cdcff00ff0003f0000000001ff83c0fc303c0000000000000007e00f1b0f0f0f0fe00f8f1fc1f81f870393ff30000000000000001e0000cdcff00000000000f00000000003f83fffffffc0fc03c1f00000000fe0
  | 0, 13 => 0x3ffffffffffe1ffff32300000000e00f80e03e0000000003333333300e39801ce6007018c1a00ff00ff03f000f83fc01ff80073ffffffffffffc00000000000fffccccccccfc719ff8c67863994c84cccccccff1c67fe319e18e65321
  | 0, 14 => 0xfffff00739bfffffc003ffc3ffc38ffe3f9ff8e07ffcffbffffffff038e600739801c06306b030303000e39801ce6007018c1a0000000000000000000000000000cccfffffffffffffffe1ffff323ffffffff03f0000000001ff83c0ccccccccfffffffffffe1ffff323
  | 0, 15 => 0xffffffff0000000000001f803c0f33300003f000000000ff8000cdcf0f0f0f01ff07f1fc1c7e078c393c03fc03c7001c060071ffe03f07cccccccce00f80e03e001c063068000000000e39801ce6000000000ffccffcc03fe6f07f9879ffebffffffffffc0e00001c00007180cc2
  | 1, 0 => 0xffccff00000000000007800033703c3c3c3f803e0380f81f81e30e4f0f0f000e00000e000381f803c6f3333333000000000001e0000cdcfccc000000000000000780003f730f0f0f0c71f87c63e101f079c3aff00ff00ffffff07c03fffffff8ffffc00000fffc01fff007fff003
  | 1, 1 => 0xffffff0003f00f07c0001ff83f8f333330000e00001c001e7180cdeff00ff00fc0ff0f83fffe007c073ffffffff803e0380f8e00000f18f0f0f0f00000000000001f803c0c00000003ffffffffffffffff000ffff000003fffff800001ffffff303030303803e0380f8007018c1a
  | 1, 2 => 0xffffffff00000f00000780003ff3fffc00000fffc01fffff8000ffc0000fffffc000007ffffe000000ffc03fc03f03ffc1f00ff801ffe300000000fc000000003fe0000000000000000000000000ffffffffff0f0f0f0e00f80e03e381f873c6ffffffffff000000000ff8000cdc
  | 1, 3 => 0x3fff00000001fffc003c3c3c3c3803e0380f8e07e1cf1bff00ff0000000000000000000003fffc0000000000000000000000033333333038e6ff8c6479c668c87333333300e398000001e719acdcffffffff00000000000000000003333000000e398000001e719acdc
  | 1, 4 => 0xfffff0e03e3fffffc003fffffffff03fc3e0ffff801ffffcccccccc03fff007ffc79ffff37f3330000000000000001e0000cdcf0f0f0f0fc0ff0f83ff81f873c6c00000003f0003fe000ff800000000000000000000000007800000000003ffffffffc01fffffffff003
  | 1, 5 => 0xff00000003f00f07c0001ff83f83fffffc03f0003fe000ff8000ffccc00cc0003f0000700001ff8330b33333333ffffc01ce6ffffffcde00000000e00f80e03e381f873c6c000000038ffe000000e07ffc000cccc0000038e6007398780003373333333300ff9801ce61e7ffacde
  | 1, 6 => 0xffffffffff8e6fff39bffc66bff8cccccc03f1c03fe300e18e60321ccffccfffc0ff0f83fffe007c07000000003ffffc0000000000000000000000038e600739879c6680033333fffc0fffc01fff1e7fffcdf000000001ff07f1fc1c7e078c003fffffffc0e39801ce61e719a000
  | 1, 7 => 0xffccffcc038e600739879fe6bf7c033003300e39801ce61e001a01c00000000ffffffffffc000000003fffffffff03fc3e0ffff801f01c0000000003f00f07c0001ff80003fc000003ffffffffff000000fe00000000003f00f07c000000000033330000000000000001e0000cdc
  | 1, 8 => 0xf0f0f0f0fffff0e03e3ffffffc6ffffffc000e00001c001e7180cdeffffffffffffff07c03fffffff8ffffffffc7fc1fc7f071f81e30e4ffffffff00000000000000003ffffffffffc0fc03c1f00007fe0000f000f0000000000000001f803c0fc3c3fffc0fffc01fff007fff003
  | 1, 9 => 0xffff0000fc000ff8003fe0003ff000000003f03e3fe0f8000000000ff00ffff03ffff07ffc01fffff8c0003fc000fc0001f00007fe00030000000003f00f07c0001ff83f8f333333300e39801ce61e719acdeffffffffffffffffffc000000000000000000000000000000000000
  | 1, 10 => 0xffff0000fffffff8003ffffffff003fc03fff03fc3e0ffff801f01cf0f0f0f0e00000e000381f803c6ffffffffff0003fe000ff8000ffc00000000ffffffffffc01ff8000000000003ffc0000000ffffe0000ffffffffe00f8ffffff81f873fffc3c3c3c000000380f8000000f1b
  | 1, 11 => 0xfcccfccc038e600739879fe6bf7ffffffffc0fffffffff007ffffffffff0000ffffffffffffe0003ff000000003f0003fe000000000000f0f00000e00f80e03e3800003c63c3ffc3fff03fc3e0fffffe1ff1f00f000f0e00f80e03e3800070063fc03fc000fc03c1f00007fe0000
  | 1, 12 => 0xff00fffc0ff0f83fffe007c07003c003c3803e0380f8e0001c018ffffffff000e000038079c06337800000003ffffc3e0ffffffff000ffffffff03fe6f07f9879ffebfffffffffffffffc00000ffffff000ff00ff00ffffffffffc01ff83f8f3333fffc0e39801ce61e719acde
  | 1, 13 => 0xff00ff0000000f07c00000003f8fc3c3c3c3ffffffffffe07e1cf1b33333333fc000ff8003860000c80003c003c7fc1fc7f071f81e30e4cccccccc03fe600739879ffeb37bfc000003f0003fe000000000fe0fff0fff003f00f07c0001ff83f8c00000003ffffc00000000000000
  | 1, 14 => 0xff00000003f00f07c00000003f83fffc3c3ff0003fe000ff8000ffc00330033fc0190f806786001400000000003803e0380f8e07e1c000cccc00cc000e600039878006b373c003c0000fc03c1f00007fe0f03fffff0f000000f0000001f803f8ffffffffc0fc03fffff007fe0fff
  | 1, 15 => 0xf000f001ff07f07c007e078c380000000000fc0000000ffffff000fcfcfcfce00f80e03e381f873c6c00000003ffffc380f8ffffff000f0f0f0f000000000000000000003fffc0003f000000000ff8000000ccccccccffffffffffc79c66b37bfffffffff0003fe000ff8000000
  | 2, 0 => 0xffffffff0380000700079c60337bffc3ffc3803e0380f8e07e1cf1bffffffff03fff007ffc01fffffffc3c3c3c3803e0380f8e07e1cf1bfffc0000e0000fe0003f80003ff3fc03fffc0fc03c1f00007fe0fe300000000fffff000003fffffc003cfcfcfcf803e0380f8e1fe7df3b
  | 2, 1 => 0xfffffffffc719ff8c67863994c87ffffffffffffffffffe07e1cf1bfffffffffffff0e03e3ffffffc6c000000000e39801ce61e719acde000000000000000000078000337003fc3fffffffc3ffffff81ff01c33330000fc000ff8003860000c800c0c0c0c71c07c6301018061020
  | 2, 2 => 0xffffffff00000000003ffffffffff3f3f3f00e39801ce61e719acdecccccccc03fff007ffc79c66b378cccc0003f1c67fe319e18000320cccccccc038e600739879c66b378cccccccc00003fe319000000321ff00cc0003800f0700001c603f8b333333300fffc01ce61e7fffcde
  | 2, 3 => 0xfffff0f0fc000ff8003fe0003ff3ff300003f0003c0000ff8000ffccccc000003f0000000079ff833700000cccff1c67fe319e18e6532100000000fc000000003fe00000000c0c0c0c7fc1fc7f071f81e30e4ffffffffe00f80e03e001c06306bfffc03fff03fffe0ffff801fffc
  | 2, 4 => 0xc0c00000e00f80e03e0000003063fffc0003f0003fe000ff8000ffcffccffcc038e600739879c66b37800000003f03fc3e0ffff801f0000033fffffffff0fffff87fffc00c03c003c3f03fc380f8ff801f01833333333fc719ff8c67863994c84003c003c7001c060071f8003004
  | 2, 5 => 0x3fffffc003fffffffc0fffc01fff1e7fffcdfcfcfcfcf038e600739879c66b37803fc03fff03fc3e0ffff801f01ccccccc000000000000078000337333300003ffffc00000ffffffcdc0000000003f00f07c00000000003fffffffff0003fe000ff8000fff
  | 2, 6 => 0xcccccccc00000000000000000003c3c3c3c000380000e0007e18f1bfffffffffff00fffc03ffff83ffffc03fc0000003c0000000000fe0f0fff0ffe00f80f83ff81f873c7fff33ff3000380000e0007e18f1bfffffffffc000ff8000000000003ffffffffffffc00000fffffffff
  | 2, 7 => 0xf0f0f0f0e3ff80e03e381fff3c6c03ffffffffffc3ffffffffff01f00000000fc000000003fffffc003ffffffffffffffffff000000fff0000000000000fffffc000000003fc03fc3c0fc1fc1f07007fe3fe3f0f0ffffe00f80e03e381ffffc6c000000000ff98000001e7ffa000
  | 2, 8 => 0xffff03fff007ffc01fffc00c3c3c3c3c00003c7f070000000e4ffffffffe00f80e03e381f873c6fc3c3ffff803e0380f8e07e1cf1b33333333fc719ff8c67863994c87fffffffc00003fffff000000fffccccc0c00000000000078000337000000003ffffc01fffffffff003
  | 2, 9 => 0xffffffff03fff007ffffffffffffffc00003f0003fe000e00000ff8ffffffff00000ff8c64000003ffffc03fc000fc03c1f00007fe0fe3ffffff00e00000e000381f803c6ffffc0003803e0380f8e00000f18cccccccc0380000700001c60330bfc000003f0003fe000ff8000fe0
  | 2, 10 => 0xffccffcc03fe600739879ffeb378000000000fc0000000007fe0000ffffffff038e600000079c66b37000000003ffffc00000ff8000000cfcfcfcf038e60073987fc7ef3fb33ff33fc0e39801ce61e719acdeffffffffe00f80e03e000000000000000003f0003fe000ff8000000
  | 2, 11 => 0xfcccfccc03fe600739879ffebf7ffffc0003ffc03fff00ff8000ffc00330033fc0ff0f83fffe007c070000003fc0fffc01fff007fff003ffffffff00000ff8000000003ff33330000000000000001e0000cdc00000000038e600739879c668000000003fff03fc3e0ffff801f01c
  | 2, 12 => 0xffff0000fc000ff8003860000c800003fffc0fffc01fff007fff003ff00fc0003800f0700001fe03f8ff3f0000000000000001e0000cdccccccccc038e600739879c66b37bfffffffc00003fffff000000ffff0f3f0f3fc0f90f83e787f877c6fffffffff8ffe3f9ff8e07ffcffb
  | 2, 13 => 0xf0f0f0f0e00f80e03e3800003c63ffffffffffffffe000ffffffffcccccfcfc038fe0073f879fe7b37ffffffffff0003fffffff8000fffffff000000000ff8000000003ff3fc03fc000fc03c1f00000000fe0cccccccc000e000038079c06337bffff3333f0003fe000ff8000ffc
  | 2, 14 => 0xffccffcc03f00f07c0001ff83f8c000333300fffc01ce6007fff002f0f00000fc0000e0003fe0003c60000000000000000000fffffffffff00cc0003f00f07c0001c603f8bffff33300e39801ce61e719acdeff0fff0f03f00f07c0001ff83f8ffffccccff0003fe319ff8000ffd
  | 2, 15 => 0xffffffffffffe000000000000003f1c67fe319e18e65000ffffffff03f00f07c0001ff83f8c03fc03fc000003e0ff00000001cccccffff038e6007ffc79c66b37c0c0c0c0ff1c67fe319e18e65321ffccff0003f00f07c0079ff83ffc0003ff300ff9801fe6007ffa003
  | 3, 0 => 0xfc000ff80000000000003c3c3c3c7fc1fc7f071f81e30e4fcfc0000fc0000e0003fe0003f73ffffffff8000038000e07e00f1bff00ffff03f00f07c0001fffff8c00000003ffffc01fffffffff000ccccccccff8e600739bffc66b378000000000ff9bc1fe6000000000
  | 3, 1 => 0xf0f0000f80003e001f87000fffffffffffffffffff1e719acdeffff00fffc000ff8003fe0003ff000000003ffffffe000ffffff0000000ffff03fff007ffc01fffc00c003c003ff03fc3e0ffff801f01c00000000fc0f8000003fff870003ffc3ffc3803e0380f8e07ffcffb
  | 3, 2 => 0xccccccff038ff0073fc79c67f378000000000fc03c1f0000000000000000000e38fe0e73f8000000003fffffffc00003c7f07000000fff00000f0f1ff07f1fc1c7e078c39333ff33fffe3fc3fcfffff19fcde00cc00cc000e6000398780068073c3c3ffff8fffc39fffe07ffff1b
  | 3, 3 => 0xffff0000038e6007398780003373fffc0003f03e3fe0f8ff8000ffcfc00fc0003f0000700001ff83f0ffc03c0000fc03c0000007fe0fe300ff0000fc0ff0f83fffe0000073ff33ff3000003c00001e0000ffcffff00fffc0ff0f83fffe007c073333333300e00001c001e7180cde
  | 3, 4 => 0xfffffffffc000ff8003fe0003ff003fc03fff03fc3e0ffff801f01cffffffff03f00f07c0001ff83ffc00cc00cff1c67fe319e18e65321ffcccccc038e6f0739879c66bffbfffffffff03e3fe0f8fffe1cffff0f0f0f0e00000e0003800003c6003fc03fc0000000000ff801f01c
  | 3, 5 => 0xf0f03f07007c1c00078c00003fc03c3f03e03e0f8ff801c01cffff000000000f00000780003ff3fffffffc0e39801ce61e719acdeffffffff038e600739bfffffffff3333333000000000001e719acde0f0f00001ff07f1fc1c7e0000393ffffffff803e3fffff000000fff
  | 3, 6 => 0xffff0000e00000e0003800003c6003fc03ffffffc3e0ffffffff01c00000000fc0ff000003fe007c000000000000ff98000001e7ffa000fffffffffc0fffffffffe007ffffc3ffc3fff03fc3e0ffff801f01c0f0c0f0c03f06f07c1878078839000000003fffffc1f00ffffff000
  | 3, 7 => 0xfffff00739bfffffc003ffffffff8e3f839cfefe7f9efdfff00ff0000000f0000001f803f8fff30000000000000001e0000cdcffffffffffffffffffffe0003ff3fffffffc0fc0000000007fe000000000000ff8e6000003ffc6680033333ff300ff9801fe61e7ffacdf
  | 3, 8 => 0xfffffffffffff00000000000000000000003ffc03fff0000000000033333030fc018ff8063863810c87f330000000000000001e0000fdcffccffcc038e600739879ffebffc0003fffc0000001fff000000003ffffffff00000000003ffffffffffffffffc0000000000000000000
  | 3, 9 => 0xffffffff038e600739879fe6bf7fffffffff803e0380f8e07e1cf1bffffffff038e6fffffc000003ffffffffffc0fc03c1f00000000000ffffffff038e6fffffc79c66bfff333333300000001ce6000000cde0000ffff00000000000000000000cccccccc0000000000e18e65321
  | 3, 10 => 0xffffffff038e600739879c66bfffc3c3c3c3f03e0380f8e07e1cf1bffffffff038e600739879c66b37bf3f3f3f00e39801ce61e7f9afdfcccccccc03fe600739879c66b378000003fc003fc000ff00001f00000000f0f03fff007ffc01fffc00ffffffffc0fc03c1f00007fe0fe3
  | 3, 11 => 0xfc0ff0f83fc000000000cccccccff0067fe319e18005321ffff3333fc000ff8003fe0003ff00000cccc0fffc01fff007fff003cccccccc038e6007398780003373cfcfcfcf803e0380f8e07e1cf1bffffffffe00f80e03e3fffffffffc3c3c3c00000000000e07e1cf1b
  | 3, 12 => 0xff000000fc000f00003fe0003f83fffffffc0e39801ce6000000000f000f000fffff000003ffffffc0f33300003f0003fe000ff8000cdc00ff0000fc0000f8003fe00000700ccc0ccff1c67fe319e18065020ff33ff3303f00f07c0001ff83f8c03fc03ffffffffffffff801f01c
  | 3, 13 => 0xffffffff038e6007398780003370c0c0c0c3f1c67fe319e00e04301ffffffffe00f80e03e381f873fffc3ffc3ff803e0380f8e07e1cf1bcccccfcf03fe7007f9c79c7ef3780003fffc0fffc01fff007fff003fffffffffc000ff8003860000c83fc03fc000e00001c00007180cc2
  | 3, 14 => 0xfffffffffc0ff0f83fffffffffff333333300000001ce61e0000cdeffff0000fc000ff8003fe0000000000000000fffc01fff007fff000ffffffff00000f0000001f803f8c00000003ffffc01ce60000000000c0c0c0c1ff07f1fc1c780608313ffffc3c000380000e01e7018cde
  | 3, 15 => 0x3f00f07c0001ff800003c3c3c3c00000000001f81e30e4f0f00000fc000ff8003fe0003c63ffffffff803e000000e07e1cf03ffffffff03f00f07c03ffffffffffc03fc000000000000007fe0fe300000000fffff00000000000000000000003803e0380f8e07e1c000
  | 4, 0 => 0xffffffffffffffffffc01ff83f8c0000000000003fffff000000fffcccc0000000000000007800033700003fffc0000000000007fff00300fffffffc0ff0f83fffffffc07ffc03c0000fc03c1f00007e00fe3fffffffffffff00739bffffff3783ffc3ffff03fffffffff801f0fc
  | 4, 1 => 0xf0f0f001ff00f1fc007e07803933333333000000000001e719acdeffff000003f00f07c00000003f83fc03fffc0fffc01fff007fff003fff0f0f0e00f8fe03e381f873fec3c3c3c3c7fc1fc7f071f81e30e4ffcc0000fc000ff8000780003ff3fffffffc00003ffffffffffffff
  | 4, 2 => 0xf0f0f0ffe00ff0e03ff81f87fc6c0000cccc01c6400319000e650013333ffff03ffffffffc01fffcc8c000000000000000000000000000fffff000fc000ff8003fff803ffc00000003ffffc380f80000000000000ffffffffffffffc01fffc00c000000000fffc01fff000000000
  | 4, 3 => 0xfffffffffc000ff8003ffffffffffffc00000000000000ff8000ffcf0f0f0f00000000000381f873c6c000333300e39801ce600719a002ffffffff03fe600739879ffeb37800000003f0003fe000e1800032000000000ffffffffffffffffc0000003ffffffffffffffe1ffff323
  | 4, 4 => 0xfffff0e73fbfffffc003fffffffc0000000000000000fffffffffffe00f80e03e381f870000cccc0003f1c67fe000e18e65320cc00cc0003f00f07c0001ff8330b3333fffc0e39801ce61e7fffcdf00ff00ff00000000000000000003fffffffc0000000000fffffffff
  | 4, 5 => 0xcc00cc0003f00f07c0001c60330bf3f3c3c3803e0380f8fe7e1cfdfcccccccc03fe6f07f9879c66b37bfffc00cff0067fe019ff8005ffcff0fff0f03f00f1fc1c01ff83f9ffffffffc00003fffff000000fffffffffff000000000000000000033333fffc0fffc01fff007fff003
  | 4, 6 => 0x3f00000000000000003fc03fc000ff9bc1fe6007fe0fe3fffff0f0fffffff83e3ffffffffff3f3f3f3fffffffffffe7f9efdff0f0f0f0e38fe0e03e3f9fe7bc6fffffffc3fffe3ffff8fffffcfffcccccccce38fe0e73f879c66b37bfc03fc000fc0000000007fe0000
  | 4, 7 => 0xffffccccffffffff39bffffffffbc3c3c3c3ffffc380f8e07e1cf1bff000000ffffff00003fffffff8000000003ffffffffff000000000000000001ff07f1fc1c000000000cccccccc0000000000000000000ffc0ffc003fe0f07f8001ffe3fefc003c0000fc03c1f00007e00f03
  | 4, 8 => 0xff00ff00fff00fffc0001ff83f8ffc03fc038ffe3c1f00e07ffcfe300000000fffff000003fffffc003333333338e3f801ce6fe7f9ecdeffff0000fc000ff8000000000003c3c3c3c3ffffffffff00000000030303030e00180e0063803810c07c3c3c3c3f03e0380f8fffe1cf1b
  | 4, 9 => 0xfffff0f0ffffffffffffff873fff33300003ffffffffff1e0000cdcffffff00fffffffffffffff83ffc000000007fc1c000001f81e30000000000000000f0000000000000000000003ffffc00000ff8000000ff00ff0003f00f07c00000000003fffff3f3fe3fbffcfeffff9efff
  | 4, 10 => 0xccccccccfffff00739879c66b37800000003ffffc00000e07e1c00000000000fc000000000000000003fff3fff38fffbf9ffefe7ffeffff0f0f0f0fffff000003fffffc003fc03fc03ffc03c1f00ffffe0fe3ff00000003f00f0000001ff83f80000000038e3f800000fe7f9e000
  | 4, 11 => 0xffff0000ffffffffffc00000000333333333fe39bffce61e719acdefff0fff0ffffffe7fe3fffffffefffff0303f0383fe0e0fff018ffefcfc0000e00000e0003f80003f73c3c3c3c3fffffffffffffffff1bf0f0f0f0e3ff8fe7fe381f873c6f33333333ffffffffffffffffcde
  | 4, 12 => 0xfff0ff00e3f00fe7c0381ff83fefffff3333fffffffffffff19affeffccffccffffffffffc79ffebfff33300003f0003fe0001e0000cdcffffffffe00f800000381f87000000000003ffc03fff00000000000ccccccccffffffffffc000000000000000000ff9bc1fe6000000000
  | 4, 13 => 0xfffff00000079c668003f3f333338e39839ce6fe719afde00000000fff00000003ffff80003ff33ff33fffffc1fe6ffffffffff0f00000fffffffffff800003c63fc03fc000ff9bc1f001e7ffafe3c0c0c0c0ffffffffffc01c06306800000003f03e3fe0f8000000000
  | 4, 14 => 0xccccccccfffff000003fffffc003c3c00003f0003fe000e00000f183300330000700f00c00003980c87fffc0003ffffffffffffffffffcffff0000fffff000003fffffc000303030300e01801c061e01820c400000000e3ff8fe7fe000000000000000003fffffc1f00000000000
  | 4, 15 => 0xffff0000ff8e6fff39bfe0003ff3c3c3c3c38e3f839cfee07e1cf1b0f000f0003f00f07c0000078038303030303ffffc000e0ffffffc1acc00cc00fffff007003ffffff3083c3c000070003c60001f80000e4ffffff00ffffffffc03ffffffffffffc0003f03e3fe000fffe1cffc
  | 5, 0 => 0xf0f0f0f00000000000000000003ffffffffffffffffffffffff000fcfcfcfcfffff0e73fbfffffff7ff3c3f3c38e3e039cf8e07f9cfdbf0f00000fffff0e0003ffffffc6000000003f1c67fe31900000000000000000fc719000003863994003fffc0003ffffffe000ff8000ffc
  | 5, 1 => 0xff00ff00ffffff07c0001ff83f8fc3c3c3c3f03e3fe0f8e07e1cf1bffff0000ff8e6ff8003ffc66bff000000003ffffffffffe07e1c000fff0fff0fffffffffff81fff3feffc03fc038ffe3f9ff8007fe0fe300000000fffff00000001ff8000000000003ffffffe000000000000
  | 5, 2 => 0xff00ff00ffffffffffffffffff8c00000003fe39bffce6000000000f000f000ffffffffffc01f803c0ffffc0003ffc03fe000ffffe0ffc00000000fc0f8000003fff870003ffff3003fe003ffc00fff180ffeffffffccfffe6ffff9bffffebfff30033003ffffffffff007180cc2
  | 5, 3 => 0xffffffffffc79c668003fc03fc03ffffc00000ffffff000ffffffff038e600000079c668003fc03fc03ffffffffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ff004bf28f47ca113ff83f8fffffffffcb7f6bd7fdf37f5ff1bffffffffb74d79beb5efd677f372aaaaaaabffffffffff082400a9755555555fffff400003fffffd5a3fffffffffdb5f6fad7ffdbffdfcffffffffdbfbdfd7ef757ffdff8fc3c3c3c3827e0b85f8e27e1cf1b
  | 0, 1 => 0xcccccccc270c612e318f9466b37333300000941084a8423e1088cdcfff00000e9240fe21039a4aa3fe3f333c001965a8dad6a7e7e88fdfffffffff92495894a5645255c003ffffffffffffffffff996d57a9755550000fd242400003fe4aa15a155555557fdb5d00000ffdbff568
  | 0, 2 => 0xd20250a008320280393fffffffffdb5f25295ffdbff568ffff0000fd242ffa10bfe4aa3ff1555555540000000000f7dbff568ffff0000d9200fd2003564a83f83c3c03c3f89114b9245e2134bf18cccccccc278e612f398f9c66b37955555557ffbdd00000fffbff568
  | 0, 3 => 0xf0f0f0f0e09f82c16e389f873c2ffffffffedf3de6fef7bf79dfcdeaaaa5555fd242ffa10821255ea53fd57fd576fef7d1f28d5fff7fe3ffff5555b7cf79ba10afde77f373fffffffffdb5fffad7ffdbffffcfffffffff2dfdaf5ff7cdfd7fc6c03fffc02db5a82f76abb6d4801f
  | 0, 4 => 0xff00000049200f42001124a83f83ffffffff6da57f5a95d5dbf7fe0ffff0000b50429ba10afc4223373fffc0003f490b6e842ff92a8dfc55555555b7cf7000002fde77d1203c3c3c3c7d81f47a071d81e30e400000000009280014a000900000d555555576fef500000d5fff7560
  | 0, 5 => 0xc0c0c0c0208e002138089c06306bffffc3c3f6febfedfafffebcffffffffffff24d5af4b57cd6d7fc63d403d4012fca19052844ffe0f6355555555f2dfd000003cdfd7d42330cf30ce4e0c465c31857185cc255555555fbffd400003dffffd5a3c003c001024a090528407e00f03
  | 0, 6 => 0xffff02dbd005ef401b55c00ffc03c00126ca3d0d2844fea0fe3f0f00000e00402e0103884823c6333330300963884ace23e7098cde555555559249536b5aa45255ea5c0000000120c2190108408620321cccc33332555b12ad6cf87337376aaaaaaabdf7fefffff082400a97
  | 0, 7 => 0xf050f050e09f82414a389f873c2e82828283827e0b85f8002400a13fafafafab7cf79bfbdea9e07327aaaaaaaa800002fffff000000a97ddcc00006d24252a109fa4aa37f003fc03fed035c2e0d7bb001f01c000000006db6a76b5a9badaa3ffd56a956aad035c2e0d74cdbe0574
  | 0, 8 => 0xcccc4444270c612a108f9466b37377755556dd35c4a842bf59dfcdcffffff00fff6afffdabffffa3fffc3c3c3c3827e0b85f8a27c1ce1baaaaaaaab7cf79bfbdc20800225aa956a9552fca3d1f28b3241fa8bf0f0f0f0a08f00a13c289e07306bffffc3c3c27e2bc5f8f37e1cf1b
  | 0, 9 => 0x99999999278e612f39b26a9966dbf3f3f3f39e7f8fbdfefe7f9efdfffffffffb2cf58b5bd6cde57f06bfffc0003f490b6e842ff92a8dfcff0000ff49295f42255124adff83d7d7d7d76fef5b05b8d5fff7f6350505050e09f800000389f871422aaaaaaa8024a2fffff002400a97
  | 0, 10 => 0x44444444278e6000000f9c669123ff300001b490bda8427e92a8ffcfc00fc00439283474a111fe03f0ffc03fc010b4a291728407f40f03000000006d24276a109ba4aa3ff000000000901080a0422a000801cffffccccffae6fff39bffceebffb77740003f49094a842ff92a8dfc
  | 0, 11 => 0x550055004bf2840000113ff81583fd57fd57cb7f691728f37f5ff0bffffffff00000bfffffdf6ffffffc303c301827a0985e8627e18f1bcc00cc000382010708011c60330888cffffe4b6f6b57bd816d57203ffffffff92dbd895ef645b55c00f77777777fdb5d4b8c6ffdbffdfc
  | 0, 12 => 0xcccccccc228e4025390c9c46b06bf3f3c3c2943486a8d2be589ccdcff00ff004bf28e45ca113ff83d8fc303c001825a098568627e08f1b5a5a5a5ae09f891e81f89f871633ff300001b490b4a8427e92a8dfcff00a00049b28f434a112da83f8fffffffff6fef7f5fbdd5fff7fe3
  | 0, 13 => 0xffffffff92495894a5645255c0000000000122ca19052840a620323aaaaaaaaf2dfdaf5ff400900284f333333309e3984bce63a711ac9e55aa55aa4bf284b835d13ff815d000000003ffffd00000082400000cccccccc4a38c644631431cc8c84cccccccf61c67b4319c18e65321
  | 0, 14 => 0xddddddddfffff52f39bffffff7fbffc3ffc3affe3f9ff8e6fffcffbffffffffb7cf79bfbdeede57f27b232323209e3984bce62a7018c9e555555559249500000245255c000cccfffff6bef7b57bdc1ef77323ffffffffdbfbded5ef757ffdfd8ccccccccf63ce7b4739c1ae65323
  | 0, 15 => 0xffffffffd2dbdad5ef745fd5fc0f77740003f49094a842ff92a8dfcf0f0f0f08d29258a24a3322d0393c03fc03d524bc9652f597e03f07eeeeeeeef2dfdaf5ff4c9d46b86e222222209e3984bce6082000896ffccffcc6ffeef6ffb9fbffebffffffffffe4f2d665eb59579d7cc2
  | 1, 0 => 0xffccff002744292e908f9672337296969697827e0b85f815a5e3a73f0f0f000e09682e15a389f823c6f77337731bdb194b8c67edbfadfcfdcc00006d24276a109fa4aa3ff30f0f0f0ce3b870c6e123f079c3aff55ff55ffffff47ca3fffffffaffffc0002424a224528912400003
  | 1, 1 => 0xffffff00dbf28fd7ca357ff83f8f333330009e1884bc623e7188cdeff00ff002644282c908a92520073ffffffffcb7f6bd7fdf37f5ff1bf0f0f0f0c09b82c16e301f853c0ffffffffffffffffffffffffffffaaaa555502dbdbfa10801b55ea5383838383827e0b85f8227418e1b
  | 1, 2 => 0xffffffffff6d7ffeb5fff6fffff15556aaa80b6f4017bdf7b6a856b5555aaaafd242405ef7fe4aa15aea956a956d035ed1f28bb001fa8bddddddddff6d752e31bff6fff7f2aaaaaaaa49256252956692a8568f5f5f5f5f2dfd2e17e3cdfd7fc6ffffffffffdb5f6fad7ffdbffdfc
  | 1, 3 => 0x555502dbd00000001b55c003ebebebebcb7f6bd7fde27e1cf1bff00ff0002400804800012500003fffc0002400022400091000000066666666278e6ad0c64f9c669927333333309e3984b8c63e719acdcffffffffdb695c94a57576fdd583333111109e3984a8423e719acdc
  | 1, 4 => 0xf5f5f5f5fffff6e17e3ffffffdec03fc03fed035c2e0d7bb001f01ccccccccc279ee12f7b8f9d66b37fbbb80002d410a6e8423e1088cdcf0faf0faf49ff2f97ffa9f873c7ffffc0003f490bfe842ff92a8ffccccc00002504212a108f842233715557ffffffffd017bdffffff56b
  | 1, 5 => 0xff00ff004bf28f47ca113ff83f8ffffffc03fd90bffa42ffdbe8ffcdd00dd004bf2850708113ff8378b77777777ffffd4bce6ffffffdfe00000000609682615a188d823c6d55415543affe100000e6fffc568cccc8888278e612f398f8c22337b77337731bffb94bce67efffadfe
  | 1, 6 => 0xffffffffffef7fffbdfffefffff8cccccc0361c23b4308c18e60321ccffccffb60d70bc35eed047c07000000003ffffd00000082400000cccccccc278e612f398f9c66b37b3333fffc9f7fc4bfff3e7ddfcdf0f0f0f0f1f607d1e81c76078c393fffffffedf3de6fef7bf79dfcde
  | 1, 7 => 0xffccffcc67deeb6ffb9f9ff6bf7e233223309e3984bce63a201a89effaaaaaaffffffffffd32da83fdffffffffed935e2f2d7bb495f01cff00ff004bf28f47ca113ff83f8ffeaaaaabffffffffff4cb6a0ff7aa00aa004bf28f47ca0009002a0fbbbaaaaadd35e6fad73e1088cdc
  | 1, 8 => 0xf5f5f5f5fffff6e17e3ffffffdeffffffc02df18a6fe62bf79c8cdeffffffffffffffd7ef7fffffffaffffffffe7da5f67a979dc9f70e4ffffffff92495894a5645255c003ffffffff6fef7f5fbdd5fff7fe3f500f00049b286414a113fa83d8fc3c3fffe0b6f4217bd806d57003
  | 1, 9 => 0xffff5555ff6d7ffa10bff6fffff2aaaaaaabffffffffff082400a97ff00ffff4bfbdf47ef513ffdff8c0003fc000b4a001728006d400030000000049b287434a112da83f8f77777776df3dc4bce6bf79dfcdeffffffffffffffffffe65b55ea5eaaaaaaaa4925625295000000000
  | 1, 10 => 0xffff5555fffffffa10bffffffff2abfeabfed935e2f2d7bb001f01cf0f0f0f0e09f82e17e389f873c6ffffeaaabf490bffad7ff92a8ffcffaaffaaffffffffffd33ff83fdd55555557ffffd00000ffffff568fafafafae09f8bfffff89f873e7e8282828000000b85f8000000a13
  | 1, 11 => 0xfcccfccc679ee36f7b9f9fe6bf7eaaabfffc0b6f6fffff006d57a97ffffaaaaffffffffffffedaa3ffeaaa80003f490bfe842080000a94f0f0a0a0e09f82e17e388d823c6fc3ffc3ffd27fcbe5fffb7e1ff1f00f000f0a00d00a0342880070063fc03fc012fca3d1f2844ffe0fe3
  | 1, 12 => 0x55ff55ffb64d70b835eed257c07283c283c3827e0b85f8a2241ca1bffffffffb7cf79bfbdefde77f37957fd57ffffffd2e0d7ffffff57cfffffffffffffffffffffffffffffffffffffffff25295ffffff568ffaaffaaffffffffffd33ff83fdf3333fffc9f3dc4bef73e79dfcde
  | 1, 13 => 0xaa00aa0000000b47ca0000002a0febebebebffffffffffea7e1cf9f33333333d8611ed0847062994c80003c003c7481d468071d80a30e4ddddddddfffff52f39bffffff7fbfea80003f490bfe8424c92a0ff4fff0fff0cbfb8fc7ee313ffd3f8eaaaaaaabfffff25295082400000
  | 1, 14 => 0xff00aa004bf28f47ca112da83f8ffffc3c3ffd91fffa47ff93ebffc0033003390011090046040014003c3c3c3c3827e0b85f8e27e1cf1bcccc00cc250c612a318f8426b373fc03fc012fca3d1f2844ffe0fe3fffff0f0d9bb8fd36e357fad3f8ffeabfea92fca3fffff44ffe0ff7
  | 1, 15 => 0xf050f051f607d0680076078c381555555552fca100000f7ffff568fcfcfcfce29fc2e57f3c9fc7bc6ffffffffffffffbd7fdfffffff7bf0f0f0f080090080242012050003fffc0003f490b24000ff92a8568eeeeeeeeffffffffffcf9d66bb7ffffffffffdb5fffad7ffdbffffc
  | 2, 0 => 0xffffffffb7cf79bfbdefde77f37bffc3ffc38b7e2b97f8e27f5cf1b0000ffff02dbd005ef401b55c00fd7c3c3c3a6fe1b85f8e6febcf7bfffc0000ed242fea10bfa4aa3ff3fc03fffd2fef7d1fbd44fff7fe3fffffffffffffc94a57fffffd5a3c7c7c7c7827e0b85f8e3fe7df3b
  | 2, 1 => 0xffffffffda79ded4e77473ddcc87fffffffffffffffffffb7f5ff9ffffffffffffffef5ff7ffffffdec00000000961884ac622e3088cde000000002504212a108b8422337003fc3ffed935c2f2d7bb015f01c33330000d8200ed0003060880c800c0c0c0c6180704201018061020
  | 2, 2 => 0x19a4aa15a3f3f3f3f29e3d86bcf6be799ecdecccceeee27dff12fffcf9d66b37ccccc888b61c67b4319c18620321ddcccccc6fae652f399fbceeb7f88888888800002b4319000000201ff00cc004ba20f4708113ce83f8b333377749f7fc4bce63e7ddfcde
  | 2, 3 => 0xfffff0f0fd2d2ffa34bff6af3ff3ff740003f490bda842ff92a8ffcddcc55006ff6a52a109fbffa37f00000cccd21c6590319408e65321dddd0000fd24252a10bfe4aa37f00c0c0c0c7580f46a030d80e10e4fffffffff2dfdaf5ff6cdf57f86ffffc03fff4b5ffe8d7ff92bfffc
  | 2, 4 => 0xe0e0a0a0e09f82e17e088d02386ffffeaaabfdb5fffad7ff92a8ffcffccffcc27ce692fb98f9e76b37803fc03fed035c2e0d7bb001f01c0033ffff92dbd095ef605b55c00c03d403d6d035c280d0bb001f0182222222248308ed0c65021880c84003c003c5001c06007190003004
  | 2, 5 => 0x5555555500000000003df6ffd5a3fffffffedf7fe6ffffbf7ddfcdfcfcfcfcf37ce793fb9cfdc76f37801540154901080a042bb001f01ccccccc002704212e108f9462337377755557ffffd4a842ffffffdfcff00aa004bf28f47ca112da83f8ffffc0003f490bfe842ff92a8ffc
  | 2, 6 => 0xcccccccc02084004210410448003c3c3c3c3827e0b85f8e27e1cf1bfffffffffffffffffffffffffffffc03fc012d803d1a0044dbe0fe0f0faf0fae09f82f97ff89f873c7fff33ff318b7b2997ec727f5af1bffffffffff6d7ffeb5e65255ea5155555557ffffd00000ffffff568
  | 2, 7 => 0xf5f0f5f0ebff86e17e39bfff3dec03fffffedb7fc2f7ffbb6d5f01f55555555fd242400003ff6ffd5a2aaaaaaabffffffffff082400a97aaaaaaaa00000bffffc000002a5ffc03fc3d2fcb7d1f2d44ffe3fe3f0f0f5f5e09f82e17e389fd7fc6d55115511bffb9000007efffa568
  | 2, 8 => 0x5555009280014a001b55c00c282828280000247a07000000084fafafafae09f8af5ff789f873c6fc3c3ffff8b7f4b97fde27f5ff1b1111111148308640423063994c840000000000000dad6a000000a97ccccc0c0250c212a308f9426337155555557ffffd00528ffffff56b
  | 2, 9 => 0x5555ffff02dbd005ef7dffffd5afffe80003f490bfe842ee92a8ffc2222222200000ad0c64000000807feabfeab6fef7f5fbd44ffe0fe3ffffff00f2d68af5da3cdfd23c6ffffeaaabcb7f6bd7fdf33608f1bcccccccc038a410729051c64b30bfffc0003f490bfe842ff92a8ffc
  | 2, 10 => 0xffccffcc6ffeed2fb99fbffeb7fbd403d4012fca19052844ffe0f63ffffffffb7cf79beb5efde77f37155555557ffffd00000ffffff568cdcdcdcd278e612f398ffc7ef3fb33ff33fede3dc6fcf7bf719fcdefffffffff2dfdaf5ff645b55e84ffffffffffdb5fffad7ffdbffffc
  | 2, 11 => 0xfdccfdcc6ffee76f7b9fbffebffffffea803ffdabfff6affb6a8fff00330033b40530b814eac0034070000003fc026f4005bd002417003aaaaaaaa00000bfeb5c000002a53333222209c3184b8c63e1088cdcffffffffb7cf79bfbdefde77f378000003fc9035c0a0d72a001f01c
  | 2, 12 => 0xffff0000d8200ed0003460880c815557fffe4b6f4017bd916d57003ff00fc004bb28f474a113fe83f8ff3f00002941086a842be1088cdceeeeeeeeb7cf79bfbdcf9c66b37aaaaaaaaa49256fffff000000a97f0f3f0f3f09f92f17e78df877c6fffffffffefff7fdffdf7ffffffb
  | 2, 13 => 0xf0f0f0f0e09f82e17e389f873c6ffffffffffffffffad7ffffffffcccccfcfc279fe12f7f8f9f67b37ffffeaaabf490bfffffff92a8fffaaaa000000000bfa108000002a53fc03fc012fca3d1f2844ffe0fe3cccccccc278e612f398f9c66b37bffff3333fcb1bff8c6ffd3baffc
  | 2, 14 => 0xffccffcc4bfacf47eb153ffcbf8c000377740b6f4014a4006d57002f5f50000fd2426e0103fe4aa3de00000000000000000006692a8568ff00ee004bf28f47ca113de83f8fffff3332de39a6fce6bf719acdeff0fff0f5bf2df57cb557ff8ff8ffffc888bf490bfeb5bff92a8ffd
  | 2, 15 => 0xffffaaaaffffffffffffedaa3ffccccccccf61c67b4319c18e65321ff55ff554bf28f47ca357ffdff8c02a802a8000002e0d7000000014cccceeee278e612fffcf9c66b37c0c0c0c0d61c2794309418661321ffccff006ff6af6fda9fbffa3ffc0003ff300b6b0017ac006d52003
  | 3, 0 => 0xaaaaaaaaff6d7ffeb5c200002a50282828283480b47a070c80a00e4fdfd0000fd2427ea10bfe4aa3ff3ffffffffcb7f6bd7fdf37f5ff1bff00ff554bf28f47ca113ffdff8d5557ffffffffd017bdffffff56bddddccccffae652f39bffceeb7faaaaaaaabffffffffff082400a97
  | 3, 1 => 0xf0f0009b80016e001b05000fffffffffffffffffffbf7ddfedfffff00fffd2d7ffa35ffe4affff3fffd5557ffffffe842ffffffffcaaaaffff92dbd895ef401b55c00c003c003cd011c0e0473b000b01c55555555fffff400003fffffd5a3d7c3d7c3827e0b85f8e6fffcf7b
  | 3, 2 => 0xccccccff278f712f3dcf9c67f37aaaaaaaab6fef7f5fbd002400a83a8a8a8a8e79fe3ef7f8209002a5c282828280000247a0700000008400000f0f0f60750e81c32078c39333ff33fede3dc6fcf7bf719fcde00cc00cc240c6028318e80068073c3c3ffff8b7f4b97fde27f5ff1b
  | 3, 3 => 0xffffaaaab7cf79bfbdefcc22337bfffe8283f6febfedfaffb6a8ffffd00fd004bf287474a113ff83f8ffc03d4012fca3d0d2844ffe0fe300ff00aab40d70b835eec0020073ff33ff31bdb1bdbac67edbfaffcffff00ffb40d78b835eec007c073333333309e3984bce63e719acde
  | 3, 4 => 0xffff5555fd242ffa10bff6fffff002a802a8901082e0d72a000801cff00ff004bf28f47ca113ff83f8c00cc00cf60c65b4119c18625321ffcccccc6fae6f6f399fbceebffbffffffffffffffffffffffffffff0f0f0f0e00d02e0343896873c60015401540000000000b3001f008
  | 3, 5 => 0xf0f0240500481400050c00003fc03c2d03482e0d2bb001c01cffff0000fd242ffa10bfe4aa3ff3bbbbbbb89e39a6fef73e719acdedddddddd278e612f39bffefff7f911111110000000000036519a4480f0f0a0a1f607d1e81c760280392aaaaaaab827e2fffff002400a97
  | 3, 6 => 0xffff0000f0040af0103cc4823c6157fd57ffffffd2e0d7ffffff57c00550055b40d7000002ec007c02155555557ffffd00000ffffff568aaffaaffb40d7bffffeec007ea7fc3ffc3fed035c2e0d7bb481f01c0f0c0f0c0f606d0e818720788393fd57fd57fffffd1f28fffffffeb
  | 3, 7 => 0xfffffffffffffdbfbdfffffff7fbffffffffdf7fefffffff7fdffdfff00ff004bf28f47ca113ff83f8fff3000009410a4a8423e1088cdcffffffffffffffffffffffffffffffffffff6fef725295d5fff756055554444ffae6400003ffcee95a33333ff309f7b84bfee3e7ddacdf
  | 3, 8 => 0xfffffffffffffc94a5665b55c002aaaaaaabffffffffff082400a9733333030d8318ed0463063890c87f330000194108da8427e1288fdcddccddcc278e612f399fbefeb7f80002aaa800000017bd000000003ffffffff92495894a57df6ffd5a1555555540000000000914957000
  | 3, 9 => 0xfffffffff7dffbffffffdff7ff7fd7d7d7d7827e0b85f8f37f5ff1baaaaaaaa278e6bffffc208002a5fffffffff6fef7f5fbd916d57a83eeeeeeee278e6bffffcf9c66bb7e22222220000004bce60000008960000ffff02495004a5401255c000444444440000000000c18a65120
  | 3, 10 => 0xcccccccc278e612f398f9c66b37bc3c3c3c3f6fe9b85f8ea7e1cf1bdddddddd278e612f39afde77f37bf3f3f3f39e7f8fbdfefe7f9efdfcccccccc6ffee52f398f9d66b378000003fc002540009500001700000000f0f02d2d005cb400950c00ffeabfea92fca3f5fbd44ffe0fe3
  | 3, 11 => 0xaa00aab40d70b835c20000005088cc88ce40046b4319810005201ffff3333fd653ffa94ffe6bb7ff00000cccc034e400739002c45003cccccccc278e612f398f9c66b37bcfcfcfcfc37e6bc7f9e37e5df1bf5f5f5f5e09f82e17e3dfffffded414141400000000000e25a1c508
  | 3, 12 => 0xff550000fd242f42003fe4aa3fa3fffffffedf3de6fef7996957896f555f555fffff6414a3ffffffdaffffc0003f490bfe842ff92a8ffc00ff0000b40420b810aec00200700ccc0cce6184724211818065020ff33ff33dbf39fd7ce717ff97f8eabfeabffffffffffffbb241fa9f
  | 3, 13 => 0xffffffffb7cf79bfbdefde77f378c8c8c8cb61c67b4319c00e04301f0f0f0f0e09f82e17e389f873c6fc3ffc3ffc27f4bc5fdf37e1ff1bcccccfcf27ce712fb9cf9c76f3780002aaa8024a0017bd002400003ffffffffda695ed4a57472ddcc83fc03fc000f08241e200479c0cc2
  | 3, 14 => 0x55ff55ffb40d70b835fff6ffd5f333322220941084bce63e1088cdeffff0000fd242ffa10bfe4aa3ff00003fffc0b6f4017bd006d57003ffffffffdbfbdfd7ef757ffdff8e22222223ffffd4bce60824008960e0e0e0e1f607d1e81c700608313ffffc3c2d63ca6ecf2bf789ccde
  | 3, 15 => 0xffffffffdbfbdfd7ef757ffdff8c1414141400000000001581e3060ffff0000fd242ffa10bfe4aa3ff3ffffffffcb7f6b57bdf37f5ff0bff55ff554bf28f47ca3dffffffad54015400000000000044dbe056055555555fffff40000265b55c003ffffffffcb7f6bd7fdf37f5ff1b
  | 4, 0 => 0xfffffffffffffffffff77ffdffdc0000000000000dad6a000000a97dddd0000b504212a10afc422337000015554000000000000495700000ff55ffb40d70b835eed257c073fc03e8012fca3d1f2844fea0fe3fffffffffffffdbfbdfffffff7f82bfc2bfed035e6fad7bb001f09c
  | 4, 1 => 0xf0f0f001f602d1e80876078039333311110941084a8423e519acdcffffaaaadbfbdfd7ef756da83f8ffc03fffc0b6f6017bd006d57003fff0f0f0e9bf8fe37e39bfaf3fec1414141434809428021d81e30e4ffee0000fd242ffa109fa4aa3ff3fffffffc00002ffffff7dbfffff
  | 4, 2 => 0xf0f0f0ffe09fd2e17f789f87fc6c0000cccc0146400319000c450012222ffff02dbdad5ef401b55c80d5400000124801000004492a0560fffff000fdb6affb5abfffaa3ffe82828283ffffdb85f8082400a13aaaaffffffffffffffc21b55ea5c0002aaa80b6f4017bd002400003
  | 4, 3 => 0xffff5555fd242ffa10bff6fffff1555400000000000000f792a8568f050f050409282414a389f873c2c000333300a290014a4006112002fffffffffffffdbfbdfffffff7f8000000012080190000408220320000000006db6a76b5a9badaa3ffc0003fffd2bef5917bd40ef77323
  | 4, 4 => 0xfdfdfdfdfffff7ef7fbffffffffc000000000000000000000000000fffffffff2dfdaf5ff7cdfd7fc6ccccc444761c67b4000c18e65320ff00ff004bf28f47ca113ff83f8f333377749e3984bce63e79dfcde00ff00ff9009509025644005c001555555564925400000f7dbff568
  | 4, 5 => 0xee00ee004bf28f47ca011d603b0ff3f3c3c3967e8fadfafe7e9cfdfeecceecc6ffeef6ffb8f9d66bb7ffffc00cff494ffe853ff92adffcff0aff0a4bf28f5fcbd13ff83f9ffffffffe49256fffff914957a97aaaaaaaa00000894a540000000033333fffc0b6f4017bd106d57003
  | 4, 6 => 0x4bf28400000009000003fe23fe21bffbbdbfee4cffe0ff7fffff5f5fffffffb7ebffffffffffbfbfbfbfffffffffffe7f9efdff4f4f4f4e79fe2e17e3f9fe7bd6fffffffc3fffebffffafffffcfffecececece79fe3ef7f8f9d66bb7ffc03fc012fca30120044ffe0560
  | 4, 7 => 0xffffddddffffffff39bffffffffbc3c3c3c3ffffdb85f8ea7e1cf1bff555555ffffff42003fffffffa000000001b6da9dad6a082400a970a0a0a0a1f607d1e81c200000210ccccccce4104624211810845000ffc0ffc06bfe8f67fa19bffe3fefe803e8012fca3d1f28407e00f83
  | 4, 8 => 0xffaaff00fff6afffda933ff83fdffd43fd43affe3d1f28e6fffcfeb000000006db6a400001badaa15a3737373739e7f84bce6fe7f9eddeffff0000fd242ffa10a640002a53ebebebebffffffffff886c14a9730303030c01182c0463003810c07d7d7c3c3f6fe9b85f8fffebcf7b
  | 4, 9 => 0xfffffafaffffffffffffffaf3fffbbbaaaabffffffffff3e3488edfffffffaafffffffffffffffa3ffc141414147d81d000001d81e3060aa00000049200f42000000002a0155540003ffffd00000ffb6a8568ff00ff004bf28f47ca001b502a0ffffff3f3feffbffdfeffffbefff
  | 4, 10 => 0xccccccccfffff52f398f9d66b37941414143ffffd00000ea7e1c50800000000fd242400000200000003fff3fff3bfffbfbffefefffeffff5f5f5f5fffff480243fffffd5a3fd57fc03ffdabd1f28ffffe8febff0055004bf28f4200113ff83f81515151539e7f800000fe7f9e548
  | 4, 11 => 0xffffaaaaffffffffffe649002a5fbbbb3333feb9bffce63e719aedefff5fff5ffffffe7fe3fffffffefffff0303f6b8bfece2fff2b8ffefcfc0000e50423ea10bf84a23f73ffffffffffffffffffffffffffffaf0faf0ebff8fe7fe389f873e6ffffffffffffffffffffffffffff
  | 4, 12 => 0xfff0ff00ebf68fe7da39bffa3fefffffbbbbfffffffffffff7bafffffeeffeeffffffffffdfbffebfffbbb80003f490bfe8423e1088edcfffffffff2dfd894a57cdfd7d422aaaaa803ffdabfff6a082400a97eeeeeeeeffffffffffc61944aa5eaa22aa21bffbbdbfee082400a97
  | 4, 13 => 0x44444444fffff400000f9d669123f3f333339e398fbce6fe739afde55555500fff6a400003ffffa15a3ff77ff77fffffdbfeeffffffffffafaaaaafffffffffffa8d823e7ffd13fd11bffbbd1f287efffafebeaeaeaeaffffffffffca9d063a7eaaaa8283f6febfedfa082400a97
  | 4, 14 => 0xddddddddfffff404213fffffd5a3ebe80003f490bfe842ea1208f9c3300330048708e40c21023980c87fffffffffffffffffffffffffffffff5555fffffc90003fffffd5a0303030301c018438061c01820c4aaa0aaa0ebff8fe7fe0009002a4ea802a803fffffd1f28082400a83
  | 4, 15 => 0xffff8888ffae6fff39bfecaa3ffbe3e3e3e39e7f8fbdfeea7e1cf9f0f000f000b600d0680012078038357575757ffffd084e0ffffffd7add55dd55fffff507083ffffff7a83c3c00007480b468021d80a00e4ffffff55ffffffffdabffffffffffffd4143f6febfe842fffebcffc
  | 5, 0 => 0xf0f0f0f1240581481444050c003ffffffffffffffffffffffffffffdfdfdfdfffff7ef7fbffffffffff3c3f3c38e7e0f9df8e67f9cfdbf5f55555fffff6e0103ffffffde08888888b61c67b431900040020111111111d8719400003063994483fffc0003ffffffe842ffb6a8ffc
  | 5, 1 => 0xff00ff00ffffff47ca133ff83f8febebc3c3f6febfedfaea7e1cf9fffff4444ffae6ffa10bffceebff3ebebebebffffffffffea7e1cf9ffffafffafffffffffffbbfff3ffffe83fe83affe3f9ff844ffe0ff355005500fffff40000133ff81582aaa80003ffffffe842082400a94
  | 5, 2 => 0xfffffffffffffffffffffffffffeaaaa2223feb9bffce6082000a96faaafaaaffffffffffd21f803e5ffffd5403ffdabfe842ffffe8ffc55555050fdbfa400003fffaf15a3ffff3003fe98bffc62fff3a8ffeffffffccfffeeffffbbffffebfffbaabbaabffffffffff0c7580ed7
  | 5, 3 => 0xeeeeeeeeffffffffffcf9d66bb7ffd57fd57fffff01200ffffff568ffffffffb7cf7894a56fde77d123feabfeabffffffffff086d40a97
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 668 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 668 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 668 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 668 then wireAt i else 0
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
  | 7 => 488
  | 8 => 272
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0x1ab5e84e1a8af6b41a523d9b1a034a501964fc9e18734bb3185335d21838238b182bcf8318125479174963751683187b1634d816158a5a4a14a4e7c013f7d32513b0aa6913a9910b134569fd1320f996130cb9c81264e6ce124f981e12344f2211bc74d311a3e9221179c25210d0e7410f6354fd0eda3acc0e3a65150dac57240d69f8b30d555ef50c1013f00c0f1ef80bee46010bcc6c770bbe97130a8dbed60a27a3d7097a86e707c4f17b076cf04a0703f3cf06ec477606d9ccff06cb4f900640f026060a6a3f05adbcb604f27c6e0488472a046c56c70469870f04311bd202dd727602b569a201701e9d012c772400fc454700ddacaa006fb306002bd691
  | 7, 1 => 0x3bc32dcc3b4aeb913a98b8af39b58883394638653926d0fb38b4604b3862d51736fff84636e9b4de363db51235179ab534fe19b33493d50e34169700341521d83347b6d53305f1ec32f7a62632dee432327e91ab3249a4e731554b2230166e862eecde952dc2dfc42d3c4e342d2626e52ce16d0d2c70379f2bb7946e2ba14e5f2b6264c42a97ccdf2a52b629295b615628bfbbf2287f38ec27bb9ff527b71d742795f4ba27531fb926b72d6c267147bd266ac8c3265d765725d7a57823981680237cdf75231341062312661722fe1ce9228d49a220e5525020cdd001202c095d202a4f9d201c7a391e509fbc1dc54bbf1c71e4881c2ddfdb1bcad3701b37b025
  | 7, 2 => 0x5f58cc9f5f3765d25f2c42f95e7a48b85e5e75555e542e935d8b50955d4d318a5d2738d75d0b034a5c539b3d5c34b5515aa9b1995a659f515a22ecd059b50b9859775ad458e63e39588dd5fc5843081a57b3b76856875f7655eca32755a403045560122954ab2a7e5497707f53b1fdf551b27c0b51477d6050afb9de508cb8124fee32ef4f82f77d4e9d84f34e924c5f4d2392674d1427de4be2eb4c4b0264034ace5fd34a4638e347763c8c4763d51246a7880d44b8afa1449cab7f44904b14447f081143c02be143258224426a4032421dfd1941f4c3ec40adb8bf40398d593fa462ac3f4cc78b3e64f3fa3e06d4c33d79f0be3d459d153c5a87423c3132a7
  | 7, 3 => 0x82e8211482649a2081cfd0f9816ed9bf800163fe7f570ff07f16c98d7ef40c837ee6df907ed72b9e7e1a41d17d6d98b07d0d2faf7c35fc257bad60697b6057077aa655f27a7d515179fe75a079f6d08479d4591d796f777578bfda4378273e627708dc6a76e2be9a744b2fc673dba243733ed598728c1df77261ed79722f1a607168e67070f86d2570c409cc70833a4e7060791570365245700e75246e80cff66dd17aba6d9b5d6c6d9071996b4b174a6acca3e36a88fc6a69cc384c68825ff8683716da67fe6ecb6770f194676adaf1668d86cd65a0927a650594a464b2fce3640b0b2163e67dd563e0daa362fb681962d50a1d6200f118617e618d60c2b5c8
  | 7, 4 => 0xa638dc61a5d11986a5ae07a4a5396a8ca4dddfcfa3f8d9afa2a2bdaba257c8cfa11191f4a090027ba000b1c99ef1b5419ee8402f9ec525f09db7aeba9d693aad9ccda7509a3a2cdd99a42e6b9958e45c98b859699751a6df96d51fb795ccbce595c5ea9c94a44cb2923cae119127c9dc907ffca99064906e901edd428f342abe8f0c4d9d8f0439188e9fe9448da333cb8d4717c78c5bedf68b41cc588b00c48f8ab73a938a6c67b389e1cbbf89a815928986d4e38978ff7f896c9c9e887a3a6287f5ddf0879cb8be8698f6258676cf71861c2e0f85d32e1385ad787d852758b684b3e410849e6af38494356b846c584a846045eb84408b868439129283b5fb24
  | 7, 5 => 0xc8bc96b5c87414b8c71ad989c6ba2a7fc5f7f547c55a2a10c5032ca6c4418cf6c4009111c37f7216c3376a2fc30144a4c27e8ab3c244f79fc219e298c219a844c1ee7b23c1925f1fc120a13bc11c134cbf55d6cbbebb773ebe5ac951be31eb63bd0f724abc57628bbbacd4a2bace1b3bba0c3f24b9c33f71b9a197a3b9889b00b96e7122b8df7cc3b8c6f41fb8834ca6b7599c14b73af671b6316716b6223002b5c738d6b45ee949b398956eb3199e44b14d27d4b12b8a76b0e010e0b0c05a58b084113bb01f7f16b0040d53affadb47ada54cd5ad269335ac013418abd70eb2ab43d933aa9ffc77a8cdcb30a8a488f4a890d603a84c7657a80442f3a7732e94
  | 7, 6 => 0xe618b202e519b546e3c70d21e3adb03fe35afae6e2989782e270f368e171da8de1693461e0ec539ce0c9363ae0903798e01c9ac7dfcc4edcdf9f142bdf7e4a35df752a01df108b66df0dc7fedebbf3e3debad3e1de98d7abde19b746dc9b5adedc48edbadb57d808db4e918ddb126aabdac56bb6da889faed9f94efcd9c403e7d9bfef42d90dbaecd8bcdf0bd80bf9dcd7eff94dd7dd553cd781251fd7734fbbd70629ebd64c5e49d5f04245d43ee6d4d411b917d3a96ad8d39c51fed28a48fcd1c5f9e0d1b7081dd089b05acfca2135ceb9b6ddcd745317cd3d5fe9cd221a8ccd12eb77cce12fcccc57ed5fcbd7cb9acbc0b069cb44c69ecb20670fca1ccb5a
  | 7, 7 => 0xff52c743fef5b678feda9194febaaa94fde20363fdb3b671fc792c06fb993357fb0571d7fa63eaaef9867827f94e73fef90d54b9f8f72775f860be5ef85107b4f78595cbf735234cf72cb833f5cfbdb3f5aa601df53ae9b1f3670e55f2a610a9f29d48ebf0f93e04f0efa983f01e2c64efea4737eee682d4ee573222ee232b98edc8dd90ecb0f16cec3446d8eb693e5beb5b6847eab87239ea1e3f88e7d0b3c8
  | 8, 0 => 0x3c6a999e3ab90383378e462f375cae673674907335758c3a353ad8eb343d60ba340a2dc331cd2cc231caa44b3152d1b92f2a78582de250752dbc729b2b6edaf12b61d0852ac29ecb298a64c928775138281f5435264ef7d724ebbc0224792cd82337f35b223364cd20e98c7920d53b2f1e1533201d6cc1251b3c369e1aea0a4d1a8a871e19d93785179e92531795e897166637bb15d5932115c9f8f41583786213753dcd134c04e311f56dd81134d98b113370610fccaf800f3fa5900ebc67fb0e0eabe20dd52f760c0d30c80a318f15089092cb0833f081074f616d057b545f053879fc04d926380373a7290335e21d02aad2c502364b0c00e490f200e34df1
  | 8, 1 => 0x7cd1c3137be69e977b9511f57a915ed1769239d87656ba3b762e800a758352767546e97a74b531aa748f851c7432ac4a73f5bfea701cc08b6ffad12e6fdeeb236db13d6a6a43e0666992b6f7687be4eb6673a3f364fe0ced62c0d36d61ea5a3f60e283725ffebdc45e1b5cf35dfdfb1f5d9313835ad63cb158d3deb9586cdc5d57071c3856bc14ea55eec6f455ca6f1f5534d3d153f686ff53064a7250a5f51e4ca88dbe4b68370a49c077444999d4f8493fdda9485d335648262bfc47e83f48479b573f4732c7a146710d204518904744bce07c4464ac9d43007ac441ee01644127055141063c8740c7e7073f2081f13ef803273e8e344a3d4653de3cecc752
  | 8, 2 => 0xbf932072bf5373f7bf203be4beaa9bedbcfc50b1bc493651b8d96746b8c5c946b87c35b6b7687b7fb4005fd8b2f317fab29d1a79b1c03c6db1b9b89cb074c118aec60e88ad8c860fad2b887faa8f5ebaaa179779a87d0737a44f8f04a390573ea31aba40a2856c099ea809f79e7fde839db428559d88b8ae9c2db8489b2729919ae4771099563c299953801d973ed5bb96d0746a96207c3895cf9faa95a5e40293ed392e92e93b1e92271bc39222e7709073265d904481bd8ed83cbc8e6174548dbb17a38cbc55858c564a1f8a4c21108a31c0758a1e349e878bfb7786ca8c498584a56f8552cf17847d64f584515c6283f51b858335bccb7df89e587d7af2fe
  | 8, 3 => 0xf0cb414af0ca0198f08bbb4af023cf4bee43f5cfed407379eb937f53ea6b2033ea52f08fe9b49d18e9699c09e92179cde682d354e548998ee3e7eb29e37423f2e04b7191dfdc66f4df995cf2def13f23dec9a6b6dde4342cdd4e61d9db9620ccda1a38e2d9ce1a0cd98aad38d8a178c2d85ec19bd4950c5cd3803890d33ae6d7d2ef3c3dd2e7ae7fd2cc32a8d1bae1c4d1300d07d12c9509cfb0dd63cf539ec1cd087d4bcbf8a2e1cb82b72ccad798a1cacc134fcaada87dca6bc390c9a9074bc93813c2c807aeddc7b2b977c6961c3bc5d12534c5bc8b76c57106b6c51ebd74c28895cfc2838668c25433c9c24ca125c23db30dc2054b3fc1905420c1162fb5
  | 8, 4 => 0xff4ee851ff175aa7fbb07c3ffb7dff07fad91c3efa8ae9a3f9cf5244f98822def6775773f4d53b27f4985f28f4062968f3b5d1abf3481209f11ca230f110d2ec
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0x28800264840a2
  | 7, 1 => 0x8022408116820000
  | 7, 2 => 0x1811a00240aa2200
  | 7, 3 => 0x1620a26589819609
  | 7, 4 => 0x8104201990a04198
  | 7, 5 => 0x82a6804258024041
  | 7, 6 => 0x4800080026825808
  | 7, 7 => 0x862a1911811416
  | 7, 8 => 0x1818260920200099
  | 7, 9 => 0x220180aa20508004
  | 7, 10 => 0xa1448412452696
  | 7, 11 => 0x508080850502a820
  | 7, 12 => 0x840882008824080
  | 7, 13 => 0x28442891806a01
  | 7, 14 => 0x100005504a410992
  | 7, 15 => 0x2450
  | 8, 0 => 0x1a2a455a554985a
  | 8, 1 => 0x6a9214809984002
  | 8, 2 => 0x490a524016806985
  | 8, 3 => 0x84a186a12a98482
  | 8, 4 => 0x8962066806aa49
  | 8, 5 => 0x4a064261a8418494
  | 8, 6 => 0x41a520026086840
  | 8, 7 => 0xa16804082046a46
  | 8, 8 => 0x46552296
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 191 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 191 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 1568 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split z7_1120 (range_split z7_1136 z7_1152))))) (range_split (range_split (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))) (range_split (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))))))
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
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1178 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 1168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1178 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))))) (range_split (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008)))) (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920937254555623692622119305216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100922__k11_aux

theorem PEqualNP.Outside.V_meta_100922__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555623692622119305216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555623692622119305216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100922__k11_aux.upper, PEqualNP.Outside.V_meta_100922__k11_aux.lower⟩
