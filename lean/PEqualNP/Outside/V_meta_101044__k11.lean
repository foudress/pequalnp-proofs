import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101044__k11_aux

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

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xffffffffc0c0c0c0c0c0c0c000000000ffffffffc0c0c0c0c0c0c0c000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xffffffffc0c0c0c0e0e0e0e000000000ffffffffc0c0c0c0e0e0e0e000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0c0c0c0c000000000ffffffffffffc0c0c0c0c0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0ccc0ccc000000000ffffffffc0c0c0c0ccc0ccc000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffe0ece0ff000000ffe0ece0ff000000ffe0ece0ff000000ffe0ece0ff000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffc0c0c0c0ece0ece000000000ffffffffc0c0c0c0ece0ece000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffffc0c0e0e0e0e000000000ffffffffffffc0c0e0e0e0e000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffc0c0ffc0ccc0ff000000ffffffffffffc0c0ffc0ccc0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffc0c0ffe0ece0ff000000ffffffffffffc0c0ffe0ece0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_102
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (32, 96), (34, 38), (34, 98), (36, 38), (36, 100), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100)]
def r1sG : List Nat := [6, 6, 32, 34, 34, 36, 36, 64, 66, 66, 68, 68]
def r2sG : List Nat := [38, 70, 96, 38, 98, 38, 100, 96, 70, 98, 70, 100]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72713901581920]
def xsM : List Nat := roots_102.map (· &&& dom_102)
def goalM : Nat := goal_102 &&& dom_102
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf21728ca
  | 4, 0 => 0xc61fef19
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500000005000000050000000508800000088000000880000008954000000000000015400000002000000020000000200000002055000000550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 103 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_102 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_102 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_102 == dom_102) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_102 goalM u ys) : RunD dom_102 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_102 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_102 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_102 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_102 roots_102 goal_102 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_102 goal_102 := by
    have h0 : isConstB dom_102 goal_102 = false := by decide +kernel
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

end S_102

theorem low_102 : Lower dom_102 roots_102 goal_102 5 := S_102.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (36, 37), (36, 38), (36, 100), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 32, 33, 33, 34, 34, 35, 35, 36, 36, 36, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69]
def r2sG : List Nat := [37, 38, 70, 39, 71, 96, 37, 97, 38, 98, 39, 99, 37, 38, 100, 96, 97, 70, 98, 71, 99, 70, 100, 71, 101]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [73817724953952, 75896973582406, 76017754857509, 39613645595942, 73697933484102, 72713918424416]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdb818dc
  | 5, 0 => 0xe925ee85cd90136ab8ed29296128ed435c52997746a842c9105302b2
  | 6, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000fff0000000f0000000f0000000f0c0000000c0000000c0000000c0aa000000aa000000aa000000aaff00000000000000ff00000000e0000000e0000000e0000000e0cc000000cc000000cc000000ccff000000ff0000000000000000
  | 0, 1 => 0xf0000000f0000000f0000000fee000000ee000000ee000000ee33000000330000003300000033ff000000ff000000aa000000aa0000000000000000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x314c0536b105364a05361905836145614705365405
  | 6, 0, 0 => 0x361405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ff81c07c00003d990cd9003ff0600007c3c1e3dff8000
  | 0, 1 => 0x1f8fe0cf87eff87c387ff19b2007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55000a7a9d57d544a3d991cd9aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0x158aa0df9fefd074387ffbdfa00354b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfda4b72
  | 5, 0 => 0xe6b51cbda1fd36b557a150e64838a8ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 7 := S_103.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500000055000000550000, 64, 80)] (by decide +kernel) (by decide +kernel) low_102

def isoMv_110 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_110 : Lower dom_110 roots_110 goal_110 7 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (7, 39), (8, 24), (9, 25), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (36, 37), (36, 38), (40, 42), (40, 56), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [5, 6, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 21, 22, 22, 23, 23, 33, 34, 34, 35, 35, 36, 36, 40, 40, 41, 41, 41, 44, 44, 44, 48, 49, 49, 50, 50, 51, 51, 52, 52, 52]
def r2sG : List Nat := [37, 38, 39, 24, 25, 26, 42, 27, 43, 28, 29, 45, 30, 46, 31, 47, 24, 25, 26, 27, 28, 29, 53, 30, 54, 31, 55, 37, 38, 42, 39, 43, 37, 38, 42, 56, 43, 45, 57, 45, 46, 60, 56, 53, 57, 54, 58, 55, 59, 53, 54, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [48598245582118, 56139905833002]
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
  | 0, 0 => 0xffffff8000000ffc0007ff0000003fc0000fff8e038307f0fe071e000f78cf1e619870ce6acd95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd40a947ffe4807ff56b8957fca2bffff8eaba35ff0fe075e116f78cf1e6398f1ce6acd95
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (10, 42), (11, 43), (13, 45), (14, 46), (14, 78), (15, 47), (15, 79), (32, 96), (33, 37), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 37), (36, 38), (36, 100), (40, 42), (40, 104), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (44, 108), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (72, 104), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 108), (77, 79), (77, 109)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 10, 11, 13, 14, 14, 15, 15, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 40, 40, 41, 41, 41, 44, 44, 44, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77]
def r2sG : List Nat := [37, 38, 70, 39, 71, 42, 43, 45, 46, 78, 47, 79, 96, 37, 97, 38, 42, 98, 39, 43, 99, 37, 38, 100, 42, 104, 43, 45, 105, 45, 46, 108, 96, 97, 70, 98, 71, 99, 70, 100, 71, 101, 104, 105, 78, 106, 79, 107, 78, 108, 79, 109]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45410945476192, 48529526105382, 45145664137765, 45403395743786, 84727510491206, 81553095337312, 73817859697248, 38548594371110, 84727560560710, 45411952123941]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 2
  | 5 => 11
  | 6 => 41
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x28002d831e6901cf
  | 5, 0 => 0xe5c89d27adab5e1175c2d21c734544e46d4fad5e59b3bebe4a60f8c61adc2fa310663b2708bc9bbb037454da
  | 6, 0 => 0xf11c755bd4a08355ca7e32a3c33d4affbb1251f7a8f916898e5fe9698a9fed2f73b6887471347ed7710551c660d78ff85e249b864b7d93044a9106df48c3d4b547d6e381446d0d02421a6af4417935273ebf11c93d226d743c87393c3bb6c6f53a684a16398a49cd35f5d5c82ecdf850275ed4d919f501b519dec49d194766511762f54816518e2d11d6fcd1102117ad0c4fcdec075ed34405052e5e03679b17024b0b00
  | 7, 0 => 0xfca45aa7ebaa5577c853e5faacb924e5a3f1d6576bd4974164cd91344d5615d9459ad3662e54f18321e1bada204bc7c71c7fdeee1a971b4c17dcf7ee0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaf0f00000f0f00000f0f00000f0f0eeee0000eeee0000eeee0000eeeef0f00000f0f00000a0a00000a0a0ffff000000000000ffff00000000e0e00000e0e00000e0e00000e0e0ccc00000ccc00000ccc00000ccc0ffff0000ffff0000000000000000
  | 0, 1 => 0x333f0000333f0000333f0000333ffff00000fff00000fff00000fff0ffff0000ffff0000ff000000ff00eee00000eee00000eee00000eee0eeea0000eeea0000eeea0000eeeacccc0000cccc0000ccc00000ccc0ffff000000000000fff000000000cccc0000cccc0000cccc0000cccc
  | 0, 2 => 0xf0f0000000000000f0f000000000ffff0000aaaa0000aaaa0000aaaaffff0000ffff0000ffff00000000ffff0000000000000000000000000000000000000000ffff0000ffffff000000ff000000ff000000ff0000000000ffff000000000000ffff0f0f00000f0f00000f0f00000f0f
  | 0, 3 => 0xf0f00000c0c00000f0f00000c0c0ffff0000ffff0000fff00000fff00000000000000000555500005555ff330000ff330000ff330000ff33fcfc0000fcfc0000fcfc0000fcfcc0c00000c0c00000c0c00000c0c01111000011110000111100001111ffff0000f0f00000ffff0000f0f0
  | 0, 4 => 0x3333000033330000333300003333ffc00000ffc00000ffc00000ffc0ffff0000cccc0000000000000000ffff0000ffff0000cccc0000cccccccc0000cccc0000000000000000fafa0000fafa0000aaaa0000aaaaafaf0000afaf0000afaf0000afafffff000000000000aaaa00000000
  | 0, 5 => 0xffff0000cccc0000ffff0000ccccffff0000cccc0000cccc0000cccceeee0000aaaa0000eeee0000aaaaffff0000ffff0000aaaa0000aaaacccc0000cccc0000cccc00000000fff0000000000000fff000000000fff00000fff00000ff000000ff00aaaa0000ffff0000aaaa0000ffff
  | 0, 6 => 0xffff0000ffff0000f0f00000f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc110040c20404
  | 5, 0, 0 => 0x130d20885482211014304740050c61cf014338810050cd088014318c20050c62c1014318a1c0524620701431850405
  | 6, 0, 0 => 0xd218888060d222140060d218880060d27c81c060de1881c060d218874060dc1881c060d26da1c060d218864066125c81c060d2188580638620744060d218810064881d044065521881d463462074406
  | 6, 0, 1 => 0xd21ab1c060ea1881c060e91881c0648622844060c62011c060d21e740060ce18520060cd1879c064c338620760e61881c060d214840060cd18520064c34881d060d21881e560d21a41e364c33462076
  | 6, 0, 2 => 0xcd188b0060ce1811c060d21ae1c0600348220050ce20740060d21ad20064d21881d160d21ac9c060d2188a006
  | 7, 0, 0 => 0xd218868701d50d21881c070d21881c08dc34b01881c070130d21881d8048620744060d21881d101c34865c81c070d26c620701d30d21881c0700338620701834862079c070d21881c051c00d2207400600334620701af0d21881c07
  | 8, 0, 0 => 0xd21881c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccb321c1c6cd9f03c0e0e00f9fcfb3e1c1feffff03c000000c9900000fffff000c030000000f9f0f00000000f7efffff00000000
  | 0, 1 => 0xf0ffffffff081fffc0ffe00ffffffffff000fe0cfb001c000fffcfb321c1c6fff0f03c00000f7e00000ffe000000f03c001f8f7e
  | 0, 2 => 0xe0e00000ccb321c1c6cd9ffffffffff000000000000000000000ffffffffffc00ff000fe0fffff00000fff0fc3f1f1ff060
  | 0, 3 => 0xe0e00f1efffffffe00fff00000e3e39326fffc3ffe07fe1ff3fce0ff8fff0000000000f1e304c1e3e01000f03c0ffffff9f
  | 0, 4 => 0xf0fc3ffe07081ffc00ff000ffe0f03c00000000fffff001f8f7e0f03c00000000fcbf21c1c6cd9cff3f1f1ffcf9000001c1c6000
  | 0, 5 => 0xf03cffffff7e0f03c001f8f7eccb321c1fecd9fffff1c1c6cd90f03c001f800000000ffe00000fffc0ff000fe0fffff1c1c6fff
  | 0, 6 => 0xfffffe0e00f9f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccb323c3c6cd9f53d4e8e4af9fdfb7e7d7feffff53d4a8a42e9daaeabfffff5ebd53546864af9f5f154454d8f7efffff92925a14
  | 0, 1 => 0xa0eabbab27081fffd4ffedaffffffffff9b5ff4dfb547d6dafffdfb767d7defff5f17c455f8f7eaaeabfffff5eb5f17c455f8f7e
  | 0, 2 => 0xa0280e8e4a58beefbbbebe7cd9fffffffffffffaaeab92925000000006d6da5ebffc00ff090fe05515400000a140ac2b171b5060
  | 0, 3 => 0xf53d4e8e4af9ffffffffffffff0000041418122ffe83ffa97fe1ff3fcedffafff5515440448f1e2048182801000fffffffffffff
  | 0, 4 => 0xa0e83baa07081ffd54ff4d8ffefffff92925a14fffffd7dfdf7e5f17c00120a14fdbf6bcbc6eddcef3b3f3f7cf9aaeabbebe74c9
  | 0, 5 => 0xffffffffffffffffffd7dfdf7eceb3a7d7fedfbfffffbebe7edd5f17c455f8f7eaae80ffeda5ebfffd4ff890ff4ddb763c3c6edd
  | 0, 6 => 0xffffffaf6ff9f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 49 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 49 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 49 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 49 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 31
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc33d4aff6936bfc5391e10f2204e837c0b2e3d44
  | 6, 0 => 0xc5c33eadc0909012ad1638ed923af8df8166842f752a1b057401a965659e03575e5363c95a1db9c9507dbd1f4fa64eb14f1df9b84cc2179149eb4b1d49331d9148ef242441f78561405cc3023a08d0ef391223741968f1141700baa2161fb04311ce0c070f75349508e03dd406e92cdc05d6469305d224fd009f7662
  | 7, 0 => 0xc224757b98d72b3f8425b93b8166842f7ef30aa07974cc856fafa6b757a7aa6b4ec968ed39b575da36d61ca92c92a79027bad6fd275ff8f50ff5fcaa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100a408240348104806802490050049200
  | 6, 0 => 0x284040005080800000010002420200000000000000000000001000922000001840000070808004910000000000000484040000000000121010000c20000044404000000000049100000142020001840000248800000e101000242020003840400000000000a1010000000000100400000888080011101
  | 7, 0 => 0x1000000000000000400000008000000100000000000000000000000000000000000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 41 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 41 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff0000, 64, 80)] (by decide +kernel) (by decide +kernel) low_103

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (8, 24), (10, 26), (10, 42), (12, 28), (14, 30), (14, 46), (14, 78), (16, 24), (16, 80), (18, 26), (18, 82), (20, 28), (20, 84), (22, 30), (22, 54), (22, 86), (32, 96), (34, 38), (34, 42), (34, 98), (36, 38), (36, 100), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 22, 22, 22, 32, 34, 34, 34, 36, 36, 40, 40, 40, 44, 44, 44, 48, 48, 50, 50, 50, 52, 52, 52, 64, 64, 66, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76]
def r2sG : List Nat := [38, 70, 24, 26, 42, 28, 30, 46, 78, 24, 80, 26, 82, 28, 84, 30, 54, 86, 96, 38, 42, 98, 38, 100, 42, 56, 104, 46, 60, 108, 56, 112, 54, 58, 114, 54, 60, 116, 80, 96, 70, 82, 98, 70, 84, 100, 88, 104, 78, 90, 106, 78, 92, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [55036957043238, 81459094231120, 55165434861610, 81553078495840, 81424831369286, 81458589210704, 55071316795430, 81579353315408, 72782755801696, 83623753965638]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 50
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6a6e458c
  | 5, 0 => 0xe30da3ee8ddc045023c1ddbf206d47700e67025e
  | 6, 0 => 0xffb1a091fdfd1678f77c9c79eb478e99e81100f4e367c639e0379701d0123176cf097fc5cbfa0de6b9965a73b8444e32b61c3ed3affe837babe7c392a14b86569c613c21990ca5d293a27af190c14e078c63d7168bcd310f8870eb76870660c08329b9df81c799da78a8109f779e058774da41bc6de5a7056806fd8b5e502c745de930955d9d2bf655be0dc44d2160bd3bcdf8e037d45d54365b98903632302c2f2285752cc3c1982c0bc92f2bbf5b5429bc49472227845c0f9e98f90794ed70067b62b20114de3f
  | 7, 0 => 0xffa47019fb022fced37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9629d1cc8a8e20287d93125077c76deb743552236d2b30af60b05f565f4485974900c2cb44996c483b20f4e134e3af232faee1db2ebb9d35297cd64f183a16db17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000888888880000000111111110000000011111111000000002aaaaaaaaaaaaaaa800000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000155555555555555555401540154015402aaaaaaaaaaaaaaaa22222220000000040404040404040404040404040404040
  | 0, 1 => 0xaaaaaaaaaaaaaaaa44444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaa2222aaa80002aaaa2222aaa800055005500550055005500550055005500
  | 0, 2 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00000000000000000001540154015401568a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8800000005555555500000000555555558880888088808880888088808880888111111111010101011111111101010100282828282828282828282828282828280550055005500550055005500550055
  | 0, 3 => 0xa0a0a0a000000000a0a0a0a00000000111111111111111111111111000000002aaaaaaaa22222222aaaaaaaa222222204040404040404040404040404040404a0a0a0a0a0a0a0a0a0a0a0a00000000000000000000000015401540154015402aaaaaaaaaaaaaaaa22222222222222250505050505050504040404040404040
  | 0, 4 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a141414141414141400000000000000002a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a50405040504050405040504050405040aaaaaaaaaaaa0000aaaa0000aaaa000155555555414141414141414141414142828282820202020282828282020202055555555505050505555555550505050
  | 0, 5 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0155415541554155415541554155415542aa22aa22aa22aa22aa22aa22aa22aa215151515151515151515151515151515aaaaaaaa88888888888888888888888955555555540154015401540154015402aa22aa22aa22aa22a802a802a802a8044444444444444440000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40c20405
  | 5, 0, 0 => 0x10308b28161032010056004248005500320700551030860056
  | 6, 0, 0 => 0x40c8640158010320a60560040d72ca15801032ca585600320b3941580103215385600f1032ca41800c829150560040c82d3158010308b38560040c82d2158010308a44560040ca01015803c40c82ce610320b28115c034320b28c6
  | 6, 0, 1 => 0x48c82ca1580103222285600320a014158010322128560040c839115840c22ca18570200c87ca158010308a00560040c82de1580103215285601d0c82c6158010320a70560040c86ca15803c40da2ca60032ca41415803c40c82806
  | 6, 0, 2 => 0x40c82eb1580103a8b28560040c800e1580103a4b28560040c82d9a1800c22ca50560040c89ca998010322500560040cb390158010322428560040c81801580103291405600f0c82ca51803c40c22ca60042482ca15800c82ca1c56
  | 6, 0, 3 => 0x40c82ac15803c40c82916
  | 7, 0, 0 => 0x10320b7ca15c40c82ca166700320b29415840ee20b28570040c22ca15840c82ca385710320b28015c03c40c82ca61032252ca15dd10320b28573440c82ca15c40c82ca168710320b28615c010320a0056103b482ca15c40c89cb2857
  | 7, 0, 1 => 0x40c82ca44570040cb290158010320b385610320b64a15c40c82ca50570040c8291158f10320b285710320b28531c40c220b2857bc40c82ca15e010320b2857
  | 8, 0, 0 => 0x10320b2856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 34
  | 5 => 40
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
  | 0, 0 => 0x1c00e000000000700380000ffff00000000000003ffffc00000000ff000ff803fffc03f0001fcffff1c00e0000000000000381c3
  | 0, 1 => 0xffffffffff8f8f8ffc46624fffffffff000000000000000000e0e0e0e30f878c70707003b99db0000ff00eff803fc0003f0001fc
  | 0, 2 => 0xffe000fc0007f00003fc0fffe03e3e3e3ff1f9f9ffffc00003ffff1c0000000e076c00007003b81c31f1f1f1cf0787003fffc0fffe03
  | 0, 3 => 0xe0e300000070707003800001c1cfffffe676c7070700381818e0e0e0e3000000000003f0001fcffff1c00ee676f83800000381c3
  | 0, 4 => 0xffffe0e30f878f8380000000000fcfcfce3efe7ef80000380381e30000ff000ff8038383838c3e1e30000e0e30e070f8383fffffe1e3
  | 0, 5 => 0xff00fffff007f3ff8383fc3e1ffff1c1cfcee67ffffffffffc7e3c1c1c1c00ee676ffc0003f0001fcff1c00fc0007f07070000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9292beb7f402444040f09790091ffff929299540a4a4bffffd00914949ff480ff9b3ffff6ffb6fffeffffbeb7fd564c90909084b81c3
  | 0, 1 => 0x6d6d66abf70f0f0f6846624fffffffffd564e4a4a4a4a40000e4e4e4e32f878cf0f0f097b99db5959ff6deffbf7fc0127f10abfc
  | 0, 2 => 0xffe4c9fe4baff80000900490001e7e7e7fb3f9f9db5b400002ff6e3c242c256e276cd0d0f097b81d31b1b1b1cd0787003fed80ef5403
  | 0, 3 => 0x8080e4e3240204f0f0f097b1193bebefffffe676c6060601301818e4e4e4e32d060c000125b10aafcffffbeb7ff776f9392928cbc1c3
  | 0, 4 => 0xfffff6f3bfd78f9392020824102fcfcfce7efe7ef90919384ba1e3dbdbffda9ff9b3dbdbdbcefe1e3a4a4e4e32e070fdbdbfffffe1f3
  | 0, 5 => 0xff92fffff6aff7ff93b7fdbebffff3c7dfdeeefff6f6f6f7b47e3cbebebeb7fe676ffe4b6ffb4abfcff3c59fccaeff8f0f0400221102
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 19
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf09684d3d53f521ed2f2f7e6ae5a0ed7adb1ba19a419e321988d6115556cd20e5204903b47d0e34d476852ff408cf5aa2b3dbb712a2fd6cd233de51b1f376cbd1635a51414e06d2403b9f89f
  | 7, 0 => 0xef1d8f74dd5a9d66ce630649be7047f6a95904f9a6db65159eb586be91edaff88ed503766b3ea21163fab46e635d6ed145cf79b5407e18382cdfff612788069914e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10a1000000000001021000610040101000010e10000001911009110091100000011210000001401000000040100
  | 7, 0 => 0x100000000000000000000000010000000000000000000000001000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (13, 29), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 96), (33, 37), (33, 97), (34, 38), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 37), (36, 38), (36, 100), (40, 42), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (44, 45), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 54), (52, 60), (52, 116), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [5, 6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 40, 40, 40, 41, 41, 41, 41, 44, 44, 44, 44, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 52, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77]
def r2sG : List Nat := [37, 38, 70, 39, 71, 24, 25, 26, 42, 27, 43, 28, 29, 45, 30, 46, 78, 31, 47, 79, 24, 80, 25, 81, 26, 82, 27, 83, 28, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 96, 37, 97, 38, 42, 98, 39, 43, 99, 37, 38, 100, 42, 56, 104, 43, 45, 57, 105, 45, 46, 60, 108, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 53, 54, 60, 116, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [82562412582992, 45411952110117, 48598429866026, 84727510491206, 81553095337312, 81579303049552, 82682803722282, 82528486907974, 83786478328656, 57274685334822, 57497471686736, 73886710714464, 45402355542624, 75956752881744, 56140780429350, 56140780429349, 56175140678181, 82563014414406, 45145697706026, 81578865139024, 73766303307856]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 98
  | 7 => 521
  | 8 => 360
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xa9747f0ca38b1a74a3536ec5a2e2d2d69e3d1d5a947b808a942f0d04907e80cf8fd3fa46892ada2588259742878310d786946e96861802ab7c1ede3b7ac0487e743addeb736e1bd371d8ddec6f30488c6b7f2a8e6b51192b6abc7e8666626558647689745df98f065da880b959c9515858a60a8155c49659558b7e11555ff246511168194fcc1d144eb0ee5a4d835e754d70c40d4d36900b4c81ff314ad1bef94a219f0049c1e48f479dd11043d460713cb330993adb88f2386e5ce62f77003d2e50d43924a85cc0211d33971e9b09651cd940181b191d1716d0132f162a1ff415a4128c108a0a5f0f56cc230a11968d0863b3ff07fd961a073b7b3a00d14d0e
  | 6, 1 => 0xfc9ed011f5b3b367eeb29911ed96b0bfebfa345ce876e6f2e7b4e2d3e71eb2c2e6bc2108e41ccdc4e2f4e97fe16769e2df4548b4dc96f67ad6ef1f1fd3f39baed2b14bd8d12d4ba0ced21c77ce5732aacc3b1680ca780349c8d94fc8c59694abc4fc094fc405e489c3d0fb9db6db54c9b1c02771af27f2bcadf4fb33adb28fabacfd1881aa01199c
  | 7, 0 => 0x22ee679720b5faaa20ae554020909de81fb56d7a1f58caf81f33d85e1dbcaf411d54a8761c0afee41b995e601b647bc21b61e0a31b594fd71afeb1ca1afb38c61ad303bf19a3723618fa936918de6b0e1885cd54182bcf83179f56e0173fb09715e1007b14742edb13ca842913608136134c178f1269d43e12456c1d11ed677b10c2f50510a1038e10820ec20f1efc4f0f1eed950eb4685e0e5616c60c7697f70b37ca880a11968d09b6b7170959526e0915a7cb0909518d08c5f60d089a90f10897378e080ed28007b3f6a50755a69906e2624605d3c34604cf7e7604c274a204b3b9c502c0323a01f493e501d9bbc601cc892a0173efe300e34541008fd607
  | 7, 1 => 0x4642f66b4567e38b4417dafc428bfec14286ca78427d6d004234e4024212096d41ee1c4e41c9faa241c98f55416478b3412ec884412617ef400fc7a63fc5c2233f3f760b3e9e3d9f3e7a01c23e5214dd3e1d5f403e0eeced3df86ca63d6446dd3cf23fa03cca3eb23c303b813c1464d73bac22e33a98b8af37ccf38237754f5e37246ae43648f560361093413575812334fe19b3341521d832607e9c323c2d9e31d426d331d099fe30fdb59830e893b32fd41c552fb9dcdc2f591bec2d3c4e342d1f897c2d054bb12cc663a72c8ed7c329e34875293bf0c228e7344628e4f5a4272ca486266ebc602604191425dedf74252081eb23a94f69234d75252304fb0d
  | 7, 2 => 0x661f6e2b65b72dbc6599a71c6566451d645e0eb96444381b636865346212ade961b207b26150930961125dfa60a49185604efb1b600664d45f0625af5e8a566b5e3388f15e040a535ded0e415d78e3785d1b37b95c78eec85c64ed535c2735735bfa40e15be1c1aa5bc1c96e5bb6d3e85adb56825a9addfb5a7d058d596bc943580d98ac56cf2e8f56b3e7e0569187ca563011c755ae46e1554ca5bc5410e65d5402e19b53b31556526d246d522f72ed51bceae65171bdfd5127d968511a28bf4fad27fb4e924c5f4e50438c4d974eeb4bec6c984b4d97c54afd6da54afb74aa4ada5453489aa3a84800850a47e4215547c2e0ae47b536f447abc88e46d3ce77
  | 7, 3 => 0x822613d181e9e95c8159c9f07fcaea3a7f1a61ac7f16c98d7ebd748f7e36f1407e0913087ddc08ac7d56409e7c06d0a07bbd82d77b205a2c7ae5581c7ac0487e7a5ea1907a36134c79f6d08479739b36794199d57923b56e78c3b678789f8271783dceec78273e62767f722f75cbffee75969a3f747e6c5c73f9fb95728c1df771bb6861719afeef70e52afe708c04e0706e7105705096566f9475c56f620e026d3284296cfe579d6cf2899a6cc13a4b6c183ada6bc734426ba53ddb6b91a0936b68de716b4b6bdd6b34f9f16ab8e66769d90e1a69cc241969745b966937a9b7683535fc67f50e0767edfcc66782860067479495669967ef668774f666366cee
  | 7, 4 => 0xa497090fa44775c2a28f9fb3a232fd31a20e0a97a1b1e8b9a1237ddaa0fd57dfa0c698b2a020cf0b9ff826e09fe3b1b99e57715f9e4b06549ddef5f49b7335b09acb64e89a8dcbac9a757b5a99e4ee7498dce247983f724e9757991a9748622596c8486896c5f82595b9ba5f95519d4a92da6365928f374991e919b991bbdcff9184e9789181ceca9163212f912e894790faa97290864efd90243caa8fe4f7088fd751e68f3b64ba8ef38f198ec594d28d7c80688ce6217b8ce1a0a78cd964bb89f98e39892a42ff891e3ecb88dc4f8288856b3a884a06e7880948ff86953e1886815118867f203585bd05558530b54b851e1c9a84a63bd983f258eb834dc402
  | 7, 5 => 0xc19019f2c17cad85c1609695c033dd35bfcc71d9bf83f7c1bf37d734be86551cbe844f39bdaa96bcbd816734bd5007a4bcf52ed7bcafb1cdbc346a2ebc21c0afbc0d3be1bbd7c7acbbc40b66bbb2d512bba7e2a8bb34bab4b9b17a84b97fde1ab84159ecb7eeb56eb7c8b347b7a5b791b7a1f54db76b1efdb690892eb57cd63cb4163192b2d23b4ab28eac9cb0fc4020aff5525cafa095e0af750a15af4ae345aeb1f0d4ae42d19aac65e7a8ac1622fbab267fe8aa4fffd9aa06d6bfa9e134e3a9db4af4a9be5ca7a84c7657a74ba7daa72a4aaaa70ff54ba6971700a66ecf14a641fffca62644baa6122c92a5ed39f8a5ecd2b1a5df2d46a58cc0c7a49e2640
  | 7, 6 => 0xdd5f9754dd5737c6dd35b4f6dc44bed7dc198727dbbe72bfdad3b4f7d9c529f5d94d033ad82b1f97d72631afd633f60ad53cc987d52afe11d4f2ea0cd44bf036d445b925d40d082cd3e17c61d3b75591d34c6c91d16d7dc2d0ddf4f4d0a2f2ecd09a36e9d0743fe4cf92f234cf8fac33cf38cdaace7c4248ce4ff5bace4da72fce143b7dcdb5eb8acd679067cd2dcdf1cd1e72efcc3ff22ccbedf5bbcbb81a26cb761153cb03894cca9d12e7c98e3e2dc98542edc952a32ec945605bc8b63699c67f23bdc654369ac6336bb2c61e73d1c5f8d7a5c56630fac55a2346c5330afec5321e52c4d19655c42598aac3aba13ac2a9caabc29ff45cc24298edc219a844
  | 7, 7 => 0xfaa06856f9b12052f9573119f905cab7f8dfb671f8d693c7f8b68fc1f8b26794f874c9fbf8119782f72cb833f71cb87af6fc0241f5aa601df5466ae0f4959a9af3a53ff6f31f4ae7f2bc6806f1ee5b8bf1a6c6a7f19ff405f05a6807eefdf988ee232b98ee0f2c2aede010e7edb1d2a7ed8889f2ed3c9defecbb661ceab46117ea72fa38ea5587dbea3aa59be9df6642e9d2a346e9c81d94e9109f27e8b96856e8aa65b2e7d97a98e5fdd998e5abbc3ae441dd62e4281d62e3fe676ce3f79f46e3d9d697e39f78e3e2e25028e29b2344e1d46842e1366727e08e32fbe02ea024dfc005fcdfbf0fc1df108b66dedfcd84debbf3e3dea08034de50faa1dda632d3
  | 7, 8 => 0xfee102d9fe9edf05fe2600bafe0ccb4cfd3ce2a9fb48fb2efb1a042efaec58acfac76612
  | 8, 0 => 0x2ecb07db2e5ad0f42dc2dfc42cfa0dc62b1fd48528c111d326c7b7642617efd52603f20d25dedf7425050bbd237cdf7522643afd20e76f1520d44a15209f67772073dbac1f1de2f31dedaf2f1d29cf891cf51ab41c60800f1b5837d81b23c1681ac0a6871a9c5f0119056fde1795e89715ecdf7b1526407d14e4c638143b447a13e03d4013b0aa691203cd3d11f56dd811a74fbc1088948f100673930fccaf800f3fa5900e0815b50dadfa5a0c6f7aa80c6a0e1c0c5d09e50c0d30c80bfe0a830a318f15090539cd089092cb0833f08107db97c8072f7f9a0703f3cf06d9ccff065071920449746d039fa6b502b569a20207384501701e9d01203cb500274461
  | 8, 1 => 0x61437d3a5fe8db155f42f66a5e76f40d5e1b5cf35df314645d220a4f5cf92bd15c5e68305c09abb45b104e755a4f1bf4566fec935627727b52f4ce4052d7e4e852c74340528823fa527b426652564fcc5169f3c24fd860234f67b15a4f47666b4ef8d9b44d5b0f1f4d1f0d0a4b7de2204b68370a4a3e1242493fdda9479eb2bf4732c7a14719203d454ab35b451c491b4210a9cf41a5e610416b83fa4129e34b40fbaa5140bb73743f6bf1183eeef4383ee651823ea9d6383e95daab3e01a1153d5b38783d4090303cecc7523a9af68e3a5d6d8d38b598033758d8c136703f8936650291360b263134f2412834ee810e331bd8e232ffd8c230ef0df92ecb0af8
  | 8, 2 => 0x8f0439188ed83cbc8d9f7cfb8d7050208ca426748bf8ef46873a78128679d8ee8595705b84a4eb098494356b845f52cd84554d61834f786382912c5380761e007f4e6f717eb1fcf27e439ce07dbe67387d7af2fe7cc55b347bf5a68f7b4f81ea7ae5581c7a7d5151796de2c778bbf1df789c2ad67824a817781bbe8877e7dc9d7761408c7718055975ae762f757c98e97579939174b531aa72e839917261ed79718bd788709f29e07014b70e6ffb47d66fdfd4706ece9a516ddf9bf86dc9ac696d7021b16ccba2d86aef6af06990f250698745fb6845dcd76810f87c6633c4bb650d0185640b0b2163e72fb762e4a8246256236e61da8d7c61aab76f619d587e
  | 8, 3 => 0xb7304f88b6ad522db64ac61eb4ca53c9b30751c1b2aee19fb270e6dfb23cd91ab1969067b12b8a76b110a28cb0def860b0ba412eaf3dcd76af29480eae42d19aae13f666ad59fbe6acd12ef0acade3f4ac88f15aac857047aba938e9a90a9eb1a787170ba7451c10a4dddfcfa4219285a390573ea22ad984a1f93924a0580e3aa01ea3699f665d639f3ab2489ed6f20d9ea809f79e87d3649e57715f9ddc40279d88b8ae9d7dd3be9d74f3089c5f7a039c2db8489af4a6149abe4f199a24df759a1ae87b99f3538199e605dd988a940b9856c76d9832770f974b55c3971576b39625d4d49579d74f948b205493ed392e92e0a5cc92b76c1d924c0e449016997d
  | 8, 4 => 0xe7529919e6b6c017e65117a9e62d067de6004226e52a3fb8e4fa4eb6e3db6be9e38914cee1f7d916e19a597cdffc3c88df333469ded08536dd999779dd55e609dc73032bdb9cc1d4da67937ed9997548d980a4dad92f797bd76b586dd744e4e4d64c5e49d5a17579d56e1b5dd46d5c29d395ba5ad1d1994cd18f0176d0a04b2ccee4c0d7cdfdc547cd1adb1fccaea0ebcb10881bcaa8a944c95ae30ec949d226c88e04d1c87414b8c7b2b977c78ef939c665ab70c6160ec4c4fea445c3c94e1ec3a8c66bc28895cfc24a4dcbc23db30dbe9151c1bd29a123bcb08eaabca76cc7bb57e24fba6412eab9a197a3b94a71c2b8df7cc3b8aa9a25b87c35b6b873dd03
  | 8, 5 => 0xff1600c5feda9194feb4916afe9888c1fe2600bafe1aa226fdcbb131fd95197efd6648a9fcfd74c7fc53be82fc519ce6fc481500fc1715cdfbd7cab9fa8ae9a3fa7fc083fa61561cfa3b72c5f855826cf7f40dc3f4e5aef1f4a756a7f43ab31cf37db4a2f3481209f25a4ea2efced22eef8f5aa1ef463ff4eef0d408eee682d4ee573222ee18f3a5ed407379eb9a0147ea35130de87f2d23e81538b7e7919837
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fd54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eac905a35aa83b7fa904481bd85e9baae6992b6f74f82f77d475dbbe84328eb013f2081f136c21e2330be63352efa42271b37b02519d9378511f2fca40ebf39420c51f0e906b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffffffffffffffffff00ff00ff00ff00ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000eeeeeeee00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xffe0ffe0ffe0ffe0ff00ff00ff00ff0000000000ffffffff11111111fffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa33333333cccccccc33333333ccccccccfff0fff0fff0fff0ff00ff00ff00ff000000000000000000ffffffffffffffff
  | 0, 2 => 0xe0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0f0f0f0f0c0c0c0c0e0e0e0e0c0c0c0c0ffffccccffff0000ff00cc00ff000000cccccccccccccccccc00cc00cc00cc00ffffccccffff0000ffffccccffff0000f0f0f0f0f0f0f0f0e0e0e0e0a0a0a0a0ffffffffffff0000ffff0000ffff0000eeeeeeee00000000eeeeeeee00000000
  | 0, 3 => 0xffffffff00000000ffffffffcccccccc00000000cccccccc00000000ffffffffccccccccaaaaaaaa88888888e0e0e0e0e0e0e0e0e0e0e0e0000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffffffccccccccccccccccccccccccffffffffffffffffffffffff00000000ffffffff000000000000000000000000
  | 0, 4 => 0xcccccccccccccccccccccccc88888888ffffffff00000000aaaaaaaa00000000ffccffccffccffccff00ff00ff00ff00ccccccccc0c0c0c0ccccccccc0c0c0c033333333333333333333333333333333f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccccccccccccccc88888888888888881f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f
  | 0, 5 => 0xcccccccccccccccccccccccc00000000ffffffffffffffffff00cc00ff000000eeeeeeeee0e0e0e0e0e0e0e0e0e0e0e00000000000000000ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00fffcfcfcfcfcfcfcfcececececececececc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 6 => 0xf0f0f0f0f0f0f0f0e0e0e0e000000000ffffffffffffffffe0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f00000000000000000f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000000000000000000000ff00ff00ff00ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 7 => 0xfcfcfcfcccccccccececececccccccccffffffff00000000f0f0f0f000000000fcfcfcfcccccccccfcfcfcfccccccccc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfffffffffffffffff0f0f0f000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffeeffeeffeeffeeff00ff00ff00ff00e0e0e0e0e0e0e0e00000000000000000
  | 0, 8 => 0xcccccccccccccccc3333333333333333f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffff00000000cccccccc00000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffffffffffeeeeeeee00000000e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000fcfcfcfc00000000
  | 0, 9 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffe0e0ffff0000ffffe0e0ffff0000ffffffffccccccccffffffffccccccccffffffffe0e0e0e0e0e0e0e0e0e0e0e0cccccccc33333333cccccccc33333333ffffffffe0e0e0e0ffffffffe0e0e0e0e0e0e0e000000000e0e0e0e000000000ffffffffcccccccceeeeeeeecccccccc
  | 0, 10 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeefffffffffffffffff0f0f0f0f0f0f0f0fefefefefefefefeeeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f1f1f1f1f1f1f1f1fffe0ffe0ff00ff00ffe0ffe0ff00ff00ffffffffffffffffe0e0e0e000000000ffffffff0000000000000000ffffffff
  | 0, 11 => 0xaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000000000005555555555555555e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0
  | 0, 12 => 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffffffffffeeeeeeeeaaaaaaaaffffffffffffffffcccccccc00000000ccccccccccccccccccccccccffffffffffffc0c0ffff0000ffffc0c0ffff0000efefefefefefefefefefefefefefefefffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 13 => 0xffffffff0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccccc0ccc0ccc0ccc00f0f0f0f0f0f0f0f0f0f0f0f00000000ccccccccccccccccddddddddddddddddfff0fff0fff0fff0aaa0aaa0aaa0aaa0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0333333333333333333333333ffffffffaaaaaaaaffffffffaaaaaaaaffffffff
  | 0, 14 => 0xff33ff33ff33ff33ff00ff00ff00ff00afafafafafafafafafafafafafafafafeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 15 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ccccccccccccccccccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaae0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaffffffffffff0000ffffccccffff0000
  | 1, 0 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffff111111111111111103030303030303030303030303030303ffccffccffccffccffccffccffccffcceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeeef0f0f0f0c0c0c0c0f0f0f0f000000000ffffffff333333333333333333333333
  | 1, 1 => 0xffff0000ffff0000ffffffff0000ffff0000ffff00ffffff00fffffffffffffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0f000f000f000f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 2 => 0xf000f000f000f00ff00ff00ff00ffaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0000000000ff00ff00ff00ff00ff00ff111111111111111111111111111111110000000055555555555555555555555500000000ffffffff55555555ffffffff
  | 1, 3 => 0xafafafafffffffffafafafaffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff00cc00ff000000ff00cc00ff000000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fafafafafafafafaeaeaeaeaeaeaeaeafffffffffffffffffcfcfcfcfcfcfcfceeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333
  | 1, 4 => 0xcccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3333333333333333322222222222222220000000000000000eeeeeeeeeeeeeeee0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eafafafafaaaaaaaaafafafafaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xfffffffff0f0f0f0ffffffff00000000ffffffffffffffffc0c0c0c000000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffc0c0c0c0ffffffffc0c0c0c0fcfcfcfc00000000fcfcfcfc00000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0
  | 1, 6 => 0xffffffff33333333ffffffff3333333333333333000000003333333300000000f0f0f0f000000000a0a0a0a000000000111111115555555511111111555555553f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f10101010101010101010101010101010f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a011111111111111115555555555555555
  | 1, 7 => 0xaaafaaafaaafaaafaaafaaafaaafaaaf000033330000ffff000033330000ffff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffff00ff00ffffffffff00ff00ffffffffffffffffffffffffaaaaaaaaff0fff0fff0fff0fff00ff00ff00ff00eeeeeeee00000000aaaaaaaa00000000afafafaf00000000afafafaf00000000
  | 1, 8 => 0xffffffffffffffffffccffccffccffcc000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00ffffffff00000000ff00ff0000000000eeeeeeeeeeeeeeeeeeeeeeee00000000ffc0ffc0ff00ff00ffc0ffc0ff00ff00eeeaeeeaeeeaeeeaeeeaeeeaeeeaeeeaffeeffeeffeeffeeffeeffeeffeeffee
  | 1, 9 => 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaafefefefefefefefefefefefefefefefe00000000000000005555555500000000ff00ff00ffffffffff00ff00ff00ff00fffffffff0f0f0f0aaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaa05050505050505055555555555555555
  | 1, 10 => 0xffffffff0000000000000000ccccccccccc0ccc0ccccccccccc0ccc0ffffffffffffffffffffffffff00ff00ffffffffffffffffafafafafafafafafeeeeeeeee0e0e0e0eeeeeeeee0e0e0e0cccccccccfcfcfcfcccccccccfcfcfcfaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeeee0eee0eee0eee0eee0eee0eee0eee0
  | 1, 11 => 0xeeeeeeeeeeeeeeee0000000000000000eeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeafafafafa00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffff00000000fff0fff000000000aaaaaaaafafafafaaaaaaaaafafafafaffffffffffffffff00000000ffffffff
  | 1, 12 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaaeaeaeaea00000000eaeaeaea00000000003300330033003300ff00ff00ff00ffeeeeeeeeffffffffeeeeeeeeffffffff00000000000000005050505050505050ffffffffffffffffeaeaeaeaeaeaeaea
  | 1, 13 => 0xfffffffffffffffffafafafafafafafa333333333f3f3f3f333333333f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0ffffffff15151515151515151515151515151515f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e011111111000000001111111100000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 1, 14 => 0xf0f0f0f000000000f0f0f0f0ffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe00f0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff3333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0ff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1cfcfcfcfcfcfcfcfcccccccccccccccc
  | 1, 15 => 0x111111111111111100000000333333333333333333333333ffffffffccccccccffffffff00000000aaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000000000333333330000000033333333f0f0f0f0fffffffff0f0f0f0ffffffff
  | 2, 0 => 0x3333333333333333000000000000000033333333ffffffff33333333ffffffffcccfcccfcccfcccfcccfcccfcccfcccff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0333f333f333f333f333f333f333f333f11111111ffffffff11111111ffffffff333033303330333033303330333033300f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f
  | 2, 1 => 0xfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00ff33ff33ff33ff33ff33ff33ff33ff33aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ffffffffffffffff3333333333333333
  | 2, 2 => 0xffffffffffffffffffaaffaaffaaffaaffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000000f000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0fffccffccff00ff00ffccffccff00ff00fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000000000000000cccccccccccccccc
  | 2, 3 => 0x330033003300330033003300330033fffffffffffffffffffffffff0f0f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000000000000000f0f0f0f0f0f0f0f0
  | 2, 4 => 0xfff0fff0ff00ff00fff0fff0ff00ff00f0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfcccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c00000000000ff00ff0000000000ff00ffff00ff00ffffffffff00ff00ffffffffffccffcc00000000ffccffcc00000000fff0fff000000000fff0fff000000000
  | 2, 5 => 0xffffffffffffffffffffffffccccccccfffffffffcfcfcfcfffffffffcfcfcfcc0c0c0c000000000c0c0c0c000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x281018100d0018320502008021860381408170080180e0502058020060385418010580180e0503008280060384c08020080180e0502048020060881018100080180e0507808020060281018010700180e05020340200602810180b0500180e0504808020060401c0a060100580a040180802006
  | 6, 0, 1 => 0x401c0a2c0100580e0515808020060283006011500180e05020a4500060281018271300180e0512808020060381408021200180a040600c460060281044010580180a040600c420060281002200f80180a04060783a0060384408020080180e05020700200602810020b0d80180e050200828006
  | 6, 0, 2 => 0x381404011880181007028101a016038140802180018100702808022a6038140817178018100702810042360281804010f80180e05030044000604014080c0180580e1317030020b6038141a011500180e05020344600602810060d0080180e05020b4020060381404231500180e050200834006
  | 6, 0, 3 => 0x281084010f80180a0401804820060281080280580180e05020307e0060281018030d00180a041f0901600603814083d0100180e050202c7800603814083b008e980e051c80802006038140836008e180e05020dc02006038140836008d580e05020d034006038140802198c980e050200440006
  | 6, 0, 4 => 0x281004230f80180e0500880540060393808020080180e050208c400062681408020f00180e050213002006028101803198c980a040612c160062501408490080180a04061203c00603814080c0591d80a0423114160060381408440580180a040610c021860381408301d00180a04060bc4c006
  | 6, 0, 5 => 0x381408012980180e05030084600603814a402008018100502008021f60381458020080180e0502008a2016028181803008018100702810022060381408340080180e0502030a20160281018010594180e050210802006028101a010f80180e05020346632602808022a0f80180e0502004164f6
  | 6, 0, 6 => 0x381408021780180e050303402006
  | 7, 0, 0 => 0x200e050303016237001780a042e89016007000200e0502170020b70001c0a042d95c020070001c0a042d15c50007000000e0501004540060001c0a0400964820070001c0a550082c543570001c0a0406004b00070001c0a570090454007000000e0502008460060001c0a0c1782c540070001c0a0406120020070001c0a0406158020070001c0a042a82c463570001c0a040615002007
  | 7, 0, 1 => 0x640a042e00416187001780a042e95c020070001c0a04009a0820070001c0a06060c0160070001c0a040619c020070001c0a040082ccc0070001c0a0406194020070001c0a0406190163270001c0a040618c16007000000e0502034020060001cc40406004160070001c0a090602c460070001c0a0430804820070001c0a040609cc00070001c0a042a890160070001c0a0406004be007
  | 7, 0, 2 => 0x1c0a0439004820070001c0a043882ce00070001c0a040082cde0070001c0a06061b816007000200e050215c024170001c26040602c46007000200e05020305e0b70001c0a0130104540070001c0a040082cda0070001c0a04061b002007001340e0502008020070001c0a043008c820070001c0a0406004d60070001c0a06060044c00700014080c009a83e0070001c0a040602cd2007
  | 7, 0, 3 => 0x1340a040f02c820070001c0a040100440007000640a04060bc16187000140c0c009a03e00700014080c3a8043e00700014080c010043e00700014080c080043e0070001c0a042315c02007001340a040615c3c0070001c260c0082c5400700000100702810040160001c0a0401004460070001c0a042d0a0c00070001c0a043a004820070001c0a0406004400070001c0a06061cc02007
  | 7, 0, 4 => 0x1c0a04061e448007000200e0502004c041700014020b208a83e0070001c0a04230cc16007000640a0c0082c5418700014080c009643e00700014080b119043e0070001cf0040600416007000141857008a83e0070001c0a770602c46007000640a040602c461870001c0a0c0082c62007001780a042e804c00070001c0a06020080200700014080c2b88c3e00700014080c009d83e007
  | 7, 0, 5 => 0x2080a0406040020070001c0a0606004c80b70001c0a04008e8820070001c0a0440804160070001c0a040602d000070001c0a043f82cfc0070001c0a04061f4160070001c0a0423004c0007001340a0406078c0007000200e1302030020b70001c0a04061f01600700014085a1402c3e0070001c0a04061ec020070001c0a04061e8020070001c0a04061cc020070001c0a04061b816007
  | 7, 0, 6 => 0x14080c390043e0070001c0a040621c460070001c0a06061d4020070001c0a04060050c0070001c0a0606008020070001c22040602c460070001c0a0606040020070001c0a041e8a016007000200a040615c021f70001c0a04061d0663270001c0a2c0615c020070001c0a041402d0a007000141801300a83e0070001c0a84060501600700014080c3008c3e0070001c0a0400a0c82007
  | 7, 0, 7 => 0x1c0a04010043e0070001c0a0406004d40070001c0a040622802007000200a040082c821f70001c0a0406224460070001c0a0c00a1c540070001c0a040082d100070001c0a060615c460070001c220c0082c540070001c0a2c0082c820070001c0a0606004ec0070001c0a042e890160070001c0a042e15c0200700014080c0800400187001780e05020080200700014080c3a0043e007
  | 7, 0, 8 => 0x1c0a062d0a0160070001c0a250602c460070001c0a043b08c820070001c0a0c0082d260070001c0a0c00a48540070001c0a0406005220070001c0a0406005200070001c080c0082d1e0070001d1c0c0082c620070001c0a8d46004160070001c0a0606004b20070001c0a04010043c0070001408460082c3e0070001c0a044595c020070001c0a060588c820070001c2604060a016007
  | 7, 0, 9 => 0x1c0a0408008020070001c0a04060052c0070001c0a041782c820070001c0a0606180460070001c0a0400a54820070001c0a042e004c000700014080c2b80c02007000200e0502031280170001c0a042a95c023570001c0a0606004d0007000200e0516030162370001c0a013b104540070001c0a0c1202c54007000200a0406004c01f70001c0a2b0602c460070001c0a040615c5e007
  | 7, 0, 10 => 0x2080e0502008020070001c0a06061c8020070001c0a0406005380070001c0a040626c020070001c0a042a808020070001c0a090615c020070001c0a044d0a0160070001c0a042b808460070001c0a04062640200700014080c00a0c3e0070001c0a040602d30327000200e0503030ae0170001c0a0c0082d2e0070001c0a0c0d02c5400700014080c008e83e007001780a062e80416007
  | 7, 0, 11 => 0x1340a0606078160070001c0a042b805440070001c0a04060bcc00070001c0a0400a8482007038140c0c00914160080001c0a042b834020070001c0a0406280460070001c0a090082c82007000200e050203002927000200e0503004164170001c0a04060053e0070001c0a0406184020070001c0a9e02008020070001c0a5701004540070001c269d06004160070001c0a06061d002007
  | 7, 0, 12 => 0x1c0a045402c460070001c26040615c0200700014085c0082c3e0070001c0a060629c160070001c0a06530041600700014080c01804c0007001340a04061d43c0070001c0a0452804160070001c0a040100400187000200e0502004ec4170001c0a040600548007000200e0502030480b70001c0a0c00a8054007000200e0502031460170001c0a06230041600700014580c0082c3e007
  | 7, 0, 13 => 0x14088b0082c3e0070001c0a0406005620070001c26040082c82007000200e050602c462a70001c0a040600560007002bc0a042e804160070001c0a060615c280070001c0a04060a4020070001c0a04060055c0b700014080c00ab43e00700014080c0082d5818700014080c00aac3e007000140c0c0588c3e0070001c0a041d80416357002a80a042e804160070001c0a04548a016007
  | 7, 0, 14 => 0x1c0a0c00898540070001c0a04061ec5e007002dc0a040602d6c0070001c0a04060056a0070001c0a060600474007000640a040615c021870001c0a0406804c00070001c0a043a008020070001c0a0406005680070001c0a042d02d660070001c0a040609846007000200e050215c040170001c0a0c0588c620070001d1c0606004160070001c0a0406005640070001c0a042d1c850007
  | 7, 0, 15 => 0x1c0aba0082c820070001c0a040610c020070001c0a0c1982c543270001c260406004c0007000000a04010043e0060001c0a040629c16007000640a040082c821870001c0a0453004160070001408550082c3e3570001c0a0406005720070001c0a04010cc02007000140857009043e0070001c0a0400ae08200700014080c1782c3e0070001c0a042300416007000000e050200440006
  | 7, 1, 0 => 0x1c0a062e004160070001c0a0406304600070001c0ac002008020070001d1c040600416007000141801340a83e0070001c0a04060057e007001780a041f004160070001c080c0082d7c0070001c0a040082d7a00700014120c0082c3e007000200a0606004161f70001c0a04008a074007002f00e05020080200700014080c3408c3e0070001c0a040615c28007002ec0a04060044c007
  | 7, 1, 1 => 0x1c0a840200802007001340a0423078160070001c0ac706050160070001c22040615c0200700014085d0082d8c007000140801301043e007000200e0502030022670001c0a9e46004160070001c0a04060058a007000200e050600416317002f00ac406004160070001c0a04060043a0070001c0a0401004003270001c0a040630c020070001c0ac20600416007000200e0502030600b7
  | 7, 1, 2 => 0x1c0a062b804820070001c0a040633c020070001c0a0467008020070001c0a06060bc160070001c0a04060059a0070001c0a042a804740070001c0a0400a1c8200700015980c0082c3e0070001c22040082c820070001c0a0406005960070001c0a042e808020070004c080c0082c3e0070001c0a04061e4020070001c0a040082d940070001c0a0406324020070001c0a040600590007
  | 7, 1, 3 => 0x1c0a0406158340070001c0a2b0615c020070001c0a04061d4460070001c0a0406008460070001c0a0406040460070001c0a250615c020070001c0a0400b44820070001c0a040615c480070001c0a0400a48820070001c0a04060055a0070001c0a0406340020070001c0a0406005560070001c0a042e00416007000200a0406004d01f7000000e0503008020060001c0a9e0200474007
  | 7, 1, 4 => 0x1c0a040615c340070001c0a0c009d8540070001c0a0406358160070001c0a250082c82007003540ac406004160070001c0a0400b50820070001c0a041202c820070001c0a0c3a80454007000640a04060044c0070001c0a040634c020070001c0a0c01004540070001c0a0c08004540070001c0a0406348160070001c0a04061d846007000200e0516030ae017002a80a040607816007
  | 7, 1, 5 => 0x1c260606004160070001c0a046e004c00070001c0a046d8a01600700015b40606004160070001c0a0c00964540070001c0a0b11904540070001c0a040d02c820070001c0a06009808200700014080c00b643e0070001c0a04060bc1600700014080c0082db0d770001c0a040616446007000200e0516004164170001c0a0406034020070001c0a0c2b88c540070001c0a2b0082c82007
  | 7, 1, 6 => 0x1c0a040100400df7000200e05020300401700014080c00a1c3e007000200e0502030200170001c0a0c009a05400700044080c0082c3e0070001c0a04061d002df70001c0a0401004003870001c0a0406378020070001c0a0401004003570001c0a04061a0460070001c0a040608d480070001c0a5a1402c540070001c2604061d4020070001c0a0406005ba0070001c0a0406090c0007
  | 7, 1, 7 => 0x1c0a04061d04200700014080c3a00c02007001780a5d0082c540070001c0a0c0082dc6007000200e0502030ae237000200e050203002767000140c0c2b8043e0070001c0a0c3008c5400700014080c710043e0070001c0a04060ec02607001780a042e82c460070001c0a0406005c20070001c0a0406005420070001c0a040638002007000200e0502030ea0170001c0a0400a8082007
  | 7, 1, 8 => 0x1c0a0c3a004540070001c0a040615c6000700014080c018cc0200700014080c7382dcc0070001c0a0c3900454007000200e050202c4641700015b404060041600700014080c00a483e0070001408400600416007000140c01059043e00700014080c00b943e007000200e050615c022a70001c0a0406390020070001c0a04061d0460070001c0a040600c020070001c0a04061c846007
  | 7, 1, 9 => 0x1340a0c0f02c540070001c0a040602ddc007000200e0502168500b70001c0a0476804160070001c0a0406005d80070001c0a047595c020070001c0a041802c82007000144a0c0082c3e0070001408013b1043e00700014080c1202c3e0070001c0a042302c460070001c0a0406304020070001c0a0406005d4007003a40a040082dd0007000200e050082c822a70001c0a0c2b80462007
  | 7, 1, 10 => 0x1c0a042d0080200700014180b118a83e00700014080c0d02c3e007000140c0c009803e0070001c0a040600570007000200e0502030026870001c0a042e804740070001c0a047802c820070001c0a040615c663270001c0a043a03402007000200a2c06004161f70001c0a0477804740070001c0a0400898820070001c0a460082c540070001c0a01059046200700014560c0082c3e007
  | 7, 1, 11 => 0x140801341043e0070001c0a04060e8460070001c0a0c0098062007000200e0502030e80170001c0a040602de6007000200e0502030e40170001c0a04060c0c00070001c0a040082de4357000140857010043e007000200e0506004c02a700020bc0502174020b70001c0a041982c823270001c0a0478805240070001c0a04068cc020070001c0a042b80440007000200e0502030c0237
  | 7, 1, 12 => 0x209a05020303c0b70001c0a047895c020070001c0a047d004160070001c0a0c00a0c540070001c0a0406005b20070001c0a0c008e85400700014080c00a803e00700014080c0f02df20070001408f80082dee0070001c0af602008020070013426040607816007001780a040082dea0070001c0a040620c46007000200e0502008020070001c0a0406005e80070001c0a390615c02007
  | 7, 1, 13 => 0x1c0a0406005fe007001280e0502008020070001c0a06009d8820070001c0a041b00802007000200a040602c461f70001c0a0606090160070001c0a2c0602c460070001c0a042e0bc160070001c0a041e830ae0070001c0a040602dfc007003f40a0406078160070001c0a0406005f8007000200e0502118020b70001c0a04060d8020070001c0a0406005f60070001c0a060600524007
  | 7, 1, 14 => 0x14080c008983e0070001c0a040612402007000141801058c43e0070001c0a5c0082c540070001c0a0406388020070001c0a04064141600700014080c1802c3e0070001c0a0482004160070001c0a040602e060070001c0a042e02c460070001c0a040600604007000200a0c0082c541f70001c0a040602e020070001c0a040600600007001340a0406040020070001c0a040625002007
  | 7, 1, 15 => 0x14080c1982c3e327001340a0406114160070001c0a0406006180070001c0a040082e170a7000640e0502008020070001c0a0401124020070001c0a040602e120070001c0a0406005a20070001c0a8b0082c540070001c0a062b808020070001c0a040602e110770001c0a042307816007000200e0502030023a7001340a040602e0c00700014080c008784c0070001c0a044582c46007
  | 7, 2, 0 => 0x1c0a042b88c820070001c0a0406005a80070001c0a0406090160070001c0a0401005240070001c0a040628c020070001c0a043a80482007000000a040600c020060001c0a0401004820070001c0a040800482007
  | 8, 0, 0 => 0x3814080c39004500080381408c4060041600803814080c0082dcc008038161a040602c4600803814080c46004160080001c0a0c0588c540070001c0a0406068160070001c0a0606004c0007038140855008a01600803814085a060a0160085e014080c0082c3e008000200e0516030020b703814080c73804160080001c0a2b060041600703814080c0082db00080381418010590454008
  | 8, 0, 1 => 0x40640e0502030020b80001c0a040600540007038140801059040035803814080c05c2046008038140911060041600803814080c2b80400df802a10080c0082c3e00803814080c0082d6600803814080c00c40160082f014080c2e8041600803814080c00990160080001c0a042b8080200703814080c2b80400358038161e04060041600803814080c00c38160080281018010587c00328
  | 8, 0, 2 => 0x3814080c0d0041600803814080c0082dd00087481c0a040082c8200803814080c0082e28008000200e050203016237000140c0c0082c3e007038162604060041600803814080c23004160080381624040600416008038140c0c19804160082681c0a0c0082c5400803814080c00890160080401c0a0406004164182681c0a040602c4600803814080c0082d8c00802810185d0082c3e008
  | 8, 0, 3 => 0x38150806060041600803814085a0082c820080001c0a04060cc16327038162e0406004c000803814080c0082df200803814085a0615c020080001c0a04060044c00703814080c00c58160080401e2a0502030020b80001c0a0c0082c62007038140c040602c460080001c0a04060c0160075e01c0a06060041600803814080c0082d6c008000200e0506004162a70381418010588c54008
  | 8, 0, 4 => 0x3814080c8d0041600803814085a06004c000803814080c008c0160086a81c0a06060041600803814080c00c64160080401c0a040082c8200803814080c0082de40080281018010587c003580401c0a0406004162380401c0a0406460020b82f01c0a042e8041600800014080c009a03e0070401c0a040615c02008038140c0c2e804160087e81c0a040600416008041340e0502030020b8
  | 8, 0, 5 => 0x3814080c198041632803814080105904e00082f01c0a0c0082c5400803814088b06004160088e01c0a0406004160082681c0a0406078160082f01c0a040602c4600803814080c0082d580080381408710082c820088d81c0a040600416008038141204060041600803814085d008a0160085d81c0a0406004c00080401c0a0602030020b803814080c2e0041600803814080c3a0cc02008
  | 8, 0, 6 => 0x2810b40c0082c3e00803814080c2b805240080001c0a0406008020070001c0a04060400200703814085506004163588f01c0a04060041600803814080c2b804820080381418011402c540086a81c0a0406004160080c81c0a040615c020080381418010f02c54008038141801058a83e00803814080c1402c46008038163a04060041600803814080c0f02c4600803814080c0588c3e008
  | 8, 0, 7 => 0x401c0a0406004161f80001c0a01059045400703814083d06004160080381408550602c460080384c080c008781600803814080c0082d0a00804014080c0082c3e00803814080c0082d300080001c0a0406004b20070001c0a040588c82007041780e0502030020b80001c0a0c2b804540070001c0a040615c460070001c0a0406004ec0070c81c0a040082c820080001c0a04061d402007
  | 8, 0, 8 => 0x38141801058a80018803814080c0082e3e0080001c0a04061804600703814080c0588c0018803814080105904010a82681c0a040615c020080001c0a0406004d00070281018010587c00d780401c0a0406004500b80001c0a042d0a01600703814080c00980820080401c0a04060043c0b803814aa0c0082c540080c81c0a0406004c0008038153c040602c4600803814080c1f00416008
  | 8, 0, 9 => 0xc814080c0082c3e0082681c0a04060cc16008000200e0502004164177481c0a0406004160080381408010588c8200803814080c0082e0c0080001c0a04061d0020070001c0a04061c802007038140c5a060041600803814080c0588d6c008000200e0502030ae017038164004060041600803814080c2b804460080001c0a0c00980540072681c0a040082c82008001780a042e80416007
  | 8, 0, 10 => 0x2c88080c0082c3e00803814080c1982c4600803814089a0600416008038140c040082c8200803814085a008a0160082681c0a0406004c000803816420406004160080401c0a9e02030020b80001c0a042300416007001340a040607816007028101801059043e00803814080c00914160080401c0a0406006200b8038140c040615c020080401c0a042a830020b803814080c0f0a016008
  | 8, 0, 11 => 0x1c0a04060050600703814080c0588c003280001c0a0406004740070381408a90600416008038140c0406004c00082f01c0a04060901600803814560406004160085e01c0a040602c46008038158e060600416008038144a040600416008000200e05020300260703814080c0098046008000141801058a83e00703814080c00980420080381418330082c5400800014080c0588c3e007
  | 8, 0, 12 => 0x200a0406004161f7038158e0406004160080281018010588c3e00803814080c38804160080401c0a04060cc020b8038140c0c0082c82008038140c0c0082c6200803814080c2e82c460080c81c0a06060041600803814080c009804c0082f01c0a040615c0200826814080c00878160080381508040602c46008038141801058a80032826814080c0082c3e00803814080c0082e46008
  | 8, 0, 13 => 0x42f00e0502030020b803814080c93004160080001c0a060602c4600703814080c009d88200803814080c0082ce000803814080c2b804500080001c0a042e0041600703814080c92804160085b81c0a0406004160080281018010587dee0080c81c0a04060041618803814080c2b8043c00803814080c00c901600803814185d0082c5400803814080c2b8043e0082f01c0a040082c82008
  | 8, 0, 14 => 0x3814080c0082cfc00803814080c198a01600803814085d0082c0035803814080c2b8080200803814080c2b840020080401c0a8402030020b803814080c0082c620082f01c0a0406004c000803814080105c2c8200802811f00c0082c3e0080001c0a0445804160070381408011402c8200803814087f060041600802818080c0082c3e0080381408010f02c82008038140801059043e008
  | 8, 0, 15 => 0x381408550082c82008038164e040600416008038151a060600416008038153c040615c0200803814080c008a0c00084101c0a040615c020080381644040600416008000000e0502008020060381408550615c020080001c0a042a804163572681c0a06060041600803814080c00878c00080401c0a0406174020b803814080c009803e0080001c0a042b804820070001c0a04060bc16007
  | 8, 1, 0 => 0x1c0a04009808200703814080c00ca016008038140801059040018803814080c0082e100082f014080c0082c3e008038141801058a80035803814080c2b8040018803c540a04060041600803814080c0f02c00328038153c040082c820080001c0a09060041600703814080c0588c00358000200e0503030020b7038140c0c0082c46008038161a04060041600803814080c0082dea008
  | 8, 1, 1 => 0x281018e70082c3e00802810180105b603e00803814080c3a15c0200803814080c8c0041600803814080c00980b2008038151a04060041600803814080c1d80416008038153c0406004c00080281018011402c3e0080001c2604060041600703814080c008bc1600803814080105905d00080281018010f02c3e00803814085506004c000803814080c0588c010780381626040082c82008
  | 8, 1, 2 => 0x2681c0a04230041600802810aa0c0082c3e0080381408f806004160085e01c0a040615c0200803814b40c0082c54008000140801059043e0070381408330082c820089481c0a040600416008000640a04060041618703814085a0602c460080281018010587dcc0080381408db060041600800014080c2b8043e00703814080c2b8cc02008038153c04060c01600803814080c0082dee008
  | 8, 1, 3 => 0x38140c0c008a0160080281018010587c0018803814080c19804c0008038140c0c00850160080381508040615c02008038140c0c00878160080c81c0a042e004160080401c0a0c0082c54008038140c0c0082c3e00803814080c2b8040032803814080c3a004c00080401c0a040602c460085e01c0a040082c8200802a78080c0082c3e0080381580040615c020082f01c0a060600416008
  | 8, 1, 4 => 0x38140c0c460041600803814087f0602c460080001c0a060615c0200703814085d0082c820085501c0a0406004160080401c0a042d030020b80381408ce0615c020080001c0a04060050e0070001c220406004160075e01c0a0406004c00085b81c0a040602c460080381508040082c8200803814080c2e95c0200803814080c3a8043c00800014080c009803e0070381408010590400328
  | 8, 1, 5 => 0x381408ef06004c00089501c0a0406004160082f01c0a042a8041600803814080c009807400803814080c0588c8200803814080c009a03e0080281018330082c3e00803814080c008501600803815080406004c0008038140c5506004160080c81c0a040602c460080001c0a0406005240070001c0a060082c820070c81c0a04060bc16008038140cc406004160085781c0a040600416008
  | 8, 1, 6 => 0x3814080c0082e160080001c0a25060041600703814080c2e804c00080001c0a04009d8820070001c0a0406090160070c81c0a0c0082c5400803814080c0588cfc008038153c060600416008
  | 9, 0, 0 => 0x401c0a04060041600803814085a060041600803814080c0082c003580001c0a06060041600703814080c2e80416008038150804060041600803814080c0082c003285e01c0a04060041600800014080c0082c3e00703814080c19804160080001c0a0406004c000703814080c0082c00188038153c04060041600803814085506004160080001c0a040082c820070001c0a040615c02007
  | 9, 0, 1 => 0x3814080c008a01600803814080c008781600803814080c0082c3e0082f01c0a040600416008038140c040600416008000200e0502030020b703814080c0082c460082681c0a0406004160080001c0a0c0082c540070001c0a040602c4600703814080c0082c820080c81c0a040600416008
  | 10, 0, 0 => 0x1c0a040600416007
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
  | 0, 0 => 0xfffffffffc0000000007fffffff8000ffe00000003fff8000000003fff800000ffffe00001fffe00000003ff80000000fffe0000000000ff81e07f8000000000700070000000000001ff003fc07c0fc00fc03f00001f8fc1e1f8f3dfffffffe0000000000000000000
  | 0, 1 => 0xffffe0000001ffc00000007fff07ffffffff803f0fc03fffffffffff003f000000000000ff801fe03ff801f801e003c07007ff00ff81fe38ce38c0e381e071b8e6671b2c81f801f8781ffffc0ff83c3f1e7bfffff0000007ff00000001fffc000000001fffffffffffffffffff
  | 0, 2 => 0xe000e00000000000038e007180c800000000000000001f8003f007800000000000000000000000000007e007e000000000000000fc78000000000fffe0007e3ffff800007e007e000000000001c70038c06400000003fff800000ffffe00000000000001ff03c0ff0000000000
  | 0, 3 => 0xffffffff0000000003fffffffff8000000007e00003f000000000000fc00fc038e0781c6e0181c0c31c001c0000000000000000000000fc00fc000ffe1fc7ffff807fc0f81f801f807e00003f1f83c3f1e7bfffffffffffffffff0000000000000000000000000000000000000
  | 0, 4 => 0x3f003f00fc00007e380607030c00000000071c0f038c0000000003fffc0fc00007ff00000001fffc0000000001f80000fc7e000fc01efc0ffc0ff03ffff81c0f8781c3081ff81fff800f01c00003fc01f800fc00fc03800001c0e0181c0c303ffe3ffffffffffff803ff00fe0
  | 0, 5 => 0x3f003f00fc00007e00000000007fffffff8000000000000000000380038000000000000ff801fe03e000000000003ff80000000fffe0ffff00000001ffc00000007fff000007fffffff001fffffffc0007fffc3ffc03f00001f8ff9e1fef3e000000000000000007e000fc01e
  | 0, 6 => 0xfc00fc0000000000000000000007fffffff8000000001ff003fc07ff003f0000000000000000000001c001c0000000000007fc00ff01fffffffff0fc00007e3f0787e3cf01f801f80000000000000000000000000003fff800fffffffe0003e07e000000000000007e000fc79e
  | 0, 7 => 0x3f003f00fc00007e3f0787e3cf000000007800f01c0000000000000fc00fc3ff0780ff8fc1e1f8f3dffe1ffe1ff83c07fc01ff003f81fffffffff001e038000000000007e007e000000000001c70038c067ffff8ff00007ff00000001fffc1c001c0000000000000000000000
  | 0, 8 => 0x3f003f0f03ffff81c0f8781c30800000007800f01c01f8003f0078000000003f00001f80000000000001e001e007c3f803fe00ffc07effffffff0ff81e07f80000000007e007e000000000001ffc03fe07c0ffc0ffc3ff87f1ff001fe00fc000000001ff83c07fc0000000000
  | 0, 9 => 0xfc00fc000ffe1fc7fc007f803f0000000007fff000001ffffc000000fc00fc3ffffffffffc1e1f8f3dc001c0000000000007fc00ff01ffc0ffc0f0fc00007e00f8781c30f00070007fffffffffff003fc07c00000000000000000000000000007e007e01ff03c0ff7e0f0fc79e
  | 0, 10 => 0xe3fce3fc0ff81e07fbfe7e7fbeff1fe71fe07fc0f03fdff3f3fdf7fffffffffc00780e00ffe01ff03ffff9fff81ff03c0ff7fcfcff7df03ff03fffffffffffc01ff807f07fff80000000ffe00000003fff83fffffffc0000000000000000000000000000000000007fffffffff
  | 0, 11 => 0xe3ffe3ff0e381e071b8e7ff1bfcfe007e007fffffffffffc03fe07c00000003c00780e000000000001f801f801e003c07000000000000fc00e0000001e00003fe007fc0ffff87ff87fe0f01ff1fffc3ffe7c00000003c71f87e391c6663934dc001c00000000000071c00e3019
  | 0, 12 => 0xe3fce38c0ff81e07fb8e667fbecffffffff87ff0fe3fe07ffc0ff87fffffffc3fe0781fee3999c6cb3fffffffe1f80000fc000000000003f003f00fc00007e3fffffffff800000007fff000001ffffc000038fff8ffc3ff87f1ffff9fffeffffffffffe1c703c0e371ccce3659
  | 0, 13 => 0x3ff03ff0ffe1fc7fc007f803f001f801f80000000001f8003f1e780ffc0ffc3ff87f1ff000000000007e007e1ff8fc3ffcfe3f3fcfbefffffc0000001e00038e0071b2cfe007e000000000001ffc03fe07ff03ff03fc0ffffe07fffffffffffffffffe1c703c0e37fffffffff
  | 0, 14 => 0xfffffc0f0001ffc00000007fff071fff1ff87ff0fe3ffc73ff8dfe78e338e303fe0781fee3999c6cb3fffffffe1ff03c0ff7fcfcff7dfe3fce3fc0e381e071b8e667fbecf1c671c6071c0f038dff333fd97c0ffc0ffc3ff87f1fffc1fff8ffc07e007e01f80000fc000f000780
  | 0, 15 => 0xfc0ffc0ff03ffff81fff87ffc3ffe007e007800f01c0007c000e0040fc00fc03f00001f8fc001f803c000000001f80000fc0000000000e3fce3fc0ff81e07fb8e6671b2cf00070000000000001c70038c0678e338e303fe0781feff999fecbe00000001fffc000fc7ffff00000
  | 1, 0 => 0xff8cff8c0e381e071b8e6671b2cfffffffff803f0fc0200c0c02080003c003c00f87f0070001e000c1fffe07e01f83ff8fc7e0f0ffffee3fce3fc0e381e071b8e6671b2cf1fe71fe7fffffffffff3f3fdf7c00000003c00780e000000000001f81ff81fe07ffff0381f0f03861
  | 1, 1 => 0xffffffff0001fffffc00007ffff800000007fff001fffffffc0007fffffffffc007ffe00ffe01ffffff801f8000003c000000000ff800fc00fc00f001e03803ff807fc0ff1fe71fe0000000001ff003fc07ffe3ffe3c38e0781c6e3999c6cb207fe07fe1ffc3f8ff800ff007e0
  | 1, 2 => 0x3fffffe003fffffff8000fffc7ffc7871c0f038dc7f3f8f9e78fff8ffc38e0781c6e3999c6cb3c719c7181ff03c0ff7fcfcff7df0000fffffffe003fffffff8000f8e018e01f803f0fc0200c0c0208071cc71cfc71f87e391c6663934dffffffffe38fc3f1cffffffffff
  | 1, 3 => 0xffffffff0ffe1fc7ffffffffffffffffe007800fffc01ffc03ffffc000000000000000000000000001ffe1ffe01c00000e071cc0e3619ff8cff8c0e381e071bfe667fb2fffffffffffe0f01ff1fffc3ffe7f8ff000003fe0781fe00001fef8000000001e07ffff0381f0f03861
  | 1, 4 => 0x3f003f00fc00007e000007e3c07e007e007800f01c0000003fe003f03ff03fc00780e00ffe1fff0fff81ff81e00703c00301c0c03041000000000ff81e07fbfe7e7fbef81fe01fe07fc0f03fc003f001f038e338e303ff87f1ffe3999c6cb3c719c7181c703c0e371ccce3659
  | 1, 5 => 0xfc00fc00fffffffffc0000000007fffffff800000000000000000038ff38ff038e0781c6ff9f9fefbe000000000000000007fffffffffffffffff0e381e071bfffffffff800000007ffffffffff8003f007800000003ff0780ff80000000001f81ff81fe003c07007ff00ff81f
  | 1, 6 => 0xfc0ffc0ffffffffffc0f8781c3080000000781ffffc0e000000000000000000000000000000000000038e638e7e00fc3f008e3331c9a6fffffffffffffffffc0fff81ff08e000e007800f01c0000c000200380038000000000000e3801c603238063807e38fc3f1c8e3331c9a6
  | 1, 7 => 0xe38ce3ff0ffe1e07ff8e7ff1b2cffffffff8000fffc0e00003ffffc0fc00fc03ff87f1ff001e000f01fffe0001fffffffff80000fffe0ffffffffffffffffff8e6671b2cffff81ff8000ffe00000003fff800000000038e0781c60000000000000000001ffc3f8ff8000000000
  | 1, 8 => 0xffffffff0fc1ffc7e3f0787ffff01ff81ff8000000000003fc01f83fffc000038e0781c600001c6c80000000000003ff8000000000000e3fce3fc0ff81e07f80000000007fff80000000ffe00000003fff838ff38e3038e0781c6ff999fefbfffffc7f81ff3ff8ff7fcfcfffff
  | 1, 9 => 0xe38ce38c0e381e071b8e6671b2cfffe7ffe7ffcff1ffdffff3fff7c00000003c71f87e390000000001fffffffe0003ff80000000fffe0fc00fc000e381e071b8e007180c81ff81ff87ff0fe3ffffffffffff8e338e303fe0781fee3999c6cb200e600e7e38fc3f1c8e3331c9a6
  | 1, 10 => 0xffffffff000000000000000000001f8000007e00003f1f8003f1e7bfffffffffffffffff00001fffc1fffffffe1ffc3f8fff1cffe37f9e000e0000ff81e07fbfe007f80f81ff81ff87e00003f1f83fff1ffb8ff38ff03fe0781fee39f9c6fb3c7f9c00000003c0007fc00ff7df
  | 1, 11 => 0xe3fce3fc000000000000000000071fe71fe071c0f038dff333fd97c0000000038e0781c60000000001f801f801e003c070071c00e3019fc00fc00ffc1e03fe3ff807fc0f800000007800fffc000000000003fe33fe3038e0781c6fff99ffcbffffffffe0000000007fffffffff
  | 1, 12 => 0xffffffff0fc00007e3fffffffff81f801f80000000001f83c3f1e7bfffffffc38e0781c6e3999c6cb2000000001c703c0e300000000000000fc0ffffe003fffffff8000fffffffff87fc0f03fdfffffffffc00000003c00780e001c6003900dfffffffe1c703c0e37fcccff65f
  | 1, 13 => 0xfffffffffe39fe3f1bffe67ff2ffffffffff81ffffc0e07ffc0ff87f003f003c00780e00fffffffffe38e638e7e38fc3f1c80333009a0e000e000f001e03803fe007f80f800000007803f0fc0200000000000ffc0ffffffffffff001fe00fc0000000001ffc3f8ff8000000000
  | 1, 14 => 0xfc00fc000000000003ff807fc0ffffff0000000ffe001ff003ffffffffffffc3ff87f1ffffffffffffc719c7181c703c0e37ffffffffffc0ffc0ff03ffff81c0000000000000000007ff0fe3fe003fc01f83f00ff00fc01f87e01ffe07ff07e07fe07fe1f80000fc7e0f0fc79e
  | 1, 15 => 0xf007e1f8040181804107e07fe07f81ffffc0e07c3c0e1840fc00fc3fffffffff0000000001c719c7181ffc3f8fff1cffe37f9e38fe38f0e3e1fc71f8e67f1b3cfe0000007800f01c01f8003fe07bf03ff03c00000000003e1e070c3ffffffffe003c07007fffffffff
  | 2, 0 => 0xfc0ffc0f00000000000000000007ffffffff81ffffc0ffffffffffc0fc00ffc3ff8001fffc1fff8f3df801f801e003c07007e000fc01efc0ffffffffffffffc0fff81c30fffffffff803f0fc03fffffffffff03ff003c007ffe0003e00070c207fe07fffffffffff8e3ff1cfe6
  | 2, 1 => 0xfffffff0ffc1ffffe3fff87ffff81f8000007e00003f000003f1e03fffff03fc0ffffe0703e1ffffc3c719fffe1c703c0e37ffffe365fffffffff0ffe1fc7fc007f803f001ff81ff80000000000000000003f003f003c0ffffe0703e0007003ffffffffe07ffff0381f0f03861
  | 2, 2 => 0xffffffff0e39ffc71b8e667fffcffffffff8000000001f8003f007800000003fffffffff0000000000000007fe1ffc000ff800ff00000ffff03ff0fffffc7fc007fffff07fff800007e0ffe3f000003fff83ffc3ffc3c00780e00ffe01ff03e000000001f80000fc7e0f0fc79e
  | 2, 3 => 0xfc0ff03e00381c0f8780000ffffffffffffffffffffc03fe07ffffc00000007ff000fc001ffffdfffe07e1ffffffffffe0f0ffffefffffc00ffffffffffff807fffffe0000000000f00001f8003fe07bf003f000000000000fc001f803c00000001e003c07007ff00ff81f
  | 2, 4 => 0xffff0000f001fff80000007fff07e0000007800f01c0000003fe003ffc3ffc03f00001f8fc1e1f8f3c07e007e00000000007e000fc01e0000ffff0000000003ffff8000fffffffff8000ffe001fffffffffc000000003f07ff1f8000000000000000001e003fff000000000000
  | 2, 5 => 0x7ffffffffffffffffff83c3f1e7bffc3ffc3ffffffffffffe1fff3e000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924a924afffffffffd240025285ffffffffe6dbfff36b6dffffffd124952497fffa22000ffffe4b5c1fffe00008927ff84812555fffe0924a924abffd7f7ffd240025285f24872481924320c95ff003fc07c9fc09fc0bf01095f8fc1e1f8f3dffffffff124a22492c92aa90014
  | 0, 1 => 0xffffe4904493ffc242daaaffffa36dab6daa0014040016dffed6bd3f243f242c92590e4affc01fe03ff921f921e493c87257ff00ff81fe38ce38c1e383e0f1b8e6671b2cdadd5add681fded40f6a3c2d8a57fffff243124fff890b6eabfffe800000000edb5ddb6d36d556ffeb
  | 0, 2 => 0xe490e490324864192bee007d80fda485a485924b21c95fa003f807d2d952d9736db2b1b0b6ffedbfc04fe04fe01b00848d85a0f0fc7944b654b65fffecad7e3ffffb6ff57e487e485924b21c95f7803ec07f6dbf6dbffffe66925ffffe4b5c1049104907ff0fcbff248004a50b
  | 0, 3 => 0x6db56db50000000002dbffdad7a0120012017e0212bf0900012142adfeadfea7cf4fcbe7f11c1e4c3bc921c9206490c83256d800da01f6eda6eda0db61bc6d6db805ae8a5bfd5bfd57f2a9bbfbf83c3f1e7bfffffffffffffffffdb555b4a3f24952495124a224928000000000
  | 0, 4 => 0x27f027f02fc04257e3e0707c38f492549254f9e9f97ce8200109027fffc9fc1364fff1b0b4bebfffe84da04da05f8084afc7e000fc51ed80fd80fd03fbda81c0f8781c30c892c892f924f21c94923fd28bac9fc09fc03c00081e0f01c1e0c3836de36df9b6f37cda803ff00fe0
  | 0, 5 => 0x27f027f02fc04257e360506c28f7fffffffe6dbedf36b6dffff7fd39b639b60eda1d076eff801fe03e000000008925dd848125556ffe0ffff924acdb7ffe6d492aaffff000007fffddb6001edfb6aa80007fffc3ffc2ff2599ffaffde1fef3e492049204480802247e000fc01e
  | 0, 6 => 0xfc90fc90b24964392b6d006d00fffffffffddb6ba9edfffaabfc07ff243f2420004008009240120029e921e9216492c87257fc00ff01fffffffffafe55377f7f97d7e3cf13f813f80480000241202824005000000000c9200064a49000000164fe049204d8084a6c7e050fc79e
  | 0, 7 => 0xb7f0b7f0bfc9667febf4787f3cfc92549257db6fa9ede920012802edfc2dfc3ff2799ffafd1e1fcf3fb6c1b6c1bb134cdd901ff003f81fffffffffb6df53dbf6d556d00ffe487e484904921485e7803cc077ffff9ff136cfff1b4b6bfbfffe9c921c9200000000004900090014
  | 0, 8 => 0x27f027f0591aac8c8a46d2c9c3ada485a487924f21c95fa003f807e492a492abf954ddfd4800090a14493e493e44ecb3226fe00ffc07effffffffbffd7f7fff6d556d28ff64876481924320c95ffc03fe07c0dbc0dbc36d86f1b5001fe00fc124952495ffdbeefffa48004a50b
  | 0, 9 => 0xfc90fc9084930ae242492ac83fa6492e492ffff764c95ffffdbebaedfeadfebffffffffffd1e1fcf3fedb5edb576daea7b7ffc00ff01f4a454a452fc04257e12b87a4eb57b6d7b6d7fffffffffff003fd47e00020000c9219064a49000940176ff56ff57ffafeffffe8f0fe79f
  | 0, 10 => 0xe7fce7fc3ff87e5ffbfe7e7fbeffbff7bff5ffebfbfffff3f3fdf7fffffffffedb7d4f6ffff55ff03ffff9fff97ff2fcfff7fefcff7df036f036f4db69bc6d400ff807f07fffc0003b6dffedb4db557fffaffffffffeedb5d4f6fdb555b403f24952495124a224929255525ae0
  | 0, 11 => 0xe3ade3ad1e383e0f1b8e7ff1b7cff6d7f6d7fffffffffffc03ff47e40024003c92790e4a4900094017f921f921e493c87256da00da01ffc90e4907249e4192bfe807fc0ffff87ff87fe4f33ff5fffc3ffe7c00000001830b034180c22219345c921c92024104812179c00f301d
  | 0, 12 => 0xe7fce3cc3ff87e5ffbbe6e7fbeda5b7a5b786db0de36a05ffc07f83fffffffefff5fdffffbdddf6ebfffffffff5fcaa6efeed2aad851e27f027f02fc04257e3f2fafefff2492a492ffff644891ffffdb6bab9fff9ffcfff9ff7ffff9fffefffffffffff3e7a7e5f3f9eeef365d
  | 0, 13 => 0x936f936f8db71be6d4007f803f013f813f817e0212bf1f83c3f1e780dbc0dbc36d86f1b50015400a004fe04fe0df8585afc7e1f1fcfbefffffc9096193f2b0bcf2279b2ef64876480904120485efc03de077603f603f40fef6a0727ebe4f5c3df7bdf7a3c707c1e37bffff7efd
  | 0, 14 => 0xffffd80fc4b7ffe2549bafffff071f7f1f78fdf1fe7efc73ff8dfe78f338f30ffe1f97feeb999d6eb7ffffffff7ffafefffffefeff7dfe7fce7fc1fb87e4fdbde7e7fbeef3ce73ce1f3c3f0f9dff333fd97c9ffc9ffcbfd96f5fdfc1fff8ffc06c006c01b00048d8000f000780
  | 0, 15 => 0xfc9ffc9ff27ffdb93fff87ffc3fec006c006804d2140407c000e0049fc09fc0bf01095f8fc141f8a3c4da04da05f8084afc6c000d851ee7fce7fc3ff87e5ffbee767dbaff04070401924320c95d7003ac06f9f739f70ffe1f97feff999feebfb6dfb6dfffffb7efefffff6dfea
  | 1, 0 => 0xff9cff9c9e393e2f1bcf6679b2effffffffe493c8d24b24eae420d0003c003c00d8660050001e000c1fffe4fe0dfa7ffafc7e5f5ffffee7fce7fc1f383e0f9bce7679b2efbff7bff7fffffffffff3f3fdf7ed242d243c92790e4ad9001b403fb49fb49fb27f7b59381f0f03861
  | 1, 1 => 0x249024900000665b6800006d28fa492a492ffff444c95ffffc96bafffffffffffffffffffffffffffff921f9218003c84005b700ff814fedafedafb6df53dbfff807fc0ff3fe73fe1db43a0eddff2a3fc07fee3fee3e78f4fcbc7e3d9dc6cb2024a024a092415848000ff007e0
  | 1, 2 => 0x36f3b6c001dbd245500005f5c6f5c68f1c1f078dc7f3f8f9e78fbf8fbc7cf0fc3e7e39ddc6cb3c719c7187df0fcbef77cdcef7db00006db5324800192b6d550000f8c018c01e003c0d00200c0c0208030c430c5830b034181c6663934cdb6adb6ac18581a0c5f7ffbdbf6
  | 1, 3 => 0xefffefff1fbe3fcfdfdffffbffefffffe487b6dfffdb5ffd57ffffd2d940001124b2b09024aaadbfc1ffe1ffe13e124c5f179ee0f361dff9cff9cbe797e3f3bff667fb2ffffffffffff6fbbffffffebffe7f9ff20920ffe1f97fe6d8a9fef9600000000a0355910100d0503861
  | 1, 4 => 0x27f027f02fc04257e3f0787e3cf7e487e487924f21c95ffc03fe07ff257f257c92790e4affe1fff0ffb01fb01f207a7a50381e0e030410000000036d86e5b69b62a37be581b601b606d80d2368003f001f038f3b8f387ef8ff3f7e3999c6eb3e79de79d3e7a7e5f3f1ccce3659
  | 1, 5 => 0xfedafedaffffffffff6d006d28fffffffffd5b2a89adbb4aab6007b9ef39ef078e0f83c6f79f9eedba000000000000000001255525ae0ffffffff9f3d3f2f9fdffffbf7edb6d5b6d7ffffffffffa003f947e49024903ff2799ffa4900094a17f93ff93fe4dbea727fff0aff81f
  | 1, 6 => 0xda4fda4ffffffffffd2f87a5eb5c8054805681fded40e020000800640024002482490a42410008401238663867800f034008a333148a4db6fdb6fddbfbfeedc0fff81ff08c000c006000c0100000c0002003c203c202482490a42e3801c603230063007c18f83e0c863130c9a2
  | 1, 7 => 0xe38ce3ef1f3c3e0f9f8e7771b2cda4d5a4d00009a940e00002480540da80da836d86f1b5001e000f01ffff2495fffffffffb6d55fffebffffffffffffffffffef777dbafffff81b7a6dbffe36a497fffff82092209207ce0f83e64100084813049504943f7c7f9fba080042509
  | 1, 8 => 0xffffffffeff7fff7f7fbfffffff009280928000000000003fc00b83fffe492a7cf4fcbe761889e6c93249524959b6fffcda800004a500e7fce7fc3ff87e5ffb6c546d28fffff80003369ffe9b0d9557fffab9ff39e70fbe1f97deff9b9fefbfffffcff8fff7ffbff7fdfdfffff
  | 1, 9 => 0xe38ce38c3e787e1f3bae6675b2dfffe7ffe7ffcff3ffdffff3fff7c00000001830b034180800010205fffedb6a8927ff8485b7ffffff4fedafeda9f3d3f2f9fcf0079a0e81b781b786db0de36a497fc97f83cf3bcf3afff5fdfffeb999d6eb600c600c6c38d83a1c861330c9a2
  | 1, 10 => 0x6db56db5000000000249554800a13f8136817e0212bf1f8143f1e7bfffffffffffffffffffffffffffffffffff3f7e7fdfbf9efff37fde6d8e6d83ff87e5ffbfe007fa8f93fa93fa97e0212bf1f83fff1ffb8fb38fb07ee0f93f6e39f9c6fb3cff9c9206db0fcb6d7fc54ff7df
  | 1, 11 => 0xe7fce7fc092010049248544800a73fe73fe1fbc3f0fddff3b3fd97e4822482278e4f8bc64100084813f921f921e493c87257de00fb01ffed0fed0ffc9e67febff807fe8fc92549257ffffffffe920012942fbe73be7078e0f83c6f7f99efcbbffffffff124a22492db7ffb5af4
  | 1, 12 => 0x6ff56ff52fc04257e3fbfffefff12d812d80000000001683c2d0a53bef7bef478e0f83c6f3ddde6cbb041104107cf0fc3e7248004a40b0000d80fb26c00393d2d0500005f7fef7fe9ffc3f2ffdfffffffffc000000018103004080c20019005ffffffff7efafe7f7ffeeeff65f
  | 1, 13 => 0xffffffffff7dff3fbffff77ff2fec97ec97e81fded40e07ffc0eb87f243f243c92790e4affeabff5fe30c630c7830f03c1880333009a0f490f490f249e4392bfe007f80f880108016003c0d00200000000024dbe4dbffffffffff491fe94fd6049404941b6c378da8000000500
  | 1, 14 => 0x6c906c900000000002db805ac0a7ffff2483b6dffedb5ff557ffffdbffdbffc36d86f1b5b6fff6bfe9c719c7183c707c1e373ddde7ef9d80fd80fd03fbda81c0d05010008000000002490561200015401f83f24ff24fc93f96e4bffe07ff07e4ffe4ffe5fc8a6afefe0fafc79e
  | 1, 15 => 0x40028080000080804102402a402a80d56440407c3c0e186dfeadfebfffffffffd9141b4a3fc719c7183d747d9eb71cdde37f9e38fe38f1e3e3f8f1f8e67f1b3cfe485a487924f21c95fb403fe07d2015201400000000002e1e030c1fb6bfb6be493c87257ffffffaff
  | 2, 0 => 0xd80fd80f80251120140905000007edffedfe81fded40f6fffedebd49fc09ffcbf91095fdfc1f5f8f3df921f921e493c87257fa00fe01fd80fdb6fd93fbdac9c0fd781c30bedbbedbe003c0d0036dffed6bd3603f6003406ef6a0203e0a070c206de06dedbedb7ade861ff0cfe2
  | 2, 1 => 0xfffffff0ffdbffffebfffafffff93f8012017e0212bf0d8143f1e2bffff603f52ffffa9727ebffffc3c719df7a3c707c1e379eeee365dffffffff8db71be6d6497fc83fa01b781b7849208824a002a800003602b602b40fef6a0703e0007003ffffffffb27f7b593c9faf93875
  | 2, 2 => 0xffffffffdfbfffefdfdfffffffeffffffffd5b2a89adbfcaabf007800000001db6bbb6da4900094a16000006de124800092800aa00000ffff036f4db7ffc6d492ffffff07fff812037e9ffebf0d9557fffabffc3ffc3ed2790f6afff41ff03e000000004d8084a6c360506c78a
  | 2, 3 => 0xd80f902c00281c0d0500000ffffffffffffffffffffeabff47ffffc92419b4fff4d8fcaabffffdffff6ff5ffffffffffedf5ffffffffffedaffffffffffffaaffffffe4812483120f20891f9403fe07bf243f242890500c48fe401f803c00000000e491c832536d006f80b
  | 2, 4 => 0xffff9000f6dbfffb69b6aaffff5fe4848007924f21c94db403fe02fffc3ffc2bf0509df8fe5e1f8f3c4fe04fe05680802b47e0a0fc01e00006db5000000000249550000a7fffb6daa249ffe1216dffffffd249280901bf4fff5f84800094a1524952001edb7fff6d248004a50b
  | 2, 5 => 0x7ffffffffffffffffffebebf9e7fffebffebffffffffffffe1fff3e00000000448080224240004800a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 299 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 299 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 299 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 299 then wireAt i else 0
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
  | 6 => 41
  | 7 => 539
  | 8 => 553
  | 9 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa4463c99
  | 6, 0 => 0xfe5baaf8fb1a042ef8c19547ec5a9cf3e4f9b551df9716b0db3cfd82d98d3daec9c592fbc2a72e3db83dcb28b3fff7e1b23cd91ab020c880acd66eeba94638c9a8c19dc8a20b8a909ddef5f498788bc5984c1bd1976770808170c87c7f1a61ac7c1613646a8e4b916a88cc1866c1d8906650784a610a8fb05b96b9324c0b2a8f3a295fa22d46964728ec7d191d7c278f1d69744f1b995e60086c4f2a05d3c34601f493e5
  | 7, 0 => 0x16fa15e0168b241c166030cc163d2d17162174ac160187df15d145f6153e33c314039190137d159a12b98e1e1268610c12373fbc1221086011ec4a0911bc74d311b8257d1184775f11542e0c1105c6a51101aadf10d0e7410fa5fd120f8507840efe9d130e9bbe830e3a65150e150fb00df55ab60d69f8b30c8fadbe0c82e62f0c51f0e90c1a8ae60b9916730a8a9ccb0a35e04f0970b1fc087b508f083b5b85076ca8b5075b23c20703f3cf06ec477606eb86ba06d864de06cc0a2206b831c80693111506702c4b05a4cc090536ccb8049c212e0469870f0453a71602d6b59702b569a202af43b6017362d001701e9d0151c7990104198300a7770100828467
  | 7, 1 => 0x32c06a06328181fc321c086431e4291431cb1f3230c1874830be633530885a07300dcf042fc63f272ea2529b2e51cea52e08965c2d25a52d2cf997152c2975fb2ba205482b87e9732b57f9062ae9074229ea602029118cb728cd01a128a985ec28124cda274327e326c7b764267147bd265d76572650a4c825efbf832557a55d252993fe248f15d723daaaca237cdf7523668a5222fe1ce922bfdaee2210902221e0260021146e2c20e55250208e2214208cfc25207875452014f6c61e40eba91cfaceec1cbc460c1cadccc41c71e4881bf5e1041bc4a2331b37b0251aa030a619fa848c1964fc9e193869ac191b9f8b1874ded0175808f017496375172286eb
  | 7, 2 => 0x5627727b555573fe547a4150539ee862530a146a52d703a6527b426652564fcc50ffbcde50ce9b0e508cb81250163bdf4f82f77d4eb01f0b4e9035b54d66e6e34d3320ad4c83a5fa4c76b6584c63f2f74c574a4d4abd17144a0c7ab649ddea4d495d7fa148471d16480d3d3747be38d7466fb4c2449aec0f44902830446036eb4434ab2043463cbe42bf322f428814b94128b85840d5f5a140b0f8cf4088dc533fe620f33f77e5a03f61959f3f5ad71c3f0ca2f23ea0d5ee3e64f3fa3d306db33d0d0d823c3132a73c0b48e53bcbb1963bb55a9d3b56b80b3a6dfa2b3988666436a54b323652973f3524c51435179ab534ee810e34126f5e33a2557d3347b6d5
  | 7, 3 => 0x705e4555703652456f5a25ff6f4ed3d16eedf2db6edad0276e0f47026e06e7436dd17aba6cec2fac6be78ade6b7f01cc6af397156adc270e6acca3e36981ab5c68c6a11268825ff8683716da6810f87c67cdcc3e67886c83675ce0b8670bb15e668d86cd653df48663e0daa3630f96c5630e568b62d1bbfe61c90b8660f4b70060e19d6760c2b5c860ad96c660690db55fc444005f57bf115f337e7d5ef28c9d5e7eeda35e0501665dd1373a5d557ca95d2738d75ce7a7d85c8581a55c6f06355c34b5515b50d13e5aa9b1995a25d20559913760598fc8a559328e7358e63e3958d5cd7658d23770584cfaac5843081a57b3b76857896fd057211ea656887ab0
  | 7, 4 => 0x8abe55c889aeb17089aaf21e896d434e896c9c9e890b5787875bae1686c239008637cc5d861c2e0f8561294c8494ef12847892e4846045eb842ce8478422344c840254fe83d5cc5e8395fa128338b34d82cc84d082995f3181d3c32f81c1eef5812d36fe8114bdd5809a22398026a2c27f570ff07e1641fe7e09bf007deab6337dd476297d4e079d7d0d2faf7d0b10b77d0061bb7cb96cf87bf5e21c7b6057077aa655f27a38b056799c2c06796f777578eeca5b789757187856e101781936597713c9a176547652763e52c075c153f87570c6d27567283f7550630f754d0ef8750cc31e749cf5a073dba24372e8399171d4fb0670f86d2570d5566e70607915
  | 7, 5 => 0xb35499ecb2f7f76ab2df2d80b2d304d0b23cd91ab0e19e3db014d90aafbbc9e8af9c5338ae322b3fad06c62facc4bd5cac523555ab0af419aafa63baaa1d5a1ca681b707a640357ba620425ea5ae07a4a4dddfcfa4a9a228a425bd94a333f6a8a3120dc9a13bc272a086833d9f365de99ee8402f9dfe9e7c9dede79d9d693aad9d1992669d12b76f9ccda7509cc5a1d89be78a539aba76649a6816749a63a1d999d4481999d39a8b996a544a9958e45c993a630597bb0c7996416d52940676a093dbdd1893474273923e8a8f9126458f9117501e9114064c90c8e0b990c31ddf9085ce4d907ffca9905fae468e1bccad8da333cb8d9f7cfb8cc4c84d8b9e1cbb
  | 7, 6 => 0xd28a48fcd1a91410d17678aed0916c12cf007eb0ce860bb7ce229952cd97494dcd88a925cd3d5fe9cc493475cb214f4fca8cb4aaca6dabcfca4314b5c9f06b21c8bc96b5c7d6f5bac71ad989c6b48785c62dc337c5baed76c504c9c3c49e94e4c463f80ac454b06bc439c78cc26c7280c1ef4465c1ee7b23c1e6d52bc1dcdf04c18604b2c1275bc5c041c7fec03691f8c0160020bf9f569dbe5ac951bdfaf231bdd6c696bda6d551bd482c64bc62989dbb8b5491bacbd0f8ba9baf43ba282891ba0c3f24b9a197a3b9012b50b8c6f41fb89c9b0fb8982ed3b8160f6db7ae08a2b7abe818b777c4cfb6316716b55bb435b530286ab506019ab398956eb3791294
  | 7, 7 => 0xf2a610a9f28da394f1d30ec8f1cc1a80f16413b5f0f93e04f0efa983ef35183bee5db8d9ee5c41c7edb65947ecf3e473ec953893eb7388ebeaa04645ea6b9f87e892bc86e73c13c8e6750898e519b546e4b06ecde4ae3a4ae485ba91e42b15fce31ab5a9e24d3f82e2269ec9e20e9720e0cf0ae9e0cbc117e01c9ac7dda7b50cdd41dc4adc9b5adedc6b6999dc185a64dbef145fdb8b9fa6db8828b0db85e04bdb3e4505db33a2eadb126aabdaf1cd85dae8fa02dad63e3adac79d07da889faed9f94efcd962ace9d7547389d74b9fccd72c570dd6ecf6dfd6cf9d79d6076318d5ec212ad4f3ebffd4d75b0cd40b140fd364ee95d3014440d2f06e18d2dea27d
  | 7, 8 => 0xfff25297ff939f31ff6babe3ff52c743feda9194fed01455feb05e48fe9888c1fd3cf676fcef2995fc792c06fb48ea22fb3c0fc5fb1b8d44fadceeacfa82cad5fa73d564f87395f0f860be5ef85763bff7eea49cf783d16bf75ce064f6d24ef4f6103414f48dc47df3077764
  | 8, 0 => 0x224ab559216a7a5e20e98c7920d53b2f20413c611fdf7d941f6c42e51f598dcd1f233dd11ebe6d631d6cc1251c4f9d401b7a5e6c1a69146e1a512f1a17d0b1b817beeb92168f19c1165c07191634e8be15c9f8f413f1825713b6b7da1398ef5013741cbf13172ba712afea60127e084312034bf411aa665d1134d98b1133706110fb98ac0fd78a7a0f3ad1d20e1b74d10dd52f760dcb36fc0d82bce40ce9471e0c96cc030c773f860adca4e30ab35a530a7c280e0a6e173a0a39349c0a332f510a1fa6d6074f616d072b4421068a0226057b545f053879fc04e2615e04c063540437229602aad2c5029f3d0302364b0c0177affb012c9525011ae94c00ddf2a3
  | 8, 1 => 0x3ff68f7c3f3c68383ef803273e70b6583d421e443ceb48163c82caf53c5548163c1a0eb13bef7fd43acd677c3ac240543a93fdb639b58883394fb8b4392da8b638e1339037839df3375cae6736b8da2f3674907335a63ddb353ad8eb351f28e73517af453415ef49340a2dc33380ffa7333debc03314ca05326090e231cd2cc2316461b0315793512ee480802e8161812e5e87332de250752d964cd22d85324f2d616a342cf9bc572c54b4db2b61d0852ac29ecb2a7f57d22a709c152a4383fa29bd37e2298a64c92977ee9b292cd5a028e43b1e28c93b4a277001772629e4ba25c7729b254a64ef24ebbc0224582c842406283b23771c992337f35b22fecb41
  | 8, 2 => 0x616e6cfb6145551e60de9ed75ffebdc45f0070025e7a70745e46c38d5e10b92b5d9313835ccd19515c2d31435c0969285b642e405b5f44915ad63cb15abc8ed05a659f515a3189ca5a04d7e259e10fc758afec95583fe4dd582b812f5709eed657071c3856f6dacc56cab36256bc14ea5648323b5534d3d154faa4b6547a381d52d9dbb35288adbf5259d3f6520cb6184f23b3f54ceeee9e4c3413564c197ce34beff0934b8bd0864a1c8d4e4982a83a48c49ed04881287348729a87485d335648262bfc47f169e8479b573f4729fcca467d24f3465f8381460f732744a1f9124424224d440ef93743ef3faf43007ac441bedf3841579f7d41063c87404bf199
  | 8, 3 => 0x7be224367b6994847b34b1e67b0410d47a915ed17a4f05177a4a86af7a32246e79eac4a4775fe21d7703944876f5200b7610422375a338447546e97a744b2fc67433b9e77432ac4a73f2d57473d6544573c806ee739aba4d72973ea3724be98d723112c2722f1a60712eded3706ee5426ff842d26fdeeb236f18262b6ecdba586e9f6f316def1a866d9071996ce1db266caaddd26ca5b7746c7230226c2af9786b6945db6aad1ab56a43e066689a8b93687be4eb686b79bd6789331867372ecf6734e6cc670c27f9668492776673a3f366337e2b65cf86ba65a9e55465a3f96a658d4dec6589e6d0648b31c763e0daa3632cf898623d59bb61ea5a3f61c4ca09
  | 8, 4 => 0x980b978697c1956c973ed5bb971b78fa971b0b0c96bfd52d96207c3895cf9faa95b9b45395244d0693ef512a92e93b1e925f47ca92251e76916cbbed9117501e90ca03d590bff9e990bdf752904481bd8fd5b8278f76f72b8f532f108ebcd71a8dbb17a38d8d8c8c8cf9d90f8cb3aece8bd5dd3d8b313f378af104c38a80765f8a59084f8a31c07589b41fc089aaf21e88d9bf08887fc317879fc4ff879cb8be878f7c00873abcfc869920c3863e8dca85a5fba6848e7339847d64f584515c6283f51b858379858d8338b34d8335bccb81a0fddb81825f1680a4cea98059a2527fd0a08c7f3218677e66cd0b7ddf8e827dc5044a7cd1c3137c5139427be69e97
  | 8, 5 => 0xb6074455b5f3d32ab55cf615b4e46663b4005fd8b3a73663b2eae545b29d1a79b1b9b89cafe6373aafdbe466af18598aae9a4c6fadb40031ada8e087ad512624ac905a35ac4113c9ac0707d9ac03c689aba72f48ab8343f3ab5143c1aaab0016aa8f5ebaa9dcb0daa9b5990ba87d0737a854886da8249728a81a4110a7b6a8d1a7b45779a7a52599a7325707a6c36e48a69ea38aa641cd3da6132c8fa5e1048ba54897d8a44f8f04a3a5a005a381d7eaa2dc573ea12276089fe86e8d9fdffdca9f796eda9f7083209e9534d49e7fde839dfe9e7c9d99e6009d5b548d9d4346a79c0081ff9b2729919a6fb1559958e45c99563c299953801d98a02c33983b62c4
  | 8, 6 => 0xcf7e006acf2bfc21cf1e1ca8cd75390ecd6a2309cd087d4bccf611f9cb9ed109cb56f0a8cb4cccc0cb0bf4d2caea6e3dcaada87dca6bc390ca247a61c9eba3e0c9dc7472c9a9074bc96f945ec963e4c0c93813c2c8056c20c6961c3bc669b9e1c5d12534c5bc8b76c5abd254c550af1cc4c3a943c397ce49c31a71ffc2054b3fc1d0a481c1c961a3c1c7c6d9c1162fb5c01f313fbffa6377bf932072bf5373f7be46a967be447e4cbe351768bcfc50b1bceb6dddbc99bf6dbc61b383bc493651bbe65413baf6b536bac7e909ba7e2584ba5dd02cba193071ba0fad65b91526ddb8df237ab8d96746b883a0bab7f3667ab7687b7fb764c07bb6e81122b6b87180
  | 8, 7 => 0xed4cb68cec49cb77eb94363ce9c11186e9b0e5b2e98d012ee955a311e92179cde90c618ae7b46f4be6c9add1e646e807e642a797e605e7c2e5b9d19ce5b3348ae5443967e5439b84e4f1973be4ee52bee48b24f7e3e7eb29e39c45fae2b31bb3e231d891e1e9a166e1daa23be174a1bfe08c5b21e079795be052c65fe02ff8c6e0197569dfdc66f4df632782deea97d0dd4e61d9dd2676c2dcae7700db22e5a3da3e4308da3bba91da1a38e2d9d02d79d962ace9d8a058a1d85ec19bd7575791d7202886d714b7dfd4a1fb70d4950c5cd4029aa7d3803890d303e22ad2ef3c3dd258d557d220727dd1866965d170931fd134612bd1300d07d12c9509cfe6e6c3
  | 8, 8 => 0xff4ee851ff175aa7fea82cddfe27bbcafdaf2c18fdae81a5fcd07d12fba678c4fb8c9ad2fb7f6cb6fb615ed6fa15893bf9cf5244f7e6f7f4f7705476f6ba45b7f6b1a46cf6775773f61bebd9f5fca222f5d284e5f589f083f50052a3f4a87c20f498f3c6f4985f28f2d80fa1f2d294c6f2d2750bf1551f9cf110d2ecf0f93e04f0e506c5f0cb414af0ca0198f0c94cbff0af7675f09d6ea6f09436cef062e301ef56e089
  | 9, 0 => 0xf4ea3e47dec9a6b6ddcd7784dac79d07d292fa8ecbc2a3a1c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc3dd5d1c13d421e44343d60ba31caa44b2eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e0a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x810d526041400
  | 6, 0 => 0x260412020009c65441300000980384130000000100162010009801841300000d5260413000011c654413000000026041202001c4624d53000000010095201000d526041300001c4324d53000000000000001000d526041300000001001220100098058413000009c6544130000000260412020000046040201000980384130000000000000010011c65441300000d5260413000011c624d53000009c104123000001e26041300000d91010030100000101012010000010016201000980184130000000028402010000000840201
  | 6, 1 => 0xd526041300000004601520100041610d5300000002604120200000100412010009c104123000001e2604130000000260412020009805841300
  | 7, 0 => 0x2806201000000290420100000000000010000006815200000000180a20000000068d520000000038412000000041002201000006111520100000000161020000000000003000000000000300000028d5200000000000000100000100552010000000000001000004241220100000000061020000036500201000001651420100000018412000000000000001000000640a200000000000a1020000000016102000004140a2010000035415200000000000000300000104d5200000006050420000000260412000000046041200
  | 7, 1 => 0x3541220000000624d5200000000181220100000064122000000025402201000000190120100000054d520000000611152010000061081201000004511520100000260412000000000000001000002108520000000000000010000046015201000000001510200000260412000000015454201000002604120000000160152010000005812201000000000000300000028412000000000000002000004640620100000601152010000000000003000000380a2000000000015102000000000000300000000401010000000000003
  | 7, 2 => 0x6011520100000654022010000002816200000000008410200000000000000000000000003000000001610200000100022010000041016201000006544120000000000000010000060484200000000291520100000068d5200000000001610200000058412000000003815200000000000a10200000009152010000000000003000004250820000000165142010000000000001000000188520100000264542010000000000003000002541620100000018152000000041416201000006011520100000000000030000000041102
  | 7, 3 => 0x58152000000003812200000000180220100000000000010000060085201000000001610200000058122010000026454201000000580620100000254162010000001812200000000000000100000000411020000026041200000000280220100000260412000000000015102000003651420100000354122000000000000000000000000000100000621052000000036500201000004110520000000154542010000000012102000000011410100000620162010000000000003000001040620100000028402010000042495201
  | 7, 4 => 0x65142010000026041200000000081620100000000151020000000012102000000004110200000008162010000061016201000006201620100000624d520000000451152010000036500201000002141220100000265142010000000000003000000645420000000000000010000000000003000002641420100000260152000000010016201000006010520100000049012010000001812201000004511520100000454162010000025406201000000000000100000000121010000010412200000000000a1020000000000001
  | 7, 5 => 0x6101000000001510200000058122010000026041202000002651420000000354412000000000040101000000010010100000164122010000026041200000000000000300000018122010000006895201000003651420100000101002010000035406200000004511520100000621152000000000000001000000000000200000610c92000000010412201000000004010100000364122000000060105201000000581220000000000021010000000000002000000000a102000003641520000000028162010000002802201
  | 7, 6 => 0x260412000000000000003000006008520100000260412000000000000001000002549420000000264142010000000855201000006010520100000028162010000021495201000000284120000000000000010000001841200000001545420100000611152000000000000003000004640220100000000061020000000816201000002541220100000000411020000025501201000000000000300000260412000000006841200000002540620100000000000030000000000003000004140620100000464d52000000000812201
  | 7, 7 => 0x1000000000000300000610d520000000165142010000042508200000002540620100000000151020000065500201000000000000300000260412000000000000001000000000000000000054142010000000012102000000000000300000104952010000026041202000000000000300000000000030000000012101000003649420000000028022010000006514201000003541620000000000000010000036514201000000000000100000068952010000062016201000000285520100000265142010000041006201
  | 7, 8 => 0x460d52000000000816201000000000000300000260412020000000000000000002541220100000414122010000000084102000000000000300000164022010000062016201000000000000300000260412000000005855201000002651420100000000401010000000084102000000008410200000000161010000026414201000001004120100000454062010000006006201000002540220100000601052010000000000001000000000000300000000151010000002815200000000000000300000260412000000000000003
  | 7, 9 => 0x610100000000000010000000000001000000090920100000000000010000061495201000000281220000000324d5200000000689520100000000000030000041012201000006110120100000451152000000000000001000004010120100000000000010000010015201000006008520100000000121020000000006101000003540620000000260412020000000806201000001041220000000028162010000000000001000000000000200000260412020000000000003000000280220100000100412010000006514201
  | 7, 10 => 0x28062010000006494200000000000000300000068952010000026041200000004149520100000260412000000060085201000003540620000000454122010000001816201000006201620100000008062010000002816201000000541220000000000000010000000816201000002541220100000000000010000000000001000000001210100000000000010000026041200000000000000100000000000010000000000003000000000000100000054142010000000000003000000005410100000264022010000026041202
  | 7, 11 => 0x605042000000026041200000000181620100000460412000000000040101000006301620000000101042010000026041202000003651420000000018d52000000036454200000000640a200000006110920000000611012010000041504201000000000610200000068412000000000812201000003540a2000000000000003000000000000300000054142010000041095201000004604120000000424162010000010041201000003544120000000100122010000000000001000000000000200000000061020000000000001
  | 7, 12 => 0x28122010000002901201000000280620100000000000010000016002201000000000000100000000000030000010095201000000581220100000008122010000000901201000000080620100000611152010000003841200000002604120000000614d52000000000000003000000000000300000415042010000000000003000000001210100000255152010000061101201000004010120100000154062010000002806201000000000000300000038062000000016514200000003541520000000008162010000035416200
  | 7, 13 => 0x300000610c9200000000284120100000058412000000003816200000000000000000000415042010000010402201000000000a1020000000816201000000001210100000018162000000035412200000000000000100000260412000000016402201000000000000300000058d52000000000000003000004649520100000000000010000000016101000002540220100000000021010000010041201000004600220100000000000010000041504201000000000a102000000000000300000008852010000006514200
  | 7, 14 => 0x2802201000002541620100000254022010000015412201000001545420000000058852010000061115201000003540a200000006110120100000028162010000000000001000001004120100000000061020000040101201000000000000100000000000030000000000003000000000210100000008162010000005812201000000000000100000059012010000002806201000000181620100000354412000000046015200000000000000100000068d52000000065441200000000000000100000008062010000060484200
  | 7, 15 => 0x3000003540a200000000000000300000611012010000040101201000000001610100000000000010000062115200000000000000100000154542010000000006102000003544120000000018162010000060115201000003541620000000354152000000000000002000001041620100000068402010000000000003000004150420100000028122010000000012102000000000610100000064122000000000000001000000190920100000165142010000000812201000001640220100000000000030000000016102
  | 7, 16 => 0x3541220000000254022010000000000001000000000000300000000000030000041402201000006111520100000000061010000000041102000000000000100000000000030000000000001000000281220100000000411020000025455201000006401620100000058122010000026041200000000000000300000000121020000000000001000000000000100000008122010000026454201000002541620100000000161020000000816201
  | 8, 0 => 0x20000000101101000000000000100000000d5100000000000000100000000021010000000006101000000000610100000001091010000000016101000000011510100000000121010000000000000000000001610100000000021010000000100101000000001210200000000021010000000016101000000000a101000000000000300000000000010000000015100000000000610100000000411020000000002101000000010110100000000000000000000095101000000010410100000000121020000000006101
  | 8, 1 => 0x2101000000011510100000000000030000000000003000000008510100000000000020000000012101000000000a1010000000000002000000004110000000000000020000000016101000000000210100000000121000000000000002000000000a1010000000094100000000000e100000000000000000000000d51000000000000003000000000210100000000841000000000115101000000001610000000000061010000000006100000000009510100000000c5100000000000a10100000000000030000000000002
  | 8, 2 => 0xe100000000000000200000001051010000000006100000000000a101000000000000300000000161010000000006100000000000210100000000d51000000000016100000000001610000000000000030000000002101000000001210100000000151010000000040101000000000000100000000951010000000012101000000000000200000000000000000000016101000000000a101000000010110100000000121010000000000001000000000a1000000000006101000000000610100000000061000000000095101
  | 8, 3 => 0x2000000000000000000000000010000000016100000000000a1010000000105101000000000000200000001011010000000000002000000001610100000000c9100000000008110100000000061010000000000001000000001210000000000d5100000000004010100000000121010000000000001000000010010100000000000010000000095101000000000000100000000161010000000012101000000008510000000000161010000000016100000000001510000000000d5100000000000e1000000000000001
  | 8, 4 => 0x2000000000a1000000000000002000000010510100000000851010000000041100000000009510100000000411010000000055101000000000610100000000d510000000000061010000000012100000000000e100000000001210100000000000030000000016100000000009510100000000000030000000016100000000005410000000000141010000000055101000000000610000000000161010000000095101000000000210100000000000020000000000000000000000000000000000000010000000006100
  | 8, 5 => 0x15100000000009510100000001051000000000000003000000001210100000000000000000000016100000000000e1000000000000001000000000000200000000841000000000040101000000000610100000000c91000000000000003000000000a100000000000000200000000061000000000104100000000010010100000001151000000000012101000000009510000000001141010000000002101000000000000200000000000000000000000003000000009510100000000000030000000006102000000000a101
  | 8, 6 => 0x161020000000012101000000000000100000000000020000000006101000000001510000000000000000000000015101000000000a1000000000085100000000000000300000001051010000000000001000000000a10000000000d510000000000951010000000041100000000000a10100000000061010000000000001000000004110000000000411000000000000002000000000e10000000000021010000000000002000000010810000000000000010000000002101000000000610000000000000030000000006100
  | 8, 7 => 0x1610000000000161000000000006100000000000610100000000000030000000015100000000000610000000001141010000000109101000000000000200000001051010000000012100000000000e1000000000095101000000000000300000000000020000000006101000000000000300000001091010000000016100000000000a10000000001051000000000040101000000008510100000000061000000000000001000000000000000000001001010000000012101000000000000100000000551010000000012101
  | 8, 8 => 0x200000000000030000000040101000000000000100000000851010000000016102000000010d10000000000000010000000115101000000000a1000000000055100000000000a1000000000055101000000010410100000000000010000000000001000000000610200000000d510000000000061010000000000003000000004110000000000061020000000041100000000008110100000000121010000000016101000000000610200000000000010000000095101000000001610100000000141010000000000003
  | 8, 9 => 0x1610200000000411000000000000003000000010d100000000010910100000000000020000000015100000000000000100000000d510000000000151000000000016100000000000000100000000841000000000000002000000000a10100000000121010000000108100000000011410100000000021010000000016101000000001210000000000551000000000015101000000009510100000000000020000000002101000000000610200000000951010000000016100000000000000200000000121010000000000000
  | 8, 10 => 0x10410000000000121010000000016101000000005410100000000161020000000054101000000001210000000000151010000000000002000000000000300000000c5100000000008110100000000c9100000000000e10000000000411010000000109100000000001410100000000121010000000095101000000000000300000000000020000000016102000000000a100000000000610000000001041010000000016102000000000000200000000000020000000000003000000000000300000000121010000000108100
  | 8, 11 => 0x1410100000000061010000000041100000000004110000000000161010000000012100000000000a10000000000841020000000000003000000000a1010000000095101000000000000100000000d5100000000000a10200000001091010000000041100000000000610100000000151000000000002101000000000a101000000001210000000000000020000000104100000000001210000000000000000000000084100000000009510100000000000030000000016101000000000210100000000411020000000104101
  | 8, 12 => 0x1510000000000161010000000012100000000000000300000000c9100000000000a10000000000000020000000000003000000000610100000001041010000000095101000000000000300000000951000000000015102000000000e10000000000000030000000006101000000000a1000000000000002000000000a100000000000210100000000551010000000081101000000000e10000000000d51000000000000002000000000000100000000951000000000000003000000009510100000000161000000000000002
  | 8, 13 => 0xe100000000000a101000000010110100000000161010000000041100000000000210100000000000010000000006100000000000000000000000021010000000114101000000000a100000000001610100000000d5100000000000000000000000541010000000015100000000000000300000000d51000000000015100000000000000300000001141000000000000001000000009510100000000000030000000000003000000001610100000000411000000000115100000000001210200000000411010000000016100
  | 8, 14 => 0x4110200000000000020000000012100000000001210000000000000030000000055100000000000a10200000000000020000000006101000000000a102000000000000300000000151000000000002101000000000000200000000000030000000012100000000000a10200000000411020000000041102000000000000300000000161010000000006100000000000a1000000000000003000000004010100000000121020000000041102000000000000000000001141000000000000003000000000000000000000d5100
  | 8, 15 => 0x541000000000012101000000001510200000000061010000000000000000000000000200000000851010000000015102000000000a10100000001151010000000012100000000000610100000000411010000000015102000000000a101000000000a102000000004110000000000161000000000016101000000010d100000000000a10200000000000030000000000002000000001210100000000151000000000015100000000000210100000000d510000000000d5100000000005410100000000121010000000000002
  | 8, 16 => 0x16101000000011510000000000000020000000006100000000001210100000000121000000000000002000000000a101000000000000300000000d5100000000000a10000000000d510000000001081000000000006102000000000a1010000000015102000000000000300000001091000000000002101000000000210100000000c510000000000000010000000016101000000000000200000000000000000000000003000000000210100000000151020000000016101000000000000000000000411000000000012100
  | 8, 17 => 0x95101000000001210200000000d510000000000d5100000000000e100000000004110100000000941000000000012102
  | 9, 0 => 0x1000000000000100000000000010000000000001000000000000000000000000010000000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000100000000000010000000000001000000000000100000000000000000000000001000000000000200000000000020000000000002000000000000200000000000000000000000000000000000000100000000000010000000000000000000000000000000000000000000000000002
  | 9, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 521 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 521 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 360 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938164792132563252258275328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101044__k11_aux

theorem PEqualNP.Outside.V_meta_101044__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792132563252258275328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164792132563252258275328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101044__k11_aux.upper, PEqualNP.Outside.V_meta_101044__k11_aux.lower⟩
