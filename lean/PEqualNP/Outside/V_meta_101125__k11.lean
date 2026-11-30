import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101125__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffcc00ffffcc00c0000000c0000000ffffcc00ffffcc00c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffffffffa000a000a000a00000000000ffffffffa000a000a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffec00ffffec00c0000000c0000000ffffec00ffffec00c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffec00ec00a000a00000000000ffffffffec00ec00a000a00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffa000a000a00000000000ffffffffffffa000a000a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffcc00c0000000c0000000ffffffffffffcc00c0000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffec00e000a000c0000000ffffffffffffec00e000a000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(10, 74), (14, 30), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 80), (66, 74), (66, 82), (68, 84), (70, 78), (70, 86), (72, 74), (72, 88), (76, 78), (76, 92)]
def r1sG : List Nat := [10, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 64, 66, 66, 68, 70, 70, 72, 72, 76, 76]
def r2sG : List Nat := [74, 30, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 92, 80, 74, 82, 84, 78, 86, 74, 88, 78, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [77060540090960, 77026314571850]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x63248da3
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a802a80000000002a802a80444444440000000044444444aaaa000000000000aaaa000141414140000000014141414220022000000000022002200555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f8386c6d7003ff19c639800303ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d2fa3aeced7ab7ff59c6b9952723fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(13, 45), (13, 77), (32, 96), (33, 97), (36, 100), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 96), (65, 97), (68, 100), (69, 77), (69, 101), (72, 104), (73, 77), (73, 105), (76, 77), (76, 108)]
def r1sG : List Nat := [13, 13, 32, 33, 36, 37, 37, 40, 41, 41, 44, 44, 64, 65, 68, 69, 69, 72, 73, 73, 76, 76]
def r2sG : List Nat := [45, 77, 96, 97, 100, 45, 101, 104, 45, 105, 45, 108, 96, 97, 100, 77, 101, 104, 77, 105, 77, 108]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [76025439268192]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6df0eefd
  | 4, 0 => 0x126139db
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000033000000330000003300c0c00000c0c00000c0c00000c0c3000000030000000300000003000888800008888000088880000888b3330000000000003333000000008000000080000000800000008003333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83c731cf00c03368dac00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3d735cf48d23769daeb7ffd52148fffade
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (64, 80), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (71, 79), (71, 87), (72, 74), (72, 88), (73, 75), (73, 77), (73, 89), (76, 77), (76, 78), (76, 92)]
def r1sG : List Nat := [10, 11, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 73, 76, 76, 76]
def r2sG : List Nat := [74, 75, 77, 30, 78, 31, 79, 80, 81, 82, 83, 84, 85, 30, 86, 31, 87, 88, 89, 30, 90, 31, 91, 30, 92, 31, 93, 80, 81, 74, 82, 75, 83, 84, 77, 85, 78, 86, 79, 87, 74, 88, 75, 77, 89, 77, 78, 92]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78164363463248, 32003031124510, 78190267486285, 80329264930378, 80329228308557, 77060556933968, 25354388000798, 31951491321886, 78181677551690, 80329228307021, 29752468262942, 72679693164112, 77030626316362, 77026331414858, 73783631107402]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 5
  | 5 => 80
  | 6 => 168
  | 7 => 44
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8335cbce6d0b86b45e94e6135b79e989324fdfd3
  | 5, 0 => 0xd2f854f4d07ac279cf4f5924ceae256ace0bcbd8cdc57dd5cd2621dcc0ea7b8bc0d8b883bdbdbbf9b688034bb559ff15af043032ac58e885ab5079ffa736e214a5add589a39bf7a9a14270af9493b2438a1e4b4881e1bf117c17f45e7babcd4a7ac1abfa784e699b700fc5f86e3a7f086cce22206b1c27d16ae25b42680f11d967370e1b63d956df62b4dff35ec7cb365dbfe51d5988b2a4591d396857e0f6af577bb8055541d24e48f09c9241f5707b404ae3de3c38897c3ab9e6713a868f2d345e6a2a2e0cfd172b464d9e2b24add22a64012b2a1dc10c264ec6ef2479a7a121d0f5681cfd5413170e410214bf3d850f0ab53d05fa6558015c59c601105b1d
  | 5, 1 => 0xf8ebb6a2f8b834c1f595744ef30a0433f2e5066af2ca345df0852d72ec921ccde73f9162e711e9f0e5eb7088e40c309ee1e37bffd76cb2b6d594dd42d5286433
  | 6, 0 => 0x68b3f3bd683e37c86636d4ed653116dc63542d8d5eaae2525d1e3bc65988b2a457d946be533aeb8451f3259451b368b95182347450db975a5048fb6e50338ef64f17e4dc4e5a15a94d024793498363d244274e6f437bdd8a42d5407041e9521b3ff00e5c3e11ed763d43f7053c52cfe23c38897c3ac8deab3a1946523953652b35eac25c353c27643504bc323178bb002c88a3222b4d0e412b24add22a630b0e26c4d408241be5fc232e4dfb2155b8a720ec9bd02045feb6201bf7a01dd6fe441d317e921c5cb4241ab41ad1196cd3201052719a0f7f6b930ef3a0560c971c4e0b902f880a938c1707f1a7f9075e5aa804cb9eab0285775d017914a90007b398
  | 6, 1 => 0xc5e4f6e8c590b9a7c003b78dbdfe18e6bb610bd8baaba8f4ba48ef96ba24c91fb9bf8a75b9a2527cb6d73b30b46ac370b09173a9aff7c1fcafb3b3d8acf86ec9ab346f02a9a734dda8f7fa05a8bf9914a8beb3d0a8a835bca7c2754fa6646c86a5f37014a2f67c1ca21a204da1a1198c9ba8686c9b7b146c982603aa97ed192a97e41e5b979a0dca96cc6d919329c6309050cf878f8393048e223c628d6880428b20e3e889ad683a88a950908892995f8804823f86bd7a11867343458671e1d485baf2e183ffe23783fa3ab783d52acc83ab731980d06db97ca6007f784626b577e853b575e89971755dd77072f21ec070cd1e2e70c477316f4ac0156c353e94
  | 6, 2 => 0xfe90c564fe123147fbc25356fb1bb63cfad1ca04f3a76d4ae976a105e76cd3d4e59d1defe5580a5de393840de177bceae1681282dfe749d9dfa85286ddef9fbadd46188ddc60e246db39348ad9667cead7d7d0ead7088674d5ee6c4fd4d159abd4a329f0d45c4a44d2539868d07ac279cfd465facf3d0f2ace99a031cd262db2ca612a65ca52e449ca2cfb59c8c042f2c8b1ffdec884586cc819a5d8c648232d
  | 7, 0 => 0xfe90c564fa27f0cbf9cd726af0660ed2efc707c4ec0b32d9e63e0d27dee9d2efde7714cdde02a806dd0337f1dc0183aadbe94161d6cbe2acd309f04abf6890afb94a8c52b6d73b30b146d476abd398e1a3407d8c98d50eed981c673a937eb9948d6880428d056f3f83d52acc7fb0708f755dd77064d78d5f635a9ce359870de04bba737539b48ded305b944b2c88a322263adc0220ec9bd02045feb61a9ed4b00c971c4e0ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0c0f0f0a00000000000f0f0a000e000e00000000000e000e000f000a00000000000f000a000ffff000000000000ffff0000e0c0e0c000000000e0c0e0c0cc00cc0000000000cc00cc00ffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff0000000000000000ffffffffff00ff0000000000ff00ff00f0f0a0a000000000f0f0a0a0cccccccc00000000ccccccccf0f0f0f000000000f0f0f0f0ee00ee0000000000ee00ee00ec00ec0000000000ec00ec00
  | 0, 2 => 0xcccccccc00000000c0c0c0c0a0a0a0a000000000a0a0a0a0e0e0a0a000000000e0e0a0a0e0e0e0e000000000e0e0e0e00f0f0f0f000000000f0f0f0fa0a0a0a000000000f0f0f0f0f000f00000000000f000f000aaaaaaaa00000000aaaaaaaa
  | 0, 3 => 0xffff000000000000ff000000ff00ff000000000000000000ff00ff0000000000f000f000e0a0e0a000000000e0a0e0a0aa88aa8800000000aa88aa88ccc0ccc000000000ccc0ccc0ffffaa0000000000ffffaa00aa00aa0000000000aa00aa00
  | 0, 4 => 0xfff0fff000000000fff0fffffffeeee0000000000000000ffffff000000000000000000333333330000000033333333a000a00000000000a000a000f0f0f00000000000f0f0f000aaaaaaaa00000000000000000f0f5f5f000000000f0f5f5f
  | 0, 5 => 0xfc00fc0000000000f000f000f0f0a0a000000000f0f00000eeeeeeee00000000eeeeeeeeff00ff0000000000ff000000ffff00000000000000000000ffffaaaa00000000ffffaaaaee00ee0000000000cc00cc00f0c0f0c000000000f0c0f0c0
  | 0, 6 => 0xecececec00000000ececececffffa0a000000000ffffa0a0f0f0000000000000f0f00000e0e0e0e000000000c0c0c0c011ff11ff0000000011ff11ffeeaaeeaa00000000eeaaeeaa33ff33ff0000000033ff33ffff00aa0000000000ff00aa00
  | 0, 7 => 0xfc00fc0000000000fc00fc00555555550000000055555555cccccc0000000000cccccc00aaaaaa0000000000aaaaaa00ff00000000000000ff00000000ff00ff0000000000ff00ffffff000000000000f0f000001f1f1f1f000000001f1f1f1f
  | 0, 8 => 0xfafaaaaa00000000fafaaaaaeeeeeeee0000000000000000ffffff0000000000ffffff00cc88cc8800000000cc88cc88f0a0a0a000000000f0a0a0a0eecceecc00000000eecceeccff00ee0000000000ff00ee00f0f0e0e000000000f0f0e0e0
  | 0, 9 => 0xffffffff00000000f0f0f0f0f0f0f0f00000000000000000ccffccff00000000ccffccffff00ff0000000000cc00cc00550055000000000055005500f0fff0ff00000000f0fff0fff0f0f0f000000000c0c0c0c0ffffffff00000000ff00ff00
  | 0, 10 => 0xaaffaaff00000000aaffaaffffffaaaa0000000000000000afafafaf00000000afafafafffffeeee00000000ffffeeeeffffffff00000000ffff0000222222220000000022222222f0f0f0f000000000f000f000fffff0f000000000fffff0f0
  | 0, 11 => 0x111111110000000011111111eeeeeeee00000000ccccccccffaaaaaa00000000ffaaaaaaffffffff00000000cccccccccccccccc0000000000000000cccccccc00000000cccc00000000aaaa000000000000aaaaeeeeeeee00000000aaaaaaaa
  | 0, 12 => 0xffffaaaa00000000aaaaaaaafff0fff000000000fff0fff0fffff0f000000000f0f0f0f0f0a0f0a000000000f0a0f0a0ffffaaaa00000000ffff0000fcfcfcfc00000000fcfcfcfcaaaaaaaa00000000ffffffff000055550000000000005555
  | 0, 13 => 0x505050500000000050505050ffffcccc00000000ffffcccccccc000000000000cccc0000555555550000000000000000eaeaeaea00000000eaeaeaeafcfcfcfc00000000f0f0f0f0f0f0f0f000000000f0f000000f000f00000000000f000f00
  | 0, 14 => 0xffffffff00000000aaaaaaaaeeeeaaaa00000000eeeeaaaaffffff0000000000ff00ff00ffccffcc00000000ffccffccffff000000000000cccc0000cccccccc00000000cc00cc00ffffcccc00000000cccccccc330033000000000033003300
  | 0, 15 => 0xffaaffaa00000000ffaaffaafafafafa00000000fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x620380406180804061408040610080406080804
  | 5, 0, 0 => 0x1a3058f00a0c8813001418a026c0283220480050624a0b00a0c89a20014c831404028e062809850634b9600a0c69516014694163c0283122c98051c0c69216a440901e0147031a305a8314240805
  | 5, 0, 1 => 0x63490b00a0c68a1699419116412a831a51200506440a300a0c68c160141a202400283220402151404c0f00a0c68b400141910258029f142c81e5062840b00a0c6941601419d165802831a705805
  | 5, 0, 2 => 0x6c050100a0d78b2001418d5c2c02831a085805063460100a0c8891601418d1890028322b40805582859056a3818a122d550322040283142d48050634a0100a0c69c020141a80240028302413805
  | 5, 0, 3 => 0x1c0c88120a0c5091601418d0c2c02831a2dc0050635b8700ad86b51601418d16d0028302609805063428b00a0c6841601418a16cc028322c80805062428b00a0c50146014509163c028322418805
  | 5, 0, 4 => 0x63618b00a0c5186201418a840402831425200506305ba00a0e08a1601418d802c02837e1c800506440be00a0c8bd2001418a02f0028e0634a0b506280904aaec50b2095419416e8028d722cb005
  | 6, 0, 0 => 0x1c0c50b20e9818d1459200606296891601818d8e285806063450b0119818d1404c0068a0c88b2001818d14048006063451a2001818d6a2cb006063580a1601868a5a2c780606445900079818d1510800606345184801869f142c8006
  | 6, 0, 1 => 0x634a0b200187031a44590607285907401818a16f9d006063452d1601818d14900216000c8812001418d1404b00606445907401868a722c800606345982601818a1604c006540c68a1601818d1640980606345c9200181c8142c81e6
  | 6, 0, 2 => 0x63452d4801818da22c800606345930085818d222df006063450b209595031a29200606348242601a80d6a2c80061c0c68a16f9818d16589806063678b2139818a9a41d006000c6941601418a17308006063450b9601818d14040216
  | 6, 0, 3 => 0x63450baa018691164078060634532160195031a2c980606345091601870d142c80f6063452d020180031a30580506345421601818d182c8006a80c68a1601a98d142c82b6540c68a0201818d024098060634524a401850b20e87806
  | 6, 0, 4 => 0x77468a1601818d157085b60628090007987031a2859068aec50b2001818d15688006000c5013001418a1661d0061a2858fb201818d142ec00606285907401868a16f87806063568b2601818d145c800606285d77401818d142c0566
  | 6, 0, 5 => 0x6288812001818d142f000606345320201818a1659d006063488b3001818d9e2cb0068a0c5012001818d222c800606345371601818a3a2c8006063451062018c831a285806063450bbe0187031a285986063455e1601818d5a505806
  | 6, 0, 6 => 0x63488b2c0181bf142c800606345141601818dc82c800606b050b2001b1831a2858060637107200187031a28824606280907401818d1534800606285ba008587031a285966063650b2001b08e063450b6540c68c1601818a2091d006
  | 6, 0, 7 => 0x62968b74019b031a285806063488b4601818d22048006063510b2001818d14f92006540c50b7401818d222c02161a285981e01818b204dd0061a285901e0187031a2809061c0c68a1685818d22412006063728b2001818d17549806
  | 6, 0, 8 => 0x1a285961e0187031a2968b6540c691160180031424580506445812001818d16434006063450bce01818d502c8006079888b2001818d16413806062848b2001872a063450b606345017c01818d14f480061c0c68b204d818d14305806
  | 6, 0, 9 => 0x1a285f32001818d15c880061a2858f0085818d15c4800606345872c01818d14438006063450bde01818d22b45806dc3456d2001818d16f89806063450b01b1868a20907806063456b1601818dd42c8006063450bae01818dd22c8006
  | 6, 0, 10 => 0x6345104801818d15d85806543450b1e01868b204c780607d450b2001b0831a28580607d05012001868a02407806
  | 7, 0, 0 => 0xc50b20e803031b8850b2001c18d157059000e0c68a6a2c800707d068a164003d0063450b2001c18d142c39000e0018d14b45806063452d16400380540c68a160180031a2c81300ca818d142c8007000c68a024003031aec50b2001c0031a2858042c0c68a1641d007
  | 7, 0, 1 => 0x72068a164003831a28590016dc18d142f69000e0c68a164078071c0c68a164003801a285901e01818d142c09000e0f30d142c8007063450b209003831a285f72001c0031a285be00db818d142c8007000c691164003031a285902601c00e063450b20d4c18d142c8007
  | 7, 0, 2 => 0xc68a209003031a2888b2001c0031a2859600d1418d142c800707e468a164003831a2859000adc18d142c8003ce0018d142cc006063678a164003831be050b2001c18d142c8009ce0018d142c8006
  | 8, 0, 0 => 0x18d142c8006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00001e07800000781f86400000600007c000007800064000007ffff8000f00601e07c00000078007bfffff8000000
  | 0, 1 => 0xfffff800007f000007ffffffff0007fe007f00cc0781f86400f1e079e67be0fe0781f87c1c00067c007f00000678007f
  | 0, 2 => 0xf1e001e07800cc0601906400cc0601f06400fc0601f07c1f01f87e078300cc0781f87ce0000780007c1ccd96659566
  | 0, 3 => 0x7fe0000ff0000000000ff000780007c00cc0601907c1cc18665846600f00079e07b1c0007ffffe61c0006640066
  | 0, 4 => 0x1ffff87fff831cfdf0000000ff0000000000ff0e1f861984000006000064e0000781f87c1ccd90000000ff33f87e079b
  | 0, 5 => 0xe0000780007c00cc0781f8001cfdf67df77fff0007fe00000000000000001ccd97ffffe61c000078007be0f00781e07c
  | 0, 6 => 0xfde679f67f00cc07ffffe400000781f80000fc0001e078e3fff983ff801ccd967d957fffffff87ff841c0007fe0066
  | 0, 7 => 0xe00007f8007fe332699a6a9900000079e67b1c0006659566000007fe000000fff801ff8000000781f800ff03f9fe0f83
  | 0, 8 => 0x1ccd97e5fd661cfdf0000000ff0007ffffff00c18079847b00cc078190641cf1e67de67f1c0007fe007f00fc0781f87c
  | 0, 9 => 0xffffff81f87ce0fe0000000000fff879fffbff000078007be300019a0019e0ffff81fffce0fe0001e078fffffffe007f
  | 0, 10 => 0x1cfffe65ffe61ccd900000001fcdfe7f97e71cfdf7ffffffffffffffff801c0c16041104e0fe0780007ce0fe07fffffc
  | 0, 11 => 0xe302098208801cfdf079e67b1ccd97ff9566fffff879e67b00f1e000000000f1e079e6001ccd900000661cfdf6659566
  | 0, 12 => 0x1ccd96659566fffe07fff87fe0fe0781f87ce0cc0781907c1ccd97ffff80e0ffe7f9fe7f1ccd97ffffffe33268000019
  | 0, 13 => 0xe0320180681800f1e7fffffb00000079e600e332680000001cfd9665f57ee0ffe781f87ce0fe0781f8001f00007e0003
  | 0, 14 => 0xfffffe6595661ccd967df766ff0007fe007ffff1e7ffe67f00000079e60000f1e078007b00f1e079e67bff0007860004
  | 0, 15 => 0xffcd97ff957ffcff97e5fd7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x40f002a9e078a8ee07a9f86c685406a8a07ca84407a8a06c92ab5fffffa868f406a9e07c4550a2f8a07bfffffd575fd7
  | 0, 1 => 0x6d54a0000057000002a8a028ff54a7fea07fa8ee07a9f86c45f1e2f9e67be8fe07a9f87c7d54a6fca07f6d54a6f8a07f
  | 0, 2 => 0x45f1e2f9e67b28cc0621906428ec06a9f06c68fc06a9f07c1701f856078328cc06a9b06ce85407a8a07c3ccd96659566
  | 0, 3 => 0x92ab5fffffa8ff54a5560057ff54a7fea07f68dc06a9b07c3cc58665846645f0a2f9e07bbeefdfffffee3c4486648066
  | 0, 4 => 0x17abf8575f83fffffd575fd7fffffd575fd7ba0e1d061984284406208064e8fe07a9f87c3ccd944515465711f8560793
  | 0, 5 => 0xed54a7f8a07fa8ee07a9f86c7dfdf6fdf77fff54a7fea07f92ab5d575f80beefdfffffee7d54a6fca07fe8f407a9e07c
  | 0, 6 => 0x6dfde6f9f67fbaef5fffffec80aa07a9f82868fc06a9f07c82ab59035f807dddb6fdb57fbaaf5d075f84be4487fea06e
  | 0, 7 => 0xed54a7f8a07fc332699a6a9945f1e2f9e67b3ccd96659566920007fea02800ab58015f8092ab5fffffa89703f9560f83
  | 0, 8 => 0xbcef97edfd6e7dfdf4555757ffffffffffff45d1a2f9a47ba8cc07a9b06c7df5e6fde67fff54a7fea07fe8fe07a9f87c
  | 0, 9 => 0xffffffffffffe8fe0501585445fbfaf9fffbff54a7fea07fc310219a2019e8ff5fa9fffce8fe07a9f87cffffffffffff
  | 0, 10 => 0x3cefde65dfe6beefdd575fc63fcdfe7797e7ffffffffffffffffffffffff380c14041104e8fe07a9f87cfaff5ffffffc
  | 0, 11 => 0x8202090208807dfdf6fdf77fbecd97ffb56effffffffffff45f1e051465345f1e2f9e67b2c44800000467dfdf675d777
  | 0, 12 => 0xbeefdf77dfe6fffea7fff87ffaff5ffffffce8dc07a9b07cbeefdfffffeeedffe7f9fe7f3ccd96edb56e411020000011
  | 0, 13 => 0xc03201886818d7fbfffffffb00a142f9e628c33269124a917cfd96edf57eedffe7f9fe7fe8fe07a9f87c1700a0560003
  | 0, 14 => 0xffffff77dff73cedd6fdf76efffffffffffffff5e7ffe67f92ab5fffffa845f1e2f9e67bd7fbfffffffbba0405060004
  | 0, 15 => 0xffddb7ffb57ffcff97edfd7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 122 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 122 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 122 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 122 then wireAt i else 0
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
  | 5 => 5
  | 6 => 30
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb7e49e198871f64b7ca6007f72945b8e5eac4944
  | 6, 0 => 0xfc306d84fbb499c7f9cd726aeab5c8bbe6298117dee9d2efdc0183aac0f01bb4b0f06b5a9e2506ba9d129c2f981c673a901bf6448f0f263d8d8a200e7658395f73da72516f939ce36db588ec5fd5ebf55a855e0855aa4a57525fead3482f42f82db9b9b413f27ec211cf43e60e9cbaf50974d91a08bdcc87
  | 7, 0 => 0xf37fab4ad89c0bcf91cea01a681b1772315bc64502700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8010080100801008010080100
  | 6, 0 => 0x801000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 80 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 45), (13, 77), (14, 78), (15, 47), (15, 79), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (40, 104), (41, 45), (41, 105), (42, 106), (43, 47), (43, 107), (44, 45), (44, 108), (46, 47), (46, 110), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 100), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (72, 104), (73, 75), (73, 77), (73, 105), (76, 77), (76, 78), (76, 108)]
def r1sG : List Nat := [10, 11, 13, 13, 14, 15, 15, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 72, 72, 73, 73, 73, 76, 76, 76]
def r2sG : List Nat := [74, 75, 45, 77, 78, 47, 79, 96, 97, 98, 99, 100, 45, 101, 102, 47, 103, 104, 45, 105, 106, 47, 107, 45, 108, 47, 110, 96, 97, 74, 98, 75, 99, 100, 77, 101, 78, 102, 79, 103, 74, 104, 75, 77, 105, 77, 78, 108]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78233083923040, 47344654311469, 78250666451018, 80329497725517, 42946574049325, 77163639024992, 76025470863968]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5b05b73c
  | 5, 0 => 0xad23c243a5fe54fa8f53a75d7506832d35c4937c0ecc9c9a035ebc53
  | 6, 0 => 0xa3f1d6579ccc690e8a98701b879a18ea6bd4974139d473da2c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a0000000a0000000a000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000cccc5f5f00005f5f00005f5f00005f5fffff000000000000ffff00000000ec000000ec000000ec000000ec00a0a00000a0a00000a0a00000a0a0ffff0000ffff0000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0f0aaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0f0000000000000000ffff0000ffffffff0000cccc0000ffff0000ccccecec0000ecec0000ecec0000ecec00000000ffff000000000000ffff00ff000000ff000000ff000000ff
  | 0, 2 => 0xaa000000aa000000aa000000aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x30662855633040a332820531429028ca140146629c0a3314805
  | 6, 0, 0 => 0x60ccf2b996333dc0600cc50814662b820633cae4818667960061bcae4018662b9a06
  | 7, 0, 0 => 0x66795c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6cff0007fe007f00f1e671c673ff33fffe4f93000007ffff8000000670007f00cc0001b06cfffff8000000
  | 0, 1 => 0xe0fe0781f87c1ccd906db56e1f01f87e0783000007ffffff00f1e7fffff300fde671f67ffffff800007f00fff801ff80
  | 0, 2 => 0x1c00006c006e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x284402a4906cff54a7fe907f45f1e671c673d733fd5a4f9392ab5fffffa46d54a6f4907f28cc02a5b06cfffffd5b6fdb
  | 0, 1 => 0xe8fe07a5f87c3ccd92edb56e1701f85a0783000002a49024d7fbfffffff76dfde6f5f67f6d54a000005b00ab58016f80
  | 0, 2 => 0x3c4482ec906e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8e2a671d
  | 5, 0 => 0xba925bae629a79e161894c4954c96a9c
  | 6, 0 => 0xb1606fc28166842f59688df55857605d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x15080200
  | 5, 0 => 0x200800010040000802000084100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 29 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000333300003333000033330000, 64, 80)] (by decide +kernel) (by decide +kernel) low_109

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55555555000000005555555500000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_94

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 45), (13, 77), (14, 30), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 102), (39, 47), (39, 103), (40, 104), (41, 45), (41, 105), (42, 106), (43, 47), (43, 107), (44, 45), (44, 108), (46, 47), (46, 62), (46, 110), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 61), (60, 62), (60, 124), (64, 80), (64, 96), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 88), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (76, 77), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [10, 11, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 46, 46, 46, 48, 49, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 57, 57, 58, 58, 59, 59, 60, 60, 60, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 73, 76, 76, 76, 76]
def r2sG : List Nat := [74, 75, 45, 77, 30, 78, 31, 47, 79, 80, 81, 82, 83, 84, 85, 30, 86, 31, 87, 88, 89, 30, 90, 31, 91, 30, 92, 31, 61, 93, 96, 97, 98, 99, 100, 45, 101, 102, 47, 103, 104, 45, 105, 106, 47, 107, 45, 108, 47, 62, 110, 112, 113, 114, 115, 116, 61, 117, 62, 118, 63, 119, 120, 61, 121, 62, 122, 63, 123, 61, 62, 124, 80, 96, 81, 97, 74, 82, 98, 75, 83, 99, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 74, 88, 104, 75, 77, 89, 105, 77, 78, 92, 108]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [78301803399776, 31951492237854, 16747307294765, 77197995887956, 80518240424010, 31951541653534, 77215847764298, 16747307290654, 83760940798282, 59572392513822, 76094190341732, 78318982285904, 78302038284384, 80329228308557, 77198515920978, 78190133267024, 32140470077982, 78319653380170, 77060556933968, 77164308160842]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 230
  | 7 => 948
  | 8 => 593
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf79e8540d56df78e8de2381e
  | 6, 0 => 0x4b37eef14a8180af4a722e714a41502946f2ac164525d6554311a3993fb0d4fc3f2916b53f187e283ed470ff3dff52983a1572e339cc400b3944079d382d9d29379b9937378053da37161a5c368cab0d358a0947346250103201a9e7319ed99730ef59a830d6b87e2ca4b8d92c0753bf2a82de7428d7bfe928d42da224f74fc123cb75772388e114231ca1941db2516b1c212e051adf3cc51a6be9501a01164b1530164414af2ddb149a84601488676d146de57c13beb7b6133958aa100e58180e97dee50d00aa460ba5e8ac0b6fcb420b2cbf29085054d507bf1c80079d6c2407925e1e06e46e1a06a6be3805730ba203eb20ac024d935301294fc500e4b97b
  | 6, 1 => 0x8fe938f78f9c8d7d8b72df238a9d63098a7fb9ec8a36234e8960f9858920f37388187b31854b80a18541c412846c4b5e835d9b91834807d080a79a677e7c2e937e5fa4a97aab8b4e7a67922e79ba7b6a7923f44978ce893b76e90c52766e88ec76079d0275026df2730803d572e207f471827a6770565f5b7027dbb96f0b996a6b444c1d6aece4e869643f506858906967a0e497665c32d266202a506578b958637704916301649a60f5a0e75f93c5ed5f6839fa5f4e063a5f4d35705ed1518a5cb52d155cb01ed05c9178385b5da377596abf9f591270ca58b8397f57ba96f95731cd9c55f1f0d75540bb745466ff0f540fa78553678e3a4ffc6e7e4c049eb8
  | 6, 2 => 0xcfb8b818cebdc6aace61779bcde12d76cc600834c8d88206c827d305c797583fc67c407bc3390253c2dbc266c2c2aec9c29286e6c276134ec214bec5c001035dbfa4b349bf92edb9bbd88afcbabd0068ba93c345ba2c838ab9d21d47b9cd5992b96108cfb419c3a3b36cc8c7b2d9ff5cb1d98591b1c02771b04f315caebdda27adf4fb33adeac037acfd13afaccfa52eabe2ac3bab4e7e14aaefd9a5a8b10bf0a805b11fa7f9c59ba787d178a725475ea6b57597a5e7ec29a54fc23ea53b599fa4eae811a4c83a88a44bb2c9a38cea23a38b7b3da16a29099fd635639ee68e8d9cd7f5529553d65d939557909358e156934267df92e8a07492a0a65290e7d8af
  | 6, 3 => 0xff16bb32fc82dddffc8134ecfc7e1afefc1c3412f6f7b7f4f37ae11bef63c25cedcfceb6ed3dd815ec76a781eaa7b4c5e80464bce79032bde67a1a15e639d85ee507d68be4a5e4b8e4081094e34d3208e270dbf5e0459198de5eda3edda979cedd42f536dce73d50dcc450f7dc707901dbb37714d9cc54e7d991a198d71ba79ad690940ed4dbe362d2f13651d12d4ba0d0ced049d0687b4d
  | 7, 0 => 0x1050cf870f544ec70e8e90370e6fa2b50e150fb00e0131d90dfd8ba00d69f8b30d3721ed0d1cb5990d1410b50cdd0dd30cb37f490c88f8110c19d8830bfe21200bda75390baad0170ba5e8ac0b65848b0a6f5a300a448bfe0a43b18d0a3ba75e0a35e04f0a04f85209d4292b08f32e1e08a9fb460891d3ec08426d4b077c03980752c67506eb86ba069a9c1e0679547206702c4b065e0f15064302cb062a64c90625404d05f3d5970593684105382aab0531513304efe59204c8ed3704c274a204b3b9c50453a7160444882202d6b59702c36ffb02bf725f02608f5601e7c6d701c8edaf0149ad36010903cc00e345410075e4c3006f4674006590fa0013caee
  | 7, 1 => 0x241e76af23daaaca2303c0fb22ed62c0224549752238671a20eef90520b904b82084c1bd205b4efb201b7f3d2014f6c61f8a97fe1f384a711f0ffb8b1ec642f01ec5cdd51e89ccb61e6fda161e4bb9171e164d8a1cd9d5571cbc460c1cb7cc3f1c9097a41c5b2ca51c2ddfdb1bf9dfd31baa94c31b6db82a1b591b101b56186d1b1c2f171ae259f31aa030a61a35a33b1a1ea2181a01164b19c58f4719a37236195f3bea193f3be618c6294d17c4581e178e88c91776e90c1727759e16d5794f16338ce715f78b8c15c9631714be8abf146ac20b1403919013c0d078133bc21e12c267c91268faa01224450011ef46d711523d8b1105c6a510c173ec1062d7fb
  | 7, 2 => 0x3254bfcc321b92e73206d5b7320592b63204fa4d31fa49f931df1fd531cb1f3231bf4deb31b117213164e7e8312a6a6f311bb38730ff640830c187483065364c2ffe65202ff925e82fd35c222fa77c282f96fda92f2ce4cc2e450da42e2d98992e2bc1752e2af0ab2e1b1a982e17c79a2df7d7e62dd1e7c02daf0cc52d9f33e42ce16d0d2c9b14692c8b66352c5edd722c5170532c4f33532c0bc31d2b8dda0b2b6264c42b4d2cc72b46e2812b2ee6b12b05b314291bb89a28fb3b4428ef72ff28ab0abf28727a44285c4dd928487ada2829122c28124cda279a93582774b6b72738bc49268b5817265d76572650a4c82647d3f225efbf8325ba81a2254d36b0
  | 7, 3 => 0x463f032445e23fe94579c2eb44f1f742446036eb43c39038438a343e434e2aa44345535f425f5adc4211d022411a7ed940c821be404261af3ff6b5433fec9e6d3fe06fdc3f6c34e13f4e59103dc8c2183daeaf7e3cc3b7f93c1464d73bf33cf83bb55a9d3b801cbc3b0067963af7f12a3a7aec1c3a2551873a04e49639caa02339900e233935733c38fe7c8638b4c60638b4604b38ae67c73841fa8b380da3c337754f5e37364ba436ee023836ae2358367e9fd23679b01d363581d93602158435fff72035e429ae359d6743358a09473539ee0d351f4d253506e00b34fde58b34fd8f9434cc2cbc34b1ebf23449c641340361eb335a973e3347d5dc325632be
  | 7, 4 => 0x597b1e4459662983595d75275913de8958ee558458b8397f586b5a9a5852ae15581f72685801c42a57bd690357bbc0105790f394577cac4657070c4f56a319c9569c25a2567f2d78564e7ebe563011c7556ef3b3550f262354ff352254ff0d665462dc1654293bdc5428944e54096d6653da855c52c8439f52b0354c527c3460522f72ed522ec7565225c30b517d8ba04fe997fa4f2f8ef04ec417a04e95a0e14e663a524e50438c4e0cadc64d76db8b4d3d5fe44c7a7c9d4ba9c4c84b6418664b526d134b4903c74a77870c4a07da004991c11b493fe198490a59da48eba98648d1af4747cdac8a47bfe51347a1cc1a4784e9054776b23b46f2ac1646dcc42c
  | 7, 5 => 0x6a7750716a714c586a31dc9469aae2a56998238368fdd11e68e44eaa68afb5526880bd9d6871e1d8681828b067f50e0767d9a4b6679e9220679d2e7c66f2a25166ea5593665c32d2662be215659035e764e4a61b64cfb056647e4f746431919863f9c227638adff962d1bbfe629bae856236c44d62369c916220231a6200f1186107235260ad96c6603d677f600c5bfc5f8d5de55f57bf115f4875a95ef28c9d5ea479365e21f32a5e0501665dfc1d035dd1ec855d8657255d81b6995cb9cc0e5ca815a85c96a4085c8581a55c5e381e5c40e5725bffbba95bf685265bc1c96e5b5bdba75ae63bb05ab5f5015a82492a5a6ac51a5a25d20559dc7d0d59b2f5d3
  | 7, 6 => 0x7acfa6757aab8b4e7a9af9cf7a94adbc7a2c394f79f31e1879cd94e079a807f879473eb6790c87ae789757187868339677d0a064776d562d775bb929774daf857713c9a176f2570576e90c5276d780d6769aab27768628ac76658cb376547652762185d976030299759330d27550630f741914da73fad5ba73a5f5c37321822a72d61160726aa55e725cb801722e46e57228215c71b254547187a637716ac3be713c407e70abd6ca708c04e0706e7105705a60a27047e444703d20ac6f2750e36f0d31046ee49ddb6eb3f09e6e7d88a06e7d7d3d6e6c0d696e6463096dbf22546da50fba6cf2dada6c0254856b181bb96b12ba756af397156a9685666a7ae5b8
  | 7, 7 => 0x8bd8affb8bd3b9018abe55c88aac553d89c1a697899abba3898c180c8973e9a489717e80890a3ec588dc4f8288d0d839887f83d58861bad6884a06e78822531b880cee86880affe887e6404787b2204c87a8c8a6875cc5a786d476138698f625868e9052868b433b86721e108644defa84f56da284f1a8d884bc4dc284b54a5f8496e31e84931988840eb8c68406884283d55b4e83bdb7d783b3d109839010148338b34d82af60f1828dfe7f82483f6781ee2d0a8168d1ec8159c9f080b740cc80980f6f803e2e717fefb15a7fcc1aaf7f1603c37ec36c387eabcc7b7e69d7817e1641fe7e09bf007d595e407d573e807b92d5907b4e4f277b35e3317b2cdee6
  | 7, 8 => 0x9c54ffba9c5430949c542b6c9c1267809bdba5659bab27c59b6496b69b0d9c679b02a3d69abd2e659a71029c9a63a1d99a5a1d339a53094c99410154993a63059939ddbc98f4315a97bb0c7997b63d41979656a297457b0a9675137a9661c83b965daa8995ac9039954ffe07954e69d19506cb2f941b732b93ff3e4593e0da4193dbdd189393c6f592ec477e928210369170422190fb7e4b90f27a0090f0952e90c20f4b9079741d9033c7bb8ff1716e8f9a66c78f81c05e8ee76eb08e826e848e4a8ecf8e441ff08e223d3d8e112fb38df3f5888deb1aab8da15e9c8d7cb7618d32f1478d2b7cd68d1b7e4b8cd964bb8c8f94688c54985a8c4661908c1bf091
  | 7, 9 => 0xadbefb81ad89a750ad87244fad4d9ebcad3a037dacc4bd5cac564c50ac2c6002ac20b071abe451f8abc4f88baba20c32ab951a5aab54532fab3fa912aa91324faa1d5a1ca9be5ca7a93d9ef2a8aa1022a89574a1a884c648a86f5cd3a711bd3ba6c8dad4a5fb676fa5f962d5a5df2d46a5b70c88a53b599fa5285e4ba4cde5cda4acc873a4a9a228a3e7e7a7a356fa03a2d4b0bba2c6791ca2263023a1f05e96a1d039e3a13bc272a1237dda9fcb6fc09fac8b849f5f43ea9f4636889ef5815a9ef1b5419edafe179eb28dda9e9673539e85bb699e5a14da9e5494c79dede79d9db3b2ca9d2030b59d1ccf2c9d1992669d020e569cc42ee09cbee8b19c60dd66
  | 7, 10 => 0xbdd7fd38bd67066dbd2f0dafbc440992bc38850dbc003497bb4021c0bb3418a8bace1b3bba3f7f97ba2c5bceb9940769b94fde4eb89a4bd5b84bc6d0b8016024b7abe818b7a1f54db78e6097b754e947b7006928b6c80653b6a0808bb684474bb6687e4cb63d3effb62bb33ab5f12616b5a4d64fb59fa9bab58526fbb55bb435b557d550b5179399b500aca6b42bb93eb41eef73b40f1e9bb3a34628b3839ff3b2e5cbcfb2df5fd5b2df2d80b2cbb00fb2a1d77eb2789a5bb2115aa0b21132e4b1a56d88b17be717b151df95b0b93c27b0545d2cb050b63ab03607c1afe2b6a0afdf39f1afc067caafbc9eafafa095e0af7c2f46aec2a81daeb9cc74ae999dc1
  | 7, 11 => 0xd0563805d0100f4bd008803ed0070b00cfb91ec9cf407144cf007eb0ce3f13f1cdf4766dcdd1fc9ccd97494dcd88a925cd679067ccf20270cccb1e18ccbd058bcc9c318dcc478247cbedf5bbcb214f4fc9f1aed5c945605bc92ddc4bc909674cc8c44279c899b818c8677298c8425451c83e3575c813aa97c7d6f5bac7c78b64c7afff06c73cdfefc72e71cbc67ed741c66834e2c6582877c627700cc5c6048cc56630fac544ca0dc506b13dc4ffd09cc3d0cfa5c3931b8dc3013315c2dfd697c2589c56c1ef4465c1e6d52bc1bd966dc16ce0f6c15ab574c0b3447cbfee87bcbf83f7c1bf4c849dbf2d29afbeb6a4dfbeb18fb5beab417cbe3befbebe1065d6
  | 7, 12 => 0xdfdd4bbcdfa6d682df6f9a27de83f0e0de8292f4de635fcdde1e15cfdda7b50cdd8c6fafdd759a20dd749ccbdd6ea5dadca10135dc8abbcedc8733d7dc3e8f5edc31a644dbb46fdbdb9571fcdb8b9fa6daf1cd85dac56bb6da78f9f4da4d867dda222d67d9c529f5d90c5cb6d8faaf55d8c1d1d4d8b84927d8ab8c6dd84c0d0fd7c0e84fd79fc674d7081d77d6cf9d79d6b81969d69cd7bbd67b275fd654ba97d633f60ad62ee011d5c87293d5c22955d5be59ddd5b26c0fd5723b89d56132d8d4b8aee9d46da0e1d409145fd39c43abd3984e2ad2f4a8c9d2f06e18d263a3ccd1b12bfdd1817556d17678aed1534cfad1516c83d14c61b5d129873cd0f9b3c2
  | 7, 13 => 0xf09c7637eff34a12ef728f91ef68ee2cef03871eee5c41c7edd4fa86edb4ffc6ed8889f2ed22a832ece553b0ecd489f7ec953893ec268c47ec1a55b1ebf694d3ebea2dceeb936030eb31f22ae9e44460e9cf2f0be9bcf800e991a7eee95de944e89db55be84fa8d4e7ff7344e7e61875e7962871e776c717e73c13c8e6f6c964e5d309aae5abbc3ae567925ae54b256de53031e4e4d7559fe4cb9d88e43165f4e42b15fce3fec1e6e3fe676ce36d6b55e36622a8e353a926e329c42fe29b2344e2690cf4e24d3f82e243d4c0e2079320e1db0a1ce1b23c2ee19bcdc4e1843e2ce14cbadce123dac1e0df838de07ee5e7e06c77bfe06867e6e05786c3e01c9ac7
  | 7, 14 => 0xffcd14e3ff0e5f39fec60661fe9888c1fe4ead68fe4df67ffe445f51fe4369e0fd3d5f87fd3b8b21fcc3a50afcc048edfcb365c7fc86c718fc868856fc5b1017fbb3eaeffb763187fb10c087fb0291e7fafeb6b5f9a492cff992519bf905cab7f8f912c3f8aa079bf860be5ef7bb82e7f7b57b24f7b1e8ddf7aedcd5f77e567bf6819ca5f55246cef5353541f5240c81f4eb92e3f4cad83af417d57ff3e928d1f3897bc9f3709640f35e7998f345da00f33ec79ef2669c4ff25056e8f1fa5ccff1e0d0a8f19ff405f0b3b958f0af8180
  | 8, 0 => 0x1cca14431cb620801c4f9d401c429a3b1b7a5e6c1b5837d81afe2ed51a8a871e194af0fa18d249fc17beeb921634e8be15ecdf7b15c9f8f41566e6f214577e2613b9b299133beb4813172ba7127e08431203cd3d12034bf411aa665d11a74fbc1134d98b10cf47f70fc3b1df0f597a970f3ad1d20dcb36fc0d82bce40ca67d530c8c6ab90c5d09e50a7b81a90a6e173a0a39349c09de22d109d68ccf09c00ece0958a75708f35af2085d45d508132e7707db97c807c4f17b078c2302074f5184072f7f9a072b442106eb5efe069910f8068a022605dedabf05576b5805133d1404c0635404782a160449746d0225911700ddf2a300cfb35b00274461000825aa
  | 8, 1 => 0x36650291360b263135c8138a3539ee0d351f28e7351a71ab35099d5034fd8f9434fa3e95346df1223415ef49340a2dc333c6600132f7a6263242a89b31b11721316461b02fa0f73f2ed6cecf2e5e87332e5ad0f42e4d59812dc2dfc42d9c2f0a2d0125432c6412602b7606152b745f432b61d0852adb030f2a7f57d22a4383fa29bd37e22993b03c2948805528e43b1e2795f4ba2770017726404a90263c19f42629e4ba2617efd5258b0893252c39f925050bbd23d66c0123d4433c23c8f7f1237cdf7523771c99224ab5592192b39b20d53b2f20d44a15209f6777207f553120413c611f598dcd1f3737ef1f233dd11ec5cdd51d6cc1251d29cf891cf51ab4
  | 8, 2 => 0x52877815526dcb4f5169f3c250cbe8454f47666b4f3dc68f4f23b3f54ea4dd984c3413564c197ce34beff0934a3e1242498946894982a83a4979bcf2490f85aa485d33564824f9f147aa86504745eed147311ff74729fcca4719203d46f7d7e6465f8381460f7327455d472e455186bb44fac76444cc33124464ac9d4424224d43ef3faf43007ac442a966054231548840fbaa5140656172404f1c0b3f6bf1183ea9d6383e8e344a3e70b6583e050c1e3dc259163d5b38783cd658e83c9cdd8f3c82caf53c5a87423c1a0eb13bef7fd43ac240543a93fdb63a5d6d8d39b9f0063969f3d63958a0f3394f079338e1339038b5980337db8c59379bce513758d8c1
  | 8, 3 => 0x6c2af9786bdfc9916bc50eb06aad1ab569b0504269982383698745fb696c7d4d686b79bd67fd978d67d1ec9567c38335679d2e7c670c27f966a00faf6684927765a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185642c250c640b0b2163edca6b637cf86f632cf8986256236e61c4ca0961aab76f615fcb71606bdc576067bfc35fe8db155fd157055f0aed525ecd2f0b5e76f40d5e10b92b5dfdfb1f5df314645dd1ec855d2251fb5cf92bd15c84385a5c5a729c5c09abb45b642e405abc8ed05ab1743c5a659f515a3189ca598a1078582c6ced582b812f57fe302e56f6dacc56e8bb235627727b55229a3554b439e8547a381d52d9dbb3
  | 8, 4 => 0x82bdd06b82af41db82912c538245fc6c81a96b4a81825f168160916380bf2f29808328c38059a252800163fe7fdacc907f3218677eb1fcf27e66cd0b7e439ce07e29b6107e1a41d17ddf8e827dbe67387cd1c3137c64df8a7c5139427be06ce07b6994847b560a617b4f81ea7b0410d47a915ed17a72d5957a4a86af79413ee2790c87ae789c2ad6781bbe88781b5a2d775fe21d76ce82737656ba3b75ae762f75a3384475799391756a51b37546e97a75001a6b744b2fc67433b9e77432ac4a741914da73d6544572973ea3722f1a60716e180b7168e6706f96aa0c6efb5b9c6e99fac66e6463096db8b9526db13d6a6d9049156ce1db266ccba2d86c3fb0cc
  | 8, 5 => 0x9fe86e8d9ed6f20d9e7fde839e3da5289ddc40279d99e6009d4346a79d1ccf2c9cc887c49cc2dcc39bdba5659b27299199f3538199a889eb9980045f988a940b9856c76d980b978696bfd52d95beaa369575775e9535e3b29422854893ef512a936e5d7d92e0a5cc92b76c1d92271bc392251e7691b43b41913ca0a890bdf7529089b0018f9c8d7d8f7e85b78f76f72b8f0439188cf9d90f8c39ef2c8bd8affb8b44b64e8addefd28abc432d8a31c07589b41fc0897f98c8891d8b73890a170988f3d1a288d9bf08887fc31787d44ae686df1b5f869920c3863e8dca85a5fba685618e7785096e7584a4eb098429fe238379858d8338b34d8319792382fcaaae
  | 8, 6 => 0xbd29a123bceb6dddbcb2b5c1bbe65413bad4500ebac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b94a71c2b91526ddb8acea46b7f3667ab77b7096b7304f88b6e81122b6b87180b6074455b5f3d32ab428e0a8b359fd8cb2eae545b21132e4b1b9b89cb12b8a76b07988ffafe6373aafb0ccd5ae320383ae13f666adeac070ad3efc7bac857047ac6a2aeaac0707d9ac03c689aba938e9ab623f55ab24231ea90c755aa8b166afa87d0737a854886da850758ba8249728a7d86a90a7d6ccb2a787170ba729c84aa6c36e48a69ea38aa641cd3da5e1048ba5979a20a595d4a4a54897d8a5131d6fa4219285a2dc573ea1798e48a1227608a02f27be
  | 8, 7 => 0xd76b586dd7202886d6d9413cd6901927d5a17579d5785759d4950c5cd4029aa7d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd258d557d2239776d18f0176d0cad57ccfe6e6c3cfe6bf07cf5840c0cd75390ecd2c68a3cd221a8cccc2315bccaea0ebcca371dacba16045cb644391cacc134fcaada87dcaa8a944ca6f605dca61dc07c8f9ad78c8df9adec7d6cdfec7bf2e41c7a1eb60c65c11b6c5d12534c5abd77cc5abd254c4fea445c4724e40c401c7bcc3cac511c3c94e1ec35c2706c33e8f23c31a71ffc2054b3fc1c961a3c1a17268c1666d39c1162fb5c05ae385c01f313fbffa6377bf92edb9bf344d4bbf043721be46a967be3cff8dbe33af47
  | 8, 8 => 0xf5fca222f5d284e5f50052a3f4a87c20f42ebc7ef2b86089f16dda4df1551f9cf0fa02bdf0ca0198f0c94cbfef602a22ef463ff4eb9a0147eb6e52dfe9c11186e98519f3e955a311e90c618ae8b74285e8a34a82e7919837e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae567925ae548998ee48b24f7e3db6be9e39c45fae3693597e24d3f82e2079320e1daa23be18cd7c5e17f6a1ee145aa89e11b01c6e079795be02ff8c6dffc3c88dff6d8e6dfdbee33df995cf2df752a01de635fcdde2863bfde1a2cf5dd836026dd82e64bdd2676c2dcdb46dbdcae7700db9571fcdb22e5a3da3e4308da3bba91d980a4dad909a4cbd902d596d8a058a1d866e599
  | 8, 9 => 0xffdd1f43ff42f187ff1600c5fe9888c1fdcbb131fd22c8dffcd07d12fc481500fba678c4fb7f6cb6fb692170fb443382fa15893bf7cd2e3af7984b9cf65271f2f649ea54
  | 9, 0 => 0xfbb07c3fddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eb2f317faac905a35a11191f49222e770904481bd8e70a8f485e9baae6aa615616992b6f75e7a48b85c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf12402a92cbe41acd78dd15d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f0000000f0000000ffff0000ffff0000f0f00000f0f00000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00c000c000c000c000a000a000a000a000a000a000a000a000ffffffffffffffff0000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee00ee00ee00ee00ee00ee00ee00ee008888888888888888888888888888888855ff55ff55ff55ff55ff55ff55ff55ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00ff00ff00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccccccccccccccc8888888888888888
  | 0, 2 => 0xff00ff00ff00ff00f000f000f000f000cccccccccccccccccccccccccccccccca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc055555555555555555555555555555555f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 3 => 0xcc88cc88cc88cc88cc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00ee00ee00ee00ee00aa00aa00aa00aa00af00af00af00af00af00af00af00af00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0a080a080a080a080a080a080a080a080ccccccccccccccccc0c0c0c0c0c0c0c00000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xfff0fff0fff0fff0fff0fff0fff0fff33773377337733773377337733773377ec00ec00ec00ec00ec00ec00ec00ec00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00ff00ff00ff00ff00ff00ff00ff00ff033ff33ff33ff33ff33ff33ff33ff33ffa800a800a800a800a800a800a800a8000000000000000000ffffffffffffffff
  | 0, 5 => 0xaa00aa00aa00aa00a000a000a000a000cccccc00cccccc00cccccc00cccccc00aaaaaa00aaaaaa00aaaaaa00aaaaaa005000500050005000500050005000500000ff00ff00ff00ff0fff0fff0fff0fffccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c8fc00fc00fc00fc00f000f000f000f000
  | 0, 6 => 0xfc00fc00fc00fc00fc00fc00fc00fc00cccccc00cccccc00cccc0000cccc000050f050f050f050f050f050f050f050f0aa55aa55aa55aa55aa55aa55aa55aa55cc80cc80cc80cc80cc80cc80cc80cc80a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aa88aa88aa88aa88aa88aa88aa88aa88ccc0ccc0ccc0ccc0cc00cc00cc00cc00
  | 0, 7 => 0xa888a888a888a888a888a888a888a8885050505050505050505050505050505055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaafffffffffffffffffff000f000f000f000ff00ff00ff00ff000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaaaaaaaaaaa000a000a000a000
  | 0, 8 => 0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0f00ff00ff00ff00ff00ff00ff00ff00fa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a03ff03ff03ff03ff0fff0fff0fff0ffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000ff00ff00ff00ffff00ff00ff00ff00afffafffafffafffafffafffafffafff
  | 0, 9 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0cc00cc00cc00cc00ccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000cc00cc00cc00cc00cc000000cc0000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3faaaaa000aaaaa000aaaaa000aaaaa00033333333333333333333333333333333
  | 0, 10 => 0xffff0000ffff0000ff000000ff00000000ff00ff00ff00ff00ff00ff00ff00fff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fffffffffffffffff0f0f0f0f0f0f0f011ff11ff11ff11ff11ff11ff11ff11ffccccccccccccccccc000c000c000c0005fff5fff5fff5fff5fff5fff5fff5fffe000e000e000e000e000e000e000e000
  | 0, 11 => 0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0f0f0f0f0f0f0f0f0f000f000f000f000faaafaaafaaafaaafaaafaaafaaafaaa333f333f333f333f333f333f333f333f557755775577557755775577557755775f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaaaaaaaaaaaaa5555555555555555f000f000f000f0000000000000000000
  | 0, 12 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0afafafafafafafafafafafafafafafafcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c333333333333333333f3f3f3f3f3f3f3ffa00fa00fa00fa00fa00fa00fa00fa00af0faf0faf0faf0faf0faf0faf0faf0ff0fff0fff0fff0fff0fff0fff0fff0ff
  | 0, 13 => 0x3ff03ff03ff03ff03ff03ff03ff03ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa00f000f000f000f000f000f000f000f00ffff0000ffff0000fafa0000fafa000099999999999999999999999999999999f000a000f000a000f000a000f000a000ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 14 => 0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0aa00a000aa00a000aa00a000aa00a000f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ccccccc0ccccccc0ccccccc0ccccccc0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f000f0f0f000f0f0f000f0f0f000f0f0a000f0f0a000f0f0a000f0f0a000
  | 0, 15 => 0xffffffffffffffffcc00cc00cc00cc00ffffffffffffffffff00ff00ff00ff00eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa800a800a800a800a000a000a000a0005f005f005f005f005f005f005f005f00a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0
  | 1, 0 => 0xffff00ffffff00ffffff00ffffff00ffffaaffaaffaaffaaffaaffaaffaaffaafff0fff0fff0fff0fff0fff0fff0fff0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0afaaafaaafaaafaaafaaafaaafaaafaae0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a000ff00ff00ff00ffffffffffffffffff33003300330033003300330033003300
  | 1, 1 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f50000000000000000f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff00cc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c55505550555055505550555055505550cccccccccccccccccc00cc00cc00cc00000000ff000000ff000000ff000000ffff00ff00ff00ff00cc00cc00cc00cc00
  | 1, 2 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f000f0ececececececececececececececececf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ccffccffccffccffccffccffccffccff00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff
  | 1, 3 => 0xfcfcfcfcfcfcfcfc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffff00ffffff000000000000000000ffffffff00000000ffffffff55555555ffffaaaaffffaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 4 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff05050505050505050505050505050505ffff0000ffff0000cccc0000cccc0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ccfcccfcccfcccfcccfcccfcccfcccfccccccccccccccccccccc0000cccc0000ffccffccffccffccffccffccffccffccfffffffffffffffffafafafafafafafa
  | 1, 5 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a000a000a000a000aa00aa00aa00aa00aaaaaaaaaaaaaaaa0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ff00ff00ff00ff00ff000000ff000000
  | 1, 6 => 0xff00ff00ff00ff3333333333333333303030303030303011111111111111111111111111111111fffff0f0fffff0f00000000000000000ffffaa00ffffaa00ffffaa00ffffaa00fe00fe00fe00fe00fe00fe00fe00fe0000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 1, 7 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa55555555555555555500550055005500ffffffffffffffffffff0000ffff0000ffffff00ffffff00ffff0000ffff0000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0eecceecceecceecceecceecceecceecc1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f00aa00aa00aa00aa00aa00aa00aa00aa
  | 1, 8 => 0xfff0fff0fff0fff00000000000000000f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f003030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0faffffaaaaffffaaaa0000000000000000
  | 1, 9 => 0xff0fff0fff0fff0fff0fff0fff0fff0fccffccffccffccffccccccccccccccccf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3a0a0a000a0a0a000a0a0a000a0a0a00000000000000000005555555555555555a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffff0fffffff0fffffff0fffffff0aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 10 => 0x33333333333333330f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fff00ff00ff00ff00ffffffffffffffffafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 1, 11 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ececececececececa0a0a0a0a0a0a0a0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0eeeeeeeeeeeeeeee0000000000000000a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00ee00ee00ee00ee00
  | 1, 12 => 0xffff0000ffff0000ff000000ff00ccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00f0a0f0a0f0a0f0a0f000f000f000f000ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff11ff11ff11ff11ff11ff11ff11ff11
  | 1, 13 => 0xfffff0f0fffff0f0fffff0f0fffff0f0333333333333333333330000333300000f0f0fff0f0f0fff0f0f0fff0f0f0ffffcccfcccfcccfcccf000f000f000f000aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 14 => 0x332233223322332233223322332233220a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afafafafafafafafafafafafafafafafafffff000fffff000fffff000fffff00003030303030303030f0f0f0f0f0f0f0fff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 1, 15 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ff00f000ff00f000ff00f000ff00f000ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 0 => 0xf0f0f0f0f0f0f0f0fff0fff0fff0ffff000f000f000f000f0f0f0f0f0f0f0f0ffff0000ffff0000ffff3333ffff3333a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0c000c000c000c000c000c000c000c000eecceecceecceeccaa00aa00aa00aa00ff00fc00ff00fc00ff00fc00ff00fc00
  | 2, 1 => 0x55445544554455445544554455445544555555555555555550505050505050500000ffff0000ffff0000f0f00000f0f0aafaaafaaafaaafaaafaaafaaafaaafacfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0faeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
  | 2, 2 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000000000000000ff00ff00ff00ff00ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 2, 3 => 0xccddccddccddccddccddccddccddccddc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0fff00ff00ff00ff00ff0fff0fff0fff0fcceecceecceecceecceecceecceeccee0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000f
  | 2, 4 => 0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f00000f0f0000054545454545454545454545454545454ffffffffffffffffaa00aa00aa00aa00ffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 5 => 0x550055005500550055005500550055ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330aaaaaaaaaaaaaaaaafafafafafafafaffff0fff0fff0fff0ff00ff00ff00ff00abababababababababababababababab00ee00ee00ee00ee00ee00ee00ee00ee
  | 2, 6 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5555555005555550055555500555555000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff03ff03ff03ff03ff03ff03ff03ff03f080f080f080f080f080f080f080f0800f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0acccfcccfcccfcccfcccfcccfcccfcccf
  | 2, 7 => 0xffff0000fffffffcfffcfffcfffcfffcfffcfffcfffcffffccccffffccccffffccccffffcccc00ff00ff00ff00ff00f000f000f000f0ffffffffffffffffc0c0c0c0c0c0c0c0f0c0f0c0f0c0f0c0f000f000f000f000faf0faf0faf0faf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0
  | 2, 8 => 0xffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffa0a0ffffa0a0ffffa0a0ffffa0a055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffcc
  | 2, 9 => 0xffffffffffffffffa0a0a0a0a0a0a0a0fefefefefefefefefefefefefefefefef0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0f44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffff
  | 2, 10 => 0xffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000fffffcfcfffffcfcfffffcfcfffffcfcffff0f0fffff0f0fffff0f0fffff0f0fff88ff88ff88ff88ff88ff88ff88ff88
  | 2, 11 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccfafafafafafafafa00000000000000002222222222222222222222222222222200005555000055550000555500005555fffffafafffffafafffffafafffffafa
  | 2, 12 => 0xfffffffffffffffffff0fff0fff0fff0ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f030303030303030303030303030303030ffffffffffffffff8888888888888888fafafafafafafafaaaaaaaaaaaaaaaaaffaaffaaffaaffaaff00ff00ff00ff00
  | 2, 13 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00eeeeeeeeeeeeeeeeccccccccccccccccfffafffafffafffafffafffafffafffaffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100e0500801408060280400a040180802005
  | 6, 0, 0 => 0x10010061402805808030a014420060200c2e160a801808030d814240061001006110f879808030a0583a0060200c0a1c05801808030d814340060202832150c001808110283030006020182e160a801808030a04c240060200c2210078018080307034160060200c0a0c05801808030502410006
  | 6, 0, 1 => 0x200c22021780184004018500a1e60200c0a010580180803078884e0060200c282e16801808030a014580060200c2c151580180803140581e0060200c142a0a80180803050a42a0060200c50160f001808050789c300060200c221e1300180803128902a0060200c2c0f11801808030883044006
  | 6, 0, 2 => 0x10010061b0283d808030d814620060200c28051c001808031b8903c006020280c160a801808030a0d81e0060200c2201110018400401850260f60200c22051a8018080308858680060200c2833078018080305058640060200c2e190a8018081102804300060200c280518801808030a0c01e006
  | 6, 0, 3 => 0x200c2c0f2180180803210143c0060200c82110b03d808030f878160060200c221e11001808030d8142a0060200c22020f001808030a014800060200c28130a801808030a0b8240060200c22051f801808030a0147c0060200c28051e801808030a014780060200c76160a8e9808030b85872006
  | 6, 0, 4 => 0x200c841f0f001808030a014920060200c280111001808030b854900060200c8e050f00180803230581e0060200c2205060018080a038582a0060200c501609001808031b8908a0060200c0a44058018080a030642a0060200c760500801808140280430006020443e1e0c00180803028044e006
  | 6, 0, 5 => 0x1001006141703d808030a0149e0060200c28051f801808140287830006100100611028c5808030283c4e0061001006140284984004018509c0f60200c280526931808030a014720060200c0a1e1380180803070241a0060200c284b078018080308814380060200c0a0f2500180803238141e006
  | 6, 0, 6 => 0x200c2805288018080308814020060200c2e1600801808030b0704e0060200c6e2409001808030a0b82a0060200c280f11001808140983c300060200c2e020a801840040185c2c1560200c2802078018080308838100060200c281e1100180803088145e0060200c1c5006801808030983c4e006
  | 6, 0, 7 => 0x200c2e162d00180803088143c0060200c14110b16580811030143c0060200c76050796180857088143c0060200c6e2410801808060b054ac0060200caa0e0b001808032a01402006020280c1524001808030a0381a0061001006280b03d808030a014180060200c220d2980180803051482a006
  | 6, 0, 8 => 0x200c14020a80180803300143c006020280c160080180803028484e0060200c28330a80184004018143c0b61001006140285584004050182c1560200c4a240780180803048143c0060200cbe050f001808032f0143c0060200cba0500801808030a03cb80060200c22052d80180803140582a006
  | 6, 0, 9 => 0x200c146407801808030a04c020060200c32152b0018080308814880060200c14153180180803280141e006020500a120c001808031703c4e0060200c7616008e980803310142a0060200c0a610580184004088143c1860200c0a310580180803280143c0061001006371203d808030a01402006
  | 6, 0, 10 => 0x200cd40507801808030a0141e0060200cd2160a801808030a014b400602018280507801808570a0141e0060205c2c150c0018080a03058b40060200c2216079a1808030a048440060200c14670b03d808031b8902a0060200c28053300180803050441e6561001006110f089808030b8588a006
  | 6, 0, 11 => 0x1001006050789d808031203cde0060200c22050d001808030a014dc0060200c281f0f001808030d8143c0060200c1419008018080302878da006020280e160080184004018441c0d60200c28130f0018400401828321560200c2e050a8018080a360582a006100100611028318080305044d6006
  | 6, 0, 12 => 0x200c22053b0018080305064b40060200c0a1513801808032a0143c756020500e0507801808031b8641e0060200c28053a001808030a0145a0060200c280522801840040a0141e1860200c281337001808030a1cc1e0060200c28160e00180803050581e7260200ce2050f00180803380143c006
  | 6, 0, 13 => 0x200caa050f001808030f088160060200c281511001808030514802006020280c050a801808030a058f20060200c50163c001808030a0b8020060200c0a4013801808050f02c300060200c28053b80180814028543000610010061102805808030a0a81e0060200c22051080184004018501e226
  | 6, 0, 14 => 0x200c220530801808030a058f60060200c282e0f00180803050648a0060200c284e078018080314058f4006
  | 7, 0, 0 => 0x200c14110b20800e04050442c660c001c0803051503215003810067e0b03c163a74081006140b03c00e0401828221540001c0803088581e5300380008030a0b81e0060200c221e2415800e0401850fe0507801c08033f0440a1e003810060a2a03c907570200c14110280400e04018280a1205801c0803051f42c1500381006113e0583c007
  | 7, 0, 1 => 0x20280c160782c00e040515c2c0f05801c0803088141e2700388008030506c2c0f70200d0a140792000e0401828361618801c08031b8581e0b003810141102848300070200c280e0b03c00e040182828161c001c0803050b81e0b0038800803050581e6d70200d08140b05400e0401828aa1609001c0803050442c8300381006540b03cac757
  | 7, 0, 2 => 0x200c14110b22c00e0401828288a07801c00040185c2c1500301006140b03d120070200c28164403c00e04018442c3c0f001c0887018502c0f0038101411030589e007020281e480586000e0401a1828160f001c0803300582456003810060a0a0587a0070200c14140b0f000e043f0442c0f0c0e9c08030a0141e0b003810060a0b16816007
  | 7, 0, 3 => 0x200c22170b0bc00e0401828221211001c0803050502c400038800803051c42c0f7020581e0b2b06000e04018282c1548801c08110a0141e18003a400803051502c0f70202822162d06000e04018291e1607801c0803050440a66003810060a0a0587c00710010060a470582ae044680c281609001c0803052301e0b0038106e110b03c30007
  | 7, 0, 4 => 0x200c28160284800e040182822052d001c080a2f0581e180038100637088141e0070200cc01607a5800e040182836160a801c08030a05824001d3810060a4a8902a0070200c14160a9b400e200200c221602879c0803052502c0f003810060a2a058720070200cfc110283c74e04018282c930a801c0803050641e15003810060a0a2481e007
  | 7, 0, 5 => 0x200c2816078013ae04018282c0113801c080305058dc0b003a70060a088581e0070226c060a0485800e000200c501607801808030a2680a0f003810060a4c83d300070200c14420b07800e200200c14970b03dc0803088382c1200381014090b03c3000710010060a0887890e0401828aa0f24001c0803088501e2200381006050782cac007
  | 7, 0, 6 => 0x200c14420b03c00e0401828bc0507801c080305045441e003810060a08a28240070200c14110987800e0401828223124001c0803508141e0b003810060a500582a007020440a0f2b06000e04019801e482b001c0803051502c0f4fb810060a388582a0070200c22164f15800e200200c22160f159c080305050244800381006550b03cac007
  | 7, 0, 7 => 0x200c14162202c00e20020282c0f05861c0803050452412003810060a1d858020070202828160086000e04050442ca50f001c0803050242c4d00381006110b0c4ac0070200c14090283c00e04050442c6e0c001c0803520502c0f0038800803428502c0f70200c14115183c00e04018502c122b001c088d018501e48003810060a2f8141e007
  | 7, 0, 8 => 0x200c141607aac00e04018282c7405801c080305045541e54b810060a238583c0070200d50110b07800e0401828a8160a9d5c0803050443e1e00381136030a0141e00702028c0160786000e04018282c2d05801d4e04018291c1607b810060a0b114160070200c280f2400074e040185848152b001c08030883c4456003810060a0b0554c007
  | 7, 0, 9 => 0x200c14540b03d68e200200c14050782dc08b3018440a1e00381006b2088581e0070200c281607ac400e0401ac02c0f2b001c080a088588a18003810060a0a0589200757810060a088595ce04018441c0f24001c0803051782cad003810060a0c83c160070200c14140280400e0401828220537001c40040182822165638004004018500a0f6
  | 7, 0, 10 => 0x20440c170b03c00e0401828c00507801c0803050583c27003810060a0883d6c0070200c22170b07800e0401a18221e24001c08030a0149a0f00381014110b1d0300070200c14110b07000e04018282c0f25001c0803050447a48003810060a088649e0070200c141106ad400e0401828223c24001c08030511c2c0f00381006850a0582a007
  | 7, 0, 11 => 0x200c14140b13498e04018282c0f5c801c0803088141e0100381006110283d700070200c14111f12000e04018442c3d2b001c0803050502c39003810060a0884cdc0070200c280f2415800e04018442c3c2b001c080a0b054161800381006140283c4e00710010060a2a8581ee04019f8280507801c0803088581eb71d38100611490141e007
  | 7, 0, 12 => 0x1001006600b03cace04018442c3e2b001c0803088942c15003800080a030582a0060200c14160789c00e0401828a81524001c0803050440a2d0038800803050502c1270200c22170b03c00e0401828220522801c080308a281e56003810060a07a00160070200c22920f15800e0401829761607801c080308ae80a1e003880080a088141e187
  | 7, 0, 13 => 0x200d82160795800e04018ec280507801c08032a0582a56003880088d018502c0f70200c14110b13580e0401845740507801c0803050502c3f003800080302878160060200c14165f82c00e04050502c1e0c001c0803050440a74003810060a088597c00710010060a0885862e000200c28050a801808bd018440a1e00381178030a0581e007
  | 7, 0, 14 => 0x202822050a86000e04018298a163c001c08031b8500a0f003800081102878300060200d0a110287800e04018282c8336801c0803050901ec400380008031b8901e00610010060a0b0902ae200200c141107889c0803618440a0f003810060a08b081e0070200ca8110287800e04018280a1505801c080a0883d0018003810060a0a0589e007
  | 7, 0, 15 => 0x223406140b05400e040182822163c801c0803088500a010038800803088382c0f70200c22122415800e04018442c0f15801c0803300582a56003810060a08859900070200c2816078018ee200200c28160283dc080305268120d003810060a0b090020070200c14c60b03c00e040182822053b801c0803050500a1e00388008030a0581e3a7
  | 7, 1, 0 => 0x200c22ce0795800e040506c2c0f0c001c400401828228a07b8101416079b4300070200c14cd0b03c00e0401828e21666001c0803050442a22003810060a08859964c7100100686088583ce0401828221665001c40040182822161eb81192030a0581e00710010060a0a03c90e200200c14110b0f1c0004018443c2200301006600b0f0ac007
  | 7, 1, 1 => 0x200c2c660595800e04050502ca507801c0803050502c0c003810061602878160070200c28160285400e200200c14114903dc400401828a8160ab81006604903cac0070200c14145103c00e0401828cc4805801c080305050260f00381006140b054003a70200c14140b14400e0401b3c220507801c40040182822161f388008030a0581e567
  | 7, 1, 2 => 0x200c14161216800ed51001006140b03dc088d018440a1e003810060a0b350160070200c14110b34c00e0401828281524001c087e2b8442c0f1d3810067e088583c3a70200c141107b4800e0401828a81600801c0803088581ed1003810060a0d8141e0070200c22170c83c00e04018280a0f36801c0803680502c0f0038100611070582a007
  | 7, 1, 3 => 0x202822060b07800e000200c14190a80180803050ec2c0f2c38101457088583c0070200c28160a95800e000200c220506001808031b8442c1e003810060a0a2a81ea970200d50140b03c00e0401828228a0a801c0803050442c7b003810060a088b83c0070200c14140f83c00e0401828224d24131c0803050447248003810060a0f12016007
  | 7, 1, 4 => 0x200c22d80b03c00e04018500a0f00801c0803051502c4f3ab81014110f120300070200c28161e15800e0401828e20507801c0803051082c12003810060a0883daea970200c22162695898e04018442c392b001c080308aa80a1e00381006160f02cac0070200c22140287800e200200c141109121c0004018441c0d003010060a0b03dac007
  | 7, 1, 5 => 0x200c14115104800e0401828221309001c08110b078ac18003810060a08a48780070200c2e140b03c00e04051502c0f0c1d5c0803051802cda003810060a0893c900070200c14d91207800e04019f8bc16078e9c4004018442c122b381006d91b8901e0070200c6e110b03c00e04018440a1e000e9c0803428581e27003810060a08a482a007
  | 7, 1, 6 => 0x200c14144d03400e000200c0a0f13801808bd018500a0f00381006c30a0141e0070221428160786000e04050442ca509001c0803053702c0f003810060a048583c0070200c28920795800e040182822160e801c0803088589e5600381006111d8581e3a702028ae5e0b03c00e0401828bc160f001c0803051742c01003810060a088589adb7
  | 7, 1, 7 => 0x200c22167095800e0401950280507801c0803050443e12003810060a2a058b40070200c14090b03c00e04018440a1e2b001c0803700442c0f003810060a0b03dbe0070200c22140983c00e04018dca81607801c0803051500a0f3ab880080305058cc0b70200c145f0b03c00e0401829bc1607801c0803051782c0f003810060a08859ba007
  | 7, 1, 8 => 0x2028221607b9c00e0401a8422050f001c40040182828160ab810060a2103c900070200c221b0283c00e040182822e607801c0803088141e5600380008140283c300060200d0a140283c00e0401b94221607801c0803053142c1e003810060a720581e0070200c14117183c00e040182822aa092a5c080305155341600381006110283dc4007
  | 7, 1, 9 => 0x200c14160c85400e04018282c1213801c0803210581e5600381006110b858240070200c22160283000e0401829d81607801c08030a0141e1e00381014050782c300070200c14110b3ac00e200200c14110b0e5c4004018441e482b3810060a08859d40070200c141607ba400e200200c14160f02dc0803050581ee800381006140283c004c7
  | 7, 1, 10 => 0x200c22130795800e0401828220f77001c0004018501e22003010060a310582a0070200c22920915800e04019f822163a0e9c080305058c20b00381006850a04c1e0070223406160789c00e200202822160f061c080305058620b003810060a0b055300070200c14140b00400e04018282c0f76801c0803051802c1e00381006115183cac007
  | 7, 1, 11 => 0x21802c0f2b06000e000200c2205008018080a2b8442c74003810060a07888160070200c14500b03c00e0401828220f78801c080a0a058241800381006f0088581e007023bc06110287800e0401828c01607801c400401828221627b810065d0a0141e0070200c6e110b11400e0401845440f2b001c0803050445c2d003810060a0883090007
  | 7, 1, 12 => 0x200c221f0795800e04018282c0f79801c0803050ec2c0f3ab81006160283c4e0070200c14550b13400e200200c141102879c0803051540a0f003811de030b8581e0070200c22152415800e0401829b22422801c08030b03c4e001d3810060a088643c0070200de4110b03c00e04050442c310c001c08110b2941e5600381006110b030ac007
  | 7, 1, 13 => 0x200c141107bdc00e0401829a0160a801c0803050440a31003810060e0b03c160070200c1416333d800e0401828bc163a001c080308a481eb100381006600283cac0070200c14160a82c00e0401829ea1524001c0803050500a1200381006540b8581e757023d006140283c00e040184478482b001c080308aa81e5654b810060a0a058cc007
  | 7, 1, 14 => 0x200c14f90b03c00e0401bd422050f001c0803430583c0b003810060a0a0b81e0070200c2c0f139b400e0401829f01607801c0803050587a0b003a0408033f0442c0f70200dea160a95800e04018282c3c05801c0803050443c800038111a030a0141e0070200cfc140b03c74e04018281e4813801c08140b03c30001d381006110b83c90007
  | 7, 1, 15 => 0x200c141107a0000e0401bf4220507801c0803050587c0b0038100614550141e007020441c160786000e040182828162d001c0803052281e0b003811f80a088581e007020280c140b03c00e040515c281607801c08fb050442c0f00381006160789cac0070200c14540b11400e04018dc281607801c0803050442cfa0038800803051082c0f7
  | 7, 2, 0 => 0x200d08140b03c00e0401829240f05801c080305058cc6d0038100700088581e0070200c14ff0b03c00e0401829fc1607801c0886088583c1800381006140283c003a710010060a08a881ee04018ec2816078e9c0803088380a1e003880080305044260f70202822161e86000e04050501e480c001c080a0885878180038113603088382c007
  | 7, 2, 1 => 0x10010060a0885490e04051502c150c001c0803088382c4d0038100611070141e0070200c14170b05400e200202822165283dc40040182822160638120a0a088581e00710010060a0885a08e04050442c3e0c001c08140b03cac1800381006114d034ac0070200c15030b03c00e04018282d020a801c0803050442d01003810060a350581e007
  | 7, 2, 2 => 0x200c1411028f800e04018500a0f2b001c4004018442c152b3810060a0d8583c0070200cfc110b04874e04018282c0f83801c0803050583c6d0038100686088143c00710010060a0887c1ee040182884160a801c0803050440a3d003810061102878007570200c1411028f000e04018442c0500801c080a08a481e18003810060a830581e007
  | 7, 2, 3 => 0x200c14951203c00e0401828a8050a801c400401829ea160ab810141103058240070200c1416079b400e040515c221609001c0803088599456003880080308858785670200c6e110b04800e040182822a20a801c08030b8581e003ab810060a0884c2a0070200d0c420b07800e0401828222e09001c0803050440248003810060a0912016007
  | 7, 2, 4 => 0x200cfc110b03d3ae0401a84280507801c08030a0141e002c38800803050581e2770202822165285400e200200c22170b03dc0803051c45c0f00381006110283e120070200c22166d15800e04018442c012b001c08030506c2c0f00381006160902cac0070200c22140284800e04018282c0f84001c0803050502c6e00381006850a05802007
  | 7, 2, 5 => 0x200c14700b03c00e040182822aa0aaa5c0803050443e15003810060a470582a007020442c122b06000e200200c229207959c0803088505c0f003810060a0b03e160070001006110f87800c0401829b22409001c08030505a140b003810060a140581e0070200c14710b07800e04018442e0207801c0803051c02c1e00381014110912030007
  | 7, 2, 6 => 0x200cfc110792074e04018442c662b001c08ef018500a0f003810060a0a0585a0070200d0c110f87800e044680cbc1607801c0803050502c4500381006a4088143c0070200c14090b04800e0401828221686001c4004050502c0f0c3810060a089989000710010060a08a681ae000200c280500801808030530e040f003810060a2f05824007
  | 7, 2, 7 => 0x200c14110b35000e04018dc220f24001c08035086c0a0f003810060a0a0641e0070200c14164182c00e0405058cc0b0c001c080a088581f0d0038101454030581e7570200c14160a89c00e04018442e160a801c0803051502c1e3ab8101414038581e0070200c22050915800e04018442c7b2b001c08031b8442c21003810060a0a058e8007
  | 7, 2, 8 => 0x200db2110287800e0401a84220509001c0803428502c1e00381006111703cac0071001006110283c3ce040184524152b001c0803050589a0b263810060a4b8581e0070200c14110b43c00e04018282c3905801c08032f0581e001d3810060f2402cac0070200c14110b43800e0401828225a24001c400401828280507b810060a6285824007
  | 7, 2, 9 => 0x200c14162009c00e04050583c0b0c001c088d018502c01003810060a1d8582a0070200c28050784800e0401845340e06801c080308a48785600381014140b0543000710010060a0885802e04019802cda2b001c4004018282c1205b8100710088141e0070200c22162d15800e04088182c0f2b001c0857088581e5600381006110b078ac007
  | 7, 2, 10 => 0x200c14162782c00e0401b64480f2b001c08038a0442c0f003810060a2f03c900070200c227c0287800e0401b642e1607801c080305046260f00381006540b8582a0070200c141407a0000e0401828c01609001c0803088141e9600381014110b134304c70200c221607c4a22e04018440a0f18801c080305014cc0b003810220f2415830007
  | 7, 2, 11 => 0x200c14050f02c00e04050442c4f0c001c0803048581e56003810060a0a0142a0070200c28160080074e200200c22050f001c0803088583e1e003810065e0b03cac0076a8100716088581ee0401844501607801c0004018500a1e003010060a0a0597e0070200c14090792000e2002028221609061e2a03050442c0f00381006f50a0141e007
  | 7, 2, 12 => 0x200c14550b07800e04018502c0f8c001c080305044dc48003810060a1b8901e0070200c15170b03c00e200200c141102849c400401828224e07b810060a088642400710010060a08858cce0401828e21616801c0803050442c2c0038100611128581e0070200c14110293498e04018502c0500801c0803050440a3900381006600a0581e007
  | 7, 2, 13 => 0x200c28160095800e04019802c1e2b001c4004018dc221607b8800803050445c0f70200c231a0795800e0401a18280507801c0803050440a4f00381006110b1b8ac00710010060a0792016e04018500a0f001d5c0803428502c6e00381006c50b03cac0070200c14140092000e04050440a1e0c001c08030b8581e15003810060a0b03e32007
  | 7, 2, 14 => 0x200e36110b03c00e0401829440f05801c08030504c1e0b003880080a0883c901870223406140b07800e200200c2c0f05959c400401844280507b810060a08849000070200c14600792000e044680c282e07801c40040182822162d380008030a04c1e006100101411030581ee040182822164f001c40040515c221607b81006c5140581e007
  | 7, 2, 15 => 0x200c14110b47400e04050594a0f05801c080305150320f3ab810060a0b030160070200c14113a12000f1c01828221607801c4004088581e560c380008030d8141e0060200c14110b18400e0401828222d24001c0803050448a4800381006cf0b03cda00710010060a6c8901ee04051082c0f0c001c08030540c2c12003810060a0887844007
  | 7, 3, 0 => 0x200c6e110b05400e0401828231f07801c0803050445c1500381006140b0143c0070200c22163a15800e200200c14090b03dc080305054900b003810060a0a1481e0070200c22161695800e04018282d1e0a801c0803088588a5600381006113f8143c0070200cc4110283c00e04019f822160a8e9c08030a0583c001d38800803051782c0f7
  | 7, 3, 1 => 0x1001006110283cace04019f8228a078e9c0803520500a0f00381006160a82cac0070200c22140285400e04018282c1c05801c08030506c2c1a00381006110c83cac0070200c14aa0782d52e04018441c160f001c080a088182c1500381014110b030300070200c14160ac8000e0401828840507801c08030507c1e0b0038101457088582a007
  | 7, 3, 2 => 0x200c6e111203c00e0401828228a0f001c0803088382c0f0038800803050442c6e70200c14d91205400e200200c14c50b03dc080308859101e003810060a0d858240070200c2c3c0595800e04018282c0f489d5c080305058246d003810061102c843c0070200c14140f12000e0401829601607801c080a08854901800381006110287816007
  | 7, 3, 3 => 0x20442c3c2b06000e0401828220e06801c08030883d0056003810060a2f0582a0070200c14110283000e040182822161e801c08030a0581ee20038800803508440a0f70200d4211028c400e200200c14140b005c0803050442d2400381006170b03c160070200c28160f15800e04088582a560c001c08030548c2c15003810060a0885a44007
  | 7, 3, 4 => 0x10010060a300581ee040182822161f001c0803051c42c1200381006140b03cac0070200d240f0595800e04018502c1307801c08036c8500a0f00381007270b03cac0070200c1c090b03c00e04053d42c150c001c08030a0581e6d003810060a048582a0070200c14114907800e04051500c160a801c08030885c2c4f003c980803050464a0f7
  | 7, 3, 5 => 0x200c14114903c00e0401828221695801c0803051502c15003810061102854ac0070200cd2110b03c00e0401828bc8a07801c0803052681a0b003810072a0a0581e0070200c14163305400e0401828221620001c0803050442d2900381006110b03e50007020282c0f1386000e04018502c0f00445c08110b8581e1800381006110b2fcac007
  | 7, 3, 6 => 0x200c22170283c00e04018281e4836801c0803508440a15003810060a7a8142a0070200c229a0287800e0401828281616001c088d018502c2d0038800803050442c7470200c22051e15800e04018298a160a801c08030530c480f003810060a2107c1e00702045240f2b06000e200200c14110b0b5c400401828221622b81006143e0141e007
  | 7, 3, 7 => 0x200c2216079bc00e0401828c0160a801c08030b03cda56003810060507878160070200e5c140b03c00e0401828a816091d5c08030a0141e1500381014110b03e5a0070200c141107cb000ed50200c281607801c080a030581e15003810060a0d83c9000710010060a0b05416e04018280a0f13801c400401828221907b88008030a0141e007
  | 7, 3, 8 => 0x200d9e050782c00e0401828e20f24001c0803998442c0f00381006850a058240070202828050786000e040182a641607801c0803051742c15003810060a30058780070200c141607cc400e200200c14140b079c4004050442c150c3810060a0b004160070200c1c500b03c00e0401828233007801c08030d8581e5600381006110b07a5e007
  | 7, 3, 9 => 0x200c14604903c00e040182822190a801c08030885a1856003810060a0b03e41357000800803088143cc04019c42c0f2b001c40040182822165fb810060a08b381e0070202822160086000e0401828281618801c080a0b04816180038113603088143c0070200c15340b03c00e04018442c3c5c001c400401828220f40381022050787830007
  | 7, 3, 10 => 0x200c22052687800e04018441e1e11001c0004018440a31003010060a0b4080200710010060a830581ee0401828228a3a001c0004018500a12003010060a0b4ec2a0070200c14140788800e040182a741607801c08039c8440a1e00381006110b079620070200c15380b03c00e040182a6e1607801c40040182822050ab810060a0885a6c007
  | 7, 3, 11 => 0x200c14110b0d400e04018442c0f9e001c0803050446615003810060a0b19816007
  | 8, 0, 0 => 0x10061107920ac00710010060a088582a00800010060a0b0781600702028221607848300080200c221607834ac0080200c1411918581e00800010060a0a0582a007022f4060a088583c0080200c14f50b03c16008023bc060a088141e0080200c14d9088901e0080200c14115d0583c0080200c14160784816008022cc060a088581e0080200c22160782cac0080200c14140b03c4e008
  | 8, 0, 1 => 0x200d0a0a088583c0080200e7c0a088581e00802029ea110b03c30008000800803050442c1270200c14110b048900080200c14c3088581e0080200c1411048581e00802028a811030581e0080200c1454088583c0080226c060a0885824008024f4060a0a0581e0080200c143b0a0581e0080200c14112f0581e00800010060a088589a4c70200c14115d0581e00800010060a0885872007
  | 8, 0, 2 => 0x200c14110b03d960080200c14f5088141e0080200d0c0a0b03c160080200cfc0a08858240080200c14160782c0075802500060a088581e0080200c229a0b03cac0080200c14c5088581e00893010060a088581e0080200c14110b03e7e0080200c14110b134240080200c14110283c2400800010060a088589e0070200c14114d03c900080200c14110b1981e0080001014110b07830007
  | 8, 0, 3 => 0x200c14110b048014480200c145d088581e00810010060a088581e0d80200c1543088581e0080226c060a0883c900080200d9e0a088581e008024f4060a08858240080200c14110b03c014280200c1460088581e0080221814110b03c30008020282216078600075802234067e088581e00810010060a088581e0b80200c14110b03c0141800010060a088143c0070200c14110a05802008
  | 8, 0, 4 => 0x10060a0884c1e0070200c14110b054160080200c14112683c900080200d0c0a088141e00853810060a088581e008000800803088581e5670200c221607920ac0080200c14110283c007580200d0a0a08858dc0080226c06110b03cac00802514060a088582a0080200c1516088581e00800010060a210581e0070200cfc110b03c003a80200c14110b03e30008000800803050441e487
  | 8, 0, 5 => 0x200c14113e8581e0080200c1411550583c0080200c14110a0583c0080200cfc110b03cac00800010060a088581800710010060a08a682c0f80200c14140b0901e008023d0060a088581e0080200c22162683cac0080200c14110b4ec1e0080200d0c0a210581e00802234060a088583c0080200cfc0a0883c9000800010060a08a881e00702234060a088b81e0080200c14110b03e24008
  | 8, 0, 6 => 0x24f406110b03cac0080226c060a2a8581e0080200c14110b0143c0080001006110b054ac0070200c14d90b03c160080200c14110b04a9400800010060a08aa81ea970200c1454088641e00800010060a0887c1e0070200c14110b078003a802524060a088581e0080200c14140b03c02008a40800803050442c0f80251c060a088581e00800010060a08854900070200c1411a30581e008
  | 8, 0, 7 => 0x10010060a088581e48810010060a08a382c0f80200c229a070581e00800010060a0b03c4e007100113603050442c0f80200c14114a8582a008022f4060a0a0581e0080001006110b8581e0070200c14114d0582a0080200c14c30a0581e00802029b2110b03c30008578800803050442c0f80200d0c0a0887c1e00800010060a7a8582a0070200c14a4088141e0080001006110b0f0ac007
  | 8, 0, 8 => 0x200d0a0a0a0581e00800010060a08a681a0070200c14110b03cda00810010060a088589a0f80200e980a088581e0080200c141607854160080200c14110b24c1e0080200c14110b07800a980001006114903cac0070200c14110b03dc40080200c14540a0581e0080200c14110b0902400810010060a0b03c160080200c14110b078ac0080200c14110b03e960080200c14110b03d22008
  | 8, 0, 9 => 0x200c14110b054900080200c14110b03c005880226c060a088582a0080200c14113e0141e0080200c14990b03c160080200c14140b03c3c00802028221607854300080200e540a088581e00810010067e050442c0f80200c14110b03c011181001014110b03c300080200c14140b03c004c80200d420a088583c0080200c14110d8581e0080200c14d9088141e0080001014140b03c30007
  | 8, 0, 10 => 0x6a810060a088581e008023bc060a088583c008022f4060a08858240080200c145d0a0581e00810010060a088141e008100127a03050442c0f80200c14160782d300080001006110283c3c0070200c14110b2fc1e0080200c14a0088581e00800010060a0a0141e0070200c1411388581e0080200c14110b03e9a00802234060a088585a0080200c14110b03c00c08000800803050442c157
  | 8, 0, 11 => 0x200cfc0a08a281e0080200c14600b03cac0080200c1454088581e758023d0060a0a0581e0080200c22161203cac0080001014110b048300070200d0a0a08858240080200c14110b03d4c0080200cfc0a088582a0080200c154e088581e0080200c145408858240080200e5c0a088581e00800010060a088580200700010060a0b048160070200c14110b1342a0080200c14110283c2a008
  | 8, 0, 12 => 0x200c141607834160080202822160782c300080200c14fd088581e00800010067e088581e3a7022f4060a0883c900080200c1414550581e0080200c14110b53c2a008023bc060a2a0581e00800010060a08814240070200d0a110a0581e0080200c14f5088583c00800010060a08858cc00702234060a0a0581e008024f4060a088582a0080200c221607959700080200c22920b03cac008
  | 8, 0, 13 => 0x200d080a088582a0080200c22160283c3c0080001006160782cac0070001006110a0141e00700010060a08858b40070200c14140b0141e0080200c14540883c90008022f406110b03cac00840810060a088581e0080200c14110b03d88008000100637088581e00700010060a088b81e0070200c14110b03dae0080200c14113f8141e0080200c14140b03c003a800010060a0792016007
  | 8, 0, 14 => 0x200c14110b2201e00800010221607958300070200c141107878900080200d0a110b03cac0080221c060a088581e0080200d0c0a088583c00810010060a08858480f80200c14110b0780075800010060a6c8901e0070200ea00a088581e0080200c14110283c160080200c141107920004c80200ca8110b03cac00800010141107920300070200d0a0a0883c900080200c1411070581e008
  | 8, 0, 15 => 0x200c141155058240080200c14110a0582400802234060a388581e00802548060a088581e0080200c14140b03c00a9800010060a048581e0070200c14160782c013580200c221607878ac00802544060a0b03c160080200c14112a8581e0080200c14140b03cac00802234060a088582400800010060a2f0581e0070200c221607958004c80200c14110b03d120080200c149a0b03c16008
  | 8, 1, 0 => 0x10060a0a05802007100117a03050442c0f80200c14110b0902a00800010060a08858dc0070200c14110b0142400800010060a628581e0070223406110a0581e0080200c14110b048003a80226c060a08a682c0080001006110283cac0070200d420a0a0581e0080200c14110b03c00db80200c14140b03c005880200cc0110b03cac0080200c14110b03e1200802028229a0b03c30008
  | 8, 1, 1 => 0x10060a300581e00710010060a0885a4a0f810010060a2a0442c0f8023bc060a0a0581e0080200c221607c48ac0080200c22140b03c003a80200c14110b03c009d8000800803050581e0b70200ea80a088581e0080200c141607920160080200c14114d0589a0080200c14110b03c015380200c14114d0141e0080001006a1088141e0070226c060a0b03c160080200c14540b03c00758
  | 8, 1, 2 => 0x223406110b03cac00800010060a088585a00700010060a088588a0070200cfc0a0b03c1600810010060a088581e4c80200d420a0d8581e0080200c14110b04800a980200c14110b03e5e00800080080a088581e1870200c14a4088581e008100100685050442c0f80200c14162683c16008930800803050442c0f80200c14110b048ac00802234060a0883c900080200c22140b0141e008
  | 8, 1, 3 => 0x10060a088641e0070226c060a088141e0080200c22aa0b03cac0080200c22140b03cac0080200c1510088581e0080200c141107920003a8022f4060a088582a0080202822162683c300080200c14d9088583c0080200d420a088582400800010060a08858e80070200db237088581e00810010060a088581e1e80200c14115503c900080200c14110a03c900080200c1555088581e008
  | 8, 1, 4 => 0x1014110b054300070200d0a0a088582a00810010060a8b0442c0f80200c22160283cac0080200c14f50a0581e0080255c060a088581e008024f4060a0b03c160080200c1454088582a0080200c221607958003a80200c14110b03d2c0080200eac0a088581e008000800803050440a0f7021f814110b03c3000800010060a0b054160070226c060a088589a0080200c14140b03c24008
  | 8, 1, 5 => 0x200c14d92a0581e008000000803088143c0060200c14110b03eb2008024f4060a08aa81e00800010060a088597e0070200c141107920ac0080200cfc0a088141e00800010060a0883d000070200c14113e0581e00810010060a088583c008023bc060a0885824008538800803050442c0f80200c14161203c2a0080200c1411029341e00802560060a088581e00800010060a0a0583c007
  | 8, 1, 6 => 0x10010060a08aa82c0f810010060a088502c0f80200d42110b03cac0080200c14110b03c7a0080200c14110b0f01e0080200d0c0a0a0581e0080200c14140b03c00758100111a03050442c0f80200c1411ae0581e0080200d420a0883c900080200c22160795800a980200c14110b03c015b80200c2216079580111800010060a088142a007022f0060a088581e0080200c141107922b4008
  | 8, 1, 7 => 0x200c14d9088588a0080200c14110b198160080200c14110b03c00c780200ec00a088581e0080200c1411af8581e00810010060a088580a0f8023bc060a0883c9000800010060a0d8581e00702578060a088581e0080200c14540b03c2a00800010060a0b03cda00710010060a088581e3a80200eba0a088581e0080200c14110b03c7c0080200c14f508858240080200c14114c8581e008
  | 8, 1, 8 => 0x200d0c0a08858240080200c141607c80160080200c14110b078160080200c14110b0480075810010060a088581e5680200c14110b5841e0080200c1411550582a0080200c14110b1fc1e0080200c14110a0582a0080200c14110b03d0000800010060a388581e0070200c14161203c1600802324060a088581e00802234060a088582a008023bc06110b03cac0080200c1462088581e008
  | 8, 1, 9 => 0x200c14d0088581e0080200c14110b03e420081001006a1050442c0f80200d420a08858620080200c14f50883c900080200c221607848ac0080200c14110b03d6e0080200c14110b03ec40080200c14110b0142a0080001006110b0143c0070200c14110b054003a810010060a088581ea9810010060a088581eae802514060a088581e0080200c141107848900080200c14110b4843c008
  | 8, 1, 10 => 0x200c14540b03c1600810011de03050442c0f80001006850a0581e0070200c14110b05400a980200c14163303c160080200c14110b054ac0080200c14a8088581e008022f4060a0b03c160080001006110b078ac0076a8800803050442c0f800010060a2a0581e7570200c14d90a0581e0080200dea110b03cac0080200c14110b03d6a00800010060a08878900070200c14110b03ec6008
  | 8, 1, 11 => 0x200c2216079580075802028a8110b03c300080200c14140b03c2a0080200c14160782c004c810010060a0a0581e0080200c14110b8581e0080001014160782c300070200d0a0a0b03c160080200d0c0a0883c900080200c1454088589e0080200d420a088582a0080200c141107920007580221c06110b03cac0080200c14114d0583c00802590060a088581e0080200c14110b0f0ac008
  | 8, 1, 12 => 0x10060a0283c160070200c14d90885824008a4010060a088581e00810010060a088581e12802028221607860004c8022f4060a088141e0080200c14110b03c013580200c1565088581e0080221414110b03c3000802544060a088581e0080000008030a0141e0060200c14114903cac0080200c1411210581e0080200c141607878160080200d0c110b03cac0080200c14114a8581e008
  | 8, 1, 13 => 0x200c14110283c004c80001014110283c300070200d0a0a088141e008000800803050442c1e700010060a2a8581e0070200c14110b078900080226c060a088583c00848010060a088581e0080200c1454088141e00810010060a7a8442c0f80200c14110792001538023bc060a088582a00802028221607878300080200c149a048581e0080200d9e0a0b03c1600802598060a088581e008
  | 8, 1, 14 => 0x200c1539088581e008021f81457088581e0080200cfc0a088583c008000111a030a0581e00710010060a08858240080200c14110b1343c00800010060a08858620070200c14110283c3c0080200c1411470581e0080001006600b03cac00700010060a0a058240070200c1539088583c0080200c14110b134004c857810060a088581e0080200ece0a088581e008022f4060a08a881e008
  | 8, 1, 15 => 0x200c14aa0b03c160080200c14140b03c160080200c14110b0487c0080001006140b03c003a70200c14d90883c900080200c14110b03c4e0080200c14110b03c009f8100100686050442c0f80200c14f5088582a0080200c14110b5a01e00802234060a0b03c160080200c14110b0487a00810010060a088581e75800010060a0b0902a00700010060a0883c440070200d0a0a0884c1e008
  | 8, 2, 0 => 0x10060a0a03c9000700010060a08858780070200c14111d8581e0080200c14140b03c1a0080202822aa0b03c300080202822140b03c300080200c14160283c16008000100611070581e0070200c221607959620080200c14160782dec0080200c14160782c003a80200db2110b03cac0080200cfc0a2f0581e0080001006140b0141e0070200c2216079592c008024f4060a088583c008
  | 8, 2, 1 => 0x200c14140b4081e00800010060a088587c0070001006140b03cac0070200c141107854900080200d0c0a088582a00802234060a088141e0080200c14110b03e9e00800010060a08a281e0070200c14110b054007580200cfc0a088581e3a810010060a0883c9000802028221607860003a80200ca8110b8581e0080200c14110b03c01448000100686088583c00700010060a088587a007
  | 8, 2, 2 => 0x200d080a088581e0080200ed20a088581e0080200c22161e03cac0080200c14110283c003a80200c14144d0581e0080200c14160782c00a980200c1411550141e00800010060a08a481e0070200c221607854ac0080200c14160782cac0080200c14110a0141e00800010060a2a0582a0070200c14110b03c00b480200c14160782cda0081001006110b03cac0080200c1437088581e008
  | 8, 2, 3 => 0x23bc060a0b03c16008025ac060a088581e0080200c141107921000080001006110b048ac0070200c14110283cac0080202822aa0b2941e0080200cfc0a08858e80080228414110b03c30008023bc060a08858720080200c14115503c00a9800010060a08848900070200c1411b50581e00810010060a6c8442c0f80200d420a0b03c1600802028221607958300080200c14110b04816008
  | 8, 2, 4 => 0x200c1411490581e0080200c14110b03e4000800010060a0b198160070200c141107922c60080200c14140b1341e0080200c14d9088582a0080200c14110792016008025b0060a088581e00810010060a088581e158022cc060a088583c0080200c14114d058240080200d420a088141e008000800803050502c0f70200c14140b03c900080226c060a0a0581e0080200c14110b0903c008
  | 8, 2, 5 => 0x200cfc0a0a0581e008
  | 9, 0, 0 => 0x200d420a088581e0080200c14110b03c00a980200c14110b03cac0080200c14110b0141e0080200c14110b03c003a80200c1411550581e0080200c14110a0581e00802234060a088581e00800010060a088141e0070200c14110b03c3c0080200c14110b03c004c80001014110b03c300070200d0a0a088581e0080200c1454088581e00800010060a0b03c16007022f4060a088581e008
  | 9, 0, 1 => 0x200c14114d0581e0080001006110b03cac00700010060a0883c900070200c14110b03c1a0080200c14110b03c1600800010060a08858240070200c14110b03c2a00810010060a088581e00800010060a0a0581e0070200c14d9088581e0080200d0c0a088581e0080200c14110b03c0075800010060a088583c0070200c14f5088581e0080200c14110b03c24008023bc060a088581e008
  | 9, 0, 2 => 0x200c14110b0901e008024f4060a088581e00800010060a088582a0070200cfc0a088581e0080200c14110b1341e008000800803050442c0f70200c14110b03c900080226c060a088581e008
  | 10, 0, 0 => 0x10060a088581e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe0000000003e00000000000000e03f8000003e07e000000000001e0007380001e001f300000000ffffffffffc000000000000000fffff800003ffffe00000000000000070000000001f0000000000000000000380001ccffffffff000000000000000000
  | 0, 1 => 0xf1c738c19b35036dab99655ce0f0000001f80073e0039f001ff001c038018304030c2018611c2f0ffffffe67fffc9ffc66ffe310fe003ff1fc0783f03c1f81e03ffe00000ffc007ff003ff801ff001ff000003f0700f83807c1fc001f83f018304030c2018611c2
  | 0, 2 => 0xffe00000e00007c0003e0001fc001f83f01e3c6738e301e799f3001c700000330000d8380641ccf0000000e00007c0003e0001fc001f80001e3c0738e001e781f3f0e38c73e64cafc9254669aa31f01ffc00e03f87c0fc3e07e1fc00007c0f1e039f381cc1e067f3
  | 0, 3 => 0x1c03801e304738c201e611f30f0000001980003600399001ce0f0000001980003600399001ce0fe000001fc0003f0039f801cff01f8000e03c07c0e03e0781fc001c000000300000c0380601cc001f83f0003c0700e0000781f0ffffffff000007ffffc00001ff
  | 0, 4 => 0xfffffff1ffff83fffc1fffe03ffe3fc7fe1cfb8c73dfe19ee0c000000001e0007380039e001ff001f8000003c0700e0000781f00ffffc001fff803ffc01ffe003ffffffffe1fff8c7fffe1ffe0c000000001800003000398001ce00000000ffffffffffffffffff
  | 0, 5 => 0xf0000000000000000380001cc000000001e3c67380001e799f30f00000019b3503600399655cef0000000e00007c00006000030001fffff1ffff83fffc1fffe03001f8000003c0700e0000781f0001f83f0183c4730e2018791f2f0000000e00007c0003e0001fc
  | 0, 6 => 0xf0000000fe0007f8003fe001ff000000001e3c60000001e79800f01ffc00e03f87c0fc0607e0300f038c73198ca836257991abce001c00001e300738c001e601f300fc707306732809d9786e4bcd0f1c038019b04036c2399611ce001f80001e0007380001e001f3
  | 0, 7 => 0x1c038018304030c2398611cef0038c00e00c87c0240601a030f0e00000e64007c900066800310f1fffff19bff836fff997ffceffffffffe00007c0003e0001fcffe00000000000000000000000001c700019b35000d8399655cc0f1c738c0000000000380001cc
  | 0, 8 => 0x1f8000003c0700e0380781fcf00003ffe0007fc003fe001ffc001c738018334030da398651ce0f00038c1980503602b99015ce0fffffff1ffff83fffc1fffe03f01c7000e03307c0d83e0641fc001fffffffc007ff003ff801ff0fffffff1ffff83ffff9ffffcf
  | 0, 9 => 0xf1c738c00330000d8380641cc000000001e3c6738e301e799f3ffffffff19b35036dab99655ce0f1c738c000000000000000000000000001e0000000001e000000fe07fff1fc3f83f1fc1f87e030000000019b3500000399655ccffe07c0fe1c398c71cfe18660c
  | 0, 10 => 0xffc00000003ff80000001fffff003ff800ffc007fe00001c7000e03f8000d83e07e1ccffffffffe03f87c0fc3e07e1fcf0ffffffe07ff8c1ffc60ffe00001f83f00000070000000001f0ffffffffffffffffffc7fffe33000000000000070000380001fc
  | 0, 11 => 0x1c700000330700d8380641fcf01ffc00e00007c0003e0001fcff1c738cf9b357f6dabf9655feffe07fffe1c3f8c71ffe187e0cf0e3fc7fe64fbfc93dc669ee31ffe38fffffccffff27c7f9be330f1c738ce64cafc9254669aa31f0000000000000000000000000
  | 0, 12 => 0xfe003ffe03f87c0fc3e07e1fc0ffc73ff1ff3783fdbf9fe5fcf001f83f0e1c398c71cfe18660c0fff800f01fc1f07e0c01f87f0ffe07c0fffc3f8ff1ffff87e0fff000000f98007f6003f9001fe0fe003ff1fc0783f03f9f81fcff01fffffe03fffc0fffe07fffc
  | 0, 13 => 0xfffffff01fff807ffc01ffe000f1c700019b30036d8399641ce0fe000001fc0003f0001f8000300000000f9bfd000003f97f400f0fc0f83f870c8f1c6478e33c200000000e0000000003e0001ccffe00000f98007f6003f9001feffe00000003ff800ffc007fe00
  | 0, 14 => 0x1c700018330030d8398641ce000000001980000000399001ccf01ffc000000000000000000000f1c738c1980003600399001ce001f80001e3c6738e001e799f3f01ffc001fc0783f03c1f81e03f0000000e03f87c0003e07e1fc00000000e03f8000003e07e1cc
  | 0, 15 => 0xffffffff1e0007380001e001f3ffffffffffc007ff003ff801ff0f1ff38c19bf5736fab997d5fe0f1c738c1fb3573edab9f655ff001fffff003ff800fff807ffcc000000000000000000380001ccffe00000ffc007ff0007f80033001c738000330000d8380641cc
  | 1, 0 => 0x1ffffffffff800fffffffe00fffc738cfff357ffdabffe55fffffffc00ffff87fffc3fffe1fffffc7000fff307ffd83ffe41ff0ffc738c1ff3503fdab9fe55cf001ff00000330000d8380641cc001fffffffffffffffffffffffffe00000e1c000c7003e18000c
  | 1, 1 => 0xf0fffc73e03f87c9fd7e07e1fd00000000e03f87c0fc3e07e1fcffe00000ffffffff003fffffff000003f01e0067380301e019f3f0e38c00e64c87c9240669a031001f83f01e0007380001e001f3001fffff00000000ffc0000000ffe000001e0007380001e001f3
  | 1, 2 => 0x1c7000e03f87c0fc3e07e1fc001ffc00003f8000fc0007e000001ff3f01e3f6738fb39e7d9fff01ffc00e03f8000d83e07e1ccf01ffc00003c0700e0000781f0001fffff1e3fff38ffc1e7fff3000000001fc0783f03c1f81e030fe003ffffffffffffffffffff
  | 1, 3 => 0xf01ffff00000000000000000000f1fffff19b35036dab99655ceffe0000000000000000000000000000000ffffffffffc669aa310f1c738cfffff836dabfffffce0f1ff3fc1fbf773efbb9f7ddff0fff83ff1ffc7f3fe3c1ff9ff3000003f01e0060380301e01803
  | 1, 4 => 0xf01ffc00ffffffffffffffffff00e00073064028090140680a01000000001e3c60000001e79800f01ffc00fe3f87f8fc3fe7e1ff001ffff01e3fe738ff01e7f9f3001f83f01e3c60000001e79800ffff83f0fffc67ffe33fff99fffffffffff9bfd7f6febf97f5fe
  | 1, 5 => 0xf1c738cffffffffffffffffff0000000019b35036dab99655ce001c70000000000000380001cc0f00000019b35036dab99655ce0fe38fff1fccf83f27c1f9be03ffffffff1e3c6738e301e799f3001f83f0000000000000000000ffe00000ffc00000003ff80000
  | 1, 6 => 0x3ff800ffc007fe00ffe07c0fe00380c01c3e00600cf0e00c03e04088c10446082200f01ffc000000000000000000000f000000fffff836003fffffceff000000ff8007fe003ff001ff001f83f0003c6000e300079800f01fffffe03f87c0fc3e07e1fc
  | 1, 7 => 0xf1ff3fc19b35036dab99655cef0e38c73e64007c90006680031fffffffffffff800003ffffe00ffe00000fffff800003ffffe00f01c7000e03f87c0d83e07e1fc0f1f83f01fbc673ee339f799ffffe00fffffc0f8ff07c7f83e03001c738c00335000da80065400
  | 1, 8 => 0xfffffc00000000000000000000f0fffc03e07f8fc1fc7e0fe3fcf01ffff0e03f87c0fc3e07e1fc0fe0000f01c0180700c0180600f01f83f0fe3c67f8e33fe799ff001f83f01e3c67ffffc1e799fff01fff8ce03fd7c0febe07f5fc0f1c738c000000000000000000
  | 1, 9 => 0xffe003ffffc07fff03fff81fff001fffff1e3c6738e301e799f3f01ffc0fe03f9fc0fcfe07e7fc000000000033000000380641cc00000000e64cafc9254669aa31001ffc00003f8000fc3807e1ccfffffc00fffffffffc3fffffff0f1c738c19bff836fff997ffce
  | 1, 10 => 0xe1c398c71cfe18660cffe38fff1fc07fff27c1f81e33ffe00000ffffffffffffffffff0ffc73ff19b35036dab99655ce0ffc73ff19b3503fdbf99655cfffe00000e1c398c7003e18660c001ffff0003fe000ff0007f800fffffc00e03f87c0fc3e07e1fc
  | 1, 11 => 0xfe0038c1fc0503f0281f81403f01ffc00e03f87c0003e07e1fc001ff3f000330000d8380641ccf01ff000e03f07c0f83e07c1fc0f1ff3fc000000000000000000001c738c00335000dab80655ccf01ffff0fe3fe7f8ff3fe7f9ffffe000001f80073e0039f001ff
  | 1, 12 => 0xffffffff000007ff00000001ff001fffff1e3c6738ffc1e799f3ffe00000ffc00036003ff801cef01c7000e00007c0003e0001fc001f83f01e3fff38ffc1e7fff3ffe000001980003600399001ce0f1ff3fc19bf7036fbb997ddceffe00c03ffc08fff047ff823ff
  | 1, 13 => 0xf01ffc00ffffffc0fc3ffffffcffe07c0fe1c39800003e1866000fffffff1fc0783fffc1f81e03f01f83f0e00007c0003e0001fc0f1fffff19b35036fff99655cef0e00c03e64cafc9254669aa310fe000001fc0783f0001f81e030fe003ff1fc0003f0001f80003
  | 1, 14 => 0xffe0700ce1c310c718be18440c0f00038c198050360281901402ff1fff8cf9bfd7f6febf97f5fef0000000ffffffc0003ffffffc0fe0000f1fc0783f03c1f81e030f000000ffc0073e003ff801ffffe07c0fe1c000c7003e18000cffe00000fe0007f8003fe001ff
  | 1, 15 => 0x1ff000e03f8700f83e07e1fcf01f8000e03f87c0e03e07e1fcf0000000ffc007c0003ff801fc00000000fffff83f03fffffe0300000000fffff800fffffffe000f1c73ff19b37836dbf9965fcef01ffc00e03fffc0fffe07fffcf01fffffe03f87c0fffe07e1fc
  | 2, 0 => 0xfe003ff1ffff83fffc1fffe03f0000000e03f87c0fc3e07e1fc00000000fffff8c71cfffffe0c001c700019b35036dab99655cef0fffc73e03f87c0fc3e07e1fc000000000000070000000001f00f1f83f01980003600399001cef0000000ffc007f8003ff801ff
  | 2, 1 => 0xf0e38070e64c27c92106698831f0e38c73e00c87c0240601a030ffffffff000007c0fc000001fc0f1fff8c19bfd036feb997f5ce0fff83ff1fc0783f03c1f81e030f1c73fc1fb3703edbb9f65dcf00007c0f000398001cc00066000fe003f01fc0603f0301f81803
  | 2, 2 => 0xf01ffc00003f0700f83807c1fc00000000ffc007ff003ff801ff00000000ffffffffffc007fe00ffe00000ffc007c0003ff801fc001f83f01ffc7f3fe3c1ff9ff3ffffffff003ff800ffc007fe00001fffff0000000000000000000f000000ffc00036003ff801ce
  | 2, 3 => 0x1f8ff31e3cef38e741e7bbf3001f8380183c4730e2018791f20f1c7f8f19b3d836def99677ce00000000ffffffffffc1f81e03ffe00000ffc07fff03fff81fff001ff3fc1e3f7738fb81e7ddf30f0003fc1f80703e0381f01c03000003ff0000780003c0001e00
  | 2, 4 => 0xf01ffff0e03fe7c0ff3e07f9fc001f83f0ffffffffffffffffff000000001e3c6738e301e799f3f0038c00e64cafc0240669aa30f01ffc00e03f8000003e07e000f0038c70e60ca7c8250661a831ffffffff1980003600399001ceffffffff1fc0783f03c1f81e03
  | 2, 5 => 0x38c73000ca800254001aa00ffff8000fffc07ffe03fff81ffffffffff00000738e3000001f3ffe07c00e1c380c71c3e18600c0f1c738c1ff3783fdbf9fe5fcffffffc00ffc007ff003ff801ff0ffc738f19f35837daf99e57ce001ff3fc003f7000fb8007dc00
  | 2, 6 => 0xf01ffc73e03fafc0fd7e07ebfcf0e00000e64cafc9000669aa310fe003ff000000000000000000f01ffc00e03c07c0e03e0781fcffe0000fffc01fff00fff807fff01c0000e03007c0c03e0601fc0f00038c1fc078360281f81e02001f83ff1e3c7f38e3c1e79ff3
  | 2, 7 => 0x7ffffc00001fffffffff0ffffe7ffff3ffff9ff001f83f0ffffff38e33ffffff3001fffff003f8000fc0007e000ffffffff003c0700e0000781f0f01f8000e00007c0003e0001fcff1ffc00f9bf87f6fc3f97e1fef01ffc00e03307c0d83e0641fc
  | 2, 8 => 0xfffffffffffff836dabfffffceffffffff1fbf773efbb9f7ddff001c7000fffff800d83fffffccf0e38c73000000000000000000f01fff80f83fc7f0fe3f87f1fefffc738c000000000000000000ffff83f0000000000000000000ffff83f0ffffffffe33fffffff
  | 2, 9 => 0xffffffff00330000d8380641ccff1ffffcffbff7feffbff7fdfff01ffc0000330000d8380641ccfffff3fcffff77fffbbfffddff0fe003ff0000003f03c000000300038070060c27082100618831fffc738cffffffffdabfffffff00000000ffffffffffffffffff
  | 2, 10 => 0xffffffffffffff38e33ffffff3ffff83f0ffc007ff003ff801fffffffffffe3fe7f8ff3fe7f9fffffffffffff357ffdabffe55ffffe07c0f000000000000000000f01ffff0fffffff8ff3fffffff0fe003fffffff83f03fffffe03fffc0380fff047ffc23ffe11ff
  | 2, 11 => 0xf01ffff01e3c6738e301e799f30f1c738cfffff800003ffffe00fffffffffffc67ffe33fff99ffffff83f01e3c6738e301e799f3ff1fff8c0000000000000000000f00700c0183100618b810440cf0e38c73000007c92540000031ff1fff8cfffffff6febffffffe
  | 2, 12 => 0xffffffffffff87fffc3fffe1ff0f1ff3fcffffff3efbbfffffffff1fff8ce03f87c0fc3e07e1fcffffffffffffffc0fc3ffffffcf0007c00e00380c01c3e00600cffffffff18304030c2018611c2ff1fff8c19b35036dab99655cefffc738cffc007ff003ff801ff
  | 2, 13 => 0xf01ffc00fffff800003ffffe00ffffffffffffffff003fffffff0f1ff3fc1e3c6738e301e799f3ffffff8cffffd7fffebffff5fffffc738c19b35036dab99655ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44492525fffffa00003ffffe5044492525fffffa00003ffffe50212480905e140738400be281f388924a4affffffffffd000008444492525fffffa00003ffffe50212480905e140738400be281f3120410002891015248388201ccffffffff956afcadb7e55d7f2b
  | 0, 1 => 0x1f1c738c39b35176dab99655ce3f2490907f95077e483bf281ff011c038018304130c2098611c2e0fbef7fc66efe89b7c66dfe310de003ff1540782d03c1581e03ffe49090ffd507ff483ffa81ff321ff0006abf0752f83aa7c1fc213f83f01c386538e309c719e3
  | 0, 2 => 0xffe49090ffd507ff483ffa81ff213f83f05e3c6738e30be799f3121c700028b30152d8388641ccf2049000ea9507d2483ea281fc213f80905e3c0738e00be781f3e0e38c73c64cae89254669aa31f21ffc00eabf87d2fc3ea7e1fc2124ec9f5e169f3854cbe2e7f3
  | 0, 3 => 0x213c83905e344738c20be691f31f0410803991017648399201ce3f2490903d91057e4839d201ef1fe410903dd1017f4839da01cff21f9000eabd07d2e83ea781fc121c100028b10152c8388601cc213f83f05e3c6738e30be799f3bbb6dada000005ffffc00001af
  | 0, 4 => 0xdfb6fff156af82db7c15d7e03dec37c6fa1cbb8c73df4196e0c332490907e95077a483be281ff201f80004a3c0710e00aa781f00dfb6c90156a802db4015d6003dedb7f6fa1ebf8c7bff41d7e0c130410803891017248398201ce000000006a950352481aa280d4
  | 0, 5 => 0x1f0410803991017648399201ce212d81b05e3c6738400be799f31f0c318439b3517648399655cee0008000c20406800006208030001b6f6f002af800b7c0057e00213f80905e3c0738e00be781f3213f83f05e3c6738e30be799f3f3249090fe9507fa483fe281ff
  | 0, 6 => 0xf3249090fe9507fa483fe281ff212d81b05e3c6628000be79973e01bec00c22e8680b40625e0301f071ce33999a9766d79932bce213c80905e340738c00be681f312fc70732cf3295bd978ce4bcd1f1c138039b14176ca399611ce213f80905e3c0738e00be781f3
  | 0, 7 => 0x131c138038b14172ca398611cee0038c00c20c8680240621a030e0e08010c644068900066880311f1f7fef39bbf976fff9977fceffffffffffffffffffffffffffffe49090954004ad002558012b161c710439b35152d8399655cc1f1c738c39b35176dab99655ce
  | 0, 8 => 0x321f90006abd0752e83aa781fcf204936fea957fd24bfea29ffc131c738038b34172da398651ce1f04138c399151764ab99215ce0cdb6f6f016af805b7c01d7e00f21cf000eab707d2d83ea6c1fc001b6f6f6abffb52ffdaa7fed41fff7fff3dfbf97ffff9df7fcf
  | 0, 9 => 0x1f1c738c39b35176dab99655ce212480905e140738400be281f3ffffffffbdfbfdfffffddf7fef1f1c738c1122502492a114550a212480905e140628000be281730de06fff1542f82d17c1587e03160c310439b3515248399655ccdec07c0fa1c398c71cf418660c
  | 0, 10 => 0x44492525fffffa00003ffffe50001b6f6f002af800b7c0057e00521d7400eabf8352d83ea7e1dcffffffffffffffffffffffffffc0db6f6f806af881b7c40d7e00213f83f05e3c6738e30be799f3edfbefffd76efeadb7c77dfe33320490006a950752483aa281fc
  | 0, 11 => 0x321cf0006ab70752d83aa6c1fcf21ffc00eabf87d2fc3ea7e1fcff1cf38cfbb757f6dabfb6d5fedec07f6fa1c3f8c71ff4187e0ce0e3ec7fc64ebe8935c669ee31ede38fffd74cfead27c779be331f1c738c5326522492a334d51af2049000800004800024000128
  | 0, 12 => 0xde003ff7fd57b7f4bdbfa9ed71ffc73ff3df3797fdbf9de5fcf213f83f034a9646aab114519272cdf800f4b7c1f15e0cabf87f0dec07c0fa1c398c71cf418660cff049080fb9507f6483fb281fe1fe413ff3dd1797f4bf9da1fcff21fff6feabfffd2fffea7fffc
  | 0, 13 => 0xcdb6f6f016af805b7c01d7e001f1c708039b30176d8399641ce0de000901540002d000158000344492525fffffa00003ffffe50c1dc0f839870c9b1c64d8e33c252041000ea950352483ea281dcffe49090ffd507ff483ffa81ffffe49090954004ad002558012b
  | 0, 14 => 0x131c708038b30172d8398641ce160410003991015248399201ccf21ffc00802a8480b4240561281f1c738c39b35176dab99655ce213f81b05e3c6738e00be799f3f21ffc00802a8480b424056128f20db400eabf87d2483ea7e1fc520d3400eabf8352483ea7e1dc
  | 0, 15 => 0xffffffffdf7effbdf7effffffbffffffffffffffffffffffffff3f1ff38c7bbf5776fabbb7d5fe3f3cf39c7fb7577edabbf6d5ff121f7f6f28bbf952fff8877fcc130410803891017248398201ceede08090d74406ad0007788033131c738038b34172da398651ce
  | 1, 0 => 0x445b6f6ffffffa00b7fffffe50fffcf39cfff757ffdabffed5fffffffc90ffff87fffc3fffe1fffffcf090fff707ffd83ffec1ff1ffc739c3df3517fdab9de55cf321ff00028bb0552f8388741ec001b6f6f6abffb52ffdaa7fed4dec01000a1c100c7083418000c
  | 1, 1 => 0xf2bffc52eabf87dbfd7ea7e1fd000000006a950352481aa280d4ffedb5b5ffffffff483fffffff212483f05e146738430be299f3e0e38c10c64c8689240669a031213f83f05e3c6738e30be799f300124a4a00000000b7c0000000ffe49090df5407bd402ffa81fb
  | 1, 2 => 0x121c70006ab70352d83aa6c1dc001b6c00002a8000b400056000333ff3f07ebf677afb3be7d9fff21ffc00eabf87d2fc3ea7e1fcf21ffc00ca3e8790f42ea7e1f8213fefff5e3eff38f7cbe7fff3000000000000000000000000000de003ff7fd57b7f4bdbfa9ed7
  | 1, 3 => 0xf33ffff0942ae4a8b72545792b1f1f7fef39bbf976fff9977fceffedb5b5956afcad00255d7f2b88924a4affffffffffd22080945f5d77adfffffb76dabfffffde3f3ff3fc7fbf777efbbbf7ddff2dff83ff5f7c7f3de3cbff9ff3012003f0140060280301401803
  | 1, 4 => 0xf21ffc00eabf87d2fc3ea7e1fc00e00073044028090140480a0144492525df7efa00002ffffe50f33ffc90febf87fafc3fe7e1ff213feff05e3ee738f70be7f9f3213f83f05e3c6628a30be79973ffff93f0fffd67ffeb3fff99ffffffffffffffffffffffffffff
  | 1, 5 => 0x1f1c738c7bb75376dabbb6d5de000000002891015248188200c4121c700028b30152d8388641cc1f0410803991017648399201ce0de30fff1548f82d27c1593e03ffffffffdf7effbdf7effffffb213f83f014286428a301451923ffe49090ffd506ad003ffa817b
  | 1, 6 => 0xdec07c0fa1c398c71cf418660cc0c00c03804088810444082200f65ffd25956afc80b4255d7f285f4d35a5fffffb76483fffffdeff249090ff9507fe483ff281ff001b036000286000a300051800f21fff6feabfffd2fffea7fffc
  | 1, 7 => 0x3f3ff3fc3dbb757efbb9d75defe0e38c73c64cae89254669aa31fffffffffffffeadb7ffffff7bffedb5b5fffffead003fffff7bf21df400eabf87d2d83ea7e1fc3f3f93f07fbd677eeb3bf799ffcde00fff9540f8ad07c5583e030018630c002250009280045400
  | 1, 8 => 0xfffffc90956a84adb4255d612bf2dffc03eaff8fd3fc7eafe3fcf33ffff0febfe7faff3fe7f9ff0cc0000f0140180500c0180600f33f93f0febd67faeb3fe799ff213f83f05e3c677aeb0be799f7f21fff0ceabfd7d2febea7f5fc5f5d77ad956af82492a55d7f0a
  | 1, 9 => 0xffe493ffffd57fff4bfffa9fff213fefff5e3eff38f7cbe7fff3f21ffc0feabf9fd2fcfea7e7fc120c300028b3015248388641cc00000000420402000002208010121f7c0028bb8152fc388761ccfffffdb5fffffffffc3fffffff1f1c738c39b35176dab99655ce
  | 1, 10 => 0x208100420810000004ade28bff15407cad27c1581e23ffe49090ffd507ff483ffa81ff1ffc73ff3df3797fdbf9de5fcf1fbc73de39b3517fdbf99655cfdec03405a1c398c7083418660c001b6f60002ae000b700057800fffffc90ffff87fffc3fffe1ff
  | 1, 11 => 0xde0039c1540502d0281581403f21ffc00eabf87d2fc3ea7e1fc333ff3f03cbb657afb39c759eff21ff000eabf07d2f83ea7c1fc3f3ff3fc152a742cb3a1555d2b121c730c28b35152dab88655ccf33ffff0febfe7faff3fe7f9ffffe49090ffd507ff483ffa81ff
  | 1, 12 => 0xbbb6dada000005ffffc00001af213fcbfa5e3c6738f7cbe799f3ffe49090ffd507ff483ffa81fff21cf000eab707d2d83ea6c1fc213f83f05e3c6738e30be799f3ffe49090bdd105ff483dda01ef1f1f73ec39bb7176fbb9975dceffe49c93ffd58fff4c7ffaa3ff
  | 1, 13 => 0xf65ffd25ffffffd2fc3ffffffcdec07c0fa1c3988514f41866080df24bff1540782db7c1581e03f33f93f0febd67faeb3fe799ff1f1e7bce39b35176fff99655cec0c00c03c2448a81044628a2100de001b51540782d0001581e030de003ff1540782d03c1581e03
  | 1, 14 => 0xdec0700ca1c310c718b418440c0d00038c110050240281101402ff1fff8cfbbfd7f6febfb7f5fef64db525ffffffd2483ffffffc0cc0000f0140180500c01806007f649090ffd5077e483ffa81ffdec07c0fa1c398c71cf418660cffe49090ffd507ff483ffa81ff
  | 1, 15 => 0x721ff400eabf8752f83ea7e1fcf21fb400eabf87d2e83ea7e1fcf6449000ffd507d2483ffa81fc44492525fffffa00003ffffe5044492525fffffa00003ffffe501f1c73ef39b37976dbf9965fcef21ffc00eabf87d2fc3ea7e1fcf21ffe4aeabf87d2fffea7e1fc
  | 2, 0 => 0xde003ff1540782d03c1581e03f2049000ea9507d2483ea281fc44492525fffffa42083ffffe54121c700028b30152d8388641ccf2fffc73eeffafdbfd7eefebfd200480004a140710400aa281f03f3f93f03db9657eeb39d719eff7649090ffd507fa483ffa81ff
  | 2, 1 => 0xe0e38070c64c26892106698831e0e38c73c64cae89254669aa31bbb6dada000005ffffc00001af1f1f7f8c39bbd176feb99775ce2dff83ff15687c2da3c15d1f231f3c73fc3db3717edbb9d65dcf00006c0f0002980014c00066000de003f01540602d0301581803
  | 2, 2 => 0xf21ffc00eabf87d2fc3ea7e1fc000000006a950352481aa280d488924a4affffffffffd0000084ffe49090ffd507ff483ffa81ff213f83f05e3c6738e30be799f3ffffffff956afcadb7e55d7f2b001b6f6f002af800b7c0057e005f441080ffd50376483ffa81de
  | 2, 3 => 0x213f8ff35e3cef38e74be7bbf3211f83805a3c4730e20ba791f21f1c7f8f39b3d976def99677ce88924a4affffffffffd0000084ffe49090ffd507ff483ffa81ff213fe3fc5e3e7738f38be7ddf30d2003fc1500702c0381501c030000036f0000780003c0001e00
  | 2, 4 => 0xf21fff60eabfe7d2ff3ea7f9fc213f83f07ebd677aeb1be799f7000000004a140310400aa280d0e0438c21c64cae80240669aa30f21ffc00eabf8680b43ea7e178e0238c70c60ca688250661a831ffffffffbdfbfdfffffddf7fefffffffff956afcadb7e55d7f2b
  | 2, 5 => 0x30c630008a8002540012a00ffff9090fffd07ffe83fff81ffbbb6dada000005bdf7c00001abdec07c00a1c380c71c3418600c1f1c738c39b35176dab99655cefffffc90ffff87fffc3fffe1ff1fdc738f39f35977daf99e57ce001b636c002a7000b380055c00
  | 2, 6 => 0xf21ffc63eabfafd2fd7ea7ebfce0e18431c64cae89000669aa310de003ff1540782d03c1581e03f21ffc00eabf87d2fc3ea7e1fcffe4909fffd51fff48fffa87fff21c9000eab507d2c83ea681fc0d4003ad154078240281581e02213f83ff5e3c7f38e3cbe79ff3
  | 2, 7 => 0x1524800000084fffffff0ffffe7ffff3ffff9ff657fa7f5ffffff38e33ffffff3001b6f6f002af800b7c0057e00ffffffffdf7effbdf7effffffbf21f9000eabd07d2e83ea781fcff1ffc80fbbf87f6fc3fb7e1fef21ffc00eabf87d2fc3ea7e1fc
  | 2, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff565d7525fffffb52d83fffffdce0e38c738448ac892544492a21f31fff80fabfc7f2fe3fa7f1fefffcf39c956254ad92a55c552bffff93f0956864ada3255d192bffffb7f5ffffffffeb3fffffff
  | 2, 9 => 0xffffffffbdfbfdfffffddf7fefff3ffffcffbff7feffbff7fdfff21ffc00a8bb85d2fc3c8761ecfffff3fcffff77fffbbfffddff09a002da0000002d03c000000320238070460c26082102618831fffdf7bdffffffffdabfffffff44492525fffffb52483ffffed4
  | 2, 10 => 0xffffffffffffffbdf7fffffffbffff93f0fffd67ffeb3fff99ffffffffffffffffffffffffffffffffffffffffffffffffffffffdec07c0f8142988514e4186608f77ffff5fffffffaff3fffffff4de927fffffffa2d03fffffe53fffc9390fff547ffca3ffe91ff
  | 2, 11 => 0xf33ffff0de3ee7b8f72fe7f9fb5f5d77adfffffa2492bfffff5affffffffffffffffffffffffffffff93f0df7c67bde32fff99fbff1fff8c912ad4a4b6a515752a1e00700c2183104618b010440ca0a28852000004892540000021ff5fffadfffffff6febffffffe
  | 2, 12 => 0xffffffffffffffffffffffffff7f7ff7fdffffff7efbbfffffffff1fff8cfbbfd7f6febfb7f5feffffffffffffffffffffffffffd2007c00a08380c21c3400600cffffffff9d7afdbdf7eddf7febff1fff8cb9bbd5f6febd9775eefffcf39cfff757ffdabffed5ff
  | 2, 13 => 0xf65ffd25fffffe80b43fffff78ffffffffffffffffffffffffff3f3ff3fc5f3e773cf3abf7ddfbffffff9cffffd7fffebffff5fffffcf39cbdf355ffdabdde55ef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 365 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 365 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 365 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 365 then wireAt i else 0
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
  | 6 => 111
  | 7 => 579
  | 8 => 518
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x85306de1
  | 6, 0 => 0x99059f569860d00a951fdce394ad24be8ffa129f8c377d688b6f5a7b8709e4608595328a8462caa183510c1b7ef4bc1e7c6b488c75a14cd672ac8024723cc39e7218e23171c0fdb46eadc2756d9857e86c1df2636aebe5e569b8d11665566b856211bdc459dc7d0d5966298353cfd658535aabdf500f7039478913e047571cdb4513f2c443c694e442b61fe84239d1c83cfdaff03bf33cf83b305d4b3a9caae638de0c133339bb642f71d9be2f65aea52da90bdd26ba059f2643b2152595c211251540ed2492db051cf3d3141b699fb01adf24fd13f5d53913d034a80c7a1ccd0b39fd0f0aa64aaa08d0c58a0808b1a804eb2c55035738af026791d901e7c6d7
  | 6, 1 => 0xfe445f51fb88e68af91c27fff626d6d5f5ccfb91f51ee0b1f1002424eb733f74ead5c886eab64c2eea1f7193e7bd566ee6de9edde38f5fd5d883713ed753b9fed2db946dd0edb485cec54f69ce3f13f1cc761ce2cb21e7e3c9a12d9cc9984b1ac8425451c82d4ae6c635b6e2c6307699c5d69b55c37d7643c18e893ec009b375bcc2567bb59a7deab4c423b5b082b590b013fb72ac7093eca2d49919a1d039e39d8eb8249d6c7fa69d24994a9c3663839b1c9c839aef8e7b99a1eade
  | 7, 0 => 0x1935201219011df918b84a501867385017b4472e17aac0af174f322d16d9da4616a045db1677a1761666cf1b166030cc1634d81615ce4e6915670eae148b7a5c13d5607813a9910b130cb9c812a4adf7123acfc012373fbc120d0f3e1193db23115b86231137c7761101aadf101631ce101383e80f6354fd0f3ad1d20f352e630f3385cf0ea52b100e6595c50db22c3a0ce706bd0c51f0e90b4e86960aacf1fd0a8dbed60a8559900a0e1886098bc15f09892a5e097a662109380fd4080d9ecc074f518406477c680635cb10060a6a3f05c9aa8f05adbcb60508f76c0488472a045d2b9c03d149050285c8da0217769f01db182601c0a2e7014f167100fe0bba
  | 7, 1 => 0x2f3605002ea2529b2d4b4a562d3c4e342d0125432cfc46522cc663a72caedf972ca043cc2c76e7bc2c46766c2be875e42ba14e5f2b3f4dca2ae907422aaf75172a52b62929ffda8d295b615628e7344628ba9061285584aa28181b2a27b0a8062795f4ba278a8ea8277ca5ed276c2f1927658a05274327e32689abb725a9658c2543d5b824e08d7224dbb8c024d2d63e23b3352e23a2aace237cdf752304fb0d22ad9193229214d4228d49a22277646122508b8922109022217042062133f628212098c820a5f121200418631f951b0b1eaa42ab1d6f7c091caf01861c9b82401c70dd7c1c1b4f211bfb7b761b57aeb41b4533881acd78dd1a769889196005fc
  | 7, 2 => 0x4a4638e34a1cc89e4989468949632c6448d96bda48a0f85a48471d164763d5124745926946a7880d46a5bd27466e5e9845f0d75245ea104045cebaee4598f8e74594ea5f44e41845449cab7f447f081142e5da05428bfec1421dfd1941ba6c90418a3b5f4128b85840f69d6c3ff50f153f341a963f30f0a73f0ca2f23ea5f0a53e87bd2c3e466f023e4151ca3e06d4c33d306db33cef233b3c7aba583c763adf3c7613233bee5ee53be0edd63b4aeb913b41eb9b3abb8bde3a7bb9cc397f8a9a3976f41c3969f3d6386169bc36e9b4de3675ac15347febe2347ab70e341521d83315346132d58a5b328181fc31e4291430fe9cc530ea050630e893b330166e86
  | 7, 3 => 0x64b2fce36458954e63e0daa363d7187c63a8c23d6349f90962ccf2c4627e3655627dd0fd627367c261b8fef3617e618d60fd27c860f4fd01606293f35f0aed525e91c3d35e7a48b85e542e935dfd2e695d41aa925c7a160f5be1c1aa5ab41cee5aa9b19959775ad4592b844c58ff789358e63e3958b6388d57628f555756bf365738a9f556650c995627727b55e79f9b55d15a34556324d555601229553a35f4543f07e9542b245f53990b0a533f520a526e55635249aa2d5246ebc5516161f9511c35dd510786b5509c515d508cb81250163bdf4f9dc3754f9b58fd4f794c924e350ad14d65dc454d51dbb64cdeec904cb89b3b4bd606374af7ca634abd1714
  | 7, 4 => 0x85d32e13846045eb84288f3783a1def08395fa1282f8317e82bdd06b82649a208250d81881123de1808509f28056f254804fcc118031dae5800163fe7f0d5c5f7eeebb767e2b6b0d7e1a41d17e0913087ddf8e827dbea5f77d84755b7d6d98b07d65015a7d0305217bad60697b6057077b4e07a07b0f8c157a4dbe1a7a38b05678273e627756b3d076a42ad475eb62dc75e9fdec75b65fd3758b4a9b7570c6d2734c64ea73196ec27318b350722f1a60722a6edb71f0a6017168e6707050e3036e37b2066dff6f096ce583776c6c735f6c4a3ae16b9178b06b2975c86adc34cb6a91573a69fa57be69d17f0b6991849b68b92df767e35a9166b227d964e7d4c5
  | 7, 5 => 0xa1b94fa8a13f0550a11d15f3a11191f4a0d8e4b19f9ed0dc9f73db939f6208409f365de99f0120089ec525f09e9ddfd89e2165459df5cf459db7aeba9d693aad9d3f32d69c35c9529ba8a2929b53d81d9b1fd6049ad2950799ffa31e9987e4d79980fa6c987ee8d797acbdb197033c9d966ae86f95d7360a9575994b95738f3a95100f30950e31d494b45690949cb6d3942894c8934059459334d6a19274313991945fd99113a2ba9058f42f9045dc38901c17b58f9cdb348f4736618f0439188e9183138e70a8f48de12f728dc0fb368d44168d8c70764b8ac96ee189b3c79a89a815928955c37589457391881bae0987ef607b87df43fd875bae16872f0a31
  | 7, 6 => 0xbfdddf5fbfb78c9abf9f4a40bf9eb5febf96f89dbf6b8354bf16cc31bdde9a4abda6d551bbe2090bbade83e6baa2c51eb9d1c433b9b383c1b951b987b8c36772b777c4cfb7599c14b73af671b5c72fceb57b861fb4b41887b3f28450b398956eb2b0923cb2754e97b2451aecb1c24a7fb1b5e6b5b14e9730b00e4f49affadb47af2ac814aee51bb2ae996afaae322b3fadf88a58adc0bf04ad3c9579acf9655dac9d4b7eac52b293ab40e85fab392a54ab05ec51aaf7b587a8ed981ba890d603a872fa8ea84df81ca7d4ee21a7d3d57ba7a2c918a7732e94a750c4cfa5e05e28a5d11986a5131d6fa46037bda454e127a36da1b9a30fcefea1ff49c0a1bba7cc
  | 7, 7 => 0xdc185a64dbef145fdbb49797db640746db57d808db2d59dedac79d07da208f12da17b84ad9ec8cf9d98405e5d90dbaecd8c02ba6d8bcdf0bd7a57b10d7992954d74b9fccd747250bd66adc9dd63f6ad4d625efdbd6210114d5d34a53d53a5323d4a27a0dd4a25d6ad42cda16d40d082cd3c8e790d3a96ad8d234f3ead2239776d202a09cd1a91410d02833bacf5840c0ced66d1aceb9b6ddce860bb7ce428ef9cde70b48cd3d5fe9cd221a8ccca371dacb761153c9f1106cc9f06b21c8b49109c7bf2e41c780eba3c76e04fac639282cc55a2346c5321e52c526a1a9c5049210c4aab6ccc45af3f8c18604b2c12ffee5c120a13bc11c134cc07bc497c047c27e
  | 7, 8 => 0xfe8e9fb3fd5d2f32fcef2995fce83ad3fb3c0fc5faa06856f9deadd5f95093e6f8c94348f8c43025f75ce064f72cb833f6934b7bf494334ef477ebd1f4737d4cf2eaf353f264f621f180fe26f12a388cf0b3f493f0771b39f05a6807f008d9a9efc8a02feeb3e26fee232b98ee0badebedb1d2a7ec6d7210ec3446d8ebcdba36eba35667eb4ed34cea86bbddea4dbb54ea2c7e8ae9d2a346e96eb876e969a5c0e83a225fe7bf7392e7aefbcee776ca17e772088ce6750898e5d3c32de580e850e4951a20e3e8e48ce3cd5a8ae2d39074e2989782e270f368e2446f84e11b01c6debbf3e3debad3e1deaecad4de8b973fde4dcd44de1a2cf5dc9f5b07dc3ecb7b
  | 7, 9 => 0xffef333fffd52eb8fecccd56
  | 8, 0 => 0x2406283b2337f35b22a83ace2276c64522643afd216a7a5e20fe59dd20e76f151f7a0c981f1de2f31e6c691a1dedaf2f1d12c60c1c4397801bfa5e071aea0a4d1a69146e1a017ca419cec22119056fde16fa6d0e168f19c1166637bb158378621526407d1472a59a13e03d4013741cbf12afea6011f56dd811337061100673930fd78a7a0fccaf800f3fa5900f0eb80d0e0eabe20dd52f760d1f0d050c773f860bfe0a830b0609310a944c7d0a7c280e0a1fa6d609cffd8209b19a350959750709362f25090539cd0833f081074f616d06313f63053879fc04d9263802c61e3b02aad2c5029f3d0301dbcf08011ae94c00ebb03300e490f200e34df10028e6e6
  | 8, 1 => 0x41bedf38416b83fa41579f7d4127055141082a1641063c8740c7e70740bb7374404bf1993ff68f7c3fa2db913f236fb03ef803273d4653de3d421e443d156d413cecc7523c5548163ab9038339def1f9386f3fd6378e462f37839df3375cae6736b8da2f3674907336703f8935758c3a353ad8eb3517af453380ffa732d3b4783281b02f326090e2321af59831e4c1ee31cd2cc2315b8c3830ef0df92fd2b83c2ee480802ecb0af82e8161812de250752dbc729b2d85324f2c54b4db2c1b908a2b6edaf12b57d14a29d9da5e29c14690299e18fb298a64c92946da27292cd5a028c93b4a281f543527b71d74279ef9052603f20d254a64ef24582c842417f12f
  | 8, 2 => 0x61437d3a611f4c95610435b360de9ed75faa0f485f0070025efc72495ee1b02f5ec4e5225e7a70745e46c38d5d220a4f5ccd19515c2d31435b4e31865b104e755a07587a58d9d41758afec95586cdc5d5709eed657071c3855ca6f1f55b0691a54faa4b653a138d5536d36bc53064a7252f4ce4052c743405288adbf51e8ca4850a5f51e4fd860234fb656414ef8d9b44d1f0d0a4d0926484ca88dbe4c976bcf4b8bd0864b7de2204b68370a4999d4f8493fdda94881287348262bfc479eb2bf4732c7a1467d24f346710d20466ebc014553225e454ab35b4518904744bce07c44a1f912446905d643ce3f714273a13c426ce2424210a9cf41f729fd41dca50e
  | 8, 3 => 0x79eed83c79eac4a479e4cdcf796de2c778bbf1df77cb53567718055977039448769239d876808453767fbeac762e800a7610422375835276757c98e9749a9120748f851c73f5bfea73f2d57473ce2ab673c806ee739aba4d723112c271ed8a3970c409cc709f29e0709007b3706ee542701cc08b6ffb47d66ffad12e6fe72bac6fdeeb236fc605806ecdba586ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6d7021b16be756ea6be59fe46bd100ab6b6945db6a865dcd6a43e06669dfb63469a020e96990f2506905f1de68cac957689a8b93687be4eb6865a012661c891c64fe0ced63e0daa362e4a824623d59bb61ea5a3f619d587e617056346151ec74
  | 8, 4 => 0x9a1ae87b99e605dd99601a5b98a02c33973ed5bb971b78fa971576b396d0746a95f6170295cf9faa95b644f094ba15be92e93b1e925f47ca916cbbed90bff9e990bb5efa904481bd8ed83cbc8dbb17a38d8d8c8c8d7050208d4cfa1f8cbc55858ca08ee28c564a1f8bf9ac1f8bd5dd3d8af104c38a80765f8a5c00318a59084f896c6154890870db8836d176878f7c00878bfb77873abcfc86ca8c498679d8ee85ac8cf98552cf17848e7339847d64f584554d6183f51b858335bccb81c436db80f8674380761e00805cdfa17fd0a08c7f07cb617df89e587d7af2fe7c5b23ec7c29ac4f7bf5a68f7be224367bc5fc4b7ba151157b34b1e67b0689127a73dcc5
  | 8, 5 => 0xbd803bb0bca76cc7bc61b383bc493651bc2f8825bb4b2d4bbaf6b536b917cd8fb8d96746b8c5c946b8a6039ab87c35b6b6c6f64cb54ee1f2b5416367b4bc9425b36f1e86b3491b5db29d1a79b1c03c6db1835a13b0ba412eb07cfb78b074c118aed3962eadb40031ada8e087ad8c860fad5b52d7ad2b887fac905a35ac040c56abd6dc81aaab0016a9dcb0daa9167427a8a06769a7b45779a7a52599a7325707a676e48fa624e046a6132c8fa51d260fa503ab16a4b1058ea390573ea2856c09a2801d8da22ad984a1f93924a0580e3aa01ea3699fdffdca9f7083209ea809f79db428559d88b8ae9d5b548d9c702a6a9c2db8489af4a6149a74c3bf9a24df75
  | 8, 6 => 0xe2699555e052c65fe04b7191dfdc66f4df7e4a35df333469def13f23deea97d0ded08536de2301cddd4e61d9dbe4cf51db9cc1d4db8792ffd9ce1a0cd98aad38d965f631d96314cbd92f797bd8bf007fd8a178c2d85ec19bd7575791d744e4e4d513864bd4a765cad3803890d33ae6d7d12c9509d0c5d5bfcf7e006acf539ec1cf2bfc21cdaa8891cd087d4bcbf8a2e1cb9ed109cb56f0a8cb4cccc0caea6e3dcad798a1ca247a61c9723d2ac88e04d1c8200e9bc8056c20c78ef939c74fc98cc749d4ecc6961c3bc57106b6c4c3a943c28895cfc2838668c25b793ec24a4dcbc23db30dc007f3c7bf932072bf203be4beaa9bedbe447e4cbdadf2e6bd919daa
  | 8, 7 => 0xfcfd74c7fc53be82fbd7cab9fbb7c077fb8c9ad2fb7dff07fad91c3efa8ae9a3fa3b72c5f9cf5244f9305a69f921b10ff7705476f6b1a46cf65a6128f60d202bf589f083f52ca743f4ea3e47f4c26ffbf43ab31cf42190f3f4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf2cdd8a2f2806609f27bd459f2721ab8f1585dc2f11ca230f0cb414af09436cef08bbb4af023cf4beffe5403efced22eef8f5aa1ef83ac5cee7ae469edaebc5ded87fde6ed4cb68ced407379ec4d3744ec02065ceb937f53ea6b2033ea52f08fe9b0e5b2e98d012ee815afe5e7b46f4be7ab016fe7484ecae6c5ad87e646e807e5439b84e4f1973be4ee52bee2b31bb3
  | 8, 8 => 0xffdc5800ff4ee851fea82cddfe4a5a22fe1aa226fdae81a5
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6c56e85b2c2f82f95aa83b7faaa179779a31aba407be7163e7b9511f563e0daa3475dbbe83dd5d1c136c21e2330be6335227957f719d9378512859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x60084200
  | 6, 0 => 0x200803201a310c05880a98060280360953010000040081000002104000064188406c4048c830100000420803101a320c0400001002080060084200000004208036040104c0500c212a602c4068c0301000004208200000210400000010020400000841040000040082654c4300c05800d18860200310c02030018860101848c4300c05086c10a60200000801046218005180b2080310c06304012a60200320c4203
  | 6, 1 => 0x6e100621818000021040190c21926020000080100403084a980800002104100000100200c8310c030100000420800000021040000001082080005408203000004208200000200409900a988602006008420062300641808000020040980c2182602d5310c0301402304a9808000020040800001082001526041301001004a9018000020040800000802000000080102000004008200000210401b8401886020000080102
  | 6, 2 => 0xa9b020980800002004080000108201843210d3010000042080000c831080d88c018a602c43200230100000420800000021040000001082080000084100621804a980b10c0058c042ac4202602d4460d530100000400800008025480c000010020000310c02030000020080000c432080c000010020800000841000000040081310d5320c0588ca9906020000080100000002008231188314c0400001002040000080100
  | 6, 3 => 0x20040800000802000000084100621904a980b10c8058c040000100208c4600c83030000040082000c432080c00001082000000084104000004008137099150c0400000802088036095301
  | 7, 0 => 0x2a0a100800002104000000190206000000000200000000018000a058804000018820600000801020000000001000c430080c00001902060000000000000004008200012320804002008240200000000020000040081800590388040064188402000000000200190621018000000000000000000000000000000001886010180016254804000000000000068c8201001b04a9008000003840c00000802000000000002
  | 7, 1 => 0x50818000002840c0064004402002009520300000400800000000000400001002000000000000000000000000000000008004c180402000280220100000000010000000001000000000080000084100001806210080000000000000000000400350c8201001906210080000000010000900c40200054c0201001004a90080000200408004002c402000000000300000400810000000000c00000000040000080103
  | 7, 2 => 0x188601008000000000000620044020000000000001b020900800c43008040000000000000640a2010000000001000d825480400000000040000000004000006008180000100400000000000000000000000019062100800c430080c000000000200000000040019062100800c430080400000042060000000000000000000100012008804004012a402000008410400000420800000000000000401084020000084104
  | 7, 3 => 0x308180012018804000010020000000000000000000000000c8310804000501c40200320c420100000400810000020040c000018020600068802010000000000000c8018804000000000600360852010000000001001844348040000000008000180a20100000420800000000000000c420240200000c4103000000000100000000008000018820600000801000000000001000d535080400001082000000080103
  | 7, 4 => 0x99150804006218040600000000000000000002000c4300804000000000400460d5201001aa60100800d8104804006421a40200000000000018807100800c803880400641884060000084104000000000100059038804006a9a8402000000000200130209008000000840c00c41aa4020000000000000000708180000100410000901c402000000000200188601008000000001000429084020000000000
  | 7, 5 => 0x10000000000800000000040000000002001000310180012254804000902c402000000000300000420800000000000c0062180402000004010000000000000009903880400c012a40200620d52010018860100800c805880400000000040000000002000144a9008000a058804000000000400000000010002a64100800c531080400c019040200000c410300000000010000020040800c01924020000008103
  | 7, 6 => 0x400820000020040c000c81440200320c0201001000910080000210400000000000000320c4201000000000100002054804006418840200000c810300100641008008020480c000019020600310952010010064101800c40588040064188406000000000000100051008000002040c00c212a40200000000000018860101800c8310804000010020600600d520100100071018000000000c00c021a4020060085201
  | 7, 7 => 0x100000210400000000000200000000010000000000000c430080c00000000040020016203001886010080000210410000019020600000000020000000001000c831080400001002000000000002001006210080000000008000000000400600d52010000042080000c4300804000c8a84020000080103000000000000000000000000010020400611152010000000000000d801880400001082000000000000
  | 7, 8 => 0x1000000000080000008103001886010080000000004006418840200000401000000040080000c43008040000014206000000000200188601008018843480400000000000000000002001906210180000200410006418840200354c82010032a64100800d8254804000018020600000801000002a0710080188314804000018820600300c4201001b0051008009830080c000a80c4020000002103
  | 7, 9 => 0x100000000008000010020400000c010300190649008000000000c0000000000000001610300034641008000000000c00000802080005815201000000000200000000000000000000400354022010018007100800c831080c00001802060025095201000000000100000000010000019020600000000020003440101800002004000000000004000000000000000070818000630080400000000060000040100
  | 7, 10 => 0xc0254804006002c40200621012010000020080000c831080c000000000600320c4201001aa031008000005840c00001082000000000000001880510080000000000000000000800000000000032a401008000023040c000a90040200000000000000000001800c8310804000018020600048c82010000000001000000000080000080200000000000300000050818000000000000090144020000084104
  | 7, 11 => 0x100000200408000010020400058022010000000000000000000000000288206000000000300100421008001a31080400000000040000080103000000000100000210410000000000400000000020000000001000c8434804006418840200000c810300000640818000021040000c018a40200320c42010013207100800c800880400000000040000000002000006208180012310804008c12a402003540e201
  | 7, 12 => 0x13001100800c803880400000000080000000004003086a9008000000840c000000000400000841000000007081800c0304804006c00440200058d520100190031008001903880400001002040000000002001b0209008000000000c00401084060000000000001886010080000000008006018840200320c420100000600818000032040c0000000000000000a103001a864100800c831080400400144060000000001
  | 7, 13 => 0x300641018000000000c0000000002000000000200000000008001502880400c21aa40200000801020000c011008000051040c000a82840200000000000002a209008000032040c00c212a40200354802010002c07100800000000080000000004000000000000000400818018835480400621804020001802201000b20710080000000004004012a40200000c810300130209008000000000800401884060000000002
  | 7, 14 => 0xa208180000000010000001420600000c8103001806210180000000008000000000600000000000002a62100800160088040000000004002640e2010003205100800981048040000080200000000000000000400818001540480400000000000000002103000000000080000000004000a8244020032095201001900b1008000003840c000700440200600c8201000000000000000000000000000c2060000006103
  | 7, 15 => 0x3004a90080000000010000000000800000000020000060081800000000100040014402000001610300000600818000005840c00091804020000000003000000308180000000008004a80440200320c42010002c01100800c8310804000000000000310c02010019062101800c8300804006218040600000000000002a0a1008000002040c00c0212402000180e20100180051008000000000800401904020000000000
  | 7, 16 => 0x31060900800002004000000000008003540a2010000c4a900800060588040000000008000008010400000000008009425480400001082000000080103000000000000000100400000002c20600320c92010000040080000c8310804000010020600654c02010000000001000000000080062180402000000000000000000000000000000800001002040000000004000004008100019038804000001c2060000000002
  | 7, 17 => 0x3207100800000000000000000004006210120100100071008005515080400c21824020000040104001aa6210080000200400004000c4020000000000000004008100000000008000000000400068c020100000000010000005840c000000000800310c0201003088a9008000020040c00c219240200354122010000000000000c43008040000000000002540e2010002c07100800c831080400000000040000000003
  | 7, 18 => 0x20040c004010240200320c4203
  | 8, 0 => 0x20880800000000000000000000000000000300000000010000000000800001802060000016103000002a0808000004840400000000060000000003000000708080000000008000000000200000c81030000000000800000000040000000000000000000000000208808000000000800000000000000000004000000000000000008404000000000600000c410100000808808000000000800000000040000002101
  | 8, 1 => 0x508080000000000000000000800000c8101000006a88080000200404000010020600000000010000064081800000000040000082202000000a1010000060081800003204040000004206000000000100000848808000020040c0000000006000000e101000000000080000038404000000000400000c0101000000308080000300404000002c2020000016103000000308080000000000000000000200000c5101
  | 8, 2 => 0x620808000003840c0000004206000000000300000000010000030040400000a820200000c8101000000108080000058404000000c2060000016101000000000100000000010000002c2020000101101000000000180000300404000000000400000121010000000001800000000080000000006000008110100000000018000000000c00000000060000000003000000b08080000008404000001420200000c8101
  | 8, 3 => 0x18000001840400000000060000000003000006008080000000008000000000400000c9101000000308180000000004000022a20200000c4101000000000100000000000000001c20200000c81030000000000000002004040000000008000008010100000600808000000000c0000182202000000000200000010808000000000800001282020000000002000000000100000008404000002c20600000c4101
  | 8, 4 => 0x100000254404000000420600000d510100000070808000032040c000000000000000000030000005081800000384040000000000000000000200000030808000003840c000002c2060000006101000000000000000000010000000000000000c0101000004a88080000038404000000000600000000020000003081800003204040000108202000000210100000000018000031440400001802020000000001
  | 8, 5 => 0xb08080000000010000018820600001051010000001081800002004040000100202000000000300000808808000000000c000002c206000001610100000070808000000001000001902020000016101000006208180000038404000002420200000021010000001080800000000000000000000000008010300000030808000000000c0000000006000000000200000050808000021440400000142060000000003
  | 8, 6 => 0x8000000000000001002020000000001000000b08080000008404000001420200000d410100000070808000015040c0000000006000008010300000050808000032040400000000000000000000000000000180000018404000000000200000000030000040080800000000040000190202000000e103000000000180000000004000002c2020000006103000000000000000000004000018820200000c8101
  | 8, 7 => 0x1800003044040000188202000000a10100000000008000000000800000aa2020000081101000000000000000300404000000000000000c01010000007081800000000080000014202000000000400000000010000000000000000042020000014101000000508180000048404000000c20600000c81010000000001800000184040000000006000008010100000000010000000000400000000040000014101
  | 8, 8 => 0x400818000000000c0000188202000001510100000000000000002840c00000000040000006101000000a8808000000840400000042020000000002000000708080000000000000002c202000000000000000000018000001840400000000020000040101000002008080000000008000000000000000c4101000004008080000000004000002c20600000c810100000000018000000001000000042020000000003
  | 8, 9 => 0xb0808000001840400001002060000101101000000b08080000434404000000c202000000000200000070808000000000400001882060000000004000000000100000000010000001c202000008010100000640808000005840400000000000000000000000000308080000000004000000000400000000020000000000800000000080000000006000001610300000208808000000000c0000000004000000e101
  | 8, 10 => 0x62081800004144040000000008000001210100000620808000004840400001002020000016101000006408080000320404000002420200000c010100000640818000030040c000000000000000000030000000000000003544040000014202000000a101000000b08080000048404000002a2020000000000000006008180000018404000001420600000000030000000000000000384040000000002000000a101
  | 8, 11 => 0x4000001c2060000000001000006208080000320404000001420600000021010000000000000000084040000000006000000000000000000008000000000c0000000006000008010100000090808000035440400000000000000000002000000000080000058404000010020600000c41010000062080800000284040000100202000000000200000000010000000000800000142020000000004
  | 8, 12 => 0x70808000032040c000000c202000000000000000030808000000000c000000c202000000a10300000000010000000000c0000188206000008410100000620808000004840400000142020000000001000000000180000000008000000000400001151010000000000800000084040000000006000000a10100000000000000030040400000000000000000002000000000100000200404000000000800000c0101
  | 8, 13 => 0x200000050404000000420600000000010000000001800000284040000000004000001210100000648808000000000400000000020000080103000004a880800003204040000000006000000000200000620818000030040c00000142020000000003000000000180000000000000022a202000008510100000640808000032040c000000000000000c0103000000000180000310404000001c2020000000002
  | 8, 14 => 0x80000000000000000000600000000030000000001000000000080000190202000000a10100000420808000030040c000018820600000c4101000006408080000000010000000c20200000c0101000000908080000000000000000000400000000020000000001800000384040000100202000000210100000620808000000840c0000100202000000a101000000b08080000058404000002420200000c0101
  | 8, 15 => 0x2a8808000025440400000aa20200000000030000064080800000000080000000000000000000000000030808000001840c0000000008000008010300000868808000003840c00000000060000000000000000908080000054404000002420200000c4101000004a08080000300404000000000400000021010000000001000000000000000212202000000610300000400808000030040400001002020000002103
  | 8, 16 => 0x1802020000000003000006a08080000310404000001c202000000e103
  | 9, 0 => 0x100000000008000000000c0000000002000000000300000000008000000000400000000020000000003000000000180000000004000000000200000000010000000000800000000040000000002000000000100000000018000000000400000000060000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 230 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 230 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 948 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 948 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 593 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 593 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938369032186027028441464832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101125__k11_aux

theorem PEqualNP.Outside.V_meta_101125__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938369032186027028441464832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938369032186027028441464832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101125__k11_aux.upper, PEqualNP.Outside.V_meta_101125__k11_aux.lower⟩
