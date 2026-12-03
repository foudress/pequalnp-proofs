import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131896__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c30300c0c
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xeeeeeeee44444444eeeeeeee44444444eeeeeeee44444444eeeeeeee44444444
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0cfcfcfcfc0c0c0c0c
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1010040410100404101004041010040410100404101004041010040410100404
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xfefefefe04040404fefefefe04040404fefefefe04040404fefefefe04040404
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xeeee000044440000eeee000044440000eeee000044440000eeee00004444
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5050fafa505000005050fafa505000005050fafa505000005050fafa50500000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3030fcfc30300c0c3030fcfc30300c0c3030fcfc30300c0c3030fcfc30300c0c
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1010fefe101004041010fefe101004041010fefe101004041010fefe10100404
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1110fffe111004041110fffe111004041110fffe111004041110fffe11100404
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (18, 2), (4, 20), (16, 20), (22, 20)]
def r1sG : List Nat := [0, 6, 18, 4, 16, 22]
def r2sG : List Nat := [2, 2, 2, 20, 20, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284114321922]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd16e99301ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110011a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x270d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19ab4995
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38e381c7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 2), (1, 33), (3, 2), (3, 35), (32, 33), (32, 34)]
def r1sG : List Nat := [0, 1, 3, 3, 32, 32]
def r2sG : List Nat := [2, 33, 2, 35, 33, 34]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470248450]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3030e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

def isoMv_38 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 2), (3, 2), (6, 2), (18, 2), (4, 20), (16, 20), (21, 20), (22, 20)]
def r1sG : List Nat := [0, 3, 6, 18, 4, 16, 21, 22]
def r2sG : List Nat := [2, 2, 2, 2, 20, 20, 20, 20]
def mpG : Nat := 0xff
def pool6G : List Nat := [24284098728962]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4b38450
  | 4, 0 => 0xb2682dc46784440e5ebf1d74319304d217eb013413e0678d0226271e
  | 5, 0 => 0xd0b7ba92a7c90e059b50d43d89d416e16de027f764332150435130c2155da402
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0f000f0000fff000f0cc00ccff0000fc00fcea00ea
  | 0, 1 => 0xff00ccfc00f0ff00f0f00000f000c0330033c000c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2d374cb3742a37447954218743765424034
  | 5, 0, 0 => 0xc2437502479424379524b375243755e24375043754243875
  | 6, 0, 0 => 0x24374
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x422b17d48ee8dec6
  | 0, 1 => 0xeedcfcc0c47184
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff00ff0ff00
  | 0, 1 => 0xfff0f0f0f0f000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 9
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe34d4612b98739f5816a0b3b7638776c70738e5f58b953cb34f0be6215d23ab011c09a29
  | 5, 0 => 0xe75ece4eceef5cfec2772336b98739f5b9049c2f87f6a35c521f5dd5279066a01475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61002100a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd724
  | 5, 0 => 0x3ffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_38

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (1, 33), (3, 2), (18, 2), (3, 35), (32, 33), (32, 34), (49, 33), (50, 34), (51, 35)]
def r1sG : List Nat := [0, 1, 3, 18, 3, 32, 32, 49, 50, 51]
def r2sG : List Nat := [2, 33, 2, 2, 35, 33, 34, 33, 34, 35]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbda296ecc3cd03ac3ccb8c49e9958d123682363
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000fe000e000e000ea000a000a000a3000300030003f000f00000000f0000000f0000c000c000c000c5000500050005
  | 0, 1 => 0xa000a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2158421574326543254432104
  | 5, 0, 0 => 0x32154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7f9ea58e3f8388c7169
  | 0, 1 => 0x280
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x37ffac8a2fc800d754d
  | 0, 1 => 0x2b2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbba845a35da721134213af5929c5ac2a0dda68c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 33), (4, 20), (4, 36), (5, 37), (16, 20), (21, 20), (32, 33), (32, 36), (49, 33), (53, 37), (48, 52), (53, 52)]
def r1sG : List Nat := [1, 4, 4, 5, 16, 21, 32, 32, 49, 53, 48, 53]
def r2sG : List Nat := [33, 20, 36, 37, 20, 20, 33, 36, 33, 37, 52, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502640047124]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x77ec0a57531db19e4b506e332f4ed8fc
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300000033c000c000c000c00000000330033cc00cc000000033000000330000c800c800c800ca2002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x74646a8454446884
  | 5, 0, 0 => 0x6a84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcfa2e03ffc0f30b2fb29
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cdebe032fcdc32fff349
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (6, 2), (18, 2), (4, 20), (4, 36), (6, 38), (16, 20), (22, 20), (32, 34), (32, 36), (50, 34), (54, 38), (48, 52), (54, 52)]
def r1sG : List Nat := [0, 6, 18, 4, 4, 6, 16, 22, 32, 32, 50, 54, 48, 54]
def r2sG : List Nat := [2, 2, 2, 20, 36, 38, 20, 20, 34, 36, 34, 38, 52, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606462235138]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 10
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9d5afa4ded8652ba3d5e392a0ba4f21813190c9804afdb7580e184240b6416b3fcfae5915e9732b
  | 5, 0 => 0xff2f4bbff5222b96e8206d5cd27dd8cdd19745bb9f7c71e19f2d00d6359d7af4165a03e50784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa000110011001100110280028002800280005500000055aa00aa0000000154000001540002a002a002a002a40004000400040
  | 0, 1 => 0x154011001540112a8028002a802800000000000055a000a000a00001400140014001408800880088008d5005500050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x82a642a6c4329542ab6472a943a94482654726543654432104
  | 5, 0, 0 => 0x32a65503265432a605072a6403a644321a653e2a65032a9432a6953d2a65
  | 6, 0, 0 => 0x32a64
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff12ca65d1433bfc03cc4b2fa8a2
  | 0, 1 => 0x3ce6f3f803ba2028ba4d67f45
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe0d27141cf37fcc30c8fffc820
  | 0, 1 => 0x3defebe0007ebe3af8cb63f37
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 15
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd7caa52e5cc79c8c9e3a111c3bbf3bebd9da28886e9c2f87fec2af27d22532a6182df8b59976d4f516f36103d61d5282d33b6432107902d1d2b5b90
  | 5, 0 => 0xe1d84caccf0cd7f9b2cf278fa56c3aed9f5e47599ac8fd7986e9c2f885bd89af5d3dccc23870716c1198c2390ee9ea8c0b24ce3b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2101a101000161010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc3112318088
  | 5, 0 => 0x2092092092
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 33), (3, 2), (6, 2), (18, 2), (3, 35), (4, 20), (4, 36), (5, 37), (6, 38), (7, 39), (16, 20), (21, 20), (22, 20), (32, 33), (32, 34), (32, 36), (49, 33), (50, 34), (51, 35), (53, 37), (54, 38), (55, 39), (48, 52), (53, 52), (54, 52)]
def r1sG : List Nat := [0, 1, 3, 6, 18, 3, 4, 4, 5, 6, 7, 16, 21, 22, 32, 32, 32, 49, 50, 51, 53, 54, 55, 48, 53, 54]
def r2sG : List Nat := [2, 33, 2, 2, 2, 35, 20, 36, 37, 38, 39, 20, 20, 20, 33, 34, 36, 33, 34, 35, 37, 38, 39, 52, 52, 52]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [60710285607426]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 232
  | 5 => 1142
  | 6 => 1360
  | 7 => 345
  | 8 => 25
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x971c7f5c62c6e7c1
  | 4, 0 => 0x4aa4eec549e25ff84965f2054933fd83482120cf471a905246b8f85a467a26fe456e9fa9452741e0437b3df84253ee423e7464c33da19f0938f94002359585a334fd903933bbe6ac33aa7a3333a3aaec32f66e2f30699e592c9b0ce12aba517b29c18d3829b3233e25bde68724e4bf202416ca82231377e72151af6a204a812d200fec181e1a12401da7fb701c00e9fb1a58a9d719aad5d6196d527e18461f8b1810e8c7172e2fb916cfb17414d7bffb143f595f133c0b571308dce81248ea181112aa1510daf0220f28d7e00bf5d4ff09bd5b6908f8bf71082edf4207724e11063122bd055c6cbe0439140403b449d0032c150101e64c4a01babe48008c6b09
  | 4, 1 => 0x8c186cb58bbd9ba48b4aaec28b1e23e28a840121881066cc84621b7d8447bff3826550f3818cbfa1812b77067ec5a9ad7de2696d7d4d89347aa4dc4179a89ed678241d90773569e875fb69fe756de627754394be7525273574af600573c8fc7c733a53d371e830e971cd133e71965fe6717254ed70c513be709b00f86f17b06f6e111ff26df541c86daf87fa6da21f9a6a81fe7d687f8ed866981731648d2d8f647465f26460038a62e4a3526242a98961811fac5ff433895fcbeff55d3c3d305cf42de45b624e6d5b248b7e59e73b4b58cdf528586ce49a56a026415308169f52bca07351f9ac5c4ea02c034e3e14ad4d3784304ce3e0094cbf69e04adf3116
  | 4, 2 => 0xc4715096c2fa1579c25f3067c006089fbe5f2f9bbe5e3eb0bb892f17bb815cd5ba22340db9917368b8d70683b8ced6f1b89a809db84bd55bb69d668eb48d1bc2b3827ca6b2ac605cb28765d7b17a90c1b16e2ea7b10930c1b0b991fcb05885f2ae655d2cae1882a7ad5b9aedacf5a37dac1b6898ab4b05d9ab0d1486a9bc8de8a726865aa724cd1da6f7feeea68583cfa6379406a4afe096a2b1358aa268e79ca22079b7a122011ea0f82218a0e9931da04944e29fd1cedb9ec1c0559c0385d99be7b2099a0997109970fae6995fa089986159df97e35a209767af1096f5224f929ae3c891b8c6f5907df8089031b9618fa8f23c8d84e0f98c78d8808c5ea4db
  | 4, 3 => 0xfdd3deecfb97e337f5e750a9f10aa001efeabf38ef6deaeaedbf9a9aec7ab4d2ec52126bec124d48e935fc15e7014cfce6f03543e64ef166e456f889e2daae0ee2a94f71e247b779df28574fdedfd63ade8fc1c8dcbdba30dadaa784d8d25f58d4f676a9d2c77c28d078278acf69bd47cd7c136fccf380aacbd546f5c90a1613c8978952c85c9c72c7e4209ec7a2d5a5c6856923c59d82c8c56d4e23c5397a50
  | 5, 0 => 0xc5463e10c23b1dc0c09a15c0bf92fb80b653d330b4451b00b3ec5960aea646f0aa8d4e70a97bf770a8d7a040a14fe9809c49f0a09bfd16509893c6c097593bf0965a4d8094aeb03094aae21092782e2092539e808aee61e08a4546208905de4083b913108215d8c07d2733107c2f8bf07bbb68507a9aca20713b0ab063a06b405a2d6c2057e4cc3055471ea054bac58052c4fa605013c6f04ddd78504bf569804bddfaa04ad8a4d0458a9520430fe2e043006eb04031c6b03f041c803ce6b8903b9572003a2dd87037e41fd0359ba5e030dc72602b483a90275ef77015a5146013ea0c201364ca301359a4a011942ab0040e9410026b59c001f062e001d12d6
  | 5, 1 => 0x1c508e2e1c00e9fb1bf7549f1be5fa421b3c7fb01b395d7e1ae4044e1ac1212a1abaa9cd1a2e6ad619c3b4e619b529641988d6a518fff75418f818da18d91a7218ad18d118a9f69f186ee8d5186a5f891843fad11829ea51179349911765a22316e04d3516bbc44316a5afd2166401321571dced1557a94815464eeb152ad2dd151884a61503e2b214495b6513ccac17137b52ef136be2c712ad306012891dc71251f4f7123dc87611a5295010eb354710d31e0a10c5c8c51088bbf4101966e50ff8daf80fed24190fdad2740f41548e0f109d2b0eee93f00e914ffd0e483a6e0e118c130deceadf0dafb8390da2e4660d88cdef0d378aea0c9937f80c8ccfdc
  | 5, 2 => 0x280155e127463116273fcfab273cb26927325a62272bfd712718190e2713a2762706cc6026dcea7526d503bf26bad01a26b50ead26a975bd268ef87225a029d524b068cc247136552466f1c5245fdbf8245fd5f32419b5ae2412e8ae23ff1ce823b947ef239fd31f239fb834238e0b5b2306d6c222fd62a122eca31d22c5f8c722a5ecc1229db8c222673a852266a46d224939692240046d222f28e921d78ae6219b4fe92151af6a2133854e20bb106720963399204f4aa020109f011fcbf7411fc4b5071faec3f91f6e717c1f5042911e9374ee1dbe6ea21d9d4eaa1d3a613e1d354e281d1222e91d0916841cf7ef441ced287f1cbdd1b51ca904e91c9d4957
  | 5, 3 => 0x37e8699437d8a0af37d6e06d37ce35ef3786ebd0377f4b94370f56cd365ea1ac3633d970362b80bf35f806c034da291534a647d9345e3637342bf12f33dede7b33a14e7d333eddde331f35713282ed61327086ba3235553631f9adf731cecf58319f64873188ca56317b1fd5315b1bd0314cef5d311dc2d030e218f430a871bc307a5796306eaaec2f271fb72f1ce1e52f0cec122f0c24392ef654832ebe01b72eada5f42e7df26f2e30eb002e301a6f2d5dc5342d43918f2d3366fc2d1615bd2ccba53d2ccb375f2c7d70e02c74dc632c1d4ddf2becb7ef2ae6d1682a996d272a3ec35b2a2e99db2a26de9829fad57628f8bb1c28efd80828aaac6628662d47
  | 5, 4 => 0x46b4da2f469aa68a4691ec3346356c68462de3bb46273ff5460c2d6145f65c61458c5278458a048e44b12fec448ebfcb447f8798447901614456728d444ae6c744145ca943d906a3439f948943901ca3432894dd42fad3d2423580ed417df22a40f0a19840ee2fc340d1059d40b6d1f8405378e240205d033f72c2023f588e5d3f16b70d3ee0342d3e43acd53e22af423dad35643d9bdb073cf387203cc2b3a03ca5cb253c8b97803c50cd4e3c21627d3b98c9093b28b7703b169d783a87013b3a6272673a23f9833a1afada39792077394884973940c924392fa3ea38f213ec388fbfc7384820d6383a38a738304255382e564d382875ad3821bd8337ede098
  | 5, 5 => 0x59c6c8c359beefa259a4bbfd58fe2f2858b3573b5893c1815871af75577a4fb2574ec1b056c11d3f567f6c715652594356086d0955815ed355439fb1547f715754090b7053c1c6ff53a6aecc5382434f53059e6652d3e0d352b33368520907fc51739470516c90f550d734824f557f704f5445214f15a2434e6810cc4e0421504deaae534de7ea154dc0b3734d9525714d73ccdc4d737a234d31b96d4ccc0e8f4c1757424bd3d0e74b99db2c4b886eb34b819f6c4b31d3e24ac1a1bb4aab5cfa4a9129554a7fcef84a7571724a04ba0149a8e709493fc9094930257248d2fd454848d63e47deeaae47d28e1b4785ce674777ae66473c0e7846de062146b583e6
  | 5, 6 => 0x69f5c39469f09d5769d7a0dc69c7a9b969a5680a699a280e696bfeda69530152692c108d68ce289c68745d4c677079be675646196753bbf76706b88966f76d7f6685d25f65ce34e3651578b0649d1d2a64898d0b646f5966645dff09640f533463db5977639db8dc638a9dee63388cf76326d207631d86d8630b6fa662be6a7d6293bb106238c95761c0547861629a8c6143ed346111f2036110a2ee601cc0ba60035cc95fdd6dda5f1eed5b5f1812e85f14eee85ef884d25eac41c25e73940a5e5960655e3446b35db2239b5d2a69105d0536605ca70fb65c64e9a85c1ff54d5bc526255b5932785b13cf6a5b08c6b15ae89f2d5ae397a35a90ac2b59e668eb
  | 5, 7 => 0x7985768c7979722d796b42e7795f142c7952c1cc7930f733792e6d1178ddf0f378cf934c78783931784803297834f57777f9f33b777ae631761ad07176068cc675f5f29875f1ce5e75d7a3bb75aac9d47560d3327558e816754474e874d7b50174d3674b740bb38c74054e2a73fd2cb673e2f91173bf96a57392d142738297cf73713d727352d6cc728903af7244006c71ff096c71e6e32b70be0ae8704db64e6febbd456f21d5de6f0c335a6eb404056eb3399f6e91512a6e64171f6e51b5346e12b5f46df65fbb6dda22f36d8f5c046d69b5076d50257e6d46acd66c9200516c6de03a6c3e07ef6bfb65b96b21e8f46b213acd6a3d32456a1652e36a126b0e
  | 5, 8 => 0x8821d374881f963587fdcf2087fd8aef87ecf5ca87cd991887ca2d5a86f9f2c4867f324485ef147285af109885863a408580141a852d7d6f84edff1f845c07ba844ed46f83fb9ab883ba8c1d839088578387267a82b6a4b1825ff2fd8220a1fd81f3ddd681e542a581dd96c781ba76bb818fb4bc80dcf88b80d998088088f507805d8358803577da802494947fd110d57fcaef977f803f307ec848577e9d57507e952d0f7e760bb17db7cbe47d9d983f7d7716ee7d288d637d0b4cea7cab59ec7ca2ac497c5b283e7c525a727c3df80a7c2f4f147bfd344e7ba3a9767b3e91f37b1931b67afefe117ae141a27ab66c257a895a1a7a2774427996024d798e3150
  | 5, 9 => 0x96f8e79096ae7c94964141949628784b95c05ded95bacf099548cb5594b9298a946426c0945350bb944672c2933d53839334978f9330d477930f9c2b9302a4f892fe340c927c1be6927b5cec92773b349207138091d39ff591b8c6f591883846917973c59155c4f19106c92f90dbf3b2903774f0901d414b900bbb8d900212108ff187e88fe7d4558fd216298fccc8b28fb2950d8f6aecec8f135e688ed2afbf8ecbca5f8e9f140f8e891ecd8e61eadf8e55ec9c8e365cdd8dfeca9e8d3dbb398d3d61d38d232e2e8c4d4a7e8bfef7dc8ba6f0fc8b89ddf38b45f4018ac429f28a68b9ae8a5cfff789b4fa1d897ebd05895ef1428927a92b88a3083e8878f578
  | 5, 10 => 0xa545d145a51093c9a4df3760a4ae5b84a49427dfa46c47dba456cd00a44b334da43c995ba4251f98a41c9461a407e152a3edaf00a39d3514a32623f2a303d737a2898440a261f5a1a2247f69a1e27b2fa1cfece3a17d3f73a0980508a0810e9fa076e7ada04f2feda04e2c52a04b59aba002be219f8e71f19f6ec8d19f57b1049f3e92c99f351da09eb851f69e923bdc9e8743b49e17f2799e11d2169e0f96269dff16699ded8b6a9dd721f69c25b4739bd8b60a9b9db4099b93c4739b0ba8fb9a67cd129a6173ba9a34930399dedc2899cd1c06995fa089995ae33d98b85ad39858724c980aca3297f6caf097e7985d97a52c249767af109720a3b29702fbed
  | 5, 11 => 0xb46e0d5bb453839db3f51e77b3cbcb97b3adb1e5b380c343b3799bdbb338e395b2f3ee50b29c7870b238dfa3b217baefb1f5e9b7b1ad6dabb187667bb15e07c4b14eef66b13d9509b100050bb0c7181bb0528363b03f4e5fb0269c80b0144ee1aff8d6ceaf95f0a6af2aa59eaf1625d5ad9d8868ad840f36ad75a995ad3bbddead3ab699ad0b8236acf56b2eacc8280aac647925ac550b11ac39e24eabe8dbf3ab4b1a33ab30e68eaacd57a1aaa78ca9aa78d848aa389771a9c24977a996bb75a97cabdea9592b77a912bb3ea8f68303a7cfcbd7a78d5069a786e6bca747ea8ba701256aa6ee8e58a6b24ff2a68fd0d4a6478547a5cde6aea57c9232a562d579
  | 5, 12 => 0xc0598a60c049c896c03a2fb7c029af77bfbfc57dbfbde2bcbfbc96fbbfb172b0bfaeea73bfa591d8bf99e4d0bf94377bbf93bf86bf68ce2ebf50baacbf4007e0bf047adabef55d47be9cf86fbe7e4100be158886be13bd72be124446bded0bd6bcdf74a0bc8dd516bc11ab38bc04a8adbbeac562bb9c2bb1bb892f17baf32ef4bac70246baa83746ba8f2a0aba7ee5c3ba6c71beba523daeba46dc1cba276417b96b1ef6b95990b2b9231402b91885aeb9038b26b8e1f6beb87ec7e6b85c8215b803cd7fb7d28352b7afc35bb7a2c700b789eaf0b6e77a72b69fb4d5b6742447b637580cb63142bfb5ffd0b2b5cd1b36b537573db52cec7db4be09eab4a2ede5
  | 5, 13 => 0xce9fb13dce7b5b0ece3a3884cde51df8cdb3d34bcd7473f4cd52e39fcd52dc91cd3e14e7cc6b1042cc186e1ecb89c1c5cb75abcccb7446b7cb607126cb3810d0cb30c45ecb05365ccab821bbca887574ca6ed9c3ca655a57ca1aa604ca179513c9b17107c99f2368c9588541c9158a3ac90a1613c8e72541c8a8a9f1c897867cc8864b76c835dd7cc80ef9bdc804b314c763708fc75d360cc6f42f42c66cc358c65c4252c64c05ccc64351acc61bab4bc5d4d7d1c5baa42cc5b12b59c545754fc4e3dd57c4cab3c7c4bb3e3cc48128c2c46195c7c41c9f2ec3f95d18c3c4234ac2f96d52c2eb0906c2de7252c2bca7b9c1b8007fc1aaed74c13cc587c0b5bd0e
  | 5, 14 => 0xdd31f59ddd28c92ddd176ed0dce5d9d1dcc2c6c3dc87b25ddc8441d9dc675f07dc56b7d8dc0f0415dbdce4b3dbb816f3dadba4b6da736c62da25e20cd9fdf6b1d9f03de2d9a54433d96a4ea6d9614e05d8f3a2b5d8a6523fd878d79cd877f050d85376aad822a845d79ec127d7948facd7920e40d7807be4d70f606cd70ade81d63d241bd58ca0f8d4eafabbd4330bcdd40f7c5dd3fc800ad3ee6c92d3dd1235d392b199d3882107d3787df4d36bce6dd369a426d3327c9dd3299399d264cc48d1b7edb7d1b12a98d1a52524d16f67e8d165f9d6d0b4fb03d0accb71d09f753ad0854195d07a9d68d073e738d03a1aebcfe69b1bcfd56569cfbc1746cf59ad00
  | 5, 15 => 0xead2e11feac57b05ea687378ea544c11e9f78b49e9f0b6dfe9ae18dae98cff1de97fed63e97542cde915c174e914ae55e87ff15be82be82ee7bd7b36e7a34791e7547a22e747b1c7e72d0c3fe6ff487be6923e4fe68ac71be63a14e9e6138915e5d560fce5c87c0ce5abea7ce58196fae554d31de54ddfc8e5445540e53dd237e512dd76e4e2d956e4c19a2fe403e3fee3d90cbde3ccea85e3b33b75e358711ee2febe19e22d3437e1c0b203e1b6385ae199ce44e14b6a62e0cc691fe0c05960e0919bf9e08d7ff7e01d210be019a3a2dfc2151edfa67fd2df36fecbdf1bebb3df0c2df2dec3461dde9b53c0de1c2a45ddec6a4eddeb2bf9dd720834dd42fcd2
  | 5, 16 => 0xf626a3ccf617d43ef61286e4f606b173f5a6b9b7f59ffa23f548cccdf5193e09f505e37ef4f46619f4bd65e7f4705d89f4264efbf3b18849f3803728f3660383f34d1df1f2e165edf2dc9a54f2c17ca9f2750288f2321dd9f21e5e84f141af9ff12995aef113928df11135a4f0ed7348f0d33fa3f0ce2d5df095b308f095870bf033ff8af0320eafefe9bd95efa2b6faef430381ef28cfdcef17757fee9caf2bee663827ee5e0c69ee43d8c4ee0f2eacedcaba3bed66d935ed2d4341ecd46b29ecbd5124ecaf322deca25a23ec91e6c9ec808c6cec68f32bec35571fec0d484cebe92917ebc0c44ceb7667e8eb36bde7eb2843f4eb0e104feafcb5f2eae43bff
  | 5, 17 => 0xffc95ef9ffbc97d7ffb99579ff9ce1dfff6f5384ff420dd6ff3b4901fef3a3e4fedf417cfeb8b165fea58e6bfe9e7dc0fddfdb65fd8eed26fd77fecdfd465b3afcfba05dfcbb36f2fc8d8ffbfc226afcfc15b452fbf8cd72fbc9b666fbc3ad95fb8de798fb7103d5fb4933fffabd77f4fa9a7281fa9289ddfa8743f1f9fe291cf9d27804f99fa3f9f96cc12ff968e0cbf94d3f61f9026004f8d567a1f8cc24ebf8a73b1df8969645f827ecbef7d383d3f7ba9cebf767a416f7431125f728dd80f6bdcabaf69ba2a1f67c9d64f66db648f6624f92f660e017
  | 6, 0 => 0xb6b61cb0b6366ed0b5d23190a535aad0a52f7080a387b180a10125909e828880928218b091fa41f08cb67c808b1342308737b8b082d8bcb082783b20811f40a0810032f07d90c7207cf637007c7b2150736b9b60719d3fa0680466a067aa3ab064a7b3206286fec05f512570536c5c3051c921e050b37c104bbf4cb0462aaca03c71d9703c16d5503c11eb90381653403719d4c0318e41c0314b26702f39b3e02d38adc02cefd8702c2307f02bc616302b4c9e202a36f850254a1cc0213e5ff0210372501d0fbc601ceab5f01ce017301af335a01a8644901922b2c018699b0016cdcee016af39d0153374d011056b8010370c600c943e9002d8754001ec2d3
  | 6, 1 => 0x14d961911497127d147cded8146b847b1456cb2d14486ba914405d7b13e5b40613a1a215139b967e138315631368e1be13403cda12f7772312ad306012a3f503129b6c74129ab9811296e2941289c15e127867011247691e124284221208526111e3722f11d48a6611d05d1d11b06c8411a9267b117d9879115bb974112b33e110f1d9f410e0548410d7a64f10c64bf210c292c310c1321d0fd06be30fc7192a0fb31d430fa530fa0f79bc6b0f31ae2c0f06d8af0ef334090e7788f30e4382b00e31cb3e0de625890de4a5f30de13c5e0dd5e3160dc8ad3e0dbbaf710dada9a70d84ae370d6d5d350ccb26cc0c8ccfdc0c6141da0c0b10c60bd14cb50b78981f
  | 6, 2 => 0x21223d39208cda9e204f64662029870b200db0151fddea591f99ab051ef37fd41ef1a52b1e7d6d891e2da31e1e0dac9b1deadfb41dc8d46e1da0351b1d9576d91d5c41431d47d0431d29a0d81cfc4fc41ccd1f751cb70ccf1cb2f15d1c8b7ecd1c882dde1c42d7761c1870671c0ef2ae1be110eb1b9699041b7527211ab9489e1a5d71ed19ff7d22194d91c2194cdbb7193e6ba9192ed0c8192327d0191c954219138eca18f7372b183a90251815f6ca17f654e017cdebd617bf2755179a8c57177ad65f1728f8531720025616eecb7616e33fd01696a5e5167c72401635af2f162d87e5162aa61915bdcfe51592940d151d80a21517936a1508980c15031881
  | 6, 3 => 0x2aa13bac2a4d94e22a48871629ff020229ea2ade29e2e8a429831dd029334d482903c84428dca08c28c26ce728b1128a28a3bd4528923e7628780ad12866b074285f2bc328025d7a27e2f7c327c7d640275381c5273beeb227387e2e272416f4271cfffe26cc8870269ad27f26809eda266f447d26240c7f261b0e952600daf025ef809325c4d8fc259f0716258dacb92571b4e22519735524e7f7a024726a4424325861242d345e2401a65c2398215023920c37237dedab232c00962306d6c222f1183f22ef809922eca31d22db48c022d6e49a22b257692286c9672275b3f722082c8c21ebc50221e568b1218c6e732175780a214399582128df832128a2a1
  | 6, 4 => 0x3a7bad423a177d6d39f7f49139ee06c339e241bd39b45b92398853b53950eb80392fa3ea38f836ea38dcc86a38d2913a389904e7387e545b38758c223874281937bcdb9237a2a98737688db2374df8ff374c65fc36c6ced136c184a1362b53b835cdabfd35cca6fa35b2735534c75437349bc635347b3dd7346e05463464adce33e6787933e33bf833dede7b32798afa3251e721324a608a31e70e693108b84c3103416d30ed40393082f97a301f0f092f8be73b2f713e112ebe41b52e83a4522e6a13002e3f33de2e311c4b2df2fc7d2d6b83d12d08c75d2cf679262cbde1d92c3804e72baaa0972b66a2db2b5eb6ea2b5368772b43082f2b0037c52ae6a52a
  | 6, 5 => 0x46b92040465be6ef4639deba45edcf4345df9860459dead44599d24e4555ff324546c632451f143f44ee119c44a48c88448b57074452d0e343d2dbbd43910b5e436c72034307075d423580ed422a1080420c8e5b41b795f6418c2a6840e78cb640b10066408e4e3b4088a0e6404654283f3c73cd3f1dc42b3f1aa6e93ef60d8e3ec47b763e7ab4773e59069f3deaaa7a3dd076d53dbf1c783d22f5d73d08c2323cfaa5c03cf962723cdf2ecd3cb9d7d73c9d4ee03c4f2ad53c3dd0783c3dca733c2338303c12cec63c09048b3bf7aa2e3bdd11683bd9b31c3bbf7f773b9ca0b13b973c6f3b428e203b4278b23b3ad8373b0a599d3b004c913aa73b443a8d079f
  | 6, 6 => 0x56086d0955e3307255df6426559afae6554fe5375527753854d17ba0544a7dbb5427dc855426e60853ff56fd53a127365382c918535935b35306abf052830b715201ee0351f63a5951deb78d516f06d3510aa6c850f3509f50f0732350df18c650db4b9650c9ced450182d2750025a9b4fe2d2b44f5d40144f4ac8024f3d47dc4eee5d814eed4b4d4ed9d09f4df862af4da67fce4cc417924c991b384c8d7a9a4c843c594c2c7a3b4c09e5af4bdff6e44b0611404aa5547e4a938cd349d7a27749a9e390499d135c498b725249841e57497d59074957664548f91c7f484a934148458b0148034d2847ca086547a8bc1d4750abbd47406f37470d26ec46fad665
  | 6, 7 => 0x637e0c0a63219da262e99f1f62e65f4662cb243d62c90edf629f963b6283f10661e2ae8161aedb276181e962617184f4610e19f260b7cda66068daa85ff00b245feaf7c35fe86d305fc4b3415fc233085fbcdf2e5fb8b8425f8130e85f55a2e65f4f10655f088e455ef74e1c5ee0d3b95e66719f5e5c605d5e4806085df51d215dda433c5dd006335d036d805d035b775ce927d25c19007c5b991b255b08c6b15b06895d5aedabc05aeb2a485ad8c8525ab2975a5a07c9b059d58034599abbaa599405a159852fc0596afc1b5959a1be5957387d58902213582254ed57f54b3b57b8a329577f652857714ac057226b9356d1373c567e5ba7562d80d8561b18f9
  | 6, 8 => 0x6e14a2926db1ba8f6d774c9e6d2194316ce9b0126cb52db76c3e07ef6c2fe09c6bd8a56a6bc74a8a6bb9e4706bb0314e6bae139b6ba305ff6b95fda96b84a34c6b75fff96b698c146b6037cf6b38a7066b2551fe6af9db5a6aebf4b46acbee926a93e0096a67f3ca6a509f886a3336a66a2cca3f6997e1866920519968d50fe068a3782a68645bea682175aa67d8fdd767bd52d96786a7ba678337366753c684673373f0672226256707f28067046a8266efac1a66ebaf6266db712966d58177665eb0ee6642493366323ba2660c3f4265eebbbc65e8603365ce2c8e65b74ec26546e45064bd234c64aa030f649247e26476d7706449b857643343a3640045f9
  | 6, 9 => 0x7d76d1867d6e91107c7b11aa7c5d87ce7c4833747c355e2e7bed47b47bbb19297b8fa49a7b8edbec7b35bdd27b26855a7b04c6877af292877ab17d097a9c5efd7a98e1947a940d647a30a62479b8cc95799ba48879408f0c77e734e477ce5c9077ca88f677a5932a778e804e770c3da977004c9e768e42077652d1bb7651888a764936f176484071763754e575e86a8a753af60b7515dc9974a5f1b474a3bff974898c5474707c59746442a073d19eb473632eb8733c27ce7332d73f72d7a695726ea0ab71d775c4719ce4227182b07d7181e6bb70de270070d3c7d970914bbb6fe503016f8fc4d06f6a38ad6ee957d46eb5a9a06e7e90fd6e2e390b6e21acac
  | 6, 10 => 0x875267df874f45ad8708697086cf395f86912e1f866f45aa864426f985d240f085cdf3a885b5071485b3c0038544b8f7852e19fe84f785d684adc08b846ff4d1844bd4ba840c3d0f83e69d4c83bb0f4a83ac4ac983a931c0837f56e7834bc67482f9174082b6a4b182556829824e4dc1822ab60e821b26c5821aab5981f9508681f4248181d3b81481d39b2881cdc28481c6e48781a4f73c816fdb0c8130f5d2812e6cd5811fdb7681117c4180f1761f80caa66e8063bcef805645aa805251cc8043dcac7fcd1dba7f8193347f7038d77f5605327eede0cc7e7381b17e6c68387e5304bd7e3ca5c97e3ac4a57e3954d47df95a5e7dac29637d88c4b57d81f966
  | 6, 11 => 0x9130b64c90ed446390bbe57390af5f3a907cd9f490712b7390562db19025f7a98f85b9688f7554fa8f6aed788f1cbef18f05f57e8f028b4c8efb87ef8ee8fe808ee1544a8eb3a0f18ea421a48e6caaae8e1534ce8e100f488e01ad318df5dba38de481468de11d3b8dcfc2de8dc6f2988dc4f90e8dbc88488db5983b8d7e17158d38c3fc8d324eec8d181b478cb15bcb8c59a69e8bdb21368bda9d368bc0ed918bb771f78baf03478b9d3e528b3e34d28b0968038b03933a8a3f546e8a3f178c8a2414b58a19a35389d80328899ceb2b8999395789883cf18977d41889565008890c96b788fd2e2288d3b9e4889e160d88742c5b879d8a7b878a2821876f7bb5
  | 6, 12 => 0x9afbd0309ad3e9e69a65459e9a3ee2869a1c1fd199d1d256999e600a996da93c995297e19938643c9931d90f98ced15798c8e6e598b78c88989ee4e4985923c7980e36ad97f73cbf97ec6c1497e7985d9789893997672d9c975e33b09745630396abab5c967b4bd09673218f96352f2095fb9a1a95d00c1895a71ac19595c064957b8cbf95550b6e9519b0739499093e94604c3293fb6a3193e897f693db28ce93d2a7a193a784ab93a195a1938761fc93819df69355b7da93465e62931c867392fa8c9092e058eb92a7c53292674e9a924627539230f6c4921f99c39216c31f920568c291c167c2919f84cf9196c7c49185512a917d255f9173f6cd91593117
  | 6, 13 => 0xa55b5b30a51bafb9a50e1f19a4d9287ea4943c8aa48274c6a46fe289a45b2421a440f97ea42b3efea392222da357d679a33da2d4a2ea9ca4a2cbf451a2a3bc79a28d6e43a253a5c9a23af477a1e42ceca1d03d5aa1c47937a192ee9da133f736a11b9356a1059daba1021d22a0dd3c66a0b91e72a0741e66a05a0de6a028835a9ffd8ab59ff97eb89fcaea4a9f8c3ed99f87de599f5d15779f58c82f9f4dc0ca9f3e948a9ef2cc619eefaa2f9ea719659e8743b49e825a5d9e6f9de19e5d26c49e29b7939dd9a8f69dcc6ec59db23b209d9d6e549d2df0fd9cbe59eb9c2dc6e99c2cc8ef9bb58a959b98809d9b4996429b3d07e69b2825a99b22d4419b1fbb69
  | 6, 14 => 0xb16f77cfb13d9509b11f1b02b0ba74b7b0b3dfd0b047c129b03666ccafd380a4afb26b22af87fcdfaf4aec8aaf42edcbae27d067adff1cf5ad1d5fc0ad02d6c3ace8a31eacd132e9acaef924ac7656afac56d4c3ac246742ab88aa31ab6e768caaf61c5caab19eeaaa7818eaaa552fb4aa4c037aaa445c05aa42bc57aa20f1beaa0168e2a9e75359a9c24977a9a815d2a996bb75a95a5fd1a94abf2fa901ab3ba8d2894da8cd4cbfa8b855a8a8a6fb4ba899c7efa890ca05a8865c76a86c28d1a836089ba8311bd4a82b803ca81d3e76a8114c97a7fff23aa7aabd32a790898da748e16ca710d560a6d59163a62c3adea5d61b4ba5cdf790a5bbe7a6a57c9232
  | 6, 15 => 0xbedf19eabedddd35becc82d8be8b537dbe6dc554be5107c9be4b4200be36d424be329ee7be2579c7be0d494dbdcc9f60bd311690bcb044d5bc8c5004bc721c5fbc35ee8cbc2927cdbc1d20dbbbf840b2bb6cb77fbb15718bbb070ef7baecdb52badb80f5bab4b037ba9306c2ba6d89e2ba6778c0ba5e2504b9c06fafb9ade163b984916eb91626eeb911e2b8b8dfe701b85f031fb811e7cab75a200eb757434cb74cbd51b73d0fa7b72842dbb71c8749b6ee254cb627a836b5b89b70b5a15a81b583895db56cd347b5597706b5529fa2b4eba9fcb45ebe6db42f539cb4139edcb3dc500eb364f025b2dd6c68b2c338c3b2744e68b2128783b1bcd0a8b19cdb27
  | 6, 16 => 0xcd9e7363cd5190d0cd21186acd0bc0adccc78c6ccc9bfe6acc8b13bacc80e265cc38d61ecc1ea279cbd81b37cbd03ecbcbcfb81ecbb60b26cb7efe93cac213c4ca805c24ca0b0550c9c5fa94c9a42ffbc93d3fa9c8e6da34c8d35419c86c17d1c84ec59fc83077e3c7342820c729d5d3c719f47bc7089a1ec7011277c6f41a55c6b61cd3c65cf3cdc5eb6863c5b1905dc56e2f5ac56203b6c5595988c550e95cc4e976b6c4426da5c417d6cec3a4deb1c399b4f3c362aa04c281578ac275cbc4c26cf1efc2436907c233ca6fc21996cac2083c6dc1e87d72c1dd144ec172d3edc0cddd6ac03d2479bf6b44e9bf51e56abf325c8ebf1b8695bef810dabee62fb7
  | 6, 17 => 0xd9f29893d9f00b22d96cd9c1d8dd238bd8939db0d8756ed8d86d1c1ad84c8d1ad82ae9fbd8114de8d807a3f7d7d9d4add7c6197dd79a8b7bd74e8f35d72b9a76d71dfc60d71166d1d6b6569cd6a9c838d69d97f5d67ddbf9d63baff3d5f1b1f2d5cb0056d5a7f562d4bc7406d4aa516ed49b1837d486296ed477fa28d3f447e4d3ef9fb8d3c8b9e2d3672397d2fd7167d24a663ed1fe8986d1ec1174d18b5db3d166e238d13cc960d12c9684d11262dfd10d0da8d1010882d0f2da03d0e17fa6d0de1865d0bfeb3ed03a7695d0366ee3d00d5001cff81ecfcff31c5ccfe1c1ffcf5406a7cf2ca5f1cf0ace5fcef88e22cedf17bece969519ce65d4aecdfd8a09
  | 6, 18 => 0xe869ec45e7ebd6eae7d6d365e6ff487be6d90888e6c6620ce6c332b8e69f4249e6969534e67da5bde652ab42e6348d33e5c31278e59b5ebbe5918695e5812b16e5798e34e5526874e51df044e51c0967e503bc9fe4f1f552e4d440d0e479f0aae396c85ae3419352e3275fade3160550e2785c45e2516ddbe24cce43e23956eae238569fe2111ffde1d58dfee0e94f7ae0e79b51e0d1d745e090e36de076afc8e00c7c53e0012ed3dfa0ab2ddf41650fdf32cb47de6e3c06de4b912fde4ab7d8de421236de3a36d2de2b20fdddb2cc51dda7d2cfdd9898acdd93fb61dd595313dd2369cfdc34ab12dbe219bbdbdd0898dbc358c1db983b82dabc66d2da48923e
  | 6, 19 => 0xf55745cff50fea1df5001cf7f4f9b795f4ee1cc4f4c59815f4c285dcf4b734dcf465a6ddf43c1d24f3d50f94f3a5d57ef3960b73f37d6d1af36f59e5f2ce1ae3f2be0de9f25160e2f22072bdf20acc41f1b384e5f1ad7cccf1a22a88f19c226ff1130d67f1107970f0f44c6df0afd4c1f095a11cf08446bff0558296f0009cc5efec4d78efe56c8befb1b26aef311113eefb59eaee5e1e72ee40f47fee25ecbeedc0be9ceda3dad9ed8b6db7ed5bdda7ecce13b1ecc8ef3bec5c8e22ec425a7dec310020eb98503deabf4c4eea9d81b5ea964fd2ea84f575ea6e4ecaea541b25ea42c0c8ea359206e9e6352ee975e829e96b603ee968c6b7e95bb484e943ee56
  | 6, 20 => 0xfe3fa6cbfe1d0b97fe180969fdf5d494fdf17d95fdf0402efdd74ff1fdb56cfefd9b3959fd89defcfd3bc33dfd2bd448fd218f98fd1bc6b7fcd1ef96fc46d6fcfbfb31fcfbe2b0e1fbe1d87efbc87d3cfbc0e648fbacb6b4fbaad590fba6b2a3fba42881fb839eeefb7dc385fb5810ecfb36659efb24e870fb23025efb1bddadfad63ee9fa8a6bb8fa48c8bffa488bddfa472b37fa440905f9f810c5f9c3fcb7f9bc4fe7f92ee143f9295ee2f8ee5ca6f8d82f86f8970279f889b3fcf887d832f87cced4f86b7477f7fb158bf7f79822f788f981f75bdc30f6faf631f6f0b6aef6e4279af6cc0d26f6a31e2ef6a13a9df69df518f6553c9df6188efdf61286e4
  | 6, 21 => 0xffd5bb6affce7561ffbd6cdaff9b6fb6ff95ce55ff8f2db9ff813c11ff326ea2ff0f69cffec31a72fead95f5feac354ffea8c4cbfe8e9126fe8d2363fe54db47
  | 7, 0 => 0x2352f7d623415b6d23040d7b2249aae022166f9821ce839f2182bb76216887d120422a351fe4139a1e286fb21db2c3561cd880781c3177671c29bcc41bda94ab1bd8c2d11bc853511b58d5fa19f1da7f19b1e6cb198658c9194ad16e183709d6180b7bd417fcb753166b17e3161751111570480014a6b2341415403f13d1ffbe13c0a56113a671bc12c3ee3b128b312f1249c6e811d6054511927a611171435f110cd5c31085cab81065ccb2105f56e31056e1ad0fa80a5c0e8112ae0e7be9980e2d2d670ccf06a10b63a8f909e256f409c8234f08922b2d0843af180728131f06a9707f059a60b204e4426f046f0bf6029d40ce0211824901e5f44701384617
  | 7, 1 => 0x582448a8568436f9566a03545658a8f754e58f1d53a251f45382c91853206d3252dbc00752830b714f577b814f3d47dc4f2bed7f4e90445f4e45fa3b49a9e39047cf14f847bdbdb24560d26644b1e24244a985df439cd63642c499aa4241a02e42191045416dcc4a40c6c3393f020b743e3416ee3d7cca673d22f5d73d08c2323cf767d53c7becc63c701abe3c61b9213c505ec43baaec0239ccfebc37e28eb7355327d83368b7d333531ba13312632532d7b03e2f7892332f0d06222e5c7c902dfe65a12d73b74a2c3804e72c2660292bff91442b4844bd2afc17e62aa13bac2a4c06a42a2078a22911a7e1286f4102284bd6bb26f831bc25cd91e9236d2b7b
  | 7, 2 => 0x8175d606811e803b80df900d80b3046080acfaac8092c7078086db7780816caa7fbd10297fb17ead7f3410367e586c517e36a1b87df95a5e7dc654b37dac210e7cd87af27cd71a4c7b0cbde97aa7035f79ebcb4579d197a0791a63dc77e734e477cdffa47625fa887594339674e14ff774c71c52744373fa743d6be17325903172908bda7171fa21704b57ba6f8996196edab9be6ed249926ec086196eaf2bbc6e98fec86dc599e96d263ee76ce40a3a6beba39968c866b268111a2b6793abb465e65ebd65b74ec263bdeb6463a47331635fadec63069edd62b8a4db60db8044602887c15f12804e5d7bdf545d5db0445a3bd4ed5a08050059a155e6584fd6aa
  | 7, 3 => 0xaf339d49aecf7acfaeadde77ad08d041ab33ac5aab07f9e6a96ded2ca9108defa890ca05a82ef62ba6bd2373a6a2efcea6919571a633deb9a60ddcc0a57c9232a566d3afa542467ea52812d9a516b87ca3ca28f5a3c9ec13a3b891b6a0dd3c66a0b1ae649c7df8559b872640990c6155976950a6970ccded95f8d0d39599bee09553dd509519b07394777ece942627f4941ee1eb93bb1ec89367956491225c20904b9e868ffb421a8fd40b788fa87d768f1cbef18f028b4c8ef130ef8dfb50e08be3d87c8baf93348b4123388a68fb87895fdb3b87ac81338672ae148603f16f85f29712856379f18555411e8544b8f7853a8cff838c081b82112b268186991e
  | 7, 4 => 0xe91abde0e85e1ba3e847c2ffe7d6134fe5b18cb7e55b1352e540dfade52f8550e2a34922e25e28a0e1f6ec58e1a3ef14e114841cdf7916e7dbfaeb30d8a77292d7c5a0a7d7a7b4ebd70f8264d6949a0bd437aebfd3806238d1cdf8fbd1cd36f1d154f7b2d0edbb6acfe2c6eccc0d481cca81c85bc978fa51c94d6c4fc8be71d0c7af0354c6d401cbc229f7fac220b0d7c1bbf05bc06065eabfb70f65bf98b147bf6f1de2bef1a836beb385e3be98f3a0be4f6e8cbdae4142bd1cf6b4bd073831bc1842cabac38cb1ba81b0f9ba43f2f9ba154586b9c2216cb842626ab7ee5f6eb757434cb73d0fa7b72bb54ab33e5d05b12f08fdb017b92fafec2b2daf45221c
  | 7, 5 => 0xfffe8025ff1c5b1cfea4568cfe7d36c9fd51f139f8c743faf8bef261f7197b69f64c3086f4129f92f3763002f365db08f2afbcc5f208b3b4f0bb180bef090bfdee25ecbeed2c5104ece08e9dec090fb3eb83014deb20c6baeadbf83cea68ecece997e195
  | 8, 0 => 0xfc6186b5f7570b67f150752ed8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d18c58126467d0cec239ccfebc2932dee327b801ee2659db28236d2b7b2352f7d623419d791249c6e811927a610893e0840322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa0000ff000000ff0000fa00000000fa00fa00fa00faee001100ee0011ff00ff00000000fa000500fa0005ee00ee00ee00ee
  | 0, 1 => 0x1100ffff00cc00ff00ccfa00fa00000000ee000000ee0000ff000000ff0000ee000400ee00040f000f000f000fcc003300cc0033
  | 0, 2 => 0xf000f000f0000fcc00cc00cc00ccff00ff00fa000005000500050005f000f000f000f000000000ff00ffff00ff00ff0000fa00fa00fa00ea
  | 0, 3 => 0xff00ff00cc00ccee00ee00ee000011001100110011000000000000ffea00ea00ea00eaab00ab00ab00ab00000000fa00fafa00fa00fa0000
  | 0, 4 => 0x1000100010001050005000500ffff00ff00050005fc00fc00fc00fcee00ee00ee00eaff00fa00ff00fafa000000fa0000ff000100ff0001
  | 0, 5 => 0xff00ff00040004ef00ee00ef00ee000000000f00fffa00fa00fa00c8ff00fa00ff0000ff00ff00f00000ff000000ff00faaa00ff00aa00ff
  | 0, 6 => 0xff000000001500150015001514001400140014fe00fe00fe00fa000000000000fac800c800c800c8fe00fe0000000000003300000033
  | 0, 7 => 0xff00ee00ff00eefe000000fe000003000300030003fb00fb00000000fe00fe00fe0000fe00fe00fe00fe0000fe000000feff00aa00ff00aa
  | 0, 8 => 0x33003300330033ee00fe00ee00fecc00cc00cc0033ff00ff00ff00ccc300c300c300c355005500550055cd00cd00cd00cd00000000ff00fa
  | 0, 9 => 0xff001100ff001111000000110000ea00ea00e800e8ff00ff00000005f0000f00f0000fff00ff00110000ef00ef00ef00efff00ff00ee00ee
  | 0, 10 => 0xfa00fa00c80000fc00fc00fc00f8ee00ae00ee00ae00000000fe00feff00ff00cc0000000005000000fffe00fa00cc0000ff00ff00ff0005
  | 0, 11 => 0xfe00fa00fe00faff000500ff000505000000050000e300e300e300e30000ee000000eeff00ff00010001ef00cc00ef00ccff00ff00ff00ee
  | 0, 12 => 0xc100c100c100c1cd000500cd0005ee00ea00ee00eaee00ee00ea00eaef000500ef0005ff00ff00050000ff00fa00000000af000000af0000
  | 0, 13 => 0x1000500010005fa00fa00f00000cb00cb00cb00cb000000000500ffff00ff00ff00fafa00c800fa00c8eb00eb00eb00ebfa00ea00fa00ea
  | 0, 14 => 0xe100e100e100e1fa00fa00ea0000000000003300ffff00ff00fa00facf00c300cf00c3fc00f800fc00f8af00aa00af00aa00000500000005
  | 0, 15 => 0x4000400040004cc00cc00c000c0e000e000e000e000001100000011fe00fa00ee0000c900c900c900c9ff00ff00ee0000fe00fa00000000
  | 1, 0 => 0x110011ff00ff00aa00aaf000c000f000c0cc000000cc000000000000cc00ffee00ee00ee00aaee00aa00ee00aa00000000050005
  | 1, 1 => 0xaa00aa00bb00bbcc00fc00cc00fcaa00bb00aa00bbf000f000f00000c000c000c000c0fe00f000fe00f0aa00aa00aa00ffcf00cc00cf00cc
  | 1, 2 => 0xff00ff00110011cc00c000cc00c0ff00ff00ff00aa0e000e000e000efb00fb00fb00fbff00ff000f0000c000cc00c000ccaf00af00af00af
  | 1, 3 => 0x5500000055fc00fc00fc00f0cc00cc00cc000000000000330033ff000000ff00035500050055000500000f0000000ff0000000f00000
  | 1, 4 => 0xfc00f000fc00f0ff00ff00330000fe00ee00fe00eeff00ff00f000f0ff00ff00ee00aaf000f000f000c0aa00aa00aa0088ff00f000ff00f0
  | 1, 5 => 0xff00ff00bb00bbfc000000fc0000bb00bb00bb00bbaa00fa00aa00faaa00aa00aa00bb0000fa000000faff00ff00ff00f0aa00aa00a800a8
  | 1, 6 => 0xfa00fa00fa00aaee00e000ee00e0aa00ff00000000ff00ff00fa00aaee00ee00ea00aa100010001000100f000f000f000cff000000f00000
  | 1, 7 => 0xcc00cc00cc00c0f000f000e000e0ae00ae00ae00aeff00e000ff00e0ff00ea00ff00eacd00cc00cd00cccc00cc00cc00fcaa00aa00af00af
  | 1, 8 => 0x550055005500440000ff000000f0ef000f00ef000fcc00cc00c800c832003200320032ff00ff00ea00ea01000f0001000fcf000f00cf000f
  | 1, 9 => 0xff000000cc0000000000000f000fff00ff00fc00cccc00cc00c0000000000000000055f000f000f000e003000f0003000f0000cc000000cc
  | 1, 10 => 0xcc00ff00000000fa00fa00c800c8f000f000c000c0f000f000f000f3fe00fe00fe00f0aa00fa000000001100110011005500000000aa00ff
  | 1, 11 => 0xba00ba00ba00bacc00fe00cc00fefa00fa00ea00eaa000aa00a000aaff00ff00c800c8aa00aa00ab00ab300030003000300000f0000000f0
  | 1, 12 => 0xf000ff0c000c000c000cff00ff00c000c0cc000400cc0004f000ff00000000aa00ee00aa00ee11005500110055fe00cc00fe00cc
  | 1, 13 => 0x3300f3003300f3fc00cc00fc00cc30003300300033f000ff00f000ff0000ff000000ccff00c800ff00c8fc00fc00fc0000ff00ff00fc00fc
  | 1, 14 => 0x333f0033003f003350005500500055f100f100f100f1ff00ff00fc0000fc00fc00f000f0f000e000f000e0fa00aa00fa00aa
  | 1, 15 => 0xcf000300cf0003cc00cc00cc00880000ff000000fccc00ff00cc00ff0300030003000fff000000ff000fe800e800e800e80000000000000f
  | 2, 0 => 0xff000000ff00cccf00ce00cf00ce0f000a000f000a0000fc000000fcff00fc00ff00fcff00ff00e000e0cc00c800cc00c8ee00ee00e000e0
  | 2, 1 => 0xcc000000000300ffaa00aa00aa00faff00fe00ff00fef000f000f000ff000000000000f0bb00aa00bb00aaff00bb00ff00bb
  | 2, 2 => 0xf0000000f000ffcc008800cc00885500550054005433000300330003cc000000cc00ffff00ff00fe00feff00c000ff00c0cc00cc00cc00ff
  | 2, 3 => 0x33003300300030ff00cc00fc00ccf300f000f300f0ff00cc00f000c0c000f300c000f3ff000000ff0033ff000000ff00f0ff000000fc0000
  | 2, 4 => 0xff00ff00fc00f0ff000c00ff000c0f000c000f000cf000f300f000f3ff003000ff0030ff00ff000000ccff00ff00ff00fc0f0000000f0000
  | 2, 5 => 0x330022003300220f000f000f0000ff00ff00ff00c0cc00cc000000cc33000000330000000000003f003f33003300330000ff00ff00300030
  | 2, 6 => 0xff00ff000c000cf000fc00f000fcff00ff00030003f000a000f000a0ff000300ff00030f000f000c000cff00ff000000ff00000000030003
  | 2, 7 => 0xff00ff000000f00000030000000333003000330030cc00cc00cf00cfff00ff00000033fc00fc00fc00cc03003300030033f000f000f300f3
  | 2, 8 => 0x8800cc008800cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x40401980802003
  | 4, 0, 0 => 0xf82c081e40a82c081d4020000c1c40102c361a4020000c19402060181640585c2c0740a82c00144098200e1240882c2000405810000f4070101a0c40102c080a4010200e0940101010074020000c054
  | 4, 0, 1 => 0x1482c080041102c30004058103a1941282c26004020585005405800281c40102c362740884c100740104c06074058100026412810000641206c0c12405800281940882c4823411034420040108008004
  | 4, 0, 2 => 0x102c6c3540882c680040584c003340586000324058c4481b401010183041782c080041282c081d40102c5c1441502c081d405810002d40102c5800415810000c4058103a1c41282c001441502c00144
  | 4, 0, 3 => 0x102c864241282c004141c04c3a37405810004041f810181241f01000124058e8361240106c7a064058f0081d4058ec080040586000144010e8360640101000394158101816402060000641c00012374
  | 4, 0, 4 => 0x882c363d4058103a37408800181442402c081e40882c741b40881018474010f8081d40102c084640102c3635405800283740584c8a074010fc18144010f80014405810301d42202c081e40586c7a124
  | 4, 0, 5 => 0x1f0101a0040102c08554058e81a1b4158100006405810005442982c00144058100052408810181d405944080042802c080040113c084e40102c484d42602c260040112c2c4242502c081d41282c92004
  | 4, 0, 6 => 0x1582c00144058e8001940590c0e12408810005b4010906c0640112c0e474088302c1442d02c080040102cb21442982c081d42c02c081e40110c0e0640102c2000405810ae0040882cac0041f8101a0c4
  | 4, 0, 7 => 0x11782c6040882c48364258580e1240102c141440597c001240882c860740102c0e3541282c740040893c081d41582c081d4088d018164010e87c1b401178005d40102cb8074010042c074058906c124
  | 4, 0, 8 => 0x5890361c40102cbe1d41284c000641282c080040102c0066405860001b4058903612405890ca124000500c12405810001c401090c80640102cc60043102c0014411184420040580012194098000c194
  | 4, 0, 9 => 0x3582c300040102c743640882c486440587428124188100006408800280641482c2600405834d400401074280640102cd21b405834d00040102cce0740584c3a1940102c680041280028064020740c124
  | 4, 0, 10 => 0x1084007041282c3a1440102c006f40597c1a00405860361640581000334058c400144088e8080c405810dc004088103a0641282c261d40102cda07430810000640102c6c3d405810006c40102cc6164
  | 4, 0, 11 => 0x102c74654020343a0640102c746443082c081d43a02c30004058901a1b405810300040102ce6074058c4081d40680028064059c8001240882c580040882c3a144011782c7143082c001441782c00144
  | 4, 0, 12 => 0x1282c480040102cd2074010108c064000500c374058343a144020a08e3740584c004040102c363d40102cca3d40102ce41d405890001940102cee0740102cc83d402000181c405810ec0040581000754
  | 4, 0, 13 => 0x2802c0014411084001240b0a0283742802c26004059ec080040102cf40743c82c001440103818144188f808004058e8621b4020302c1c42602c080040597cf000407010181240104c10424020740c374
  | 4, 0, 14 => 0x1010187c401088421d40102caa1440893c080040112c0007402060000c43c82c081d41581042004
  | 5, 0, 0 => 0x102c08850028380884038494160d0980036a112784c0e1d50a82c080723a82c261603a0d4221f0584d04a02058e8088150102c26004028440404000314040b02000fea0202000280650585884090e284c2c42030714040b3f01c7aa0b021f42c125
  | 5, 0, 1 => 0x882c26640b282c08000a049416880382424a022f02c080050102c08320ea82c2616039514040b020010ea48010100006508a1816130ea82c08130007145604108580ea223082c260052802c2c070a282c743102001444210b01c24a0e4201c12125
  | 5, 0, 2 => 0x102c260046a844160446001404040022c0ca00038240c1250102c081d032800040b2f8010168a0001c24a3e0684c2c0751582c2c0704a8ac2616038194560b020002ca0b1d034640750882c080019280816040b2254440b0203400a02059f42c145
  | 5, 0, 3 => 0x1282c08130028080800238194040b4501c8ea134881c0c1250102c740406282cae130b01d416040b24024a11058e91607500010000609200816130023d416134701c24a0205810001e5010e87c7d03a8081c84038514040b3891c12a000112c2c074
  | 5, 0, 4 => 0x102c08004a284426160396d416040391c32a480102c001450882d16071ea8001613000650a6020581000a5a0584c2c0752204416040028087e0400019416040022c24a111c02c261d5058101a003ea8081693020015240b0001c12a020391c12065
  | 5, 0, 5 => 0x89d0161300280816040e8515240b0981c8ea0205801161454325c16130ea82c081614049416130001c38a740102c261d51f82c0800092808163a4b01d44a0b0200028a0b2f9e1021650102c08003f280004000a019016040011c24a950884c000c5
  | 5, 0, 6 => 0x101c3a09032920040b020754043f0580028a040b01c0c05501010001d032808168a038754220b0200028a25058102c905058101a9800282c2616210b54040b0011c28a0205a580e3d50581c8e090e284c0e4703071416040391c38a000580028124
  | 5, 0, 7 => 0x584d3a074e28004a0b09801054130391c0ca2a058100e475088000e09032844900b0200142213410302ca1101010181650102c5c7104a80004040e8190049b098580ea0209859340650102c2c280a280930162126552a0b098003ca021d0f864075
  | 5, 0, 8 => 0x882c080045a82c2c71048494040b000253ea15058580e1450002c081d09202c2c90038714040b4f05884a11058402c0750102c088b0ea82c0e1d048494160d0986c2ca13038740c1251282c080723a800220400019016040007424a0b0203400325
  | 5, 0, 9 => 0x5202d181621284416040011d546790584c00a0b121f40e125020002c0609284416a20b2854168a0b01c24a021f82c081d5020580e060ca8004a0b000510040b4984c3aa025001042005058101a00032808165f000594040b1210c0ea0b1d03516075
  | 5, 0, 10 => 0x8161d0a20082600032a94223f0581000a020581000aa50102c008104aaa4040b020014040b1222d50a860102d4e0050584c009f09280816040f05954c0b099088ea0205a94080050882c0e4704a80816a20b109422130391c0ca02058003a145
  | 5, 0, 11 => 0x50260000709282c62000382540011058002880205810009950b01c12060e28c42600038194040b020012ca0b02034fa165020580e060e280816130b2ad4880b4e81c12a4409a740e0650584c84471ba91016044e81d416130005832a0205858e2145
  | 5, 0, 12 => 0x102c2c0758a82c00160a049422b00981c8ea0b0203400145058580e140ca82c2607238b54440d108580ea0e02035080755780816130ea8081613001c140420020580ea02502b80e475012b40e09032808264656019416130020424a020005828065
  | 5, 0, 13 => 0x3ca1816130028082684210c14220b0387412ab40102c260050884c0e1d03282c081603899416310981c8ea1105810001d5128102c0703282c081809801404980391d32a2a0584d6616505ab40e0909284d5a07030494040b0207564a02120c80e065
  | 5, 0, 14 => 0x1282c26000b280816130ea7d4b0110581000a950584c3c1650102c08165c282c080d0b2414220b5b84c00a02020583a065000101a0003202c2c070a071416241901c24a02058e96c075088e8260c03a84d6a07238194043a1f22c0ea000882c081d4
  | 5, 0, 15 => 0x58340e4704a808163a0986d5480b4601c8ea0d0981c8e0650128130070ea82c080d0011d404bb0584c00a0205ae80e145058102c1d09282c26b9038714440b0c0580ea610584c0e475058101a0045a84408000b0194040b0010428a250584c2c075
  | 5, 1, 0 => 0x58101a161429d0040b12001404382784c00a02058117c0051f82c080d0028087e040983144a0b0b01c28a25058002c1450585884091ba80816040b2f54043e0204c00a020584d021d50102d440723a8a8161603851404bc0581000a29058102c075
  | 5, 1, 1 => 0x5810300723a84416000b0514040b6005884a440882c26825098580e0616a82c0816038b54040b098006ca02058b02c0750102d5a1d04a80826ad0e8194040b0b07428a0005834001441c04c0e471ba80816040009d416310981c3aa11058917e075
  | 5, 1, 2 => 0x102d8a0003a808163a6201d41604068003aa1105890640750102c080061ab08040b09801416134085824a1105a78000750584d5a1d092808160003b05416310b01c12a31098580e0655202c301603aa815c16038494220b5681c12a1109ab40e065
  | 5, 1, 3 => 0x3082c2c0704a984261603819426000601c38a020581000b650584c00073aa844081300031540980b01c38a00038240c3750584c2c073628001604068750220b098598ea024f0580e0650884c2c076328bc16040b01d5301603a6424a0e0584d02125
  | 5, 1, 4 => 0x5304c0e47032a9816040391d4040b0001d92a250102c26005068580e090328101a000b01940422058e800a021f0100e4750882c08160ea808080003321404a04c2b40ea0205924001450001000061ba00816040b0694220b510000ea0b09a042c1c5
  | 5, 1, 5 => 0x101000062da84c5007238dd41607238246ea0b0201c8e37505a782c070e28e02c07048dd59a0b09b300ea110584c00cb50113c160400280816130d8c14220b1a0580ea0b098580e335058602c3203a80816ca0001d42202020000caa60581c8e095
  | 5, 1, 6 => 0x102cfa071ea82c1a000b0514220b0200038a5305810260050882c26ad0ea82d441603871416a70001c24a0205890088156784c2c070e2808264603819408180b01c0ca250102c001450102cbe2440a94c1616210254168c0b01d9ca0b1222c0e1c5
  | 5, 1, 7 => 0x981c3a061baa54220b0002552a11098000ca0207010000c50102c08006228081c0b098d941624068c80ea024201c1230501011080718284416130b3454162409a0424a02020580e39505860261603a80808000d819422020580028a130b01c0cd05
  | 5, 1, 8 => 0x1088260003280816d40b01d41c130601c24a0b020342c1d5058ec081603a808268e2101940079058100081105b4c0007509a100e3009282c30160385142616563480ca1105a782c075000081c040621e4160003825404220208400a0b0200036125
  | 5, 1, 9 => 0x3c82c260723a80816a70387544a0b208580ea0205811ac005000102c281ba02c0816039014040b2485828a13060580e1c50102c001b0a280816046a8014043805a408ea04000580c375010fc16040da8f808160384942202058103aa021102c00095
  | 5, 1, 10 => 0x104d5847032a181613000714043e0b01c28a02020000cd850882d041604a84426820b0194220b022082ca021d010000650102c26005628c47c130001d416180b22c0ea136b81c8e0651582c08130028081632038f540442238240ca220584c00125
  | 5, 1, 11 => 0x35808161300280808de0381941616038506ea0205811ba0050104db84703282d8016038494040b0206c3aadb0102c080050583426810b280816130b3694163a0200024a0b2111c12125099088e0609284416135091d50c020589036a020581000d95
  | 5, 1, 12 => 0x5482d180003a80816135411d422134201c60a950882c261d54b80816040ea80816e0020014163a189f40ea02059a82600515218161300282d4e16038494220b0200036a440584d3aa150102cd0130028000422108010040b09801bea135681c0c375
  | 5, 1, 13 => 0x5810361609280816130401d4040e020302ca021102c261d50893c260003a844161311859416a70b01c38aa40102c48645010e016240da80816136f01d404040d8580ca790584c0e1d51c02c26000e2808163a00051416130391d06a020589026e15
  | 5, 1, 14 => 0x584c2c0773a8081604003995ca020581000a1105b4c2c0750102c088c00280816e4038514700b0b24024ae30981c8e0650888816130028080816710194f20b020002ca0205800640950104c00320328ac16040391d404130401c60a130d8580c125
  | 5, 1, 15 => 0x882c844704a844261603bad422132111c0ca4c0584c2c0750101000090328588409030494220b0b28412a027502c080050102d140400282c08210004941613000c824a0202059580650102c74040eaaa416e90b01d4040b2fa2800ae80102c08005
  | 5, 2, 0 => 0x4902c2c4204a82c74311901d41651020580ea50058102c0754a80826000629d00404000194040b2f84c00a6b0882c080050102c0eed04a808260776819404ec0391db0a02020a08e0650882c7404002910040b020014220b020013aa020586c2c145
  | 5, 2, 1 => 0x2982c2c070a2ba0040b1206d426160381906a02058595009509859b8060928002a0b02001004130601cf8a0205810008050102c42000a282c081603949416040002424a04098000c1250882c08180028c47c130b01d4040b4811c28a130b2b00c125
  | 5, 2, 2 => 0x102c007104a808163a09a0540413000500ca130b3480e065010111c0703282c261621071416040b01ca8a864b82c2600505bc0260009280940982111d40422108002ca020981dde06511184160400282c080d0006d4040b7701000a024801c8e065
  | 5, 2, 3 => 0x102c26811ea82c26000a0494040b020843aa134701c0c125011781613002808161319075416134401c24a2b1084c2c0753a00816000a28f8080d0b01d42a0b0981c8ea110581036165158102c0703282c26000383d416900391c24a000104c10074
  | 5, 2, 4 => 0x102c081d04a80808130e8194000b02000328020584ce24752d02c081603a8449e130b01d42216210240ca0e09a100e1c53c80816040028441613000c94440b0684c00a2a05bc82c0750102c08f100280816000a1fd416042b8580ea11059582c075
  | 5, 2, 5 => 0x104c0ef60329d0040b020754040b0b3d412a11058100009508810260003282c7404068014163a0b01c32a0205811e81d5010592014032bcc16130391d416134881c24a07238240c1250102d441650a8100e4703049416040b22438a022f02c00145
  | 5, 2, 6 => 0x1178161648282c260723865416134e81deea113a02c080050f82c261e03aa481607238254000b020003880b0204c3a1250102de0130ea808481b038195d81603b6024a040b0a00c125058000e090e284c0007030714040b03bd812a2b058580e145
  | 5, 2, 7 => 0x105850140328592007030494167809a042ca11058580efb5011782c072ea82c481b03849422fa098580ea020589036f95058e8628b03a8080e470a01944a0b0980028a021004c0007505a9c1a1603a82c2c900a0494168c0b01df0a000109036064
  | 5, 2, 8 => 0x58101a1b0b2a18043f098314220b0980028a021102c48005010e0000c04a8004a0b0200110c021f04c00a0b0391c28125000a816040022813016210494040b09a0460a0b0981c8e1c50102c261d0a280016240d84902a0b020002ca1105a400e475
  | 5, 2, 9 => 0x58342600192960040b02001416130b01c1ea0205a4c081d51502c260723a8e02600060494040e098200ea0205adc260050882c08000f284df807640494040b7a01d64a25058e82c0750102c0800592808488b210194220b0205912a130b01c0c055
  | 5, 2, 10 => 0x1038080003282cbe1603849416130b1c424a02500100006501010000655280870130611d4040b020749ca021d0f8080050881c8e0903280816040b2354040b1701c12a110201c8e06505891164209289416130391d416040688400a250585920145
  | 5, 2, 11 => 0x882c2c900a280816137f81d44a0b0391c28a0b0203400095020342600032808167d0389d416160382432a110584c00fe5098580e060ca84c8447030dd404130b01dfaa0b0981c3a1c50581000160ca8441604098754040b121f884a860102c747d5
  | 5, 2, 12 => 0x4416240da02c08000b0714040b1d4040ea024c0000e9950882c481b03a8081604001c14c40b0b01c28a114304c000c50102c2600552838160400049416130001c5aaa32982c260055002c0800092808163a8001d4220b0981c8ea22308842c075
  | 5, 2, 13 => 0x7034268403a8081c0b000514040b0b2413ea021004c2c0750128016000a282c62040391d4040b0200082a021c02c747d50102c00ad04a8082600568194220b0391c28a2a0584c0e1d50b01c2806092910040b09a09416160382438a0b020580e1c5
  | 5, 2, 14 => 0x1284c2c0703289416040b01d44a0b020002ca020584c2cc750102c26000d280816660b01d50c0b098003ca0b02000181251502c08000b282c260056849405030581000a0b0684c00145010e0260c0ea854040b02001604020581000aa04c01c8e125
  | 5, 2, 15 => 0x12ec160400282c26ad03871404a01081c8ea0212059580650584d6a0723a80816320389d4040b020308eab0098580e1c50102d440003aa90168c0001d4c20b0201c8ea1105891164250102c82073fa82c2616038994220b4f05884a02098300e305
  | 5, 3, 0 => 0x5484416040028101a16140194040b1a0580ea38098302c1250882c081e0b284416a20b10944a16038500ca020702c081d50584c2c423aa80816000605142c42048186ea025002c081d50102c74040da8101a072381940424020000ca534302c26005
  | 5, 3, 1 => 0x882c261655a8081604004014520b098580ea020585884c950204c00061ba8081604000d94160d350580ea0b06859201450102c489621280a060b1206d416240200024a130b01c6f04508838160400280816130032d416040684c3aa115002c08005
  | 5, 3, 2 => 0x3582c301603aa90040b12205404bb0589036a021c04c005b5188102c07032808160004c154040b458680ea0205810010150597d02160928442c070a0195682a0584c00aa405ba42c0750f80808000328080816142a94000b020600082a0584d5a075
  | 5, 3, 3 => 0x61008160400282cf0a70b01d4040b0b2f428a020597d4e00505a042c09092c1c2616038714040b0200038a0205c180e095058340e470a284d0216030494040b020303aa0b022042c1250102c08490028082600038e5422a04c01c8ea020589000145
  | 5, 3, 4 => 0x8163a0da0087e0c038255d0020584cc8a020589036365010fc080006287c16134e9094c2040b01c0ca021f0000e0950102c74000da82c0816039b14040b5381000a0b538588412505860260723a8441613002b5405080584c3aa11058580eb15
  | 5, 3, 5 => 0x58000e091ba80816d30001d47c130001c24a0205810007c5128081604002808161b038f54488b0381824a1f0102c00145150081604002800043f0203101604370580ea0b1d84c000754a808160004aa540413000194040b4085828a00010f808004
  | 5, 3, 6 => 0x391c12061ba8100e47030dd422cf0981c8eac20102c481b50102c08006428081616039bd540210b01c24a02121f80e0654302c261e0b282c080c0b0494165f068580ea3f098300e12500008161b1ea02c0816038cd4040b120103aa0b188580e145
  | 5, 3, 7 => 0x4a82c26000e29841616038514040b003000ea0e058101a0052202c261e03a8441613002094043a3e81c0ca118384c2c0755002c080d0028bc1616038514220b5101c8ea0205a2c0e275010e09e130ea8087c130391d404210b01ce0a110589008005
  | 5, 3, 8 => 0x58e8fa07092844000c038254040b459087aa0d0b01c2806551808161300282ce416038494220b160580ea0205a082c0950104d041603280816040016d4040b022082ca020584e121d52202d449d03a87c040b020754040b0605828a790581026005
  | 5, 3, 9 => 0x3a02c301603a8081604001914050c0581000a020581200165058350a1603a80816132301d404130b0d80ca02058102c365058602c0704a8081643038f5430130b01c0ca0b858580f0a50102c26a123a800220400031016040c0002ca110f82c08005
  | 5, 3, 10 => 0x43008168a002a54040b09875416134105838a11098300e4750104c2c071ca82c0800420494229e0b01c0ca0207210840950584c2c3609280826000d8194040b02000caa021f04c0e1d50102c2ce104a844040b1206d416130b01da0a0b02034000c5
  | 5, 3, 11 => 0x1088421300284c2c07031d5416040b01ceaa021f010001650704d084209282c26000d8494040b1d06c2ca021d0c80e0650584c0e1d1baa5c040b02001416130b38424a0211010000652402c261e03aa18040004819416130b43438a0205a2084095
  | 5, 3, 12 => 0x882c487e03a800a60b020010440b0200024a0b120101a005058902c070ca82c76130b01d4040b09a3884a1105b28000752982c000704a808160042051416138801e1eaa905a302c425010fc080c0b282c261603c394044f058103aa0b0b01c12755
  | 5, 3, 13 => 0x58c4488b03a80816810b1bd416244b01c24a0205b58260050113c2607272844163a3e81d416130b01c80a021c0001206530a81301603a80808003e8194040b698580ea021f82c261b51f04c2c070928082600560194163a1901c24a4a0584c0e1d5
  | 5, 3, 14 => 0x3580816040028580e14030dd4040b02001b0a110584d0416505810007d09282c080d40859404220580028aa40101000065058580ec909282c26d70391d4040b020013aa11098300e1d50584c2d1303ac48040b020014040b0b28412a028882c08005
  | 5, 3, 15 => 0x8810000c0b28081604000f54220b098586ca020584c2d1550102c087d23a80816043500154e160381824a0205810300050104c0f140329d0040b1d0014040b09ab08ea110702c268250102c08680028081604420754700b0002424a38098000c125
  | 5, 4, 0 => 0x44080c0b200816003e851416135681c6ea0209b780e0650102c08de03a80816dd098014040b09b708ea020584c361d50102c011604a8087e0b021f5416130001ca8a0205800285d50f82d3a0704a87c269d0381943e0b022740ea020581000ce5
  | 5, 4, 1 => 0x584c0116092800560b02001016044c00024a021102c081d50102cc81604a80826640b0194040b021902ca110584c001b50584c84470e2a18040b0e82550c02098740ca0b09859421c501088420723a80816047201d4040b0200138a25058902c075
  | 5, 4, 2 => 0x5482d180723a844163a1901d4a60b0981c3aa580584c3c0750a82c0813002844440b020014220b6a0580ea0202000640650102c08650b282c27170b01d5400d108580ea114302c0009508a182600032808163a1206d41604068302caa40102c00145
  | 5, 4, 3 => 0x102c48071b280816043e875416130d85824a0205a600014505810003209282c26650b049405180981c8ea0205811204751502c264223a80816240d8f54b40b098000ea021d22c0e06500008164303a0081c0b0206d4161603825cea130b01c0ce75
  | 5, 4, 4 => 0x58e916070928441634410594220b02000faa024581c7a0650702c261b092800040b120d9232130b01c38a0b7184c0e475010e0161d04a80870130e8194980b020580ea02058102ce250102c490003a82cbe780b01d422130001cb6a2b0584c0e475
  | 5, 4, 5 => 0x5482c301603a8081600190514700b0987424a020584dbe1d50882c481341280844a04c0014040b0200060a0b0986c2c1c5188f8081603aa90040b02075422380580012a0b020000c1250102c2c600a2808703a0983150c025026000a020597c08005
  | 5, 4, 6 => 0x584c2cac09282ca2130b01d4a00b098580ea740102c000950102c745f40a9d00413000194d6110584c00a020584c0eed50102c08f400280816041411d4168b038f424a020584e3607508a901604002a8016180b01d4231a098580ea02058e8fc075
  | 5, 4, 7 => 0x880b09a7484a0205800280650102c27160ea82c080d002114040b022603aa0b0204c00195
  | 6, 0, 0 => 0x584e2016038718040b09858fc4260102c086a0b01d8040b7704c000760102c0816480518040b0204c004768882c261603849816130b1088e12601280700b098018040b020602c0763a008163a0b01d8220b0981c8ed960102dd8130391d8040b0981c8e3060002c0813000494000205bc026005
  | 6, 0, 1 => 0x102c2d1603825946020584d021660147016130b01d816130b01db0126010fc1604098018000205a400e4750102c2c070a1758163a098580e1260104c2c07033398040b0b01c123d60102c081603b39822a40584c0e4760104c2c071e8198040b020580e3d6430081613000318040e1c02c26006
  | 6, 0, 2 => 0xac16040b01d426980b01c0c1260102dc0130b01d816044c0580e1260102c080723851816130b01c7a1260584c2c9d038718220b0986c2c076000081613000514000209a380e0650000816134401d4040b0b01c129c60104c2c07032718040b020580e9c63a00816130391d8040b8e84c0e476
  | 6, 0, 3 => 0x10580e097301990c0205890260063c80816130001d8040b09bc4000760a82c08130b01d92a110102c260060888816040b01d8040b09a140e4760038c261603819404040b0c80e06608a1816160382582286098580e066520081616038518220b09a600e4760004416130d859416130b4580e126
  | 6, 0, 4 => 0x102c26070e825a42020584c2c0760102d301603851848130b01c0c376000441616210254040b0204c001d600044261621019404a0058e800076058102c32038498040b0001c132060102c260723c7d800020391c12065000080807238194051e0584c2c07608a8016240b01d95211058902c076
  | 6, 0, 5 => 0x2c0e47048494040b2f8102c0760004c0e47030494000b0201c8e1250882c2616459098220b098000e096058580e09730498040b7a04c0e1d6000081604098754220b09c402c0760882c268c0391d80002760580ed8500008081614019416130b2240e1c60102c000704a518040b0208400166
  | 6, 0, 6 => 0x108940980b01d816130b01c390a65200816240b109804130b01c0c3060102c0816038c1805230584c0e4760004416040980164402098580e0660882c26072381990c020584d021660985850070304982238058580e096058580e0903049816040b01c0c1260000816164805150c02502602c076
  | 6, 0, 7 => 0x82c9003819422a4058580e09608a90261603819822a4058102c07605c2c2616038718043805890260062204416130391d8000205890360750102c2c32038518220b09858844760102c08000b02580404098002c06601280160723b6581621098580e1260002c2600038714040b0b01c12306
  | 6, 0, 8 => 0x58101a164201d816ec098580e12605810261603865816130b01c60126000081607238514e802058580e0963a00826160381980002502602c4253a0081604000598220e0584d3a0763584416130b01d800000102c481b40102c260723c81952020584c2c4260882c74130b01d822020584d04166
  | 6, 0, 9 => 0x128016980391d800150584c2c0750882c261603b398002a0584c000750002c2c90038494220b098580e3d64300816244581d8040b098580e8060102c0816039fd804040b01c280660102c2616212658040b098592c4260882c30130b01d81604098002c1260102de013000598040b0b01c28066
  | 6, 0, 10 => 0x58102c070a049804bb0584c361660117816040b01d804130b01c0cc660102c260003ac9816130b01c121c60102e48130b01d81604098580e1c60882c26164481d800021c04c000c50000826fc03b21444610584c2c076058e862040b01d8220b098580e9c60f808700b098018040b0b2400e476
  | 6, 0, 11 => 0x1498161603825800020597c2c0750000816130b1c54b0020584c000760584d0a16038498040b0b01c132560882c08161901d8220b098003c0761102c080d0b01d8040b09ab40e09600008162445909422a45804c2c0760102c26000b05180413470580e066520081613408598040b09a202c076
  | 6, 0, 12 => 0x1280160003825800f30584c2c0750004426072381940011058100e4750128026000381980016038240c125000102c07030494040b098591e076010e016244581d8220b8584c2c0760882c2c0704b998040b0981c3a4e6010e87c130001d8040b098591a0760882c088c0b01d804040b22c0e066
  | 6, 0, 13 => 0x2204416040b01d8040b6784c0e47609859160703049816040b22c0e1260102c260723a7d800020702c080053c80816130b01d800025002c080051282c08130b01d804160391c12066010102c07238198040e058000e0960584c2c071bb218040e098000e0660102c261b0b0d9800110581c8e095
  | 6, 0, 14 => 0x882c48134e81d8040b0b01c129460702c26000384994802058900e4760102c08130b0759400b098000e12601280163a0b01d8000b02034260059380816130b01d8000b098580e195298081616038258a602098580e0662980816040b01d80092058580e0952204416160382588811098580e066
  | 6, 0, 15 => 0x128016130391d81613000580e1c65480816130391d822020584c84476058e81a130b01d8220b0204c001661282c081603851984020584c361660882c2616038c18040b0b1f80e0960104c2c7e038198040b02058fc076000082c070a019416160391c12126098580e4703049816040b01c8e126
  | 6, 1, 0 => 0x8100816130001d8000205810000c50102c48130b2a18040b0981c8f2960102c260723a658000b0b01c28125089d016130b01d8040b000300e0960002c2616038714040b0b22c0e1460000940980391d404a0058580e3d60004416164801d416130b01e401269400816130391d90c020584c00846
  | 6, 1, 1 => 0x104c2d2c038198043809800181660009416130b01d4040b099088f2b67400816244581d8040b1d01108076010395c130b01d81613000300e1260102c261603ca98540b098002c0765002d301603849805030584c000760887c16134e81d8220b020580e146058101a980b01d8040b0b01c8e146
  | 6, 1, 2 => 0x2c080d0391d4220b0205916076010381613038758000205890080050102c2c0704a7d8040b0b2f40e09601280161303875822020584c36166000087013060594040b120000e09601090260003819800110b01c12065000440816038194160406858640760102c260c0391da5a020584c2c076
  | 6, 1, 3 => 0x882c08160391d81624098000e1260883816130001d8160d1084c2c076220099e130b01d8b0020584c2c07652008481603819822a00584c0007600094161603851552110584c000760104c2c420332190c020584c007d60128008210b01d8220b098782c0760004c2c42030dd41604068580e066
  | 6, 1, 4 => 0x54808161603825804a005810001665480826160381995202058102c0764300816a70b01d822020585884096088082616210198040b09802000760584c2c074f8498880205a882c07601088700b098018040b09bf00e30600008165f408594043a1f04c2c0760882c2c0723825822130b01c8e066
  | 6, 1, 5 => 0x58101a13000598001f0102c080050102c481603b398000205a042c0950000826810b019400020581102165010381616038258040e098580e0660894c16130b01d83e02058000e0960f8082600038198040e05810001660584c0e47030dd804130b01c0caa60102c081603aa98040b408580e096
  | 6, 1, 6 => 0x584c2c9603849804a04c0580e4760002c26810b04950c020584d300060102c2616039c1804380584c007d6002813016038494000205a9c2c4250102c2600038718040b098300e1d60584d0216038498220205810260060882c26163f01d80011058580e1450102c081603a658040b020592c076
  | 6, 1, 7 => 0x102c26410b01d816040c04c2c076000087c130001d41c0b098580e1c60102c080006059948021c02c260065480960130b01d8043f09800180765002c261603871800021222c0e0655482c2616038718220b09858841c60102c2c0704cb981604068580e1460102d4e130001d816130b01d32126
  | 6, 1, 8 => 0x140c16130b01d8040b1204c0e1d654844168c0b01d8000b1222c0e125000101a16038194040b0981c8ec360102c2600039f1800950102c260050000940210b01d42a020584c2c076000081604060595480205a9c2c0761500816130001d800021f84c180750128016135681d968020584c2c076
  | 6, 1, 9 => 0x102c480400059804bb0584c2c0767982c48130b01d8040b1d000fa0760004c0e47030dd404137e01c8e0660102c261603cc18540e0584c2c076058101a164581d8220b1204c000760102c82160385190c020584c000660102c08130006d8040b0981c8f2f60584c1816038498220b5b84c2c076
  | 6, 1, 10 => 0x3a00816240b01d804130b01c0ceb652008163a0001d8040b098000e5b6088081607238259e6020584c2c0760880826072381982202058100e4760102c26d50b10983e020584c0e1d6010f808130b01d822a4058902c07600008163a3e81d41604068580e4760102c74041901d80424098580e066
  | 6, 1, 11 => 0x2c30130b01d50c020704d080760143016130001d804130b1080cd860102c0084038258040b09c002c0760102c2616038d9800110584d02165490081616038258001109800180750002c1a160385140011502602c0750883816130b01d8221f0584c000760102c08160389d952110584c2c076
  | 6, 1, 12 => 0x102c7404098018040b0391e560960104c0e47958198040b0201c8f2b60880816164801d8040b099088e096058902616038718040b0985884d96988082607238198540b098599807652008160723b658051a0584c2c07600008160400211400020584c2c3650882c261603ca583e020581000166
  | 6, 1, 13 => 0x10f826000b01d816130391e561264b80816130001d800860102c00095002180413000194040b1204d084260004416244581d4001105a782c0750102c081603b0d800020704d084250882c261603cb9984020584c2c0760000816130006d400020584c2ce150882c26072387181613002100e126
  | 6, 1, 14 => 0x4a80816130005980416038240cc86000087c130b01d52a110584c0e476010102c07033218000b098580e755000580e09030dd400040b01c0c3750f82c261603871800116784c2c07500008163a1901d4043f098302c0760113c161303875804a0058900007600008440b020014220b098580ef86
  | 6, 1, 15 => 0x140d40980b01d80413001f40e06609bf02c07030498a60b098580e756088082c070481990c020584c00476088080816038198040b098580e7c61280816130b01d948020704d080760014c16130001d400a60584c2c07501088163a0b01d8040b098580f3260004416a20b01d50c020584c008b6
  | 6, 2, 0 => 0x102c268c0b109a24020584c000760144416130001d8040b09b540e4761507c16130b01d800021c02c00095000087013000194220b1204c2c076098580e47030dd8000205810007d50882c261603b2d90c021f82c260060108816130391d890021c02c26006098580e066404980002058580ec95
  | 6, 2, 1 => 0x290040b0200141c0b0684c2c0760102c260003b6180002538580e0655002c1a130b01d81613001f40e1260102c747d0b01d8040b1d011160761280816160385194802058000e096520082600038199d0020584c2c4260102c261621399805330584c2c0760104c2c07034119ca020584c2c426
  | 6, 2, 2 => 0x140c16244581d94802058e82c0762982c08130b01d888110584d3a0762200816130b1098040b098580e5b60102c267d0391d804130391c0cd860882c26164e909888110584c2ca160104c2c4204819800380584c001250102c74040391d8040b02084260060102c268403875804380584c008b6
  | 6, 2, 3 => 0x816044c00140011098302c075010fc700b0980182202058580e1467400816130b2a18043f0584cfa0760002d4e16038494040b09cd00e4760102c260003b3982213000302c0760102c2600038f58220b0b01c121c6010e016130011da4e0205a9c2c0760884c2c07030718220b020580e1c6
  | 6, 2, 4 => 0x108808210b01d8040b7704c2c4264a84416160382592a11098580e0663a008160409801816134c0000e12600218040b098754040b02059880760882c260723cad94802058580e3d60143016130b01d90c020584c001d60584c2c42048498040b0391c123d66680816130b01d8040b098000e9c6
  | 6, 2, 5 => 0x102c000704819822130b01c0cc86010882616038198042205810001660702c2684038498040b1d001160760103816130d81d90c02058002c0964300826000b0198040b0001c12e66014d8261603819800020581000325000450c0b0980166a020584c2c076220081c134201d8040b5704c0e476
  | 6, 2, 6 => 0x58901a130b01d816130001c0c1260102c08210391d800021c02c261d50882c26003e81d8040b023582c0760128016240b01d804380584c001d600008160400019416130b2100e1c65480816240b01d8040b099f40e1d600008163a4581d52e020584c2c076000081c0b0986d40422058580e096
  | 6, 2, 7 => 0x102c2c4204c8180438098002c066010102c07033618040b02000fa16600044700b098015d0020584c0e476010e80816038198040b09c402c0760102c268c0391d8040b098000e3061502c2616038b58000205a2c0e3d51582c08130b01d948020584c0e1d60102c481603a658440b098580e126
  | 6, 2, 8 => 0x52008160400059a24020584c2c0760104c0e47048198040b0201c8e096010102607238198040e0584d16426013b02607238198040b7a04c000760004416a70b01d41c0b098580e3760102c26280391d804130391c0c3060102c26072381990c0b098580e1c6010e016000b025822a40584c00076
  | 6, 2, 9 => 0x9b8081616038258d6020584c2c0761c02c26000b0498000207011080750103816132111d82202502602c0760103816130b2859b602058102c076001d0040b09801404a00584c844760584cfa16038498261603819b01260882c2616210258040b09a600e1d62200816130391d8163a020580e126
  | 6, 2, 10 => 0x1521816130b01d8040b0c04c2c0760584c0e4704849816040981c8e1260102de0130391d80002058100014500008168803825416130b01db21260102c48044201d8000b09858841c50584e681603849822020584d021660880826000601d80002110842c0753a00816040391d80002072100e095
  | 6, 2, 11 => 0x8000704819400480102c080050102ddc130391d8000205a28000751c02c2616038718040b1d0580e146000382684038494040b098000e876240081600038258040b0226000166240082600038198040b098580e3d60102dc0040b01d8163a1884c000760102c26850001d8040b3504c2c076
  | 6, 2, 12 => 0x82691038194040b0981c3a0660102c2607238518220205891160760000a30130b01d4043f0704d080765202c2616038718002a0584c2c42508808169e0b01d816ae098580e126000000404000190040b09859120764300816130b075800a905a302c0750102d60130391d8162409a100e126
  | 6, 2, 13 => 0x1604000490040b0001c8e0960104c000723819822220584c2c0760102c74130601d8040b0b0c80e0960000816040022d404130b0c80e0660002c0007048494043e1204c2c0760004c000703049548020584d5a0760102c26000f01d822860584c001660882c268c0001d804130022c0e066
  | 6, 2, 14 => 0x10fc2600038198000205810004750584c008b038498220205a882c07608a90168c0b01d9d002058580e0960102e16130b01d9d002098580e0667400816040b01d804130b01dcc0660102c081603b999ca02098580e0660103816041901d8040b098580e7567280816040b01d890020584c0e476
  | 6, 2, 15 => 0x10102c07048198040b098000e946013a816040b01d8040b09a615a076000087e0b0200141624098580e37605810421603849816130b0c80e1262980816130001d94c020584c2c0760102c08000b019800020581c8e0952204416130001d800020981c8e065010fc160003825816134c0580e1c6
  | 6, 3, 0 => 0x1280161621025804a009858840660102c0e4704c818220b1d0102c0760584c2c077304988802058580e0960887d9e130b01d88802098580e0662200816040b01d8220b098580ef760882c2c9d0382580002058102c2850884c2c9d03819816130001c8e1260882c08164e81d804380584c2c1d6
  | 6, 3, 1 => 0x204c2c07030498220b020602c0760102c2616038c19d8130b01c0c1260584c2c28038498040b1204c84476088e01613000598e802020580e066010fc16134581d8220b7484c2c076010381616210258040e09858840660102cbe130b01d800000102c001441f82c2600038498d611058102c076
  | 6, 3, 2 => 0x10381604098018040b7a04c2c0760702c2616210498000b0981c8e1c55302c260723cad804a005810260060005416040b01d5400b0985884126010fc16130391d8040b020580e8060102c42160385181613460580e1c60882c2607238258220b0204c0e476098580e0903049816040b01c12126
  | 6, 3, 3 => 0x2202c2616038718000205810001d50102c26ad038198040b9c04c2c0760583426164201d816f0098580e1262400816130387584461058102c0760102c00070e825804130001c3a0660882c26165f81d8e8020584c00166013b82616038198040b770102c0760584c2c0703071800110704d08075
  | 6, 3, 4 => 0x102c268b038758000205858e20950004416000382540011098000e0650584c00070e849816ee098580e12600000040b02075022480584c000760102c2c710382582202098302c0760104c2c070a0198040b020002c1460000816070e82543e020584c844760000826070e8194040b440580e096
  | 6, 3, 5 => 0x584c2c070a0498040b12010640760117816130b01d8040b098580ec660002c26070e8494040b098580e87624008161603825800000882c0800424008261603819804000b01c12066240081604000598040b12000fa076000a816130391d4163a1884c2c0760102d14000b01d8e802058580e146
  | 6, 3, 6 => 0x5200816240001d8040b098580f2560882c26161901d800020584c009f59084416130b01d804130b2440e0661102c1a130b01d8040b0204c000c60102c261603c7d8040b0b01c287f6098580e061bb21800020b01c120650882c26004581d80002020002c06500008168a0b01d405030584c2c426
  | 6, 3, 7 => 0x88fc16130001d8045e058580e1465480816130001d8000b020002c1250102c261e0b01d8040b5284c0007608ba016130b01d8220b098580ee6608b9416130b01d8000b020580e1950882c26000391d816000b01c12126098002c07030498040b1d09116076010fc16130387592a021c02c26006
  | 6, 3, 8 => 0x140c1c134201d8040b098000e996012801607238258043f058100016601280260723819804a0058100e4760882c08160382582204098580e066058e8080d0b01d8040b1222c0e3d6000081613002054000250260000750102c4816210258040e058111607601090261621019800110584c0e475
  | 6, 3, 9 => 0x883816130b1099480205890fc0760002c2c0704871400130b01c0c1c50002c081603871422a00584c2c4260011016134e81d552110584c2c42601038160723825816160382640126010382607238198040e058100e4760024816130b01d488110584c2c076010fc1616038258043f098580e066
  | 6, 3, 10 => 0xf80826162101987e0b098580e1260584c2c8b038719400b0981c8e1260880816a70b01d84a0b098580e1460000816ad038254000209ab40e0650000816000b051416040684c0e4760102c261603a5182274058102c07608808700b0980181c0b09a2c0e1260102c480409801816240985884126
  | 6, 3, 11 => 0xf80816040980180025058102c0750103816164801d8040b09858841c60102c0813408598002a098580e065000a816040b01d4000b09ab40e1250882c260003875816130b01c8e1c60102c261603ce58220b7704c2c0760102c26070eac98040b2f84d021660702c26072384983e020585884096
  | 6, 3, 12 => 0x146048130b01d8220b000580e0960140c16130391d82213000580e0660102c74134201d80002058102c1d5000001604068010b0110584c000760102d4e130b1098040b09859700760102c2c070e825804130b01c3a0660102c08000b0758220b098580e1460108816240b01d800110584c0e1d5
  | 6, 3, 13 => 0x102c26000b27d804bc0584c000760102c2684038f58220b9d04c2c076010e87c040b01d804240b01c0cd861500816130b10980011058580e095058101a210b01d80011098580e0650584c2c070e8498160d0985864076000441604000594540b098580e4760892016130b01d9520205a302c076
  | 6, 3, 14 => 0x882c48130b1098220b09859fc0760102c26000389d805035704c2c0760102c2616213218160d098580e0660102c480723825804240981c8e0660102c48040391d90c02058e826006010382c07048198040b09af800076010380816038198000b0684c0e47501280081603819804040b01c0caa6
  | 6, 3, 15 => 0x102c261603aa981c130b01c0c1260702c081603849822a00584c0e4765194c16130b01d9400b0b01c121260000940ae0b01d540130b01c0c1265484416130391d9400b020580e1260102d4a130b01d804a04c0002c0760102c26005687583e028c04c2c076058101a16038258080d098580e066
  | 6, 4, 0 => 0x102c27090391d8040b098580f2960f80816072382583e020981c8e0660f80816040391d800110584d5a0750882c260723ca5804a005bb82c0760004560130b01d4000b098580e2d50102c0816039c1816240981c8e1260883816130391d800020584d5a1d50702c2c07048498223f0584c2c076
  | 6, 4, 1 => 0x102c080723b0d822020704d080760102c26072387190c020584c361660004c2cb50381942a02058102c0760102c2c8421025948020584c8447601038161603851804a0058580e1460102c08410b01d8040b099088ed96010e0163a098018221f0584c2c42600009301603a65400020702c26815
  | 6, 4, 2 => 0xf80816164801d8040b098580ef860102c081300211816130b210841260882c2616038758040b09a100e3060104c000703321800130001c0c3759684416130b01d8040b09858340760140c1616038258040b098016c0760140c26160381980503058102c0760102c261603cb98160d098580e146
  | 6, 4, 3 => 0x2c04416130b01d800110102c080050029816130391d4044f0584c00076010902c070481980424020580e0661500816130391d8a6860584c2c0760002c1a16038254000d098580e0654a80816130391d82202058000e0960002c080d0005942202098000e0668182c2616038498040b09a6084476
  | 6, 4, 4 => 0x816a70001d4040b098580ecb608a8016040b01d8000b0981c8e3755484416160382590c020584c000965484426160381995211058102c0760102c26fc0391d8881105a882c0760140c16850b01d948020584cc81660104c00070316d804380584c361660128016240b1098220b4f04c2c076
  | 6, 4, 5 => 0x5a0a816130b01d83e02020580e0660002c08180b01d4040b1204d020760204c2c07030dd8160d098580e4760102c74131901d800530584c2c4250882c48130391d804220581026006058902c0704849848130b01c0c1260883816160382581624020580e126088382616038198220e058102c076
  | 6, 4, 6 => 0x102c4816038519480209858840669d80816130b01d8040b098593a4264900816130b01d888020584c2ca160144416130b1098040b0b01c130560102c08168081d8040b098580e2760584c2c070e43d8000205890268150882c2600038718040b098580eeb60102c26422381983e020b01c12066
  | 6, 4, 7 => 0x103826000601d8000209a100e305012801c980b01d804380584c000960887c16130391d8220b0b01c132e65480940980b01d948530584c2c0760102c2616213618000205810001b50102cbea70b01d8040b09cf02c0760102c2c07048718040b020580e1c62200816134e81d948020585884096
  | 6, 4, 8 => 0x102c2c0704cc985402058102c0760102c26162127192a02058580e0960102c261603b0d92a02098580e06608c0c16130b01d800790584c00075000087c040b01d400950882c260050102c261621339800020704c180750102c2616210f59480205810260060102d4e040b01da62020584c0e476
  | 6, 4, 9 => 0x4c2c28038dd4000b0b01c123750108816040391d800021102c260050584d3016210498040b09b54000764300816072382590c020981c8e066098002c07030dd8040b0981c8f3d60880816130387584a02058102c07605a9c2616038498e8a40102c260061500826160381983e02058580e146
  | 6, 4, 10 => 0x584df816038498220b09a082c0760102c7400038259400b020342c076010e8260003819822020581000166010399e130b01d8040b0b10812e660128016240391d8220b120580e096088902616038198220b120102c0760102c2c0704b218220b098580f0f60102c081603b218c2a00584c2c076
  | 6, 4, 11 => 0x104c2c070316d8040b098000ed960584c2c07238dd800110584d041655200a30130b01d8040b0204c003260584c2c076404980002058e8080050113c16130b01d92a0b098580e1c60102c2c42048198040e05a882c0760702c080d0b01d80002059088e0950104c00070336180002099088e065
  | 6, 4, 12 => 0x5200816040391d8040b09858843060102c081300019816130b1080c1260104c0e476c8198040b0201c8ed960887c1616038258221f098580e0660887c16040b01d804a0122b82c0760002c264223849404380581c8e0960102c261603c118163a098000e126010e0260723819946020584c2c076
  | 6, 4, 13 => 0x880816135681d9480205891080760102c08000d859816311204c2c0760584c0e476c84992e020584c0e1d60102c2616038b58220b098580e1c61c02c2607238498040b09b7c0e47608a9016130b1098040b0981c8ed860102c74130391d8050c058102c07652008160723825948020981c8e066
  | 6, 4, 14 => 0x9f80826160381990c020b01c120660584c2c07958499d00205b542c0760104d300723819800020986c2c0650102c08980391d8000205810361650102c260723b398040b098580f3e60102c2607238f5816164201c1212609859080703049816040b2100e126013e816130b01d804130d8580e066
  | 6, 4, 15 => 0x1280481603819804221084c2c0760104c2ce2038198f20b098002c0769882c2616038718222a0584c2c0760103808134201d8040b09a142c4260584c3616038499d0028c04c2c0764a8441613000598040e09a100e306010880816038198040e098302c07600008700b0b24143e02502602c076
  | 6, 5, 0 => 0x14c26160381940053058102c0751102c08160384981624020342c0760004dae1603819400020b108120657400816130001d822860584c0e476001e416130b01d5ca020584c00076000081604108014040b0b2100e1460102c0813000518040b09a30000760584d3007238498000b0986c2c125
  | 6, 5, 1 => 0x82616560194220b098013a0760882c268c0b109804130b22c840660104c00070481989002058102600601089400b098018040b4504c000765002c48160384990c020702c260060104c2cac038198040b1d04c0e1d60882c261603b2180053058580e0950108816130005990c025002c26006
  | 6, 5, 2 => 0x4416132111d4000205810000950102dac130b01d800020204c000650002c2c420484941c130b01c0c3760104c500723819800130b1080c1250004416130b2854040b0391c120660882c74130001d8040b0201c8e066010e02c070481994c020584c0e476668a816130b01d888020584c00076
  | 6, 5, 3 => 0x102c740400059948020b01c12066010881616038518000209859b8065520080816038198040b09a2c0e3060102c261603bdd8040b0b2740e0960104c2c9d038198040b020593a0760102c2c4223825a2402058102c0760104c2c422381980511058102c0760102c42130391da4e530584c2c076
  | 6, 5, 4 => 0x88e016130391d816130391c0c1260102dd2130b01d8700b0b01c121260f80816a20b01d8a6020584c2c4261c04c2c07030498d602058102c0762204416130b109804130b01e800660584c2c8b21049816130001c121260102c7416038258043a098580e066001d0040b020015d0020584cfc076
  | 7, 0, 0 => 0x16130001c24a000102c26004581d800000000816040020000002058000e0950000004130001c0caa40102c26163f01dc00480102c260003b000040b5704c2c0760102c2698000580ee000102c48134201d83e0205890261603b80000020704d080750102c08130b01c0ce000102c2607238258000205810260723b290040b098002c077
  | 7, 0, 1 => 0x816040b01c12c0001010261603819800027604c2c07033000040b09858500760000816130b01c0cc021128016130b01dc00000102c260723a800043f0584c00076430081c0b098580ee007400816130b01d90c025002c261603b8081613000580e06700394040b098580ec000102c26000391d8000205810421603b0081604098580e147
  | 7, 0, 2 => 0x54a90040b098580ee000102c2600038758000205bb8261603b0081c380584c2c0770102c26160391c12e020581026160391dc04a01c02c261603b80016130b01c121260002c08130b01c24c000102de0130b01d800740102c081603b000040e0584c2c42600009400b0985884c002200816130b01d800110584c2c9d03b00004130b01c12066
  | 7, 0, 3 => 0x4130b01c0ca860102c48130b01dc00000102c08000b28081c0b09a602c0774a844040b098580ee002400816130b01d80002058002c0704b0000413000580e06600000220b098000ea480102c26000b01dc00020584c2c070a300000020584c0e1d5520081c0b098580eea40128016130b01dc22020584c2c070e3800040b5804c2c076
  | 7, 0, 4 => 0x40b09ab40ea1f0102c26d50b01dc00000584c2c070e2808700b1204c2c0770103816130b01c0ce000103816130391d800021f82c261603b00004a00584c0e4760004416130b01c12c000882c08130b01d8043f0584c001603b800040e0584d160760000816240985884c000102c2c0704c818000b098002c070930000002058580e095
  | 7, 0, 5 => 0x81c0b020580ec00012801616038259d00205890261603b80004a0098580e06600009400b020580ec1f0102c26980b01dc00000882c261603a800220b098002c0760000816130b01c3ac020584c001603875c3e021c02c261603b80816245704c2c07700000540b098580ea000f80816130b1099480205890261603b910040e0584c2c077
  | 7, 0, 6 => 0x816130b21084c440f80816130b01dc3e020584c2c070338087e0e0584c2c0770007c040b0981c8ece80f80816130b01dd0c020584c2c8403b809400b098580e4770880816130b2740ee000702c261603849800a00584c2c0709300016040684c2c0760102c48130b01c0ce000102c48130391d800020702c2c0704b000040e098580e066
  | 7, 0, 7 => 0x88081604098580ee000f8081616038258001f0104c2c070330003e02058102c0762407c040b098580ee0005890261603849800110702c261603b00844380584c2c07700045400b098580ec005484416130b01d80002058902c0704b0000424098580e066000081624020580eca40102c26164201dc00110102c260003b00005030584c2c076
  | 7, 0, 8 => 0x88081613000580ee000882c48130b01d90c020584c2c07033800040b09bf02c0760140c1c0b098580ee004300816130391d805035002c261603b80054020584c2c07600254040b098580ec000102c26980b109948021c02c261603b800040b5384c2c0760000816130b01c38c860102c26980b01dc00a40102c2616213044040b098580e097
  | 7, 0, 9 => 0x816130d8580ec02058e808130b01dc00020584c2c0795b290040b098580e0670000816164201c12c005200816130391d80002098590807033000040b0205908076004c4040b098580ece85200816130b01dc00020584c0e476cb000221f0584c2c07600008700b0981c8ec000102c261621019800000102c264223a800040b1d04c00076
  | 7, 0, 10 => 0x816130b22c84c000102c260003825800002982c261603aa18040b098580e47700000040b0b10812a00000082616210195480205ac0261603b80004a0058902c0764300816130b22c0ee000108816040b01d8050305890261603b8010c02058580e0960021804130b01c0cc000102c26980391d800000102c261b0b280016130b2100e126
  | 7, 0, 11 => 0x102c0821098580ee000102c74130b01d822025002c261603b808700b098591607700290040b0b01c12c0052008261603819952110102c261603b8014802058102c0760000a220b098580ec000102c26162111d8040b1d04c001603b800000205810260050000016130b10824a000102c260723819800021c02c2c0704b0000438098580e066
  | 7, 0, 12 => 0x102c26980b01c8ee000102c08161901d800114302c261603b00016134c0580e1263a0081604098580ee000102c261603a71948020584c2c0723b80004134c0580e0660000816044c0580ec000102c261603b398043f1c02c261603b800040b098580e3d60004416130b2100ec021c02c26160391dc00380584c2c07093044040e0584c2c077
  | 7, 0, 13 => 0x816ec098580ec000102c2616038c18040b098002c0704b80022380584c2c0760002c26160381824c110102c48130b01dc00000584c0e47092800040b1084c2c07600000220b0985884a000104c2c280381980002058580e09033000040b020580e06600000040b0391c12a0000008260723819400000102c080723a800040b0b01c12e66
  | 7, 0, 14 => 0x9400b098000ec000002c2c070484940000098580e06092800000b020580e125000441613460580ec000104c2c8b0381980002058102c8b03b00000020b01c120650000004040b01c0ca000882c26980b01d80002058102c070a3000e8020584c2c07600000040b0b2400ea0008a9016130b01d800020581026000b300816130b01c8e067
  | 7, 0, 15 => 0x81613000300ec020702c2616038c1c00025002d301603b008163a1204c2c07700000040b0b01c28a000584c2c0723849800020584c2c07903000a6020584c2c07600110220b098580ec000584c2c8b0384980002058580e4704b00004130b01c8e0660000816040b01c8ec000882c261603819800020702c260003b00000110584c0e475
  | 7, 1, 0 => 0x290040b120580ec1f0102c261603a71d2a021c02c261603b800220b09859160760000816cf098580ec000102c261603a7d8000205890260003b0081c0b09a142c07700000220b0b01c12a0000044261603819400000882c081603a844040b09859080770102c48130b01c7ae020702c261603825c040e05810261603b809400b0204c2c077
  | 7, 1, 1 => 0x40b1222c0ea020584c000c0b01dc22021c02c261603b80816240204c2c0770000816130b01d32c00000081613408594000001281301603a800040e0584c2c0760007c040b098000ec000128016130b01d800020584d021603b00152020584c2c07600044040b0985884c020702c26000b01dc00110584c2c0723b009400b098002c077
  | 7, 1, 2 => 0x81613002100eca90128016130b01dc3e020584c001603b91022020584c2c0770880816130b01c0ce000880816130391d822020584d181603b800040b1204c2c0760102c26160381990e000584c2c07030dd8040b1204c001603b800000b020342c0750880816134c0580ee1f0102c261603825c3e0205810261603b800040b098302c076
  | 7, 1, 3 => 0x10881604098580ee0000008700b09801422020584c2c8b03ba18040b098580e097000081613001f40ec0008808161603825800110104c2c070330002202058102c0765200816130b01d9ce000104c2c070332180000098580e061ba808160409859080770000826fc0b01c0cc0000218040b09801400020584c0e4795b009400e0584c2c077
  | 7, 1, 4 => 0x254220b098580eca40102c08130b01dc00020702c268403b07c040e0584c2c0770f809400b098580ee021c02c261603825c00020584d300003b000220b098580e1c60f80816cf098580ee000102c261621025801310104c2c070330081c0b1204c2c0770880816130b01c8ee025002c48130b01dc00000102d4e1603a80148020584c00076
  | 7, 1, 5 => 0x4380584c0016600008261603819b0c020581026161901dc0002058e8081603b0081613001f42c07700008440b098580ec000102c260003819800860102c26000b31d148020584c2c077
  | 8, 0, 0 => 0x102c2616038258040b0204c2c0760000816130001d422020584c2c0760004416130b01d4040b098580e4760002c2616038494040b09859160760000816160382540002098580e0650000816040b01d4040b098580e0660000816130391d4040b09a602c0765200816130b01d804380584c2c076
  | 8, 0, 1 => 0x20584c2c4254300816130b01d8040b09859080760f80816130b01d8040b1204c2c0760103816130b01d804a00584c2c0760000816130b01d4040b098002c076
  | 9, 0, 0 => 0x20584c2c075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x568549801c7ef00000037a37eedffc347ffc000defc0077e373e
  | 0, 1 => 0x3fbffe3e3cde800037e3010ff8e0437e301023f20de6de1d3
  | 0, 2 => 0xdc0c09e6c263cfffc00085c811dc0df20003ffffffe0437a372e
  | 0, 3 => 0xfff98f37e301020723040007efde8dcb9dbdd27000dfbb7a3000
  | 0, 4 => 0x207200485cffffff20477c37fcdf8dcfbfe3ffede8c003fff811
  | 0, 5 => 0xfff0043fe3f3e0003fff7a362cff8e043fff000ff8fff95bd7ef
  | 0, 6 => 0x7000085c8d101003437e37fe0001fba68262cdf8000001c1c3
  | 0, 7 => 0xff8fcfb7e301020f200ffbc000df8c0437e37fe0001fbbfe3d36
  | 0, 8 => 0x64f670f7e37fe9b0874ffffe3cb8fb82ea5ead9bb7b8f4003ffe
  | 0, 9 => 0xfffe344800800de8dcb3ffc001dc7c09fffc800ffffcfffff73e
  | 0, 10 => 0xde880037c37fcdf8d4d80037fefff804001c7efdf88043fff811
  | 0, 11 => 0xdf8dffbfff8112102043f3ff0b0001cbbffc801ff8f8f3ffff3e
  | 0, 12 => 0xb87b826ede811df8dcfb7e372efffe047ffc810ff80001de1810
  | 0, 13 => 0x20720077a3000bafb8bc000fffffffffb7a362cfeffcbf7a372e
  | 0, 14 => 0xfc7fc277a30000007fbffff7eebbfb86f7c37fc77874d801c001
  | 0, 15 => 0x1000426c2608dc0dc2001c0c1df8c042e9ee2dfffc0437e0000
  | 1, 0 => 0x2307ffd526dc0d8226c20100009fff7e3536df8d4d8000811
  | 1, 1 => 0x568779e6c27fc56f579f70300098098237e37d85685fbeee2e3c
  | 1, 2 => 0xfff23066c2618ffff4d80e0036fefffbfffc81098098b1dfdd37
  | 1, 3 => 0x70b277c37d89b080400019c3ff8e04ea5e811007009f703000
  | 1, 4 => 0xdf0df63ffd800df8dcfbfff7c8fffd4db7036085685093fe3fd8
  | 1, 5 => 0xfff779f7c301076f779d5a17ee568579c0007eefffff615a1524
  | 1, 6 => 0xde8d49b7e371856f0003fff526df8d4980000c023f20d3fe3000
  | 1, 7 => 0x9b0986370370857854dbfe3f18ff8fcfaec2e3c9b09ff15a1d37
  | 1, 8 => 0xa97a86001c7c8fffe0de6c262c448470bfff72e207209eefe837
  | 1, 9 => 0xff88040000837fffd8f26c20000000b2770370820f209c00062c
  | 1, 10 => 0x9b700037a262cdc098237037cbdf8df615a00002072b240017ef
  | 1, 11 => 0x568579a6c27fede8dcb9501526fff98b15a1d2744047000007c8
  | 1, 12 => 0xdfbc0c0034fff98226c2010dc700015a172e2072b277e363c
  | 1, 13 => 0x64f7f2f7c363c447470f71f7ef00718b3fe3e3cdf0c043fff7fc
  | 1, 14 => 0x70d9fd9d38878b27f1ffc9fffc0437c37c8dc0dc237a3526
  | 1, 15 => 0xbbfa04e6c24340071fb26de7ff20f209ffe3837de0dcb0000027
  | 2, 0 => 0xff8f8f2ee2e3e23820d80007ecff8fff3fff7089b098f37e3708
  | 2, 1 => 0x18b0000fef5685fbbfe3ffedc0dfbc0007c8768749bfffdf7
  | 2, 2 => 0xdc0dfbe6c2434a978b6193d8039b09ffffff7feff8f8626c27ff
  | 2, 3 => 0x64f4703fe363cfc8ff23fe36089879f2ffe39d3ff8ff63fe3010
  | 2, 4 => 0xfffdf63fe383423820d371f7cbff8e743ffc62cffffff08e0810
  | 2, 5 => 0x64864088fc810ffff8626c062c64860000019f764f6003ffd1c0
  | 2, 6 => 0xfff00d37037ecfff200f703500fffe04c8fc034fff1fbc000803
  | 2, 7 => 0xfff1f2001c00364867026c2e3ffff070f7c363c20f270f703fcb
  | 2, 8 => 0x48062c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16914887fc7bf1ed1e8bfb7fe20040203ffc7a2e12e1747ec73f
  | 0, 1 => 0xe177ecbe7dfed1e88000000e00e10004801d03b00fc134182
  | 0, 2 => 0xfc4ff746c863dfffff8804801dfc4ff0000385dfffff8bfb7fe2
  | 0, 3 => 0xfff1efc7ec722e04e30000001d1e91c885a4522000e103fb7fe2
  | 0, 4 => 0x4801dfff1efffdbffd1fb1c8bfb7fe2e00e103803840
  | 0, 5 => 0xfff1efc7ec73f0000077fb7fe2fedff8bffffe2e00e1007fc7bf
  | 0, 6 => 0x1ff1e8b85b8dde16e377ffffe20000000680620fff1e88134182
  | 0, 7 => 0xffbfdff803840009000bfb47a2fffff8bffffff1ff1effda7d62
  | 0, 8 => 0xe4de7087fc7bf1b21883ffffff189180ba5badd1b218f4003840
  | 0, 9 => 0xe04e3038038401e91c8bffc7bfe3be1ffffffe21fb1cffffc7bf
  | 0, 10 => 0xfed1e8bfdbfe017b14fc00385dfff1e8804801dfed1e8bffffff
  | 0, 11 => 0xfedff8b84b85d00000007247021fb1cffffc7a21b218f7ffffff
  | 0, 12 => 0x180180004801d1e91c887ec7220120077ffc7a2fed1e88000000
  | 0, 13 => 0x120077fb7fe21a9188800001dfffff8be83e601e91c8bfa7f62
  | 0, 14 => 0x1c01c03fb47a2000e177ffffe2189180bf93fe0169148804801d
  | 0, 15 => 0x1200746c86201c01c00010080fed1e88680620fff1e8bfb47a2
  | 1, 0 => 0xe103ffc7a2f80f90000000000000747ec722169148800001d
  | 1, 1 => 0x169f5887d87bd16d168bf13fc01801803f13fc016914fc6c863d
  | 1, 2 => 0xfffff88600600fffff880ec03ffedff8bffc7a21b218f45ec53f
  | 1, 3 => 0x960a77fdbfe01b21880003840e00e10384b85d03b00ff803840
  | 1, 4 => 0xfc4ff03ffffe2ffbfdffffffe2fff1e8bf13fc0169148bf13fc0
  | 1, 5 => 0xfffff8b803840f6df7887b47a216914887b47a2fffff885a4522
  | 1, 6 => 0xfedff887007001ff1e8bffffe21fb1c8b8138c003b00ff803840
  | 1, 7 => 0x1b21883f1078017b14fff03f40fe9fd886c863d1b218f45a453f
  | 1, 8 => 0xe96eb747fc7a203b00fc6c8620e4de70bffc7a203b00fc0ec03f
  | 1, 9 => 0xe00000000001dffffffc6c86200000077f13fc003b00fc6c863d
  | 1, 10 => 0x1ff1e8bfb47a2fc41e03f13fc0fffff887b47a2e04e37400001d
  | 1, 11 => 0xf6df7887fc7bffed1e885a4522fff1e885a4522e44e700710780
  | 1, 12 => 0xe1740c803dfff1e8804801dfff1e887ec73fe96eb77ecbe7d
  | 1, 13 => 0xfcdff0becbe7de4de70bffffff1ff1effe83e60ff6ff83ffffff
  | 1, 14 => 0x39379c2e96eb77f13fc0fffff8bfdbfe0fc0fd03da7d62
  | 1, 15 => 0x900086c86201ff1efc7fc7bf009007f80385d1e01c8000001d
  | 2, 0 => 0xe00e1746ec63f02900887d87bdff6fff7ffc7a21a018807ec722
  | 2, 1 => 0x7400001d169148bfffffffc4ff74000000f69f58bdb7de2
  | 2, 2 => 0xe00e174480420e96eb778278420000077fffffff80f9006c863d
  | 2, 3 => 0xe4de70becbe7dfc4ff03ecbe601cd1e0b803840e00e103803840
  | 2, 4 => 0xfffff8b8cb87d03200f7f37fc2e44e703ffc7bfffffffc000000
  | 2, 5 => 0xe49e5080ec022fffff886c863de00e10000385de4de70bffffe2
  | 2, 6 => 0xfff1efffdbffdfff1e8bd03d40e09e1080ec03ffff1efc000000
  | 2, 7 => 0xfff1e88024002e44e7006c863dfff1e8bfdbffd04d060bf13fc0
  | 2, 8 => 0x6c863d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 321 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 321 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 321 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 321 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 169
  | 5 => 1746
  | 6 => 2754
  | 7 => 495
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6a3d32456a1d573265f433116191b2265dfd90e25c9a928c5c64e9a85badde685a7126735a361d9d595d3733592f8d205833dc5257e1bf9455fcc01351a6997a4ec767974e910efd4c941e0248600512485c29a54777ae664685275343f71f8d3c21627d3bf711ba3ba962473902305d38f02d7e3715880d3701eb80348689653475650b33db25e32fc5b0d52b9d839f29fab55229901a86295e1a2a27d65878272108e926ecbcc9264e9f7824a108d920028a441e18c2521b20fc8a1b17c36f17f7b8b1174d467b165be3c515c883371592940d1520074c130de71d0eee93f00d53d00b0c4521e40b63a8f90aca5e4708aee61e04f78c4104e8bf8001073ca8
  | 4, 1 => 0xc4895053c39742f1c31c7f55c290b274c17e29c4c09ef9eebef80fcabdcd5aaebd7a3257bb1b3f08badb5586b87bb9dbb873b836b70d154cb6a8c3e0b42f539cb413eeb7b364fb03b1822967af1317caad5ccc7dabe9dfdcab653589a97cabdea885898da7002b71a49119d4a31f51569f4dc0ca9db0eb9f9cfeb6409cbe59eb9c98fdef9ba156e8998b2e8b9858724c9355b7da9302a4f8914fccc98d38c3fc8c9ef8948c4d4a7e8981416c88d3b9e4861ef70985326a26831c5a1e80e6e64b80dd43257fdba14c7f803f307e3e1a4b7dbcf9a27c6e39f7797442f7775ccde57538b2ef738e0e8e72cf5af171fc5745707631076f52b9456ca2f0686a593d29
  | 4, 2 => 0xffbd9dcefe274a16fcf0501bfb801d6ffad8610df948e679f6d8b84df2ec6318f15eee2af0fe1f79f0320eafef19fb65eed2b6feed002e4eecbd5124ea088e49e7786263e5c802a6e36400f8e29cb145e27e3058e14484a3e08d7ff7df1bf6b6de59c87cde123f74d9d4fa93d9a81dbfd3e8ec52d3327c9dd25bc529d07db9c2cf746063ced0fa35cd33a502ccefcf8acc3d2e1fca079d7bc91f2c93c64c05ccc545754f
  | 5, 0 => 0x81b7af10810032f07bc34d307ae594507a259740782cb43077fb86407237de70702061706f7efe506e0949806d9bb7e06c660f306b5069606a5d305068a8d300652206e06492e9c06286fec05f7685005f5125705efe77b05e60df305deb13405dc4b3205c2178d05c1f5c5050d9b6604d3ae4904abd50d049c9524046f0bf6044a65d0043f4a4a03c308c1038a9d72035d59b10318e41c030387d802e9232b025adeac0248fc5802393f980232441d020d9c97020749fb01feba6301fd143b01ed165601d1ac900191b0910188f9690184130f0147308700ef67d2008bb38a007e99810074a89b00640404005a6992003efe1d002486a8001c2c4e00155b3f
  | 5, 1 => 0x1140698f1139ce92112beac810f1d9f410dcc4ce10d7a64f10af1e4510611b7c103df86b10255a4b0fd4c79d0fb599070f9ac11c0f73e8550f52d1c70f3d54160f392d110f18e8be0f06d8af0eeeaf3a0edac0210eca1f890ec949400ebf28370ea4f4920e7e7b480e2d2d670e0d4c800dd5e3160dbbaf710db1e1310da1cdc80d99ab2c0d9361ff0d4e98e30d41b3e90d1ab2060cb403ca0ca803f90c6141da0c5396d20c07638c0be4c27c0bb4a0c70ba5ca570b91f9360b6e545a0b63a8f90b4d35a40ad602010a7b09660a5c72680a3ce98c0a263e470a03b12509e256f409c8234f0964ac12092460b00907a1fb08fbf4e008dc13f908b77418082783b2
  | 5, 2 => 0x1ab83c321a9e088d1a5bf7e61a5409f41a4f1e3219ff7d2219f2eb4d19e3724b19cf018219ce4e4519c93ea6199bec2b194cdbb7194c069519499c4c193e6ba91918244118c3a83c18818acf18671d3c1837aa4917dea34d17a01433179c469017696eb8174c7d34170fc9e016c5eba716b9fe71168e02aa16053e9615e3685715d28ce515b7da551592940d1589b94414d9619114ce449b14c9e1ca14a30283146e722c145cb1c714359c0013e1290e13b735a013a8240813806f77137df2d613799935135e11ef12e6e382128176fd1247d199123f16f612320fa41201b65a11d5ce2111c893f011b9503c11927a61116f22cd116a9d2f11673c6c1144c6b9
  | 5, 3 => 0x24231664241efcfc236d2b7b2366f9972359d0932352f7d6234bbe0823040d7b22ef809922db48c022c3e7c222b775e822b25769229d4243228f94992224340c2206b8ad21e8b8c2217f8516214f9220214f805321232fc421125a9d208cda9e206eacd9204f646620422a35200e51e31fa4cf631f9607941f84cf5c1f543dd71eeab79b1e7611231e6e6ce91e3d57aa1e1c605a1e1261991e019a551df9bf4a1df31fab1dca1ed11db2c3561daea6641d9b98101d8351281d53c2641d17b1d81ce694e71cd580c11ccb14b41c9006341c716f361c3b4e321c1188441beccf241bdc75941b8d1c541b8cf97b1b49b9e11b10f1ae1af295141ad547571ab95130
  | 5, 4 => 0x2d3237322ce421a42cde49472ccdbc532cb0eedc2ca22e512c599ef42c4d409f2c40bd8c2c3804e72c0ff9602bfb0e3a2be22ec32b8a71032b66a2db2b5368772b0ae7e22acb3e162a9597332a87da0129fa177829f3a01b29ee0b3a29e8fa5d29e5c36129ddb17629901a8629458dc628cd2d1a28c8289d28c7831b28bf54f0288acb7f28335722280ec88127f494dc27e174fa27ca046727a5aa81277d24ab27700aa2275cb82f275162db272108e9271e368626d3f81026cc887026b7ff5126a89d02267cf25926240c7f2609d8da25f87e7d2592efa42580df9525654836254e9d2f251efb7824b09e03247dc70624722110244a18412445a24e243447f1
  | 5, 5 => 0x3796d2793783050f377df432372afd5637242c473704956c3703819036fafce836ac28a7366e7d7835ce44bd35522dba34c7543734afe876349c7db8349bc635347ba13b344425b734037ea633d7f2dd33b1ff4833a20999334f2b10332de731332a316d332104313313b38c32fef10a32f5b7ef32db521c32d7b03e325ba86231d360d131c3c0c7314858a7313b3f8331271b1730b24ab73044d2f8301af050301782be2ff284802fe214952fd968e92fd5ad312fc3a3322fabc6742f94d8432f8ceb922f53ddc42f2577ae2efb91b52ebab67a2eab57ad2dfe65a12dd932632dd205b92dc0d5a32db3dead2da677b72d7bd2092d51d3122d4fda512d32f88f
  | 5, 6 => 0x3f0c3ea53efefd693efca6023ec1c4193ec16d6b3e6e9bc23e5821fa3e3d75233e2c93f83e0604223e013b013df72b913deaaa7a3dd076d53dcb69c13dc769093d66fad53d3af1293d3400193d1fbf773d126e233cfc60d33cf1e3cb3cb494cd3c9a61283c8d8ee23c7efd593c7d98823c464a6e3c2635873befad393b9992233b57dbae3b3c02e23b325e613b31443e3b0a599d3ac2da663abfa9343a974c643a92dc163a7482763a6f49033a1652af3a0bfb033a07c29b39ccfebc398a5c2339828b6c397c6665397bd1fa396821a1395f5c5238d7c53238bd918d38b6f66938aca4ed38838a9138758c2238017eb737e311d737e07ec437bcdb92379d2d4b
  | 5, 7 => 0x47e6b06d47ca086547c6bcfe47c24a5a47c04a5047a3a555476144984741416f47406f3746b7f1df4695462a4675358246513216464bbc2f4639deba45cace5f4580fc13457db9be455ad194451f143f4515458a45109b1a44bb9d024414205a4412ae8843d4c28d437be68b437b781f4345e4e2432ea2e34304c77f42f873ea42cce5e842c74785429382df428519a4421c02b84208921741e32ca141b79632414d6907413c0eaa41307f0840ff6b4040e78cb640b105b5408e5548408978e24087e89f407cf5294067e79d4034fb49400010543fe5dcaf3fd482523fb44cf83f9d29453f8b00e03f4734003f3415803f2a8b6b3f1efee63f1057c63f0db0d9
  | 5, 8 => 0x4fdf71a74fa0937a4f7ff5cc4f7620dd4f510d674f26abd34efb6e9e4ef6cfc74ef37c8d4eee478f4eea14414edfe0004edd02414eae918e4e9e0d034e8356524e6e1b224e4e29504e2f3c294e07994b4da67fce4d9791c84d8e532d4d62c7644d31978a4d2c34134d12006e4cb3f8bb4ca831944ca5be1f4c9744f44c86fe0d4c6ba56b4c647de54c53598b4bf84a194be0866c4bd2c9204ba78f524ba3d3ad4b9ab7244b75ffd84b55bd074b2ad4ab4b2a2f054b0fd3264afc06e64ae440b04a1797814a14969849eed3c249df6e3f49975de249810a50497d5907497a988948c80937486d17ef485b2519484a93414843cef0482f971747fe1e6f47f803a1
  | 5, 9 => 0x56f7998256e2003b56d1373c56cb5321567d08ee56736622566be9e5566b6f5b565fe395561880625611d01b560d452855fdca8f55df3efc55d11ef555c53c2755a2ed885588b9e3551efe3e54e68ce654dd55bd54ce1cf1544a7dbb5428c6d25426e608541c746153ff56fd53b7270a535644585355eb295319dd5f531530aa5314680e5308937c52f2f62852d891b152aedbf15293528152727477526ef8b0526299b952486614523559d1523495fe521a625951c091705198c077518c533e5189d1c1514b7e55513de3705122ada7510ec69a5104bfa150f9b00050ea4b4350e16b7550ce21fe50bab4f050a7b6ce508881385085012f5037dc994fe2d2b4
  | 5, 10 => 0x60f79afb60ec2dad60a8ab996093ce116068daa86048cc3c603a1e25602e9897600525435fc4b3415fc29b2f5fc040ef5fb2147c5fa6c1555fa3348d5f970d2d5f8130e85f55a2e65f088e455f06a8df5ef74e1c5eecb1885ec310555eb9be1e5e8ea9d55e8ea2f95e631bd35e4806085e103a325df6068d5de4ac305d5d10425d4bb5e55d28b2145caf27b35c73b2215c6b479d5c1d2f8a5c1abe6d5c13f3e95be4a66a5bd5140d5bcd7c4b5b991b255b78e57e5ac963fe5ab809a15a9c872a5a79044a5a76da335a400a995a3bda3c5a3095f25a308b66599783e659738c2a59674d28593bbf265934015758cde540586f42c4582dea6a58133fc757232784
  | 5, 11 => 0x6a3d68df6a253283697359ea6972db716968d015692bd02a68a3ba846894693f6890523e6882ba0868791c16683987286828e18a6812c75d68111a2b67d8fdd767d3112e67c58fc767c5853b67b7ea56679db6b16744ebbc66bc6c11667dc0af666f037d66638d0a65f897e865b04df665288377651df9a2650e4fd2650e1f6d64f9fd6764c8303664bd234c64bca869648bec4a6486db6d6472128264586a636455e905644695ef643bb560642c624a641b07ed63ebcd6563d199c063911ab0638ccd68637299c36344af066323af68630a550262ec7f2c62dfe1a4628aae80624ab02361c21a5a61bdee3661ba5b6d61b590486191b2266181e962617184f4
  | 5, 12 => 0x73d7172873d19eb473cadf20739ccb74738e0e8e738dd4947383d7b97316c58972aee3ba7297103172824d6372544b8672535795724f1af37224127b720cbc8971f288e471bf467871b8bef17169cb9a710d81a070df6ad070b060f470962d4f707e1cec707aadf77017b66f700e64d0700822a76fcb7b816fc720696fbd0b736f7bfb5d6f7afd4a6f5efa516f37c15c6f1b19dc6eb1bb716ea465076e14a2926db1ba8f6d9ee1986d61df9a6d4418256cd5459a6ca8d52d6c99718b6c9327a46c8bd7016c3757a86c268d586b9046296b89305e6b58015b6b45d2c26b436ce66b1e3ae06b06d0226af3a47e6ac8472b6abfb4656a7e95926a6453d06a460f03
  | 5, 13 => 0x7bc3c2957b8856b87b8019247b7dcce37b74044d7b652c7d7b43812f7b26855a7b0f41857b0cbde97ac44f617ab5bc467a826f827a7db1577a4e2d117a4232407a2e0ebe7a18e89679fa049d79ebcb4579d7e5a379d197a079bcdff6799ecc12796fa6a6796e20637959e88a793216a87914396c790569317902df0f78e49d6e78b565887868edc9786083797844b0497826556777cd21b877ca88f6775271f6770b7a6877004c9e7700226576d7c04176b9559e7652d1bb761d3b73760713647602cb0b75db8562757b7e6c7552e4f675133e1174fb376774e7b00f749d4338746e6c2a745438857442de28743d6be174275bb174132f1973fea56073df5cda
  | 5, 14 => 0x8400f38883d6e3bc83d4bfc283b2b47c83a931c083876727837f56e7836523428353c8e582ea58a782e0322b82458d4f821b26c58209d28681fba61381f9740a81f9508681d2084181cfef5181c36dde8190cfaa819032868182205b8180cf67816d69d3815b56b9812e6cd580fe91ff80ed697c80cb9af980c7827380c08a348085c3a980623e66805d5dad805d1508805ba9a2805a7b7d7fb6dd307fa582d37f40748d7f225d0f7f18ffa97ec82a6f7e8494917e586c517e5304bd7e4c54767e36a1b87dd35f297dc684877da907637d8ed3be7d7d79617d6e984e7d662dfe7d4b283a7cf45a2f7ce19f687cdd93f07cb3c43c7cae83ef7c9987e77bca6baa
  | 5, 15 => 0x8e3bf9c38e3b7b5c8dfc93fc8de07e048ddf6de78d7a294b8d587dfd8d40b77d8d25a9f28c3c6e148c395a2b8bee8c338bda9d368bbec7b28bb810a08b9791108b7d5d6b8b7036888b6c030e8b3cae8a8b2e73108b2bbb298b1a65ff8ab14ca18aad4f718aa06a778a8d35ff8a5d7e458a3248898a2414b58a1814e48a0fa7798a06ba87899939578969aa93895a16808956500888ce526c88b85f01888cc99c88875765885c2b388841f793882f398e879d8a7b875971b6875267df874f45ad8730adc58710343586cf395f86ceecac86b2661b86998e1b8686d8198652f7d685dd28eb85c3cfe885be787685bd28ff85b1c8428597949d852bc2578480cd56
  | 5, 16 => 0x98cb491498c4dacb985923c79841afe6982c94cb97e8f56b97b995cc97b2c08297a7a7e89789c1b29774b543976f8e0d976950a6975e33b097504d3096d7204796bceca296b6bd0696ab92459680030a9630e4169628cb369628ad3d959c63f5955b75f59510251e9487bd599408daa49406f85f9367956493429dd0932de74893138ecd9311ef7392bf0f7492bbb62c92b9950292abf3a59291e3579285fdb792579362925671e391caf4da91bdb59a9196c7c49163d54990d86b5d90921a50907cd9f490740b839055971f904b9e869047605d900c4ea5900be6ee8fd8d45c8fae43b48f47bd3a8f1cbef18f0ef3688f028b4c8ef130ef8ec8c10a8e7d1efc
  | 5, 17 => 0xa1cccc1aa1a01b05a19c81cba15f35eca119c65ba0dd3c66a0c1a5f8a0b1ae64a095b8f0a0921bcaa079c529a05f9184a05a0de6a04e3727a011ad909ffbf8d19fb53ac59f73b1c19f0d1aec9f0607799ec42acb9ebbfe799e2ef1919e1d0b699e05e9499e02b4eb9dfceb899dd9a8f69dcc6ec59dbf75519dbf0f019db23b209db03e059dafe53e9d73ff4c9d30653d9d2df19b9d1ed74d9d105ea69cdc8b4c9cb87e849c84ddde9c76cf859c4b41839c2c979a9c2a20379bd98b619bbc46739afa4e9e9ad3e9e69aa782229a677ab69a51b46e9a4d47119a2031aa9a15cc4199df2a2899a2b4f7997726f59945a96e9918491499014cfb98e4126998e3ae42
  | 5, 18 => 0xaaa3097aaa7df6c7aa528395aa1fc700a9f5b7aea9d28a77a9bca4b6a9a815d2a99a3df0a9800a4ba96eafeea94abf2fa941a101a925fa8ba9063127a8c37962a8aad732a8a7dc5da899c7efa878620ea872314ea80af308a7f79208a7a0d543a758ce06a744cea4a74308e3a706558fa6b9ed13a69ce96aa69693aca661727ea638c0c6a6235c46a5e2e6eba5957244a542467ea52812d9a516b87ca4ff8acfa4d40c42a4c06d79a4be3941a4a930dda49eb563a47ced14a44ab942a42b3efea3ce8475a3a75314a3941d6aa38b724fa34ac40ea3467876a32d87a8a32a7882a310e517a2f0f080a25bbc1da23fe7f9a235a2a5a21dab99a1f95e65a1e6ffbf
  | 5, 19 => 0xb669ae52b643530bb62042acb5d442b0b58ee01fb5872e0fb57c9b8eb575ede6b5638a91b542d4deb50838c2b4e62e71b4dcaac0b4c7ea75b48c74c3b476f26fb43c4461b4397c37b41c3992b398de33b357f08db32db20bb2f47775b2d6a2c6b2ae0197b293cdf2b1e6cfa5b1da0d15b169230bb1221033b1097754b061f4ceb051714eb047c129b03666ccb02cef47b0028838afd380a4afa8411caf6874d4af19e220af081392aeff4a53aef48d68aec1b364ae84d4b2adea5036ade51463ad91cce6ad777fb0acffd7b2acf1d8d2ac97202cac870cd3ac0f104aabe35ad3abe11718abaf44c9ab88aa31ab6e768cab6555c0ab33ac5aaaae90dfaaa585d2
  | 5, 20 => 0xc1c36ec8c1a046dbc12493eec11d1060c1158a25c0cddd6ac078009fc0637e0dc06065eac04fcf7abffa1131bff52a8fbfb70f65bf703f52bf2046cbbedf850bbed05ebfbec77ef9be9e3788be579da1be4b4200be490dc8bd87f2a1bd3be6b4bd3895d6bceb7b25bca90c0dbca33fe9bc99c916bc6f0e54bc622138bb8432ecbb5abb65bb4f747cbb3c9402bb3a613cbb2f2d63bb057b37ba81c836ba6b54a7b9f699c8b9e496e9b9dc4f10b9829dbbb97a336bb8a9d320b87a6a88b85b6c2eb846d300b80e3248b80b4113b800892cb7fd72cbb7f024beb7c7bb31b757434cb73f4de8b73d0fa7b72bb54ab7055420b6edac8ab6eb161bb6da8888b6ba95a9
  | 5, 21 => 0xce1f3f58cddd6285cdaacd31cd7eec68cd72d1e4cd21186accf44f4fcc7ec2d7cc7ec0cccc3bb8cfcc0d481ccbcbb506cb7e50c5cb775ed0cb684bb8caca2cfaca868724ca1fae44ca079d7bca0474adc9b7c3cec9962ea7c925353fc8ad8218c891f25dc86c17d1c7af0354c77990bec7387b43c71eaee0c7018958c6f10c4ac6b85a27c6a6abe6c6870ea2c66be4f7c6696259c65ea494c64635bbc5ef8835c5b75d26c57e94d0c56b7f16c53a1950c52a0e73c4e6ca0ec4dd0ab7c4cc646ec4c2d712c4a20f21c49f25c5c448477cc4305a59c420f3a2c3989548c336fd50c320bd1cc3130078c27e8118c275cbc4c26558f6c22def1dc2294bafc1e87d72
  | 5, 22 => 0xd7e8f655d7889b89d777da9bd766803ed6f20785d6f1297ed6d7d3e0d6d6044ad6d5388fd6ca1044d6a07c95d6764facd66f61dcd6542f93d5cc19c8d5c8e8bfd504799fd4d1a487d4b1e973d4b1bd63d4aa516ed4414827d438b08cd428af8cd419c0d6d413079dd408a037d3db77f6d3db6d6ad388914dd383ec3dd37d5613d37518b1d36f6b70d3672397d305d486d2f93388d2b94a06d1d4c24bd1ba8ea6d1a93449d18b5db3d1859c96d1649fa7d0e55b8dd0de1865d0a94c1dd0a585bbd095ca04d0456a30d03b7fc0d0366ee3d01c007dcfc995fdcfbbd102cfafd96fcfaba595cf93b4f4cf8de8f3cf1697cecef4716eceeb09cccea5b8a2ce9f0d86
  | 5, 23 => 0xe017d921dfede6a6dfecff57df7916e7df51d39edf248e2ddefbc984def1fa4ddee195dfdee09ff0ded8767aded03b82debe42d5deb1fb93de983592de926a59de67abe6de64edecde277324de05ea33ddfe24faddd8eb93ddd107a9ddb18096dd8efbf7dd595313dd4ef7d1dd4dd929dd2369cfdcdf29c8dca247d3dc98abf1dc92d2d5dc67d176dc6744d3dc4273a3dc34ab12dc33ef67dc2fa2d2dbb42036db54a0addb2a8708dabc64e9da6ea6f4da51a09eda23f68bd9f00b22d9ac1f30d96eeafad95c1e44d95b7888d923e4a0d91e940dd90e9cb4d9092c10d899c68fd87cee6ed84c624ed84379fad83cdbead82fffcfd8114de8d802e2c5d7ed9b65
  | 5, 24 => 0xea029833e9fdf323e9d48aeae98d03aae8ff4a37e8d0f274e8bbf7bee89bcc84e8842226e85e1ba3e7ecbdd7e7d28a32e7cc954be7ca1a1be7839fd7e7465f1ae73ccbc9e702d021e6e89c7ce6bc515fe6bb5191e6b4f53fe6b1930fe69f4249e699b221e682d1e6e66188d5e61b17cde60f1119e5fd1eb1e5e92d01e5aacb6ae59c9ec8e59b5ebbe5812b16e53b431de5359626e52a219be51f3a1ce518c73ee5092426e4b5bdf0e3385748e31e6709e2ff1f2be2d5429ee28b8dd3e2564779e23611c1e21bde1ce21953fae21630dae2111ffde1fbfd35e1f6ec58e1f362b5e1e591fbe1a801fde17056e4e10ec1f1e1046545e0e94f7ae0a2b47fe05c9017
  | 5, 25 => 0xf4ec25f3f48277f9f46d8a21f45581d9f44b0e8ff430daeaf3dd164bf3c3c45cf3c2e2a6f3aecb12f34749b6f2f0c0b0f2aeb927f2a8e2dcf2a5df27f2715ea8f2702136f2582b2bf23eddfff2072642f2060891f1dce2b7f1c7b071f1bba7b0f1ba5260f1ad7cccf1a1740bf186123ff112c9e5f0d4265df06b2af7f04e7212efb7941cef9d4d04ef53bd46eed7c391ee852ea8ee20353eedf1e181eddcd37aeddbcd3fecd8456fecba0750ec894feaec6f1c45ec6cdfefec53dcadebfa8dbcebf26ed4ebd83b2febcef572ebc6e0d2eb84b37deb4da694eb3bff1feb11c09deb10711deabb4f0dea78932dea68ececea5fed00ea50d2c6ea4e3719ea2b3414
  | 5, 26 => 0xfcdcf109fcaadaa8fc9f0c4afc9792a9fc746b57fc6333e7fbfb31fcfbc315a8fbb808befba42881fb7c22cbfb4e8d0afb096be5faf8dcdefaee234afadea939fad63ee9fad49f5efac4e48cfabfc7acfaa9dec8fa8963e6f9ca0eedf9c171f4f9b8445ff990117af931b00ef9227923f8f0a6acf8d04e5ff8a6c03af8970279f8882524f87cced4f86b7477f82de479f80b6d81f7f2806df7ea5dcaf77b7c12f7774fe2f75d1c3df75bdc30f7472486f74602edf72cf0e1f71b9684f6f9eb36f6e4279af6d8adb0f6d696fdf6927c8bf6633c6bf65a8797f637bcfcf62d1c5af618fee6f613c6cef6067e23f5f575b1f5bf3aeff5a6d9a5f506d7e1f4fa86ac
  | 5, 27 => 0xfff8d2c7ffb39722ff93b63bff82e8daff5656e3ff43b351ff3283b6ff2fea93ff1867b9feed5945fedf85f5fe90e6cafe8d2363fe7d7af6fe4c9118fdf08392fd6944a9fd62a362
  | 6, 0 => 0x48b8b1c046f0bf604356f8b041eb74803d030a303aeef7703ace9f2038e35ff038d2775038c114b0377ae370372afad0362a7fd03605e700322b61c02faf5b502edbe8102dc252f02c4d18f02b7d74902aa9dea0299438d02849bf102831699028215af0267e20a025a5548025687ad02524f20024fc0240246cc45024021a3023ef854023de180022ec74602118249020b9a4601f7760b01ebfa6701e5f44701ce0a4801c994f501b4f39f01b24c240176ab7101733b760151c718014cd4d701383d4d012eba9b00fd529700fc204400dc438b00d5415c00aee6f40099ec3e00989ed80093e0a100804d260074a252005b512a003c10230034ddf800056c1d
  | 6, 1 => 0xb39a6880b249da80b0f3f790b0410e40afb23f20ad1e6a80ac680e60aaf61a90a83d3a70a79a3b80a5f70130a5e13fe0a4f53280a4e15b60a3a35b20a24a9240a14032d0a08433109fa3b3c09e256f409cf3cea09c8234f09bd739109a3aee80993e6830984032309819c3609801898097ce5e00962b23b095157de090e07d708a62419089fd9c60893e08408641424085e486a0843af180817915607f3401707c3c96307a6c693079cb2fa0790ff9c07658a98073e02a9073894f40728131f06dd16ef06b83953068ec322062606cb061d5d0105db9c1405c2aad805b23d13059a60b2058cd592055869790547c13e053ef257052c7e4104e9a550049d9b2b
  | 6, 2 => 0x10710c50106642801040c136103c26a51014f003100861690ffabc5e0fe962010fe011240fce396d0fb599070faed96d0f93b32e0f8070a30f797f890f68252c0f663cfe0f4f573f0f23f76d0f08354b0efdf3c10ed4e76f0ec102340ebaee920eaca0b00e926d0b0e89c5a80e8112ae0e6e92b60e5772410e50dca60e4130eb0e3447020e2159660e1a135d0e134ca80e0d4c800e08b9000e063d3c0e0315ab0df1bb4e0de35a070dc7bc530dbfd07f0db269fa0daa55140d8586aa0d59f8a80d49c5820d2fac860d04092e0ce9d5890cdbe6c00cd87b2c0ccf06a10cb403ca0ca803f90c4bebe70c29030f0c22dc7b0c0ecf6a0bfd750d0bcdf42d0b508eef
  | 6, 3 => 0x153225ad150df7d614f4359e14c26b9d14c0216514b7b1fd14aae80714a6b23414a4c4931488cf28147854be1466fa611464d7531425acde1415403f1410f656140658de13fefe8e13f0d7c313de89a113d1ffbe13ba90b513a727fa13a671bc13a05d10139d012013864cc2137a3b1513665c52134ed13e134adb4e1311a6fa12fe080012f8bac212e7606512e6967e12de21e012d6d15e12c3ee3b12bc9db912bb14d812b293de12ab435c12902265128b312f128266e1127f0dbb1249c6e812278507119638df11927a611184de82117815691171435f115f303e113075fc110fa48e10eb396710e9f47110c257b2109c79651095a41b1093e5501085cab8
  | 6, 4 => 0x1bda94ab1bd2705f1bc853511bc2d9a21ba8a5fd1b974ba01b87f9fe1b7b0f521b6ab4221b58d5fa1ae3feaa1ae17c581ac361be1ab98f221a95f76f1a5c81601a26f0d81a10389d1a083ce519ee094019e2aff319ddf34919dcaee319bfb27f198a66e01966ede9192525071920fe36191b49bd18e2385c18dd5ed618ba295f1869743c1857a142184f40971849c658183709d6183175cc17fcb75317ea053417ab26711760dd5a1721a7d1171d16a81701ef7216c9db7e166edb4a166b17e316533cf2162b5261161751111613da6815f3423f15edbdac15d28ce515ce781215c9928415c096f515bdd65d15966202158e7f7715704800154efe89153be2ba
  | 6, 5 => 0x23419d79232b2a2423115f8322edc7d022c58a3d22bd7a55229ac82a228be7e622724b2a22526ec0224867b32226e0be21ce839f21ca95d52182bb76216887d121546d85215430a3213a39e020df07df20d976f92092b5ff206766bd204943d020430dda20422a35202fb356202f102b201db5ce2017dfb11fe6b5b11fdcb9211faec6621f804df41f3d119a1eec8af51ea2845f1e719cb11e6868b71e51df871e41154d1e2d745d1e1340b81dd0f9471d7ff86a1d7dcd411d78c5181d6242091d3faaee1d2817b31d1e89a21cf8ebf61cf6de961cf4bd0f1cdd36261cd615481cb1a2c91c9e3c661c80c3171c719a5f1c507f9e1c4ba6a81c0f70781be65951
  | 6, 6 => 0x286f4102284bd6bb283f0ffc282ea4bd28178a2a28174bb7280eff9628015f4c27f4cbf127e3719427c316dc27b801ee27a4439e278afd17278a0ff92778b59c276c5b342763fb572730c647271c0dcb26f831bc26ddfe1726cca3ba269d1cb7268e51b52682e9122674c344266671542659db2825f3866f25dd97ca25be35cc25b93abb25931ece258cc98725779fac257736ed2552ce7c25157f6a250c73f124f8a68624eed28524c591ba24c47b0f2485c230246101f7245cbb2f2454684c2448687b241656ea24054e8223e559eb23e5580c23de2f3423da6aa723d2b7f323be2349239295472383bed7236d2b7b236c934e2363dc6f2356b8262352f7d6
  | 6, 7 => 0x2ee013912ed8a2292ec9477d2ebe6e842eb53a842ead14272ea3e0272e4440712e31575a2e13863e2dfe65a12df4411d2dcf700d2dc853b52dc0d5a32d9a67e82d8034432d6ed9e62d647a9b2d46ea762d45653c2d3db0672d32f88f2d2b31972d0dfcc72cdc473c2cc745e72cbe81932ca3ae342c9253d72c7c61762c7156e82c1def622c13f59c2c0ff9602bef1a112bd9f5c32ba428fd2b8618882b5bf8922b4844bd2afc17e62af25ba42ae5a8f22a6319592a4c06a42a2078a22a1a63f629fa9a9229d0300429c4b64e29af12c029aa82a929a7f8872995caff2952666e294d174d294891af293df5212936a49f2932dee328f42f8828a90fe9287443b8
  | 6, 8 => 0x37323257372bf1913720d7fa36fd3f8036c8ac1b36ac28a73657f3fc36373e493629c27235fa54da35e6f99d35d67b2f35d155d235ce07a035c3a9ab35a118f835761ae2356a32e5355dd7c3355108343530adcc352cfe7434ff48a034b93686348d479e3420cbf63415e35133cba9e633bd52de33b8d4e93385ed6e336b10d433329b4e3323789c330e4dfc32d7b03e32d0899432abd2bd326c9b263222fe163222ace33216799e31fde0bf31e48b2131d0dfcd31c166cb31a733263195d8c9317f27453179e0ab3142d1e931400558313e8e2f30ee27fb30b8edaa30b15ebf30a7eb2f30a103d8305b914b30595bfc2fe8f6d32fd247922f95c6212f5423f1
  | 6, 9 => 0x3cf767d53ccdd4703cb8e6183c8e92833c8e8a043c7c076b3c7becc63c789c573c65f63c3c61b9213c505ec43c5015903c30fd6d3c302c813c2396ce3c123c713c111c863bea60893bdaf3293bae251a3ba2a7ca3b707c193b6ddb433b5648743b45024e3b44ee173aff7c4b3aa3c6ac3aa1d6df3a6bdd0f3a67a09b3a08a31839f79c8639f23b4439d8079f39cf7d0b39ccfebc39c6ad4239a3ef09396af5ab39698e96395d7996392d86a038f99d6738dd859f38bc249c38b29cd737ebe10937e28eb737df7f8637da74dc37ce378937b848e437b403e437aeff14379f8a16379e153f379323e63786177437855671377df4323773fc14374f2ae4373c5a13
  | 6, 10 => 0x43ea5d1743d902ba43bfdb5243b05de243a5387d434b5973431db51a431d83034307efb443034f5e42fb81de42edbc0f42c8d91542b7d83342aea5704297f6484287af7d42796b1f4277d23b4249830a41e0a93841d80bf8416dcc4a414438e540d75a2740d45cfa40c6c33940a5779b408828f140832250406e0ea340503eb34024898f4016815f3f73862f3f5ae55d3f4634eb3f3aacaf3f36bb893f2f575b3f2c01463f219b903f1df3553f1c104f3f0767eb3efefd693ef5a9fa3ee8828b3edb76553eca1bf83e6ed2d73e4624383e3823683e0416df3ded5dcd3dd209733d97a9543d7cca673d5804fd3d3252f83cfffc8a3cfceff83cfb43bc3cf994a2
  | 6, 11 => 0x4adeac7c4a913f5c4a2066b34a199eaa49e47ad249e426e849cdb59c49b3c09f49b1555149369afb49264d2748f511f748cda31c486d09e1484d69e9482dc50a47fe1e6f47c0091547b42ffd47ac06ec479e5ac54791d3474784272047839132477f15a44772ccc3476859764752c62747423baf4722cda7471d72e44713af8846ebc5ea46de753746d030c246c295dd469db33a46894c2d4648b660462e82bb461e77de461d285e4605c57345f49f6145f286e4459eca234596788c4587abc745738ec045613a254538756a45155d0d44fb852e44e82dfe44c2162444bff7e544a7e5f144849bb6445293054440e88144375dae4425ecff440490bc43fa3b29
  | 6, 12 => 0x5159c67a5139d39b511b706f511544f2510f05c3510302ff50b6276f508a996d5063af6450520e85504983f1502f504c5024e414501df5ef4ff6684f4fce65db4fa054fb4f87eb1f4f74c6f94f577b814f45e3c44f3d922b4f2bed7f4f25ffbb4f0d04124f08f1d64ef2d06d4ee176104ecb40f34ebb82534e9f369c4e9be9574e77fffa4e67560a4e4c71f84e0dbc164dff5d574ded9b404de1ef0b4dd713ec4dbdef234dac393d4d19e6854cda2d654ccf06594cbff9c04cabd8b84ca784284c72ba304c6993d84c3d28c24bf6dd5f4be931384be671894bae19204b9967334b9682884b8931344b63432e4b34b85b4b0f153c4afc06e64ae8ecdc4ae22823
  | 6, 13 => 0x574126d65733016c572fcc79572e21c0570672f656ea332556da9a8256d68f2e56cfcce956c0833356bf682256bd5e795692bc1a568436f9566a03545630dba1561b999b561880625613db5256120ec8560165f655f7db2355d4ec4355d47ef655bab89e55a95e4155a6082c55816ed15567cb5d5558d2bb55557d3b5554ff6c5535b1925527e6fa55245735551d18f7550e2a4154fbd69354da555354c4fba05492894d547855a8547163f55469821c5466fb4b54042a0753f7d1d253f0815053de725f53a251f4535aed705357da8552dbc00752c961c052b83929529df5e0529d9db451e6052e51cbd18951c765b851a7f7de518c533e518a336f515a5ae5
  | 6, 14 => 0x5d9831195d796c975d68cb145d5db0445d56fffd5d36dd0e5d2858d25cf08ee25cee8f9a5cd0e86e5cbf78c15ca889a15c9b26015c460b245be846495ba866b65ba630ee5b8e33115b7cd8b45b64b39b5b567b705b426a7d5b3c47cb5b0c97635ac5be6a5aa854365aa0889b5a8e20915a82c2c75a7eafd45a7e8f6a5a71775f5a70b92d5a630e245a3b399e5a184e0b5a12fd785a0a182a59e8b5a759c9c2e359bf59a75996289b598100db597d5644597adac35967c2f55952a68f5940cbb95937e3655928ac565905b75358f3720558f21bcf58dd5fc058d0eeea58a9500a586c49c858676d6258649411585ae9a95831a0ef5806309d575f278c575b5a7b
  | 6, 15 => 0x6486db6d6447e8aa643b802c64366dde64214c8763a47331637ff73e636624856364e489634da66b634ab0e4633bd147633a00a6633956876310434563069edd62feed2a62ec7f2c62cfbc6c629c6b68626de0956267564361bc0a1561ad4594616ac4b0614e31ea612482d96115711f610874d860db804460a143f96078db0660769a716060f6be605c66cc604b0c6f6046c319602887c1601ba6245fa94c655fa7ec305f869b765f5c15515f1f35ef5ef32aa95ede0ee15ec941a75ec8352e5ec24ee25ec200445eb416b75ea031945e9ec8ac5e99e3125e733aaa5e5c63d95e4444f25e34b85c5e2a114d5e0bda2d5dfe2e065dbdb6de5dae20ab5da6b2e9
  | 6, 16 => 0x692e3a6f691c1754691bd7f0690ee1556909d0f968f049ee68c866b2689b1a4d6886569f68791c166878094268691f81686675b86845d86f682769476815d11968111a2b67efe32967eee85b67e92cd567d8fdf367d0cec267c5853b67bd662767ba10b067afbafc67aa494b6793abb4678e1b8c67302e556720058f6715fab0670a1a236704a05366fd6d6d66f7ca1166f6982366dd966c66cc3c0f66a053e766795c2866643a2466641d3d664433366633f6ab6629ff916626aa266618a534660d30a965c0ab9865b9d90b65b6719065aa275b6581c43865758648656cd75364ffb27864ff88c164ee17b564e6368e64bc73c964abcd316490e5c7648bec4a
  | 6, 17 => 0x6ebff4bb6ea947a16e98fec86e913a6e6e8a1b9e6e7b571d6e719bbe6e682a446e5ee4876e5d84076e59f2806e515aa26e01e2966de4b9b46dde2ab66dbb2dbc6db8e4e46da704e96da330a76d9dff646d8597f56d80e2086d66ae636d610c7a6d5554066d263ee76ce9b7ad6cbb671d6cb3a3c46c93508d6c84d4d26c8104156c7b6cdc6c791ce86c71e2096c67c28b6c6329846c49f43e6c21b6ea6bfa68e16beba3996bafb8786b8bc5d16b6cfc986b56a6106b453c316b4302746b42a0846b28cecf6b1774726af7d1df6af25c8e6adfe1296a6279476a592c6b6a3f452b6a3ab6476a25118669e3424769935443699035ef69788b916967c64169428e05
  | 6, 18 => 0x74a70f7c74a418337491a27e748d1c337461500274519b5d744373fa743d6be1743bb32174316320742b5d2273d106e373b6432573a32292739a4892737247e473648aa173397fa773151e0e72dbea2872d868a872d4577872ba23d3728e1042728483197260bd94725934757252fbdc7246f31b7224bead72247109721e3a54721316ac720e8a7271be67f071b64eb17195e1b9717156207143b1fb711da4617112412d7111f5d77108277770f6a65570f01f9870d5ebf370c4919670be461970561bff704b57ba703950f3702e14286ff958516ff6ba0e6f8ffa6e6f7eb70a6f524f406f26e7d26f149ea96eff0b5a6edab9be6ed774396ed249926ec08619
  | 6, 19 => 0x796fa6a679224de4791ff339791f18da78ffd6ec78ee966c78e6e9d878e42bde78d7176f78c4d40178b39ca4789968ff7890086978880ea27886a019785153dc784d236978402b4b783eeb3e78300e5e782521f37824b799780ea7c5780bec8e78015b4077f4742077ee5eb577e7279b77e6f05c77e319c377d759c877ccbcb777bb625a779cbd75779787997787ee5d7781290d773a6b01771f2deb76d66db276c1ada476c0c9ff76b3a45a76b32d597697b29e76897b2176706d937625fa88761da8ef76105a5b760da774760213db7601ee7575eef01775dd2f2875d0dfab75a9ceb2755d836275312fac7520eb017513e9f874fe9bed74e14ff774c71c52
  | 6, 20 => 0x7e41818a7e0d5cb57e0a91b67df6bfde7df4f7d97df05e117dde7c1f7dd827d17dc654b37dac210e7da826697d7d6f4c7d770d517d6e984e7d579d527d4fb6c17d037fe97d011d587cfc66f87cd7f1e77cd71a4c7cc6a5ce7cac72297ca69fac7c89c1b17c5c37947c597e387c4c31b37c4215b07c33dd857c209fc67c19a9e07c084f837c0675237bfdd5507bfb40777bc908c97bc1b8477baa4fd47b988e297b2907057b22a3867b0cbde97adb5e787abe78587aafa8be7a9b536d7a8ce3ae7a847ae57a742c7d7a18e8967a00701c79ed0b5279ebcb4579e8b27b79e36cd479d197a079c4b7ca79c3ddef79bcdff679a9aa4a79984fed79950b1a797c8e8f
  | 6, 21 => 0x830a719d82f323ce82d0256482aa5c5f829da8e5829b97de826cac6182408e48822dddfb8226718482137956820327038202ddc981fe2b5881fc51b981fb9c0781d0acf681c59d0c81ac4a3181a2d5b5817ab7b081622a4e815309878150cff181234491811e803b8118f0138111c8048109f86e8109c4aa80ed3c3280d0ba9e80d06f5b80aaa7f8809f186c809c91f88092c7078085c3a980674573802b286e7ff327847fdc93b07fc4d3b57fc2600b7fbd10297fb17ead7fb105ae7fa384477f95ded67f9023447f818cce7f7bab317f728a1d7f6a50d47f00f0017ee6bc5c7ed8e3a27ed561ff7e6c312f7e5f85ec7e5bb52f7e47f7d37e4552477e453e81
  | 6, 22 => 0x889f0174889e77ef888e55748888894a8887576588856882887f5064887421cf8862c77288578ed988523ee1885206a28843c1e18830a61287f5aaef87e8588e87ce24e987bcca8c87b49ac287a9700187847fcc8784056b876b92fb876a4c278759efdd8758f1ca874ff2d9873ceed18726d9dd870a5d2886f9889486ef5b9c86dbc49a86da775e86a7f61686a4c3da864d2bb9863cd9078603f16f8600ed0585ff490985f2971285a265a6858d86bf857cd618853e63e6853a8cff85208b2584c2d98484b257af8498240a8495433e8486c9ad847d056b84507ccc8434accd842f65b583f8eb6e83deb7c9838e6bfb835b2d91834713e68324a54283216166
  | 6, 23 => 0x8de07e048db0d2218da30f308d8500ee8d6a55b48d5972ec8d50220f8d4c2d2c8d3ec7b28d30d9768d27fdf38d0c5e4b8d06c0ea8cef5f288cd92be78cbf682a8cb01c8e8ca90a328c8662a18c5f2bff8c5812648c551af98c459b858c44f85a8c339dfd8c332f018c2c90108c13f2388bf2a1508bf123998bd1c7a28bcf563f8bbd515a8bb810a08b9791108b8be3f58b7d5d6b8b7203368b6c030e8b61cc398b0b9d198ab9d66d8aa7806b8a594b318a3248898a2dbd2f8a20eeb18a18ca1b8a0fa77989d06a0189bdf48489922a278969aa938963fdcf895a9973895838bd893e051889342ab9892caabb892a728788e695e388c7503d88b299b588a5ee63
  | 6, 24 => 0x92cde78092c7ed4c92c6e9dc92adb9a792a389ba929c5f4a9293b0c6928aab73925ba5d7925ae5bb9234d2fa922bfcb092029aa091d583bf91ca21e691c7877591a8d7d3915d4478913ff1f09134e3a79122667691225c2090c9310890c512e0909304c0908f2a879070db0e904e32cb904b9e869046e24990358bef9031bd819023b1309022a4c9901b544790177f6f901575bf8ffb421a8fe9e7bd8fe318a58fdcac138fd40b788fc220038fad12ff8fa87d768f57db528f5201f08f3f1c848f136fe58ef130ef8ecff9ed8ea0b1208e9ebe7f8e8440bd8e71dd088e6e7b068e612e818e46c39d8e36e8ae8e1cb5098dfb50e08dfb2ff38df3363d8de1263d
  | 6, 25 => 0x97dc313497ba5512979de6eb976950a696f0662596e0f4a1968f64de967f6249967bcd379661eed396524947963c66f1963660d19609884a95e1e5d295c95541959c931f9599ebf89588a9d79586fbe39580ab3e957ee0a1956cc83e9562db979560c342955d5347955b6de19553dd50954c8cce952a056b952309f0950efcd094f2e2e794cf060b94c2884594bf93e894bf592d94bb887094b535f89491b8bc94846071947513f29474d8e2946a64f7945ca843944be3a694493f51942627f4941ee1eb941b7f3493ed4d1f93b0ee0093a8602a938503d9937d86cf9376079f936795649363532a9351f8cd9339a36f9326790f930672ed92ed360592cefe8e
  | 6, 26 => 0x9f2d3a2d9f2b12ff9eee28b59ec73e5f9e5b66339e482bcf9e3a46d59e3895129e1cfa8f9dfdb56e9de48b7b9de4530d9dcd526a9db31ec59dafafae9da1c4689da0e0c39d7984c59d614c9b9d2df7a29cd4da779ca6fc9c9c86a96d9c7df8559c764aa59c592dbb9bd98b619bcc267e9bc9b0c29bb4d83c9bb2b4429b8726409b43879d9b122af09b1179e49af456e79ad11c2e9aac4db49a8c1ba89a86c48b9a58beaf9a41d7f59a40ccc199beb7bd9999b50899847883996e27069964d93b994aa59699394b39992c13b4992709df990c615598e31a8a98dc7bc098d3bd2198ca0cb698b3175498afd91198a98f79989e7eb4984032e6983706ac97f6f827
  | 6, 27 => 0xa5df51eda5aa8d49a5a1cebaa566d3afa542467ea528b15ca52812d9a5200d56a5115e80a4c49a05a4ac6f83a496bbefa46842a7a45b6302a3f876e6a3e6b0b6a3e4d42fa3ca28f5a3c9ec13a3c571d5a3b891b6a3a39ea2a3a2d0b4a391eb4ca37b01b8a36e45a1a367dc5aa34da8b5a33c4e58a32c4877a31aa30aa2dd222da2d49799a2beff40a2ba63f4a26b2a7fa258f19fa21828dda217992fa2103d09a1f60964a1e4af07a1d2ad0ba1892c92a17670cfa166febea164af37a156ee6fa151b45ba102bb4ea0ba5806a0b1ae64a09c5871a0973221a091896aa08a70ffa068c9fca0374ce5a027bbe7a00937389ff26b249fb8789e9fb80bfe9f3e903b
  | 6, 28 => 0xabb46e0fabb45ea5ab7e85adab5d1c2fab525bfcab07f9e6aaf06b9aaacd86cbaab7463eaaad0435aa8edb56aa84bb06aa8483f1aa3587e2aa19ff0eaa0d13c0a9fff9b7a9e151f0a9bc9208a9bbec86a9aac444a9a0ebffa96ded2ca9493c55a927c08da9108defa8f34a0ea8d54829a8cf5dfea8c598eda8abc814a89a8baca89a13eca872fadba861a07ea85fffeba85ace74a845cc46a83e1d7aa8338b9fa81cb89ca80c8279a7ce71a2a7bc178fa7b6c8dca7964860a790a964a754775fa6f70defa6ef3f4fa6bd2373a6ae060ca6a6b58aa6a2efcea69a4b19a6919571a6754900a65b137ca6540573a6475837a633deb9a60ddcc0a5f98592a5e2e6eb
  | 6, 29 => 0xb34ea47bb34dee3bb3468c1ab32ea91ab2b1de66b2a78876b2827395b280734bb22fa8eeb20b8191b1f3c0c1b178269cb14e5d99b14dad36b14c59dab1232236b110cd9bb0df6dd2b0dc6c4db0d5e014b0c206e9b08941aeb07811f1b061f4ceb00a894baff98849afc4ac7cafa604d2af9d0848af5fea50af5dab68af4377c3af339d49af321d66aefb2d1aaedd2fb4aece167baec03f88aebb7b91aeadde77aea60be3ae94b186ae23c967adffad69ade83529adbf038cada11da5ad67c1d6ad421112ad2fade2acef77a5acd804f3acd748c1ac88a4d1ac3a71beac2f64e8ac24ce30ac1b7ddbac014a36abee60bfabe6cf24abdca8cbabc43c6aabbfa781
  | 6, 30 => 0xb9bbe0a6b9bb41fdb9a10e58b9853ea7b97e0f85b97a764bb9346adab8f4878eb8ddec2eb870104ab860bf69b85fb9fdb842626ab831edecb813d797b8027d3ab7fe2bf0b7f7eafbb7efa210b7ef6653b7ab9632b762e6e3b7624c2fb72bb54ab6f53a3bb6a7278bb6a503fbb676678eb655d6a8b6181962b6176c05b5fcb30cb5faffe9b5fa0f17b59fecddb59c31dab5634e29b551f3ccb54a85c7b5414545b52859cfb4fccbcdb4ce5c24b4a668b3b480edc0b45f220eb4481401b447f6ffb433a2b9b42d25abb4196f14b40c11adb40814b7b3fcfd5fb3f9923db3f0be14b3b3557db39a3af3b39921d8b387c77bb3835d26b37ea86eb36f9c8bb352387a
  | 6, 31 => 0xbfd688c9bfb70f65bfaafa24bf9c4780bf98b147bf7ec9c3bf6b3dd6bf64338cbf36c286bf2a503dbef1a836beed01c1bebfd32cbeb385e3be98f3a0be79552abe75f5e5be63ea92be16b546be126d81be124b7ebdf68c99bdc04f9ebd7d7036bd6ea68ebd3b319cbd3895d6bd1cf6b4bcc24789bcb645d6bca837e5bc95182ebc8e0440bc7ca9e3bc78e1afbc77d59ebc67f6b4bc5f6c20bc5958d3bc45387bbc411a1bbc306c4dbc2b5e53bc1842cabbe9d54fbbced012bbc0772cbb9f5a6abb4d80a2bb3c9402bb3a4e59bb057b37bae2498dbabecbbdba700d75ba43f2f9ba2e0454ba2312fbba154586b9ebfdb1b9d5b887b9cace0ab9c85841b9c7af9b
  | 6, 32 => 0xc6d281e8c6c9f784c6a355a6c695ea8ec690ef04c68f306fc67ea0e2c67a4c2cc5f1a1fbc5c844b6c5c4934fc53f25e3c52dcb86c52a458cc52012c9c5179e92c50e6bb0c5095a34c4ef268fc4ddcc32c4934d9fc4845f26c4808260c43a4e4dc3dd581cc3acbcdac353a0acc346c10dc33598cbc3290eb3c3106c23c30edb0ec2fd80b1c2d7960cc2d2d611c2d21151c2aa6df2c27b511cc26a4363c2663a82c224e873c1ead472c1d246acc1d0a0cdc1c87aa1c1c6aa9ec1bbf05bc1b26b86c1ad7842c1a05e39c1975700c181b672c16b656ac15c5108c14789fec11f9581c0f78982c0eb23b1c0c8ebbdc0912a16c07f6a4bc06065eac05025cec01b3262
  | 6, 33 => 0xcd600ed6cd3761bacd242b7bccc216ebcca49a52cc7ec2d7cc7d14fdcc6a6943cc4fcb72cc297c0fcc286e7ccc274cf7cc262de7cc1a38e1cbdd550fcbc9f0e3cbc1b967cba4b0c9cba260b5cb882d10cb76d2b3cb5fefc1cb45bc1ccb31c7a8cb16f860cad3d7aacad0e089cab5addeca8a9bd5ca724c08ca31faebca22d817ca141635ca1328bec9c09300c9b11c48c98e72efc97375c8c96698fec961815ac95430a7c94c6e5bc94157b6c9371581c92a959fc91e774cc90f2ba4c90d43bac9089eaac8be71d0c8b80dbfc88fb206c7af0354c789af95c776e2f4c773e526c771409ec75caf4fc7466954c6fe0feac6f0a646c6e3dc45c6dd3ed3c6d30339
  | 6, 34 => 0xd384820ad3806238d36f6b70d35d9e00d355ba16d3461684d32be2dfd31a8882d30b1a27d3080b26d2ede524d2dcf884d2b5907fd2a75d87d2a29151d28d29e2d27e3b2cd27bcf85d275f440d263e949d25a1b65d23fe7c0d22f2aa9d22e8d63d220f27ed206bed9d1cd36f1d17d3b12d167e2bdd160923bd1555935d12f25b1d11b23bdd0edbb6ad09dab2bd071de20d0660497d0593c0ad04ccf5cd04bd0f2d01b153ecffb3457cfe93593cfe2b0facfde7daccfdb87cbcfd13db3cfb70a0ecfa5afb1cfa1ef83cf7bb6f5cf2f1a1fcee348a0cec87eabceb87d08ce8dde7dce7d3e72cdf50f7ccde5185ccddc5315cdcb7877cd96e634cd8bae5fcd80acdf
  | 6, 35 => 0xd9252b6cd923f0cdd908778ad8f9f269d8a1bf30d88fcaf0d85951fcd84aa7b3d84414f3d83f1e57d82dc3fad818a8f8d815588dd803c9bdd7e8c1d0d7daf9e6d7d31f0fd7c5a0a7d7bfbc8cd7b1e6a4d7abe5d8d79d4208d79d2005d78be3cbd7605350d7206d2bd70844bdd7063986d7000c74d6f50951d6f4df29d6f233fad6ee657ad6cab4bfd6c58860d6bbeb17d6a57379d69fa22fd68a8424d66bc8f1d658cf6bd653b16ed5e14284d592d5bdd565e721d5602175d52de4f5d524c984d4d85529d4be74cbd4ab8353d4928ec6d48167f6d4813469d45bc09ed44aadc3d444f47dd42ac0d8d428af8cd4022cced3f85e69d3db6d6ad3cdd285d3b39ee0
  | 6, 36 => 0xdef5c108dee771c9dedf7dd8ded523a7decb1dfdde91f770de8c6c6fde724b62de65c4d4de650322de5e01b9de401f50dde6ab5cddd750aaddd6b635ddbdb782dd873e4fdd7ab17cdd617b6edd4747c9dd35ed6cdd2f6c65dd085d54dcab91a3dcab619cdc9cc4dedc829139dc8003a1dc7136dcdc33cf5adc10eff0dbfaeb30dbfa20bddbb92cc9db9018d5db887296db7670e9db6ddf6edb6b7f7adb6b439edb692d75db5cbef0db4eb082db38a8c2db298b97db24f4d1dae7f4d4dacdc12fdac437b0daba4893da8f85f2da8a4d34da87cb0bda70198fda5ebf32da163046d99d9163d998e2f4d98f109ad988e1f4d96f2735d9590bb7d94e0c47d9389a88
  | 6, 37 => 0xe4f26242e4dbb9e0e4ca511fe469504ae452412ae41818d3e3febe6de3f58574e3ee7eb4e3ee61cde3e08020e3d44b0fe3c2f0b2e3be3b3be3a3bce3e36dfef2e33bf0cfe329e9f6e2d6dee9e2be87ace2b09b47e2aec4d8e2a90823e271450be271411ae25e28a0e23323a2e22e32fee1fda2c4e1f6ec58e1f1d332e1ec0466e1e591fbe1c07f61e1bfc302e1a6455ce17ca09de164cdb0e1626cf8e156680fe13c346ae12eb7c1e114841ce111a7a5e10965eae1046545e10329bfe0f98eaee0c4db13e0bdc49fe0b4aa5ae0a44bdee0954f79e085f5a2e06fe6dde065556bdfecff57dfcfc096dfb58cf1df984150df4f67d6df3c6f73df337580df166fc3
  | 6, 38 => 0xeb609924eb56e7fceb540362eb4f8e0feb204d35eb14a043eb0c95aceab08377eaa6bd03eaa4c7beea68ececea6744dcea623ca5ea2da5c6ea18e20de9f50ff6e9d907e1e9d5784be9c44732e95150a8e94a5a27e91e897be9094b3de90730c8e8f37c1fe8e0eaa0e8dd7522e8c77a99e8be53a2e8b9eea6e8b55c9ee8880e68e8837a3be880c5bfe87e7ce7e865353ee861f50ae8395527e816cfbae7c50d0be7a0fbeae79e3ee7e793b512e789ec7ce7739de6e7425405e70bc2b0e6cba475e6bc515fe679e1e4e6271d40e6089a77e60288d8e5f86468e5f15ee0e5ee66d2e5e6d50be5da9ff9e5b3cee2e56fd0b9e55b1352e540dfade537b481e51ec46e
  | 6, 39 => 0xf04cfc7cf0447a19f04223b2f032c8d7f0216e7af01ad06af00df44fefef4268efb90d7aefb49827ef9eead7ef8b011fef214c6deed8915deed1ad70eecefbf4eec746bdee94fa1cee25516fee1b48b2ede7f070edd59c4aedc9af05edbb68a5edb8bde4edaa0e48ed9d3e98ed991b51ed80406ced739d56ed66caf9ed45f4b8ed2bc113ed1a66b6ece08e9decb00bb1ec8fddf3ec84af94ec4acaa9ec4ab5f0ec3b1069ec234358ec1f3ca7ec090fb3ec0749a1ec014b59ebfb398debf7b556ebdabbe4ebd27d1aebc9140eebc1b74aebb96c76ebabc705eba3f5dfeba15f6beb919360eb8c2726eb803903eb72fefdeb71f381eb6e3707eb6ca39feb69c1b4
  | 6, 40 => 0xf62add1ff5ecb87df5aefc29f5836e27f55e6fa0f558e162f551a598f54a12e8f4f63e27f4ee13def4e43a9bf4c72bf4f4b4601ef4a91fd7f48277f9f476a071f460b242f4129f92f40b9d29f3c43450f3b5a580f397ec04f3777168f3773ab0f371ff60f365db08f35c14a9f34d4013f3375a94f3341342f332952df3261c64f319df9df3088540f2fc981ff2cbd76ff2431fa6f2365564f231540cf225d2e0f205c60af1ec6c7df1cdb88af1c7b071f1c279def1906fa4f1890e82f1793c5df167fb2af152e2e5f150752ef14a9113f147c815f141aa86f13cbb2bf0ed9ce9f0ea2075f0d33f77f0b9b2b7f0a76495f091779df07fa42ef06f66b5f06e19cb
  | 6, 41 => 0xfb83b226fb76d8edfb295814fb164bc8fb0ad79cfb05ada3fafc5b89fadea939facc4f0efac60ed2fa924dd3fa846335fa62bf82fa5cabccfa4e51f5fa475e01fa3ca624fa373180fa35d0dafa22727ffa1b9d35fa140641f9f9d29cf9f7487af9e8783ff9d906d9f9d38824f9aae456f990117af96e662cf93919b4f931c932f9005ca8f8d4b08ff8d46126f8c743faf8bef261f89ef29ef89917f0f894b6a2f866d670f8265a24f80ebf75f804dedaf7f48bd0f7e33173f7c18625f7b63b50f78e8b02f78d63d9f7815b18f77ee9b5f75f26aaf7570b67f7304e2ef72e65a5f6e637c9f6c9c5f8f6b66afaf69c3755f672e826f66fe7d7f64e73bff642e26c
  | 6, 42 => 0xffaec873ff9dbde6ff793b59ff6fe1b4ff5af186ff59d8fdff40bde1ff3ea369ff3c613eff35be71ff341994ff2f6384ff2a50feff2976fcff24539aff1c5b1cff0b00bffecf608efec5087ffeb40a55fe8c5468fe80a74dfe7d36c9fe71e2ccfe6c08f7fe60c666fe5cb5e1fe577b4ffe3a3ee9fdfda7c1fdf90c4dfded0599fdc3ecf8fdb93c9ffda5bf89fda2ed5afd4754b9fd2d2114fd270be1fd10353bfd046ad1fce718a6fce0435cfcc4ba1dfcb27e83fca9390cfca7d0d6fc99c90ffc8c7c8afc89f3b2fc84b646fc686db8fc6186b5fc5e6debfc5b15d9fc5995e8fc48f48dfc3d5624fc39995ffc24fa2ffc0c5c98fbe57379fbb2d435fb955846
  | 6, 43 => 0xffec8cf6ffe0c383
  | 7, 0 => 0x21572d7420fda0a320430dda1d3ac5341cdefded1c0f70781b3fc82619d0e52b17a9b9cb176dd38516d8e31016bdbeac16ad550e15f3423f15ef63bb153da8bc1505006114872d8c146a710a141b4aa413c367f912c9bc9612bc9db910aca41e10710c500ffabc5e0fe011240ed4e76f0e50dca60e0d4c800cea776a0bcdf42d0ba228d00b063f8a0b0410e40a5f36790a5e13fe0a21142609fa3b3c09b6c8f20893e084079c5f8106f55670066ea6de064e77b9059b92970559226603f219630322b61c02f294c302c8ced002801eab02524f20020b9a4601babd4d01b36ccb0176ab7100f0143800d5415c00d1709f00c30f6700804d26003c102300340466
  | 7, 1 => 0x459eca2344608fe243f7124542e8a93f42761fdd41ebf2ed400fa5843f689c733f5ab9a13f1df3553ed527903e5066413d7dfc4c3ceab78b3c30fd6d3abf37753aa4f8913aa3c6ac39f23b443954236837fe1d8c37f33d3e37b848e4379e153f378cbae236a95e293639c19a362910ed35d67b2f34df97ca34b409c8347e308a3433b91b32abd2bd31d366d831c0a4733135faf8300f6a4c2f542f782f28a1762e91394b2dcbb22c2b5888332b02e9f02ad5bb5b2a6e16e52a0579872932dee3288ab1cb27e3a8ba27b801ee27486ede269ef6b42694e4512659db2825dd97ca25905e7a254a530924b9db402485f879246f6b23246780ac23419d7921a2a1cf
  | 7, 2 => 0x687e55e767d0cec2671b86ab66643a2465d3afb564ee17b56486db6d63f25c0d63cc237f62ed09bc62457c0660769a7160490beb5fd736de5f214d135ea08a5d5e74fc5b5e165a3e5db7552b5d6f512d5d65a0475d0008a45c49ea615ad9765e5acf0d6c5a4d75225a4275b25996289b5970e6a6588af1ec582cb4a057f475df57e3e8db57227ddb56baafed56438df555bbd1f4551d2ee9551d18f7550dcfe654cfd6d55496da985496adee54016ec753d161ef5246f9235245951b52442b2e51b0349f50978ebe4eae918e4e181c254dd5ab314c28cb2a4ba99e664b26645649ec9e644973cb5a483fbe5d479e5ac5477f15a4463ad9dc462234f1460f4bda
  | 7, 3 => 0x81d0acf681ac4a3181a621fa81969f30802b286e801eba6980055dc77ef2112c7e09cf937e049ea67d9ac6b17cb261947cab8c4a7ca3893b7c89c1b17c1bec2b7be4219c7b3bc76c7b2b9aeb7afb57727aadb0ec7a847ae57a37419579c03d43792c266a783eeb3e7824b79978135d3c77779b6075a9ceb274fac08174b5c1f574a06d267342a81b72c2b7ec72883256727d77ed725ca45471ec330e71c7696b7185e10871368d1d704adfe86fbbb0286f719c506eca933f6e5d89626e2182756e01e2966de3f2776ddf7d246d05db7a6cf22bba6cbd7d796ca2f0206c5436476c3712706c14b6a06b70d9b56b56a6106b454bb36adaf0ae6abf7796692e10a7
  | 7, 4 => 0xa2103d09a1a05f13a1862129a1388df3a1296037a0a32fcd9eb9b91a9e3895129c14f6c19bbef4ca9b17ebb99ae7da409adf2fac9aa436d79a0bd27b99ecf514992e50c8970843d39661eed3963660d196304c2595d4b45e9588a9d7954c8cce944bf0cc9379e38692c0bb25928aab739224df6792096e9e91f62c1390cdd5ea90aa027290494c0c8fce1e258f79c49e8f4bdbac8e9ebe7f8de07e048d4a33348d251d198cef5f288c5f2bff8c5812648c44f85a8c339dfd8bf2a1508a42b5d3890ad4c188d2dd7287e8588e87d74cd1873043c086b568b9863cd907861e251485a2471884f7d11f84d010b884c6a36984690da08399aa598360cb8182092a6e
  | 7, 5 => 0xc53e9485c5109df3c5095a34c4d7841fc38c79ddc24c3ed9c2251f88c222b1f1c1ead472c1d0a0cdc1bf4670c1975700c16b656abf95a6f1bf4c1bcdbe254cb7bde63789bca28e85bc67f6b4bc5f6c20bc45387bbc33de1eba931e1dba2e0454b9d37774b98f10b8b944f33eb8d9af2eb86ccb8db86a317bb843944fb52035ecb437223bb2fba125b19cac3db14e5d99b1452999b0c76fdfb014fb2cb0102358afd47cfcafbb20acaf70b01eadf37a74add0b0a7ace6fe9cac3a71beab79de2dab525bfcab3c078daaad0c3caa84bb06aa817e3aaa19ff0ea9a9d320a912d827a8cb3e87a72ff670a711897ba5e2e6eba3f876e6a3e41fb8a39305d2a2beff40
  | 7, 6 => 0xeb919360eb803903eb33ae96eb082094ea8085d1e9a5e9c5e96d8581e8b9eea6e7aa854de6b13b9ce618545ae5da9ff9e4ba2407e2ec55e1e2d6b22ee1cf7d16e129d227e0ba0062e096023fdfe6ef12df4f67d6df48f99fde659d0dde3a0f0bde1e2226ddcc36e0dd1e0fa6dc6253a6daffdec5dacab1a6daa6184bda886272d9d115ebd90bc9ecd8f9f269d891550bd887ca38d84aa7b3d70844bdd632c631d45bc09ed3e3ceb0d37d4eead36b5dc9d3461684d33cc59fd32be2dfd31a8882d2bf3f61d182bf82d0d27c0ed0c2cf46d00b532ecf4fe8d5cd76b8b1cb6151a6ca21c25cca141635c8eec21bc87aabadc7b087dac67a4c2cc5933e73c57dab24
  | 7, 7 => 0xff936efeff793b59ff67e0fcff53ef57ff3c613eff286155fef18b70fee96144fea998f5fe51a01efc6186b5fc39995ffb295814fadd1be6fab4a6aefa86fca3fa846335fa7716b0fa5cabccfa111822f9b93d6cf912e86cf8e75a6af8ca36a9f7570b67f5878d51f56c9b62f54a12e8f4b4601ef47e1c32f3a1be04f39b4fb2f3078017f1717a6df150752ef08f8a09eff69d78ef660529ee9876b2ee700a6bee132a2eede69525edb8bde4ed450fd2ecb5009bebfc2520ebabc705
  | 8, 0 => 0xfab4a6aeede69525ba2e045482092a6e6e21827555bbd1f444608fe23ed527900ed4e76f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20064901000400188080062080404113040a3010010a4210100041028808826081c60200100c9202000800110110484204c04002001c404001000a202409a020980c04c5310c04824081c6024141481301609a02098090481320c0482091026020024006202000a00510110412304c04820681c6020000000000000000000240485210c04002801c404000000000208902071808000000000d02090826020000000005
  | 1 => 0x2088000000008418000100c4020034484202000004288300010028808000000420400000000066082420980800c9200809022081c602413040a3012090262180800c42008090a809086020020480202001a005101000c9204808006201440400200062020010007101104d0204c04004081440400048c92020000407101000d1018808000301c40400100c4202000140710120411038c0400209924040010440202
  | 2 => 0x308200000028410000000000200324062020010a62101000510288080080988402002040e20200000050810010c214804000001c20c004048420100102209008000a038804004081c4020024441201000a240101000000284180003014404000080a20100004071008000001840a282090260200314c420100000208830004120480400648044040000000007000040310100002028808000881c40200104c1201
  | 3 => 0x408838000020040800088144020031006202000000108200000324418006280c4040000006106001920510100041028804002081c4020032002201000000708000090104804004200c4040043049201000002088100000028400000910240200204062020000004883000c50288080062992404000180a2010018801101000060388040028004404002140a202001202090100104324808004201c4040000002100
  | 4 => 0x20a409008000020440800648804040030441201001900710080081320804002081c4040010406201001020510080081324808000701440200244c42010008203101000d1104804000000c2000004006202001a02090080105324808006210840400000491060002460900800813108080042908402000340e2010010a20900800c801880400689004040020406201000006488000000038404006499040200214c9202
  | 5 => 0x182011010000002441c000000a2000000084102209024218080000300418004280c40200210812010000020081000c10188080060814404003400a201001220710090481314c040000188202000008510200014031008000e0188048268902602004204d20100082621008009000880800420044020000005106001226210100012104804000010220c0012448201000820110110481028c0400001922040034085201
  | 6 => 0x4092020980a04d1104c040042804404002140a2010010a07100800c400880400001902020034081201002004290080000038408006210240400104c82012099240980800850088040062804404000004110100022031008004d1308040000188204001440e20100000608810010831480400408044040021002202001882090100000314408004691840200304c9202001a00310080084038804006081c40200404c9202
  | 7 => 0x46880800900388040062804402000004c101001924210100000324404000010820200104c92010000060880800003144040042014404000008510100208409008008520480400088144040000002101000000508080000018404000010220200104c4202001a24210090504204c0400608144020034041202209020318090485204c04004280c404003100a201001880710080081310804004281c4040030406201
  | 8 => 0x20908402001400e2010018a20900800c9028804006481c40200324812010010005101000c9018804006498a404000004d10100000248808005002880400688144040032402201001926090100000120404004090840200324852020018a05100800c5038804004098a4020034481201001922090100090018804006280c402000008c101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x88000410078101c0206800040701030160a048080802030201007030140803010080200
  | 4, 1 => 0xd80834190101004020c00804020105c0200010581a010a84422140684c2402088341002
  | 4, 2 => 0x10004c021280048230101c0e23010340e0811034040103084102001044041f0f0743815
  | 4, 3 => 0x100800020c8101a2f17010040109844042d03808580d000085600150a42202140102227
  | 4, 4 => 0x881c0402068080407010080235038086802020080433010c80400030200402178c46002
  | 4, 5 => 0x10081a38000106e36
  | 5, 0 => 0x400800382390c8c450380850022210c043c211045e40078fc003e1e8f0763a010107228
  | 5, 1 => 0x2281c4c00268085200278087c00010f0880413910004e1d93470442612c0e00251248848
  | 5, 2 => 0x100888050382008422c894b0020395cac0423880aa55001509e2511808a65211944a000
  | 5, 3 => 0x239a4606833998ca083218cc4611f980040221934ae0203014845f2f174465d2e008b65a
  | 5, 4 => 0x388081070268080461378e05000300202625371b408080112c006c35970d442231000867
  | 5, 5 => 0x3b1d4e826231108e2514080464601020dc252e8708445239cc0872000089846011100400
  | 5, 6 => 0x179b804472e0d8002e3a9104e732e910006213808087a3d1e4f02f131d486003b8087802
  | 5, 7 => 0x29009a463e934700422114047c290b4f6022b11c040d1e8e0b2021e1ac5039130088657
  | 5, 8 => 0x2c9a4d82940950084e3313c6a462218c0e802e910f44401170fe260001c043001180047e
  | 5, 9 => 0x13808885222144561434208103f2a808f05c000e102022320c9682310180862210080e08
  | 5, 10 => 0x680010512e8548853300b410894420d0e4743214ba450d81c4e02270e44e022a0fd0808
  | 5, 11 => 0x2312cba04368f48e8e4680804080018118020011004853f98c860c2611cb40b45a287030
  | 5, 12 => 0x22005241b1fa44043f421f0fc021c008ba0844a40088f011d8ea2f08988967522008ce44
  | 5, 13 => 0x39b4082f232580000011892a7a00110a6550218076024a01c70930d1e80e6201118768d
  | 5, 14 => 0x17a74040742a708e024da6808990100810024c0080e7c0011004021f1148a7b4b998a273
  | 5, 15 => 0x11f856633000888021808004004881cc62f310087e6e0101c004701110589f4f034ba00
  | 5, 16 => 0x3f008a21f4c0a1020452811223f1f8005ea40028c0002002445a0422288d0a1502105e3c
  | 5, 17 => 0x231ccba4e48918046b368110a08040b40400228080802330a888850110c8466531100200
  | 5, 18 => 0x10aa4baa841a5078083b1d488000029c8482011dc9a832fa94a400221449e7d2028c1020
  | 5, 19 => 0x1f810fc1041810080022020840013a1404041288c043f559e088671b0fcda4f550a00408
  | 5, 20 => 0x1f8115a0227808860002050b883020090a020009c1044140a08638000c00459560208891
  | 5, 21 => 0x1000be433d1702a771f910000000008222f29145620410134883f2929ca2b057ab9086e
  | 5, 22 => 0x88096e3825974da445b2456a6e1fad166a63b1d4045342820843c4a1cc04b2419001083
  | 5, 23 => 0x278344ebb138a10a000dae808b9221144e441f8a0c45c3b89c885f5c17922022190c8453
  | 5, 24 => 0x68fc044e239b804bc2210086020200890002288c9c5741934700400004aa3e010e4406e
  | 5, 25 => 0x41adc1055230040473538088a4d1b06000763aaf4104401000d8291e2e83602040f08825
  | 5, 26 => 0x41349c025f810aebe278808400128208c00220082202001600491001110a54220087c02
  | 5, 27 => 0x2e91400452309c4a910102000c401010f6446197584250008ccc59608088a9c0108d8001
  | 5, 28 => 0x21180094501080404011347e38100108877118f03647012f008380299c08071194c8457
  | 5, 29 => 0x31020944e250947644010104c920d80000004897090c8000fc86c7338098c27449018a53
  | 5, 30 => 0x21109483011707045041d8ea443d0009acb0ea589e44001100400530fc40ca3d00106c9
  | 5, 31 => 0x119c96043f914b804118fc84cc5b904ba5241138a2342993cee5d010140426481b89a04
  | 5, 32 => 0x2294c46ce37044700017988ce382b911225d4f1759a2804260500813088d0023309cee25
  | 5, 33 => 0x1021060223984da26128000044128f00847010cc782303b3c8c5c0202c1002281989a2d
  | 5, 34 => 0x101f07e0206844da4831811223f531181007038e50a5c3a9dcf446220000400370101044
  | 5, 35 => 0x3a81c800721148e623001700044220088c2d691806ed10db4088753890c04a52e1106002
  | 5, 36 => 0x10e008072914846043b808048469808880513250002d22008cc3e021fcce023a8a00476
  | 5, 37 => 0x371f1a80233080b882489b87e83069185e0021880f44f2012d800d2321404761f8200220
  | 5, 38 => 0x11070022209c8c08371cc04533d08074732e9188e8130188882f418088642000950836
  | 5, 39 => 0x2898d4c2f02009aa201c008a4b928b000802011105a46000089a833e0b40000131fc0238
  | 5, 40 => 0x35dac97010bc884d011d4c42f0029c04782e8100e85040088c0011a0850462500c0802
  | 5, 41 => 0x51974dc83003649ad82c919065e40a24ba8d12918f8022211004660423c880e221448802
  | 5, 42 => 0x41b6c08cf22080045e300100c02013684a0011918605d1b118c6203b11060083d1800445
  | 5, 43 => 0x22000fe201fa0c9038488fc5a1b18370e673419000e0222080042f011d51275050208c6d
  | 5, 44 => 0x22a08c400020080044010086c442e02040026e8087a663d1b804910391c5e52011448c48
  | 5, 45 => 0x4c81004022e298ee6d2219c605d0111004022700808020400800650111c7c04021b83400
  | 5, 46 => 0x150045350b78880204008880201008dc014830470041c20c001b020c08c47202dca673
  | 5, 47 => 0x10bc10040d8f8000222214ec023a9688a02010fc0893010009a8102214004f31a0c0428
  | 5, 48 => 0x2290c846e3b809c00423194780743809be641288d804c2912ca45d1781c003c2eac00400
  | 5, 49 => 0x418848883688100830020116cb541048084667a4c340870938886f02118ba020c8088460
  | 5, 50 => 0x2e008040253810043c02b943643210fc04007238c04e20105400021b0088c942314c4ec0
  | 5, 51 => 0x11d4dc782e1dc760200110501f022988c6f731812e4e182d870430000084020389c8644
  | 5, 52 => 0x2110043f089fc008c2e1dc9a687519908e92213c0004231100444740084e006480888e7
  | 5, 53 => 0x2806c0c00221148a440001c824d239344c3a00008706a028087808013208c0775a000000
  | 5, 54 => 0x1a2253e8100e23531e80420763358cc862118f421
  | 6, 0 => 0x3dbb5da78508e1063950a85a04a04208005d3c0093c425081008043001d783825010044a
  | 6, 1 => 0x20880800010044e020000057010e0ba5d7797400c822008104477a09deed770080882
  | 6, 2 => 0x4285b27e4132c00557833c104404011de44040207a4a04000087e041289c0822008ba4a
  | 6, 3 => 0x111088040234008ef76b71b64a37bc8dccf63174104a2695caa5741bc5dc44489b87e4e
  | 6, 4 => 0x12a8446082eb58724401020e643202840057222dcd0664f2116e0802020b8d03ba841057
  | 6, 5 => 0x4020ae412917504516ca85ac4a48928dc3f2b811e65d6c810de3900111dcbc22add6eed
  | 6, 6 => 0x2b938703e0013488572a00808d02ba08ae8203809dca102278fc39769f8aea12ea8404f4
  | 6, 7 => 0x3f208de0804020aef64f06dea047812906cd682156e73271d800573abb8708204000c444
  | 6, 8 => 0x26010960477a85783d5581046d0040e59ac6041b93c042eb2c94ed040e19a00222c1ac46
  | 6, 9 => 0x6c9e87238000e07c004c0e142ed02008fc3801008f44465974044458bdc7e4702010c248
  | 6, 10 => 0x23134fc080117410392e9d8eaef04000ba38040e1a0601c3b8085325010400804020104f
  | 6, 11 => 0x20e088025831810cd683bc88ed65a8494573d13800cd2e8f88e5c042840077508204e83
  | 6, 12 => 0x2abe1980266a707e44038e1a0442c95cba08021500844128e08804000080eef4f1747082
  | 6, 13 => 0x41bc10bc3c008863e210e5ec5d48a98dc3f0128404fa1c110045f6c978bacd7ca0ddc89
  | 6, 14 => 0x220e410732200810d604279f6b1041e942d017be898002581ddc7e76bdc88777700036f4
  | 6, 15 => 0x50a45e06e410e5da7e2311c7247220e010683321088083b2c410752e94c88f4011f94044
  | 6, 16 => 0x489cc0838010e09e08001114c571c09446d637bb472002e8e4f0386808094086802070b7
  | 6, 17 => 0x2baccae0017b34700250970fa081c980f06f2715c0e83010e19a08681f800022b9b9de82
  | 6, 18 => 0x7a3bc9c4d2e8e0ae4c58808da5d04340100850904887a7780004004100810442e808a644
  | 6, 19 => 0x4f32da002022dc70446800160026b2dc047e2ebf142a11c3bc8882023b472081c2c00e08
  | 6, 20 => 0x7831870520013d045100000ba38003b4d0fa332108a820020de8a16a02088782e81c08f6
  | 6, 21 => 0x370fdf2082ea14044a2515c04572528cae440113960cf023b5ecd004021f40723a09f400
  | 6, 22 => 0x3b154084a5081c0044011f9f8b7000e5a0bc0202106d04882004a1221f8707b1e92922ee
  | 6, 23 => 0x2ea84100201001dc3b3697410081c808106f2e820104a1c15c9c041c0e1acd63eb6472d6
  | 6, 24 => 0x20046e22021043800008884a1015c7008180e410d62a8e088381cbd8106e0101c5efa
  | 6, 25 => 0x2110105d1c180a4512a1e8b8770028470a177911da385815cde441c0109c38059108868
  | 6, 26 => 0x1118fc39011bc0e02498689445023b4882f7f3d09e5500341fa4401128ae381ea09ba90
  | 6, 27 => 0x212c472387f81c081f220081002253bd04d61c020084c2f12dde00413b4000050911dc08
  | 6, 28 => 0x5481c10041c0fc105d040e504a158a84fc30682856e7a40a64c01b0400872025e3d9f443
  | 6, 29 => 0x5bbbcba082bb41245d03974dc445834070ef13a09acd025000ae6d241294c5704118f002
  | 6, 30 => 0x77928a4972ba858c442501c04026b1640402658e0945d0015c04a125204aea13d3d07002
  | 6, 31 => 0x2e82094082b910e4b072adcc847508116e396b0208e0700285acbc3d340e6081cc004060
  | 6, 32 => 0x23b4ba43631080808258e54a5c041dc72a102210883932975b07a5e33410041c35870f0
  | 6, 33 => 0x1c1bc9a832b95cae046b01009027ba840e081ca7809012517542ed02384086f023bc8882
  | 6, 34 => 0x3809e0bc252080e3f1c80800d02bb40d027332100503040117e4a7a15cba00180100402
  | 6, 35 => 0x227d04446b2f07e5d04128ba047715504450417408082a09446306b0218cfa2e91c727b
  | 6, 36 => 0x1f8a1e0a15a284085d3700942810011004d91c020b2384f111025d580e408044891ddc6e
  | 6, 37 => 0x25284110427000f008140e4baa12e811a04a43a0c10ef01128ae601c91004081cadcdc39
  | 6, 38 => 0x1c0e1788928975ac5d30285925d1f9ccaeb02ba08f0392ea60705d040e1dcf4509109457
  | 6, 39 => 0x7b821787e3ab4088087b2f0d06622210be446581094fa4115d2239251b800571c0fdf400
  | 6, 40 => 0x20208e0001010cc4422008103c1e0e142081ca08ba080212870bc2bc220eee834148804
  | 6, 41 => 0x2f2f070d05800894cd2515d3c04000108a04292c16051250e0004e6b0f4e6d665ad810b5
  | 6, 42 => 0xe142cb4101010b122245066e040e47e282e2098c771ca847000020e0844a2f8e0ae44
  | 6, 43 => 0x872d6012f0ba0837938706d021bc94005097470ee4f3081109319bc0857630a1a2f9
  | 6, 44 => 0x4e0e13c39851f89cb0042f196c37b82106f6778008800010e47c441c128aef9278100004
  | 6, 45 => 0x3f20cd8541c1288829020e410f06b118364a27129b43c48811426e368fc88022b80010ee
  | 6, 46 => 0x1175ded6410fdda027a1107047252dc88d00200962081c0e19691372847e3e4a1299a38
  | 6, 47 => 0x215ce6521c14400381c009e0fc1c974b05748808ae4a02180705702155ee04040087273
  | 6, 48 => 0x2e808ae380015cae023780090082bac5a044770e53c3f50be4c08350800984b48bb41038
  | 6, 49 => 0x21e5226a23012165d023d08ef92e9e13c08253b9c0081f2f0c43f220207c00509348602
  | 6, 50 => 0x583c010045081c60236c8211e020433408a141001045d2b811de9e77209da6e0000004b0
  | 6, 51 => 0x2eb40ba4a1c9740e087b3be1a830202018a186278703866928046f002097844020a00404
  | 6, 52 => 0x68110723803b58700850a50f607488007e00220088e39630e0de5d7780104f776bb4810e
  | 6, 53 => 0x659745c573c1e904381f0f8e683489ba003f50b2c605d1c000b27a87b5810041e020944a
  | 6, 54 => 0x25284ae02771cc704a2681094082534000941c0e410570444070020415c10cb781110644
  | 6, 55 => 0x1bcf0b0779f9040075a8542f0003400808411e8dc9e5bb4010381fa08d06642359d247
  | 6, 56 => 0x205008764f1d472cd2e820de00042787008042c122443b9b87039220947e40222787604
  | 6, 57 => 0x3e8008e397cbb8bb12412096239020bc10387714c880701334704a88bf1e808223c1a082
  | 6, 58 => 0x3f3b5960450b91123871b88105d5e340e80822278101565ac1ac082217c885d012c07038
  | 6, 59 => 0x1c1e0dc781c93d9a3b410e1da001cbc0f4390400036040411c70381c20c88085b9f9de82
  | 6, 60 => 0x2e8e1e039370fc88a129144ba442a8e2004877a0d044776821ac6f1601e2604631801038
  | 6, 61 => 0x2e9d8ea3903bdd42bc22170ba7e378e09c381591dda8e398089ca1262847208781cc104a
  | 6, 62 => 0x8ac50aa047792800575ba98baf40417504d06811800070000104832e8096200589bce6ee
  | 6, 63 => 0x580e010087b1b4ba6f76811f49d681f9f4f904020044737bb800041c8001083040022c02
  | 6, 64 => 0x1c91de0862b9107282023bdb28248974000048bb810537701d066d65a0c04ef22821ee6e
  | 6, 65 => 0x76809787a65a51dc08020e810023f0a0ba02270e09c386b100c09e2e820705d222450a6e
  | 6, 66 => 0x1c0d906027a15410762a821e02f2eb656e08021f804080400894730415c10ef1ca08047d
  | 6, 67 => 0x3f175dc08580e09c04020ecc03834009063c6b285de8276928ae5d50911dc82040118ccd
  | 6, 68 => 0x22208105d0015c7000681740e0442821de82768e5c0a176ac0087a020e5ec7a040e14c38
  | 6, 69 => 0x3bb90400253bd04d604175a0536310c0e42010e400f62e1dd96042515de838220bdb244
  | 6, 70 => 0x1c01088607693872d62220c10ee012dc88082ea0cb29b0226808aa2515c72811c0109457
  | 6, 71 => 0x6b318085d1cb59de5d1c209dad61c3b888042f1f8a047410e0de080210c0842630007227
  | 6, 72 => 0x44808007a7801000273d279e05d040a00000042858c91509b87e081c02072830015cfc08
  | 6, 73 => 0x11f9da73509e960ee1c01070082933d424450911de8276adc00ef040f804ed5e0210408
  | 6, 74 => 0x3911424425020aee96080088a1239740408580e00000243b8043904128aef9042c13c8b
  | 6, 75 => 0x37bba30b71c3410a3821a94f4421ca45e0d22211000a16cc5c0eee301b88cb77ba089c02
  | 6, 76 => 0x1284104a4209cba385e0e47246220e488040415cae76680f472751c810723977a089404
  | 6, 77 => 0x1f8e0ae57631bcba780228411192ba8470472e95d04d01c8e096450393494082ea84ae60
  | 6, 78 => 0x11b5894d60215c00082500004821f1114c020400872380212870382ba44083937128104a
  | 6, 79 => 0x778107282768e1eeb76b359e8c61c13a00386b3bd067825000084477008044422a148825
  | 6, 80 => 0x370fc043804100945725020f038251b98c0437975625d00020705d419298cee5e3b81082
  | 6, 81 => 0x5e0209a5700010ba045e000945d040e1a02877a84bad0011e0103820821dc00252441004
  | 6, 82 => 0x2bbb840b02bae488cb043b886d9210e4945d2202072731f810ae5d04021de82041d56e3f
  | 6, 83 => 0x4111dc3c2b8000e5700020f4081f3e48a574badc94512b89446c06b298a6911c9280457
  | 6, 84 => 0x2235872d01c0009439023b58c000110094084f17578d0020e16e272d008ba446b2c008d6
  | 6, 85 => 0xd8e104d62e010ee395b8d872a1298e5da4e1c11d429477b58debc023b41044331fc04c1
  | 6, 86 => 0x457
  | 7, 0 => 0x2e82008001c02010041c27960042eac5dc5d2e9bc00f90428488571c0e00807508e00808
  | 7, 1 => 0x232c10086c820ba6f2e97470a11c175ec04253dd3c02583b8aef0042087004041740808
  | 7, 2 => 0x1c0e0bacb2ea84940403b2c0004681740e084f2c0ba0837a0810ee7b8113c04040200838
  | 7, 3 => 0x4174ba086832c103802174085d77011a06f7c8e0707e1c021de8276974ba04043bdda38
  | 7, 4 => 0x5817408042e8207204021740844681740e08022f0ba5d0201004c60217408381c3bcfced
  | 7, 5 => 0x68174ae391c020ba042e80808ef02174ba4a023d888fa5e02010022e95cfc3904279f4c6
  | 7, 6 => 0x401cbaef633b596085e0e5e8d67b3e96e040401008ed020e4045d02318945702010de04
  | 7, 7 => 0x508e1e87e043400e441c0e4085d022c5ac5d0215d6e081c0e408042e928ae042e8208804
  | 7, 8 => 0x6b011625d5ba8408082e97494042b810107e1c174709e580e0103804174ba087c8e0105d
  | 7, 9 => 0x2517578cb58b41ee38633d9f45d780e0de3802010700468174700402010005d1c8200808
  | 7, 10 => 0x6b1740e082ea09eeee5097470f4680e1e0b70415dde3976820100804175b204020e010a1
  | 7, 11 => 0x217470f91c0e0728277a09da08770116ef72ea84704a2b810705d6c9f8baf46c821a05d
  | 7, 12 => 0x1cbb8ba387817408f9023d8baef77be904ed508e178a12201162c6020e01004770200804
  | 7, 13 => 0x2b81094040397408a102011e8046c97408000201004040417494042e81008f7220000057
  | 7, 14 => 0x3820083876af070380201010040202010380402072080235810b74100008ee2e810084a
  | 7, 15 => 0x3bd04ed250e008825801008042ebb87004
  | 8, 0 => 0x402174ba042e9740804
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 4 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 5 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 7 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 232 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 232 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1142 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 1136 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1142 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136)))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 1360 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656)))))) (range_split (range_split (range_split (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736))) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816)))) (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))))) (range_split (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split z6_1136 (range_split z6_1152 z6_1168)))) (range_split (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 (range_split z6_1232 z6_1248))) (range_split (range_split z6_1264 (range_split z6_1280 z6_1296)) (range_split z6_1312 (range_split z6_1328 z6_1344)))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 345 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 345 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 25 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 25 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 16, 24)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (1229764164945183748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131896__k11_aux

theorem PEqualNP.Outside.V_meta_131896__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764164945183748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229764164945183748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131896__k11_aux.upper, PEqualNP.Outside.V_meta_131896__k11_aux.lower⟩
