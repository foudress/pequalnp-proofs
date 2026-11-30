import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113394__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xff00f000f00000000000000000000000ff00f000f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccf000f00000000000000000000000ffccf000f00000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffccf000f08000008000800000000000ffccf000f08000008000800000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (44, 108), (56, 120), (60, 124), (76, 92), (76, 108), (84, 92), (88, 92), (88, 120), (100, 108), (104, 108), (104, 120), (112, 120), (116, 124)]
def r1sG : List Nat := [28, 44, 56, 60, 76, 76, 84, 88, 88, 100, 104, 104, 112, 116]
def r2sG : List Nat := [92, 108, 120, 124, 92, 108, 92, 92, 120, 108, 108, 120, 120, 124]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [97085193481308]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5b44309f
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200220022002200220022002201111111111111111000000000000000088888888000000008888888800000004444000044440000444400004444000202020202020202020202020202020211001100110011000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36ffff0f83b1cd89ecdb0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffcbb9dd9beffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(28, 92), (30, 94), (44, 108), (46, 110), (50, 114), (54, 118), (56, 120), (58, 122), (60, 124), (62, 126), (76, 92), (76, 108), (78, 94), (78, 110), (82, 114), (84, 92), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (98, 114), (100, 108), (102, 110), (102, 118), (104, 108), (104, 120), (106, 110), (106, 122), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [28, 30, 44, 46, 50, 54, 56, 58, 60, 62, 76, 76, 78, 78, 82, 84, 86, 86, 88, 88, 90, 90, 98, 100, 102, 102, 104, 104, 106, 106, 112, 112, 116, 116]
def r2sG : List Nat := [92, 94, 108, 110, 114, 118, 120, 122, 124, 126, 92, 108, 94, 110, 114, 92, 94, 118, 92, 120, 94, 122, 114, 108, 110, 118, 108, 120, 110, 122, 114, 120, 118, 124]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [99292840225884, 112486643817580, 127931346214008, 116884757437548, 84062818431580, 112520868945010]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc29e96854a47a7a3
  | 5, 0 => 0x9f458d09360069e819862d16179c7beb0592019a0487718f
  | 6, 0 => 0xfb022fcef1c05751c9dcc0d191edaff88afe4f4e77c76deb4d54fdfa4900c2cb47cb63083960d27e
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000000000000000000141414141414141400000000000000002aaa80002aaa80002aaa80002aaa800055445544554455440000000000000000aaaaaaaa00000000aaaaaaaa0000000155100001551000015510000155100002800280028002800280028002800280055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556aa22aa22aa22aa22aa22aa22aa22aa250505050505050505050505050505050aaaaaaaa00000000000000000000000154015401540154000000000000000002a802a802a802a802a802a802a802a8044444444444444444444444444444444
  | 0, 2 => 0x15401540154015401540154015401542828282828282828282828282828282d5550000000000005555000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194244188204
  | 5, 0, 0 => 0x624b00a32b42054b10b3a8ca96114ac42d4a34a0e65
  | 6, 0, 0 => 0x32b11203006548500600ca94440c32c12c401c032b52c0300a9621e0600d2c400ec070ca96218032a5003300656200a6
  | 7, 0, 0 => 0x654b1006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff00030383bc00f00ff0fcc3f7f7c00fff000ff0003f43f300000fc3ffffffc00
  | 0, 1 => 0xfff00c000003ff0fdfdffff0383bf2ffff0000003c3c3c000f0f0ff3c337372ba
  | 0, 2 => 0x3c3c3c0303f1f10343c00003f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9ff5fcf1797bf2ffa9ff5fcffffffffffffa9aff3ea7fd7f385656fc3fffffffff
  | 0, 1 => 0x56500c00000000fffffffff1797bf2ffffa9aff2bdbdbfcfaf6f6ff3d737372ba
  | 0, 2 => 0x1424240303a1a10343ea6a43f0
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
  | 5, 0 => 0x4b3afd59
  | 6, 0 => 0xd37497c9a2731a4e3134806914e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x50100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(15, 47), (23, 87), (28, 92), (29, 93), (30, 94), (31, 63), (31, 95), (39, 47), (43, 47), (44, 108), (45, 47), (45, 109), (46, 47), (46, 110), (50, 114), (51, 115), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 122), (59, 63), (59, 123), (60, 124), (61, 63), (61, 125), (62, 63), (62, 126), (71, 87), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (82, 114), (83, 87), (83, 115), (84, 92), (85, 87), (85, 93), (86, 87), (86, 94), (86, 118), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (98, 114), (99, 115), (100, 108), (101, 109), (102, 110), (102, 118), (103, 111), (103, 119), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (112, 114), (112, 120), (113, 115), (113, 121), (116, 118), (116, 124), (117, 119), (117, 125)]
def r1sG : List Nat := [15, 23, 28, 29, 30, 31, 31, 39, 43, 44, 45, 45, 46, 46, 50, 51, 54, 55, 55, 56, 57, 58, 59, 59, 60, 61, 61, 62, 62, 71, 76, 76, 77, 77, 78, 78, 79, 79, 82, 83, 83, 84, 85, 85, 86, 86, 86, 88, 88, 89, 89, 90, 90, 91, 91, 98, 99, 100, 101, 102, 102, 103, 103, 104, 104, 105, 105, 106, 106, 107, 107, 112, 112, 113, 113, 116, 116, 117, 117]
def r2sG : List Nat := [47, 87, 92, 93, 94, 63, 95, 47, 47, 108, 47, 109, 47, 110, 114, 115, 118, 63, 119, 120, 121, 122, 63, 123, 124, 63, 125, 63, 126, 87, 92, 108, 93, 109, 94, 110, 95, 111, 114, 87, 115, 92, 87, 93, 87, 94, 118, 92, 120, 93, 121, 94, 122, 95, 123, 114, 115, 108, 109, 110, 118, 111, 119, 108, 120, 109, 121, 110, 122, 111, 123, 114, 120, 115, 121, 118, 124, 119, 125]
def mpG : Nat := 0x7fffffffffffffffffff
def pool6G : List Nat := [100396663598172, 68304313479727, 67308402928687, 94692187271767, 94894741204828, 128777030949975, 129035152809080, 117988581203052, 113641872186482, 128880110172274, 100292774294103, 116884774279020, 128905781915484, 85166641803868, 128983896648796, 128776931333980, 93592562839388, 100396663204951]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 348
  | 7 => 1710
  | 8 => 989
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xad0ad23995da72ea89cdb1b029a230280a098a60
  | 6, 0 => 0x28351231281e788126d7f7eb24a0cc5d23a1f86a234f4433232f8d6f2317dab8227fede9227b56c121fe232b21f6195e21b7d722202af72b201416a61f2b4b1e1e1d48f21db701da1c9feb831c8bfb3f1c6d4f751bf0b8ef1a8415d71a52723219fdc81619f5bffe19d7d27919d67d0d1849ce9517f6bf5a17c917811635d0fb16138286160dc05914e6531a14820ea5145f84c01414e1fd13863b64133958aa11f9d73511cc76e71182fb2510459ded1028c7f70fe5f3830ea4666b0dfdc9e40d33a37d0d26d29b0cf95e9b0ca4866e0a45d6ba095d930e0750ceff06ece9a304ee6d67047c4d1003eb20ac02603a3e01c6b55201b1e652012cd39a00f4df22
  | 6, 1 => 0x5ca5c0405bbe0abb5b63c40c5a0d6399594311d4591270ca58e4915256e3dfc05693248354bb4f0d549db4f2548bc94e5341ad4c51f84a4c51f681f050c2a47750ac99ed4da6a1954c3b639b4b487e134a722e714a219f0049d8390d49b2c010486797c74777826c445c0c24442f1a90441ee50342c3f9c14297ad3d4106da1240f38e0f406b17813fdfa3c53f65e7f43e2596733ce114f33cdc1eca3c13f3cf3bd5ea5f3ba371483b1651493a7f17023a267840386e5ce637e1ea7f37c389063701c37133354f0433141ce13310d8b73211508030f33ee8307309c32ec7256d2d8bd8002cec23da2c81572b2c5aabf92c56322b2a62669b29f8e544295071f8
  | 6, 2 => 0x86ab070d851ac1ba84c119e584b65c87828f47168253d9808246d52881ffd2f1802fb1347f3616cc7ea63d3d7cbf41307a11cc4479efe77479a616a3797af877789afcba784c4c497834c3c77817fb0977dba1867795e54976b3c68675e805bb756cf263741a191f73fcbe3773cc94e7721714f371fb1f46717df9827131eff770a7d5e77033695b7009635a6f9118e16f757dd26f617d356e6f0e606dfb31fe6d17509f6cfcd7956c6c14076c50116a6c15be2c6ae38c326aa947506a51646869efa3fe69eb28186962800869157f3b68d67571683aa39d66403ae365650de9651238d564f74610622bb4b861d70a9c60cce5f6605dd7ca5f0090775e4f72a2
  | 6, 3 => 0xbe56b643be40317cbd35bea9bd21106eba746958ba61021bba568c05b96108cfb80ece41b717f047b61263cdb5e4d07bb5e0c637b551a07fb4d46872b4c9d476b4c9367ab3c7d757b36cc8c7b1c02771b18baf0dae954cc5adf4fb33aca7f892ab85b20eaab85cb7a9fa2a5ba7d9fea1a6e54136a4635603a3640776a26647dea1ecc4aca13d21659de76ac39d254f679d0b7e099c70a227991f833098abd21097ec637e95aaace095932e609266a6f99180d27090ca55529077ff1f9041d7c28d129c868cf978fa8cdb9e198cd45e178c98cfbe8a2145cb89e13a4388e2329b887d42da8804447987d4828687cadba487bad8058756b36887193fc2870571c0
  | 6, 4 => 0xe7ac0757e753fae0e74f12ace704dad0e69a245be6545a0ee54d2de7e546c071e508611de451d096e426bdc4e34217c4e3157cc8e21d13d7e19009b4e140517ce0532956df4548b4dd1a1289dbbf686bdba84108db853327daa34a47d8b1abe6d8a0ecc4d880e2bbd84d46b3d7f2406bd76023bcd606f8e7d5ddbf54d5af0827d4ecb1fdd4d15312d4bee611d4a51f1dd49807e1d46e1752d405cc96d26ab654d1fe8ff3d12d4ba0d109e231d0794910cfcf2610cec49cddcd7e540fcb1fb9ebcab14746ca2017aeca1e9fe2c9aef955c9439cb4c8d13379c4d510e9c405e489c340c7bbc29d82e8c1e713d8c18e893ec0d5f7b4bf778c79bf557c39be57dd98
  | 6, 5 => 0xffb3482efe4f46e3fe3eed2ffdea4313fdc7b43cfcf03a45fb9d1eebfa701782fa65c992f92d978cf7be7670f765388cf7613781f70c97cbf646d690f5d78a13f490ecd5f35cf643f28e4b8eeecffb42eead4f12ee774700ee12e1cded76d2aceb0d498eea946691ea83aa0ce83b0c22
  | 7, 0 => 0x7986884076ca8b50752c675072f7f9a072b8fbc06eb86ba06e6829306d3b6a906cf1f8106cb4f90069ee059067954720673d43a06702c4b065e0f150630f1ee061fa53005fab79005e0128305d95f5205d54973059c0ea3059368410587632c05809f570562d82e0538722e05386cf7052a474c04c8ed3704c274a20484cc9b046c56c7045ad59204597f0c0453a7160409a9b203ec4e1803d14905037b898703652a72034602490307533202f837d302f6ee5302ebf61a02d6b59702c3a51a02af43b602a8b174023627df0218019b01f2ab5901db182601d9bbc601c0a2e7014b17eb0145ee08010daddf00f4df2200ef0bbb00e3454100bd3370002734cd
  | 7, 1 => 0x12373fbc122445001217d218120d0f3e120a12aa11b5688e119b4df5115b86231129b4bb1105c6a51101aadf10fe772e10c2f5051090d4931019c3b40fdacaf90eda3acc0e6fa2b50e18e35e0e150fb00dba13390d69f8b30d65691d0d1898a10ce706bd0cd661dd0cd582ae0ca660d80c7135af0c56ccd00c51f0e90bda75390b9a2f320b74babf0b66c6c60b4e86960b37ca880b31ff410b2989630af567840ae7b09c0a91bd830a61ec200a5779500a3ba75e0a3ab76a0a35e04f0a33c4030a15f3e709e8b8d709bd396809af755a098f4acd0983d093097f32020975d7d20908571508b20ca8089a90f10891d3ec0863fbfc0846faa1080ed28007b3f6a5
  | 7, 2 => 0x1ae869901ae187861ac96d751ac9611a1abab8251aa030a61a8af6b41a609bfb1a35a33b19fd9fed19f6988819a8d3dc19a37236199cc2f1195e111b195cd32619542f8a1931313f19233267190ee44f19011df91881bb0a1874ded0182d10ee1815c0da180d01081804f5fa17f3691517e67a60179f56e0173e0bcc16db87d5166030cc165ad6cc1625dedb161db57d160187df15eb2b8c15e1007b15c9631715a27d0d15a1906c15622a0e153f8b45153e33c3152fb4ee1506e03e14e9bf2214a27132146ac20b1441992f1403919013b5581413b0aa69138e4896137d159a134d365e1339c75f13208772130d36ff12c267c91288ee5b125c2d3f124f981e
  | 7, 3 => 0x233bb589231f235d231151c22304fb0d22ee679722e8322522853e74227764612273fc40226f8be62266d554224177ba22296db4221f1fc4221a2c9c2203a0be21fdaa3a21af3d4421833ea12174f9112119934a20ef212b20d44a1520bf63c920b904b820ae554020a9d5a3208cfc252086e9f0205b4efb204044352014f6c6200418632003596b1fc8aafc1fa05fb21f5c86281f14fd061ebb6f221e2997161e0e51b91df8bd821d3c2d0e1d1043301cf51ab41cecba7e1ceaccc41cd4764d1cd19f961cbc460c1caf01861c76082a1c71e4881c60ea6b1c58d3871c1b4f211c0c404f1bf9dfd31bf5e1041be5404a1bcad3701bbca6341b4450571aefe266
  | 7, 4 => 0x2d920e5c2d3b36c72cd3970b2cc663a72c8ff57a2c76e7bc2c46766c2c0e6a0c2c0bc31d2bc41b672bc090202bbf38c12bb3d4342b57f9062b46e2812b2ee6b12ae907422acc7b582aafe87f2a994cca2a6230c02a5c92ff2a5397032a365acb2a23f4e029ffda8d29e34875293a71f929019fa529018c1128e9e73f28e7344628c747de28b5cf0b28ab0abf28a985ec2891e9e2287a1f8428727a44282aaa3b28124cda279ef9052763609f274327e326c41248268b5817267a268c26668a43265d76572650a4c82608a2b826089d152604191425fb628a25b8ea7e24f4c5d324a7126b249ed5922465667b2457c97324115f1d23f4142323daaaca233cdc41
  | 7, 5 => 0x36c2c61036ae2358367e9fd2367e3a47366f70bd36630e69365c1b033652973f36286a7d360e644d35e429ae3582d567353d472835286c36350338fa34fd8f9434d3c21a34b1ebf2347ab70e33a2557d335a973e332ccb8f332c4b1d3315346133141ce13302765532bf066232b539f6328181fc328060c9322bb6ad322aa14b322685853204fa4d31e86e6d31d5f72f31d1dc0f31d1db693164e7e830f8a76830ea050630e893b330c1874830c0c03f30be6335305d900f2ffe65202fa77c282fa1bc442f9746aa2f8cd8d72f45eb3b2f3605002edfd7012ed47f692ea2529b2e44bd4a2e31d6302e30869a2e2d98992e2af0ab2e19ffef2dcef4e22d9f33e4
  | 7, 6 => 0x4361a93f434e2aa44345535f43442cca431a005942e5da05428bfec14286ca78427afdc542749ce7424d1e51422a4e4241dca50e41ba6c9041597799414eaa504131d7c84128b858407c8821406ff8b640445748400fab323fc23a413fb0c2a33f66c3a93f61959f3f0ca2f23f0028873e97322d3e956d863e5784fc3e4b1ee13e43a00d3e2281c93e02b9c43dbcd7213dab0aa53d6d90453d64600a3d57ec1e3d1eba793d0b30453ce114f33cca105d3cc7fb223cabcc2d3c763adf3c5ebc873c338dad3c1480e13c1464d73bdd40a63bce382f3b30234f3a6dfa2b3a67699539cae2fd399419c33976a0a9395d73d2390150a3386169bc3836f91337b76ed9
  | 7, 7 => 0x4c645d534c37c6724c30b8a94bdef1464bd794d14bd606374bd2fda94bcddd2b4ba9c4c84ba432784b99e4884b5b35714b4d97c54b4903c74b0f9b704b068b554af7ca634af6c6034abd17144ab6d7b14a94580e4a77870c49dd75b7499efa2a4991c11b496f69e7494dc8ea494a500e493fe198493c112549372780491384b748e27d6448a6f85548a0f85a48977e174884a17c485aadf0484b38dc48471d16483e998a481ce81547f4ffc147690df2472c79c24723f69446ec3db946dbfe32468b8dc1464e6ea445cebaee4598f8e745917dfa45553f88454df6fc44acb681446036eb445677d744046dfa43ffd6d243c3903843a169a24398d6e6438a343e
  | 7, 8 => 0x56650c99563011c75627727b560ede9a55eca32755e8acb955e5f96d55d15a3455c1e82855732a0c556ef3b3550f262354ff352254c5c3a15497707f549072755476faa35462dc1653fe502253e2c52953da855c53be1ef953ba0d83533f520a532dee8452e892b352c2d72052b0354c529265b752351872522f72ed5208a8785205269551c9840d51bceae6516870d551614c2350ffbcde50163bdf4fdeef984fdc9dd44fd735c54f9b58fd4f95f2914f8361d94f56601e4ec40e8a4e6f646e4e50438c4e04f6154deb8f024dd8066a4d8676594d7da3984d76db8b4d3320ad4d2bcbe84d005ddb4cdeec904cd8aeda4cafc42b4ca055284c8404be4c83a5fa
  | 7, 9 => 0x5fe8db155fbf91bb5f722f0b5f57bf115f24d4995efdb0f25ee1b02f5ed522415e7a70745e21f32a5e0501665dfd2e695ddd22a35d83972d5d81b6995d774cf85d448e255d3e28165d3cf1d25d2eed115ca815a85c8581a55c6f7e7f5c6f06355c09abb45bff5dc45beec3b25be9bf4c5bc1c96e5bc0aead5b2f385c5b1e81915af9d14a5ae63bb05acaf7bb5a9e3d925a7412d45a6aa0d55a6609ad5a659f515a25d2055a0910cb5a04736659c7dc1a59c2aa3759b96e77598bd127597b931c5973576b5969f0b4596704bc58ee558457efe95c57d5f08357bfedd657896fd05744d1d656cf2e8f56c6a0c756c64e4356b5173b56b3e7e0568b71745686da4c
  | 7, 10 => 0x68e0721d68afb55267f7f0c367f50e0767b06867679e9220679d2e7c67938b9067828600675bbe4b67479495672b96f966fc8cd366f141da66b227d966a7d9e9669ef61266645d63664e199c664bf56966411bde6633502566028f3c65d8a34865c4751f65a3f96a65a24d6f657a267a6566451d6548fcf3652db796651e88816501af0364e4a61b64cfb056647e4f74647282f16462d2186403b6576401096263d7187c637cb39063686534632d2c4362f9466b62e9a1cf62d1bbfe629bae856289c89c6236c44d62270064621c3cdc6213a72061c4ca0961c4729c61ba7c1961b8fef3617bcd026101f15c60da198d60b4ef9f6080f32d604d690f5ff72cc2
  | 7, 11 => 0x71f9328571f0a601719afeef7199e6aa713c407e713b168570f0696570e66c6970abd6ca709007b3708c04e070833a4e705a60a270509656703d20ac70303bef7014f6926f9c2aad6f61bd9c6f2fc79b6f0d31046edb41df6eb3f09e6e94f23d6e7d88a06e6c0d696e57fb536e295eb96e0351376de910696dd475796dc9ac696d069cc06cf2dada6cf2b7d16cf2899a6cec92016c9e0db56c895a616c3955c36c30ddd46bdbbe3f6bc734426b93c19d6b9178b06b828e3b6b7f01cc6b78404b6b34f9f16b12ba756aa947506a9942516a91573a6a5e80fa6a5d6d8d6a38353a69fa57be69e10c5869d17f0b6983ba13695d184869374aad6927007e68e67104
  | 7, 12 => 0x7ba893367b7562417b6994847b4e4f277b4e07a07b3f20127b35e3317b35cfc17b2246947b205a2c7ae2c92f7a9af9cf7a58dc8c79fe75a079f31e1879a807f8795538f879269ed07907e91678a2265f78975718786ac26e785591a877fcaf7477eb28e977d7ebe677967ecd776b85a1776a2bd97756b3d077353d23770df73176df0f2476a18abe768628ac761b0032760eb67b75f169c575d861e675d6697375b65fd375ae762f759330d2758df98c758401bd7570a5497567283f75517b8274ffc07c74c34c0c74ae44da746f70fc743ee0ce7404f1e473fad5ba73a42ebe73904949738459b973631c91731dec597318b35072bce2ca725cb801722e46e5
  | 7, 13 => 0x84b54a5f848f9194847892e48469c0f984554d61841b5931840328a083fff40483e51be583d8973a83c67bf483bdb7d783b3d1098395fa128374db6583420aeb8327345183134f62830b170782649a20824d892a82483f678246d52881d5aa26816145a28159c9f08142ead881123de180b0623380761e00806bd0108056f254804e4356802d20f97fefb15a7fa338027f6643967f480f877f172dab7f0d5c5f7ebd748f7e738c597e36f1407e1cc0b37e1641fe7e0913087dd0fff87dbea5f77dba790d7db5e1e57dadb6747d96e0037d7f39fa7d6c15fc7d58310d7d17b4527d0d2faf7c8b92417bfd909a7bfbffca7bf5e21c7bf58cb67be6b32d7bc7e97e
  | 7, 14 => 0x90f0952e90e37b6190c20f4b9079741d8ff38e718ff2cada8f7be49c8f4736618f156fc48e51afca8e4eecf88e4d7ea48e112fb38e0bc07a8deb1aab8d5841f38d44168d8d2739828d1c1ad58cb4192a8bfecba98bf404708b313f378ac96ee18abe55c88a4515948a0e8f9289fc154189f3052f898c180c8973e9a489517772890870db88dc4f8288d88a2d88d4e9c9885e78c28850a225884a06e788252de28822531b880cee8687ef607b87d8f01a87c77d8587c1726487bd0df28799327c876543ae875cc5a7875bae168698f6258694a5a98687d549864a5704861c2e0f85c8c0fd85b558cd85ad787d858b455485337068852758b6851ac1ba84b65c87
  | 7, 15 => 0x9a1f04419a1ae87b99ffa31e99f0740999d39a8b99a96ef6999572f6993a630599283a1e991a769d9907b19898f6b6c8987b95bc983c5c479832d1d79805368397de27bb97c6b54897be88cd97bb0c79979656a2974ec90197457b0a9709c67597047a5c96a425cb969f2afe96319dc49575994b95738f3a94e3145094d02aed94b35c5a943f0d869411040593dbdd1893da54a193d1fa3b93c53f1393b2cc2493ab894c937bc7e493646bf09347b7de9334d6a1928f37499248a4349236fb1a922e1c5991e1bce691d10b0191c827d091bb27d091abe7fd919ee87291945fd9914db1879148ac6d913362cd911dc0439113a2ba9110daea90fb7e4b90faa972
  | 7, 16 => 0xa31db9b4a302407da2d4b0bba27a91eba279b444a20951b7a1d88848a1d49452a1c4a359a1bba7cca1b31c21a1af4b50a18c6aafa17419bfa133486ea1237ddaa0801229a0761805a02b5c09a00816c69fa9bde39f5aee8e9f4f3b7b9f4387189f3b1ca49f2e7a269f2dd7079ef5815a9ee672889ead82819e8aa9979e86126f9e85bb699e5a14da9e58e0729e57715f9e5494c79e3c8ef89e0b91d79dede79d9de7e4dc9dbfc3e49db3b2ca9d6308629d1ccf2c9d1992669d1299bd9cc42ee09cbee8b19cbc98229ca0039b9c9face29c8253ef9c797e4c9c1b8ba89c1267809bab27c59b8fb2109b7673659ad5a06a9a74c3bf9a71029c9a5d01ff9a552cae
  | 7, 17 => 0xae536968ae322b3fae1cc239adf88a58adc0bf04adbefb81ad87244fad3a037dacc4bd5cacbd1471ac9d4b7eac910fbfac65e7a8ac5bd2c7ac564c50ac523555ac2c6002ac20b071ac05a4c8abe451f8abbc4773aba17a17ab8d39dcab392a54ab2b35feaafa63baaab85cb7aa4ecee6aa1d5a1ca9c9db72a9c19100a9be5ca7a9b0b1b9a9998792a9979555a93de178a92cf8e1a8984b13a82e5aaba7df69cca7466edca6d67604a6971700a659c14ca638dc61a616e4bfa610798ba5ecd2b1a5df2d46a5b7b460a5131d6fa4d64457a4d55030a4d0cfa7a4cde5cda45d8df3a454e127a44f2b4aa40dcb03a3ca4d55a3af0e4da39daa41a38b0130a31ddd0d
  | 7, 18 => 0xba7e2584ba4d14c4b9f86aa8b951b987b9509c4ab9012b50b8ec665fb8dfe71fb8c36772b89a4bd5b88b3d03b87d3650b84bc6d0b846c6edb7abe818b7a1f54db78e6097b777c4cfb76678ceb754e947b739b4d9b72f2cf1b710088cb6d16adfb6b87180b6a0808bb5a4d64fb57df491b57b861fb55bb435b500b7beb4e0e22ab4cd11d0b4ac0da2b45d2689b3d7dd0cb3d6707ab3839ff3b34f9867b2df2d80b2b65ccfb2789a5bb2754e97b25f9167b2115aa0b1c24a7fb1935d20b12b8a76b11cd10cb0b93c27b06b73f1b051f28fafdf39f1afc067caafbc9eafafa095e0af7c2f46af5c0aa0af44ccefaf4035c7af2ac814af060a18aea20834ae996afa
  | 7, 19 => 0xc522a6e1c506b13dc490a242c46b04dbc43be9b6c3e25d53c3487105c3246cf4c313fc70c2ac82fec2931cfdc28af4dcc25f340dc24e5a2fc21e179cc1ef4465c1dcdf04c18604b2c16ce0f6c1609695c1322c55c1275bc5c0c99b53c0ad224fc0ad0e6bc06a3f94c05b6139c047c27ebffec577bffe1095bfb78c9abf9f4a40bf96f89dbf83f7c1bf6b8354bf6b63e0bf55ebf3bf4c849dbf16cc31bf0253c8bebb03bdbeb9184ebdc48788bdc054e3bdbe8c31bda6d551bd816734bd6fdd6cbd67066dbd5c6637bcf52ed7bce80808bcaeb2babc21c0afbc041709bbe8989fbbe8538dbbc864ccbbc5da1cbbbb3b4dbb8b5491bb70eca8bb3418a8bace1b3b
  | 7, 20 => 0xcd886acdcd679067cd3d5fe9cd2dcdf1cd092c9eccfe52ceccf20270ccb48282cc9c318dcc88d239cc6544b9cb82671bcb8040fecb7e32e3cb761153cb66181bcb214f4fcb03894ccab28e00ca2017aec9f7080bc9dbe0cfc9b8d592c9a99984c952a32ec945605bc9172d44c8ca003fc8c84686c8af9a56c8a1028ac8844109c861f688c84a34d6c83e3575c820d431c81d73e1c80901c9c7f433a2c7d6f5bac7adb006c7a849aac7560acdc6e5d93ac6ccbd27c6ca3cd4c67ed741c66a243dc639282cc61e73d1c5d9fc4ec5ce7ccec5ce5269c5c6048cc5afee9bc577fa23c56630fac55a2346c5464492c537b917c53766f3c5321e52c53154c8c526a1a9
  | 7, 21 => 0xd64c5e49d633f60ad627f433d624b7ebd61ca357d5fe0f03d5c87293d5858dc8d582a74bd5669d3bd56132d8d52267b9d4e71ac7d43ee6d4d42cda16d41a7bfbd40d082cd3e51f19d3b13f3bd3aca813d39c51fed3984e2ad30e7a80d2f06e18d2d081b0d2c617f7d240b5b8d234f3ead1d9204fd1ccf4d1d1b12bfdd17678aed15acd80d14c61b5d144a0a0d130158dd12290dfd109e231d0f9b3c2d0d19668d0cfb8d0d0aaf3fad06dac55d0563805d02fd559d02833bad0100f4bd008803ecfcce651cfa4cb5dcf407144cf1008b0cf007eb0cefa377ece860bb7ce2a00c4ce143b7dcded8847cdd53e1bcdc71827cdbe22e3cd955fcccd88ff95cd88a925
  | 7, 22 => 0xdedfcd84dea8297cdea0d563de83f0e0de5a3219de50faa1de096a95ddf1c139dda7b50cdd749ccbdd6ea5dadd3a5e15dd1f7e3fdcd3cf97dc9f5b07dc8abbcedc8733d7dc3e8f5edc2fbf57dc198727dc185a64dbef145fdbb49797dba99926db8b9fa6db8828b0db6cb036db57c61adb5565aedb234179dae8fa02dae355f5daa84752da4d867dd9ec8cf9d9e84218d9c529f5d9a827dbd99397fcd969bdaed92f797bd8c49050d8c02ba6d8b3a6c1d8ab8c6dd899d53fd846ad19d8444f58d83a5d53d7a57b10d79fc674d74fbb92d74b9fccd72631afd71006a7d6ecf6dfd6e6c563d6cf9d79d6cee20ad68ad725d682427ad67b275fd654ba97d64e251b
  | 7, 23 => 0xe86cfec7e8314373e7ffb40ee7ff7344e7f9ecdfe7ed8c62e7d186bee7bf7392e7889a4fe776ca17e776c717e7474c9de73c13c8e73a54c7e7084873e6e9c486e6cb2dc4e69c1567e668c321e63a5bb8e619fd63e603d098e5eb0704e5e8cc9de5d3c32de5ba54d6e5abbc3ae592816be58bbf71e53031e4e52a800ee4d7559fe4b06ecde485ba91e43165f4e3fe676ce3f062c0e3d9d697e3d20e2be35b2566e35afae6e329c42fe2fbba84e2e25028e2a5312be252651de243d4c0e2326e0de1e899f6e18e4544e12bb335e08e32fbe05786c3e03b946ae02ea024e0277a65e01c9ac7dfdf8bdfdfc005fcdf7e4a35df56673fdf358e02df281c36deea97d0
  | 7, 24 => 0xf0e6f45bf0e53804f0b3b958f0804fb8f0759afdf05630cdf00a7f76f008d9a9eff34a12ef8f0254ef1f004cef03871eeefdf988eeddb2bbeecda8f8eec41471ee9f484bee936416ee6744aaee5c41c7ee587d50ee42a838ee330f85ee0f2c2aee0badebee090659edf84031edceb31bedb5ee6dedb4ffc6edb1d2a7ed784389ed4a3ecaed0991efecd489f7ecb0f16cecad6d1ceca30d89ec953893ec7bd2e2ec4e636dec1a55b1ec007132ebfda99aebcdba36eba62559eba35667eb477ce2eb12ade9eaf3ab7deace742aeab89a10ea9f905bea79ca0eea72a264ea4dbb54ea2c7e8aea2a57a9e9d6bf0ce9d2a346e95de944e8bdf12de8b96856e8a85c02
  | 7, 25 => 0xf8b68fc1f8aa079bf87c35dcf8652d4af85763bff8534844f84907b6f81cba4ef7f4781ff7aedcd5f7ae3510f79fce03f78595cbf77d9447f771dbe4f766e720f75ce064f698a31df6819ca5f64e45d9f6316362f5fd26dcf5ef30d3f5c84f53f5b5b326f55b6da7f53c2b1cf52def05f523895df4dc82a0f4cad83af4b52652f494a606f48dc47df481db33f47c8197f47418e3f469caf3f427b907f4264e6df42637cef41548bef3f55c56f3e928d1f3d87f7ff3c09ea2f3a0b23af38df48bf3667e36f3643e79f342bbfbf3412ecff2cf0fadf2967310f2917517f2713c5bf264f621f25056e8f21c923ff1fdc921f1ee5b8bf180fe26f1710cb0f0f5b7c2
  | 7, 26 => 0xffef333fffe836c7ffba6adbffa8cb86ff54216aff0e5f39feff169ffe9888c1fe3e28e3fe204b9ffdfcc605fd9c6aa0fd903369fd5aec58fd0886c5fcffefe1fc86c718fc792c06fc6db308fc6a6169fc5978d2fc16a82bfc09642efbec77adfbb3eaeffb7b65c8fb763187fb44f4a7fb3c0fc5fb33ed66fb0291e7faed274afaabea9bfaa06856fa6b5027fa3cb1a0fa157eacfa0eb0fff9ff19d6f9d0eff8f97bbcf7f968ac25f905cab7f8e4b3acf8d869e2f8cd7327
  | 8, 0 => 0x12afea6012859ef0127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a0ebf39420e0815b50dadfa5a0d82bce40c5d09e50c51f0e90bfe0a830bec28f30b8bc3500b66c6c60b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d109c00ece09362f25090539cd07db97c8072f7f9a072b442106d3b6a906cf1f810630f1ee05dedabf05576b580542e9eb04c063540449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b1b26b029f3d030207384501dbcf08019e54010149a9e5012c952501203cb5011ae94c0028e6e600274461002734cd
  | 8, 1 => 0x224ab559224177ba2240676921fceae321746136216a7a5e213adaef211ed87820e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51df557b81dedaf2f1da0ad9c1d6cc1251d29cf891cf51ab41cb620801c4397801bfa5e071bcad3701b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871a8a871e1a69146e19d9378519cec22119adf713194af0fa191da05119056fde18f6971718d249fc17beeb92179e925316fa6d0e168f19c1165c071915ecdf7b15c9f8f41526407d14e4c638143b447a13f2b34813e03d4013d5d67113b9b29913b0aa69139e092c1398ef5013741cbf136e7e0313172ba7
  | 8, 2 => 0x3415ef49340a2dc33380ffa7326090e2321af598320ae77e31e4c1ee31caa44b316461b03157935130f8a76830ef0df930be63352efa42272ee480802ecb0af82eaf12402e8161812e5e87332e5ad0f42e1d54c32de250752dc2dfc42d9c2f0a2d85324f2c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad929cf964b299e18fb2946da27292cd5a028e43b1e28d33cda28c93b4a285ea28a28501ec727fb74ab27b71d74279ef9052770017726404a90263c19f42629e4ba2617efd52603f20d25b8ea7e258b089325050bbd24582c8423d4433c23c8f7f123771c9922a83ace227957f7
  | 8, 3 => 0x449bf73f4464ac9d44474d234424224d4328eb01431145a443007ac4429afbc4428f55044273a13c423aaae8422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4123d2d440fbaa5140bb7374404bf199403b100f3ff68f7c3f6bf1183f3c68383ea9d6383e97322d3e95daab3e8e344a3e70b6583d5b38783d421e443ceb48163c82caf53c5548163c1a0eb13bef7fd43b7a38d33b6409d33ac240543ab903833a5d6d8d39def1f939c157c73958a0f3394fb8b4392c4c5d391d2efe38b59803379bce5137839df33758d8c136c21e2336703f8936650291362d840b360b263135d682b2351f28e73517af4534fd8f9434f24128
  | 8, 4 => 0x54faa4b654b439e85497707f53af9a6d536d36bc52f4ce4052d9dbb352c7434052c2d7205288adbf528778155259d3f651e8ca4851b693ab5169f3c24ff417044fd860234fb656414f8361d94f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d654bd94d625a1e4d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934ba432784b7de2204b4f885c4a46c8134a3e12424a0329c54982a83a48c49ed04884a17c48812873485d335648262bfc47e83f4847aa8650479eb2bf475dbbe84747e7a84729fcca4719203d467d24f3462e36a1460f73274553225e455186bb454ab35b451c491b44fac76444cc331244a1f912
  | 8, 5 => 0x657e3cb16548fcf365386bc565141a55650d018564f452d7648b31c7640b0b2163ce40ab62e4a8246256236e623d59bb61c4ca0961aab76f619d587e61437d3a6123ef4760de9ed75ffebdc45fe8db155faa0f485f42f66a5ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d7a22bc5d2578a05d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c09abb45be9bf4c5bc117205b104e755b03cc9f5abc8ed05ab1743c5aaf22835a85d80d5a659f515a3189ca58d9d41758afec955843cc1457897d185709eed656f6dacc56cab36256bc14ea5627727b561f193b55b0691a55802c59555817c9
  | 8, 6 => 0x744b2fc67433b9e77432ac4a73f2d57473effae773d6544573c806ee739aba4d72f0848b72d33a11723112c2712eded371246430709f29e0709007b36ffb47d66fe334a96efb5b9c6ecdba586ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16d58edfc6d0443e06ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6af34b896aad1ab56a9e979869a020e96992b6f76990f250698745fb6905f1de68cac957689a8b93686b79bd67fd978d67c38335679d2e7c66a00faf668492776633c4bb661c891c65b7cff065a9e55465a3f96a6589e6d0
  | 8, 7 => 0x8160916380f8674380bf2f2980761e00805cdfa18059a252802bb5fe7faddb687f4e6f717eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387cacc4a47c6652a27c64df8a7c5cd0ed7c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d5957a4a86af7a0189a879fe75a079eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe8877cf2def7761408c775fe21d7703944876f5200b76ce8273768099a47656ba3b7610422375df2cbd75d9148e75ae762f75a3384475846a72757c98e9757993917546e97a7506df3b
  | 8, 8 => 0x92271bc392251e769193bfe8916cbbed913ca0a890bff9e990bb5efa904481bd9016997d8ff294fe8fd5b8278f9deae28f7e85b78e51afca8d8d8c8c8d7050208cf9d90f8cf5db518ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b313f378af104c38abc432d8a80765f8a59084f8a31c07589bf6639896c6154896abc1d891d8b73890870db88f3d1a288d9bf0888d6de54887fc3178836d176882cc92987d44ae6878f7c00873abcfc873a7812869920c38679d8ee863e8dca85e9baae85ac8cf985a5fba685618e7785096e7584a4eb09848e733984554d618379858d8338b34d8335bccb82bdd06b82912c538245fc6c81a96b4a81825f16
  | 8, 9 => 0xa1798e48a1227608a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fabd1cf9f7083209f665d639ed6f20d9eb37de09e7fde839e6b37349e57715f9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d31aa1e9d1ccf2c9cf9dcd99c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99601a5b99563c299953801d98a02c33988a940b9856c76d980b9786975a855b973ed5bb971b78fa971576b396bfd52d960e6f8095f617029575775e943c37c0942285489415222e9403e07a93ef512a93bc194993a36a9b936e5d7d92e0a5cc92b76c1d925f47ca924c0e44
  | 8, 10 => 0xb1e4d48fb1b9b89cb1935d20b1902a73b1835a13b12b8a76b0ba412eafe6373aaf22ab5cae42d19aae13f666adeac070adb40031ada8e087acd12ef0ac905a35ac857047ac6a2aeaac0707d9aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa3c91dea9fe99aea9dcb0daa9c4022ca9a9ef92a9167427a8b166afa87d0737a7b45779a7a52599a787170ba7451c10a7325707a707e295a6cad64ca6c36e48a69ea38aa6762c30a641cd3da6132c8fa5e1048ba5979a20a595d4a4a54897d8a5131d6fa4bc5e18a45d8df3a4219285a408e3d7a3bc95ada2dc573ea2856c09a230c1eda22ad984a1f93924
  | 8, 11 => 0xc25b793ec24a4dcbc249bed2c22f99e2c2054b3fc1c7c6d9c188a4c0c16ff612c1162fb5c0ded9e4c0b1d38bc01f313fbffa6377bf604b5fbf043721be91cc00be9151c1be447e4cbe3cff8dbdadf2e6bd678d02bd29a123bceb6dddbca76cc7bc61b383bc493651bbec2fc5bb73ec4ebaf6b536bac7e909ba84f501ba7e2584ba6412eaba5dd02cba304ae5ba193071ba0fad65b94a71c2b917cd8fb91526ddb8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5f3d32ab54ee1f2b4cd11d0b428e0a8b3a73663b398956eb38e477eb38bd90ab36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b288bb04b270e6df
  | 8, 12 => 0xd303e22ad2ef3c3dd2e7ae7fd271b2e9d220727dd1bae1c4d170931fd134612bd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf7e006acf1e1ca8cee4c0d7cecdbb2dce88a557ce791111cdfdc547cd75390ecd3d5fe9cd12eb77ccaea0ebcc48fdc4cb9ed109cb56f0a8cb0bf4d2caea6e3dcaada87dcaa8a944ca247a61c9d64155c9a9074bc9819739c95ae30ec93813c2c8ca003fc88e04d1c8755623c8056c20c78ef939c74fc98cc749d4ecc705df31c6d9260ec6baaf4ac6b13515c666052ec665ab70c5d12534c5abd254c577fa23c56e85b2c4fea445c4c3a943c4724e40c3c94e1ec397ce49c37a77fbc35c2706c31a71ffc2f82f95c29e68eec267a10b
  | 8, 13 => 0xe3e7eb29e3db6be9e39c45fae2699555e24d3f82e1b418c1e11b01c6e079795be02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33df7e4a35df6958f2df632782df4c7c1bdf333469df3041e7df281c36df14aed6deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db34880bdb22e5a3db1011a3dadfddefda67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d76b586dd7575791d744e4e4d72c1efbd7202886d64c5e49d5e16ecbd5a17579d5785759d56e1b5dd54dbb4ed54d50f2d513ef94d4f91132d4f48d21d4e71ac7d4950c5cd46d5c29d4029aa7d3c19d67d3261dd9
  | 8, 14 => 0xf589f083f52ca743f50052a3f4ea3e47f4e5aef1f4d26aa8f4a87c20f45aea18f43ab31cf412b20ef2d80fa1f2cdd8a2f2b86089f2301733f1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09436cef00a7f76efced22eef8f5aa1ef56e089ef463ff4eeddb2bbee9ef714ee936416ee43f5cfed4cb68cec49cb77ec02065ceb9a0147eb6e52dfeb693e5be9c11186e9b49d18e9b0e5b2e9ac4e8ae98d012ee955a311e90c618ae857eb01e7b46f4be7ab06f8e7a23e5ee7919837e6c9add1e6b6c017e646e807e61bc707e60659a2e5b3348ae59728e6e548998ee5439b84e5427ecae4fa4eb6e4ee52bee48b24f7
  | 8, 15 => 0xff42f187ff1600c5fea82cddfe9888c1fe2600bafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fcd07d12fc481500fbec77adfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa3b72c5fa15893bf9305a69f8213c27f7e6f7f4f7705476f6e3b16bf6ba45b7f65a6128f5fca222f5d284e5
  | 9, 0 => 0xfbec77adfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccf080f080f080f0808080808080808080ffff0000ffff00000000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccc888888888888888888888888ffffffff000000000000000000000000
  | 0, 1 => 0xcccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ffccffccffccffccccccccccccccccccf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000ffffffff888888888888888888888888ffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffff0f0fffff0f00000000000000000fffff0f000000000fffff0f000000000f0f00000f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 3 => 0xcccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f00000000088888888888888888888888888888888ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000
  | 0, 4 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffccffccffccffcc00000000000000000000ffff0000ffffffffffffffffffffa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0000000000000000055555555555555555555555555555555ffaaffaaffaaffaaaaaaaaaaaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 5 => 0xffccff00ffccff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000ffff0000f0f0000000000000000000000000000000000000fffffffffffffffffffffffff0f0f0f00000000000000000ffffffffa0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 6 => 0xff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffff00ffffff0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0ffcc0000ffcc00000000000000000000f0f0f0f0f0f0f0f0c0c0c0c00000000000000000ffffffffffffffffffffffffffcc0000ffcc0000ff000000ff000000
  | 0, 7 => 0xaaaaaaaaaaaa0000aaaaaaaa00000000ffffffffffffffffffffffff00000000f0f0f000f0f00000f0f0f000f0f00000f000f000f000f000f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc00000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 8 => 0xcc00cc00cc00cc00cc00cc00cc00cc00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffff00000000aaaaaaaa000000000f0fffff0f0fffff0f0fffff0f0fffff33333333333333333333333333333333ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0fff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 9 => 0xcccccccccccc0000cccccccccccc0000ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0ff88ff88ff88ff888888888888888888ffccffcc00000000ffccffcc0000000000ff00ff00ff00ff00ff00ff00ff00ffffccff0000000000ffccff0000000000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 10 => 0xff00f000f000f000ff00f000f000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000ffffffff0f0f0f0fffffffffffccffcc00000000cccccccc00000000aa88aa88aa88aa888888888888888888aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaaaaaaaaaa00000000ffcc0000ffcc0000ffcc0000ffcc0000
  | 0, 11 => 0xffffffffffff0000ffffffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0cccccc00cccccc00cc00cc00cc00cc00ffff0000ffff00000000ffff0000ffff00000000ffffffff00000000ffffffffccccccccccccccccc000c000c000c000ff00ff00f000f000ff00ff00f000f000ffffffff00000000cccccccc00000000
  | 0, 12 => 0xfffff0f000000000f0f0f0f00000000000330033ffffffff00330033fffffffffffff0f0f0f0f0f00000000000000000ffffff0000000000ffffff0000000000cccccc00cccccc00cccccc00cccccc00ffcc0000ffcc0000cccc0000cccc0000f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0f0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 13 => 0xa0a0a0a0a0a00000a0a0a0a0a0a00000ffaaffaaffaaffaa000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0faaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffff0000000000ff00ff00000000000033003300330033ffffffffffffffffffffffff00000000ff00ff0000000000
  | 0, 14 => 0xffff0000ffff0000cccc0000cccc0000f0f0f0f0f0f00000f0f0f0f000000000ffff0000000000000000000000000000f0f0f0f0f0f0f0f0f000f0000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fcccccccc88888888cccccccc88888888f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff000000ff00ff0000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a00000ffff0f0fffff0000ffff0f0fffffff00ff00ff00ff00aa00aa00aa00aa00ffccff00ffccff00ffccff00ffccff00ffff0000ffff0000ff000000ff000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 0 => 0xff00f000ff00f000ff00f000ff00f0000f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000c0c0c0c0000000000000ffffffff00000000ffffffff0000ffffffffcccccccc0000000000000000cccccccccccc0000cccccccc00000000000000000f0f0f0fffffffffffffffffffff0000f0f00000ffff000000000000
  | 1, 1 => 0xfcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f000000000000000000000cccc3333cccc3333cccc3333cccc3333
  | 1, 2 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff333333333333333333ff33ff33ff33ffffccffcc00000000ff00ff0000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffccffccffccffccff00ff00ff00ff00888888888888888888008800880088000033ffff0033ffff0033ffff0033ffff
  | 1, 3 => 0xcccccccccccccccc3333333333333333f0f0f0f0f0f0f0f0f0f00000f0f00000fffff000ffff00000000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0f00000f0f000000000000000000000ffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffffffffffffffffff0f0f000f0f0f000f000f000f000f000
  | 1, 4 => 0xcccc8888888888888888888888888888ff00ff00ff00ff0000ff00ff00ff00ffff00f000ff00f000f000f000f000f000cccccccccccccccc8888888888888888cccccccccccccccccc00cc0000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00f5f0f5f0f5f0f5f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0
  | 1, 5 => 0x88cc88cc8888888888cc88cc88888888ffccffccffccffcccc00cc00cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffaaaaaaaa000000000000000000ffff0000ffff0000ffff0000ffff00cccccccc33333333cccccccc333333330f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff
  | 1, 6 => 0xff00ffff00ff0000ff00ffff00ff00a0a0a0a0a0a0a0a0a0a0a0a000000000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffff00000000f000f00000000000fffff00000000000fffff00000000000ffffffff0000000000000000ffffffff0f0f0f0fffffffff0f0f0f0fffffffff
  | 1, 7 => 0xff00ff00ff00ff33ff33ff33ff33ffaaaaaa00aaaaaa00aa00aa00aa00aa00ffff0000f0f00000f0f00000f0f0000000000f0fffffffff00000f0ffffffffff0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a00000ffff0000ffffffff0000ffff0000f000f000f000f0000000000000000000ffccffccff00ff00ffccffccff00ff00
  | 1, 8 => 0xcccc8888cccc8888cccc8888cccc8888ffffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffff00000000cc00cc0000000000ffff0000ffff0000ffff5555ffff5555fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 9 => 0xffffffaaffffffaa0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000fffff0f0fffff0f0afaaafaaafaaafaaafaaafaaafaaafaaffffffffffffffffcccccccccccccccc0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 1, 10 => 0xffffffffffffffffffff44444444444444444444444444444444ffccffccffccffccffccffccffccffccfff0fff0fff0fff0fff0fff0fff0fff0aa88aa88aa88aa88aa88aa88aa88aa88fffff0f0f0f0f0f0f0f0f0f0f0f0f0f033333333333333332222222222222222aaaaaaaa88888888aaaaaaaa88888888
  | 1, 11 => 0x33333333333300003333333333330000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
  | 1, 12 => 0xffff0000ffff0000000000000000ccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff00008888aaaa8888aaaa8888aaaa8888aaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffff0000ffff0000ffffffffffffffffaaaa0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 13 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffffffffff000000000000fffffffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffaaaaaaaaaaaaaaaaffff0000ffff0000c0c00000c0c00000cccc0000cccc0000cccc0000cccc000000000000ffccffcc00000000ffccffcc55505550555055505550555055505550
  | 1, 14 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000ffffffffffff00000f000f000f000f000f000f000f000f00ffffffffccccccccffffffffccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 15 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000fffffffff0f00000fffffffff0f00000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccca8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f0f0f00000000cccc0000cccc00000000000000000000
  | 2, 0 => 0xffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffff0f0ffff0000fffff0f0ffff00000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffff0000ffff000000000000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffffff000000000000
  | 2, 1 => 0xffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0ffffffffffffffffffff0000ffff00008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f00ff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ffffffff00000000ffffffff55555555
  | 2, 2 => 0xf0f00000f0f00000f0f00000f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f00000000000000000ffccffccffccffccfffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 2, 3 => 0xffff0000ffff0000ff00000000000000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f000ff00ff00ff00ff55ff55ff55ff55ffafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0fffff0f0fffff0f0fffff0f0ffff
  | 2, 4 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000333330303333303033333030333330300f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5faaaa8888aaaa8888aaaa8888aaaa888855554444555544445555444455554444
  | 2, 5 => 0xccccccccffccffccccccccccffccffccfff00000fff00000fff00000fff000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fcccc8888cccc888888888888888888885555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffff000000ff000000ffffffffffffffffffa0a0a0a0a0a0a0a0a000a000a000a000
  | 2, 6 => 0xffffffffffffffffcccccccc0000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a050505050505050505050505050505050000000000000000000ff00ff00ff00fffffffffffafafafa000000000000000033333333333333333030303030303030
  | 2, 7 => 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b000ff00f000ff00f000ff00f000ff00f0babababababababababababababababa03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa0000000000ffffffff55555555ffffffff00550055005500555555555555555555ffffffffaaaaaaaaffffffffaaaaaaaa
  | 2, 8 => 0xffffffffffffffff003300330033003300ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa0000ffff0000ffff000000ff000000ff0000ff00ff00ff00ffffff00ff00ff00fffffffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000
  | 2, 9 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaffff00cc00ff00cc00ff00cc00ff00cc00bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0f
  | 2, 10 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3a0a0a000a0a0a000a0a0a000a0a0a000ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000cccccfcfcccccfcfcccccfcfcccccfcfccccffffccccffffcccccccccccccccc
  | 2, 11 => 0xccccccccffffffffccccccccffffffff00003333000033330000333300003333ffffffffffffffff00ff00ff00ff00fffffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc000000000000555555555555555555555555ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 2, 12 => 0xffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000cccc0000cccc0000cccccccccccccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaff00ff00ff00ff00f000f00000000000ff00ff00ff00ff00ff55ff55ff55ff55ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000
  | 2, 13 => 0xaaaa8888aaaa88888888888888888888aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ff00ff00fc00fc00ff00ff00fc00fc00fffffffffffffffff0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 2, 14 => 0xffffffff00000000aaaaaaaaffff0000ffff0000cccc00000000000000cc00cc00cc00cc00cc00cc00cc00cc0000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000afafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000
  | 2, 15 => 0xfff0fff0fff0fff0fff0fff0fff0fffffccffccccccccccffccffccccccccccffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333ffeeffee00000000ffeeffee00000000ffff0000ffff0000f0f0000000000000faaafaaafaaafaaaaaaaaaaaaaaaaaaa
  | 3, 0 => 0xf000f000f0f0f0f0f000f000f0f0f0f0fffffffffffffffff000f000f000f000ffff0000ffff0000ffffccccffffccccffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccffccccccccccccccccccccccfffff000fffff000fffff000fffff0008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8affff0000ffff0000ffffff00ffffff00
  | 3, 1 => 0xfafafafafafafafa0000000000000000ffffff00ffff00000000000000000000ffffff00ffffff00ffff0000ffff000055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000
  | 3, 2 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 3, 3 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff0033330000333300003333000033330000ccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 3, 4 => 0xffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0fffffccccffffccccccccccccccccccccf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 3, 5 => 0xff00ff00ff00ff00fc00fc00fc00fc00333322223333222233332222333322220000ffff0000f0f00000ffff0000f0f00000ffff0000ffff5555ffff5555ffff8888888888888888aaaaaaaaaaaaaaaaf0f0f0f0f000f000f0f0f0f0f000f000ffccccccffccccccffccccccffccccccffffffff00000000ffffaaaa00000000
  | 3, 6 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffffffffffffffff0f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcccccccccccccccccffffff00ffffff00ff00ff00ff00ff00ffffccccffffccccffffccccffffccccf0f0f0f0f0f0f0f0c000c000c000c00033333333333333333300330033003300
  | 3, 7 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000ffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33
  | 3, 8 => 0xff00ff00ff00ff00cc00cc0000000000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff000000000000ffffffffffffaaaa0000000000000000ffffffccffffffcc000000000000000000330033003300333333333333333333ffff0000ffff00000f0f00000f0f0000ccffccffccffccffccffccffccffccff
  | 3, 9 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ff00ff00ff000000ff000000aaafaaafaaafaaafaaafaaafaaafaaaffcccfcccfcccfcccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0fff0fff0fff0fffffff000fffff0000000000000000000cfcccfcccfcccfcccfcccfcccfcccfcc
  | 3, 10 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaccccccccccccccccffffffffffffffffff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000ffff0000ffff0000ffff0f0fffff0f0f
  | 3, 11 => 0xffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000f0f0f0f0000000000000000000000000ffff0000fcfc0000ffff0000fcfc0000
  | 3, 12 => 0xffeeffeeffeeffee00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff88aa88aa88aa88aa88aa88aa88aa88aaaaaaffffaaaaffffaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffff0000ff000000ffff0000ff000000
  | 3, 13 => 0x3333333300000000333333330000000000000000ffffffff00000000f0f0f0f000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00fffffffffff0fff00000000000000000
  | 3, 14 => 0xf0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033ffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0fffff000ffff0000fffff000ffff0000
  | 3, 15 => 0xff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0bbaabbaabbaabbaabbaabbaabbaabbaaffffffffffff0000ffff0000ffff0000fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 0 => 0xff00ff00ff00ff0000000000000000ff00ff00000000000000000000000000ffffffff00000000eeeeeeee00000000ccccccccccccccccdddddddddddddddd00000000ffffff0000000000ffffff005544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccdddd
  | 4, 1 => 0xff000000ff0000000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 4, 2 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaf0c0f000f0c0f000f0c0f000f0c0f000ffff0000ffff0000cc000000cc000000ffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000
  | 4, 3 => 0xffffffffff000000ffffffffffa0a0a0a0a0a0a0a08080808080808080aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffaa00000000ffffffaa00000000ffffffffff00ff00ffffffff00000000c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc000f000f000f000f000f000f000f000f
  | 4, 4 => 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cffffffffffffffffc0c0c0c0c0c0c0c0ff00ff00f000f000f000f000f000f00000000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 4, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0fff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00000f0f00000f0fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 4, 6 => 0xfffff0f0fffff0f0ffff0000ffff0000aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0fffffffffffccffcc0000000000000000
  | 4, 7 => 0xffffffffccccccccccccccccccccccccfffcfffcfffcfffc0000000000000000ffffffffffffff00000000000000000055555555444444445555555544444444ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffff0f0ffff00000000000000000000fffffffffcfcfcfc0000000000000000
  | 4, 8 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c00000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa0000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222a080a080a080a080a080a080a080a080
  | 4, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050fffffafafffffafa00000000000000005454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff000000000000000000ffffff00ffffff00
  | 4, 10 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f088cc88cc88cc88cc88cc88cc88cc88cc
  | 4, 11 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000ff00ff00ff00ff00fa00fa00fa00fa00fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00abababababababababababababababab
  | 4, 12 => 0xffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f000ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccff0cff0cff0cff0cff0cff0cff0cff0cff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa000000ffff0000ffff0f0fffff0f0fffff
  | 4, 13 => 0xffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff0000000000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000
  | 4, 14 => 0xfcccfcccfcccfcccccccccccccccccccff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff333333333333333300000000000000000000000000000000ffffffffffff0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000
  | 4, 15 => 0xfffff0f000000000fffff0f0fafafafaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 5, 0 => 0xf0c0f0c0f0c0f0c0f000f000f000f000ffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500
  | 5, 1 => 0xfafafafafafafafafafafafafafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff
  | 5, 2 => 0x555555550000000055555555f0f0000000000000f0f000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffcceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffc
  | 5, 3 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aaaaaaaaffffffffaaaaaaaafffffffffaaafaaafaaafaaafaaafaaafaaafaaaffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 5, 4 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 5, 5 => 0xff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000
  | 5, 6 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505
  | 5, 7 => 0xff00ff00aa00aa00ff00ff00aa00aa00fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 5, 8 => 0xfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0000000f0000000f0000000f0000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 5, 9 => 0xfcfcfcfc00000000fcfcfcfc00000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00ffffcccc00000000ffffcccc00000000
  | 5, 10 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffffffc0c0ffffc0c0ffffc0c0ffffc0c000005555000055550000555500005555
  | 5, 11 => 0xffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff0030303030303030303030303030303030ffffccccffff0000ffffccccffff0000fafafafafafafafaaaaaaaaaaaaaaaaa33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0
  | 5, 12 => 0xfffafffafffafffafffafffafffafffafc00fc00fc00fc00fc00fc00fc00fc00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 13 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80100f0300e5020030340c01540302c0a0240550200301c0601540400c02004005
  | 6, 0, 0 => 0x307007044290ad8000a8080100302c0160001d00c1c01c110a58000200400c070a0236000080100309c1b0998000940800c070902360000400c0201c220018000200302c0d0840560001d00c1c080110418000680302c1f044006000080100b07811041800074030700706c1060001a0640b01c110018000601702c070441660000800c1201c1505180004c0304807044106
  | 6, 0, 1 => 0x1800c3d01c110418000200402c3c06c266000080103b0e8110e5800010030081f0440060000802c0f044380398000a8080100301c0c6000080dc0b01c360d58000200401c110d01060000800c0b06c260cd80001019008070440060000400c070c8110018000c40400c0201c1160000800c3002c1b0418000200400c0b06c2f6000080100f0442e0398000102d0b007044236
  | 6, 0, 2 => 0x80100b03c210398000100201c11128006000041240302c1b04180001003070200442960001800c4801c1b0418000200b11c110142660000400c4601c4504180000c1c01c110a40560000400c1c01c1b0a580004c0301c111101060000400c02044430018000200310811014236000080f007044051058000104002c070441060000302c070fc000158000f80400c0b004006
  | 6, 0, 3 => 0x400c070445508d8000100302c5414c106000081400b11c110998000200402c1b12826600008140030e8110418000200400c0b1482660001a00c0b01c510018000200302c1b040336000081403c01c240418000203c01c240140e60001800c0b13c110598000104b00c0b06c266000040640b07c11001800020031384d0442360000800c0b01c4c0158000104b09c47044106
  | 6, 0, 4 => 0x800c0b01c1117180001003008071440060000412c0302c1b0418000100b03c1116c0e60000802c4704438099800020030e8110143960000307007044380a58000200302c01000056000081400306c2e0418000200402c5a0440e60001d1641c01c110418000100b1603b04439600008010470442e0998000200415c07090106000081403c158110418000601702c4f044106
  | 6, 0, 5 => 0x400c0b06c660418000101902c07144006000080100301c241958001903702c630441060001300c1201c22041800010030b4070442360000800c621841104180001059070200441060000800c0b0041001580000c0b0281b0000560005000c0b16011041800020371800704435600003120070445f0418000100301c11178106000030b44e01c1108d8000200402c5d0440e6
  | 6, 0, 6 => 0x1300c12044430418000200301c0c0140e600008010030042e0418000200400c61044266000080106d02c07045800010031b007044106000080100302c4c0e58000200301c6b0142360000302c58044050e58001a80b01c110140e6000690200402c470458000106802c0f0440e6000041641c01c110a58000200301c0c0400560000400c6701c1108d8000100300807090006
  | 6, 0, 7 => 0x800c770e8110e5800010030b44d044236000031d807044101d5800010031d007044006000730100302c07045800020041c8070441060000800c07030380418000100302c4500410600008010031c47004180006003120071bc106000080100301c0604180004c1201c111281060000400c0b01c451b98001400302c1b16c1060000800c0b004380418000100b11c1116c266
  | 6, 0, 8 => 0x80107f03c110398001f80b01c11000056000081400b0ec110418000200302c1b0142660000801c241280508d8000200301c7d01423600003070070447c0418000200402c711ec106000081e83702c1b0418000200309043014236000030080704400015800010030080706c006000081e40b03c110398001903702c070d81060006802c070440503980006003120071e0106
  | 6, 0, 9 => 0x400c0b0045b0418000100301c850442360000302c07044840418000200400c3a044266000080b0070440508d8000640b01c11000056000080103c01c2409980000c0b0281120c0560000302c82044000158002040400c1c01c1160008000c1c01c110418000104b00c2706c1060000400c0b1501b04180000c1c01c110402b60001d00c1c01c110418000a81300c1201c116
  | 6, 0, 10 => 0x800c0b2201104180000c0201c110e00060000800c4e01c2408d8000104b02c3c06c1060001300c1201c240418000100301c0c16c1060000802c3b044050e5800020040f0560442660001800c4801c1105980000c0b16077044396000081400302c1b099800060031d8070441060000302c1f0440001580004c8704807044106000860200301c240158000205009c47044106
  | 6, 0, 11 => 0x412c0b06c4a0418000205000c0b06c106000081fc07044050398000600312007044106000031d807044000158000200402c0f2380e60000400c1c01c110a5800020040f0072341060008c02c070448b0158000200302c1b0e02660000800c0b1885304180006017120070441060000400c2d01c2208d80001003008072280060000400c1c01c112258000200400c1b0b8266
  | 6, 0, 12 => 0x80100302c530998000200325c070441060009600c0b01c110418000200b0ec110e03960000400c2d0444308d8000200402c112540e60000400c9402c1b04180012c5002c470441060001300c1224c11041800020042480b06c0e6000080100b03c910398000200302c1b2401060000800c560440523d8001903718007044106000080103b0442e0e58000100302c58044266
  | 6, 0, 13 => 0x2300b01c1101475039c0002004268070300e60000400c0b06c5b0998000200b01c8e0140e60001800c4813c110418000a80412c0302c1b600086010030b40704580004c030480706c1060000821c1224c11041800020040f00d090106000640dc0b01c110d5800264080100b03c116000690200400c0b06d80000c0b01c51000056000040b4070444a08d8000209801c110140e6
  | 6, 0, 14 => 0x400c0b02809041800010030b4070902360000801003280070458000200400c0b0449f60000800c9e01c240158000200302c070449d600008010032701104180002003138071ac2360000402c3b0445b0e58000200400c070301060000319c070441026d80007403070070881060000802c620ec1104180004c0304807054106000080100b03c220398000200b1dc3b044396
  | 6, 0, 15 => 0x81400309c1b0418000741c01c111281060000800c4d0440508d8000200409c470442660001800c07044a8041800074030701110c1060000800c0b29c100158000200402c07044a6600008294070440508d80002004118071ec1060000801003118a40418000200402ca30440e60001d00c1c01ca20418000200402c3b0442660000302c54188110418000200400c07284106
  | 6, 1, 0 => 0x41a07f01c110398000100300807044006000081400b0f01b0418000200400c071c0ac60000802c07044ab0418000100302c711141060000802c47044260cd8000100302caa0441060000400c0b150110998000200302c6206c1060001800c4801c220418001a07902c070440e600008010030340c04180001003070070882960001300c1201c110518000100301c112a4006
  | 6, 1, 1 => 0x30b4070440508d8000104b02c470442660000800c0b01c0901580002003048070901460000400c2d01c1b08d800060031201110c1060002a07403070070458000204e0b0070442360000400c1c044430a58000200400c07044ad6000080100302c1b0998000104b0f0070901060000802c5d0440503980002087048070441460000400c1c01ca20a580012c0302c1b040056
  | 6, 1, 2 => 0xb200c1201c110418000100302c07044b16000080100b03c240398000740301c112c01060000319c1201c110418000104b00c1b0b81060000319c070440508d8000205002c1b128106000080100b2bc4a0418000200402c071ecac600018120070444a0418000104b0f056044106000081400302c5204180012c5000c0b06c10600004070070444a0a58000200402cae0440e6
  | 6, 1, 3 => 0x402c07044b704180001003008072d8006000081e47f01c11039800020b502c070441060000400c580e8110e580001003150610441060000400c1c01c1119580002003048930441460000800c07044b404180002037180630441060000400cb301c1108d8000600302c071e0166000041a00b01c8e03980000c070905b0142360001d00c1c01c2404180012c0302c1b0e0106
  | 6, 1, 4 => 0x80100b0044a0418000200400c072ec106000080102c1341108d800020ba00c0b01c1160001a00c0201c110018000100301c112c0296000080dc0b18c110d58000200400c0b2906e60000800c07090052e58000a8081400302c1b60002a0600312007045800010b82300b06c106000030b4070443808d8000601702c071e01060000400c7601c11001800010030b4071ac236
  | 6, 1, 5 => 0x81e40b01c8e0398000200401c0c1281060000802c0f044050398000200402c0f06c0e6000080100b044bf0e58000200b01cbe0140e60001800c4801c240418000200400c0c10c10600008010071ec0c041800010030700709029600003070bd01c1104180000c1201c112f0106
  | 7, 0, 0 => 0x80100b01ca2128107000130100302c07088107000080100b0447b290107000c60108c02c0709010700008010c500c0b2901070000402c2c01c1116c107000080100b07c11128107000083100b01c1130c1070000400c0b1601110c1070000400c0b01cc2044107000083040302c070441070000004c03048070441060000800c0b01c110e026700008010033001110c2370003e0680302c07044007000640100302c07044107
  | 7, 0, 1 => 0x80100302ccb044267000080101701c110b8107000080100301c113281070000800c0b01cc90e010700008010030b4070442370000400c0b034540441070002a0100302c2d01c1170002a0200400c070e8117000080100301c11320107000080100b0447b10c107000080100302c1110c35700008010c502c071ec107000080100331c110b8107000080109200c0b06c107000080109a01c110b80e70000800c0b01c110e0167
  | 7, 0, 2 => 0x80100b044a41281070000302c070885b0400570000800cd201c11040057000080100302c11344107000ce00c1c01c110400570000800c0b01cd0040057000080100318c110b8107000080100302c07044cf7000ce010030700706c107000080100301c112a0107000080680302c07090107000083340302c070441070000402c0716011128107000080100302c0733010700008010c001c111282370000412c0302c1110c107
  | 7, 0, 3 => 0xd90108c02c070441070000801003008071441070000800c4e01c110b8107000080100b044431281070000800c0b01cd80e01070000800c7901c110b8107000080100b01c11128357000081400302c070441070000800c0b01c110140e7000d70200400c0b01c1170000400c0b01cd616c1070002a0200400c2701c11700008010d502c3c06c10700008010d40f01110c107000080100309c0734c107000080100302c07044297
  | 7, 0, 4 => 0x805c0b01c110e01070000400c0b01ce016c107000080109202c070440e7000080100302c47044267000080100302c1137c1070000800c0b01c11240107000de0100302c070441070000801003374070441070002a0200400c0b3704370000800c0b31c110e0107000080100302c0736c107000082680b01c110e00e70000412c0b01c11128107000083683702c0706c107000ce01003070200441070002a0200400c0201c117
  | 7, 0, 5 => 0x400c9402c070441070000302c070445b0142370000800c0b01c11040e770000800c0b18c110e0107000080100302ce60441070000302c1c01c110000570000800c9801c11040057000080100302c8a0041070001d00c0b07007044107000e50600302c071e01070000800c0b01ce40e01070000400c0b01c7816c1070000800c0b138071ac1070000800c0b01ce30400570000800c1110c2e0e0107000e20200302c07384107
  | 7, 0, 6 => 0x80100302c073b06e70002a0200400c6001c1170002a0200400c070447070000801c110b84a0e01070002a0200301c110b8057000860200400cc001c1170002a0200400c0706c2e70000400c070905b0402370000800c0b01ceb044107000da1903702c07044107000080100312007088107000080100b3a83b0441070000400c0b01c113a4107000083540b11c11040057000080100301c110b8107000080100302c073a0107
  | 7, 0, 7 => 0x800cf0158110e010700008010033bc07044107000080108702c070881070000800c0b01c110e01070000800c0b03411040057000080100302c0d06c1070000800c0b01c771481070000400c0b0b407090107000080100302c07044ee7000080100301c3a0901070002a0100302c070905b7000080100b06c4a0403970003e0100300807044007000083b40304893044107000ce01003070070442970000800c0b0281b040057
  | 7, 0, 8 => 0x80101902c0714410700008010f701c113d81070000800c0b13c11040057000080100309c0709010700008010d500c0b148107000080100302c07228107000080100b01c113d41070003e0100302c070880070000800c07044f41c0107000690200400c0b01c1170002a0200302c0706c3870002a3cc0800c0b01c117000080100301c243c8107000f100c0b02811040057000043544b00c0b06c107000080109a02c070840e7
  | 7, 0, 9 => 0x400c070882e16c1070000800c0b3f0113ec1070000800c0b01c3604005700008010070ec3a044107000080100301cd00b81070000800c0b01cfa040057000080100301c113e41070000800c7f01c110e01070000802ca501c110400570000800c0b06c10014f87000e20a80302c070445b7000000200301c24014236000080100300807090107000130100302c1110c10700008010d502c1b1281070002a020040640b01c117
  | 7, 0, 10 => 0x80100309c0a04410700008010034040704410700008074030f007044107000130100b01c11128107000083683701c110b81070000302c1110c5b0400570002a0200400c0b01ca270000400c0b06c4316c107000084000302c070440570000800c0b01c8e0400570000800c0b01c11014b9700008010ff02c07044107000fe0100302c070441070002a0200400c0b07c117000083545002c47044107000fd0100307007044107
  | 7, 0, 11 => 0x80100b01c1142c107000080100302c074281070000800c0b134110400570001800c1c048070441070000400c0b01c5216c107000080100301ce30b8107000080100302c07045097000640100302c070d8107001080100302c07044107000080100301c21030107000083680b01c1141c107000080100301c24040b97000080100341811414107001040600302c07044107000080100301c1140c1070000800c0b01c11408107
  | 7, 0, 12 => 0x400c0b01cdc16c10700008010d511c110b8107000084340302c07088057000080100301d0c0b8107000310f80400c0b01c1170000b01c111285b040057000e20200302c070881070000302c070883816c1070000402c0706c4a16c107000080100318007090107000ce00c1c01c110e01070002a0200400c0b044a47000080100302c070841070000800c0b01cd00e01070000800c070902e0400570002a0100302c07160117
  | 7, 0, 13 => 0x1120100302c07044107001110100302c070440070000800c0b01d100400570000400c0b01c1116c26700008010031201110c107000080107a00c0b06c1070000843c0302c070441070002a0104b00c0b01c1170000412c0302c0734c1070003e0101902c070440070010e0200400c0b01c117000080100b01c3b0881070002a0200400c0b0444370000800c0b034110140e70002a0200402c070447b700c8c02c0704410014758
  | 7, 0, 14 => 0x80111500c0b01c117000e50600302c070441670000845003048070441070000400c0b01c1116c1670000800c0b044f4290107000080108c0f0070901070002a0200402c070444a7000083b4030480706c107000080100b01cd31281070003e0100302c1f044007000080100b1c411128107000080100b01c51128107000080111302c070441070000800c0b01ce30e010700008010030281b0b81070002a020043503c01c117
  | 7, 0, 15 => 0x80104801c111281070000800d16048070441070000800d1801c1145c1070000400c0b01cc916c107000f101003028110b8107000c60108c02c0706c1070000400c0b07007044297000083540b11c110e0107000080101902c070901070000801003034110b8107000082300b01c110140e7000080100302c070441470000800c0b044f410c1070000802c07044f41ec1070000800d1601c11014237000080100302cfc06c107
  | 7, 1, 0 => 0x11e0200400d1d01c117000080100301cfa0b8107000080680302c0706c1070000802c07044f41281070003e0100302c1110c0070000800c0b0281b0e0107000080105902c070441070001800c0b12007044107000080100313c110b8107000080108702c1110c107000080100b01c11470107000080100301d1b0b81070000400c0b01c114681070000801003464070441070002a0200301c110b8387000c62300b01c11040057
  | 7, 1, 1 => 0x405c0b01c1116c10700008010030f020044107000080100301c11488107000f100c0b028110e0107000080100b01d211281070000400c0b01c58090107000080100301c8e0b81070000800c0b034110e01070000801003300070902370000800c0b01c770441070000400c0b31c1116c107000042680b01c1116c0e70002a0200400c0b06c397000080100301c360b8107000080100302c074801070000800d1f02c07044107
  | 7, 1, 2 => 0x849c0302c070441070002a020043540302c1b7000080100b01d260440e7000080100302d250441070000800c0b13c110e01070000800d2402c070440570000400c6a02c07044107000080100302c07090357000080100302c1148c1070000400c0b18c1116c1070003e0100b01c11128007000080100b03c110400e7000640103702c07044107000e50601702c070441070000800c3702c630441070000400c1110c2e16c107
  | 7, 1, 3 => 0x402c071603b044107000250200302c07088107000080100b01c114a81070000401c110b84a16c107001290200400c0b01c117000083b403048070541070000800c0b01c360e01070000800c0b01c220000570000800c0b01cfa0e0107000080740302c070881070000800c0b01c1122c0570000302c4e01c1116c1070000412c0302c07090107000031e40b01c1116c10700008010031fc074a01070000801003134110b8107
  | 7, 1, 4 => 0xce0105907007044107000080100b0ec1110c107000080100302d2f044107000080112e0f007044107000084340302c1110c057000e20200302c1110c1070002a04c0400c0b01c1170000302c1110c3816c10700008010031d00704410700008010370f007090107000080100302c071e01670000800c0b01c8e0e0107000080100301c114b41070000800c0b0452c040057000080100302c074ac10700008010d40f007090107
  | 7, 1, 5 => 0x2a00c0b01c1116c057000080100302d3310c107000080100302c0d084107000080100301c3a06c1070000807403070070441070002a0100302c0706c5b70000800c070902e0e0107000e50600302c070441070000800c0b134110e01070000400cf01581116c107000080100b01c114c80e700008010030f0070442970000400c0b01c1116c107000080100302c070453170000802c4e0b007044107000080100302c114c0107
  | 7, 1, 6 => 0x80100309c0706c107000080100b03c111281070000400c7f01c1116c107000c60108c01c110b810700008010034d0070441070000412c0302c56044107000080100301c24000237000084340b01c11128057000000104b00c0b06c106000990200302c07044057000e20200b01c11128107000250200302c070442370000b01c111283816c1070000302c2d01c110400570000400c0b0b40706c1070000800c070e811040057
  | 7, 1, 7 => 0x80680301c110b8107000080100302c074d81070002a0200400c0b01cd37000130108702c070441070002a0200400c0b1c41170000800c0201c11040057000080100302c074d41070002a0200400c0b01c5170000800c071581101423700008010030080706c107000080100b01d33128107000080101702c071e0107060032300b01c110400580000800c2701c11040057000310200302c07044057000080100b0b007044107
  | 7, 1, 8 => 0x80100302d3d10c1070000800c0706c2e0400570000801003158114f0107000080113b02c070441070002a0200302c07044f470000400c0b01c114e81070000400c0b01cd016c107000080100302c074e4107000080740302c07288107001380100302c071141070000400c0b01d37044007000c62300b01c110e01070002a0200400c4801c117000042686802c070440e70000302c6701c110400570000800c0b37043040057
  | 7, 1, 9 => 0x2a0200421c0b01c117000081f80b01c11040057001420100302c07044107000080100301c11504107001400100302c07044107000da0dc0b01c1116c107000080100302c074fc107000640100302c070881070000800c6001c11040057000080100302c0738010700000010030b40704423600008010031800706c1070000800c0704470040057000080100b01c114f8107000031a07902c07044107000130100302c07090107
  | 7, 1, 10 => 0x80100302c07045477000043540b11c1116c107000080100b01c11518107000085140302c070441070000802c070444a510107000081400309c07044107000250200302c1110c1070000302c070905b040057000080114302c070441070003e0100302c071440070000400c0b01ce316c107000080100b24c111281070000800c0b01c110142370000800c0b044430000570002a0200400c0b01d217000080740302c1110c107
  | 7, 1, 11 => 0x80100302c07088297000080100302c07530107000080103c01c11040417000080101902c0706c1070000800d4b02cea0441070000400c2d01c110b81070002a0100301c110b85b7000080100302d4a10c107000080100302d490441070000802c070444a000057000085200302c07044107000080740b01c111281070000400c6802c070441070000400c0b2cc070441070006401003180070441070000800c0b20811040057
  | 7, 1, 12 => 0x801003120070901070000800c0b07c110400570000400c0b0b4071ac1070000400c681fc070441070000800c0b54011040e770014f00c0b01c115381070000400c1c01c110402970000400c0b0281b16c107000080100b088431281070000800c0b01c62044107000081400302c070881070000800c0b01c220140e7000080100b01c11534107000250200b01c11128107000080640b01c1104005700008010f701c24128107
  | 7, 1, 13 => 0x8010033000706c237000080100302c070455570000302c2d01c110e01070000800c0b01c22040e77000e20a80800c0b01c117000085500302c070441070000800c070e8110e01070002a00c0b01c110e05b70000854c0302c070441070000801003370430b81070000800c0b01d52044057000083b40304807044147000080100302d510441070000800c0b01ca2040057000080100b11c110402670000400c0b0341116c107
  | 7, 1, 14 => 0x400c0b01c3616c107000080100302c070301070000400c0b01cfa16c1070000800c0b174110400570000800c0b044a40400570002a0200400c0b03c1170015900c0b01c115601070000302c0716011040057000080100355c07044107000080100307007044297000e50600302c4f0441070000400c0b01c5806c1070000801003180075581070002a0200402c070ec1170000800cc001c110142370000400c0b13c1116c107
  | 7, 1, 15 => 0x802c070455d1280570000800c0b540110e01070015c0100302c07044107000080600312007044107000081400b0f0070441070000800d5b02c070441070000802c3c01c110140e7000080108702c070901070002a0200400c0b01d3370000800c0b044430400570000802c070447b0400570000800c0b01c110d4057000080100302c075681070000800c2701c110e0107000080100302c07130107000080100302c0706c357
  | 7, 2, 0 => 0x801003324430b8107000085840302c07044107000080116002c070441070000800c0b370430e01070000407403070070441070200302c07044051d40e8000080103c01c240400e70003e0100302c070900070000400c0b57c1b16c107000130100302c930441070000400c0b01c8e16c1070004b00c0b01c110400570000800c0b3a811578107000080101702c070441670000412c0302c0706c1070000800c0201c110e0107
  | 7, 2, 1 => 0x85980302c07044107000e20a80800c0b594117000080100b08011128107000080100302c072882970000802c0711c110140e70000400c0b01d6416c1070000400c070902e16c107000640100302c1110c107000080100b58c07044107000fd0600302c070441070000400c0b1341116c107000640100302c070443570000802c070444a040057000080116202c07044107000083503c01c1104005700008010d40f00706c107
  | 7, 2, 2 => 0xc60100b01c115b0107000080100302c115ac107000080101901c110b8107000080116a02c07044107000080100b0b04d044107000640100b01c11128107000080105702c070441070000800c6001c110e01070000800c0b5a4070440570000800c07044700e0107000080100302c0704426700008011680f0070441070000800c0b01c1159c1070000800c0706c2e0e010700008010073242e1281070000400c8c02c0a06c107
  | 7, 2, 3 => 0x84340302c07090057000080100301d710b8107000080100302c07324107000e20200302c07090107001700100302c07044007000080100302c1110c297000ed00c1201c1116c1070000302c070903816c1070000800c0b01d6f0400570000800c0b06c10014397000080100302c075b810700008010030f02410c107000082687902c070440e70002a0200400c0b24c117000080100302c07044167000085b40302c07044107
  | 7, 2, 4 => 0x800c0b01d76044107000080100b06c4a5d4107000250a80800c0b01c117000080103c01c241281070002a0201d00c0b01c1170000400c07044451c01070004b1400302c07044107000080100301ca20b81070000800c0b01c115d0107000080100302c075cc1070000800c7601c11040057000080100b01c3b090107000085c80302c07044107000080100307c110b8107000081400302c1110c1070000800c0b044430140e7
  | 7, 2, 5 => 0x801003044a40b8107000080100b01c15128107000045e80302c070441070000800c0b5e4070441070000800c0b03462044107000081400b01c111281070000802c070444a0140e7000080109a02c070440e70002a0200400c0b088437000080100302c075e01070000400c07160110b8107000080100b01c11128297000080100302c01040007000080640b01c110e01070000400c0b01c115dc107000083540302c1b040057
  | 7, 2, 6 => 0x800c0b01ca20e01070000412c0301c110b81070000800c0b01d7d040057000130100302c0706c107000080100b5f0070441070000801003300071ac237000080108702c930441070000800c0b07c110e01070000801003044430b810700008010070447b0b810700008010030e811040397000080101702c07044107000080100302c115ec397000080100301c110b83570001a00c0b01c1116c1070000800c0b04443040e77
  | 7, 2, 7 => 0x8010070442e1281070000302c07160110e0107000080100302c070881470000800cc001c110e02370002a0218000c0b01c1170000802c070444a040e770000800c0b1380704410700008010d50f0070901070000800c7902c07044107000080109a1fc070440e70002a0200402c070884a70000400c6802c072381070000800c071dc3a0441070001300c0b01c1104005700008010d401c115fc107000080117e00c0b06c107
  | 7, 2, 8 => 0x2a0218500c0b01c1170000800c791fc07044107000080100302c07610107001140100307007044107000080100301c110301070000800c0b044430e01070000800c0b60c110400570000802c070447b0e01070000860803048070441070000800c0b01c110e035700008010030f4070441070011e0a8080100301c2470000800c0b044a40e01070000302c0706c5b040057000080100301d810b810700008010d500c3a044107
  | 7, 2, 9 => 0x800c0b01c51040057000083503c01c110e01070000800c0b01c77088107000080100362807044107000080100302c3b044397000083545000c0b06c107000080100302c07624107000080100332c3a044397000046200302c070441070000400d8701c1116c107000080100302c8a10c10700008010d502c470442670004b00c0b01c110e0107000080105902c07088107000080100b01c6b128107000080100b618070440e7
  | 7, 2, 10 => 0x400c0b0281b040007000043140302c0711410700008010d50f056044107000080100302c070458e7000086340302c07044057000000200402c0f0440e6000080100302c07630107000080100306c2e0403970000800c0b01c240000570000802c070444a0e01070000400c0b04445290107000080740302c07090107000080100301d8b0b81070002a0200302c070440570000800c0b01cd30400570000800c0b1c411040057
  | 7, 2, 11 => 0x80100302c0d044267000080100301c11644107000080105000c0b06c1070002a0200400c073242e70000800c4801c1104005700008010036400704410700008010031fc070441070000406003120070441070002a0200400c0b08011700008010031200706c107000080100b01c8a1281070000800c0b01c110158f70000400c070e81116c107000250200302c070901070000400c0b0444510c1070000402c07044451ec107
  | 7, 2, 12 => 0x400c0201c1116c107000080100302d94044107000000740307007044106000080100302d0a10c1070000402c07044451281070000400c0b008070440070000864c0b01c11648107000080100302c070a01070000400c2701c1116c10700008010d500c1b0b8107000083683702c630441070002a1900400c0b01c1170000800c7902c070440e7000080100302c070446570000800c3c01c11014237000130100302c07054107
  | 7, 2, 13 => 0x800c0b01d21040057000080119a02c070441070000821c0b01c110400570000400c0b01c11664007000080100302c4f044167000080108702c0706c1070000400c0b3704316c107000086083702c07044107000080100302c07660107000080100365c070441070000801003658070442370000800c0b06c380403970000402c2d0b007044107000080100302c2110c107000086540302c07044107000080100b01c211ec107
  | 7, 2, 14 => 0x81400302c0734c107000083540302c1b0e0107000080100b01c21128107000042e08c02c070441070000800c0b01c11674107000080100302c1b6701070002a0200400c3c01c2470002a020cd00c0b01c11700008010031181110c107000080100302d9b0441070003e00c0b01c11000057000e50600302c070881070003e0100302c0706c007000130100301c110b8107000080100334807044107000ce0100307007044107
  | 7, 2, 15 => 0x80100302c1110c1470000400c6001c1116c107000080100302c076841070000400c070447016c107000080100302c076801070000301c110b85b040057000080105902c072881070000400c0706c2e16c1070002a0200400c0b01c157000083683702c070441070002a0200402c1110c4a7000080109a02c0d0440e7000080100301c1167c107001110100307007044107000080100301c116781070002a0205000c0b01c117
  | 7, 3, 0 => 0x80100302c076981070002a0200302c07044e77000080100301c6b040237000080100b01c11694107000080101702c4f044107000080100302c07430107000080100301c116901070001300c0b01c110e0107000e20a80800c0b01ce170000800c0b01c110144170000400c0b160110403970000801003260070441070000800c1201c1168c1070000800c0b688ea044107000080104601c11128107000080100b0b007088107
  | 7, 3, 1 => 0xe20200302c0706c1070000302c0706c3816c107000080109a02c072380e70002a0200400c0b01dab700008010036a807090107000086a40302cea044107000080100b01c11128147000080100301c61044107001a80100302c070441070002a0200400c070442e7000080100301cd30b8107001a70108c02c0704410700008010031c4110b8107000080105902c1110c107000080100301c510b81070000302c0716077044107
  | 7, 3, 2 => 0x80100302c116b81070000800c0b03c110400570000800c0b01c116b4107000080100301c0c0400e70002a0200400c0b01c6b7000040640b01c1116c107000080108702c070541070000800c0b01c116b01070000802c070ec110400570000800c0b01cbe040057000080100b01c3b06c107000043540302c580441070000800c0b108110400570000800c0b1dc1110c107000084340302c0706c057000640100302c07090107
  | 7, 3, 3 => 0x800c0b2f4070441070000400c0b32c580443970002a0200302c070443870000800c0b01cd30e0107000086c80b3a8111281070000800c0b1c4110e01070000802c071dc11128107000080100301db10441070000800c0b01c510e01070000400c0b07c1116c1070000800c07044f40b81070000800c7902c072381070000800c0b01d33040057000080100302c0d044107000080100302c116c010700008011af02c07044107
  | 7, 3, 4 => 0x81400302c070901070000800c0b01c240140e700008010036dc07044107000080100b294070441070000400db602c07044007000080100301d210b8107000080108701c110b8107000080100302c070902970002a0200400c0b01c8a70000800c07045b50b805700008010036d056044107000086cc0b01c110140e70000400c0b01ca216c107000080100b3a81b128107000080100302c0746c1070000800c0b01c22014237
  | 7, 3, 5 => 0x80100302d5f06c1070000400c0b01c1116c357000080100361807044237000080100b01c0f0440e70000400c0b044a416c107000080100302c07045bb70000800c3702c070443570000400c6802c070881070003e0100301c110b8007001ba0100302c0704410700008010036e40704410700008011b802c07044107000080100b090431281070000400cc001c1116c2370000800c4801c110e01070000800c0b1384d044107
  | 7, 3, 6 => 0x800c0b01d210e01070000821c0b01c110e0107000081400302c0a044107000e2021be00c0b01c1170000800c0b01c24040e7700008010c00b0070442370000001003070070442960000800c1c01c11014237000086f43702c07044107000080100b32c11128397000080680302c070440070000800c0b6f007044107000e50600302c1110c1070000400c0b0444316c1070000402c070447b16c1070002a0100302c07044457
  | 7, 3, 7 => 0x80100b0b01110c107000e50600b01c111281070003e00c0b01c110e0007000080100302c713b01070000402c070444a16c107000080100301c3a148107000080100302c07045c37000080100302c11708107000000200402c47044266000130100302c070441470000800c070442e70410700008010031fc07238107000080100b700115d4107000043503c01c1116c1070000800c0b24c11040057000080100b01dbf128107
  | 7, 3, 8 => 0x80100b01dc70441070000801003718070441070000301c110b83816c10700099020042680b01c1170000800c0b01c1b000057000087140302c07044057000080740302c0706c1070003e0100302c072280070000400c0b01c11154107000e20a80800c0b01c227000080100302c07045c470000302c07044453d0107000081400302c560441070002a0200400c0b01c217000000205000c0b06c106000000600312007044106
  | 7, 3, 9 => 0x83b40304807044107000087380302c07044107000080740302c200441070000800c0b088430400570000800dcd02c0704405700008010070ec110b8107000080100302c07730107000080100372c0b06c1070002a0200400c4601c117000080100372807044107000084340301c110b8057000080100302c07045c970000801003720110b8107000250200302c0706c107000080100302c07440107000e20200301c110b8107
  | 7, 3, 10 => 0x87440302c070441070000400c0201c11040007000080100302d3f10c1070000802c070884a040057000080100309c07044267000080100303461044107000c60108c02c07044107000083683702c070d8107000080100301d330b81070000400c0b06c5b040397000080100345807044237000041a00b01c110400e7000080100b01d35128107000080100303c110b8107000087400302c07044107000080100373c07044107
  | 7, 3, 11 => 0x87580302c07044107000080740302c070442970002a0200400c0b01dd570000800c0b01d330e0107000080100302c07088267000080100309043040237001d40200400c0b06c1070000800c0b03c110e01070002a020041640b01c117000080680302c070441070000800c0b04443014237000043540302c1b16c10700008011d302c070441070000802c070ec110e0107000080100374807044107000080100b01cd6128107
  | 7, 3, 12 => 0x802c070444a0142370000800c3002c070441070000876c0302c07044107000080100302c070881670002a0200400c0b3a81b7000087680302c07044057000080100302c070442f70000400c6802c1110c1070000800c0b01c11015d97000080100300807044007000087600302c070441070000800c0b01c110a42b70002a021b200c0b3a8117000080100b01c781281070002a0200302c071dc1170000400c1c01c1175c107
  | 7, 3, 13 => 0x80100378807044107000045f80302c0a044107000080100302c1b0402670002a0200400c0b090437000080100324c110b810700008010070904a040237000080100302c07045e170000800c0b01c11098337000047808c02c070441070000800c0b01c1177c10700008011de0f007044107000080108702c070441470000800c0b77407044107000080100301c112a4107000080100377007044107000080100302c0d044397
  | 7, 3, 14 => 0x640100302c0706c107000080100b0f007044267000080100301c24041e670002a0200402c070904a7000080109a02c070880e70000800c070442e000057000080100301c11794107000e20200302c07044057000080740301c110b81070000800c073242e040057000080100361c070441070000800c0b080110400570000302c2d13807044107000041a00b01c11128107000080100b01de41281070000800c0b01de3040e77
  | 7, 3, 15 => 0x80100301c3a0441070002a0100302c070445b70000400c0b01cd316c1070000400c0b1c41116c1070000400c0b01c5116c107000080100302c07045e870000800c0b24c110e01070000801003088430b8107000080100302c07090147000080101702c0708810700008010b800c0b06c1070000400c0b02811040837000250200301c110b8107000e20a80800c0b0444370006400c0b01c11040057000080100302c07045e77
  | 7, 4, 0 => 0x8010030f00738c107000e506003120070441070000400c0b01c117a4107000080105902c070901070000400c4801c1116c107000860200400c07090107000e20a80802c070444a70000800c0b138070881070000800c7902c070881070000400c0b01c581481070000800c0b01de30e0107000860200302c070440570000400c0b0b407044107000080102c01c11040237000040640b01c110400070002a3941800c0b01c117
  | 7, 4, 1 => 0x800c0b01c770901070002a0200402c2c01c117000041240302c070441070000801003008070441070000801003180630441070000800c0b01c110a4057000080100302d50044107000080100b11c117b4107000080100302c0706c29700008011ec02c07044107000080100b01deb1281070000800c3c01c24040057000080100309c0704410700008010070882e1281070000400c0b07c11040007000080100301c117a8107
  | 7, 4, 2 => 0x80100b01c117c4107000080100302c200442970000400c0b19c070441070000841003048070441070000801003120071bc1070000800c0b01c150400570000302c07044f416c107000087c00302c070441070000802c1110c4a040057000080100302c1b7bc1070000400c0b01c117b81070000800c0b088430e0107000080100b06c431281070000800c0b01c8a000057000081400302c0706c1070000800c0b01c1b0140e7
  | 7, 4, 3 => 0x800c0b01c1b040e770000302c07045f516c0570000802c070884a0e0107000080100302c1110c2670002a0200302c07088057000083b40301c111101070000400c0b01d2116c107000080100301c117d01070000421c0b01c1116c107001f30100302c070441070000800c0b47407044057000080100b0ec110403970000800c0b13807044237000080100b01c521281070001300c0b04807044107000080100301df20b8107
  | 7, 4, 4 => 0x80100302cc910c10700008010d502c3b044107000080100318007044107000b20100302c07044107000086cc3702c070441070000800c0b01c1104033700008010031fc070881070000800c070442e040057000087e00301c117dc107000080100302c1110c167000087d80302c07044107000000200400c0b0041060000412c0302c070442670000802c071dc3b044107000080100b01cdc1281070002a0200400c0b01cd67
  | 7, 4, 5 => 0xf30200302c070441070000800c0b01c110148f70002a0200400c070902370000801003120071e0107000080100302c077f0107000640100301c110b8107000080100b01c11128167000e50600302c070901070000800c0b01c6b0400570002a0200400c0b01c7870000801003080110b8107000080100b01c11128267000087ec0302c07044057000080107e02c07044107000047e80302c07044107000080100302df9044107
  | 7, 4, 6 => 0x800cc013807044237000080100301c245fc107000e200c0b01c1116c107000080100b0b0070901070000800c0b01c8a040057000080101702c1110c107000080101902c070441070002a010031a00b01c117000042300b01c110408b7000ce0100307007088107000000200400c0703010600008011a900c0b06c107000080109a02c1110c0e7000080100302c93044147000080100b32c3b044397000080100b01cc9128107
  | 7, 4, 7 => 0x6400c0b01c110e01070000800c7902c1110c107000080100b31c111281070000400c0b03c1116c107000083683702c07088107000080100302c075c410700008010d509c47044107000080100301ccc0b81070000800c073242e0e01070000402c070ec1116c107000080dc0b01c117fc107000080100302c630443570000400c0b01c117d5fe70010d00c0b01c1116c0570000800c0b01c117f41070000800c0b080110e0107
  | 7, 4, 8 => 0x400c0b01c1180c107000080100b18c11128107000080745902c0704410700008010d500c0b06c267000080100302c07808107000080100301c150b8107000080107f01c110400e7000080101110c2e128107000080100302c07804107000080100302e00044107000081400301c110b81070000800c070442e0140e70000400c0b01d3316c1070000302c0704445040057000080100301c110b82970000800c0b1381110c107
  | 7, 4, 9 => 0x412c0302c070441070002a0200400c0b06c4370000800c0b01c110e02970000800c070442e040e770000800c0b01c210400570000800c3c01c240e0107000080100302c070443570002a0200400c070882e70000801003158110408f70000802c4e01c111281070000400c0b81407044107000080100302e04044107000081e40b01c111281070000836837180070441070000400c0b01c58044107000080100330007044237
  | 7, 4, 10 => 0x80120a02c07044107000080100b01c11128107000250200302c07044e7700008010031fc1110c1070002a0200400c0b01c527000080100302c0d088107000080100302c070460970000800c4601c1104005700008010d40f007044107000080100302e08044107000080100b01c115760770000800c0b01c240142370000800c0b01c150e01070000802c1110c4a0e01070002a0200302c1110c0570000800c0b01c11016067
  | 7, 4, 11 => 0x800c070442e0e01070000800c0b01c11050057000080100302c0706c1470000400c0b0b44d0441070002a0200400c0b01cdc7000ce01003070072881070000800c0b01c1120c0570002a0200b01c111280570000400c6802c070901070002a0200302c070883870002a0200402c0706c4a7000081400302ccb0441070020b0100302c070441070000400c0b24c1116c107000080100301c6b0b810700008010f015811128107
  | 7, 4, 12 => 0x800c0b01c6b0e01070000302c0702811000057000080100302c0762c1070002500c0b01c1116c107000084500400c07090107000080100301c8a0b8107000080100302c0734c267000080100302d9810c1070000400c0b01c112f01070020e0100302c070441070000400c0b01c510400070000302c070445b0000570000801003008072d81070001d00c0b01c1116c107000080107f01c111281070020d020048300b01c117
  | 7, 4, 13 => 0x48400302c070441070002a0200400c0b01cc970000400c07044450b8107000e20a80800c0b01c2470000800c0b01c7706c1070000801003180070d81070000400c6802c0f044107000080100b0f00d04410700008010031d8070441070000800c0b01c210140e7000081640b01c11040057000081400302c47044107000086cc0b01c110420f70000400c0b0884316c107000ce010030701110c107000080105902c0706c107
  | 7, 4, 14 => 0x800c0b01c8a0e01070000402c070884a16c107000080100385c07044107000ce0101c01c111281070000400e1607007044107000080100b01cd0128107000080121502c070441070000400c0b01e1416c107000080100384c070441070000800c0b3a81b040057000080100312007044167000083683702c1110c107000083683702c07044357000080105902c200441070000800c0b01e120441070000400e1102c07044107
  | 7, 4, 15 => 0x400c0b01c1187c10700008010d40f00738c107000080100b03447044107000080100301c3a878107000080100301c210b81070002a0200400c0b31c1170000800c0b01c11014e77000080100302c078741070000400c0b01c118701070000400c0b01c111981070021b0100302c070441070000800c0b09043040057000031a80b01c110400570021a0108c02c07044107000080100b86411128107000080103c01c11860107
  | 7, 5, 0 => 0x83b403048070881070000400c0b57c118901070000800c0b01c1188c1070000800c0b32c110143970000800c0b01c7d040057000080100b01ce3128107000080100302c07054147000130100302c070441070002a0200400c1110c2e7000048880302c070441070002a0200405c0b01c117000080100302c07884107000043544b02c470441070000400e2002c07044107000080100302c075f41070000302c07044450e0107
  | 7, 5, 1 => 0xc60108c02c07088107000080100302c1b0383970002a0200302c4e01c117000080100b01c8e0400e70000804c0304807044107000080105902c070442970000800c0b68811040f870002a020031e40b01c117000080101712007044107000080100b89407044107001380200400c071c010700008010033a83a0441070017000c0b01c110407570000400c0b01c8a1141070002a0200400c0b18c1170000802c070904a040057
  | 7, 5, 2 => 0x2a0200302c1110c3870000400c0b0801116c107000080100301c110b81470000001003008070440060000800c0b01c210e0107000080100b01c3b148107000080100302d83044107000080100302c07090267002290100301c118a01070002a0200401c110b84a7000032300b01c110000570000302c070445b040057000080680300807044107000e50600302c0706c107000080100301e270b8107000080100301e26044237
  | 7, 5, 3 => 0x80100302c070463070002a0200400cf01581170002a0200400c0b01c11700008010038bc070441070000802c2c01c110400570022e0100302c070441070000800c4601c110e0107000080100b0b00706c107000080122d02c07044107000080100302c078b0107000080100302c070462b7000080680302c070881070022a0200400c0b01c117000080100302c070901670000400c073242e16c107000080100b0281b128107
  | 7, 5, 4 => 0x80100b13c11128107000080100312007044107002350100302c0704410700008010038d0070441070002a0200b01c11128387000080100302c0a044267000088cc0302c07044107000080105901c110b8107000f10100b02811128107000080103718007044107000080123202c070441070000400c0b01c85044107000080100302c0d14c107000080100b03411128107000080100302c070d8357000080123101c113c8107
  | 7, 5, 5 => 0x80100302c07046397000080109a02c070900e700008011b701c11128107000080100302c07046387000080100302c56044267000000200400c0b06c2660002a0200400c7f01c117000080600302c0704416700008010033a81b0b8107000088dc0302c070440570000800c0b01c110e0147000080100302c078d81070000800c0b3f01b0e0107000086c8033a8110b81070000800c071dc110b810700008010033004d044237
  | 7, 5, 6 => 0x402c1110c4a16c107000081640b01c110e01070005000c0b01c1116c1070000302c070445b0140e7000250210d00c0b01c117000080100b01c8e1281070000400c0b01c1116c2970000801003090430b8107000080101702c07090107000080100302c078f0107000080100302e3b0441070000400c3c01c2416c107000088e80302c070441070000800c0b01cd6040057000080100b01c36128107000080100b01cfa128107
  | 7, 5, 7 => 0x3e0100302c07044007000080100332c110b8397001380200402c071ec1070000800c0b01c117d40570000801003118073b0107000080681902c070441070000800c0b138070901070000800c0b01c780400570000400c0b8fc0a044107000080100302c070463e70000800c7902c07090107001380200400c0b290107000080108702c07044107000080100302c070463d70000400c0b01c1516c1070000800c0b01c116d4057
  | 7, 5, 8 => 0x800c0b01c112b00570000400c0b0b407088107000080109a02c0f0440e7000080100301c3a0881070002a0100302c070885b70002a3380400c1c01c117000080100b01c119081070002a0200400c0b01cd07000080100302c1190410700008010070902e12810700008011b602c070440e70000800c0b3a81b0e01070002a0200400c0b594117000080100309c07900107000080100b134111281070000800c0b01c1b014237
  | 7, 5, 9 => 0x80100b01c11914107000080100309c070881070002a020da0dc0b01c117000031a00b01c11040057000080100301c1191023700008010030f0072881070000400c6802c0706c107000e50600301c110b81070000400c070442e16c107000080124302c07044107000083b4030481110c107000080680302c1f0441070000800c0b090430e01070000400c1c01c110002370000800c07090100142370000302c070445b040e77
  | 7, 5, 10 => 0x80100327807090107000080100302c0792c1070002a0200302c07090057000080100302c119281070000400c0b01c6b16c1070000800c0b32c110e03970000800c7902c0f044107000049248c02c070441070002a0200400c0b01ce37000080100300807088107000089200400c0b01c117000080124702c070441070000800c0b01c11704107000080100b01e46044107000c60108c02c1110c1070000800c0b27807044057
  | 7, 5, 11 => 0xce0100301c112c0107000000200402c3b044396000080100b0465012810700008010031fc070901070000400c0b160ea044107000080100302c0793c107000080680302c1110c107000080124e0f0070441070002a020043540b11c117000080100302c07934107000080102c01c110b8107000080100302c072341070000400c0b0b407044237000080100302c070464c7000083b41201c111281070000802c070904a0e0107
  | 7, 5, 12 => 0x80680b01c111281070000800c070882e0400570002a0200400c0b0281b70000400c0b01c8a16c107000080100b0b0071ac107000e20a80800c0b01c1b70000400c0b02811954107000080125402c07044107001d40200400c0b94c117000080100b01c3b0441070000400e5201c11944107000084340302c07044057000080100302dc8044107001700600302c07044107000e20200302c070441070000302c070443816c107
  | 7, 5, 13 => 0xce0100307007090107000042300b01c1196810700008012590f007044107000080100302c0796010700008011b302c070440e70002a3c40400c0b0281170001301003048070441070000800c0b06c430400570002a0200400c0b0341170000802c2c01c110e0107000250200302c07044007000080100395c070441070000800c0b01c119581070208c02c3c01c11040058000080100318007088107000080100301cd60b8107
  | 7, 5, 14 => 0x81e83702c07044107000080126102c07044107000e500c0b01c1117c1070000302c070445b4081070000800c0b01c11980107000080101900807044107000080100301c780b81070000800c0b01c520400570000800c0b01c1197c057000080100301c32044107000080100302c079781070002a0200400c0b13c117000080125d02c07044107000080125c02c070441070025b0108c02c0704410700008010031fc0f044107
  | 7, 5, 15 => 0xe20200302d650441070000801003134110402370000800c0b01cdc040057000080100372c5604410700008010031204f0441070000800c0b01cd60e01070000400c071603a0441070000400cc00b407044237000080100385807044237000083683702c070901070002a0200400c0b01c367000080126301c110b81070002a0200400c0b01cfa70000802c0706c4a0400570000800c070442e014237000080126202c07044107
  | 7, 6, 0 => 0x80100302c1b7b410700008012660f0070441070000800c0b01c11014267000080100b01c11994107000ed04c0304807044107000080100302c0706c267000080100b990111281070000400c6801c110b81070000400c0b0b41110c1070000800c0b01c111f010700008010030e81110c1070002a0100302c1110c5b70002a0200400c0b01c8e7000080101902c0708810700008010030081f0441070000400c0b01c2116c107
  | 7, 6, 1 => 0x80100302c0778c1070000400c0b01e6a16c107000080100309c1110c107000080100302c070466970000800c0b01c115101070000800c0b01c110580570002a0200400c070902e7000080100302c074f4107000080100302c0706c1670002a0200400c0b1341170000800c0b01c3f040057000080100302c0f0440e70000800e6802c070441070000800c0b01c780e01070000400c4601c1116c1070000800c0b01c1199c107
  | 7, 6, 2 => 0x80127002c07044107000080740302c070441070000800c07090380402370000801003300070882370026f0100b01c119b8107000080126d02c070441070000800c0b01cc904005700008010030081110c1070000402c2d01c111281070000412c0309c070441070017000c0b01c110000570000400c0b01c5404410700008010070e8111281070000800c0b01c119b01070002a0100b01c111285b70026b0100302c07044107
  | 7, 6, 3 => 0x810200400c0b01c117000080100302c0d090107000080102701c11128107000080100302c07088357001bd0600302c07044107000082000302c07044107000250200302c07044107000031a00b01c110e010700008010033dc070901070000800c0b01c110146e70000400c0b01c1116c14700008012720f00704410700008010039c4070441070000800c0b01c110000570000800c0b01c110402b70000400c0b01c58088107
  | 7, 6, 4 => 0x2730200400c0b01c117000080100304470290107000080100b37043128107000080108704807044107000080100302c07528107000041640b01c1116c1070000800c0b31c11040057000082680b01c110140e70002a020ed00c1201c1170002a0200302c07090387000080109a02c0706c0e70000412c0302c07088107000080100201c111281070000800c0b32c770443970000800d1601c110409b7000e20a80800c070442e7
  | 7, 6, 5 => 0x1b200c0b3a81116c1070002a318042300b01c1170000801003180070443570000302c071dc1116c10700008010030447010c10700008010070447b1c01070000800e0c02c0704405700008010c500c071c01070000800c3702cea06c1070000800c1110c2e0400570000805c0b01c1104005700008010d40f007088107000040601702c07044107000080100306c430b8107000080101702c0706c107000080100302c1b042747
  | 7, 6, 6 => 0x400c0b0904316c1070000800c0b1380706c10700008010039e007044107000080100301c520b81070000800c7902c0706c107000080100b0343b044107000080101902c1f044107000086000302c07044107000081400302c07044267000080100302e770441070000400c0b3a81b16c1070000800c0b18c110400570000400c0b65807044007000080127602c0704410700008010031801110c1070000400c0b01c119d4107
  | 7, 6, 7 => 0x80100302c119f0107000080106001c11128107000ce0740307007044107000080100301cdc0b8107000049ec0b01c119e81070000801007044701281070002a0200400c0b01ce17000080100301c240142370000801c110b84a0400570000800c070882e0e01070002a0201a00c0b01c117000080100706c2e128107000080100302c073b0ac70011e0200400c07090107000089e40400c0b01c117000080680302c07144107
  | 7, 6, 8 => 0x80100302c07a00107000250200302c070440e700008010d500c2706c1070000400c0b32c1116c3970000400c0b01c119fc107000080104b00c0b06c107000080100302c079f8107000083b4870480704410700008010039f4070441070000412c0b0f0070441070000800c0b06c430e0107000640100302c63044107000080100301c116d5e67000080100302dfc10c107001d40a8080100302c1b70000800c0b01c11574057
  | 7, 6, 9 => 0x80100301c110b81670002a0200302c0706c0570000801003a1c07044107002867680400c0b01c117000080100302c07a141070000400c0b4bc1116c1070001800c0b01c11a101070000800cf0158110400570000800c0b01c520e01070000800c0b01c110400570000801003a0c070441070000801003a08070441070000801003a0407044107000080101902c1110c1070000402c070904a16c107000080100301c110b8267
  | 7, 6, 10 => 0x83b403048070901070000400c2d01c11040237000080100302c070241070000800c7f01c1104005700008010031fc0706c107000080100b01c11a28107000080100b01c112fc107000080100301cc90b8107000080100302c070468970000800c0b01cdc0e01070000800c0b048070441470000800c0b01c11a20e77000080100302c070448970000802c0706c4a0e0107
  | 8, 0, 0 => 0xc60100302c070445b0420000200400c0b01c11040ac8000080128d00c0b01c110420000200400c0b01c11578108000083140302c07044100160003c4080100302c07088108000080100302d5f01c110420000200302c07a30110e01080000800c0b01c110400508e0000200400c0b01c1b0402380000801003a2c0b01c110420000200400c0b01c117d41080000400c0b01c470445b042000020040600302c07088108000080100b01c110b84a042000000640100302c07044107
  | 8, 0, 1 => 0x80100372c0b01c11042000020033000b13807044108000080100302c070466e0420000200400c6802c07044108000080100302c7f01c11042000000080100b044431281070002a0200400c0b01c24042000000081400302c07044107000000200302c0704405039c00000080100302c07044297000080100302c9e01c1104200000008010030f00709010700008010032300b01c110420000200400e8f01c110b810800008010033c00b158110420000200400c0ba3807044108
  | 8, 0, 2 => 0x80100302c074dc110420000200400c0b01cc9044108000080129000c0b01c11042000000080100301c110b81070000400c0b01c1116c100e6000020ed0100302c07044148000e20a80800c0b01c110420000000800c0b01c11040e770000800c0b01c110e1580420004e00400c0b01c1116c108000086c80400c0b3a8110420000200400c0b01c770441080000800e8f02c07044380420000210d0100302c07044108000000a8080100302c07089c000100302c070444a16c108
  | 8, 0, 3 => 0x80101800c0b044430420000200400c3702c07044108000080109a00c0b01c220420000000800c0b01c110e0107000080100301c110b81008e000022940100302c0704410800008010d400c0b01c110420000200402e9301c111281080000801003a480b01c11042000750080100302c07044108000c6010032300b01c110420000200400c0b01c1197c108000043540302c070445b042000a44080100302c0704410800008010033000b01c110420003380400c0b07007044108
  | 8, 0, 4 => 0x80100302e9601c110420000a8080100302c070442e8000080100302c070441009a0003c4080100302c1110c108000080100302c07045d70420000100302c1c01c1116c108000e50200302c07044100160000a83e0200400c0b01c118000e50101800c0b01c110420000200400c0b01c11a54108000000200400c0b01c8a041c00394080100302c0706c1080003e0200400c0b01c510420000a8080100302c073a8118000080100301cec04470042000020043140301c110b8108
  | 8, 0, 5 => 0x86c80400c0b01c22042000020042e00302c07044108000080100302c07044101ba0003b40400c0b01c1116c108000080100302c0704410002000020034600b01c110e0108000080100302c07046970420000200400cf702c07044108000080100302c07046880420003c4080100b01c11128108000080100302ccb01c52042000020c500c0b01c110e01080000800c0b01c110e01008e0000200400c0b01c11040168000000100302c0704445041c00020040600b01c11128108
  | 8, 0, 6 => 0x8010038300b01c110420000200400c0b01c118a0108000000200400c4601c11041c00020033c00b01c11040058002290200400c070442e0420000200400cf002c0706c108000080109a02c070441003a0000200400c0b01c11860108000000a8080100302c1110dc000200400e9a02c07044108000ce0200400c3c01c110420000200400c0b01c22040058000000200400c0b01c21041c00022990100302c1110c108000080123100c0b01c110420000200400c0ba6007044108
  | 8, 0, 7 => 0x80100302cec04443042000000080100302c07044147000080100b01cec0447b042000020043140302c073b0108000080100302c070440508e0000f8080100302c07090108000080100302cec044a404200069c080100302c07044108000080100302c07045ef042000478080100302c07044108000000a8080100b01c11129c000200402c0704443128108000080100302e3f01c11042000020043500302c0738c108000080100302c07a6c11042000022990100b01c11128108
  | 8, 0, 8 => 0x200302c071dc11041c000a8080100302e9301c11800008010030f00715811042000021820100302c07044108000080100b01cec0444a0420000200400c0b01e260441080002a021da0100302c07046000000080105902c0704410700008010c500c4601c11042000020042680302c1110c108000e50200400c070442e042000020da0100302c63044108000080100302c070455d0420000200400c0b01c240b8108000080100302e9c01c110420000200400c0b04807044108
  | 8, 0, 9 => 0x83680400c0b01c11042000000080100302c2410c107000080100302e9f01c110420005c0080100302c07044108000e50200302c07044380420000229e0100302c070441080000864c0302c0704438042000020ed00c0b048070441080000400e8f02c070445b042000020042680b01c11128108000080100302da201c110420000200400e9d02c07044108000000200400c0b3a81b041c000a80800c0b01c110400580002a0200400c0b01c1b042000000086c80302cea044107
  | 8, 0, 10 => 0x80100302c3c01c110420000200400c0b04443040058000000200402c070904a041c000200400cf001c110b8108000080108c0dc0b01c11042000a18080100302c07044108000000200400c0b32c110e5c000200400cc002c4d044108000086c80400c0b044430420000a8080101800c0b01c11800008011a900c0b01c11042000022a10100302c07044108000080100302c070441083e0003882a0200400c0b01c118000080100302c0704655042000022a00100302c07044108
  | 8, 0, 11 => 0x800cf002c0704438042000a902a0200400c0b01c1180002a020046f80302c070460000200402c070444a040058000080100302c0708838042000020043540302c0704426800008012a300c0b01c110420000200400c0b01c110400e8000086c80402c070444a0420000200400c1902c07044108000003941800c0b01c11041c00a88080100302c07044108000000100302c070445b041c000200400c0b32c07044108000ce0200400c0b01c220420000a8f10200400c0b01c118
  | 8, 0, 12 => 0x80124e00c0b01c110420000000800c0b01c220400570002a0200400c070442e0420000200400c0b01c1168c108000043140302c070445b0420000200400c0b01c11910108000c60200400c0b01c110420000100302c070445b0402380002a0200400c0b01c1110e0000100302c1c01c110400080002a0200400c0b474070460000200400ea502c070441080002a022990100302c070460000200400c0b01c2216c108000000200402c2c01c11041c00338080100307007044108
  | 8, 0, 13 => 0x80100302c2701c110420000200400c0b01c11128108000ce0200400c0b01ca204200002004350030f007044108000f10200400c0b01c240420000200400c0b01c113c81080002a0200400c0b01cec0460000200400c0b01c11110108000086f40400c0b01c1104200002004a9c0302c07044108000080100302c0704410a9a0000200400c0b01c3a044108000080101800c0b01c24042000000080100302c07358107000080100302c070447b0420000100302c070445b538108
  | 8, 0, 14 => 0xce0200400c0b044430420000200400c7902c07044108000080100302c07045990420000200302c073b0113d01080000801003418070442e042000aa4080100302c07044108000080100302c1110d9c042000000080100301c24040237000080100302ea801c11042000020049640302c0704410800008011e000c0b01c110420000a8080109a00c0b01c118000000200302c070440508dc000200400c0b00807044108000080100302c070441081e0000a80800c0b01c110e0108
  | 8, 0, 15 => 0x800c0b01c110b8100160000200400c0b01c11042ab8000080100302c0706c2e0420000002a0200400c0b01c24700008010d500c0b01c11042000020044000302c07044108000080100302c07044102e60000200302c07044100147580003e0200302c07044100160000200400c8c02c070881080003e0200400c0b01c1b0420000200302c073a811040058002aa0200400c0b01c110420000000400c6802c07044107000080100302c4e01c110420003c4080100302c0a044108
  | 8, 1, 0 => 0x84340400c0b01c220420000200400c0b0444316c108000080100302c1c01c110420000200400c0b01c11a101080002a021b20100302c070460000200400c070442e41410800008ab40400c0b01c11042000020049980302c070441080000801003ab00b01c11042000010033000b0b407044108000080100302c6001c11042000338080100b01c1112810800008010038580b01c110420000200400c0b01c111c0108000083680400c0b01c360420000200400c0b044430e0108
  | 8, 1, 1 => 0x80109a00c0b01c240420000200400eae02c0704410800008010033000b01c220420000000800c0b04443040057000080100b01c111285b042000000080100302c1b10c107000080108c02c3c01c11042000020049c80302c07044108000080100302c070440e0e6000000080100301c220b8107000e50100302c070445b042000000e20a80800c0b01c117000080100b01c1112838042000834080100302c070441080002a0200400c0b01c110160000200400c0b034110400e8
  | 8, 1, 2 => 0x2b20200400c0b01c110420000200400c3702c07088108000000200b01c1112810015c000200402c0715811128108000000200302c0708838041c00000080100b01c1b12810700008010d400c0b01c22042000ac4080100302c07044108000086c80400c0b01d210420000200400c0b01c11ac0108000083b40400c0b01c110420000200400eaf02c07044108000080108c02c070441003a0000200402c070281112810800008010030483c01c110420000200302c070443845c108
  | 8, 1, 3 => 0x8010032300b04443042000021b20100302c07090108000000200400c0b01c11059c000200400c0b01e8c04410800008368040dc0b01c110420000f8080100301c110b8108000080100b700070444a042000010033c00b01c1116c108000000200400c0b01c11099c000200400c073a8110b8108000080109a00c0b03c11042000318080108c02c070441080000800c0b3f007044380420000200400db602c0704410800008010033000b01c1108e000000080100302c07370107
  | 8, 1, 4 => 0x200400c0b31c11041c00000080109a02c070440e7000084340400c0b04443042000020042300b01c111281080003e0200302c07044380420000200302c073a8110e0108000080103702c3c01c110420000200400c0b01c2204000800008010d402c3c01c1104200002004acc0302c07044108000080100302c070441022e000000080100302c073241070000800c0ba4c07044100160000200400c0b01c24040058000e50200400c0b01c780420000200400d2402c07044108
  | 8, 1, 5 => 0xf10200400c0b01c1b042000000080100302c630441070002a0100302c070445b0420000200400c0b01c115ec108000080100302c07045580420000200402c070444a9b810800008ad00400c0b01c110420000200400c0b01c11000238000000200400c1110c2e041c00000080101702c07044107000080100302ccb3a8110420000a8ce0200400c0b01c118000080600302c07044100160000200302c070442e0e0108000080100321c0b01c11042000020040600302c0706c108
  | 8, 1, 6 => 0x80100301c560441008e000adc080100302c07044108000310200400c0b01c1104200000008010070442e128107000080100302c1201c220420000200400eb602c07044108000000200302c4e01c11041c00020046cc0302c07044108002b50200400c0b01c110420000000800c7902c0704410700008010033000b044430420000a8080100302c07044388000084340402c070444a042000264080100302c07044108000080100302c070453c0420003c40800c0b01c11040058
  | 8, 1, 7 => 0x83100400c0b01c110420000002a0200302c07044057000080100332c070e8110420000200302c07044430400580002a0200400c0b01c560460000002a0200400c0b01c1b7000084100400c0b01c1104200000008010033c05604410700008a640302c07044100160000a8080100302c0702811800008010c002c070444a0420000200400c3702c1110c108000000200302c1110c38041c00020043500302c1110c108000080100302c2d01c110420000a8080100302c070445b8
  | 8, 1, 8 => 0x80100301c110b81079a000022b90100302c07044108000080100302c07044c3042000338080100302c07090108000087e00400c070442e0420000200400c0bae007044108000083680400c0b01c2204200000008010031fc07044107000080100302c07045ff0420000200400e9301c110b81080000400c0b01c1116c107fa000020040dc0b01c1112810800008010030701201c110420000200400c0b01c3b044108000000200b01c1112838041c00020043500b01c11128108
  | 8, 1, 9 => 0x801003af00b01c110420000200302e9301c110e0108000080100302ccb01c2204200002004aec0302c07044108000083b40400c1201c110420000200400c0b0f007088108000080100302c0709038042000020da010031800704410800008010034600b01c11042000020040600301c110b8108000250200302c0704410016000022ba0100302c070441080000800c0b01cec044100160000200302c0704438648108000080100302c070441008e0000200400c0b04443040008
  | 8, 1, 10 => 0x80100302c4801c110420000200400c0b01c220400e8000080100302c070905b0420000200400ebd02c070441080002a0200400c8c02c070460000000400c0b01c2216c107000f10200400c070442e042000868080100302c07044108000003380400c1c01c11041c000200402c070444a040008000082680302c0704410016000020042680302c0706c10800008010f702c070444a0420000200400c0b01c117b4108000e50200400c0b01c1105a0000200400c0b01c11538108
  | 8, 1, 11 => 0x20043540b11c11041c00022990100301c110b81080000801003300070441008e000318080100302c07088108000e50200405c0b01c110420000a8084340400c0b01c118000080100301c110b9f70420003c40800c0b01c110e0108000080100302c07548110420000000800c0b01c24040057000080100302c1204443042000020040680302c07044108000080600302c07044380420000200400c0b044437bc10800000020da0dc0b01c11041c0002004af80302c07044108
  | 8, 1, 12 => 0x80100b01c115744a042000b04080100302c070441080000400c0b01cea0445b0420000200402c3c01c110400e8000080100302c0706c100160000200400c0b01c11040358000080100b048070444a042000020030dc0b01cea044108000086c80302c07044100160000002a0200400c070442e700008012c000c0b01c11042000021b20100302c0706c108002290200400c0b01c110420000200400c07044430b8108000080100302c07044109d20000200400ebf02c07044108
  | 8, 1, 13 => 0x1d40a8080100302c07046000000f10100302c0a044107000080100302ec301c110420000200400c0b01c22128108000083680400c0b04443042000020da0100302c07044358000000200400c0b03411041c000229900c0b01c110e0108002c20200400c0b01c110420000100302c070442e16c108000080100302c07160110420000a8080100302c0794c118000080100302c070445f0420000a808010033000b01c118000000200400c0b0281b041c000f80400c0b01c1116c108
  | 8, 1, 14 => 0xce0201d00c0b01c11042000020043540309c07044108000080100b01c470441003a000000080100302c4f04410700008010032300b01c240420000200412c0302c07044108000e50200400c0b01c110420000a808010030dc0b01c118000080100302c07046c60420000200400ec502c07044108000080119300c0b01c110420000002a0200302c070443870000801003b100b01c110420000a808010d400c0b01c1180000800c0b01c1110c380420000200400c073b0110b8108
  | 8, 1, 15 => 0x84340400c0b01c240420000200302c07044383ec1080000800c0b01cec044380420000000400c0b0444316c10700008b200400c0b01c11042000020043540302c070881080200400c8c02c0704410016400020034580b01c11040058000049ec0302c070445b0420000200400c0b32c1110c108000080100302c3c044430420000200400ec702c07044108000083680402c070444a0420000200400c0b5a407044108000080109a00c070442e0420000100302ccb01c58044108
  | 8, 2, 0 => 0x8010033c00b01c110420000100302c073b01111410800008010033000b01c240420000200402c070444a0400e8000080100302c07044f6042000020042480302c07044108000080100302c1c01c220420000000402c070444a16c107000082680302c0704438042000000080100301c240b81070002a0200400c0b01c11002000000080100302c4d044107000080100b32c070444a0420000200402c3c01c111281080000801003b240b01c110420000200400c0b044430400e8
  | 8, 2, 1 => 0xce0200400c0b01c1b042000022cd0100302c0704410800000020ed00c1201c11041c000000800c0b01c240e010700008010d400c0b01c240420000200302c07044100149b80002a0200400e0c02c07046000b30080100302c0704410800008010d502c3c01c110420000200402c0711c11128108002cb0200400c0b01c110420000200400c070442e040058000080124900c0b01c11042000022ca0100302c07044108000c60200400c0b04443042000021b20100301c110b8108
  | 8, 2, 2 => 0x80100302c1110c4a0420000200302c0704438040058000080100302c0706c38042000020130100302c0704410800008012ce00c0b01c11042000021b200c0b01c110e0108000ce0200400c0b080110420000a8080100302c1201c11800000318042300b01c11041c000100302e9301c1116c108000083b40400c0b01c22042000020044b80302c07044108000c60200402c070444a0420004782a0200400c0b01c118000ce0200302c07044100160000200400c3702c07090108
  | 8, 2, 3 => 0x80100302c070441063e0000200402c070444a0420780000800c0b01c0a044100160004e0080100b01c11128108000086340400c0b01c110420000200400c0b01c240400080025b0200400c0b01c110420000a8080100302c07044108000080100302c070465a0420000200302c070445b040058000040600302c070445b0420000200400c0b01c1b16c108000080100302c07046d0042000000080680302c07044107001380200400c0b044430420000200400ecf02c07044108
  | 8, 2, 4 => 0x8010d502c070444a0420000200302c07b4c110400580026f0200400c0b01c110420000200400c0b01ed2044108000e50200400c0b13c110420000200400c3c01c11040238000043544b00c0b01c11042000338080100302c070442980002a020da0100302c070460000200302c0715811040058000000200302c0706c10015c000200400c0b0340704410800008010d500c0b044430420000200402c070444a04039800008b440400c0b01c110420003c40400c0b01c1116c108
  | 8, 2, 5 => 0xce0200400c070442e042000000080100301c3a044107000000a80400c0b01c1116dc0002004b540302c070441080000400c0b01c1110c5b0420000200400c0b04807090108000080100302c07044107fa0000f80400c0b01c11040008002990100302c070445b0420000200400c0b418070441080002a0200400c0b32c070460000a8080100302c3c01c1180000800c0b01c11040053e2000a182a0200400c0b01c118002d40200400c0b01c110420000200400c0b0701110c108
  | 8, 2, 6 => 0x80100302db401c110420000a8080100302c0711c1180000400c0b01c1116e510420000f8080100302c07044008000080100301c110b838042000020032300b01c11040058000083b40400c0b044430420000101800c8c02c07044108000000200400c2701c11041c000200400c8c02c0706c1080000800c0b01c110e01039e0000a8080100302c070440e8000080100b070070444a0420003f4080100302c07044108000000100302c2d01c11041c000200400ed602c07044108
  | 8, 2, 7 => 0x83680400c0b01c24042000020ed0100b01c11128108000080107a00c0b01c110420000200400c070442e16c1080000801003b5c0b01c110420000a8c60200400c0b01c11800008010033c00b01cfa0420003380800c0b01c110e0108000000200400c0b37043041c000100302c073b01116c108000080100302daa01c110420000200400c0b01cc90b8108000080600302c1201c110420000200400c0b01c11040418000080100302c0704517042000000080100300807044107
  | 8, 2, 8 => 0x800c0b01c110e05b0420000200400c0b32c07090108000080100302c07498110420000200400c0b0f007090108000080100302c07046d9042000000080100318007044107000000200400c0704470041c000000800c070442e040057000080100301c560442e042000000080100301c1b0b8107000080100302cfc01c11042000022d80100302c07044108000084340302c07044100160000210d0100302c0706c108000042680302c070445b0420000200400c07028110b8108
  | 8, 2, 9 => 0x200302c0706c38041c00020043500302c0706c108001590200302c07044380420000200400c0b01c240400e80002a0200400c0b01c110e60000200302c07028110e0108000000100302c070905b041c000200400c07045b50b81080000400e5202c070445b0420000a9380200400c0b01c118001380200400c0b1c411042000020033000b01c11040058000080100302c070881008e0000a8080100302c070444a800008010033000b01c1b0420000200400c0b01eda044108
  | 8, 2, 10 => 0x2a020043540302c07046000020043540302c0734c1080000801003a3c0b044430420000200400c0b01c114c81080000400c0b01c1116c10016000000080101902c0704410700008010031640b01c11042000022db0100302c07044108000080100b32c070ec110420006c80400c0b01c1116c1080000800c3702c07044100160000200400c0b01c110407580003e0200400c0b01c110420000200400c3702c0706c108000083500302c07044100160000200302c07158110e0108
  | 8, 2, 11 => 0x800c0b01c11040000160008342a0200400c0b01c118000000100302c0716011041c000200400c0b01c1b04000800008011c500c0b01c110420000000801003300070442370002a0200400c0b0700704600002004a3c0b01c11128108000ed04c0400c0b01c11042000000080100302c1f044107000080100302c07046dc0420000200400d6802c070441080000801003230070442e042000318080100302c070901080000801003070070441008e0000200400c0b01c110b8108
  | 8, 2, 12 => 0x80100301cc90442e0420000200400c0b01c113d0108000000104b00c0b01c11041c000200400c0b01c241281080014f0100302c070445b042000000080100302c1110c107000000200402c070447b041c00338080105902c070441080000800c8c02c07044380420000200400dcd02c07044108000000200400c0b01c110d5c000109a00c6802c07044108000083640400c0b01c110420000210d0100301c110b8108000000200400c0b044a4041c00020049ec0302c07044108
  | 8, 2, 13 => 0x8010d400c070442e042000020043140302c1110c108000080100302c1201c1b0420000200400cc002c071ac10800008010d500c0b01c240420000200400c0b04443040238000e50200400c0b01c22042000020c40100b01c11128108000084340302c07044380420000200400c0b01c112c010800008b780400c0b01c11042000000080100b01c111281070000801003300070442e0420000a8083b40400c0b01c11800000020043503c01c11041c0002004b740302c07044108
  | 8, 2, 14 => 0xce0100302c070445b0420000200400c0b0700709010800008010c502c070444a042000022df0100302c07044108000000200400c0b06c100e5c000200402c070444a0402380000800cc002c0704438042000021da0100302c07044108000080100b01c11128c30420000200400c0b01c11041d98000080100302c07045070420000200400c0b01c1164810800008010030dc070442e0420000200400c0b0b0070441080000800c0b04807044100160000000800c070442e0e0107
  | 8, 2, 15 => 0x84340400c0b01c110160000200400c070442e040008000083680400c0b01c1b0420005c00800c0b01c11040058000e20200400c0b01c110420000100302c070443816c10800008010d500c0b1581104200000008010d500c0b06c107000080100302c070441079a0000200302da201c110400580000800c3702c0704438042000020d400c0b01c110e0108000087e00400c0b01c11042000020043540302c0a044108000080100302c4601c11042000020ed0108702c07044108
  | 8, 3, 0 => 0x400c0b01c0a0445b042000218080100302c070441080002a0200400e8f02c07046000000130100302c07044107000f10200400c0b01c110420000200400c0b04443042748002e10200400c0b01c11042000020ed0100302c07090108000080123100c070442e0420000100302c070445b9e81080000800c0b01c110400583e000022e00100302c0704410800008010033c00b01c22042000020040600302c07044108000083680302c0704410016000022990100302cc7044108
  | 8, 3, 1 => 0x80100302c07228100020000200400c0b01c1b0400e8000080100302d9601c110420000200400c0b01c110402980000000c0b01c1116c10015c000100302c071581116c108000000100302c0706c5b041c000200302c0704438040008000080100301c110ba28042000020640100302c070441080000800c0b01c11a20380420000200302ccb01c11040058000da1900400c0b01c110420000200302c3c01c11040058000080100302ccb01c1b0420000200400c0b0f00706c108
  | 8, 3, 2 => 0x80100302c070456c042000318080100302c0706c1080000400c0b01c117d45b0420000a8080100302c07088108000000a8080100302c07045c00000080100302c71044107000080100302d1d01c110420000200302c0711c11040058000e50200400c0b044430420000200400c0b01c117dc108000080100302c07228110420000200400c1201c110b8108002a40200400c0b01c1104200002004b880302c0704410800008011be00c0b01c110420000200302c07044100140e8
  | 8, 3, 3 => 0x83680400c070442e0420000a8080100302c07044238000250200400c0b01c110420000000800c0b01c113d01070000400c8c02c070445b0420000200400c0b01c11000058000080101d00c0b01c11042000021fb0100302c070441080000800c0b04807044380420000200400c0b01c1194410800008268031e40b01c11042000000080100312007044107000e50200402c070444a0420003c4080100302c073401080000400c0b57c070445b0420003180800c0b01c11040058
  | 8, 3, 4 => 0xf80400c0b01c11001c004e00800c0b01c1104005800008010033c00b044430420000200400c0b01c115fc1080000400c0b01c1116e240420000200302c070444a040058000080109a00c0b01c11042000020ed0100302c93044108000080100302c0706c4a0420000f8080680302c07044108000000200421c0b01c11041c000200400c0b01c110408f80000801003b8c0b01c110420000a808010c500c0b01c1180000400c8c02c07028110420000200400c0b01c21044108
  | 8, 3, 5 => 0x83540302c07044100160000200402c070444a5d4108002e50200400c0b01c11042000020043540302c0706c10800008010039480b01c110420000200400c070442e0400e800008010f002c070444a0420000000400c070442e16c107000080109a00c7f01c11042000020da00c0b01c110e0108000080100b01c11128f60420000200400ccb01c110b81080010d0100302c070445b042000b90080100302c070441080000800c0b01c11040050e60000200400c3c01c110b8108
  | 8, 3, 6 => 0x400c3702c070445b0420000101800c0b07007044108000c60200400c070442e042000020045f80302c07044108000003880800c0b01c11041c000200400c0b0700706c1080000000c0b01c110e05b041c00010d400c0b01c1116c108000080100302c07044100160000200400c0b01c11114108000086c80400c0b01c110420000200400c0b618070441080000800c0b32c07044380420000200302c3c01c110e0108000080100301c470442e042000010033000b01c1116c108
  | 8, 3, 7 => 0x80100302c070441020e0000a8080100b01c111281080000801003b980b01c110420000200302c0711c110e0108000000200400c0b01d33041c000200400c1702c07044108000000200400c0b03c11041c000200400c0b01c24040238000080109a00c0b01c1103a0000a8080100302c1110c1080000800c0b01c110e01003a000000080100b01c3b044107000080100302c070441081a000020043000b0b007044108000000210d00c0b01c11015c000200302c1c01c11040058
  | 8, 3, 8 => 0xe50200400c4801c110420000200400d1602c07044108000080100301c110b8100e60000214f0100302c070441080000400c0b01c1116c100020004e0080100301c110b8108000083545000c0b01c11042000021140100302c07044108000080100301c110b84a042000020ed00c0b01c11040058000080100302c07044100520000a8e50200400c0b01c118000083b40400c0b01c1b0420000f8080100300807044108000c60200302c07044380420000200400c070442e3c8108
  | 8, 3, 9 => 0x80100302c070441039e0000200302c07044380403980000400c0b01e9b0445b0420004e00800c0b01c110e010800008010d500c070442e0420000200302c070444a0e0108000000200400c0b24c11041c000200400c0b01c220b8108000080100302c070841003a000020041400302c07044108000080100302c070440503a0009bc080100b01c1112810800008012e700c0b01c110420000200402c07b48111281080000400c0b01c0a044100020000f8080100302c07088108
  | 8, 3, 10 => 0x8012ea00c0b01c11042000020d500c0b01c110e01080000801003ba40b01c11042000020ed0100302c07054108000080100302c070441026e0000200400c0b32c11040398000000200400c0b08843041c000200400c0b01c11670108000000940800c0b01c11041c000200400c1c01c110b8108002e80200400c0b01c110420000100302c1201c1116c1080002a0200400cf002c070460000000800c0b01c1100005700008011de00c0b01c11042000000080740302c07044107
  | 8, 3, 11 => 0x800c0b07007044380420004e0080100302c073b0108000080100302c1110ed90420000200400c0b01c110e01080003e0200400c0b07c11042000020043540302ccb044108000000200402c070884a041c0002003a3c0b01c11040058001110200400c0b01c11042000010032300b01c11040008002eb0200400c0b01c11042000394080100302c070901080000800c0b32c071dc110420000f8080101902c07044108000ce0200400c0b01c11042000020042680302c07238108
  | 8, 3, 12 => 0x400c0b32c070445b042000020ed00c0b01c110e0108000088dc0400c0b01c110420000100302c3c01c1116c108001590200400c0b01c110420000f8080100302c1110c10800008010d500c0b11c110420000200400d4b02c07044108000e50201800c0b01c110420000200400c0b01c1116c108000da0100302c070445b042000021b300c0b01c11040058000080100302c070467a042000020da00c3702c07044108000083b40400c070442e042000022ec0100302c07044108
  | 8, 3, 13 => 0x200400c0b70007044108000080100302c07045b50420000100302c070445b0400e8000000200400c073242e041c00000080100302c200441070003e0200402c070444a0420000200400c0b01ed3044108000080100302c1110edc0420000200402c073a811128108002ed0200400c0b01c110420000200400cf002c07090108000080100302c1110c2e0420000000800c0b01c11040057
  | 9, 0, 0 => 0x318080100302c070441080200400c0b01c470441080200400c0b01c110400e80000400c0b01c1116c1070200400c0b32c070441080200400c0b0f007044108020da0100302c070441080200400c0b048070441080200400c0b01c110400080200400c3702c070441080000800c0b01c110e0107020043500302c070441080200400cc002c07044108000080100301c110b81070210d0100302c070441080200400c8c02c07044108
  | 9, 0, 1 => 0xf8080100302c070441080200400c0b01cea044108000080100302c070881070a8080100302c070441080200400cf002c07044108394080100302c07044108020043140302c070441080200400c0b01c11040238000080100302c070441070200400e8f02c07044108020ed0100302c070441080200400c0b07007044108020043540302c070441080200400c0b01c110403984e0080100302c070441080200400c0b01c11128108
  | 9, 0, 2 => 0x200400c0b01c110e0108338080100302c070441080200400c0b01c11040058021b20100302c07044108000080100302c07090107020042680302c070441080200400c0b01cec0441080002a0200400c0b01c1170200400c0b01c1110c108022990100302c070441083c4080100302c07044108020040600302c070441080200400c0ba4c07044108000080100b01c11128107000080100302c1110c1070200400c0b01c110b8108
  | 9, 0, 3 => 0x800c0b01c110400570200400c0b01c56044108000080100302c0706c1070200400c0b01c0a0441080200400c0b01c1116c108
  | 10, 0, 0 => 0x80100302c07044107
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0xf0f3f0e3f871cfe3e60001800000ff8018038ffc0003fffe0000000007f80007fffc01fffc07e00ff00ff007fbff07efbe001f801f8fffc1cfa0003c3cf000d8106340f1ffffff80000000000000
  | 0, 1 => 0xf0f3f0e3f871c062e201fe01fe00ff0000000003ffcfff8fffc73f8f9e00064000c3fe6060cebf000fc00fc7ffe0e7dfe01e1e6000000639fc603ffffff000d8106340f1ffffff8000001fffff80
  | 0, 2 => 0xff00ff00003ff07ef9ffffffffff0000000003300323306d9936b4675ff807e7fffffe0000000ff00fc0000003ffffd01e0000001f8007c1c01fb33332b306d9936b46f5ffffffffffffe0000000
  | 0, 3 => 0xf0f3f0e3f871cfe301ffe019e038f06380c5c7fc000003f000fffe03f78007e0000001f073e8000c0c2c00360418d03c7fe0001ffff007fff000003fc03fc01feffc1f807f80000000001fffc000
  | 0, 4 => 0xf000e07ffe0e7dfe01ffe7ffc7ff8000000003fffc0001fffffffffe00064000c3326060cebf000fc00fc7fc000000066666a67c93364a5c85333ff2bfc6dff36b46f580787980703c38e7f1f3
  | 0, 5 => 0xff00ffe3ff800000001ffe07fe070003e30403fffffc000000f839f40007f807f803fdf003e7dff000000fc00000000000000000000007ffffffffffffc03f1ff00000007fffff800c3326060ceb
  | 0, 6 => 0xff00003ff000f99998019836cc1b5a35affffc03fffffe0000000787ffe7ffe0020ff0182000000ffe38000000001e001f801f8ffe01cc200000003fffffffffffff8000007ff1c01ff8007c
  | 0, 7 => 0xcccccacc1b000dad1b01fffffffffffffffffe03c0000003f000f839f3f00000000003fdf003e7d00ff00ff007fb1c062e3e001f801f8ffe01cc3cc03c3cfc38fe10000000007fff80003fe0003f81
  | 0, 8 => 0xf000f0007831c062e38001900030fffc18fbfffffffc00000036b46c007ffffff81ffe0f8ff81ff0f0c0f1c078e301c180001e1e1c7f0e01cc3cfc3fff3fff1ff0000000007f80007fc03ff83f02
  | 0, 9 => 0xf0f3f0e38031cfe3e5fe0001ffff007c1c01f803c3cfc38fe1c039879807fe17f81bfe0c681e300fff30000003fffff01fe01fe01ff00801f020803fc00000000fffff8078007e007e001f073efe
  | 0, 10 => 0x7fbff07cfa0001e001c0f0e01cc3cc000003ffffff07c60bf807ff980000018e7f18000ccc2cc0366418d03c79999959836cc831a078f33332b306d9936b46c00000007ff1c01fffc07e
  | 0, 11 => 0xffffffffffc0007ffe1ffe0601f8ff83e305fc03c003c38fe0c7018b8ff80007fffc000003f81000000ffffffc00000fe01e1e7e1c7f0e000c1c403fc000001feffc1fbeffffff80000018e7f180
  | 0, 12 => 0xff00fc0000003e0e7d01fe0019ffffff800001fffc03f003f1ff00000007fff800000001fffff0000f000f0e3f831cfe2e6000001ffc700639f01c80003c00381ffc039879f80000007e3fdf073e7f
  | 0, 13 => 0xc000c80018000c0c19d599ff95fe36ff80000003fc03fc03fe01ffc1fbef8007e7f81c01f073e80cccccacc1b664c0c19d7fffe000000007fe0fc03fc0030007000fffffffffffff8000001ff83f00
  | 0, 14 => 0xff0000ffff8031cf80e5e001f801f8007c1cfa03fc0000000000000000078007e007e3fff003e00000000ffffffffffff001e00060007ff7c03f9f403c3cf000d81c73f8f1f8007e007e3fe6060ceb
  | 0, 15 => 0xf000fc00fc7ffe007cfa01fe01fe00007fe0fc03300323306d993030675807fffff81ffe0003f8100ff00ff007f8da01ad201fe01ffc7ff7ffffdfffc0003fffe00ffc003e666665660d8006d68dea
  | 1, 0 => 0xff007fbff07cfa1ffe07fe07007ffffffffffffc000000c039840007fffffffc000003ffefffffff0e3f84000000001e1e7e1c700639fc600000003fc0e00fffffffff8000007e001fffc000
  | 1, 1 => 0xf0f0fff0ffffc00000019999959836cc9b4035a703ff23fc61ff3030675807f800000001ff83f00ffffffff007f80000001ffffff9836cc9b5a37affffffc03f00000000000007867871c3d8e7ce72
  | 1, 2 => 0xf0ff0300fc003e0e02fdfe00000000ffffff0007fc3c303c701e38fe747007ff98000001ff83f000000f0f0e3f871cfe1e601ffe7ffc7ffffe0fdf403030b000d8106000b0ffffff800e3fe0003f81
  | 1, 3 => 0xf0f3f0e3f84e301c19e001f801f8fffc1c01fbfc0003fffe0000000000787f807f03c381f30f3f0000000fc0000000001ffffffffffffffe0fdf7fc03fc03fe01ffffffff80000007e3fdf003e7d
  | 1, 4 => 0xc0c2c00360418d03c601fe01fe00ff001f0208000003fc01fef801f3e807879f871fc20c681e300f0f3f0e3f871c062019999940030cc9b5a37acfffcdfff9e00cfcf98a07ff81ff81c01f073eff
  | 1, 5 => 0xc0f3c00360418f83c601ffe7ffc7ffe380c5c7c003f003f1ff07c60807fffffe60db320000000ffff0000ffff800ffe0601e1e61e380f639fc6303ffc0ffc0e0007c60bf87ff81ff81ffe0f8c101
  | 1, 6 => 0xff00ffff007f800f81fb8001900030cc981832000003fffc0001ffc007e07807e7f81ffe0f8fe81ffffff0000003e007c01fe00000000007ffff803fffffc000000000003f87ff81ffffffe0f8c17f
  | 1, 7 => 0xff00ff00ff804e3f9d1d9998019836cc1b4035a7fc000003f000f83803f007f81ffffffe000017ff000fc00187fcc0c19d601fffe0000ffffff01f80000000001fe0000000007ff9ff803fdffffffd
  | 1, 8 => 0xc0c2f0e3e071cf83e7fffffffe00ff7ffffff733ff2bfc6dfffff5fffff807fffffc03fffc0feff000000ff80000f8005fffffe0000006380c403fc0003fffe00ffff93f7fffffffffffff073eff
  | 1, 9 => 0xffffcaffffffc0000001fffffe01f8fffffffffffc0003fffe00fffff7fe67fe57f8db326fe8debfffffffffffff1cfe3e61ffe07fe070067e7cc533fff2ffc6f9937f66f587ff81ff81c000d08100
  | 1, 10 => 0x7ffffffffe00606261c1306085c04003ffcfff8fffffffffff87ffe7ffe3fffff3fff00ccc2cc03664dad1bd7fe01f801f8fffc1cfbfffc3c303c701e30806046666656001b026d68de3
  | 1, 11 => 0xff0f0c0f1c000e301c19fffffe0038007ffffe03c003f003f1fef839f7fffe7e7678fb3e7de8fefcccccaff1be64dad1bd7fffe01ffffff7ffffdfffffc03fc01fefffffbee06665000c3326060deb
  | 1, 12 => 0xffff00007fc000000001e1e7e1c7f0e39fc7fffffffffffe00fffffff0066656001b320c68de3c0ccc8cc18664dac1bd7fe0001ffff007fffffff300003306c0036b46f5e666657f8dbfe6d68dff
  | 1, 13 => 0xf000fc00fc7ffe0e19ffffffffffffff80000007fc03f3fffffffffff7fffffffffffffe6d68debff0000ffff80300e00e4000001e1c700639f01c8000003ff8fff000003f98199a19f20cd9293214
  | 1, 14 => 0xff00ff00fffffe0ffdffe001f801f800801c020bfc03fc03fe0100340417f80007fffc006d6806aff0000ffff803ffffffc01fe01fe000003e00403ffffffc38fe1ffffff9f8787ff87fffffe7ffff
  | 1, 15 => 0xff03ff007fbff07efbffffe60000007ffffe03fffffc03f000fffffff007ffff871fff8e7fff300f0f3000078400063038181958036cc9b1a37ac3ffc0ffc0e0007c60800000007871c000000000
  | 2, 0 => 0xffffff00ffffc00fff061fffe7ffc7f0e3ffc7cc03c00fc00e0007060807f807e7fffc01ffffefe0fff03ff03800ff19e19fe0001ffff00000001fbc003f003f1fff839f7f7fffffffffffffffc000
  | 2, 1 => 0xff0000ccff003fff80fc0000000000007ffffffffffffffffffffffe03f07ffe1ff81f020fec1e3ffffff00ff80400f8305ff99959e3ecc9f7a37bfffffffffffff00000007fffff8000001fffff94
  | 2, 2 => 0xfc00007fc0007d03fe01f9fffffffc1cfbfc000000000000fffffffff807e007e3ffffffeff00ff00ff007fbff062fbfffffe0000007ffffc03fffffc03f1fffffffc06666657f8db326d68deb
  | 2, 3 => 0xff0000ffff803ff00001e001f801f8fffffffffc000000000000f839f7fff807f807fc0392ff296cfcccaff1be64dfd9bd6000001ffffff800001cfc003f003f1e1f839f7ff87fff807e3fff073fff
  | 2, 4 => 0xff0000ffff803ffe00fdffffffffffffe380c5c403c3cfcf9fe7c73f8fbfffffffffffffff8007cff000c0f1c078e301c187ffe6fffcf0003e7040333030b306d8136b40f599981899f24c19297014
  | 2, 5 => 0xf0f3ffe3fff1cfe3ffe00001fff8007ffc01fbfffc3ffc7e0007c60800060617871f020c681e333333500e419b252e429fe01fe01ffff801f020c0003fc000001fffffffe00064000c3326000c69
  | 2, 6 => 0xfffffffffffff1cfe30066666a67c93364a0c853ff33ff306d9936be6f5f80064007e3fff073eff30003400e419b2026428000000000000001f020bffffff33fdff00000007f8786078e03c7000e0c
  | 2, 7 => 0xf000cc001c67ce0c1ddffe01f801ff00801f020bf3333b307d9f3eb47f78787800780000018000000cc00ff007fbff07efa000001ffffffe4a5c9fccc00d4039200c94b90a7fffffe60db33fffffeb
  | 2, 8 => 0xffffffffffffc0000001fe01ffffff00801f020bfc0003fc6c00fffe03f7f80007fffc00007c00200ff00ff007ffff07efbff99fc0000007ffffe003ffc0ffc0e0007c60807ff87f8000001fffff80
  | 2, 9 => 0xff0000ffffffffff80fe000001ffff00000001fbfc03fc03fe0107fe0c1666665660db326d7cdeb00f000ff00783ff062fbff9f9d9e3ecf9b5a37ac03ffcfc38fe1c73f8f9ff80007fffc01fffc07e
  | 2, 10 => 0xff00fc00fc7ffe0e7dff8000000030cc181831affffffffc6dff00000007f80007fffc01fffc06aff0000fffc003fff80fdffffffffffffe39f01c803ffcfc38fe1c73f8f9807ffff871fff8e7f1f3
  | 2, 11 => 0xf0f3fffffff1cfe3fe001e1800000f00003803ffffffffffff003e0417ffffe0000001fffff80ff0000ffff803fcf80fc00000067c93364a5c853fffffc0001fffffffc0807fff80000000003f80
  | 2, 12 => 0xffff00007fce307f1b980001fff7007fff01f8000003c38e00c73f8f9e00064660db326060ceb00ff00ff007fbe007c0001fe01fe00ff7fe5fdf7fc0003fffe00fffe03f007f807f803fdff83f7d
  | 2, 13 => 0xccc0c2cc1b60418d03c799ff979836cc9b5a37afc00003fffe00fffe03f7f807fffffffe007c0ffff0f000f1c078e301c1801fe01e000ff7fe0fdf7fffffffffffff83803f787ffe7ffe3fff073eff
  | 2, 14 => 0xffffffc00000d7fe0001ffff00639f00000003cc038e01003e041007fff80003fe0000d81cccccacf1f67cdad1bdffe0001ffff007fff01cb3fff2ffc6f9936b46f5ffffffffffc01fffff80
  | 2, 15 => 0xffffffffff8041ff830401ffe7e1c7f0ffffffcfff332b306d9936b46f5807f807f803fdef03d790000000000000e301c1999fff60000007ffffe03fc0003fffe00f838000666665660dbfe6d68deb
  | 3, 0 => 0xfc7ffe007cfffffffffffffffc00f9f7fc0003fffe00ffff8ffe67fe5660db326d68deb00f0f3ffe3f871cfe3e7fe0001ffffff7ffff9fc33330b300d8106b40f1ff80007fffc01fffff7f
  | 3, 1 => 0xfcccfeccff7fc0000001fffe01ffff0000000003fffc03fffffefffe03f19999a99f24cd8217010cfffcbcc1b664dfd9bd78001f001f0fffc1cfbfffffffffc6dff36b46f5ffffff8000001fffff80
  | 3, 2 => 0xf000fc00187ffe0e7dfffffffffffffffc1cfa03fc0003fffe00fffe03e007879f871fc38e7f1f300ffffff007ffff07ffa01fe000000ff0000fc0433fc0bfc0c0007c408078007e007e3fff073e7f
  | 3, 3 => 0xfff00ff038001f182001ffe07fe070003e0040003fffc0001ff0001f80ff8000078e000718000c00f0fff0e3f871cfe3e601fe01fe00ff7fe035f4000000000000000003fffe7e7660db327de8feb
  | 3, 4 => 0xffffffff00003ffffff866666a67c90064a5c853fc03fc03fe01003e07f87ffffff81c020f8c18000ff0300000000000201ffe1e7fffff0e39fc7cfc003f00061993030675e6667fe60db326d68deb
  | 3, 5 => 0xff00ff007fbfc07efbfe18101e380c1c60303003fffc0001ff0001fc0807fff80003ff9297f9500c0c2c003604dad1bd7e001f80000ff7c1cfbf403c3cfff8fe1ffff8ffffffff8000001fffcd80
  | 3, 6 => 0xff00ff00fc7ffe0ffdffffffffffffffffe0fc03ffffffffffff07c608078787ff87ffff8e7f1f3ffff00ffffffbff07efbffe1e7fffff0ffffc7ffc003f003f1ffc001838ff8786078e03c7180e0c
  | 3, 7 => 0xccccca001b004dad1b040000000000007fff01fbfffc03fffe00fffffbf7f80007fffc01f00007cffffffffffffc0000101fffffe000000fffffe03c003f003f1fff839f7e807f807f803fdff83f7d
  | 3, 8 => 0xff00ff007fb1c06201e001fe01f8fffc1cfbfffffffc000000fffe0007ffffffffff320000000fffff3ffffffc0000001fe00180038001c603833fc0003fffe0007c60007ff87ff87ffc38e7f1f3
  | 3, 9 => 0xf000fc00fc7ffe3e7dfffe0001ffff007fff03f803fc03fc01feffc003e67e665e60df326d6cdeb00f0f3f0e3ffffcfffffe001f801f8fffc1ffbfffc0003fffffe0000000007ff9fff1fc38fff1f3
  | 3, 10 => 0xff038000000001fe0001ffff007fff39fb00032000619936b46f5807879f871fc3fffffff00f000ff007fbff07efbe001e001f8fffc1cfbfffc0003fffe00fff403f7f80007fffc01fffc17e
  | 3, 11 => 0xffff00007fc0007fffe1fe01fff8ff7ffcfdfffc0003fffe00f7be03d78007e007e3fff073effff0000ffff803fff80fe0000000000007ffffe03c003f000000000000007f8000787fc01fffc07e
  | 3, 12 => 0xccfffbfffbffc00000001ffe07fe0700000000003ffc0ffc0e0007fe0c1666065600db020c681e3ccffffcc1b7fcdad1bd7e001f801f8fffcbdfbffffffffffffff00000007f80007f80001fffc07c
  | 3, 13 => 0xff0f0c0000000e301c00000001ffffff800001fffc00300070000000000007f807f803fdff83f71cc00ca001b664c0d19d601fe07fe070003e30400000003ffffff000003efffffffffe3fe0000000
  | 3, 14 => 0xf0000ff038001f18001fe0019ffff007fff01fbffffffffffff000003f87ff81ff81c000e0c100ffffff0000003ffffd0199f997f837cc9bdb37affc03fc03f001003e0417f80007fffc01ffffe7e
  | 3, 15 => 0xff00000040000100000001ffffff8000000003fffc0001ff0001f40e667e5678db3e7de8fefffffffffff803fff80fde1fffe0000007ffffe0003c3cfff8fe1c73f8f9ffff81ffffc01fffc17e
  | 4, 0 => 0xff00ff00ff804000000001fe0000000000000003fffffc000000f7bfec0007879f871fc39eff3f7000000ffffff800000fe00666267c13364a5c850ccccd4cf9266c80990a0079fbf871fcf8e7f3f3
  | 4, 1 => 0xff000000000001fffffe0000007fffc60003fc03fc01fefffffff8000000000001ff83f7dffffff0000003fffff0401fe01fe00ff7fe0f9f7fffff3ffffff0000000007879f871fc38fff1f3
  | 4, 2 => 0xf000fc00fc7ffc0e79f7fffffe01f8fffc1cfbfc03fc03fc01feffc1fbf806061660db320c681eb00000000e07fbe0e7cfffe0001ffff00638001c3fffffc000000febdfc07fffff8000001ffebf80
  | 4, 3 => 0xffffffffc00001ff8001900030cc8018038f33332b306d993ef47f78000007fffffe7180e7fffffca0000003fffff01fffffffe00ff7ffffe000003cc038fe1c03f8798780018001c00000c000
  | 4, 4 => 0xf0c3f003e041cd83c7ffffffffffffe01cc3cc03fc000001fef801f3e8000007871fc2000007300fff300007fc0007f03fffffe0000007ffcfe0333332b306dff36b46f5ffffff8000001fe7ff80
  | 4, 5 => 0xf000fc00fc7ffe0e7dfffffffe0000007ffffe0003fc03fc01feffc7fbe99999a99f24cd9297200ffffffffffffc000020001fe060000007ffffffffffffffc0e00fffffc007ff8180000000f8c100
  | 4, 6 => 0xff00fcffffffffff80fdff999d983ecc9b5a37affffffc000000fffffc078007e007e3fff0730ffff0000ffff803fff80fc01fe01fe00cc7fe0fdf43ffc0ffc0ffeffc7fbefffffffff1ffe0000000
  | 4, 7 => 0xfffffff0e3f871cfe3e7e1ffffffffff80000003fffffffffffe000000019999a98704c1929721000f0f3f0e3fff1cfe3e7fe0001ffc7007fff01fbfc03f3fffe0000000007ffffff87fffe0000000
  | 4, 8 => 0xff00ff007fbff07ef801fe01fe00ff6000c1c7fc03fc03fe00003e04100000000000000f8c10000ff00ff007fbff07ed3fe01fe01ff00801f020bfc3c3030601838c070400006000003326060ceb
  | 4, 9 => 0xcccccacc1b664dad1bffe1fff801f8fffffcfffccc00d0cf9266c94b90a7fe67f7fffffe000000030303530e499b242e429fe1e181e380f1c603803fffffffc01feffc1fbe8000000000001fffff7f
  | 4, 10 => 0xf000fc00e07ffe0e7dfe01fffe0000ff801ffe0c0000003c701e0000006007f807f803c1ff83f7d00000000000031cfe3e7e001f9fffffffc1cfbfc00000003f1ff000003f806079e071f020c7c1e3
  | 4, 11 => 0x7f039999959836cc9bfb37ac03fc00000000ffc1fbe007f807f803fdfd03f7dffffff00007fbffffffa00000001ff008000000bc3fff3fff1ffffc1fbee7e7e5678db326de8deb
  | 4, 12 => 0xffff00007fc0007f01e001f9fff8fffffcfbfffc03fc03fe01003e0400078798071c038e7f18200ff03ff03ffbff1fefa01fe000000ff7fe0fc0003fc033001feffc1fbe807fff80003fe0f8ff81
  | 4, 13 => 0xffffff00ff807fffff05fe01fe000000001f0200000003fc0000ffc1f3e007fff80003fe0003181ffffff0000003fffff180198019836cc9b4035afffffffffffe100000007f80007fffc01fd7807e
  | 4, 14 => 0xf0f3f0e3fff1cfe3e601fe01fe07ff7fe0fdf4000003ffffff003e07fff8786078e03c00000000000000000003ffffffc01ffe1ffc0fffffcffffc003f003f1fff839f79807f807f803fdff83f7d
  | 4, 15 => 0xffffffc00000fff999fd9836cc9b5a37afc003f003f199f839f7fff8786000e03c7180e0c00ff00fffffffff07efe000001fe00ff000001f4000000000000fffff7ff8007e007e3fff073eff
  | 5, 0 => 0xf000e07ffe007cfbfffffe0000007fffffff333f3b306d9f36b47f580000000003fe0000001f000fc00fc7ffe0c7dffe001f801f8fffc1cfbafcc03f403f3fff83bf7f99998019f24cd9297214
  | 5, 1 => 0xfcccfeccff7fffaf7fffe001f80030ccfc1cfbaf33332bfc6d99fff46ffe67fffe60dbfe6d6bfebfcccfecc1b667faf7fd7fe01fe01ff00801c020bffc3ffffffff00000007fffffffffffe0003f81
  | 5, 2 => 0x33e49980000029e000000000007c1c0000000000000000c94b90a7ffff9ffffffffffffffccfcfbfcfbfe7deffbf7e1e1ffe1fffffc1cfbfffffffff3eff9ffffffdf87fffffffffffffffff
  | 5, 3 => 0xfffffffffffffdeffbf7ffe1e7e1c7f0ffffc7cfc00003c3fe00ff3e03f780078007e3c3f0730ffcccccaffffffcdad1bff9999959836ffff5affffff332bffff99fffe6fff8007e00703c3f073ef3
  | 5, 4 => 0xccfffbfffbffffffffffffe1e7fffff080000003c003f3c3ffffff3ff7fe66665660db33fffffffcc0000ff1b003ffd00fdffffffe1c7f0fffffe03ffff2bfffffffffffffffffffffffffffffcdff
  | 5, 5 => 0x3ff00001f9f9fff9ffffffdfffffffc3cfffffe1fffe03f7fffffffffffffd7bfffffcccaffffe640000001ffffffffc7fffffffffffffffffff1fffffffff8000000000001f003e00
  | 5, 6 => 0xfffffffffff87fffffffe1e1ffe1c7f0ff9fffcfffffffffff99fffffffffe665660db33fffcdebff0000f0e3803fff80e5ffffffffffffffffffffffffffffffffffffffe81998099804000284000
  | 5, 7 => 0xff00cc00663ff07ed3e1fff80000007ffcfe03f333f8000000febdfc0787879f87ffc3fe7f1ffccffcacc1b667ffd7fd7ffe1ffffffffffffffffff3328000000fffe6c0780064007e333f070cff
  | 5, 8 => 0xffffffffffffffcffffe66006a01c90000050003f0000333fc00febc03f78787e787e3fffe73fff0000000000003e0000f9fffffffe36ffffffffffffffff33fdffffffffffffffffffffffffebfff
  | 5, 9 => 0xf0f0ff0000003fcfff01fe00019836007fff01abff33fbffffffffffffffffffff8003c1ffffff1ffffffffffffffffffd7ffffffffffffffffc7fc033003fc0198ffc06befff8798000001ffff180
  | 5, 10 => 0xcc00cc007fbfa07efa01fe01e000f07fe0fdc7fffffffffffffffffffffffffffffffdfffffffffcccaffffe64dad1bd7ff99ff99ffcc9b5f37affc03c3ffffe1ffff87f80199a80000cc0003200
  | 5, 11 => 0xfff000fffff83fffe2fffffffffffffffffffbffc3fff3fc01fefff9ffef80006000e03c7000e0cfff0f3ffff803fffe3fdf999fd99feff9b5a37ac003c003c001e38c07067ffffe7fffffffffffff
  | 5, 12 => 0xfcfffeffff7fffff7ffe01e001e000ff7f80fdf7ffffffc38e00ffffff97ffffff87ffffffffffff0f0ff00fc7fffcffffffffffffffffffffcfffffffffffffffffffffff7ffe7dffffff3ffffdff
  | 5, 13 => 0x3ffffffffffffffffff9ffffffffffffffffff7fffffffffffffffffffff99ff940000007ffafe03f3332b33fd99febc6ffffffff80703c3ffffff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55f0f3f0ebf875cfebe7c0abb8aafafffd18fffffeaa8ffffeabadee02f7fd551ffffd57fffc07eaaff5cff547fbff47ffbe0abf8abfafffd1cfffd57c3cf82afc1d73faf1ffffffd5416a95bdea00
  | 0, 1 => 0x55f0f3f0ebf875cfebe755feb9fea8ff56e0a973ffffffffffffffffffff02aee2abebfff463ffff055fc55fd7ffe8e7ffeabe1e74105a06b9fd687ffffffaaafd5ffffff1ffffffd5416a9fffffa1
  | 0, 2 => 0xaaff5cff547fbff47ffbffffffffffffd6f7a97b33332b30ed9976b4ef5fffffffffffff5bdea5effffffaa82d53fffff43e00140abfa55fd1c01fb33332b30ed9976b4ef5fffffffffffff5bdea5e
  | 0, 3 => 0x55f0f3f0ebf875cfebe601e0a1e080f06b88d7c7feaa8ffffeabfffe03f782afe00402a9f473fa144c0c2c02b60558d2bc7ff5547ffff55ffff01faabfd73fd51feffd1ffeffd551d541401fffc020
  | 0, 4 => 0xf055fc55fd7ffe8e7fffffffffffffffd6f7a9780155700001545211fd0e02264221cb32e461debf055fc55fd7fea0a54bc66666a67893344a58853bbff7bfdfdfffff5fffaaf879f875fc3ae7f5f3
  | 0, 5 => 0xffffffffffffeb7bd4bc1f540754050002e30003fffffeaa0b54fffffd0d57fae7faa3fdffa3ffdffaaa3ffffaaeb7b80bc00000000000029085687ffffffffffffadef52f7ffffff75dfbbfffffeb
  | 0, 6 => 0xaaaa00ff542abff400f99999959876ccbb5a77afffffffffffffadef52f2d555055548020bd0002ffaaa3ffffaaeb7b80bde0abf8abfafffd1cfffc00000155f4ab5210affffd551ffffd57fffc07e
  | 0, 7 => 0xcccccacc3b665dad3bd7ffffffffffffffffffffc157f157f5fffa39fffd02aae2aaa3fdf423ffdaaff5cff547fbff47ffbe0abf8abfafffd1cfffd57c3cfc3afe1852f029002aae00002a80003f81
  | 0, 8 => 0xf050f0407835c46be3c0abb8aafafffd18fffffffffeaa0b54fffffd087ffafd5016a80b8ff81aa0f0c0f14078a301418abe1e7e1d7f0eb9fd7cfebfff3fff5ffade952f557fae5514aabffa3fa3
  | 0, 9 => 0x55f0f3f0ebf875cfebe7ff5547ffff55ffff01f957c3cfc3afe1d73faf9f77fef7fbfbffffebfffffffffaa82d53fffff42aa01460157008017000bfffffeaa0b54fffffd0f82afe2afebfff473fff
  | 0, 10 => 0xaaff5cff547fbff47ffaa0a1e0a1d2f0e91cd7cc00000155f4ab000002f7fffffd5416a9fffffa1cccccacc3b665dad3bd79999959876ccbb5a77af33332b30ed9976b4ef5ffd551ffffd57fffc07e
  | 0, 11 => 0x555c557d7fc0007fbe1f5407feff5582e3017957c3cfc3afe1d73faf9ffd551ffffd575bdd5df000000557d2ac00000bcabe1e7e1d7f0eb9fd7ceabfd73fd51feffd1ffeffffffd5416a9fffffa1
  | 0, 12 => 0xffffffaa82d53fffff42000000aafa558000017bffffffffffffadef52f7fffffd5416a9fffffa155f0f3f0ebf875cfebe7ff5547ffff55ffff01fbc157f157f5fffa39ffff82afe2afebfff473fff
  | 0, 13 => 0xc044c84439665c8c3bd7ddffbdfefeffd6f2a97954028c02ae01523ead1f82afe00402a9f473fa1cccccacc3b665dad3bd7ffffff5505aa7ffffe840000000000005210ad0ffffffd5416a9fffffa1
  | 0, 14 => 0xffaaa3ffffaaffff80fde0abf8abfafffd1cfffffeaa8eaa0a00adee000782afe2afebfff473fff000000557d2ad4842bff4aaabeaaadff7d0bfff557c3cf82afc1d73faf1f82afe2afebfff473fff
  | 0, 15 => 0xf055fc55fd7ffe8e7fff55feb9fea8ff7fe8fff733332b30ed9976b4ef5802aae00002a80003f81aaff5cff547fbff47ffbfffffffffffffffffffffeaa8ffffeabfffe03f666665661db32ed69deb
  | 1, 0 => 0xaaff5cff547fbff47ffa1f54075405002beb5687fffffeaa0b54fffffd0802aae2abebfe0003fdffffffffaebfd6b7bd4a4abe1e7e1d7f0eb9fd7cc0000000000005210ad0ffd551ffffd57fffc07e
  | 1, 1 => 0xf5f5fff5ffffeb4bd4bd9999959876ccbb5a77afabff73fdf5fffff1fffd57fae55002a9ffa3fa1ffffffffd6ffab7bd4b9ffffffdd77eeffffffafffffffffffffadef52f2ad2d7f875d6bae7ca72
  | 1, 2 => 0xf000a055fd2afe8e00fdff55475505007fff0082a83c303c501e28c05067fffffd5416a9fffffa155f0f3f0ebf875cfebe7fffffffffffffffffffd13030b00ad815634af1802aae00002a80003f81
  | 1, 3 => 0x55f0f3f0ebf8614bc0a5e0abf8abfafffd1ca9fbffffffffffffadef52f2d2d782d74bc3a5f35f3f000a055fd2aea0a00bdfffffffffffffffffffd54028c02ae01523ead1f82afe2afebfff473fff
  | 1, 4 => 0x55e0e3e0abe075cfabc755feb9fea8ff56e0a972abfd73fd51feffd1ffeaaf879f875fc3ae7f5f355f0f3f0ebf875cfebe79999959876ccbb5a77ac7ea88eaa0a0005ce00007d501d501400afad5a1
  | 1, 5 => 0x55c0e3c0abe0558fabc7ffffffffffffffffffffc157f157f5ffa82952f7ffffff75dfbb5bdea4a5555ff00abd5400bff06abe1e74b2da56b9fd6b43ea80ea80a0005c600007d501d5014000b8c000
  | 1, 6 => 0x5500a355d6aa800b80b98089908872ccb91877aeaaa803fd50aaffd003e07ffafd5016a80b8ff81ffffffaa82d53fffff43ffffff5505aa7ffffe87fffffeaa0b54adef50007d501ffbfd560b8c05e
  | 1, 7 => 0x5500a300ab80400b80059999959876ccbb5a77affeaa8ffffeabfffe03f0000002abe956000005ef055fc55fd7ffe8e7ffe00aab80000aa2908a8828155715551fea80152e7fffffffeb7fdffffffd
  | 1, 8 => 0x55e0e3f0ebe875cfabe7ffffffffadff7ffffff7bbff7bfdfdfffff5fffffd551ffffd57fffc07e5500a300ab80400b8005ffffff5505aa7ffffe87feaa8ffffeabfffe03f7fffffffffffffffffff
  | 1, 9 => 0xffffffffffffeb7bd4bdfffffffffffffffffffffeaa8ffffeabfffeaffe77765771db32efe9debfffffffffffffffffffe1f540754050002e300033fbb2fb8ef9977f6ef587d501d5014000b8c000
  | 1, 10 => 0x14842b4222606261813040858043ffffffffffffffffffffd7ffe7ffebfffff3fffcccccacc3b665dad3bd7fffffffffffffffffffea83c303c501e28c05066666656415b22ed69de3
  | 1, 11 => 0xaa0f0c0f14078a301419ffffff5505aa7ffffe87c157f157f5fffa39ffff767e7679fb3efde9fefcccccacc3b665dad3bd7ffffffffffffffffffffffffffff5bfeffffffee02264221cb32e461deb
  | 1, 12 => 0x555c00005500005400abe1e7e1d7f0eb9fd7cffffffffffffffffffffa262656015b22ac69de3c8ccc8cc39665dac3bd7ff5547ffff55ffff57ff32220b30ec8976b4af5e666656ebfb76ed69dff
  | 1, 13 => 0xf055fc55fd7ffe8e7fffffffffffffffd6f7a97bfffffffffffffffffffffffffffffffffffffffffaaa3ffffaaffff80fcab4147e1d750eb9f01c800000155f4ab000002f19199a19e20cd1292214
  | 1, 14 => 0xf555ff55fffffe8ffffea001400152008014000954028c02ae01002e0017fd551ffffd57fffc07effaaa3ffffaaffffabfe15540154000002e00003ffffffebaff5ffffff9fafafffaffffffe7ffff
  | 1, 15 => 0xaaff5cff547fbff47ffbffffff5505aa7ffffe87fffffffffffffffffffaafafff875febae7fff300505000005000006b038989958876ccbb1a77ac3ea80ea80a0005c60002ad051f875d430a5c052
  | 2, 0 => 0x5555ff00abd5400bff06bff5e7f5d7f0ebffd7cc16800e800a0005060007fffffffffffffffffff0faa03aa028001718001ff5547ffff55d6f7017bc157f157f5fffa39fffffffffffffffffffea7e
  | 2, 1 => 0xffaaa3ffffaaffff80fc00000000000029085687ffffffffffffffff53f27f561f515f02afed5e35500a300ab80400b8005dd9d959e7ecdbf7a77bfffffffffffffadef52f7fffffd5416a9fffffa1
  | 2, 2 => 0x555c00005500007f03fffffffffffffffffffc0000000000005210ad0ffffffffffffffffffffaaff5cff547fbff47ffbffffff5505aa7ffffe87ffffffffffffffffffff777657fbfb77ffe9dff
  | 2, 3 => 0xffaaa3ffffaaffff80fde0abf8abfafffd1cfffc0000000000005210ad0aa80518055c02005c002cfeecbee3be65dfdbbd6000000aafa558000017bc157f157f5fffa39ffff82afe2afebfff473fff
  | 2, 4 => 0xffaaa3ffffaaffff80fdfffffffffffffffffffd57c3cfc7bfe3d73fafbffffffffffffffffea7eaa0f0c0f14078a3014183f544755050002e7000333230b30ed8976b4af599991899e24c51296014
  | 2, 5 => 0x55f0f3f5fffaf5cfebfff55541fffa55fffc01f83ea80ea80a0005c60002af071f875f43ae7d5f333333533c499a252c428aa0146015700801700080000000000005210ad0e02264221cb32e461deb
  | 2, 6 => 0xfffffffffffffffffffe66666a67893344a588537733af32ef9976beef5f82afe2afebfff473fff30113411c419a202442800000000000000000003ffffffffffffadef52f550786078a03c5180a0c
  | 2, 7 => 0xe045cc453d67de8c3fdeaa01460157008017000bb3373b34fd9f7eb4ff785050005000000180000aaff5cff547fbff47ffa000000aafa5580000178440084020200000a0007ffffff75dfbbfffffeb
  | 2, 8 => 0xffffffffffffeb7bd4bcaa01460157008017000bfeaa8ffffeabfffe03f7fd551ffffd575bdc05eaaff5cff547fbff47ffbffffff5505aa7ffffe843ea80ea80a0005c60007fffffd5416a9fffffa1
  | 2, 9 => 0xffaaa3ffffaaffff80fc000000aafa558000017954028c02ae01002e001666665661db32ed69debaafa50ff547abff46bfbdd9f9d9e7ecfbf7a7fbfffffffebaff5ffffff9ffd551ffffd57fffc07e
  | 2, 10 => 0xf055fc55fd7ffe8e7fff8089908872ccb91877afffffffffffffadef52f7fd551ffffd57fffc07effaaa3ffffaaffff80fdffffffffffffffffa9f957c3cfc3afe1d73faf9aafafff875febae7fff3
  | 2, 11 => 0x55f0f3f5fffaf5cfebfe000a1800000a00002803ffffffffffffadef52f7fffffd5416a9fffffa1ffaaa3ffffaaffff80fc00000022881100000053fffffeaa0b54fffffd0802aae00002a80003f81
  | 2, 12 => 0x555c00005500007f03ff5547ffff55ffff01f956828fc3aea1d73eaf9e02264221cb32e461debaaff5cff547fbff47ffb55feb9fea8ff7fe8fff7feaa8ffffeabfffe03f557fae7faa3fdffa3ffd
  | 2, 13 => 0xccc8c2cc3b625dad2bd79999959876ccbb5a77affeaa8ffffeabfffe03f2a8051aaffd56005c05eaa0f0c0f14078a30141955feb9fea8ff7fe8fff7ffffffffffffffff53f7d7ffe7ffebfffff3fff
  | 2, 14 => 0x557d2ac00000bdff5547ffff55ffff01f954028c02ae01002e001002aae00002a80003f81cccccacd3f66ddad3bdfff5547ffff55ffff01fb3fbb2fb8ef9977f6ef5ffffffffffffffffffff
  | 2, 15 => 0x5faaa3aaab80417b8005fffffff5d7faffffffcfffbbafbaef99fffeef5d57fae7faa3fdffa3ffd00000000000000000001ffffff5505aa7ffffe87feaa8ffffeabfffe03f766eef6ebfbfffd6bfff
  | 3, 0 => 0xa0555c557d7ffe847ffffffffffffffffffffffffeaa8ffffeabfffeafff77fef771dbbbffebfebfffaf3fffffaffffebfffffffffffffffffffffd33230b20ad8156b4af1ffd551ffffd57fffd5ff
  | 3, 1 => 0xfcddfeddff7feb2b54bdffffffffffffd6f7a97bffffffffffffffff53f19999a99e24cd1296214cfeecbee3be65dfdbbd7e0abf8abfafffd1cfffffffffffffffffffffffffffffd5416a9fffffa1
  | 3, 2 => 0xf055fc55fd7ffe8e7ffffffffffffffffffffffffeaa8ffffeabfffe03f2af879f875fc3ae7f5f3aaff5cff547fbff47ffa00aab80000aa0000fe043aa80aa8080005c4000782afe2afebfff473fff
  | 3, 3 => 0xfaa03aa0280017180001f540754050002e300000155700001540001fc0d50500078a014518000c55f0f3f0ebf875cfebe755feb9fea8ff7fe8fff400000000000000000007767e7671db3afde9feb
  | 3, 4 => 0xffffffffd6ffbffffffa66666a67893344a5885154028c02ae01002e00107d501d5014000b8c00000000000000000000001fff5e7fffff5ffffd7ffc157f112e5ddfa39ff5e66665661db32ed69deb
  | 3, 5 => 0xaaff5cff547fbff47ffb541c101e280d146020300155700001540001fc0802aae00002a80003f8144c0c2c02b60558d2bc7e0abf8aba8ff7d1cfff7ffebcfffffebffffaffffffffd5416a9fffffa1
  | 3, 6 => 0xf555ff55fffffe8fffffffffffffffffffffffffffffffffffffadef52f7afafffaffffffe7fffffffffffffffffffffffffff5e7fffff5ffffd7ffc157f157f5fffa39fffd50786078a03c5180a0c
  | 3, 7 => 0xccccca882b445dad3b4600000000000029080083fffffffffffffffffffffd551ffffd57fffc07effffffffffffeb7bd4bdffffff5505aa7ffffe87c157f157f5fffa39fffd57fae7faa3fdffa3ffd
  | 3, 8 => 0xaaff5cff547fbff47ffbe0abf8abfafffd1cfffffffffeaa0b54ffff5107ffffffffffff5bdea5effffffffffffeb7bd4bc00000000000000000003feaa8ffffeabadee02f2af879f875fc3ae7f5f3
  | 3, 9 => 0xf055fc55fd7ffe8e7fffff5547ffff55ffff01faabfd73fd51feffd153e66e665e61df32ed6ddebf5f5fff5ffffffcfffffe0abf8abfafffd1cffffffffffffffffadef52f2ffd79fd75fc3afff5f3
  | 3, 10 => 0x1ff5547ffff55ffff01fb01132110e5997230ef5aaf879f875fc3ae7f5f3aaff5cff547fbff47ffbe0abf8abfafffd1cfffffeaa8ffffeabfffe03f7fd551ffffd57fffc07e
  | 3, 11 => 0x555c00005500007f03f5fff9fffafffffcfffffeaa8ffffeabfffe03f782afe2afebfff473fffffaaa3ffffaaffff80fc00000000000029085687c157f0020154a8295007fd551ffffd57fffc07e
  | 3, 12 => 0xffffffffffffeb7bd4bc1f540754050002e300003ea80ea80a0005c60002260616015b02ac695e3ccdddecc3b775dad7fd7e0abf8abfafffd1cffffffffffffffffadef52f7fd551ffeb555fffc07c
  | 3, 13 => 0xaa0f0c0a00050a301400000000aafa55800001780000000000000000000557fae7faa3fdffa3ffdc444ca443b665c8d3bd61f540754050002e3000000000155f4ab000002f7ffffffffffff5bdea5e
  | 3, 14 => 0xfaa03aa028001718001ff5547ffff55ffff01fbffffffffffffadef52f07d501d5014000b8c000ffffffaa82d53fffff439bd997d877ccbbdb77ad54028c02ae01002e0017fffffffffffffffffff
  | 3, 15 => 0xaafa55800001780155700001540001fc0f767e7679fb3efde9fefffffffffffffffffd4fdffffff5505aa7ffffe8557c3cfc3afe1d73faf9ffd551ffffd57fffc07e
  | 4, 0 => 0x5500a300ab80400b800555feb95400aa56e0a803fffffeaa0b54fffffd0aaf879f875fc3ae7f5f3000000557d2ac00000bc66666a67893344a58850ccccd4cf1266894b10a2af8fbf875fcbae7f7f3
  | 4, 1 => 0xaaaa00ff542aab7000b9ffffff5505aa7ffffe86abfd73fd51feffd1ffe8000000000000a4215a1ffffffaa82d53fffff4355feb9fea8ff7fe8fff7ffffffffffffadef52f2af879f875fc3ae7f5f3
  | 4, 2 => 0xf055fc55fd7ffe8e7ffffffffffffffffffffffeabfd73fd51feffd1ffea26061621db12ac695ebf055fc55fd7ffe8e7fffff5547ffff55ffff01fbfffffeaa0b54fffffd0ffffffd5416a9fffffa1
  | 4, 3 => 0x557d2ac00000bd8089908872ccb91877af33332b30ed9976b4ef58000002abe956000005effffffaa82d53fffff43ffffffffadff7ffffff55543cd43afe1d23faf98280018001400000c000
  | 4, 4 => 0x45e0c3e02be055cdabc7fffffffffffffffffffeabfd73fd51feffd1ffe8000002834942000005200555c00005500007f03ffffff5505aa7ffffe8733332b30ed9976b4ef5ffffffd5416a9fffffa1
  | 4, 5 => 0xf055fc55fd7ffe8e7fffffffff5505aa7ffffe86abfd73fd51feffd1ffe99999a99e24cd1296214ffffffffffffeb7bd4bc00000000000029085687fffffeaa0b54fffffd087d501d5014000b8c000
  | 4, 6 => 0xffffffffffffffffd4fd9999959876ccbb5a77affffffeaa0b54fffffd0f82afe2afebfff473fffffaaa3ffffaaffff80fd55feb9fea8ff7fe8fff6bffd7ffd5bfeffd7ffefffffffffffff5bdea5e
  | 4, 7 => 0xfffffffaebfd7fffffe7ffffffffffffd6f7a97bffffffffffffadef52f19999a99604c9129621055f0f3f0ebf875cfebe7ff5547ffff55ffff01fbffffffffffffadef52f7ffffffffffff5bdea5e
  | 4, 8 => 0xaaff5cff547fbff47ffb55feb9fea8ff7fe8fff554028c02ae01002e00100000000000000000000aaff5cff547fbff47ffaaa01460157008017000aa83c3038401c28c0504602264221cb32e461deb
  | 4, 9 => 0xcccccacc3b665dad3bd7f5fff9fffafffffcfffcccccd4cf1266894b10a7ffffffffffff5bdea5e31313531c499a242c429541e181e280f14602833ffffffff5bfeffffffe8000000000000a4215a1
  | 4, 10 => 0xf055fc55fd7ffe8e7ffe00aab80000aa0000fe0400000014500a0000006557fae7faa3fdffa3ffd00000000000014842b43e0abf8abfafffd1cfffc00000155f4ab000002f2ae071e055f02ac7d5e3
  | 4, 11 => 0x2b039999959876ccbb5a77aeabfd73fd51feffd1ffed57fae7faa3fdffa3ffdffffffffd6ffbffffffa0000000052008000000bebfff3fff5fffff9fffe76765671db32ede9deb
  | 4, 12 => 0x555c00005500007f03f5fff9fffafffffcfffd54028c02ae01002e0012af879d055e83ae7f5a3afff5fff56ffbff5fffb55feb9fea8ff7fe8fff6abfd73fd51feffd1ffe802aae00002a80003f81
  | 4, 13 => 0xffffffaaabd57fffff46aa014601050000170002abfd73fd51feffd1ffe802aae00002a80003f81ffffffaa82d53fffff431198919872ccbb4877afffffffffffffadef52f7fd551ffffd57fffc07e
  | 4, 14 => 0xf5f5fff5ffffffcfffff55feb9fea8ff7fe8fff400000155f4ab000002f550786078a03c5180a0c00000000000014842b43f5fff9fffafffffcffffc157f157f5fffa39fffd57fae7faa3fdffa3ffd
  | 4, 15 => 0x557d2ac00000bdf9bbfd9976eeff5effafc157f157f5fffa39fffd50786078a03c5180a0caaff5cff7d7ffff47ffe000000aaa855000001700000000000005210ad0f82afe2afebfff473fff
  | 5, 0 => 0xf055fc55fd7ffe8e7fffffffff5505aa7ffffe8733373b30ed9d76b4ff580000000000000000000f055fc55fd7ffe8e7fffe0abf8abfafffd1cffffc557f557f7fffa3bfff99999a99e24cd1296214
  | 5, 1 => 0xfcddfeddff7fffaf7fffe0abf88972eefd1cffafbbbb2bfdfdbbfff4effe66eef661dbbaed6bfebfcddfeccbb777faf7fd6aa01460157008017000bffffffffffffadef52f7ffffffffffff5bdffdf
  | 5, 2 => 0x11440880000029e001400100007d1c008000000000000000000007fffffffffffffffffffddfcfbfcfbfe7deffbf7ebebffebffffff9ffffffffffffbeffdffffffdffffffffffffffffffff
  | 5, 3 => 0xfffffffffffffffffffffff5e7f5d7f0ffffd7cfd6828fd7feabff3e03f7828782afebd7f4735ffcccccadd7f6eddad3bffd9bbbdbafeffff5affffffbbafffffbbfffeefff82afe2874bebf473ff3
  | 5, 4 => 0xfffffffffffffffffffffff5e7fffff5d6f7817bd7d7ffd7ffffff3ffffe66665661db32ed69debeeaa82ff7f2afffd00fdfffffff5d7faffffffcffffffffffffffffffffffffffffffffffffffff
  | 5, 5 => 0xaaaa00aa00003ff40041fbfbfffbffffffdfffffffebcfffffebffff03f7fffffffffffffffffffffeeebffffeeeb7b90bdfffffffffffffffffffffffffffffffffffffffd02aae00002a9f423fa1
  | 5, 6 => 0xffffffffffffffffffffebebffe1d7faff9fffcfffffffffffffffffffffff775f75df33fffddebffaaa3faeba87fff80e5fffffffffffffffffffffffffffffffffffffff81910091004000284000
  | 5, 7 => 0xaaff5cee10773ff47fd3f5fff95500aa7ffcfe87f377fa220954febdfd0faf879fafffd7fe7f5ffeeffdeee3b777ffd7fd7ffffffffffffffffffffffbbaeaa0b10fffeed0f822742afeb77f471dff
  | 5, 8 => 0xfffffffffffffffffffe22004201010000050003f2228b77fcabfebc03f787afe7afebfffe73fffa0000055542abe8400f9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 9 => 0xf5f5ffa082d53fcfff43ff5547dd7744ffff01abffffffffffffffffffffffffffd617e9ffffff1fffffffffffffffffffffffffffffffffffffffeabb923fd51baffd0efefffd79d541681ffff5a1
  | 5, 10 => 0xa8dd5cdd547fbfa47ffb55feb9f480fa7fe8ffc7fffffffffffffffffffffffffffffffffffffffffeeebffffeeffffbbffbb99d79977ccbb5f77afffebcfffffebffffaff80088a00000880002200
  | 5, 11 => 0xfffaf3fffffaffffebffffffffffffffffffffffebfff3ff51fefff9ffed00286028a03c5000a0cfffaf3fffffaffffebfff9bbfdbbfeffff5efffea83c303c501e28c05067fffffffffffffffffff
  | 5, 12 => 0xfefffeffff7fffff7fff41eab9eaa8ff7f88fff7ffffffebaff5ffffff9fffffffffffffffffffff5f5fff5ffffffcffffffffffffffffffffffffffffffffffffffffffffffff7dffffff7ffffdff
  | 5, 13 => 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddffbd5404aa7ffafe87f333ab77fdbbfebcefffffffffd75febffffff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 79 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 79 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 750 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 750 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 750 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 750 then wireAt i else 0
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
  | 5 => 3
  | 6 => 48
  | 7 => 476
  | 8 => 306
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb7cfb4e155c57a3109d659ba
  | 6, 0 => 0xfacbde49ed265bcee4380105dea8297cd9ebdf16d91202ccd04c31a6c8a47e6cc62dd328c2cec4fac2c12d37c115d336babd3c41b25fde7cb1000555a3ca4d559bd9d0d69982db90979b95638d07e770862de14b850a029883e51be580cbdb75765f1c6a74272e4f71f9f20f716ab57d663350256510e4de645e16f4575116b1558eebe0487f2d4b462b8e123dd3f0113b3b3a7e37681ecc224aeefb1bd8e0cd1b9c0ed3164c41941605def3153f8b45130a4005121cf39f08812271017201ca
  | 7, 0 => 0x26cf67d326bde4b6254d36b0252993fe24e08d7224b2ba8120e55250202fec44202c095d1ec5cdd51e4bb9171dd37b561cd9d5571cadccc41ba3207c1a74c359195f3bea19352012181dad7917bf34b4175808f016fa6d0e16d9da4613f7d32513ecef1312f79db512344f221234443f1221086011ed677b0fd0eae90facef040fa26a3a0f3ad1d20f3385cf0db22c3a0d3721ed0cbe7aec0c7697f70c0222b40b9cd77b0a6e173a0a43a2c80988679109380fd40854c5ae080d9ecc079798d6077c0398074f5184061dbf0605d3068805576b58053151330508f76c04bc783902dd727602bc34270285c8da0283078001c1d4af00fe0bba00ddacaa005fcfe3
  | 7, 1 => 0x47f5327945f9c48844ea75fb449cab7f4424224d43f9addb43c02be141e1cfe0414c2a24410163bd4062af31403b100f40383abf3f69554e3e06d4c33da1925e3d7fd1de3d79f0be3c760c233c7351063b7ba0d23b6cdcb23b56b80b3ac8ab9f3a6750383a13611739c157c73926d0fb391d2efe36e9b4de36c340c7347febe2341521d833e5cd2932f97e8a32607e9c31e4291430fdb59830cc821c30166e862fab20bf2f2ce4cc2f24dae12e5e87332e51cea52e17c79a2dc2dfc42dc2b55f2d6bd8602d3c4e342c9af34c2be875e42ba14e5f2b6264c42b45ab802a9d14172a97ccdf2a7f57d22a7509e2296f7d682899f5ac27b71d74278a8ea827658a05
  | 7, 2 => 0x6a7398016a28a5d76971b3f868cf74db67bc2ba96770f1946769073666dbb40164f452d764e7d4c564c9de65643c4cfc640b0b2163e67dd563e0daa362ccf2c4625000bf5fc444005f58cc9f5f0aed525ef28c9d5e5e75555d8b50955d2738d75d2251fb5c35b7855bf685265b956cea5b5bdba75b2597be5ac5551e5aa9b19958ff5b215801c42a57c55113577cac4657725e5657070c4f56d2ddef566cd1dc55cf1240542b245f53f4d42851b27c0b508cb8124ff417044f794c924f3dc68f4f2eb7bd4ddd2f934dcababa4c999c884c76b6584b453a6c4a4638e34a3fadf24a1cc89e4982a83a495d7fa149597aea4958754d48eba98648d1af4748a074f0
  | 7, 3 => 0x89a81592899abba3897912928955c375893e637788f3d1a288652c9a882df26787e64047868e905285966c7e85820d04854bebae85325e86846045eb842ce8478422344c83ff06fb83d55b4e83b5fb248338b34d8320314982bdd06b82af60f1827fdacf81f9df878114bdd5807d561d800163fe7f7740317f1ebabe7f16c98d7ed72b9e7e1a41d17e09bf007ddf8e827d95f3627d3698b97cea26557c35fc257b694c667b256e8a7aa4048c7a7d515179f6d08478d1f4b478273e627780c70b775bb92976d780d67655c9c1750cc31e744b2fc673998dbf72d33a11722f1a606f11c6f56e872d706def1a866d9071996d25bd346cf6ca2c6bfb4b7e6af39715
  | 7, 4 => 0xa84c7657a7d3d57ba7a52599a6076445a5b70c88a4bc5e18a4a9a228a49e2640a46037bda408e3d7a30438a1a294f7bea257c8cfa1661936a13bc272a11191f4a0d8e4b19fd08e859fabd1cf9ee8402f9ed902429e9ddfd89d94ea5e9d693aad9d5db0269d5503c29d3f32d69cf576d99c663a479c542b6c9a9a9c9d9a5a1d339a53094c99e8769b98d1428798b731ef97b68f5e97acbdb196dbb838960e62e595dcf3a895ac9039940676a093a36a9b9041c92b901edd428ff1716e8f599bbe8eec82708ed7b53c8e2cdb3d8de12f728da4a5348da15e9c8d31ab898d03730c8cd57b3f8c6299ca8c5bedf68b09eb378a6c67b38a543bd989ba255089aeb170
  | 7, 5 => 0xcdb5eb8acd97494dcd221a8cccf611f9cc9ad5aecbcd89eecbc0b069cb034330c8755623c8677298c7ac598cc62dc337c579d2b2c47e605ac45af3f8c1e6d52bc16ff612c11c134cc07bc497c03691f8bfee87bcbf6e1062bdb64b1ebd482c64bd3a3532bb8d5eefbade83e6b966b376b9094b65b8e23f5db7dc52c9b7ae08a2b7a087e6b7599c14b67cc0c3b678c9cab6223002b5f12616b5c738d6b5c72fceb44b4698b398956eb38e477eb2de4f3db2ab3aa7b2a1d77eb28eac9cb2547671b17be717b14d27d4b03607c1affadb47af18598aaf12edf9aec2a81daeb15ffcae42d19aac52b293ac013418abc7603faac1d3c5a9c4022ca9430d46a86b7947
  | 7, 6 => 0xf23ccafbf16413b5f0efa983f0c94cbff0befecff0af8180efc8a02fefb97255ec3446d8eb7388ebeb693e5beb5b6847eb31f22aead7139aeab87239ea86bbddea6f674ae9c7d1f7e804970ae772088ce5fdd998e51bf545e4cb9d88e42b15fce406020be2646d41e24db8d6e24d3f82e1ed1569e182da1be13c4d92e123dac1e11b01c6e0316550dfcc4edcdf5e8ecfdd8c6fafdc48edbadc3ecb7bdbb82133db89aee9db640746db126aabdaf1cd85dac79d07da208f12d9b7986dd972d370d7eff94dd7c9d0fdd7b78622d7377236d6fc854ad53a5323d4faffb6d4b67c09d4a27a0dd466244cd409145fd271b2e9d1f036bad16c9a71cfb91ec9cdd1fc9c
  | 7, 7 => 0xffd52eb8fef5b678fed01455fe7a9e70fe2600bafd3b8b21fcef2995fcd4e632fbc1fe0ffb97cd91fb762a92fb48ea22fa98be21f9a492cff8e73652f8181159f72cb833f7168a5cf6e9a8adf5aa601df55246cef53ae9b1f4d944e9f4a87c20f3cf99bdf35e7998f31cbe89f2fc3cbb
  | 8, 0 => 0x343d60ba32f7a62631cd2cc231a908832f2a78582e4d59812dbc729b2d8692982aa02e0c2a709c152a2e847a29c1469029bd37e2298a64c928775138281f5435264ef7d7254a64ef24ebbc022406283b2337f35b20fe59dd1f3737ef1cca14431c4f9d401aea0a4d1795e89716bebe4f15d5932113a0aeff13753dcd11f56dd8113370610fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebc67fb0dd52f760dcb36fc0c773f860c0d30c80a39349c0a332f5109d68ccf09cffd8209b19a3508f35af2089092cb0833f08107c4f17b074f616d074f5184069910f8068a0226053879fc04d9263802aad2c5025d084f02364b0c00e490f200e34df100ddf2a3
  | 8, 1 => 0x632cf898628e8b8f61ea5a3f615fcb71611f4c95610435b360e28372606bdc575f0aed525f0070025efc72495df503545d9313835c4f4d0e5b642e405a718fc2586cdc5d582c6ced57071c3855ca6f1f547a381d53a138d55146eedb4ddd2f934b8bd0864b68370a4afeb5044979bcf2493fdda948729a874732c7a146710d20465f83814518904744bce07c43ef3faf43baff444319324342a96605426ce24241ce8a674127055141063c87404f1c0b3f2081f13ef803273dd5d1c13d79f0be3d4653de3cecc7523caadeff3c5a87423b26574a3a93fdb638e13390386f3fd6378e462f375cae6736b8da2f3674907335758c3a353ad8eb351a71ab34fa3e95
  | 8, 2 => 0x96d0746a95cf9faa95a5e40293ed392e93676f2d92e93b1e9222e770913f15cc90bdf7528ed83cbc8e6174548dbb17a38d4cfa1f8c564a1f8bbd1c568b44b64e878bfb7786ca8c49847d64f584515c6283f51b85800163fe7fd0a08c7f3218677e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5139427b9511f57b06891278cb407b77e7dc9d77cb5356769239d87583527674c2d76b74b531aa73f5bfea735d925172973ea3722f1a6071d9b716716e180b70c409cc706ee5426ff842d26fdeeb236db13d6a6d9071996aa615616a64da186a49ed7c696c7d4d687be4eb670c27f96673a3f3658d4dec653f837664fe0ced64bf703963e0daa36379968f
  | 8, 3 => 0xd3803890d3360f72d2ef6187d2cc32a8d292fa8ed12c9509cf2bfc21cd221a8ccd087d4bccf611f9cbf8a2e1cbf453a8cbc2a3a1cb4cccc0caff024acad798a1cacc134fc7b2b977c6961c3bc401c7bcc28895cfc2838668c23db30dc1c961a3c1a17268bf932072bf203be4beaa9bedbe46a967be137c31bd803bb0bcb2b5c1bbe65413bb57e24fb91bb9acb8d96746b87c35b6b6074455b4bc9425b3f98d29b2f317fab1c03c6dafb0ccd5af18598aaec60e88ade1302bad5b52d7ad2b887fac03c689ab80dad7ab24231eaa179779a854886da8249728a7d6ccb2a58c2264a390573ea31aba40a11191f49ea809f79e2ebeaa9d88b8ae9c2db8489980045f
  | 8, 4 => 0xff4ee851fbb07c3ffba4bd59fb97cd91fb7f6cb6fb443382fad91c3efa8ae9a3f9cf5244f98822def7965a78f6b1a46cf60d202bf4d53b27f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f110d2ecf0787967ed407379eb937f53ea52f08fe7484ecae6c5ad87e682d354e5b9d19ce4f1973be2b31bb3e1daa23be18cd7c5e052c65fdfb9ecf3df752a01dd4e61d9dccf8335dbe4cf51db8df0b5dac79d07da3e4308d9ce1a0cd8a178c2d85ec19bd70629ebd6d9413cd6d774dfd58cc4afd4faffb6
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4a0800000005040000000042000000054100000006a08000000450400000001c20000000161000000080080000000484000000180200000000610000000420800000020440000000000000045094200002282a10000094350800002a1a840000450d4200001b040900000d4250800004090840000250142000000000000800d4150800008c10240000650812000000028080c7081210c0108ca102600dc20484300
  | 1 => 0xa100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2040
  | 6, 0 => 0x4061cf0c70ce0c534c0cb28a0c62460c81c30c41861440c3
  | 6, 1 => 0xc33030c52c32c70c3307107
  | 7, 0 => 0x6d16916511c74585d65954475114c74d31d11c71d21d1447
  | 7, 1 => 0x45d5071c74474531d11c77074d46c71da1c71d1447447447
  | 7, 2 => 0x1d12874471c745d8204471d15c77161d87601dd7de1c7451
  | 7, 3 => 0x7c76116171de45c61c5cc1d64512dc45f1c77914516d11d9
  | 7, 4 => 0x4475dd7c745e1da4471c71d981144745f45e4541c76d861c
  | 7, 5 => 0x1db55c4475476075da1c74511d14511d11d11d14c7807447
  | 7, 6 => 0x4511d11d17071c31c71c71db1d36c71db6d16c75911d11c7
  | 7, 7 => 0x4531d14591115207511d94474545075071dd1d14474544c7
  | 7, 8 => 0x1d11c75511c71d345b80781f44745a5591c745d1c7447651
  | 7, 9 => 0x1c759861c1c71d46c71d21d11db1d16871d178345c698593
  | 7, 10 => 0x4514d91d91c71c77d61e01d11d151145175a1d61df7991d6
  | 7, 11 => 0x1c745119745b5985d11dc8074877511c74471c7687497447
  | 7, 12 => 0x1c74471c74474514474586c71d11c71c745b59b1db1d51c7
  | 7, 13 => 0x54745d7e01de4471d11d91d91474471d45141d51d1711459
  | 7, 14 => 0x5911de1c74511d14517071c31db1c78071e04531c7
  | 8, 0 => 0x1c74474591d11d81c71c74474471d11d16604477511d1454
  | 8, 1 => 0x1d14475d14514566d91d11d11d64541c74516111d145b447
  | 8, 2 => 0x1d14474514471c74591d14511c74516d41d11d11d1451451
  | 8, 3 => 0x7511c764745145645f4515114511d18116515076d11d61c7
  | 8, 4 => 0x48744745e1c71c745b1d11d6447451691811811751447451
  | 8, 5 => 0x4511c71d14477474474514471d14511d1598451447607451
  | 8, 6 => 0x5071c71c74514511d145b45181b1c761d4511d14474471d1
  | 8, 7 => 0x1d14474478111d11c745d4514474591d11d86474515111d3
  | 8, 8 => 0x75145b1c744744781859d4565511d14514544511d1447451
  | 8, 9 => 0x1c74516111c71c77201d1451447
  | 9, 0 => 0x11451451451
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 348 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1710 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1696 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1710 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)))))) (range_split (range_split (range_split (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264))))) (range_split (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)))) (range_split (range_split (range_split z7_1488 (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584))) (range_split (range_split z7_1600 (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696)))))))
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
private theorem z8_976 : ∀ i, 976 ≤ i → i < 989 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 976 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 989 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480))))) (range_split (range_split (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592))) (range_split (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)))) (range_split (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))) (range_split (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912)) (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340017235337030673698849770765610385408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [16, 12]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113394__k11_aux

theorem PEqualNP.Outside.V_meta_113394__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340017235337030673698849770765610385408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340017235337030673698849770765610385408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113394__k11_aux.upper, PEqualNP.Outside.V_meta_113394__k11_aux.lower⟩
