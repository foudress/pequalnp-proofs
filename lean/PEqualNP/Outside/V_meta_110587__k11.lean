import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110587__k11_aux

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

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfca0a8a0f0800000cc00000000000000fca0a8a0f0800000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_127
def pairsG : List (Nat × Nat) := [(23, 87), (26, 58), (27, 59), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (39, 103), (42, 58), (43, 59), (43, 107), (45, 109), (46, 62), (47, 63), (47, 111), (50, 58), (51, 59), (53, 117), (54, 62), (55, 63), (55, 119), (56, 58), (57, 59), (60, 62), (60, 124), (61, 63), (61, 125), (69, 101), (71, 87), (71, 103), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (79, 95), (79, 111), (83, 87), (84, 92), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (88, 92), (89, 93), (90, 94), (90, 122), (91, 95), (91, 123), (97, 101), (99, 103), (99, 107), (100, 101), (102, 103), (105, 107), (105, 109), (106, 107), (106, 122), (108, 109), (108, 124), (110, 111), (110, 126), (113, 117), (114, 122), (115, 119), (115, 123), (116, 117), (116, 124), (118, 119), (118, 126), (120, 122), (120, 124), (121, 123), (121, 125)]
def r1sG : List Nat := [23, 26, 27, 28, 29, 30, 30, 31, 31, 37, 39, 42, 43, 43, 45, 46, 47, 47, 50, 51, 53, 54, 55, 55, 56, 57, 60, 60, 61, 61, 69, 71, 71, 75, 76, 77, 77, 78, 79, 79, 83, 84, 85, 85, 85, 86, 86, 88, 89, 90, 90, 91, 91, 97, 99, 99, 100, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 114, 115, 115, 116, 116, 118, 118, 120, 120, 121, 121]
def r2sG : List Nat := [87, 58, 59, 92, 93, 62, 94, 63, 95, 101, 103, 58, 59, 107, 109, 62, 63, 111, 58, 59, 117, 62, 63, 119, 58, 59, 62, 124, 63, 125, 101, 87, 103, 107, 92, 93, 109, 94, 95, 111, 87, 92, 87, 93, 117, 87, 94, 92, 93, 94, 122, 95, 123, 101, 103, 107, 101, 103, 107, 109, 107, 122, 109, 124, 111, 126, 117, 122, 119, 123, 117, 124, 119, 126, 122, 124, 123, 125]
def mpG : Nat := 0x3fffffffffffffffffff
def pool6G : List Nat := [126784673372005, 67307864284218, 130083526621783, 121080218204764, 93851366472279, 130135150115420, 33493587158330, 66100978476346, 87063808195173, 51811522928186, 129876445444700, 133536259988538, 86995358136924, 93592661801559, 66478935988026, 84925183638108, 47396296154170, 116936110728506, 126836111924282, 47671174585402]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 527
  | 7 => 2156
  | 8 => 1295
  | 9 => 59
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbfb3743d29b6563c0c977978bb94aef780668376b637f8c57f510d94f8c1f3d3dc4f7bf23c27a52
  | 6, 0 => 0x1a6e07ac19d9a76117f6bf5a174b84a716db661a15cf6dc51526ca511522bb4614e6531a14820ea5146f783c1466fab3133958aa12f62ab611cc76e71063eb92105e05fb0fc4560a0f16fb550ef099bb0eb459e70e7b485b0e0b6ae90de591430db140450d9ca19b0d342cc50d2cac9c0cf95e9b0c7c13100b3571a80af631a70a47b24c0a2f024c09d210e409a901a908f0e77008a7d90a089300d20863b3ff060e38ae056b02d1053e0d32053943f804ee6d6704d3840004becb9e047c4d100453b61d043697fc03eb20ac03d4630903737486036978fc028bc9ad025cd53201e321f501e21a6a01c6b55201b1e652018581f7015eddd10049635f003fdc58
  | 6, 1 => 0x32eb653832d31c1732092c6831ba953b3176536d31186d5030d6b87e3081ff09303c4594302f142f2fcde7472edb702f2db4c5652db2f07e2d853f312d6f445b2c81572b2c6866752c5aabf92c3a63882c24cc652c14dabd2c0753bf2bb6675a2a2c95cd2a0ba35229a60fd02913112a28f719bf28b2438927e6ecb427a23b67275e69d9270efaa726ac2c2a267411a22643838f25d6a92c2533e1c924d2b392232f8d6f22c319ec229f3d3822812b72227a9089225ba2a721fe232b21f4776621b7d72221a0fda31fb3b0161f8dc9211f8bd9191efab7561ea0af631e5d26631e1d87bd1d03ee5e1c8bfb3f1c1ed71c1b1b87f51aec4bc31ae99eef1ad744da
  | 6, 2 => 0x591270ca58c5c8905675dffc55f1f0d755bee39955928f7753f487a252c8372852b0f2df522f3092521d2ec452161bb950fee1514f1e886e4e3dff634d9787324d6f05194cbca7e64c861e9f4c38c7154b90a4104b014fe94a722e714a219f004a19fc0a490631db48e83b8f48ca65e046d9b8fa4632a3d14605f82944ca1fd9445c918a44582335442f1a9044293fd14427f900441ee503441b9c8443781d0c4321c41e42d270864248b14b406b17813fda365d3f7eeaf13ebd7d0f3e0c10933cc953333c82c7143c13f3cf3b8820f93b6307fc3af34b233aa73e033aa615583a9ff14c398b75f938d3f975386e5ce63826521337f5fb6e3794270f3701c371
  | 6, 3 => 0x7bc06bbb7b9cbecc7a84f5d479a62dab799001c5789afcba7825dddd77661a507743ac4076b616c6763627647578bc9c756cf2637526b2bf746ef1d0741a191f72b6c87b72a5db9972a32b9a7009635a6ffd165c6ff153226f1c74b16efc45226af59de36abd9c4c69efa3fe694126cd6807925567d056d067b8556c665bf373664343a165c0bd2a645b737064413ea863edb8bc63886480636591d66359fafe628b6c5f61ac260a60ed2556601ca6ff5fd357a15ec0473e5e6c68e65e4f72a25e4e5a3f5e0cd01e5dc37fc75d3febd55cb52d155ca5c0405c94635f5c59d1a25be667b05ac4b2d55ab6fbef59fab1cb59e3d0d5598ee60f5960bc74594311d4
  | 6, 4 => 0x9883e46d986aa80097459e0d96e0907b96847bca9572c48a9444500c9336e21e932045c792a1684a91983f6d915a94a690caf563907e80cf9000d79c8ff186a98f9388cc8ee7483f8ea54e588dddcce38cf978fa8cdb9e198cc716888c9852738c0c55848bfbc27e8bdb09aa8b72df238afb9ac28aef07ec8a2d2f768a2595e5893c7ca18938ce0b890e09fe881a89a08812b04086743d728560612a853bfdba85002f4984e7339283f7812983a85b9983970b538364d1738253d98081924a24818f2e7b8156291e805a86237fbbb6917f85a2127f54d1e87ebb9ab77eab1caf7e84ab987e2829e67df6001d7dd0587a7d9979eb7cbf41307c1e34a67bdc8730
  | 6, 5 => 0xbae45e2fba1a5619b9da2dcdb9d4a060b96108cfb912dad6b8669a49b8540feeb798594bb779322cb6b0c820b647d1f8b5e0c637b588bfa5b528f8a2b37d4853b36cc8c7b2b15729b2a1c493b2536edab21a17efb2119153b1f8874db1c02771b1a72306b0e4376bae5b9d01adf4fb33adec8117ad8c783fad41e246ad32ac59acb27933aabd16e8aa7c6da0a7f283d3a6fb72b0a6cbdd97a609dcfca5e5bc24a5c85307a56705e8a54b862da51b947fa51222cda31f8dcaa259af90a2116dd2a1d4e98fa179209ea15280b49ea777ba9e5a1db69dcc4c049db53b569d696e769d0b7e099cd97ddd9bda2ff19b58a68b9aa0f1cd9a7a8e139921a36e98cb6aaf
  | 6, 6 => 0xd4507a48d1ba6c99d12d4ba0d0cb71d3d0be1fd9cffbf54bcf9fc8e7cf8ef8eccc2866c7cbf087c8cbdd043fcbb9cd70cbb6b6a9cba6c32dcba31f8dcb9e115dcb63cd2acb10537ecab14746c9f7cdd9c9d0441ac9439cb4c8a47e6cc8350e0cc7a68f38c72fd3ffc7298ce4c6fb670bc6b7628dc642bd35c5cf0c20c53009ffc4d532f8c44f7585c4230397c405e489c4009e3ec3ed6cd1c339bef9c30401abc25c8769c24462fac239ceefc18e893ec11ed75ac0d01087c067cfb8c05e5473c001035dbf5f408abf446e33bf2e0c2ebf191d62bf07d374be9224f4be8c5f4fbe7bd5f6be74452dbe5d2826be22496abddce81ebd4fa6e4bc973a9bbbdce0ba
  | 6, 7 => 0xf91fda69f90254f7f8a87676f88896c8f877567af83c9a30f7c7bbf0f74b0d6af68f2941f5d78a13f5800dd2f52b4202f4f87a3ff490ecd5f28e9d7df185ecf7f113fff8efc378a5ef4c1a07ed064c9fea946691e9acfcdae9a04cdde9588eede94cf9bbe9227fc9e90584c5e8dffbfae7ac0757e74f12ace704dad0e6d57e53e6c9c847e69a245be508611de4363f23e34217c4e3157cc8e0917636e07a24c8e06711b4e05e00b4e05d2cebe050451bdf4548b4df22c634dedcfa7cde249d5dddfa1be2dd2e6f6bdc820f03dc7ed153dbcbd794da510100d9ee5505d796d84ad6e1423dd6aa7f50d690940ed5a8caf8d59a1703d57c26fed5435a9ad495e2ab
  | 6, 8 => 0xffb3482eff68ba9efed3f6a6fe864498fda41b92fd92e634fcab6fd9fc8ff7dbfc6a33fefacd380efa9a7e07fa805e35fa6ec456f97cb0bbf95f3d33
  | 7, 0 => 0x72f7f9a072b8fbc06f32c2d06eb86ba06e6a5af06d3b6a906cb4f90068504fc06702c4b064302cb0630f1ee060a6a3f06088b0005bbb0bd05af99e505adbcb6059949cc059368410587632c05754716056dfa5f0562d82e05521b86054b7f560534e27e052a474c0508f76c04efe59204c274a204bc7839048b09aa045ad59204597f0c0456ab73045327870409a9b203ab2eb5039d8bc8037b8987037872b203652a7203214ee002f6ee5302df34f902dd727602d6b59702cd2a1102c3a51a02af43b60285c8da026b0ef8021850cc01e097d801d9bbc601c0a2e7014b17eb0145ee0800e3454100ddacaa00bd3370007d0a5f006a4c53002bd6910026efe0
  | 7, 1 => 0xe53a81e0e46261f0e18e35e0e150fb00d69f8b30d1cb5990d16ba5e0cff68d80cd582ae0c7697f70c51f0e90c50b1400bfe21200bfd43840bda75390b802fe30b7efc6a0b4e86960b39e2650b37ca880b20270b0b1c73410af3449f0ae8361f0ac65b250a91bd830a8c95a10a6e173a0a6cb8d80a5779500a4627ff0a43a2c80a35e04f0a15f3e709ec861709e8b8d709d1cbb009c7034909a901a9098f4acd098bc15f0983d0930978792d0975d7d209418602093c1ffd09380fd409248e70091f22d8091783d608ff05a508c240fe08b20ca8089a90f10891d3ec085814c60819a56c080ed2800809e3df07c4f17b07b3f6a5079798d6076ca8b50750d027
  | 7, 2 => 0x1706d02816fee69616db87d516d9da46168c80331677a176166030cc165ad6cc163a7bea161db57d160187df15ff762c15e7beba15e1007b15c96317155cd5bf15568145152e33751528cfd31524509814e9bf2214cb53df14a27132148bcc92146ac20b1451c20913fb9da313db80c413cca60e13b644a213a9910b137d159a13525e14130cb9c812c994d312a986431268587c12373fbc12344f22122f385d1224450012210860121ffd3e120d0f3e11ed677b11b81b06119b4df5118dea881167acd0114521371129b4bb1100ace410ffcc9c10fa400110c2f505102d253b1028bc6b101d8e9e1019c3b40fdc72e50fd0eae90fa5401f0f6db17e0f3ad1d2
  | 7, 3 => 0x1df2033f1dd37b561dd253aa1dcbd4a91d9e8e0a1d3c2d0e1d1043301cf51ab41ceb37d71cbc460c1caf01861cadccc41c9b82401c71e4881c1b4f211c0f84c21bf5e1041be51b771bd7173a1bbca6341bb5f8361ba8c3501b8f0c481b56186d1b02b2151aefe2661ad32a771abab8251aa030a61a8af6b41a7a907b1a7a4d4019f6988819dea58d19cc335119a37236195f3bea195e111b195bc1fb193520121931313f1910df2a190d62d6190c087619011df918c41f8318c30b6f18a97400188ddd571883f6f618780cfb1874ded0184d54f61838238b1827dd851815c0da17efa3aa17c643f817bf34b4179f56e01776e90c175808f0173e0bcc1720c066
  | 7, 4 => 0x246cacb82460eddc2457c97324115f1d23f4142323eeb04a23daaaca23d66c0123981680237cdf752355f387233bb58923283cb8231151c222ee679722b6e41b229f3d38228d49a2227764612268e1c4220049b521e3245121af3d4421aab8b8219441182192358f21833ea121811b9d2174f911213bcf58211c5a1e20e5525020d7c66920d44a1520cd6dc520ae554020a9d5a320a3afea2095c482208f24a3208cfc25208cecac2086e9f0207ba2a3206a95232064ef8c205f05c3205b4efb201b7f3d2014f6c6200418632003596b1ff036351fd811c61f5c86281f3b29621ed7b4ba1ec922211ec5cdd51ebd8a761ebb6f221e8d3ab91e4bb9171df8bd82
  | 7, 5 => 0x2b8c9e672b895bc02b6264c42b57f9062b30777a2aeab0122ae9ebb22ae907422adb17f52aafe87f2aaf75172a9d14172a994cca2a6230c02a5c92ff2a2fc9032a11350a29ffda8d29f7b27f29e3487529cea10f29bbf25329aa0b90293a71f92931c02929018c1128f77bf628e9e73f28e7344628c747de28ab0abf28a985ec2894550428727a44283e128927cddfab27b71d74279ef905278b7ca52763609f274327e327240e7a26cf67d326bde4b626668a43265d76572650a4c82604191425fd383725fbf88525c8bcd825b8ea7e259602d12592bbe8258e4f9925615580254d36b0253a3e04252e773f251ff9a024a7126b24a1ae6b248f15d7247d0fd3
  | 7, 6 => 0x32b0d2f132865e7f328181fc327e91ab327dfa053269850132607e9c31e4291431d1dc0f31cb1f3231448df0311bb38730fdb59830f8a76830e893b330cc821c30c1874830be633530773b9f307563bc305d900f30166e86300855542fcde7472fab20bf2fa440a72fa1bc442f9746aa2f8cd8d72f89bf642f4f3ae72f3605002f2ce4cc2f0fa6db2ec3067e2ea2529b2e93880f2e51cea52e50538c2e44bd4a2e30869a2e2d98992df7d7e62dcef4e22dc2dfc42db8c1c32d920e5c2d8fa4172d6bd8602d3c4e342d2626e52d057fd42d0125432cd3970b2ccc85b82cc851652cc663a72c5edd722c24cc652c0bc31d2bc41b672bbb2e692bb7946e2ba14e5f
  | 7, 7 => 0x3bdd40a63bbfd1513b8dcaae3b56b80b3b54e5a03b0067963af7f12a3ac21e373abf5c353a6dfa2b3a3fb75d3a15bdcf3a12801f3a0ddb3939db945139cae2fd39ab11f43976a0a9395d73d239529d45393eacb73927368d390fc926390150a338e30f1d3881aa1c386169bc37f5fb6e376df1b9373c43c537235dc336e9b4de36d70d0736c2c61036ae2358366f70bd3652973f361b784d35d2ac5935ab76f53582d5673547af68352a87163523bd5134b1ebf2349c32e334936cf7347febe2347ab70e3447f7b2343e2e1c3422af8e34169700341521d833da23ca33a8f1dc33a2557d33600ae4335a973e3334c96333215d3933153461330fd5ca32f7a626
  | 7, 8 => 0x44f1bd3d44e89d0944bd016e44a77520446036eb445e0ad8445677d744046dfa43c02be14361a93f434e2aa4431a005942dff14742aa1d8c428ebcaa428bfec142890576424d1e51422a4e4242281bed421dfd19420d370441dca50e41c9edef4128b85840f555e240ec2fb740e73732407c8821406ff8b6406732c94062af314043898640383abf3fdd1e233f66c3a93f61959f3f34d8f83f0ca2f23edc7b9e3e9a097c3e54bf813e4b1ee13e2525023e02b9c43dfa455a3df27d9e3df1af803dcb41623dc024353dbcd7213dab0aa53da1925e3d8a41553d7fd1de3d79f0be3d6d90453d0b30453c7aba583c799cf33c763adf3c5a87423c1464d73c0f2515
  | 7, 9 => 0x4e4f973e4e3dff634e3b135b4e04f6154deb8f024ddd2f934d9881ef4d745a754d5727714cf0e27f4cdeec904cd089404cbe08404cafc42b4ca055284c83a5fa4c76b6584c5d378e4c574a4d4c30b8a94be803844bdef1464bd606374bb054c54b96cca04b8939094b49022a4afbefe14abd17144a77870c4a4e736549ddea4d49dd75b7498c6bec4982a83a496f69e7495d7fa1494dc8ea493c1125491384b748eba98648d1af4748a6f85548a074f0485aadf0484b38dc48471d16483e998a47fd916947f4ffc14740aba64735c42a46ec3db946ccef2a468e74ce46163cbf4606bc5345ec0c414598f8e745553f884552fee7454340524537fad1452921ef
  | 7, 10 => 0x57105f8756fee7b256eea04656cf2e8f56b5173b56b3e7e056b38935568b717456522feb563cbfc7560b054655eca32755e8acb955e5f96d55cf124055c9a3d555c64ec05596417f555b6abc54ff35225497707f549072755476faa35462dc16545534be5442c475543448ec5428944e5422d80d5410e65d5406d71e53fe502253f4d42853efab4753e2c52953b74a9a52e892b352bef0ce529eb812529265b7521d2ec4521cd35f5205269551e58c5251bceae651b27c0b51a7b9e0516870d55165e34b5143c95d5141d9ee508cb81250833f63505711a45025c54b50145d9c500991ba4fd735c54fce385c4fbc7e0b4f794c924f3dc68f4f0792e54ebea1d9
  | 7, 11 => 0x5dd1ec855dc433835d9d998a5d8b50955d81b6995d448e255d343a3d5d2a089a5d2738d75d239d705d2251fb5cbea7345ca815a85c8581a55c7829765c6f06355c4423e25c19f3645c09abb45bf685265bf3cfaa5be9bf4c5bcfa0de5bc1c96e5b73dee65b5bdba75b37ca5e5b2f385c5b1254ce5b004d7a5acee0af5acaf7bb5ac4b2d55aa9b1995a85d80d5a6aa0d55a659f515a5fb7ae5a3f1ea55a25d2055a1bef285a04736659fde2ca59c7dc1a59b96e7759b50b9859b2f5d359775ad45973576b593f69f9593190ac5908c12d58ff5b2158faeede58b8e62658abd5f6588dd5fc585f81d5583bc2695821f3d657efe95c57896fd05783654a577cac46
  | 7, 12 => 0x6524d4b464e7d4c564e4a61b64cfb05664b2fce364aa0441647e4f7464719c73640dc39c640b0b216401096263ede77363e67dd563e0daa363d7187c63d279b563b3586e639973c2638280e96351ed806351347a630a18df62feb19d62ed7c3f62e9a1cf62d1bbfe62ccf2c462c734b962c3733962822e596248593a6236c44d6213a72061ff71a661c56d4a61c4ca09615284dd6145a5536107235260fd27c860ad96c660a0d1de60768f296075211c6013efa75feac0205fe8db155fd6473d5fc444005fbf91bb5fbd65735f57bf115f13bdfb5ef28c9d5e7a70745e542e935e21f32a5e087dba5e0501665dfd2e695dfc1d035ddd22a35ddd122b5dd98a34
  | 7, 13 => 0x6da735336d9071996d80e6b96d3864836cf2dada6cf2899a6cec92016cdbb1916ca2f2a26c8a5b1b6c8448876c4729b16c15e9156c0ef7276bfb4b7e6bdbbe3f6bc734426ba464f66ba236766b9f19b56b7f01cc6b7def1f6b47c2456b34f9f16b181bb96b12ba756af397156ac05b686a71bd546a5d6d8d6a31dc946a09992e6a061bbb69d17f0b6983752669026d6f68cf74db68c9207468afb5526889e0736880bd9d686eb7e967dfa94067ade740679e9220679d2e7c679287cf678286006770f1946769073667608054673f4c2866fc9b3866fc8cd366e948406681268166680d96664343a16602c52a66028f3c65f834e665a3f96a65a07173653b971b
  | 7, 14 => 0x754a76b374ffc07c74ae44da7480cfe87473effc74738401746f70fc746f14e6746eb095744b2fc6743ee0ce73f94fba73f4cb4673a2ad4573a0b25f736600f473631c917318b35073042b9072edbd6672e38dfd72cc7d5d72c5d43972bce2ca72ba791d72b66a12727fd650725cb801722f1a6071cd02fa71b922287199e6aa715367b170f0696570c409cc709007b3708f8134708c04e0706a167b70509656703d20ac703a5e9770303bef6ff2bae76feafa706fe18a426fe02be06fc74e8e6fb99b076f0d31046ed9ebf36eb8d1a76e93a4626e8a97e06e7d88a06e7d7d3d6e6c0d696e295eb96e21c6c16e1219f96e026f156def1a866de78ef06dc9ac69
  | 7, 15 => 0x7b72c8097b6994847b6057077b4e07a07b3f20127b35e3317b35cfc17b31f1ee7b2df68d7b2246947b205a2c7a9af9cf7a7d51517a2cbe5179f6d08479f31e1879e783ce79c3a8c579a807f87996a38a796f10ab7959983a795538f87929a6147911f3f07907e91678cfeaa478c5d11c78c5b32378af36c178975718787d4dbb7872e179786ac26e783271b1782b5af078273e627802883377f5cd5477dab3ce77d0a0647791103577808246776d562d7756b3d077552b707713c9a177015d9076f2570576d780d676c387017694e9a7768628ac7654765275f169c575eb62dc75ba904a75b65fd375ae762f758df98c758401bd7570a5497567283f75517b82
  | 7, 16 => 0x831cc392830b170782c7909582bf179382af60f18294510b82688dbc8266625e82649a2082632a1a8248b828823ec0d781ab1ba0817ed133816145a2815d8ac98159c9f08146080f8142ead88141899c80b0623380980f6f8096d1e380761e008031dae5800163fe7fefb15a7fbab30d7fb9bcc77fb32b7e7f7740317f34ac6f7f1ebabe7f16c98d7f0d5c5f7f0181c57eea365f7ee2ae6c7ebd748f7e36f1407e1cc0b37e09bf007e0913087ddf8e827dd0fff87dc6b32f7d7f39fa7d6d98b07d65569f7d4c2e8a7d475ee27d2177ed7d0061bb7cfd474b7cea26557caee35a7c8e66227c35fc257bfd909a7bf5e21c7be6b32d7bd4fcb57b92d5907b756241
  | 7, 17 => 0x89d827e989aeb17089a8159289a4f14a898c180c89602e078955c375895177728949df098923114b890870db88f0527d88dc4f8288d88a2d88aaf131887a3a628850a225884a06e78822531b880cee8687f8a54687ef607b87e6404787df43fd87bd0df2876543ae875bae1686cc72ee86a6bff68698f625868e9052868ac88b8687d54986543c5d8647bd1d8645f25585fcbcd385f34bf985ad787d858d57f8857a9b808576cc73856331c085325e8685108a2884e66f2484a2a9738496e31e848f9194847892e4846045eb84554d61842ce847841b59318415ca2183e9d2f583d55b4e83bdb7d783b5fb2483b3d10983b1fbbd8395fa12836a57f883420aeb
  | 7, 18 => 0x9113a2ba9110fd659110daea90fb7e4b90faa97290f0952e90e9361a90e37b6190b04703907f14049066cae39035c38c901edd428ff1716e8fd706108fb907c08fa33c0b8f9cdb348f8fa83c8f4736618f212ce38f156fc48eef412e8ee01d118ebddac68eac1c1c8e6aeefe8e51afca8e4a8ecf8e40b9f28e112fb38e0bc07a8df3f5888dc931fe8db185918da15e9c8d6a1a8a8d6196138d5a122c8d44168d8d32f1478d31ab898d2a907c8d126c0d8cd964bb8cd771678cd699228cc716888c5bedf68c5933248c384a368bee0bd78b70ab3f8b313f378b2c5d868afb01f28ae40bd28ace89978ac43c358a98c17e8a6c67b38a344baf8a05941789fc1541
  | 7, 19 => 0x9964da9a993a6305991a769d98f6b6c898b731ef9886f9ef988348d298825a899879715f9845fb43981f8bc49805368397b68f5e97acbdb1979656a29751a6df97457b0a97332a1497047a5c97033c9d96ec295d96dbb83896908a20967f0342967128a0966c1a70965daa899655e634964be2b99631d63d961fefa295c5ea9c95a3c70c95738f3a95100f3094b5fc8c94b41c9b94b35c5a949cb6d3942d8cd393c53f13938c4e49937bc7e4933652cc9334d6a1932ff20c9303171f92cbdb9a928f3749928c61e99274984b92581d029254013c9248a4349240c04191e1bce691d10b0191c827d0919a97cf91945fd99176e29091499f6e9148ac6d913362cd
  | 7, 20 => 0xa13bc272a1147e11a11191f4a10bcbd8a0d8e4b1a0b572eaa0801229a0761805a0661f52a02cd5eda00816c69ffa87579fe853e09fdc60179f9ed0dc9f73db939f473ef19ef5815a9ee8402f9ec4ade49ebf4db09e7462ac9e57715f9e36c5729dede79d9dbfc3e49d94ea5e9d693aad9d65f69e9d2c109c9d1992669d1299bd9cf785229cf576d99cbee8b19cbc98229ca4ddc49ca0039b9c8253ef9c6c5b109c542b6c9c1303029bfd82819bab27c59b8fb2109b6c60a19b69b2ca9b680f909b14c1819b0985389b02a3d69af31c0a9a9a9c9d9a5d01ff9a5a1d339a552cae9a53094c9a1f04419a1ae87b9a1675e099f0740999d39a8b99a96ef69982f66d
  | 7, 21 => 0xa964a337a9430d46a93de178a92d2baba92d13a9a8d2b317a89574a1a894feb5a890d603a87a996ba8564541a852ecffa84c7657a82e5aaba82d0691a825fb50a80d0559a7fc787ea7a34756a7732e94a7501816a73b2015a7017182a6d67604a699e0a7a6971700a67bea5ba638dc61a627a157a616e4bfa610798ba5ecd2b1a5c85307a5c41861a5b70c88a5a23351a51f38f4a4d55030a4cde5cda4bc5e18a49e2640a46037bda454e127a450281ba44f2b4aa40dcb03a3c6529da39daa41a38c8de9a363877ba31f8dcaa2ed63c6a2d4b0bba2d128c4a29e7d11a257c8cfa23c6f93a20951b7a1dd5d1fa1d49452a1cdfa4aa1bba7cca1af4b50a17419bf
  | 7, 22 => 0xb0c7f7c4b0b93c27b096b845b08c44deb07dc9feb07afd16b06b73f1b05be5f4b044a1abb04180aab03607c1b0121dedaff01394afb0dd90afa095e0af7c2f46af607fceaf5c0aa0af489187af44ccefaf1f112caf18598aaf153b88aef18a41aec08c48aea20834ae92901dae72d09fae6a5bb7ae42d19aae322b3fae1cc239adf88a58adc0bf04ad89a750ad2b08e5ace62033acbd1471acb27933ac9d4b7eac986699ac91d90aac65e7a8ac5bd2c7ac52b293ac523555ac013418abe58abcabd1ae2faba17a17ab8d39dcab88b128ab5f7f49ab392a54ab2b35feab1a4f76aafa63baaaa6637baa5056b2aa1d5a1caa0b4670a9cc75e1a9c19100a999d69a
  | 7, 23 => 0xb9375b9fb9012b50b89a4bd5b864182bb84bc6d0b8364a28b7dc5233b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb7599c14b754e947b73af671b739b4d9b720f2d4b710088cb6d0dfbbb6b87180b6b45603b678c9cab659775cb6595b28b5f18713b5f12616b5e18f01b5c738d6b5c72fceb5a4d64fb55bb435b5582c3eb54488cab5422f97b50cda0bb4b13997b47ea17ab47b05edb461bf0cb45d2689b44b4698b413a0f0b4098ec8b398956eb350a29bb33b992bb2df2d80b2de4f3db2b73e45b2ab3aa7b28eac9cb2754e97b25789bbb2115aa0b1bad7c1b1abf6c4b1a72306b1935d20b18ec7dab17be717b14d27d4b12b8a76b123c7cdb0f0de3a
  | 7, 24 => 0xc1816788c17e92afc16ce0f6c1609695c15d3254c1275bc5c11c134cc0eda9cac0d01087c0c99b53c07bc497c05b6139c047c27ec038cd43c03691f8bffe1095bff94b15bff84702bfd91259bfc77b96bfc0ef26bfba1f23bfb78c9abf96f89dbf5f408abf5a0d45bf3fd4d6bf2e94b3bf16cc31bebb03bdbe8e421abe80d422be642babbe3316a8be31eb63bdc78934bdc054e3bda6d551bd816734bd67066dbd4fa6e4bd482c64bd1ec1ecbcf6d852bc8f75a7bc6cb3e9bc53f60abc4588b9bc2d3522bc2492bebbe2090bbbc864ccbbc3745abb70eca8bb3418a8bace1b3bba938564ba7e2584ba28122bba1a5619ba0ae387b9ff00ceb966b376b94cd0e8
  | 7, 25 => 0xc8975266c8894cafc8844109c861f688c860ef47c85ad082c81d73e1c80901c9c7ff40e8c7dde41ec7d6f5bac7bf2e41c7adb006c7a5d554c75912b0c74f970ac7383d11c72e71cbc6d4cfb4c6a3567dc67ed741c6745f39c671ebdfc647bb61c642bd35c639282cc6354925c62dc337c61e73d1c5d9fc4ec5c6048cc59b4121c57678aac56630fac55a2346c54c0438c5464492c53835d9c537b917c537b708c5321e52c506b13dc4a048c2c490a242c4843f77c45af3f8c4198dc8c3ede37cc3e25d53c3569fdbc3455f8dc3418c63c3246cf4c31dbbbfc313fc70c295c503c2931cfdc24e5a2fc227d23ec1ef4465c1e6d52bc18f8f05c18d666cc18604b2
  | 7, 26 => 0xd0d19668d0c77b1ed0af28cfd04e8caed045cd86d0328d07d02833bad0100f4bd00c5093cffbf54bcfcce651cfb91ec9cfa4cb5dcf4c4c6acf1ff9efcf1008b0cf03fb04cf007eb0cefcf6b9cee2caafceb9b6ddce860bb7ce85770ace2a00c4ce143b7dce0d0bd6cdd53e1bcdb5eb8acd97494dcd88a925cd886acdcd679067cd3d5fe9cd2dcdf1cd12eb77ccf611f9ccf20270ccb0237dcc88d239cc700e40cc669e25cc5c9d4fcc478247cbedf5bbcb82671bcb63cd2acb4f90f0cb48f4f9cb214f4fcb176c72cb10e67ecb03894ccac62a48ca9be243ca351ed0c9dbe0cfc99fac1cc9547c35c9544dabc952a32ec945605bc8c84686c8bc9a67c8b49109
  | 7, 27 => 0xd7494f29d739dc77d72e01d5d72631afd723b091d71006a7d70629ebd6ecf6dfd6e6c563d6cee20ad6bf8ec1d66a4724d666dba3d64c5e49d6377cd4d633f60ad6037abbd600ba5dd5fe0f03d582a74bd57c26fed5723b89d568b0f1d5669d3bd515bb5fd4f9c91cd4f474f5d4d75b0cd4a27a0dd4a25d6ad46da0e1d43ee6d4d436f57fd42dbc0fd40d082cd3e51f19d3bef083d3b1d570d3b13f3bd39c51fed3984e2ad375e21dd3628d8ed317b4a8d30e7a80d303e4a1d2c617f7d2bf91f9d2a0df49d275bea4d240b5b8d202a09cd1f036bad1d9204fd1ad1defd1a91410d17678aed16c9a71d168923cd1678818d130158dd119fa68d1154594d0f9b3c2
  | 7, 28 => 0xdda7b50cdda5e4b9dd85be9cdd455094dd2554b7dd1950dedcd3cf97dcc2863adcb90df8dc9f5b07dc3ecb7bdc3e8f5edc31a644dc198727dc185a64dbef145fdbbbd8b2dbb49797dba99926db8b9fa6db89aee9db8828b0db80ec10db78bcafdb73c42adb640746db57c61adb5596eadb2d59dedb2c0f0edb126aabdaeafa2fdae8fa02dac990b2daa84752da925f1dda706628da3ff864da208f12da115b0dd9fa87a1d9ee5505d9ec8cf9d9c5ebe6d9c529f5d9bea2ced972d370d969bdaed9541a87d92f797bd8d973fcd8c49050d8c02ba6d8b3a6c1d87b3bb6d85bfd9ed818a4a0d7e78839d7b762f6d7a28d68d79fc674d786c149d74fbb92d74b9fcc
  | 7, 29 => 0xe53c10bfe53bde67e52a800ee514bc35e4d7559fe4d3fea7e4cb9d88e48d0c5be485ba91e43165f4e3fe676ce3f6a68ee3d9d697e3cd5a8ae3ae8bf7e38016cee353018ae334383be2e25028e2a5312be2989782e293de15e270f368e22c6feae2279065e2225662e20325dde1ed1569e1e899f6e1a96f2de18cd325e164545be13de105e13c0a65e123dac1e11b01c6e0f8803fe0dd078ce0d92635e0943642e0466f40e02fe6a6e02ea024e0277a65e01c9ac7dff0c459dfdf8bdfdfc332e7dfc005fcdfb2a512df7e4a35df752a01df358e02df0e1470deea97d0dedfcd84debad3e1de6f68a2de6b731ade50faa1de12c691de096a95ddf1c139ddce54f6
  | 7, 30 => 0xeb5b6847eb477ce2eafa1bbceaf18009eab89a10eab87239eab46117ea993233ea86bbddea80d8dfea72a264ea5ac554ea59e22cea4dbb54ea43a18aea2a57a9ea27aeb4ea16d784e9f35729e9d6bf0ce9d2a346e9c8c069e9c7d1f7e9c6fc6ce96eb876e95de944e8eb90d0e8e97627e8d49d57e8bdf12de8b96856e83f33b2e830f5d1e804970ae7f9ecdfe7e61875e7d186bee7889a4fe772088ce73c13c8e72931b0e6f19e3ce6e9c486e6d0fdd1e6d02b6de6cc7cd7e6cb2dc4e69c1567e668c321e603d098e6036a68e5fdd998e5f53b92e5eb0704e5e99108e5d3c32de5ba54d6e5abbc3ae5a54dede592816be58bbf71e57d96d8e575d4bfe574d706
  | 7, 31 => 0xf2eaf353f2d5091bf2967310f2840f3ff270447af264f621f25b9810f2168d1bf1ee5b8bf1eb37aef19ff405f19517eaf180fe26f1584bc4f1558e16f1474d74f0efa983f0e6f45bf0ca90eaf0c94cbff0b53a11f0b3f493f0af8180f0a4b23ff09c7637f0980234f05a6807f05630cdf008d9a9efd50b66efceab52ef2bee39eefdf988eec41471ee9f484bee936416ee8ec002ee7c68afee5ea42fee5d2287ee5c41c7ee587d50ee232b98ee0f2c2aedd6913fedb5ee6dedb54efbedb4ffc6edb1d2a7edaa811fed8889f2ed853575ed784389ed4b5bdbecb0f16cec951fcaec8630b2ec44e646ec3446d8ec1a5c24ebc13645eba62559eba35667eb7388eb
  | 7, 32 => 0xfa7ade33fa72eb9afa6d2ca9f9ff19d6f9deadd5f9dc8960f976400af928661ef905cab7f8b68fc1f88a6de2f882ce78f87c35dcf85763bff8534844f8458c3cf8444d2df7c468fdf7aedcd5f7ae3510f778a92bf766e720f75b0221f72cb833f6f4b703f6be1b59f6b5523af684706df6819ca5f65f197bf64e45d9f5fe56ccf5ef30d3f5edb246f5c9ffdaf5aa601df574474bf55b6da7f55246cef53ae9b1f51b9b1bf4dc82a0f4cee2faf4b52652f4a87c20f494a606f48dc47df47c8197f477ebd1f4743f47f47418e3f4216b0bf4182a96f417d57ff3e928d1f3d57e77f3c522d2f3991c26f3667e36f35e7998f35013a3f33ec79ef3124652f30e905a
  | 7, 33 => 0xfff47b90ffed5e5cffdf9f6affd52eb8ffa51c9eff8e5b83ff8e117aff68985bff56714eff0ccf6afeff169ffed01455fe864498fe8323fafe6a0aaffe3e28e3fe2600bafd9c6aa0fd903369fd3b8b21fd116057fd0886c5fcef2995fcd4e632fc9ddafefc7bcbd9fc792c06fc6a6169fc699d43fc5978d2fc3b2686fc09642efbdf11d5fbb3eaeffbaa49f4fb9fd784fb7b65c8fb763187fb762a92fb48ea22fb44f4a7fb3a3182fb031c21faa06856
  | 8, 0 => 0xb0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09bf261d09b19a3509362f25090539cd08f35af2089092cb088e2d480833f08107db97c807c4f17b078c2302074f616d072f7f9a06f8520306d3b6a9069910f8068a0226068504fc0630f1ee060e483705dedabf0542e9eb053879fc04d9263804c06354048b09aa0449746d03b7b653039fa6b50373a729034fb32f0335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x168f19c1166637bb165c071915ecdf7b15dc6f6415d5932115c9f8f41526407d14e4c638143b447a13fb9da313e03d4013d5d67113b9b2991398ef501383d228137f559c13753dcd13741cbf136e7e0313525e14134c04e313172ba712afea6012859ef0127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc118dea881134d98b1133706110fb98ac10cf47f7100673930ff72b020fd78a7a0fccaf800fc3b1df0f8b0a810f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0e0eabe20e0815b50dd52f760dcb36fc0dadfa5a0d82bce40d3268a60c773f860c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bb54045
  | 8, 2 => 0x254a64ef25050bbd24ebbc0224582c842406283b23d66c0123d4433c23c8f7f12386ef39237cdf752337f35b22cbe4a522a83ace227957f7224ab55921bca95921973671211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51e57e5a11dedaf2f1d6cc1251d29cf891cf51ab41ceb37d71cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51aea0a4d1ac0a6871ab270b81a8a871e1a69146e19d9378519cec22119adf713194af0fa191da051190c087619056fde18f6971718d249fc18668b0217beeb92179e92531795e897
  | 8, 3 => 0x30be63352fa0f73f2f2a78582efb36e42efa42272ee480802ecb0af82eaf12402eada9342e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2d8fa4172d85324f2d0125432c76797b2c54b4db2c07c3d52b7606152b6edaf12b61d0852b44983c2b1fd4852ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a2fc9032a23fcd82a134ad92a03bd0c29d9da5e29cf964b29c1469029bd37e2299e18fb298a64c92946da27292cd5a028f77bf628e43b1e28d33cda28c93b4a286ba29d283e1289281f543527b71d74279ef9052770017727335ae826e82b01264ef7d7263c19f42629e4ba2617efd52603f20d25b8ea7e2592bbe8258b0893
  | 8, 4 => 0x3cecc7523ceb48163c82caf53c5a87423c1a0eb13bef7fd43b7a38d33b6409d33b6203c23acd677c3ac240543ac0c3fa3ab903833a93fdb63a5d6d8d3958a0f3394fb8b4392c4c5d38e1339038b5980338066d96379bce51378e462f37839df3375cae6737599ab23758d8c136c21e2336b8da2f3674907336703f8936650291360eea82360b263135d682b2357b370535758c3a353ad8eb351f28e73517af4534f24128343d60ba3415ef49340a2dc333fa8a6f33c660013396ca933380ffa7330fd5ca32f7a62632b0d2f1327bf053326090e2321af59831e4c1ee31cd2cc231caa44b31a90883316461b031579351313616a930f8a76830f503c130ef0df9
  | 8, 5 => 0x479eb2bf475dbbe84747e7a84732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1460f732745ec0c4145c4a49d455186bb454ab35b451c491b4518904744fac76444bce07c44a1f9124464ac9d443d19be4340ea8c4328eb01431145a443007ac442a96605428905764273a13c426ce242422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055141063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993ff68f7c3fb6052e3f96d4a93f6bf1183f3c68383f2081f13ef803273eaffdf93ea9d6383e95daab3e8e344a3e70b6583dd5d1c13dd234a33d79f0be3d5b38783d4653de3d421e44
  | 8, 6 => 0x56bc14ea563eb452561ff84d55eec6f455ce8c7e55cccda355ca6f1f55b5695755802c59555817c954faa4b65497707f548865cf547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab5169f3c25146eedb50a5f51e4fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d24897f4d1f0d0a4c976bcf4c197ce34beff0934bb054c54b8bd0864b7de2204b79a6c14b68370a4a46c8134a3e12424a13c5714999d4f84982a83a493fdda948c49ed04881287348729a87485d335648262bfc47aeab8247aa8650
  | 8, 7 => 0x61c4ca0961aab76f619d587e615fcb7161437d3a6123ef47611f4c956119ebcc610435b360e2837260de9ed760b4fdac5ffebdc45fe8db155faa0f485f42f66a5f0070025efb95e65ed814615ec4e5225e7a70745e76f40d5e48a0085e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d9313835d5a6afc5d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5c19f3645c09abb45be9bf4c5b642e405b104e755b03cc9f5abc8ed05ab1743c5aa50f235a85d80d5a659f515a5db14f5a3189ca59ae262458d9d41758afec95586cdc5d5843cc145783654a57273c375709eed657071c3856f6dacc56e4d51856cab362
  | 8, 8 => 0x6d9071996d7021b16ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916ba28d866b6945db6ab65cf36aad1ab56aa6156169dfb63469a020e96992b6f76990f250698745fb696c7d4d6905f1de68cac957687be4eb686b79bd6820446d67fd978d67f4ec4c67c38335679d2e7c670c27f966fc9b3866a00faf668492776673a3f36633c4bb661c891c65b7cff065a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f837665386bc5650d018564fe0ced648b31c7640b0b2163edca6b63e0daa363c0dad3632cf89862e4a82462df2e2262c0d36d6256236e623d59bb61ea5a3f61cbcfb8
  | 8, 9 => 0x78bbf1df789c2ad678684b4e781bbe8877f911f877e7dc9d7780824677666fac7761408c775fe21d7703944876f5200b769239d87656ba3b7610422375df2cbd75ae762f75a3384475835276757c98e9757993917546e97a7506df3b74b531aa748f851c74755ecb744b2fc67433b9e77432ac4a74202eff73f5bfea73f2d57473effae773d6544573ce2ab673c806ee739aba4d736600f472f0848b723112c2722f1a60716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ffad12e6ff842d26fed42076fe72bac6fe334a96fdeeb236efb5b9c6ee24f846ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696dbc6b376db13d6a
  | 8, 10 => 0x83f51b858379858d8335bccb82912c538245fc6c81cb3c7181a96b4a81825f16815d8ac980f8674380bf2f298096d1e380761e00805cdfa18059a252800163fe7fdacc907fd0a08c7f4e6f717f4caa8d7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7df89e587ddf8e827dbe67387d7af2fe7cd1c3137caee35a7cacc4a47c6652a27c5cd0ed7c5b23ec7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b9511f57b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b0689127b0410d47a915ed17a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a4796de2c779413ee278e8b0d5
  | 8, 11 => 0x92251e769222e770916cbbed913ca0a890f3b9b090bdf75290bb5efa904481bd9016997d90063eec8fd5b8278f7e85b78ed83cbc8e6174548e51afca8dbb17a38d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518cbc55858ca08ee28c564a1f8bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af104c38abc432d8a80765f8a5c00318a59084f8a31c075898adeb0891d8b73890870db887fc317887d9a7e8836d17687eccaff87d44ae6878f7c00878bfb77873abcfc873a781286ca8c49869920c38679d8ee863e8dca85e9baae85d2e5c485618e778552cf1785096e7584a4eb09848e733984833e2e847d64f584554d6184515c62
  | 8, 12 => 0x9e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79cc887c49cbba7049c702a6a9c35912b9c2db8489be8037b9b53d3019b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c299a889eb9980045f99563c299953801d98a02c33988a940b9856c76d980b9786973ed5bb973e1753971b78fa971576b396d0746a96bfd52d9676bde99631d63d95f6170295cf9faa95beaa3695a5e4029575775e9501a085946db52f943c37c0942285489403e07a93ef512a93ed392e936e5d7d92e93b1e92e0a5cc92b76c1d925f47ca924c0e4492271bc3
  | 8, 13 => 0xab8343f3ab623f55ab5143c1ab2c30bbaaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa179779a9dcb0daa9167427a8d2b317a89c5e09a87d0737a873edcca854886da850758ba82ce72ba8249728a7d6ccb2a7b45779a7a34756a787170ba7451c10a7325707a707e295a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a54897d8a4df6420a4c972f6a4bc5e18a493f4f9a4219285a3bc95ada390573ea34944c9a31aba40a2dc573ea2bcd0bba2b5914ca2856c09a250b03aa22ad984a1f93924a1dd5d1fa1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f7083209f665d639ec4ade49eb37de09ea809f7
  | 8, 14 => 0xb8d96746b8c5c946b8a6039ab893fc46b87c35b6b873dd03b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b5f3d32ab5e18f01b54ee1f2b5416367b3a73663b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2fefee4b2f317fab2eae545b2b08fa7b29d1a79b2840b19b270e6dfb1c7f7b8b1c03c6db1b9b89cb1935d20b1835a13b12b8a76b0ba412eb07cfb78afe6373aafb0dd90afb0ccd5af18598aaedf1bd4aec60e88ae42d19aae13f666adeac070adb40031ad3efc7bad2b887facfa78fdace62033acd12ef0ac905a35ac857047ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dc
  | 8, 15 => 0xc5abd254c57678aac56e85b2c541960cc4fea445c4c3a943c401c7bcc3fbbc62c3c94e1ec397ce49c35c2706c31a71ffc2f82f95c28895cfc2838668c267a10bc25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c18d666cc1162fb5c0b1d38bc05ae385c01f313fbffa6377bf932072bf604b5fbf203be4bf043721beaa9bedbe9151c1be46a967be3cff8dbe33af47be137c31bde04f65bdadf2e6bda79e73bd29a123bceb6dddbcb2b5c1bca76cc7bc61b383bc493651bc4588b9bbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526dd
  | 8, 16 => 0xd303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd20732cdd1bae1c4d18f0176d170931fd134612bd12c9509d0cad57cd0a58c92d0a04b2cd0198869cfe6e6c3cfa4cb5dcf7e006acf539ec1cf2bfc21cf1ff9efcf1e1ca8cee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd3d5fe9cd12eb77cd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb9ed109cb56f0a8cb56e80ccb4cccc0cb0bf4d2caff024acaea6e3dcad798a1cacc134fcaada87dcaa8a944ca6f605dca247a61c95ae30ec9544dabc93813c2c88e04d1c8056c20c7bf2e41c7b2b977c78ef939c78e6c5ac74fc98cc749d4ecc6961c3bc665ab70c647bb61c5d12534
  | 8, 17 => 0xe10884fde052c65fe04b7191e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfb9ecf3df995cf2df7e4a35df752a01df632782df333469df3041e7def13f23deea97d0ded08536dec9a6b6de2301cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700db9cc1d4db78bcafdb22e5a3db1f1e4fdb1011a3da67937eda3e4308da3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8bf007fd8a178c2d8a058a1d85ec19bd76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd64c5e49d6069045d5a17579d5785759d56e1b5dd54d50f2d4f48d21d4950c5cd46d5c29d436f57fd4289873d4029aa7d3803890d3360f72d3261dd9
  | 8, 18 => 0xef602a22ef56e089ef463ff4ee9ef714ee936416ee43f5cfee40ed3bed529dd5ed4cb68ced407379ed235708ec49cb77ec02065ceb9a0147eb937f53eb6e52dfeb5d2db6ea6b2033ea5ac554ea52f08fe9f35729e9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e93f53c7e90c618ae857eb01e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee79942e3e7919837e7484ecae6c9add1e6b6c017e682d354e646e807e61bc707e60659a2e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2a438f4e2699555e1daa23be1b418c1e18cd325e15a8946e145aa89e11b01c6
  | 8, 19 => 0xfbd7cab9fbb7c077fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa551912fa3b72c5fa15893bf9cf5244f98822def9305a69f886cad6f8213c27f7e6f7f4f7965a78f7705476f6ba45b7f6b1a46cf65a6128f60d202bf5fca222f5d284e5f5b7f4c5f589f083f50052a3f4ea3e47f4e5aef1f4d53b27f4a87c20f43ab31cf412b20ef4062968f3f7ad9df3e99500f3b5d1abf3481209f2d80fa1f2d2750bf2b86089f27bd459f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf11ca230f110d2ecf0fd7c3cf0cb414af0ca0198f0c94cbff09436cef08bbb4af023cf4bf02010b5efced22eef8f5aa1
  | 8, 20 => 0xff4ee851ff42f187ff1600c5fea82cddfe864498fe2600bafe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc481500fbdf11d5
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff000000cccccc00cccccc00cccccc00cccccc00aaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00eeeeeeee00000000cccccccc00000000f0f0f0f0f0f0f0f0000000000000000088888888888888880000000000000000
  | 0, 1 => 0xffaaaaaaffaaaaaa0000000000000000ff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000ffff000000000000ffff000000000000ccccccccccccccccccccccccccccccccf0f0f0f0f0f000000000000000000000aaaaaaaaaaaa00000000000000000000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cc00cccccccc88888888cccccccc00000000aaaaaaaa000000000000000000000000cccccccc00000000cccccccc00000000aaaaaaaa888888880000000000000000cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a03333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff00000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000ff00cc00ff00cc00ff000000ff000000ffcc0000ffcc0000ffcc0000ffcc0000
  | 0, 4 => 0xeeeeeeee00000000eeeeeeee0000000077777777777777777777777777777777ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000aaaaaaaa80808080aaaaaaaa80808080ffffffffffffffff0000000000000000
  | 0, 5 => 0xcc33cc33cc33cc33cc33cc33cc33cc33eeeeaaaa00000000eeeeaaaa00000000cccccccccccccccccccc0000cccc00005555555555555555555555555555555555555555555555555f5f5f5f5f5f5f5f0055555500555555ffffffffffffffffecececec00000000ecececec0000000088888888888888888888888888888888
  | 0, 6 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000fcfcfcfc00000000cccccccc00000000cccccccccccccccc0000000000000000
  | 0, 7 => 0xff008800ff008800ff008800ff008800cccc8888cccc8888cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c000000000ffffffff00000000ffffffffff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 8 => 0xffffffffffffffffffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaaaaaa000000000000f0f0f0f0f0f0f0f000f000f000f000f000000000ffffffff0000ffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffcfcfcfccccccccccccccccccccccccc33333333cccccccc33333333cccccccc
  | 0, 9 => 0xaaaaaaaa00000000aaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaa00aa00aa00aa00aa55555555777777775555555577777777fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffff0f0f0f00000000000000000
  | 0, 10 => 0xff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888f0f0f0f0f0f0f0f0a0a00000a0a00000ffffffff00000000ffff000000000000ffccffccffccffccffccffccffccffcccccccccc88888888cccccccc88888888
  | 0, 11 => 0xffaa0000ffaa0000ffaa0000ffaa0000cccccccccccc0000cccccccccccc0000ffffffff00000000cccccccc00000000ffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa000000000000000000ffffffffccccccccffffffffccccccccff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 12 => 0xffff0000f0f00000ffff000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffaaaaffffaaaaffff0000ffff0000aaaa0000aaaa00000000000000000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00fffffffff0f0f0f0ffffffff00000000f0f0f0f0000000000000000000000000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 13 => 0xff880000ff880000ff880000ff880000aaaaaaaaaaaaaaaaaaaa0000aaaa00003333ffff3333ffff3333ffff3333ffffcccccccccccc0000cccc0000cccc0000fcfc0000fcfc0000cccc0000cccc0000f0f0f0f0f0f0f0f00000f0f00000f0f0cccc8888cccc8888cccc8888cccc8888ffffaaaaffffaaaa0000000000000000
  | 0, 14 => 0xff00ff00ff00ff00ff0000000000000055aa55aa55aa55aa55aa55aa55aa55aaffffccccffffcccc0000000000000000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff00000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa88888888aaaaaaaa88888888
  | 0, 15 => 0xffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fff0fff000000000ff00ff00000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffafafafafafafafa0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffff0000ffff0000ffff0000
  | 1, 0 => 0xaa55aa55aa55aa55aa55aa55aa55aa55cccccccc88880000cccccccc88880000f0a0a0a0f0a0a0a00000000000000000fff0fff0fff0fff0ff00ff00ff00ff00f000f000f000f00000000000000000003333cccc3333cccc3333cccc3333cccc333333ff333333ff333333ff333333ffff00ff00f000f000ff00ff00f000f000
  | 1, 1 => 0x33ffff0033ffff0033ffff0033ffff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffaaffaaffaaffaa000000000000000000ff33ff00ff33ff00ff33ff00ff33ffffff0000ffff00000000ffff0000ffffffffccccffffccccffff0000ffff000055555555555555555555ffff5555ffff
  | 1, 2 => 0xfcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffaaaa00000000ffffaaaa0000000033333333777777773333333377777777ffffffffcccccccc0000000000000000fffff0f0fffff0f0ffff0000ffff0000f0f00000f0f000000000000000000000
  | 1, 3 => 0xcccccccccccccccccc00cc00cc00cc00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f8f8f8f8f8f8f8f80000000000000000ffffffff00000000fffff0f000000000aaa0aaa0aaa0aaa00000000000000000fff00000fff00000fff00000fff00000fff0fff0fff0fff00000000000000000a8a8a8a888888888a8a8a8a888888888
  | 1, 4 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fa0a0a0a0a0a0a0a00000000000000000ffff0000ffff0000ff000000ff000000cc88cc00cc88cc00cc88cc00cc88cc00cc88cc88cc88cc88cc00cc00cc00cc00faf0faf0faf0faf00000000000000000ff00cc00ff000000ff00cc00ff000000ffaaaaaaffaaaaaaff000000ff000000
  | 1, 5 => 0xfcfcfcfcfcfcfcfc0000000000000000ff00aa00ff00aa00ff000000ff000000ff00cc00ff00cc00cc00cc00cc00cc00ffffffffff00ff00000000000000000055555555ffffffff55555555ffffffff00ffffff00ffffff00ffffff00ffffffffffaaaa00000000ffff00000000000000ff00ff00ff00ffff00ff00ff00ff00
  | 1, 6 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffc00fc00fc00fc00fc00fc00fc00fc00f0f0f0f0f0f0f0f0a000a000a000a000fafafafaf0f0f0f00000000000000000ff00ff00ff00ff00cc000000cc000000ffff0000ffff0000ff00000000000000fcfcfcfc00000000fcfcfcfc00000000
  | 1, 7 => 0xcc88cc88cc88cc88cc88cc88cc88cc88aaaaaaaaa0a0a0a0000000000000000011111111ffffffff11111111ffffffffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ff00ff00ff00ff00ff00f000ff00f000ffaaffaa00000000ffaaffaa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00
  | 1, 8 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000ccccccccccccccccccccc0c0ccccc0c0f0a0f0a0f0a0f0a00000000000000000ffffff00ffffff000000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaa55555555aaaaaaaa55555555ccc0cc00ccc0cc00ccc0cc00ccc0cc00
  | 1, 9 => 0xffaaaaaa00000000ffaaaaaa00000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0cccc888888888888cccc8888888888880000ffffffff00000000ffffffff0000eeeeeeeeeeeeeeeeccccccccccccccccf0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaa88880000aaaaaaaa88880000cc88cc8888888888cc88cc8888888888
  | 1, 10 => 0xffccffccffccffcc0000000000000000ffffff00ffffff00ffff0000ffff0000cccc3333cccc3333cccc3333cccc3333ff00ff00f000f000ff00ff0000000000aaaaaaaaaaaaaaaaaa000000aa000000aaaaaaaaaaaaaaaa2222222222222222cccccccc80808080cccccccc80808080ffcc0000ffcc0000cccc0000cccc0000
  | 1, 11 => 0xaaaaaaaaaaaaaaaa5555555555555555ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff0000ffff0000cccc000000000000cc00cc0000000000cc00cc0000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaaa000a000a000a000
  | 1, 12 => 0xffffffff00000000ff00000000000000aaaaaaaaaaaaaaaa00000000aaaaaaaa3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfcccfcccfcccfcccccccccccccccccccfcfcfcfcfcfcfcfcccccccccccccccccc0c0c0c0c0c0c0c00000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 13 => 0xaaaaaaaaaaaaaaaaa0a0a0a00000000055555555aaaaaaaa55555555aaaaaaaa5555aaaa5555aaaa5555aaaa5555aaaaffffffff00000000cccc000000000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ffffffffaaaaaaaaffffffff00000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffffaaaaffff0000ffff0000ffff0000
  | 1, 14 => 0xffaaffaa00000000ff00ff0000000000cccccccccccccccccccc000000000000ffaa0000ffaa0000ff000000ff000000a8a8a8a8a8a8a8a80000000000000000fccc0000fccc0000fccc0000fccc0000fff00000fff00000ff000000ff000000aaaaaaaaaaaaaaaaa0a00000a0a0000033333333ffffffff33333333ffffffff
  | 1, 15 => 0xfffffffff0f000000000000000000000cccccc00cccc0000cccccc00cccc0000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ff00ff00ff000000ff000000ff000000aaaaaaaaaaaaaaaa8888000088880000faaaaaaafaaaaaaa0000000000000000cccccccccccccccccc000000cc000000
  | 2, 0 => 0xffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffcc888888cc888888cc888888cc88888800ff00ff00ff00ff00ffffff00ffffffaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 2, 1 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff33333333333333333333ffff3333fffff0f0f0f0f0f0f0f08080808080808080ffc00000ffc00000ffc00000ffc0000066666666666666666666666666666666f0f0a0a0f0f0a0a00000000000000000ff00ff00ff00ff00cc00cc0000000000
  | 2, 2 => 0xfc00fc00fc00fc00cc00cc00cc00cc00fcf0fcf0f0f0f0f00000000000000000cccccccc33333333cccccccc33333333ffcc0000ffcc0000ff000000ff000000ffffccccffffccccffffccccffffccccccccccccc0c0c0c0cccccccc000000003333333333333333cccccccccccccccc99999999999999999999999999999999
  | 2, 3 => 0xaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0fc00cc00fc00cc00fc00cc00fc00cc00cccc8800cccc8800cccc8800cccc880033cc33cc33cc33cc33cc33cc33cc33ccffffffffffff0000ffffffffffff0000eeaaeeaa00000000eeaaeeaa0000000000ffff0000ffff0000ffff0000ffff00aaaaaaaa88888888aaaaaaaa00000000
  | 2, 4 => 0x505050505050505ffffffffffffffff5555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0fafaaaaafafaaaaa0000000000000000ffffffff0000000000000000ffffffffffffaaaaffff00000000000000000000a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 2, 5 => 0xcccccc00cccccc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0a0a0a0a000000000faaafaaafaaafaaa00000000000000000000ffff0000ffffffff0000ffff0000aaaaaaaa88888888888888888888888833ff33ff33ff33ff33ff33ff33ff33ff00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 2, 6 => 0xfffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffffffffffffffff00000000ffffffffffffffffffff0000ffff000000ff00ff00ff00ffffffffffffffffff555555555555ffff555555555555fffff0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaa5555aaaa5555aaaa5555aaaa5555
  | 2, 7 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff00cccccccccccccccccccccc00cccccc000000000000000000f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffff00000000cc00cc0000000000
  | 2, 8 => 0xf0f0f0f0f0fffff0f0f0f0f0f0fffffffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaa333333333333333333ff33ff33ff33ffaaaaaaaaaaaaaaaaaaaa8888aaaa88883333333333333333ffffffffffffffffffffffff00000000f0f0f0f000000000ffffcc00ffffcc00ffffcc00ffffcc00
  | 2, 9 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffaaffaaff00ff00ffaaffaaff00ff00ffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa0000000000000000
  | 2, 10 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaafafafafaaaaaaaaafafafafffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 11 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffffffffcccccccc0000000055505550555055505550555055505550ccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffffffffffffffff0f0f00000f0f0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 2, 12 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0333333333333333333333333fffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff000000000000ffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeeeeeeeeeeeeeeee0000000000000000aaaaaaaaa0a00000aaaaaaaaa0a00000
  | 2, 13 => 0x55555555555555550000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfcccccccccbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222aaaaaaaaaaaaaaaaffffffffffffffff03030303ffffffff03030303ffffffff
  | 2, 14 => 0xfefefefe00000000fefefefe00000000fffffffff0f00000fffffffff0f00000cccccccccccccccccccc8888cccc8888ffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffffffffffcccc0000cccc0000
  | 2, 15 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f000000f0f0f0f0f0f0f0f0000000000000000ffffffff88888888ffffffff88888888ffffffffffffffffffff000000000000ffffffffffffffffcccccccccccccccc
  | 3, 0 => 0xffffffff00000000ffffff0000000000ffff0000fafa0000ffff0000fafa0000aaaaaaaaaaaaaaaa88888888000000000000000000000000fffffffff0f0f0f0f0f0a0a0f0f00000f0f0a0a0f0f00000fffffffffffff0f00000000000000000fffff0f0fffff0f00000000000000000ffffffffffffffff00ff00ff00ff00ff
  | 3, 1 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffaaff00ffaaff00ffaaff00ffaaff00aaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffffffffffff0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffffffffffff5555555555555555fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 3, 2 => 0xf000fffffffff000f000ffffffffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55ffff555555ff555555ff555555ff55555500aaaaaa00aaaaaa00aaaaaa00aaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000
  | 3, 3 => 0x5050505050505050505050505050505ffff0000aaaa0000ffff0000aaaa0000ffa0ffa0ffa0ffa00000000000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c05555ffff5555ffff5555ffff5555ffff
  | 3, 4 => 0xccccccccddddddddccccccccddddddddffffffffffffffffff000000ff0000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5faaaaaaaaaaaaaaaaaa00aa0000000000ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff00000000fcfcfcfc00000000fcfcfcfcaaaaaaaaaaaaaaaafafafafafafafafa
  | 3, 5 => 0xff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff5555555500005555000055550000555500000f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00
  | 3, 6 => 0xccccccccffccffccccccccccffccffccffffffff11111111ffffffff11111111f0f0f0f0f0f0f0f0f000f000000000001111111111111111111111111111111155555555505050505555555550505050ffffffffffffffffaaaa0000aaaa0000ccccccccccccccccccc0ccc0ccc0ccc0eeeeeeeecccccccceeeeeeeecccccccc
  | 3, 7 => 0xffffaaaaffff0000ffffaaaaffff0000ccccccccccccccccccccccccc0c0c0c0cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfcfffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0aaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 3, 8 => 0xffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0fafafafafafafafaf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa00550055ffffffff00550055fffffffffafafafafafafafafafafafafafafafa
  | 3, 9 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500faaaaaaafaaaaaaafaaaaaaafaaaaaaaf0f0f0f0f0f0f0f03030303030303030cccc0c0ccccc0c0ccccc0c0ccccc0c0cfff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555
  | 3, 10 => 0x3030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00fafafafafafafafaf0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffffff00aa00ff000000ff00aa00ff0000000000ffaa0000ffaa0000ffaa0000ffaacccc8888cccc0000cccc8888cccc0000
  | 3, 11 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff0000ffff0000ffff0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000ecececececececececececececececec
  | 3, 12 => 0xfcfc0000fcfc0000fcfc0000fcfcccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0faaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0afefefefefefefefe000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa0000
  | 3, 13 => 0xffff000000000000ffff0000000000000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 3, 14 => 0xff00ff00ff00f000ff00ff00ff00f000ffffffffffffffff000f000f000f000f00003333000033330000333300003333fffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ff000000ffff0000ff000000ffff0000ffffffff0000ffffffffffff0000ffff
  | 3, 15 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00f0f0a0a0f0f0a0a0f0f00000f0f00000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f000555555005555550055555500555555cccccccccccccccccc88cc88cc88cc88ffffffffffffffff0000ffff0000ffffffff0000ffff0000ffff0000f0f00000
  | 4, 0 => 0xff00ff00ff00ff0000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaa0000aaaaaaaa00000000ff00ff00fc00fc00ff00ff00fc00fc000000ffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888
  | 4, 1 => 0xffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0ccffccffccccccccccffccffccccccccfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300
  | 4, 2 => 0x33003300330033003300330033003300fffffffffffffffffffff0f0fffff0f0ffffffff55555555ffffffff55555555555555550000000055555555000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 4, 3 => 0xf0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff00550303ffff0303ffff0303ffff0303ffff000000000000000033333333333333330000000000000000ffffaaaaffffaaaaffeeffee00000000ffeeffee00000000ff33ff33ff33ff33ff33ff33ff33ff33
  | 4, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaa000000000000000000000000ffffffff00000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0333333333333ffff333333333333ffff0fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00f000f000f000f000ffccccccffccccccffccccccffccccccaaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 4, 5 => 0xffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303f0a0f0a0f0a0f0a0f000f000f000f000a8a8a8a8a8a8a8a88888888888888888cc00cc00cc00cc000000000000000000ffffeeeeffffeeee0000000000000000ff000000ff0000000000000000000000ffa0ffa000000000ffa0ffa000000000
  | 4, 6 => 0x55555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffffffffffff3333333333333333f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffff0000ffff0000ffffffffffffffffffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 4, 7 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccc0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f000cccccccccccccc00cccccccccccccc00
  | 4, 8 => 0xffffffff00000000fff0fff000000000fff0fff0f0f0f0f0f0f0f0f0c0c00000c0c00000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffff00ff55ff00ff55ff00ff55ff00ff55
  | 4, 9 => 0xff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffff00ff00ff00ff00aa00aa00aa00aa00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccccccffccccccffccccccffccccccfffffafffa00000000fffafffa00000000ff00ff00ff00ff00ff00aa00ff00aa00
  | 4, 10 => 0xf0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaa0000555500005555ffffffffffffffffff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffccccccccccccccccccccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f000f000f000f00
  | 4, 11 => 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333333000033330000fa00fa00fa00fa00fa00fa00fa00fa00f0f0fffff0f0ffff0000000000000000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffff
  | 4, 12 => 0x3333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffff00ffffff0000ffff00ffffff0000
  | 4, 13 => 0xffff0303ffff0303ffff0303ffff0303fffafffafffafffa0000000000000000ff00ee00ff00ee00ff00ee00ff00ee00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0c000c000c000c000555555555f5f5f5f555555555f5f5f5fffffffff33333333ffffffff33333333
  | 4, 14 => 0xfffffffffffffffff000f000f000f000cccccccc000000000000000000000000cccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000
  | 4, 15 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000ff00ff00000000000000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffff00ffff0000ffffff00ffff0000ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 0 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffcc80cc80cc80cc80cc80cc80cc80cc80ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffffaaaa000000000000000033223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 5, 1 => 0xf0f0f0f0f0f0f0f05050505050505050aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaafaaafaaafaaafaaafaaafaaafaaaf
  | 5, 2 => 0xffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333fff00000f0f00000fff00000f0f00000ffffffffcccc0000ffffffffcccc0000ff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffff0000ffff0000ffaa0000ffaa0000
  | 5, 3 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff000f00ff000f00ff000f00ff000f00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffff0000ffff0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 5, 4 => 0xfffffffffff0fff0000000000000000033337777333377773333777733337777ffeeffeeffeeffee0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a80f0f0f0f0f0f0f0f0fff0fff0fff0ffffffa0000fffa0000fffa0000fffa0000cccccccc00cc00cccccccccc00cc00ccffffffffaaaa0000ffffffffaaaa0000
  | 5, 5 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffeeee00000000ffffeeee0000000000000000ffffffff00000000ff00ff000055005500550055ffffffffffffffff0f0f0f0f0f0f0f0f0f0fffff0f0fffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 5, 6 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ccccccc88cccccc88cccccc88cccccc8800ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff000033773377337733773377337733773377aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0000f000f000f000fffffffffffffffff00330033003300330033003300330033
  | 5, 7 => 0xcccccccccfcfcfcfcccccccccfcfcfcfffffffffaaaaaaaa0000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff00330f0fffff0f0fffff0f0fffff0f0fffff
  | 5, 8 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8ffff000fffff000fffff000fffff000fcccccccccccc0000cccccccc0000000055ff55ff55ff55ff55ff55ff55ff55ffccccccccccc0ccc0ccccccccccc0ccc0faf0faf0faf0faf0faf0faf0faf0faf0ff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000
  | 5, 9 => 0xffaaffaa00000000ffaaffaaffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55555555555555555050505050505050ccccddddccccddddccccddddccccdddd0000000000000000fff0fff0fff0fff0000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000
  | 5, 10 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffff00000000555555550000000055555555ffffffff00000000eeeeeeee00000000555555555555555555555555ffffffff0000000000000000cccccccccccccccc0303030303030303fffffffffffffffffcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0
  | 5, 11 => 0xaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaafcfcccccfcfcccccfcfcccccfcfccccccccccccccc88cc88cccccccccc88cc88ffccffccffccffccff00ff00ff00ff0000ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ccccccccc0c00000ccccccccc0c00000
  | 5, 12 => 0xf0f0f0f0f0f0f0f000000000f0f0f0f0fcf00000fcf00000fcf00000fcf00000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffaaaaaaaaaaaaaaaaaa88aa88aa88aa88fffffff0fffffff00000000000000000
  | 5, 13 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffffffffffff0055005500550055ffff0000ffff0000cc000000cc000000ffffffff00000000ffaaffaa00000000fefe0000fefe0000fefe0000fefe0000f0f0f0f0f0f00000f0f0f0f000000000
  | 5, 14 => 0xffffffff00000000fcfcfcfc00000000ffccffccffccffccccccccccccccccccff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffaa00000000ffffffaa00000000ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000f
  | 5, 15 => 0xfafafafafafafafafcfcfcfcf0f0f0f00000000000000000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 6, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000fcf0fcf0fcf0fcf00000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffffffffffffc0c0c0c0c0c0c0c0fffff0f000000000fffff0f000000000fafaaaaafafaaaaafafaaaaafafaaaaa
  | 6, 1 => 0x50505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00333333333f3f3f3f333333333f3f3f3fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffccffcc0000000000000000
  | 6, 2 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00ffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 6, 3 => 0xff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffffffffccccccccccccccccccccccccfffcfffcfffcfffc0000000000000000ccddccddccddccddccddccddccddccddffffffffffffff00000000000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
  | 6, 4 => 0xff00ff00ff00ff00ff00ff00ff00000000000000ffffaaaa00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa0000000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00fff0fff0f0f0f0f00000000000000000
  | 6, 5 => 0xf0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa00000000000000005454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 6, 6 => 0xffffffffffffffffaa00aa00aa00aa0000ff00cc00ff00cc00ff00cc00ff00ccffffffffffffffff888888888888888800000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccfffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 6, 7 => 0xfcf0fcf000000000fcf0fcf0000000000000000000ff00ff0000000000ff00ffabababababababababababababababab00005555ffffffff00005555ffffffffffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000ffff0000ffff00ffffff00ffffff555f555f555f555f555f555f555f555f
  | 6, 8 => 0xeeeeeeee00000000eeeeeeeeff00ff00fa00fa00ff00ff00fa00fa00ffffffffccccccccffffffff00000000ffffffff00550055ffffffff00550055aaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000000fffff000fffff000fffff000ffffffffffffff000f000fffffffff000f000
  | 6, 9 => 0xcccccccccccccccccccccccccccc0000ffff0000ffff0000aaaa0000aaaa0000555555555555555577777777777777770000ffff0f0fffff0000ffff0f0ffffffafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0000000f0000000aaaaaaaaaaaaaaaa8800880088008800fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 6, 10 => 0xffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333ffffffffffffffff0303030303030303ffffffffffffcccc0000000000000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 6, 11 => 0x3ff03ff03ff03ff03ff03ff03ff03ff00ff55ff00ff55ff00ff55ff00ff55fff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000ffa00000ffa00000ffa00000ffa00000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f
  | 6, 12 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fcfc0000f0f00000fcfc0000f0f00000cccfcccfcccfcccfcccfcccfcccfcccfaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8000000000f0f0f0fffffffffffffffff00550055005500550055005500550055
  | 6, 13 => 0xaa00aa00aa00aa00aa00aa00aa00aaffffccccffff0000ffffccccffff0000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff57575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03f0f0f0f0f000f000f0f0f0f0f000f0000000000000000000ffffffffffff0000
  | 6, 14 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fc00fc00f000f000fc00fc00f000f00033333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffff8888ffff8888ffff8888ffff8888ffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaff
  | 6, 15 => 0xffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a033333333303030303333333330303030
  | 7, 0 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccc000000000000cccc000000000000fafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000ff00ff00ff00ff33ff33ff33ff33fffffffcfcfffffcfc0000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffff00000000ffffffffffffffff
  | 7, 1 => 0xffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 7, 2 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff000fffff000fffff000fffff000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aa00aa0000000000aa00aa0000000000ffccffccff00ff00ffccffccff00ff00f0f0000000000000f0f0000000000000
  | 7, 3 => 0xffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000ffff0000ff000000ffff0000ff000000ffeeffeeffeeffeeffeeffeeffeeffeecc000000cc000000cc000000cc000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 7, 4 => 0xfefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f00088880000888800008888000088880000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc
  | 7, 5 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaff00f000ff00f000ff00f000ff00f000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | 7, 6 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00a0a0a0a000000000a0a0a0a000000000fafafafa00000000fafafafa00000000fffffcfcfffffcfcfffffcfcfffffcfca0a00000a0a00000a0a00000a0a00000
  | 7, 7 => 0xffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0aa88aa88aa88aa88aa88aa88aa88aa88ffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000fafa0000fafa0000fafa0000fafa0000f0000000f0000000f0000000f0000000
  | 7, 8 => 0xffffffffffffff00ffffffffffffff008888888800000000888888880000000080808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0aaaa8888aaaa8888aaaa8888aaaa8888fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 7, 9 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0c000c000c000c000c000c000c000c000ffffff00ff00ff00ffffff00ff00ff00aaaa000000000000aaaa000000000000ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 7, 10 => 0xcccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaa88008800880088008800880088008800fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000
  | 7, 11 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000aa000000aa000000aa000000aa000000fffffffffcfcfcfcfffffffffcfcfcfcc0c00000c0c00000c0c00000c0c00000
  | 7, 12 => 0xcccc0000cccc00000000000000000000ffffffffffffffffffffffffccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20190341100540806017004055010030580105540400c14004135020070481100540801c100180f50200e0340101540c00c0b028095020070180101540400c02004005
  | 6, 0, 0 => 0x80d03302c110c9800010030c41100430600008010100bc11081800010030402e0a020600008010030b42c0058000200400c0b0ac0160002a0200400c1002d80001003040290a02060000400c1009c26081800030030400b0880560001a0941002c11091800030230400b0442260000400c10050210818000200400c1f0780160000802c1d0700101580006c1a00c1002c116
  | 6, 0, 1 => 0x80100b0744401580000c1002c1110c3260001a00c100441e091800030030400b044226000420200302c1c0158000200400c410040560000801c06044200058000100304011100206000080fc10034110818000200400c3e044016000080100b07c1d0058000200400c0b0f40160003c00c3b0e8110818000601005c110e4206000080e03702c360818000680304035044246
  | 6, 0, 2 => 0x80100302c530158000200400c0b0280560005200c100441e0c980002004144170040560000400c5013c4e0818000200402c1d134016000080100e02c01015800108080100302c1f60001a0400b0441d09180001003040141302060000412c4a12411081800020040d00b0b00160003c00c3b02c1112180011c0801c10018116000081180702c010158000200400c0b114016
  | 6, 0, 3 => 0x620100302c61015800020040b411074016000041801002c110818000205f00c1002c0f60000801003178010158000100317411004306000080105c02c0116d8001680400c140040560000801059160110c18000100315835044246000030405013c1c0818000101009c28074206000080100b044570818001481002c11074326000040945602c110918000200304055150306
  | 6, 0, 4 => 0x4094100d4110918000200400c6c04401600008010340441e0058000680302c110900160000800c0b1ac010158000100b074390040560000800c101543001580001003040160801560000800c0b0706a01580002003040690d86860000400c3b0e81112180019c030400b0442460000400c1e0e4010158000200400c0b198056000081940302c011918000200400c63004056
  | 6, 0, 5 => 0x80101002c7608180002003034111d4016000470200e0400d04580001003040020a02060000400c270a0200058001d0041cc0b004056000720200400c1e0058001480302c110c80160001a00c1002c710918000200e034110800160000400c100507008180010808010030b4116000081bc1005c11081800020030402d1b83260000c00c10178110898000200e040111b4206
  | 6, 0, 6 => 0x3c2003b02c110818000107f02c111f8016000040405d164110c1800108080103402c11600008010030400b03d800020340400b1b8326000080100302c7d081800010031f00b0040560004701003040270a18000200400c0b1ec7a600008010031e41e0158001c8080100b074016000080680302c010158001e00c00c0b044016000080107702c110058001080400c0b0e4056
  | 6, 0, 7 => 0x801003058010158000208900c0d0440160000801003048110058001c8420200400c0b60000400c100584f0818000200400c0b220016000080101002c87081800010030408613c2060000800c100f8320158000201804017080056000080100302c6e0058000200400c0b03c856000080108402c830158000200304011208206000080100b1e41d0158000200704011204206
  | 6, 0, 8 => 0x40940b044240058002500400c0b004056000042003b0e811081800010030404f24c2060000400c14044920058001480302c11070016000082440302c900158000201005c1123c2060000400c0b0c4010158000200400c0b23805600008118070400b03d8000100302c1123420600008010380400b2318000201804017044206000080400d0448b081800020030400b0448a6
  | 6, 0, 9 => 0x82841003411081800020042801002c7e6000041fc1027c111f98000200400c0b2789d60009c0100302c11005800010800ec0b0444860000801059044010c18000104b00c0b004056000080100302c0126d8000100302c02004056000082680302c01015800010250400b1c4246000080104a12411265800010030d4110900160000400c10050980818000200325c96254206
  | 6, 0, 10 => 0x400c10140ab0818000105200c2d0440160000804006044aa0818000100302c5d0040560000801c060444e081800010a900c0b00405600008010a80400b0458000100329c0b044206000080100302c7a299800020a502c111f801600008010030d40101580002007040a40442060000c00c1002c2c089800020040940b004056000080101028c7e0158000200400c0b278a26
  | 6, 0, 11 => 0x8010b602c11081800020042b80b044016000041483402c11005800020042d496254206000080100302cb40158000200400c0b278b360000800c0b2781c1e9800010a900c0b044016000080100b2c81100580000cb10400b044246000080100b07401015800010032c096044af600008010ae02c0101580002010034ad0442060000801003078010158000107302c112b0016
  | 6, 0, 12 => 0x800c2d04432005800010030400b3042060000801c10300110818000301002c1107422600008010b92fcb80818000200315458044306000080100302c012f980001003040282f42060000412c4a02cbc081800108080100302c056000082684a02cbc081800020042ec0b044016000042e8b902cb8081800020190400d0442060000c00c100441e0898002dc0400c1002c116
  | 6, 0, 13 => 0x400c101404f0818000200e034111382060009400c1002c361a180001003040c813c206000080100302cc70058000200400cc60440160000800c371a4360818000200400ca30040560001a00c0b0444e0918000200400ca002c0160000400cb002c010158000200400c0b3140560000800c0b07c1c0058000200702c11310016000080101027c7e0158000300330c0b308206
  | 6, 0, 14 => 0x433c033380b0818000100302c9e0e47a60000400c103344f08180000c1002c113302060000704006044390818000200400c0b1a80560000c00c0b0442200580000c1009c28070206000080100332c010018000200418c111f801600008010ca27c111f98000100309c28138206000080d00b044320058001480302c111383260000801003140010158000100304014324206
  | 6, 0, 15 => 0x80100327c010158000107c02c111f8016000080100b16401015800020d601c0b0440160000302c1c0e40101580002003040d5044206000043500b044240058000200400c0b34c016000080100302cd200580001003040d113c20600004040141c01d08180002010340170442060000c00cc302c1108980002018040170b02060000800c2d0441c00580000c1017455044306
  | 6, 1, 0 => 0x8010d402c0101580001003040020800060000c00c0b04422029800020040400b0740f600008010031b81e005800148030402d0443260000817cb902cb80818000200400c0b3680160000400c0b07c390058000203402c11070016000080100302cd90058000200400c0b360016000a900c1002c320158000302330c0b044206000080101005cd70158000200400c100780f6
  | 6, 1, 1 => 0x80100302c010258000203c00c0b004056000520d01002c110c98000200302c790700560000400c141c02000580000cb025c96044206000a900c1002c110c980000c1002cdd044246000041480302c010158000200400cb902c686020070400d37011081c001c80800c0b070016000082b81002c320158000200402c6e074016000080101027cdb1f980019c0302c11090016
  | 6, 1, 2 => 0x8010033380b03d800010cf00c1002c0f60000800c1002cdd0158000200400ce33880560000800ce102c11081800380030400b044206000041480302c11005800030030400b088096000420200400c0b1b980011c0400c100507060000800c55044010c18000200400c1002cdf60000819c0302c01015800020de01c100182060000e0400d044390818002e85f0400b2e0206
  | 6, 1, 3 => 0x80100302ceb0158003a80400c0b004156000080100302ce9015800020e800c0b004056000080103802c0101580002004040bf2e08c60000800ca00400b0c98000100339c0b0440160000400c2d04439005800010ba0400b2e08c6000080100302c0f00580012c9a1280b0442060000400c0b0e4e60058000200400c11394206000080100339001015800020040d02d044016
  | 6, 1, 4 => 0x80101e074010158000201800c0b004056000470201804017045800020e800c0b044016000042c0b52581108180001003040703c0206000080100302cef0058000201805c110800160000c00cc3178110818000103402c110e40160000400c1002cee08180002007040060800560000800c1002ced0818000200400c0b0280960000400c0b3b0110058000200400c3a004056
  | 6, 1, 5 => 0x800c0b07001015800250030dc0b0d8206000420200400c1e015800020040e0ce02c206000043dc1002c7e0158000100302c790e405600008010033d811005800020f50400b1f8056000080100302c9e1e98002500400cb902c206000080100302c013d1800020f3040170442060000800cf202c010158000200704006044206000720100302c390058000200400c0b3c4016
  | 6, 1, 6 => 0x8010034040b0458000200400c0b4002060000c00c1002c113fd800068030400b0900560000c00c0b0444e089800020040640b0440160000801c103f8110818000200400c10044fd6000080100302c1f0058001c8080100302c796000420200402c1d0158000200400cfc04420600008010fb02c110058000200400c0b3e801600008010030400b3e58000200400cf8044016
  | 6, 1, 7 => 0x80100302c4d005800068030400b044246000040405013c1d081800020030400d1d4056000080101002c114198000200400cce4142060000433c03041050818000200402c114100160005200c1002c320158000205f0400b2e08c6000080100302c440158000105200c0b1b80160003c00c3b02d030818000200e0400d0800560000817c030400b1a18004085200c1002c116
  | 6, 1, 8 => 0x80100304110081800148030400b044326000030400b0450f0918000107f0400b1f8056000030400b0450e0898000200400c11434016000080100302d0c0158000210b0401704420600008010030b4010158000200400c10428206000080e01002c361a18000200400c49004056000080100302d090158000200e0400d044206000080101002d0801580041c0c00c1002c116
  | 6, 1, 9 => 0x42e80302c01015800010033dc0b00405600008010380400b03d8000100304115044206000082684a02c112658000200400c0b3980160000800cf502c0101580002114040170442060000844c03034010158000200302c550040560000400d12044240058001fca50400b0447e60005200c3302c110c980001003040270a0206000080100304111045800020042000b004056
  | 6, 1, 10 => 0x400c0b0e4010158000100305070138206000041fcca02c111f98000105200c0b0b00160000400c10468280818000201002c114642060000801010164540c1800020040d00b00405600008010032fc0101580001003040144602060000801117044010c18000200400c1e348016000080100302c114598000200400c2d0440160000339c1002c110c98000104b1280b044996
  | 6, 1, 11 => 0x80100302d210058000200325c96044af6000080100302c1148180000c1005070070206000080100302d1f005800020040d00b04401600047010030405013d800010250400b090056000084781003411081800020070411d04420600008010100451c08180000c1002cec0443260000400c5013c200058000200427c111f801600008010034480101580046c0c00c0b004056
  | 6, 1, 12 => 0x800c0b1b81c0058000100309c0b0040560000400c7f02c010158000105200c11078016000082941002c7e015800020030400b0700f6000080100302c790158000100302c1110c0160000801010164300158000200400c0b004136000080104a124bc0818002505f00c1002c2060000801c10048110818001c8080100302c01600008010030410503d8000200400c0b1380f6
  | 6, 1, 13 => 0x8010030400b49980001003174580443060000800c0b045250818000206500c0b0d80160000c00c1002cc20898000107f0400b36c7e60000800c9702c010158000200400c0b27924600008060170444e0818000105202c11074016000041cc1002cac01580002007040060b02060000400c1002c1148d800030030400b045226000940e01002c360818002500400c1002c8c6
  | 6, 1, 14 => 0x800c100b4320158000200400c2d1b801600008060100452a081800010800ec0b40c2060000c08c1002cc20818000205f00c0b00405600008010b5258112bd8000200405c1135c0160000400c100502004d800020031ac11004306000420105200c0b045800148030400b1b8326000040400b04529081800020a53280b0447e6000084a01002c1108180049c080100302c9e6
  | 6, 1, 15 => 0x800ca502c01015800010030400b0e40f60000801c104bc110818000200400c0b4b805600008010b502c010158000200400c0b2792d6000080100301801015800068030400b0b0246000080102302c010158000212c00c1002c11600008010032781e1e98000200400c69004056000083c80b0447e005800068031580b0442460000400c100512b081800020070400b310056
  | 6, 2, 0 => 0x20a50400b36c7e600008010382e40b081800020030400b4c0206000080100302c010158000200400c3e004056000080100b45c010158000100302c6e0e40160005200c1002c2c0c9800020030781c004056000080d01002c32015800020030cc2d04432600008038100342c08180033c5f00c1002c206000080103402c6e0058000200402c9e0747a6
  | 7, 0, 0 => 0x80101002d0307420700008010030413c0442070001b0200400c0b044017000080100338c1100430700008010030413b02c05700008010100d411074207000084e81002c114e42070000400c10174110782070000400c1002d3804420700008010034dc1107801700008010030400b4d820700135068030400b044247000084d00402c11074017001330200400c0b04401700008010030400b4c8207000080113100c0b044207
  | 7, 0, 1 => 0x80100302c11238207001420200400c0b04401700008010070400b04499700008010035040b04401700008500070400b0442070000801003040f6044207000470200400c0b1601170000400cb00400b0b0207000080100302c114fc207000080100302c0101415700008010031a41113820700008010030400b080f4700008010030413e044207000080113d02c111387e70000801003040a40442070000800c1002c11070227
  | 7, 0, 2 => 0x8010030441e00405700008010030181113820700008010030400b045487000082440302c110809070000400c0b0c411080017000080100302c1151c20700004518030400b13c207000080114500c0b004057000080101002cad044207000040400b1741107420700008010030401151020700008010030dc0b0b0207000080113702c1107401700008010030400b50c207000080100302c4e080057000080102302c11138207
  | 7, 0, 3 => 0x8010100441e0742070000800c1002d4f07020700004538730400b0442070000800ca502c111382070014d010030400b04420700008060030400b044207001070200400c1002c117000080100302c2c080017000080114c1281107820700008010b502c1113820700008010030400b04448700008010030414b52820700008010031280b04499700094010030dc0b0442070000800c1002c110708c7000080100304149044207
  | 7, 0, 4 => 0x80100302c96044af7000ea010030400b13c207000084d0030400b1b832700008544380400b0d82070000800c101a41107020700008010030400b550207000084f41002c110707e700008010030400b54c057001020200400c1002c05700152010030ec3a044207000085440400c1002c8c700008010030400b540057000470200400c5602c11700008500030400d04420700008010031580b1c4207000940100302c11080017
  | 7, 0, 5 => 0x800c110784e0702070000808c1002c110702070000817c032e40b0442070000400c1002d590e420700008010030400b04524700008010030400b2bc05700000030030400b0442260000801003040115602070000801003041570a02070000800c1002c1123c207000080100b0441d00405700008010035580b0442070000800c070400b30820700008010030400b0d86870000400c10554280e420700042021340100302c117
  | 7, 0, 6 => 0x8010b50400b044af70000800c1001811070207000472500400c1002c11700008010030415c04420700008010030400b3e82070000456c730400b044207000080100302c111395a7000080100302c110041570000801003040f80442070011b030030400b308207000ea0200400c0b004057000470200400c1002c2c70000800cf20400b0442070000400c1002cc20e42070000800c1002c1c0800570000801003040500b0207
  | 7, 0, 7 => 0x801003034110043070000412c0302c11080017000470200400c0b0447970000802c111381d070207000420200400d3702c117000080100357c0b044207000082680302c11080017000080100304105044207000080100330c0b0b020700008010030415e044307000080100302c1113820700008010030400b0b07a7000082d41002c1107020700008010030441e09001700008010030400b57420700008010fb0400b044207
  | 7, 0, 8 => 0x80100302c2c1f801700008010030782000405700008010030400b045637000080102502c11080017000470209a00c1002c11700008010030416202c20700135010031580b044247001270200400c1002c117000080100302c010145b7000080100302c1100561700152010030ec0b044487000080100b0441d09001700008010030400b58020700008010190400b044207000080100302c4e1f805700008010030400b07c207
  | 7, 0, 9 => 0x1690200400c1002c207000080105c0400b2e02070000325c1002c110e42070000400c1002c115a020700008010032e40b0448c70000800d642581107020700008010030400b59c207000470104b00c1002c11700008010035980b04420700008010030400b460207000420200400c0b0440570000800c1002c11070207000080100304011594207000080100359096044af70000800c1002c5515020700008010030400b044af7
  | 7, 0, 10 => 0xba17c030400b044207000470200400c100780570000800c1002c1c1f8057000080100b0742000405700047020040941002c11700008010030400b0156f700008010250400b1c4207000080100302d03080017000080116e02c115b42070000400d6c0401404420700008010030400b0c805700004148030400b1b82070000800c3302c1107020700008010030d41108001700008010030416b5a820700135010030400b0b0247
  | 7, 0, 11 => 0x400c0b1741108001700008010032e40b08005700176010030ec0b0442070000801003041750442070011b0200400c0b00405700008010030400b5d00570000400c0b0b04e0e42070000800c105cc115c8207000080100302c4f004057000080100b16458044207000080100302c701382070000400cb004011078207000080101002c11410207000080100302c115c42070000800cca02c11070207000080100302d70044017
  | 7, 0, 12 => 0x4378030400b0e4207000420200400c0b04424700008010030400b134207000470200400c1002d03700008010030400b2649b70017a010030400b13c2070000817c03040bf044207000085e4030400b044327000080100302c110045b70000801003040c0044207000080100304178150307000470200400c100d411700008010030dc110782070000801003040351c42070000814418040170442070000400d770400b044207
  | 7, 0, 13 => 0x81181002c112a8207000042c01002c11074207000080100b0458007401700008010035fc115f820700008010032e40b2e0207000080100302c115f420700008010380400b044687000085440302c3613820700008010035f00b044207000080100302c200157b700047020040400b07405700008010030441e080017000081180702c1113820700094010030400b278207000080100302c1131001700008010030400b0b0997
  | 7, 0, 14 => 0x15200c3b02c110702070005f00c1002c110e4207000080100e02c111382070000800c1002c70070207000080100304049080057000080100360c0b044207000080105c0400b1f8057000080103702c110742070000400c10554270a020700047010030400b1741170000801018040170442070000400c1002c540e4207000080100302cbc13820700008010030400b04582700008010030400b6040570000400c100ec3a044207
  | 7, 0, 15 => 0x8010800400b08005700008010030400b614207000042e8030400b0448c7000420200400c0b0800570000400c101401113c207001840200400c1002c117000080101002c590b0207000470200400c100441e7000080100b0441d080017000080105105c11138207000084d0030400b0b03270000801003040710782070000801003040114342070001b4d40400c1002c117000030400b0b01c0e420700008010030402d080057
  | 7, 1, 0 => 0x8011881280b04420700047020045304a02c11700187010030400b04420700062010030400b0442470000844c030400d0800570000800c1002c55080057000080100330c1107820700008268030400b0449970000801003040110787a7000080100b05c111f801700008010032e40b044207000080100302c2c00430700008618030400b044207000080100302c11230c5700008010030409f0b020700135010250400b044247
  | 7, 1, 1 => 0x80100302c110817b700047020040400b0441d70000800cf50400b0800570013501003040350442470000801010140110742070000801003040bf0448c700008010036300b04401700008010035900b004057000080101002c71074207000080100302c112d0207000080118b0400b044207000086280400c0b0442070000412c030400b044997000080100302d890b00170000800c070400b0442270000800c1002cbc070207
  | 7, 1, 2 => 0x1003040141c020600008010030400b650207000081441005c11070207000042e8030400b080057000080119300c1002c2070000400cf70400b0800570011b030030400b04422700008010030400b64820700008010030400b0452d7000080381002c1107020700008644036400b04420700008010030400b3982070000400c1002c110e4227000080100302d8f080a6700008638070400b04420700008010030400b634207
  | 7, 1, 3 => 0x19c0200400c1002c2070000400c1002c110e48c7000080100302d9b1382070000400c1002c1166820700008010036640b04420700008010030441e1f8017000470200302c111381c700008010030402d04420700008544030400b660207000080100304049044207000080105c0400b0447e700008010c302c110742070000400c1002c1165c2070000800d9602c116542070005a0100305011138207000080101002c110747a7
  | 7, 1, 4 => 0x8010030400b2400570000801003041780c005700008010340400b08005700008010800400b04420700008010030cc2d044207000420200400c0b0442070000400c1002c1168420700008010036801002c207000080100302c9e67c2070000801003040bf08005700004678030400b13c2070016911c080100302c4e700008010031781113820700008010030400b0459d700008010030401e3482070000801003040171c0207
  | 7, 1, 5 => 0x800cf50400b044207000080100302cdb13820700008010030400b0816f7000080100b0441d1f80170000844c030400d0442070000800c1002c5504420700004148030400b0b02070000400c101a4110e4207000044f41002c110e47e7001a211c080100302c2c700008010030400b690207001a3010030404f0782070000800cb10400b044207001a20200400d3b02c117000080100302c95138207001350100304011078247
  | 7, 1, 6 => 0x8010030400b0452270000400c10018110e4207000080108402c111f8017001350101002c11074247000080100302c1113868700094010030400b0d82070000400cf70400b044207000080101027c110807e70011b030030400b0800570011b030230400b0442070000400c1002c390800570000800c07040060442070000400c110784e0e42070000408c1002c110e4207000080100302c116942070005a00c1005011070207
  | 7, 1, 7 => 0x8010030400b254af7000080100302c116ac207001690200400c1002daa7000032941002c110e4207000080100304011078997000080100302c11080c57000470200400c0b004057000086a4030400b0442070016911c0800c1002c1c7000080101002da80447e7000042d41002c110e4207001a30101002c4f0742070000801003041a70442070000800c10178110702070000800da60400b044327000042e8030400b044207
  | 7, 1, 8 => 0x8010030405013c2070000801003041b10442070000801003041b00a020700004148030400b0440170000801003040bf044207000080101002c116bc207000080100302c7a004057000080100302c9e0040570000402c111381d0e420700008011ae0400b044207000000200400c1002c0f60000800c1002c95070207000080f0030400b0b02070000400cb002c11080017000086b4030400b6b02070000801051040114a8207
  | 7, 1, 9 => 0x801145040b8078207000080101002c11074997001a20200302c1107020700003040110781c0e4207001b6010030400b04420700008010030400b47c207000080114c1280b04499700008010036d40b04420700008010030400b3082270000800c1002cdb0702070000801003040286d020700008010030400b6cc20700008010030417804430700008010030400b6c8057000040400b1745904420700008010340400b044207
  | 7, 1, 10 => 0x80101002c116f07e70000400c1002c110e420700008010036ec1002c117000420200400c0b0447e700008010030400b045ba70000801003041b9044207001a25a4080100302c207000000200400c0b1b801600008010030400b6e020700047010032c01002c11700152010800ec0b0442070000801010164110782070000801003041b70442070000800c1002c1107068700008010340cc0b044207000084d00304011078327
  | 7, 1, 11 => 0x470200400c0b0440170000801003140110800170001002c110741c0e4207000086fc030400b0d82070000400c3302c110e4207000080100302c710800170000801003041be04420700008010030400b484207000080f0030ec0b0442070000801003040492f020700008010030441e004307000470200400c3702c1170000801003041120442070011b030030400b0442070000400d64258110e42070000801003041bd044207
  | 7, 1, 12 => 0x400cca02c110e420700008010030400b71c05700008010030400b080137000470200400dc602c1170017a01003040140442070000801003714117102070000400c1002c391f8057000083580400c0b044017000740107302c11138207001340105200c0b044017000080100370c0b04420700008010030400b7080570000400c1002c11704207000084d01002c11074327000720200400c1002c20700008010037000b278207
  | 7, 1, 13 => 0x83785f00c1002c207000080680302c1113820700008010030400b734207000470200400c10140117000470200400c1002c71700008010037301002c207000080100302c6e138207000080100302c1172c20700008010230400b3082070000801003728111382070000400c1002c1110c207000080100b0441d004307000080101027c1107420700008724070400b044207000080100302c111e80170000800c1002c36720207
  | 7, 1, 14 => 0x1a211c08010030441e70000400c1002d5e044247000741cc1002c110702070000800c1002c117442070000801003041d00442070000800c1002c1c73c20700008010380400b0b0207000470200400cc302c117000080105c00c0b004057000080100338c0b004057000044f47f0400b0447e7000000201804017044206000081940400c0b0040570000844c0e0400d04420700008244036400b04420700008010030400b738207
  | 7, 1, 15 => 0x8011d60400b044207001350100302c110900170000800c1002c6e07020700008010030403a0b020700008010037540b080a6700008011d4040170442070000801003041d30442070000400c1009c0b080057000080100302c111a82070000400c1002c700e420700008011d20400b0442070000400c7f0400b0800570000414803040110782070200401c1002cdc04420800094010380400b044207000080f0030400b40c207
  | 7, 2, 0 => 0x420200400c0b044307000080100302c36004057000080100302c11768207001d9010030400b0442070015100c1002c360e4207001a211c080100b0441d700008010030400b4ac20700008010030400b3082070004601c1002c110e420700008010030400b5642070000801003041d80a0207001a30100302c4f080017000031fca50400b0442070000801003041550a020700008010032581175c2070000400c1002c141c0207
  | 7, 2, 1 => 0x40381002c110e4207001a3010030405013c2070000825cb50400b04420700008011de0400b04420700135010030400b1c4247000081940400c0b0440170000400c1002cbc0e42070000800c0b0441c005dd7000080100302ddc04401700008010030400d044af7000080f003040110782070000800c970400b080057001db010030400b0442070200400c10034dc044208000720200400c1002c7e7000041481002c11074207
  | 7, 2, 2 => 0x400c1009c0b04420700008790030400b044207000080f01002c1107420700008010030400b78c20700008010030400b6256f700004200100ec0b0442070000400c7f0400b04420700008194030400b0d8207000041441005c110e420700008010030400b045e27000080100302c11264017000080100302d8f004057000080101002c1178420700008780030400b0442070000400c1002c1177c2070004768c0400c1002c4f7
  | 7, 2, 3 => 0x84d00302c110c8017000080114502cb8080017000080100302c0d0040570000400cb00409604420700008010100b01e0742070000302c11070390800170000800c1002cd004420700008060030400b0b02070000801003041e604420700008010030400b0b048700008010030400b7942070000800c0e0400d04420700008010030400b5780570000817c030400b0448c7001bf030030400b044207000470100302c11138397
  | 7, 2, 4 => 0x800c070405e0442070000800c1002d700443270000817c030400b080057000080100302c4e004057000080101005c11080d77000087a8070400b044207000080100327c110800170000800d6425c9604420700008010030400b2787a70000800c970400b0442070000400c7f3280b044207001e900c1002c117a0207000080100b1641108001700008010030400b1b83270000800c1002c1179c207001350200400c0b004057
  | 7, 2, 5 => 0x1f000c1002c117bc2070016911c0400c1002c397000080100302c2c13820700008010030ec0b04448700008010030403a40c2070011b030030405e04420700047020040400b1641170000400c10178110e420700008010030400b7b805700047020045141002cb8700008010030400b045ed7000080100302d501e4057000087b0030400b0442070000800c0b160110702070004700c1002c11070397000087ac030400b044207
  | 7, 2, 6 => 0x8010030400b08420700008010d402c11080017000080100704049044207001f4010030400b04420700008011f300c1002c207000080300330c0b0442070000800df20400b04420700008010de00c1002c2070000801038040110782070000400c104680b04420700008011450e01002c20700008010030400b35c0570000400c1002c950e4207000470200400c1027c117000940100302c11138207000037c41002c110e4207
  | 7, 2, 7 => 0x8010030400b7e4057000000200400c1e0040560000400c1002c110e4687000087e0030400b04420700008011f70400b04420700008010030400b150207000080100302c28004057001a20100302c110e420700008010030402d1b82070000800c1002c1c0040570000400c1002cdb0e420700008010030400b08805700008010030400b045f670000800c10034117d420700008010230400b0442270000800c5602c11070207
  | 7, 2, 8 => 0x80601002c170442070000412c0302c1113820700008010037f80b080057001420200400c105e01170000400dfd0ec0b04420700008010037f00b04401700008010030400b7ec207000082680302c111382070009400c1002c1107020700176030030400b044207000041480302c1108001700008010030400b2300570000801003041fa0442070000800c1002c2c0702070000817c030400b04420700008010030400b0b0af7
  | 7, 2, 9 => 0x8010030400b810207000080105200c0b04401700008012030400b044207000470105200c1002c1170000800c0b04479070207000080100304069080057000080113d0400b1f80570000800c1002c11808207000000200402c1d00405600008010030400b2e08c700008804030400b04420700008010030400b07c01700008010100e811074207000080100304200044207000080100302dff08001700008010030400b40c487
  | 7, 2, 10 => 0x8010030d00b04401700008010030420b044207000080100304006080057000084f4a50400b0447e700008010030400b04422700008828030400b044207000740101002c11824207000080100304011820207000080100381c1002c05700008010030784e080057000040300302c11090017000080101002c1181820700008010230400b080057000470200400c108140b7000080f00302c11080017000080102502c11138207
  | 7, 2, 11 => 0x8010340400b1b82070004b00c1002c11070207000080100302c0118405700008010030400b8402070000883c030400b04420700008010030d4111382070000800ca50400b0800570000806003040110782070000800c108381107020700008010030b01e08001700008010b50400b0800570020d010030400b0442470000801003040110784870020c00d9002c110e420700008010030405e3082070000819c0302c11080017
  | 7, 2, 12 => 0x800c1002cdd04420700212010030400b0442070004702211010030400b700008010037f80b04420700008010030400b53c20700008010030400b60005700008010035540b004057000080100338c11080e2700008010030400b13020700008118de01c1002c207000080e01002c110d8207000080100b1381d080057000470203c00c1002c117000080100302d0313820700008010030400b0448c7000080100304150078057
  | 7, 2, 13 => 0x108080100302c05600008012180401185c207000080100304069044207000080601002c11074207000080113d0400b0447e7000088580400c0b0440170000400c1002c6e0e4207000470200400c100b01e7000080100b0b01d0800170000400c0b174111382070000800c100781c080057000080101002c11074487000080941002c1107020700215010030400b850207000080100302c1184c207000080100362096044207
  | 7, 2, 14 => 0x8010035909608005700008010030400b08005700008010030441e13820700008010032e40b0b020700008874030400b04420700008010230400b0442070000800c1002c1187020700008010030401186c307000088680400c1002c117000080101002d5007405700008010030403e0800570001a00c1002c110e4207000084d00302c1107001700008010037540b00405700008010033901108001700004864030400b044207
  | 7, 2, 15 => 0x8010b50400b044207000080100305011004307000080100c00c0b004057000080100304011890207000080114c02c1188c2070000800c1002d0307020700008010038880b04401700008012210401704420700008010030400b880207000080100302c112787a7000080100304006044207000080100387c0b04420700008010108780b04420700008010034dc0b07c01700008010030400b120be70000800c100d411070207
  | 7, 3, 0 => 0x8010030400b89c207000030400b1741107020700008010380dc0b0442070000800d3702c11070017000088980400c0b04401700008010030401f0782070000800ca50400b04420700008012250400b2e0207000080113d3280b0447e7000080100302c2c0817b700047020040400b0b01d70000400c7f0400b36c20700008011642d4960442070000800c0b15458044207000080400b0741c08005700008010030cc0b080057
  | 7, 3, 1 => 0x80100302c113a4207000080100302c110062b700008010030400b0462a70000800c100441e070207000080103802c11080017000080100304011078af700008010030402d0b020700008010030400b0ac2070000801003040490b020700008010030400b8a4057000420200400c0b004057000048a0030400b0442070005a0200400c0b0040570000800c970400b254207000080100b0444e07420700008010033280b080057
  | 7, 3, 2 => 0x8010030401e0c805700008010030e811080017000080100302c110057b7000080100302c113ac20700008010038b40b080057001690200400c1007820700008010030403e044207000080101002d1704420700008010800400b0b0207000080101002c1f07420700008010030400b0f420700008010037540b044017000420200400c0b0b020700008010030400b0455a7000080100302e2c0800170000800ca53280b044207
  | 7, 3, 3 => 0x80101002c11074af70000844c030400d0b0207000085304a02c110702070000800c1002c550b020700008012360400b8d4207000080100302c118d001700008010038cc0b044207002320200400c0b0440170000800c0b0441c00405700008010035909604420700008010035e0580443070000400c106c014044207000088c403040118c020700008010030400b044207000048bc030400b0442070022e010030400b044207
  | 7, 3, 4 => 0x801003042380442070000854403040690d8207000042e8030400b0b020700008268030404904420700008010030400b1f80570000400c0b160110e420700169020040400b07420700008010030402d044017000085440400c0b00405700000010030405013c20600152010030ec0b08005700008010030400b8dc20700134148030400b044327000080400b0441d07020700008010030cc0b04420700047020040e01002c117
  | 7, 3, 5 => 0x8194030400b0c805700008118070400604420700047020044c40302c117000080100302c1107c017000080100302c9e0807a700008118070400b080057000080100302c118ec20700008010030400b1142070000801010128490442070000412c0304049044207000478e8080100302c117000080100302c1e00405700008010038e40b04420700008010033280b044207000080101002c1d0c8057000470200400c100e8117
  | 7, 3, 6 => 0x80100390c0b044017000080100302c111200170000400c1002c39004057000080100e0400b08005700008908030400b0442070000800c1002c1190420700008012400400b0442070000400c5602c110e420700008010038b40b04420700008010030423f0442070000801003041780b030700008010340400b0b02070000800c0b0441c090017000088f81002c118f42070000801003040bf0b02070000400c108f0110e4207
  | 7, 3, 7 => 0x801003040cb0a020700008010030400b1c020700008010030400b0449d7000080100302d5000405700008012480400b0442070000400c1002c1191c24700008010030405e044227000084d00400c2d04401700008010110781d0800170000400c1002c11918207000080105104017080057000080600302c11080017000080100302e45044207000080101002c1d1342070000801003040fe04420700008010039100b044207
  | 7, 3, 8 => 0x800c0b070200040570000800c1002c11938207000045e4030400b0442470000400cb002c1113820700008010030400b93420700008010030400b93005700008010032e411078207000080101092c1704420700008010030424a0442070011b030030400b0b020700008010030400b044a2700004924030400b0442070000801003040410442070000400c1002c2c0e4207000470200400c0b13805700152010030ec0b044207
  | 7, 3, 9 => 0x800e526400b04420700008010800400b40c20700008544030400b0d820700008118070400b04420700008010030441e0817b70004702004040110781d70000400c0b046510e401700062010030ec0b044207000080100302c1194020700008010340400b044017000470201800c1002c117000080113d00c0b00405700008010030400b1d4057000470200400c0b0b00170000800cf202c11080017000080101002c1193c207
  | 7, 3, 10 => 0x400c10174110803070000800d9002c1195c207000080100302c01388057000080125600c1002c117002550200400c1002c117000089501002c1107020700008010380400b2782070000800c1094c0d044207000080105c0400b0805b70005a010030401408005700008010033280b0447e700008010b902c1107420700008010030400b2f020700008194030400b0443270000801003041700443070000400c0b044790e4207
  | 7, 3, 11 => 0x420200400c1107820700008010030400b964207000080100302c1f0800170009a00c1002c110e4207000032c01002c11070207000080100302c01014647000080101002c1196020700008010030405e080057000080100b0441d0817b700008010510401704420700008010230405e0442070000800cf30400b0442070000400cb00400b044af700047020030400b070057000081e00400c0b044017000080100e0400b044207
  | 7, 3, 12 => 0x8010030401197820700008010039740b2782070000800c1002c110725c7000084d0040d00b044017000080113d0400b36c7e7000080114c1284904420700008884030400d0442070000800c3702c11070207000720200400c1002c0170025b010030400b044207000470200400c0b0444e70025a010730400b044207000080100314011138207000080108004011078207000080100302c71138207000030400b17455044207
  | 7, 3, 13 => 0x844c0400c0b004057000040941002c110e420700008010030400b20c0570000400c1009c110a020700008010035901197c20700008010030406904468700008010030401e0816f700008010de0400b2e020700008010b50400b254207000080100302c111387a70000800c0b0441c08001700008010100b4110742070000800c10154110782070000800c1002c0d0c8057000080101012411074207000080100302c112bc017
  | 7, 3, 14 => 0x42e80304011078207001340100302c110e401700008012650400b04420700008010030400b1a0057000080100302c3200405700008010030400b04664700008010030401198c207000420200402c110742070000800c1002c119882070000800c1002c11984207001a20200400c0b080057001690200400c0b08001700008980030400b0442070000400c1007839080057000470200400c1002c1f700008194030400b080647
  | 7, 3, 15 => 0x801c1002c119b020700047020030400b0441c7000080126b040170442070000844c10034110742070000800c1014011070207000080400b15411074207000080100302e6a0442070000817c1002c112e020700008010030400b9a42070000800c1002c710702070000400c100d4110e42070000800ca50400b36c2070005a010030401404420700008010030400b1e405700268010030401199c207000080100304011998207
  | 7, 4, 0 => 0x89bc030400b0442070000800c1002c110707a70000801034040110782070001a00c1002c110802470000800df10400b04420700008010030400b0466e7000080100302d8f2782070016911c08010030400b7000040400b0743908005700008010030405e044207000080100338c960442070000400c1002d030e420700008010030400b66c207000080101002c1d0816f7000080126d0400b0442070000400c105e05d044307
  | 7, 4, 1 => 0x8010032e40b13c2070000801003042750442070000400c7f0400b0b020700008010030427404420700008010030400b044b3700008010039cc0b044207001350100302c1113824700008010039c80b04420700008012710400b0442070000801003590962542070000400d3702c110e401700008010030400b2542070000800cc302c11070207000042e81002c110742070000400e700400b044247000080100304155098207
  | 7, 4, 2 => 0x8010105e01107430700278010030400b13c20700008068030400b04424700008830036400b0800570011b030030401107820700008010102fc11074207001a20200400c0b0442070000400c100441e0e420700008010030406304420700008010030400b36c20700008010039dc0b044017000080100302c110067670000400c1009c0b0b02070000400c1002c5013c207001a30100302c4f13820700008010030406c044207
  | 7, 4, 3 => 0x800c970400b0b0207000080600304014044207000720200400c100782070000400c0b0443900405700008010037009e07820700008010730400b1f8057000470200400c110780170005200c1002c11080327002320227c00c1002c1170000800c0b0441c1f8017000080100302c119ec017000080111e0400b044207000089e8036400b044207000080100302c11110207000089e4070400b04420700008010030400b044687
  | 7, 4, 4 => 0x11b0301002c110742070013500c1002c1107024700008010030400ba08207000040400b0441d0e42070005a01003040141c0207000080100302c581502070000400c100a40b044207000080100302c11138997000080100302e81a0020700008010033280b36c20700008010030427f04420700008010109f8119f4207000080100302c115d0017000045304a02c110e420700074010730400b080057000080101002db8074207
  | 7, 4, 5 => 0x8148030400b044327000080100302c11248017000470200402c1107401700078030030400b04420700008010070400604420700008010030411d04420700008010030400b0468470000400c100b80b04420700008010770400b044207000620100302c1109001700008010030441e72c207001a300c1002c4f070207000720200400c0b0040570000800c1002c6b0442070000800c1003411080757000080100304011a0c207
  | 7, 4, 6 => 0x80100b1641113820700008010030400ba20207000470200400cb902c1170000801003a1c0b0442070000801003040270a0207000084d00302c11138327000080114502cb813820700008010030428604420700008010030400ba14207000080101002d080442070000302c111381c0e42070000c00c1002c1109032700072020040400b07420700133020044f41002c11700008011c002c9e07420700008068030400b080057
  | 7, 4, 7 => 0x470218a0100302c11700008010030400b26020700008010030400ba342070000800c1002c11070997000080100327c11138207000080100302c1143020700008010030400ba302070000801003a2c0b04420700008010030b4110800170000400c0b0443909001700008830036400b04420700008010031241108001700008a28030400b044207000080f0030403a044207000080100302c110810970000801003042890a0207
  | 7, 4, 8 => 0x844c03040111b4207001520200400c0b0040570000817c030400b0b020700008010030400b2b0057000080100302c0124005700074010730400b044207000080108002c1108001700008010030400b73c20700008010030400b36c7e7000080100302c11a3c2070000400c0b0501109001700008010b50400d04420700008010030400ba38207000470200400c0b0457b7000080100332c0b004057000041fc1002c110807e7
  | 7, 4, 9 => 0x801003a440b0442070004767008010030400b7000080100302c200056f7000085141002cb80702070000842c030400b04420700008010030400b1b82070000801003040bf13c20700008a40030400b044207000470200400c100b41170000801003040c20782070000844c03034110800170000800c0b15411080017000470200400c10124117000720200400c0b0440170000801003041ca044207000000105200c0b044016
  | 7, 4, 10 => 0x42e80302c11080017000080100304012044207000080100302c1c0040570000800c1027c1107020700008010030cc0b1b820700047020042001002c1170004211c080100302c117000620200400c0b004057000470200400da00400b700008010030400b2202070000400c0b0e42000405700008068030400b04420700008012251280b04420700008544030400b0d868700008012920400b044207000080400b16411070207
  | 7, 4, 11 => 0x470211300c100341170000400c7c0400b044207000080101002cc207420700047020030400b1541170000400c3b02c11a5820700008a54030400b04420700008a50030400b044207000080f0030400b044487000080100302c11005dd700008010030401608005700008224030400d04420700008030030400b0c805700293010030401404420700008010105542807420700008010070400b1f80570000800c0b0441c004307
  | 7, 4, 12 => 0x80100302c11a68207000080100302c3900405700008010032fc11080017000080100302c5808005700047010030400b0e40570000801003a640b0442070000400c1009c110782070000800d140400b04420700008a60030400b04420700008010030400b0b0227000470200400c1002d6f70000400c7f040110782070207301c1002c0d044208000080100302c111e405700008010031580b04424700008a5c030400b044207
  | 7, 4, 13 => 0x800c9704011078207000041fc1002c11074207000080129f04017044207000080129e02c1113820700008010030400b0b08c70000801003a740b0442070000400c3702c110e4207000080100302c1400405700008010030400b0469c700047010ba00c1002c1170000800c1002c1143c20700008010035e0110043070000800c10a6c0b044207001330200400c1002c057000080103402c11080017000041480302c11138207
  | 7, 4, 14 => 0x80100302c11a8c20700008a88030400b044207000080f00302c1113820700008010037540b27820700047020040d01002c1170000801003042a104420700008010031580b0800570000400c7302c110900170000801003448110800170011b0300302c11080017000470200400c102fc117000080100302c96004057000082440400c0b0040570000400c0b04439080017000040402702c11074207002a0010030400b13c207
  | 7, 4, 15 => 0x1a25a4470200400c0b700008010030b01e13820700008010230400b0b02070000400c1005011080927000080100304011a982070005200c1002c11070207000720200400c0b080017000940100304069044207000080100305c11004307000080100304016044207001a211c0800c0b0441c700008010030400b046a570000801003040690b020700008010030400ba90207000080113d0400b0b07e7000080100304086044207
  | 7, 5, 0 => 0x8010030404904499700008010070400b2f020700008010b50400b0b0207000080100302c116c80170000400c1002ea9aa0207000040941002c1108024700008011452e40b2e02070004746c0c00c1002c1170000801003040060b0207000080100302c5804420700047010030400b04439700094010030400b0800570000400c10140110e42070000400c1002c710e420700008010030400b046a770000825c1002c11074207
  | 7, 5, 1 => 0x4068030400b044247000080100302c7908005700008010031280b2f02070011b0300330c0b0442070000801003040e30443070000400c1002c11ab02070000400cc302c110e42070007211c08010030400b7000470200400dc002c9e7002ab0200400c1002c1170000400c1002c110e47a70000800ca50400b0b02070000400c1002c5d1502070000800c0730c0b044207000080100302c11aa820700008010de00c10078207
  | 7, 5, 2 => 0x8010de0400b0742070000800c100b01e07020700008010030400bac820700008010030400b0040570000817c0304011078207002b10200400c1002c11700008010031580b04420700008010037000b2787a7000080101005c11ac020700008012af0400b04420700008010030405407820700008010030400bab8207002ad010030400b04420700008010030423c044207000080100b0b04e0742070000400c100d411080247
  | 7, 5, 3 => 0x801003590960b02070000400c0b044391f801700008010030400b0b02070000412c030400b0800570000801003042b604420700008010030400b0809b7000080101002c11ad420700008010030403a0444870000400c1002c02080057000080100e0400d04420700008ad0036400b0442070000400c1002c3104420700008010031cc0b00405700008268030400b080057000080100304011acc207000084d0030402d044327
  | 7, 5, 4 => 0x80100302c119440170000400c10a240b13c207000000200704006044206000080100302cc2080017000080400b0b01d07020700008010030cc0b0b02070000817c1002c1107420700008010030401124c20700004148030400b044327000088300302c11ae020700094010030400b044207000080100302c11adc2070000801003554280800170009c010030400b044207000080101016411080307000080101002c54074207
  | 7, 5, 5 => 0x200400c0b2787a600004514ba0400b2e0207000470200400c10554287000080100302c11af8017000084d00400c0b00405700008af4070400b04420700008010033280b0b0207000080100302c111e4207002bc01003040140442070000801003041a804430700008aec0302c11ae8207000080103802c1113820700008010030401107822700008ae4030400b04420700008010250400b080057000080400b15459044207
  | 7, 5, 6 => 0x8378030400b0d82070000400c2702c1108001700008268030400b0442070000801003b080b2782070000400c7f02c110800170000801003040110788c70000801c1003417044207000470200400c1002cc27000082941002c110807e700008010030e811138207000080100304035080057000081e0030400b044327000080100302c111a109700008012c10400b04420700004b00030400b0442070000801003042bf044207
  | 7, 5, 7 => 0x8010034dc0b0040570000801003042c5044207000080100330c0b308207000080101082c11074207000084d0340400b0443270000412c030400b0442070000801145040bf2e0207000042a4030400b08005700008011450400bb10207000080100302c010140070000400c1002c110e4997000032c0970400b0442070000801003042c3044207000080101002c110742270000400c1002c0204420700008010030420e044207
  | 7, 5, 8 => 0x8010030401e08005700008010230401107820700008010250400b04420700008010030400b3100570000800c9702c1108001700047010031fc1002c117000041cc1002c11080ac7000080101002c110748c700152010030ec0b0b020700008010030400d25420700004148030402d044207000080113d040110787e7000080e01002c110702070000400c1002c5d08005700008010105e05904430700008b18030400b044207
  | 7, 5, 9 => 0x400c1027c110e420700008118070400b0b020700008010b504011078207000080100301c0b004057000084d00400c0b044017000040400b164110e4207000000200302c1c0040560000801c1002c11b24207000080114c00c0b004057000080101002d800740570000400c1002c11946c870013400c1002c110e4327000045141002cb80e42070000800c100e8110702070000801003042c704420700047010030402702c117
  | 7, 5, 10 => 0x817c030400b13c2070000801003042cb044207000470200325c1002c117000080600302c1113820700008010de00cce02c20700008010030400b40c20700008012ca00c1002c117000080114c1280b08005700151250030400b0d8207000080100302c1113848700008010ae0400b08005700004378cf00c1002c2070000400c0b044390043070000801003040350442070000800ca50401107820700008010101a411074207
  | 7, 5, 11 => 0x801003b400b044207000080101001811074207000080100e0400b0b020700008010030400b2bcf470000400c1002c11b3c207000080100302cb8004057000080f0800400b044207000042a4030400b044207000080101002cb2044207000080100302c11004007000080100302d50138057002ce010030400b0442070000801003042cd0a0207000080101002c1d08005700008010110784e07420700008010030400bb30207
  | 7, 5, 12 => 0x800c0b1381c08005700008010030412f04420700008010037f4960442070000400c10b500b044207000080100302c58044307000082941002c1107420700008010030400bb4c207000080100302ed2044017000000200400c0b07c0160000400c1002c5d044207000080101002c171f80570000801051040170b020700008010030400b32420700008010034dc0b04401700008010de00c0b080017002d10200400c1002c117
  | 7, 5, 13 => 0x47020047cc030400b700004b64030ec0b0442070004702004378030400b70000800c0b0b01c080017000080100302c240040570000817c0302c110800170000801003046340780170000800c1002c110704870000801003042d80442070000801003b5c0b04401700004148340400b044207000080100304011078207000080100302c54080017000080100302c11b58017000470200400c0b0b04e70000400c1002c4fb54207
  | 7, 5, 14 => 0x412c030400b2f020700008010030400b046e07001a211c0400c0b044397000080114c1280b04420700008010030401e1f80570000800c1002edfb7820700008010ae0400b0442070000800edd0400d04420700008268030400b2f02070000800c1002d50070057000080100302c110040570000801003042dc04420700008012db04017044207000080101002c11602da700008040110781d07020700008010030cc11078207
  | 7, 5, 15 => 0x80103302c1107420700152010030ec0b40c20700047020030400b0b01c7000470205f00c1002c117002e2010030400b044207000080100302c1135c01700008010030400b13c8c70005a01003040140b0207000080100302c1f13820700008011642581107420700008010bb0400b044207000080101002c1107420700008010030400bb8420700008010033281107820700008010037000b1ec207000470200400c1002c547
  | 7, 6, 0 => 0x800ee60400b044207000080103f0400b0442070000800c100b411080327002e5010030400b044207001690200400c0b1382070003c00c1002c110e420700008010ca02c11074207002e40200481c1002c117000080101002c1d1f80570000800c0b0444e07020700008010030400b080be700000068030400b044246000080100302c11088017000080100302c11138af700008010030405e0b020700008012e30400b044207
  | 7, 6, 1 => 0x8010030dc690442070000400c0b04439b9c207001a3010030400b2ac207001a20200400c0b0b02070000806003040170442070000400c100b01e0e420700152010030ec110782070000800c1002c1f070207000000200e0400d04420600008010030407007820700008010036400b004057000080100302c112300170000801c1002c06044207000080100302c4e0c80570000801c1002c11080c47000080100302c11090017
  | 7, 6, 2 => 0x8010031a41108001700008010030dc0b080057000080113d02c111f801700008010030400b046ec7000420200400c0b0457b70000800c1002c11070af70000800c1002eeb04420700004ba8030400b04420700000148030400b04432600094010030400b04468700008010032801002c2070000800ee90400b0442070000400c7f0409f0442070000801003ba00b04420700008010030400b0b06870000400cb00400b080057
  | 7, 6, 3 => 0x8010030400b31c20700169020030400b0702070000801003bbc0b044207001520103b02c11074207000080102302c11080017000080101002c700742070000801003040c60442070000801003040a30800570000001003040270a020600008012ee0400b044207000085440304036078207000080100330c0b044227000081180704011078207000042c0b50400b04420700008010030400bbb420700008010800403a044207
  | 7, 6, 4 => 0x470200400c101a4117000080100302c114b820700008010b502c11080017001a20200400c0b04401700008010030400bbd0207000080100e040110782070000400c1002c11bcc207000080100301811080017002f2010030400b044207002f1010730400b0442070000800c1002c1c0c8057000080104a02c11bc02070000801003040bc078207000080100381c0b044017000080100302c20004057000040400b0b01d0e4207
  | 7, 6, 5 => 0x470200400c1002c057000470200400c110784e700004be4030400b044207000080100304050080057000470200408c1002c117000081180400c0b00405700008010030400bbe0207000080100302e270800170000400ef70400b044207000080114c1280b2f020700008012540400b0442070000801010bd81704420700008010840400b0447e7000085441002c3607420700008012f50400b0442070000800ca502c11080017
  | 7, 6, 6 => 0x800c110781c08001700047020042d41002c1170000801003bfc1002c1170000433c030400b044207000470200400c1001811700008010030400b046fe70000400d642c0960442070000400cb00400b044207000000200400c2d04401600008830036400b0b0207000080100302c1160001700008010030400bbf42070000400c10bf011bec2070000800c1002c11be8207000080101002cbc074207000080d01002c11080327
  | 7, 6, 7 => 0x8010030400b0465c70000801003040cb080007000080100302f0204401700074010730400b0b0207000080100b45c110800170000400c100504f0a020700008c04036400b04420700008010800400b044487000080100302c2ca3c207000080100330c0b08005700047020032941002c11700008010030dc0b044207000080102330c0b0442070000801003c000b27820700008010030400b1e805700008010033380b044207
  | 7, 6, 8 => 0x4702003040110781c70000802c110741c0800170000801003040c80442070000400c100e8110e420700008010037180b044207000085145f0400b2e020700008010030400b047057000080101002c5915020700008010035e00b00405700008010031280b004057000080100302c11080017003040100302c11c0c207000470200402c111381d700008068031580b044207000040e01002c110e42070000801003040a3044207
  | 7, 6, 9 => 0x470200400c1002c1170000801003c1c0b04420700008010030405004420700008010030400b1c42070000800cb902c110702070000c00c1002c1108022700008010030400bc18207000080100302c7e0040570016911c08010030401e7000089801002c1107420700008010030b41113820700008010031241113820700008068030400b0b0207000000100302c3900405600008010de00c1002c0f7000080100302c110880a7
  | 7, 6, 10 => 0x800c0b0441c0817b7000470201002c110741c7000470200400c3302c117000080100302c170040570000801003c400bc3c20700008c38030400b04420700135010030400b090057000080108002c111382070005a010100501107420700008010030400b0470d7000080130c0400b044207000080100304011c2c207000080100304095078207000080130a02c11c2420700008010030400b047087000470200400d64258117
  | 7, 6, 11 => 0x8030030400b044227000080114500c1002c687000080100302c4e0816f7001a20200400c110782070016911c080101002c1d70000400c10c48140442070000844c03034111382070000800c0b1541113820700008010030400b1b801700000020040d00b0440160000801010178110742070000801003040db078207000080100330c0b044207000085440400cb902c20700008010030400b0447a70000801003c440b044207
  | 7, 6, 12 => 0x42e80302c11138207000080101002c11c5c2070000801003043160442070000800c100b41107020700008013150401704420700008c50030400b0442070000412c070400b0442070000800c1012411070207000080101002c950742070000801003040692782070000400c0b13839080057000740200400c0b00405700008010030400b047137000080100302c01014a67000080100304011078687000470200400cca02c117
  | 7, 6, 13 => 0x80100302c111f8017001a20200402c1107420700004040110781d0e4207000082001002c11070207000420200302c1107020700008010030400b2640570001800c1002c110e4207001020213400c1002c117000080101002cdb0742070000801003104110800170000400c0b0b03908001700008011450400b2e08c70000400c1002c110e4487000080100302c7008001700008010030400bc64207000080131800c1002c207
  | 7, 6, 14 => 0x81180702c11080017000080103402c1113820700008068250400b0442070000400c10c7414044207000001c8080100302c01600008010032fc1113820700004030030400b30820700008010030400b0471c7000080100b0441d11020700008010030400b34c207000080101002c1107468700008010030400b3482070000400c1002d500e405700008544030dc0b0d820700008010030431b04420700008010030400b0471a7
  | 7, 6, 15 => 0x8010037000b080a6700008358070400b04420700008010030400b047207000475480400c3b02c117000030400b07039080057000080101002c11c7c207001a3010030400b13c207000470200400c1002c707000080100304011c7820700008012700400b0447e7000080381002c0d0442070000800c1002c1c0816f7000084d00400c0b1b801700135010030400b044247000085440302c3608001700008010035e011138307
  | 7, 7, 0 => 0x8010030409f0800570000400c0b0444e0e4207000080100e02c1108001700008013210400b044207000088300364011078207000080680304035044207001a30200400c0b004057000ba00c1002c11070207000080101002c59080057000080100302c1d004057000084d0030400b0c8057000080100302cbc080017000080113d0409f0447e700008010030400b088097000080100302c580b020700047010030400b0b0397
  | 7, 7, 1 => 0x740107304011078207000080100301c1002c0f7000080101002c11c8c207000080100302c110800a700008011a60400b0447e70000400c1009c0b0a0207000470215100c1002c367000080108400c0b0040570000400c10050111c0207000000200400c0b1e4056000470204601c1002c117000080100302c010c0057000080100302c11c88017000080105105c110800170000801003040cd0442070011b0300302c11138207
  | 7, 7, 2 => 0x80d01002c110702070000800ca50409f04420700004ca0730400b044207000470200400c1002cbc700008010030400b36420700008010031580b0b0207000720200400c0b13820700008010030400b04499700008010030400b63c05700008010030400b36020700008013270400b0442070000400c1002c11c982070000800c102fc11070207000080100302c1114c20700008010030400bc9420700008010030400bc90057
  | 7, 7, 3 => 0x47020041441005c117000080100302c0120c0570000801003040d10442070000801003cb00b044207000080100302c111d401700008010030406e07820700008010030400b0472b700047020040381002c117000080100302dc7138057000088319002c1107420700008010030400b36820700008010030400bca820700008010b504096044207000080100304011ca42070000400c1002c1f0e42070000800c105e011070307
  | 7, 7, 4 => 0x400f3102c11cc0207000080100302c2d044017000084d0030400b04432700008011450400b2e02070020d030030400b04420700094010030400b0b0207000030400b0441c0e4207001520100302c11cbc207000720200400c1002d5070000801003cb80b0442070000400c1002c110e4af700008010030400bcb42070000400c1002c112f420700008068030401107820700008012d91280b044207000080105100c0b004057
  | 7, 7, 5 => 0x84d0030cc0b04432700072020030400b0702070000800dc002c9e07020700008010030409f044207000080101002c6e074207000470200302c110700170000400c1002c390c805700008010030400bcd40570000400cb00400b25420700169010030400b0e42070000400c1005011cd020700008013330400b044207003320200400c10b481170005a0100305011080017000080101002c590442070000800c070400b0c8057
  | 7, 7, 6 => 0x80100302c95080017000080100302c116240170000801003ce80b0442070000800c1002c11ce420700008010030400bce020700004148030400b08005700008010030400bcdc057001a211c080100302c057000080101002c11cd82070016911c080100302c01700008010030ec0b004057000080100302c790b0207000080681002c11074207000080100317811080017000080100302c11004307000080100302c116a8017
  | 7, 7, 7 => 0x620100302c1108061700008010030dc0b04468700340010730400b044207000042e8032e40b04420700008010033289f04420700008268030400b0b02070000801003554281382070000400f3f0400b044207000041cc1002c11cf820700008010841280b04420700008010030400bcf42070000400c1002c11cf0207000471680400c1005011700008cec036400b04420700008010de0e01002c20700008010030400b0440f7
  | 7, 7, 8 => 0x11b00c1002c1143820700008010251580b0442070000412c030400b0b020700345010030401404420700344010030400b044207000080100302cc21382070000400c11078390800170000800c1002c11b58327000080100302c6604420700008010030400bd0c207000080100318c11080017000470200400c1017811700008013420400b044207000080117900c0b0440170000800c1002c11d04207000080100302cdb080017
  | 7, 7, 9 => 0x88300400c0b00405700008010030400bd24207000080100330c5e04420700008010032e4bf0442070000400c0b174580442070000801003d200b044017000080100304011204207000470200400c1002c957000080100302c111b80170000400c1002c11d1c20700008010d40400b044207000080100302c111a001700008010030400b080097000080f0030400b08005700008c54070400b04420700008013460400b044207
  | 7, 7, 10 => 0x801003d2c0b278207000084d00400c0b0b0017001a211c080100302c1170000801003160110782070004701003040110783970000402c11074390800170000801003040141c020700008010030400b2f09970000800c1015411080307000470200400c1002cdb70000800c0b0441c1a8207000082240400c0b0440170000801003d280b04420700008010250400b0b0207000080100315835044207000470200400e7302c117
  | 7, 7, 11 => 0x8010030400bd482070000800c1002c11d442070000400c2702c11138207000720200400c1002c327000080101002c11d4020700008010030434f04420700008010030420502c207000080100302c4e78c2070000800c105542807020700008010030400bd380570000801010a841107420700004148030400b0442070000800c0b1ac110800170000400c7f02c1113820700008010030400bd342070000800c1002c11d30207
  | 7, 7, 12 => 0x470101002c11074397000080101002c1122c207000080100304011d5820700008010340402d04420700355010030400b04420700008010030400b04754700008010030400b0475370004b268030400b04420700004030030400b044227000080129e0400b04420700008010030400b7fc20700004148030cc0b044207000720200400c1002d6f70000800c1002cc20702070000400cb902c110e42070000801003040350b0207
  | 7, 7, 13 => 0x801003d740b0442070000400c1002c5d0b0207000080135c0400b044207000080f0030400b04420700008d6c030400b04420700008010030401e0040570000400c1002c393982070000800c9702c1113820700008010034dc0b0b00170035a0101002c11d64207000080100304011d602070000801003158110782070000412c101280b044207000080100b160110742070000400c0b044390817b70000800c1002c11d5c207
  | 7, 7, 14 => 0x8010030400bd88207003610200400c1002c1170000400ce70400b04420700008010030402c078207000030402702c110702070000400c100b4110e4207000080101002cb8d80207000740107302c11080017000080101002c11d7c207000080101002c11d782070000400c10124110e42070000819c030400b044207000031fc1002c11070207000088440400c1002c207000080107302c111f801700008010030400b0800f7
  | 7, 7, 15 => 0x801003d940b278207000080100302c6e080017000042001002c110e4207000080103804069044207000420100302c110e4207000470220c00d9002c117000080101002c1d0040570200301c100500d044208000080105602c110742070000800f640400b0442070000801003043630442070009401003040110782070000800c105e055044307000081bc030400b044207000080100302c11b9c207000940114500c1002c207
  | 7, 8, 0 => 0x8010030400bdac207000083a0030400b08005700008010030447907820700008010de00c0b13820700008010380400b080057000080136a0400b044207000080114c1280b0b0207000041cc10da40b044207000080680302c110800170000800c970400b044af7003680200400c1002c1170000801003d9c0b278207000042e803040bf044207000080100302c11d98207000080100302c2c0040570000400cb00400d044207
  | 7, 8, 1 => 0x8010250403504420700008dc8030400d04420700371010030400b13c2070005a01003040113c0207000940101002c110742070000801003040e4044207000080101002f70dbc20700008db8030400d0442070000400c1002c390816f7000080136d0400b04420700008010de00c104142070000400c1002c11db0207000080101002c2c0742070011300c10034110e4207000471d0041cc1002c117000030400b154110e4207
  | 7, 8, 2 => 0x8010030400b27868700008010036980b0440170000800c0b0b04e070207000470201a00c1002c1170000817c0302c1113820700008068030400b1c42070000826803040110782070000801003040118d374700008010037000b004057000470200400c1002c6e70000400c1002cec0442070000400c7c02c110800170000801003dcc0b04420700008010030403a080057000080100302c54138207000ea010030400b080157
  | 7, 8, 3 => 0x85309a1280b04420700008010a10400b044207000040d01002c110e42070000801003de40b0442070000400c102fc110e420700008378030400b070207000080100302c2c090017000080100302c112b0017000080100302c1171d7b7000080100304011de02070000412c0304011078207000080108402c11080837001520f0030ec0b04420700004ddc1002c11dd8207000080100b0447907420700008013750400b044207
  | 7, 8, 4 => 0x412c1002c110742070000c00c1002c11dfc207000083a0030400b0442070000800c1002c5407020700008010380400b0442070000801003df80b044207000045304b1280b04420700008010030400bdf42070000801003df00b0442070000801003dec0b04420700008010030400bde820700008010030400b3bc207000080102504011078207000082681002c11074207000420200400c1002c0570000400c105e0110e4307
  | 7, 8, 5 => 0x200400c0b0040560023a0200400c0b04420700008010030400b12005700008010030400b04782700008010030403a0442070000800c1002c117e5dd700008010030400b044ff700008010030409f36c207000080100702c111f8017000080100302c1113822700008010030400be0420700008010030400b8b0207000084d00400c110780170000800c1002df9070057003808980400c1002c1170000400c106dc110e4207
  | 7, 8, 6 => 0x80100302c111388c700072010030400b0e4207001690200400c1002c0570000400dc002c9e0e420700008010030400b3c4207000470100302c110e4017000085445f00c1002c20700008010100781d080057000080127c00c1002c05700008060030400b080057000080101002c11e0c207000080100304103078207
  | 8, 0, 0 => 0x8010030400b045f508200002134010030400b0800580000801003040110a01e08200016808010030400b0b020800008010030400be18110820000200400c10bf00b0442080000800c1002edf0441c0820000200400f850400b04420800008010030400b04651082000010030400b05c110e420800008010030400b047840820000200400c1002c11dbc208000080100302c110b04e082000021ea010030400b044208000080100c00c1002c2c082000020040400b0444e074208
  | 8, 0, 1 => 0x200400c0b0b020005c0000008010030400b04448700008010030400b080050020000200400c100cc0b04420800008010031cc1002c110820000200400c1002c1115020800008010030400be20110820000200400dc002c11138208000000200400c0b13820015c000200400d640409604420800008010030438702c110820001d00400c1002c110e420800008010030400b13c360820000200400ce302c1108001800008010030400b04420afa00002004378030400b044208
  | 8, 0, 2 => 0x8010030402702c110820000200400c1002c11d6420800008010031fc1002c1108200002151010030400b0b020800008010030400b046fb0820000200400c0b04436080018000080121800c100441e0820000200400c103280b044208000000200400c1002d50015c000200400c10e240b04420800008010030400b5ac1108200000008010100441e07420700008010034dc1002c2001600000008060030400b0442070000800c1002c110b01c082000020040400b04428074208
  | 8, 0, 3 => 0x800c1002c11071ef0820000200400c070400b080058001a3010030400b0443908200002113010030400d04420800008010030400b15411082000020037001002c11070208000084d00400c1002c11082000000470200400c1002c2c700000020030400b07020015c000200400c1002c2c07820800008010030428902c1108200002004530030400b0800580000400c1002c11074390820000200400dd40400b04420800008010030438a02c1108200054494010030400b044208
  | 8, 0, 4 => 0x8010034dc1002c110820000200400c1002c111b420800008010030400b2e0200160005480400c100ec0b04420800008010030400b044200020000200400c105541107820800008010030400b578110820000200400c1002e8104420800008010030438d02c1108200011c08010030400b044368000080138c00c1002c11082000000080100302c11138207000084d00400c3302c110820000200400c1002f8b0442080000400c1002c110e4200c20000200400c0b63c11080018
  | 8, 0, 5 => 0x8010105540b0441d0820000200400ed70400b044208000000200400c1002c112bdc00cc808010030400b04420800008010030400b370110820001d00400c730400b04420800008010030400b046d60820000105100c1002c110e4208001350200400c0b04420006000e3808010030400b04420800008010030400b0465f0820000200400c1002d500b0208000080100302c0d044200060000200400c1002ed2044208000000200400c1002c1f081c00020030400b0441cb78208
  | 8, 0, 6 => 0x801003d2c1002c110820000200400c1002c11080058000470200400c1002c0d0460000200400c0b540111e4208000005a408010030400b081c000200400c1002c4f0a0208000080114500c0b0444e082000020040300304011078208000080100301c1002c11082000020044f4030400b0b020800008010030400b080240160000000800c1002c11070207000080100302c11138200060000238f010030400b0442080000801003040118d01e08200002004530030400b044208
  | 8, 0, 7 => 0x80100c0400b0441d0820000200400c1002c111ec20800008010030439002c1108200011c08010030400b0444e80000400c100ec0b050110820000200400c1002c112e020800008010030400b0442035e00016808010030401107820800008010030400b04696082000010030403b02c110e4208000000200400c1002c32015c0011d350200400c1002c1180011b0100c00c1002c110820000200400c1002c117b8208001350200400c1002c710820000100c00c1002c1113c208
  | 8, 0, 8 => 0x8010030419002c200160000200400c1002c110808c80020c010030400b044390820000200400c1002c110802480000800d960400b0441c0820000200400c1002c11b5420800008010035b81002c110820000200400c1002c117e4208000000200400c1107820005c00168080101002c1107420800008010030417802c540820000214500c1002c11070208000080100302c110a020006000020030400b0441c08001800008010030400b0442008a0000200400c1002c3a044208
  | 8, 0, 9 => 0x80113d0400b044201fa0000200400c1002c11bc02080000011c080100304011079c00000080100b0441d08001700008010030400b0b0205be0000200400f670400b044208000470200400c1002c110a20000200400f650400b04420800008010030400b0b0200ca000021510100304011078208000080130a00c1002c11082000021510114500c1002c20800008010030431202c1108200002113010030400b0b020800008010030400b0479208200002004e44030400b044208
  | 8, 0, 10 => 0x400c730403b02c1108200096808010030400b04420800008010030400b04667082000000080100302c110817b7001a20200400c1002c1108200000047020040400b0441d7000080101002c110781d0820000200400c10c740b044208000080114c00c1002cbc0820000200400c1002ea904420800008544040400b0441d0820000200400e070400b04420800008010030400b0470308200000008010032e40b04420700008010030400b0447e016000c10080100302c11138208
  | 8, 0, 11 => 0x400c1002c110b039082000020044f4030401107820800008010030400b0447008200046c080100302c11138208000080100302c1113c4e08200000008010030402d044207000081180400c10018110820000200400c1002c1160020800008010035540b04420006000000080100304049044207000088c40400c100441e08200002046010030400b08005800008010030439302c110820000200400c106400b0442080000801003041500441e0820000200400c0b04420004618
  | 8, 0, 12 => 0x80100c00c0b0442000600000008010030400b0816f700008544030400b044360820000000844c030400d04420700000020030400b15411081c0011c08010030415502c11800008010030417802c200160000200400c101280b0800580000801003040140341108200002394010030400b044208000080101002d500441d0820000200400c1002f020442080004702226010030400b04600000008010800400b04420700000108080100302c11081c0002004514032e40b044208
  | 8, 0, 13 => 0x10ba00c1002c11081c0083408010030400b0442080011b020030400b0441c0820000200400c1002c201f805800008010030400b2782808200002396010030400b0442080000800c1002c1113c1c0820000200400c10e540b044208000088f8030400b0441c0820000200400c1002c112f020800008830030419002c11082000010037001002c110e420800000010030400b0e420015c00020044f41002c1107420800008010030425302c110820000200400c970400b044208
  | 8, 0, 14 => 0x20040d01002c11081c00021130100304011078208000000200400c102fc11081c000200400c1002c170800580004702004030030400b04600002004884030400b04420800008e640400c1002c110820000200400c1002c110822980023211c08010030400b046000108080100302c1108001800008010030400b04734082000168080100302c1108001800008e600400c1002c1108200002046010030400b0442080000400c1002c110e6a80820000200400c10e5c0b044208
  | 8, 0, 15 => 0x10030400b04439081c0002151010030dc0b044208000080100304014044280820001d008010030400b08005800008010030417802c1108200054808010030400b0b02080004716808010030400b0460000200400c101280b04420800008010030400b0800529a0000200400c100441e08032800008010035900b0444e0820000200400c1002c2c528208000080107301c1002c11082000e0008010030400b044208000000200400c105e0110c1c000200400f100400b0b0208
  | 8, 1, 0 => 0x1c808010030400b081c0000008010037000b2782070000011c080100302c11005c000200400c0b0441e080018000080101002c11074200ca0000200400c1002c2c070208000080105f00c1002c110820000200400c1002c11a0020800008010030400b044201fa0000200400c10b340b0442080000844c040400b0441d0820000200400c250400b044208000085440400c0b044200060000011b030030400b04420700004514ba00c1002c11082000d1408010030400b044208
  | 8, 1, 1 => 0x1a30200400c1002c2001600011c08010030413b02c11800008010039481002c110820000200400c1002c1d08005800008010030400b0466c0820000200400c1002c112542080004702151010030400b0460000200400c1002c2c0e4208001520200400c3b02c110820000200400c1002c170442080000800d640400b0441c0820005a4470200400c1002c118000084d00400c1002c6e0820000200451403040bf04420800008010035901002c112be00011c080127c00c1002c118
  | 8, 1, 2 => 0x400c1002c110e5e808200002004b64030400b04420800008010030400b2582c08200011c080100302c11138208000080100302d50044200060000200400c1002c1195c20800008010030400be68110820000114500c1002c110e420800008010030400b044db0820000200400c1002c200c005800008010030400b047220820001d008010030400b04420800008010030400b0502c0820000200400c1002c11080a680000400c1002c110e42000600011c08010030400b0441e8
  | 8, 1, 3 => 0x8010030400b1241108200054808010030400b40c208000080114c00c4a02c110820000000801003041550a020700008010030400b0470908200011c08010030400b54011800008010030400b046b808200002279010030400b044208000080105100c1002c2001600002004530070400b044208000080139b00c1002c11082000020044f40302c1108001800008010030400b044201d60000200400c0b0449e13820800008010030400b160110820000200400c1002c11930208
  | 8, 1, 4 => 0x8010030403b02c2001600002004210030400b044208000080139c00c1002c110820000200400c1002c1108030800008010030400b045aa0820000200401c1002c112e020800047020044f4030400b0460000200400c101580b04420800008010030400b04420b6a00011c0800c1002c11070208001a30200400c1002c110820000200400c0b04420004e28000000200400c1002cc2081c000200400c1092c0b04420800008010030400b0b4110820000200400c1002c11074208
  | 8, 1, 5 => 0x3a00200400c1002c110820000000400c7f0400b04420700008010030439f02c11082000168080100304014044208001520200400c100441e0820000200400ca50400b04420800008010030400b046470820000211300c1002c0d04420800008010030400b0456a0820000200400d7f02c1113820800008010030400b04589082000e7808010030400b0442080000800c1002c112781c0820000200400c100441e8c020800008010030439d02c110820005a4470200400c1002c208
  | 8, 1, 6 => 0x801003d201002c110820000200400c1002c11e8820800008010030400b044790820000200400c1002c111b82080000801003040110781c0820000200400c1002c11080688000080100302c1108032006000021130100302c11080018000080105100c1002c11082000020045e4030400b04420800008010030400b0442020e00002151010030400b27820800000010030402702c11081c000200400c730400b0b02080000801003043a102c11082000020030400b03411080328
  | 8, 1, 7 => 0x80100304011078390820000200400c100ec0b04420800008010030400b0477f0820000200400c105e00b0443080004702113010030400b0460000200400c0b0444e5f8208000082240400c1002c110820000200400c1002cbf044208003a60200400c1002c110820000200400c1002fa5044208000080127a00c1002c110820000200400fa40400b044208000000200325c1002c11081c000220c010030400b0800580000801003043a302c11082000548080101002c11074208
  | 8, 1, 8 => 0x80101002c1107439082008010031cc1002c0d0442090000801003040960441e082000020041cc101280b044208000080126b00c1002c11082000010030400b0501113c20800008010030414b02c11082000000080100302c2c1382070000801003040140441e08200046c0400c1002c110e4208000080101002c110741c082000010030400b0444f0e4208002e40200400c1002c1108200011c08010030400b0443280011b0200301c1002c1108200002134010030400b0b0208
  | 8, 1, 9 => 0x20030400b0b01c081c0002004530030400b0b0208000000205f00c1002c11081c00ea408010030400b04420800008010030400b0459f08200000008010030400b150207000088300400c1002c110820000200400fa80400b04420800008010730400b044201fa00002134010030400b044018000080101002c140441d082000020030400b0441c6542080000801003e9c1002c110820000200400d370400b0b02080000002004378030400b081c000200400c0b04436138208
  | 8, 1, 10 => 0x81180401c1002c110820000200400c1002cb80b0208001350200400c0b0444e082000020040427e02c110742080000400d640400b044390820000200400c0b03411138208000080113d00c1027c110820001d008010730400b0442080000800c105cc0b0441c0820000200400e700400b04420800008010034dc1002c11006000020030400b0443607020800008010030400b0b020016000ea808010030400b044208000080100301c1002c2c082000020040400b25811074208
  | 8, 1, 11 => 0x8010030400b044202b20000200400c0b0442000490800008010030400b044010160000200400c1002c116602080000400c730400b0444f0820000214517c030400b04420800008010030415502c280820000214c268030400b0442080011b0200400c1002cc20820000200400da60400b04420800008010031cc100441e08200000008010030400b04422700008010037001002c20016000020040400b0441ddbc20800008010030400bb7c1108200002151010030400b0d8208
  | 8, 1, 12 => 0x200400c101a411081c00000080113d0400b0447e7000080100302c1107020006000021340100304011078208000620200400c0b04420006000020041cc1002c1107420800135020030400b0441c0820000200400c1002c110b02080000800c1002c0d0441c08200000008010030400b0448c7001520200400c0b044200060000200400c1002c2c08024800008010030416b0441e08200002004530101280b044208000045304b00c1002c1108200002004eac030400b044208
  | 8, 1, 13 => 0x8010070400b05c110820000200400c1002c1186c20800008010030400b045ef082000020040400b0441dd6420800008dc40400c1002c110820000200400c1002c1109001800008010037001002c1108200000008010030400b080057000000200400c110784e081c0000008010230400b044207000080100302c110a04e08200011d520200400c1002c11800008030030400b044200ca000020030400b0444e0702080000801003eb01002c110820000200401c1002c110807e8
  | 8, 1, 14 => 0x400c1002c11278390820000200400c0b0501108001800008012bd00c1002c11082000eb408010030400b04420800000020032941002c11081c000200400d3704011078208000080114500c1002c1123200011c08010030400b0441c8000084d0040400b0441d0820004cc08010030400b04420800008010030400b045d708200000008010b50400b04420700008010030400b046a80820000200400c0b04439080018000000200400c1001811081c0011c0400c1002c110e4208
  | 8, 1, 15 => 0x2003040110781c081c0002004530030401107820800008010030414102c110820000200400c10ebc0b044208000470200400c1002c110e60000200400c0b258110800180000800c1002c110a01c082000020910100302c1108001800008010030400d05c110820000200400c1002c11b78208003ae0200400c1002c110820000200400c1002c200141580001b0200400c1002c11082000000080100b0444e07420700008010030419002c2c0820000200400d6c0400b044208
  | 8, 2, 0 => 0x8010035e00b1601108200011c08010030400b25811800008010030400b047b0082000022b4010030400b044208000000200400d6425811081c0002004a7c030400b044208000000200400c1002c11081c0002151010380400b0442080000801003040110782001600011c08010030400b050118000080114500c1002c200160000200400c1002c112ac20800008011370400b0441d0820000200400c0704011078208001420200400c1002c110820000200400c1002c20004058
  | 8, 2, 1 => 0x200400cca02c11081c00020040400b0441d080058000000200400c1002c7e015c000200400c1002c11b2420800008010035540b0444e0820000200400c1002c1140c2080000400c1002c110e420b220000200401c1002c1107420800008010030ed9002c110820000200400c1002c59044208000000201002c110741c081c0000008010030cc0b0442070000801003040112e01e082000020045301002c11074208000084e80400c1002c1108200002004514030400b2e0208
  | 8, 2, 2 => 0x8ec40400c1002c1108200002004514030400b04420800008010030401704428082000020030400b0441c8f420800008010030400b044200060000200400c100441e080248000080100302c11138205ee000020040400b044b8074208000082500400c1002c110820000200400c1002c114e420800008010030400b04420056000022bb0100302c11138208000ea0200400c1002c200160000200400c100dc0b0442080000800d6425c1002c1108200002046010030400b0b0208
  | 8, 2, 3 => 0x200400c1002c70081c00020040400b0441d080248000080116e0400b0441d0820000200400c1002c11ac02080011b0200400c1002c1108a0000200400c1002c117a02080000801003b741002c11082000020030415502c1107020800008010030417802c2c08200002004518030400b04420800008010030400d044200c20000220c010036400b04420800008010030404a02c2c0820000200400d960400b044208000080100c00c0b0444e0820000200400c7302c11080018
  | 8, 2, 4 => 0x80123600c1002c11082000010030400b044360e4208000084d00400c0b044200060003a808010030400b0442080000801003040c302c110820000200400c1002c11ecc20800008010030400b0b0201fa0000200301c1002c110d82080000801003ec81002c1108200011c08010031cc1002c11800000010030400b0b039081c00168080100302c11138208002f10200400c1002c1108200000152010030ec0b04420700008010030400b0800516e0000200400c1002c11081618
  | 8, 2, 5 => 0x11b0200408c1002c1108200011c084d00400c1002c11800008010030400b13c200160000200400c0b0444eae82080005a020030400b0441c082000000080100e0400b04420700008010030400b5c0110820000200400c1064011078208000000200400c1002cbc081c000200400c1002c170b0208000080101a00c1002c110820000200c00c1002c11070208000000215100c1002c36081c000200400c100441e99c208000000204601c1002c11081c000200412c030400b044208
  | 8, 2, 6 => 0x11c080100302c11139c0002004ed4030400b04420800008010030400b0442016e000c1008010030400b044208000080100302c110784e0820000200400c1002c110837480000801003ed01002c110820000200400c1002c113c0208000086b40400c1002c110820000200400c1002c111f801800000020041441005c11081c00021510100302c1113820800008010034dc0b0442000600046c08010030400b08005800008010030400b1a4110820001d008010030400b0b0208
  | 8, 2, 7 => 0x8010030400b1741108200011c08010030400bb4811800008010030400b0450e08200011c08010034dc1002c118000080100301c0b044200060000200400c1005096044208000000200302c1107020005c00020045300302c1108001800135010030400b04439082000020040400b04580074208003b60200400c1002c11082000010030400b034110e420800008010030400b018110820000200400c1002c11080c4800008010106400b0441d0820000200301c1002c0d044208
  | 8, 2, 8 => 0x8010036201002c1108200011c080114c00c1002c118000080100302c112e020006000020030400b0441e070208001a30200400c1002c2c0820000200400c0b540111382080033211c08010030400b0460000005a01003040140442070000801003043b802c110820000200400c1002c2c074208000081180400c100441e0820000215100c1002c11070208003b70200400c1002c11082000010030400b0444e0e420800008010101280b05c110820000200400c0b04420004058
  | 8, 2, 9 => 0x470200400c1002c110160000016911c08010030400b70000400c105e00b17411082000548080f0030400b044208000080101002c17044201fa00016808010030401704420800008010030400b0b0200c200000008010030405e04420700008013ba00c1002c1108200046c08010030400b044208000470200400c070400b0460000200400c1002c11d802080000801003ee41002c110820000200400c1002c1113c208000080123e00c1002c1108200000047020030400b0441c7
  | 8, 2, 10 => 0x8011642d41002c11082000010030400b044280e420800004ddc030400b044390820000200400c0b04420090018000470200400c1002c112e20005e808010030400b0442080000801003041780441e0820000200400c10128110782080000801003eec1002c11082000020460101002c1107420800008010030418c02c110820000200400d640400b08005800008010030400b6242c08200000008010030400b254207000080113d00c0b0444e0820000200400d6402c96044208
  | 8, 2, 11 => 0x801003040170441e0820000213d00c1002c11070208000470200400c1002c11092000020040417802c1107420800008010101280b0441d0820000200400c1002c1100430800008010030e01002c110820000200400c100441e0807e8000000200400c1002c111a1c00020030400b0441c5c82080000800c1002d500441c082000001a20200400c0b04420700000010030401107839081c00023bc010030400b044208000080105100c1002c2c08200000008010030400b36c207
  | 8, 2, 12 => 0x80132800c1002c110820000200400c1052c0b0b020800008efc0400c1002c110820001d00801003040110782080000844c0400c0b0444e0820000200400d640400b0442080000800c106400b03411082000020040400b0441d0807e8002150200400c1002c110820000200400c1002c115b420800008012db00c1002c110820000200400c100ec0b0b02080000801003ef81002c110820000200400c1002c11ef4208000000101002c1107439081c000200400c1002c111c4208
  | 8, 2, 13 => 0x88300400c1002c2c08200002004268030400b04420800008010030400b278200160001d0080101002c11074208001a211c08010030400b04600002004530030400b04499800008f080400c1002c1108200000008830036400b044207000470200400e070400b04600011c08010030400b080058003c10200400c1002c110820000200400d9002c11080018000080101002c170441d082000f0008010030400b04420800008010030400b0467d0820000200400c0b0444e080328
  | 8, 2, 14 => 0x1a30200400c100441e082000021bf010030400b04420800008010032c01002c1108200000008010030400b1b82070000801003040110781d082000020030400b0441c08032800008010030400b2e09e08200002301010030400b04420800008010030400b047c308200002004678030400b0442080000844c030400b0441c08200054808010030403a044208000470200400c106400b0460000200400c1055c0b044208000001d0041cc1002c11081c00010030415502c110e4208
  | 8, 2, 15 => 0x80101002c1107420b6a0000200400c1002c11278208001a3020040400b0441d082000020d6010030400b044208001340105200c1002c110820000200400c100441e5a8208003400200400c1002c1108200011c08010030400b04420800008010030400b0473e082000020460100302c1108001800004030030400b044390820000200400c1002c11720208000080100304011078200c200068c0400c1002c1113c208000000201a00c1002c11081c00020041441002c17044208
  | 8, 3, 0 => 0x8010030400b178110820000200400c1002f70044208000081940400c1002c200160000200400d7802c110800180011b0200400c10178110820000200400c4a02c11080018001520200400c1002c1112200011c081180400c1002c1180005a010030400b050110820000200400c10bd80b04420800008010030400b047c5082000020041440304011078208000080101002c11074200c2000023c4010030400b0442080005a010030400b044390820000200400c1002c110807a8
  | 8, 3, 1 => 0x135010030400b044200920005440400c1002c110e420800008010030417f02c1108200011c08010030417802c118000470200400c101280b046000e00470200400c1002c118000080100302c110807e006000f1c08010030400b04420800008010030403b0441e082000020045141002c112e020800008010510400b0441d08200002004170030400b080058000000100302c110e420005c00d6808010030400b04420800008010030400b047c60820000200400c1002c118d4208
  | 8, 3, 2 => 0x8010030400b770110820000200400c0b04420004a6800008010030400b0d82001600011c08010030400b0447e800008010100ec0b0441d0820005d808010030400b0442080000801003f241002c11082000548080100302c11138208000000200400c0b16011081c0000047010030400b04439700008013c800c1002c11082000010030400b0441e0e4208000080100302c17044200060000200400c1002c11c3c20800008010037001002c2c0820000200400c1002c11082c88
  | 8, 3, 3 => 0x8010030400b044202660000200400c1002c11654208000000200400c5602c11081c0002004170030400b044208001a30200400c1002c4f0820000200400c1038c0b044208000470200400c1002c170460009a008010030400b0442080000400c1002c110e7300820004d408010030400b044248000080100302c111381c0820000220c0100304011078208000081940400c1002c11082000010030415509c0b0442080000800c1002c11070207760001d0080100302c11080018
  | 8, 3, 4 => 0x44f4030400b044390820000200400c0b05011138208000002500400c1002c11081c000220c0101002c11074208000000200400c1002c2c081c0002004c54030400b044208000080100302c11138390820000200400e5d0400b044208000471d008010030400b0460000200400d640400b25420800152020030400b0441c082000010030400b540110e420800008010030436902c1108200000008010030400b00405700008030030419002c110820000200400c1002c115f8208
  | 8, 3, 5 => 0x8010030400b6a0110820000200400c1002c1185c208000080108400c0b044200060000200400c1002c4e080058000000200400c0b04479081c000200400c0b04420004308000080100302c960444e0820000200400c105cc0b04420800008010037141002c1108200068c080100302c1108001800008010030400b04436082000023ca010030400b044208001350200400c1002c200160000200400c0b0441d080018000084d0030400b044200ca0000200400c1002c0d080058
  | 8, 3, 6 => 0x470200400c1002c116aa0000233b010030400b0442080200400c070400b050110824000200400c100442c078208000080114500c1002c2c082000020030400b05011070208000000209a00c1002c11081c000200400c0b045c71382080000400f310400b0443908200011da30200400c1002c118001a30200400c10140110820000200400c1002c2c080018000470200400c1002c110760000200400c1002d8f0442080000800c1002c11070390820000200400c1002c11c90208
  | 8, 3, 7 => 0x8010032001002c110820000200400c1002c11cd420800008db80400c1002c110820000200400c1002c2808005800008010105e00b1641108200044c0400c1002c110e42080000800c070400b044200ca0000200400c1002c11083cb8001350200400c1002c110820000200400c1002c0d0442080000800c1002c960441c0820007c00800c1002c11070208000000104b00c1002c11081c00020041440302c11080018000470200400c1002c110c20000200400c0b04420004838
  | 8, 3, 8 => 0x8010037f01002c110820000200400c7302c1113820800008010030400b04737082000020048d8030400b0b0208001a211c080100302c11082000000084d00400c0b04401700008010030ec0b044200060000200400c1002c111382080004702004144030400b0460000200400dc00401107820800008dc80400c1002c11082000020040400b0442c074208000000200400c1007820015c000200400c1002c116f02080000400c1002c110e4200ca00000008010250400b044207
  | 8, 3, 9 => 0x4030030400b04420092000021ad010030400b0b0208002e411c08010030400b0460000000400c1002c5d044207000080105200c1002c1108200000008010034dc0b044017000470200400c100ec0b0460000200400d9002c1127820800008011c00400b0441d082000000080101002c1d08005700008010030400b045b408200000008010030400b40c2070000801003041b002c110820000200400c1002c11f30208000000200400c100d411081c000200400c1002c11710208
  | 8, 3, 10 => 0x8010030400b0474e0820000200400c1002c116b0208001e9010030400b0443908200000008010030401107820700152020042001002c11082000020031cc1002c1107020800008010030d01002c110820000113d00c7f0400b04420800008f340400c1002c110820000220c0100302c1108001800008010030400b04428082000021340100302c11138208000080100359010034110820000200400c1005c96044208000080114e00c1002c1108200002004ddc030400b044208
  | 8, 3, 11 => 0x8010030400bf38110820000200400c1002c4f0b0208000084d0030400b0441c0820000200400dd50400b080058000080121800c1002c110820000200400c1002c11cbc208000088580400c1002c11082000000080101002c1107420700008010034dc0b0444e08200011c088300400c1002c11800008010030400b04614082000000080114c1280b044207000080115b00c1002c110820000200400c105540b080058000080100302e810444e082000000080100302c11004057
  | 8, 3, 12 => 0x8010030400b04420186000000080100302c1109001700008010030400b044aa0820000200400c0b0444e08005800008010030400b0463d0820000200400c1005011080308000080100c00c1002c200160000200400c0702c1113820800008010030422202c110820000000800c0b0444e070207000080114c00c0b0444e08200002004514030401107820800008010034dc1002c1f0820000200400c100441e0800180011b0200400c1002c2c0820000213a0101002c11074208
  | 8, 3, 13 => 0x8010030400b540110160000200400c102e40b04420800008010030400b047cf0820005480400c1002c110e4208000080100302c112e04e082000020045141002c110742080000801003041d802c110820000200400c105540b044208000080100302c110b02000600002140010030400b0442080005a0200400c1002c20016000020040400b0441d0800180000800d370400b0441c0820000200400c4a02c11278208000088980400c1002c11082000020040400b0441d4e4208
  | 8, 3, 14 => 0x84d00400c1002c110ca0000200400c0b0444e08024800008010030400b046340820008c808010030400b044208000470200400c1002c110b2000010030400b0441c0e420800008010037000b04420006000020030400b0441c080058000000200400c0b08001015c000200400c1002c110817b80000800c070400b0441c0820000200400dd50400b04420800008530030400b0441c082000022bb010030400b04420800008010030400b044208ae000020041440304014044208
  | 8, 3, 15 => 0x470200400dc00400b046000000470200400c1002c0570005a0200400c1002c110820000200400c1002c1e08005800008010030401107820dd2000f4808010030400b0442080000800c1002c112e01c08200002151010030400b080058000080130a00c0b0444e082000010030400b04439dd820800008f440400c1002c110820000200400d640400b0b0208000080100c00c1002c110820000200400c1002fd0044208002150200400c1002c2c082000021510100304069044208
  | 8, 4, 0 => 0x80127c00c1002c110820000200400c1090c0b044208000000200400c0b04420005c000200400c1002c110804880000400c1002c9604439082000020030400b0441c080248000000200400c3702c11081c000200400c1002c35044208000080100302c1113b030820000200400dc00400b0447a800008f4c0400c1002c11082000020030400b045f907020800008010030400b0441f082000010030400b050110e420800000010032c01002c11081c0010808010030400b044208
  | 8, 4, 1 => 0x200400c1002c71081c000200400c104ec0b04420800008010030400b047d708200002151010030400b0442080011b0200400c100441e0820000200400c1002c11ae820800008010030400b044320160000200400c100444f07820800008010030400bf581108200002004514030400b13c20800008010036400b0444e0820000200400c1002c11f5420800008010030400b540200160005a408010030400b04420800008013d400c1002c1108200002134010030402d044208
  | 8, 4, 2 => 0x80114500c0b044200060000213d00ca50400b044208000000200400cc302c11081c0046c080101002c1107420800008010030400b2782c082000020040400b0444f074208000000200400c1002c111e9c0016808010030400b1c02080000400c10bf00b044390820000200400c1002c118242080000400c1002c1194439082000020044f4030400b080058000470200400c1002c2c082000000470200400c1002c117000000200400c1014011081c000200400c1002c11078208
  | 8, 4, 3 => 0x81180400c0b0444e0820000200400c1002c2c8d4208000470200400c1002c1100600040808010030400b04420800008010030400b045720820000200400c1002d500442080000400c730400b044390820000200400c1002c2001464800008010030400b044240ca000020045300304049044208000080103c00c1002c1108200002078010030400b04420800008010030400bf60110820000200400ec20400b0442080000800c106400b0441c0820000200400c1002c11cc0208
  | 8, 4, 4 => 0x8010030400b0b30f08200000135010030400b0442470000844c0400c1002c200160000200400d640401107820800008010030400b04623082000010030400b04439bec208000080113d00c1002c110820004d408068030400b04420800008010030400b044202be0000200400dfd0400b044208000000200400c0b0447e005c0002134010340400b0442080004702004514030400b04600002231010030400b04420800008010037001002c9e0820000200400c1002d53044208
  | 8, 4, 5 => 0x80100302c1113a800820000200400c0b0444e0807e800008010030400b04420192000020045901002c11074208000000100302c1113839081c00020044f4033280b04420800008118030400b0441c0820000200400c1002c11f68208000080101002c110756d0820000200400c1002c11080e2800008010035e00b0444e0820004d00400c1002c110e4208003d90200400c1002c110820000200400c4a02c111382080000068c0400c1002c4f081c000200400c1002c200c8058
  | 8, 4, 6 => 0xc1002c1107039081c000114c00c1002c110e420800008010030400b044200ca0000200400c1002c11f6c2080000844c0400c1002c110820000200400c109dc0b04420800008010030400b044209da000020030417802c110702080000800c101280b0441c0820000200400c0b05c111382080000400d370400b0443908200000008010030400b044997000080101002c110767d08200002004638030400b044208002930200400c1002c110820000200400f310400b044208
  | 8, 4, 7 => 0x80100302c1113c20006000010030400b0443908005800008010030400b0d82c082000020044f4030400b0447e8000470200400c100441e082000020030400b0441c0807e800000020040400b16411081c000200400c1002c110827b800008010030400d044280820000200400c1002c110816f8000000213400c1002c110c9c0000008011450400b2e02070000400c070400b044390820001d0080100302c1113820800008013dc00c1002c110820000200400c1002c11b10208
  | 8, 4, 8 => 0x1350200400c5602c1108200011c08010030400b0444f800074020030400b0441c0820000200400c0b0444ec2420800008010030400b0442024a00011c080101002c1107420800008010032d41002c11082000010030400b044b80e4208000720200400c1002c20016000020030400b05c110702080000801003040112781e0820000200400c230400b044208000000200400c0b044010c1c0046c080100302c1108001800008010030400b0457408200000008010030409f044207
  | 8, 4, 9 => 0x1350200400c1002c2c08200046c080100330c0b0442080000801003f741002c110820000200400c1032c0b080058000080100302c11138200c20000200400c1002c0d0b0208000087a40400c1002c11082000010030400b0443908024800008010030400b1401108200068c080100302c11138208000081441800c1002c1108200002191010030400b044208000080101002c112781d0820000200400c0b0444e07420800008010030400b0442060600011d1b0200400c1002c118
  | 8, 4, 10 => 0x8010035900b044200060001c808010030400b044208000000105200c1002c11081c000200400dc002c1127820800000688470200400c0b045c0054808010030400b08005800008010030400b0b04e08200002004060030400b0442080035a020040400b0441d08200002004894030400b04420800008013de00c1002c1108200002151010030400b044688000080101002f700441d082000010030400b050110802480000400d642c01002c110820009e008010030400b044208
  | 8, 4, 11 => 0x801003040cb02c11082000010030419002c110e4208000470200400d640400b04600002004724030400b044208000000203c00c1002c11081c000200400c1002c11081dd80000800c070419002c11082000021130100e0400b0442080000800c1002c11070200c20009a008010030401107820800008010030400b07020016000010030400baa4110e4208001a3020030400b0441c082000020041440302c1113820800008010030400b0452a082000020030400b0441d070208
  | 8, 4, 12 => 0x1520200400c1002c11082000020044f4030400b36c20800008010ba00c1002c110820000205100c1002c1107020800008010030400b0454a0820000200400c1002c11f7c2080000801003c001002c110820000200400c1002c11080908000080100304178044200c200000008010030402c07820700008010030400b046300820000200400f100400b04420800008010030400b0a02c0820000200400c1002c3908005800008010030ec0b0444e082000af008010030400b044208
  | 8, 4, 13 => 0x8010030400b044c2082000000080101002c2c074207000620200400c1002c11082000010031cc1002c1108024800008010030400b044260820000200400c1002c2c85020800008010030400b258200160000200400c10554110a02080000801003714100441e082000f8008010030400b0442080000801003040110d81e082000020030417802c5504420800008010030400b13c9e0820000200400c1002c2c6b020800135020040941002c110820000200400c1002c14080058
  | 8, 4, 14 => 0x8010030400b045b208200046c08030030400b04420800008010030400b044390820000200400c0b0449e08001800046010030400b044390820000200400c1002c11dd8208000080101002c110d81d0820000204600c070400b044208000080100304017044200c20000220c0100302c1113820800008f840400c1002c1108200011c080100302c110800180000800c100ec0b0441c0820000200400c100441e85c20800008010030400b0441c0820004d4080100304035044208
  | 8, 4, 15 => 0x400c105e00b044390820000220c00c1002c1107020800008010030400b2581108200002091010030400b0442080000400c101280b0443908200011c08010030400b0449e800008010030415502c2c0820007c008010030400b04420800008010030400bf88110820000200400c1002c9f04420800008010de00c070400b0820004d4080100304011078208000080105100c1005c110820000200400c100341107820800008010030400b050110820000200400c0e0400b044208
  | 8, 5, 0 => 0x200400c1002c11083e4800008010030427e02c110820000200400c1002c1171c2080000400c1002c110e4201fa000000000200400c0b004056000000200400c100e811081c004d4080101002c1107420800008010030400b708110820000200400c100441e710208000080101002c0d0441d0820000200400c730400b080058003e30200400c1002c11082000a8008010030400b0442080000801003040110784e08200000008010380400b044207
  | 9, 0, 0 => 0x200400c1002c110807e80000400c1002c110e42070200400c105e00b0442080200400c101280b04420802046010030400b0442080200400c106400b0442080200400c1002c110802480200400c1002c112e02080200400c1002c110800580200400c070400b0442080000800c1002c1107020702004530030400b0442080200400d370400b044208000080100302c1113820702134010030400b0442080200400c730400b044208
  | 9, 0, 1 => 0x46c08010030400b0442080200400c1002c1113c20802004514030400b0442080200400c1002c1108001800008010030400b0442070200400dc00400b04420800008010030400b0800570200400c1002c110b02080220c010030400b0442080200400c100ec0b04420802004144030400b0442080200400c1002c1108030868c08010030400b0442080200400c1002c110742081d008010030400b0442080200400c1002c17044208
  | 9, 0, 2 => 0x2151010030400b044208000080100302c1108001716808010030400b04420802004030030400b0442080200400c105540b044208000080101002c110742070000801003040110782070200400c1002c110a02080200400c1002c111382084d408010030400b0442080200400c1002c0d0442080200400c1002c110d820800008010030400b0b02070200400c1002c1127820811c08010030400b0442080200400d640400b044208
  | 9, 0, 3 => 0x200400c1002c960442080200400c1002c140442080200400c1002c110e42080200400c1002c1107020854808010030400b0442080200400c1002c1108032802113010030400b044208020044f4030400b0442080200400c1002d50044208000470200400c1002c1170200400c1002c11078208
  | 10, 0, 0 => 0x8010030400b044207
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
  | 0, 0 => 0xf000007e0000fc0007f833b301e61e200efb9e7c0d033e4776f00000003ffc001fff003ffc01fff00ff07e03f8fc0fe7fb33f3ee0000000efbc000f0f0c01fbf70000000003000d801c380000000
  | 0, 1 => 0xf0d033fe776f00000003c03301f80e23f03b9fe0ce00079840003b0079fffc000000003ffc00000ceccb79878e03bef79c3c3c3007e0000000000c0d033e4740000000003fffffe000003ffffe00
  | 0, 2 => 0xcc0780388000ee79833b32d801c380efbc00c0d0338000000000000033b32c0000000efbc00c0d033e0070e0000000033b301e61e200ec01e7c0d033e4776fcb6dde543c3c3007efdfcf3c7f9
  | 0, 3 => 0xc0d033e4776fc34d1e47cc4cd219e1c7f1042180ff00f81fc0703f01804003ffe000ffc003fe000000007fffffffffffffffc001fff003ffc0000f00cc07e0388fc0007fbf38001fe1003fec01ff
  | 0, 4 => 0xccfcfb800000cbfff803fcfff27fe3c7f34ca7af00ff07e03f8fc0fe003fffffe0000000000000f00ff07e0000fc0fe7fbfffffffff0000000000c0d033800306cb6dde07fffffffffffc0000000
  | 0, 5 => 0x31cc4f87b89004eef9b33c0ce0000032ff76000ceccb79878e03b0079cfcbf306e2240d24886a3f2fcc1b88903cb2e1b83cbf30062243fffffff0ceccb000000c3fff80003000d801c380cb3585
  | 0, 6 => 0xf000001fb67f3cd1fe703400191d0032d801950ceccb79878e03bef003c03fc1f80fe3f0001fe0f0f0c01fbf7f3c007e7ffc001fff00000000000fefcf00000003bef00033b32de61e380000000
  | 0, 7 => 0xf000007e0308fc0cc7f833800de61c380ec01e7c0d033e4776fcb6d1e57ffc00007e003ffc01f90f0f0c000000f3cf180033b32c060e180efbde10000007fffff000007ffc000c1f80da3f0371fe
  | 0, 8 => 0xffffffffffffc1ffffe3ffff9ffc0d033e4776fcb6000003c3c3007efdc0f006010000007fffff000fffffc3c3cff81023fffffff0fefcf79878e03bef79fcc4cd3e61e3bf1043e7
  | 0, 9 => 0xc0d033800000cb6dd803c3c3cff8102030c3806c0d033e4776f03601804fcbf307fe3c4d24887aff0ffc000000ffcff800003c00000fc3c03c1f80c0cc879838e038ef79ffffffe07efdc0000000
  | 0, 10 => 0xff00fc7ff80f0fc0f81c3c3c3007efdfcf3c600fff0007ffc0003b0079f0340cf91ddbc0cb35850f0f0c01fbf7c3400647fffffe000003ffc0000fceffb7f87feffbff7fc33b32d801c380efbd85
  | 0, 11 => 0xf0d0007e7400ff6007fc33b32de610000efbde7ffffff80000003bef003c37fcff9dffff03f9fec0003064036800000003ffffffe61e3bfffffe7f00ff07e03f8000ee7983c3c3007efdc0e385e1
  | 0, 12 => 0xfff00001f800fff000003c3c3007efdc0e38400fff033ffff6ffff007ff03400191d00000000000c0cc879838e000ee79bfffffe07efdfffffe000f0f0c00000000000003c03fc007f01ff03f801
  | 0, 13 => 0xf0c0007e0400ff2007ff0340cf91ddbf2d80195f31fff867bfffc4ff86033b32de610000ec01e70fe00079fc0003b0079c3c3c3007efdc003c6000ce00379870e03bcd79fffc0cffffdbc0000000
  | 0, 14 => 0xf00ff07e03f8fc000000c37f0e69d25cdd88e6bfffccb7fff8e00000003fffffff80fe3ffffffef00ff0000000fc0fe000fcbf306e2243fffffffc0d033e4776fcb6dd8030340cf801c3b2db7785
  | 0, 15 => 0xffffff800000fc0fe003c03fc1f80fe000000003020c01a7367c75d3e4ffc3ff0000003f03f800ffffffff8c983cb2e1bb3f7cff97fffc00000000f0f0c01fbf7c34d1e47fffffffff003ffc01ff
  | 1, 0 => 0xcf203c658b68c89dc65033b32d8010000efbd8500000000736700000003fc3ff1ffeffff03f9fe000f000003f000000003cc732c19ee3bf13bc18f3133f867877fc411863c03fc0000fc3f03f9f8
  | 1, 1 => 0x31fff807bff004ff803c3c3cff81020f2cb86ef0f0f381fbf70c30e7e7c37fcff9dffc00000000ff33f81fc7703f11807ffc001fff000003fe00fffccb7fff8efff007fcfcbf306e2240d27fe6a
  | 1, 2 => 0xfe00079fc00f3f007fc303020060e180e385e100c00360776fc36dde57ffc0ce000003fff7600f313349ff8f1fc4109ebffffffe61e380000000ffff0c7ffff7fff007fc3c000007e0000000000
  | 1, 3 => 0xceccb79878e000ee79800000001cd9f0d347910fcf0f61ffff00000003fffffe000003fffc600c0003064736f00000003fc0001ffe003ff001ffff0ffc7ffbff0000000003000d801c3b0db7785
  | 1, 4 => 0xf0f0c7e0408f3cf181800000001cd9c0000000fff0007ffc00fc0007f8033301e01e200cbb9e700ccc378078e000ee79b3c3cf197effc0000000f00cc07e0000fc0ee7fbc340cff9ddbff0001fe
  | 1, 5 => 0xfefcf79ffff00000003c000c1f80da3f0001fef00cc07e0388000ee79bfffffff80fe000000003f2fcc7fffff349227fc3ffffe07fffc0fffe01fff033800000fff000003fc03e07f01ff03f9fe
  | 1, 6 => 0x7ffffffffff80003fc0e001fc3c0fc1f8000fc07803f8f00fe7f83c3c3007efdf0034190cfdf3f81fbf700000003c03fc1f80fe000001e6fff0007ffc00fc0000003fbf3c000003cfffe00
  | 1, 7 => 0xccc378078e032ef79f0340ce01cd9c00000003303047fffff340007ff0000c191cdbf2d37795f00ff07e03f8fc0f07fbc37fce000003fdbfe00000f000073f7f34f1fe70000c1900da32037194
  | 1, 8 => 0xc0d033e47400cb60065433b32de61e380ef85e7000f000073f700000003ffffc1ffffe000000000f0f0c01f800f3cf1fe70340cf91d0032db7795c0d0339b8890cb6dd9a8303301e60e200e3b9e7
  | 1, 9 => 0xf0d033800000ff6dd80000000001cd9fcd347f90ce00360070e03bcd614003ffffff000003ffffccfcfbfdf7ef03bef79c3c3c3007efdfc03c1f8c0d033e00400cb6dde1403330d801c380cbbd85
  | 1, 10 => 0xfceffb7f87fe00000003ffffc1ffffe3ffc01ff0ce334f9847103b10f9fc03fc0000fc3f03f800c0d033e4776fc80006530340cf91ddbf21042100ceccb00030603bef607f38001fe10000ec01e7
  | 1, 11 => 0xc0d033e4776f349221abc340cff9ddbffdb77fffff0007ffc0003b00000003300000000003b800c0d033e4776fc80dc6530000c191cdbf0d34791c0d033e4776f030c16070340cf91ddbf0034190
  | 1, 12 => 0xffffff800000fc0000030340cf91ddbc000019503e3c7787c79f071e87833bf2de61ff80efbde70fefcf79ffff03bef79c303020060e1800000000f00f381f808f3c0e7e7ffc000000fffffc0000
  | 1, 13 => 0xc0d033e4776fc34d1800fcbf3191ddbcd2489953f20339b8b6f349dd9abfffffe0000000ec00000f000001fb67c34d1e47ffffff91ddbfffffe00000f000073f7c34d1e47ffc0cffff003ffc01ff
  | 1, 14 => 0xf0dff3800000fc0fe00033b32de61e380ec0000f0d0007e7400fc0007f803000d81ddbc00000000ce000798400f3b007fffc0001ffe003f0001fec0d033e4776fc3400647cc4cd3fffffff1043ff
  | 1, 15 => 0xffffff81f8000000000033b301e610000efb9e70ceccb79878efc410863f070e21e0e183e385e1f00ff07e0000fc0007fb0340cf91ddbc0c80185c0d033e4776f0000000033b32de61e3800001e6
  | 2, 0 => 0x3ffffffffffc03fc1f80fe00fc060100c00378070e032cd79c3fc03e07f01c0fffe01c0d033807367cb6dde44003ffe000fffffffffff0f0f3fe0408f3cf1fe73f7cff963260e28b06c
  | 2, 1 => 0xfff8003ff000ffffc003ffffffffc003fffff31334867871fc4ff8603c3c3007efdc0c30581fc00007f8000ff8007ff30f3e277c387234ca720f000001fb6700000003c03fc1f80fe0003b800
  | 2, 2 => 0xfc07803f8000ee7983c3f3007efdc00000000ceccb06787103bef063f38001fe1003f0001fefffccb7fff8efffef7fc33b32c060e180efbc00f3133486787103bef79ccf0c1d883c78dcb358d
  | 2, 3 => 0xc0d033807367c34d1e44003301e00e23c03b9fe0ce00079870803bcc79ff38cec1e11dbfec4419fffffffffc00ffffffff0373ce0000032dbfe000ffff001fff803ffe0070340cf801c3b2db7600
  | 2, 4 => 0x3020c01a0000fffffffcfcbf306e22432db7795f0ff0c7e07f70c3f181b3f40cf97fdbc0000000ffffff800000000007ffffc0cffff000000000000c00360776fc34d1e443c3c3007efdc30c3806
  | 2, 5 => 0xcecc0798788000ee7983c3c3007efdf0d34600c0df33e477ff00000000003ffe000fffffc01ffc0d033e0070e032cd617ffccfe1ff1dfffc46190ff00ffe03f803f01ffbc0003ff8001ff0007fe
  | 2, 6 => 0xfffffffffffff3cf1fe70340cf91dc3b2db7795fffffffffffffffff803ffffffffffffffc01ff0ff00f81fc07fffffffcfcbf306e2ffcd24886a0f0f0c01fbf7ffcfffff037f3191d2432d88995
  | 2, 7 => 0xf0f0f3fe04080820c01033b32de61c380efbde7fffffffffffffc0fe7f833b32de61e380efb9e7000000000000f3cf1fe7ffc03ffff01fffc07ff0ff00001fc0003f00007fffffe000000003b800
  | 2, 8 => 0xf0f0f3fe07ff0c30e01bc37fcf91ddbffdbff95f0dff3fe77ffff6fffffcc4cd219e1c7ffc4619c0d033e4776fcb6cd657cc4cd219e1c7fffffffffffff800000f3cf1803fff301fffe23fffb9ff
  | 2, 9 => 0x3380736fc34dde47c37fcff80fe3fdbfffeffffff800000fffff803fc3ff1ffefffff3ffff3fefcf7b8f9e37bef7bc30b32066020002488620ccccb79878e03aef79fffffcffffffc0000000
  | 2, 10 => 0xc0dcf3fc77efcb6fffdc3c3c3007efc3cf3c7f9ccfcfbfdf7efcbffffdf0340cff9ddbf2db7797f0dff3fe77ffcb6dde57fffffe07efdfffffff9fff033ffff6ffffddfffffffffffffff2db7795
  | 2, 11 => 0xf0fcc01fbf7f3cf3fe7fffffffffffc0efbc003f0fcc1b8890348221a833b32de61e380efbdffff0ffc7e03f8ffcffffbfffffffffffc30c0006c0d033fe77ffcb6ddfffcc4cd219e003f104218
  | 2, 12 => 0xc0d033e47768cb6dde543c3c3007efdfcf347f9f31334867871fc410ffc3fbf3de7ffffcffffffffffffffffff000000030340cff1ddbf2db77f7ccfcfbfdf7ef000000030340ce01c0032db7791
  | 2, 13 => 0x3f2fcc1b8890000000003ffc3e07ffdfcffc7f90f000c01f80703c018043fbf3de61e3bcffffe7f3d337e67f7fff6dde770040c211c1872104210c0d033e4776fffffffffc040c3fffffc30001ff
  | 2, 14 => 0xcfffff800000fbfff803fffffe07e003ffffff90ceccb79878e03bcd79fffffffffffff0d347910ceffff987ff03bfff9c00332c000e38003bc00f0f0f3fe04080c30e003fffffffffffc0ec01e7
  | 2, 15 => 0xfcfcfbff878e0fbef79c03830de0102000c3806f0f0f3fe0408fc71e8783c3c3007efdfcf3c7f9f0f0f3fe040800000003ffffff801c3bfffff85fffffffffffffff00003fffffffffffc0efbde7
  | 3, 0 => 0xffffff800000ffffe003ffc00197f003ffc01fdc0d033e4776f032cd000000000000003ffffff90f000001f800f3cd1fe7ffffffffffdc0000000ffff0c7ffff700000003fffffffffffc0fc0601
  | 3, 1 => 0xcfdf3fe5ffffcb6dde57c37fc1f9dfe3fdbf9ffc0d033e4076ecb6dde57ffffffffffffcf001f9f00ff07e03f8fc0ee7f83c3c3007efdffffc7ffffffffffffff349221a83c3f31e7efffcf3ffff
  | 3, 2 => 0xf003ffffff003007fc3c3ffe07efffcf3fff9000f0c0003f7000f1800fcbf306e2240dfc8e6bff2fcc7f8890fc9227f80340ce01ddbc0db7601ffff0c01fbf7ffff1fe43c000007e003cf001f9
  | 3, 3 => 0x3020c01a00000410200bffc00191d003ffc0195f00ff07e73ff000000030340cf91ddbffffff95f0f033fe776fcf7dde5c000001fffffc00001e70f0f0c01fb86f3cf1fe4fcbffe6e2ffcd27fe6a
  | 3, 4 => 0xceccb7b8f9e03bef7bffffffffffffff0001fefff0ffff8c080cb0e01b0340cf91ddbf2037000ffffffe4776ffffffe543c3c3007efdffffffff00000079ffff000007ff0340cf91ddbfefbf7fd
  | 3, 5 => 0xff00f81ffff03f01807003fc1f00fe3e03f9feffffcc7ffc90fff227fcfc80006e2000d24006af0f0f3fe04080c3000180000000000032db7795fff0007ffc00ffc007fffffffffffffc003b9e6
  | 3, 6 => 0xceccb7f87fe03bef7fffffffe082043ffffe080f0f0c01fbf7f00f0000cc0c10082040d0000083f2fcc018890349221a3ffffffffffff2d801950ceccb79878e038ef79f33f3efe61e3b2ffffe7
  | 3, 7 => 0xfff033fffc00fffddffc33b32de61e380efbde10ceccb79878e000ee0000000000000000fc0601000000000000f3ffffffffffff97fffc00000000cecc879878e03bef79f0340ce01d01f2db7601
  | 3, 8 => 0xffffffffffff0c30e0183c3c3007efdfefbf7fdff1f3c87fbf7ffcf1fe40c0c1001e1c7c1042180f0f0001fbf7f3cf1fe7ffc0cffffdbf2db77950f200c7fffff009007ff3f7cff97ffffefbf7fd
  | 3, 9 => 0xc0d033e4776f000dd8030340c191ddbf2db77953f2fcc1b8890340221ab0340cf91ddbfedb77fd0f0f0c01fbf7f041086033830de610200ec39e7ff0ff07ffbf8ffcfe7fc003f300002400008800
  | 3, 10 => 0xf010308600000c000003c03cc1f80fe3f03f1fecfdf3fe5fffff3cf1fe433bf2de61ffbceffdff0ceccb79878e03bfff9fc000c1f80003f0371fe000ff38003ff000ff80033800de610000ef35e7
  | 3, 11 => 0x7fffff000007ffc03fc1f80ffff03f9fe000fff8003ff0000000033b32de61e380e385e1ffff3f800000ffffd803c3c3cff8100030c3806ffffcf000000fffff80033b32de7dfbf0fffff7
  | 3, 12 => 0xfcf0003ff000ff80033b32de61e180efbde7c0d033e4776fcbfdde57ffc001fff023ffc01ffc0d033e4776f0820c0133ffffff7fffc00000000ff00ffffc0f03f0181fffc001f9d003ffc01ff
  | 3, 13 => 0xfff800000000ff800000000000000d24886afffffffe77ff00000003ffc001fff003ffc0195fff0007ff800fff007ffffc0c1fffda3fff71fffff0007ffffffff007fc000001fff00000001ff
  | 3, 14 => 0xf00ff07e03f0fc0fe7fbfffffffffffc00c000000033480007100010803fffff0000003ffffe00c0d033e4776fff6fffffffc001fff003cfc01fff000007ffc00fc0007fffffffe000fffffffe00
  | 3, 15 => 0xc0003064736fc80dc6503c000007ed9fcf001f90fefcf01fbf7f3ffffe7fc3ff1ffefffcf3c7f90f2fcc0188900092200033b32de61e380cbbde7ffffffffffff000ff803ffc001fff003ffc01f9
  | 4, 0 => 0xfc0fe7f83f803c07f01c0fc0601c0d033e4776fcbffffdf0340cf91d0032db7600f00ff07803f8fc0fe7f8003ffe000ffff13fe18fcf0007ff400fff007fc33b32de61e380efbd85
  | 4, 1 => 0xfff0007ffc00fff0079c33bf3de61ffc0efffe7fffffffffc00fffff803fffc31ffffdffffc7ff0ffccff9878e03feff9fff8001fff003ffc01ff0ff00fffffff03f01fffcc4cc019e1c3f104018
  | 4, 2 => 0xf00330060070fc010063fffffffffffffffc7ffffffff9b8890fffff9a8fcbf30000000d248800f0fffffe04980c32e01bfffffe001003ffffe00c0d033e4776ffffddfff0340cf99fdff2db779d
  | 4, 3 => 0xf0f0c01f800f3c007e7c03fc1f80fe3203f9f6fff00c7ffc00fff007ffc07ffe180ffc303fe00000000000000fc410860000000000003fff77fffcfffb800000fffff803cc7fd3f9efe7f13fbfe
  | 4, 4 => 0xc0d033807367cb6dd800000000000003ffffe00f00ff07e73ffff4fffffcc4cd219effff104218fff0fffffc0f0ff0f81fc03fc1f80fe3c03c1f8fceccb7f878effbef7ff0340cf91ddbf2db7785
  | 4, 5 => 0xffffff800000ffbff003fffffe180003ffffe00000f000073f7f00f07e003000d81ddbc0cb3585000cc078038800000003fff3efffffbc0000000f000007e000000000003c03fc0000003fd3fe00
  | 4, 6 => 0x3f2fcc1b88900092218bfcbff1fe2fe3f27f9fe300fc01a0090340221abfffffffffffff1042180c0f0801f3f7f3cf1fe7ffc001fff003ffffffffff334fffc71fff10fffcc400019e003f100018
  | 4, 7 => 0xceccb79878e03feff9fc03ffff80ffff03fffe000ff00003f8000fe000003301e61e38003b9e7f0d0f3fe04080c20e0183c3c3007efdfffffff90f0f0c01fbf7f3cf07e433b32de61e200efbde7
  | 4, 8 => 0x7fc000001ffeffc00001ff0f0f0c01fbf7038007843c3c3001cfdfcf3c7f9fffffffffffff3cf1803ffc001fff003ffc01fe0f2fff818bff009ff803c03ff1f80fe3f03f9fe
  | 4, 9 => 0xff00381fc0703f01804003ffe000ffc003f800c0d033e4776fcb6ffe57c03fc1f80fe320371940c0f080183f6f38f17e433b33fe61e3c0efbfe7ffdfff800000ffeff803c03fc1f80fe3f0371fe
  | 4, 10 => 0xf38000080000e000000000000003fdbffff000fcc000090ffffffffc03ff1f80ffff03fffefffccb7fff8e03bef79c3fbc31e7ffdfcffc7ffffffffffffff000007ffc3c3cff810203003806
  | 4, 11 => 0xf3f3f7fe7c79fc71e87bcc4cd219e1c7f100018c00f306403f8f80fc7f03c3ffe07effc0000000ffffff800000fffdd803fffffff80003ffffffe3f2fcc1b8800349221a83fc03e07f01c0fc07ff
  | 4, 12 => 0xf31334800000fc410803cc4cd219e1c7f004018f00ff07e03f8f00fe7fbfffffffffffc1040802f31030867861fc410860003ff0000ffc003fe00000fff8003f7000ff803ffc03ffff003ffc07ff
  | 4, 13 => 0xfff030fffc00fff007ffff7ffffffffc0000000f00cf07e03e8fc0fe7fb0340c191dda32db7195fc0ff87f83feff8ff7fc3c3c3007efdc00381e03f2fcc7f8c98349221bbfffffe19e1c7ffffe18
  | 4, 14 => 0xfffffffffffff00f07e033b32c00000000000000ceccb79878e03bef798303320060e180e3bde10f0f0c01fbf7f3fffffc3c3c3007efdfcf3c7f8f00ff07e03f8fc4feffbfffffffffffff03f800
  | 4, 15 => 0xcec0b79878e03bed79c3ff33fe7fe3c0ffbfe70ce00b01840603b01004000000000003ffc01fff00ff000000000000003fc3c31ffefdfff3c7fffffff07ffc00ffffe7fffffffe01cd9ffffff91
  | 5, 0 => 0xf0f0c01fbf7f3ff1fe4003301e00e380c3bde7f0d033fe776fcb6dde57fffffffffdbc0000000f01330867071fc4108630300cd91ddbf2db7795f0f0f3fe776fcf7dfe5f0340cf9010202083004
  | 5, 1 => 0xf0f0c01fbf7308201a30340cf91ddbf2db7795c0d033e4776fcb6dc65400000181cdbf0d377950f0f0c01fbf7ffcf1fe7ffc001fff003ffc07ffccfcfbe4776fcbfffe5703c0cf91ddbf2df7795
  | 5, 2 => 0xfff00079fc00fff007fc000001f810200000006fff0007ffc00fff10ffffc000007e003ff001f9fffffff98400ffffff9fc03f01f80fe3f03f9fe0f0c0801fbe7f3cf1fe7ffc001fff003fd801ff
  | 5, 3 => 0xf0cff37e07feff2ff7ffc003c1f80023f0039fe0f0f0c01fbf7f7df3feffffffffffffc0000006fff0007ffc00cbf007dfc3c3cff8102030c39ff0f0f0c01fbfff3cf1fe7ffc001fff003ffc01ff
  | 5, 4 => 0xfffffffffbff00000003cc7ff219e3c7f10ca18fcfffbfff7ff0000000303400d91ddbf2db7795f0f0f3fe04080ff0f81fff4001fff003ff801ff0ceccb01840603bef007ffffff91d003fffff95
  | 5, 5 => 0xf00ff07e03f8fc0fe79b0340cf91ddbf2d37795fffcfb800000fffff800000001fffffc00001fe0f200c018800ffffffffc3c3cff8102030ffe06c0d033ffffffcb6ddffc00000191ddbc0000195
  | 5, 6 => 0xf0f0f3fe04080030e01833b30de61e380efbde70ff00f81f80703f01807fffc31fff003fffc7ffff333c87f871fcd108630340cf91cdbf2db779500f003800400fffffffc0c401201e0040100200
  | 5, 7 => 0xceccb7f878e03bef79fffffff91ddbc0000000fffff07ffff8fc0fe7fbfffffe060e1bfffffe1fff0f3fffc08fff0e7ffc3c001f8100030c0006fff004fffc01fff00fffc3fffff81ffc30ffe06
  | 5, 8 => 0xceccb61878e03bef797ffc00ffff003ffc01ff0ceccb79840003bef000ffff3e6ff25cdfc8e6b0ceccb79838e03bef79f3c3cf197efffef3f7fdf00ff07e0000fc0fe003ffbffc000003ffffe00
  | 5, 9 => 0x7e77ff000007fffffffe000243ffffe00ccf033fdf76fcbfddfdcfcbf306e2240c2080680cefcf79879e03bef79c000000000003ff3ffff00000f80000700001800000001fffffc0000000
  | 5, 10 => 0xfefcf79fffff3cf1fe4000000000000003fe000000001b8890000001abfffffe0000032fffe003f2fcc1b8890349227fc0000000000000efbde7f01030860000fffffffc3c3f3007efdfcf3fff9
  | 5, 11 => 0xc0dfffe477ffcb6ffe540000ce000dbc00376000feccb79ff8ef3fef7fc33b32de01e380efbde7fceffb7f87fefc0fe7f83fc03e07f01c0000000ff0ffc01fbf7ffcfffe433b32c0600000efbde1
  | 5, 12 => 0xf0f0c01fbf7000007e43c0001e7e003cf001ffffffff800000fffef003c03fc1f80fe3ffffffff00ff07e03f8fc0ffffbfffffe000003ffffe01c0d033e4776fcb2dd657fffff1fffffc0000000
  | 5, 13 => 0xf0f0c01fbf7c3cf1fc7c03fc1f80fe3f03f9ffc0d033e4776fcb6dde47fffffffffffc0240000fff0007ffc000000079bfffffe000003fdbfe00cff0007dfc00fbf007fc3c3c3007e003cf3c600
  | 5, 14 => 0xffffff800000f3fff803f3bfedfe1ff80efbde7f00ff4fe03f9fc0feffb0340cf91ddbffdb779d0000007ffffffc410fffffffce000003ffffe00fffffffe03f8fffff80003c00e00100000c0000
  | 5, 15 => 0xfbefdff43fbf3c07efdc000000000c003007367c36dde4433b32dfffffc0efbdff00000079878e0000079c003fec000ff8003fc00ffffff800000ffcff8030340cf91dfff2db7795
  | 6, 0 => 0xf0f0c01fbf7f3cf1ffcfcbf306e2240d2488000f0fcc79fbff00000003fffffff81023ffffe06f0f0f38000000c30e003fffffffffffc0e385e1ffff0c000000ffff18033f40cf97fdbfefb77fd
  | 6, 1 => 0xf0f0c018890308201a3ffc001fff003fec01ffffffffffffff00022003c03fc1f80da3f03f9fef31334fe7c79fc41087bc3ffcff81fe3f0ff9fef000f07e00080c00e01bfffffffe1ff80000000
  | 6, 2 => 0xff00f81fc0703f0000433b32de61ffc0efbde7fceff07f87f8ffbfe7ffffc001fe1003ffc01fffffffff9ffff000000003c3c30060e1bcf3c7e10f0f0c01fbf7f3ce17e4fcbf306fefdfdf7cffb
  | 6, 3 => 0xff00f81fc0703b01007cc4cd211c187f104210fffffff9878e03bef79fffbffdfffffc00000000feccf798f8e03bef79fffffffffffe000000003f2fcc1980803492218bc340cf91ddbffdb7795
  | 6, 4 => 0xf00ff07e03f8fc0fe7f8000001fffdbc00001ffc0d033e4776fcb6dde53ffffffffffff2db76000ff00f81fc0003f0180400000000000030c3806f00ff07e03f8fc0fe653fc3ff007efdc0000000
  | 6, 5 => 0xf0f0f3ffffff0c30e7fc3c3c3007efdfcf00000c0d033e4776fcb6ddffc3c3c3007efdfcf3fff9ffff3fffffff000000003cbf30662240c24886af31334867871fc410803fffffff80fe3f03f9fe
  | 6, 6 => 0xffffffffffffc80dc6503fc02c07f0180fc0401ffffffffffff032cd61400000019e1c40000018f00ff07e0388fc0fe7f833b32de61e3bfffffff0f0f0c7ffffff3cf1ffc00000007efdc00001f9
  | 6, 7 => 0xf0fcc000000f3cff80000000007f01c0000001f0d033e6776fcf6dde54003f31fffffc00089fffff0007fff67fffd1ffc3c3c30060fdbcf3c7f9000fff8003ff03fff804ffff3e6e3240d2c886a
  | 6, 8 => 0x7df7ef000007dfc03fc1900fe3f03f9fcfffffff9878efffff803fffffe062003ffffe00c0d033e4776fcf7dfe5fc03fc0000003f03f9f800ffff8007ff003ff803fffffe000fc3ffffff8
  | 6, 9 => 0xceccb79878e03bef79fffc001fff0032d801953f2fcc1b8890fcd329e8003ffff81ffc003fe06cfdf3f81fbf7fbefdfe43c3c3007efdfc0001f8c0d033e4776f000cc613fffffe07efdfcf3c7f9
  | 6, 10 => 0xfff8003ff000ef003cc0cd019e1c7f104218ffffff800000fffff863fffffffffffc3000000ffffffffff8e000000030340cf91dd9f2db7795000fff8003ff000ff8003fc03e07f01c0fc0600
  | 6, 11 => 0xfff03f87fc070ff018043fff3e07f25c0fc8e010f0f0c01fbf7f3cf1f87c03fc1f80fe3f03f9f8f000007e7000ff4007fffffffe07f01fffffe010ff00f80000003f01803cfccde19f1c7f1c4218
  | 6, 12 => 0xc0df33e477fffb6fdff7c3c0cff8102030c30060fcf0f61fffff3efdff43f800007e003cfc01f90cfccbf9878e03bef79f0340cf81ddbf2db77950000007e0408fffffffc3c80300620000240000
  | 6, 13 => 0xd00380740703601807fff32dfff003fffbdfff00ff07e07f8fc0fe7f8000001fffffc0fc07ffff3ffc9f88903c9221abc07fc3f80fe3f03f9fe0f0f0c0003f0f3cf1fe0000000000003fffffff
  | 6, 14 => 0xf00ff07ffffffc0fe7fc000001f80fe000001fe000fc00003f0f00fe7e3cc4cd219e1c400000000f0f0c01fbf7f38f17e7ffc00dfffc3bfff35fffff033e4776ffffdde573fc0ff97fdbf2ff7795
  | 6, 15 => 0x3ff000000003c3c3007efdfcd3c7f93f2fcc1b8890349001a83c3c3007efdfcf3c7910f2f0c01fbf7f3df1fe70000c001cd9f2d377910f0f0c01fb67f3cf1fe7cc4cd201e1c7f104218
  | 7, 0 => 0xf0f0c007367f3cf1e443380000000000ec0000cfdf3fe4776ffbefde54000000000d8300341900ff00f81fc07fff11867ffff3dfffffc0000000c0d033e4776fc36dde57fffffe000003fffffff
  | 7, 1 => 0xfffffb7ffffefffff7fffffffff7dfbfffffff7ccfccb7df78ecbfef7dfffbffdfffffffffffff0ceccb78038803bef79830302007cf9f0f3c7f1ccecfb7d87eecbbff7dc33b021e61e180ef85e7
  | 7, 2 => 0xffffffffffffcbffffdffff32de61e3bfffbde7ccdc3be5f7efcbefdfd7fffc01ffffc3fffc1ff0f0c0801fb86f3ce17e70000c00000032037000fceffb7e03f8ffbff7f83c0000000003cf00000
  | 7, 3 => 0xfff0007ffc00f3c007e7ffffffffeffffffffff000f00000000f00f0003ffc001f80003ffc01fefcfffbfff7fffffffffc000001e0000000001e6fffff3fffffffffffffffffffffffffffff77ff
  | 7, 4 => 0xcffffffdfffffbffffffffffff900da3fffff94ccfcfbfdf7efcb6dde57ffffffffffffefbf7fd0f0f0001fbf0f3cf07e40300018010000c80185ccf0007df400cbf007dffffffffe1ffbfffffff
  | 7, 5 => 0xc00cf07c03e8c80fe7dbfffffffffe3bfffffffffffffffff6fffffffffc03c01f80fc3f03c1fefff000798400fff0079fffffffffffffffffff9fffffffffffffffffffbc00000000003f000000
  | 7, 6 => 0xfffffffe77ffffffffffffffff97ffffffffffdffffffffffffff6fffffc03fc1900da3f03f994000000000000c34d18033f7cfe000003efbf600ffffcf7ffffffffffffc00000001c0030d00191
  | 7, 7 => 0xfffffffffffffffef7ff3f7c3197ffdfefbc7fdc0c03364076ecb2dd657fff32c000003fffbc00fffffffffffff3fffffff3bfec000003feffc00cfd00065fc00fbe007f4000000000003c0001f8
  | 7, 8 => 0xfffffffffff8fffffffc03000c0000000cb3400000000000306030c1607fff021fffe1bfff85ffc0d00364770ecb6cd657fffcffffffffffff7fffffffff80388ffffff9bfffffffffffffffff95
  | 7, 9 => 0xc0d000647767cb6d1e54003000000e0000381e0fffff07e03f8ffffe7fb0340000000032d80000fff00000000000000003fffff1ffffffffffffff00ff0780388fc0fe79bfffffffffffffeffdff
  | 7, 10 => 0xceccb79878e032cd617ffffff91ddbf2db7795000000600308000cc613ffffffffffffff3fffffffff0000000ffffe003ffffffffffffffffffffffcfbffffeffffffffc3030200000000e38400
  | 7, 11 => 0xc0d033e40368cb6dde53ff7fffffffffffbffffffff0c7ffff7f3cf1fe7f3bfede61e3bfeffde7ffffff800000cb6dd8030000019000032000194fffffff9fffffffffffc3000000600000e001e1
  | 7, 12 => 0x338001e610000000000ffffffffffffffffff9c33302d861e380ebb5e5ffffffffffffffffe7ffffffffffffdffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaaa807f29b0fdb667f973b349e65e297efb9e7c5d57fe4f76f82499c47ffea01fff6cbffd99fffaaff27f2bf8fdbfe7fb77f7ff4109377fffea6af5f2daffff7a2491d6513116d825c380822501
  | 0, 1 => 0xffffffffffffa2499d67eabb49fcaee3f6fb9fe5ce8807995825fb6679fffea01410003ffd98a65cecdb79978e5fbef79ebd7cb6bfffde8924759c5d57fe4f76f82499c47ffffff410937ffffea6
  | 0, 2 => 0x58acd27903885dbee79973b36dc25c397efbda7c5d57fc0424d8249980173b36d4008317efbca6c5d57fe0d74f82499c0573b349e65e297efb9e7c5d57fe4f76fcb6dde56bd7cb6bfffdfcf3c7f9
  | 0, 3 => 0xc5d57fe4f76fc34d9e468c4c9219a1c6810421805500d80d407024018040015fe00093400266000000002fbdb25db667ffffea01fff6cbffd99fffaaed27f2bb8fdbee7fbfbaa01fef6cbfed99ff
  | 0, 4 => 0xddfdffd0424ddffffa9aecee927da3c6d34ca7afaaff27f2bf8fdbfe7fbffffff4109368926600faaff27f2bf8fdbfe7fbfffffffffffe8926759c5d57fe0d74fcb6dde17fffffffffffe8926759
  | 0, 5 => 0x59bcd6f943895dfeef9b77f7ff4109377fffea65cecdb79978e5fbef79ce8aa006c2240d24886a3a2a801b08903cb261b800000000000176d98a6ddfdffd0424ddffffa9913116d825c392cb3585
  | 0, 6 => 0xaf5f2daffff7f3cf1fe717400193d48b2d911955cecdb79978e5fbef79feabfc9fcafe3f6ff9feaf5f2daffff7f3cf1fe7ffea01fff6ca8900159ffffffd0424dfffffa9973b36de65e380822541
  | 0, 7 => 0xfaaed27f2bb8fdbee7f973b36de65e397efbde7c5d57fe4f76fcb6dde57ffea01fff6cbffd99ffaf5f2d804245f3cf1a8173b36de65e397efbde70000002fbdb200000567eabfc9fcafe3f6ff9fe
  | 0, 8 => 0x5db6629bffffc9ffffebffff9ffc5d57fe4f76fcb6dde56bd7cb6bfffde89247590000002fbdb20000056542834940002176db8a6fffffff9d7cfffffff9e8c4c92a7570e8104341
  | 0, 9 => 0xc5d57fc0424dcb6dda1142834940002030c3806c5d57fe4f76f82499c44e8aa007ca2c0d24887affffffd0424dfffffa9aa83c80bcafc3c63c1f85cecdb79978e5fbef79ffffffffffffe8926759
  | 0, 10 => 0x55f0dfd0d40f0e70f81ebd7cb6bfffdfcf3c7f9fffa807ffdb2fff667ff1755ff93ddbf2db7795af5f2daffff7e34d1f67ffffff410937ffffea6feeffb7fbffeffbff7fd73b36dc25c397efbda7
  | 0, 11 => 0xfffa807ffdb2fff667fd73b36de65e397efbde7ffffffd0424dfffffa9bfffffffffffffffffffc0857264236880098443ffffffe75f3ffffffe7faaff27f2bf8fdbfe7fabd7cb6bfffdfcf3c7f9
  | 0, 12 => 0xfffa807ffdb2fff667febd7cb6bfffdfcf3c7f9ffffffffffffffffffff17400193d48a09001115cecdb79978e5fbef79ffffffffffffffffffffaf5f2d804245a2491803eabfc942592bf6ff8a7
  | 0, 13 => 0xfeea807fbdb2ffb667ff1755ff93ddbf2db7795a3177f866a7da049986173b36de65e397efbde7fffa807ffdb2fff667febd7cb6bfffde89247595cecdb79978e5fbef79ffffffffffffe8926759
  | 0, 14 => 0xfaaff27f2bf8fdbfe7f8fdea366f725cdb48e6bfffedb7fffbea2489567fffffffdaff7ffffffefaaff2500248fdbfe298e8aa006c2241f6d98eec5d57fe4f76fcb6dde571755ff835d3f2db7785
  | 0, 15 => 0xffffffd0424dfffffa9beabfc9fcafe280261589575adb4f767c75d3e4fffffff410937ffffea67aaad25b08983cb2e1bbbf7dffbffffe8926759af5f2daffff7e34d1f67fffffffffffffffffff
  | 1, 0 => 0xc08572642368c92dc65173b36dc25c397efbda7af5f2daffff7a2491d67fffffffffffffffffffaa0f202f2bf0a00905628c596c19a8f28122418a3132d866875a0411863eabfc9fcafe3f6ff9fe
  | 1, 1 => 0x1157f80424d0049980142834940002072cb82650a0d27fbdba0c30e57ffffffffffffe892675905512d80d44702411807ffea01fff6ca8900159fffedb7fffbefffef7fce8aa006c2240d24886a
  | 1, 2 => 0xfffa807ffdb2fff667fc313024a65e194e385e1c5d57fe4f76fcb6dde57ffffff410937ffffea6a313248f68f1a0410963ffffffe75f3e8926741ffffadfffff7ffff7ffebd6800bff6ca8900159
  | 1, 3 => 0x5cecdb79978e5fbef79e1554b693dd9f0d34791efdf7fefffffa2499d67ffffff410937ffffea6c5d57fe4f76f82499c47ffea01fff6cbffd99ffffffffffffffa2499d671755ff835d3f2db7785
  | 1, 4 => 0xaf5f2d804245f3cf1a821554b693dd9e0924711fffa807ffdb2fff667fd73b349e65e297efb9e75cecdb79978e5fbef79fbf7dffbffffe8926759faaed27f2bb8fdbee7fbfffffffffffffffffff
  | 1, 5 => 0xffffffffffffa2499d67eabfc9fcafe3f6ff9fefaaed27f2bb8fdbee7fbfffffffdaff689267583a2a803fbdb2349225ec1555fe03593c0926601ffffffd0424dfffffa9815403603501d7fd9ea7
  | 1, 6 => 0x2fbdb25db667fea83c80bcafc3c63c1f8faaff27f2bf8fdbfe7fabd7cb6bfffdf8d347d9efdf7fefffffa2499d67eabfc9fcafe3f6ff9fefffa807ffdb2fff667ffffffff410937ffffea6
  | 1, 7 => 0x5cecdb79978e5fbef79f1755ff93ddbe09267112202002fbdb2200005671755ff93ddbf2db7795faaff27f2bf8fdbfe7fbffffff410937ffffea6af5f2daffff7f3cf1fe70215c9908da324b7194
  | 1, 8 => 0xc5d57fe4f76fcb6dde5573b36de65e397efbde7af5f2daffff7a2491d67ffffc9ffffea8926159af5f2daffff7f3cf1fe71755ff93ddbf2db7795c5d57fcb4addcb6ddb3173b349e65e297efb9e7
  | 1, 9 => 0xffffffd0424dfffffa9abd7cb6bfffdfcf3c7f95cecdb70970e5fbef69c0015febefffc0026759ddfdfffdf7efdfffffdebd7cb6bfffdfcf3c7f9c5d57fe0d74fcb6dde1573b36dc25c397efbda7
  | 1, 10 => 0xfeeffb7fbffea2099567ffffc9ffffebffff9ff5ce9a4f995c35fb76f9feabfc9fcafe3f6ff9fec5d57fe4f76fcb6dde571755ff93ddbe09267115cecdb70970e5fbef69ffbaa01fef6cbfed99ff
  | 1, 11 => 0xc5d57fe4f76f96dbbccfffffffffffffffffffffffa807ffdb2fff667fd62b34940082176fb8a6c5d57fe4f76fcb6dde571755ff93ddbf0d36791c5d57fe4f76fc34d9e471755ff93ddbf0d36791
  | 1, 12 => 0xffffffd0424dfffffa9b1755ff93ddbe0926711f3b3f6d66879ac71e87bfbbfedfefffbfeffdfffffffffffffffffffffc313024a65e180820541af5a522ffdbaf3c687e7ffea01410003ffd98a6
  | 1, 13 => 0xc5d57fe4f76fc34d9e44e8aa00d2d488d2489333a2fff9b0add349bb9abffffff410937ffffea6af5f2daffff7e34d1f67ffffffd3ddbffffffb7af5f2daffff7e34d1f67fffffffffffffffffff
  | 1, 14 => 0xffffffd0424dfffffa9973b36de65e397efbde7fffa807ffdb2fff667ff1755ff93ddbe0926711feea807fbdb2ffb667ffffea01fff6cbffd99ffc5d57fe4f76fc34d9e468c4c92bff7ce8104359
  | 1, 15 => 0xffffffffffffa2499d6573b349e65e297efb9e75cecdb79978e02089504313024a65e194e385e1faaff27f2bf8fdbfe7fb1755ff93ddbf2db7795efdf7fefffffa2499d6573b36de65e397efbde7
  | 2, 0 => 0x5db6629beabfc9fcafe280261585cecdb79978e5fbef79c15403603501c0900601c5d57fe4f76fcb6dde540015fe00093576ffea650a0d250000851868281aa29492c2260e28b06c
  | 2, 1 => 0x57f80024d000998000015febefffc0026759a31324866871a0410862bd7cb6bfffdf8d347d9feea807fbdb2ffb667fe64e692758386534ca72af5f2daffff7a2491d67eabfc9fcafe3f6ff9fe
  | 2, 2 => 0xfaaff27f2bf8fdbfe7fbfffffffffffe89267595cecdb562a3c5fbef2fbfbaa01fef6cbfed99fffffedb7fffbefffef7fd73b36de65e397efbde7a31324866871fdf76af99b196d8a7c79acb358d
  | 2, 3 => 0xc5d57fe4f76fc34d9e47eabb49fcaee3f6fb9fe5cecd279978a5fbee79e990ca41af1da8804419ffffffffffffffffffff77f7ff4109377fffea605557200d64a024980071755ff835d3f2db7785
  | 2, 4 => 0x1020801000005db66298e8aa006c2241a4910cc50a5add002450c39781bbf7dffbffffe8926759ffffffd0424da2499803fffffffffffe8926759c5d57fe4f76fc34d9e46bd7cb6bfffdeb9e5f5f
  | 2, 5 => 0x5cecd279978a5fbee79ebd7cb6bfffdf8d347d9efdf7fefffffa2499d640015fe00093576ffea6c5d57fe0d74fcb6dde169d4cb61bf1de890461905500daf69b502401d63eaaa37fca6d7f6d9ffe
  | 2, 6 => 0xfffffffffffff3cf9fe71755ff93ddbf2db7795fffffffffffffffffffffffffffffffffffffff05500d80d4075ff67a9ce8aa006c2240d24886aaf5f2daffff7ffff7fff17400193d48b2d91195
  | 2, 7 => 0x50a0d25000080820c01173b36de65e397efbde7fffffffffffffffffffd73b36de65e397efbde700000000000051860283ffea37fff6dfffd9fff05500000d40202400007ffffff410937ffffea6
  | 2, 8 => 0x50a0d25000080c30e01bffffffd3ddbffffffb7fffffffffffffffffffe8c4c9219a1c68104218c5d57fe4f76fcb6dde568c4c9219a1c7f7ddabeffffffd0424df3cf9a83fffb49fffeebfffb9ff
  | 2, 9 => 0x85557fa4f76fc34d9e47fffffffdaff7ffffffeffffffd0424dfffffa9bfffffffffffffffffff7eeedb7b9f9e7fbef7bc60a20064020052488625cecdb79978e5fbef79ffffffffffffe8926759
  | 2, 10 => 0xddfdfffdf7efdfffffdebd7cb6bfffdfcf3c7f9ddfdfffdf7efdfffffdf1755ff93ddbf2db7795ffffffffffffeb6ddf77fffffffffffffffffffffffffffffffffffffffffffffffffffadb77dd
  | 2, 11 => 0xaf5f2daffff7f3cf1fe7fffffffffffffffffff3a2a801b0890349221a973b36de65e397efbde7ffffffff6bfdfffffffbfffffffffffeb9e7f5fc5d57fefffffcb6ddf768c4c9219a1c68104218
  | 2, 12 => 0xc5d57fe4f76fcb6dde56bd7cb6bfffdfcf3c7f9a31324866871a0410863fffffffffffffffffffffffffffffffa2499d6777f7fff7dfbf7fffff7ddfdfffdf7ef82499d471755ff93ddbf2db7795
  | 2, 13 => 0x3a2a801b089020000122bd7cb6bfffdfcf3c7f905500d80d40702401807ffffffe75f3ffffffe7e7d77fe6ff7feb6dde760444921181860104210c5d57fe4f76fdffffedc000000bef6c80000159
  | 2, 14 => 0xffffffd0424dfffffa9bfffffffffffffffffff5cecdb79978e5fbef79fffffffffffff8d367d95cedfff997cf5fbfff9c00116c000830002240050a0d25000080c30e01bfffffffffffffffffff
  | 2, 15 => 0x5cecdb79978e5fbef79d42834940002030c380650a0d25000080c30e01abd7cb6bfffdfcf3c7f950a0d250000800008003ffffffc35d3ffffffa7fffffffffffffffffffffffffffffffffffffff
  | 3, 0 => 0xffffffd0424dfffffa9bffea01fff6cbffd99ffc5d57fe4f76fcb6dde5400000000000176d98a6af5f2daffff7f3cf1fe7fffffffffffe8926759ffffadfffff7a2491d67fffffffffffe8926759
  | 3, 1 => 0xefdf7fefffffeb6ddf77ffffc9ffffebffff9ffc5d57fe4f76fcb6dde57ffffffffffffcf3e7f9faaff27f2bf8fdbfe7fabd7cb6bfffdffffdfffffffffffffffb6dbbdeffffffffffffffffffff
  | 3, 2 => 0x2fbdb200000566bd7dfebfffffcf3e7f900052d80024500091800e8aa006c2240d24886afaaa807f29b0fdb667f81555fe03593c0926601ffffadfffff7ffff7ffebd6800bff6cbcf181f9
  | 3, 3 => 0x1020801000000410200bffea01d3d48bffd99b7ffffffffffffa2499d671755ff93ddbf7ffffb7d5f5fff4f76fcf7dfe5c000000bef6c80000159af5f2daffff7f3cf1fe4e8bffe6c2b74d26ee6a
  | 3, 4 => 0x5cecdb7b9f9e5fbef7bffffffffffffffffffff50a0d25000080c30e01b1755ff93ddbf2db7795fffffff4f76ffffffedebd7cb6bfffdffffdfff0000002fbdb2000005671755ff93ddbf6fbf7b5
  | 3, 5 => 0x5500d80d40702401807eabfc9fcafe3f6ff9fefffa807ffdb2fff667fce8aa006c2240d24886a50a0d25000080c30e0180000000000012491084fffa807ffdb2fff667fffffffffffffffffffff
  | 3, 6 => 0x5cecdb7fbfbe5fbef7ffffffff492977ffffeaeaf5f2daffff7f3cf1fe488080008204080000083a2a801b0890349221abffffffffffffadb77dd5cecdb79978e5fbef79f77f7ffe75f3f7ffffe7
  | 3, 7 => 0xfffffffffffffffffffd73b36de65e397efbde75cecdb79978e5fbef79c00000000000000000000000000000005db6629bfffffffffffe89267595cecdb79978e5fbef79f1755ff03593f2db7685
  | 3, 8 => 0xffffffffffffae79fd7ebd7cb6bfffdfefbd7fdaf5f2daffff7f3cf1fe68c4c9219a1c68104218af5f2daffff7f3cf1fe7ffffffffffffadb77dd0000002fbdb200000567bf7dffbfffffefbf7fd
  | 3, 9 => 0xc5d57fe4f76f82499c471755ff93ddbf2db77953a2a801b0890349221abbf7dffbfffffefbf7fdaf5f2daffff7a2491d6573a349e656297edb9e7fffff27ffffaffffe7fc0000000000000000000
  | 3, 10 => 0x3eabfc9fcafe3f6ff9feefdf7feffffff3cf9fe7fbbfedfefffbfeffdff5cecdb79978e5fbef79feabfc9fcafe3f6ff9fe00057f80024d0009980173b36de65e397efbde7
  | 3, 11 => 0x2fbdb200000567eabfc9fcafe3f6ff9fe00057f80024d0009980173b36de65e394e3a5e1ffffffd0424dfffffa9942834940002030c3806ffffffd0424dfffffa9b77f7fff7dfbf7fffff7
  | 3, 12 => 0x57f80024d0009980173b36de65e397efbde7c5d57fe4f76fcb6dde57ffea01fff6cbffd99ffc5d57fe4f76f8a69dc57fffffffffffe892675905500d80d40702401807ffea01fff6cbffd99ff
  | 3, 13 => 0x57f80024d000998000000000000005248822ffffffffffffa2499d67ffea01fff6cbffd99fffffa807ffdb2fff667ffffffc9ffffebffff9fffffa807ffdb2fff667fc000000bef6c80000159
  | 3, 14 => 0xfaaff27f2bf8fdbfe7fbfffffffffffe892675900012480004100010803ffffff410937ffffea6c5d57fe4f76fdffffedfffea01fff6cbffd99fffaaa807fbdb2fdb667ffffffff410937ffffea6
  | 3, 15 => 0xc5d57fe4f76fcb6dde56bd7cb6bfffdfcf3c7f9ffffffffffffffffffffffffffffffffcf3e7f90000000000000000000173b36de65e397efbde7ffffffffffffa2499d67ffea01fff6cbffd99ff
  | 4, 0 => 0x5db6629815403603501c0900601c5d57fe4f76fdffffedf1755ff93ddbf2db7795faaff27f2bf8fdbfe7f80015fe0009340026600fffa807ffdb2fff667fd73b36de65e397efbde7
  | 4, 1 => 0xfffa807ffdb2fff667fd73b7ffe65f3d7efffe7fffffffffffffffffffffffeb7ffffdffffdfff5dfcdff9d78f5ffeff9fffea01fff6cbffd99ff05500daffdb702401d668c4c8019a1c28104018
  | 4, 2 => 0xa20320062870a0010063fffffffffffffffffffffffffdb4addfffffbb8e8aa00400000d24882250a0d25000080c30e01bffffff410937ffffea6c5d57fe4f76fdffffedf1755ff9bfdff2db779d
  | 4, 3 => 0xaf5f2daffff7f3cf1fe7eabfc9fcafe3f6ff9fefffa807ffdb2fff667fc0015fe00093400266000000000000000000000000000000000176d98a6ffffffd0424dfffffa9beeffdbfdafe7f7ffbfe
  | 4, 4 => 0xc5d57fe4f76fcb6dde5400000000000176d98a6fffffffffffffffffffe8c4c9219a1c6810421855f0dfd0d40f0e70f81feabfc9fcafe3c63e1f8feeedb7fbfbeffbef7ff1755ff93ddbf2db7795
  | 4, 5 => 0xffffffd0424dfffffa9bffffff410937ffffea6af5f2daffff7f3cf1fe71755ff93ddbf2db779558acd279038800088503fffffffffffe8926759faaa807f29b0a0000563ffffff410937ffffea6
  | 4, 6 => 0x3a2a801b0890349221abeabfc9fcafe3f6ff9fe3a2a801b0890349221abfffffffffffe8926759af5f2daffff7f3cf1fe7ffea01fff6cbffd99fffffba4fffdf3fff76ffe8c480019a0c28100018
  | 4, 7 => 0x5cecdb79978e5fbef79feabffffcaff7f6ffffe0005720002480009800162b349e65e2976fb9e750a0d25000080c30e01abd7cb6bfffdffffdfffaf5f2daffff7f3cf1fe573b36de65e397efbde7
  | 4, 8 => 0xbef6c80000159af5f2daffff7f3cf1fe6bd7cb6bfffdfcf3c7f9fffffffffffff3cf9fe7ffea01fff6cbffd99ff00057f80024d00099803eabfc9fcafe3f6ff9fe
  | 4, 9 => 0x5500d80d407024018040015fe0009340026600c5d57fe4f76fcb6dde57eabfc9fcafe3a4b71dcae4f292fbff6f38f17e573b37fe65e3d7efbfe7ffffffd0424dfffffa9beabfc9fcafe3f6ff9fe
  | 4, 10 => 0x520000080000800000000000000176d98a60000000000005db6629beabffffcaff7f6ffffefffedb7fffbefffef7fffffeb7ffffdffffdfffffffffffffffa2499d6542834940002030c3806
  | 4, 11 => 0xf3b3f6d66879ac71e87a8c4c9219a1c68104218ea8f726f2bf8f9afc7f2bd7dfebffffe8926759ffffffd0424dfffffa9bfffffffdaff7ffffffe3a2a801b0890349221a815403603501c0900601
  | 4, 12 => 0xa31324804041a04108028c4c9219a1c68104218faaff27f2bf8fdbfe7fbfffffffffffe9966f5ba31324866871a04108600015fe000934002660000057f80024d00099803ffea37fff6dfffd9fff
  | 4, 13 => 0xfffa807ffdb2fff667fffffffffffffe8926759faaff27f2bf8fdbfe7fb1755c993ddab2db7195feeffb7fbffeffbff7febd7cb6bfffdfcf3c7f93a2a801b0890349221abffffff59a9f7ffffebe
  | 4, 14 => 0xfffffffffffff3cf9fe573b36d40083008224005cecdb79978e5fbef79d73b36de65e397efbde7af5f2daffff7ffff7ffebd7cb6bfffdfcf3c7f9faaff27f2bf8fdbfe7fbfffffffffffffffffff
  | 4, 15 => 0x5cecdb79978e5fbef79d77f37fe75e3d7ffbfe70440090094060200100400000000000176d98a6faaff2500248a0098003fffeb7ffffdffffdffffffff27ffffaffffe7ffffffffd3ddbffffffb7
  | 5, 0 => 0xaf5f2daffff7f3cf1fe573b36de65e397efbde7ffffffffffffeb6ddf77fffffffffffe8926759a31324866871a04108631755ff93ddbf2db7795d5f5fff4f76fcf7dfe5d0201490000202083004
  | 5, 1 => 0xaf5f2daffff7b2cb1de71755ff93ddbf2db7795c5d57fe4f76fcb6dde571755ff93ddbf2db7795af5f2daffff7f3cf1fe7ffea01fff6cbffd99ffddfdfff4f76fdffffedf1755ff93ddbf2db7795
  | 5, 2 => 0xfffa807ffdb2fff667fc0000000000000000000fffa807ffdb2fff667ffffea01fff6cbffd99fffffffff9d7cfffffff9feabfc9fcafe3f6ff9feaf5f2daffff7f3cf1fe7ffea01fff6cbffd99ff
  | 5, 3 => 0xfeeffb7fbffeffbff7ffeaab49fca6e3f6db9feaf5f2daffff7f7df3feffffffffffffe8926759fffa807ffdb2fff667fd42834940002030c3806af5f2daffff7f3cf1fe7ffea01fff6cbffd99ff
  | 5, 4 => 0xffffffffffffa2499d668c4c9219a1c68104218ffffffffffffa2499d671755ff93ddbf2db779550a0d25000080c30e01bffea01fff6cbffd99ff5cecdb50960e5fbef29fffffffd3ddbffffffb7
  | 5, 5 => 0xfaaff27f2bf8fdbfe7fb1755ff93ddbf2db7795ffffffd0424dfffffa98000000bef6c800001590000000000005db6629942834940002030c3806c5d57fefffffcb6ddf7400000092d4880000111
  | 5, 6 => 0x50a0d25000080c30e01973b36de65e397efbde705500d80d40702401807fffeb7ffffdffffdfffa31324866871a04108631755ff93ddbf2db77950000000000005db662980440120100040100200
  | 5, 7 => 0x5cecdb79978e5fbef79fffffffd3ddbe8926711fffff27ffffaffffe7ffffffffe75f3ffffffe7fffad27ffdbafff6e7fd42820140000030c1806fffa84fffdb3fff66ffd4297ff40093430e7e06
  | 5, 8 => 0x5cecdb79978e5fbef79fffea01fff6cbffd99ff5cecdb79978e5fbef79cfdea366f725cdb48e6b5cecdb79978e5fbef79fbf7dffbfffffefbf7fdfaaff27f2bf8fdbfe7fbffffff410937ffffea6
  | 5, 9 => 0x2fbdb200000567ffffff410937ffffea6ddfdfffdf7efdfffffdce8aa006c2240c2080685cecdb79978e5fbef79c00000000000176d98a600000d80000500001800000000bef6c80000159
  | 5, 10 => 0xfffffffffffff3cf9fe400000000000000000000000000b089000000123ffffff410937ffffea63a2a801b0890349221a800000000000176d98a60000000000005db6629bfffffffffffffffffff
  | 5, 11 => 0xc5d57fe4f76fcb6dde540015fe0009340026600fffedb7fffbefffef7fd73b36de65e397efbde7feeffb7fbffeffbff7fc15403603501c0900601fffffffffffffffffffd73b36de65e397efbde7
  | 5, 12 => 0xaf5f2daffff7a2491d67ffea01fff6cbffd99ffffffffd0424dfffffa9beabfc9fcafe3f6ff9fefaaff27f2bf8fdbfe7fbffffff410937ffffea6c5d57fe4f76fcb6dde57fffffffffffe8926759
  | 5, 13 => 0xaf5f2daffff7f3cf1fe7eabfc9fcafe3f6ff9fec5d57fe4f76fcb6dde57fffffffffffe8926759fffa807ffdb2fff667ffffffff410937ffffea6fffa807ffdb2fff667febd7cb6bfffdfcf3c7f9
  | 5, 14 => 0xffffffd0424dfffffa9bfbbfedfefffbfeffdfffaaff6ff2bf9fdbfeffb1755ff93ddbf2db77950000002fbdb200000567ffffff410937ffffea6ffffffff6bfdfffffff80000000000000000000
  | 5, 15 => 0x59a64293fffffffffffe8926759c5d57fe4f76fcb6dde5573b36dfefef97efbdff000000299582000005040015ec0009300026400ffffffd0424dfffffa9b1755ff93ddbf2db7795
  | 6, 0 => 0xaf5f2daffff7f3cf1fe4e8aa006c2240d24886affffffffffffa2499d67ffffff410937ffffea650a0d25000080c30e01bffffffffffffcf3e7f9ffffadd04245ffff7a9bbf7dffbfffffefbf7fd
  | 6, 1 => 0x2a0a000b0890308201a3ffea01fff6cbffd99ffffffffffffffa2499d67eabfc9fcafe3f6ff9fea31324866871a0410863eabfc9fcafe3f6ff9fe50a0d25000080c30e01bfffffffffffe8926759
  | 6, 2 => 0x5500d80d4070240180573b36de65e397efbde7feeff27fbffaffbfe7ffffea01fff6cbffd99ffffffffffffffa2499d66bd7cb6a75f1fcf3c7e1af5f2daffff7f3cf1fe6fdfeb6ffffdfdf7cffb
  | 6, 3 => 0x5500d80d407024018068c4c921181868104210fffffff9d7cfffffff9ffffffffffffe89267595cecdb79978e5fbef79ffffffffffffe89267593a2a801900803492218bffffffd3ddbffffffb7
  | 6, 4 => 0xfaaff27f2bf8fdbfe7f8000000bef6c80000159c5d57fe4f76fcb6dde57ffffffffffffadb77dd05500d80d4070240180400000000000030c1806faaff27f2bf8fdbfe7fbfffffffffffe8926759
  | 6, 5 => 0x50a0d27fbdba0c30e57ebd7cb6bfffdfcf3c7f9c5d57fe4f76fcb6dde56bd7cb6bfffdfcf3c7f9ffffffffffffa2499d64e8aa006c2240d24886aa31324866871a0410863fffffffdaff7ffffffe
  | 6, 6 => 0xffffffffffffeb6ddf741540240350180900401ffffffffffffeb6ddf7400000018a0c00000018faaff27f2bf8fdbfe7f973b36de65e397efbde7af5f2daffff7f3cf1fe4000000bef6c80000159
  | 6, 7 => 0xffffffd0424dfffffa980000000250080000001c5d57fe4f76fcb6dde54000000bef6c80000159ffffadfffff7ffff7ffebd7cb6bfffdfcf3c7f900057f80024d00099800e8aa006c2240d24886a
  | 6, 8 => 0x2db5a200000547eabfc9fcafe3f6ff9fefffffff9d7cfffffff9fffffff410937ffffea6c5d57fe4f76fcf7dfe5feabfc9fcafe3f6ff9fe00057f80024d00099803fffffffdaff7ffffffe
  | 6, 9 => 0x5cecdb79978e5fbef79fffea01fff6cbad911dd3a2a801b0890349221a80015fe0009340026600efdf7feffffffbefdff6bd7cb6bfffdfcf3c7f9c5d57fe4f76fcb6dde57ffffffffffffcf3e7f9
  | 6, 10 => 0x57f80024d000998028c4c9219a1c68104218ffffffd0424dfffffa9bfffffffffffe8926759ffffffffffffa2499d671755ff93ddbf2db779500057f80024d0009980015403603501c0900601
  | 6, 11 => 0x5500d80d4070240180415403603501c0900601af5f2daffff7f3cf1fe7eabfc9fcafe3f6ff9fefffa807ffdb2fff667ffffffff43593fffffea705500d804005024018028c4c9219a1c68104218
  | 6, 12 => 0xefdf7feffffffbefdff542834940002030c3806efdf7feffffffbefdff7ffea01fff6cbffd99ff5cecdb79978e5fbef79f1755ff93ddbf2db77950000000000005db662980000000000000000000
  | 6, 13 => 0x5500d80d40702401807fffb6dfffefbfffbdfffaaff27f2bf8fdbfe7f8000000bef6c800001593a2a801b0890349221abeabfc9fcafe3f6ff9feaf5f2daf6bf5f3cf1fe000000000000176d98a6
  | 6, 14 => 0xfaaff27fbffafdbfe7fc000000bca6c00000158faaff27f2bf8fdbfe7fa8c4c9219a1c68104218af5f2daffff7f3cf1fe7fffb6dfffefbfffbdfffffffff4f76ffffffedf1755ff93ddbf2db7795
  | 6, 15 => 0x2bd7cb6bfffdfcf3c7f93a2a801b0890349221aabd7cb6bfffdfcf3c7f9af5f2daffff7f3cf1fe71755ff93ddbf2db7795af5f2daffff7f3cf1fe68c4c9219a1c68104218
  | 7, 0 => 0xaf5f2da4f767f3cf1ec573a2014000017ed98a6efdf7fe4f76ffbefded6001480908d83043419005500d80d40702401807fffffffffffe8926759c5d57fe4f76fcb6dde57ffffff410937ffffea6
  | 7, 1 => 0xfffffb7ffffefffff7fffffffff7dfbfffffff7ddfcdb7df7aedffef7dffffffffffffffffffff5cecdb79038c5fbef79a3574b6b7df9f4f3c7f1dcedfb7db7eedfbff7dd73b225e65e197ef9de7
  | 7, 2 => 0xfffffffffffffffffffffffb6de75e3bfffbde7cddd7fedf7efdbefdfd7fffe81ffffcbfffd9ffaf5e092fffb6f3ce17e70215c900092324b7084feeffb7f2bfcffbff7fabd6800010003cf180a0
  | 7, 3 => 0xfffa807ffdb2f3c607e7fffffffffffffffffffaa0f20000240f18f0283ffea01fda6c3ffd99fefffffffffffffffffffd62a201e4060176d99e6fffffffffffffffffffffffffffffffffffffff
  | 7, 4 => 0xffffffffffffffffffffffffffd18db7fffffb6ddfdfffdf7efcb6ddf57ffffffffffffefbf7fdaf5f202ffff2f3cf07e51300018254092c91185ddf8807df5a2dff667dffffffffffffffffffff
  | 7, 5 => 0xd8adf27d23e8ddbfe7dbfffffffffffffffffffffffffffffffffffffffeabe81fcafc3f6fd9fefffa8079d582fff6679ffffffffffffffffffffffffffffffffffffffffeaaa01400003f6d98a6
  | 7, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeabfc9d08da3f6ff9b685552d804245c34d1a03bf7dff010937efbf6a4fffffffffffffffffffe15400093d48b0d10191
  | 7, 7 => 0xffffffffffffffffffffbf7cb7bfffdfefbd7fdc4c57b64b76ecb2dd657fffb6d410833fffbca6fffffffffffffffffffffbbfed400933feffca6efda006ffdb2fbe647f6a82800bca6c3c6181f8
  | 7, 8 => 0xfffffffffffffffffffd13116d0008312cb3484044409209706430c1607fffa25fffedbfff9dffc5d45b64f72ecb6cd657ffffffffffffffffffffffffff943cdffffff9bfffffffffffffffffff
  | 7, 9 => 0xc5d52de4f767cb6d5e54203000a40e0146381e0fffff27f6bf8ffffe7fb1740010100032d91084fffa80504000a2400003ffffffffffffffffffffaaff27903c8fdbfe79bfffffffffffffffffff
  | 7, 10 => 0x5cecdb79978e4b2cd717ffffffd3ddbfadb7795408452600308492cc613ffffffffffffffffffffffff2504248ffffe29bffffffffffffffffffffffffffffffffffffffc3130240008114e384a0
  | 7, 11 => 0xc5d57fe4636dcb6dde53fffffffffffffffffffffffadfffff7f3cf1fe7fbbfede65f3bfeffde7ffffffd0424deb6dda130200019084832491194fffffffffffffffffffc312000a656094e181e1
  | 7, 12 => 0x173a201e656080800141fffffffffffffffffffd33316da65e396ebb5e5fffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 78 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 78 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 997 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 997 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 997 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 997 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_512 : ∀ i, 512 ≤ i → i < 527 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 512 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 527 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))))))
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
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2156 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2144 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2156 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512)))))) (range_split (range_split (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640))) (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))))) (range_split (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))) (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 (range_split z7_1312 z7_1328))))) (range_split (range_split (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)) (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456))) (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600)))))) (range_split (range_split (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)) (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728))) (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)) (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 (range_split z7_1856 z7_1872))))) (range_split (range_split (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936)) (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 z7_2000))) (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144))))))))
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
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1295 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 1280 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1295 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624)))))) (range_split (range_split (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784)))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))))) (range_split (range_split (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024))) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))) (range_split (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184))) (range_split (range_split z8_1200 (range_split z8_1216 z8_1232)) (range_split z8_1248 (range_split z8_1264 z8_1280)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 59 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 59 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (335799642630914933031982734920617295872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110587__k11_aux

theorem PEqualNP.Outside.V_meta_110587__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (335799642630914933031982734920617295872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (335799642630914933031982734920617295872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110587__k11_aux.upper, PEqualNP.Outside.V_meta_110587__k11_aux.lower⟩
