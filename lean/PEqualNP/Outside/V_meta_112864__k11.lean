import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112864__k11_aux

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

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfaf0f00000000000faf0f00000000000faf0f00000000000faf0f00000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccffff0000f0f0000000000000ffffccccffff0000f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00ffff0000aa00000000000000ffffff00ffff0000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffccffcc000000008800880000000000ffccffcc000000008800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfaf0f80000000000faf0f80000000000faf0f80000000000faf0f80000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffccffcc00000000f800f80000000000ffccffcc00000000f800f80000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffff0000aa00880000000000ffffffccffff0000aa00880000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00ffff0000faf0f00000000000ffffff00ffff0000faf0f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccffff0000f0f0f00000000000ffffffccffff0000f0f0f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccffff0000faf0f80000000000ffffffccffff0000faf0f80000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_61
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 52), (21, 53), (25, 57), (28, 60), (29, 61), (36, 44), (36, 52), (37, 45), (37, 53), (40, 44), (41, 45), (41, 57), (48, 52), (49, 53), (49, 57), (56, 57), (56, 60)]
def r1sG : List Nat := [12, 13, 20, 21, 25, 28, 29, 36, 36, 37, 37, 40, 41, 41, 48, 49, 49, 56, 56]
def r2sG : List Nat := [44, 45, 52, 53, 57, 60, 61, 44, 52, 45, 53, 44, 45, 57, 52, 53, 57, 57, 60]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [45239716361260, 54035675163700]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f80f98e1cc03f79b65a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffcaf9cebce6ff7bb65a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(16, 80), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (34, 98), (36, 52), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 80), (66, 82), (66, 98), (68, 84), (70, 86), (70, 102), (96, 98), (96, 112), (100, 102), (100, 116)]
def r1sG : List Nat := [16, 18, 20, 20, 22, 22, 34, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 70, 70, 96, 96, 100, 100]
def r2sG : List Nat := [80, 82, 52, 84, 54, 86, 98, 52, 54, 102, 52, 112, 54, 114, 80, 82, 98, 84, 86, 102, 98, 112, 102, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77060947194960, 41877111984180, 77129395228770]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (24, 88), (25, 57), (25, 89), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 80), (65, 81), (72, 88), (72, 104), (73, 89), (73, 105), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [16, 17, 24, 25, 25, 40, 41, 41, 48, 49, 49, 56, 56, 64, 65, 72, 72, 73, 73, 96, 96, 97, 97]
def r2sG : List Nat := [80, 81, 88, 57, 89, 104, 57, 105, 112, 57, 113, 57, 120, 80, 81, 88, 104, 89, 105, 104, 112, 105, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80372414638160, 80440865673320]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb0bf5c93
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0c00000003000300030003000300030003000300c0c00000c0c00000c0c00000c0c0003000300000000000300030000000000808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff00798fc003e3e0063833236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff42f9afca5febeb46ba33276d7ff5b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

def isoMv_107 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_iso isoMv_107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 41, 43)] (by decide +kernel) (by decide +kernel) low_61

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000f0f00000f0f0, 40, 44)] (by decide +kernel) (by decide +kernel) low_107

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 43), (16, 80), (17, 81), (18, 82), (19, 83), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (34, 98), (35, 43), (35, 99), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 106), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [11, 16, 17, 18, 19, 24, 25, 25, 26, 27, 27, 34, 35, 35, 40, 41, 41, 41, 42, 42, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 64, 65, 66, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [43, 80, 81, 82, 83, 88, 57, 89, 90, 59, 91, 98, 43, 99, 104, 43, 57, 105, 43, 106, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 80, 81, 82, 98, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [106872361936994, 82580027828304, 82682871238754, 45300654301739, 81613663320400]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 2
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff4679d46cd0785b
  | 6, 0 => 0xd717d1f4d2ab8fe47dacd9be7663a0f6595bf14b569c0c2d41e4e9c000801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a00000000f0f0f0f000000000f0f0f0f00000000f000f000f000f000a000a000a000a00f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000a0a0a0a00000000f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a5050505050505050505050505050505f000f00000000000f000f0000000000a000a000a000a000a000a000a000a0000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x642505432105
  | 6, 0, 0 => 0xf6432966432e066432d0664c29066432b064329a0664298066432706
  | 7, 0, 0 => 0x6432906
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xe00000d8ec003f0003ffff80003fc0000e1b0400003ff007fe03fc0f03f1f840f0f338c3f19fc0000d8ec003ffffc0000000
  | 0, 1 => 0xffffffffffffc363b6d51cccdf27124a800003c0fc00003300000e1b040fffc00007ffe33320d8edb57f00fc3f0381e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe22205d9ec907faaa3ffffa414bfc0f4bf5f864555fff107fe4bfc0f4bf5f849f0f338cbf19feaa8ffffe907ffffeada6dbe
  | 0, 1 => 0x54964907ffffffffffff1cccda26124a92aa03d2fd24143300549e5b040555c00005bee33325d9edb56d00fc2d0281e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7eebc742
  | 6, 0 => 0xcd1a06919f9a649660d528e8249a578420203355
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x295
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (16, 80), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (36, 52), (37, 45), (37, 53), (40, 44), (40, 104), (41, 45), (41, 57), (41, 105), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (64, 80), (65, 81), (68, 84), (69, 85), (72, 88), (72, 104), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 13, 16, 17, 20, 20, 21, 21, 24, 25, 25, 28, 28, 29, 29, 36, 36, 37, 37, 40, 40, 41, 41, 41, 48, 48, 49, 49, 49, 56, 56, 56, 64, 65, 68, 69, 72, 72, 73, 73, 76, 76, 77, 77, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [44, 45, 80, 81, 52, 84, 53, 85, 88, 57, 89, 60, 92, 61, 93, 44, 52, 45, 53, 44, 104, 45, 57, 105, 52, 112, 53, 57, 113, 57, 60, 120, 80, 81, 84, 85, 88, 104, 89, 105, 92, 108, 93, 109, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [45514594268204, 84787641018448, 111176523206708, 83683837557072]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5eeaae7c2d61221bdce189fc0b31c75feaed23dd28b634550328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888888888888888888880330033003300330033003300330033cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030444444444444444444444444444444473333333333333330000000000000000
  | 0, 1 => 0x8888000088880000888800008888000330033000000000033003300000000000000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333880088008800880088008800880088022222222000000002222222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5432d0654c27065327b064327a065432906543280654276065432106
  | 7, 0, 0 => 0x5432706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcccca1ce666caff00f1f0780fcff000ffff800000000ff007ffc00ff0e0f87f03f0f0c0007f8f333335e3199935fffff00000000
  | 0, 1 => 0x1c0066c800000e0f80000fffff00ff800300fff00007fff00cc000e06602cc0001ce60000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcccca3ce666caaa00f170500fcffaa0ffffaa53aa55fff457ffc55ff0e8faff03f0f0c452ff8f333335c3199935fffff929055ac
  | 0, 1 => 0x8844a3c4466c855aa0e8faaa0355aa000ba80030055f000055ac44cc028e26602cc8803ce62242
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x811a9a86
  | 6, 0 => 0xc3e03a50ab927ca7a22344f873bf584e5ee3a7ef3d78b30f13568186
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1a65
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 36, 44)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 43), (12, 44), (13, 45), (14, 46), (15, 47), (16, 80), (17, 81), (18, 82), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 43), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (42, 106), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 41, 42, 42, 42, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [43, 44, 45, 46, 47, 80, 81, 82, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 43, 99, 44, 52, 45, 53, 46, 54, 102, 47, 55, 103, 44, 104, 43, 45, 57, 105, 43, 46, 106, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 80, 81, 82, 98, 83, 99, 84, 85, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [86995223327824, 45514627623724, 111300473219170, 45214448963641, 42031409081132, 56243288353844, 45419802153064, 45249181396011, 83683800736592, 43220779421794, 111185150234676, 43015428385844, 45214449029177, 111218868840546, 56414918365282, 85891399955536, 43015429312564, 85891450747216, 45419802087528, 43220778897506, 111185146695732, 82580027828304, 110192540068652, 77060964037968, 84787641018448, 23524193755728, 42981068974900, 41911619113268]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 9
  | 6 => 241
  | 7 => 1759
  | 8 => 868
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9847515d8cf05f6c0199ba5bd3750239a43f52e331355411cd546e60e4deef8093977cc
  | 6, 0 => 0x479c87cd46bed37f45e3449a456dd95a4411225941e2b9ac41bb08d44160c15a410b8f7a40a15e61409ca77a3d653fe13ce0411d3ba1c7e23b7d94a93874dcce3701c371361414ea33361ac432e71b9a3181c5a631450d0f310640a22f1ca9902e7baafd2dd2a46e2c763deb2b756ebe2ad089f3298ef4f125f208a92540b77c252f6f302504f1a724dac1c424b89e1e23dbb5aa2205c38c1f14fafc1e2eed261c0b02c71bb505c11a197a9e19385f401873ced117f6bf5a15ce1046157bf58713e3953212e3f52a129ad6ee10677e5b0e9869ed0e8e6ab10dfbb8d40c3a1fe408bb7bf70843ffd707fae19b05526560035a4fa201c6b55201b1e65201220d84
  | 6, 1 => 0x89935718882c979988171e1484f4c81b84b338a984a1d444847b603584329cdb83ee57a4831a502e7f2a958c7d8ca2467c7cc7dc7c407a707aa2adde7773b94f764ac54a7626fd2f741d4fef7360aa2e72b2ee5a725f422371a0851d707cd5e47002b88b6f90b7966efdf2d16dceea986d714cbf6a4cda4e69884d7368c0b4db68a48e95667adf5665c214666585cb1163cd2f1e634b91c9629baff5628aa2e161e807f6610e7c4d5face4fb5f3795095ef8313c5e0cd01e5d64d7215bdaea035a8f475c57fbbaa256ebe03856e13848568c11c853da3f9b52fec7975109cf395088e0424f258db34dc61c724d197b794b4a87054a9f630b4a755e3349410503
  | 6, 2 => 0xcfce7589cd7f9ef6cd24e5c8cce8e26acc9e4324cc9a1e77cbdd53ddcabad823c78df739c71350dfc6905772c5fc0e2bc3fa44e1c3ebcca2c399a2b7c220f8f6c11029c5c061bc61be755071bd1d3734bc0e6a4ebb5c18d8bb0bfc60bb09fe19b96108cfb7845ef3b78103a3b6703472b5f586edb5c1c70eb53e0cfab4f68b5fb4ac3d2cb3413084b00218ffae263188aa470227aa0c47d9a2dd9a9ea1d162149db800c79d3eb6529ad0d4bd9a15b96198f191d29856799f97f716de97cd47ae97316cc1971abf4c946a632c94334c6b93354dcc920570a491a0aabc9030df6a8fb95a478f1b55888e519c7f8cdb9e198b9a6e5e8b72df238b52fc0a8a4ae1f8
  | 6, 3 => 0xff59bda7fed3f6a6fe9a90d1fd427794fc6f40dafab2700df9e43fb4f9c2fb34f88cd029f8182f5df739adcaf696f094f67484caf6386eebf2955569f2798b03f1d06efbf1857afff14eeaf3f12da9cbef12bf16ed09ef4aec45098cebf6fb41ea8532bce704dad0e6a11169e6136d08e5c6b88de593fac2e4d54f1ae269f9f7e2538373e1225954e0fe9dbfdf4548b4df13cbb2deba8478dc011c16dbfacae6dbad65d6daf6f65dd9fc1438d95f3dd1d81ec0f7d6c6a7bad5b20becd22dec8cd15ad593
  | 7, 0 => 0xa15f3e70a0ba13609fcc31209f56eac09e8b8d7098f4acd09768e8d090bc32608be65ca089a90f10891d3ec084e437e0843ffd70827c1c508188a6807b3f6a5076ca8b507689f9507392e7e0728576d0706b2c406e007f306931115064fe627061fa530061c45b5060df97305f27b2705d95f5205a3fcfc0580a7fa056da5fb056c0a58055a94d30536ccb804edec3104cf7e76045ad592042f063b04240b4f03acee8a036ac188032ae22402eedcf902d6b59702c3a51a02b0a3570272173402553d4c0247ab31023575b50210f54d01d9bbc601c8edaf01a020d9018e46f801520e1400bd337000b2724200a61875008cadbf0083a7650076f4bb00152164
  | 7, 1 => 0x12e3f52a12e1a7ed12b5d2ba128de7e8126ec33a1250a6cc12177c8b11ea91c511cf74ed11baf47f118fba89117b67e51129b4bb1116a9fd10c2f50510820ec21060928510437343103489f21010acfc10037fff0f950e8e0f5e0e0a0ed72d4f0e9bbe830e7231730e6fa2b50e41ea2f0e34febe0e1b81cd0e150fb00df55ab60d4eb07c0d1c85c60cf334f70cd582ae0cae4c4a0ca67d530ca25cb90c90f3d70c6102920c3a54940c2e3c4b0c09eee00bffd62a0be23e080bda75390b9faaee0b37ca880b36d09d0b1545f70b0786ce0af91c830aef37990aeb891c0a91bd830a8a9ccb0a8910280a6e173a0a5779500a503fce0a43a2c80a35e04f0a333870
  | 7, 2 => 0x1caf01861cadccc41cad04911c1b4f211c0db4d01c0da5871bbca6341baa94c31b9940e21b6db82a1b06643c1b0361b61affa3c11ad7126d1ad317441ad022891abfa9ea1aa375521a5d32e51a44a1e419edad7f19bdb68d19b537b4198ad642191b9f8b18f07d3e1874ded0183977af180bc52117f82e6017f479d317ed51a617e67a60178e88c9175f864b175808f0174672a6173fb09716c7292616a10851166030cc165248d9163e723d163d2d17160187df15e1007b15ce104615cdc5e3159bd474158b7e6f15192c5f150e0c8d14f5d95e14e9bf2214c20e4a14415da41394af4b1385109f1380f38d137d159a136081361351cfd3134c178f134094ce
  | 7, 3 => 0x279ce96227978bfd275e02f4274327e3273ffb7f2709a5b426c7b76426bde4b6268b58172686edaf267a268c267858ab264359e62605cd0d25ca672f25c807b9250a137524b67c9024257b6f240f806623daaaca23b5e7d7233bb5892333bd73230ff558230f3d0b22b3a1fa229e689722946f26228314d12270a70b226f8be622290fc921dba43621b7dc1b21af3d4421a1d7c62174f9112158a4ee2140fda421086d7c20d44a1520cd21e820a9d5a3205b4efb200418631ffdbfd21f48da541f454d331edf54e81ed15e401e9177aa1e4c00cf1e4bb9171e43cd461e40051e1e1458bc1df8bd821df0210f1d8e46ca1d37d14b1d25fccb1d05ce711cfaceec
  | 7, 4 => 0x2e4893422e30e5ff2e30869a2e2d98992e1b1a982dd4e77b2dd1e7c02dcef4e22dba14ed2da4c5112d9ecf902d964cd22d72c6fd2d6bd8602d52aa522d2d646f2d0bae422d054bb12cc663a72ca68d6a2c94ae572c4f33532c46766c2c138db52bf764412bdcebf62bd5c8612bcb58562ba9d5592b92157d2b7649282b743f682b6f5f9a2b57d14a2b53b0b02b4fb9e82afb0ad02acbe8192abb74782a994cca2a6e6cd02a695e602a6230c029e83dbe29e3487529e099c429bb752129aa786a293f6436293bf0c2290193c529018c1128e7344628c747de28727a4428538302283e3326282aaa3b27f85c1027f0a73527e8e7a527e6dd3527c49a3a27af3d69
  | 7, 5 => 0x3718513936cf65f836cb49de36c9134d36bd191836b585e236b4cd4d36ae235836a54b32367e9fd2365c1b033652973f364a855436364f29361f61a735f7c69d35c8ed593588fc953577b4ba3548b5b93540b386351b76b4350740e634ee810e34c2984734b1ebf2347febe2346607f83437b5fd3407c4b833ca805633a7fd0033a2557d339b8a6f3315346132c06a0632b5b44c328181fc327afdbf323d5847323c2d9e3235ea0d31ddb2e4319c30d231980a4b318250eb3167acb730d6ab4330c1874830be6335306c48763058dfd13056d599304fadc830298b25300dcf042ffdb8462fce003c2f89382a2f5671e32f547a8d2f48603c2f2ce4cc2ea2529b
  | 7, 6 => 0x3f674cd43f66c3a93f61959f3f521db63f4384b93f0ca2f23ef440913eee68cd3ee014d13e96e1f93e59480b3e5784fc3e4f1a803e1573a43dbcd7213daab3b93da1925e3d964f903d6d90453d1c2b093ced208a3ce05d593cc318d63cc28df53c766e513c58ab683c510c743c2e3a943c1ede2c3bdd2c653bac22e33b989cbb3b5e58883b56b80b3b4a39333ac2ab323a973dfe3a6dfa2b3a6750383a52722a3a36f2fc3a292a323a0bff5239ac2e7f399419c3398866643966a7d5395d73d239222a0b390150a338e0a825388cd087388b98203874dcce385a0a40384608913844ba643836422538087fa737e6f41937ccf3823798d1393782deef374682bd
  | 7, 7 => 0x492e02a5492d7257491384b748f03d5148eba98648d1af474891edbb488aaf3a48471d164842a79c483633aa4819e6114819dac64807ed7247d2f6ca47c2e0ae47bfe51347b23817478052ac4776b23b46ef871d46dbfe324634331745a8854c459b6cdd459b451e4575c7ca45553f884546a41044ccbef144b42f9544a83e8944902830446036eb44557dd644376a15440e2e5c43f8f18043d066344387f5ca434e2aa442aa23dc428bfec1428814b9425f6d374251943e4234e40241fd432741f4a305419f93924173eeaf416f5b4b4126724d40d937ca40a42f694062af31404e326340383abf4017aa0d400d907f3ff1df053fe026c93fd7371e3f8e7661
  | 7, 8 => 0x53d69f4a535e4135533d8a4953100bff530f619e530a146a5302960f52f635d452bede4352b2bba45230629b51f3d5ae51bceae65175f3085171bdfd512b010a510f6a8d50d86383508636e150495e42500285444fe4f54c4fb93aca4f8217a04f3dc68f4f30de944f2366ae4edadf1c4eda6ddd4ed3e7264ebf7f264e7fcf4a4e7144f74dac8f334d9065bf4d8e151f4d6c88044d2da6704cdeec904ca055284c9b77ea4c940c4e4c905d3b4c6437ef4c5619084c03fe494bbd02394b64531b4b4d97c54b111d3d4b0369744afd6da54af7ca634ab5ff314a6df79349af2347497a9c3e496638ed495d7fa14951cac049509259494dc8ea493bd0c749383166
  | 7, 9 => 0x5c69f2f15c5e68305c5e381e5c08ddbd5bac8a5f5b91b1505b4b4ee95b3477db5b32f1cc5b2f385c5b21f82e5b0f29b15b0e71645a9d9cf05a9ac02b5a8f475c5a82492a5a7aa1765a705b715a5722df5a5319465a518d535a38e5075a25d2055a0cd1305a00cb0059e265be59ddbbe259dd02e559b96e7759af49fa5991bd9f591fc49d5907a1d558ecde9d58a4eb6858990b0c586e969a5855e661580c7d5757e3cfd957ba3e1f572ffa5056f60e5b56ef226256cf2e8f56be6d8f56a319c956606716564a253055e7161055e266ec55cf124055c0e00555b87fe255ae46e1559d21375566d9d95525312454f92f25547a41505478e2af5466d70153fe5022
  | 7, 10 => 0x67f4f48967d0742167886c83678367c867681402675f9fad6747949566fe5d8366ecf7c466c400866689b49f664d31136631a6a365a3f96a659cd13d6565243c65392d3d651a5e0d650c761a650b3db364825b11644c991564271bc16412c20e63f7f80763f6989a63a10d9562fb8ae562fa3f2962e40f5e62e09b4262dbd30062aa4577623f3de06221ed7b61e77217618665d9615a61ae612fa23b60b4ef9f60876a4b603d677f603392ad5fe860e75fab53705f80e1005f4037585f094b695ed23b835ebee4765e7eeda35e12bb1c5e0842b65e0501665de5ef405dca229c5dc02c935db001525d94d62e5d501d965d448e255d1f060f5cea680c5c6f0635
  | 7, 11 => 0x721b127071f0a60171d4fb0671bb686171b26966718ced17713c407e70f88ce670e33d0a70dfdc7e70d4c4cb70d40c7e70b89b57708c04e07063380a705a60a27047e4447043eebd702f26527002b88b6fe505636fbc41e66f8b23cd6f41c2ea6ece9a516ecd3cef6eb7ed136e9649436e2eb5376e295eb96e290c286def1a866db9b56c6d9f73646d2332576d06753f6cf2899a6ccbae7c6cc13a4b6c64bf5c6c3f69166bb1d24d6b73e6246b34f9f16b12ba756aeacc3e6ad57c626ad46cb36a9519376a062f5d69d744bb69b666e969ad892a69a0eef06937a9b7692745de691a3e0b68da22de68c831296884795d687d8c8668428afc6841a67f6810f87c
  | 7, 12 => 0x7bf4613e7bb465297ba30c417b6994847b63ff1f7b4e4f277b3f20127b3c52347b2ffd067b2a396c7b2246947b205a2c7b0f8c157a5ea1907a0dddf179f31e1879ec401779bc33b4799459167978e7bc796e8fa478d4348d78b62cb378b5c4b4788f0fd978804a33786ac26e78632f64784d66bc78431196783066ec782cf90777f61e0377c5d40e77bbc10677a161877759e183774daf8576f61fc276ed9d2676cf6a3a767f722f763e52c07603029975bb765a75ba8bc175b61e1c759330d2757ec6317570a549756f97c57567283f75220ce474ffc07c74ef8f1a74c24d2f74849a72743ee0ce742d5f6d73803e2a737a183172b0edcf7265fc27722874b9
  | 7, 13 => 0x8577465985325e86851b1d078505c93885056fa584b1f3de84a63bd98494ef1284948c63848f9194847892e484554d61844e253483b60a8a83af9fe383a8ae4f836bd5b083631c42834dc402833e1322832734518322bf5c8320353982cc105982a48f0e8284ad9781e30ec38168d1ec8150ff198142ead8812d36fe80fa3ff280b868b780b0623380992f3d800721cb7feaedc87f7740317f6643967f1102da7eeebb767ebd748f7e931dec7e89b94e7e3a8bc17e0543c57e01dd267d967b3d7d6c15fc7d5c7fdc7d4e079d7d3d40027d29b9957d05f17a7cf4007c7ccf0fb37cb363ee7c99a72f7c71808a7c5e952b7c5e48357c4788747c0fb8a47bf5e21c
  | 7, 14 => 0x8e0bcb038dfdb1fa8dc0145e8da15e9c8d69410a8d31ab898d23426e8d1a424e8cff7a538cc924888cb338408c9d4bdd8c8f94688c7ac9f98c4661908c1c911a8bfcc3db8bdbb1c18bd4864e8bbd28898ba7fbe18b1613538aaa19238aa159518a87e8498a1885c989f3052f89e0e4fd89d173e489c66b0a89992ec68986d059897566ab8972a068896d434e890e9ee688eb1ddf88e82bac88ddddb188ba372488856b3a88816c4988665bc0884a06e7884293a58812a9be880948ff87e64047875cc5a7875bae1687446c6886fba0df86f6db9086e9adc286d4761386a57798868b433b8687d549868720c38681511886545a7c8639d35d86359f82860989d7
  | 7, 15 => 0x99541e11994f672a993a630598f1a51d98f0df7498e464ef98dce247987606ad97d5e87897cdb1f897ad9c0c97826af9974c1afc97486225971a6f7597014a57970011f096cecf1f96c5f82596c38503967d0def96416d52960312b095d1348a95aa988195a6eb71956b361294b45690940c91f194081216939eb107927c3e889278ff08926340b99248a434922dcc2591d5fadc91d10b0191c827d091c74ca491c5569d91b3dd8a9151945191462c02913b18399117501e91109a7f910866ae90f27a0090bed47590864efd90662afa90243caa901b65d28fd751e68f9491018f4736618f156fc48ef542b48ec594d28e6680e88e3c77c48e217a158e1301d6
  | 7, 16 => 0xa2d7f20ba2d4b0bba28cf627a1f52c42a1f04adca1e98882a1d88848a0c97d86a0ad0be0a0aa0458a0801229a0451ab5a03c146ba02c1f6aa02beb3e9fee25ea9fe3b1b99fac8b849f9ce0299f774de49f61e0849f2837459f25729f9ef5815a9ed43a009ea443139e54c8589e4b06549e1e2fe69df6a5c29da4174a9d68ba619d1992669d0baa739cfce74e9cc227399c89ed749c8707669c8253ef9c8151379c0dd3d39bdb0d8c9bb745719b9869bb9b78c7539b7673659b3a01d29b0f7f179b0d9c679afabf3e9aa5df369a9a9c9d9a8db0ae9a82171b9a772f7a9a552cae9a3e72399a323d879a1ae87b99ffa31e99f0740999d39a8b99ad25e5996a544a
  | 7, 17 => 0xac52b293ac523555ac1cc828ac1622fbabdbc5feabb18747aba17a17ab4f7075ab40e85fab19564bab064891aaf7b587aaea9c93aadd1ef4aa528b71aa4bde91aa2b6fbdaa01d5d7a9ff5d3ea9e9659da9dc256fa9cdad30a9beef19a93de178a93b00e6a8e27163a8ddedc8a8dc3fafa82e5aaba8093000a8001fc6a7dcc229a7bcc1fba7b04a97a78f31a8a6d67604a6cd37dda6b7216ca6935b48a641fffca64064c5a610798ba5ecd2b1a5eb437ea586cc79a553da20a5317235a5196083a5079c5ca5034202a4baddcea4b936b7a47657b0a458f83ba421071aa41daf15a40fe6ada40675bda3cd5518a385af78a3248fb8a3120dc9a2ff17c2a2dd9a9e
  | 7, 18 => 0xb5ece8e1b5cf44b6b5b29e4eb5b165e7b5a47420b5a3bbd3b574d8fab567d13fb55bb435b547959fb532e75fb5179399b5142583b5062ef2b4f05d68b4ebd3e4b4e71cfdb3f5b8e0b3a9492bb3467aafb3225e76b316b22cb30d6536b306c656b2e14902b2df2d80b2de4f3db2d23b4ab2b22548b25f9167b21ad128b20d124ab186d092b16472b8b15d032fb12d927fb125e16cb0daeb7eb0cee992b03607c1b0331e73b00e470faff5525cafe89d7eafdf39f1afcdf249afbaf55fafba7b93afa095e0af95d99eae2de2e9adf88a58ade8777fad97e07ead7911b7ad3007c6ad222919ad1e087facd2ce0cacb2ec70acaf05f1ac9d4b7eac65e7a8ac5bd2c7
  | 7, 19 => 0xbf9f4a40bf7ad17dbf6b2baebf4c849dbef6fdbcbef2dd22bedf9ff7bece5cbabea80c7dbe86551cbe5d8846be3f3643bdd6c696bda6d551bd767ab2bd507684bd3ced99bd3034d4bd166e26bcdb1d34bcb12837bca0c037bc8cd5b6bc7cbc86bc667450bc62989dbc21c0afbc1a0e58bc1030f8bbf85d47bbd88bbfbba7e2a8bb5c18d8bb3b416bbb1f6992bb119da2bb0ba955bae25455baa00935ba83e1f0b9ef2732b9b84eddb9b1511cb9a4f6d3b966b376b9373e31b9038fceb8d1f8d6b89c9b0fb89a4bd5b81bab46b8160f6db7ca9ea0b7c8b347b795b8e6b7103733b6925245b67ec999b6608a90b633bef0b62d2f2fb60c7992b6057e57b5f12616
  | 7, 20 => 0xc7d2ad64c7b683f0c7adb006c7ac598cc79bbfaec793c55ac7493d1ac745e4adc7148d88c6bcdc0bc6aa4da9c620ae6ec5fce653c5e1d940c5baed76c5ba0898c5809079c5687563c56630fac55a2346c5464492c53bce83c537b917c4f5ac40c47efdb2c43be9b6c42598aac40ccf2bc40b74e8c3d239f0c3b495f9c3545502c33fdbf7c2e4ee56c2d18c7bc2c13aa4c264edb0c21db6f2c217ba22c21091f5c1edbd90c1e6d52bc1dcdf04c1b77b09c1894602c18604b2c15eef32c158b9cac126d761c0e8fbcac0c99b53c0ac6ee5c0aad342c0a0095bc09c8d01c0979772c07bc497c07595a2c0659019c05b6139c047c27ec041c7fec014ce4dbffe1095
  | 7, 21 => 0xd0298d22d01cb6e7d0070b00cffa1899cfcce651cfcc658bcfb91ec9cf6c9496cf57979ecf4b4f55cf38cdaacf121335cf007eb0cefd84facede3082ced9bcdfced644e2ce973472ce7c4248ce6fb730ce6bcf8ace675148ce48aed4ce33b89fce2070d7ce0d269dcdd1fc9ccd2dcdf1cd2792d6cceb452accd5d24dcccb1e18ccab1497cca0153ccc88d239cc493475cc446739cc057ca9cbfc2d62cbcdcf40cb82671bcb7526edcb2badcbcb214f4fcb03894ccaf61bb6cadb30b7cad6874bca3f3f93ca3e3972ca3cff01c9fe5a86c9f7080bc9eeb17ac9da876dc9c9b956c996f30fc963e4c0c945605bc88dad80c88d7966c871f6cbc7e16c4fc7d6cdfe
  | 7, 22 => 0xd8211faad8071cd7d7c20fdfd796074cd781ce3dd74b9fccd748ae5dd6ecf6dfd6e6c563d69e9c4fd65b3f0fd62b2b33d615db57d6076318d5fe0f03d5c22955d5a64993d51fd3ddd517a3b0d4fca1f7d4f4009ed4f3ebffd4cc00b5d4a68fd9d4a27a0dd49b45a1d4799032d455c817d4550fcad44b26c6d41d58d6d40d082cd403da13d3e51f19d3c8e790d3a72901d323907bd31ed56bd3085275d2fd7436d2f483e6d2e2b12bd2c617f7d2abcf64d280a71fd276c351d27663d3d24e403bd240b5b8d238ff48d1efbedfd1b51155d1a49f92d182e795d16d7dc2d151425bd10c8ecdd0e5cc5ed0e504acd0d19668d0c04e1cd0a536ebd0563805d0497d0a
  | 7, 23 => 0xe07e1902e0734f44e03b31ccdff5457adfdd4bbcdfc62042dfa32abbdf9af509df75648adf5c2eabdf565032df407c3edf386690deea97d0deb4d876de96f6d5de6f3589de6be389de50faa1de096a95dde8cb00dd5f9754dd5c091fdd596074dd3d3700dd136f3add0fc000dcf6a505dcbe8d34dc8ee90edc40dd8fdc203b73dc198727dc08d4c8dbe7d667dbe64988dbc2816ddbb46fdbdb8b9fa6db8828b0db6f244fdb3e4505db2e107ddaf9a3fcdae8fa02dad2c205daad887cdaa84752da8eb38fda89dfb6da222d67da208f12da17b84ada0c89e9d9ec8cf9d9d04094d98405e5d9245769d8b3a6c1d8b3461ad895c88ed85b6b91d82d9777d82b1f97
  | 7, 24 => 0xe9035520e8f1bc24e8e23e30e8d515bce8ba2248e8aaa14ae8a85c02e8975068e882fafde87e4c4ee8555ecde84f7ceae83bfeede8321083e8196dc2e81538b7e7e1bd1ee78cfc46e776c717e75ca57ce7014dfae6d22a40e64d13a5e62ddff3e603d098e5f107d1e5eb0704e5e80032e5d3c32de5784610e5519e69e510ea6fe4fb9a93e4d20265e4ae3a4ae485ba91e47fdda4e44858dae441dd62e3fd62ece3efa473e3e88ab4e3c4c299e3a3e955e36e83d1e330be7de31ab5a9e2ce8c06e2a0587de27a0b8ee24b12eae243d4c0e2269ec9e21090ece20e9720e1e899f6e1db59c8e1a61f3ee1a4f3d6e182e072e14ef3e7e0cf0ae9e0942350e08e32fb
  | 7, 25 => 0xf25253aef2467e6df23a48cdf1ee5b8bf1e5d68df1e4141cf1940522f17fffb4f1707b7cf13d9f45f12f6228f0343b8cefd02737efb97255efaa685cef30ddc2ef199b4feed4f82aeecbb1d5eeaa9cb3eea400fdee9d5c85ee667abeee5db8d9ee08eb95edb1d2a7ed36b700ed0991efecfb6a2aecfa02cbecf1a046eceb083decc85af6ecc76e41ecc76811eca061deec323d4debadf43beba62559eb7388ebeb59dbd0eb477ce2eb3c8130eb05faafeae5d354eae07d5bead19e9beab89a10eab159a1ea953acdea72985bea7172b2ea267ae4ea151f54e9ef556ce9e951a2e9e8f227e9d2a346e98a8d23e97db2a0e963a711e95de944e956365ee90bd8dc
  | 7, 26 => 0xfb160008fb0291e7facdb0a8fa979d7ffa82cad5fa824da3fa73d564fa51a22ff9f3480af9df5379f9dc7b19f9d0d315f9c1622cf98415fcf9573119f94dc031f93f3d9ef8fdae2cf8bf6ecff8b68fc1f8b350f3f8aa079bf874c9fbf8718d19f85763bff82972b5f810ae04f80b89c9f8076cb5f7c64833f7aedcd5f7ae3510f7a0f4e2f7972479f7735c5ef766e720f6ea807df68d021cf68800fcf66daf89f64971e9f6495ee9f64807a8f625a9cef5fa0254f5ef30d3f5e3b212f54faaddf5128daef4dc82a0f4c72f4ef48dc47df4737d4cf41d8411f3f62bb1f3a53ff6f3750b0ff373d2a8f3667e36f33745bbf2c921e4f2b52e0af2a5904bf2967310
  | 7, 27 => 0xffe7bfc0ffde9588ffb18372ffa3360eff6babe3ff4bb2c3ff487173fed01455feb05e48feae41b9fe8fa683fe8e9fb3fe62761cfe34b6e8fdb433d5fda52802fd902d83fd3b8b21fd0886c5fcb2b799fc6db308fc6a6169fc5978d2fc38c45cfb86f4e9fb694212fb5dd615fb44f4a7fb3de12afb1d43cffb16da05
  | 8, 0 => 0x12034bf411aa665d10cf47f71081f41a107bd7e2105fae6e100673930fe2df3e0fd78a7a0fc3b1df0f6354fd0f3808bd0f0eb80d0f011b9a0e5087eb0dac57240d4b7f020d3268a60cd5cba30ca67d530c96cc030c8c6ab90c773f860c5d09e50b0609310b006cfe0adca4e30ab35a530a7b81a90a79ceff0a6e173a0a1fa6d609b19a350958a75709362f25090539cd08f35af208acfdab07c4f17b079c07a0078c230207783f8507778738072f7f9a0706b2c406eb5efe069910f80681adb40611f02b0570b7a905133d1404e2615e039fa6b502c61e3b029f3d030286ed470225911702073845018e46f80151f42a01203cb500ddf2a300cfb35b0028e6e6
  | 8, 1 => 0x25050bbd24b67c9024582c842406283b23d8dc0a2356b2fa23511c7e224ab55921fceae3213adaef212b6303211ed878210bef7d20d44a152075887420413c61201c7a391f6c42e51f598dcd1f521a9e1ee09f861e9031351e6c691a1d48f2521d29cf891d2594431cf51ab41cca14431cad04911c92f1f71bfa5e071bcad3701b7a5e6c1b37b0251afe2ed51a69146e19adf713196f8b1319056fde18d249fc188bc8eb17f479d317d0b1b8168f19c1166078f41634e8be15d172871519c45214e4c63814a557e01472a59a13f1825713e03d4013b9b29913b0aa6913a622901398ef50137f559c137eadc713172ba712afea601297dbf8127e0843120d0f3e
  | 8, 2 => 0x35a63ddb3577b4ba3570ed583532c137351f28e73517af4534ee810e3415ef4933af252d3380ffa7333debc0330faf9232ebe777326090e2321af59831b11721316461b0315b8c3830f8a76830be63352ee480802ecb0af82ecb07db2dba14ed2da4c5112d964cd22d8ab2772cfa0dc62ca68d6a2c54b4db2c3f58a52c1b908a2c07c3d52b7606152b57d14a2b1fd4852adb030f2a92cbe42a709c152a68cb132a56ef152a4383fa2a23fcd82a134ad929cf964b29c146902993b03c292cd5a0291c79c228e43b1e27e9a6bc2795f4ba2770017726c7b76426bb18582629e4ba261184d22603f20d25eb3ab625d7a57825c7729b25b8ea7e254a64ef252c39f9
  | 8, 3 => 0x4974c04748c49ed048be4be2488161e4488128734875c71448729a874824f9f147fa03ff47e2139747aa8650479eb2bf4763d5124747e7a84729fcca46a7880d466ebc01465611ed462a81b7460f7327454ab35b451c491b44cc331244a1f912431145a44210a9cf41f8ce14416b83fa416213764129e34b41082a1640bb7374407127ea3f2f8ff33f22939f3ee651823ea9d6383e70b6583e26646d3dd5d1c13dc259163d79f0be3d6e44253d4090303ceb48163bef7fd43b6409d33b5e58883b256fed3ac240543a292a3239b588833992875d394fb8b4393070e1392c4c5d38fa1ff638b59803386f3fd637839df33758d8c136cf65f836c21e2335ca05f6
  | 8, 4 => 0x5d220a4f5d17af7e5cd9d4965ccd19515c99a7b05c5e68305c240b335c09abb45be9bf4c5b104e755aec5f875a7855765a718fc25a659f515a3189ca59ad0f6d596d879459140b1a58afec955863acf8583fe4dd582b812f5709eed656fbbfa656e8bb2356bd2aed56b3b5c655802c59555817c9554b873755432b3054faa4b654c402305497707f548865cf5320374052f4ce4052da947052c74340528778155259d3f652307e33520cb61851b693ab5184b15050af687a4fd860234f3dc68f4f23b3f54ef8d9b44ee79c974eca5aec4ea4dd984dc8e0544db846f84c5ed48b4c5619084c197ce34beff0934bc1e32f4b8cf7014b7de2204a91f7fa4982a83a
  | 8, 5 => 0x6ece9a516ecbe70b6e9f6f316e80cff66def1a866deb298d6ddf9bf86ddf391b6dd143dd6d9071996d7021b16d4e497e6ccea5ed6ccba2d86caaddd26ca5b7746c9dac1a6c3fb0cc6c3d4dd16c2af9786bc50eb06ba5f3e66af684036aef6af06ad2bbe86aad1ab569df908669a020e9692341af691a3e0b6905f1de6810f87c67c3833567887f6666ef426166ecf7c466a00faf668492776633c4bb65bf9eef65a3f96a658d4dec6589e6d0638ebfe46342d33f630cd1b062fb68196256236e623d59bb61da8d7c61c4ca0961aab76f619d587e61437d3a60de9ed75fe8db155ed814615ec4e5225ec0a0d45e7a48b85e76f40d5e76281e5e46c38d5e10b92b
  | 8, 6 => 0x7e5546467e439ce07e29b6107e1a41d17dbe67387cc55b347c9d6db97bf5a68f7be7163e7be224367bb465297b6994847b4f81ea7b0689127b0410d47a55ec897a4f05177a4a86af7a32246e7a11fe8b7a00961c79fe75a079eed83c79eac4a4781bbe8877e702e177d546257761408c770394487680845376524825763302ef75ae762f75a33844756a51b375460ab475091c447433b9e7741e585273fcdb2e73f2d57473f1f2d173effae773d8428573d65445739aba4d72ddcc4d7289c442728000f8726fb1a87265fc27724be98d7238ba20722f1a6071d18b3771219ea570c409cc709007b3700d6a296ffb47d66ff842d26fe72bac6f3bee466f18262b
  | 8, 7 => 0x8fb8059a8f7e85b78f76f72b8f532f108ebcff4e8eb428be8e51afca8e446f9c8e2a5d028d8d8c8c8d7d2b808d2ca4e58cf9d90f8ca426748bf9ac1f8bf8ef468b313f378b0f80e88af699a08af104c38aebb8cd8addefd28abc432d8a59084f8a1885c9896c9c9e891d8b7388e3923388895147887fc317879cb8be878f7c00873a781287229b2986b12f5d869920c386870b918679d8ee866762fa863e8dca863507488494356b84554d61843c13038379858d836bd5b08319792382912c5381fd568a817a4a49811449ba80bf2f29808328c38080963d80761e00805cdfa18059a252800163fe7f7890767f4e6f717f3218677f2675b77ee8f9c37edf79a7
  | 8, 8 => 0xa854886da8249728a7d86a90a7451c10a7325707a707e295a6ca2c42a69ea38aa6132c8fa5b90342a51d260fa4dddfcfa3a5a005a381d7eaa2dc573ea22ad984a1b8c0b1a1817081a1227608a11191f4a0580e3aa01ea3699fdffdca9f7083209f61e0849e5286c59e2ebeaa9dbed3489d74f3089d4346a79cc887c49c702a6a9bab54569b35b8879a1ae87b99f353819980045f99541e1198a02c33977ecc11976f10839749932f973ed327971b78fa971b0b0c971a6f7596bfd52d95ccbce59579d74f95244d06943c37c093ef512a924c0e449247594f92251e76920cf37f91e15be4916cbbed913ca0a8913b18399117501e9089b0019016997d8fd5b827
  | 8, 9 => 0xbd919daabcfa3e40bceb6dddbccc0212bca947c7bca839f7bca76cc7bc99bf6dbc61b383bbe65413ba7e2584ba5dd02cba0d321fb9797ea2b917cd8fb8e99161b8acea46b8a6039ab816bc4ab7f3667ab777c4cfb7709ca2b6e81122b6c6f64cb574d8fab523ad4db3a73663b38bd90ab36f1e86b3294770b2f97e81b2eae545b270e6dfb21132e4b1835a13afe6373aafdf0f0dafb0ccd5af93f7f8af3dcd76af18598aaedf1bd4ae320383adeac070ade48d5aade478c5adbaaf93adb40031ad3efc7bacf5c393ac857047ac6a2aeaac4113c9ac0707d9abdc3790abb93d63abb18747aba938e9aba72f48ab8d39dcab658904aaab0016aa83b7faa90a9eb1
  | 8, 10 => 0xcee4c0d7ced9bcdfce2f4783cdfdc547cd9824e8cd75390ecd3d5fe9cd2c68a3cd221a8cccf611f9cbc2a3a1cb9ed109cb644391cb4cccc0cb29cfb9cb22ca65cb10881bcb0bf4d2caa8a944ca30b375c9dc7472c9c2ec3ac963e4c0c949d226c9317ce4c8b37184c8056c20c7d6cdfec74fc98cc65c11b6c61b6dcdc6160ec4c5abd254c57e8c6bc567de5cc4c3a943c45d8fa7c439c78cc401c7bcc3a8c66bc397ce49c35c2706c31a71ffc2b7086fc2935bcdc24a4dcbc217ba22c1d0a481c1c961a3c1c7c6d9c1a17268c15eef32c15b53dbc0acaabbc08bb878c05ae385c01f313fc007f3c7bf258e37bef6fdbcbed389eebe9151c1be46a967be388ac1
  | 8, 11 => 0xe0d994a5e052c65fdff6d8e6dff5457adfed4645dfd17d5fdf7e4a35df752a01df632782df333469df3041e7deea97d0ded08536de8fe568de635fcdde2301cdde1a2cf5dd32efe1dd2676c2dc73032bdc63cb42dc400327dc11c6f9db9cc1d4dab1a916da67937eda3bba91d9ab3204d980a4dad96314cbd92f797bd90dbaecd8bf007fd886ad6cd866e599d7dd553cd76b586dd7575791d744e4e4d70629ebd66298f4d64c5e49d54d50f2d5489e97d4faffb6d4f48d21d4a43cbbd4029aa7d382f9b6d33a43c5d303e22ad292fa8ed220727dd2093797d157a9bfd136118ed134612bd0cad57cd00e7b05cfe6bf07cf7e006acf304b41cf1e1ca8cefd84fa
  | 8, 12 => 0xf4abbd70f4a87c20f498f3c6f3f7ad9df3c280c9f2d80fa1f2d2750bf2806609f2721ab8f2301733f16dda4df1551f9cf0f93e04f0e506c5f0c94cbff0c136c1f0af7675f09d6ea6ef83ac5cef463ff4ef3c85c6ee5db8d9ee2ab061ee18f3a5edd61869edc22ff3ecd2ff23ec4d3744ec49cb77ec02065ceb9a0147eb96dffceb6e52dfeab83054e956365ee955a311e8d515bce8d3dd55e8975068e86d6cd7e81538b7e7b46f4be7ab06f8e75a5974e715d5c7e6dd75bfe6c9add1e6b6c017e6666fb2e646e807e642a797e5b3348ae5439b84e4fa4eb6e4f1973be4ee52bee45009ede3db6be9e2b31bb3e231d891e1e9a166e19a597ce1424fc0e1063b85
  | 8, 13 => 0xff8a339aff6babe3ff26a433fea82cddfe1aa226fe02d276fd6648a9fcfd74c7fc959272fc53be82fc1715cdfbd7cab9fbaff0d4fb692170fb615ed6fb443382fac7f7bafab63cc8fa7fc083fa615c89fa3b72c5f98415fcf9652d57f88aecd1f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7705476f6d70d67f5e3b212f5d284e5f52ca743f4e5aef1f4d26aa8
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c45d8fa7c439c78cc2f82f95be137c31b777c4cfb398956eaa83b7faa71f529ca4f402a5a31aba40a11191f4904481bd85e9baae7f7890767be7163e7b9511f56e80cff66aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe41b37b02519d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00f000f000f000f000ccccccccccccccccccccccccccccccccaa00aa0000000000aa00aa0000000000ffffff00ffff0000ffffff00ffff0000ffffcccc00000000ffffcccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffffaa00aa0000000000ff00ff0000000000fa00fa0000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffff0f0f0f000000000ffffffff00000000aa00aa0000000000ffff0000ffff0000ffff0000ffff0000ffffffff00000000faf0faf000000000
  | 0, 2 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00fa00fa00f000f000ff00ff0000000000ff00ff0000000000ffffff0000000000ffffff0000000000ffffccccffff0000ffffccccffff0000
  | 0, 3 => 0xffffffff00000000ffffffffffffccccffffccccffffccccffffccccf0f0f0f000000000f0f0f0f000000000ffffffff00000000aaaaaaaa00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000
  | 0, 4 => 0xffffffffffffffffaaaaaaaa00000000aaaaaaaa000000000000ffff0000ffff0000ffff0000ffffffffffff00000000fafafafa00000000ffffffff00000000ffffffff00000000ccccccccccccccccc8c8c8c8c8c8c8c8ff00ff00ff00ff00fa00fa00fa00fa00fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 5 => 0xfafafafafafafafaffffccccffffccccaaaa8888aaaa88880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff0000ff00ffff00ff0000ff00ffcccccccccccc0000cccccccccccc0000ffff0000ffff0000fafa0000fafa0000ffffffcc00000000ffffffcc00000000ff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 6 => 0xaaaa8888aaaa8888aaaa8888aaaa8888eeeecccceeeeccccaaaa8888aaaa8888ffffff00ffffff00ffffff00ffffff00aaaa888800000000aaaa888800000000ffffffffffffffffff00ff0000000000ffffffffffffffff0a0a0a0a0a0a0a0acccccccc00000000cccccccc00000000ff00ff00ff00cc00ff00ff00ff00cc00
  | 0, 7 => 0xff00ff00ff00ff00aa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0fffff0000ffff00000000ffff0000ffffffffccccff00cc00ffffccccff00cc00ffffccccffffccccaaaa888800000000fafafafa00000000fafafafa00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 8 => 0xffffffffffffffffaa00aa00aa00aa00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffff00000000ff00ff000000000055555555ffffffff55555555ffffffffffffffffff00ff00f0f0f0f0f000f00000ff00ffffffffff00ff00fffffffffffffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 9 => 0xcccccccccccccccc8888888888888888fafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffccccaaaa8888aaaa8888aaaa888855555555555555555555555555555555ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00ff00ff00fa00fa00aa00aa00ffffff00ffffff00f0f0f000f0f0f000
  | 0, 10 => 0x3333000033335555777755557777aaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffffffffafafafa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaa55555555aaaaaaaa55555555ffffffffffffffffaaaaaaaa0000000000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333
  | 0, 11 => 0xaa00aa00ffffffffaa00aa00ffffffffffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555cccccccccc00cc00cccccccccc00cc00ff00ff00ff00ff00ff00ff00f000f000fffffffffffffffffaf0faf0faf0faf0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffccccffff0000aaaa8888aaaa0000
  | 0, 12 => 0xff00ff00fa00fa00fa00fa00fa00fa00cccccccc00000000c8c8c8c800000000aaff88ccaaff88ccaaff88ccaaff88ccffffcccc00000000aaaa888800000000ffffccccffffccccaa008800aa00880000003333ffffffff00003333ffffffffff00ff00aa00aa00fa00fa00aa00aa00ffccccccffccccccaa888888aa888888
  | 0, 13 => 0xffffccccffffcccc0000000000000000ffffccccccccccccaaaa888888888888aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000000000ffffffff05050505ffffffff00000000ffffffff55555555fffffffff0f0f0f0fffffffff0f0f0f0ffffffffff00ff00f000f000ff00ff00f000f000ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 14 => 0xffffffccffffffcc0000000000000000ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffffccccffffccccfafac8c8fafac8c8f0f0f0f0f000f000f0f0f0f0f000f000faf0f8f0faf0f8f0faf0f8f0faf0f8f0ffffffffffffffff0505050505050505ffffffffffffffffaaaa8888aaaa8888
  | 0, 15 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0ff0000ffff0000ffff0000ffff0000ffffffccccffffccccffff8888ffff8888ffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff05ff05ff05ff05fffffffffffffffffffafafafaf0f0f0f0ffffffff0000000000000000ffffffffffffffccffffffccff00ff00ff00ff00
  | 1, 0 => 0xffffffffffffffffffffffff0000000005050505050505050505050505050505ffffffffaaaaaaaafafafafaaaaaaaaaaaaa5555aaaa5555aaaa5555aaaa5555f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffff00000000fff0fff000000000fafafafaf0f0f0f0fafafafaf0f0f0f0cccccccc000000008888888800000000
  | 1, 1 => 0xfffffffffafafafafffffffffafafafaff00ff00ffffffffff00ff00ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffccffffffccffffccccffffcccc33333333000000003333333300000000cccccccccccccccccccccccc00000000ffffffffccccccccffffffffcccccccc
  | 1, 2 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafafafac8c8c8c8fafafafac8c8c8c8f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f533333333333333332222222222222222ffffffffffffffff55555555555555550000333300003333000033330000333300000000000000005555555555555555ccccccccffffffffccccccccffffffff
  | 1, 3 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffffffffffffffffaaaaaaaaaaaa0000aaaaaaaaafafafafaaaaaaaaafafafafffffffffffff0000ffffffffffff0000ffffffccffffffccffffffccffffffccffffffffff00ff00ffffffffff00ff00fffffffffafafafafafafafafafafafa
  | 1, 4 => 0xaaaaaaaaffffffffaaaaaaaaffffffffffffccccccccccccffffccccccccccccffffaaaa00000000aaaaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000cccccccc88888888cccccccc88888888aaffaaff00000000aaffaaff0000000055555555000000005555555500000000ffffccccffffcccccccccccccccccccc
  | 1, 5 => 0xcccc0000cccc0000cccc0000ccccf0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffffffffffff0000ffff00000000000000000000aaaaaaaaaaaaaaaaffffffffaa00aa00aa00aa00aa00aa0055505550555055505550555055505550ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 1, 6 => 0xffff0000ffff0000f0f00000f0f00000ffffffffffffffff000000000000ffffaa88aa88aa88aa88aa88aa88aa88aa88fafafafaaaaaaaaaf0f0f0f000000000ffffaa00ffffaa00aa00aa00aa00aa00cccccccceeeeeeeecccccccceeeeeeeeffffffffffffffffffaaffaaffaaffaafafafafafafafafafafafafa00000000
  | 1, 7 => 0xfffffffffffffffff5f5f5f5f5f5f5f5ffffff00ffffff00ff00ff00ff00ff00aaaaaaaa88888888aaaaaaaa888888880f0f0f0f0f0f0f0f0f0f0f0f00000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0fffffffffffffffffffff0f0fffff0f0
  | 1, 8 => 0xffccccccff000000ffccccccff000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafa0000000000000000fff0fff000000000f0f0f0f000000000ffffffffaaaaaaaaffffffffaaaaaaaaccccccccc0c0c0c0ccccccccc0c0c0c0fafafafafafa0000fafafafafafa0000
  | 1, 9 => 0xffffffffffffffffaa88aa88aa88aa88fafafaf0fafafaf0fafafaf0fafafaf0cccccccccccccccccc00cc00cc00cc00000000000000000055555555ffffffff05050505ffffffff05050505ffffffffcccccccccccccccc8888888800000000ffccccccffccccccffccccccffccccccf0f0f0f0f0f0f0f0fafafafafafafafa
  | 1, 10 => 0xfff0fff000000000fff0fff000000000faf0faf0faf0faf0faf0faf0faf0faf0ffaaffaaffaaffaaffaaffaaffaaffaaffccffccffccffcccccccccccccccccc55005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ffffff0000000000
  | 1, 11 => 0xffffff00ff00ff00ffffff00ff00ff00050505050f0f0f0f050505050f0f0f0fff000000ff000000ff000000ff000000ff00ff00fa00fa00ff00ff00fa00fa000000000000000000f0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444fafafafafffffffffafafafaffffffff
  | 1, 12 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c055ff55ff0000000055ff55ff00000000ffffaaaaffffaaaafafaaaaafafaaaaafffffcfcfffffcfcf0f0f0f0f0f0f0f0ccccccccddddddddccccccccddddddddfa00fa00fa00fa00fa00fa00fa00fa00cccccccccccccccc8800880088008800aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 13 => 0xff00ff00aa00aa00ff00ff00aa00aa000000000000000000aa00aa00aa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa55555555505050505555555550505050ffffffffffffffffaaa0aaa0aaa0aaa00f0f0f0f000000000f0f0f0f00000000f0fff0fff0fff0fff0f0f0f0f0f0f0f000ff00ff0000000000ff00ff00000000
  | 1, 14 => 0xa0a0a0a000000000a0a0a0a00000000aaaa0000aaaa0000aaaa0000aaaa000000005555000055550000555500005555fafac8c8fafac8c8fafac8c8fafac8c8fffafffafffafffafafafafafafafafa55ff55ff55ff55ff55ff55ff55ff55ffccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff
  | 1, 15 => 0x333333003333330033333300333333000000000000ffff00000000fffffffffffffffff0f0f0f0fafafafaf0f0f0f055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffff0000ffff0000fff00000fff00000aa008800aa008800aa008800aa008800
  | 2, 0 => 0xff00ff00ff00ffffff00ff00ff00ffffcccccccc88008800cccccccc880088000f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffffffffffffff000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffffccccccccf0f0f0f0c0c0c0c000005555000055555555555555555555ff55ff00ff55ff00ff55ff00ff55ff00
  | 2, 1 => 0xccccccccccffccffccccccccccffccffaaaaaaaaaaaaaaaa0000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccffccffccffccffccffccffcc000000000f0f0f0f0f0f0f0f0f0f0f0fffffccccaaaa8888ffffccccaaaa8888
  | 2, 2 => 0xfff0fff0ff00ff00f0f0f0f000000000000033330000ffff000033330000ffffffffffffffff0000ffff0000ffff0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffcccc0000000000000000cccccccccccccccccc00cc0000000000050f050f050f050f050f050f050f050f00000000555555555555555555555555
  | 2, 3 => 0xffffffffffffffffaaaaaa00aaaaaa00ffff0000ffff0000ffff0000f0f00000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaa00aaaaaa00aa00aa00aa00aa00f0f0f0f0a000a000f0f0f0f0a000a000eeeeccccaaaa0000eeeeccccaaaa0000ffffffffffff0000ffffffff00000000aaaaaaaaaaaa0000aaaaaaaa00000000
  | 2, 4 => 0xeeeecccceeeecccceeeecccceeeeccccaaaabbbbaaaabbbbaaaabbbbaaaabbbb05050505050505050f0f0f0f0f0f0f0f00000000000000000f0f0f0fffffffffffffffffffff0000aaaaaaaaaaaa0000000f000f000f000f0f0f0f0f0f0f0f0ffafafafafafafafafa00fa00fa00fa0000000000000000000505050505050505
  | 2, 5 => 0xaaaaaaaaaaaaaaaaaaaa8888aaaa8888fffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaaaaa8888aaaaaaaaaaaa8888fafafafafafafafaf0f0f0f0f0f0f0f0fff0fff0fff0fff0faf0faf0faf0faf0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffccccffffccccffffcccc00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaa
  | 2, 6 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffff0000000000ff00ff0000000000ccccccccccccccccccffccffccffccffccccccccccccccccddddddddddddddddf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3eeeecccc00000000eeeecccc00000000fafaf8f8fafaf8f8fafaf8f8fafaf8f8
  | 2, 7 => 0x333333333333000033333333333355555555555500005555555555550000f5f5f5f500000000f5f5f5f500000000f0f0f0f0fffffffff0f0f0f0f0f0f0f0fffffffffffffffffafafafaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffffffffffffffff5555555500000000
  | 2, 8 => 0xffffccccffffffffffffccccffffffffffcccccc00000000ffcccccc00000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffccccffffccccfcfcccccfcfcccccf0f0f000f0f00000f0f0f000f0f00000ffffffffffffffffaaaaaaaa8888888833333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 2, 9 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cff00ff00ff55ff55ff00ff00ff55ff5500ff00ff00cc00cc00ff00ff00cc00ccffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 2, 10 => 0xffffffffccccccccaaaaaaaa88888888ffffff00ffffff00fff0ff00fff0ff000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffaaffaaffaaffaafaaafaaafaaafaaa00ff00ff00aa00aa00ff00ff00aa00aafac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaf
  | 2, 11 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffff3333ffff0000ffff3333ffff000005050505000000000505050500000000fafafafaf8f8f8f8fafafafaf8f8f8f8ff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00
  | 2, 12 => 0xffffffffffffccccffffffffffffccccaaaaffffaaaaffffaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000000000000f0f0f0f0000000000000000aaaaaaaa00000000aaaaaaaa3333333333003300333333333300330000000000000000005555555500000000ff00ff00ffffffffff00ff00ff00ff00
  | 2, 13 => 0x55ff55ff55ff55ff0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000000000000a0a0a0a0a0a0a0a00ff00ff00f000f000ff00ff00f000f0ffffffaaffffffaaffffffaaffffffaaffffccccffffccccff00cc00ff00cc00ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 14 => 0xfaf8faf8faf8faf8faf8faf8faf8faf8ffffffffffffffffaaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0fffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff0ff00ff00ff000000ff00ff0000000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88
  | 2, 15 => 0x555577775555777755557777555577770000000055555555000000005555555555445544554455445544554455445544faf0faf000000000faf0faf000000000fafafafa00000000f0f0f0f000000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 3, 0 => 0xaa00aa00ff00ff00aa00aa00ff00ff00f0f0fffff0f0fffff0f0f0f0f0f0f0f0fafafafafa00fa00fafafafafa00fa00f0f0f0f0fafafafaf0f0f0f0fafafafaccccccccffffffffccccccccccccccccfafafafafafafafafafafafaf0f0f0f0aaaa888888888888aaaa888888888888aa00aa00aaaaaaaaaa00aa00aaaaaaaa
  | 3, 1 => 0xffffffff000000005555555500000000fffffffffffffffff0f0f0f0ffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaafafafafafafafafafaf0faf0faf0faf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0faf0faf0f0f0f0f0faf0faf0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffff
  | 3, 2 => 0xffffffffffffffff5500550055005500ffffff00ffffff00aaaaaa00aaaaaa00fffffffffffffffffa00fa00fa00fa00ffccffccffccffccfcccfcccfcccfcccf0f0f0f0f0f0f0f0f0f0f0f0fffffffff5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f055555555555555555555555500000000fafafa00fafafa00fafafa00fafafa00
  | 3, 3 => 0xffffffffffffffffaaaaaaaaaa00aa00ffffccccf0f0c0c0ffffccccf0f0c0c055555555444444445555555544444444ccccccccccccffffccccccccccccffffffffccccffffcccceeeecccceeeeccccddddccccddddccccddddccccddddccccaabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ff
  | 3, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaa8888aaaa0000aaaa8888aaaa00003333333333333333333333330000000011113333111133331111333311113333fafafafafaf0faf0fafafafafaf0faf000ff00ff00ff000000ff00ff00ff000033333333222222223333333322222222ffccffccffccffccaa88aa88aa88aa88
  | 3, 5 => 0xffffff00ffff0000ff00ff0000000000fffffffffffffffffffffffff0f0f0f000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffffffffffffffffffffffaaaaffffaaaaffffffffffff0000f0f0f0f0f0f00000ccffccccccffccccccffccccccffcccc0000ff000000ff000000ff000000ff00
  | 3, 6 => 0xffffffffffffffff0f0f0f0f00000000fafafafafafaf0f0fafafafafafaf0f00000ffff0000ffff0000ffff00000000ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff0000000000003333000000000000333300000000fffafffafffafffafffafffafffafffa
  | 3, 7 => 0xffff0000ffffffff00000000ffffffff00000000ff00ff0000000000ff00ff00aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffccffcc00000000ffccffcc00000000ff00ff00ff0fff0fff00ff00ff0fff0f0000000000000000ffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff00ff00ff33ff33ff00ff00ff33ff33
  | 3, 8 => 0xf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ccccccccffccffccccccccccffccffcc000000000000ffff000000000000fffffffffffffffffffffff0fff0fff0fff0555555005555550055555500555555000000000000000000aaaaaaaa00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030
  | 3, 9 => 0xfff0fff0fff0fff0fff0fff0fff0fff0fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeee00000000eeeeeeee00000000eecceecceecceecceecceecceecceecceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffaa00ffffaa00ffffaa00ffffaa00ffff0000ffff0000ffff0000aaaa0000
  | 3, 10 => 0xffffffff00000000ffffffffff000000ffffffffff000000000f000f000f000f000f000f000f000f55555555555555550000000000000000000000000f0f0f0f000000000f0f0f0fffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeecccccccceeeeeeeecccccccc0000aaaa0000aaaa0000aaaa0000aaaa
  | 3, 11 => 0xffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000ffff0000ffff000000000000333333330000000033333333ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffcccccccccccccccc
  | 3, 12 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffffffffccffccffffffffffccffcc
  | 3, 13 => 0xfffffafafffffafafffffafafffffafa0000000000000000ff00ff00ff00ff00ffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033
  | 3, 14 => 0xfffffff0fffffff0fffffff0fffffff0ffffaaaaffffaaaaffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000ffffff00ffffff00ffff0000ffff0000ffffaaaaffff0000ffffaaaaffff0000
  | 3, 15 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff000000ff000000ff000000ff000000ff000011111111111111111111111111111111
  | 4, 0 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x904c0d018005024120340603d411040020040050240c0340603d4090380d0180050240c02c0602940902007018005010030080500140400c02004005
  | 6, 0, 0 => 0x90481d0ac150018000240c090200180060002302421080220018000241203406004006000230302a0082200180008c090382001800600029024280081500180009c090301d0181c60000c03406098250018000240c09002018006000230242100822001800024210800607c0060001e0240c0741c00180006c1a008060541960001805c02018150598000241201815050006
  | 6, 0, 1 => 0x302412008340018000240c0cc0d018156000090300b0181c00180009c030241200815600009048240080600180008c0903020018326000090301d0c41c00180008c0c0082e09400600003024300081500180000c0904802098006000230240c0bc2001980008c0c0a820088006000230240c0b82d0018000242c00806054006000090480d018150018000241203406014006
  | 6, 0, 2 => 0x2303002018150f58000f00904802054006000230240c0083b00180008c0407802014006000230240c0800603d8000240c0e839018006000090301d0182605980002412074310e000600009048240800600180008c040780200400600003024120083700180008c09030020d800608c35024020180f001c00040090481d0540060001207431054250018000601200806054166
  | 6, 0, 3 => 0x8c040240201847001c2304409080060040070000903006098140018000240c03406118006000090304502c060558000241a03406054006000090300d018440018000241210c06054006000090743105442001800024121040d018006000090cc120340605580008c09100060fc00600009030020b81f001823010090080603c00700009030240183e00180008c0908420018006
  | 6, 0, 4 => 0x90300d018260018000240c0900214000600009030240084f001800024121380d018006000090300d0184d00180008c0903002130006000090480d0184b0018000301d0181c094006000030244a0081500180008c091240b018006000090303a0340600180008c09048200180f6000110400c0081500180008c09030060f83260002302448018010018000240c09039018006
  | 6, 0, 5 => 0x230240c008570018000242408006144006000090302403406001800024120341514000600003024120542d0018000240c03406158006000090302408050001800040180480205400600009030550080606580008c09084060f8006000090900e008060018000240c150060700060001b048020c4150018000240c0080614c006000090301d018520658000242400806144006
  | 6, 0, 6 => 0x1e02412034150018000241203406098006000090301d0180a00180007809030240800060000302412008380018000241207431004006000270240c090020198000241202c06054196000230240c0082e0018000a409030020dc00600009048590c41500180008c0904c20018006000230240c0085800180002424038200180060000304802054250018000780903024008006
  | 6, 0, 7 => 0x9090210080600180008c0908420140006000090483a008310018000245b03406054006000090300d0185200180000c0900815108006000090302400831001823078090300b004007000230245a01c0600180008c0c0a80213c00600027024120340605580008c090840214000600023024210084f00180009c0903024080066000230240c0802e0018000241207431014006
  | 6, 0, 8 => 0x2708c090840201982304009030200040070000400c0c0081500180002424084200180060002302461080060018000241203431054006000230240c00860001800030240a80201800600009048020185f0018000240c090200c40060002307809084020018001780c0080605400600023024120082e00180008c09030020185d6000230242103406001800024120745c054006
  | 6, 0, 9 => 0x23024210803100180008c090301d0b80060000400c12008150018000240d01826144006000090300d0985000180008c09084020c4006000090301d0181c00180009c2302421080066000230240c0086500180008c09030021900060000c0902a080060018000240c1640607000600023078090842000180008c090300218c00600009048020546200180000c0905c02054006
  | 6, 0, 10 => 0xc090200182500180008c2a08420018006000090481d0181c0018000240c03406070006000091a40d0181500180000c09048020540060001e0240c0342600180000c09048020140060002302402018151a180008c0919c39018006000090302400866001800030240080609400600003024120080100180008c2a08402018006000090300b01826065800024120743112c006
  | 6, 0, 11 => 0x9048730c4150018000240c0900b018006000090480d0183800180008c1e0240c1c8006000230240c080061c580008c09030021c06f6000230240c0086e0018000240c090061b400600009030020186c0018000240c074061ac006000090303a1a80600180000c090482005400600012034060542500180009c090300d01826600023024020b8510018000240c09020198006
  | 6, 0, 12 => 0x2702412074310558000240c0e8020181660000903002018151e58000240d0181510800600023024780083700180008c2100806094006000230240c1d02000180008c09030020dc7760007604802018151d580008c09030200dc6f60002708c09030020b98000241207431098006000090300d0c42600180006c120080605419600009030200186c00180008c0903074008006
  | 6, 0, 13 => 0x90301d0704f00180008c090086514400600011024020c4010018000240c1fc06098006000090302408022001800024120740605416600009030080080600180008c3504002004006000231f8020181500180008c210800609400600023024610340600180008c7d030021f000600023024200187b0018000240c1e80d018006000090302400822001800024121cc5c054006
  | 6, 0, 14 => 0x23030020188400180000c090481d054006000030240c0341500180000c090484e00800600009084020181f0018000240c03406014006000090480b0c41500180000c090480212c006000230240c02c0611d8000240c20c060700060000903008080060018000241d0181c1440060000920807018150018000240c0741c1400060000903081034060018000240c0741c200006
  | 6, 0, 15 => 0x24122140d018006
  | 7, 0, 0 => 0x1e0240c0083707c0070002322c090300205400700023078090301d004007000230240c00801228007000230240222415144007000230240200450144007000090306a0180107c00700023078090300212c0070008800c09030020540070008706c0c00806054197000090304e090020180070002708c090300201886700009008310545107c007000230240c0800611c0070002708c09030060543e7000230240201838108007
  | 7, 0, 1 => 0x230240c10006098007000230780903039054007000230240c0e406098007000230241200815248007000230240c018910b40070002302417018150b400700023024120089005400700009238200181507c00700009048020183807c0070008f0240c0e802018007000230244e08006144007000230248e1a806054007000230248d018150b48c70002303002018150941670002708c0903041080067000230240c1380d018007
  | 7, 0, 2 => 0x230240c16406158007000990241200831054007000230240c26002018007000230240c0e802140007000090306a0181507c00700009238120080605400700009030020189707c00700023024120803105400700023024020544f144007000230240c2580201800700009030950080607c007000091d81200806054007000230240c00815250007000230240c0083124c00700023024120080603c007000090302003406098007
  | 7, 0, 3 => 0x2305c0201815094007000230240c08006284007000230240c008a000400700023024120080614800700009030020189f07c007000230240c00815278007000230240c0080627400700009008900545107c0070002708c3502402018017000230240c008062700070002323402018150948c70009b0240c0e802018007000000240c0900201800600009030020185f07c00700023268090a0020540070002708c0903059018157
  | 7, 0, 4 => 0x230240c008a8054007000090306a018a707c0070002708c090301d018017000230243a00806144007000232980903002004007000230240c00806294007000230240c104020c40070009b0600c008062900070002303002018910940070002306c0c008310540070002708c09030020184b70000903002018a407c007000230308100806094007000230240c008a312c00700023030151402d094007000230240c00806288007
  | 7, 0, 5 => 0x9030020c42607c007000230240c2c0020180070002302402054512bc007000230240c2b80612c007000232b4090300b018157000230300201801094007000230301d018380940070002708c0904802018ac700023024120084b140007000230240c008062ac00700023078090302012c007000230780906802054007000230240c018050b4007000230780903002110007000230240c008062a800700009030022a41507c007
  | 7, 0, 6 => 0x230240c074062d4007000230241213802140007000230240c0740615800700023078090304e0800070002302441084020180070002307809030021180070002300c09030150b4007000230240c2d006054007000230240c00889098007000230240c008062cc0070002708c090304001815700009030022c81507c00700023024120085c05400700023040180300205400700023018150b45109400700023024b1008060fc007
  | 7, 0, 7 => 0x240c09020018006000230240c0082613c007000232e00c2dc06054007000230780900801144007000230241207415140007000230240c0e04f0b4007000230240c08015228007000090300d01815098007000230242005450144007000230300201805094007000090301d0183807000700023024120080611c007000230240c00806054b67000230240c03415140007000870240c16406054197000230240c018a70b4007
  | 7, 0, 8 => 0x9008060544207c007000230240c104200c40070002300c0c008150940070002708c09030200184b7000230240d018151440070002708c09068020181570002708c090300201844700009030bb0181507c0070009b02412074060540070000903002018ba07c007000230240c00831218007000870240c0080612c197000230240c0e0500b4007000230240c0c4150f8007000230240c008062e40070002302417008060e0007
  | 7, 0, 9 => 0x290240c008060540070002708c0903002004507000870240c13802018197000230240c0088915800700023030200180109400700023024060e02d144007000230240c2fc2001800700023030410a802018007000090300612c2d07c007000270240c008310541f700023024be0080612c0070002303002018a7094007000230240c018bd0b4007000230240c018152f000700000024120340605400600009030022402607c007
  | 7, 0, 10 => 0x23024121cc06054007000230244108420018007000230240c30c06054007000c20240c0740609800700099024120085c0540070002302412008c1054007000230240c008262bc007000870240c0740605419700023030020e0500940070002708c090304e0800670002708c0903002018467000230240c074060dc00700023030020e04f094007000230240c3000201800700023078090081514400700023078090303a008007
  | 7, 0, 11 => 0x232b40c0080612c757000230240c008561400070002303020018150940070000c0080612c2507c007000230240c02c0605419700023024c7030020540070002303002018bd0940070002302402018c6144007000230d409008310040070002708c09008060045170002331409030020dc00700023024120080628400700023298090302005400700023030060982d094007000230240c13820018c47000230240c150060e0007
  | 7, 0, 12 => 0x230244a0800605400700023030020e0252bc007000270240c008900541f7000230240c08026140007000230240c33802018007000230240c008cd12c0070002300c09030020e0007000230240c00806330007000230240c0080632c007000870241a00806054197000230240c07431004007000230240c0082632800700023024c90302005400700023078090480212c0070002708c09030c800806700023008060e051094007
  | 7, 0, 13 => 0xc074060542507c00700023078090300d054007000230240c034060980070009b0600c00806054167000230240c0740634c00700009030020181507c167000230240c0740634800700023030410a82001800700023078090484e0080070002708c09008060545170002708c090303a008067000230240228c151440070002303002018d1094007000d00240c008060540070000c138020182507c007000230240c0080633c007
  | 7, 0, 14 => 0x935c0c008310540070002307809030020980070002307809030380b4007000230240c358200180070002708c0c018150b4257000230240c02c0600400700023024ae0181514400700023078090481d05400700023024120740609800700023024120081522800700023024d507406004007000090486a0181507c0070002307809080151440070002302412018010b4007000230242001826144007000230240c350150b4007
  | 7, 0, 15 => 0x230240c008311100070002302412018050b4007000230240c008150b800700009234020181507c8c7000230248e00806004007000230240c36c06004007000230240c00806070007000c20240c00826140007000230240c018da0b4007000230240c0084b248007000230240c0080636400700099024121cc06054007000230244e084020180070002708c09048020184b700009030d81a80607c007000230240c0089012c007
  | 7, 1, 0 => 0x230240c0084738400700009030020189107c00700009030810080607c0070009b060170080605400700009030151402d07c0070000905c020181507c007000230240c018e00b40070002708c1e0240c0080170002304802018010940070002303002350150940070002337c0900806004007000230240c00806378007000230240c0803112c007000230d4dd008060e0007000230241a0083105400700023024dc13802018007
  | 7, 1, 1 => 0x230240c3942001800700009030020180107c007000090301d0183807c007000230240c008311180070002302412008a00540070002307809030e40540070002708c090300d018157000230240c008e3054007000230240c0183f0b4007000230240c1380224800700023030020ac150940070002708c090484e008067000870240201815144197000230780c00838094007000230d40938802018007000230240c13802240007
  | 7, 1, 2 => 0x2303006054ea0940070002708c09030060e02d700009018150b45107c007000230248e00806054007000230240c0741524800700023024e9018151440070002303002018da0940070002708c090481d01815700023298090480205400700023024060542d3a0007000230240c07490054007000230240c138200c4007000230244a39c060540070009b0600c00806004007000230240c008063980070002708c0908006054517
  | 7, 1, 3 => 0x23024020c4011440070002307809030020d0007000230240c008062901670002303002018e0094007000230240c008d31400070000008c0908402018006000230240c008d2140007000230240c008063b00070002708c1e0240c0081570002304802018150940070002307809030022d40070002708c0903002018267000230780903002158007000230240c008a3098007000230480201805094007000230240c008063ac007
  | 7, 1, 4 => 0x2302402018153c08c700009030020181507c00700009030020180507c00700023024690800605400700009030540181507c00700023024ef1380201800700023030020183f094007000230240c018ac0b4007000230240c2b806098007000230240c0085c12c0070002302412008261400070002307809030200980070002708c0903002018ee70002302412008063b400700023024d5008011400070000c008151402507c007
  | 7, 1, 5 => 0x9902412018150b40070002307809030f4008007000232b402018151447570002708c0c008060e02570002307809030021c000700002018151442507c00700023024ef07406054007000230240c3cc02018007000230240c39c060e0007000230240c080063c8007000230240c018930b4007000230240c074061480070002300806054e80940070002708cf10240c008157000230240c08006070007000230248e0080629c007
  | 7, 1, 6 => 0x2303002018ac094007000233e40c080060540070002307809030020dc0070001e00c09048020540070002307809030023e0007000230240c018ea3dc0070002302412358020180070000903002018a707c007000230240c1a8060040070002302402334151440070002303002018f63d40070000c00815094af07c0070002708c090301d018ac7000230240c0744b140007000030240c0081507c007000230240c0e8020c4007
  | 7, 1, 7 => 0x230240c3f4020180070002302412008060e0007000230d4090080611c00700087078090300205419700009030020e04f07c00700023030310542d09400700009238020184b07c007000230240c008063f0007000870240c008060981970002708c0903002018b57000230240c008063ec0070002708c0903002018567000230240c008063e8007000230240c018383a8007000230240c1540201800700009030200180107c007
  | 7, 1, 8 => 0x230240c0740611c0070002708c09030ae01815700023024120083112c0070002708c0904802054507000230240c388021400070000008c09084200180060002708c1e0240c080157000230240c008153fc0070002304820018150940070002708c09030200182670000903002018153f8007000230241d0184b14400700009030020e05007c007000230300201893094007000c20780903002098007000230248e08006054007
  | 7, 1, 9 => 0x9030200181507c007000230240c008c112c007000230240c0080617c0070002302402018383a0007000092384e0080607c0070000903002018bd07c007000230240c008f613c0070002304009030150b4007000230242001c06004007000230240c1a80605400700023025000080612c0070001e0240c0542d07c007000c20240c0080607000700009030060982d07c00700023024be00806098007000990480201815094007
  | 7, 1, 10 => 0x10303002018f607c007000230240c0343105400700035374020181507c007000230240c408060540070002302402054512480070002303041008060940070002302412138020c4007000092381d0181507c007000230240c00806404007000230240c1cc0612c0070002302420018d21440070002302402240151440070002304409008060040070002708c090302f00806700009008060e05107c0070009b0600c08006054007
  | 7, 1, 11 => 0x1e030020542507c007000230250700806054007000870240c00806158197000230240c009060040070000c008060982507c0070000903002018d107c00700023024ef0081514000700023024120743105400700023078090300234c007000230780903002348007000230240c1a80629c0070002708c090300201837700023024200c415144007000230240c00852140007000230240c0181541400708c094100c00806004008
  | 7, 1, 12 => 0x230240201852144007000234200903002054007000230240c008cd0980070002302412080060e0007000030240c04802054007000870240c0340605400700023078090c002054007000273080903002018267000230780904802098007000c20240c008a30980070002307809030200dc007000230400c00815094007000230780935402004007000230240c0c4380b4007000232b40c008060987570000903020018a707c007
  | 7, 1, 13 => 0x2708c09008062b0517000230240212c50144007000230240c0800625c007000090306a0184b07c0070002708c09030020c40170002708c0c36c06054257000230240c25420018007000230240c00815188007000230240c0080642c007000230240c07406284007000270240c018150b41f70009902412008060e0007000230241200806070007000230250a38802018007000230240c01815424007000230240c2ec06004007
  | 7, 1, 14 => 0x2708c0903002018d37000230240c008523280070002303041080060940070002708c0903002018d2700009048020180107c00700009030023501507c0070002302402170151440070002306c0c008060e0007000230240c0084714000700023030020c4380940070002303002018860940070010d030020181543000700023030060543e09400700023078090301d12c007000230241202c06054007000230240c0084b228007
  | 7, 1, 15 => 0x2708c0904802018267000230240c0083115800700009030020ac1507c007000230240c00890098007000230240c008062450e70002708c09354020180170001e0240c0083807c007000230240c138022280070002703002018150941f7000230244e00850144007000230240c26039018007000230240c08006290007000090304e1a80607c007000230241236c06054007000230d409018010b400700009030e70181507c007
  | 7, 2, 0 => 0x230240c00806440007000230240c08031098007000230240c074060e10e7000230240c008061ac0070000903002018da07c007000230240c07415228007000230241d05450144007000230240c00826248007000230240201847144007000230240c0090f054007000230240c008c11180070002708c1e024120081570002307809030e20080070009b0600c0082b05400700009238020545007c0070002304009030020e0007
  | 7, 2, 1 => 0x230240c018380f80070002708c090301d0184b700023298090300212c007000230d40201801094007000230240c214020180070002307809030020551370000903002018e007c007000230241700806054167000230240c0087c13c007000230240c008a012c0070009b060120080605400700023024120091205400700009048020181507c00700009048020180507c0070000903006054ea07c007000230240c00806444007
  | 7, 2, 2 => 0x2307809048020dc007000230240c45c060540070000904802018a707c0070000900806054e807c007000230240c00815458007000230301d0180109400700023078093bc0205400700009030d80080607c00700023030020184b094007000230240c00806004167000230240c008a114000700009030020183f07c007000230780903002148007000230791503002054007000230240c13914018007000230240c1e802018007
  | 7, 2, 3 => 0x230240c018440b4007000230242001815108007000c20240c00831098007000230240c16802018007001190240c008064600070002303039018150940070002302402018a1144007000230240c0085c0980070002302473018151440070002708c09030020549270002708c09030e20080670002708c09030022401570002302402304151440070002708c1e0240c008ac7000270240c008060e01f7000230240c104061b4007
  | 7, 2, 4 => 0x23078090300211c00700009030020189307c0070002302402018fb3a0007000230240c1fc06054007000230240c0082b29000700023024121a806054007000230244a13802018007000230240c164060e000700023040ad0300205400700009030310542d07c00700023078090084b14400700023024be008064700070000903002018ac07c007000230240c46c06004007000230240c0091a054007000230241a018150b4007
  | 7, 2, 5 => 0x230240c1e820018007000230780913802144007000230240c3606a018007000234780c080060540070002708c093bc0201815700023024ef008a30540070009b0240c07406098007000230240c21420018007000230244a074060540070002708c0903002018527000230240c0742614000700009048200181507c007000230240c074063b4007000230240c00806474007000090306a0545007c007000230240c004500b4007
  | 7, 2, 6 => 0x23024060042d144007000230240c0080648c007000230240c00837248007000230d40935802018007000230240c01815488007000230240c00831348007000090301d018150700070002708c090300212c507000230240c484020180070001e0248e0081507c007000230240c0080648000700023030200184b09400700009238020182607c007000230680201815094007000230240c0080647c007000230300201844094007
  | 7, 2, 7 => 0x230240c100060e0007000230240c0080624400700023030020045009400700023024120083109800700023024d50083100400700009030410080607c007000230240c01815494007000230240c018154900070002307809074151440070001b030020181507c0070000c008310542507c007000230241d0182614400700023024020548a144007000091a8060545107c007000230240c0083134c007000000240c03406098006
  | 7, 2, 8 => 0x234a40903002054007000100240c0081507c007000230240c008c1098007000230240c150060040070002708c090304e0085070002708c090080612c51700009030900542d07c0070002302402018a2144007000230304e08006094007000230240c16820018007001190240c008060040070002307809030024a00070002303002018460940070002708c090300249c157000230780903002498007000230300222415094007
  | 7, 2, 9 => 0x270240c36c060541f70002302412008062e80070002303002004252bc0070002708c09138020185170002300c09030020040070002307809030024b4007000230240c1392c01800700023030020544f094007000230240c0743112c0070002300806004510940070002708c090301d054507000230780903002284007000230240c4ac02018007000230240c1cc060980070002708c0903002018477000230240c074064a8007
  | 7, 2, 10 => 0x2307809030024bc00700023024120184b0b40070002708c09048020c4157000230240c388020c4007000230240c0800648000700009030020c43807c00700009030020188607c0070002708c090740605451700009030060543e07c0070002329809008151440070000c008900542507c00700023024122ec06054007000230240228015144007000230241a008060e0007000270248e008060541f7000234b809030d6018007
  | 7, 2, 11 => 0x23078090301d098007000230240c008262280070002302402098501440070001e0240c1a81507c0070002307809030010b4007000090306a0182607c0070002302402018ed144007000230240c080062440070002300c0903002054007000230240c20420018007000230241708006054007000230240c02c0612c00700009030410800607c007000230080605451094007000230303a00806094007000230240c4c002018007
  | 7, 2, 12 => 0x230240c00831148007000230240c07406070007000230248e0080612c007000230240c009330e00070002326809030020dc007000230240c36c0612c007000230240c4c806054007000230240c35802140007000230240c08006004007000230240c104020880070002708c0903002018a170002708c0903073018157000230d409008063c8007000230240c009310540070002307809030020e10e7000230240c0080629c007
  | 7, 2, 13 => 0x230248e13802018007000230248d008060fc007000230780c0080109400700023024d6008061440070000903002018154dc19700009030022403807c00700009030020193607c00700023030200545009400700035024020180107c00700023025350080605400700023024ef0083105400700009030590181507c007000230240c009340540070002708c1e0240c0084b700023048020184b094007000230240c074063c8007
  | 7, 2, 14 => 0x2708c09030060042d70002308006054510940070002302412008060541670000008c09030020b8006000230248e07406054007000230240c008a0098007000230300d01815094007000230240c008064e00070002302402018381440070002708c1e0240c138027000230484e00806094007000090301d0180107c007000230240c080060140070009b0600c0080612c00700023078090311405400700009030020184b07c007
  | 7, 2, 15 => 0x230240c0083111c00700009030400181507c00700023030060e02d09400700009030390181507c007000230240c4ec0b0180070002300c0903020054007000230240c008064e80070002708c1e0240c074157000230481d0181509400700023024020c44b1440070002708c090301d0182670002708c09030020548a70002329809030020980070002708c0900815140517000270240c1a8060541f7000230240c018154e4007
  | 7, 3, 0 => 0x230240c39c06004007000230246900815140007000230240c0081c13c007000230240c018560b4007000230780912802054007000230240c008064f8007000230241d018d2144007000230244e00831144007000230240c4f40201800700023024170082b0540070002307809030023b4007000090313c0181507c007000230240c10420088007000230240c0800629c0070002303002018260940070002303020054252bc007
  | 7, 3, 1 => 0x2302412008062440070000002412074310540060002302412204020180070002302412054500b4007000230240c1a80612c007000230240c008f21400070000903024008060e0007000230241d0c415144007000230240c0082b004007000230240c0081c140007000230240c0080624c9170002708c0c0080600425700009238020c41507c007000230240c0081c200007000230d41003002054007000230240c018b50b4007
  | 7, 3, 2 => 0x2307809030d60080070002708ca60240c008157000230240c50006054007000230240c018013a8007000230242001838144007000230240c02c1514000700023078090301d0dc007000230240c034060e000700009030200184b07c007000230240c008154fc00700009068020181507c00700029078090300205400700023078090082614400700009030020184407c007000230240c080062f4007000090301d018a707c007
  | 7, 3, 3 => 0x2708c093240c0081570002307809030020e0007000230240c008312840070002708c0c008060542570002340c0c080063d80070002303002018b5094007000230300228c15094007000230240c1386a018007000230d4dd0800605400700087024120083105400700023030020185609400700009030022241507c00700009030020045007c00700023024020181c1440070002302412074060e0007000230240c00815504007
  | 7, 3, 4 => 0x230240c018370b40070002304802054500940070002708c0903002098507000230240c51020054007000230780c08015094007000230302001826094007000230240c0740625c007000230240c08006344007000230240b01815144007000230241250c06054007000090304e0800607c007000110240c00831054007000230248e008151400070002307809030024a8007000230240c0080650800700009030020184607c007
  | 7, 3, 5 => 0x230240c074062900070009b0600c0081514000700023078090312c05400700023024db01815144007001470240c0081507c007000c20240c018260b400700009030020544f07c00700023024121500605400700009008060045107c007000870240c018150b419700119024120080605400700023025460300205400700009238022401507c0070002302402018013a00070002708c0912802018157000230240c51402018007
  | 7, 3, 6 => 0x2302402018153a0007000230240201815528007001490240c00806070007000090306a0c41507c007000230300201837094007000230240c0c4010b40070002304802054252bc0070002708c09030d6008067000230240c360020180070002300c0904802054007000230240c009262480070002302402348501440070002708c1e024020545170002306c0c008060541970002708c09008060985170002352009030020546f7
  | 7, 3, 7 => 0x23024120083813c007000c20300201826094007000090304507406054007000230254b00806054007000230240c008061c4007000230241208006004007000090300229c5007c007000230240c39c062f4007000230240c2ec0612c0070009b060020181514400700087030020181509419700009008060545107c007000090303a0080607c007000230240c25406218007000230240c0743109800700023024120080629c007
  | 7, 3, 8 => 0x230240c538060540070000c018150b42507c007000230780903002070007000230240c2b8060e000700023078090300236400700023024020194d144007000230240c018d30b40070002708c09030020c44b7000230240c018d20b4007000231d80c00806054757000230241200838140007000230240c018155300070002307809030200e00070000903002054af07c00700023078091a4020540070002708c0c08006054257
  | 7, 3, 9 => 0x230240c02c06098007000230240c008060b8007000230240c008971400070002307809008371440070002306c0c00806004007000230240c2540214000700023030020c401094007000230240c08006368007000090080629c5107c007000230240c544020180070002307809048150b4007000230240c008065400070002302412018260b40070002307809030023c80070014f0240c0340605400700023024d5018010b4007
  | 7, 3, 10 => 0x230241d01815108007000230240c54c200180070001e0240c0080107c007000090306a2401507c00700023024020181554800700009030200545007c007000230250403020018157000230240c080063800070002708c090304e0083170002302412080060540070002302402018fb144007000230240c1a815140007000230244e0080610800700023024120800601400700023078090300b05400700009048020184b07c007
  | 7, 3, 11 => 0x2302420018153a0007000230480201826094007000230246a01815144007000233540201801094007000090484e0080607c007000230240c008a4140007000230780923802054007000230240c01815554007000230248e00806098007000230240c36c060980070002708c090301d0c4157000230240c080060fc0070002303002018d30940070002304009030020040070002303002018d209400700009031540181507c007
  | 7, 3, 12 => 0x2708c0903002018f27000230240c5680201800700009030060e02d07c0070002708c09030db0180170002708c09030020181c70002302559008060e0007000230240c00806560007000090481d0181507c0070002303002334150940070002708c091a40201815700009080060545107c007000230240c0080655c007000230255608006054007000090300d0181507c0070002307812008150940070002708c1e0240c008267
  | 7, 3, 13 => 0x2708c090300b018157000230240c008370006f7000230240c578060540070002307809008d2144007000230240c00801384007000235740c00806054007000230240c0080612c167000230240c0542d248007000235700903002054007000230240c018010f80070009b0600c008060980070002708c09048060542d70001e0240c0081507c00700009030020182607c007000230240c0080656c007000230240c240150b4007
  | 7, 3, 14 => 0x23030e200806094007000230240c018520b4007000230240c0080657c007000230300224015094007000230241239c060540070000c008060e02507c0070002708c0923802018157000990241208006054007000230240c13802018167000230240c358020c40070001e0240c008a707c007000270240c008060041f7000230240c0800624c00700023024020c426144007000090601200831054007000230301d0184b094007
  | 7, 3, 15 => 0x230240c10420018007000230240c0cc20018157000230240c12c500b40070002306c0c08006054007000230240c1640600400700023030200c415094007000230240c00806584007000230240205450108007000230240c0740605416700023024120082b05400700023024ef018150b40070002303002054252480070002307809048020e000700009580020181507c007000230240c018150f80070002708c1200806054257
  | 7, 4, 0 => 0x2708c090080634851700023024bb0181514400700023078090306a0540070000903002018a758c007000230240c00815588007000230240c1a8060980070002302412018153a80070002726c18030020181570002302402018ba14400700023078090300225c007000270240c008060541f70000903002018b507c007000090300228c1507c00700009030020185607c0070002307809030950080070002708c09030062b02d7
  | 7, 4, 1 => 0x230240612c2d1440070002708c09008310545170002302417138020180070016700c09030020540070002303002018520940070002302421008060e000700009030ae0181507c00700023040090302005400700009048020545007c0070001e0240c0801507c00700009030200182607c007000090301203406054007000230248d138020188c7000230300201966094007000230240c594d6018007000230240c01815590007
  | 7, 4, 2 => 0x230240c008064d8007000230240c10006004007000230240c07406244007000230240c0e406004007000230d409008060040070002302417074060540070002708c0c008062b0257000230300212c500940070002708c1e0240c008377000230240c008065a4007000230240c018470b4007000270240c0080629c1f700009030020196807c007000230780903002290007000230248d074060548c7000233bc0201815094007
  | 7, 4, 3 => 0x230304e00850094007000230080612c510940070002708c090309500806700009238060542d07c007000230246900831054007000230240c0800621800700009030020183707c007000230300217015094007000230240c00838248007000230240c1500612c0070002302402018155b0007000235ac0900806004007000230240c5a802054007001190240c0080612c0070002708c0904802018387000230240c008900e0007
  | 7, 4, 4 => 0x230240c008065bc007000230301d05450094007000270240c080060541f7000230300212c252bc007000230d40900806014007000230240c018155b800700023024120c4150b40070002300c090300212c007000230300201847094007000230240c080065b4007000230240c008313c80070002708c090306a018157000230302a008060e00070002708c0903002018977000230240c00831070007000000240c07406070006
  | 7, 4, 5 => 0x230240c2ec060980070008e008060542507c00700009030020c40107c0070002708c0903002018a47000230240c0740601400700023138020185109400700023024ef008060e0007000870240c00806070007000090303a00806000197000095d00c00806054007000230240c00973054007000092f8020181507c00700009031720181507c007000230240c02c310540070011902571008060540070002307809030025c0007
  | 7, 4, 6 => 0x2300c090301d054007000230d4090800600400700023078090304b0b40070002306c120080605400700023048020c4150940070002708c09030020c4267000230240c008065d8007000230240c2b806290007000230780900815108007000230740605451094007000230248e00831054007000230240c00889004007000230240201815144167000230240c080065d40070002300c090304e008007000230240c018a10b4007
  | 7, 4, 7 => 0x9354020180107c00700023030023041509400708c091d80c00806004008000230240c00891140007000230240c20402140007000230240c0800612c007000230241700815140007000230240c0740629c0070000903002018d307c007000230240c009270e0007000230240c0084f2440070000903002018d207c007000230240c2140d018007000230240c00933244007000230240c5dc02018007000230241210402018007
  | 7, 4, 8 => 0x23024151402d144007000230240c5ec06054007000230240c0743814000700009030023341507c00700023024020c4d21440070002303002018a10940070002304009048020540070009b0600c00831054007000230240c0080113c007000230240c0743813c0070001e024120081507c007000230240c0181505000700009048020182607c0070002337402018155e80070000903002018155e5787000ad030020181507c757
  | 7, 4, 9 => 0x90481d018150001970002708c09048db018157000230248e00890054007000090301d0184b07c00700009030020c4a707c00700009238020183807c007000230240c074062f4007000230240c018380b50e700023010090080600400700009030022400107c007000230240201891144007000230240c0548a0b4007000230240c008065f4007000230240c5f002018007000230248100806144007000230780c0084b094007
  | 7, 4, 10 => 0x230243304820018157000230240c008012bc007000230240c32002018007000230240c00805140007000090302408002018007000230d409008063440070002351c09030020540070002302412008310e00070002302412008062180070002708c090300612c2d70000903002018265f8007000230240c20c060e00070002302412018150f8007000230240c009330540070002708c0900806054427000230241d01838144007
  | 7, 4, 11 => 0x230240c0083125c00700009238020198007c0070002702412008060541f700009030e20080607c007000230301d0182609400700023030020548a09400700009030022401507c007000230240c254020c40070002300815140510940070002301009008060140070000c1a8060542507c00700023030060042d0940070002307809030020541670002307809030025fc007000230240c00806098167000230241210420018007
  | 7, 4, 12 => 0x903002018a70980070002708c0c0080612c257000232980903002604007000230240c39c0612c0070009b00c0903002054007000230240c008a714000700009030200c41507c007000230245401815144007001190240201815144007000230240c1cc060e0007000230240c1a83105400700009030020549207c007000230241a08006054007000090480203406054007000230240c080061100070002303002018380950e7
  | 7, 4, 13 => 0xc090480205400600009030020185207c0070002300815144252bc007000230240c1380235000700009031840181507c0070002307809234020548c7000090300260c1507c0070002300c0900815144007000230241216406054007000230240c08006118007000230240c008312900070000903002240a707c007000230240c0082b12c007000230240c60802018007000230101e03002054007000230240c08001140007
  | 7, 4, 14 => 0x230240c074d4054007000230240c00838250007000230244a018150b4007000230780903002244007000230242001801144007000230780903081008007000230240c614020180070002708c0c13802018257000230780905c02054007000230240c098500b4007000230240c018ed0b4007000093bc020181507c007000230240c0184b3a8007000230240c034060040070002303114018150940070002302402018a7144007
  | 7, 4, 15 => 0x9030240080605400700009030021701507c007000230318601815094007000230240c1000636800700023078090300200400700023078090301d0e0007000230240c1a890054007000230240c008382280070002708c0c0740605425700023024020e050144007000090306a0183807c007000230240c08420018007000270240c008062b01f7000090300212c5007c00700023024020e04f144007000230241207406004007
  | 7, 5, 0 => 0x230240c62402018007000230d40900806380007000230258800806054007000090482003406054007000230241210006054007000090300249c1507c00700023024020184b3a000700009030020198707c0070002340c0c008f614000700023024120e40605400700023078090542d144007000230240c2b806054167000230d4dd0081514000700023024060982d14400700009030202401507c0070002302469008c1054007
  | 7, 5, 1 => 0x230240c07406380007000230d409008060fc00700023128020181509400700009030020184707c007000230241207406014007000230300209850094007000230242001815144007000230240c0e820018007000230240c104060f8007000230240c008d11400070002303002018ed094007000230240c62802018007000090304e0085007c007000090080612c5107c007000230240c03406054007000230240c07406368007
  | 7, 5, 2 => 0x2708c090308100806700009138020185107c0070002708c09030151402d7000092080c008060540070002708c0905c02018157000230240c074060fc007000230240c0080663400700023024020c415108007000230244e008063a0007000230240c0192a0b400700009030020198c07c007000230240c62c02018007000230780903002014007000230240c15006098007000090301d0545007c007001190240c00806098007
  | 7, 5, 3 => 0x2708c090301d0183870002329809030020e000700023024172b806054007000230240c008a300400700023030d60080609400700009074060545107c00700023024120800612c0070002300c0903002098007000230240c0080663c007000090318e0181507c007000230241d018153a00070002307802054510940070002300806098510940070002307809031300080070002708c0903002018917000230240c0c44b0b4007
  | 7, 5, 4 => 0x90302408006054007000230240c2b806004007000c20240c0e802018007000230780c080b705400700023030020192a09400700023024c9030020e00070002302412008890540070002302412008011400070002307809030200040070002303002018380940070002708c09018150b451700023078090300229c00700009048020c41507c007000230240c0085c25c0070002303002098252bc0070002708c0903002018017
  | 7, 5, 5 => 0x230240c0740624c007000230240c0183e5b4007000230240c008066440070000903002018a107c00700099024121380201800700009030730181507c007000230244a008060e000708d150240c008060040080002306c0c0080612c00700023030020c44b0940070002302412138200180070002708c0c0081514025700009030023041507c007000230240c64002018007000230240c074062b0007000230240c08006134007
  | 7, 5, 6 => 0x230240c00806658007000230240c054503a800700023024e7018151440070009902412074060540070001e0240c0084b07c007000230240c65402018007000230312c01815094007000230240c6502005400700023024120081513c0070002307809030022f4007000230240c008da140007000230240c64c060540070002307809030260b40070002708c09030020180570002708c0903054018157000230240c6480612c007
  | 7, 5, 7 => 0x230240201815660007000230240c0080665c007000230240c018f20b4007000092080c0800605400700023024020ac15144007000092386a0181507c007000230240c008e0140007000230240c09002018007000230304e00831094007000230780900838144007000230240c0181c0b400700023040090300212c0070002708c0201815144257000230780903020054007000230241200805140007000230240c08006098007
  | 7, 5, 8 => 0x230240c0099c054007000230240c008061c000708c110240c08006054008000230240c0083f140007000230240c0099b0e0007000230301d0c4150940070002708c0903002018a77000230240c0099a12c00700009048022401507c007000870240c008060041970002708c0c00815094af7000230600c008060541670002300c09030020d0007000230240c0083f13c007000230240c008066640070002708c030240c008157
  | 7, 5, 9 => 0x230302001838094007000231a4020181509400700009030060042d07c00700023024be008060040070002302402054503a0007000230240c3d00201800700023024120e8020180070002708c09030db0184b700023040090304e008007000230780c00826094007000230240c00806674007000230780903002344007000230240c0bc020180070002708c09030200180170002302406054ea1440070001e0240c1380207c007
  | 7, 5, 10 => 0x230240c1200605400700023040090301d054007000230248e018150b4007000230240c1cc0625c0070002302412008152bc00700023030020181c094007000030241200806054007000230240c0080667c00700009030020183807d0e7000230101e048020540070001e0240c0741507c007000090301d0182607c00700009030020548a07c007000230240c0184b0f800700023678090300205400700009008151405107c007
  | 7, 5, 11 => 0x2302417008310540070002300c09030020dc007000230240c080062d4007000230240c08006158007000230248d0300b018157000270240c0080612c1f7000230300b018150940070002708c0903002018bd7000230240c00815684007000c20240c15006098007000230240c008066800070002708c1e0240c0542d700023048060542d0940070002708c09030060982d70002306c1a008060540070002303002018f2094007
  | 7, 5, 12 => 0x23078090480200400700009031140181507c00700023024063482d1440070002708d0303002018f67000232b40c00806004757000230240c090200180070002708c35374020181570002302412080151400070000c008060042507c007000230240c008931400070002306c0c00889054007000230242108002018007000230240c00831244007000230240c204020c4007000230240c138060f80070002708c09008060e0517
  | 7, 5, 13 => 0x230240c00815694007000230240c3cd14018007000230240c008156900070002708c1e030020542570002708c0c00806098257000230240c008cd0040070002708c0903002018d17000230240c1640612c0070002302402018015e8007000230240c39c06098007000270240c138020181f7000230240c68c02018007000990241200815140007000232380201815094007000230240c074310e0007000230240201815688007
  | 7, 5, 14 => 0x2300806004256a0007000230240c10402140007000230240c0080669c0070002306c0c008151400070002307809030370b4007000090300629c2d07c007000230240c1040213c007000270240c074060541f7000a60240c0081507c0070002304009030026980070002302469008060e0007000230241203406054007000230241262402018007000230240c0082b09800700009030022801507c00700023024310542d144007
  | 7, 5, 15 => 0x230780903002380007000230240c02c060e0007000230240c6a806054007000230780904802054007000230080634851094007000230240c00831014007000230780904802014007000230240c080060dc007000093240c0081507c0070002307809030153a800700023024026a4151440070002302412018380b4007000230240c018263a80070000c008060542507c007000230240c008380b8007000230780903002368007
  | 7, 6, 0 => 0x230d409074060040070002307809030020fc007000230244100806144007000230240c1000612c007000230240c018970b4007000236ac0c008061f0007000230240c0e40612c0070002306c0201815144007000230083105451094007000c20240c08006098007000230f0090300205400700009128020181507c007000230240c0080614819700009030020985007c007000230d409100060040070000903002018ed07c007
  | 7, 6, 1 => 0x2304802018380940070001e024020545107c00700009008060985107c0070000904802018156b0007000230780903002054777000230240c0083129c0070002708c09030e7018157000230248e008060e0007000230240c008012480070002307809008153a00070002302402018263a0007000230780c008370940070002708c0904802018017000230240c008900040070000c0080629c2507c0070002307809030200546f7
  | 7, 6, 2 => 0x23030020189709400700023078091e0020540070002708c0903002018da7000230309500806094007000230240c00850218007000230240c054500f800700009030d60080607c007001ae0240c03406054007000230241a16406054007000230240c13839018007000230240c018a40b4007000231f409030020e00070002303002018156b4757000230400900815144007000230240c080310040070002708c1e0240c008387
  | 7, 6, 3 => 0x230240c0800634c007000230248e00806600007000230240c0c4260b40070002708c0904802018157000230240c080063480070002302412008a305400700009030020192a07c007000230240c008900540070002708c090480201805700023025b038802018007000230306a018150940070009b0600c008060e00070002708c0903006054ea700023025af008060540070002307809030022b000700009030020183807c007
  | 7, 6, 4 => 0x23024060543e14400700023078090482005400700009030410900201800700023024120800609800700009030020c44b07c00700023024d5080060040070002307809030020b800700023078090300224c007000230240c0080603c007000270240c008151401f70000c080060542507c007000230240c008156c40070002708c0936c060545170002708c0903002018e07000230240c00815248007000230240c10420140007
  | 7, 6, 5 => 0x2708c0900806054e87000230240c0089029c007000230d4dd00831054007000230241a13802018007000230240c1040d0180070009907809048020540070002303002018a4094007000230240c0088912c0070002708c09030020183f70002303002018156d400700023024122b80605400700023024020c438144007000096d0020181507c007000230240201886144007000096cc020181507c0070002302402018156c8007
  | 7, 6, 6 => 0x230d4090080114000700023024ef15006054007000230241a074060540070002306c0c00806098007000230240c0740611000700023030020c426094007000230240c00831344007000230240c00806148007000090304e0083107c0070002702402018151441f7000230240c0085c00400700009030020198007c0070002340c0c008313d8007000090312c0181507c007000230240c10c06054007000230244108006144007
  | 7, 6, 7 => 0x230240c6e40605400700023025b8008060540070002304009030020980070002302459018151440070002708c09030310542d70008702412008060541970001e0240c0082607c007000230240c1a8060e0007000230240c07401140007000230240c018156dc00700023024060542d108007000090301d0c41507c007000230242108006054007000230240c0084f12c007000230240c6d802018007000230780903041008007
  | 7, 6, 8 => 0x9030410902001800700023025bb0080605400700009048060542d07c0070002726409048020181570000903002018f207c00700009238020180107c007000230240c0801524800700009030020181c07c0070002708c0904820018157000230240c38820018007001ba08c0903002018157000230240c080900540070002708c090300201893700009030200183807c00700009030022404b07c007000091a4020181507c007
  | 7, 6, 9 => 0x2708c0c008310542570002307809030150f8007000230240c018260f80070002306c0c00806158007000230080605442094007000230240c0084b2bc007000090304e0089007c007000230302a080060540070002708c1e0240c36c157000230241200831004007000090301d018260001970002708c09030db018267000090300b0181507c007000230241a00889054007000230240c0080611c007000230241d01801144007
  | 7, 6, 10 => 0x230245b08006054007000230240c08006148007000230240c008c1004007000230240c00815700007000090301d2401507c0070002302440018151440070002302439018151440070000903002018156fc0070000923802018156f80070002307809030026f40070002708c0903041008067000096f00c07406054007000230240c00806028007000230780903002218007000230300612c2d0940070002708c1b03002018157
  | 7, 6, 11 => 0x232b41200806054757000230240c0080670c0070000903002034060980070002707809030020541f70002708c0903002019c2700012008060542507c007000270240c008060981f7000230240c00831368007000230240c10402018c47000230240c6380605400700023024ef08006054007000230780903041080007000230240c1cc0600400700009238020181507c007000230240c0080670400700009030db0181507c007
  | 7, 6, 12 => 0x2302402018d23a0007000090301207431054007000230240c008cd380007000230240c018150b41670002302412008cd054007000230240c0080649800700009030027181507c007000180300201815714007000230240c0083138000700023025c401c06054007000230240c0804b140007000230241200831014007000230241a008151400070002708c100240c008157000230240c00844140007000230240c0c4153a8007
  | 7, 6, 13 => 0x23024120740612c007000230d41e02402004007000237200c008060e000700023024020c4153a0007000230240c00806284007000230240c1382014000700023024200184b144007000230240c00846140007000230240c16406098007000230240c71c02018007000230240c0340612c00700009008063485107c007000230240c08127054007000230240c008310fc0070000923802018a707c007
  | 8, 0, 0 => 0x8c09030020185209800800023078090304e00800708cad0240c0080600400808d2e0240c008060e000826409030020181507c00808c090300201815248008220230240c0080612c00808c09030200181507c00808c090300272c0600400808c09030022400605400800023078090300212c00708c090301d7280605400808c0903002018155e400808c09030060544b0b400808dc90240c0080605400808c090600c0080612c008
  | 8, 0, 1 => 0x8c09030027300605400808c09030200080600400808c0903002018153a000808c09030450080605400808d030240c0080612c008220230240c07406054008000230240c008060e10e700023078090301d05400708c090300272c06054008000230240c07406098007000230240c00815228007000230240205450144007000090306a0181507c007000230240c018010b400708c0c008060544b094008220230240c13802018008
  | 8, 0, 2 => 0x53c23024120080605400808c090300249c0605400808d030240c13802018008000230300201801094007264230240c0080625c00808c0973c0c0080600400809c230240c00806054f6808c097380c0080605400808c0c008060542573400821c23078090300205400821c230240c0080609800830809030020181507c00808c0c138020181509400808cad0240c008060540080002708c09030020184b70240c008060545107c008
  | 8, 0, 3 => 0x8c9a0240c0080605400808c09009ca0181514400808c0903002018156b400808c0904802018150940080002708c090301d0181570002329809030020540070250a030020181507c00808c090301208006054008748230240c0080605400808c09030020183812c008000230240c008a005400708c09030027440609800808c0c008060542574000808d030240c074060540080002708c090304e008067000230240c45006054007
  | 8, 0, 4 => 0x8c09030020181574c008000230244a0080605400708c090300201801000198000230240c0082614000709c8708c090300201815808c090300201815244008000230240c008063b400708c090304e008060e000821c230240c0080615800808c09030810080605400808c09048020181507c00808c093540c018150b400808c090600c0081514000800023024c90300205400708c092340c0080612c008000230300201815094007
  | 8, 0, 5 => 0x8d030240c00815140008000230240c008060e000708c1e0240c0080612c0084b809030020181507c00808c0903002018155f8008000230240c3580201800722023024020181514400808cd5030020181509400808c092340c0740605400800023078090081514400700023024020182614400708c09060020181514400808c092340c1380201800808c350248d0080605400808c090301d0183805400808cad0240c08006054008
  | 8, 0, 6 => 0x230240c4b00605400708c0903002018a705400808d03024020181514400808c09030020c4153d800808c1e0240c1380201800808c1e0240c009ca05400808c090300272806098008000230240c0083112c00708c09030020181575400808c09030dd080060540080002708c090300205450708c09030020184b001d4800023030200181509400708c0973c0c0800605400808c09030020184b000758000230240c008064a8007
  | 8, 0, 7 => 0x8c092340c0081514000800023078090300209800726c230240c018150b400808c0903006054260b400808cc50780903002054008000230240c0743105400708c090600c0080609800808c09030020e01514000808c093540c008060e000808c09030020e01513c008000230240c138020c4007758230240c0080605400808c1e0240c074060540080002708c090080605451708c09030200181500400808c0973c0c00806344008
  | 8, 0, 8 => 0x230240c02c0605400708c0923402018151440080002302412018150b4007000230240c008063c800709c230240c009ca018158000230240c0080607000721c230240c0083105400808c09008060e01514400808cad024120080605400809c2375c0903002018158220230780903002054008000230240c080060e0007220230240c008060980080002302469008060540070240c008060544b07c00808c350240c00806004008
  | 8, 0, 9 => 0x8c093240c0080605400808d6b0240c0080605400800009030020180107c00708c09030020181576800808dab0240c0080605400808c350240c008060540080240c008060541f58c00808c096c00c1380201800808c09048200080605400808c090300276406054008464230240c0080605400826c23030020181509400808ca60240c0080605400808c0c008060542609400808c0903002760060040080240c138020181507c008
  | 8, 0, 10 => 0x8c1e0240201815144008264230240c008060040080009b0600c0080605400700009030020181507c00753c230240c0080612c00809c8808c090300201815808c094288d008060540080002708c1e0240c0081570002304802018150940070002708c090300201826708c0973c120080605400808c092c40c008060e0008000230248e0080605400709c23024180300201815808c1e40c090300205400808d030240c00806098008
  | 8, 0, 11 => 0x8c092340c008060980080002307809030020dc00708c09048020181500019808c350240c0800605400809c2340c090300201815808c09030020184b07c0080000903002018a707c00708c0c594020181509400800023024020c41514400709c23025db0300201815826c230240c008060e000808c1e0240c0083805400808c09030020183809800808c09008060545100075808c09030020184b0940080002302402018d2144007
  | 8, 0, 12 => 0x8c090301d0181507c00808c097740c00806054008000230240c1a806054007000230240c0080625c00708c0903041080020180080240c008060541f430008000230240c2540201800708c097700c0080605400808c090304e0080607c00809c230240c018150b4008308230240c00806004008024d5030020181507c00808c0903002018150f80080002302412008060e0007264230240c0080605400808c1e0248d03002054008
  | 8, 0, 13 => 0x230240c0083109800708c090600c0083105400808c090300201826000758524230240c008060e000809c230248d0300201815809c23030020181509400808c1e0240c00806098008308230240c0080605400808c094280c00806004008000230240c00806290007308230240c1500605400808c0903165008060e000853c230240c0080611800809c230240c008060e015808c040240c0080605400800009030200181507c007
  | 8, 0, 14 => 0x77c230240c0080605400808c09030121380201800808c35024120080605400808c09030410080605400853c23024020181514400808c09030390080605400808c350240c0080636800808c09030020545009400808c094100c00806054008780230240c0080605400808c0903020018150f800853c230240c00815140008264230240c0800605400808c0903002018154dc00877c230240c00806004008778230240c00806054008
  | 8, 0, 15 => 0x2708c09030020c415726c09030020181507c00800023024020181510800708c09030120740605400808c090080605451094008308230240c080060540080240c008060542607c00808d2e0240c0080600400808d030240c0083105400808c09030200181514400808cad0240c0080612c00808c09030020545007c008000230240c2ec0605400708c09030020181571400809c230780903002018158000230240c008062e8007
  | 8, 1, 0 => 0x8c0973c0c0080612c008788230240c0080605400808c1e0240c008060dc00808c09030020c43805400808c09030020181521800808c094280c0800605400808cad0240c0740605400808c09030202dc0605400800009048020181507c00708c09031e10080605400808c09030200080612c00808c094280c5940205400808cad0240c1380201800808c09008060545107c00808c090480276006054008000230240c0184b0b4007
  | 8, 1, 1 => 0x8c097701200806054008000230240c0080605416708c090304e008060010e8000230304e0080609400721c230240c018150b400808c35025cf008060540080240c594020181507c00808c092340c008cd05400826423024120080605400853c23078090300205400853c230240c0080609800808c09030330080605400808c092340c0083105400808c0903041080060540086b8230240c0080605400800023030020184b094007
  | 8, 1, 2 => 0x30823024120080605400808c090301d0181500400821c23030020181509400808c1e0240c0081507c00808c09030020182607c00808d2e0240c0800605400808c09030020184b00019808c04024120080605400808c090304e0080600400808c35024020181500400808c090301d018150010e826c230240c0080629000808c09031e300806054008000230301d0181509400708c09030020182609400808c090301200815140008
  | 8, 1, 3 => 0x9c09030020181507c00808c090301d0181500019808c09030020181573400808c0900806054513a000808de40240c00806054008000230240c00806244007000230240c20402018007000230240c054500b400700023024170080605400709d4f08c090300201815808c090304e008060001986b8230240c0800605400808c0903002018383d8008000230248d008060548c708cad0240c0081514000808c1e0240c0a002054008
  | 8, 1, 4 => 0x8c09030dd0081514000821c230240c008060e000800023030020545009400708c0973c0c0081514000808c09030020340605400809c230240c008060541f859c230240c0080605400800023024060542d14400708c092f80c00806054008794230240c0080605400808c094281200806054008000230240c0080600400708c090302000815140008000230240c074060e000709c230240c0080605425808cad0240201815144008
  | 8, 1, 5 => 0x8c350240c0080612c0080002303002054252bc00708c090304e080060540080002300c090300205400708c0903002018155e800808c09031ca018150b40080240c008060541f00178808c1e0240c0480205400800023008060545109400708c09030020540114000808c0973c0201815144008000230240c0080601400708c1e0240c0081524800808c09030200181512c008001190240c0080605400708c090800201815144008
  | 8, 1, 6 => 0x26c230240c0080605416808c0c009ca0181509400808c09030200340605400808c09030027600612c00808c350240c1000605400808c350240c1380201800808c1e2b40903002054008000230240c0083814000708cad0240c0080609800808de70240c00806054008000230240c0083813c00708c0c00806054256a000808d2e0241200806054008000230240c0800600400708de60240c00806054008000230240c0080629c007
  | 8, 1, 7 => 0x23024020183814400708c090303a0080605400809c230240c04802018158000230240c0800605400700009030020184b07c00753c230240c00831054008220230240c018150b40087a4230240c0080605400808c350240c07406054008000230240c008062f400708c09008060545100019808c090cc12008060540080002307809030150b400708c0903002018157a0008000230240c018260b400708c0903002018381f0008
  | 8, 1, 8 => 0x8c9a078090300205400808c1e025cf0300205400800023030020182609400708c0973c0c0080609800808c090301d76006054008000230240c00806344007000090304e0080607c00708c09030020c4150940080002340c0c008063d8007000230d4dd0080605400708c090304e009d801800808c0935c0c008060540080240c00806054f607c0087a8230240c0080605400808c1e0240c0800205400808c090302000806098008
  | 8, 1, 9 => 0x2708c09030060542d708c092c40c0080605400808c0903002728060e000808c093540c0800605400808c090301d018150008c808d030240c018150b400808c09030020c41507c008000090301d0181507c007264230240c0080612c00808c1e0240c008150010e826c23024170080605400808c09030810080609800809c232b4090300201815822023030020181509400808c090304e008060008c8000230780c00815094007
  | 8, 1, 10 => 0x8c090600c008060e000808c350240c0081514000808c090300201826000198000230241200806004007264230240c07406054008000230240c008d405400708d0303002018150940087ac230240c0080605400809c230240c0800201815808c090484e00806054008264230240c1380201800821c09030020181507c00823c230240c0080605400826c230240c0080600400808c1e0240c00815004008220230244a00806054008
  | 8, 1, 11 => 0x8c090304e0080614400808c09031ec0080605400808c350240201815144008000230240c0080636800708c092340c018150b4008220230240c008060e000808c09030022401507c00808c096f00c0080605400826c230240c0080605400809c230240c374020181580002307809030020e00070002708c0c0080605425709c23025cf03002018158308230240c0080612c00808c09030060e0150b400808c1e0240c00815000198
  | 8, 1, 12 => 0x230240c008060fc00708c090301200831054008308230240c0740605400808c0c008060e01509400808c09031650080600400808c090301d0181514400800009030020545007c00708c030240c0080605400808c094280c0080612c008000230240c008063800070002302412008060540070248e030020181507c00809c230240c00806054018000230241200806014007308230240c13802018008000230240c018153a8007
  | 8, 1, 13 => 0x8c097b40c0080605400808c09030411380201800808cad0240c0083105400808d480240c0080605400826c230240c08006054008264230240c0081514000808c094280c0740605400808c1e0240c018150b400808c0903020018150980080002708c090300201838700009008060545107c00708c094280c1380201800808c8d03002018150940080002302402018153a000708d030240c008060e000808c09009d801815144008
  | 8, 1, 14 => 0x99024120080605400708c35078090300205400808c0903020008310540080240c009ca0181507c00808c350240c0080609800809c230240c0080600400808d2e0240c0080612c008264230240201815144008000230241208006054007000230240c0080624c00708def0240c0080605400808c09031ec08006054008000230240c0c4150b400709c230240c7b802018158000230240c008062b0007524230240c00806054008
  | 8, 1, 15 => 0x8c090304e0080621800808c0903002018153d400808c1e0240c009d805400808c09030027600609800808c09030dd00831054008000230240c104020180070002306c0c0080605400700023030020c41509400708c0973c0c00831054008308230240c0081514000808df00240c0080605400808c09031e11380201800808c09030020545014400808c092340c008060e000808c1e030020181509400853c230240c008c1054008
  | 8, 2, 0 => 0x8c09030020183807000808c1e0240c008060e000826c230240c0082b05400809c230d4090300201815822009030020181507c00808c1e0240c008150008c808c090080605451001f2808c09030020c41500400800023040090300205400730823024020181514400808df10240c008060540080001e0240c0081507c00700009030020182607c00708c09031650800605400808c0903002018156b000802418030020181507c008
  | 8, 2, 1 => 0x8c090301d0181512c00808c1e0240c008150006f8000270240c008060541f708c097d00c0080605400808c090304e0080612c008000230240c1042001800740c09030020181507c00826c230241200806054008000230240c008310e0007000230240c008062180072642307809030020540087cc230240c00806054008264230240c00806098008000230240c018150f800708c0942802018151440080002708c09030db018157
  | 8, 2, 2 => 0x230240c0740600400708c09049650080605400808d2e0240201815144008000230240c0080612c00708c09030060542d07c00809c9908c090300201815853c2303002018150940080240c008060e01507c008000230d40900806004007308230780903002054008308230240c0080609800808c1e0240c0081514400821c230240c0080605419808d2e0240c0081514000808df60240c0080605400808c0c0080605425001f58
  | 8, 2, 3 => 0x9c230240c00806054ac808c09030020544b14000808c0903002018470040080240c1a8020181507c00809cc208c0903002018158308230240c008a305400808c350240c0083105400809c230240c0080605451808c0c008060542507c00808c09030020181514800821c230240c00806004008000230240c0e40605400708c1e0250a0300205400808c094280c0080609800808df70240c008060540080248d030020181507c008
  | 8, 2, 4 => 0x8c09030020181511c00800009030020c41507c00709c230250a0300201815808c094280c008062d400808c09030020183809400808c090304e0081514000809c23024120080605400808c093540c13802018008000230240c0800612c00708c0903002018153c00080240c008060541f000758000230241a00806054007000230240c0080611000707809030020181507c00821c230240c0080605400853c230240c008060e0008
  | 8, 2, 5 => 0x8c092380c0080605400800023024020180114400708c091d80c0080605400808c09138020181514400808c090304e0e80201800808c0903002018157e0008000230240c1382001800708c09030020183807c008000230240c0080611800708c090300274406054008000230240c0080114000708c09031140080605400808c093540c0740605400808d2e0240c0080609800808c0903020018153d800808c0903012018150b4008
  | 8, 2, 6 => 0x8c09030027280600400808cad030020181509400823c230240c1380201800808cb80240c00806054008000230240201815144007000230240c0e80201800709c234b8090300201815808c09030020181528400800009030022401507c00721c230240c0800605400843409030020181507c00853c23024690080605400808c0c048020181509400808cdf0240c00806054008264230240c0083105400808cad0240c018150b4008
  | 8, 2, 7 => 0x8c090600c0080600400826c230240c1380201800808c0c080020181509400808c1e0240c1380205400800023024120080612c00708c090304e0080609800808dd70240c0080605400808c0903012008060e000808c0900806054517e400808c09030060542d0010e800023030060542d09400708c093540c00815140008308230240c0083105400808c09030020c41514400826c230240c0080612c00808c1e0240c0081512c008
  | 8, 2, 8 => 0x9c230240c008060544b80240c008060542507c00808c0c00806054250010e8000230240c0340605400759c23078090300205400808c09238020181507c00800023024121380201800708c090312c0080605400808dcf0300201815094008220230240c0080600400826c230240c0740605400800023078090300200400708c090301d0181509800853c09030020181507c00808c0903006054010b4008000230240c08015140007
  | 8, 2, 9 => 0x9c230240c13802018158264230240c0085c05400808c090302001c060540087e8230240c00806054008000230780903002054007000230240c0080609800708c0c0080605401094008000230240c018380b40070240c008060541f6f800808cc50240c0080605400808c09031650080612c00800023024120740605400708cb80240c0800605400808c09030060542d00019800023024200181514400708cad0240c008060e0008
  | 8, 2, 10 => 0x8c09030020183824400808c0903002018ed05400808c097100c0080605400808def0240c1380201800808c09030dd008060e000808d2e0240c0083105400800023030020183809400708c0973c0c008060e000830823024ef0080605400808c09030207280605400808c0c00806054250001980002708c090300201801708c110240c0080605400808d030240c0080600400821c23024120080605400808c0903020008060e0008
  | 8, 2, 11 => 0x240c008900181507c008000230240c0800609800708c090306a0181507c0080240c008060557907c00808c090600c0800605400809c230240c0080612c0080002708c090300201815708c090300201838004008000230240c008062d4007000230240c0080615800708d030240c0080605400826c230240c0081514000808c09030d60080600400808c09030020542614000808de7078090300205400808c1e024d503002054008
  | 8, 2, 12 => 0x9c230240c0740605400808c090304e00806000c4808c350240c018150b400808c0903002018380540080240c048020181507c008264230240c1cc0605400809c230240c1380201800808c0903020018151b400808d150240c0080605400808c09030d600806054008220230240c0800605400808c092340c0080600400826c230240201815144008000230241200815140007220230240c008062f4008000230780903020054007
  | 8, 2, 13 => 0x8c35030020181509400808c090304e0083105400808c1e0240c008060040080002708c090302001815708c09031d8018150b40082b409030020181507c0087ec230240c00806054008000c20240c0080609800708d030240c08006054008000870240c0080605419708c092340c0080605400808c097100c08006054008000230240c008060dc00721c2306c0c0080605400808c09030020c41512c00809c23024d503002018158
  | 8, 2, 14 => 0x230240c0080634800708c09030200183805400808c0c009d801815094008220230240c39c0605400826c23078090300205400826c230240c0080609800808c1e0240c008150980080240c080020181507c008000230240c0083100400708c090306a0080605400808c09030060542d0008c808c09048027280605400808c09594020181514400808c09030020180100075800009030060542d07c00700023024be00806054007
  | 8, 2, 15 => 0x8c1e00c09030020540080240c008060541f0010e808c0c00806054250008c800023078090480205400708c092340c08006054008000230241200806098007000232b40c0080605475700023024d5008060040070240c374020181507c008264230240c018150b400808c097f00c008060540080000c008060542507c007025cf030020181507c00808c090601200806054008000230240c0080634c00708c090300201815070008
  | 8, 3, 0 => 0x8c1e0240c59402054008308230240c018150b400808c09031650080609800808c09030060542d14400809c9b08c090300201815821c230240c1640605400809c230240c00806054268264230300201815094008000230240c0740612c00709c2302402018151440080240c008060540107c00808dab0240c008060e000808c350240c008060e000808c0903002764060e000808c090304e38802018008220230241200806054008
  | 8, 3, 1 => 0x8c0c0080605451094008000230240c08031054007000230240c0081524800708c096c00c008060540080002708c0904802018157000230240c38802018007000230240c0089005400708c1e0240c0800605400800009030020183807c00721c230240c0080612c00826c230240c2b80605400808d03024120080605400808d48078090300205400808c093540c0083105400808d0d0240c008060540080240c008060541f000198
  | 8, 3, 2 => 0x8c0903002018380fc00809c230240c0080609800808c09030020180109400809c230240c5940201815800023024ef00806054007000230240c0080614800708c090480201838054008264230240c008060e000808df00240c0080609800821c230240c0740605400808c1e0240c008150dc00853c230240c008060040080240c0080629c1507c00830823030020181509400808c094280c018150b400821c230240c13802018008
  | 8, 3, 3 => 0x230240c1380214000700023024020184b14400708c09030020183814400808c09030020184b284008000230240c009270540077f8230240c0080605400808c0903002054f614000808c09030020180107c00808c09030020184b7f400821c230241a0080605400808c092340c0080638000808d0a03002018150940080002708c0903002018ac708c092341200806054008000230240c0084b14000709c230780903002054008
  | 8, 3, 4 => 0x21c230240c0081514000800009238020181507c00708c1e0241200806054008000230244e0080614400708c09030020181580000826c230600c0080605400826c230240c0083105400808c09030020181507c00808c09030020c4150980080d409030020181507c008000230240c07415140007000230240c0080611c00708dff0240c00806054008308230240c008060e000821c230240c0088905400808c094280c009d8054008
  | 8, 3, 5 => 0x21c23024020181514400808c0903002018ba05400808c0903041008060e0008808230240c00806054008804230240c0080605400853c230240c0800605400808c0903002018a707c0080240c009d80181507c00800023024120083105400708dc90240c0080600400826c870240c0080605400808c09030027280612c00808c097f01200806054008000230241d0181514400708c094280c008060e000808c090480201815000758
  | 8, 3, 6 => 0x8c090302001815094008000230240c0080628400708c090304e009ca0180080240c008060541f0008c8
  | 9, 0, 0 => 0x264230240c0080605400808c0903002018150008c800009030020181507c00708c09030027600605400808c350240c00806054008000230240c008060e000708c09030020181500019808c09030020181500400808c0903002018150010e808c09030dd0080605400800023030020181509400708c0973c0c0080605400808c090302000806054008000230240c018150b400708cad0240c0080605400808c090301200806054008
  | 9, 0, 1 => 0x230240c0080612c00709c230240c0080605400808c09031650080605400800023024120080605400726c230240c0080605400808c090300201815098008000230240c0800605400708c093540c00806054008000230240c00806054007000230240c0080600400708c090304e0080605400808c09030020181512c00808d2e0240c0080605400808c094280c00806054008308230240c0080605400808c090300201815144008
  | 9, 0, 2 => 0x8c1e0240c0080605400808c092340c0080605400808c0903002018380540080002708c090300201815708d030240c00806054008220230240c00806054008000230780903002054007000230240c0080609800708c090600c0080605400808c090300272806054008000230240201815144007000230240c0081514000721c230240c00806054008000230240c07406054007000230240c1380201800708c0903002018153d8008
  | 9, 0, 3 => 0x8c09030020181507c00808c09030020181509400853c230240c00806054008000230240c0083105400708c090300201815000758
  | 10, 0, 0 => 0x230240c00806054007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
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
  | 0, 0 => 0xffff0000000000003fc0000f000787879e71f0703f0fe1c786640000000000000078000000000000000000001ffffff0007fffffe00000000000ffffe07e1c00000007e07f807e00000003ff1fe07f8780033330000000078000ccd8002bfffffffffe00000000000000000
  | 0, 1 => 0xffffffffff00001e00000000000000000000000000f000000000003ffc0000000000001ff800000000001fffe001f801ff0007ffe001fffffffffff0000007fe000000007ff800000000000f0000000000000000000003fffc00000ffffffc1ffe000000000003cffc00000000
  | 0, 2 => 0xfc00ff8003fff00007ff80000000000000000000000038e333332c80e7079c66ccdb32aa001fffffffffffff003ffffffff000ffff00000001e0003fc0000f00000000007e007fc000000000000000000003fffffe000000000000000000001ffffc0fc3ffffffe0
  | 0, 3 => 0xfffffff0000000003fffffff800787879e7ffff03f0fffffffe7f000000000000001ff800000001ffe000000007383ce33000000000000000000ffff00000000000000007fff8007e007fc00000000003ffc0000000000000000000000000000000001fffe0000000000000
  | 0, 4 => 0xffffffffffffffffff1c000000001ce0f38cc00000003fffffffffc0003fffff0000003fffe000000007383cfff00000000fff0000000fffffffffc0000000000787879e01c0003f0de1878464003fffc000000078000ffd8003ffffffffffe000000ffc7f81fe1e
  | 0, 5 => 0x39c1e7ffbff6ffaf800787879e01ce00380d99b665440fc03fc0fffffffe00700fc03c20000001ffff801ff0000001ffe00000000000e3e0e07e1fc38f0c0000000000001ce000001ffb7fd000000000003fffffff8700000000001e1e0001f801c00007ffe0019
  | 0, 6 => 0xc0c0c30039c00701b336cca8800787879e01ce00380d99b66544003fffc003fffffe000fffffffe0000000000073800e0300000000fffffffffffc00ff800000000007fffffffff81ce0f000c01b0050400000000038f8381f8700000000001e1e0001f801ff0007ffe0019
  | 0, 7 => 0xffff00000001e0003336000a80000000007fffffc00e01f8078400000000000003fffff0000003e001e1e0001ffffc0fc3fffe0019000f0f0f3c039c00701800000007fc000000001ce0f3ffc00000003ffffc03f00000001ff8ff03fc3dfffffffffe07383ce33666d9955
  | 0, 8 => 0xffffffffff00001e0003336000af1c660064001ce0f38cd98066053ffc0000003f003fe0000000000038fffffffff8c7c31ccfffffffffffffff0000000007fe3fc0000f7fffffffff81ff803ffffffffffffffffffffc0e7079ffeffdbfebe001fe000000000000007f81fe1e
  | 0, 9 => 0xf0f0f3c038000701b030c088ffc7fe67f901ce0f3ffdffb7fd7f8e333332c80e7079c66cc0330280018181860073800e03666d99511c7333334dfc63e18e64cc9335500078780007e007fc001e1c00064003fffc000000078000ccd8002a001fffe0000000000007f81fe1e
  | 0, 10 => 0xfff0f0f0c3fc63ff8fe4cc9335771c666665901ce0f38cc00000003fffffffffc0e7079ffe00000001f819801900000000ffc66019814e38333334d039c1e7198cc933557fffffffff81ce0f38cc00000003ffc0003ffc0ffc01fff0003ffc1ffe1e1e186383e3f03c078e1e66
  | 0, 11 => 0xfffffff00001e0003fffffff8007ffffffffff8000000000007f8e333332cbf18f863993324cd54001e1e0001c7c1c0fc3f8700019000ffff000fc00ff8003fc0000f7fffffffff80000f3ff1ffb7f87ff03fc03f00000001ff8000000000000000000073800e03666d9940
  | 0, 12 => 0xffcc00000001e0003ff6000f800000000001c0003f0c000000000030303cf00ffc01f87ccdbffe20000000000073800e0300000000000f0f0f3c00000000033360008ffffffffff80000fc0f1fffffffc0033330000000078000ccd8002a001e1e1e78070000e03666d8111
  | 0, 13 => 0xf0f0f3c00000000000000000000787879e01ce00380d818604478e333332c8000001c60cc033028001ffffffff8c7c3000ffffffff000ffffffffc63e18e67ffffffffe07ffffff8000003ff1fffffffc003fc00003f003fe000ff00003c001fffe00007fe00fff8001ffe0
  | 0, 14 => 0xfffff3c000000000000000007ff80000007fff80000000000000000000000000000000000000000001e1e1e78073800fc37fedff59fc0ff000000000007fe3fc0000f7e07fe07e00000003ff1ffb7f87ffffffffffff18f8600100240141fffffffffe073800e03666d9951
  | 0, 15 => 0xfffcccccb20000007fe3300cc0a7ff80007fffe00003ffffff80000003c3c3cf3fffc01c06ffffffe20000000000073800000666d9940fff0000fffffffe1fffc009fff07fffffffff81ce0f3ffdfe07f87bffc0000000000000000fffffffe001ffffe79f801ff0007ffe001f
  | 1, 0 => 0xfffffffffffffffffffc00000000038019806fe31f0c00200480283fff33332c80e7079ffeccdb32aa38e666669a0739c31cce66d994afc0ff00fc00000007fe3300cc0a7ff80000007e007ffff000000003fe3fc03f000e7079ffeff03fc3c0000000000070000e0300000000
  | 1, 1 => 0xfffffccff2ffffffffffff6ffaf8007fffffffe007fc001fffffffffffffffffff003fe000fffc003e001fffe00000000000000000000000fffff3cffffe07e1fffffffcfff80000000e0f8fc0f000000000003c3c3cf38f8381f8700000001fffe1e1e79ffffffffff871e199
  | 1, 2 => 0xe38cccc000039c1e719b336000affc786079801ce0f3ffde1878467f1ffccff37f18f87ff9ff27fd7dffe1e1e18600383c030060c1844fffffffffffc63e18e64cc933557ff878786180000fc0f0000000180000000003f18f863993324cd54001fffffffc7c1c0fc3ffffffff
  | 1, 3 => 0xe38ffffcb2039c1e719bfffccaffff80000000e0f8fc0f01e387983fffffffffc0e7079c66ccdb3281c7199ff97e07383ce33667f99f5fff0000000ffffffffffffffff00007ffff9e7fffffff0fffffffffffffffc003ffffffffffffc003ffffff99fe407383cfff7fedff5f
  | 1, 4 => 0xe38fffffff039c1e719bfffffff800787879e7ffff03f0fe1c786678e000000000e7079c6600000001c70000000007383ce33666d9940000c0c0c30e3e0e07e1f030c088fff800000001ff8f3ffe0000000071c0000003f18f8639900000000001e1e1e79c7c1c0fc3f871e199
  | 1, 5 => 0xf0f0f3c0000e07e1c000000cfe000000000000003ff1fe07f803fffffffffffffc00000ffffffc0000000000007383ce33666d9955fffcccc00000001e0003336000a8e019999a07e0070c73066499828003c3c3cf38f8381f87fffffff2001e1e1e79c7c1c0fc3ffffffff
  | 1, 6 => 0x3fc0ff007fffffffff80000000000000007c00333330c00e0079c06ccdb022bff19999964000000ffc00000000000cccc00000001e0003336000a8007e7e7df71f0703f0ff9f7e777fffffffffffe73ffc66ffff32bfff1ff99fe407383cfff00000000
  | 1, 7 => 0xfffffffffffc63e1ffe7fc9ff5f0007fff8007e007fc001fff8007f8e303030c00e7079c66c0c3022207e01fe07fffffff00380000000fc0ff00fc00000007fe3fc0ff0f71c666665901ce0f38cd99b66557f03fffff00000079c60ccdb302bfffffffffffffe00ffc7ffffffe
  | 1, 8 => 0xffe0e07e1ffff00007ffe6667ff81ce0f38cd99b665578e3f3f3efbfffff9fe7fffffffbff1ff99fe400000000000000000fc000000000000007fe000000007ffe6666597fffffffff99b66554003c003c038f8381f87f003c031ff0000000007383cfff7fedff40
  | 1, 9 => 0xffffffffff03801e701b336c08afe07fe67e001ce0f3ff1ffb7fd7c003c3c3cf3800380000f0e000320000000001f8c7c31ccffffffff007ffffffffc63e18007fffffff800787879e01c000380c00000000003c3c3cf3ff8381f87ffffc333f81fe01f8007383cfff7fedff5f
  | 1, 10 => 0xfc00000000fc00ffffe000000007e07fe67e000000f3ff1ffb7f87f8e3ffff2cbfe73ffc66ffff32be001ffffe79c7c1c0fc3f871e1990003333000fc00e18000cc900057ffe6667ff81ff8f3fff99b7ffd78033333200000079c60ccdb302bffe0000001ffffff00000000000
  | 1, 11 => 0xffff000ffffff8003fff000f803807f81ffe31f0c00201f807840000000003f00000000fffc0000001ff98001f801ff0007fec001f00000000000000007fe3fc0ff0f000666600001ce0f000199b66554000c0c0c33f18f803813324cd51ff1ffffffe07383cfff7fffffff
  | 1, 12 => 0xfc0f000f000000007fe3c00f00c7ff80000007ffff0fffe000000038e333332c80e7079c66ffdbfeabf81ffe1ff8000000ffc7f81fe1e000f3f3f7de3e0e07e1fcf9f3dd8007fe600000000f0001ffb0007c003c3c3cf0000000000c0c00023c71999996400003c000666c0015
  | 1, 13 => 0xcccc000fc00ff8003336000a800000000000000f000199b00057fff33332c80e7079c66ccdb32aa38e6600681f8c7c31cc9980660affffffffff00001e7183336cc0a81f80000007fffffc00e00000003ffffc03ffc000001ff8ff03fc3dffe000000007fe00fff80000000
  | 1, 14 => 0x380000000039c1e00180000000000000000001ce00000199b6650071cccccd3400038639900000014001e181e60073800fc37fedff59ff8ffffff2039c1e7ffbff6ffaffff9999ffffffff0fffe664fffa8003c3c3cf3ffff81f87fffffff2000000000007fe00fff8001ffe0
  | 1, 15 => 0xfff0f0f0c3001f1f81e00000f330007ffffff8000000001ffffffffffffc03f000e7079ffeff03fc3c38e666669bf801c30001992000afffcccccb203ff1e7fff336ccaa8e399998007e31f0c732664800280000000003f00000000fffffc000018180000000000000666c0011
  | 2, 0 => 0xffffffffc00ff8003fff000f800606000071f0703f0f818000440fc0000003fffffe00700fc03c1fffffffffffffe0000000000000e38cccccb2ffff1e719bffffffaffff87879e0000003ff1e007806071cccccd37f18f863993324cd54001fffe001f8c7ff0007ffe66bf
  | 2, 1 => 0xf0f0fffe3e0e07e1fc38fffcf1c6666659000000000000000000003ffffffffffc00000fffffffe00000000000000000007fffffe0e38cccccb203ff1e7fff336fffa8007ffff9e7ff07fff0fffff867c00003fc0fffffffe00700fc03c20018181861ffffc0fc3e66d9951
  | 2, 2 => 0xfc0ffff0000000007fe000000007fffffffff80000fc0f00000007fffc0000003fffc00000ffffffc1f81fffff80000000ffc7f81fe1effff0f0f3c00000000000000000000787879e7000700000000000000fc00cc0ffffff86007002403c0000666669bf8c7c31cc999266aa
  | 2, 3 => 0xffffffffff039c1e0003336ccaa80000000007fff800001fe07f8038e33f3f3cc0e7079c66cfdf3eee001999800000003c000666c0015fc0cc000000000007fe3300000a000000000071fe703f0f99b66503ffc0000003fffffffff00000001c70000000007383ce3300000000
  | 2, 4 => 0xf0f0f3ce3fce07e1ff3efcecfffe7e7e7981ce0ff8fd99b6655c01c00cc037fffffe00700fc03c20000000001ffffff003fffffffffff0000000039c1e719b336cca001f800001fffffffc00e01f80787fe3ff33fc8000078000ffd8003e0000000001f8c7c3000801200a0
  | 2, 5 => 0xe38cccccb2039c00701b336cca8fe07f807e07fff803ff1fffffffb8e303030c00e7079c66ccdb32a3ff1ff99fe4000000ffc7f81fe1efc0fffffc000001e7fe3ff6ff0ff1c7fffe5901ce0f38cd99b66554003c3c3cf3ffff81f8700000001c71f9f9f7c07383ce33666d9955
  | 2, 6 => 0x3fffffffffffffffff81ce0f38cdfffffffc0000000003f003fe00000000000001e1e1e79c7ffc0ffff871fff9000f0f0f3cffe3e1fe7fcf9f3ddfe07f87fe18000003ff1fe3ff9f800000000038ff381f8700000001f81ff81fe0073800fff7fedff5f
  | 2, 7 => 0xfff0f0f0c300001f81e03c70f330e380000007e31f0c73266499a83f1c0000003f18f87ff900000001f81ffffffe000000ffc7f81fe1effffffffff039c1e7ffb336ccaafffe6667ff81ce0f3fff99b6655400003fc003fffffe00000fc03c3fffffffffff8c7c31cc80000000
  | 2, 8 => 0xfffffffffffe07e1ffffffff80000000007ff0703f0e00000003f03fc03f03f18f87ff9ff27fd7c001e1e1e79c7c1c0fc3fff1ff9900000000000000000003fc0ff007fffffffff81ce0f38cd81860447ffc3c3c30c70007e0000f1c000df81fe01ffe000000ffc7f81fffe
  | 2, 9 => 0xfffff00fc0fffffffffffc0ff0f7ffff807ff8000003ffffe07f87b8e333332c80ffc79c66ccdbffea07e01e0079ffffff00380700181000ffff34dfc00ff8003fff335ffff800079e01ff803ffe00078603fffffffffffffffffffccdb32abffffffffffffffc0fc3fffffff9
  | 2, 10 => 0xffff0f0f3c039c1e719b030c0888007fff8007e007fc001fffff87c0fc03fc003fffffe00700fc0003f81fe01f80000000ffc7ffffffee38ffffcb2039c1e719bff6ccaffff800065901ff803ffe00066500003ff33cc00e0079f86ffdbc23fc7f999997e07fe3ce33e66d99f5
  | 2, 11 => 0xfffff00fc0039c1e719b300cc0a7e07ffffff8000003ff1fe07f87c0000000003fffc00000ffffffffffe0000001fffe3f03c7fffffe00070000000fc63e1800400000007fc7fe07f801ce0f3ffdff87fc7c003fffc003f003fe000ccd8002bffffffe00007383ce33666c0015
  | 2, 12 => 0xffff0f0f3cffffffffffffffffcffffffffff81ce0f38cd99b66557f03ffc3ff38f8381fffffe3ff3e0000000001ffffff00380000000000cccccb20000000003336ccaafff87878000e0f8fc0f01e3800180000000003f18f8639900000000001ffffffff801ff0007ffe001f
  | 2, 13 => 0xffffe1fffccc9fff501f80660197fffffc00e01b0050400000000000e707800600d80283ffe0001f8007fe00fff8001fe00e38ffffcb2fffffff19bfffffff800787879e7e00700001fff800678e000000000e7079c6600000001c71999996407383ce337ffffff5
  | 2, 14 => 0xfc0ffccff003801e7ffbff6ff8fffffffffff81ce0f38cd980660538e333332c8000079c60ccdb302bf800000001ffc1fffff80000000000f0fff3fe3e0e07e1fc3ff0fcfe07ffffe00000003ff1fffff87c0000000003f003fe00000000000001999986007383ce03666d9955
  | 2, 15 => 0xfff3f3f3cffc63ff8fe4cc9335700019999a6800000000066499aa8000ccccc33f183863813324c115f80000000000003cffc00000000ff800000000000007fe000000007ff80007ff8000003ffe00000003fffffffffc000000000fffffffe001ffffffe00000000000000000
  | 3, 0 => 0xffff00000001e0003fff000fffffffffff8000003ff1fe07f87bfe3ff300000e7079ffeffd8003ff81ff99fe4000000ffc7fedff5f000fffffffe3e0e07e1fc38f0ccffc7fe67f901ce0f3ffdfe07f87800303030c00e7001c06c0c30222001999996400003c000666d9955
  | 3, 1 => 0xfff0000000fc63e18e6400000007fffffffff8000003ff1ffffffff8e3ffffffc0e7079c66ccdb32bfc71ffffffe07383ce33666d9955ff8ffccff200001e7fe3ff6ff0ffe07f99fe07e0070fff1fe4ff87bf03fc03f00000079ff8ff03fc3c001fffe001f801ff0007fffffff
  | 3, 2 => 0xfffffffffffc00e18000cc900050007fff80001ce0f000199b66557fffffffffc000078000ffd8003e001ffffe79c7c1c0fc3fff1e19ffc0ff00fc00000007fe3ffffffffe3ff99fe68000003ff1fe07f87871cccccd37f18f8639900000000001ff9800007383c0007fedff5f
  | 3, 3 => 0xffffffffff039c1e719b336000a80078007807ffff03f0ffe07f86071cc0c0c33f18f863993020c110001fffffffc7c1c0fc3f871e19f000f0f0f3ce3fce07e1ff3efcec800787879e7ff1f03f0fe7cf9ee7fff33333cc0e7c79c7eccdb3eebffe0001ffe07fe00fff8001ffe0
  | 3, 4 => 0xe38cccccb2039c1e719bfffffff800000000001ce00380d99b66503ffc3c3c30c707c7e07800000001ffe1e1e18638063f03c01820626ff8ffccfc0039c1e7ffbff6ff0ffff800000001ff803ffe0007ff83ffc3030208707c7e0780c183088001ffffe7807003ce03666d8115
  | 3, 5 => 0xfc00ff800000000007ffffffffffffffffffffe07f87800000000000003fffff0000003e0000001ffe0000000000001ffe0ffffffffffffff1e719bffffffafff80000000000003ff1fe07f800003c3c3cf38fff81f87f0e3fff2001fffe0000001ff0000000001f
  | 3, 6 => 0xffffffffffffffff801c00000007fc7f807e001ce0f3ffdffb7fd7bfffffffffc0003fffff00000000001ffff965f801ff0007fff995f000ffff000fc00ff8003ffffffffff80007ff81ff803ffe00000003ffc000000000007e07800000001ff1fffffe5ff39fffff7fffff5f
  | 3, 7 => 0xfffffff0000000003fffffff8007fff8000000000001fff8007f80333032c00e7001c66ccdb32aa0000000001ffc1fffc380000000000ffff03ffc00ff8003fff00ff80000000007fffffffffffffff83f03fccff34000001ff8ff27fd7c001fffe187f801ff0007ffe1e7f
  | 3, 8 => 0xfc7ff00fc0fc63e1ffe7fc0ff0f0007ffff9e71f0703f0fffff867c003ffffffc0000000000000003ffffffffffff801ffffc7ffffe1f0003333000fc63e18000cc93355000000000001ce0f38cc000000038e33333ffc0e7079c66ccdbffebffe1e00180383e3f03c07801e06
  | 3, 9 => 0xfc0fffffc0fc00ffffe3fffff0ffe07fffffe7ff07ffffffffffe7fffc00000000003fffff00000001c700000001c7f9fcff380000000000fcfcf3ce3e0fe7e1ff3ef0cef1c7e7e7df71fe7f3fcff9f7e7740033330003fffc78000ffffffea0000000001fffe00000666d9940
  | 3, 10 => 0xfffffffffc00000007ff80000007ffffffffffff800000fc00000fc0ffc00007000003c038e666669a0000000000000000000000ff03f000000000003f00f0ffffe7e7df7ffffffffff9f7e7778e3c3c3cf38ff3f9fe7f0e3c333c71999996400003ce3300000015
  | 3, 11 => 0xfffcccc000ffffffffff336000affffffffe07ffffffffffffff87f8e3ffffefbfff3fffe7fffff3bff81fe01f81f801ffffc7f81fe1e0000000000ffff000003ffffff0000078786180000000001e38799bffffffffff8ff3f9fe7fcfbf3bbffffffffffc7c1c0fc3f871e199
  | 3, 12 => 0xfc0fff0ffcffffe07fffffffffff1c00000007fff8f38cc00000003fff33332cbfffffffffffffffebc719999965fffe3ce33666d9955fffffffffffc00000003fff00007ffffffffffffffffffffff8007ffe3fff3ffb8ff3f9ffffffbffbffffffffe79fffffffffffffe19f
  | 3, 13 => 0xff8ffccff2ffff1e7ffbfffffff80000000007e007fc001fff8007fffffffc003f003fe000fffc003fffffffffffc7c1c0ffffff1ff9ffffffffcb2fffffffffffffccaffffe6666597ffffffffe00000003ffffffc003fffffffff00000001ffe0000186003e0003c00001e60
  | 3, 14 => 0xfc0fffffc0ffffffffe3ffffffff1c66666597fff800001ffffff83fffffffffc00000000000000001ffffffffffffc1fffc3ffffe19ffffffff000ffffffffffffffffffff80007ff800000000000000000003fffc003fffc00000ffffffc1c700000001fffe3ce337fffffe0
  | 3, 15 => 0xffffffffffffffff8003ffffffffffff807e07ffffffffffffffff80000000003f18c000003324cd40001e1e1e79ffc1fffc3f871e199ffffff0ffcffffffffffff8ffcfffffffffffffffffffffffffff8000000000000ffc000000003ffc038e060608238060300c01820622
  | 4, 0 => 0x7fffffffffffffffffffe1c78667ffc0000003fffffffffccdb3281fffffffffe073800000666d9940
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x492ffff000d800d592a3fed000f124f87879e71f0713f0fe1c7866504222200009420f84224448002bb6dfffebafffffff6fd7fffffffb6da0a0a28ffffea7f5d552550cfe07f807e02452a27ff1fe07f87904333300009420f8422ccd8002bffffffffff24a522902d55b55e0
  | 0, 1 => 0xffffffffffb75abf589fbbfaafaa4955550007e847fc954aa90007fffeaaaa8a36bdf57ffd5501543c925fffe001fa11ff2557ffe001fffffffffffdaf7d5fff7fedffff7ffd5555145bad5fac4e88900056491555575ffffc20950ffffffc1fff5555451fffffffffaaa4aa1f
  | 0, 2 => 0x492ffff000fd08ff92abfff000fffffffffffc92948a40b556d57838e333332c89e70f9c66ccdb32aa000aaaabae4a1054001557f55e1492ffff000fd08ff92abfff000fa4955550007e847fc954aa90007f6daaaa8003fffffedfa5549543f6dbebebfffffffd4febfffffff9
  | 0, 3 => 0x55555d70000000002aadaaf05b6fafaffffffff53fafffffffe7f02a802801229513ff85501543dfff55554516fbd7ef33a224881592455555d7ffff082543ffffff02497fff8007e847fc955fff8007fffeaaaa8a2494a45205000000012480000001fffe104a82aa4aa00
  | 0, 4 => 0x6dad6eb7e9552550ff1c444441013ce1f38cc88922055b6eaaaa8a00003df6af0000003ffff5555451fffffffffaaa4aa1ffffaaaaa28fffffffffd552550f924f87879e71f0713f0fe1c7866524bfffc003f423fe4aafffc003fffffffffffb5efabffeffdbfffe
  | 0, 5 => 0x6dad6eb7e9552550fdb6fafafffdbef553c8fddff77c40fc03fc0fedd6aec00700fc03c29255554baffa11ff2552aa555ff249f0f0f3ce3e0e27e1fc38f0ccc922aaaaebffff8412a1ffffff83ffeaaaa8a3fffffffff5549543e001ebea001fa11d42417ffe0019
  | 0, 6 => 0xa28c4c4cb2279c2a711b336cca8d34fa7a7df53ee553c8fd9f767476dbfffd75ffffffedfaffffffff45101010404f3854e2322248811ffffffffffff5affdabffffaaffffffffffffdbad5da40f55fd578492682828a38f8389f8750414032925fffe001fa11ff2557ffe001f
  | 0, 7 => 0x492ffff000b508bf108bbbf000a8000000000128415000400900006491555575e49499a4aaaab6abff6dbebeb451ffffd4febfffeaa19b6df5f5fffb7deaa791fbbfeef8ffc554451037debf7ffcaa92a87fffffeabfa36bdf57ffdff03fc3dffffffffff6fbd7ef33f77fddf5
  | 0, 8 => 0xffffffffffb75abf589fbbfaafaf1c664465013ce1f38cd98966057ffeaaaa8a3fd6bff6af5548003e38eeeeefbfb0c7831ccdddb77eafffffffa28daf7d5fff7fed550f5b6aaaafff817b8036ab556fff83fffffffffffffffffffffffffffb01fe00b80914a896fc7f81fe1e
  | 0, 9 => 0x249f0f0f3ca3c0a2781f838e0c8ffc7fe67f937debf7ffdffb7fd7f8e333332c89e70f9c66ccdb32ab6dbc9c9d756fbd54f23e66d99511c7333334dd863c18e64cc933552497d7d0007e847fc955ebd0007d24bfffc003f423fe4aafffc003fb6dfffebafb5efab6fc7fdbfffe
  | 0, 10 => 0x4920a0a00048215586e0440110771c666665913ce1f38cd99b66557ffffffffffffffffffffffffffff81dc01d00914a89ffc6e81ba1ee389999965279c3e719999b665affffffffffdbef5fbccfddff77d6db40003ffc0bdc01b550003ffc1b6c1e1e186383e3b03c078e1e66
  | 0, 11 => 0x410dddd5d725083e108bbbfaafac9200000007fff8412a0aa92a8038e333332c928c54319c99926694493e1e1451c7c1c4fc3f870a019492ffff000fd08ff92abfff000ffffffffffffffffffffffffffffff03fc03f01229513ff8ff03fc3d6dbebebfff6fbd54f23f77fddf1
  | 0, 12 => 0x492ffee000fd08ff92abff6000f924d05051471f0713f0ea0828066db71313ffc9ffca9f57ccdbffe36db41414516fbd54f23a2248811b6df5f5fffb75aaa581fbbfaaf8a492fafaeb80000ac051556d579924bbbb8003f423fe4aaddd8003e493ebebe796f9154f03f77fc191
  | 0, 13 => 0xb6df5f5fff9252804816aadaaf05b6f87879e5bef553c8fc9d726478e333332c80a5051c64cc9332a8000aaaabae000000000555b55e000055555d74821408662eedbbf57e07faafeba452a27ff1ff6ffff924bfea8003f423fe4aaff48003e925fffe001214b224a8555aaa00
  | 0, 14 => 0xffffffffff9252914816aadaaf07ffd5555147fffccb6aaaa92a802491555575e494800000aab6abc16dbebebfffffffd4febfffffff9fc0ff00a0048a544ffe3fc0550f7e07fe27e036d6b77ff5ffb7f87ffffffffffe494a45205aab6abc1ffffffffff6fbd76f23f77fddf1
  | 0, 15 => 0xfffeeeeebadaf7d5fff7764ddaf124aaaad147e8404240bfff80002db7d7d7ffffffea9f57ffffffe3248aaaabaf6fbc10420777fdde0b6d0000fff02f7006d54000fff07fffffffffffffffffffffffffffffeaaaa8a2494a4520500000001fffffffffffeb5ffb57ffff55ff
  | 1, 0 => 0xfffffffffffffffffffffffffff8038019806c82140800200480283fffbbbbaebfffffffffdddb76bf1c6ccccd344f3993564e66d994afc0ff00fc048a544ffe3fc0ff0f7ffd5555147ffffffffeaa92a87ffe3fe23f81bef5fbffeff4bfc3e4934141451478144f03a0208011
  | 1, 1 => 0xfffffeeffaffffffffffff6ffafa497fffaebfe847fc955fffd57fffffffffffffd6bff6affffeabfe925fffe001200122000555a0000fffffffffffffffb7f5fffffffcedb05050000e0f8ec0f00a102818927c3c3cf38f8389f87f0e3c333ffff5f5e79ffffffffffaf5eb9f
  | 1, 2 => 0xe38cccc820279c3e719b336440affc7d6479837debf7ffdeb97ac7ff1ffccff37639f17ff9ff27fd7db6c1e1e186283c3a030070e1c64ffffffffffda73d1ce76eedbbf5249050500000000ac05000000018000000000120850219811004414493ebebfffc7c1c4fc3fd7bf5f9
  | 1, 3 => 0xe38ddddcb2279c3e719bbbfccaaedb07878618e0f8ec0f01e38799bfffffffffedf7afde67eeffbbebc7199bb96e4f387ce33667f99f5fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8a3ffffffffffffd543ffffffddff5fffffffffffedff5f
  | 1, 4 => 0xe38dddddf7279c3e719bbbfeefadb6f87879e7ffff53fafebd7ae67cf22222082df78f9c664449102bc7199999644f387ce33666d9955249e0e0e38e3e0e27e1f430d08cfbec44451413ff9f3eee8892a85471c8888823618f06399110044156dbebebfffe7e5c4fc3fd7bf5f9
  | 1, 5 => 0x249a0a0a280000e25a1c000000cfe07f807e02452a27ff1fe07f87bfffffffffffffe65b55ffffffc000000000004b185c63122248815fffeeeea28b75abf589f336000a8e119999a06c10e0c73066499828927d7d7fff8f8389f87faf7ebf2493e1e1e79c7c1c4fc3f871e199
  | 1, 6 => 0x92455555d7daf7002543fedfff07fffffffffc92948a40b556d578186333330c09e20f9c26ccdb022bff1dd99d64956aa9ffe6ec9bb5ed34dddd5d7b75a3e108bbbfaafa924fa7a7df71f0713f0ff1e7c767ffffffffffff7bffeefffffbbffff1ff99fe4df7afdfff7fedff5f
  | 1, 7 => 0xffffffffffdaf7d5fff7fedffff6db7fffaebffad7fc955fffd57ff8e323230c09e70f9c66c4cb122a07e01fe07f6eb576003807e01e1fe4ff55fd7daf744ffe3fedffff79e6eeeefbdbef1f38cdddff77d7f4bfffff02d632fde62eeffb82bffffffffffffffbbffefffffffe
  | 1, 8 => 0x249f5f5a28ffe8ea7e1ffff500cfbee6667ff93ef1f3ccf99b777d7df7f7f7ffffffff9ff7fffffffbff1ff99fe404202090255495540fd2aaaaa00d8a5d5ffe1540550f7fff77775d7fffffffffbbb6ed7c927c283ca38f8389f87f043c033ff1ff99fe4df7afdfff7fedff5f
  | 1, 9 => 0xffffffffffb7dabf789fbbfeafaff87fe67e937debf7ff5ffb7fd7c927c3c3cf38d0389687f0e2833200000000009042810cc0880220a00755775df9042810006aadaaf0124f87879e51e0513c0fc1c70644927d7d7cf3ffa3a9f87ffffc333f81fe01f80db5addffd7fa5fe1f
  | 1, 10 => 0xfd2aaaaa00fdadffffe9552550ffe87fe67e036d6bf7ff5ffb7f87faebffff2cbfe73ffceeffff32bedb7ffffe79e7c1e6fc3fd7be1990823333000d800c18220cc900057bee6667ff93ff9f3eef99b7ffd784333332009630f9c62ccdb302bfff5555451fffffffffaaa4aa1f
  | 1, 11 => 0xdb6ffff000ffffffb7ebfff550f803803b80fc821408002016807800015554003f42020000fffc0000925ffdc001fa11ff2557fec001f000000000048a544b7e1540550f618666624913ce1f18c599b66554514c4c4d37618f003913324cd51ff1ffbbfeedf7afdfff7fffffff
  | 1, 12 => 0xfc0fa00f0048a544ffe3d40f50f5f791115146d7be0f7ba2202a82bcf377777dffffcf9d76ffffffebfdbffebfffb5ef89ffeffdbfffe249f1f1f7de3e0e27e1fcb9f2dca487fe600036843f4955ffb0007c927c3c3cf28d0289607e0e28323c7199999644e307ca13666d1155
  | 1, 13 => 0x492eeee000fd08ff92ab776000f8000000000128417084488900057fffbbbbaeadf7afde67ccdb32aa38e6644691b0c7831cc9980660affffffffffb7debf799fbbfeefa81f80550145bad5d800e00900007fb7fc03ffd2bdd13ffdff03fffd6da000145005ee00daa8000aa00
  | 1, 14 => 0x38008802027183a00180120000c10222224913ce04108199b6650030c8888820000306289000000156d1eb89fe4df7ad4feb7fedff59ffaffffff2ffbdfffffbfffffafdf79999fffed7be0f7ba664fffa8927c3c3cf3bfb7a9fd7f5ebd7320000000000014a004a80000aa00
  | 1, 15 => 0xdb60a0a0c300171581e00000f330000000000000000000000000003ffffeabfa3fffffffffff4bfc3e38e666669bb08583144999244aaf7dcccceba27ff3e7ddf336ddaa8e399999046c31e0c7326648882a491555575ffffc20950ffffffc000189880004a1054201666c0011
  | 2, 0 => 0x492ffff000fd08ff92abfff000f924f07051471f0713f0fa18280640fc03fc0fedd6aec00700fc03c3ffffffffffffff32daaffffffe0f3cdddddf7ffff3e75dbffffffaffffd7d79e6d7beafffbeb47ae7830c888882120870639911004414b2dfffe28bfad7ff2dd7ffe66bf
  | 2, 1 => 0x249f0f0fffe3e0e27e1fc38fafcf1c6666659010808200911244502491555575ffffc20950ffffffc0000aaaabae000000000555b55e0e38cccccb227bd3e75db336ddaab6dfffff9e7ff47fff5fffff867c000015405c9420a800200fc03c36dbc9c9d75ffffd4febeeedbb59
  | 2, 2 => 0xfd2ffffa00d8a5d5ffe3fed550f249050500000000ac0500000001bfffffffffffffe65b55ffffffc1fa5fffff81b14babffc7fdbfe1effffffffff9252914816aadaaf0124f87879e71a0712d0fe1c506640bc00cc0fe494a04005002403c0000222228a9042810cc199266aa
  | 2, 3 => 0xffffffffffb7debf799fbbfeefac922aaaaebffff8412a1ffffff838e337373cc9e70f9c66cedf3aeb86199989244e307c211666d1155fc0ee00a0048a544ffe3740550f534f27275d73fe753f8fb9b6e567fffffffffffffffffffffffffffc7199999644f387ce33666d9955
  | 2, 4 => 0xa69f4f4fbee7fcea7f1ff3efcecf5d676765913ce1ff8dd99b6655c01c00cc036d52aac003006c014200000000004a105400100240001ffffffffffb7debf799fbbfeefa816800001f93ad15000e00900787fe3ff33fc9bc61fb6aeffdaaabe000000000000000000000000000
  | 2, 5 => 0xe38cccccb2279c3a711b336cca8ff27faafebffffa67ff1fffffffb8e333332c89e70f9c66ccdb32abff1ff99fe4956aa9ffe7fc9ff5efd2fffffc0fdadffffebfffff0ff5d7fffe595bce5fb8cdddfe6556db7d7d7fffffffa9fd7fffffff3efbfbfbfff6fbd7cf33f77fddf5
  | 2, 6 => 0x7fffffffffdbef5fbccfddff77d76daaaa8003fd6bfe4aa5548003e493e1e1e79c7cbc4febf871eb99249f0f0f3cebe1e2fe7fc78f1cdfe07f82fe1a452a27ff1fe2ff9fa9a682828a39ff3a9fc754495033fd1ff89fe4df7addfff7fedff5f
  | 2, 7 => 0x4920f0f0c300001580a02850a330e399999a6ec31e0c73266499aabf1ea88a823639f17ff95501543df81feabfae914a89ffc7fdbfffeffffffffffffffffffffffffffff3ce66675d13ce1f3ccf99b665540d803fc05edd6aec00200fc03c3ffffffffffb4e7a39cedddb77ea
  | 2, 8 => 0xb6df5f5fffffffea7f5fffffffc924d0505147ff4753f0eaa928067f03fc03f01229513ff8ff03fc3d6dbebebffff7efc4febfffbfff9d80ff005c048a544b7e3fc0ff0f7fffffffffdbef5fbccfddff77d76d83c3c30c7068760280f1c28cdf81fe01fae914a89ffc7f81fffe
  | 2, 9 => 0xfffffaafe8fffffffffffd2ff0ffe4ff807f42452a27ffbfe07f87bcf333337dc9ffcf9d76ccdbffea07e01f40796eb57600380740181492ffff145fd08ff92abfff225fdb6800079e017b8036aa0007ae03ffffffffffffffffffffffffffffffffffffffffff6febfffffff9
  | 2, 10 => 0xffffafaf3cb7debf799f93ae4caedb7fffaebffffffdbf5fffffffc0fc03fc0a2dd6aec00700fc0003f81feabfae914a89ffc7fdbfffeebaffffcb2ff9cfff3bbfffccafdb6800075d017b8036aa0006ed01b63ff33cc1bea1fbfaeffdbc23fc7b999997e4fbc7ce33e66d99f5
  | 2, 11 => 0xfffffaafe8b7debf799fb92ee0afe07f807e02452a27ff1fe07f87a491555575ffffc20950ffffffc1b6cbebebaffffe3b4bc7fffffe60070022008904281000400000007fc7fe47f837debf7ffdff97fc7d24bfffc003f423fe4aafffc003ffffffff4516fbd7ef33f77e8815
  | 2, 12 => 0xffffffffffffffffffffffffffff7df77775d13ce5fbccf99b66557f27ffc3ff3af979bfffffe3ff3e00000000004a1054001002400010004444492000000000222488a06db07878000e0f8ec0f01e382818000000000120850219811004414925fffebaffa11ff2557fff55ff
  | 2, 13 => 0x48a540a760440550501f807701d5bad5d800e01b0050400000000009420a8002004800036da0001fd005ee00daa8001fe00fbeffffdf7fffffff7fbfffffffdb6fafafffffad752d0ffffd57e7cf377777dedf78f9c66eeffbbebc71bbbbbee4f387ce33777fddf5
  | 2, 14 => 0xfd8ffccff06fad7efffbff6ff8fffffffffffdbef5fbccfddff77d78e333332c89e70f9c66ccdb32abfb75555451ffdbfffffaaa4aa1f249f0f5f3fe3e0e27e1fc3df0fcfe07faafe02452a27ff1ff6ff87924bfffc003f423fe4aafffc003fc7199999644f387ce33666d9955
  | 2, 15 => 0x5d73b3b34dd863d58ee4cc9335700008888a280000000004449128030cccccc336183063893324c115fa15511400db5afdffd2aa4aa1fff8aa88a204ab554fff1540550f1248000514000000240a00000003fffffffffe494a45205aab6abc0000aaaabae000000000555b55e0
  | 3, 0 => 0x410dddd00025083e108bbbf000afedffd57f42452eafffbfe07f87bfe3ff32881bef5fbffeffd9543ff81fe89fa4914a89ffc7fc9ff5e249f5f5fffe3e0e27e1febdfafcffc7fe67f937debf7ffdffb7fd7e8a303030c09e70a9c46c4cb122282199989244a107c211666d1155
  | 3, 1 => 0xfffaaaaa28da73d1ce7444011057fffffffffed7beafffbff6ffffb8e333332c89e70f9c66ccdb32abc71bbbbbee4f387ce33777fddf5ff8ffccff26fbd7efffbff6ffaffe17f99fe06c52e2fff1fe4ff87bf43fe23f01b6b5fbffaff4bfc3e925fffe001fa11ff2557ffe001f
  | 3, 2 => 0xffffffffffda52d1ca36eedaaf56db7fffaebdbef5f98c5ddff77d7fffffffffffd6bff6affffeabfedb7ffffe79f7c1effd7fffbe19ffc0ff00fc048a544ffe3fc0ff0f7e3ff99fe6ec73e2fff3fe4ffaf871cccccd37618f063993324cd55b61ff98ba4df7afd6fd7fedff5f
  | 3, 3 => 0xffffffffffb7debf799fbbfeefadb6fad07f47ffff53faffe97f86471cc8c8c33618f063993120c514493e1e1e79c7c1c4fc3f871e199b6df5f5ffff7feea7f1ffbffefc9a6f8f8fbefdf1f13f2fe7cf9ee7cf333333cc9e7cf9c76ccdb3eea4920001450014a00daa8000aa00
  | 3, 4 => 0xe38cccccb2279c3e719b336ccaad14626265913ce15388d99b665476d83c3c30c707c760780f1c3cccb2c161608230062b01c01820626ff8ffccfe06fbd7efffbff6ff0fdb680007ff817b8036aa0007ff836d83838208707c760780d18348cdb7ffffe796f917ef13f77fc195
  | 3, 5 => 0xdb6ffff5d7ff5aff92abfffaafffffffffffffffffffffffffffffc000000000000019a4aa0000003e0000000bae000000000000155e0ffffffffffffffbf7ddfffffffaffffffffffed7beafffbff6ffffadb7c3c3fff8fdf89fd7f0e3fff292555540000001ef2550000001f
  | 3, 6 => 0xffffffffffb75abb481eabfaaf0ffc7fe67f937debf7ffdffb7fd7db6eaaaa8a00003df6af0000003e925fffe925fa11ff2557fff115f492ffff5d7fd08ff92abfffaaffdb680007ff817b8036aa0007ff8124828280000000560280000000dff5fffffe5ff7bfffff7fffff5f
  | 3, 7 => 0x92455555d79252000002aadaaf00002aaa8000000000001556800038a333132c89e70b9c66ccdb32aadb75555451ffd1fffd7aaa4a01f492ffff017fd08ff92abfff00ff800000000036d6b75bf4aa92a87ff03fc47f15229513ff8ff27fd7c925fffe187fa11ff2557ffe147f
  | 3, 8 => 0xfc7ff22fc8d8e7c5ffe7fc0ff0f124fafaf9e71f0713f0ff5ef8664000000000000000000000000001fffffffffffffffffffffffffff1863333145d863c18660cc93355000000000012c61718c4889220578e333337dc9e70f9c66ccdbbbebb6c1e14180383e3b03c07841e06
  | 3, 9 => 0xfd2fffffc0fdadffffebfffff0ffedffffffe7ff6fffffffffffe7db6eaaaa8a00003df6af0000003fcf35151451cff9fcff3aa24a81d659fcfcf3ce7e8fe7e9ff3ef0cef3cfe7e7df73fe7f3fcff9f7e7774d3777575ffffcf8d72ffffffeb248aaaabaffffe104a87fffffe0
  | 3, 10 => 0x6dad6eb7e9552550ffffffffd147ffffffffffffaa87c0b400000fc094800005000003c038e666669b208502100911244a00000055017000000000002d00f07ffff7f7df7ffffffffffbf7ef7f9e7e3e3cf39ff3f9fe7f4ebd33ac31111104000006ca1300000015
  | 3, 11 => 0xfffeeeea28ffffffffff776550ffffffffff47ffffffffffffff87fbefffffefbfff3fffeffffff3bffa5ff55f81fb5bffffd7fa5fe1f00000000006dad08254155255000000282861800000000014285183ffffffffffdffbfdfe7fefffbfbffffffffffe7e5e6fc3fd7bf5f9
  | 3, 12 => 0xfedfff5fffffffeeffffffffffff9e44444107fff9f3aecaa92a857fffffffffffffffffffffffffffe799999965fffe7cebb6eedbb55ffffffffffff5a994817fffaaf07ffffffffffffffffffffffffffffe7fff3ffbbff7fbffffffbffbffffffffe79fffffffffffffeb9f
  | 3, 13 => 0xffcffddff7ffff7efffbfffffff80000000003684374954aa90007fffffffe8a3fd6bff6affffc003ffffffffffff7efefffffffbfffffffffffebafffffffffffffddafffff77775d7fffffffffbbb6ed7fffffffe8a3ffffffffffffd543f2480000186002e0002800001e60
  | 3, 14 => 0xff6fffffd7ffffffffebffffffff9e6eeeefbffff8c32a9ffffff81b6eaaaa8a000024520500000001fffffffffffff5fffd7fffff5fffffffffffffffffffffffffffffdb680007ff812900240a000557836dbfffd75ffffe64950ffffffc1e79bbbbbeffffe7cebb7ffffff5
  | 3, 15 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc4104444517618c001103324cd40db7f5f5e79ffd1fffd7faf5e19fffffffaffcffffffffffffaffcffffffffffffffffffffffffffffe490000175c0bdc009500003ffc030c060608230060300c01820622
  | 4, 0 => 0x7ffffffffffffffffffffffffffffffbbbbaebfffffffffdddb76bfffffffffff6fbd32d22f77fdde0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 515 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 515 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 515 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 515 then wireAt i else 0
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
  | 6 => 41
  | 7 => 1150
  | 8 => 743
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf2f2e2daf0366fa7e8dbf529e34f7f11e0b8a0f8daf4056fd7a063fcd645fdc1c9cf8851b8d8fc10b32e3473b0b5161d9647a35895d399c795aa9ec0889558797fe56a3c7b1f974e79271edd768759c771135f74632ef5455ea259845db64427558eafaa537f9fa74b8bd98e4b8277d04a4dd6b8491f834c3c13f3cf2dd4e77b292dce8e1e062e16170f9a5f13f3bbb912dbdb5f0cf29b780cd500610470c84c03ee755e
  | 7, 0 => 0xcd2b54b0c51f0e90c2733d30bee46010be626c50bb538790b9cd77b0b6c7e5f0af567840af0cca80a448bfe0a27a3d70975d7d209717e680947231309380fd4091783d60909518d08d2564308c5f60d0845c539080ed28007c4f17b079c07a007783f8507778738072f7f9a06eb5efe06d0221406cb4f9006a5887306702c4b058fd2730570b7a905433d89053fd13904f27c6e04f161ca04c274a204bc7839049521790488472a046c56c7046b932804311bd203d4191c03ca307103b660130313303702f837d302dd727602af43b60285c8da02800ddb0279fc320230888001c0a2e700e3454100ddacaa00cb95c900c659e600a5aff200a4a32e002bd691
  | 7, 1 => 0x196f8b13193520121931313f19011df918fa936918c2ec08183573b71815c0da18043d5a17d0b1b8179f56e0174963751735268417115e69170de06516d9da461634d816162e6cfb15bdb96714c0bcb214a557e014a271321447746a13f1825713b0aa691399e5af12cee1cc129c1f4f1297dbf81268610c1264e6ce124f981e12468c3812373fbc12344f22120d0f3e12041d4311bc74d311a83f7a11a581a21184775f11279cb4111ba5e110d0e74110b7f35f10b3a9d9107bd7e2105fae6e105286ac105163701002ae950ff995ac0f6354fd0f5a369c0f3ec5f50eda3acc0e5087eb0e3a65150e2613790dac57240da73adf0d9fcfca0d314a0d0d03cc14
  | 7, 2 => 0x266ac8c32604191425d7a57825b8ea7e254d36b0252081eb24b2ba8124a7126b245979bf23f4142323aa150623981680236cd5f9235ca74e22ee679722bcc22e22b8d011228d49a22277646122508b89222e29c821b8a3e1214a7dcd2115402d20e5525020cdd00120b904b820ae554020917237208cfc2520525893202c095d201c7a392014f6c61f5c86281f4709081f370ef21e54eed61e509fbc1d48f2521cf51ab41cd9d5571cbc460c1cb7cc3f1c71e4881c4c32e51c2ddfdb1bf5e1041be5404a1bcad3701b69c1021b61e0a31b37b0251afada881ab5e84e1aa030a61a8ed1bd1a8af6b41a693d9c1a523d9b1a42a17d1a20e2ee1a034a5019f69888
  | 7, 3 => 0x33cd298a33b070ed33af252d338cd1a7335a973e3347b6d532efd1de32c021e8327e91ab32607e9c325712c731fa49f931d426d331b1172131554b2230f8a76830f34d8830f3381a30e893b330cc821c304300ee302180612ff1a14d2fa1bc442f96fda92f3b37e52f3605002e2f91cb2df7d7e62d62ead42d3c4e342d2626e52ce16d0d2ce0e2382cd3970b2c70379f2c6d3d172c12554e2bb7946e2bb5200b2ba205482b6264c42b41ce8e2ae907422ad9500d2a9d141729a144a829689b07295b615629440cf7291c79c229118cb728c575b728a985ec2891e9e2286a6b1e285c4dd928370b722822d25f27e9a6bc2795f4ba2795100726eb0ba526cf67d3
  | 7, 4 => 0x45744023452fd3f844b8afa1449cab7f447f0811444248e843ff596443f0fb0443c02be1438657244357b9f7434ed347432daa8d431c03ea42d14849426a403242671da6421dfd194154ff3c413e9ec74128b85840fe280f40f24ed140b0f8cf407c8821407127ea405f465d403b1c193ffaff393fbaa9753e7aae723e64f3fa3e29e5f33e06d4c33d79f0be3d0073ef3c6ac7813bf15eaf3bc964ca3bb4300c3b3bf7503a98b8af3a67699539b5888339a231d3398a6ff039732b50393e2975393070e138b4604b37ea356937dc43873762894337253f0437230fee3700f8c236fff84636e9b4de36c2c610366f70bd35dbc0e43582d56735179ab534d5a8cb
  | 7, 5 => 0x54ab2a7e5497707f548979ee5476faa3543b8d5a541b6db25414b59a53f4d42853e2c52953b1fdf553ab03fa539e266753877f18533f520a5320374052ffcd5b52a1ccf65283bea751d60f3151b27c0b518effe45172d67051477d6051413f6d51326014511fbe8b50767cff506bb8a3501cef114ff74e764fc893494f9572af4f794c924edfaee24e8f5bf94e04f6154deb8f024d23f2344d2392674cafc42b4c83a5fa4c5cfe7b4c0a60d84bdc2bbb4add0e754a77870c49dd75b749d14abc4982a83a4974c047495a959749597aea494aa0a148be4be248af2fa248a6ca16486c3123485aadf04763d51247596af546fa7c9546aed44446a7880d4646ab72
  | 7, 6 => 0x61c4ca09617e618d614341506105ed176101f15c5fe8db155fe1b2e85fd8f5d75fa4a91b5f739b2f5f58cc9f5f57bf115f3765d25ed797795ea479365e7a48b85e76281e5da550395d6411ef5d4d318a5d2738d75cae030c5c95dde25c34b5515c240b335bf9ce315be9bf4c5bb5aa935b5bdba75b4549cd5b2597be5af9d14a5a659f5159ed4b4759df749a59b50b985971058e5911a69158da27b558a93d40588dd5fc57f23d1557e3f66c57896fd0577cac4657542c31574d37c25746a60f56b5173b56b3e7e056832d61567d76b8566cd1dc55eca32755e5f96d55deb7e255d653f155662b0855601229554d3e56554b873755451b4a54ff0d6654c826b4
  | 7, 7 => 0x6e0f47026e05440d6d9caa2f6d9b5d6c6d9071996d835fa16d309e626d0f56f16cec92016ccea5ed6caaddd26bdbbe3f6bcc5de36b828e3b6b7f01cc6b2975c86af5956d6af397156aef6af06a5d6d8d6a2a848269df908669cebe9e68fccebe68f7627768d49d9f68ca457668825ff868631a7e683c854e67fe6ecb67ed2e8267e60ba4679e922067887f66678286006770f194676adaf167506bad66d4b9cc66cc1280665459e0662ec6246627726265e53f2065a0927a6599a71c655ad617650594a464e7d4c564e4a61b64dca5dc6469dafc645d12ab63e0daa3638ebfe463794d076368653463336e2662fb681962e9a1cf628166f96261d50e6200f118
  | 7, 8 => 0x7e36f1407e1af66f7e1a41d17e0913087dd0fff87d0d2faf7c6ee8da7c56eef57c35fc257c0960437b5f54757b4e07a07b2df68d7b2cdee67af082727a71e2597a6f4d4c7a11fe8b79fe75a078bfda4378b228bb788e60a07708dc6a76dcffa0769cb79f768628ac7679e2cb7618654275ae762f758f6043758df98c758401bd7516bf6674fe44c97497e3b5747f85d9746f70fc74371f6173fcdb2e73c3aba073b3646572f0c8e1729ab36a7289c4427261ed79722f1a60720bcf6a71d18b377168e67071672635710157bd70f0696570c409cc70b3204d709007b370833a4e6fe36aab6fd435046fc629b76f61bd9c6f4873c36ee49ddb6ed607c66e80cff6
  | 7, 9 => 0x89e3b78289a81592898c180c8978ff7f896c9c9e8961623c8928276c88db1f0e881bae0988100a5d87f8a54687ef607b879cb8be8739ef8786edd94586d5f1788698f625868e90528676cf71861c2e0f8611d76785ef033385d32e1385caad4c85ad787d852758b6851d46a484e0a4b384b3e410849e6af38494356b8470c9278469c0f9846045eb84408b86842ce847840328a083fff40483fc51d983a1def08395fa12835fada382f8317e82af60f182649a208251d70281fd568a8191f8fd817ed132816145a28159c9f080761e0080756722800163fe7fa2c0f47f98ff3b7f7890767f2675b77f19fcc57f16c98d7ef40c837eeb25197edf79a77ed72b9e
  | 7, 10 => 0x97acbdb1979656a29787e530976f10839751a6df973c8cc797258909971b8fdd96d51fb796cabf27965f42d8965eaf399615072495ccbce595c5ea9c95962b7395774b2a94b95f9b946cd415937bc7e493745b2a923cae1192346d7291e15be49181ceca91755c6c91607a009144f39b9135bbeb9126458f9113a2ba9110daea90faa97290dcb83e9064906e8ff34ee78ff1716e8fe80ac78f342abe8f2bb52c8f0439188eb428be8e51afca8e446f9c8e1bccad8deb1aab8de4625f8dc6d0338da333cb8d6c3d408d4c72af8cececa38cc75b0d8c5bbf9f8c3f7de58b7973b78b313f378b02c9b08b00c48f8adf24788ac96ee18ab5742a8a6c67b389e60006
  | 7, 11 => 0xa7e08a16a7732e94a7243d11a71f529ca668c145a639e012a638dc61a626a7f1a616e4bfa5d11986a5b7b460a5b70c88a5b5c75aa5131d6fa5045271a4f402a5a4dddfcfa4a026aea48c7509a44f2b4aa40e901ba355d875a3346e91a20f05d6a1eeb564a1b8c0b1a17cfcbda13bc272a11191f4a0fc03179f62832c9f6208409f1a58fd9ef1b5419ee8402f9ec525f09e83c1c69e57715f9dede79d9dbfc3e49db7aeba9d950c5d9d693aad9d1cd3b69cbc98229c5871cf9c542b6c9c53da979c33970f9c084eca9b9919d19b875ffd9b0e5f319adddd159ad328379a3a2cdd99b1f7a49966806a991a769d98d142879876011e9871d7489845fb43980233ce
  | 7, 12 => 0xb777c4cfb7709ca2b7599c14b72f2cf1b725aa10b71603e4b6c19e31b678c9cab5c83c3bb5c738d6b5a4d64fb57cd63cb56d9259b55e57c8b5100330b4a9bec8b40281c5b3ce7facb39f40f0b39cec44b398956eb33107d2b2d3af00b2b322e4b288bb04b26e81a5b21132e4b1c24a7fb1bad7c1b1a32fb5b17be717b151df95b0c05a58b0040d53af2f0684af18598aaedc33f9ae8f5244ae42d19aae320383ade1cdefadc0bf04ada54cd5ad5428b2ad17eb54acf5c393ac013418abc4f88bab8d39dcab658904aafa63baaac6f75faaab4b85aa1d5a1ca9f41e6da9430d46a91738cba8b03b3ca8a77888a89ba768a890d603a85d9abca84df81ca84c7657
  | 7, 13 => 0xc45d8fa7c45af3f8c439c78cc4009111c3fc401ec3f6020bc3a8c66bc39b3570c3781d1dc30144a4c2dee86bc2b7086fc28dedf6c24e5a2fc244f79fc205c286c1ef4465c1e0a159c19019f2c1609695c1275bc5c0c41093c08bb878c03691f8c00c683dbf74741ebf5e6533bf544c7dbf308462bebb03bdbe8be309be388ac1be31eb63bdd59133bdbbc94abd8f8998bd816734bd492427bd482c64bd3559e1bd28b057bd0f724abca947c7bc42ac35bc40f28bbbf8801ebb9e36b6bb907953bb08f23ebace1b3bbabe8c3aba7e2584ba1050b3b9c33f71b99d2edcb9889b00b95c4acbb9012b50b8e2c6edb8d0c4b4b7d46b43b7ae08a2b7a1f54db789a7bf
  | 7, 14 => 0xd4a41cafd46a395dd44bf036d43ee6d4d411b917d3a96ad8d39c51fed3984e2ad33c15ccd1f2a0b7d1b788efd1b12bfdd19027c3d140bed0d10f2d3ad10cbcb7d0e8f49cd0ced0ddd02833bacfa4cb5dcf8fac33cf8c4939cf64d7cccf304b41ce46616dce30afc8ce2a00c4ce229952ce143b7dcdd53e1bcdb430fbcd955fcccd679067cd5ae5fbcd3d5fe9cd221a8ccd12eb77ccf611f9ccc34049ccab5ddbcc57ed5fcbd7cb9acbc0b069cab00f5dc99c7949c8c84686c861f688c8341cbfc7ffeebcc7e3b267c715877cc70134b2c6fd3ed7c6ba2a7fc661a852c639282cc61e73d1c5f7f547c5c6048cc506b13dc5032ca6c4b04606c4a1cf13c463f80a
  | 7, 15 => 0xe0183b01dfd17d5fdfcc4edcdfc005fcdfb0ad65df9f142bdf7e4a35df6a9961df358e02df32c877df2f56a6df0df2f6debad3e1de98d7abde635fcdde1a2cf5ddf1c139dda7b50cdd8c6fafdd777b33dd0386cadcc77d80dc9f5b07dc2f9540dc1e7956dbfed891dbef145fdb620d20db57d808db57c61adb33a2eadb126aabdb0ef7d7daeafa2fdad63e3adab1a916da9c6c3ada880b28da576289da4d5151d9c529f5d9bfef42d969bdaed92f797bd90dbaecd8c49050d8c02ba6d7dd553cd7b2e0cad79fc674d7734fbbd7547389d72631afd70629ebd7004d53d6dfe4e7d6cee20ad69cffafd64c5e49d633f60ad5a80686d59440b6d4faffb6d4c3fe82
  | 7, 16 => 0xeece64ceee9f484bee67cfafee5c41c7ee5beedeee587d50ee0f2c2aed8c77b9ed489653ed347e47ed145c1aecb0f16cebcdba36ebbaf719eb8a2c20eb795483eb5b6847eab87239eab83054ea86bbddea27aeb4ea1e3f88ea010cc7e9d5f3dbe9c7d1f7e9615dc4e8d3dd55e8bdf12de8b9d05fe8b96856e88dc7cce88adf22e888e5d8e8327a9ee7f9ecdfe758663ce69c1567e668c321e6264571e618b202e5cf861ae592816be58477b0e53031e4e512fc49e4fa7372e4cb9d88e489a12de45009ede3d9d697e3adb03fe35afae6e2e25028e2989782e270f368e1df7134e1a18727e13c4d92e123dac1e11b01c6e0ec539ce0a6ace1e02ea024e0277a65
  | 7, 17 => 0xffd52eb8ff27f417fefc7330feda9194fed42663febaaa94fd9c6aa0fd4ec8acfd3d3e3efce2295cfc792c06fbaff0d4fb993357fb914d86fb7b65c8fb762a92fb2378b5fab63cc8faaf149bfaa06856f9ff19d6f9fb15a0f9b1e2c8f88b93dff88aecd1f78595cbf7410804f66c47fbf5c732fdf59009adf55daa45f4d3bca8f4cad83af4a87c20f4959a9af494a606f3e928d1f3c280c9f3ba0ee0f3b2c976f39be306f2d47587f29ddfbef29d48ebf2980326f264f621f256d183f1814993f0f93e04f0efa983f0c94cbff0af8180f092b589f06e3af4efc08131efb54240ef55f99cef3c85c6ef393e75ef189e53eefdf988eee682d4
  | 8, 0 => 0x13d5d67113753dcd13741cbf136fccfe134c04e312dcf80212859ef01207000811f56dd811f2fca41134d98b1133706110fb98ac1046f5440f3fa5900f1efb710ebf39420e5a47ce0e1ba54d0e0eabe20e0815b50dd52f760dcb36fc0d1f0d050d0d0f390ce9471e0c995b070c7be21b0c51f0e90c0d30c80bfe0a830a944c7d0a7c280e0a7084620a39349c09d68ccf089092cb0833f08107db97c8068a0226065071920636a78e05dedabf05c70dc80542e9eb053879fc04f0cf2c04d9263804c063540449746d04281831040b579703b7b65303976f440373a7290335e21d030b9f2e02364b0c02211b0c01dbcf08011ae94c00e490f200e34df100274461
  | 8, 1 => 0x2e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2d85324f2d616a342d194d4a2ccb26342c70379f2c6412602b6edaf12b61d085299e18fb298a64c9294880552946da2728d33cda28c93b4a28c7ba93281f543527b71d742788a41f24ebbc0224792cd823c8f7f12374e4992337f35b22e2f89f22a83ace227957f722081eaf20e98c7920d53b2f209f67772073dbac1fdcceb81f233dd11e1533201dedaf2f1d6cc1251d12c60c1c4f9d401b23c1681aea0a4d1a8a871e19d9378519cec221194af0fa191da051183573b717beeb92179e92531795e89717483212165c071915ecdf7b15d5932115c9f8f4158378621526407d151fd8b1143b447a
  | 8, 2 => 0x4127055140fbaa5140c7e707404f1c0b404bf1993ff68f7c3f465bba3f3c68383f2081f13ef803273edd560d3ebff62d3e95daab3e8e344a3e110dca3d5b38783d4653de3d421e443cecc7523cc69ad73cc3a4413c82caf53c6a999e3c5a87423bec44403ad1ad2e3ab903833a9b4ae03a5d6d8d3a4adc8f39b9f006399a377a3958a0f3394f079338e133903828b64037db8c59379bce51378e462f375cae6736b8da2f3681c0203674907336703f8936650291360b263135fd664935758c3a353ad8eb34f24128343d60ba340a2dc332fc606632f7a62632c6f13131e4c1ee31caa44b316d48f4315793512f0cf3a02efa42272ed6cecf2eaf12402e816181
  | 8, 3 => 0x56f6dacc56cab36256bc14ea55eec6f455ca6f1f55c416e95566f34b5531749d547a381d53f686ff53af9a6d53a138d55398c6f2536d36bc53064a72530624a652d9dbb35288adbf51fdb13b51e8ca485169f3c25146eedb50a5f51e50a4bc874fd5168d4fd261444fb656414f47666b4d8b8bdc4d654bd94d6518eb4d625a1e4d1f0d0a4c976bcf4b8bd0864a65ae6f4a46c81349c077444999d4f84979bcf2485d335648262bfc47e83f4847b97a1f479b573f475dbbe84732c7a14719203d46710d20462e36a1455186bb4518904744fac76444bce07c446b0d1e4464ac9d4328eb0143007ac44273a13c426ce24241f729fd41bedf3841a5e61041579f7d
  | 8, 4 => 0x6b6945db6aa615616a49ed7c6992b6f76990f250698745fb696c7d4d68fd01ac68cac957687be4eb686b79bd67fd978d670c27f96673a3f3661c891c65a9e554659bd6d4657e3cb1653f8376650d018564fe0ced642c250c640b0b2163e72fb763e0daa3638c7ff963794d07632cf89862f571bb62e4a82462c0d36d616e6cfb615fcb71611f4c9560e283725ffebdc45faa0f485f0070025ed797795dfdfb1f5df314645d9313835cf92bd15c4f4d0e5c2d31435c0969285b8e454f5b642e405b4549cd5b03cc9f5b0107145ad63cb15abc8ed05ab837c45ab1743c5a04d7e259e10fc7599a7f125985c23758d9d41758d3deb9586cdc5d5843cc1457071c38
  | 8, 5 => 0x7eb1fcf27e6dab6a7e66cd0b7df89e587d7af2fe7cd1c3137c5139427c35fc257be06ce07ba151157b9511f57b71e4607b42f7367b34b1e67ae5581c7a915ed17a7d51517a73dcc57a72d595796de2c778cb407b78bbf1df789c2ad678684b4e777bd8b3775fe21d76f5200b769239d87656ba3b762e800a761042237583527675799391755088bc7506df3b748f851c744b2fc67432ac4a7404923073f5bfea73ce2ab673c806ee730253f472de8bd9723112c2716e180b712eded371246430709f29e0701cc08b6ffad12e6fe334a96fdeeb236fc23a426f7703606efb5b9c6dc9ac696db13d6a6ce1db266c7230226c21c35c6be59fe46bdfc9916ba28d86
  | 8, 6 => 0x9575775e94ba15be94964da393ed392e936e5d7d92e0a5cc92b76c1d92271bc3922391349222e77090ca03d590bdf752904481bd8fac9e2b8f2bc7448f07ff298e9eb3de8e6174548dbb17a38d7050208d6ad0bf8d0fc2b58cf5db518cbc55858ca08ee28c564a1f8bfe1f158bd5dd3d8a80765f8a4c21108a31c07589e55ab8890870db8870e3ea87d44ae687b9792f878bfb77873abcfc86ca8c49866a8faf863dcb3485e9baae85618e778552cf17852a6cca85096e75848e733984833e2e847d64f5845f52cd84515c62834f78638335bccb833507758324efd282f60cfb82d244e0825ef9ea8245fc6c81a96b4a81825f1680f867438033a9f37fd0a08c
  | 8, 7 => 0xaae6729eaaa5def9aa8f5ebaaa179779a9dcb0daa9167427a87d0737a7da70eca7d6ccb2a7c9a9c0a7b6a8d1a7b45779a787170ba729c84aa71f529ca6cdad9ba6c36e48a5131d6fa4f402a5a4b1058ea3bc95ada31aba40a2856c09a2816e63a1f93924a02f27be9f9d36f59f8dc5079f796eda9f665d639eb0b8559e7fde839e6b37349e57715f9e3da5289db428559d9b0b2d9d99e6009d7dd3be9d5b548d9cc2dcc39c2db8489b2729919af4a6149ae477109a6fb1559a24df7599e605dd99a889eb99563c299953801d9856c76d980b9786973ed5bb972cc7c8971576b396f806e596d0746a96207c38961097e395f6170295cf9faa95beaa3695a5e402
  | 8, 8 => 0xc3c94e1ec3951c46c319c056c2f82f95c2838668c25b793ec24ca125c2054b3fc1905420c13ca045c0b1d38bbf932072bf604b5fbf203be4bf043721beb27013beaa9bedbe3cff8dbe137c31bd930d4dbd29a123bcb47917bc493651bbec2fc5bb73ec4ebaf6b536bac7e909ba6412eaba1050b3b95c4acbb94a71c2b91526ddb8c5c946b77b7096b7304f88b6b87180b5f3d32ab54ee1f2b5416367b4b78cccb4005fd8b398956eb359fd8cb31d631cb30751c1b2f317fab288bb04b2840b19b1c03c6db1b9b89cb12b8a76b0def860b0ba412eaec60e88ae42d19aae0840e0ae0204a9adba9d43ad8c860fad2b887fac905a35ac03c689ab8343f3ab31a285
  | 8, 9 => 0xdd4e61d9dcdb46dbdcae7700db9620ccdb22e5a3db1f1e4fda3e4308d9d02d79d9ce1a0cd98aad38d8a178c2d8a058a1d7a8729ed6d9413cd5a17579d56e1b5dd4950c5cd33ae6d7d3360f72d3261dd9d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d1bae1c4d170931fd1300d07d0a58c92d0a04b2cd037d80ccfb0dd63cfa4cb5dcf539ec1cf2bfc21ce8acdcdce88a557cd12eb77cd087d4bccaea0ebcbf8a2e1caff024acad798a1cacc134fcaada87dca247a61ca0f6bfbc9eba3e0c9a9074bc93813c2c92832a7c8d4d1d4c88e04d1c8281008c7b2b977c7a1eb60c78ef939c749d4ecc6fce2b0c6961c3bc665ab70c5af4d4cc57106b6c56e85b2c4fea445
  | 8, 10 => 0xf3b5d1abf3481209f29f9c74f29d48ebf27bd459f1b3c92ff1585dc2f11ca230f110d2ecf0ec9208f0cb414af0ca0198f08bbb4af023cf4bef602a22ef56e089ee43f5cfeda38237ed560f72ed4cb68ced407379eb94363ceb2abf7bea6b2033ea52f08fea205b2ae9c11186e9b49d18e9b0e5b2e98d012ee9699c09e92179cde90c618ae8a0331ee8327a9ee7a23e5ee7919837e7484ecae682d354e6593239e65117a9e60659a2e605e7c2e5ca1755e5b9d19ce548998ee48b24f7e42de242e3e7eb29e39c45fae2699555e1daa23be1b418c1e11b01c6e04b7191e02ff8c6e0183b01dffc3c88dfdc66f4df995cf2def13f23dec9a6b6dde4342cddcd7784
  | 8, 11 => 0xffdc5800ff87ae4aff4ee851ff42f187ff27f417feb4916afe2600bafdcbb131fdae81a5fc519ce6fc481500fbb7c077fbb254fcfbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb741cc7faea3f8cfad91c3efa8ae9a3fa15893bf9ebca26f98822def9305a69f6ba45b7f6b1a46cf6775773f65a6128f649ea54f6318ff3f6288c93f5fca222f589f083f50052a3f4ea3e47f4d53b27f42190f3f4063ffc
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faac905a35aa1797799222e7706992b6f7475dbbe83f2081f1343d60ba2eaf1240227957f7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2102000040040000000030000e1010001c2000004840000000008000a100001002020000001c00628808010410100014202004004040000002801081010000c20000000000000b0808000610100000010000000100000001c11082014c282403185048060884100421042018c02a40308410801300a90080000002
  | 1 => 0x31040db28210080104100caa0840000504404002a880000021010018020000008400000b080000801000002420200054404000a88000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1031832000001c00070001060050c00c40021000c3080040
  | 6, 1 => 0x22442420001c4
  | 7, 0 => 0x5950142804ca48e44044b40f00038038d28000c28b00a00a
  | 7, 1 => 0x192910002962d900a65b51a28b64b01429548e6172d158c
  | 7, 2 => 0x81b29d2d155649d5d165935d7c979674001135125161b01c
  | 7, 3 => 0x5d665664065d1002d155200e5e22907c065e4595e174a451
  | 7, 4 => 0x28d25d3804669643e245645c2d15e14562972517918d645d
  | 7, 5 => 0x44b450a229c925924a9403d62ca6e424024b28a00b58000a
  | 7, 6 => 0x4560190172a38517dd6402994406562db00090a69028b00a
  | 7, 7 => 0x40960b64a52128ea4084045d00a68e01629000e2c099439e
  | 7, 8 => 0x28e28b0004c070e00a65d2c0a1130b02a29628a58b240296
  | 7, 9 => 0x49938a29d5c038e01f00301100aad968000b01e899768411
  | 7, 10 => 0x38941d00045b58a64900b759a257e474054b01d740a59757
  | 7, 11 => 0x75128000a2ca01159639671958b00e35644e9ce58e00a000
  | 7, 12 => 0x46364a5c001929f0122c03567490232d18e45a838070b000
  | 7, 13 => 0x6ca00065349958e29c45990a8802ca29701148b00b00e389
  | 7, 14 => 0x196cb38a740400000a512d946670a51f38a64b01d00f011
  | 7, 15 => 0x880b517992ca2d54994cb740b2685d8610104198225db28c
  | 7, 16 => 0x90000b0168d600031d3975a33a1b0028b75100b540364819
  | 7, 17 => 0x6522a3591a2838b25828001940045155245f0004db34b009
  | 7, 18 => 0x2ca39e44b2d78d574c45100d58061a28a7ec00024e2a964a
  | 7, 19 => 0x2ca25129000075e79629d68b453451000900451a40451456
  | 7, 20 => 0x8df44060b44e3a275b79924045d016000367019740019296
  | 7, 21 => 0x28002138e58b4672dc7cd28002251d55100eb1d29708a940
  | 7, 22 => 0x51128ab1960090028c5a034b5a800b24000a00a02798b38b
  | 7, 23 => 0x75775975644000a02565901945064b58000b75702629349d
  | 7, 24 => 0x45151260c3a45403967da39700aa1664b2ce00041628b74e
  | 7, 25 => 0x1228001a35d58e00b5e08e459601638938b393016296997
  | 7, 26 => 0x296b1d30978e2ca0000197a059101c38a2913922d65a662c
  | 7, 27 => 0x38028a2d688b75d2d048074d4d785301d40a749755499769
  | 7, 28 => 0x95946438a40945128051600d65258101172868a01746995e
  | 7, 29 => 0x79d2d144a7402ea64059d71d00b3d98a259f54b412600280
  | 7, 30 => 0x50a7a45a80003515a37403112cb44b34a28d00b44f7c09ca
  | 7, 31 => 0x3802a324a75974b76129d00042591d00c4ce2aa6d628000a
  | 7, 32 => 0x29924001d65164b2c08c03caa2545164a2aea0a70e453680
  | 7, 33 => 0x7405a82802557ca25174b00028ea5b4915007925c000901d
  | 7, 34 => 0x2dd2402daa0a00024000e00d48944a9800198e2240416659
  | 7, 35 => 0x8d900e59176c2e945f45c64a81349a64000e4d198d25d
  | 8, 0 => 0x75e99938e658a5666c00a00e64ea5665d29100e39d699293
  | 8, 1 => 0x74a94e78074e39944e02c38a65480a64e38055264b64e68e
  | 8, 2 => 0x5a24582d60116515e564a45174075971139f64d29128e7e3
  | 8, 3 => 0x66601138a39e65f64075174a5d92dd50a38e29101d399659
  | 8, 4 => 0x1999601638a98066394d58a29939129965d4400003a464b
  | 8, 5 => 0x39929c39975d38aa4e6514193803ac81944e82746064e90b
  | 8, 6 => 0x61c59d4292a245144e45938f39664e64a65139901d5dd39d
  | 8, 7 => 0x65d44a39675901d75d59d29900f65d65d28e7d901865d640
  | 8, 8 => 0x1b291a2365124a2d939e40f39d2d171f00e79938044a6ce
  | 8, 9 => 0x5808592d900074a65900a0000000256573a239964b4252a1
  | 8, 10 => 0x3e000a39900e29974032675d38a29965974065101d019a1d
  | 8, 11 => 0x38e30a39198e01d29d29b65139902338b95db0068e44a4ca
  | 8, 12 => 0x65960039628e00e00a419a162a12a14595554ac4c02db81a
  | 8, 13 => 0xe78e2ce61101964e44b55264a38939975758a74d75d44e
  | 8, 14 => 0x65900a0258d664e45344065a65144b35100c38a44b00e00e
  | 8, 15 => 0x51974e6dd95501949b657669a1966474a4593c0399799511
  | 8, 16 => 0x28065965d76944e01984e38029166134a3962d090a64000e
  | 8, 17 => 0x65429d29d75175d74e38a6402803a94d665d01601938e300
  | 8, 18 => 0xa007c038e64e00e45175549145929a40e91975929a7e438e
  | 8, 19 => 0x39c3d160066228a293a6839a44a64000d74e45d45c652299
  | 8, 20 => 0x1f6563e63962d68944d16564496cc00e28038b45129d74e
  | 8, 21 => 0x38e54e49900e28e64e2a62e3459b1b3a180a640a11740451
  | 8, 22 => 0x39888c5993a335701d38e39938000084092c79970e74a920
  | 8, 23 => 0x64e01988e
  | 9, 0 => 0xe38e39939965938e659
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 7 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 8 => checkCutEntry dom_61 roots_61 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 241 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 241 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1759 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1744 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1759 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960))) (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296))))) (range_split (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632))) (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 868 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 868 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112864__k11_aux

theorem PEqualNP.Outside.V_meta_112864__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880300966328156000714628268032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112864__k11_aux.upper, PEqualNP.Outside.V_meta_112864__k11_aux.lower⟩
