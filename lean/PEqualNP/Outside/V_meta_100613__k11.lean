import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100613__k11_aux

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

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xffffffffa0a0a0a0c0c0c0c000000000ffffffffa0a0a0a0c0c0c0c000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffff0f00000c0c0c0c000000000fffffffff0f00000c0c0c0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffa0a0a0a0c8c0c8c000000000ffffffffa0a0a0a0c8c0c8c000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff0f0a0a0c0c0c0c000000000fffffffff0f0a0a0c0c0c0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff00000ffc0c0c0ff000000fffffffffff00000ffc0c0c0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0a0a0ffc0c8c0ff000000fffffffffff0a0a0ffc0c8c0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (32, 96), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 102)]
def r1sG : List Nat := [5, 6, 7, 7, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70]
def r2sG : List Nat := [69, 38, 39, 71, 96, 97, 38, 98, 39, 99, 38, 100, 39, 101, 96, 69, 97, 98, 71, 99, 69, 100, 71, 102]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73817724888672, 38514100363302, 73697933549637]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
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

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (11, 43), (13, 77), (14, 46), (15, 47), (15, 79), (32, 96), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (40, 104), (41, 43), (41, 105), (42, 43), (42, 46), (42, 106), (44, 46), (44, 108), (45, 47), (45, 109), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 100), (70, 71), (70, 102), (72, 104), (73, 77), (73, 105), (74, 106), (75, 79), (75, 107), (76, 77), (76, 108), (78, 79), (78, 110)]
def r1sG : List Nat := [5, 6, 7, 7, 11, 13, 14, 15, 15, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 40, 41, 41, 42, 42, 42, 44, 44, 45, 45, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 72, 73, 73, 74, 75, 75, 76, 76, 78, 78]
def r2sG : List Nat := [69, 38, 39, 71, 43, 77, 46, 47, 79, 96, 97, 38, 98, 39, 43, 99, 38, 100, 39, 101, 104, 43, 105, 43, 46, 106, 46, 108, 47, 109, 96, 69, 97, 98, 71, 99, 69, 100, 71, 102, 104, 77, 105, 106, 79, 107, 77, 108, 79, 110]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82528503750725, 80457878677088, 46245226045483, 38548592608550, 38819177259046, 73817859631968]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdc923aff8f284bc1215aa8be04709d5d
  | 6, 0 => 0xb1606fc2b0028674a3f1d6577f2c80566bd49741277dd49321e1bada1a971b4c17dcf7ee
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000cccc0000cccc0000cccc0000ccccaaa00000aaa00000aaa00000aaa0ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000cccc0000cccc00000000ffff000000000000ffffcccc000000000000cccc00000000fff00000fff00000fff00000fff00f0f00000f0f00000f0f00000f0fffff0000ffff0000ff000000ff00ccc00000ccc00000ccc00000ccc0aaaa0000aaaa0000aa000000aa00
  | 0, 2 => 0x333300003333000033330000333355550000555500005555000055550000000000000000ffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x38d21029c664014e33140a4188205
  | 6, 0, 0 => 0xe418640639066881a0720cc163906f081883305c063906d0818ec198206390c15818ea198206
  | 7, 0, 0 => 0xe4198206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff80338ce0380f9de0d800c1b006f7ff003ff001f0f03c0f03c07bc00000380f8000d836c1b396f7ffffc0000000
  | 0, 1 => 0xfffff0e03e77bffffc00001ff000000e03e003fff03fff01ff0fc3f0fc3f843fffffff001f0ce3000e000778360db06001b0
  | 0, 2 => 0xc731fc7f0621f27c93e4c690800003fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab6adfffffb5b38ce17a5f9de5d952c3b186f7ff003ff041f0f4bd2f43ca7beadab7ffffed65d976c3b396f7ffffea5a9729
  | 0, 1 => 0xffffffffffffd5254800001298a2285e97e35bfff4bfff69ff0b42d0bc35843fffffffad7f9ce3105e95a779765db0e8c5b9
  | 0, 2 => 0xc731e85a0621a26893c4c6908000015a568d6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf430afe8166842f6fafa6b72c92a790275ff8f5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 68, 69)] (by decide +kernel) (by decide +kernel) low_118

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500550055005500550055005500, 16, 24)] (by decide +kernel) (by decide +kernel) low_118

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (11, 27), (11, 43), (12, 28), (13, 29), (13, 77), (14, 30), (14, 46), (15, 31), (15, 47), (15, 79), (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 96), (33, 97), (34, 38), (34, 98), (35, 39), (35, 43), (35, 99), (36, 38), (36, 100), (37, 39), (37, 101), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 69), (65, 97), (66, 98), (67, 71), (67, 99), (68, 69), (68, 84), (68, 100), (70, 71), (70, 86), (70, 102), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 32, 33, 34, 34, 35, 35, 35, 36, 36, 37, 37, 40, 40, 41, 41, 41, 42, 42, 42, 42, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 65, 66, 67, 67, 68, 68, 68, 70, 70, 70, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [69, 38, 39, 71, 24, 25, 26, 27, 43, 28, 29, 77, 30, 46, 31, 47, 79, 24, 25, 26, 27, 28, 84, 29, 85, 30, 54, 86, 31, 55, 87, 96, 97, 38, 98, 39, 43, 99, 38, 100, 39, 101, 56, 104, 43, 57, 105, 43, 46, 58, 106, 46, 60, 108, 47, 61, 109, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 69, 97, 98, 71, 99, 69, 84, 100, 71, 86, 102, 88, 104, 77, 89, 105, 90, 106, 79, 91, 107, 77, 92, 108, 79, 94, 110, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [91595735373908, 56269258233899, 85827038961733, 91478765153888, 46502924083243, 56140915696166, 82528654811461, 83790773295700, 86084736984645, 83752118593376, 91359107506245, 85861452486740, 56139905964331, 16558410049048, 38677073238059, 85982348337190, 82682803788843, 56175140628518, 80321041555525, 85955887980613, 73817859631968]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 194
  | 7 => 1154
  | 8 => 875
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb205b3fbb00be5bf9ed37e5e9213f7635adb30dc3581b89522c86a0a
  | 6, 0 => 0x48599ce047f345094657780c464fa9de45d0852844539b8440f541bb40948b893eb0b1da3d641b473d552bb13d33f3093c4089f13c078c1b3a965bda3a738c8e38ff12d9386e5ce637be24273788f9e63725dc0035b2b93d33354f0432a8b6293131c435304bfece303904593021ac752c0753bf2ac437452a90e07928eb16c02410b486234094282299ccc22227f40821f8890d218ab9fa2006b8cc1e863c2a1d8263dd1cfc34231c8bfb3f19fcef7619bd6b5619a327f318d7a5ef17f6bf5a14820ea5147e7bdc13b7c4a1130099d90dae0ed90cf5cb980c65d5ee0b92563209bc7b340863b3ff0711e34b03eb20ac0352a35002c8a657017ffa890138ac99
  | 6, 1 => 0xaa7d104ba9f110cfa9a41493a89f4905a7a89b94a671b500a1e032ffa1751ec99c40de049aadd0439a4529dc99e6940a982a8c07982375439712df8d942b75b593a0698392bd0b1491f94e099169d377907e80cf903442b5902c59ec8ea839f18dec3d968dba5b838b72df2389cc2abe863d0dac8380612f8301bbaa821fca3380b633287ee81d767e7a39e67e13e55c7dc542da7c8dd37c7bfc77167b42b25d739da2f87233f5d56ca0db456aab715467cad9c5673a40c666506546662c3f0b6103bdf85e0cd01e5d37701d5a2a9328594311d4591270ca57d0492e572cc01d5516e4b554c98490521615f652152ad94da0abbb4a219f0048d9ffa848a9f3d8
  | 6, 2 => 0xfb91f791f82f1d98f7670794f5af7b96f176d553f11b0a1eeec0c024ede43243ec4ecd2aebba5f6feb9c36b4eb7c4f79eafb0c20e9ea7e2ee6d4cbe4e69a245be56e2516e46302ede35af42ae2629633e2006013e0bac4b9e0a82b0adfe23e31df4548b4dbe5e1f6daa2069fd9f9597fd9207a6fd896a68dd6172ef2d5b6b45fd5542c94d407f69ad29fc878d29a0bffd1538641d12d4ba0d08d3761cfd68892ce619ee1ce32ed67cd7e540fcd3da889c877cf12c405e489c067cfb8c001035dbe425b80bd95fcc6bd941212b96108cfb9187551b85df3d1b477796bb443fe9eb36cc8c7b3618f51b2222922b206791eb1c02771afac2f24adf4fb33ac69cf24
  | 6, 3 => 0xfe7e3586fd3afebf
  | 7, 0 => 0xbda75390bd989630bcbc8620badf30d0b37ca880ae9daa00a731c6f0a6e173a0a43a2c80a3cd9290a35e04f09b6b717098feb92098f4acd09717e680959526e09380fd4092e377c09190105090bc32608facc2e08d25643089a90f1080ed28007f0224907bd204807b3f6a5079d593f07778738076ca8b507689f95072f7f9a0703f3cf06ec477606eb86ba06d5952e067e8d7006702c4b0630f1ee05f4b6be05adbcb6057d9fd9052a474c04c274a2046c56c7045ad5920409a9b20402e11603b660130388305a037b898702dd727602d6b59702a5da0702301e8001d9bbc6017ffa8901701e9d014b17eb00e7463600e34541008cadbf0078e0bf00053e41
  | 7, 1 => 0x195e111b1931313f18fa936918a60c7a1874ded0185335d217bf34b417ac0ee3179f56e0175808f0174d79111749637516c52c0a16aed34e16ac241d166030cc1656649f165248d91649e23115e1007b15c215b01591710e158a5a4a15809823152ae01d150d8963149189b613c35b5c13b0aa6913a9910b137d159a133976fa12373fbc122a50761210122411ed677b1192bda411925abc1169116210ffcc9c10d0e74110c2f505106f59aa1066cc861023f01b1019c3b40fe508500fd288970fc78a690fb2c18e0ed0b87e0e41ea2f0e3a65150e150fb00d933ef30d783e9d0d69f8b30d5877940cebf57e0c902a490c7697f70c51f0e90c18ba750c0f1ef8
  | 7, 2 => 0x2690bff9265d76572650a4c82634f4c42616ccf42604191425f663cf25c807b925615580254d36b0250f809b2507996624a7126b24115f1d23daaaca23daa7b423d89a07237cdf752378220f22fe1ce922ee6797227eed50226f8be6221de1df2206bbbd2169b0572115402d20d44a1520ae554020a9d5a3205b4efb204dcd232014f6c62006b8cc2003596b1fa8382e1f989a2d1f83d1e61f732c101f53d4e01ed15e401e99ebb21e78be8a1e502afe1d6063d91d48f2521d3c2d0e1cf51ab41cbc460c1cadccc41c71e4881c1b4f211bf5e1041bd7173a1bce40da1aefe2661abab8251aa030a61a8ed1bd1a8af6b419edad7f19a7c30b19a37236197640ee
  | 7, 3 => 0x3300750432efd1de32dee43232988ce5328181fc32607e9c31cb1f3231aae3a5316ec9ce31400f6730fdb59830fc9c9530e893b330c1874830be6335305d900f30166e862ff316df2fce003c2f890e292f6d5e252f54374e2f2ce4cc2ea2529b2e2d98992df7d7e62dcef4e22dcabd7e2dc2dfc42d8598e42d62ead42d3c4e342d13142b2cdd6e902cc663a72cb24ee02c8965cb2c6000622c2992942c0bc31d2c09cb8b2bba257a2b87e9732b6264c42b57f9062b4fb9e82b03cfe62a994cca2a97ccdf2a80bb2d29e34875295b615628e7344628d8faf328c747de28a985ec289cf0c828727a442831dca62822d25f27daf6192757f5d6274327e326bde4b6
  | 7, 4 => 0x433bbc604301d3e242e92740428bfec1426d23c9426523954234e40241f503d841f094fa41ee1c4e417fc0944128b85840948b894062af314043898640383abf4004bf4d3fa462ac3f67d1eb3f66c3a93f61959f3f4cc78b3f0ca2f23ebc699f3ea0d5ee3e7a741d3e0eeced3e06d4c33d459d153cdabede3c2e3a943c1464d73b56b80b3afaf71939b52a9d399419c33985848b397b149c3976a0a9396b9b11390fcfdc38b4604b38a299ca3844886a36b585e236ae2358366f70bd365c1b033652973f363e48843633f71235fecd0835d8f80135c4d8d835a094a835001e8d34fe19b334f2d6df34dbcbf6343c79b934169700341521d833af252d33a2557d
  | 7, 5 => 0x508cb81250145d9c5000f1064f7a0c0e4eddeff44e6507c84e1bd2254db334394d974eeb4d6c88044d3931b74cdeec904c83a5fa4c4da15a4be2eb4c4bc883e84bc468224b96cca04b526d134b4d97c54afb74aa4ac5b9a74abd17144aa582d64aa167104a182dc14a1511f049ddea4d49d14abc4982a83a4974c047496f69e74966a7df496638ed495d7fa149485ef2492d7257491384b748eba98648d1af4748a9f3d848a08456484b38dc48471d164800f8fb47d4fca947b7d86d472df71a46dbfe324653db0b464fa9de46359744463433174563981444d1e47744b8afa144a83e8944904b14446036eb4434ab2043c02be1438943f44361a93f434e2aa4
  | 7, 6 => 0x5d9a97c35d8b50955d7c42285d448e255c9bc5635c6f06355c539b3d5c09abb45bf9ce315bc1c96e5bac8a5f5b4549cd5b21f82e5b0e71645ae54a305adb56825aa9b1995a9addfb5a25d2055a04736659c7dc1a59775ad4595e5aa3595449c5594cc6fd584ff6c5580bbd9557b3b76857b394f057896fd0577cac465756bf3657119e3056f9ffcb56b3e7e056875f76563011c755e8acb955e5b3735566d9d955645e6454d6a6b054b6764c54adaf95548765b6545a9bac53ba1c82537e13f9533d8a49531d9966530a146a52f9014652f4068052bb119b5283bea751f3d5ae51bceae651b27c0b516870d55149e0dc513ee1765127d96851234980510ba27b
  | 7, 7 => 0x6b56c2126b4b174a6b47c2456b34f9f16b04b8c36af397156acca3e36aab71546a8e92806a2816386921447669031bbb68f9e0c368e9f3eb68e33480687ffb5a6861f12767cdcc3e678286006770f19467479495673f4c2866fc8cd366f88d31669225b2660d3eeb66028f3c65fb578f65a550f9653b971b641ece3e640b0b216401096263e7f16763d7187c63a10d956370652b636865346358c3c3633cdcc762f1ace062d50a1d626fbeda6219dbb56212ade961f1b53461b2090b60c2b5c860c1d93160ad96c6602d75d85fe8db155fbf91bb5f57bf115f4c0a025f2c42f95ed566845ec9502f5e861e9a5e84028c5e0f10115e0501665de5ef405da43b84
  | 7, 8 => 0x7ac5a4297a9af9cf7a7d515179f6d08479c76d92796f77757966c62c794318fc7911f3f078fa934d78c5b32378860f8278273e6278167233776b85a17759196a7713c9a176e2be9a76db9df976aa4bf87654765276178cb075ae762f75ab53c27596029f758401bd7567283f74cdec9b74bd7c177480cfe8743ee0ce73dba243738729f873631c917316609d72dac8d272d6cc9f72186c6171bb68617184b8e470dfdc7e70d40c7e70cca952708c04e07060791570509656702172806fc74e8e6f0d31046eddba5a6ea0082d6e81ef256e026f156df22b9e6def1a866dc9ac696d71e4736d3284296d25bd346cf2899a6c77471e6c30ddd46c27a52b6bc73442
  | 7, 9 => 0x875bae168750cffc86d2dcde86c2390086a57798867f20358676c0da861c2e0f85ee177585ad787d85325e86847892e4846c584a84554d61841c76e0841b593183fff40483fc51d983d55b4e83b5fb2483ad5b258395fa1282e3420f82af60f1827827158268524c821fca3381ce267c81c22b928159c9f080b9fb4580b988578094519480761e00802f8b5e7ffcc4f07f7740317f6e81b97f570ff07f20a91b7f16c98d7f0181c57ee6df907ebd748f7eb7d2ea7eb5b3787e9f91a07e61588b7e36f1407e09bf007e0913087da77efb7d996a0c7d86fec27d1437bf7d0d2faf7bfd909a7bf5e21c7ba056887b7562417b6057077b3f20127b2246947b205a2c
  | 7, 10 => 0x98f6b6c89876011e9845fb439823754397c0d07d97202e2096c8486896c38503960ed4269596f355958a33a094b5fc8c93e5cbe993c53f13934564309331cd6c92ee6171928f374991efb2f6917a4b4e9148ac6d913bc671911ea9a8910866ae90fc68cc90faa97290c20f4b909417779091e7ae901e67d38fe80ac78fe4f7088f9568fc8ef38f198ef1f2d68ebddac68df3f5888ce1a0a78cd964bb8caf76fd8be6761c8b4773958ad8f9228a34159e8a11c34589f3052f89e1cbbf89da4aa789ccbaf589b5f8108956a05b8951777288f93b3988dc4f8288afa99288895147887a3a62884a06e7884118f6881d97e0880948ff87f5ddf087e64047878a31d4
  | 7, 11 => 0xa4c49112a49e2640a49337c9a48c7509a450281ba3fbf24ea3676284a323c780a2d4b0bba2cdcad7a2ccd645a2b7fc6fa26a4718a257c8cfa1d49452a13bc272a12ecd69a0c97d86a0a7792fa0761805a06d9418a000b1c99fa5e79f9f5f6e149f21c3309ef5815a9ef1634f9ee8b0019eddb0b79e57715f9e40d3f99e2701e89dede79d9dd551979d94ea5e9d6834e89d247b849d1992669d1299bd9d0baa739caf28c39c7cc1539c5cfa4a9c542b6c9bed21319bab27c59b8fb2109b875ffd9b11dea19b0e5f319a9a9c9d9a8dcbac9a8db0ae9a1f04419a1ae87b9a0adbb499f0740999ec7ff499d39a8b99a96ef699890587997b0665993a6305991dcefd
  | 7, 12 => 0xb32dd002b3199e44b2e2f42eb2df2d80b2de4f3db2c32d25b28eac9cb2863780b2754e97b1f69d32b1d82ae6b1935d20b13fee63b12b8a76b0e010e0b07fffe4b03607c1b029b0deafe89d7eafd7ac95afa095e0af9c5338af750a15af2f0684aedc33f9aeac7f4faea20834ae98a93cae46bcf3ae42d19aae322b3fae30b330adbefb81adb2e3d5ad88917cacf5c393ace5c93aac65e7a8ac52b293ac523555ac013418abd70eb2aba17a17aafa63baaaa477dfaa85986baa7b3ef3aa1d5a1ca9e134e3a9a41493a999d69aa8cdcb30a84c7657a82b1c4ca80442f3a7f7c580a6971700a6563c48a651fbc7a64b2e81a5ecd2b1a5b70c88a500c3e0a4dddfcf
  | 7, 13 => 0xc1ef4465c1e6d52bc1dcdf04c19d0f9bc18604b2c16ce0f6c1609695c11b9b0fc0b3447cc0ad224fbf9f4a40bf7ad17dbe7f2bcfbe14056cbdfb7090bda6d551bd816734bc7c18cebc21c0afbc1796e1bbf0c0d5bbe8989fbbc864ccbb34bab4badbbb63bace1b3bbac357bebaaa81e8baa00935ba2c554eba1b9cc9b9a197a3b96e7122b966b376b9012b50b89a4bd5b7fe05cdb7fd40e1b7da7195b7b5fe2fb7ae08a2b7a1f54db78a7264b77241e9b739b4d9b71603e4b6d3c6f3b6d3c395b6b77083b665f7e0b5f18713b5f12616b5c738d6b5ae0107b5a3bbd3b574d8fab564c3ebb55bb435b530286ab525092eb48a66c7b45d2689b398956eb363f10b
  | 7, 14 => 0xd130158dd0a2f2eccff07d63cfcce651cfc95142cfc159bbcfb91ec9cf1008b0cf007eb0cee80324ce619ee1ce4da72fce35ee21ce143b7dcdb5eb8acd97494dcd88a925cd7b9949cd679067cd3d5fe9cd2dcdf1cd20acdacd12eb77cc99620dcc88d239cc6437cccc5c9d4fcc3ce952cbedf5bbcb7526edcb214f4fcb0790c2cb03894cca3cff01ca148ff1c952a32ec94fc850c945605bc8bc9a67c8a88f48c89a8419c8844109c7d6f5bac71ad989c68757acc6658210c61e73d1c608ab1ac5ba0898c56630fac55a2a10c55a2346c5464492c5321e52c4a1cf13c4871c5dc47709d4c4198dc8c3ec82f8c3376a2fc3246cf4c31dbbbfc313fc70c2ad4645
  | 7, 15 => 0xe0d2f4d5e08e32fbe02ea024e01c9ac7dfc005fcdf8a22f0df0681a5dedfcd84dedefa8adec6529ade50faa1de495e59dda7b50cdd85be9cdcc2863adc3e8f5edc3351e5dc2f9540dc203b73dc198727dc154f48dbef145fdbb721d9db8b9fa6db8828b0db2135bedae8fa02dab1d0d2daa84752da2d154ad9c529f5d9c403e7d9a24d22d92f797bd8b711f5d8211faad8034276d74fbb92d74b9fccd72631afd6e6c563d69cffafd682427ad64c5e49d633f60ad5f63ab4d5badec4d582a74bd5542c94d4a27a0dd4550fcad40d082cd4035e0ad3e17c61d39f0defd30e7a80d28a48fcd27dc9bcd25b286bd240b5b8d2306997d1b7081dd1a91410d15ac8aa
  | 7, 16 => 0xf0c94cbff0a61e59f05a6807ef9d6152eefdf988eec41471ee667abeee5c41c7ee573222ee232b98ee0f2c2aedc8dd90edc280a3edb5ee6dedb1d2a7ed8889f2ed784389ed0991efebfa5a3aebba5f6feb951f24eb7388ebeb1eb0d8eab87239ea993233ea86bbddea267ae4ea010cc7e9d6bf0ce9d2a346e969e487e95de944e8f75c4ae8b96856e8975068e7d97a98e7d186bee7889a4fe73c13c8e735b29ae72f4d8be7216365e5fe8281e5fdd998e5ba54d6e592816be5661d35e5215449e4d3fea7e4cb9d88e4a125cde485ba91e435a3c2e3fe676ce3d9d697e35afae6e30ddaa0e2f11c14e267e2dce2279065e20e9720e1db59c8e1693461e123dac1
  | 7, 17 => 0xfedb5971fed01455fe2600bafded103bfde20363fdc22a3efdb3b671fd5d2f32fc821ce0fc792c06fc6a6169fc64b55cfc4f027dfc3f4841fc38c45cfc1d4b35fc09642efb7b65c8fb7aca63fb626c70fb580979fb4c067bfb2c27e1facff10dfaa06856fa9bb945fa63eaaefa16eee0fa157eacf9ff19d6f9fb3edcf9f4b883f9b12052f905cab7f8b68fc1f874c9fbf85763bff7fd7f57f7bb82e7f7aedcd5f7a0f4e2f78595cbf75b0221f72cb833f6d24ef4f6819ca5f64e45d9f5cfbdb3f5aa601df531f3abf4959a9af48dc47df43e127df40fc289f2a5904bf29d48ebf25616d1f2426102f1ee5b8bf1e5d68df1c5bab3f1b5788ff19ff405f0e6f45b
  | 7, 18 => 0xffd52eb8ff86af3a
  | 8, 0 => 0x10cf47f7100673930fd78a7a0fccaf800fc3b1df0f4b63b70f3fa5900ebf39420ea2ab780e5a47ce0e0815b50df8ccb50dcb36fc0dadfa5a0d82bce40cd5cba30c7be21b0c5d09e50c51f0e90c0d30c80bfe0a830af4c63f0ab35a530a7b81a90a6e173a0a39349c0a332f510a1fa6d60a165c0409de22d109d68ccf09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b078c230207778738074f616d072f7f9a0703f3cf069910f80630f1ee05dedabf04d9263804c063540449746d03b7b653039fa6b50335e21d02c61e3b02aad2c5029f3d0302211b0c0207384501701e9d012c952501203cb5011ae94c00ddf2a300274461
  | 8, 1 => 0x22a83ace22643afd224ab559223364cd20e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f1de2f31dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431c4f9d401c4f95081c429a3b1b876f751b7a5e6c1b5837d81b3c369e1b2c93f61b23c1681afe2ed51ac0a6871a69146e1a19358c19d9378519adf713198c707319056fde18f6971718d249fc1884162217beeb92179e92531795e897175364fb15ecdf7b15c9f8f4158a5a4a1526407d14e4c638143b447a13e03d4013b9b29913b0aa691398ef50137f559c13172ba7127e0843120700081203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b
  | 8, 2 => 0x38e1339038b59803386f3fd63842a06a379bce5137933a5537839df33758d8c136c21e2336b8da2f36703f893670394336650291360b2631351f28e73517af4534f241283415ef49340a2dc333af252d32f7a626316461b03152d1b930ef0df930be63352fed1c872f2a78582efa42272ee480802ecb0af82e5ad0f42e4d59812de250752dc2dfc42d9095e52d85324f2d4e2c012d3e919c2c1b908a2b7606152b61d0852b1fd4852adb030f2a709c152a6571862a4383fa29c1469029bd37e2292cd5a028e43b1e28c7ba932788a41f2770017726bb18582629e4ba2617efd52603f20d254a64ef25050bbd247c3e7f24582c842406283b237cdf752337f35b
  | 8, 3 => 0x4b9cd3284b7de2204b68370a4a3e124249d14abc4982a83a4979bcf24974c047493fdda948c49ed048729a87485d335647fa03ff47aa8650479eb2bf475dbbe84747e7a84732c7a14729fcca4719203d467d24f3466ebc01465f8381460f7327454ab35b451c491b44fac7644464ac9d43cc6717438943f44328eb0142a966054210a9cf41ee016441a5e610416b83fa4129e34b40fbaa5140cb005240bb7374404f1c0b4005044c3fa2db913f6bf1183f2081f13ebff62d3ea9d6383e95daab3e8e344a3e70b6583dd5d1c13d5b38783d4653de3cecc7523ceb48163c5a87423bef7fd43ac240543ab903833a93fdb63a5d6d8d3a4adc8f39a40a08392c4c5d
  | 8, 4 => 0x6123ef47611f4c9560de9ed75ffebdc45fe8db155f4c0a025f42f66a5f2c42f95f0070025ec4e5225e76f40d5e39d9dc5e10b92b5df314645d220a4f5d16d8ca5cf92bd15ccd19515c83f2055c4f4d0e5c2d37a15c2d31435c09abb45be9bf4c5b642e405b5f44915b4549cd5b104e755b0a368f5ad63cb15abc8ed05a659f515a3189ca5a04d7e25985c23758afec955709eed657071c3856f6dacc56bc14ea55ca6f1f55b5695754faa4b6548865cf52f4ce4052c7434052bb119b5259d3f651b693ab5184b1505169f3c250a4bc874fd860234f47666b4f3dc68f4f23b3f54ef8d9b44eca5aec4ea4dd984ddd2f934d1f0d0a4c197ce34beff0934bc883e8
  | 8, 5 => 0x7546e97a74b531aa744b2fc67433b9e77432ac4a741e585273f5bfea73f2d57473effae773e2a59b73d65445739aba4d736600f4722f1a60709f29e06ffb47d66fe72bac6fe334a96fbcfbd86ecbe70b6e9f6f316e99fac66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ccba2d86c3fb0cc6c2af9786aad1ab56992b6f76990f250698745fb692144766905f1de686b79bd67fe436467fd978d67c38335668492776633c4bb65a3f96a658d4dec6589e6d065386bc5650d0185649c97a1648b31c7641f1403640b0b2163c0dad36379968f633cdcc7632cf89862e4a8246256236e61ea5a3f61c4ca0961aab76f619d587e61437d3a
  | 8, 6 => 0x85d3cf8785096e7584a4eb09848e7339846c584a84554d61843c7a3583f51b858379858d8335bccb8319792382912c5381825f16817a4a4980bf2f2980761e00805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677f07cb617ee8f9c37ee6df907eb1fcf27e66cd0b7e439ce07ddf8e827dc3de7e7dbe67387d8efbe07d7af2fe7d6c23487cd1c3137cacc4a47c9d6db97c5139427c35fc257bf5a68f7b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a4a86af79fe75a079eac4a4796de2c778bbf1df789c2ad6781bbe8877e7dc9d7761408c771805597703944875f5044775ae762f75a33844757c98e975799391
  | 8, 7 => 0x98237543980b9786973ed5bb971b78fa971576b396f806e596bfd52d961097e395a5e402943c37c09403e07a93ef512a93ed392e936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76920cf37f916cbbed90bdf75290bb5efa909eb996904481bd9016997d8fac9e2b8f7e85b78f76f72b8ed83cbc8e446f9c8e2a5d028dbb17a38d8d8c8c8d7d2b808d7050208d6ad0bf8cf9d90f8ca08ee28bf8ef468b313f378af699a08af104c38abc432d8a59084f8a31c0758a1e349e89e55ab8891d8b7388895147887fc3178836d176879fc4ff878f7c00878bfb77873a781286f6d09986b12f5d869920c38679d8ee866a8faf863e8dca85e9baae
  | 8, 8 => 0xa9dcb0daa990779ba8cdcb30a87d0737a86d7689a854886da850758ba8249728a7b45779a787170ba7451c10a7325707a707e295a6ca2c42a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5979a20a4dddfcfa44f8f04a4219285a3a5a005a390573ea35d48d6a2dc573ea23a47c4a22ad984a1f93924a1227608a11191f4a0580e3aa01ea3699fe86e8d9fdffdca9f7083209f665d639ea809f79e7fde839e57715f9e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d4346a79cc887c49c2db8489b2729919af4a6149a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99563c299953801d98a02c33988a940b9856c76d
  | 8, 9 => 0xbb57e24fba7e2584ba6412eaba5dd02cba0d321fb9a197a3b9797ea2b94a71c2b917cd8fb8df237ab87c35b6b873dd03b7f3667ab777c4cfb7687b7fb7304f88b6ec6992b6e81122b6e1f9a3b6c6f64cb6b87180b6ad522db5f3d32ab574d8fab3a73663b398956eb2f97e81b2eae545b29d1a79b270e6dfb1b9b89cb1935d20b1835a13b12b8a76b0ba412eb074c118afe6373aafb0ccd5af18598aaedf1bd4aea6f46eae42d19aae13f666ae0204a9adeac070adb40031ad59fbe6ad3efc7bacf5c393acd12ef0ac905a35ac857047ac65906aac36fad4ac0707d9ac040c56aba938e9ab623f55ab5143c1ab31a285aae6729eaaab0016aa83b7faaa0ea173
  | 8, 10 => 0xcbf8a2e1cb9ed109cb82b72ccb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944ca5fb61ac9c2ec3ac9a9074bc95ae30ec93813c2c88e04d1c8056c20c7b2b977c78ef939c77f12c8c665ab70c610d8dfc5d12534c5abd254c57e8c6bc56e85b2c51ebd74c4fea445c4c3a943c3fbbc62c3c94e1ec3b68ee5c39c7c4bc397ce49c3951c46c35c2706c31a71ffc28895cfc2797b39c24a4dcbc23db30dc2054b3fc1c961a3c1a17268c1162fb5c068b8e9c05ae385c01f313fbffa6377bf604b5fbf5373f7bf45b7d7be9151c1be46a967be33af47be137c31bdfb7090bd343ab3bd29a123bcfc50b1bceb6dddbcd86f7ebca76cc7bc493651bc234ea6bbe65413
  | 8, 11 => 0xdf80c0bcdf752a01df333469df3041e7deea97d0ded08536de2301cddd836026dd4e61d9dd2676c2dcae7700dc3c4b8bdbfc84aadbed03a1db9cc1d4db6181a4db22e5a3da67937eda3e4308da3bba91d9d7a6ccd980a4dad92f797bd8a058a1d886ad6cd85ec19bd8233b4ed76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c5e49d5f04245d5a17579d58cc4afd56e1b5dd54d50f2d4a43cbbd4950c5cd46d5c29d4029aa7d3803890d3360f72d303e22ad2ef3c3dd292fa8ed220727dd18f0176d134612bd0cad57cd0a04b2ccfe6e6c3cf7e006acee80324cee4c0d7cdfdc547cd75390ecd3d5fe9cd12eb77cd087d4bccf611f9ccaea0eb
  | 8, 12 => 0xf3481209f2d80fa1f29d48ebf1b3c92ff16dda4df1551f9cf11ca230f0ec9208f0ca0198f0c94cbfefced22eefa70086ef8f5aa1ef7f5168ef602a22ef463ff4eeeb9debee5c5056ee573222ed529dd5ed4cb68ced407379ec49cb77ec06ed34ec02065ceb9a0147e9c11186e955a311e945017fe8975068e86b9dcae857eb01e815afe5e7b46f4be7919837e7489cb8e6dd75bfe6c9add1e6b6c017e682d354e646e807e5e6e061e5ca1755e5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e37423f2e2b31bb3e267e2dce1daa23be1693461e145aa89e144e1cae05891e7e052c65fe0183b01dffc3c88df995cf2
  | 8, 13 => 0xff86af3aff39ff32ff350b83ff1600c5fea82cddfe2600bafe1aa226fdcbb131fd95197efcfd74c7fc53be82fc481500fbdf11d5fbd7cab9fbb07c3ffba678c4fb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5f98822def9073b8ff81e769cf7e6f7f4f7e43a7df7cc7253f7705476f5fca222f5d284e5f5cfbdb3f589f083f52ca743f50052a3f4eb2b32f4e5aef1f4d26aa8f4a87c20f43e127df43ab31cf3f7ad9df3af6996
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe0183b01ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe419d9378515d59321158a5a4a1467593813753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff0000ffff0000ffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000f0f0f0f000000000fcfcfcfcf0f0f0f0cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xff00ff00ff000000ff00cc00ff000000ffffffff00000000cccccccc00000000ffffffff00000000ffffffff00000000ffffa8a8ffffa0a0ffff8888ffff0000ffffffffffffffff0000000000000000ffffffffff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffff0000ffff0000ffcc0000ffcc00000000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0f0f0f0f0c0c0c0c000000000aaaaaaaaaaaaaaaa8888888800000000ffffffff000000000000000000000000ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 3 => 0xaaa0aaa0aaa0aaa0aa00aa00aa00aa000000555500005555000055550000555555555555555555555555555555555555cccccccc00000000cccccccc0000000033333333cccccccc33333333ccccccccf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c055555555555555557777777777777777cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 4 => 0xcccccccccccccccccccccccc00000000ffffffff00000000ccc0ccc000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa0000000000ffffffff33333333ffffffffffffffffffff0000ffffccccffff0000fff00000fff00000ff000000ff000000cccccccccccccccccccccccccccccccc
  | 0, 5 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0fffffffff0f0f0f00000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888aaaaaaaaaaaaaaaa88888888888888880000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 6 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaaaaaaaaaa00000000888888880000000000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffaaaaffff0000ffff8888ffff0000fafafafafafafafac8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f000000000f0f0f0f000000000
  | 0, 7 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ff00aa00ff00aa00ff00aa00ff00aa00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffc0c0c0c000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 0, 8 => 0xaaaaaaaaaaaaaaaa0000000000000000fffffffffffffffff0f0f0f0000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000ffffffff00000000ffffffffaaaaaaaaa0a0a0a0a8a8a8a8a0a0a0a0fcfca8a8fcfca8a8fcfca8a8fcfca8a8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 9 => 0xffffffffffffffffffffffff00000000fcfcfcfcfcfcfcfc0000000000000000ff00cc00ff000000ff00cc00ff000000fafafafaaaaaaaaac8c8c8c888888888ff00ff00ff00ff00ff00cc00ff00cc00fff0aaa0fff0aaa0ff00aa00ff00aa00fafafafaaaaaaaaaeaeaeaeaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 10 => 0xaaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffffffffff0f0f0f0cccccccc000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f088888888aaaaaaaa88888888aaaaaaaa
  | 0, 11 => 0xffffaaaaffffaaaaffff8888ffff8888ffffffff00000000c8c8c8c800000000fafafafaaaaaaaaafafafafaaaaaaaaafffffffff0f0f0f0fcfcfcfcf0f0f0f0f0f0f0f000000000c0c0c0c000000000fafafafafafafafafafafafafafafafaffffffffffffaaaa000000000000000000000000ffffffffffffffffffffffff
  | 0, 12 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaa5555555555555555ffffffffff00ff00ffccffccff00ff00ff00ff0000000000cc00cc0000000000ffffffff00000000eeeeeeee00000000
  | 0, 13 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a855555555555555554444444444444444fffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaaaaaaa888888883c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 14 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0fffff0f0ffff0000ffffc0c0ffff0000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffaaaaaaaacccccccc88888888aaaaaaaa00000000aaaaaaaa00000000fffffffff0f0f0f0ccccccccc0c0c0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 15 => 0xcccccccc33333333cccccccc333333333333333333333333cccccccccccccccc99999999999999999999999999999999f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0f0f0f00000000000000000fcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 1, 0 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffff00000000ffffcccc000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ca8a8a8a8a0a0a0a08888888800000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0cccc8888cccc8888cccc8888cccc8888
  | 1, 1 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000cccccccccccccccc0000000000000000ffffffff00000000fcfcfcfc00000000ffffaaaaffffaaaacccc8888cccc8888ffffffff0000000000000000fffffffffff00000fff00000fff00000fff00000
  | 1, 2 => 0xffffffffffffffffcccccccccccccccc33333333333333333333333333333333fffff0f0ffff0000ffff0000ffff0000000000000000000033333333ffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffff5555ffff5555ffff5555ffff5555fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0ff00ff00ffc0ffc0ff00ff00
  | 1, 3 => 0xffffffffffffccccccccccccccccccccccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffccffccffccffcc0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa33333333ffffffff33333333ffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaacccccccccccc8888cccccccccccc8888ffffeeeeffffeeeeffffeeeeffffeeee
  | 1, 4 => 0xaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0fffffafaaaaaaaaafffffafaaaaaaaaa0000000000000000cccccccccccccccc33333333000000003333333300000000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffcccccccccccccccccccccccc
  | 1, 5 => 0xffffeeeeffffeeeeccccccccccccccccffffc0c0ffff0000ffffc0c0ffff000033333333333300003333333333330000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000ffc0ffc0ff00ff00ffc0ffc0ff00ff00ccccccccffffffffccccccccffffffff
  | 1, 6 => 0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaacccccccceeeeeeeecccccccceeeeeeee0f0f0f0f0f0f0f0fffffffffffffffff55505550555055505550555055505550ffffffffffffffffccccccccffffffffccccccccccccccccccccccccffffffffffffffffffffaaaaffffaaaaffffaaaacccccccc88888888cccccccc88888888
  | 1, 7 => 0xfffffffffff0fff0ff00ff00ff00ff00bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff3333333333333333ffffccccffffccccffffccccffffcccc333333333333333333333333ffffffff00000000000000003333333333333333
  | 1, 8 => 0xffffffff000000003333333300000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffccffcc00000000
  | 1, 9 => 0xfffffffff0f0f0f0ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ff00ff55ff00ff55ff00ff55ff00ff55fffffffffffff0f00000000000000000cccccccccc00cc00cccccccccc00cc00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 10 => 0xffccffccff00ff00cccccccc0000000000ff00aa00ff00aa00ff00aa00ff00aafffffffff0f0f0f0ffffffff00000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0ffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000cccccccc0c0c0c0ccccccccc0c0c0c0cfcfcfcfcfcfcfcfccccccccccccccccc
  | 1, 11 => 0xffffaaaaffffaaaa0000000000000000cccccccccccc0000cccccccccccc000000000000ffffffff00000000ccccccccccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccffffffffccccccccffffffffccccccccffccffccffccffcccccccccccccccccc03030303030303033333333333333333
  | 1, 12 => 0xffccffccff00ff00ffccffccff00ff00cc00cc0000000000cc00cc0000000000cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000aaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505
  | 1, 13 => 0xcccccccc00000000cccccccccccccccc05050505555555550505050555555555aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333c8c8c8c888888888c8c8c8c888888888ffffccccffffcccc0000000000000000
  | 1, 14 => 0xffffffffffffffffffffffffccccccccccccccccc0c0c0c0cccccccc00000000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc01111111111111111111111111111111155555555505050505555555550505050ccccccccccccccccccc0ccc0ccc0ccc0
  | 1, 15 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0fffffafafffffafafffffafafffffafaffffffff333333333333333333333333ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f3f3f3f3f3f3f3f33333333333333333ccccccccccccccccccccccccc0c0c0c0
  | 2, 0 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ffffffffcc00cc00ffffffffcc00cc000303030303030303030303030303030311111111111111113333333333333333ffffffff00000000aaaaaaaa00000000ffffffffffffffffcccccccc8888888855555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 1 => 0xffffffffffffffffccccccccc0c0c0c0c8c8c8c800000000c8c8c8c800000000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0000000000f0f0f0f0f0f0f0f0f0f0f0f3333333333ff33ff3333333333ff33ffffffffffffffaaaaffffffffffffaaaaff00ff00ff00ffffff00ff00ff00ffffeeeeeeeeeeeeeeeecccccccccccccccc
  | 2, 2 => 0xffff0000ffff0000ffffff000000ffff0000ff000000ffff0000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffccccffff0000ffff0000ffff0000cccccccc88008800cccccccc88008800ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 3 => 0x3333333333333333ffffffffffffffff00000000ffffffff0000000000000000fcfcfcfc00000000cccccccc000000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaaffffffff00000000ffffffffffffffffccffccffccffccffcccccccccccccccc00000000555555555555555555555555
  | 2, 4 => 0xfafafafafafaaaaafafafafafafaaaaac8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0cc00cc00cc00cc00ccccccccccccccccafafafafafafafafaaaaaaaaaaaaaaaaeeeeeeee00000000cccccccc00000000fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00cccccccccccccccccccccccc88888888
  | 2, 5 => 0x333333333333ffff333333333333ffffeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeeeeeeeee0000000000000000ffffa8a8ffffa8a8ffffa8a8ffffa8a8000f000f000f000f00ff00ff00ff00ffff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 2, 6 => 0xcccccccccccccc00cccccccccccccc00ffff8888ffff0000ffff8888ffff0000ffffaaaaffffa0a0ffffaaaaffffa0a0ccc0ccc000000000ccc0ccc000000000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffeeeeeeeeeeeeeeeeffffaaaaf0f0a0a0ffffaaaaf0f0a0a0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 2, 7 => 0x8888888888888888cccccccccccccccc0000ffff0000ffff0000ff000000ff00fcfcfcfccccccccccccccccccccccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa88888888000000008888888800000000
  | 2, 8 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffccc0ccc0ccc0ccc0ffffffff33333333ffffffff33333333c0c0c0c000000000c0c0c0c0000000000000fff00000fff00000fff00000fff0ffffccccffff0000ffffccccffff0000ffff00ffffff0000ffff00ffffff00003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 2, 9 => 0xfffff0f0fffff0f0fffff0f0fffff0f00000000000000000cccccccc00000000ffffffffff00ff000000000000000000ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0ccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 2, 10 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffffffffffffcccccccccc00cc0000330033003300333333333333333333afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffcfcfffffcfcccccccccccccccccfffcfffcfffcfffcccccccccccccccccff00ff00ff00ff00cc00cc00cc00cc00
  | 2, 11 => 0xffffffff00000000ff00ff0000000000ffc0ffc0ffc0ffc0ff00ff00ff00ff00fffffffffcfcfcfccccccccccccccccc37373737373737373737373737373737ddddddddddddddddccccccccccccccccffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaffefefefefefefefecccccccccccccccc
  | 2, 12 => 0xffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaafff0aaa0fff0aaa0fff0aaa0fff0aaa0f0f0f0f0f0f0f0f0f000f000f000f000
  | 2, 13 => 0xaaaaaaaa00000000aaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffcccccccc0000000000000000cccccccc88888888cccccccc0000000000000000000000003333333300000000fff0fff0ff00ff00ff00ff00ff00ff00ff000f00ff000f00ff000f00ff000f00
  | 2, 14 => 0xffffffffffffffff33333333ffffffffffffffff00000000ffffffff33333333fffffafaffffaaaafffffafaffffaaaa00330033003300330033003300330033ffffffffa0a0a0a0ffffffffa0a0a0a0ffccffcc00000000cccccccc00000000fffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 15 => 0xccccccccccc0ccc0ccccccccccc0ccc0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeacccccccccfcfcfcfcccccccccfcfcfcfffffffffc0c0c0c0ffffffffc0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffffffccccffffcccc3333333377777777333333337777777732323232323232323232323232323232
  | 3, 0 => 0xffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555ffffffffffffffff00000000ffffffffccccccccc8c8c8c8ccccccccc8c8c8c8bbbbbbbbbbbbbbbb3333333333333333cccccccc00000000000000000000000000000000ccccccccccccccccccccccccffff000fffff000fffff000fffff000f
  | 3, 1 => 0xffffffff00000000fafafafa00000000ffffaaaaffffaaaaffffaa00ffffaa00ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffffffccffcccccccccccccccccccccccccccc88cc88cccccccccc88cc88ffffffffeeeeeeeecccccccccccccccc
  | 3, 2 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffc0c0c0c0c0c0c0c0fff0fff0fff0fff0000000000000000000000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000ffffaaaa00000000ffffaaaa00000000ff00ff33ff00ff33ff00ff33ff00ff33000f000f000f000f000f000f000f000f
  | 3, 3 => 0x333333333f3f3f3f333333333f3f3f3fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000fafafafa00000000fafafafa00000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 3, 4 => 0xff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c033333333222222223333333322222222ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccfffffffffffffcfcfcfc0000000000000000ffffffffffffffffffccffccffccffcc
  | 3, 5 => 0xf0f0f0fffffffff0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffcccccccc80808080cccccccc8080808054545454545454545454545454545454cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ffffffffffffffff3333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 3, 6 => 0xff00ff0000000000ff00ffabababababababababababababababab00ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ccccccccccccccccfffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000cccccccccccc0000
  | 3, 7 => 0x333f333f333f333f333f333f333f333f33303330333033303330333033303330aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffffffc8c8c8c8c8c8c8c8cccccccccccccccccccccccccccc0000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a00000000333333333333333333333333ffffffffccccccccffffffff00000000
  | 3, 8 => 0x33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffffffffaaaaaaaa000000000000000033333333333333330000000000000000cccfcccfcccfcccfcccfcccfcccfcccf000000000f0f0f0fffffffffffffffff0c0c0c0c0c0c0c0ccccccccccccccccc
  | 3, 9 => 0xccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffffcccccccccccc0000ffffaaa0ffffaaa0ffffaaa0ffffaaa0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 3, 10 => 0xff00ff0000000000ff00ff00000000eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000ccccc0c0ccccc0c0ccccc0c0ccccc0c000003333000033330000333300003333ff000000ff000000ff00ff00ff00ff00ccc0ccc0cc00cc00ccc0ccc0cc00cc000000000000000000ffffffff00000000
  | 3, 11 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccceeeeeeee00000000eeeeeeee00000000
  | 3, 12 => 0xf0f00000f0f00000f0f00000f0f44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffffff3333ffff3333ffff3333ffff3333f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c055555555555555550000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 3, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccccccc0000cccc0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 3, 14 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 3, 15 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcffff0f0fffff0f0fffff0f0fffff0f0ffffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffffffff00ff0000000000
  | 4, 0 => 0xffccffccffccffccff00ff00ff00ff00ffffcccc00000000ffffcccc00000000ffccffcc00000000ffccffcc00000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaafff0fff000000000fff0fff000000000ffffffffaaaaaaaaffffffff00000000
  | 4, 1 => 0xfafafafafafafafa0000000000000000fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00cc00f000f000f000f000f000f000f000f0
  | 4, 2 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000ffffaaaaffffaaaaffff0000ffff0000ccccccccccccccccc0c0c0c0c0c0c0c050505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 4, 3 => 0xeeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000
  | 4, 4 => 0xffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0ececececececececececececececececf0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffffffffffff0000ffffffff
  | 4, 5 => 0xfffff0f0fffff0f00000000000000000ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000c0c0c0c0c0c0c0c00000000000000000fffffffffcfcfcfcfffffffffcfcfcfccccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0
  | 4, 6 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c130481150001003c090380b50340c00c090040b600007028090140050000400c060140850000700c060140050000400c02004005
  | 6, 0, 0 => 0x400c2809c0004580001003024260000b600004094090382402d8000540400c0900023600022040030240e02d800034210242007c0b60000400c090381e02d800010030381a0740b60000400c060700802d800010030240006c0b60000d010030681902d80003404024180000b60000400c170380002d800058030240e0000b600015010030240e001800010030240e0500b6
  | 6, 0, 1 => 0xd010030e839001800010030e00e0000b60000700c090380002d80001003024370d80b6000040381a0003502d8000340400c1a0d00b60000400c0901400045800010030240e0640b60003300c090380002d8000340400c320c40b60000400c300bc000b980001003038130000b60000d010030682d02d8000340400c1a0b00b60000d00c1a0ac2a02d80001029024200000b6
  | 6, 0, 2 => 0x400c090383402d80001003080001140b600015010030381a001800010030682b1100b60000400c090384302d8000100a0240e0000b60000400c28080140458000340400c421040b60000400c090382d02d80000c090382b0a80b60000d010031003f02d8000103e0240e0000b60000d010030803d02d800010030f00e0000b60000400c0e0ac3b02d800010090381d0d40b6
  | 6, 0, 3 => 0x4f01c0a02420001800010030240e0200b60000400c280700004580000c09038000a80b60000400c090380013980003410134090700b600007028090700002d80001003038000ec0b600015010030240e0758000340400c091300b60000d0104b0680002d80003404128090800b60000400c091240e02d800010030240e1204760000400c091180e001800010030240e0002e6
  | 6, 0, 4 => 0x400c0601400045800010030242015c0b60000400c090141d0458000400400c0908c0b600056010030242000180003404154200000b6000030240008c2a02d80400c091500e0000b70001501009038000d58000104b0240e0000b60000400c090381202d80001003000230ec0b60000400c0e0005302d80001003148200000b60000400c511404402d8000400400c090380b6
  | 6, 0, 5 => 0xd17c0400c1a02d8000400400c0e0680b60000400c091780002d80001003174090380b60000400c0e0743b02d80000c0e068000a80b60000d010031445002d80001003024010001160000402405000350458000340400c060140060000400c5c16c0002d8000340400c1a0ac0b60000400c0900805001800010031680e0c40b60000d0103e024201658001600400c09014006
  | 6, 0, 6 => 0x400c090ac2302d80000c6c0240e0000b60000d010031ac2b02d800010030240e1a80b60000d010030006902d800034041a01a0000b60000419c090380002d800010660240e0006560000d010031006402d80001003070130001160000d010030242018d80001062024610000b60000d0100304c1202d80000c090381d0a80b60000400c091802b02d800010030240e0ac0b6
  | 6, 0, 7 => 0x700c09014000458000540400c0e0003b60000400c090002302d800010030c0710000b6000041a0090380002d800010030240e1c00b60000400c0504c00045800010030240e0e400600010010090383502d8000340400c1a1bc0b60000400c090386e02d8000240e000350a80b60005f010030240e02d800010030240e0000b60000d010031b4010018000100e0003b0d40b6
  | 6, 0, 8 => 0xd0101a0ac3502d8000100a024050001160000400c7c0380002d80003404024200007b60000400c02070001e9800010030381a0ac0b60000d010031e405001800010030240e1e00b60000d010031dc200018001d8030240e0000b60000400c090386f02d80005410010030240e60000d01003024001d5800054030240e0002a60000d010031d00002d80001003024731c80b6
  | 6, 0, 9 => 0x400c090381d02d8000540d010030682b60340400c090048402dc00010030a00e0000b60340400c0104c0002dc000340400c2000083600010010030240504580001003024050201160000400c0e0680002d80000c09014000a81160000400c30080820b98000340400c812000b60000400c050003b045800010030247f0000b60000d010030247e0018000340400c091f40b6
  | 6, 0, 10 => 0x400c6d038001e980001c030181c0000b60000400c090388202d8000100f0240e0000b60000400c8b0680002d8000340400c8a0680b6000100103e0240e02d800010030680008c0b60000400c0908000225800220030240e0000b60000d0103e21c2002d80001003024050481160000400c060380002d8002180400c1a0000b60000400c0e0008502d800010090382b0d40b6
  | 6, 0, 11 => 0x400c0900094045800010030240e2280b60000400c090389302d800010031ac0e0000b600092010030240e02d8000400400c0e0ec0b600003038000ec2a02d800010910240e0000b600004240090380002d80001009038000d40b60000400c090388f02d8000540400c090382b6000042388d0380002d8000340400c2b14c0b60000400c090742302d800010030381a0008c6
  | 6, 0, 12 => 0x400c30070000b980001009000230d40b6
  | 7, 0, 0 => 0xd010030009b0ec0b70000d010030241c2680b7000150340400c200680070000d01003024990000b70000d01066080000ec6570000d2600400c092000b70340400c09070130000b80000d0100909c000d40b7000000540400c090380060000d0100a024200000b70000400c09038002580b70000d00c0925c1d0a80b70000d010031b4002587a7000040241c000351100b70000d25403024200000b700010010030240e0000b7
  | 7, 0, 1 => 0xd01003024a00000b70000d010911b4200007a70000d00c6c080000ec0b70000400c09038480000b70000d010030249f0000b70000d0108e234002580b70000d01003024200002e70000d24803024200780b70000d010030249e0000b70000d01003080510000b70000402420038000d40b70000d0106d080000d47a70000d01003024970009d70000d01067080000ec0b70000d01003008200007a70009c0340400c091900b7
  | 7, 0, 2 => 0x400c092b0ab1100b70000d2a80400c090800b70000d010a90241c0000b700004024a8000351100b70000400c09038000d80b70000d01003168400800b70000d010030242029c0b7000a6010030c02f0000b70000d2940400c090800b70000d01003038000ec0b7000150340400c28080007000150340400ca40003b70000d010030240028c0b70000d010030a0200500b7000a2010a10241c0000b70000d01009000960d40b7
  | 7, 0, 3 => 0xd01003024202d00b70000d01003024b30000b70000d0400400c0926c0b70000400c97038000ec0b70000d01003024b20000b70000d010030241a0ac0b70000d2c40700c090800b7000150340400c090801d70000d01003024b00740b70000d01003024af0000b70000d00c002583b0a80b70000d2b803024200000b700004198030240e0000b70000d01003024002b40b70000d00c090009b0a80b70000d01091024002580b7
  | 7, 0, 4 => 0xd01003024b728c0b7000150341001003024a470000d01003024971a80b70000400c092d8001100b7000150340400c060800070000d080000ec350a80b70000d01067024970000b70000d00c09038000a80b7000b50340400c6d0800070001503403024a40002a70000d2480400c092580b70000d0400400c960ec0b70000d01003024050008c70000d01003080000ec0b70000400c090701d02c1170000d0106602497000657
  | 7, 0, 5 => 0xd00cbc104000a80b7000150340400c09000bb7000ba010030240e0000b70000d01003024002e40b70000400c09070000447a70000d010970003b0d40b70000302497038000a80b7000150348800c090800070000d010031b4200002e70004f010030a0200001170000d040040803b0d40b70000400c09000b81100b70000d00c6c024970000b7000a6010030c0200002e70000400c060700002c1170000d0400400c090380b7
  | 7, 0, 6 => 0xd010030701a0000b700015010030241c0004470000400c09038610000b70000d01003080003040b700015034100103e0242070000d17c0400c0925c0b70000d01003024970000b70000430003024970000b70000d010bf024200002e700058010030241c0000b70000d0400400cbc1040b70001001003024970380b70000d01003024200200b70000d01003024be2f40b70004f01003024200741170000d01003024730000b7
  | 7, 0, 7 => 0xd010030800014c0b70000d01003318200000b70000d01003080003140b70000400c97068001100b7000150340400c090808270000d3100302420000c370000d01003024970ac8c70000d01003024971b80b7000150340400c0909c0070000d01003024270500b70000d02497000350a80b70004f01003018200001170000d01003024c20700b70000400c5d024201100b70000400c090081c0000b70000400c200743b1100b7
  | 7, 0, 8 => 0xd010ce334000ec0b70000d01003024142580b70005813c0400c0908000700003024200742a1100b7000a600c30080000a80b70000d01068080000ec0b70000d04004330090800b70001501003024200380070000400c090802b1100b70000d01003080700ec0b70000d010030a01c0000b70000d0100302420000cb7000a2010a1024ca0000b70000d04004024970d40b70000d01003324003200b70000d010030240031c0b7
  | 7, 0, 9 => 0x15034042388d080007000000100302405000116000d501003024200001170000d01003350002580b70000400c0925c1d1100b7000d334803024200000b7000a6010030c0970000b70000d01003344000ec0b70001501003024a80004470000d01003024640740b70009c034040f8090800b7000a60400400c300800b70000d01003024d00b00b70000d010030241c0740b7000cf0340400c09080007000150340400c09000967
  | 7, 0, 10 => 0xd01003024971c00b70000d01003024dc0000b7000150340400c0936c007000150340424409080007000da01003070000ec0b7000040241c0003502c1170000d01003364000ec0b70000d01003024003600b70000d01003068000ac0b70000d01003024d70000b70000d010030181c0000b70001503404024200003570004f01003024270001170000d010092c0000d40b70000d00c09080700a80b70000d04004024203580b7
  | 7, 0, 11 => 0x150349201003024207000e40340400ce30800070000d010030806f0ec0b70001503410010030803b70000d01003024e20000b70004f0100302400258117000a6010030240e0000b70000d01003024a80740b70000d01003384090800b70000d01003080313800b70000d01068024970000b70000d0103e0242002cdf70000d01003378000ec0b70000400c09080003740b70001503403080000ec2a70000d220030241c0000b7
  | 7, 0, 12 => 0xd01003024003a80b70000d01003174093a40b70004f01009080000d41170000d0100302497000e870000400c002583b1100b70000d010e7024e60000b70000419c09080001100b7000da00c09070000a80b70000d040040f8090700b70000d01003080780ec0b70000d01003024e50000b70000400c090009b1100b70000d01003024960780b7000150340400c970003b70000419809080001106570009c01003024722580b7
  | 7, 0, 13 => 0x1503403024970002a70000d01003340000ec0b700004080000ec351100b70000d01003024ef0000b70000d01003024710000b70000d01003024203b80b70000400c09038001100b70000d00c090806f0a80b70001501003024a40004470000d01009080350780b70000d01c03024200740b7000ed0340400c09080ec7000031b009080001100b70000d010030241c2080b7000da0400400c090700b70000d01003024eb0000b7
  | 7, 0, 14 => 0xd01003024f30000b70000400c09038410000b70000d01003024ca0740b70000d01003024971bc0b70001503410010030249770000d01c03018200000b70000d01025024242580b700003024002582a1100b70000d00c09080780a80b70000d01003024ab3c80b70000d01003024203c40b70000400c090381c0000b70000d01003024970008c70000d010030242b2e00b70000d010031b41c0007a70000d01003024f00000b7
  | 7, 0, 15 => 0xd01003024a40740b70000d0108e2341c0000b70000d01003024003e40b70000d00c09340000a80b700009080000d42a1100b70000d01003024f80000b70000d01003024dc1c00b70000d01003024971e00b70000d01003024050740b7000f7010030240e0000b70000d01003024f60000b70001001003024961100b70000400cbc104001100b70000d01009080003d46570000400c09080001100b70000d0100302420000f47
  | 7, 1, 0 => 0x150340400c090801470340400cff0800002c7a80000d0400400c090805970000402497000351100b70000d010910241c0000b70000d0100325c1a0ac0b70000d3f80400c400800b70000d01009190000d40b70000d01003024003f40b70000d0400400c093400b70001001009080351100b70000d0400400c090fc0b7000fc010030241c0000b70000d010033ec003e80b70000d01009070000d40b7000a2010a1080000ec0b7
  | 7, 1, 1 => 0xd010030242f0740b70000d010031f0970000b70000d01003024004100b70009c010030242040c0b70000400ca10240e0000b70000400c09038000ac0b70000400c09080050001170000d2480400c090700b70000d0400400c1c0ec0b70000d0100302420120df70000d01003025020000b700015010030241c0001170000d00c1c0003b0a80b70000d01003024204040b7000150340400c092c00070000d01003024204000b7
  | 7, 1, 2 => 0x22010030240e0000b70000d010030240042c0b70010a034040f8090800b70000d01109024200000b70004f0100302420050117000150340400c094200070000400c09080701100b7000c4010030240e0000b70000d0100a024200740b70000d0400400c810800b70000d01c03024002580b70000d01003025070000b700106010030241c0000b7000a2010a1024970000b70000d010092a0000d40b70000d01003104004140b7
  | 7, 1, 3 => 0xd010030250f0000b70000400c6d0240e0000b70000d010030250e0000b70001501003080000ec4470000d0100a018200000b70000d010030241c4340b70000d01003080004300b70000d010910242007c0b70000400c090140e0000b70000d01c09080000d40b7000150340400c090801e70000433809334001100b70000001003038000ec0b6000152700400c09080727000041a009080001100b70009c01003024b01c80b7
  | 7, 1, 4 => 0x400c09364001100b70000d01003024320000b70000000c09038000a80b600004238030240e0000b70000d01009328000d40b70000400c092a0501100b70000d44c030241c0000b70000d01003025120000b70000d010030241d28c0b70000d01003024e90000b70000d01009074960d40b70000d01003024a00740b70000d01003025110000b70000d01003024002e00b70000d01003024200742e70000d01003024204400b7
  | 7, 1, 5 => 0xd01009290000d40b70000d01003025150000b70000d010030242f2080b70000d010030240e0ac0b70000d010030241c0500b70000400c09378001100b70000d0100302420450477000150340409409080247000000400400c090380b60000d0103e024400800b70000d00c20068000a80b70001500c09080000a84470000d01003018a00000b70000d01009014000d40b70000400c090380002c4770000d01003018200002e7
  | 7, 1, 6 => 0x1501003024970004470000d0103e024002580b70000d01009464000d40b70000d01003024204600b70000d00c090800045c0b7000150340400c091900070000400c090806f1100b70000d0400400c200680b7000150400400c090804470000400c09038000900b70000400c090009b02c1170000345809080001100b70000d01003174090800b70000d010030801d0ec0b7000150340400c090700070000d010030c0200002e7
  | 7, 1, 7 => 0x11f0340400c0925c0070000d22003080000ec0b70000d010030a0970000b70000d01003024010000b70000d0400400c280800b70000400c090700002d1e70000400c090380002c1170000d010030251d0000b70000d01009080004700b70000d0100346c090800b70000400c0925c0e0ac0b70000400c09080781100b70000d00c28080000a80b70011a0540400c090700070000d010e7024cd0000b70000d0100325c1a0000b7
  | 7, 1, 8 => 0x9c010030241c1c80b70000d0100925c2b0d40b70000d00c06080000a80b70000d01003025220000b70000d01003025210000b70000d01003024970740b70004f010030241c000117000150340400c092a00070000d010090bc000d40b70000d01003025200000b70000d01003024202082e70000400c09340001100b70000d01003000bb0ec0b70000d0100a024002580b70000400c090009b28c0b70000d010033341a0000b7
  | 7, 1, 9 => 0x400ca8144001100b70000d00c09000bb0a80b70000d0100309c000ec0b70000d01003018970000b70000d01003081240ec0b70000d01003024002582e70000d01003025230000b70000400c1c0003b1100b70000d0400400c060800b70000d040040f8200ec0b70000400c092800e0000b70000d01003018200200b70000d01003108090800b70000d010030241c0780b7000a601003174300800b70000d0100325c002140b7
  | 7, 1, 10 => 0xd0112a024004a40b70000d01009280000d40b7000150340400c090749670000400c20038000ec0b70000d01009080000d42e70000d010034a0410000b70000700c090700002c1170000d0400400c092ec0b70000d22003024970000b70000d01003024640c40b70000d0100349c090800b7000150340700c090800070000d01003025260000b70000d01003080820ec0b70000d01003024482584770000d01003025250000b7
  | 7, 1, 11 => 0x150340400c090140070000d01003024004bc0b700010010030241c1100b70000d00c09080820a80b70000d010030252e0000b70000d00c0909c000a80b70000d01003024970012d70000d01003000960ec0b7000150340400c093280070000d01003024002e08c70000d010250241c0900b70000d010030240026c0b7000030241c0002a1100b70000d01009000a30d40b70000d4b00400c090800b70000d01009080004ac0b7
  | 7, 1, 12 => 0xd01003024972080b70000d01003024dc0740b70000d24421024200000b70000d010200003b0d40b70000302420038000a80b70000d00c6d080000a87a70000d010030240e0000b7000150340400c0929000700133010030240e0000b70000d0400400c0909c0b70000400c094c80e0000b70000d4c40400c090800b70000d040040f80925c0b70001503404024200743570000400ca80003b1100b70000d01003025300000b7
  | 7, 1, 13 => 0xd0100325c1a0008c70000d17c0400c090800b70000430003024200000b700003024a80002a1100b70000d4d40400c090800b70000d01003024082580b70000d010031e41c0000b70000400c0925c0e0000b70000400c092340e0000b70000d010031b4970007a70000d01003025340000b70001001003024200380b70000d01091080000ec0b70000d01003070130000b70000d0400400c6d0807a70004f01c0302420000117
  | 7, 1, 14 => 0xd0108e234970000b70000d24409080000a80b7000150340400c090bc0070000d01003025370000b70000d01009080080d40b70000d22003024dc0000b70000400c20068001100b70000d4d8030241c0000b700004348030241c0000b70000400c090380002c6570000d01003024201b80b70001001003024a81100b70000d2480400c200ec0b700015034040f8090800070000400c09180970000b70000d010032f0410000b7
  | 7, 1, 15 => 0xd01003025394e00b70000d01091024970000b70000d010cc024200000b70000400c28080001100b7000a2010030240e0000b70000d01003024970748c7000150340402809080007000000340400c1a0ac0b60000d01c030241c0000b70000d04004244090800b70000d0100925c000d40b70000d010030249723c0b70000d010031f0002e00b70340400c09080010000b8000150340400c0925c2b70000400c09038cd0000b7
  | 7, 2, 0 => 0xd00c09080004f80b70000d2480400c0925c0b70000400c090381a0000b70000d0400400c970ec0b70000d010030253d0000b70000d010034f0200000b70000400c090801d1100b7000a6010030c0200000b70008601003024970000b70000d01003024200e40070000d010030253b0000b70000400c09080004e811700004028090700002c1170000d01003024202dc0b70000d00c970003b0a80b70000d01003118200007a7
  | 7, 2, 1 => 0xd010033500028c0b70000400c090380002c8c70000d010031ac970000b70000d010bf024200000b70000d010030253f0000b70009c010030240e0000b70000400c06080001100b70000400c09038000d40b70000d010090701d0d40b7000150340400c09000a370000d010030240008c0b7000150340402400258357000150340400c09280007000d5010030c0200000b70000d0103e024200780b70000d01009080003580b7
  | 7, 2, 2 => 0xd01009370000d40b70000d01003024d10000b70000400c8b024970000b70000d0104d0241c0000b70000d0108e234dc0000b70000d01003014130000b7000150340400c200003b70000400c09000bb1100b70000d01003024972280b70000d010032c0000ec0b70000d01003080140ec0b70000d010030249724c0b70000400c0925c0008c0b70008800c09080001100b70000d01067024de0000b70004f0100a02420000117
  | 7, 2, 3 => 0xd01003025460000b70000d00c6c024201e00b7000da010030241c0000b700145010030240028c0b70000d01003068002e00b70004f01003024a00001170000d010030e9440000b7000100103e024201100b70000d00c090800050c0b70000d5081000c090800b70000d50403024200000b70000d01003024a81400b70000d010032f0005000b70000d0103e0241c0000b700004338030240e0000b70000400c1c0003b02c117
  | 7, 2, 4 => 0xd01003520200000b70000d010032f0411bc0b70000400c6d080001107a70000d0100a0241c0000b70000d0400400c092c00b70000400c090dc0e0000b7000030241c0002a02c117000150340400c090800870000d01003340410000b70000400c09080821100b70000400c090c00e0000b70000400c0925c0e0008c70000d01147024cd0000b70000d00c092c0000a80b70000d00c09080140a80b70000400c0909c001100b7
  | 7, 2, 5 => 0xd010030803b0780b70000400c09000961100b70000d05803024970000b70000d2c40400c090800b70009c01003080720ec0b700010010030241c02c1170000d01066024200014d70000d0114c024200000b70000d010030254b0000b70000d010030254a0000b7000150340400c0925c0070004f01003080000ec1170000400c090700802c1170000400c09524001100b70000d01003024970500b70000d01003420000ec0b7
  | 7, 2, 6 => 0xd01003024005540b70000d010030241c1204770000d010030815454c0b70000d010030243f0000b70000d01003025520000b7000042388d080001100b70000d01003025510000b70000d01003168312580b70000d010035401a0000b70000d010030241c0002e700000010030240e0ac0b60014f010030240e0000b70000d010030254e0000b70000d0100925c000d48c70000d010030241d2e00b70000d0100305c970000b7
  | 7, 2, 7 => 0x3080000ec2a1100b70000d01003024202680b70004f0400400c090801170000d2386c024200000b7000150340400c090701d70000424409080001100b70000d0400400c094200b70004f01003024200201170000d2b8030241c0000b70000d01003024200005970009c00c09080720a80b70004f00c09080000a81170000d01003024d00000b70000402420000351100b70000d00c09420000a80b70000d010030801a0ac0b7
  | 7, 2, 8 => 0xd01003024970780b700010010030803b1100b70000d010030255b0000b70000d010031f0200000b70000d0100325c1a0740b70000d56803024200000b70009c01003024971c80b70000d01003070000ec0b70000d01003025392ac0b70000d01003024205640b70000d01003025580000b70000d01003025572ac0b7000a601003008200000b70004f01003024970001170000d01025080240ec0b70000d01003025560000b7
  | 7, 2, 9 => 0xd00c09190000a80b7000a20115f024200000b70000d0115e024200000b7000150340400ce10242070000d01003204200000b70000d010a9024200000b7000150340400c093700070000400c09038000740b70000d01c0a024200000b70000d010030255d0002e70000400c970003b1100b70000d010032a0510000b70009201003024201100b70000d01009081000d40b70000d01003024005700b70000d01003190000ec0b7
  | 7, 2, 10 => 0x1001003024971100b70000d01003080005940b70000d0400400c091900b70000d01c03024a00000b70000d010030a0200001170000400c09038002e00b70000d01025024970900b70000d010032a0000ec0b70000d5900400c09080df70000400c300800058c0b7000150340400c0908162700003024970002a1100b70000400c5a0240e0000b70000d0116100c090800b70000d010030241c0200b70000d0108e580200000b7
  | 7, 2, 11 => 0x400c090700002d6c70000d010030241d26c0b70000d010030256b0000b700000010030240e0000b60000d01003024005a80b70000d01009000b80d40b70000d01c03080000ec0b70000d00c092a0000a80b7000150340400c093bc0070000d01169024200000b70000d010030381a0000b70000d01168080000ec0b70000d0100359c090800b70000d01003024200016670000d22066024200000b70000400c090700040c0b7
  | 7, 2, 12 => 0xd010035c41a0000b70000d01003328000ec0b70000400c09081705bc0b70000d01003024c20800b70000d01003024005b80b70000d010030801a0000b70001501003024200004470000d010030241c0480b70000400c092c0001100b70000400c09039500000b70000400c09080141100b70000d01003024200016d70000d01003174092580b70000400c970381a0000b70000d01003074960ec0b70000d0400400c092a00b7
  | 7, 2, 13 => 0xd01009334005d00b70000400c090380002c7a70000d010030242b2580b70000d0105d024200d40b700173010030241c0000b70000d010200743b0d40b70000400c0909c0002c11700015034040241c0003570000d01003014000ec0b70000d010030240e0740b7000150340400c092901d7000150340400c5a0803170000d01003024970640b70000d00c6c024200740b70000400c090800e0ac0b70000d01003025720000b7
  | 7, 2, 14 => 0xd01003024005e00b70000d00c09328000a80b70000d010030e0970000b70000d010030242f0002e70000400c0925c0e0740b70000d01c03024970000b70000d01003024005dc0b70000d01097068000d40b70017601003024970000b70000d00c09074960a80b70000d5d40400c090800b700004094030240e0000b70000d0400700c090800b70000d010030a0200000b70000d01003290000ec0b70000d01c03024200200b7
  | 7, 2, 15 => 0xd0400400c090140b70017c010030241c0000b70000d0100a024a00000b70000d010031697b0800b70000d0103e080000ec0b70000d00c09290000a80b70000d5e80400c1a0000b70000d0400400c093280b70000d02420074350a80b70000400c09420001100b70000d01003024932e00b70000d010032f01a0000b70000d00c09014000a80b70000d01003024005e40b70000d01003080002140b70000d010032f0410740b7
  | 7, 3, 0 => 0xd0100a080000ec0b700000010030240008c0b60000d60003024200000b70000d01003024002ec0b70000d010030257f0000b70000d010030f0970000b70000d010030257e2ac0b70000d0100325c2b0ec0b70000d010030bc000ec0b70000d0400400c092900b70000d0100925c1d0d40b700004188030240e0000b70000d010030257d0000b7000150340400c092b0ab70000400c090801e1100b70000d01003018200000b7
  | 7, 3, 1 => 0xd01003024204900b70000d00c0925c2b0a80b70000d0103e024970000b70000400c09070001100b7000150340400c09000b870000400c09080006151e70000409409080241100b70000d00c090bc000a80b70000d01003025840000b70000d010030240060c0b70000d01067024002580b7000a6010030c0200740b70000d01003024050018270000d0400400c870800b70000d01003025810000b70000d0106602400258657
  | 7, 3, 2 => 0xd01003080480ec477000d3010030240e0000b70000d01003000a30ec0b70000400c09038001c80b70000d010002583b0d40b70000d02809080000a80b70000d01003280000ec0b70000d010031681c0c40b70000d010090009b0d40b70000d0400400c090bc0b70000d01003080000ec2e70000d01003024970b40b70000400c09190001100b70000d01003024270000b70000d00c6c024002580b70000d01003024050480b7
  | 7, 3, 3 => 0x150340400c5d0242070000d0100a024970000b70000d01009038000d40b7000150340400c200743b70000400c09080726180b70001503404024a40003570000d010030e8410000b70000400d710240e0000b70000400c09180200000b70000d04004028090800b70000d01003025490000b70000400c090800e0000b70000d0100a024200200b70000d010031b4200007a70000d0100302497000bb70000d01003168640c40b7
  | 7, 3, 4 => 0xd0400400c090802e70000d01003024970d00b70000d22003024201c00b70000d00c09080480a84770000d01003025890000b70000400c090141c0001170000d00c09000a30a80b70000400c092a0001100b70000d01003025880000b70000d02400258350a80b70000d00c09280000a80b7000150340400c970680070000d61c0400c090800b70000d00c09080000a82e70000d01003024002580b70000d0400400c092640b7
  | 7, 3, 5 => 0xd01003024971204770000d01003024de0740b7000a6010030c0202080b70001503403024200742a70000d0400400c0928c0b70000d010030244625c0070000d01003024970002e70000d04004024960d40b7000da010030241c0740b70000d010bc104000d40b70000d0400400c092800b70000d010030258a0000b7000150340400c090802b70000400c092a01c0000b70000402497038000d40b70000d01003024a00200b7
  | 7, 3, 6 => 0xa6010030c0002580b70000d6380400c090800b70000d01003080080ec0b7000150340400c0925c1d70000400c090385b0000b70000d01003024b72580b70008601003024200000b70000700c09080001100b70017a010030240e0000b70018d03404630090800070000d0400400c092bc0b70000d010033401a0000b70000400c0962c001100b70000400cbc0240e0000b70000d01003024db0000b70000d01091024200000b7
  | 7, 3, 7 => 0xd0108d080006400b70000d01003024702580b70000d00c09080080a80b70000d01003024d00740b70000402420074351100b70000d010031ac200000b7000a601030080000d40b70000400c09014001100b7000150340400c094940070000400c09080501100b70000400d8f024200000b70000400c09328001100b70000400c090380008c0b70000400d5f0241c0000b70000d0100325c000ec0b70000400c09074961100b7
  | 7, 3, 8 => 0xd010030701d0ec0b7000150340400c002583b70000d01003024970200b70000464c03024200000b7000150340419c090800070000400c8b024200000b7000150340400c090009b700015010030240e0000b70009c6480400c090800b70000d01191024200000b70000d01003024202280b70000d01003024970004e70000d010030242024c0b70000d01068024002580b70000400c090800008c0b70000400c09290001100b7
  | 7, 3, 9 => 0x400c090bc001100b70009c01003668090800b70000d010030241c0ac0b70019901003080006600b70000d0419700c090800b70001503404080000ec357000040f809080001100b7000150340400c090380070000d44c03024200000b70000d01003081960007a700015034031b0090800070000d01066024200019570000d010030255b0740b70000400c09038000c40b70000400c092a0006500b70000d01003174090700b7
  | 7, 3, 10 => 0xd0119e080006740b7000150341001003024967000150340400cbc104007000150340400c090800070000d01003670200000b70017601003024002e00b70000d01003024b00000b70001501003024970380070000d010030242066c0b70000400c0925c2b1100b70000d50409080000d40b70000d01003024410ac0b70000d01003370000ec0b70000d00c090701d0a80b70001503403024002582a70000d0100325c0014c0b7
  | 7, 3, 11 => 0xd0100302420001a170000d01003394000ec0b70000d01003350200000b70000d01009378000d40b70000d01003024002500b70000d01003068002ac0b70000d01003024782580b70000d0100305c200000b70001503409080000d42a70000400c090700002c11700000010030381a0000b60000402809080001100b700004680030240e0000b7000da01009070000d40b70000d010030240067c0b70000d010030246f2580b7
  | 7, 3, 12 => 0x10030240e0740b60000400c09080481104770000400c09000a31100b70000402400258351100b70000d0400400c093700b70000400c09280001100b70000d68c0400c090800b70000400c09080001102e70000d01003024970016c70001503404024970003570000400c20144001100b70000d01003025a20000b70000d0104b024970000b70000d010031b4d00007a70000d00c09370000a80b7000150341001009080357
  | 7, 3, 13 => 0xd010030246402c4770000400c200003b1100b70000400c092cc001100b70000d010670241c0000b70000d01009340000d40b70000d010030801a0740b7000150100302420074447000152980400c300800070000d01003024006900b70000d010660241c000657000150340400c094ec0070004f01003024200001170000d0100325c000ec8c70000400c090700028c0b70000400c0925c003740b70000400c092801c0000b7
  | 7, 3, 14 => 0x150340400c094fc0070000d01003025ab0000b70000d0101c0003b0d40b70000d01003024006a80b70000d010031b4090140070000d00c0925c000a88c70000d01003024006a40b7000150340400c090807070000d010030a0200740b70000d01003024206a00b7000a2010a1024002580b70000d00c6c0241c0000b70000d010090800069c0b70000d01091024d00000b70000d01003080006987a70000d01003025a50000b7
  | 7, 3, 15 => 0x400c09038000ec0b70000400c09080081100b70000400c09070006d00b7001b30340400c092900070000400db2080006c40b70000d010cc024200780b70000d01003025b00000b7000a601003080006bc0b70000d01003024002ecb870004f010030240e0000b70000d01003024206b80b70000d0400400c0925c8c70001503404338093340070000d01003025ad0000b700015034041a0090800070000d01003024206b00b7
  | 7, 4, 0 => 0xd22003024200740b70000d010032b0ab0ec0b70000d01003168970c40b70000428409080006dc0b70000d040040241c0d40b70000d01003024206d80b7000153680400c09070007000150340400c093640070000400c090140002c1170011a010030241c0000b70000400c0925c001100b70000d01009080006d40b70000d01003018200740b70000d0241c000350a80b70000d01003024640000b70000d00c5a080310a80b7
  | 7, 4, 1 => 0xd010030255d0000b70000d010030a0270000b70000d01003024a80000b70000d01003024006e40b70000400c200381a0000b70000d01003018200007a7000150340400c090806f70000400c09038002ac0b70000d01003024050001170000d010031e4200000b70000d010030241d2ec0b7001b8010030241c0000b70000d01003080130000b7000150340400c093780070010a6480400c090800b70340400c090041c0000b8
  | 7, 4, 2 => 0x17601003024200000b70000400c09081bd1100b70000d01003000b80ec0b70000001009038000d40b60000d01003025bc0000b70000d01003024270740b7000150340400c095380070000d01003025bb0000b70000d010030803b6e80b70000d00c092b0ab0a80b70000400c090701d1100b7000a6010030c01c0000b70000d01003068002580b70001501003024002584470000d010030241c0e4007000150340400c09080787
  | 7, 4, 3 => 0xd010030241d2580b70000d01003025c00000b70000400c09370001100b70000d010680241c0000b70000d010030e0200000b70000400c090800e0740b70000d010030241c1c00b70000d010031b4200747a70000d01c03024200000b70000d01003024006fc0b70000d010030a0002580b7000150340400c093400070000d010030258b0000b70000d01020068000d40b70001501009080000d44470000d01003024006f80b7
  | 7, 4, 4 => 0xda010030240026c0b70000d5081000c090700b70000d01003018002580b70001528804284090800070000d01003024050000b70000d0400400c092e00b70000400c092a01d1100b70000d01003024ca0000b70000400c092b00e0000b70000d01003174200ec0b70000d01028080000d40b7000150340400c1c0003b70000d01068024410000b70000d00c09000b80a80b70000d01003025c20000b7001c10340400c09080007
  | 7, 4, 5 => 0xda010030240e0000b70000d0100308000725c870000d010030240071c0b70000d01006080000d40b70000471809080007140b70000d00c5d024200a80b70000d01003025190000b70000d00c200743b0a80b700015034030241c0002a70000d0100302420121c470000d22003024002580b70000d01003024002edc370000d01091024200740b70000d010030f0200000b70000d010030802b0ec0b70000d01003024a40000b7
  | 7, 4, 6 => 0xd00c090802b0a80b70000d01003738200000b70000d010031740925c0b70000d01003025cd0000b70000d0114c0241c0000b70000d7300400c090800b70000d0100325c1d0ec0b70000d01003025320ac0b70000400c0925c001108c70000d2e80400c1a0000b70000d0100372c410000b70000d010030241c1bc0b70000d01003024207280b70000d0100321c200000b70001503410010030241c70000d00c97068000a80b7
  | 7, 4, 7 => 0x1503404748090800070000d01003024822580b70000d010030242f0000b70000400c5c0240e0000b70000d01003024972900070000d01003080410002e70000d01003025d10000b70000d01003024ac2000b70000d011a0025500000b70011a7400400c090800070000400c0973c001100b70000d01009000bb0d40b70000d0400400c970680b70000d01003024411bc0b70000d010030241c1e00b70000d040040f8092580b7
  | 7, 4, 8 => 0x400c5a080311100b70000d01003024970ac0b7
  | 8, 0, 0 => 0xd01003168200003b02e0000340400cbc024410000b80000d010030257b0800002e0002880400c09080001100b80000d01003024200000b7120000340400c090800074c0b80000d01003024002ac9602e0003680d01003024200740b80000d010032f0090700002e0000340400c092a0200000b80000003404028090800002dc000340400c5d024200000b80000d01003024200018502e0000100302420334001100b80000d01003080000743b02e00003404024200003b0d40b8
  | 8, 0, 1 => 0xd0100302420001d702e0000340400d5f024200000b80000d0400400c090801d02e0000340400c09080006500b80000d0112a00c090009602e0000340400c09580200000b8000000340400c090804811dc000340400c09758200000b8000000340400c09000a302dc000340400c09080be0000b80000003404024002583502dc000000d01003024a00000b70000d00c09080000742a02e0000000d01003024200002e70000d01003025d50800002e0000340400c09081d40000b8
  | 8, 0, 2 => 0x150340400c090700002e0000340476803024200000b8000000340400c200003b02dc000340400c09080ca0000b80000400c09080001100b23200d01003284090800002c7a90009c01003024200004402e0000340316809080000a80b8000000540d0100302420075c000340400c090801d2580b80000d01003025390800002e0000100302420000351100b80000d01003024970001d02e0000340400dd9024200000b80000d01003025570800002e0000340400c09760200000b8
  | 8, 0, 3 => 0xd0100302420001dc02e000010ce00c09080001100b8001db0340400c090800002e0000340400c09080005000b80000d01003024201201d02e0004280d0400400c090800b80000d01003024202900002e0000340400c6d024200000b80000d0100302497000b802e0000340400c09070000c40b8000a601003024300800002e0000340400c5a024970000b80000d01003024ac0009602e0000340400c09080050000b80000d01003024205500002e0000341001003168090800b8
  | 8, 0, 4 => 0x400c090c0200004402e0000544f0340400c090800080000d01003024200011402e0000000d01003024200200b70004f0340400c090801402e0000340400ddf024200000b80000d0102500c200003b02e0000340419803024200740b80000d010030241c0013802e0000340400c200003b02c7a80000d7780400c090800002e0000340400c09000bb2580b80000d0108e00c090800002e00003404024ac080000d40b80000d01003774090800002e0006cc0d01003024200000b8
  | 8, 0, 5 => 0xd01003024200000b0460000340400c09080006180b80000d04192010030242002e0003680d01009080000d40b80000d01003024970802b02e0000342500c09080000a80b80000d0400400c091002002e00003403024200002a02c7a80000d01003024200000b30e0000340400c090802f0000b80000d01003024975400002e0000540d01003024200003b80000d01003024200000b2760000000d01003024970000b7000da0340400c090009602e0000340400c090800058c0b8
  | 8, 0, 6 => 0xd01003024200019002e000000150340400c090009670000d01003024200740b7860000540d0100302420000ab80000d0102500c0925c0002e0000340400dcb024200000b80340400c09080000900b1ea4000341001003024002580b80000d0119e00c090800002e0000340400c0925c0002c7a80000d04004094030242002e0000340400c09780200000b80000d2e80400c090801d02e0000340439c03024200000b80014f01003024200004402e00003410010030242002c7a8
  | 8, 0, 7 => 0xd01003025e20800002e0002880d01066024200000b80000d01003024480009602e0000540d01003024a40000b80000d0100302420000a302e0003900d01003024200000b8000000540d01009080000d5c000340402420000960d40b80000d01003024a00800002e0000340423803024201c00b80000d01003024205c00002e0000341001009080000d40b80000d01003024200019802e0006640d01003080000ec0b80000d01066024200000b1960000000d010030241c0740b7
  | 8, 0, 8 => 0x400c5a024200004402e0000340419809080000d40b80000d010030241c0003b02e00003542010030241c0000b8000150340400c092b02000200013c0d010030241c0000b80000d01009080480003502e0000340400c09081960000b800015035d0010030242000200001003024200001d1100b80000d0106600c090009602e0000341001003024202000b8000d30340400c200003b02e0000340400c20000720ec0b8000000340400c093700002dc00035e301003024002580b8
  | 8, 0, 9 => 0x11a0340400c090800002e0000000d01003024970008c7000d30340400c0925c0002e000034ba01003024002580b80000d01003174090c02002e0000340400c0925c001c80b80000d0400400c090807202e000035e501003024200000b8001e40540d01003024200020000340400c09080006d00b80000d5900400c090800002e0000100302420000445bc0b80000d01003024970380002e0000340400c094c8200000b80000d00c09080001c82a02e0000340400c095f8200000b8
  | 8, 0, 10 => 0xa60340400c300800002e000034032f009080000a80b8000ed0540d01003024200020000000d01009070000d40b7000000340400c5a0803102dc00034ba01009080000d40b80000d0100302441000ab02e0006e00d01003024200000b80000001003024200004402dc000340400d71024970000b80000d010030241c000ab02e0000340400c0925c200000b8000a60340400c090801d02e000054da0340400c090800080000d010032f0200003b02e0000340400c090801d7980b8
  | 8, 0, 11 => 0xd01003024201041d02e0000540d01003080000ec0b80009c0340400c090802402e0000357a01003024970000b80000d0100302420001e702e0000340400cbc024970000b80000409403024200004402e0000340400c09080006980b8000a20340400c090800002e0000340400c090801c0740b80000400c09080001100b1ea00003410010032f0090800b8000150340400c090800025a0000540d01003024e3080008000150341001003024200020000340400c090801d1100b8
  | 8, 0, 12 => 0xd01003024200000b7b20000540d00c09080000a80b80009c0340400c090800002e0000340400c097ac200000b80000d01003024207a80002e0000340400c09080dc0000b8000a60340400c090808202e0000000d01003024ac2ac0b7000150340400c0908048002000034047a403024200000b80000d01003024200000b3a20000340400c20000310ec0b80000d01003024200680002e0000340400c092b01c0000b80000d3f810010030242002e000034047a003024200000b8
  | 8, 0, 13 => 0x1ee0340400c090800002e0000540d01003024970000b8000da0340400c090700002e0002980d01003024002580b80000d01003024200013a02e0000340400cc9080000ec0b80001503410010030242002e0007b40d01003024200000b80000d00c09080000c42a02e0000341001003024200780b8000d3034c400c090800002e0000340424403024200000b80000d01003024200000b2320000340400c09071440000b8000150340419803024200020000340400c090a0200000b8
  | 8, 0, 14 => 0xd0100302420001f402e0000340400c0925c200008c800015034ba01003024200020000340400c200003b3200b80000d7cc0400c090800002e0007c80d01003024200000b80000d01003024207c40002e0000340400df0024200000b8000a603404024200003502e0000340400c06024200000b80000d0100302420001ef02e0000340400c090800002cdf80000d01003024970003102e0000000d01003024002e00b70000d010ce00c090800002e0000341001003024200c40b8
  | 8, 0, 15 => 0xd011a000c0925c0002e0000340402420000351100b80000d01003024410009602e0000340451c03024200000b8000000340400c5d0242002dc000000d010030801d0ec0b70000d01003024201203102e000000150340400c090700070000d010030241c0009602e00034c0400c09080001100b80000400c09080001c84402e0006340d01003024200000b80000d0400400c090700002e000034c401003024200740b80000d01003024002584402e0000340400c090c0200000b8
  | 8, 1, 0 => 0xd010037e0090800002e00003404198030241c0000b80000d010031b409080001ea0000340400c3a0241c0000b8001f70340400c090800002e0000340402420104000d40b80000003403024200742a02dc000340423803024200740b8001f60340400c090800002e0000340400c09070480000b80000d0100302420000e002e0000000d01003024200ac0b70000d010090801c0003502e0000340400df5024200000b80000d010031b4090801d02e0000000d0100325c1a0000b7
  | 8, 1, 1 => 0xd3100400c090009602e000034ba010030241c0000b80000d010030241c0000b60a00013c0d00c09080000a80b80000d01003024200740b0460000340400c092f8002580b80000d0108e0248d0800002e0000340400c090800002d4d80000d01003024ac080ab02e0000348e22003024200000b80000d01003284090009602e0000340400c5a0242002c4780004f0340400c200003b02e000010032f009080001100b8000000340400c0925c1d02dc002880d010a1024200000b8
  | 8, 1, 2 => 0xd0100302420000b802e00003404024200003575c0b80000d0100302420000111ea0000340400c5a024200000b80004f0340400c0925c0002e000034ba01003024410000b8000000340400c002583b02dc000000d01067024200000b70000d01003080002ac3b02e0000354f0108e00c200000b8000000340400c090009b02dc00054a60340400c090800080004f03410010030242002e0000340400c060800002c1180000d00c09080000ec2a02e0000000d0106602420000657
  | 8, 1, 3 => 0xd01003080410000b1ea0000340302420000ab0a80b8001fa0340400c090800002e0001600d01003024200000b80000003404080000ec3502dc000000d010030240e0000b70000d010037e4090800002e000000150340400c092900070000400c09080000c44402e0004280d01003024200000b80000d010031b4090009602e0000340400c0925c000ec0b80000d31004024200003502e0000340400c09080004140b80001501003024200004402e0000341001003024200ec0b8
  | 8, 1, 4 => 0x150340400c09080410020000340400c0925c002ac0b80000d7ec0400c090800002e0000000d0400400c092580b7000000340400cbc1040002dc00034100103e024200000b80000d0400400c09080ab02e0000000400c0925c0e0000b70000d01003024002580b11e0000540d01003024200700080000d0106d024200003502e00047c0d01003024200000b80000003403024002582a02dc000340423803024002580b80000d01003024020800002e0000540d0100302420000448
  | 8, 1, 5 => 0xd7f40400c090800002e0000340400c090800002c7a80000d01003024002580b0460000340400c200003b02dc880000003404024970003502dc000359201003024200000b80000d7f00400c200003b02e0000000d04004024200d40b70000d01003024400800002e0000353301003024200740b80000d010032b0200003b02e00001003024200004402d1e80000003409080000d42a02dc000340400c09000242580b80000d0108e024200003502e0000340400c970801a0000b8
  | 8, 1, 6 => 0x2000340400c090800002e0000340400c097fc200000b80000d01003024ac25c0002e0000340400d9a024200000b8000150340400ca1024200020000341001003024ac0800b80000001003024200744402dc002980d010030241c0000b8000da0340400c200003b02e0007f80d01003024200000b8000002980400c300800002dc000340400c090800002d2d80000d01009080000d40b0460000340400c09080005d00b80000d00c092b0200002a02e0000340400c0925c200740b8
  | 8, 1, 7 => 0xd01003024200000b70e0000340400c090800026c0b80000003404338093340002dc000341001003080000ec0b80000d010031b4200000b1ea0000340400c09070001100b80000d01003024202000002e0002880d01003024200740b8000d30340419c090800002e000034980400400c090800b800015034c401003024200020003680d00c09080000a80b800000034041a0090800002dc000000d01003024201c00b70000d0100302400258a302e0000340480403024200000b8
  | 8, 1, 8 => 0xd4cc0400c090009602e0000000d01003024d90000b7002040340400c090800002e00001003024200003b1100b80000d01003024200380002e0000540d0100302420290008000150340400c6d024200020000340400c09070410000b80004f01003024200004402e0003680d01003024970000b8002030340400c090800002e0003680d0400400c090800b8000000540d01003080000edc000340480803024200000b8001990340400c090800002e0000340400c20000960ec0b8
  | 8, 1, 9 => 0xd010032f0201040002e0000341001003024970000b8000150340400c090800011e00001003024970800e0000b80000d01003024a80004402e0000340400c090801d02c8c8000000340400c093780002dc000340481403024200000b8000000540d00c09080000a9c000340400d28024200000b8000150340423803024200020000340302420000960a80b80009c0340400c090801d02e0000340400c20120000ec0b8001b30540d0100302420002000000da010030241c0000b7
  | 8, 1, 10 => 0xd8180400c090800002e0000340433803024200740b8000000340400c090807802dc000100302420000ab1100b80000471803024200004402e0000540d0100302420000248000fc0340400c090800002e0002700d01003168090800b8000000540d0100302497001c000340400c0925c002580b80000d010030248d0009602e0000340400d71024200000b8000000340400c090806f02dc000001503410010030242070000d0106600c200003b02e0000341001003024202580b8
  | 8, 1, 11 => 0xd04004198030242002e0000340400c09080008200b80000d0120700c090800002e0000340400c090c0200740b8000000340400c093400002dc000000402420000351100b70000d01003024971200002e0000340400c09334002580b80000d19803024200002a02e0000540d01003024200001180000d0400400c090804802e0000340402497080000d40b80000d01003024002580b1960000340400ca10241c0000b80000d00c09080480002a02e0000000400c09000961100b7
  | 8, 1, 12 => 0xd01003024050700002e000034fe01003024200000b8000000340400c1c0003b02dc000540d0100363009080008001060340400c090800002e00034ca201003024200000b80020a0340400c090800002e0000340400c09080008240b80000d0100a00c090800002e0000340419803024970000b80000d3100400c090700002e0000357a01003024200000b8000a20340400c090009602e0000340400c094e41c0000b80000d2e80400c200003b02e0000340400cbc024200000b8
  | 8, 1, 13 => 0xd0108e00c090700002e0000340433809080cd0000b80009c0340400c090009602e0000360d01003024200000b80000d01003830090800002e0000340400c09070e60000b80000d01003024002583502e0000360b01003024200000b8000a60340400c090bc0002e000000a2010a1024200000b70000d010031b4090700002e00001003024ac080001100b80000d53c0400c090801d02e0002880d01009080000d40b8000e40540d01003024200020000340400c093400002c7a8
  | 8, 1, 14 => 0xd8400400c090800002e0003680400c09080001100b80000d01003024200000b83e00003404024200003502dec80000d010030241c0002402e0002700d01009080000d40b80000d0100302400258bd02e0008380d01003024200000b80000003410010030241c02dc000540d01003024200000b80000d0100302420001b702e0000340400c090700002c4780000d01003024200001e02e000034ba01003024970000b80000d01003024002580b2320000000d00c09070000a80b7
  | 8, 1, 15 => 0x400c090380002d8000540d010030248d0800080011a0540d01003024200020008440d01003024200000b80000d01003024300009602e0000340439c030241c0000b80000d010ce024200003502e0000340400c090700002c1180000d01003024203780002e00034c0d01003024de0000b8000a60340400c09080000ba0000540d4cc0400c09080008000da01003024200700002e0000340400c09364200000b80000d010ce00c090009602e00003404024200003502c8c8
  | 8, 2, 0 => 0xd8500400c090800002e0000340400c09082130000b8000150340400c09080001960000340402430080000d40b8000a60340400c200003b02e0000000d010030801a0000b7000000540400c0908000111c000340468003024200000b80000400c09080002584402e0000340400c09080008480b80000d01003168090801d02e0000340400c090800002d1e80004f01003024200000b0460000400400c09080001100b80000d01003024c90800002e0000540d0100302497080008
  | 8, 2, 1 => 0xd01003080000ec4402e000054a20340400c090800080000d010032f0090806f02e0002980d00c09080000a80b80000400c09080480004402e0000340400c09854200000b80000d0100302420000c802e0000340400c090800002d958000000340400c280800002dc002700d01003024201c80b80000d01003024d00800002e0000540d0100302420334008001450340400c090800002e0000100302420000446c40b80004f0340400c09080000460000354f01003024002580b8
  | 8, 2, 2 => 0xd01003024208640002e00003403024200002a1100b80000d01003024200021802e0000340400c09082170000b8000000340400c060800002dc000340700c090800002c1180000d01003080410003b02e000034ba010ce00c090000b80000d010033ec090800002e0002980d01003024970000b80000d8580400c090800002e0002980d0400400c090800b80000419803024200004402e0000340400c20070000ec0b80000d53c04024200003502e0000000d01003024200740b7
  | 8, 2, 3 => 0xd00c09080410002a02e0000340400c0925c001100b8000000340400c09000bb02dc000540d01003024200008c80000d0400400c090804402e0000540d0100302420000ec80000d8680400c090800002e0000340400c090001d2580b80000d00c090801c0002a02e0000340400c20001c90ec0b80000400db2024200004402e0000549c0340400c090800080009c0340400c092c00002e00003533010030241c0000b80000d01003024200740b1ea0000540d0100302420000358
  | 8, 2, 4 => 0x10030241c0004402dc000340400c300800002c7a80000d01003024200003b02e0000540d010ce00c0908000800000034100103e0242002dc000341001003024201040b80000d01003168090009602e0000361c01003024200000b80000d0100302420000f502e0000340400c090800086c0b80000d5080400c090800002e0000340400c0925c1c0000b80000d010030248d0700002e0002e80400c09080001100b80004f0340400c090800002e0000341001003024200700b8
  | 8, 2, 5 => 0xd010d200c090800002e0000000d010031b4200007a7000150340400c090c0200020000340400c09070cd0000b80000d0105a024200003502e0000340400c09080003c80b8000000340400c090808202dc000340400c0987c200000b8000f70340400c0925c0002e0000000d01003024270000b70000d0100302420000fa02e0000340400c090700002c6580000d01003878090800002e0000340400ca1080000ec0b80000d01003024971040002e0000340400c09080008740b8
  | 8, 2, 6 => 0xd010032840925c0002e0000540d53c0400c090800080000d01003024970002b02e0000340400c09080008880b800000034042388d0800002dc000340488403024200000b80000d01003081540003b02e0000000400c092a0001100b70022001003024200004402e0000000d01003024002580b7000a20340400c090700002e000034c401003080000ec0b80000d01003024cd1040002e0000340471803024200000b80018d0540d01003024200020000000400c090800e0000b7
  | 8, 2, 7 => 0xd010030241c0000b2320000000d00c200003b0a80b70000d0108e00c200003b02e0000340409403024002580b80009c0340400c090700002e0000000d01091024200000b70000d010030241c0003502e0000340400c090009602c7a8000d30340400c090801d02e000034c40106600c090800080000d0112a00c090800002e0000340400c09080006bc0b80000d88c0400c090800002e0000000d01009080000d40b70000d0100a024200000b0460000340400c6d080000ec0b8
  | 8, 2, 8 => 0xd01091024200000b1ea00003410010031b4090800b8000a601003024200004402e0000340400c20000240ec0b80000d01003026250800002e0000340400c092b0200000b8000000340400c970003b02dc000000d2480400c090800b70000d01009080000d40b1ea0000340400c092800002c1180000d00c6d024200002a02e0000000d0400400c200ec0b70000d7400400c090800002e0000340400c090800002e2480000d3100400c0925c0002e0000340400c200003b02c478
  | 8, 2, 9 => 0xd01003024300700002e0000349801003024200000b80000d010032f0090801d02e0000340400c09081440000b80000d04004238030242002e0000340400c200003b02c1180000d0100302420000bb02e0007900d01003024200000b8000150340400c090800007600003403024200002a02c4780000d01003024200000b7220000340400c6d024970000b80000d01003898090800002e0000348e00c09080000a80b80000d7f00400c090800002e00003404338030241c0000b8
  | 8, 2, 10 => 0xd01003080000ed9802e0000340400c0925c000900b80000400c090801c0004402e0000000d0400400c0925c0b7000b50340400c090800002e0000540d0100316809080008000a20340400c093280002e0003680d01003024200000b80000d01003024970000b11e0000340400c090009602dc38002270340400c090800002e00003410010030242002c4780000d0119e00c200003b02e0000000d00c0925c000a80b70000d0108e00c0925c0002e0000100302420000447140b8
  | 8, 2, 11 => 0xd01003024200022902e00034c0d01003024002580b80000d01003024970000b0460000340400c09000722580b80000d01003024200200002e0000340400c090804802c478000ed0340400c090800002e000034048a003024200000b80000d0400400c090800b0460000354f010030241c0000b80000d01003024200200b0460000340400c09118200000b80000d01003024200000b0ba0000100302420104001100b80000d00c09080000a80b0460000340400c09080270000b8
  | 8, 2, 12 => 0x400ca1024200004402e0000340423803024dc0000b80000d01c0400c090800002e0000340400cff024200000b80000d0100302420001b102e0000346600c6c024200000b8000d303404024200003502e0000000400c090700002c1170000400c092a0200004402e0000100302420001851100b8000150340400c090801d02e000000150340400c09080007000000340400c092c00002dc000340400c09080002580b8000000340400c090801402dc000340400c0938c200000b8
  | 8, 2, 13 => 0xd01003024200761202e0000004f0100302420000117000000340400c094200002dc000340400cbc024002580b80009c0340400c09080ab02e0000100302420000446500b80000d0106600c090800002e0000340400c09070000740b80000d01003024200000b13a0000340400c3a024200000b800015034040940302420002000035e301003024200000b80000d01003168090803102e0000353301003080000ec0b8000150340400c09080001ea0000340400c09080480000b8
  | 8, 2, 14 => 0xd01009080000d60902e0000340400db2024200000b80000d01003080000ed5302e0000340400c200003b02c6580000d01003168091900002e000034042f009080000d40b80000001003080000ec4402dc000340402420000358200b80000d01003168090700002e0000340400c090800002e2b8000000340400c090801e02dc000340400c97080000ec0b8000c401003024200004402e0008a80d01003024200000b80000d01003234200003b02e0000009c01003024201c80b7
  | 8, 2, 15 => 0xd0400400c0925c2002e0000000d01025024200900b7000a20340400c200003b02e000034048b403024200000b80000000c09080000a84402dc000108e00c09080001100b80000d01003024200010302e0000340400c098b0200000b80000d01003024200000b60a0000340302497080000a80b80000d01003080cd0003b02e0000353301003024970000b80000d79410010030242002e0000340400c094c8970000b80000400c6d024200004402e000035640400400c090800b8
  | 8, 3, 0 => 0xa203403024200002a02e0000340400c200003b6740b80000d01003024200000b5b20000540d01009080000d40b80000d01003024970000b1960000100302420000241100b80000001003024970004402dc000340400c09000312580b8000000340400c091900002dc000340400c09080008b80b8000000400400c090804402dc000340400c09234970000b80000400c09080001100b11e0000000d010030241c0000b7000150340400c090009602e0000340400c090800002de18
  | 8, 3, 1 => 0x1730340400c090800002e00013c0d01003024200740b80000d01003080000ec0b2320002880d0400400c090800b80000d0102500c090700002e0000362001003024200000b80000400c09080001100b0460000340400c09080b00000b80009c0340400c200003b02e0000340400c0925ccd0000b80000d010030241c0000b1ea0000340400c200003b0d40b80000d01003024200000b8be000054d30340400c090800080004f0340400c280800002e0000540d0100302420000728
  | 8, 3, 2 => 0xd01003024970003502e0002700d0400400c090800b8000000340700c090800002dc00034ba01068024200000b80000d00c09080000a80b2320005140d01003024002580b80000400c09081700004402e0000340400c0925c1a0000b80009c03403024200002a02e0000340433803080000ec0b80000d01003024200743b02e000034048c003024200000b8000a60340400c201040002e0000000d01003024a80000b7000a20340400c0925c0002e00001003024200700002c118
  | 8, 3, 3 => 0xd010033ec090009602e0008c40d01003024200000b8000000340400c093280002dc002980d01003024200000b80000d0106600c090807802e000034ce00c09080000a80b80000d0100302420001e602e0000340400c090700026c0b80000d01003024970000b2320000000d010030241d2580b70000d010030c0200003b02e00003410010030242002c8c80017c0340400c090800002e0002700d01003024970000b80000d01003025080800002e0000540d010032f009080008
  | 8, 3, 4 => 0xd010030241c0007202e0004cc0400c09080001100b80000d53c0400c200003b02e0000363201003024200000b8000000340400c092900002dc000340302430080000a80b80009c0340400c090804802e0000340400c09000964a40b80000d0400400c090800b37e00013c0d01003024270000b80000d010ce00c0925c0002e0000000d010090801d0d40b7000000340400c090140002dc003540d01003024200000b80000d01003024200762202e00003410010ce00c090800b8
  | 8, 3, 5 => 0xd01003024002583b02e0000000d0103e024200000b70000400c0925c200004402e0000340400c09080410000b80000d65c0400c090800002e000010030248d080001100b8000150340400c09080000c60000340400c092b0200740b80000d01003024201900002e0000340400c09082330000b80004f0340400c090009602e0000340400c090801c0000b80000d010030243025c0002e00034c0d010030241c0000b80000d01003024200004402e0000341001003024300800b8
  | 8, 3, 6 => 0xd01003024970ac0b70340400c090801c0000b1ea4000354f01003024970000b80000d0100302420001c902e00001003024200004402c658000000340400c090bc0002dc0013c0d01009080000d40b80000d0100302400258fa02e0000340423866024200000b8000f70340400c090800002e0002980d010031b4200000b8
  | 9, 0, 0 => 0x340400c090800002c6580000400c09080001100b70340400c0925c200000b80340400c09234200000b80353301003024200000b80340400c090800002c1180340400c09080000900b80000d01003024970000b70000d0400400c090800b70340400c090800002c4780000d00c09080000a80b70340423803024200000b80340400c6d024200000b80000d01003080000ec0b7034c401003024200000b80340400ca1024200000b8
  | 9, 0, 1 => 0x340400cbc024200000b834c0d01003024200000b80340400c09080001c80b80340409403024200000b80340400c090800002c7a80000d01003024200000b70340400c5a024200000b80340400c09080000740b80354f01003024200000b80340400c090c0200000b80340433803024200000b80340400c090800002c8c82700d01003024200000b80340400c09080000d40b82880d01003024200000b80340400c09080cd0000b8
  | 9, 0, 2 => 0x34ba01003024200000b80340419803024200000b80340400c09080480000b8000150340400c090800070340400c09080002580b80341001003024200000b83680d01003024200000b80340400c092b0200000b80000d01009080000d40b70000d01003024002580b70340400c09080002ac0b80340400c09080000ec0b813c0d01003024200000b80000d01003024200740b70340400c09080000c40b80540d01003024200000b8
  | 9, 0, 3 => 0x340400c09080410000b80340400c090801c0000b80340400c09080001100b82980d01003024200000b80000d010030241c0000b7
  | 10, 0, 0 => 0xd01003024200000b7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 64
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
  | 0, 0 => 0xfff0000000ffff0000003fff00000007e007e07e007e00f01ff87f83ffffffffffc0fc00f007c00000001ffe0000001fffe0000007ffe0000000ffff0000000fffe000000fff800000000007e007e00f0000000000003f003f000fc00f007c00000001c70073806dc719c073397195cdad
  | 0, 1 => 0x3c00000000000000000000001f801e00f8000000000000000003ffffffffff00000001ffe0000001fffe0000387ffe0000ffffffffff0000000000000000000007fff80000007fff0000007ffc0003f003f03f003f00780ffc3fc1fc70073806dc719c073397195cdad
  | 0, 2 => 0xfc00fc0fc000000003ff0f8077ff800000001f80000001f86000000000000003ffffffffffffffffffc70073806dc719c0733900000000000fc00fc000000000000000000071c01ce01b01c000000e0000000000000000000000000000000000001ffe073806dffffc073397fffcdad
  | 0, 3 => 0x39c0000000e038000000e6d00007e31fe480000fe331a0000c94871ff18ff2471cc7f198d1cd464a4000000000007e007803e00000000fc0e3e0e38fc0ffc3fe0ff0cf8e70007e007e000000000001f807c03871ff18ff27f1ffffff8f1fdc7ce607fc7c038ff81e0783c181e7f1c1
  | 0, 4 => 0xfc0e3e0e3803f003c01f000000000000000000000001e0000000000038e3fffc0db8e33fffe72e32bfffa00007380000001c070000001cda0fffffffffffc0ffc3fe0fffffffffff80000007fff81e00f9fff800000000000000000000000000000001f81c7c1c7007e007803e7e19f1ce
  | 0, 5 => 0xe000e0003f003c01f3f00f8070007e007e000000000000000000038e00e700db8e03800670e3239b1bc00070006007000000387011c18ce38039c036038000001c3808e0c60007ffffff80007fffffe0007ffffffc0003ffc0003fff800fffc001e001f801f81f801f803c000000000
  | 0, 6 => 0xe38039c036e3fce3f99fb8cae6d6800000000001c000000e000000003ffc0003ffffffc0007fffffc001fc70073806dc7180000387195c18cfff0000000ffff00001c3fff000071c7fce7fb01c000000e1f847c63800000000038003800600e303981a0000000001f801f803c000000000
  | 0, 7 => 0xfc0e380e3003f000001c3f0cf8c700001ce0000000701c0000007368071c018c02781cf8f1e0de31798ba001f801f800001f800007e01fe0efff03ff03f03ff03fe1fc00f00f80007e007e07ff87fe0ff9ff87f83ffffffffffc000000000000000000001f801f81f801f803c07e01f00e
  | 0, 8 => 0xe38039c0360000000000000000007ffffffffffe007e00f0000000000003f003f000ffc0ff87fffc3fc1ffffffffffe00000000007fffffff0000000000e380e0019c38c0e606fe001c00187ff87000ce1ffe7363400380038000000000000fc03e01c0000000001f801c003007fe1cc0d
  | 0, 9 => 0xffffffffffffffffffffc00000007e07ff07fc0000000000000000000000000000000000f000000000001c70073806c07000000387011c18c000ffff000000003c0000000f8e000001ce0000000701c000000736838e00e700db8e3380e672e32b9b5bffffffffffc719c073397195cdad
  | 0, 10 => 0x1c7fc63fc9e38ce0399c873519297fffffffffffffffffffe00000003ffff0000fc0ffff0007f003ffc00001f801f8007e007803e00000000fff03ff03fffffffffffc0ff07f8fff81ff81ffe007e00f00007807c0003f003f000000000000ffc3fc1fc70073806c07000000387195cdad
  | 0, 11 => 0xfff039c036ffff00001c3fffe0c6000000000001c000000e0000000038e00e700dbfe33f0e7f2e32b9b5a001f801f81ffe1ff83fe7fe1fe0f000000000000000000000000000071c7fce7fb7fc67e1cfe5ffd7febfffc0e700d8000000000000000001ffffffffffffffffffffffffffff
  | 0, 12 => 0xfffe00000000007fffffffff80007fff0000007ffc0003fffc000000000000000000001c01c701c6007000000387e11f18ee38039c0361c731fc663473519290007fff80001f87fff0f80007ffc0000000000000000f0000000000000000000001c7f9c7f33f00000000
  | 0, 13 => 0xe000380030e380e0019c38c8e6c68e3fe31fe4803801e00183820c10bfffffffffff003f00780ffc3fc1fffe0000000000000000000000000000fc00fc0e000e001803fc0fe07f1c01ce01b71c6701cce5c0470633f007f807e3ffc3ff07fc03f01f82001c7c000000000780000001f1c0
  | 0, 14 => 0xfff03ff03ffc00fc01e03ff0ff07fff80000007fff8000001fff80003f038f838e3f03ff0ff8303cc1c6207fc03fc0e001e007c01fe07f03ee38039c03603f003c01f3808e0c6000000000071c6701cce400000000003f003f000fc00f007cfc03e01c0000738001c001c073007181cdad
  | 0, 15 => 0x3f1c1f1c703f003c01f00f3071881f8e0f8e381f801e00f9f867c73b81c7e0c7c47e0c7019f1e0e78738001f801f81f81ff87fc1ffe7fe3f000ffff000ffff0001ffffff00078007e007e00000000000000000000003f003f03f003f00780ffc3fc1fc70073806c0001c070000001cda0
  | 1, 0 => 0xfc00fc01e03ff0e60680000000007fff81e00f800000003ffc0ffc0fc0fc00f007c003003800000000000070000003800000000000fc00fc003ff03fe1fc00f00f8000000000071c6701cce5c60730340038003803f003800600ffc3f81ff80070006007e00000387e19c18c
  | 1, 1 => 0xe38039c0360380e0381c3808e6d60007ffffe07e007ffff01ff87fffc003f0000000003f000000003fc01f81c7c1c700000000000000000000000000000fff0ffc1ff000000007ff81ce01b01f800000e1f867063000000000000000000000fffffffe0000000001f8000000007fe00000
  | 1, 2 => 0xffffffffff03f003c01f3f0cf8e701f8e0f8e3fe07fe1ff06079838c7ffc0000003fffc000000fffc00000000000001f81ff87fc1ffffffffe38039c036ff8ffc3ffcf8fbe7deffffe31fe4ffff8fe331bfff8c948003fffff000003fff8000003ffe0001fffe0000001fffc000001fff0
  | 1, 3 => 0xfffe3e0e3803f003c01f3f0cf8e770071f071801c001e00e1f847c73bf03ffff8e0000000000000000001c70073806dfffffffffff195cdadfffffffffffc0ffc3fe0fffffffff1c01ce01b71c6701cce5c65736b7f000e000c00fc00f007cfc338319fffc7f9c7dffffc7f33f7ffffdef
  | 1, 4 => 0xfff03ff03fe38ce0399cb8cfe6fe8007e007e07ffffffffffff87f83f8e00e700dbfffff0e7f2e32b9b5a000000000007e007803e7e19f1ce0000000000fc0ffc3fe0c00000000007fff8007fffffffffe0007ffc000000000000003fff80000000001f81c7c1c7007e007803e7e19f1ce
  | 1, 5 => 0xfffe3fce3e03f003c01f3f0cf8e77ff80000007fff8000001fff800000fc0000003f03ff0ff8303cc0001ff1c7f9c7dc7f9c7f33f7f9dfdefe000380030038000001c3808e0c67ff81ce01b7ffff01cce5fff80000003fffc0000003fff8000003ffe1fffffffffe07e007803e7fffffff
  | 1, 6 => 0xe38039c036ff8ffc3ffcf8cae6d6ffc71fe71f01f801e00f9fe77f7bfffc0ffc0fffffffffffffffffffe001f8c7f8038003f8cc00e603252ffffffffff03f003c01f3ffffffffe071f071c01f801e00f9ffffffffffc0e700dbffff80e672ffff9b5bc00070006007e007803e7011c18c
  | 1, 7 => 0xfffffc00000fffe000000fff871f8fcf8fbffc7fe1ffe7c7df3ef40e0007001b803380e60203081843f81ffc1ff1ffe1ff83fe7ff9ffcffffffffffffc0ffc3fe0c0f30718ffff1f071c7fff81e00f9ffffc7380fc707c71ff03ff0ff83fffffffe0000000001f81ff87fc181e60e31
  | 1, 8 => 0xfc0ffc3fe0c00000000007e007e07e007e00f01ff800003ffc0ffc0fc0ffc0ff87f003c03e1fffffffffffffe0000007ffe0000fff000000000000000000000000071c01ce01b71c6701cce5c65736b7ffc0ffc0fc0ffc0ff87f00000000000000000007e1fffc3e00000000
  | 1, 9 => 0xfffffffffffff0ff07fe07ffff1c01f87fff0f9f867fff80038f8000000000f00000003e380001fffff920001fffcc68001fff2ffffc00fc000000000000000000000071f000001f801e00f80007c703fff8fff8fc0ffc0ff87ffc3fe3fdf8007c007007e007803e001801c0
  | 1, 10 => 0xffff00003f003c01f000000007ff800001b7fff8000ce5fff80034003f003f03ffffffffff00000000001f801f81f81ff87fc1ffe1fe0ffff0000000ffffffffffffff000000000000007fff800000000000003f000f800e00fc00f007c00300381f81ffc1ff007e007803e7e19f1ce
  | 1, 11 => 0xfff039c0360000000000000000007e0000000001f801e00f9f8600003fffffffffc0000000000fc33e39c001c7c1c0000000780007e01f1ce000e000e0003f003c01f3f0cf8e77e071f071c7fffffffffff867c73bf03ffff8e00fc00f007cfc33e39c07e003e00ff81ff87fc181e60e31
  | 1, 12 => 0xffff00003f0fffe1f0000fff80000000000000001e000000000003fff8fff8fc0fc00f007cfc33e39c001f801f81ffffffffffffffffff0000000000fc00fc01e03ff0ff07800700000001f801e00f80007c0038e00e700dbfe33f0e7f2ffebff5e38e00c601200e6078c06800a0050
  | 1, 13 => 0x3f003c01f3f0cf8e70e3fe31fe4803981e301a39a8c94b8e00e700dbfffffffffffffffffe0000000001c719c073397195cdadfc7ffe3ff903f003c01f3f3df9ef01fffff8e3fe07fe1ff06079838c78000e000c00e00000070e0238319fffc7c1c70000000000000000000
  | 1, 14 => 0xffffffffffffffffffffff0cf8e7000700070001f801e00f8000000000000000003fffc0007fffffc001fc71ff39fec000000000000000000fc0e3e0e0003f003c0003f0cf8e70038e018e08e018e0330201880840003f003f0071cc7f198d1cc06405f81c7c1c7000000780007e01f1ce
  | 1, 15 => 0xff9cfc0fc00fc39e03ff0ffd7fffffce7fb7ffffe1cfe5fffffebc0fc707c71ff03ff0ff8303cc1c63c000700061fffffffffff011c18c03ffc1ffc7fc0ffc3fe0fff3ff1f8000e000e07e007e00f00078038040fff07ff1ff03ff0ff8303cc1c63f81c7c1c7007e007803e7e01f00e
  | 2, 0 => 0xfc0e3e0e38038000001c3f08f8c700071f00007fffffffffe0007c7000fc007c01c003c00f803000c006000e3806383f81ff87fc181e60e310000000000e38ce0399c800000007fffffffff81f801e00f9c047063071ff18ff2400007f1800000064a1c70073806dffffc073fff195cdad
  | 2, 1 => 0xffffffffff03f003c01f3f00f807000000000001c000000e00000000000000000038e03800670e303981bffe07fe07e07fe07fc3f801e01f0fff1c1fffffc0ffc3fe0ffff071ffff81ce01b7ffffffffffffff36b4003ffffffc0003fff8000003ffffff1c7f9c7c07e007803e7e19f1ce
  | 2, 2 => 0xfffffff0000ffffffc000fffffff800000000000000001fff80003fff8f83ffc0fc00f007cffffe39e000000000038e63f8cc68e6a3252fff0000000ffff0000003fff000000001c000001f801e00f800070603f0380038000fc00f007cfc33e01dc70073806dffffc073ffffffcdaf
  | 2, 3 => 0x3f1c1f1c7ffffffffffffffffffffffffffff800000000000000000000000000000fc00f007c00000001ffe0001ffffffe0003fffffe000fe38039c036ff8cfc39fcb8cae6d680000000007fffffffffffffffffffff8f83ffc0fc00f007cfc33e39c38ff8c7f9238e63f8cc68e6a3252
  | 2, 4 => 0xe38039c036ff8cfc39fcbffae6d6800700070001c000000e1f807c0380038f800000fc00f007cfc33e39dffe07fe07fc719c073397195cdad000000000003f003c01f000000000007ffffe0000001e0001f807c738003fffc0000fc00f007c0003e381f81c7c1c7007e007803e7011c18c
  | 2, 5 => 0x3fffffffffc0ffc3fe0c0f3fffff1c01ce01b01f801e00f800000003fe38ff38f8000000000000000001ffe0700061ffffc003387fffcd8dfff000003fffff0001ffffff000781fffff8e3fe07fffff06079fffc4000707c0000003f0f80000001c60001ffc1f81f801ff83c07fe1ffcf
  | 2, 6 => 0xfc0e3e000003f003c01f3f0cf8e07ff80000007fff80000e1fff80003ffc0000003ffff80e672ffff981a0000000000000007800000000000fffffff000fffffffe003ffffff87ffffffffff1fe71fccfdfe77f7bc0000000003ffff80e672ffc3981bf8fc7c7c7207e6078c3efe1bf1de
  | 2, 7 => 0xe00038003003f003c01f3f0cf8e70007ffffff80007fff0000007ffc3f038f838e00fc00f007cfc33e39c001f801f81f801f803c07fe1fe0ffc0000000003f003c01f3f0cf8e7000000000000000000001ffffffff8e00e700db8ff38fe67ee32b9b5a0000000000070000003800000000
  | 2, 8 => 0xffffe000000fffe003f00ffff7fffffffff800001e0001f807c7380fc707c71fffffffffff03cc1c620000000000000000000000000000000fffffc00000ffffe00000fffffff80000007fff81e00f9fff80003ffc0000003fffc0007fffffc0001ffe3ffe3ffffffffffff81fe0ff1
  | 2, 9 => 0xffffc00fc0fffffc01e03fffff07800000000001f801e00f800000000003fffc000000000000000000000001fffe0000001fffc000001fff0fc0e3e0e3803f003c01f0000f8e00007000700000001e0001f807c03bf03ff83fe00fc00f007cfff3ff9e001f801f81f801f803c00001fe00
  | 2, 10 => 0xe000e00e000e001803fc0fe07ffffffffff81f801e00f80007c7000fc000071ff03ff0ff8303cc1c63ffe07fe07fc7ffc7ff3ff19fcdfde38039c036038c00381c800a00d07fffff07fc01f801e00f9f867c73bf03fffffe00fc00f007cfc33e39c001fffe00000000780000001f1c0
  | 2, 11 => 0xfffe00000000000007ffff0000007fff0000007ffc3f03ff83fe00fc00f007cfc33e39c3fe38fe39ff8ffffffc781ee0e71fc7ffe3ff903f003c01f3f0cf8e77ff80000007fff8000ffffff8003fffc0e700ff8fff80e67fe33f9b5bff1fff9ffc07e007803e7e19f1ce
  | 2, 12 => 0xfff039c0360000e038000000e6d07fffffffff80000000000007807c3ffc0ffc0fc0ffc0ff87fffffffffffffffffffffffc073397fffcdadfff03ff03f0000000000000f00f8000000000071c6701cce5c65736b40000e70003f00380e600ffc39b5a001f801f800001f800000001fe00
  | 2, 13 => 0xe38039c036000000000038cae6d68000e0f8007e07fe1ff06000038c0003fffff00000000000000000001f81c7c1c70000000000000000000e00038003003f003c01f0000000000000000007e07fe1ff0600000000003fffc0000003fff8000003ffe000007fe000000007fc00000001f0
  | 2, 14 => 0xfffffffffffc0ffc3fe0ffffffff80000000007fffffffffe079838c7ffc0e700dbfffff0e7f2ffff9b5a07e000038ff81e0003c181e600010000000000fffffffffff8c0e606800000000001f801e00f800000003ffffffffffffc3ff07fcfff3ff9fffffffffffc719c073397fffffff
  | 2, 15 => 0xe3e0e0003f003c01f3f00f8e771c71ce71b71c6701cce5fe57f6bffff8fff8fc0fc00f007cfc3fe3fc001c001c01fffffffffffe01f00e0000000000fc00fc01e038c0e606ffffffffffffff81e00f9ffffc7387fff1fff3ff03ff0ff831fdc7ce6070383838df819f873c101e40e21
  | 3, 0 => 0xfff039c036ffffe0399c800000000e3fe31fe48000000000039a8c94bfffffffffc0000000000ffffffffc01c701c6007e007803e7e11f18ee3f1f9f1f7fc0ffc3fe0c0f3071880000000000000000000000000003f038f838e00fc00f007cfc33e39dffe000007ffffe00003ffffe0000
  | 3, 1 => 0xff8cfc39fc800000007ff81ce01b7ffff01c001ffff3680003fffc003fffffffffffffffffe00000000000001fffc000001fff0ffffffffff03f003c01f3f0cf8e77e07ffff1c01f801e00f9f867c73b8038f800c00fc00f007ce023e399ff1c7f9c7c07e007803e7e19f1ce
  | 3, 2 => 0xffffc00fc0ffff0000003fff00007fffffffff80000000001f807c038003fffff00000000000000000001f81c7c1c7000000000007e19f1ce0000000000fc00ffffe00000000000000000007ffff01cce400000000003fffc71c0003ffff830003ffe3ffe000007e07fe00003f801e0000
  | 3, 3 => 0xfff1fff1fffc0ffc3fe0c0ff07f8fffffff81f81ffffff0fe007fffc00000ffc00000000ff800000003e0001f801f81f801f803c07fffffff1c7fc63fc91c731fc6634000000000000000007fc67e1cfe400000003ffc0ffc0ffffffffffff003c03e0000000000007fe07fc3f80000000
  | 3, 4 => 0xfff0000000ffff0001ffffff0000000000000001ff81ff0fe007807c00038e038000000000000fc03e31c070003800df81ff87fc181840c21e38039c036ffffe0399cb8cae6d6fe07ffffff81f801e00f9f867fffff03ff83fe0000000000000000001fffffffffe07e1fffc3e7e19fffe
  | 3, 5 => 0xffffffffff03ff03fe1ffffffffff1c01ce01b71c6701cce5fffffffc00000000000fc00f007ce0038018381f8c1f9038e03f80c60e683242000e3e000003f003c01f0000000001f8e0f8e3fe07fe1ff0600000003fffffffffff03ff0ff8300000001ffe073806dc719c073397195cdad
  | 3, 6 => 0xfff0000fff00000000003fff0007f1f81cf81bf1c7f01fce7c65f36f7ffc00038e3fffc00007cfffc001c07e383e38e000000000001e60e31fc0e3e0e38fffffffffffffffffffffffffffffe007e00f01fffffffc003f003f000000000000ffc3fc1fffe000000007e007803e7e180000
  | 3, 7 => 0xfff1c1f1fffffffc3fffc0ff07188000e0f8e07e007e1ff00078038c78e00e700d8000380e000e32b9b5bfffffffffe07000000387e11f18efc0e3e0e3803f003c01f3f0c000071c01ce01b01c6001c0e4005006800fc707c71ff03ff0ff8303cc1c63f81c7c1c71ffffffffff80000000
  | 3, 8 => 0x1c001c0fc0ffc3fe0c0f00700ffffffffff80007fff001fffffffc003fffc00000000000000003ffe1c70073806c00000000000000000003f1c1f1c70000000000000000007fff1f071f81ff81e00fff87fc73bffc0ffc0fffffffffffffffffffff8007c007007e007803e7e19f1ce
  | 3, 9 => 0xfc0ffffe3803f003c01f3f0cffff0007e007e07e007e00f01c6073037fffffffffc0fc00f007cfc300001ffe0738001ffffc073007fffcdade00ff80ff0ff80fc01fc3ff8ffc7f1c01ce01b71c6701cce5c65736b7fffffffffc0ffc0ff87f003c03e1ffe07fe07e000000000000000000
  | 3, 10 => 0xffff0001ffc00000007e071fe71c01f871fc0f9f867f7b8003f003f03f000000000ffc00001f81c001c0007e00000007e19f00e0001c1f1c70000fc3fe0c0000718800000000000007fff0000007ffc00038f8000000000f00000003e3800000000001ffffffffff80000000
  | 3, 11 => 0xfc00fc0ff8cfc39fcbff0ff07ffffffff1c7fffffff0f9fffffffbf03ff83fe3f003f00780ffc3fc1e00000000000001ffffff8001ffffff8e3fce3effffffffffffcefef7fe07fffffc7ff87fffff9ffe7fffff03ff838e00fc3ff007cfc33ff9c0000000001c7f9c7f33f00000000
  | 3, 12 => 0x3ff03f000003fe1fc00000f80e07030704003801e00183820c10bffffffc0dbfffffffe72fffffffbffe0000001fffffffffffffffffffff1c1f1c7fffffc3fe0ffff071880070007007e000000001ff87c03871ff18ff24000000000000000000001c001c01f801f803c07e01f00e
  | 3, 13 => 0xfc00fc0e000e0018038c0e606fe07ffff1c7fffffffffff867fff8003fffff03ffffffffffffc3ffffffe0001ffe000000000000000000000fc00e000000fc00003f00ff077e071f071c01f80000001f8600003fe3ffff8fb8ff3fffe7eff3bfffe001f801f81f801ffffc07fe1fe0f
  | 3, 14 => 0xfffffffffffffffffffffff0ff07ffffffffffffffffffffe0007ffc3fe3fff3ffbfff3ffe7fefffbffde001ffffffe00000000000001fffffffe3e0e38ffff0000003fff000000001ce0007fffffffffe00073683fe38ff38fb8e3380e672e32b9b5bffffffffffff19f873f97ff5ffaf
  | 3, 15 => 0xfc00fc01e03ff000000007fff8007fffffffffe00000003fffff83fe3ffffff07fcffffff9fffe07fe07ffffe07fc3ffffe01f0fff0000000fffffc01e03fff00007fff1f071c7ffffffffffffffc73bf038f838e3ffc3ff07fcfc33e39dfffffffffe0001fffc0000000000
  | 4, 0 => 0xfc0ffffe380000fffe000000fff800000000007fff81e00f80000000000000000000fc3fff87c00000001c71fffe06dfffffffffff195fffde38ff9cff6fffffffffffffaffd7fffffffffff1c67fffce5c657fff40000000003f003ffff8000000001c70073806dffffffffff80000000
  | 4, 1 => 0xe38ff9cff60000000000000000000007e000007fffffffffe0007f803ffc0000003ffff80e672fffc00000000000001ffe1ff83fe000000000000000000fffffc01e0000000007ffffffffffffffffffffc65736b7f0000038e00fc000007cfc30001c0000001f81f8000003c07fe0000f
  | 4, 2 => 0xffffffffff000003c0000000f8e07fffffffe07ffffffff01fffffffc003f000003f003f007800003fc01ffe073806dfffe0000007ffe0000fc0e3e0e3800000000003f00f8070007e007e00e000e003003980c80bffffffc003ffffffffffffffffe1fffc001c01fffe0000007ffff00e
  | 4, 3 => 0xfc0e3e0e38e3fce3f99fbf0cf8e70007ffffe07e007e00f01ff87f83ffffffffffc000380e00000039b41ffe0700061fffe0000387fffc18cffffffffff038000001c3808e0c67ff80000007ffff000c01ffff30378e3fe73fdb8e3380e672e32b9b5bffffffffffc719c0733900000000
  | 4, 4 => 0xffffffffffffffffffffffff000071c7fce7fb7e007e00f01ff87f83ff038f838e38fc38f067cff33fb9e0000000000000000000000000000fffffffffffffffc01e03fffff0780000000000e398fe331a00000000003fffc003f003ffff800003ffe1fffffffffffffe0000007fffffff
  | 4, 5 => 0xffffc00fc00000000000000000007ffffffffff0007000c01c6073037f038f838e00fc3fff87cfc33e39dfffffffffe0001f800000001fe00000e000e000000000000000000007e07ff07fc7ffffffffffffe7ff3ff038f838e00e00000070e0238319fffffffffff801ffffc07fe1ffff
  | 4, 6 => 0xfc0e3e0e38000003c0000000f8e07fffffffffffffffff001ffffffc3ffff003f03fffffffffffffffc1fc71fffffedff19fffff97ff5ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffdb7bdadffffdb3752ffff2b785b6ff6b7ffff6d7f52fbfff87f83ffffffffffedfeadfb7ffda83521fffe9252901fffe9224007ffe56f0492ffff0004925fffe08095ffff84924929496ff6d7f52fbe9002801ad27fb13feadfc2df27fcda83521fc704f384edc719c0f3397195cdad
  | 0, 1 => 0x492db7b0004925fffe08095f7bf84924929496dbfd5bf6ffe9002841a492494a4b7ffffffffff4801420dffedf5ade5ffffd2b7387fffdffdffffffffff924a922552e4a08404edb7fffc96edb7ffffad64affffc0927f213f4bf243f20794ffc3fc1fe796fbd6ffe79de4fbbdf195cdad
  | 0, 2 => 0x249fc84fd2fc90fc81e53ff0ff07fffa494a407fffa489001fff95bc00000000001b6d5b76ab46d7defedc704f384edc719c0f3396101890d249fc84fd2b490b481e536a0d407f1c13ce13b51c45034ce584062436492494a4b6492a48954b00000001ffedf7adedffffd2f7397fffdffd
  | 0, 3 => 0x618279c252c104e0790828cae6d4800482148480000b4231a0000800871f618f62471cc7e198d1cd464a520104810504fe04f917e2400a1066e471b2715d80fd83740ed0ca864124fe427e95a485a40f29fd07e03c71f618f62571dd7e598d1ddc6ce495bc7c038f22544f92919359f1c1
  | 0, 4 => 0xfc0e3e0e3827f027c8bf3600d0874924929496dbfd5bf6ffe9002841baebfffc9dbaeb7fffe72e77ffffa8204f380008209c0f0101095cda06db6dad6d248054812002dffaf7cfffedbded6ffffffffffffffbdfd9b6d24a52036495244800b7fcade1f81c7c1c704fe04f917e7e19f1ce
  | 0, 5 => 0xb40e2c0e3827f027c8bf3f00f8875b6ff6b7ffc9254912a97250420278e09e709db8e2381a672e3239b1bc104f084e547014093387111c98de38279c276a388a0699cb888e4c68005b6b5bf80005b76ffe0006a43c9264949b492497fff82092814212493f909fa5f921f903ca6d41a80f
  | 0, 6 => 0xf3cb7deb7ff7fef7fdfffacaf6d7c10010801251c45034ce480020412db40003ffedb680007dfda80001fc704f384edc719c0f3397195cdadfff4b394a4ffffe97b9cbfff6bfa73cffce7fb5bcc5a74fedfd47e63c820921094b8203800610e303981a0012001201f921f903ca2400a006
  | 0, 7 => 0xfc0e3a0e3027f025c8bd3f0cf8e724937de8002492f4bd0404aff7fc0e38939c96f838f8c1e19e31798ba493f909fa5f921f903ca7fe1fe0fdb6037b02d036f037e1ac00f00f85a4ff627fd7ff87fe4ff9ff87fc3ffffffffffedb6ada97dfda83501e493f909fa5f921f903ca7f41f80f
  | 0, 8 => 0xe38279c2768208802110a0808404ffffffffffff6d7f52fbfb506a03edb5bb59bfc0dbc0df86bb7c2be12db6db5ada400000000005bff5ef9a282694276e388e0699cb8c0e686fe4b7d23797ff874a4ce1ffe77f3490382038409240920294fc03e01c492d908da5f921d003087fe1de0d
  | 0, 9 => 0xfffffffffffffffffffff6a0d487fe4fff27fd49204900a912504202524b2da40012495bf6820257defe1c716f396ed6f3169d3fb7511e98f492ffff0004925fffe08095ffff836db7deb696c92f4bd8416fff7fe78e2de72ddbde73d3e7f6eb2bdb5fffffffffffe79de4fbbdf9d5cdad
  | 0, 10 => 0x8e34a314a4e38ce0799c953549aa36db6d6b6936dab6ed569b506a43e493f2100b5292bf2004b2543fc016dbfdadfff6ff56fdbffed41a90fdb6037b02d4b6f4b7e1ac05f03f82494894c807e487e40f28907a83d8927b213b489240920294ffc3fc1fc304f184e447004091387195cdad
  | 0, 11 => 0xfff6fbd6f6ffffe97b9cbfffeffec924929496dbed5b76ffe9002841b8e2de72ddbfe73f3e7f6eb2bdb5f6dbfdadffffff5ffdbffffe1ff0f0009000900b490b481e51200500373cffce7fb7fce7e7cfedffd7febffffffffffe492a48954b92821012db6db5ada4db6adbb55a7fffffff
  | 0, 12 => 0x492db7b0004925fffe08095f7bf87fffffffffedb7ffffad76fffffe524bfffc000000248900000021001c81c701c604f2049917a7e11f18ee38279c2768e398da331a3959d2dedb7fffc96ffffffffffedaffffd800249480000482dfb0200001420124924a525beffdeffbffa400a106
  | 0, 13 => 0xe082784272e380e0499c38c8e6c68e3ec31ec48a390bc231a3920c10bfffffffffffb6bfa97dfffc3fc1fffe9252901b6de9224005bfe56f0249fc84fd2f490f481e53fe0fe07f1c13ce13b71c6703cce5c44726376247d907ab6d836d256803f01f82925d7d2000924adfb41012bff7f0
  | 0, 14 => 0xdb6037b02d6eda6ea4b7db507b037ffec94ec07ffffec9f29fffbdbdbf038f838e12915284848914e0c704edc137c2a493e496d4bfe07f03ef3cb7deb7fb7fab7edfffa88f4c7c10010801271c6703cce480020412db7fb5bffedfeadfb7fffe83f21ec304f384a5c309c0f3187195cdad
  | 0, 15 => 0x91b8e4d8ea27f027c8bf12f3579b81f8e0f8e3dadd5af6f6edd63e71f81cee0cec4ee0ce13b71e0e78738493f909fa5f92bf927ca7fe7fe3f492ffff00024909224a512008403124fe427e948004800a0125042026d27fb13febfb43fa07dcffc3fc1fc704f384ed8619c0f2315195cda9
  | 1, 0 => 0x249fc84fd2fc90fc81e53ff0ff07c924929496ffffffffffe9002841b6d80dec0b40da80db06b003003814104d084e547014093386101890d249fc84fd29125915b4824af84fcd14134a13b71c6703cce5c6073434927b213b4bf243b20694ffc3fc1ff80c740c604fe04291387e19d1cc
  | 1, 1 => 0xe38279c276e38ce0799cb8cae6d6b6dfffffe97edafffff69fffffffc003f2100012003f200002543fc01f81c7c1c70048004002448010008924925292dfffaffedffd20050837ffb7deb7b5bfd50b4ce5fd676736492494a4b6492a48954b257cade0db69252901fb6a9224007ffe56f0
  | 1, 2 => 0xffffffffffb7fab7edffffacfce781f8e0f8e3ec07ec1ba06079838c7fff64a7603ffff644d00fffcade00000000000900a90240012be56f0e38279c276eb8de87b9cb8dbe7defffecb5ec4ffffafcb31bfff9dbc9b6ffffff4b6497fffd20b7fffff2925ffff201fb6bffffda36bffff6
  | 1, 3 => 0xffffbfbfbdb7fab7edffffacf8e776071f071813d813e45e9f867c73bf4bffff8e0090248904890021011e796fbd6fffffffffffff595edaf6ff7dbf7d7d80fd83740edffaf7cf9c53ee53f71e6713ccf5c65736b7f038f838e09fc09f22fcfc33e39dfffdffbdfdffffdff77f7fffffff
  | 1, 4 => 0xeba27bd276e38ce0799cb8cfe6fedb6ff6b7fffffffffffffff87fc3fcf2de72ddbfffff7eff6eb2bdb5e00000000004b604b915a3618f1c60241012105d80fd83740c00000006db7fffc96ffffffffffedaffffd800249480012497fff82000014201fc9e7e5e7b6ff56fdbfffe19f1ce
  | 1, 5 => 0xfffeffdefeb7faa7e9bfbfacfce7fffe494e407fffb6c9529fffbdbd80fc606c617603f60dd0303cc0c61ff1cff9cfdcff9cff37f7f9dfdefe002380230238020489c3808e0c67ffb7deb7b7ffff4bdce5ffff7ff524bfffe001b6d7fffab46d7fffedfb7dfdbdf44fe04f917e7fffffff
  | 1, 6 => 0xe3c379e377fb8ff87fdcf8cae6d6fec73f673d13f813e45f9fe77f7bf6d80dec0b5bffdbffaff6d7defec187b0c7b0038623f0cc20e6a3252ffffffffffb7fab7edfffffffffffe071f071c13f813e45f9faffdffbffffffffffffffedff7bffffbffbe0147814704fe04f917e7411e18e
  | 1, 7 => 0xffffffffffdb6fffff5aedfffffcf1f9fcf9fbfdc7fc3fee7c7df3ef40e0107011b003300c40203081843f93ffc9ff5ffe1ff93fe7ff9ffcfffffffffffda4fda3752e4f3871cffff5f4f5c7fffb7ed5f9ffffdff80fc707c71f603f60dd0327fcbde20000000000900a90240000a60630
  | 1, 8 => 0x924925292dda4fda3752c0000000124fe427e97e487e40f29ff87f83f6da4dee4b64dbe4dfd6b003c03e1ffffffffffffffb66ea5ffff5ef9fffdb7bdad924a922552e4a0000071c53ce53b73ce727cdedd657b6bf6d80dec0b40dbc0df86b0000020124924a525bffffffffffa400a106
  | 1, 9 => 0x6db56ddaad1b507b837e97ffff1c37faffff5f9fafffff92038f8000004809f20202433e380925ffff212924bfffcd692bffff2ffffffffff924a922552e4a08404ec071f041413f813e45f8d867c71bfdb8fef8f49ffc9ffafffc3fe3fdb0006c005006c0069034001801c0
  | 1, 10 => 0xd92ffff82827f0b7ecbf1200d4835b6800037b5b6d0000ca5b5000036db7fb5bfffffffffffffda83521e4dbf92dfaff93ff96fcbffe1fe0ffffdb7bdadffffffffffffff7bfb4924929496ffffed9ba96900000036020d820a09fc09f22fc4831438df93ffc9ff56fe16f93fe7f59f9cf
  | 1, 11 => 0xfff6fbd6f6924a802110a4a08404fe061b061413f813e45f9f863c719b6db6b5b480000000000b6b2b192d81c7c1c204b604f915a7e19f1ce240e080e1025b025c8ad3f0cf8e77f279f979effffffffffff867c73bf4bffff8e09fc2dfb2fcfc33f39c06c003600a901e906c0180a60630
  | 1, 12 => 0xd92ffff8286ff5fffebf1b5ffffb0004120000009013e404000028403fdb8fef8f49fe89fb2fffc33e39c493f909fa5fb6bfbb7da7fffffff00000000006c906c80a51b507b03480716041413f813e45f8d807c41b8e09e709dbbe73b3e6f6ef6bff5e30c00c601200c6060c04800a0050
  | 1, 13 => 0x900824082827f027c8bf1b0c78e30e3a431a448031818301229a849438e09e709dbbef7b7eef6ef7ffffe0000000000c308c0b1183094c5a4fc3ebe1eb827f027c8bf3f3df9ef25fffff8e3ec07ed1ba06079c38c78028e028c09e409322f4e823c31dfffd7d3d71249404002449410008
  | 1, 14 => 0xffffffffffffffffffffffacfce7da0716071c13f813e45f9b0068438000000000092400002944800000defbffbdfff2495244aa5c9410809fc0e3e0e1027f027c8ad3f0cf8e70038c018c08c018c0320201880840517610b62471cc7e198d1cc06405f81c7c1c704fe04f917e7e19f1ce
  | 1, 15 => 0x659ff9cfd2fd94fcf9ed3ffaffd7fffffdeffb7ffffefdfedfffffffe4fe797e7bf693f68dd4b03cc1c63e4967a567bfffffffffff411e18e27ffc9ffd7fc9ffcb7e5fff3ff1f8048e020e16c006c00a00078038049fff27ff5f603f60dd0393ce1c73f81c7c1c704fe04f917e7e01f10e
  | 2, 0 => 0xfc0e3e0e3827d026c8bf3f08f8c76d279f9496ffffffffffed867c7180d8006c014003c00d803000c006000e3006302b00eb02c8080e60630924925292df3cef27dded00040827fffffffffdbfd5bf6ffff547a63c71f618f624618c7e190914d464a1e784f396ffefbdc0f3fff595cdaf
  | 2, 1 => 0xffffffffffb7fab7edffffa0fc87c00410041013c812645e89002841a8209a109cb8e03812670e3039a1a9240252000024a02b410001e01f027f1c1f7d7d80fd83740e4f3071cffffffffffffffffffffffffffffd24bfffc9492497fff820257ffff3ff1cff9cfd4ff14fd37f7f19f9cf
  | 2, 2 => 0x2484252000024c8ad0000d487b6da494a402492a4890016ff95bc3f278f83be89fc09f22fcfeb3e39e000000000018621b0442062a3252fffcb69ca8ffff4b12123fff2b7868051e041413f813e45f8d047861bf038f838e09fc09f22fcfc33e39dc704f384edcf39c0f37b7595cdaf
  | 2, 3 => 0x3f1c1f1c7fdbffdffeddbff7ffbb6db6d6b69000000000012504202640249024a2dfc2df27fc4801420c4920000da4492000014a6d40000ff3cb7deb7fffdefefdfffacaf6d7c924929496ffffffffffedafbdfdbfb78f83ffedfe89f27fffeb3e39e186904290018621b04420e6a3252
  | 2, 4 => 0xe79ff9cff6ff9cfcf9fdbffaffd7d20714071813c812645e9f807c4392038f8000096c09f22b46c33e38df7c4ffe4ffc79dc4fb3df195cdad920825082ca7f8a7e9bf9200508336dfffffe95ad85bf6f69fd67e73f6dbfffe4b6dfeadfb7ff6c33f38df81c7c1c704fe04f917e7c11e18e
  | 2, 5 => 0x3f3c9f3d7d80fd83740c0f3871cf9c53ee53f53fc53f4dfd9406a43ffe39ff39fa092208844a92021013ffedf5ade5ffffd2b7387fffdffd924000002d26da0000b7d200000325fffff8e3ec97ffffa464fffffc4048707c001201760d800014c1c60d93ffc9fa5fb61ff93da7ff9ffcf
  | 2, 6 => 0xfc0e3e0c2827f027c8bf3f0cf8e37ffa594a507fffb4ad4e1fffb5fd3ffdbef5bdbffffa5ee72ffffbffa00104810004b604f915a2400a106fffffff480fffffffe083ffffff87ffffffffffbff7bfefffff77f7bedb5ba51bdbffffa5ee72ffc3be1bf8dc7c7c724fe64f9d7efe1bf1de
  | 2, 7 => 0xe00238023027b025c8bd3b0cf8e70005b6b5bf80005b76ad60006a427f03cf83ce2dfc2df27fcfc33e39c492d908da4d920d9014a7fe1fe0ffc0412040027f025c8ad3f0c78e30000000000000000000004af95bc3ce29f729fb9ff39fe6feeb2bdb5f0000400040470040913820008104
  | 2, 8 => 0x6d2ffffe106db5fffead3f5fffff7fffffffffdbfd5bf6ffffd67e73e4fe797e7bfffffffffff4bcd5e6e0010001000492049014a2400a006000b6d6b520000b6eded0000d487fffe5b4e547fffb7ed5f9fffbdfdbffd24a76b7fffd244fdffffcadedb7e3efe3dfb6dfb6feb581fe0ff1
  | 2, 9 => 0xffffdadfd2fffffd93e53fffff7f800000000012d812e45689002841b6dbfffe4b6492a48954b00021001b25ffff05096cbfffc3412bffff0fc0e3e0e3827f027c8bf3f0cf8e7120716070812d813e4569f807c43bf27bf93be89fc09f22fcfff3ff9e493f909fa5f921f903ca7fe1fe0f
  | 2, 10 => 0x248e484e52e490e481a53fc0fe07ffffffffffdbfd5bf6ffffd67e73c0b4000071f603d204d0303cc0c63f7c4ffe4ffc7dfc6ff3df19fcdfdc300318024030c007818800a00d07fffff6ffd5bfd5be4ff9fd67e73ff6ffffffeadfc2dfb7fcfeb3f39e925fffe00002416fd8101219f9c0
  | 2, 11 => 0x924925292ddb6fffff5ac00050803697ffff082492ffff0416affffe3fb7ffdbffedfeadfb7fffeb3f39e37e38fe39fb0dfb66e8581ee0e71fc7fbe3fb937f237ccff7f2cf8e77ffa494a407fffa489529fff95bdbcf09e709ff8f3b81e67be32b9b5bff3fff9ffd6ff16fd3ff7f59f9cf
  | 2, 12 => 0xfff6fbd6f6db6fe97b18adffeffcffffffffffc9254912a97257c23e76d80dec0b40dbc0df86b257cafe1fffffffffffffff6ffbdffffdffd49201290000000000000000f0078104124212970c2702cc61c65736b5b6dbef5b4bf6d7a5ee30ffffbffa493f909fa5b001f902805be1fe09
  | 2, 13 => 0x618258c252000000000028caa65481b0e0f882ec07ec1ba06029838c3fffffffffe492a48954b92821013fc9e7e5e7b2495244aa5c8010008f00a3c0a3827f027c8bf3200d08700000000002402a4090000000000124bfffe4036497fffd20257fffe092496f6000924a96fc1012be57f0
  | 2, 14 => 0xffffffffffda4fda3752edffaf7cc924929496ffffffffffe929a9cdbffffef7fdbfffff7eff6fffffffe05a000038f201400028181400001b2cb6d6b7ffffffffffffac0f687c80492941413f85bf65f89002841bffffffffffffebffb7fffff3ff9fdf6df7adedc719c0f3397bffdffd
  | 2, 15 => 0xfc0e3e0e3827f027c8bf3f0cf8e773c73ce73b73ce727cdedfe57f6bff4b8fa78e09fc09f22fcfc3fe3fd6c9e5a5e7bfffffffffffe01f10e208b484b52fc90fc81e53ac0f607ffffffffffffffffffffffffffffc3fd70fd71f603f60dd0317dc3ce2072383838db019b0628101e40e21
  | 3, 0 => 0xfff6fbd6f6ffffe97b9cb6a0c486861a410a400000000000029a84943fffffffffe492a48954bb7febdf3e81c781c704fe04f917e7e11f18ee3f3f9f3f7da0fd83750e0f3871cc8041204140120010009000000001b01868184096c09722b4fc33e39dffe925295bfffe922425fffe56f0
  | 3, 1 => 0x924925292dffdefefdffd20050837ffb7deb7b7ffff4bd8c5ffff7fe524bfffc001b6d7fffab46d7fffec0000000000924adbb41012bef7f0fdbefedefa27f027c8bf3facfce7ffb7ffff9edbfd5bf6ffff867e73be038f828e09fc09f22fcec33e39dff9effdeff6ff56fdbffff19f9cf
  | 3, 2 => 0xffffdadfd2ffffd913403fffaf7cffffffffffdb6d5b52fbffd07e03db6ffffff4a400248950092821012d80c340c2000000000005a1950c8924925292dffffffffffd200508349201080127ffff4bdce49002041124bfffc51d2497fffd23257fffe3248000005a049400002580000000
  | 3, 3 => 0x4bf1d3f1c7d80fd83740c0ff0778edb7fff816a5b7ffff0d64affffc12480dec00004940df820003c03e0493f909fa5f921f903ca7ffffeff1c7d863d891c731f86634620100141049084927fce7e7cfec9002841b6da4dee4b7ffffffffff483d43ed24804a405a06de06fc3580000100
  | 3, 4 => 0xb6d0000dadb6da0001f7f6a000030000000000009280ad040007807c19038e0384096409322b4fc23e31c078283c28fb01fb06e8181840c21f3cb7deb7ffffffb7fdefacae6d6fe073f273d13f813e45f9f867e73ffb7ffdbffe492a48954b92821013ffffffffffffffffffffffffffff
  | 3, 5 => 0xfff6fff6ff036f037e1aedffaffcf1c13ce13b71c6703cce5ceff7ff6c028b028e09fc09f22fce803c21c383b0c1b1038e03f00c60e683242d80e3e082827f027c8bf1200d08301f8e0f8e3ec07ec1ba0605002007ffffffffff693f68dd4b92821013ffffffffffe79de4fbbdf9d5cdad
  | 3, 6 => 0x24900006d2000000000024a00004f1f13cf93bf1c7f03fce7c65f36f6db40003ae2db680002dcda80001c036181a184000000000001e60e31fc0e3e0e386ff56fdabf3f5ffbff36dfed6fe97e487e40f29fffffbfc925b211b480000000000b7c2bc13fffb6f7b5b6ff56fdbffff58f1c6
  | 3, 7 => 0x93f1c1f1efda4fd83752c0f3071880d8e0f8e16c02ec1ba00079838c58609e70949041381e020a32b9b53ffffffffff6fb56ddbffff51f98ffc0e3e0e3827f027c8bf3f0cf8e771c13ce13b4186403c8c5045426a406c3034309201520480003cc1c63fc9e7e5e7bffffffffffec01a10e
  | 3, 8 => 0x2d1c161c7d80fd83740c0f00700b6dffffb692492ffff0416fffffe5249b6b40000000000000257ebde1e796fbd6ff2495244aa5c101080903f1c1f1c7900a902540c0a00400ff271f071e93fd13e45fff867c73924804a4001b6d5b76ab46d7defedb0006c00504fe04f917e3618f1c6
  | 3, 9 => 0xfd2efede3827f027c8bf3f5fffff124fe427e97e487e40f29f707b03ffffffffffedfeadfb7fffeb3f39fffedf7ada5ffffd2f7187fffdffde49ff84ff2ff90fcc9fd3ff8ffc7f1c5bce5bb79c6783cee5c65736b7fffffffffe4dbe4dfd6b92be13f3b6c06f605a049404482580000000
  | 3, 10 => 0x924000092db6da0001f7d20000037e873fe71c33fa73fc5f9fa77f7b8927f213f4bf243600500ffc2bc13f81c341c204fe04b014a7e19f0ce00014161470000902540c0000400a4924948002492b6ed0404afbdfc12038f8200096c09f22b46c33e38c0000000000db6adbb55a2400a106
  | 3, 11 => 0xa69fe94ff6ff9cfcf9fdbff0ff87ffffffff5c7fffffff5f9fffffffbf27ff93febfb43fa07dcffc3fc1e0000000000000049915a0000a106ffcf7fef7fffffffffffffcefef7fedffffffd7ffaffffff9fffffffff03ff938e1bfc3ff22fcfd73ff9d24104a1059cff9cff37f2400a106
  | 3, 12 => 0x25202d0000026c1ac00000800e06030604023803c01183820c10bffffffdbdbfffffffe72fffffffbffe9252901fffedbb55a7ffef7f6fff5d3f5c7ffffd93740ffff2f78924f4407487e483640529ff87d83871f618f624410848110910800000481e101e21f921f903ca7e01f00e
  | 3, 13 => 0x249fc84fd2f080f001c43ce0e606ffb7ffff9effffffffffffafffffbffffffffffffffffffffffffffff6da0001fff24940002a5c9400009240fc84e106c90fc80a53f50ff077e071f071c13f80180091f8654323febffff9fbbff7fffefeff7ffffe493fdadfa5fb6bffffda7fe1ff0f
  | 3, 14 => 0xfffffffffffffffffffffff0ff87ffffffffffffffffffffffffffffffe7fff3ffbfff3ffe7fefffbffde00049084a4000000000000010809fffebe9eb8ffff4b12123fffab7c69a5bef496ffffffffffed257b69bfe39ff39fb8f3389e67af32b9b5bffffffffffffbdfdfbfffff5ffaf
  | 3, 15 => 0x249d800d80fc90fc81e53ff07b036db7fffc96ffffffffffe9006a41bfffffb7febffffff6ffcffffffffffe96f695bfffe96fc35fffe57f0fffd929d80fffffd93e53fff7b7b7fffdfdfdefffffffffffffffdffbf03cf83ce3ffc3ff27fcfc33e39dffffffffffb6dffffeb5c941a909
  | 4, 0 => 0xfd2ffffe384b65fffe1a2d5ffffc49241204147fffb7ed5f89002841a402494a0a1bfd7fffafc4801420df7dffff6fffffffffffff7bffffff7dffdeffffffffffffffffaffd7fffffffffffdf7ffffef7effffff4002494a403f6d7ffffb44801420de796fbd6ffffffffffffe501a90f
  | 4, 1 => 0xe79ff9cff69208902150a4a08404c927f6b496ffffffffffeda87fc1bffd2ce5293ffffa5ee72fffdafe92012481251ffe1ff93fe2400a1069249000900fffffd93e5120050037fffffffffffffffffffff757b6bed0000038e09b400002dcd800001c4920001fa569200003ca6d40000f
  | 4, 2 => 0xffffffffff936ab7ed5aedacfce4ffffffffe97ffffffff69fffffffc003f212403f243f207946d43fc0dffedf7adedffff9266217fff5ef9fc0e3e0e3826d02680b73f00f807020ec006c00e080e403083980c80bfffffff6b7ffffffffffffffffedfffd353d21fffedb254a7ffff6fe
  | 4, 3 => 0xfe0e3f0e3ce7fce7f9bfbf0cf8e736dfffffe97e487f52f29ff87f83fffffffffff4d3bc9f56bb3ab9b53ffed752d61fffed2b5387fffd7fcffffffffffb3cab26ddefca8e4c6fffb6d6b697ffff489c21ffff7bf79e7fe73fdbce33c1e772f3ab9b5bffffffffffe79de4fbbde941890d
  | 4, 4 => 0xfffffffffffffffffffffffffffff3cffce7fb7f4c7e50fadff87f83ff239f939eb9fc39f26fcff33fb9e0012001201200120028000000000ffffffffffffffffb7f7ffffff7f88248214848e398fc331a1000800924bfffe403f6d7ffffb46d7fffedffedb5ada5fffe9224007fff5ef9
  | 4, 5 => 0xffffdadfd2924a90014024a08404fffffffffff9657912eb7e7073037f03cfcb8e1bfd7fffafcfc33e39dffffffffffb495fd4aa5dbe1fe09240e080e100000000000240080047f6fffb7fffffffffffffffe7ff3ff038f838e08f00892278f0238319ffffffffffffffffffffffffffff
  | 4, 6 => 0xfc0e3e0e38036027c81a2d0cf8e47fffffffffffffffffad7ffffffe7ffffffffffffffffffffffffffffdf7fffffedff7bfffffb7fffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 564 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 564 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 564 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 564 then wireAt i else 0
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
  | 6 => 14
  | 7 => 330
  | 8 => 355
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf6d62873d9e307b8d61ba3a2c81c3b26bd4b0b7ba506a46ca4d2a2538c242d618bf608444149424a1a0099d91471891c13c0e4d50279549d
  | 7, 0 => 0x2fe6a9472f3605002cd3970b2cbc7aba2c1954252bf013192ba14e5f2ae907422a9d14172a84f4352a6230c029872c71292cd8e729018c11282aaa3b27658a0526cf67d324d1ae5b2490f63623ec7f89228d49a222776461226d89732239875a221d02492192358f208cfc252086e9f0202c095d1dd37b561d79596f1caf01861935201219011df9162a77ff146ac20b146759381320f996130c415612f79db51297dbf8124b489e120d0f3e10cb24df101631ce0f6354fd0f00ef090ce5b7c40c703de10c18f2de0aec1de60a6cb8d80a15f3e7095ced4b091783d608c240fe0891d3ec0876b70807c4f17b060a6a3f053fd13904bc783902af43b6002483ea
  | 7, 1 => 0x63e0daa36275014361c4ca095fc444005e7a70745d81b6995d2738d75c664eda5bb5aa935b5bdba75a91c5055a659f5159f643b959b50b9859a76ea15829c5eb56bbf29755e5f96d54ff3522549072755476faa351ff286251faa8424f3dc68f4deb8f024ddd2f934d599d444cafc42b4c574a4d4bb054c54b49022a4a1e2fb0498b73c2494dc8ea494aa0a1483e998a46c8399046a7880d45553f884238d4a842281bed421dfd19420c42fc3ecaee313ebec2ae3da1925e3d6d90453c7aba583c5a87423bdd40a63bb7bdcc3ab1f0823a3fb75d39a231d3395d73d2393e2975391876fc390fc926373c43c536e9b4de347febe23315346132f7a62630e75748
  | 7, 2 => 0x8ff1716e8f7116658e9fe9448e446f9c8e112fb38da15e9c8d44168d8b313f378a6c67b389a815928955c37588a004c2881bae0987ef607b86be76698698f625868e9052864f6fe9848f9194846045eb83b3d10982f8317e82649a208146080f80b06233809a2239800163fe7ed72b9e7e5bbcb07ddf8e827dc3de7e7d6d98b07d0061bb7c35fc257b92d5907b6994847b4e07a07b2df68d7a4dbe1a79fe75a079d4591d782d25ae768628ac744b2fc6743d0d7a7318b35072c5d439722f1a6070833a4e6e295eb96da735336cf2dada6b7f01cc6b606f4e6b04a41967fe436467a26e0d67506bad673ef01565a3f96a64e7d4c564e4a61b641f140363e67dd5
  | 7, 3 => 0xc610d8dfc5c6048cc506b13dc45af3f8c3b68ee5c10ff2eac07bc497c047c27ec03691f8bfec9735be31eb63bd343ab3bcd86f7ebc2492beba7e2584b777c4cfb75a353eb7599c14b73af671b72f2cf1b6b87180b5a4d64fb2115aa0b1bad7c1b17be717b096b845af18598aadc0bf04ad3ce00bad3007c6ad0c770eac65906aac5bd2c7ac3a708aab4a57d0aa0b4670a9873909a8dbced6a890d603a7a34756a7732e94a76b286fa5efcd55a5b7b460a53e5d47a454e127a3ead092a17419bfa11e80c9a11191f49ee8402f9d693aad9b0985389a552cae991a769d97acbdb1979656a297332a14957ed42b9250f5f591d86e239127c9dc9113a2ba909eb996
  | 7, 4 => 0xf4a87c20f494a606f477ebd1f4182a96f3e928d1f3cf99bdf2eaf353f264f621f10f8f43f0efa983f0af8180f0980234ee587d50edaa811fecfb6a2aecc76811ec63bf3bec44e646ec3446d8eb5b6847ea43a18aea27aeb4e9ac242fe892bc86e804970ae5d3c32de3ae8bf7e2bad37ce2a2270fe2989782e270f368e144e1cae0943642e0277a65e0183b01deea97d0debad3e1de5a3219dc9f5b07dbfb299cdbf4f892db57c61adb126aabdaeafa2fda208f12d9ec8cf9d969bdaed8c02ba6d75d54e0d70629ebd5f04245d3eace02d3984e2ad17678aed02833baceb9b6ddce860bb7cdd53e1bcd955fccccf611f9cbd10b56c861f688c639282cc62dc337
  | 7, 5 => 0xff8e117afcef2995fcd4e632fc5978d2fb762a92fb3a3182fa7ade33fa72eb9af73aca35f53ae9b1
  | 8, 0 => 0x31e4c1ee31cd2cc231caa44b3157935130f8a7682eaf12402e8161812e1d54c32dbc729b2c6d94d32c54b4db2b6edaf12a92cbe42a134ad929d9da5e299e18fb298a64c92946da2728c93b4a281f543527b71d74264ef7d7263c19f424ebbc0223c8f7f1227957f71f521a9e1f233dd11cb620801bfa5e071aea0a4d1a8a871e19cec221194af0fa168f19c1166637bb165c071915d593211467593813d5d67113753dcd13741cbf12afea6012859ef0120d0f3e1133706110fb98ac0f0eb80d0e0eabe20dd52f760c773f860b0609310a944c7d0a7c280e0a79ceff068a02260542e9eb053879fc02364b0c01dbcf0800e490f200e34df100cfb35b0028e6e6
  | 8, 1 => 0x5d17cb925bc117205b0107145ab1743c5a9e160e58d9d417586cdc5d57b36da456cab36254c439e7547a381d53a138d5536d36bc53064a7252d9dbb35288adbf51e8ca4850a5f51e4fb656414d8b8bdc4d654bd94c976bcf4b8bd0864999d4f84881287348262bfc47e83f4847aeab8246710d20455186bb4518904744bce07c44a1f91243007ac44273a13c426ce24241bedf3841579f7d4127055141063c8740c7e707404bf1993ff68f7c3f3c68383f2f8ff33ef803273eaffdf93d421e443c82caf53c1a0eb13b6409d33acd677c3958a0f3394fb8b4378e462f375cae673674907335758c3a353ad8eb343d60ba3380ffa7326090e2322fe9df321af598
  | 8, 2 => 0x81a96b4a80f867437e6dab6a7e29b6107df89e587be7163e7be224367be06ce07ba151157b9511f57a73dcc57a72d59579eed83c775fe21d76f5200b769239d87656ba3b76104223758352767506df3b74a1af3c748f851c73ce2ab673c806ee737eae2a723112c2716e180b712eded371219ea570c409cc709007b36ffad12e6ff842d26fdeeb236efb5b9c6ce1db266c7230226c21c35c6be59fe46bdfc9916b6945db6aa6156169a020e9696c7d4d68cac957687be4eb670c27f966a00faf6673a3f3661c891c65a9e554657e3cb1653f837664fe0ced63edca6b63e0daa362c0d36d623d59bb615fcb715faa0f485e7a70745e46c38d5dfdfb1f5d931383
  | 8, 3 => 0xb8c5c946b8a6039ab5c96880b54ee1f2b5416367b36f1e86b359fd8cb2f317fab2840b19b1c03c6daec60e88ad2b887fac03c689aba72f48ab8343f3ab2c30bbaa8f5ebaaa179779a9167427a7d6ccb2a7a34756a693bdeea570bcdca54897d8a31aba40a2856c09a02f27be9eb0b8559e3da5289d5b548d9c702a6a9a6fb155978a38e596d0746a95f6170295cf9faa95beaa369575775e92e93b1e9222e770913ca0a89073265d8fd5b8278f50254b8ebcff4e8e6174548e53f6198cbc55858c564a1f8bfe1f158bf9ac1f8bd5dd3d8b44b64e8a80765f890870db87d44ae6873abcfc86ca8c498584a56f85618e778552cf17847d64f584515c628245fc6c
  | 8, 4 => 0xe90c618ae7484ecae5b9d19ce4c3df4fe39c45fae2699555e25122e0e1b418c1e04b7191e02ff8c6e02eee7cdff6d8e6dfdc66f4df7e4a35df632782df3590d5def13f23dec9a6b6ddcd7784dcdb46dbdb194a79d9ce1a0cd8bf007fd8a178c2d5785759d422d79ed3261dd9d2ffd68cd2ef6187d170931fd12c9509cf539ec1cf2bfc21ce88a557cbc2a3a1cb56f0a8caea6e3dcad798a1ca247a61c74fc98cc749d4ecc6961c3bc65c11b6c42f1e97c401c7bcc30c1d85c2f82f95c2938dd3c2838668c25b793ec1c7c6d9bf932072bf203be4bf043721beaa9bedbe3cff8dbdadf2e6bc61b383bc25a7b5bb004d94baf6b536bac7e909b91526ddb8d96746
  | 8, 5 => 0xff4ee851ff42f187fe27bbcafe120a71fdae81a5fbb7c077fa15893bf9cf5244f9305a69f8213c27f6ba45b7f6b1a46cf65a6128f4ea3e47f4d53b27f4062968f3b5d1abf2d2750bf27bd459f2721ab8f1585dc2f110d2ecf0cb414af09436cef08bbb4af023cf4bef56e089edc89cd9eb937f53eb6e52dfea6b2033ea52f08fe9b0e5b2e98d012ee98519f3
  | 9, 0 => 0xf4ea3e47dec9a6b6c2f82f95aa179779a31aba40227957f712859ef0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2302a900060d52000c19240000000006302a900460552008c0aa40118154802302a900600c9200c219240118154802302a900600d5200
  | 7, 0 => 0x1420000028400000708000000004000000000000000a302a9000000000200000000000184000000000000000010000000000000000000000000000000002182000000000c000000180000000002182000015440000000010000c1000000000600324400000000100000002002082000000000800000008000a100
  | 7, 1 => 0xc200000184000000002001041000000000600058400000000200000000000000020000000c0082080000000018c0aa40000430400000000180000002000000040000000c00090800004c100000000040000000c002a8800005510000098200001304000000000800000040000000400000008000000180002100
  | 7, 2 => 0x2c200004104000000000000000008c0aa4000000000000090800000000200000004000000080000000001041008c0aa400000484000009080000000020000000400000010000000180055100000000080000000000000018000000400000004000000040026080000000020000420000038400000000100055100
  | 7, 3 => 0x3080000000020000000000000010000000100104100002082000000000400060800000000400000000000000080000000000000008c0aa4000004840000000018000000000000008004304000000000000021000000000800000008008208000006100c219240000000000000000200000004
  | 7, 4 => 0x4104000000002000161000001c200000000080000000000000040000000400030400000000080000004000aa200000284000000000800000020000000800008400000000100000004000000000000840000050800000e100000000080000000000000018000e100000042000000000c000308000006100
  | 7, 5 => 0x200048400000000100104100000000080000000c000000000000004000000040000000800000010000a100000000000002840000608820000000400000002000084000007080000000020000000800000000000b080000000020000c200000000100000001000000020000000600000008000b08000000002
  | 7, 6 => 0x242000000000800070800000c1000000000180354800000000100000000000000040001840000000000000000400000000000284000001080000000010000000600000008000000100000002c0192400000584000000000800000020000000200000000000000200000000000aa20000154400000b08000104100
  | 7, 7 => 0xaa2000000000400000008000e100000aa2000005840000030800000610000000004000000080000001000021000001420000000010000508000000004000000000000000800000010000000100000008000000100000001800000020000000200000004000000100002100000000000041040000090800000c100
  | 7, 8 => 0x400000010008208000012100000000051815480000070804605520000000008000000100000001000000020002c200000584000005080000061008c0aa4000000000800000010010410000000002000000040005080000000020000000000000010000000200000002001aa20000000004000108000000002
  | 7, 9 => 0x200048400000000100000001000000020000000800000010001610000000000000000080000000800000040000000800000010008208000104100000000060000001000000010000000200000004000000080000002000000040000000400058400000608000000004000aa20000000008000000100012100
  | 7, 10 => 0x200000004000484000000001000000030000000600000012302a90000104100
  | 8, 0 => 0x100007080000000020000000000000008000000000000000000000040005840000030800000000000000000000000100000002000000000000000400000008000b08000000000000000000000000000000000000000100000008000000080000000000000000000000400000008000000180002100
  | 8, 1 => 0x8000000200000004000000000000001000030800010c1000000000400000000000b0800000000000000000000000000000001000000000000000400000000000000000000000000000000041040000000018000000200000008000000000082080000000040000000200008400000000100000001
  | 8, 2 => 0xc2000000001000000008000000000000000000000000000000000000020000000400018400000000200000000002082000000000800600800000000400000008000000100000001800c9100000000080004840000000000000000200000004000000080000001000000040002c20000038400000000180002100
  | 8, 3 => 0x1882000015440000820800000000400000000000000100000001000000000000000000154400000000080000000000000000000000800000020000a100000000000000000800010800000000000000000000000000005080000000020001c20000058400000000200000000000000020000000c000000000000002
  | 8, 4 => 0x24200000000080000000800000040000000000000004000000000000001000142000000000400000000000000400000000000000080000000800000030000000400038400000000200000004000000080000000000000008000000000000004000184000000002000021000000000000058400000000200000002
  | 8, 5 => 0x8000000000082080000000030000000400000000000b08000000001000000000000000800000000000000100000000000000100009080000000030000000600038400000000100000004000aa2000000000800000010000a10000000000000184000000000800000000020820000000000000000000000002
  | 8, 6 => 0x80000002000000020000000800000010000000100000002000000060015440000090800000000000208200000000080000000000000020000000400000000000000000016100000000020000000000000000000000400014200000000080000001000000040000000400000008000000100000004
  | 8, 7 => 0x400000000000000180000000000000000000000c000000200000002000000020000000800000000000000200000002000484000000002000000020000000000000000000000000000001000000000015440000000000000000400000000000000000000002001041000000000200028400000000000000004
  | 8, 8 => 0x200000010000000000000000000142000000000800000000000000300000000000000080000001800551000000000600000000000000000000000000000040000000000090800000000400000004000000040000001000000010000000600038400002a880000000000001420000000010000000200000004
  | 8, 9 => 0x800008400000000080000003000000080000000c000000180000004000042000000001000000000000000300000008000000000009080000000030000000400000000000000000000003000000000000000000000000000000000000008001544000000000800000000000000200000000000000000000002
  | 8, 10 => 0x384000000000000000040000c200000000100000000000000040001c2000000000000000000000000200000004000000080003080000000020000420000000004000000100000000000000000000000800000010001210000000006000000100000001800000020000000400000000000000200000001
  | 8, 11 => 0x2000d5100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 194 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 194 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1154 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1152 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1154 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 875 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 875 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920919879198806034708172898304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100613__k11_aux

theorem PEqualNP.Outside.V_meta_100613__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919879198806034708172898304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919879198806034708172898304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100613__k11_aux.upper, PEqualNP.Outside.V_meta_100613__k11_aux.lower⟩
