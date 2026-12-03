import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131938__k11_aux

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
def goal_11 : Nat := 0x66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff66ff
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ffccff00ffccff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff3cff
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x66666666ffffffff66666666ffffffff66666666ffffffff66666666ffffffff
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xccccffffffff0000ccccffffffff0000ccccffffffff0000ccccffffffff
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff36ff
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x22ff66ff22ff66ff22ff66ff22ff66ff22ff66ff22ff66ff22ff66ff22ff66ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0ff3cfff0ff3cfff0ff3cfff0ff3cfff0ff3cfff0ff3cfff0ff3cfff0ff3cff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x6666666666ff66ff6666666666ff66ff6666666666ff66ff6666666666ff66ff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcccc00ffccff0000cccc00ffccff0000cccc00ffccff0000cccc00ffccff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x36363636ffffffff36363636ffffffff36363636ffffffff36363636ffffffff
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3c3c3c3c3cff3cff3c3c3c3c3cff3cff3c3c3c3c3cff3cff3c3c3c3c3cff3cff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x22226666ffffffff22226666ffffffff22226666ffffffff22226666ffffffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f03c3cfffffffff0f03c3cfffffffff0f03c3cfffffffff0f03c3cffffffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf2ff36fff2ff36fff2ff36fff2ff36fff2ff36fff2ff36fff2ff36fff2ff36ff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x3636363636ff36ff3636363636ff36ff3636363636ff36ff3636363636ff36ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x2222666622ff66ff2222666622ff66ff2222666622ff66ff2222666622ff66ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f03c3cf0ff3cfff0f03c3cf0ff3cfff0f03c3cf0ff3cfff0f03c3cf0ff3cff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf2f23636fffffffff2f23636fffffffff2f23636fffffffff2f23636ffffffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf2f23636f2ff36fff2f23636f2ff36fff2f23636f2ff36fff2f23636f2ff36ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(8, 0), (11, 3), (8, 9), (8, 10), (11, 9), (11, 10)]
def r1sG : List Nat := [8, 11, 8, 8, 11, 11]
def r2sG : List Nat := [0, 3, 9, 10, 9, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x767389af56e9824e183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669a84d326883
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
  | 0, 0 => 0x32cbfc8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8abc595
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 0), (8, 10), (26, 10), (24, 16), (26, 18)]
def r1sG : List Nat := [8, 8, 26, 24, 26]
def r2sG : List Nat := [0, 10, 10, 16, 18]
def mpG : Nat := 0x1f
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73f4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60d6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_35 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_35 : Lower dom_35 roots_35 goal_35 5 :=
  lower_iso isoMv_35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

namespace S_15
def pairsG : List (Nat × Nat) := [(8, 0), (11, 3), (14, 6), (15, 7), (8, 9), (8, 10), (8, 12), (11, 9), (11, 10), (14, 10), (14, 12), (15, 13)]
def r1sG : List Nat := [8, 11, 14, 15, 8, 8, 8, 11, 11, 14, 14, 15]
def r2sG : List Nat := [0, 3, 6, 7, 9, 10, 12, 9, 10, 10, 12, 13]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 2 => 4
  | 3 => 24
  | 4 => 23
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfa5d6fa6df45efc4d694f0acc0f874f1
  | 3, 0 => 0xfea2978feef5b65bd40ef74fc4e359f2b46b5b078f35baf57dd813d27a5004a26e2b38f16dab7cc0618ae66960136b2a5f12eed3580f01054b33d9a445e335fc301c59c22553b1361a4f196518d2ccbd16e85d9e0e416ab70c23f85f069ebdb5
  | 4, 0 => 0xdb1d550ada196314d6a36d83ca7ea1d2bc66d40bba69c768afe958d1a7874285a45c02fda13a0e91a039923a92d8c4a78c6fc2a37526359e6d6b171d6b258363667a549d59f970244b491f3c33abd980264c4709088a97330541c505
  | 5, 0 => 0xfd8d7772fb906acfef2c2d88b64cd90561952de6366ccbf516bd30490c3cc1b2
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafaccc83300fa00ccff0500faffcc00
  | 0, 1 => 0x5fffffa00fffac8cccc33330505ff00
  | 0, 2 => 0xf0f0aafff0ffaaaafefec8c833ffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x21488320088202
  | 3, 0, 0 => 0x81c068588d0b799d4d322da680acd0729a08a341c66b4b4dc4599c0d30ada6862cd0a49a0e63
  | 3, 0, 1 => 0x4100671b4dc701a0093811675050d1391a0f13
  | 4, 0, 0 => 0x45e85441d724020ea30208b341d60445c744b828d441c8b4720eb4021693020e03b8e8d441d694455744baecd4820eb4
  | 4, 0, 1 => 0x44ceb441d6a445e91485c144bd14d401d6d341d6d4
  | 5, 0, 0 => 0x22f45200083acd175828a045c144822eba2a2eba294175d1a88bae8d5
  | 6, 0, 0 => 0x45d744
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8ef8e071f8ef8e071f8ef8e
  | 0, 1 => 0x71fff000f8ef8e071071fff
  | 0, 2 => 0xe0c98ae0c98af8ef8e071fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcde32ecd0cd032f320cdf320
  | 0, 1 => 0x32fffe00fcde32ecd1321ff0
  | 0, 2 => 0xc4c89fc4f89affe00ecdfffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 3 => 1
  | 4 => 12
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfb906acf
  | 4, 0 => 0xb8721ccb94c51dbf7b9564e87b7c05a557e3d3b0512186813454c67b249e88d419499c7c18e2740f12e32d290b6ecffd
  | 5, 0 => 0xd5ebc12672cf6ba865c52c3b5a09177657e3d3b0402082922c89b5bf25155893129291b90fdaabe907006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180100841010a100061010210000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xacd1ab8d1
  | 5, 0 => 0x30006006
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := (range_split z3_0 z3_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (11, 3), (8, 9), (8, 10), (11, 9), (11, 10), (26, 10), (24, 16), (26, 18), (27, 19), (24, 25), (27, 25)]
def r1sG : List Nat := [8, 11, 8, 8, 11, 11, 26, 24, 26, 27, 24, 27]
def r2sG : List Nat := [0, 3, 9, 10, 9, 10, 10, 16, 18, 19, 25, 25]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 3
  | 4 => 29
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x957de9316731a7220668ab3d
  | 4, 0 => 0xf27bfa63e079c4b9d720a190d25790e7cb9141e8c2fc9e81c243b92eae28ec0eadb204769bd8977296a2f6658e6c8a8f86753f207b8303836856b45665f1de7163db362253f91fdd4bca590d44d7bd3b366700bb2f21c886244aec102265cf4c1e6d88a109e861d307df52b504c059f7005d0e19
  | 5, 0 => 0xfe59022bc60a764cc1344ad2ae4ac3c69dfa85c57ca810b76a5fbd6e551e2d114dec47603aa712f8256ff9442543baa6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30f030fa0f0a0ff0f0000c000c005000500f000f00e0e0e0ec0c0808
  | 0, 1 => 0xa000a003030303f0f000ff0f0a0a00f000ff0f0303c0c0c0ca0a0a0a
  | 0, 2 => 0x3000300c080c08c0f0c0ff0c0f0cf000a0050505050000505f0a0f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5218ca41988203
  | 4, 0, 0 => 0x2910b42892345090e42a4cb42d088460888414d2842889241251142c0884289ee46082946892846250b4509284289074
  | 4, 0, 1 => 0x2a64b428aa846a50b42888f42a1cb428917412408428ac842d50b46090e42892642a5eb428a4e4
  | 5, 0, 0 => 0x14487214414a1405125e802888842892872944942d4054a1685a09285289244281824a10b01250a0289324
  | 6, 0, 0 => 0x289284
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x48da32fc0b725cdfffb72b72
  | 0, 1 => 0xa3248dfc0ff2000fcdb72a32
  | 0, 2 => 0x48db72b72fffff25cd00dfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf97f97f80068068c7cf7e302
  | 0, 1 => 0xc14c95f83f96383f9536ae16
  | 0, 2 => 0xc1426a3ebf7ec141e9069e7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 3 => 1
  | 4 => 29
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6ed5b12a
  | 4, 0 => 0xe8099122da929903d8d7dd0cce67779ac7a911f7c2c34fedc1bc9e2ac00215ee9ff375079d277db19ad1e5af99175d7383be0b9f5eb3e0195dad2e565bf2a61a4ac3a74a49f520c849091f0e48bb714d3ea208d73734731c2a5923dc205d852e1935ddc717b7505c0d9cccbc06d8a0f2051e18b6
  | 5, 0 => 0xe0c836d4dfc18511de06fcd5b685cbe29d824dfa9d277db17ce430df6a603d985ca6efbe39a0613537e5d8f91a9db4f60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100021008410006100000010a10000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x2c145680d95b452d500689
  | 5, 0 => 0x80012
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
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

namespace S_30
def pairsG : List (Nat × Nat) := [(8, 0), (14, 6), (8, 10), (8, 12), (14, 10), (26, 10), (14, 12), (14, 30), (24, 16), (26, 18), (24, 28), (26, 30)]
def r1sG : List Nat := [8, 14, 8, 8, 14, 26, 14, 14, 24, 26, 24, 26]
def r2sG : List Nat := [0, 6, 10, 12, 10, 10, 12, 30, 16, 18, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 23
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5ce55e6d
  | 3, 0 => 0xf742934bdeeb11e6d2a88f6bbf486d95a421187a983ff3381e3faee30729c18d004299a5
  | 4, 0 => 0xf2e9efd5f07cf129efabf947e4373719d727352ed3935756cbe2ed49c3293a96b8ae3f5e990b9b0d943eba597e120ae477afaa89749c16086c6b62a461c2f0b04a57495f432e78673f13017a322ed3841903966412fb66fe03d9db6a
  | 5, 0 => 0xecbe9476e7827bf7c84f0f71bc639874ad69f7798dc753288908f2205afd4e8e571d9d083c68d64537ea3082
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00ab5554015682aa82ac4444444aa00aa0141414142a80088050005000
  | 0, 1 => 0x22222222140014002828282d55500008800880155544556aaa888055551111
  | 0, 2 => 0x151515152220222011001100aaa0aaa045544556aa22aa244554455
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0x316e340da6c2acd0301a862348c46811ccc5218c223
  | 4, 0, 0 => 0x64c4b4611a7460087460ded460c52430887460c0f430c4446444b460a07460967460c50440c44440c4f402062360d6d4
  | 4, 0, 1 => 0x60c55460c8e460c54460c0b4614874609e7460ca44
  | 5, 0, 0 => 0x18221d183111ea060c4f464c6222818323500c18088c1d84456446222b06222d583110ea060c4b4
  | 6, 0, 0 => 0x60c444
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf200d2af2fff0d2f2d0d2
  | 0, 1 => 0x50df2df2df20af2f2df2df2d
  | 0, 2 => 0xaf2af250dfff50dfffaf2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x303f83fcbab6cfcccacc8cc8
  | 0, 1 => 0x549034335f808b4fcbfc8fc9
  | 0, 2 => 0xefe8b6448cfe74befebb7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 3 => 1
  | 4 => 30
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x40e919dc
  | 4, 0 => 0xe9564709e25154a7e17a4c91d34ba273c8c87686c4e6c204bd212104b3a8fe22aff159d4aed35627ad466edbaa01aa0c8c7432018a5f05bb844ef03b63a7ba1b56d68aea414895f53f38351638f17f383481e3152d9ffeca24531d1e1cd96c191cd910f019065d3c12a03f700ae0a10a04b078cd01f3f8f8
  | 5, 0 => 0xe374b20ee17a4c91de11ff24c9b6fb73aeb30c78a757d74d8f106827586372364f93a7ba4f65886136e74ff5360efcfa36044e10268f6411075bf78b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010002100000010a100841000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1a065886c72ac3bb422c611
  | 5, 0 => 0x104000800
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (11, 3), (35, 3), (8, 9), (8, 10), (11, 9), (11, 10), (32, 33), (32, 34), (35, 33), (35, 34), (40, 41), (40, 42), (43, 41), (43, 42)]
def r1sG : List Nat := [8, 32, 11, 35, 8, 8, 11, 11, 32, 32, 35, 35, 40, 40, 43, 43]
def r2sG : List Nat := [0, 0, 3, 3, 9, 10, 9, 10, 33, 34, 33, 34, 41, 42, 41, 42]
def mpG : Nat := 0xffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 2
  | 3 => 13
  | 4 => 11
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2002282d038963a8
  | 3, 0 => 0xfb5b2309f1406fa8a4915e0b5bdd55e94ba2da07461ce7f33e24e681383c9e4e2b0f086221a299651f75d1e7051390eb04c56361
  | 4, 0 => 0xd27c8c12d0be662bd0320fe5c2f1d9727fdce9607da013c763dd50283b06108e360d52b13140990b2545a298
  | 5, 0 => 0xc26cf6d0b1a546b7ac09f1804f517d914d45e487
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0f00000f00a0a00000a0a3030000030fc0c00000c00a0a00000a0fa0a00000a0030300000300
  | 0, 1 => 0xe0e00000e0e8080000080850500000505f0f00000f0cc0c00000c0850500000500c0c00000c0c30300000303
  | 0, 2 => 0xf0f00000000f0000000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1888202
  | 3, 0, 0 => 0x1861333dc6329ccc1419922333506c484d83299965332546911cca83998a43
  | 4, 0, 0 => 0x8c1a84018653324a7433d254024a738c1ee4619254324a14324ae4018a83324ad4
  | 5, 0, 0 => 0x11824ae58c1256a8006494e307a4aa08c12d4
  | 6, 0, 0 => 0x8c1254
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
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
  | 0, 0 => 0xffffcccc3333cccccccccccc3333
  | 0, 1 => 0xcccccccc3333ffffcccc3333cccc3333
  | 0, 2 => 0xff0af0f5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff0555c555faaa0555f55505550
  | 0, 1 => 0xfffc000caaa3fffcaaacaaa0aaac5553
  | 0, 2 => 0xff00f0f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 3 => 1
  | 4 => 3
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xac09f180
  | 4, 0 => 0x4effd82b4144b9063869959f
  | 5, 0 => 0x88bebc24859934fd6aff7d0454429f0f4c77250b3869959f36835fef126ce0d7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x384030808000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x24
  | 5, 0 => 0xc00
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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

theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 0, 8)] (by decide +kernel) (by decide +kernel) low_50

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_39 : Lower dom_39 roots_39 goal_39 7 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_46 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_46 : Lower dom_46 roots_46 goal_46 7 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_51 : Lower dom_51 roots_51 goal_51 7 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 7 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(8, 0), (11, 3), (14, 6), (15, 7), (8, 9), (8, 10), (8, 12), (11, 9), (11, 10), (14, 10), (26, 10), (14, 12), (15, 13), (14, 30), (15, 31), (24, 16), (26, 18), (27, 19), (24, 25), (24, 28), (27, 25), (26, 30), (27, 31)]
def r1sG : List Nat := [8, 11, 14, 15, 8, 8, 8, 11, 11, 14, 26, 14, 15, 14, 15, 24, 26, 27, 24, 24, 27, 26, 27]
def r2sG : List Nat := [0, 3, 6, 7, 9, 10, 12, 9, 10, 10, 10, 12, 13, 30, 31, 16, 18, 19, 25, 28, 25, 30, 31]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 21
  | 5 => 70
  | 6 => 40
  | 7 => 7
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbc5f8b2fb7b197cebcfe47dd6bca655b5580c60a6e309f49526f83691dd55b483502e5273d7e9bf72ca3e2f6f02d8ce6829e3b6567b1d0e556850b250d0595b505d33132cdce0d61575cc930f5036ba0c2d89fa
  | 5, 0 => 0xe1c6850fe0ba53aada0be0f8d49e6804d3237e1ece8c0ac7cd11c872caef5cd6c6296598c51bba08c1676c60c15454a7bdf3e4bbb62ecef7b1d78000b0f49552ae8e567ca0185de9988bbe57922dcfdc91dd55b491a35b7d896ddaa081a8c4dc80a2d5e27f2e5caf7e873d227c9da73d763c4ad8731314207016b4ff6fe798f96d1c736c6cf4083f67c7486c5c8c76f75aee2a8958a222a7584c505057ccb1cb505d331349795193452c19bd41b640bd3e8d0a053d071a813b90aae4386dfe2434bc283733413e512e51e152290e222e28066cdc2346a7b02181adef1ee71c07173f53f7164c8f2a14f3477810a60fa20e91eb130bfa201a07a9883900361e1c
  | 5, 1 => 0xf5ed767bf4881813f357a2a1f2cc3cede3d1bd28e1ca7074
  | 6, 0 => 0xf9523c9cf269d9c2f1063df3efbbfc50eece15b8e42ed18dde17f42ad33acc35bfe4b3a3bdf3e4bbb799c159afa8c772aa9dcc29a2aeaeec992a284c9407bc968f7434a4840e858a7c9da73d7016b4ff6e28a4d169478eab60fc9c615e2e0e305cc09c6d528799f54ad7f59e497951934290eeb9428d0354362339011e3bac6714f34778129dfe45116b79041070a54c0e0ae49e031214e2019d2ee600dfd255
  | 7, 0 => 0xea902df2ceef2316b123b1589dcd98c692b4184b7f5dffb9258c480e
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00aaffaaffffff000033ff33ffffff00fff0fff0ffccffccffaaaaaaaa
  | 0, 1 => 0xaabbaabbf0f3f0f3fafffaffcccccccccc33cc3333333333ff003300f0f0f0f0
  | 0, 2 => 0xffff330033003300ff00ff0000ff00ffffff00cc33cc33cccccc00ccfa00fa00
  | 0, 3 => 0x330033ffccffccffff003300cc00ccf0fcf0fcffff3333ffff33ffaaeeaaee
  | 0, 4 => 0xff33ff33
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc2306408c44041481c6415008c40c21c041481cf414e1c040cd08c41482c040c200a414818441421c042481c041421c6414200440c20404
  | 4, 0, 1 => 0x4c230041480124248004414d08740c81c64
  | 5, 0, 0 => 0x155087014508c1945695200594554d08c54c83005145206294569520701595483005148004594554200a5148040514520c6145155201195754801650d520c19450870145
  | 5, 0, 1 => 0x5d520c0143548040515508c19535483005688300514520101c51481c0594554818a50050870105548040515520c6145207194515b300514508c1c0514800451432010145
  | 5, 0, 2 => 0x1481c07d43207014514204051457880045005207190308c01451480165143200294575520c0155248300514830719452070145155207194555b300515520011595480045
  | 5, 0, 3 => 0x14200a515754800a514804651435481c050c8306515a2002945155081014580801650d508c014554830f520c440514554e3005155200594354800a514230071595481c05
  | 5, 0, 4 => 0x54831101453423145148306715524800a514804701400c23004
  | 6, 0, 0 => 0x15520c004615508c0146148300294600554804050035483005155200294615520130061552002966005201014515520c01c615520700a6160548300600320c014501a54800a514804c014615520c01f6
  | 6, 0, 1 => 0x15e20c1c06005548016515e5481c0600520c194515520c0166005542300515e54800a615520c194601a548300516054800a60052070145005548004500508c0145148307014615520701460052002945
  | 6, 0, 2 => 0x15520101460d520c014615e20c014669520c00a61552070046005548306514830051c60057881c05
  | 7, 0, 0 => 0x520c014515520c01460055481c0515520c1c0600554800a515520c00a615e5483006
  | 8, 0, 0 => 0x55483005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe6ff1d49462bfc2000c8071ff080001e8339bfc752518a
  | 0, 1 => 0xa4a31401e83293dc7737f8ee6ff1c3201c7fc238807a0c
  | 0, 2 => 0xff08e23201c7fffff800000ff08003201c798200527b8e
  | 0, 3 => 0x1fffffffc20000000000f419fe11c7fc238d2518a
  | 0, 4 => 0x7fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0ce415f427fff0001f98dfffc01fafe13f1f397d6509a
  | 0, 1 => 0xada137a3e137ffc6fe3672ec1ce42726347e3c6868784c
  | 0, 2 => 0xfff1a0706343e3ff803800fffc01c7c637b1b0077c78d0
  | 0, 3 => 0x10003fdfffbff00083000ed6f09dffe347ffc6fd7509e
  | 0, 4 => 0x7cfff1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 4 => 19
  | 5 => 171
  | 6 => 177
  | 7 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe562daa9e25c65d9e215c2f3d795b7d2ccb2ff93cc630759c3765551a095a05299c37fe279ed8cbf73c9a33a638a985d58435d4154e392b253242f7646287a7126e2fd4a220a75bc04f40a9e
  | 5, 0 => 0x59ebe1ec57d4324753f9558e52f98c51515f7bc14fc8f1574f78f91d4e4ae9e64d0ddcb74a0511ab48e08e7d489096434829303c4653ee7344ae6f084290eeb941d7ccde41c3f7a83f4498f13de7bec13dd884753d97c687391e36e1385c361737b456823639448d34ade1b234673ecc345ec6f831347ec8310d06f9290cc5f128919cfb26fc623b2565d7d1237339741f16380d1f047b6c1ed9118c1eb483321d0d7b201cd971a61cb82c3b1b2261851afd8ee615c7d12a156a6feb14f3645611a34ed30ebb1d5b0e2c51fa0e1076140e0ae49e0dc07dda0abe8ed605b81963051c5c9504982cc603d62bfc0393932f032e4c67031214e2028d56e20027d797
  | 5, 1 => 0xb773511cb72358e2b5aa10f7b41709d3b3bf2c19b123b158afa8c772ae667b6fad2ea6f9aaec5edeaa9c66a4aa94d91aa9f8ef0ea91a4bfda7848147a6d1576fa575ab4fa4e80edea3e3d47fa2aeaeeca1ddfb089cfdc43e9caaa62f99b3e28599b1bed29903b80f98b3bfd59879f64a97b8fe7d92b4184b922f5a4b90a5b1078f7434a4880c69b6853f7c028483d16b844efb7283ff0338825e80c8812406dc7f90ffb87d6698987d16a05e7934792378a89cde77fcdf2d7684438b762b3720760eceff75aef6827268ee9b70efa1346f4ea54c6e28a4d16dafcd22684073cb6614385e65e1fc5d65ba88e3652bb4b764615af463f3ec2f604765eb5da95030
  | 5, 2 => 0xffe134b1fead6d16fa11ece4f8dd5c40f8c98e9af8799660f5d60d4bf333b5c6f2e71c2bf2765820efb6c97bec14fbbbea902df2ea7e7151ea2e7917e7580b59e73b5f7de42ed18de3a0fe86e32fd73de2ec858ae141c70fde7ef929de7b1a18db20f663dab46d3fda351340d147306eccd6147ccc3f0898ca49de83c9f9e649c9061393c8cbc670c5da0ee9c540f07cc5316579c29b644fc04f223ebe611210bc9273d1bc3d709bb78ef1a0
  | 6, 0 => 0x5809953c579c512c573d80645667333e5606e48855eec41155e50f08552de632522a38b65193853b4b9bf9d149a52f424975830c497069fa47bdfd5c462958ee420845543e4f75373cd9093b3ac89b3139a98732399c815f398cdb56377f2b0434868e873333773132d3405c31ac349430b117c62eb518e42e71161b2e0794482d72723c2d2c60c42c56ab272b00d0ed29d57b052956f30827b9bfe12565d7d12515df97243cd3962216817521e2c3d221c6893b1f2790551f16380d1e69702e1bc169981b578f6c1b2ce8521949af15151f25271463a74f10e6bb040e91fa400ae759fb09c4ccf50974d4bb086b510605cd3a8903732ac5015c1e97002ac174
  | 6, 1 => 0xb9e3b15eb909db86b7913fe4b6bbf2dbb3b5db56b23d38a1b1ed5575b0375f2aaf19960bade2fa2fab95585aa84eabcda6eef8b6a5b3c2f4a43b2752a365da49a252f922a15198b39ff48b659fd341cf9f9ebb499f6775559f5f58909bf035089b1ae7ff9a9a427998a56a4c9546424993cd9f949398e02491c7c61d902a004e8f5b40ab8ce78f53887f5fa9874429e786b042d18508766b82dce69482d0f40180f7dc487f95d5887f5dffb97d809bfb7cab4ef27c8480f5770f4e3f764585d575c4b54d75ad19717529471774767d957308fdf9712a8d656f7adb6f6ad94e7567e51c1963f4caac62c36fa26061f1ed6011f9b35da950305c56672d5b4f406c
  | 6, 2 => 0xfd51d08bf9818a2df7af5776f5049981f414f67ff27721f7f2765820f16c2f4cf0c37ab6ee63e078ee060605ed2257f0ebf95b37eba9b53beba962fde9fbb7f9e9a3dbc4e8aa04dbe85a0ca1e2ec858ae20eb7c4e05b7550d8d3f1efd8a342a5d8534a6bd6d54d44d6950074d55cb1a2d4affca1d4876499d4201d1ecf966cf8ceef2316ce39eca0cd89c22acd39c9f0cb3a316acaea9644ca3a6bcec9ea7394c6be44dac69407d2c4ba6a74c459b9f3be42dadcbce62531bbe2f450ba91efa4ba33a998
  | 7, 0 => 0xe39fa026e269044ad5d7a2cec3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd922f5a4b8fd54a8789b3f04d6f4ea54c62f7203659ebe1ec599be9b2569c8b90564c935634b0cb8f2c35619126fc623b21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x24002201002400620200314c42000000000001000440a202002040a201000000610000344062000034406202001440a201000000a101000000e100003100e200000000000000340062000021484202000440a20100048c4200001440e200003440a20100204802010034402201000000a102002100a202002000a201003440a202513440a301112100a302512000a301113100e300913100e300002440e200
  | 1 => 0x8510200000c51000000081101000008010100000061020000084102000000210100000c4100003140e200002040220100314062000024402201002140a202000180a2020004884202000180e20000048802010031006200000080a201001440a202002140620200244062020000000002000440e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x12021441030421c60811440c2040
  | 5, 0 => 0x79225d71b41b68d6585d65544d24503103cb38d30b00a289
  | 5, 1 => 0x84a95136491320018618b80c8ce3d741734c0228601d47dc
  | 5, 2 => 0x28f29392440c9061a018e9ca0291db4965dda2748d996415
  | 5, 3 => 0x2083247c75681a9a403524ad6dd296657b2b36aa96565700
  | 5, 4 => 0x8256db74854b9d958d19da4d9537175cba9176e84e00f4e0
  | 5, 5 => 0x20bd729e789a00507
  | 6, 0 => 0xdb14b1c32649274274254719cb5cf3519d32cc9272c71c15
  | 6, 1 => 0xd61674cf2d4955cd12674c70559c14db2273852c30db1521
  | 6, 2 => 0x273c59555570c54c71cf2554db0c72277c09c14277dd5d15
  | 6, 3 => 0xcf0d32d34670509731d30d32c546714b4274c99d71c74677
  | 6, 4 => 0xcb2652555cb251957725c655873cf3873cf4c95734530db3
  | 6, 5 => 0x33255c1cc54512d30572572cd4
  | 7, 0 => 0x4a14a171c49286171c8524a186185c71271c71271c721
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 70 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 70 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 7 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 0 = true)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_46

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_51

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 0, 8)] (by decide +kernel) (by decide +kernel) low_54

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_55 : Lower dom_55 roots_55 goal_55 9 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(8, 0), (32, 0), (11, 3), (35, 3), (14, 6), (38, 6), (15, 7), (39, 7), (8, 9), (8, 10), (8, 12), (11, 9), (11, 10), (14, 10), (26, 10), (14, 12), (15, 13), (14, 30), (15, 31), (24, 16), (48, 16), (26, 18), (50, 18), (27, 19), (51, 19), (24, 25), (24, 28), (27, 25), (26, 30), (27, 31), (32, 33), (32, 34), (32, 36), (35, 33), (35, 34), (38, 34), (50, 34), (38, 36), (39, 37), (38, 54), (39, 55), (40, 41), (40, 42), (40, 44), (43, 41), (43, 42), (46, 42), (58, 42), (46, 44), (47, 45), (46, 62), (47, 63), (48, 49), (48, 52), (51, 49), (50, 54), (51, 55), (56, 57), (56, 60), (59, 57), (58, 62), (59, 63)]
def r1sG : List Nat := [8, 32, 11, 35, 14, 38, 15, 39, 8, 8, 8, 11, 11, 14, 26, 14, 15, 14, 15, 24, 48, 26, 50, 27, 51, 24, 24, 27, 26, 27, 32, 32, 32, 35, 35, 38, 50, 38, 39, 38, 39, 40, 40, 40, 43, 43, 46, 58, 46, 47, 46, 47, 48, 48, 51, 50, 51, 56, 56, 59, 58, 59]
def r2sG : List Nat := [0, 0, 3, 3, 6, 6, 7, 7, 9, 10, 12, 9, 10, 10, 10, 12, 13, 30, 31, 16, 16, 18, 18, 19, 19, 25, 28, 25, 30, 31, 33, 34, 36, 33, 34, 34, 34, 36, 37, 54, 55, 41, 42, 44, 41, 42, 42, 42, 44, 45, 62, 63, 49, 52, 49, 54, 55, 57, 60, 57, 62, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 391
  | 5 => 1826
  | 6 => 1495
  | 7 => 371
  | 8 => 74
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x16682089
  | 4, 0 => 0x29987a66290422882899d97c27dce4932722e04226dbe899262b1aee25edf30b25e5cf5d25bddfdb2596c21e24213d0d23be5be522cbbb542236082b21860ead201ab5b01fe2239b1f9266f31e4b4b7f1e43884f1e3e76f51d25ed851d1e6d481b4aa5a21a2a99a01911f22918a1523417ce5e8d17309605163ef5e714f4c86a139f46b11275701b12261294117d21aa117aa63c117995290f40a6880ea789ca0e42dfa70d88bfc80cc243380ad2e2100a99f3fb09b3dadc096bf0a908260cd705f7966605d2e51b0599102605352c3c050abaa40433b96f03bf7300034368d9033709400331b7fc032d332e026585a3022bb0ae014cf8fd00c89e72008946e8
  | 4, 1 => 0x5b0f070c5a7c308659b98553590494a0585e37b457b3957e557f7ec95470c83053a6e5c351b7849b50fdaf7850b47ac94f9c10914f8a85b94ebed7504e8b2f374e6ceaef4df0fda14d3fb4cf4d1769364cc45f3b4b69e64d4ad0b7814a590d9a49fc6ef3498bd23e4910533949038be148f0b4ec48ac6f4f45fd231d45c34e28455f6a3e43be0be943453a9542c9306e41ab95a440e402933f8599b53f569f4c3f4b8b893ddb2d093c2e8e173ab5a2a239ceb2ac398130353907432a37da0ac437d7792a352a8ce5350aacb23498673633645d6531d555ac30b7bae22fd0b67e2f6239292e7b34c52d54b40c2ceee57e2c6aba8f2c65961e2bff32532be6de8d
  | 4, 2 => 0x8442e52e833ade3d82e016ab81aff0968196760e80a39949800ae6147ebead4f7e484bc67d9f95b97d8a3cbf7c2cc5967bd15e007b7d09c17b43b1427a255a1c7a0f2afb79ab471179703dce796aa0a67882ae6d770419c3755fd75074bdaf42742f057a74290de873e810e9734a38a97308ef5d7256cd757186448870e953cd6ea24a466df3aaf56db09b636d86cfd06d63aed26d2d65d96d0fbd796d06075c6ceeadbe6cca71e86c314e176b0e4d1e6a69297b6a4eafa56a49e8636a05459169e74f7669950771665666796429c60163f166dc629c838c6086bde05fb891965faff0455ed7b8975ea7e9545e5a6e8c5de98ffe5ce5b64f5ca6a3c05c4b321e
  | 4, 3 => 0xad314412ad299811ac36d584ab788b04aa10eb32a97983b7a8c88d4da73f3ac7a7221fd6a588ee7fa49d73b4a49bd754a4987c14a4336cc6a41ba4dea32b5d72a2834709a165d569a137b5b8a09e27dea06452e99fe5f24c9e40e9f39e13ce009e107bf99e0e953b9d5596d29d398cdd9c27a45b9be19dd99a2403299a18d34a99e1f5a399a16889991df06198854adb97e2520397d4b28b97a84d9c97683936967f30d293e5bdf593828dc792b24da991b55a0c8fe82e6c8fd557778eb210258e6893bb8ddcfc8a8dc35af78cb3b9c78c2554be8acfd3058aa2ae748a29dd2089cb5b9c898a0aba889a6a1f864bbca285c7324285688907852d0aa784bfcf94
  | 4, 4 => 0xd996f034d9361325d8ed4fdad7c90328d647de32d639cabdd5612720d42eac6bd40ba567d3da3004d3b9d51bd3169cc2d2acd2d3d25faad3d11c0b56d0bd131bcf26d38fcd3df20dcc11ad32cb2787b9cae8e158cad453e0ca9603b1ca1f80c8c9ca8ed9c8b3bed5c87b1899c75e3d1cc5eb7d88c55b827dc522d795c488aaebc463e151c3c39b69c30ccb3ec2b9a953c10890adc00089bcbf12f3dbbeee4290bbaec3abbb80e318bb13a805ba9429f4b903fe45b8c7d35fb87f78cbb80835e6b8003e6eb7ae7c8cb6d9f46fb578f398b4f7a2c6b277a570b1760543b105e41db020838aafb66a82af0c4844ae6c8cd8ae6c4543add7d0c1adb67d79ad8c573d
  | 4, 5 => 0xfad855ebfa7b4a8bfa1c9b94fa192e80f9a69261f95c47fbf8b4d2c1f8800b57f7ea86a8f7dee53df7052615f6a27fe7f56ecd46f549eb8cf530c84af50faa2df3ac7baef366f193f3663856f2973d95f28ea292f2539eaef2173364f0f58dbdf0f2d69ff00db867efe40ea1ef29a5dcedc74ae3edb82518ed6a8374ecf7798beb82163fea0a0b37e9e12a9ce91612abe897bca0e86f9b7ae8131a67e7dce2dce7c090f2e748f574e70b92bce6e5118ae6c5025ce60a42f3e5a76792e58e38cce5023c02e4c61556e0860b14def8f17fded93d50debdc0baddc1e5cdddb5b9c9dd9bba90dd63d35ddd29fe68dcd89b1cdcc61a7edb831963daa9e365da673052
  | 4, 6 => 0xff2f8b84ff188092fd1084f4fbe0310ffbcbb719fb19036afadf2e75
  | 5, 0 => 0x7fdf74607f7067407e25d3a07dd77ab07cdea3a07ca7d260793c68b076608a1075c80b4075b3e69074d5ef60720fa07071d1b1d06aff2fb06a1940e0682f72b05fbffa405f7dd3d059501dc058aa22a0587f62d057bd3160566301e0518504004f56aa304709f6d04667d59045ea61a0444a2a0041fad84039900500355d2140348708e03476ea303221d9e030f1d6d02fb3a3202fa627d02d9c7ed02be39b4026b4419026585a3024b7f99023bd490022f515b022bb0ae02100b880205130101c7ccc401c7354301aeefed018dddf4017cef79014f20e70142437200d9cfa200a278d300933c70003c0d82002da10300262b370022b9c1001c59530000dcbd
  | 5, 1 => 0x117995291174dfec11631d7511272aa4110005ae10de81d410962249103db8ee102894071016d4490f9e5d330f8627500f60f52d0f0c2d0b0efd11430efb411b0ed995e80ec714200ea94ffb0e7a047f0e4342b90e3a958e0e3456370e13d9440de1e0790dc3455d0d9922ab0d3079610cc243380cb4a8130c9c62e90c4cc19b0c446dbd0c389dec0c3835870c05cbdf0bd2178e0bae2a8f0ba050c60b4d273a0b4446960b23281f0aecb4dd0ae7f2150ac5e9260ab266f80a17c1a709f7940709f39abf09dad8a309b2b77d0992705c09917fb5097ecd2e0974a5b8096bee2609653cb50903acf508fef6e008d448f7089e0acd08800aaa086932a60805d419
  | 5, 2 => 0x1ae9ae641ad0e6821a43cb8b19f7eec419d7aaf61991b162193411c5192bc03018ee49d218dadb3b18beb7ff185ad415184139b8182695311825b820181d2a6417d80d4417bf6ee417bd41b917a3cdbd1762497e175b8afa1728c2751707afd516e26d1c16ca17ba16b1e949166f6ccc165246c115f4920c15d45e8f15c2c59815387d62152424e015019aea14c040f614b7bd8214a9545914896ab61484e5a21479172114603704143badac142b00ce1424286a13a0eb81139a15f81396bab1138c044c135a4f67131aa03112de4e3f12a409dd127c0e2e12535e141235f2a2122155b01219b8bc1210f4c4120b051411fcef0511fbf37411d5374111965395
  | 5, 3 => 0x248dafae247a254324704f3124270326240d6d6923f2a83b23be5be523ad0d4a2331032322f4928b22c9aa0c22b1f2ad22b064e621bbb6c7219efc8a217447b4215747c32112ab0a20c186b320b0c4e22096f599208e63d8207cb39a205b9c95204675702044839c2041431b20279525200286611fcebd661f9cd6801f8dd0671f685e781f203d1b1f1d25ce1ee928131ece278f1eb42a5d1eaa77181ea18c2f1e6efc5e1e57a8e01e55af7f1d35884a1d243db91d0503a81d0227271cf7d8ca1cb184e51c8cb00e1c4975571c2c00c21c224a781c07b5a91bfe38111bd329031bcf5ab51bcdcb591bcd82561bbe668e1b8fa8451b7ef14c1b17a3de1afa1682
  | 5, 4 => 0x2e64b8522e18187b2e0f961f2e055f3b2deae4d42ddf31ef2ccc98df2c9161b12c8f38e32c8ec5f52c1b955d2c173dcf2c15fe132c14fc6f2bf0f5f62bd70e962b6dcd0f2b2cff9f2b1cdc662b0f36de2ad879ad2ac613a42ac1bc162abca0ad2a7d855c2a57071d2a30f9702a073b272994efb8295b0c24293aef2d292d72f628bcb9f728b7001d287ae8a0282bea612825b94a2815b099280ae25027ea251927dbdba42780e2512777f7ba275e959b272187de271afa3c270dad7f26e7437c26dc2c292678483f2652a0da262b1aee26279040262164d12576d57225716be6255f77c125129b5b25028f0324f1a00324d174b424b859d224b258ee24ab4a71
  | 5, 5 => 0x37423617371f40623714752d36f2115236c59071368183f736769232366d691d3668a1ac365b7769365adf60358c26d6356429f3354681533535e4953526906a3505f5b034e262b434ddf2ed34d42ee834a416e1348a8d94341bd03733db482e33645d65333c47d433350bdb33275bef3313c94632fd7a1132dbe26b32bd5a1d32bcb12c32a42ba6327dfad1326c95c6322861c23213acde320747d731b62180313a503230aef939308bd5943083c28b30813d1830718173306c8c4c305f4802302e5a473029fa0f302182cc30127b8a2fd0b67e2fce22c32faa12fc2fa1b01b2f9efe692f7fcb0a2f7936272f1bffba2ed750de2ea0c57d2e99a92a2e7b34c5
  | 5, 6 => 0x40d582f6403d8bae3fb9b55f3f86a4523f7141773f671a173f300f1a3f294cf43f24ecbc3f2485b23ee6465b3ec1ecc53ebe30363ea505a93e9f7ffa3e6909883e57e1013e5389733e1118963dc06a453d9e0dec3d7f01563d74a6f23d6d8fe83d5c865b3d4a4b183d1387cf3cf8ec513cd8d4513ccb977b3cbe46673cb69e783c9f26ee3c8dc1a53c751f543c3c37ae3bddde9e3bbed9243b9edab03b2da2533b07e5c93ad96dc63ac477de3aae69393aa034243a6ffe843a618dc33a10db1239e7c82839e46e3739982d333992a5f53981303539759072393a185939238f20391cb25738c3a4503840a34b37be236537980c45377720db3758d16d37454123
  | 5, 7 => 0x49dcf57f4992ece0498f7ab7495e8c2349038be148d1f6de48c2ae38488d98a24865fc454843fdbd4838ab8a4832b56947d4c7a047cd6d9a47caf56247ad9d94476e36f1476480d4474f522b47310f0e4728eb604719b3bf46ee7c0446a596a34658ba9046581bdb46398a68463266a5462a7f6245d6229e45c3f11c45c08a9d45934f774550b39f45366d0145131d6f44e72b5044d9d38b44ac5f3b447193e64453f923440ed75743f380e943ed4c9b43e0ca1b43a776174353e01943453a954339d27c432c881b42f964ee42c58f8442a09a0c4292920a4258a40541f98b1041ddfbbf418f84224173a8f74145df7b413a7681412d21fb41253f9e40e5bec8
  | 5, 8 => 0x52d1d68152c4e1d85291391f5264da0e51e581d8519709835190783b510762e550fdaf7850a5552c507712e75064860d503d3df250386c86502c9ae74ffcca214ffc3ea14fd95a084fbe50c84f82bb914f80f2bd4f4bbbc34f4764354edba8ff4ea748684e96cd444e4adb1d4e2b01c74e1337444e034a034ddf28934dde550a4dd5df944d8ec6534d7c9ae64d72e0174d5d4bbc4d5274614d424e564d414b8b4cdc7fc84cc45f3b4ca2aad34c9dd9674c8d42c94c892d054c71cc554c4de2b14c43314b4c3ec6e94c008f644bfcf2cb4bdb45e44bc31dd64bb0b8784b5f39ec4b28f9e44b1e65e84b08ee384adb96694ad0b7814a3a749f4a228fd049dfdcbd
  | 5, 9 => 0x5c7025f65c0d110e5bfcc8fa5bf08f4e5bd404645bb6485d5b9678b95b7f4e775b5fd35a5b59a8605b2659f15b21a74f5b2050375b0f070c5afac2aa5ae23d1f5acb71895ac5e1cc5ab0b24e5aa1cf915a90bbbc5a1c2d6f59b98553598b9dcf5976367559623869595a3fee5959d707591d827d591d26c758a17856589506345858a9c858157b8c57f4dc2b57e119f557c3245f57c1183d57bab3fa5799716557558f4757393d5d5738536f56c1a1df56843f27565dbdf5563daec755cbe0765535b6135523bb1b551e9f275506e53754fbb00854909b025487e0c954765ebd54389eee54360bcb5427583a541249e653fede4653d25e6c53994a9e531fb65f
  | 5, 10 => 0x6488569864839dfb646b6f8a645ac6b06445d0c864116787640d4be863fd6e2263f958cb63cf0b4f636b27656344b9346343d85563252819631170fb62b799d962b3fd406294247a6280b39c627a284b624a60476228264a62271e966216446162074efd61f80d7061deb90d61d1f83661bfd48561992fee614ef04c60fff20d60da1bda60d318e860afb91b608ea78c6084d1e1607c767d604b3df66044332b5ff96e935ff85d5d5ff7eb1c5fef78e35fdb200c5fbd543c5faa70545faa419d5f932bcc5f1e490c5eefa68e5e801c215e65c96f5e64a8095e4e8f155dd6705d5d7eaccb5d6457615d5ca1185d433ad25d3ff74e5cf086295cded7a45cd8ca0f
  | 5, 11 => 0x6d2fdb1e6d2c6e0a6d275f0b6cb1f9856caf4fda6ca2ae546c82eaeb6c13d3846bf6996b6be4e80f6bdc02056bdac5906b7424236b59ce216b52027d6b4463846b3f8af66af6f2c06ae5ffea6addc3fa6ab8947a6ab83aff6a5bcabd6a5457156a4d0d7d6a46a7e46a46364f6a4632bc6a33d0ef6a30906b6a2517d869c13bea69bf2dba6991daeb6982faf468f58a7868b7b1de68b24dee68a05952685d2b166858c794684ff74c684f59646809f9f167e646da67b2303a675791a8672d63b867284c69670693ee67066a2b66fe7f2f66dfae0566b3491666a286416695b644669537e0667dd28066755b3d667272f26562cda1654dd7b964a67eb264a35a8f
  | 5, 12 => 0x753a9fbb7530d0ed751e3a8a74c2e61174c1f97d745f0227742f057a73fd4cb773f10aff73e11681739c8681739c867273918aa1732cf08772f99efa72f3aab272ebdb0f72bd080972b91417727a51017255fdb97240cb7b723658ec7232e0af720516b371f796cc71db14a771c6f3aa719659567167bcc3712852f2710241aa70fedebe70ed9c8270c46f0870a2151370985ef6704d91e170414add7001f3536fd4313c6fc846676fa15c826f558ba36f1450986ef370996ef15bca6ec07e2f6eab9e166ea837ef6e659dd96e5c9a456e5a85396e35560a6e1522d66e0009ea6dfffbb16de03d5d6dc9762d6dc903d96da572086d5fe82a6d4756a86d374365
  | 5, 13 => 0x7e9975ba7e8917417e8848f57e7caed07e2036357dfbde947ddb578a7da32a9c7d9a953b7d8e4e217d3ee6b37d215fc87d016c337cd5ce757cc1907e7cbd7bde7c7f060f7c1e3e937c1466a17bbf4c897bbee57c7bb8d1737bb179ba7b3124387afca1567aec42f87ac10c1f7a8615c47a746ba07a638bce7a47b0a37a2231da7a1c97a37a05505379cf845479bb3f3f79b0d9607984b3de79781103792c8747790e0a1578fc06dc78f6b18178f22eea78de8bbc783566257831f7477805fac177f056d57797e386778a235d7761408f775de458774fd855772884ea76c29acc7651bb70764a889c764072b8763d27577594f7be75821e747578c52d753ef038
  | 5, 14 => 0x866085548640fb048623779785f64e0085e9333585df4fa285d4cb2e85bd8d7985a8663f859fc8d3859e442b857e28c3857da25a856ce204853e4f15852d0aa784fb20d98494de128487cf28847f16b28442e52e84301873841de6ef83f82a5a83df9f8f83b983f9833ade3d82eb718e82bfc24682ad65b28297792e827a5ebf8266f48c8252a43682043560820264a281ebd80581c9d9e3819ebeff819895aa81843b5c816f4574812fbc3d81205772811172d3810b618a810a1df180fbad9980f5ce1580af69f8809685cb8076376d805fc43c8032d7668019d2f67fb49c387fb264947f9d8a8f7f5a9add7f59dfa87f2cac017ecd6d637ebdff3c7ebb278c
  | 5, 15 => 0x906106ef8fdf76408fced7668fba46c08faf6a938fa651148f4b89638ef3b7668ee3f8318edae9118eb210258ea6cad58e8228e38e7170c88e6011528e31c9c18df711ef8de1453f8dc3f7ea8dbc34ba8d84886d8d746a1a8d2c881d8cf5d29f8cf06e6c8ce9955b8ce2d3358cb3274b8ca666188c9aa51d8c8d71698c4934608c042b318bb491be8b9ce2cc8b98e9848b898e848b844ecf8b42bfb78ad8c6568aa970a08a68f45d8a647fe78a5390e78a062acb89de143c89d2401589a3460b8987abff89600ba8890efe2e88e72894889fda118892f407887b0811883cdee687a14e698799827c86f7be6686d3241386930d91868a11bd8679928b866e4d12
  | 5, 16 => 0x99b6790c998188b49967ee31993e5a789907984398c2436b989e7cc6989e38b89887bbe1984735c698257ed9981ea21097dfebb597d4b28b97b6a04a97759dc29753849b9748fb0d973b596096ffd7519681466c967f30d29660bcc6965495049633526f9610ea1d95e32dfc95d23479958373b09578cc1c957596fb9572217d956c29eb9547b1a69527bd32951e071594ea954f94e271a194db270b94c3cb1e94ab934594664f0d944c0b6093db0aa39399e978938b24e6937a86069367501f934cd5b892bfe86f92b24da99285b209926f6738924467bf91eb900091b3abcb91ad072a91690de09138ff7a912b761590febb1890e35d7f90de679890a10b1c
  | 5, 17 => 0xa19e2f7ca19481c3a18f4697a153a48da14e0217a14c3afda12e77dca120ca08a0b7dcd8a09e27dea097b585a078f049a06452e9a046daf4a01c46aea0022508a0006eff9fe01c6b9fce01419fc37ea79f970a619f86ee8f9f6dc1c49f465f1b9efa1e179ee2b1bc9ec1af3a9ea6c1529e8580049e5a7beb9e31fed39e316cd69e1e0c4e9dfb58979de67faa9dc02cba9d9871999d93b2349d8a2e889d77d7099d6e04aa9d5c48d09ccd60779c9bd41f9c965a179c2bed109c27a45b9be488089bc873ee9bb9efc79b74a99d9b6302749b3cee379b314b8c9ad10ef59ac61ad79ac0c8dd9abd6fea9aadbca99a97d5799a4453989a361fcc9a056b1499e9eea4
  | 5, 18 => 0xaa7bf61faa774b7faa70d7c2aa3bc46faa31fa9baa1160f4a9dd8622a992af55a977a504a970c83ba95571cda9475f17a92970f2a92915dca903e460a8e642b6a8c88d4da8b5b212a87fef95a83fee38a81a55dba8028af0a7d4748aa782ae8ea769746ca752b72fa72f9f77a6d6ad08a6d599dba6cbbb8da6aba50aa67026aaa6667508a64c39aba62a9386a5f2f56da5971af2a5860131a56eafb4a5648da0a5206d2aa4e89536a4b6ca95a4a5d3f4a49d73b4a45b91eea4307f78a42001caa41cdc4aa40170dea3cafa6ca389fb3ba373839fa355e8dca354c881a347d668a2f30c99a2ef3c54a2d82568a2cf80cca27578b3a2188f5ca1f94d85a1e6b54c
  | 5, 19 => 0xb3516e5bb343f2c6b307fef9b2fec81cb2f8e331b2a43f3ab277a570b2761c60b2741ac2b26004f3b25b50d5b241dcd9b2406adab23e70acb2049bb7b1ffca4bb1c6d191b1a0b7cdb1760543b104e454b0e1234fb0b37448b0a27ceeb05e2b09b03a39ddb020838aaf8480b4af562418af41cda1af1221b7af08a950af0676faaefe4620ae890b82ae84ab4aae590a48ae33e7c2ae2e89a8ae04c437adc7ed29adc45090ad9c877aad94a64dad8a7b9bad7c5d5bad72cddcad4ad1e2ad2cf180ad2697b1acf057a9acd7cf4dacd027d5acc671b8ac824f08ac58a7e0ac12ef08abfc53eaabec392cabc6597bab68c042aafcc113aafbafe4aadd359daa8879b2
  | 5, 20 => 0xbbbfaed9bb9f9fabbb80e318bb671f2cbb5f2cd2bb3504b5bb2364c4bb147ef2bb13a805bae4848cba80900bba68d61bba385b53ba31699aba239ea1ba1f18bcba066d94b9df51b4b9cd59c5b9cb75c0b9996a14b960cf2ab93b6664b9344f50b8c48f27b8932aa9b88110d1b8427963b826d2bcb8210e25b8002e25b7ed5730b7d2f7cfb7c24cd5b795e7e6b7743a29b6ebd018b6ca0fdeb69c472db6887a0bb671381fb62db761b61ec8dcb608dfa5b6074610b5f2bd80b5922583b589e298b52041acb516cc64b4d8d22cb4c4dfe8b4bd6ca6b4a2c8d6b4993446b48a1493b44d3ba9b435ce40b43460dfb4082e3bb3f569acb3cd5b35b362b215b35cc71b
  | 5, 21 => 0xc55fcb32c55a4e41c50bf7bdc4fc976ac4d604b4c4d451d9c460327bc4467dc6c3c7ba53c3c39b69c3a99734c3665089c318f7bcc2f0fc0dc2c9f97dc2a8f16cc2a1e832c27ad1bbc26f0dc6c22460c2c1f3acc9c1d216dac1bf96fac1953814c1290e4fc1216b77c1013a2ec0c1c43ec0637efbc05cb38ec03701b4c027d2b0c01e0d2dbffa51bcbff3b6acbf8405f6bf56ea03bf51937fbeee4290bebbc7ebbea5ff9fbe90b757be7f17abbe766ab0be53d259be0613f3bd8ac055bd67b928bd538301bd39ec1abd28a54bbd24b9dcbcf075c0bcecdfa6bcd86016bcb7802bbc775008bc66471abc3d0ba6bc2e813fbc2938c2bc2392c3bc1ddb7ebbe6300b
  | 5, 22 => 0xcf5e71a8cf289cb0cf1d26d2cef3cbcfceefbc04ceb9df53ce79574ace577b5cce337205ce19a2c2ce0f2fd3cdd6b77acdd29e4ccdb1d862cd8f7010cd79f187cd6bead5cd61f107cd50ba6ccd423ac2cd01f9a3ccef063dcccfc666ccbc48f6ccbba707ccb9828ccca761c1cc956b0dcc7f98c4cc3c6c94cc367448cc1bb4dacbf877d2cbdfc364cbd74c21cb2f09b7caf6b535cabc9fbaca87b377c9fa4933c9ea477cc95b49afc92b7c13c8b62797c898c080c88718fdc87d410bc7d40855c7bf81d4c7693fe1c75e3d1cc72cd511c6fb20d2c6dea2d2c6b54cebc629d392c625a69dc61d6cd7c61333c4c611a9ffc5db9817c5ad45fac57688c9c56db9cc
  | 5, 23 => 0xd915fb95d8f1988fd8a55c08d85e7961d81d1072d7fa9577d7e85a34d7bce9a4d76af06ad75c5583d75987b0d6f82eb2d68a43d6d66d7ce5d64f8d66d639cabdd6348e52d6265fecd60405f7d5a33bc1d56a61c3d563e437d54c7855d5362220d508b47bd4d1f2ecd4886bd5d40ea6e0d40a28d3d3c688b7d3c3e936d3bc761dd3bac173d38e516fd37713bad2deb267d2b431c7d2490020d2415569d23586ead2152ff7d214efa6d213ea69d1e6b6c2d189e5dbd1802fbed175c468d1677f38d1639f8dd14e0b9bd1280a56d11f9313d114a14ed0f98685d0b3f361d0a65468d09c293ed0794887d03fea12cff69eb6cfa898c8cfa404cccfa19fe4cf7959e6
  | 5, 24 => 0xe2a0d797e272d6bce25c8149e24bacb0e21ddae8e21aa5c7e1f08cbbe1ed6147e1e8aa7ee1b13149e17bf9fde143a5bfe1213d6de0f62af7e0e21adae0d3e6b6e0c29132e0620038e0560fdee0315e93e022fd03dfe456a2dfa9a187df7318bcdf683ad7df23fb90ded5b2a2dec32852de8e782bde541fcede3d18aade2df8d0de1527d3dd7cae27dd2947cedcf1dfaedcc3ff1bdcc33173dc979a2cdc93acc0dc605116dc2d933edc2af709dbac7980db9f183bdb7d7e2bdb318e8cdb2ac7f8db173cf0db0d5003daf6e8a2dad6f1f5daca237eda72a538d9d9ffb2d9c75c10d9c2fbd8d9c294ced9a30f4dd99c176cd95ffbe1d94314c5d9361325d9290a4a
  | 5, 25 => 0xeb4b2419eb152203eb0a1e0feb07cf8aeadea297eadb4d0eead67ba2eac5e504eaac89dcea9ad93dea871d0aea8684ecea7af8c2ea776924ea5c9c6ae9e9c00ce9e57351e96c3c83e9570823e9419073e8e8ea39e8a1591fe89a81d8e84d6272e81aaa02e816bacae7fb5ad8e7d96bbce7cd7d16e7a6ad67e745001fe723bddfe70fdb71e700afe3e6f6f487e6c137a0e6bfd9f5e69e9e80e69dde28e665f398e657bef9e60a42f3e5f8a8f2e5a6fd54e57b8244e5023c02e4ff7b73e4e9271ae4dffb22e4d883bbe481f074e46edb81e463d617e44fe741e44ea0d8e4485d14e430fbfce41ff020e40c023be3822719e380c9f1e32ba7bee2f03f05e2d6baa6
  | 5, 26 => 0xf325e8cef31e259ef2ff35eaf2d65afef2ba1f8bf29c8daaf292eb47f25f2759f2378081f236a590f2342ebaf215182ff20856fcf2002f1ef1f737bcf1f4e5f0f1e89901f1e7a91af1d6628bf1c1d828f187a1c2f176c858f163f72bf14e5bedf112e728f10074a9f0fada68f0eb7f68f0b2d543f0910a27f07f0304f069ef92f050ecdbf000e8b9efa558afef90c4d7ef400520ef2b1b15ef146dd9ef0536efef00caabeed41ae7eec8bf1aeea40582ee3759baedf8b359eddcf8f5edbc7ef7ed2f483bed10ab76ed02e92aeced73a8ec93978cec59b074ec59af4aec2e8757ec113701ebec02a1ebeb8514ebd91fb4ebb4ded8eba57201eb5cdeaaeb4bd01e
  | 5, 27 => 0xfbb685e8fba20f31fb9e0129fb9762a9fb954353fb7dd6d1fb560dbbfb45572efb172e61fae677c1fad41261fa977daffa95fa38fa89ae16fa83da81fa792f28fa487f70f98e5c9af93cfb87f917d623f902b725f8fbda5cf8cf1cdbf8afe02bf883786df870f921f85104f4f8232a28f7fab034f7dfae2af7a658a3f78afa35f77ce6c0f7159caff710a57af6f9492df6dfee80f6cda86ff6b89003f69ad816f660abfcf655bc0bf64ebdccf633c65af62f826ef610ac92f5833625f5804c3bf54ec16af53fdeadf51d4c07f50faa2df4fcf11ef46256cef43cd9f5f429acebf3f20f63f3e419c7f3bb9199f3a01001f3478db1f3433623f33f8772f32c3887
  | 5, 28 => 0xfff9f11bfff8ca9bff801f4fff4cf71aff4bdf88ff312a0aff188092fefd82eafef8d5ccfee20c24feded693feb79a5afeab5b04fe6d1a6bfe3ff6e8fe185249fe093681fddebfd7fdb9b566fdaf8017fd876fbdfd55a8f5fcfc2790fcee9f95fce86f63fcd9086bfcd7600bfcc63566fca2a77afc9d4a44fc9191bdfc5de3a1fc5c7a65fbecff68
  | 6, 0 => 0xa9a24260a66c4250a607c080a361c550a17c1a70a0135b10a012db909dfeb24099a958c0992705c094b8293092f2577091c87bf08f5508208f07f16089e1906089a8e5808916c9808881c22083afcbc08384ea7081b53db074d5ef60743971e072b57ea071f9bbc06ee4a2d06be9e470659a91f06598d9706455805061ae73605f7dd3d05e610f90594ade0058594b0054c1ec20518504004f9b35804bf9d8004ab53cd047c4d6a044be66b03f69d0903d7a958039e9a81037446790369f9ed0355d21403089eda02fb3a3202ddc5f902bf1600022536dd02206ccc01bc88e201923582018dddf4018648da00f632ac00e652d700b13b8f0067179300341829
  | 6, 1 => 0x158a5214156ba1d8155b4bb1152601c8147a45ef146141a11441b766141878a213ca4a0513b6cb5a13ac1931138c4a19138453921368c4de133801f313327e50132ac51d12fed3ac1256032b11f9645711f5f14611dc9d6d11d4262a118dbab61174073d1116dbe710e874b210de81d4106e3718105046d11016d449100bdb1d0f620a400eff9afa0ef270b20eb5dde10e53c7790e502dc10e4342b90e2ad6420e170d7d0dedc5380dd6b38f0dcaffa30dbc5bdd0da399540d9656ed0d9308a80d81ada50d5453040d2e714d0d1e9f720cfe45c00cf7fadb0c2335aa0c22af410bf6dea40be39cce0bd2178e0bc9a0ef0ba050c60b38be630b1920220ae7f215
  | 6, 2 => 0x211590f620eeb1ae20d7901a20c33b5220c186b3209dbb25209b78262098e9b92096f5992090131d2074460d205b9c952039d73b200cfb18200397331fc3be7e1f1779411eec0c811ea236111e7285cc1e21a8d01e095f3d1dfc3cfa1dee07f41de5c37d1dba9de21d35884a1d243db91d10b3941cda7eac1cd341b01cc5f2501ca2447c1c8fb1bd1c8cac7b1c8ae48e1c575c061bf4510e1bcf5ab51baf81ef1b3f05e619f8a9f919f6813a19d9d7e1196b7c7f18ffb77018e974a618b181231853d9fb184139b81828665718173d3c1810c47217fbac0617d0d2fc17b80f5d17886a66177050371733415416bc4daf16b8990e166ec80c164e464615f0964a
  | 6, 3 => 0x2ad58c5f2a9fceff2a7d855c2a6c170729fe586a29c326ad2982074d296b3851294f4f692948f01c2925793d292093ae2901f58928e471b728cfabfb289f9cb7287c45282821ed752815b09927f9ee9827db7a3327ac73d0278fcced27636e1827095fd026cf9a1326aae0d726a57be626730e28265e48842652a0da261fd70c2602b72e25e4809a25e130ab25736a46254bde2524ef5fc424d6dbf024d679bd24be0f4f24b9137c24523970242659122420bb72240d6d692380075d23716a93236eccb12353278b230ae8c722d9b9b622923cea22855f752280ab64226963a2223f5d85221ceba5221be8da219efc8a219e428e21512e9b213be69e211f2686
  | 6, 4 => 0x35ca45ad35adb63735a232b8356f1e11356429f33535e4953531eb4d350fd60834e365093477fb17343b27c9341bc84633db482e33d8dee633d2a6f833bf2a3133b40629333c47d43320adc8331da2d03314f62132d69cb432bcb12c324ed57f324cc6ae320e00513183eddf313a50323115e4a930b09caa3059ebc6304258532ffc449e2fe9a45b2fc326152fbf72492f8d6bb92ed750de2e9d7be92e9422a22e4e35c32e3997ff2e18187b2e126bee2e055f3b2df7c4162ddd56f22dd9cc442d9164002d7b518a2d23c1252d0c68742cf4bac22c86b4272c77d98b2c6a95d62bf582fb2bd70e962bb100092ba808332b82c87a2b544aee2b42809b2af06704
  | 6, 5 => 0x41f6d689418e06a0418c96d44182e7e740e351ca407cf02a40352a0e400afbce3fd26a683f9ea46a3f92d84e3f86b4833f7036383f2ef4643f14b02c3f0bd8bb3e59ac8a3e45432a3dec5e483dc06a453da332ac3d8f47e43d8ceb3d3d5c865b3d1387cf3d1276b83cfcd2883c751f543c5296143bdaf1503bb8eb3a3b9c4aef3b8d84323b3e412d3b3b979a3b390ed83b1ac6f93b107b8f3af248903ae1b0b13ad96dc63ac477de3aba55ca3a3165d539e0f3d039b983db39982d3338aa00c23843e2c9383e11983831c150382445663811f23837b288cf37971c7137847bcb376f91ed3732070e37077dc836c5907136afaf4c36829724367692323611eb2e
  | 6, 6 => 0x4b18068a4ad848f94aaa3af74a6f950d4a0b6e3c49ffd5fa49f1bf6949dfdcbd49c469af499608f4496f477c4968d54d495fcde6495c840f491ef7a748d1f6de48bb13bd48a7368548a6639148a1b19e4895f5704882c2bb485e163f4850c982483f969447cd6d9a47ccef1e47cb009c47c6785e476e36f1476480d446e6f90346d6a9ab46b487e946a190f94670f6a5461490b745fb75d545f574f145d0cbb1459acf894548b99145282f304523634444cc2bc844bf7f5a449d2565448afdf9446a10be440cc60f43f380e943df168343cbf919438451d243596aac434dae7e4316af0b4311824e42b7445642a09a0c428d0e864225efff4220bdaa41f98b10
  | 6, 7 => 0x56ef509756e33ecc56c1a1df56899d56565dbdf556541499564911b356256e1055e4bb40555eec3a554624545512c37054fd1d5f54df93e554d54d3c548f3987548ebbcc547827de5456e549544b2bc25440961454096a815400762053afb1c95381537452e0887f52d0a1ec52b1821c529ce62952995b7b527923c152170c1f51bcd91351285d9650e21a6c508c1709505f1bbd4fda2bf34fbe50c84fb8a43b4f97f4c94f8f4a654f53b52e4f4f08ef4f2e7de94f2b675e4f224df24dcccc394da8a93f4d7c9ae64d5818724d3411f94d0c94964c0c59ec4c092fa74c04d8194bf8d9ad4bd7bb364b8932ec4b7dd3324b795ec04b7415734b5d4cfc4b3e8cb6
  | 6, 8 => 0x629637226280b39c625d90f062543e986244ce676228dacb6200597861d0030c61bfd48561992fee61333b1860ebf3b260ce26b860b45d7a60a3700f6084d1e1604d13695fdb200c5fb2ea985f289a395efe23cf5ee4cacf5eb8b18b5eb7c2f55e7913125e3bca9f5e1bf0545e0eb37e5d5f21c05d5a37d05d3241635d0d1ce25d0cbd085cfda0cf5beb01625bb31a875badc1625b75e21e5b5fd35a5b35576b5b19efbc5b0f070c5afac2aa5abc1c495ab9ecf15a7d345c5a583fa95a27dad75a25364759ff315759b98553598b73245960d293592f01f3591d827d59177a3a58db284858ba3cde588e07a25857913058157b8c57dd94b157abbdaf57155f24
  | 6, 9 => 0x6dbedc1b6db8539d6d90feb46d1e61e76cb1f9856caf4fda6c6181eb6c208f2b6c15f6af6c13d3846bc2e57e6ba748e96b5c51ca6b59ce216b0defbe6af69ec46ac6b79c6a5ba43c6a46a7e46a10e24769fc80c469ef824469cffae269bf76c2693ed9f06929058e6922cd8468d620c768b7b1de6847c946682d7f2c682106e4681328b26809f9f167ee3df567d61af567b0077b67a008bf679bd693679b37de673cec756716263266dfae0566b93db16693cfa2667dd2806677c3a766755b3d66563972664654da66415da565971526658a593d64cd728e6496fc1c648a07e26488569863f5de576392428e63568d53633aaea16338b9a762df880962c03a1c
  | 6, 10 => 0x794e4b0379419a917931e5e47914e1a67914760e790fa4a278ff0e0478b0922478aa925e788f12a07877a34b785dfba37854511777b7f40f779031237783629977372a3b7736170e768f07427678cccb7666b6db75b97ac07578c52d753ef038753a1ecc74db0c4e74d33cb674cd5a18749613e574618bde7414f28473c172d273b5b85d737d461373436b24733bcaaa73289ddb730c0a25728caabe72779590726036a4725274587240cb7b71e3f08471844ff7718059f5712b91d3711c760b710241aa707b1106702e2dc5701ad7256ffc150a6fea646b6fe2f51b6f980d396ecd0dc36e97bb3a6e9590646e91165b6e84678e6dea0d066de616886de4dab1
  | 6, 11 => 0x8493bc03845285cf844dcdde8403f02383bd444e835960648347252182d97c2b820a172082057ec281eb6c2981c7ede481bf92808192652781874f2e813c8a968106355680ed8c5780ed5da080ae340e80a0f6ca80996a438096b80e8070a98180085bc07fb264947f4b75117f4104127f323d4d7ee0a1797ee012397edde7c87ec1c8ce7ebccd477e84d9767e5242537e3d7d547e1ed90d7dc3bae37da32a9c7d97a7ed7d8b1fc07d72b5567d55ab767d4d96d97d1720677d13afc17d1076097c9b23ab7bb14a577b9e48fa7b9352857afca1567ad064217acd92bc7ac10c1f7ab952787a83ac7c7a8265be7a609e807a1fc89279d8223779af093c79781103
  | 6, 12 => 0x8e8284928e8228e38d8707328d721cbe8d49de618d1f1e088cdf46ab8cdb33b18cb3274b8c9cea248c8fd8fb8c7085358c25b0de8bf6aa7b8bca15448b898e848b50e45f8b2733418acbfcf98ab658c98a9efb6d8a4367cb8a3fdd1d8a0c1c5589ffe7a6899be3978993134f89531aad892962dd88d0bd9588d0a6af88bcfd5988b5186f886cd9ab886b686c8837646a87f6651987e7505987e29c4887d3808087c644f4878b5fbe871cbb8286edfbc186b31f7f869dd7828692ffe28650a29285f2040185e6769285ddcba785d636f185d4cb2e8551d1bd8550a2b2855067eb85408a25853b72038521c6c585088c3a84fb20d984faab8684e3206484a1dfb2
  | 6, 13 => 0x99914177997fe792997882289960b46d994d34bf993e5a78993acfca993372d899211b15989e38b898769cf598471af19819142497f3950b97cb995c97b95c3b9791b24497838ebb977deff0972fa0d997195427970c325e96e5dec396d87de896a25ba696990c2a96980b9c967499fe9661c1939643df2e961f94b49603a626958486dd9572217d94d4a6a494bc1a6494a422719447b5269433db0693fc301a93b5e53f937974ef9375fcb2936d960992dd426e92d9755992c526f3924467bf922e205091e7249e91b3abcb91aeb496917ff51190f3cb27904694c790374ea88fef6af98fdf76408fb3b3488f4325ed8f3c6e288f0c92308ee10ae38e8a72ab
  | 6, 14 => 0xa313c4b7a28c75b1a274679ca2548ed6a21d500ca210c7dfa1f94d85a1d33ef8a1c6b151a13ad9b5a12333faa0fb8550a0f7b83ba09a0ec0a078f049a06b085da0580700a052e1bc9ffe438f9fea2dde9fcc33449fb93b9d9fb457199f9356b99f75b0b89f4c47619f4962e99f3403cc9f1a5c869eddb13e9ea02a339e8316bc9e1a67029e18ea789dfdb9229dfb58979dc02cba9db78e039d9a1e2d9d722a7c9d5c48d09d363a439d13e04e9ce98eb59ce4ed9f9ce3a3c29cd9f9369cc2c2189c5824829c2bed109c090ab89beec9319b9441c89b8d46a79b7984539b77debe9b4f377c9b14af619b119eb39a96aa049a93dc319a51261899e9eea499c49857
  | 6, 15 => 0xadb8af4dad7c5d5bad564eceacf7adc1acd027d5acbbc88cac451dc4ac36ceaaac2bc9d2abd4d659abd23dceab9e14caab7aa5abab5d66b9ab5765d5ab4946ceab13be11ab0d6a0caafbcc06aaf1cf30aacac802aac6a323aa521a31a9edf680a9e2f614a9e21230a9a71287a9907fcea980c8f8a9196422a8ee3cdda8ea437ba8e439caa8b2c4c4a7f817b0a7ccb193a7bcae8ea7a3a157a797e529a752b72fa749e38fa6d1007ba6c144c6a6c0be5da694ae89a67026aaa650e5f7a62a9386a5860131a51a8761a504d341a47dfa40a45b91eea4307f78a42ad2eba41cdc4aa419eff2a3d11d30a3ce1b81a3a7340ea39f151ea397a5cea395c039a3947ca2
  | 6, 16 => 0xbad7e828baab0a34b9f5788ab9c5baafb9b2064fb97ba99bb975d86ab96b2ccab929ca90b8ff3ca4b8f9bc4db88c1710b842f354b7c24cd5b7aec2b0b72649ffb6ff79b0b6ca0fdeb6bbe81fb6b8b2feb671381fb61e430eb5d0c846b5c10ca1b58fa136b5768c94b54288d0b522357db52041acb4f13b49b4dea4e6b48c0e65b48263d9b44db60bb40cf3efb3fce3f3b3f569acb3c9cf4cb3ba0f28b3b1755bb2c67573b2bd1a04b29e4fddb2561e79b2469669b2267982b19ed5e2b16b208bb15f7843b156a82ab1101394b08ea566b05332cdb0237c7bb00c2bdbafef8594afd68c7eaf36b2c5aec90feaaeb49d01ae5a051fae55a4e7ae00d6aeadd08d6c
  | 6, 17 => 0xc3a004a5c341ea04c2fb530bc2c5cd72c2be3098c296c090c2943247c2874b9bc286e059c24a82ecc21b189cc1faf8dbc1bf96fac1a76eecc199886dc172f5a3c152a6cac1438b02c1111d44c0c1cec5c0c1c43ec0a0c64ac04cd5debffd86ddbfefbf52bfe9dd55bfb5ea5dbfb118f1bfa08253bf87272bbf7488d9bf61223bbf520673bf0ae41ebefa4d41bee2dca8bea56133be90b757be88b2e0be31a572be295ec3be0f79afbdc40297bdbdabb0bd77c8d2bd5528babd0dae93bd0b8ff1bd0772bebcd2d22abcb9f7f6bcb45dc5bc775008bc51417bbc4b704abc3d4cc1bc3d0ba6bb80e318bb793bcfbb759f36bb488717bb3504b5bb1ac2b6bae292b8
  | 6, 18 => 0xcdd31af7cdc56b0bcda9ba2acda04317cd9e2872cd6feb9acd386ce3cd2f552fcd1d6fd1ccfdc777cce96d23ccabdc45cc781716cc765388cc294841cc2051a0cbf5c086cbd85f4ecbd74c21cbb3f3c5cba845becb547cf7cb2b7f09ca87b377ca6c31dfca57121cca470063ca295eb9c9f8ce15c9ea477cc9bc489bc9b7fe37c9830a3bc902c76ec8b62797c8945337c872bb7ac83d32bdc824bd3dc8222b00c81a24c1c80ed790c7d94ed3c77ef721c72e25a2c7121dd0c70e4cdcc6717a8dc5f9e698c5f6a03ac5e08fb7c5ae0babc59b6552c5448ce1c4feb971c4ceaa1cc4ca476cc49c6786c49904dfc409476dc3ef0b28c3dccd54c3d1ef80c3b894b6
  | 6, 19 => 0xd94314c5d941f310d93c21dfd91613d2d8828c12d86b3361d85e7961d82eec1bd8207108d7fa9577d7f9635ed7e85a34d7a5f180d75640d0d745e168d735d983d656f88fd62b934ed5e5e4d9d5dc5049d59057acd57fbfcdd5777ce2d54b4a3ed4e0d23ad4d641c3d485d744d4164f0ed3e65872d3bc5ae4d3bac173d3747b86d347b7bad33a4520d333f77ed2f2ef98d2e3d3d0d2deb267d2aeb7cfd2480057d213ea69d2138be4d1f6e089d1f6904bd1e3503fd1c372cfd1b16bc7d164f5e6d1639f8dd15df300d14170abd125c1b8d114a14ed0c79cb7d091cd05d04bc553d0338f3bcfc8cbe2cf817425cf721afeced62b7cceb5e9dfce79574ace727a81
  | 6, 20 => 0xe3908c3de380c9f1e32ba7bee32b0952e31532dde2b74d91e28c16e7e26afe3ae264877ae1e16211e13fa015e1310e0ee1251d6ee123629ae10f05c1e10aff81e0cde8fee0c2f4e0e094af82e05e923ae058e5ade0315e93dfb986b3df8dec53df3a131bdf274e6edf047085deaa6ab6de7f78b5de6a0835de3d18aade3567a1ddd9942fdd719d42dd43cff5dcc3ff1bdca51a75dc991b1fdc979a2cdc51b68edbbc15c7db7b7756db7a5a23db6234bfdb0e91c3dadc8617dad6f8b3da567065da495f3cda361bcbda30e76ad9fc46d6d9f2ed8fd9f1d673d9d646acd9cd0380d9c95c90d9c75c10d9c2fbd8d9a9c14dd99862ecd9845577d976e368d96222e4
  | 6, 21 => 0xee4515a6ee3da656ee322240edff64f9edff6332eda0e124ed85b985ed7f8897ed5855fdec7225baec5ae82fec3c9cfdebcbdbd6eb93f4fbeb64c587eb2a2625eaefea6eea9d62e7ea3035c2e9ed180be9b87777e9573968e9455784e91f3532e9172458e8e9db4ee8e8ea39e8c910e3e8bb5148e8a1591fe874b347e87252bce81aaa02e7d3ea41e7c79223e7564fc7e729dec8e7218364e6f4560be6e94012e6c904b9e6b2e1f4e64f4e84e62342cbe61920b7e6176ddce5f89dc2e5f2438be5794eb0e5641c8fe518563de50ad656e4f6f820e4d883bbe4a96c8ce48c9623e452926be43b927ce4341810e3fc9b3fe3e6ca5ae3d7ae92e3b5549de395abbc
  | 6, 22 => 0xfbba5ceffbb5c13bfb36a70ffaeb2285fad373f5fa792f28fa78d5b9f9a476b7f995cbeaf8db65d3f8c6f04df8b5f2fbf8ae0c6df8404a31f83b663df832c0aaf7f2bca2f7b99f9df79c7c55f785f367f77ce6c0f74721faf7159caff6cfb911f65e940cf64bd07ef63713e6f620c2bdf5ea9e05f5c4690df5804c3bf5568f44f53ea7aaf515a42cf4f93c13f44e7401f430c1cbf4298240f3f7c31df3ce31dcf3bb9199f337df1ef32c3887f2ba1f8bf29c8daaf258c316f218e427f1d37633f1cd2e42f163f72bf134d458f0ce0d56f0a18dabf082ca5cf032d807f02dedddf008252eefc8dbabef803792ef19d37deef73c23eee31cbfeed28c13eec72c33
  | 6, 23 => 0xfff89ae8ffa73e40ffa0b0f3ff973bd1ff6ffcc6ff31a46cff2816fefee1d876fe86bae1fe3051aafdfbb116fdd88dd9fdd6c8c3fda10865fd850675fd4a2d30fca859a8fc5de3a1fc1a0df8fc180003fc15d007fc0d3f81fbdbe8ef
  | 7, 0 => 0x2f1c546a2ee19d6a2ea310092e9422a22cf130142ccc2f6c2bef8c1d2b5b5b652ad58c5f28b4279a269f180f2563cfef2539b90c2507dd4b2498ee172469e7b422a9756722296eda20e3ccf61fb7693d1f992ff51ddd26ef1d3d18831d134ea11c79c3121c7283ac1ba9074c1aa66adc19e9842d19836634197bf6e4194a9f681929eff6173932c7163c5816158ad4da146a44261416201f13dfa9ad13b2f0c212f1c9131227f09d103a58261016d4490fdcff540fd82de80f791b6a0daa19410c1f09b30b14e3140acc3ce10a0eeb5709646595068ecdb504cd92c7045d85de042e7f7b03c0dca002742a11024e1b8401b640930129179e009978f500149251
  | 7, 1 => 0x55de1f8d5463c9cb5457419e5450156b544853f65419b8b75319cac152e515da504432e1502db0524fe097ec4f7cb4024f6fc6d44f2a1d814f2072f54ee29ddf4e4f84774dadb1d94d5b29204c0b12164ba72e2c4b9c124d4b9779ef4b7d67564a8d94b049f3771249d82c034952ac1d492c588248ef8fd347b0d43a459d8afc441ed814435f04dd42e15e914225efff418c96d440c925683fb8967d3f64c4d33e6f2c4c3e6c2a9d3e3d243a3d1276b83cd566513b99946c389bc83e34f9e75d34ee4cf73462a77333fec38933dc699433d8dee633a2dd7432b723403269a87832681bf4322fc160321bff0c3124618730cb53352fe9a45b2f5a29802f30e13b
  | 7, 2 => 0x7f7ee6a27e1ed90d7d555cad7d4c0a557b9b5bac7afca1567af6f4c97a609e807958978f794c0c16790b1cc777e1df11774aaa7a77372a3b7618693f75d2558a75300ff7749f653974589e507413bdef740f45f773e0022c72ab5f4f7244009c7088ab957062fba8700a7c566e97bb3a6e91ea096e791f316dd8543c6dabeb1f6da94dd96ca5bfe46b58ac7e6accd4e26a2c09ed6a23331b6910899d67b412a8670425a9667b89e266759eef6600713c64a6aa8e62c2cc5961d9161e610f89a960ab4f545f9cc88d5def98155d301b5d5bc742b75b791fcb5b5fdde15a3e916f59ed1cc559d88ff458cfb48e58ce6955586211b357155f2456ef5097561796ef
  | 7, 3 => 0xab4303a9aab67628aa7f54a0aa00195ca93788aaa83117c4a694edc0a63e3cdca49f3cd5a468f3e0a3e991afa383d1a0a274679ca214873fa1dc8646a08e9114a0842015a05519b29f06d6e69e94ac259e1255959df3e1309d90c4e69c1380249b44e71f9abb2d069a8c13909a3ec00f9a0e0be298d34d26986826a9983f178196820c3b967b6850962d4419961e285195718311956a5a7b94fdc750944f262893a352a7938619d49351794092de594d92c76bfa9294c29b91b3abcb916dc82d900848458e5c42998c9cea248c8d4e388bad13c98b2509398a66eac7898f820a889d724e8602d4a38387ea6a81c7ede481926527805328db8027e6d27fb66559
  | 7, 4 => 0xda4258a7da2b1780da21f3f2d9f2ed8fd9a9e7d7d82afa59d74e570ad66cd2d1d2e1f1e5cf56194dcf0c6c0fce521545ccece49bcbd85f4ecaf7fae2caba7674ca9a53baca87b377c8b07b0ac8993180c60535c9c5484f1ac4dac1d1c3331f1cc31a5444c297fdb4c279894fc258eb7ac24a82ecc0fc57a0c0117962bfc90f13bf74eb0cbf11bbafbec4682ebd9b4085bbaadf54bb759f36bb657160bb3bca41bb36f8d5bad7e657baa1a64fba9050c2ba81767bba61cd9ab91232bfb90eb55fb908e42eb7db279fb786fb31b764016cb732dc51b692602ab62b07ceb25b0c10b1d15070b1598d50af8a98efaf0c623eaedfc682ae2262aeacbd047fab735d3e
  | 7, 5 => 0xffaee058fe7895aefdd8bdbdfd1ec2b8fb8c7b3ffaecdd50f9552142f8e80ab8f7159caff6b5bc52f557fc0df4f64ec5f2b38aa8f27ba3cdf261a728ef7da301ef2d48a3eceb61c1eaff649ee9cdf739e834313ee7f2ae53e7aaa3b2e6653cdde621aceae5e95733e4a97d58e46278cbe4014c9be3fa932be3ca679ee2fd77ace162ce29e0a43e3ee05e923ae04e48dcdfc63e4cdfc17260df74c175df6a3ae4df5d8e76df3b3481df081fdade9844bdddf779c8ddebbd9addc87365dd8e8c4ddd7ac9f9dcc3ff1bdac2bee7
  | 8, 0 => 0xe4763b1fe4386609e0cb2df4dd44ebefcdef810bcd52d7cdcbc270a3c97fac86c93231bec6b0bde5c5f96a81b35ff266adf473f8ad8c8e58a9536d8da8fc3611a77db8c7a70cc526a3bd12ad9916a4ca97e41072967edfc8956a5a7b924276378f9730f68cac4f718c29f8e18c0b847c88a3b6dc7560ce0374c0030e7490fcab710ae1ed6d7b8cdc69aa7b2b64d6e24c63a0070f61d112ae5f037e3e4fd73ea549e5240847b0d43a46e757da4488eff642de074340c925683da141243bd5fbc93a1aa6c2380b1a5e376a4f692f9bd66c2781934224f1d90e21f40ce018bc18ae16ed244d141f8fdd0aa88b720935ca560801277905604480052b8f99022dc36b
  | 8, 1 => 0xfdf4a2a0fbadfa39f8350b36f66551d3f24622c7f0b5a60bedb7d9ddeae241fde6a92132e6453d48
  | 9, 0 => 0xf92dd199d43a869fba47a138b749d50ab4743d2ab03b1c5f9ffe539c9311a7b38f8b65ae62a89ff73ef2c9303e51fe3b
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaf0f0f0f0f0fff0ffcccccccccccccccccccc0000cccc00ccaaaaaaaaaaffaaffffff3333ff003300fafafafafa00fa00f3f3f3f3f3f3f3f3
  | 0, 1 => 0xffff0000ffff00003333333333ff33fff0f0f0f0f0f0f0f0cccccccccc00cc000000ffff0000ffffffff0000ffff00fffafaaaaafaffaaffffff0000ffff00fc
  | 0, 2 => 0xfcfc0000fcff0000fafafafafafffaff3333333333333333ffff0000ffff0033f0f0f0f0f0f3f0f3ffff3333ffff33ff0f0f0f0f0f000f000000ffff0000ff00
  | 0, 3 => 0x55555555555555553333333333cc33ccffff0000ff000000aaaaaaaaaabbaabbffffffffff00ff00ffff3333ffff3333fafafafafafafafaf3f3f3f3f3f0f3f0
  | 0, 4 => 0xaaaaaaaaaaafaaafcccccccccc0fcc0f0505050505000500f3f3f3f3f300f300ffff3333ffff33ccccccccccccffcc00cccccccccc33cc33cccc0000cc000000
  | 0, 5 => 0xcccc0000ccff00ff0a0a0a0a0a000a00ffff3333ffff33003333333333003300aaaaaaaaaa00aa00f0f0f0f0f000f0005555555555005500ffff0000ffff000f
  | 0, 6 => 0xf0f0f0f0f0c0f0c3333ffff3333ff335555555555445544aaaaaaaaaaabaaab0000cccc0000cccccccccccccccccc000505050505050505f0f0f0f0f0fcf0fc
  | 0, 7 => 0xcccc0000cccc0000ffff0000ffff00ccffff3333ffcc33000f0f0f0f0f0f0f0f0a0a0a0a0aff0aff0000cccc0000cc00ccccccccccffccff8a8a8a8a8a888a88
  | 0, 8 => 0xeaeaeaeaea00ea00eeeeaaaaeeeeaaeeffffccccffffccff0000cccc00ffccff3333333333fc33fcffff3333ffcc33ccf0f0f0f0f0f5f0f5ffff0000ffff00fa
  | 0, 9 => 0xffff0000ffcc0000f0f0f0f0f0f1f0f1fcfcccccfcffccfff2f2f2f2f2f2f2f2f0f00000f0ff00ffffff3333ffaa33aaffff0000ffff00eefcfcfcfcfc00fc00
  | 0, 10 => 0xeaeaeaeaeaeeeaeeeeeeaaaaeeffaaff0f0f0f0f0f0a0f0af5f5f5f5f5f0f5f0ffff0000ffff0055cccc0000ccff0000d0d0d0d0d0c0d0c0f0f0f0f0f0c0f0c0
  | 0, 11 => 0xffff0000ffcc00ccfafafafafa05fa05ffff1111ff001100fafafafafafbfafbcccc0000cc330000ffff3333ffaa33225555555555505550aaaaaaaaaa88aa88
  | 0, 12 => 0xfafafafafaf0faf0aaaaaaaaaaeeaaee0000ffff0000ff33cccc0000ccff0033aaaaaaaaaa33aa33f0f0f0f0f0a0f0a0f0f0f0f0f0fff0fc33333333333333ff
  | 0, 13 => 0x3333333333ee33ee0505050505ff05ffffff3333fff033f0f5f5f5f5f5f4f5f4aaaaaaaaaaa0aaa00a0a0a0a0a080a080f0f0f0f0f0e0f0eccccccccccc0ccc0
  | 0, 14 => 0xf3f3f3f3f3fff3ffeeee0000eeff0000cccccccccc88cc88c9c9c9c9c9c9c9c9fcfc0000fcff00ffcccc0000cc330033fafafafafafffa00cccccccccc55cc55
  | 0, 15 => 0xcccccccccc03cc03ffffccccffffcccc0a0a0a0a0a0f0a0ff0f0f0f0f033f033fcfcfcfcfcfffcffffff0303ff000300c0c0c0c0c0ccc0ccaaaaaaaaaa0faa0f
  | 1, 0 => 0xcccccccccc11cc11eeee0000eeee00eeffff3333fff033300000000000ff00ffffff3232ffff32320505050505040504f0f0f0f0f055f0555555555555545554
  | 1, 1 => 0xffff1111ffff1111fffffffffff0fff0ffffaaaaffffaaffffff0303ffff03030000000000330033ffffffffff33ff330000000000cc00ccfcfc0000fcfc00fc
  | 1, 2 => 0x1111111111111111f0f0f0f0f0fef0feaaaaaaaaaaaaaa223333333333223322ffff1111ffff1155cccc0000cccc000cffffffffffccffccaaaaaaaaaaccaacc
  | 1, 3 => 0xf0f0f0f0f0e0f0e0eeeeeeeeee00ee008888888888cc88ccf0f0f0f0f030f030aaaaaaaaaa22aa22fffffffffffcfffcaaaaaaaaaaa8aaa8c8c8c8c8c8c8c8c8
  | 1, 4 => 0xf0f0f0f0f0f4f0f4ffff3333ffff3377f0f0f0f0f0f0f0ffeeeeeeeeeeeeeeeeccccccccccf0ccf0ffffffffffaaffaa3333333333773377ffffffffffeeffee
  | 1, 5 => 0xfafafafafafefafefcfcfcfcfcf0fcf033333333333033300000000000550055aaaaaaaaaaaeaaae00000000000f000ff0f0f0f0f0f0f030ffff0303ffff0300
  | 1, 6 => 0xffffffffffffff00ffff3333ff333333ccccccccccc8ccc8f0f0f0f0f0ccf0ccfafafafafac8fac8ffff0303ffff030fffffffff00000000ff00ff00ff00ff00
  | 1, 7 => 0xfffffffffffafffa00000000000300033333333333aa33aaccccccccccfeccfe0000ffff0000ffccffffffffff32ff32aaaaaaaaaaf0aaf03333333333373337
  | 1, 8 => 0x3232323232323232cccccccccccdcccdeeeeeeeeeeaaeeaac8c8c8c8c800c8000000000000ff00cc0000000000fa00faffff3333ffff3322cccccccccccfcccf
  | 1, 9 => 0xee00eeffff3333ffff3330ffff0000ff330000fcfcfcfcfcfcfcfcffff0000ffff000c0000000000fc00fcf4f4f4f4f4f4f4f4ccccccccccddccdd
  | 1, 10 => 0x5050505050f050fccccccccccaaccaa0000000000050005ffffffffffc8ffc8aaaaaaaaaaaaaaffccccccccccccccff0000cccc0000ccffaaaaaaaaaaaaaabb
  | 1, 11 => 0xfefefefefefafefaffff0000ffff0005ffff1111ffff1100cfcfcfcfcfcccfcc0c0c0c0c0c000c000f0f0f0f0f030f03fefefefefe00fe00ffffccccffffcc00
  | 1, 12 => 0xffffffffff00ffcc3333333333323332333333333333330033333333333f333ff0f0f0f0f0b0f0b0ffffccccff00cc00aaaaaaaaaafeaafe0101010101010101
  | 1, 13 => 0xfafafafafaf8faf8ffff0000ffff0003bbbbbbbbbbaabbaafafafafafa32fa323333333333f033f00000000000110011ccccffffccccffccf1f1f1f1f1f1f1f1
  | 1, 14 => 0xaaaaaaaaaaaaaaeeddddddddddccddcc4444444444004400aaaaaaaaaaffaaeef0f0f0f0f0f0f0f3cccccccccc00ccff5555555555115511eeeeeeeeeeffeeff
  | 1, 15 => 0xfffffffffffefffe3333333333ff3300aaaaaaaaaaa2aaa2cccc0000cccc0044fafafafafaf2faf2ffff0101ffff0101ffff0000ff330033fffff0f0fffff0ff
  | 2, 0 => 0xffff1111ffff11ffbbbbbbbbbbbbbbbbf0f0f0f0f0f0f0fcffff3333ffff333f0303030303000300bbbbbbbbbb00bb00ffff0000ffff0011ffffffffffffff33
  | 2, 1 => 0xf0f0f0f0f0faf0faafafafafafaaafaafbfbfbfbfbfbfbfbf0f0f0f0f0aaf0aaffff0303ffff03fffefefefefefefefeffff0000ffff0044fafafafafafafaff
  | 2, 2 => 0xffffffffffbbffbb03030303030303030000333300ff33ffffffbbbbffffbbbbffffffff323232320000333300003333ffffffffffffffcc1111111111001100
  | 2, 3 => 0xfffff3f3fffff3f300000000000000ccbbbbbbbbbbffbbff0303030303ff03ff00003333000033ffeeeeeeeeeee0eee003030303030f030feeeeeeeeeeeaeeea
  | 2, 4 => 0xfefefefefeaafeaafffffffffff3fff300000000000000fffefefefefefcfefc0404040404040404ffffffffff11ff11ababababababababff32ff32ff32ff32
  | 2, 5 => 0x4400441111111111551155fefefefefef0fef0ffffffffff00ff33fefefefefeccfecc0000333300003300fcfcfcfcfcf8fcf81111111111ff11ff
  | 2, 6 => 0xffffffffff03ff030000000000000033fcfcfcfcfca8fca800000000000c000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x802003
  | 4, 0, 0 => 0x10641a0e407834380e406830380b40e834181c40d868321840b81818074050581a0c4050580c1540a04c18074090140e114068300610407834060e406830060b4050240c054040180a0740301408034
  | 4, 0, 1 => 0x7818182e40d8b432184050180e2c4030100e15401034560e4078a81829414034182740c8180a0440787c1c114078184c074078341825407864480c4118340e1e407818440740688440074078343e1e4
  | 4, 0, 2 => 0x78581a0e40783070114078303e374030140e364030305e0740b0180a044050300e114078346a0e4078341834403014082b4068800e1e40683006334078580c3240d86800314180145e074050180a2e4
  | 4, 0, 3 => 0x7830383c4200180a074098307e0740a034420741f03418034078040c39407830063c40d034182941e834180740101c1c3c407814223b4050180a29407834420740781818294030140e3a405018721f4
  | 4, 0, 4 => 0x681c1c444078340e4341f0140e1142103418074078340e1e4030145e0340501406114050180a1f4078300611407818181f4050180a31405034060e40780482054090300e1140781818314068fc060e4
  | 4, 0, 5 => 0xe84c180742503418074068305e074030bc0e1540501c2a114078306a3c4248180a074011201a0740784c181c4010a81807409034060e4078188e054050188c0540781c1c11422818080740d01818074
  | 4, 0, 6 => 0x50580a1140505896054068847e07407858181140501872074030300e3a4078300e374050145611407864260c40d868020040680c1c0b4078305611401034181f40e834060e40784c0e0e4098300e0b4
  | 4, 0, 7 => 0x50180a0742783418034078181807405018181f4078a8520e407938180740784c182b4051340c074078341c25407864480e4079041807405030063c4010041a0540b0180a2f406830080340d868324c4
  | 4, 0, 8 => 0x30e40e1040781c1c55407864a80c4298341803407834421c403030a4074079441829407940181c4050040c0540d86832244008180a3f4078040c0c427834181c4068fc0e1e4028100e1140794018034
  | 4, 0, 9 => 0x78641a214050c072074078181827405018ae0542d03418074090340e1e40780c1c3c407834b20e407830b01141e8340e0e407818ae0c4010a80a2b4068840e0b4090180a074031580a2f40e83442074
  | 4, 0, 10 => 0x681c3c0b40e8340e1e4078180e6040784c185842f8180a0740794018354078183e0e4079781a05401034180742e83418074200640c0540901c1c114079701a0c4050341829406884b60741f0180a1f4
  | 4, 0, 11 => 0x501818074030307e074078040c154078341863409034182940783022254068305e0340d0180e0e4078641a1e40798818034050183e1540303040034008180a0b4210340e0e4051840a07407834422b4
  | 4, 0, 12 => 0x78840e3c41f018720740790418034078180a3b4050180a6640781818664250340e0e4068bc0e0e407834561e40501872034078a8181c4030800e0e4030140e65406830c8074078a818034010a80e0e4
  | 4, 0, 13 => 0xb018182040d03418034010340807403014081f4079040e0e4050180a034050640c3940d868ce0040781818034010340e604090181807407834182740781c1c374078ac1c114010343e0e407834520e4
  | 4, 0, 14 => 0x31180a044030300e1040783056374078180e0e4030300e0b4078a818354078306e6a42784c1807407834425840781c3c3c4010041a1540d8b4320041f0180a07407864820c4078300e69405018d0074
  | 4, 0, 15 => 0x6830063a4078180a6e40799c0c0c407858820c436834180740795018254050180e154050580c3940d80832004050180a6b4078640c0c406830401c4079b01a0c407818186b40784c4207405018722b4
  | 4, 1, 0 => 0x79c40c054078c018034030300e334030e408074030140610407830523c4050180a2b407864300c407818182b4050a8180341f0c07207407834e0034078340e6f405014222e407834b01e40519c0c054
  | 4, 1, 1 => 0x6830a403403014080740a034181c427834420740501818034030307e034010641a0c407834181c407830521140783418034010340e0e406830e4074050c00a034010a85615406958182f4090180e154
  | 4, 1, 2 => 0x50640c0c41f0180a664078a8060e4050180e0e405018ea0740d83c1a74401034182b4030fc0e0e4398180a074050143e11409034520e4078303e1140301c2a1041f0181807407830b03740794042074
  | 4, 1, 3 => 0x78344e0e4078581a0c41f0180a034010346407414018180740783418354050180a584079400e1e407818185840784c181f407834187840d848327740b0180a104278340e1e4069d8180340d0300e114
  | 4, 1, 4 => 0x68307e03409830400740d034060e4079f018074010300e3c4050580c0c4051ecf20740b018183f43d0341807407818060e403030060b4050580a7940e81818034078581879405018182b4090180e0e4
  | 4, 1, 5 => 0x78640c0e407834187d41f0180e154050180a2540794018294068307e1c406880060e4050186407407818182540301c1c0b41f0640c0540e8180e0e4030e45e0740503418034050e40e1140501806154
  | 4, 1, 6 => 0x50640c15407838222e407970260c40da0c320041f0180a2b4078341882407a0418074368340e0e4068300e444079501a0e4078341880407834fe0743f018080740795018314078a8420740303008074
  | 4, 1, 7 => 0x78350e0740e8580c0c41f0c00a03407818640342990418074078a41c3c4278181807407834421f407864300e4032180a07407818560e41f0580c054428341807409034180340d06400844030145e074
  | 4, 1, 8 => 0x5018561540784c18074078a80e1e405034d0034440180a074078580c0e40b018180b4
  | 5, 0, 0 => 0x741a0c01a06c1a07070e94360f0689c2aa0f180140e845068e4182003a83ca00c03a2d41e0c0181c78a0f0683062845050181a0501a83cc20503a114360f3e0140ea8a0783452155078340e2c44a83c540533211436020281c78a1b050580c055
  | 5, 0, 1 => 0x28100e3c42286c1a054901d41a071602d08a9107940185850d8481a0c03a83c1a054821141e060f85508a1d0681c588451f03c0c0503a8001e0d0183911e0d0281d08a8e050340a2b5050340a314228001a0c0182d11a0f0683006a1b460340a2b5
  | 5, 0, 2 => 0xd0343e1542286c1e0d0600d4360f1c81c22a1b010340e0e507834420745a86c1e06018554361a068152aa0f03014180751f0181a0503a83c543903a254360f1501d28a1b4983418075079880a0342286c3400068ad5220f0687c1ca0f068303e845
  | 5, 0, 3 => 0xd8340a040fa83c1a0c038795340f068303ea0f06830069d50d8f8600503a86c1e061901d4368f0281c78a1b07a71361554d03c1a0c4ca83c320d162114360a0681406a1b050641a395078344c0c03a8340a2f01a114360f06a612ea1b07a580a075
  | 5, 0, 4 => 0xd8280a1f1e286c1e50028a54360d028fc38a0f030300e8450d8281a6803a8501a0503a114360f0c83542a0f030340e0e50d83c1a0c0e286c1e0602895414060281c20a1b07940b01550d8681a030aaa801e9f0601d41e064f0140ea91078a8182b5
  | 5, 0, 5 => 0xd83c60070728680c070aa1141e0d5203006a1b0783472585078a80a0342283c1aa303a114363e068140ea1b078340a7d50d8683e151e2a281e07160f14361a068c80ea0a030140e8450d94cc40503a834183f038b15440f0681c1ca1b0d0343e2c5
  | 5, 0, 6 => 0x7818720342286c2805038f14140d2301508aa2078041a75506814a40742286c0c050201d436a6069d40ea0f0601c1c1152283408074228344007070b141a051781d12a1b078a8185850003c1a0c12a0681a0c03a114360f5281c2aa1b168a80e2c5
  | 5, 0, 7 => 0x3c540c14a03c0c05332114361a5481c2aa1b078340a805460340a0742286c1a0c03841436a8068140ea0f008180a07507864001542286c1e0d038394360f538140ea0f068e43e8950d8180e1505a8281e06038554361d0301c2aa1b079500a315
  | 5, 0, 8 => 0xd848540707286c1e810281d434000681d08a0f068ac588450d8281a3915aa44140d0601d43653150140ea1b068140e445078340a2944aa281e06038554360f098e40ea0f068980eaa50d86818071e286c1a46028114360f0607c22a0a030340e155
  | 5, 0, 9 => 0x79880e1542286c1a390182d4360a06814d6a1b0e834720350d83c020d07286c1e5c0981551c0d028100ea91068800e0e50d83c020d3aa9241a0503a1142402068300ea0f15854788450d83c32001628b41a07070b14360f0c8182aa1b078340a825
  | 5, 0, 10 => 0x7834ae0542286c1a053302d41eaf1801508a0d1781c2a8450d8b41a1f16286c3a0d0299941e2a1c8ad08a1b092b81a0750d83c1a1f56a86c1e010001543685068140ea0f0683006ac50d8681a6b0aa86c1e0d02aad41e180681c1ca0f030e40e895
  | 5, 0, 11 => 0xd94c820503a86c1eb40281d414060681456a1b278180a0754883d660d06286d640d0281d4360f3101c58a0f069a03e845078181a0c15a86c340d03a5140c390382d08a1d030e40e8450d8281a070aa86c1e2b160f14360f2a0342aab10d2c0324c5
  | 5, 0, 12 => 0x78340ab942286c342a0287d4360f0681d70a0f068a42a8450d8580c0505aadc040d0281d41e0d5227508ab60681c2a84507834720c03a86c1e0d3400d4140f0b0180aa1b0e8580c05507abc1a0542286c1e15088b94360f06ad462a12068300e2c5
  | 5, 0, 13 => 0x7818d00742283c1a9e1c81d4360f030ac2aa1b0d1400a0750d83c1a660aa86c1a0c03aed5740f0c8342aa1b090343e0e50d8501a052c28282c06068154361a338342aa1b07a700e155078180a0342286c14670681541e160303418a0f0c81872845
  | 5, 0, 14 => 0x103c1a0707283c1abc03a114360f1501c58a1b0783418355068e47e0742283c1a07072b141e500296108a1b0784c0a0750d0340a0342283418071d2114361a0681d5aa1b07834522c50d83c32180aa86d6c0d038b14360f598342aa020681418075
  | 5, 0, 15 => 0x78641a0c56286c28130281d4360d0280c20a1b168641a155078180a0744a83c1a0750a114000f068840e81b078581a0c50d83c2c060aa86c34180681d4142a0601d08a1b090340e6050003c18072aa244240d0601d4140d1c81d08a1b078a42a3c5
  | 5, 1, 0 => 0xd8340a1c05a86c3a0d028714360d0601c66a0007830063c44503c1a0501a8001e0d0616503617030140ea0f068300ebe5078342a3142283c1a07072f54360a0b0340aa1b068e4080754703c1a0c2c2a441e0d0600d41a39061480ea1b090641a055
  | 5, 1, 1 => 0x78901a0c03a86c1e0d601ad41e061c8ad08a0f068e4cc8454883c1a0c0e283c1a07070b140c050384108a1b0903408075068300e2c05a86c240d0385543a0d0601c58a91078303e3c50781c583c422afc1e0d060c551c28068300ea1b050e40e3c5
  | 5, 1, 2 => 0xd83c1ac603aa38240d038394360f06b1588a30028fc0e845078180a6b422adc1e060601d41e300601d08a0a068140ec350d83c1a030aa83c320602b0941e2a0601d16a0f03014080754503c1a050e286c1e0d160c54360f03a8478a1b608340e945
  | 5, 1, 3 => 0xd0641a0542283c0c070aa11436020c8342aa1b078340a2550d83c1a1c0aa8281a0c0fa114360f0c8018ea060681408075450081a070aa83c2c061ca1156e0a030140ea0a180140e8450d83c322402a83c320d060b15220f15030b0a1b078343e2c5
  | 5, 1, 4 => 0xd8481a0515a86c1e2a158394360f150e43ea1b0786592055000280c050fa03ca80d02a114362d068ac2aa0a030141807548834180708286c1e0d6400d4360d060fc06a7e07818180754883c1a0707286d060d0385540c05060fc0ea0007818181f4
  | 5, 1, 5 => 0xd83c540514a83c6005332114360f280e40ea9107834186b50d83c001518a86c1e06038b141e480681406a1b078a8b01550d0340e1542286c9e0d1c81d41e2a0283006a1b140340a2750d8281a0c01a9f814060281d41eae0683052a1b168601a075
  | 5, 1, 6 => 0x78a8180342286c1e06028b941e9c0281d08a1b1f034180750d83c1ac015a828020d02a11414060601d08a0f068e4068450003c1a070f206c1a050201d41e010683108a0f028445c845030307e0742283c1a0c0faa941e670301508a0f0c83418255
  | 5, 1, 7 => 0x5018960503a86c34cc0687d5440f0601c22a0f180e40e895078180a2b42283c721f1e21141e0d0299908a1b658340a07507818180708a828540501a114360f0f85422a0f030140eca50d8340e1508283c1a0c0fa2d4361a0681c58a00078040c054
  | 5, 1, 8 => 0xd0340a2b42286c1a05018cd4360d1f81c1ca1b01034561550003c0e0e08a03c0c0503b3d41e060601d54a1b078e4063c507814523c42286d9c0d0385559a0d0385508a0a030140e11507834182b162834185203a1141e623a81d08a0f598340a845
  | 5, 1, 9 => 0xd83d4a0569a86c1e0d028d14360f06b480ea1b668340e2c54703c1a6b07286c1e05330f14360d038b1a2a1b0d064000550d83c1a0568283c2c0602a1141e0d1c81d12a3e150140e8450d8281a07072a441e67068314360a069d40ea0f06814520e5
  | 5, 1, 10 => 0x5b83c0c0501a83c600501a1141e0d028304ea0d1c81c168450d83c320d6428180a0719a115220d0601d76a1b07835ac0750e834720742283c1a9b0aa114360f0601c22a0f0681406c35078641a0c6aab501e190683141a392900d08a1b1f0340a665
  | 5, 1, 11 => 0xd83c0a1f1ba86c34620281d4361a0385422a1b030145e0754883c1a0c1aa8000c0c1001d0361a028ac78a12068140e845078a80e0e422834ac0517a1141e2a3a81d08a0d1c81c208450d83ca00c0fa8b41a070aa114360a0c83418a1b050140e115
  | 5, 1, 12 => 0xd8340e155da86c1e0d0635d4360d03854caa1b59034180750d8b41a0716286c1e9b0a8f141eae030300ea0f0c83472845078180a0c01a83c1a3935a114360f030e43ea1b07835362c5078340a0361286c1e0d330394360f028e022a0f0683052155
  | 5, 1, 13 => 0x78340a1c422834720c1f81d4360f068d42aa91068300e3350d850a00503a86c140d029614360f0c9dc0aa1b090140e3c5078300e3c56286c1e06028a54360f0281caaa1b1681c2a3c5510481a07072834725203a2541ea40601c22a00068305e074
  | 5, 1, 14 => 0xd83c0a031e286c1e0d029654142a0385508a1b0d0340a2950d8f41a0503ab601e060281d4360f06831a6a06028fc0684505034720c03a83c0c0c01a1141e0d380300ea0d060800e8b50d8681a580aa86c1e0d061b947c0d0287d08a1b1403418075
  | 5, 1, 15 => 0xd84c0a3f03a83cce0d1ca114360f098300ea0f15014b08450003c182b08a06c1e0d5a81d480190681508a020681c2a8450d8f81a0501a86c140d02b4d460050382d08a1b078581a1550e8c00a074228001e0d060a511c0f068ac1ca0a0301406845
  | 5, 2, 0 => 0x7834720765286c3a0d0600d47c060281d08a0f030140e0e5078300e2c1e28180a0c0382d4360f528c80ea1d0301418075078198a0c03a83d980d0600d41a052900d08a1b07814383c50003c18071ba03c1a1f072114360a0683056a1b090340e0e5
  | 5, 2, 1 => 0xd8080e151e28180a3f03a2541e0d1c8ad08a1b078041ab552f8340a0742283ca80d060a54360f0301462a0f030300e8950d83c1a0307280014061c81d0360d0600c16a1b07834ea03506814182001a86c040d038b141e191801508a0a0783418035
  | 5, 2, 2 => 0x78640c050628740c0c03a114360f030143ea1b0787c1c3c5078a80a0344aadc1e060385541e300385508a0f0681c1c1e5078a8182b4228280c0503a2541e0d0398108a1a0281c788455103c1a075ea83c0a1f08a11436120c83418a1b0d0340ec75
  | 5, 2, 3 => 0x781818070aa86c1e39158f141e19029e508a0a0687c2a8454703c1a0c2ca8347e07070b141e16068e508a0d06080068450003c820c03a06c1e050184541e060383908a1b0d0340a315030300e0b42283c0c7503a1141e0d1c81d9ea0a1501456845
  | 5, 2, 4 => 0xd8b4540503a83c0c05332254360f0281db4a1b05034061555103c320d0728280c050201d41e540681418a0f0c818188450d83db20d4c2834720719a11414060281c2aa1b078340ebd50d8347e030aa86c1e621c81d4340d0383908a1b0d0352a155
  | 5, 2, 5 => 0x488347e07072834183f03a1141e30028ad08a0f02830222e50d8340e0e082834ec0501a1141e010685508a061f81c2a8450d8281a3203a86c1e0d060954280d0385508a1b0681c1c0b50d8f8320d02a86c3a0d038394360d1c8bc0ea0a0c8180a845
  | 5, 2, 6 => 0xd8a01ac003a86c1e0d1c8a541e060296108a0d0281cca8450d83c1a6b07286c1edc03b6d4000f030300e80f1500c2a8455f83c020d06286c240d060ad4360f069a0b0a1b1f0340e15505034180742286c34060281d414060385508a0f068e418035
  | 5, 2, 7 => 0xd834180403aadc1e160301541a520385508a1b078a8182954883c180708a86c1e01068b143628069a00ea0f03014182b50d83c543903a86c1ea56901d41a200383908a0f0c8040c055090081a0707280014060281d0360f0c8341ca0d0281d76845
  | 5, 2, 8 => 0x78580c0506286c042a0281d41e160681584a1b07b7c1a9850d82818071e28281a3901a1151c0f068980ea0f02830523c54883ca00c0fa86c1ec8038f141a391f80d08a8a078140e1150d9f81a0403a86dbc0d0281d41e0d028d508a1b6e8340a075
  | 5, 2, 9 => 0xd83c32004c283c0c0501a254360f06815c2a1b0784c0a1c507834180745a83cf6060601d4362d068143ea0f150300607507818182b42286c1a52038b141a051f99908a1b0681c2a445078581a0542286c1e0d4c38141e0d0619908a0f0683006295
  | 5, 2, 10 => 0x7834720707286c1e670683941a05038cd08a0d1c8300e0b515014080742283c2c053ca114360f028d478a1d068e4180750d8f81a0515ab881e0d038b14240d0383858a0a3d8180a075078e40e3c42286c1e070a84541406028ad08a0a06814cc845
  | 5, 2, 11 => 0xd8340a2f03a86c1e0100055436850681c2aa16030147e845068e47e0744a86c1ee30385541e160303108aa207940180750d83c1a3918a8180a0305a1143a060280d08a0f06830520e50d83ca01f0aa86c14190685541e7b3c81d08a3e068e40e845
  | 5, 2, 12 => 0x5103c18072aa86c500d029ad436130281c16a1b05035a4075078340a0c01a83c320d1c8314361d098140ea1b478a80a0750d8481a3203a86c1e0d158394360f068e43ea02068140e0e5050580c054228281a3903a254360f338000aa14068300e8b5
  | 5, 2, 13 => 0x4503c260503a86c1e0d1900d4360f0c9302aa1b050a80a1f50dad81a0503a83c0c051901d522120681c1ca12068300e84507835800c03aa441e130601d4361a0681536a1b07834b01550784c1a0c03a86c1e0d0ab5d4360d430140ea1b078641ab85
  | 5, 2, 14 => 0xd83c321302a83c720708a114361a0c8000ea0f0300c2a84507858020602a8180a0705a254360f06854dca1d030140e895078340a0c0e286c1e05158454361a1507c2aa1b140340e1550d8081a050fa83c1a9e0280d5140f1501c58ab7010340e155
  | 5, 2, 15 => 0x1f0c00a0742283c0c3203a114360f0601caaa1b0781872075050340a0342286c34500385541419068e508a1b078140e375078641abc42283d2c0503a1154453068300ea0f068e4cc8950d83c1ad30aa83c1a0c01a114360a280140ea1b440340a075
  | 5, 3, 0 => 0xd83c1a1f72286c140d1585541e060289508a1d0681c1c2c50d83c2c0508a86c1e0d1081d4360f0981c2aa0f0607c788450d034061542286c1e193b83141e0d0609c0ea1b0a0a80a0750d84818071e28340a040fa114040d0601c2aa1b0681c1c335
  | 5, 3, 1 => 0xd868540c03a86c1e300287d4361d0680c2aa1b07830063c50d83c1a0c2cab601e060601d43608068140ea1b06814080350d8681a3903a86c5acc0681d41e240681c1ca0a0287c788450d8681a0772a8281a6803a1141e190301512a0d03838580b5
  | 5, 3, 2 => 0x50180a0303a83c0a0c0f8455ce0d0601c66a1b0d1201a0750d83c1a0773286c1e410281d41e0d1c83056a0f068304eaa5078041a0501a86c1405018f143653068300ea0f0301c2a89507818180303a83c1a392c2114360d0185416a3e068140e845
  | 5, 3, 3 => 0x4503c1a1f16283c0c0c038395221d0681c1ca0603854168455103c0e0e1e28740c070aa1140002068300e81b07865d00555003c1a07072a281e0d018554360f4e0ac2aa06028100e8454703c1a0c14a83c542b0aa1141e190683858a1b140340a2b5
  | 5, 3, 4 => 0x5003c320d0628340a072221141e0d1c80d12a1b068e440075069180a0442286c1ae9038e94360f150ac58a1b0784c0a2b50d83c320d63286c7c05038f141a0c0384108a1b068e40ed150d818725203aa441a070702d41e0d0383908a0d0601c16845
  | 5, 3, 5 => 0x7834180775aa681e0d038394360f0c8902aa91078641a0e50d809980d03a86d06190685541e190683108a1b078344407507834186b42283c32060aa114360f270140ea1b07818181f50d8501a050fa83c1a0c03ba9400060281c2080a068e456845
  | 5, 3, 6 => 0xd8b41a0772a868320d0aa114361a068303ea1b278340a0350d83c1a1512a86c7c0d0383948a0a030140ea1b07bb01a1550d83c0c0503a83ca0050fa114360f0383878a0d1c80c16845078180a2b44a8281a0535a114360a030143ea1d068e406845
  | 5, 3, 7 => 0x450681a0716283c1a0c7681d41e160301512a0f068ac1c2c50d8641a05022afc1e01068554360f0681c3ca0a0681c2a8454d03c1a0c35a86c1e500280d4362d068e40ea0d02998168450d83c1a2603a83c1ac80601d4361a120340ea1d06814cc845
  | 5, 3, 8 => 0xd83408070aa86c1e6203a8551c0a068143ea1b078a8521550da301a050fa83d680503a114361a0c83458a0f0c81818075078340a5842286c1e010301541e0d02b5d08a4f030140e8450d93c1a050e283c1aa44c2114360f069180aa8e0783418995
  | 5, 3, 9 => 0x519c1a0542294c1a0c03ab141e0d029b908a0f18014068950d8681a9803a86c1e51028a54360a0681c58a0f06814183550b0180a0b422834720705a2541e0d3400d08a1d0b0180a8450799c1a0c4228741a3903a2541419030140ea1b079400a1c5
  | 5, 3, 10 => 0x7834182b42283c2c0d028314360d0281da2a0f030ac2a845000280c0c03a03c1a660aa115140f0681d28a1b0781c1c1150d8180a5203a86c1e750384540006060fc0e81b0501c2a3c50d868020d02a86ddc0d0281d41e9c0385508a1b0d0001a1f5
  | 5, 3, 11 => 0x4883c540c0fa86c1e190003141e2a038b108a1b07bbc1a0c50d828543903ab881e060281d41e0d0280d12a0f098140e845078641a3944aa299a0d038b14360f0c83528a0f3d834180754703c0c0c03a86ca60d0280d5220f068ac1ca00078a818034
  | 5, 3, 12 => 0x4d03c1a0c15a86c1e190c0b141e160683108a1b0d06400155470681a0c03a83c2c060aa114360f06815e2a1b078a80ea150d034561542286c1e192a0154360f06bc13aa8e050180a0750d83d380716286c1ecc3c81d41e390601c78a1b07834d0595
  | 5, 3, 13 => 0x450b41a07162834180719a114361a068ac58a1b05014563c50d8b41a0503aa281e0d03ab54360f06bc80ea17030140e8454503c1a9b16286c1e0d2c039414160681508a0d1c8100e845068307e0745a86c0c0c1001d41a050184108a1b06814082b5
  | 5, 3, 14 => 0xd868c4070aa86c1e301c81d4360d0281c6ca1b068305e0750d8b4320d16286c1e062b815436ce0681d5aa9107834420750d83de60503a86c342b0a8f14240d0385508a1b278340e1550d828c40503a86c1e0d35ab556e0f0683006a0a1c81c78845
  | 5, 3, 15 => 0x6814183f01a83c1a030aa114001b0d0640080f0b0041a0551f0180a0744a8081a0c0383941e16030300ea1b078180a27507834d06b42286c1e0d02bd14000f068a41c81b2d0340a0750d83ca0070aa86d820d0281d56e0f030c80ea1b07814b0115
  | 5, 4, 0 => 0x7834381542283c0e0e160f14000f068304e80f0f854788450d83c1af67aa86c1e0d060a5436b6068300ea1b07834720750d83c0e152aa8281a050600d41e0d0f8b108a0f068e4568950d8281a390fa9f81e0d0600d436120681c58a0a0b0180a075
  | 5, 4, 1 => 0xd9741a0503a86c1e0c038dd4360f0185478a1b07834b21550d8681a290aa86c7a0d0385541a0c1f80d08a1b090641a0e50d83c1a057baac41eb0069d14360f2e0340aa1b07834062c50d8281a0514a86ca619068154360f060ac22a0f068144a845
  | 5, 4, 2 => 0x78340a0365283c0c0d0607d4360a030e40ea0f06bd8182950d83c3e2c1e28001e060600d036530681c2aa1b078041a3950d818723f03a93c1a3903a114140d0600d08a1b0a03472075078a8721f422a881e0d060c55440f208300ea1b010340a075
  | 5, 4, 3 => 0x78180e0e0aaa441e07070f15f00f030300ea0f0601c788450d8b41a2b16286c341906b1d41406068143ea0d028100e8450d83c1a2b56a86c1e50028d54360f150e406a0f150145284507940720742280014060280d1400f0601c78a0f0301c58845
  | 5, 4, 4 => 0x79881807562afc1e0d038394360f208300ea1b2983590075078340a0367a86c1e610281d41e0d340ad08a0d03854208450d83c5405332be014060281d4360f09814b0a1a0681c58845078180a2e4228f81a0c03a1141e0d060700ea1b078340ee45
  | 5, 4, 5 => 0xd8681a1518a83c0a0c03845436050201c78a1b0681c580b50d83c1a0548283c1a6b0aa1151c0a068e40ea1b078183e1550d83c1a0c4ca86c3a0d038b14360a0681462a91078340e1e57103c1a3903a86c1e300281d4003e030140e81a0385478845
  | 5, 4, 6 => 0x740c0c03a06c3407160f141e0d780300ea0a069d40e8450dbe81a0503aa8814060281d436f9068140ea0d0280c66845068fc0e0e42286c1e620280d4360d038b020aa207a7c18075078e4063c42286d4c0d0281d4361a1501456aa20781818075
  | 5, 4, 7 => 0x468280c0503a86c1e2a4d8554360f069ac58aa20d034180750d8340a2f01a83d3c05038454000d060800680f029987884507834181c45a8001e06038390360f06a7930a8a078340e2c500018180705a06c240d1583941e0d03a5108a0a0681c1c845
  | 5, 4, 8 => 0xd8501a0503a828320d06211414050384508a0f0b0340a8950d848540503a83c540c03ab14360d0201c1ca1b07bec1a1550d83c1a0531a86c5a2a038554360f03855b4a0f06b580e845078300e114228f81a05332114360f0c83458a1b0781422255
  | 5, 4, 9 => 0x1f034720744a86c1e0d5181d41e500281d08a00050640c0540799c1a1542286c14060281d41e39038f112a1b0781d283c5078340e0e5528180a2f03a115220f7783418a1b07a7c180750003c320606213c1a0503a114360f030300ea0f5703418035
  | 5, 4, 10 => 0x280c070aa03c1a0c35aa943645068100ea0f6e0300e1150d83c1a6814a8b41a0716211436de0c8340aa0f0681d5a845078340e0e45a86c340d0601d41a0c0382d16a1b0d0180e15507818721f4228741a0c03a2d4360d029900ea1b078a80a035
  | 5, 4, 11 => 0xd83dde0d0aa83c26050601d41e06520300ea0a06814b08450d8340afc03aa441e620601d4360f1501438a1b0799c1a2c50d83c0c3901a83c0c0514a1141e050395508a1b050348c0554883c1a580728001e54068311220f060ac78a0f06830b0845
  | 5, 4, 12 => 0xe8340a0c01a83c1ac50600d436021501c2aa0f0280c78845078340a594228001e0c088b901e480681c58a1b078180a6650d83c1a077f283c820c03ab141406520140ea0f0c834188b54503c0e1508a86c1e0d7e85541e2a0601c58a1b0783464d35
  | 5, 4, 13 => 0xd9241a0503a86c240d0287d4360f1507c1ca1b6683418075078356a0742286c1e0c2c0f14362d0687c2aa3e0681406845078340a0307286c349c0281d41e160685508a0d02830060b50d83c1a2b162a681e0d061614362d038b078a1a150140e845
  | 5, 4, 14 => 0xd83c543915a8741a0c01a114000a030145689107834182950d83ca007072bfc1e0d0601d4360f281d40ea0a06814068950681c2a334228001e06060ad0140d060ad08a0d028fc06895090340e0e42286c9e0d0383941e0d0600d12a1b079040a035
  | 5, 4, 15 => 0xd94c0a071e286c1e0d342654140f030e40ea1b07835801f50d8740c3903a83c0c0518a114000f060a47881b07834ae0554503c1a0514a86c1e67000554360f578c00aa1b068bc0e155800081a0503a83c1a030721141a0c0182d08a0f069d406845
  | 5, 5, 0 => 0x78180a1f42283c020d02ab14360f313200ea1b07864ee0e50d8b41a0c03a83c1a0c15aa941e0d0600c2aa1b0901c1c3c5078581a0c03a86c1a07160cd4000f0b01818891078300e3750d83c1a0513a86c1e75039554360f0683136a1b030e40e0b5
  | 5, 5, 1 => 0x7834190203a86c1e060280d4360f0c81872a1b07b240a31507834182b45a86c1e0d148554360f06a913aa1b808340a0750dad81a070aa86c1eaf068155440f069c00ea1b0d0353615507814061142283c1a0c0f8b141406068e40ea00050580c054
  | 5, 5, 2 => 0xd83c0c6803a86e080d03b914360f038546ea0f208341807507834180781a8347e030aa114360f033000ea0f310e40e8450d869980d15a868040d0601d43653069d40ea1a068143e845078e4563c42283c1a05060954360f1585422a1b010343e155
  | 5, 5, 3 => 0xe8340e0e422834722f03a114000f068300681b078140e6950d8695c0d03a86c1a391f81d4362d000340ea8e090340a075000081a0707206c340d0280d41e0503b6908a0a0680c2a8454883c1a0c18a86c1e0d6934d4360f06b1530a0f0683062255
  | 5, 5, 4 => 0x3c0c3203a06c1e1906b994361a069a00ea1b0786482055078140e1144a86d4c0d03a8541e2a0283052a0a068c80e845078340e2c42286c1e2a6401d4360a068e40ea91078341899558a0d60190028340e0e05a114360f069c00ea3e0c8340a845
  | 5, 5, 5 => 0x78641a7542286c1e410385543704068140ea1b078146e6a50d93c260503a8681a0c038b14000f068303883e0681c2a8450d8081a0c03a86c1e0d03a85434060281d08a8e0783418275079201a0514a86c24cc0681d4361a0287c78a1b050a818075
  | 5, 5, 6 => 0x3f034080742286c1e05158dd41e190001508a0f778340a8450d83c1a990aa834180403a114360f038b078a1b078360cc750d83c54051aa8281a0c0181d41e0d03839d6a0f150e40e8450d83ca00c15a83c320d072114360f828140ea0f068e452845
  | 5, 5, 7 => 0xd83c600c03a834a4071621143602000340ea1b07905900750783418074a283c0c0c3c81d5140f030140ea91050180a075050300e3c4228000c050201d0361a548140ea9107a7c180750d83c0c3915aa441e060601d4360f068e4cca1b030140e105
  | 5, 5, 8 => 0xd3301a074228f81a0515a114000f0607c2281b078580c3950781c2a114228341820038b14360a180140ea0a03014f20754703c1a1f07286d1e0d0601d5221a068300ea0f06815c28450d83cd80d02a86c60051f81d4360f03014d6a0f06bb40e0e5
  | 5, 5, 9 => 0xdc1c1a0503a83c1a2b0721141e0d1c87d08a0f0601c788b50d83c0e2c08a86c1e54028954360a068140ea8a068fc0e2c5068145e0742283c1a3918a114360f4f81c2aa1b078180e1550d8681a0535a828320d0aa114360a068303eaa2078041a0c5
  | 5, 5, 10 => 0x7834b01542283c020d02b5543614068300ea1b078c00a665078a8181f422a441e0c2c0f14361a0c83530a2d068300e2c50d83c2c4102a8350c0503a1143612150300ea0f069c00eac506814060b44a83c1a0c03ab55440f3101c1ca1d0681406895
  | 5, 5, 11 => 0x7940180742286c14010681541e0d028840ea0f068c806845078601a0c03a86c14060601d4360f068e406a0a150143e8450d83e10a502aad81a0503a1141e050601caaaa007940180754893c1a0707286c0c0c1f81d49e0d0601d08a1b0799c0c055
  | 5, 5, 12 => 0xd83c0c0515aa381e0d03bad4360f1583878a1b078e43e3c50d83c1a0533286c142a0280d414500281d08a88068140e8450d868ce0d02a86c34010685541e48030140ea8a07a700e2c507814561142286c1e2a0600d5220f2801c1ca1b07b7c1ac45
  | 5, 5, 13 => 0xd83c0a291e283c1a030aa2541e130385508a1b668340e1550d83cb0151e286c1e190c0154360d03855a2a1b079880e0e50d834185203ab601e0d0600d41e061c81d08a1b07834721c50781418031e283c1a050616541e05038dd08a1b07834b02c5
  | 5, 5, 14 => 0xd83c1af10aa8741a030aa1141e0c018f108a08068140e845710281a0503a8340a0401a114363e150140ea1a068e40e845470281a0c03a86d180d0601d4361a660000ea1b848340a075050345615422ae81e0d038555440f1501c1ca0f0b01422845
  | 5, 5, 15 => 0x5f83c020d5aa86c1e300280d41f0a06a6108a1b068e40e0b50d8180a0719a86c3a0d1c81d4360f06a6c2aa1b09034181f507b301a0c14a86c1a392900d41405018f108a0f06830060e50680c2a0b42286c5a190681541e300287d08a000783418354
  | 5, 6, 0 => 0x4503c1a3903a86e160d0281d40c392901d08a0f06830b08b51403418075528081e0d0601d41e06028303ea1b090340a0750d83c540707286c1a56028bd5220d0601c74a0f06815328450d834720708286c5a0d038554000f0b0341881b07834520e5
  | 5, 6, 1 => 0x738340a071d283c1a03038394360f068304ea1b07814521150d83c1a0501a834722003a114360f0c83472a0f06bc0180350d9681a070aa86c1e0d1c9ad436c10681c2aa3e0281c78845068e40ed142286c1a071b05541e060281d86a1b498340a075
  | 5, 6, 2 => 0x58869600018a86c7c0d0287d436020c8340aa1b078340a1c50781c1c3c42283cea071e211414060287d08a0f030140ec250d8340e151d2a441e50060ad51402068140ea0f068140e1e507834440742283c0c0c0fa114360f06b000ea0f068300ebd5
  | 5, 6, 3 => 0x16834720742286c3a300281d4360f0683862a1b050180a0350d83c1a7518a86c1e413a81d4362d0681456a1b050a80e1550d83c000763a83e180503a1141e190683006a1b030147e035278340a0342286c1e060600d41e130601d16a0f4f8140e845
  | 5, 6, 4 => 0x78140e0e08a86c1e0d0f83941e0d4f01c58a1b078000a3150d83c1a6b72286c280d028714360f28030b0a8e09034180750d83cce0d1ca83c1a4602a1141ec50601c22a1906814088450d0340a0742286c040d0385541e500280d08a1b180140e0b5
  | 5, 6, 5 => 0xd83c323002a8281a071621141e48068e40ea1b07c341ac75450741a0716286c7c060281d57e0f0c8341ca1b07814b0375068100e15422800140d0600d01a3f038b108a1b06814a4035078a8720c03a8001a0c1f80d01e010301508a1b0794056155
  | 5, 6, 6 => 0xd83c60070aa86c14a50281d41ecc030300ea06029480e8450d83c1a0730286c1e050f84551c0a0681406a0a03854788450d83c1a3915a86c1ea50601d4365f068140ea0f068300e2550da3c320d02ab881e0d0280d51c0f0683006a8a0681c580b5
  | 5, 6, 7 => 0x50a8720742286c1e0603839436ce068140ea12010340a075470281a6803a86c0c0c0382d4360f031d40ea060283040075053300c0503a86c142a028ad59a0d0281d08a0a07818180750dbe8320d02a86c3a060601d41e052c0f108a0d0281da2845
  | 5, 6, 8 => 0xd83c32053ca8280c0d0601d4360a0687c2aa8e1f0340a0754883c020d062a881e010685541e0d7827508a1b078581a395488501a0c03a83d987903a114361a150ac2aa1b010340a2b5078300e1508a86c1a0c1000d5140f0c83458a1b07a7cea075
  | 5, 6, 9 => 0xd83c1a2b72286c1e0d03bad41e0c158f108a0f0681536845030304007422a801e620601d4360f0c81818a0d02810568450d850320d02a86c1a39038cd41e0c8701c22a0d028305e0750d8681a0707286c340d3a81d41e0d02bc508aa20503418075
  | 5, 6, 10 => 0x7834720761ab501e0d0601d436140681c2aa0f1501c1c2c5078a83e154228f81a0501a2551c0f0681c1ca1b140340a1f5078581a0c01a86c24770681d41405158f108a2d068140e84507988180742283c1a390607d41e05018f112a1b050640c055
  | 5, 6, 11 => 0x68140e36422834182f03a114360f069a04ea0f0315c0a8450d83c1ac803a8001e0c038450360f1801456a1b069d80a0350d8187e070aa86c3419068314360f06b004ea4f0681c2a845051880a0742286c3405038454360f4e07c2aa0f068300ed55
  | 5, 6, 12 => 0xd83c0c052c286c1a05039954360f098143ea00030145e0740d83c1a053c283c0a0c1584541e0d02bd108a1b078a806155000280a0708a03ca0070aa114360a068300ea1b079501a0c55b83c0c3903a83c603903a114360a0301c2aa0f0681418295
  | 5, 6, 13 => 0xd83c1a051aa83c1a3903a1141a05038e908a1b07830222e54503c1a2b16283c0c390601d5400f150300ea1b069480e15505034721f42283c1a0772a1151c0a06814d6a1b168140e3c50781418071ba86c9e0d038b14360f1507c58a1b068140ebb5
  | 5, 6, 14 => 0xd83c1a0c332a38140d0385541e0d018b108a0f0c8356a8450d8281a3901a8281a0514a1141e060287d12a1b07a70180754883c540707286c340d0296141e0d108300ea0a030e40a0750d834723f01a86c1e50038b141e0d060a508a1b140180a075
  | 5, 6, 15 => 0x78041a3942286c5a0d038394360a06814ccaff078641a0c5030e47e0742283c1a03070554361a4e01c2aa0f0cc3c0a8450d83d660d06286854070aa114040d0281d08a1b07818182b50d8340a3f33283c06151e211436140681456a1b078581a055
  | 5, 7, 0 => 0xd8681a0c15a86c1e7b3c81d41e2a1c80d08a1b1f03472075510481a0c03a86c1e0c148f14362a028100ea1b079880e945078343e0e16286c1e16029e541e0d0601e20a0a030e40e845079400a2b42286c1e39038f141e41028300ea1b050180a2b5
  | 5, 7, 1 => 0x27834180745a83c0c0d0600d41e0d03b9108a0f0b0641a0c50003c260c03a06e080d3401d43616030147ea1b0d0a80e2c50d9e81a0503a83c1b02038394360f0b01818a1b03014060b50d8f41a071628281e060280d4361d0301406a40068140e845
  | 5, 7, 2 => 0x200020681c2aaa20783418035
  | 6, 0, 0 => 0x3c1a0c0fa115441b078340ea160006c240d0601d6221b07834180760d83c320d0280d8360f098140e8b60d8340a070702d8361d068140e0e6002dc1e060281d4000f180140e8450d83c1ac50383996e0a068140e846002381e0d060ad5621a583301a1f64886c1e50028ad97e0f0681418076
  | 6, 0, 1 => 0x6c1e0d0600d51c0f068143e8460d83c1a03038558360f0c8358a0c63f0281a0503a118000f03014180750d83c600d0281d9621a5806400056000281a050fa114140d028300e8460db601e0d038558fc0f068300e8460d83d980d02a658360f0681c1c89606814183f03a119220f068300e0e6
  | 6, 0, 2 => 0x4506c1e0d0287d8361d068300e1564706c1e0d0280d8360f03854788460d83d5c0d060ad8360f152900e1560006c140d0280d6001b078340a0764886c1e0d0607d8360f068300e9760d83c1a07162118360f150e40a076078640c0503a118360f0c8340a0e60006c1a051f80d4360f0c8340a756
  | 6, 0, 3 => 0xd83d98060281d81e0d0281d08ca60d8501e0d0281d836f8050340a076002881e0d0383951c1b07835800760003c020d02a1140006028fc0e845078340a0c03aa98000f030300e845078340a07892118360f0681c1c1560d83c1a05038958360d0601c2a0b60d83c1a75038558001b078303e3c5
  | 6, 0, 4 => 0x5b86c1e0d6901d9221b0a0340a0760d83c320d0605581e390281c788460d83c0c0d0601d8360f0281c2a116079ec1a0503a1191c0f030140e8465103cc40503a1181e0d028300e8b60003c540501a114360a078180a0760006c7c0d0281d4360f150e40e8460d83c1a053c81d8000a030140e845
  | 6, 0, 5 => 0x4883ca00503a119441b050340a07607834720303a1197e1b078641a1560d8280c0d0281d81e0d0281d08cf6000340a5203a114360d060fc0e0e6002881e19068315220f0c834180764886c1e01068158001b078a8561550d869980d0281d9220f06814185860d8681e0d0601d9224f068140e846
  | 6, 0, 6 => 0x6a06c1e0d0281d8360f15014181f60d83c2c0d0280d9141b0d0340a0760d83cc40503a118360f06814560e60d83c1a390287d81e0d029980e846002441a0c1f81d4368d050340a0760d83c0a2b1e2118001b068300e1055006c1e620281d9441b0d0340e1560006c1e0d038394360f02c380e116
  | 6, 0, 7 => 0x6c1e500287d4001b050641a0550d83ca0050601d91c8a078340a0760d83c900d0287d8360d028bc0e84600034182003a11522e2078340a0768983d60190685591c9107834180760006c1e0d061ad4364f06814180765103c540503a118360f06814b01560d83c1a0503b5596e0f0681406846
  | 6, 0, 8 => 0xd83c3201068558001b050340e15507835e03903a119221b06830400760d83c0c390281d9401b078a80a0760d83c320d02c1988a0f068e40e8463f03c1a0501a119621a580340ec7607ab81a0c03a118001b0d0641a155078340a0c01a119441b07988ea0760d83c1a390fa1181e16030140e846
  | 6, 0, 9 => 0x6c1e0d029b94361a06a900e1560006c500d0281d4360f030e40e8460dc50340d0281d9b00f068140e8460003c1a390601d4001b0799c1a0c50d8281aa40281d8001b078340ad7558869600d028c58360f1501c2a2c60006c1e0d522615141b668340a0760d83c1a0514a118360f0683056156
  | 6, 0, 10 => 0xd83c000d1585597e1b078356a0760d83e140d02a6183612068300e0e65103c1a0c03ab19141b078340a9b65106c1e2a3a81d81e06068143e8460d83c1a0503c418001b078340ad350006c1e9c038554000f0301406845078641a3903a119fe1b078641a0560d83e140d028c58000f1501c2a845
  | 6, 0, 11 => 0xd83c1a32039818001b050340a2b5078340a07072118364f068140e8b60006c1e2a038b141a050601c168464886c1e2a0385581e0d029d40e84600034723f03a114360f030340a0360d83c2c19068158001b0784c0a0750e8340a0c03a119f00f030140e846078358a0c03a1181e2a520140e846
  | 6, 0, 12 => 0x6c1a050182d4368d078340a0360006c3a0d0280d51c0f068e40e8460d83ca00503a2d8360f0280c0e3c60d8281e0d1c81d81a051f81d088960006c340d158554360f0681462846078341807422258000a068e40e84588a441e0d0601d8360f66034720765106c1e0d0280d8360f068140f156
  | 6, 0, 13 => 0x2283c1a0503a118360f068c80e1560d83c0a75038f18000f15014568450d83d8a0c038f18360f0687c2a2c6078641a05062119440f030140e8468b86c1e0d0281d8360f06814571664886c1e500296196e0f0681c2a8460d83c1a0c03ab18000f030140e8955106c1e0d3401d8140d0281d08896
  | 6, 0, 14 => 0x3f03c1a070aa1196e1b078340e2c60003c1a07070b141a051f81c2a8460003c1a1f0aa1141e0d0601c2a8460d868040d03855a221b078340e156000180a0705a114360f06c080e1560db601e0d038398001d030140e84507835e00503a1197e0f0c8340a8460006c1a0c038cd4360f0281c1c3c6
  | 6, 0, 15 => 0xd83c0c0503a1191c0f06814181f60006c1e0d018555620f5806400986078340a66422259401b07a7c0a0760006c1e0d341ad4140d028100e8465883d600d4c3819221b078a80a2b64d06c1e0d0287d8360f06814069d6050340a070aa118360f06c600a0760d83c320d02a5d9341b078340a996
  | 6, 1, 0 => 0xd83d980d0607d8360f06a900a0360006c1e1f0a8f1400a007834180750d83c18070a8f18360f0281c22db60d9f81e0d038b1922a207834180760d8340a3f038b18001b078343e2c54886c1e0d0f8558360f068300e2c60d83db20d0281d8360d0601c1c0b60003c320602a114361d068300e0e6
  | 6, 1, 1 => 0x7864020d02a118000a068140e8450d83c1a058325d8360f06a90d00760d83c320d0603980091078340e0e5002441a0c0382d4000f068300e8450d8681a070a8b1800910e834180750003c0c070aa1141e000681c2a8460006c1e0d028954361a068140e846002881e0c038f15448a078340a076
  | 6, 1, 2 => 0x78340a078b2118001b0681408075002681e0d0601d6001b0d0340e1565883d60192605580091078641a0c50006c1e2a028a541e0d02c180e8464893c1a050601d8360f000340e2c60d83c0c0d038558001a0681c2a84507819480503a119440f3101418076078340a0c15a11800bf078041a055
  | 6, 1, 3 => 0xd83dbe0d0281d81e0d0280d088960d83c0a0c158f18001b07834d02b50006c1a070a8414001b0d0340e2c50006c1405038f15221b0d0340e156078340e154222d9621a58064000760d83c320d063119220f28014180760003c1a3901a115141b078340a0760d83c1a070aa519221b050340a076
  | 6, 1, 4 => 0x4883c540503a119440f15014180760006c1e0d358554360f0c8000a0760d93c1a05038558360f0681406ac60d83c0b06038f18360f150143e1560d83c1a0503c659441b07835900760d83c1a0503b818000f03014568450d83cc4050601d8001b0d01c2a3c50003c1a05332114360f0c8340e0e6
  | 6, 1, 5 => 0x5103c1a3903a1181e0d0280c2a8460da31980d0281d8360f0681c2aad64886c1eb3068158360f06830560e6078581a0503a1181e06068e40e8460003c2c0602a114000f068e40e8950006c1e0d03a514360f030340a2b60d83ca005038559440f240340a0760006c1a3f038395220f06a9018076
  | 6, 1, 6 => 0x2441e0d060ad4360f0b0181a0560d83c300d038558000d1c81c168450d83c1a05060a59620f58065d0056078340a3203a118001d068e40e8450006c1e0c038454360f068e40a0760d83e1a19068158001b07835a40750d83c1a0503b9591c1b078340e0e60d8b41a070a8b191c1b07834ea076
  | 6, 1, 7 => 0x78340a0c0181d8360f152780a0760d83c1a3903a118361a068140e3360d8685405038558360f000140f1660006c1e670685543612078340a0760d83e1a0d038558360d0281c203a6068140e0b422258362d078340e1564706c1e0d061ad83a0d0281d088960d83c320d02ad5a220f068140e846
  | 6, 1, 8 => 0x3c1a6803a114360a150140e8460006c1e05039554360f06c680a076078641a05422258001b07834185854883c1a050fa1181e0d0281d2e84658a0d601906855836e2078340e1560d83c540c03a118001b168340e2c50d83c1aa402c198000f06814068450006c1e0d03ab54000f0c83472845
  | 6, 1, 9 => 0xd83c1a05060c58360f068140ebe6078340e154222581e0d0600c0e8464706c1e0d029619221b078340a0360d83472052901d8360f0c8340aac60d83c1a0503c718360f068140ee466c03c1a0c03a1181a0503854168460003c0a1f1e21143a0d0281c2a8460781418071e2118360f068140f1b6
  | 6, 1, 10 => 0xd8741a05038b18001b298340a0750d83c1a070aab19221b078143e3c60d83c0a074b8f18360f068140f1e65f86c1e0d028c591c1b140340a0764886c1e0d3401d80000078341829407835483903a118001b0d0a80a075050340a0303a118001b07814063c50006c1e0d029654360f068163a076
  | 6, 1, 11 => 0x5f83c320d028318001b0681c2a3350d83c1a0503b0d8360d1c9480e846078341807072118360f120340a07658a31600d0287d8001b090340e0e50d03c1a0503a119220f030140e8460d8081e0d038559221b078340a1c60dc7c340d0281d81e19068142a8460d8340a071602d8001b078356a075
  | 6, 1, 12 => 0xd83c1ac803ab18000f068e4568450d83c320d028b19221b078a80a586000340a07082115621a580001a1f65b86c1e060281d8360f180140e8460d8681a050f8559140f068140e2c65883e400d038559621a5803530076078180a7903a118360f150140e8b64706c1e0d060ad9141b078a80e156
  | 6, 1, 13 => 0x78340a074ea11a441b078340a0764886c1a050384188a0a068140e8460d9f81e060281d8000f06814d68450006c1e060287d4360f000340a1f60d83c1a059081d8360f03014180760d83c1807070f181e0d028ad088960d83e14010681596e1b0d0340a0760d8281a050fa118360f068303e846
  | 6, 1, 14 => 0x5106c1e0d038398360f008340a8460d8180a3f03a118360f06814632360d83c1a050faa98360f030300e8460d83c320d028959221b078340a6b60d9f8340d0281d8001b0d0340a1f55103d980d0601d8361a0681418076002441e0c038f15228a078340a076588696019000558360f660343e156
  | 6, 1, 15 => 0x4886c1e0d038558360f06bb40e2c60006c1a070702d4360f068143e8b60006c3a0d038395141b078343e1560d83c540501a118360f0c8000a156050641a0503a118360a030140e8464706c1e0d341ad8360d0281c663a68006c1e0d0385581e0d028ac2a846002fc1e0d0601d41e19068300e846
  | 6, 2, 0 => 0xd829980d0281d8360a0783418076000001e060601d01e0d1c81c58846002c434b00c80151c0f06a780a076000281a0c03a114361a000340a0760d83c1a05158b18360d029480e8465106c1e19068319441b078140e11600034183f03a114000f338340a8450d83c0c05038458001b078340e2c5
  | 6, 2, 1 => 0x4506c1e0d0601d9220f15014180764886c1a0c1f81d9221b0799c1a056470281a0503a118361a660340e1560006c1e2a1c81d4360f310140e1560d83c54c50281d80000050180a0740006c1e19068394001b078641a7557103c1a0503a118360f030140eaa64703c1a0c03a118360f028ac2a3c6
  | 6, 2, 2 => 0x4883c1a3903a118000f0b0340a8454506c340d038558360f06814d01f60d83dbe0d0601d9348e07834180760d834182003a119221b068140ebb64883c900d0281d8000f068300eaa50d83c320d02b559a81b078641a0560d83d5c0d0287d9141b068147e0760d83c540503a258001b0786400055
  | 6, 2, 3 => 0xd83cee0d0281d8000d0281c668450006c34cc0681d5621a580641ac76002441e0d061614360f06814521565b86c1e0d03b95836b6068140e1560003c72071e2114001b0781c2a1154706c1e0d340ad81e0d0280c0e8960d83c1aa4038399221b078340a3560d83c1a0c03c658000f068300e8b5
  | 6, 2, 4 => 0x4886c1a05038cd8360f068e4180760d8340a0c038e98360f0281c78ac60d83c320d830558360f0c835480c60d83d48050384587c0d0281d088960006c1a051781d51c1b07834d6156078140e3c422259141b07a700a0765b83c1a3203a1181e0d7801406846472281e0d0385596e1b0783472076
  | 6, 2, 5 => 0x4883c1a050607d8001b07834b01550d83c1b183401d81e0d0281c5884658869600d0a8c58001b078a8181f50d8281a390281d8360f03014068460d83c54070aa118367e07834720760003c1a050600d5141b668340e1560d83472051f81d8001b07834560e58886c1e0d1901d8001b07834721f5
  | 6, 2, 6 => 0xd83c1a7503ab181e30068140e8460006c1e0515845437140d0340e1560006c1e500601d4360f068140ea165f86c1e1906ad581ecc068143e8460d8481e0d0601d962fa580340a076078140e151e2118360f0681c2ac760006d6c0d0281d4360f068143e8960006c9e0d0601d41e190681406846
  | 6, 2, 7 => 0xd83c1a0c03c6d8360f9219c1a0560d8281e0d0280d8360f0281c583c60006c1e061c81d4000a06814068450d83d980d0280d81e2a1c8140e8460d8281a3903a118001b078140e3754506c1e0d4d8558000d028fc068450d83c1a050a8c58000f06830068450d834723f03a1181e0d0181c2a846
  | 6, 2, 8 => 0xf81a0503a1141e0d029e40e8464703c1a6803a118360f068323a07607b300c0503a118360f15014568464706c1e0d158559f00a068140e8460d83c320d5a81d9220f068140e8460d83ca80d028a581e0d038382a8460d83c0c0503a2591c0f0681406846078181a050601d91c1b078340ead6
  | 6, 2, 9 => 0x50181a0503a118360f068e40e8b60006c1f0a06a614360f528140f2564706c1e0d029659440f068300e8460d83c1a07070b1a2e1b078340e156078181a0c03a118360f0687c2a8460006c1e410281d4363e078340a076502881e0d0601d836060281c168460503c0c0503a118361d030140e846
  | 6, 2, 10 => 0xd8681a050385581e0d1c8143e8460d83c1a0c038c591a0a068140e8460d83db219068158360f0c8180a8460003c1a07072114000d0601c168450003c1a7503a114001d068300e8454703c1a0503a25a4c1b078340a0764706c1e0d5a81d9440a068140e8460d83c0c05038558360f8503418076
  | 6, 2, 11 => 0x4886c1e0d038398000f0281c228450d83c020d0283181e190681c2a8464886c1a0c0382d9221b07834ea076488340a0c1001d9221b0e834180760d835d205038418360f0301c2a8460d8281a05038418360f06831300765106c1e0c038f181e1606814068464883d980d0601d9401b0783418076
  | 6, 2, 12 => 0x347e070aa114361a0681c2a8464703c1a0535a119448a078340e1560006c1e060281d57e0f0c8341807600028320d02a114001b0781c1c3c55f86c1e01068159141b068140e0b60006c1e75038f14360a068140e8464506c3a0d0281d8360f068e40a0360d8347e070a8b18000f0c83418845
  | 6, 2, 13 => 0x4886c1e500287d9141b078641a0560d8281e0d038558360f068e4068460db341a05038558001b0d0340a0755003c1aa40601d8000a0681c2a8454d06c1e0d0601d8360f068300f25607818720503a118360f31014ea0764886c1e19068319221b078140e1165106c1e19068558360f0c8340e2c6
  | 6, 2, 14 => 0x5883d60c9028c58360f06814cc8460d83c1a05018a58360f6f8641a05605035480503a1197e8e07834180760006c1a3f038b15221b068fc0e156078360c070aa118000f06814b084507835480c03a118008e07834181f55106c1e0d03a518360a068140f2560d83e4e0d0281d91c0f0681c2a846
  | 6, 2, 15 => 0xd83d480c038f18360f069a00ee460d83c54c50601d8360f06c180e2c60d83472050382d8361d068e40a0760d83c1a054d85591c1b078340e2c60d8681a0503c498360f068140f2360d83c320d02b818360f068140e8b60d83cf6060281d9141b078340e1560d83c54050181d8360f0301456846
  | 6, 3, 0 => 0x78181a0501a1183614068140e8b60d83c32000385581e160c8340a8460003c1a0501a25400a207988180750d83e0c070a8f18360f0b0180a8465106c1e500281d8360f068e40e8960d83c54050383981e0d028300eac60003c1a0c15a114001b07814b03c50d83c54053a81d8362d068140e156
  | 6, 3, 1 => 0x4683c1a0501a118001d06814068455106c1e05039558360d1c81c168460d83c320d1c81581e050181c788460503c1a3903a118361d068e40e8460d83c1a0503ca191c0f06814568465886960050f8f180091278341807507b301a3903a119440f06814068460d83d5c0d0607d8000a0681456845
  | 6, 3, 2 => 0x6c1e620601d5620f580360cc760d83c1a39038558360f868641a1560d83e520d0281d8001b07830563c54506c1e0d028ad8360f0681c2ae564703c1a0c03aa98360f06b000a0764886c1e130281d8360f0c835481560d83c260d0281d8000d0280c168454886c1e0d060ad800910794018075
  | 6, 3, 3 => 0x78340a034ea118001b079400e1555103c1a0503a258360f240340e1565106c1e0d5a81d9441b298340a076002881e2a0601d41e06068140e8960006c9e0d038554360f0681406846078340a0c038b18360f0c834728460006c1e2a0f8554360f150300e1560d83cee0d0601d8001b168340a075
  | 6, 3, 4 => 0x3c1a3203a114360f740340a0760006c1e0d1c81d4001b068140e3a50d83ca0a40281d8001b078340ee550d83c1aa4830558360f068143e0e65b86c1ea50281d8000f0680c2a8450d83c600503a258360f0287c788460d8681a070a8cd8360f068144e0760d83c1a6803a1183602068140e156
  | 6, 3, 5 => 0x6c342a038554001b010340a0754706c1e0d028a59440f0c8340a8460d83c5405060ad8360f068140e6060006c142a0281d5ce1b068140e3360006c1e1906ad54360f068e40a2b60d83c1a0513aa99341b07834d007607835480501a118360f03014060760d83c1a0514bd58001b0783418295
  | 6, 3, 6 => 0x5103c1a070aa118360d0281c208460d03c1a070aa118001b079400a2b50dc7c340d038558360f068303e156078181a070aa118360d03854580b64883c1a9e0281d8360f150160c0760003c1a0c0181d4361d0681c2a2c658869601906a619409107834180760d83c900d028ad9221b0783464076
  | 6, 3, 7 => 0x4503c1a070a8b18360f06814080760d83c1a0503ba98001d0681c2a8455fa881e0d0601d8000f0601c788454503c1a0503a119401b078641a056488281a0503a118000d028100e8450d83cf60d1c81d8360f850340e156488340a3f03a118360f068e4568464883c1a0c03a118360f120340e156
  | 6, 3, 8 => 0x4d2441e0d0601d8001b078c00a0755006c1e0d0385591c0f06b14180765b86c140d0281d9441b078340e2c60d8681e0d038b18001b07834183150d83c1a0503ca98360f0681c2a3160d83c320d0a8b18001b068e4a4075000280a071e2114360f06814d68460006c1e0d03b914000d0385416845
  | 6, 3, 9 => 0x5886960cc0001d8360f06b200a0760003c320d0aa114000f028300e1150006c1a071602d4360f008340a1564886c1a070a82d8360f000343e1560006c3a0d038b15221b0e8340e1564886c1e0c038f18001b478340a0755b86c340d038558360f06a600e1565106c1e070a8f191c0f068140e0e6
  | 6, 3, 10 => 0x4703c1a05061ad9228a078340e1564706c1e0d02a658367e050340a0760d83c1a057681d800bf078641a0c50d83d980d0383981e0606814568460d83d980d3a81d97e1b07834180760006c140d0287d5441b078641a7560d8281a050601d9341b078340a6b6002881e01068155141b078140e3c6
  | 6, 3, 11 => 0xd83c1a050fc598360d060fc0e84607834720503a118360f338340a8464d06c1e0d038558360f0681c2b2560006c1e19068b15221b078641a1560d83d98000281d8367e0d0340e1560d8340a200383981e1906a900a8460d83c32060281d8001b0d0343e155002281e0d038b14361a068300e156
  | 6, 3, 12 => 0x6c14060281d41e48068140e8460d83c1a0503b298001b030147e0750013c1a0503a114001b07818180750d83c000d0601d8001b0a0340a0750d868320d0281d81e0d5201c2a8460003c54050fa1141e16030340a846078a80a0c03a1191c0f068300e1560d94c1a0503ab18360a068300e846
  | 6, 3, 13 => 0xd8b41e0d038b18360f068300eaa60d8341820038558360f06a900e2c60d83c7205038f19221b078a80a1f60d83c540503a5d8001b0d034180750d83c300d038b18361a000340e1560d83cf60d0281d91c1b078180a0760d83c1a2b0a8b18001b078a80a0350d83e560d0281d8000f280140e845
  | 6, 3, 14 => 0x4506c1a3f038558361a068160c0760d83c1a0c03a2d8360f958041a0564d06c1e0d028ad8001b07864001550d83c2c0d02a118360f660340a5864706c340d0281d8360f6f8641a0c64d03c900d0281d8360f068e4060760003c1a2b0aa114360f5201c2a3c60d83c1a0503b3d8360f0083418076
  | 6, 3, 15 => 0x6c34000681d4001b07834562c54886c1e0d158558360d0281c668460003c0a031e2115221b07834185864703c1a05060ad8360f1c81c788460d83c1a053301d8008e050340a0755103d5c0d0601d8001b460340a0755883d600003b1d9220f0681406846068e40a5203a118360d028fc0e8b6
  | 6, 4, 0 => 0x58a3d6019068158360f06814180364506c1e9c038558360f0b0180a0765883d610d06b1d83612078340e0e6078340a074230d81f0a068140e8460006c1e62038554360f66034182b60006c1e2b0a8f141e0d028303e8460d8481a050601d8360f150300e0e65883d6000028c596e1b078340a036
  | 6, 4, 1 => 0x5103c0a071e21181e0d0281d08c2658be96019068158360f028303e3c60006c1e0d0289d4001b07834d01f50d83c320d0ab1d9400f068140e8460d83c1af01c81d81e0d0281c628469606c1e0d0281d8364507834720764883c1a0503a258367e078340a036002441e2a0601d56e0f030140e846
  | 6, 4, 2 => 0xd83c1b1d038398001b07834521555106c1e0d028c59441b079040a0760006d6c0d038554360d028fc068460d83c1a0c01a118fc0f030140e846078340e15162119440f068140e0e6488340a0705a1197e1b07834d00760003c0c050fa1141e06028300e846488741a0503a1181e0d02a600e846
  | 6, 4, 3 => 0xd83c0e15160f1836f8078180a0765b86c1e0d039819340f068140e8465103c1a7503a119220f0c8340a8465103c320d028318360f068303e0e60d83c54051585596e9107834180765006c1e05038f18360f030340a1f60d83c1af6028a58001b078180a0350d83c320d1c81d8360a0681406846
  | 6, 4, 4 => 0xd8340a3f03a259220d028307e0760d83c1a0c03a258009107834181f50003c1a07162115220f0681c2a8465103c1a0c038558360d028300e1060006c140d1c81d4000007834180340d8f81a0503a118360f068140e0e60d83c1a050e01d8001b068e47e0750006c1e50029614001b068300e3a5
  | 6, 4, 5 => 0xd8741a0c03a118360f06814186b65106c1e75038f18001b07a940a0750d83e1419068318001b078340ea150d83c1a6803aa981ecc068300e8465006c1e0d3a81d8360a068140e8960003c0e151e2114360f06b000eaa64706c1e0d1c81d9227e0783418076078180a0708a118360f310140eac6
  | 6, 4, 6 => 0x281e060281d4001b0e8180a0750d83c1af00281d81ea40281c788460003c543903a1143645078340a0764886c1e0d038b18001b078342a3150d83c1a07072119441b07a7c0a0760d834180705a118360f069d40e84606814182003a11814cc068140e8465106c1e060281d8140f068300e846
  | 6, 4, 7 => 0xd8281a05038558360f0c834189860d83c1aa4028c58360f0c8353c0564d03d980d0601d9441b0d0340a076078a80a07422258000f03034180759306c1e0d038558360f068300e1560d868320d028558360f06814388b60006c1e07160f14001b030140e0b54886c1e070a8f18360f0c83418316
  | 6, 4, 8 => 0x4886c1eef0681591c0f068300e0e60006c1e190301551c1b078340ee460d83c1a9e038558360a0c8340a8464883c1a0515a118360f968340a0760d83c1aa402a618360f06814cc8960d83c540503ab18360a06814080760d83c320d062118000a030340a0755f86c1e0d038558360f0281c22846
  | 6, 4, 9 => 0xd83db805038458001b0d0641a0550006c1e06038554360f4e0140e1560d8340a0705a2d9141b0681c2a0b6078a80a070aa1196e0f068e40e8460d8281a070aa118361d068140e8b64506c3a0d038558000f310140e8450783472050601d8360d1f81c2a8460d83cce0d028318000f028ac78845
  | 6, 4, 10 => 0x68e40a3f03a118001b0d0340e1550003c1a390fa114360f032900a07607834720c03a119221b079880a0764503c1a0503a2d8001b050340a0750006c1e54068154360d060800e0e64886c1e05158f18360f06814b08460d83c1a0535aa98000d028bc0e8454883c1a0c03a2d91c1b07834181f6
  | 6, 4, 11 => 0x6c1e01068314001b07814222e5078340a1f422258009106830400750d8681a05158558360f008340e1560d83c1a070aaa98360f208140eac60d83c1a0c03c498140d1c8140e8460d83c320d02c8d8360f0c8340a8b63f03c1a3903a119141b078641a1560d83d3ea40281d8360f150140e2c6
  | 6, 4, 12 => 0x6c1e06028ad4360f000340a2b64886c1e0d2c0559628f580140e3c60006c1e0d029994360a06814568464883d5c0d0601d8360f06814068965883d600d4c25d9441b07988180760d83c1a070aa2d8360f06830568460d8681aa40281d9341b078340a5860006c1e0d1c80d4000f0681452845
  | 6, 4, 13 => 0xd8340a0305a1181e0d0287c2a8464886c1e500601d8140f06814068460d8741a0501a118001b668340e1550d83cee0d038399221b078340a2960003c0c3903a114360f06815a72560006c1e623a81d5fe1b078340a0760006c1eb30681541ecc06814068460d8340a0c038cd9221b2783418076
  | 6, 4, 14 => 0xd83d5c0d038559441b07834720760d83c1a0515aa98360f06814061560d83c2c0d0281d8360f03034720760006c1e16030155221b078140e3760d83c1a05341ad9621a5807c2a3c60006c340d028ad4360f068140f2e6078180a07422258360f66034561560006c1e05148f141e0d0281c1c2c6
  | 6, 4, 15 => 0x6c5a0d038555220f0281c788465103c0a0c038f18360f06816040760d83c0a1f0a8f19400f06814180760006c1a390382d4360f06814568b60d83c1a68038558001b0e834720754506c1e0d158558001b07835361550003c1a0518a115441b078a8180761f03c1a0503a118360f068143e2c6
  | 6, 5, 0 => 0x783418070a8b19220f068140e0e60d8340a0705a259220d028300e0b6078340a0c03a118368c068140f1660d868040d0281d8361d068140e8960d83c1a7503a858001b090340a0750006c1e2a038394000f068300eac5488741a050601d8001b078a8ea075078180a070aa119220f06b1418076
  | 6, 5, 1 => 0x50340a07082119221b078340a996078353c0503a118001b078340a0350d83c1a3203a118340d0281c2a8460006c1e19068e54360f0c8358a0565003c1a9e0281d9221b078340a3165f83c1a0503a118360f06814622560d83c820d0281d8360f068140f0360da3c1a0503a5d8360f0680c2a846
  | 6, 5, 2 => 0xd83c1a05340ad8360d0281c2a1060d8681a05038b18000f030140e845078001a0503a118001b078340a1c54706c1e0d0289d91c1b07834d01f607834720501a118360f06b140e1560d83d5c0d028ad9440f068300e0e64d03c1a050601d8360f0c8340a8960006c1e0d6001d5220f0c8340a0c6
  | 6, 5, 3 => 0xd83c1a05358558001a068140e8450006c040d038554360f850641a1560d8340a0403a1181ecc0681c2a8460d83d3c05038f18360f06a90720760d8281a050181d8361a0281c2a3c60d83c1a070aa258000f068300e2c50d83c1a3203c9596e1b078340e0e60d83c1a0c0181d9220f068300e156
  | 6, 5, 4 => 0xd9f81e0d03839a001b0d0340a076078041a0503a118360a0281c788460d8340a3f038398001b078343e0e54886c1e9f0281da22e2078340a0760d83c5506038558360d03854168464886c1e060281d8001b078a80a5850503c1a070aa118361d0681c2a8460d83c18071e2118360f1529018076
  | 6, 5, 5 => 0x6c1e0d1c8ad4360f06b480a0760d83c320d4c0559221b0d0340a076078340a074222d81e7b030140e8464503c1a070aa1181e2a0280c0e8460d83c1a0503cbd8360f660340e2c6078340a0314a1181e0d1c8140e8960d83c1a0503a518360f03014f20760d83c320d0a8c597e1b07834ea076
  | 6, 5, 6 => 0x4506c1e0d038b181e0d1c81d088965f86c1e19068318360f06814568964883c1a05060ad8360f06831880760006c1e2a060ad41a390281c168465106c1e01068159220f06814b08460006c1e0d039814001b0d0140e3c50e834720503a118001b078143e1150d83c320d0aa118360f028300e116
  | 6, 5, 7 => 0xd83c54050fa1191c1b078343e1564886c1e052c0f18362d068140e2c607ab81a0503a118368f06a900a0760d83c1aed038558360f068140ead6078641a3902a118360f0281c788b60d83c1a0503a759141b0781c2a3c60d834183f038558360f338340a15607b301a0515a1183645050340a076
  | 6, 5, 8 => 0xd8b41e0d0281d8008e078340e0e50d83e5619068158360f06b480f2560d83ca00503a118360a0c8340a0760d83c300d0281d81e0d1c81c2a8460d83c1a0503cc181e0d029a00e8460d83d9800038559401b079400a076472881e0d0601d8360f06814185860d93c1a0503a1196e1b078340ad36
  | 6, 5, 9 => 0xd8481a050383981e300281d08896002381e0d061ad5441b079880e1560d83c1a055a81d8360f068e40e2c60d83c1a2b0aa118360f0c8041a0c60006c140d0601d4360f988340a0760003c1a05060a54001b0783590075000001e0c038450001b078041a1550d83e1a0d0281d8361a0c8340e156
  | 6, 5, 10 => 0xd83c1a0503cc99221b079400e1564706c340d038558360f068300f1660006c1e0d028d54360f0280c788460003c1a3903a1141e0d628140e8465883d60190031d91c1b050340a0760d8340a070a8cd8360f068320c0764886c9e0d038558001b068800e0e50006c1a0503aed4360f0083548056
  | 6, 5, 11 => 0x5883d60000a8c583602078340a0764703c1aa40601d9221b078347207607c28320d02a118001b078581a0550d83e520d3a81d9620f580659205600028540503a1141e0d1c814568460d8681b06038558360f570340e0e60d83d980d028a58000f150300e845078180a0303a1196283580340e156
  | 6, 5, 12 => 0x78340a0403a11922d807834180760d83c0a071e2259220f028300e3c6079ec1a3903a118360f06bc00a036078641a0518a119141b078a80a0760d83c1a0c03cb981e0d0601c1c2c60006c1e39038f14360f06814b08b60d83d8a05038f19221b078a8180760d8a01a0503aa99441b078a80e156
  | 6, 5, 13 => 0xd1c9480e8459986c1e0d0281d96e0f068300e8460d83c0c050fa1181e190681530846078641a05423098363e068140e896
  | 7, 0, 0 => 0x5883d600d520160ceb10d2c01a05038cdc008e0d83c1a6803b2c41eb0000140f1675883d610d0681c2aeb107ac21a1906815d628c583301a0503b800360f660340a1f60d83d980d028300ee000d83c0a070a8f18001b078340a07163244360f068140e1575883d6019000140eeb107ac00b06038f1d620f580340a07703801621a5801c2a3c6
  | 7, 0, 1 => 0x5883d600d02c840ee000006c1a3f038554008e0d83c1a0535b2c434b0068143e157002c5600d0385466c000006c1e1906831400000d83c0a0708a800360f0c8340e15658c7c34b0068140eeb107ac00a074b8f1d1ca20d83c1a0503b800001b078340e0e500000360d0601c16a000006c1e0d3a81d400000d8741a0c03a801441b0783418076
  | 7, 0, 2 => 0x588696000068140ee004706c1e0d028ad96e1b078340a07423ac41eb00c8000a15700000360f0683056ab107ac01a0518c8dc000f0681406074232c4fc1a580340a0774706c1e0d520140ee0058869600d0287d9620f583301a1f0ab800360f06c180e1560006c1e0d520300ec000d83c540503a118008e0d83c1a070ab2c41eb0000340a1f7
  | 7, 0, 3 => 0x5883d601906c182ae00000340a3f03a114360f06a900a074bb800000f068300e8454506c1e0d0281c2ae000006c1e0d1901d400b10d2c1980d03b0001e19068140e8460006c1e060281d08c1b07b301a0503855c00b107ac0320002b2dc360f068140f2570d9f81e0d0281d08eb10d2c1980d03855c001b078340a1f42306c1e0d028300e847
  | 7, 0, 4 => 0x5883d600d0285462e000006c1a070a82d400000d8741a070aa800001b078300e3c500228360f068140ecb18a069600d03855c00910d8340a3f03b001221b07834180765883d600d038558ee005106c1e0d038558001b0d03c1a070ab0011c0f068140e8460006c140f068140ec00000281a0503a11400a20d83c320d02b244360f0c8340a077
  | 7, 0, 5 => 0x360f068ac2aa1b078340a0742225e22910d83c1a0503b800000f06814068450006c1e0d1c81d08cb10d2c01a0503855c001b079201a0503b288360f068140eac70006c1e0d5201c2ac000006c1e2a0287d4001b078a80a0c03b000360f068e40a076002c41eb08503530c000d83c320d52015800000d83c320d0aaa39221b078340a077
  | 7, 0, 6 => 0x280360f068140ec915106c1e0d0281dc001b078340a0718b000000d0281c16845000003a0d0281d08ab10d2c01a0503c49d620f580340a0791bac41eb00c8340ae070006c1f0a068140ec1b3f03c1a050601dc00a2078340a07423000360f06814181f60003c0c0d0281d08c1b078340a070aa11c00b10d2c01a0503b2dc360f0681418077
  | 7, 0, 7 => 0x2381e0d028300ec004d06c1e0d0281d8001b078340a0792b001441b07834ea0765883d610d0c8342ae004886c1e190681580000078340e15422ac41eb00c83548157000001e190681508a000d83c1a070a8b1800910d8340a0705b001221b0e8340a0765883d60190001c2ae000d83c1a054c01d800a20d83c0a071e32c41eb08301c2a3c7
  | 7, 0, 8 => 0x58c7c34b00681c2ae004886c1e0d028ad8360f660340a078b386c1eae0681418077000001e0d028ad08ab107ac1d00d0281dc001b07a900a071e3000360d02830400764886c1e0d520140eeb107ac01aa483055c001b07b301a0c03b2c434b00681c2a33700000360f0385478a000006c1e0d038b1400910d83c1a070ab0001e0d520140e846
  | 7, 0, 9 => 0xd83c1a050601c2aeb107ac01a050fc59d620f58330000503bac4fc1a580340e157002c434b00687c2acb70d83c1a0503855c00000d83c1a0514a86c1e0d0280c0e8475883d60000687c2ae0058a3d600d0281d9620f5803530070ab86c1e0d62814180775883d600d0385462e000d83c5405038559620f584281a070ab800001b07814563c5
  | 7, 0, 10 => 0x2c518b0068140ecb10d2c01a058301dc00b107ac032000ab288360f660340a0770d83c000d0281c2ae004886c1e05038f19620f582900e151e3800001b078340a3150d83e1419068140eeb10d2c0000d03855c0000078140e3c422801220f068140e846002881e0d028300ec1b3f03c1a0503855c001b078340a1f0ab2c434b00c8340a077
  | 7, 0, 11 => 0x6c1e0d0281d54c000006c340d0281d4001b07b301a070ab2c41eb00c8342ac774706c1e0d0281d08e000006c1e060281d4001b078001a0503b000360a068140e8460006c1a051f81d08c1b3f03c1a0503c49c001b078341807423000360f06a780a076002c434b0000340ec000d8681a0503855800bf0d83c1a0503b06c1e19068140e847
  | 7, 0, 12 => 0xd83c1a050601c1ceb107ac01aa402a61c001b078340a034232c41eb006a900a317588696019068142ae1b6c03c1a050601dc001b078340a6803b001620f580342a3160006c1eae068140ec000d83d980d028ad800910d83c1a052c3000360f068140e8b600228360f0681c2ac1b07b301aa40281dd348e0d83c1a0503b800360f008340a076
  | 7, 0, 13 => 0x6c1a050382d08cb107ac0320d02c8dc000a078340a07423000361d068140e8460006c1f0a0c8340ac0058869600d038558000f660340a07423288360f068140e8470d83c0c0d0281d08e000d83c1a0503a2580091078340a0c03b000001b078a81807550288360f068140ee0058869601906815800000d83c1a3903a800360f06b140a076
  | 7, 0, 14 => 0x238360f068143ec8e0d83c1a050601dd401b07835480503b800367e07834180760006c1a05060fc0ec000006c1e0d0607d4001b078340e154232fc360f0c8340a0770d83e140d520140ee000d83c320d02a118360f0c8340a0c03b8016e1b07834180760006c1e190681530c910d83d980d0281dd621a58035480503b800360f0c8340a316
  | 7, 0, 15 => 0x4706c1e0d0281d54f115b86c1e0d0281dc00004703c1a0c03a801221b079400a0765b86c1e0d028c80ee004886c9e0d0281d800a20d83cc40503b000360f068145684600000360f008340aab147ac01a0503a5dc001b078340a078932c518b0068140f1670003c1a390281d08cb107ac00a1f0a8f1d7e8e0d83c1a0503b86c1e0d520140e847
  | 7, 1, 0 => 0x5106c1e0d028300ee000d83c1a050181d940910d83c1a0503b800001b078a80e15558a3d600d520140ee000db601e0d0281d91c1b078340a6803b801621a580140e3c60006c1eae068300ecb107ac0320d4c055d620f580641a1518bc44367e078340a07700000360d060800ea005106c1e2a0281d9620f58428320d0abac434b00281c2a3c7
  | 7, 1, 1 => 0x6c1e190681418c1b078641a0503855c00b70d83c1a070ab269221b078340a0775883d610d068140ee000d83c1a05038399621a580641a070ab800360d028300e0b60006c1e0d029d40ec000d8741a050601d8001b078358a0c03b2fd441b078340a0770006c1e05038f108c000d83c54a40281d9620f5833000070aba44360f068140e847
  | 7, 1, 2 => 0x6c1e19008340ac000006c140d0281d4001b078001a070ab06c1e0d522780a0770d83c1a058301c2ae1b0783548050601dd1c1b078340a070ab80000a207834180750006cfc0f0681c2ac000d8340a3f03855800000d83c1a1f0aaac434b006c180e1570006c1e0d0601c2ac005f86c1e1906815800000d83c540515aac5600d0281c2a337
  | 7, 1, 3 => 0x5ba44360f068140ee1b07c29980d0281dc0000078340a1f4228001e0d028300e84600444360f068140ec000d83c1a051901d9621a583301a0503b8016e0f068140e84600244360f150140ec1b07b30900d0281dc0000078a80a07422800360f068140f1660006c1e0d02c180ec000006c340d038554001b078340a0c15b06cfce2078340a077
  | 7, 1, 4 => 0x2c434b00c8342ac000db601e0d0601d8001b068140e1505b06c1ecc068140e84700000360f0287c78a000d8741a05038558001b0781418071e3000001b07834d00754886cfc0f068140ee004886c1e0d0287d8001b078340a074bb244360f06814180775106c1e0d0281c2ae1b0d03c1a0503855c00000d83c1a0501a800fc0f068140e846
  | 7, 1, 5 => 0xd83c1aa40281c2aeb107ac2140d02a61c00004883c1a0c03a800001b068140e1055883d610a0681462eb10d2c01aa403855d63140d2c01a0503b800360f068300e0e60006c340f068140ec9a0d83d980d0281dc001b078641a050ab000360f030340a076002c41eb006a9130cb107ac0320d02c19c360a078340a07423800000f030140e845
  | 7, 1, 6 => 0x360d0281c66a1b078340a070a8b1c001b078340a075632c41eb0068160c9770003c1a0503a1112c000003c1a3903a11400b107ac03e151e300036e2078340a07600238360f068300ec000006c1a0c1f81d400000d83cce0d02aac41eb00c8340a9770006c1e0d028ac2ac000d83c320d0601d8360f068e40a07423a44360f068140e8b7
  | 7, 1, 7 => 0xa20d83c1a053a81dc000f068140e154230016e1b0783464076
  | 8, 0, 0 => 0x5883d610a0c8340a078589f81eb0068140e158002c41eb0068143e15700000360f660340a0765883d60cc068140f168002c41eb0520140e3c700001620f5801c2a3c6002c41eb00681530077002c41eb0068140e317002c41eb0850340a07700000001b078140e3c500001221b078340a076002c41eb006a900e15700000000f068140e845002c41eb00c8354805700001620f580641a156
  | 8, 0, 1 => 0x16e1b078340a076002c41eb0068140f12700000001b078a80a0755883d610a06a900a078002c41eb00c8340a987002c41eb00c8340a317002c41eb0850641a05700000360f068140e8465883d60cc06a900a07800001621a580340a076002c41eb0660340e157002c41eb0000340a077589f81eb0068140f128002c434b0068140e1575883d6000068140e15800001620f580340a316
  | 8, 0, 2 => 0x2c41eb0068140e977588681eb0068140e1585883d610a660340a07800000360f068140e156002c41eb0068140f167002c41eb0068160c07700001621a580340e156002c41eb0000340e1575883d600d02c180e158002c4fc0f580340e157002c5600d028fc0e15700001620f580343e1565883d6019068140e15800000367e078340a07600000001b078340a1f500000360f0681418076
  | 8, 0, 3 => 0x1441b078340a076002c41eb006c180e1570000162b0068fc0e156002c41eb00c8340e157002c41eb0660340a1f7002c41eb00281c2a3c7000011c1b078340a07600000001b068147e07500000001b07834180750000162b0068140e33600000360f0c8340a0765883d600d520140e158002c4340f580340a077002c41eb00c8340a157002c5600d0281c2a0b700001620f580143e3c6
  | 8, 0, 4 => 0x162b00681c2a0b6002c4340f580340e1575883d600d520140e97800000001b078340a2b55883d60cc068140e15800000360f06a900a07600000001b078340e15500000001b078641a05500000001b068140e0b500000001b0e8340a075
  | 9, 0, 0 => 0x5883d60cc068140ee005883d6005038f19620f58035480503b801620f580340e156002c41eb00c8340ac0058ac01a050382d800000d83c1a0503a80162b0068147e0765883d6019068140eeb107ac01a0503855d627e07ac01a0503b801620f580340a1f6
  | 10, 0, 0 => 0x1620f580340a076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa528c518a614633000f41e80007a0f0e73fc7f8e79fe3f39c0801039e04000a528c518a6146333ff08e11fff84703a53dc7b8a61ee3f063f4fe9c61fa7f3
  | 0, 1 => 0xffc20040ffe100006300e01c6180703003d07a0001e83c39cff1fe39e7f8fc003dffbf001effffff080103ff84000a528c518a6146333ff080103ff84000
  | 0, 2 => 0xe7020040e781000294f71ee2987b8fc18c0380718601c0fff080103ff84000003d07a0001e83c3ff08e11fff84703ffc2f85fffe17c3c00f7fefc007bfff
  | 0, 3 => 0x5ad73ae759eb9ccc6300e01c6180703ffc20040ffe1000294a3146298518ccffffffffffffffffff08e11fff84703a53dc7b8a61ee3f063f4fe9c61fa7f3
  | 0, 4 => 0xa528c518a61463339cff1fe39e7f8fc5ac2384759e11c0c63f4fe9c61fa7f3ffc23847ffe11c0f9cff1fe39e7f8fce73fc7f8e79fe3f39c0801039e04000
  | 0, 5 => 0xe7020040e781000294030062980180cffc23847ffe11c0c6300e01c6180703a528c518a614633000f41e80007a0f05ad73ae759eb9ccfff080103ff84000
  | 0, 6 => 0xffc2f85fffe17c3c63f7fefc61fbfff5ad73ae759eb9cce94a3146298518cc003dc7b8001ee3f39cff1fe39e7f8fc5ac2384759e11c0c00f41e80007a0f0
  | 0, 7 => 0xe7020040e7810003ff080103ff84000ffc23847ffe11c0fff0be17fff85f0fa500c018a600603000f71ee0007b8fce73fc7f8e79fe3f294a3146298518cc
  | 0, 8 => 0xa53dc7b8a61ee3f39cab15639e558ccffffc7f8ffffe3f000f71ee0007b8fc18c0380718601c0fff08e11fff84703003d07a0001e83c3ff080103ff84000
  | 0, 9 => 0xffc20040ffe1000000f41e80007a0f0e73fc7f8e79fe3f000f41e80007a0f00000000000000003ff08e11fff84703ffc20040ffe100039cff1fe39e7f8fc
  | 0, 10 => 0xa53dc7b8a61ee3f39cab15639e558ccffc2f85fffe17c3d6bfcff9d67fe7f3ffc20040ffe100039c0801039e04000003d07a0001e83c000f41e80007a0f0
  | 0, 11 => 0xffc20040ffe1000294f71ee2987b8fcffc23847ffe11c0e94f71ee2987b8fce7020040e7810003ff08e11fff847035ad73ae759eb9cce94a3146298518cc
  | 0, 12 => 0xa53dc7b8a61ee3f294a3146298518cc003dffbf001effff9c0801039e04000a528c518a614633000f41e80007a0f0003d07a0001e83c06300e01c6180703
  | 0, 13 => 0x18c0380718601c0d6b08e11d6784703ffc23847ffe11c0d6bfcff9d67fe7f3a528c518a614633294030062980180cffc2f85fffe17c3f9cff1fe39e7f8fc
  | 0, 14 => 0x18fd3fa7187e9fcf9c0801039e04000e73fc7f8e79fe3f2f7f7fefef9fbfffe7020040e78100039c0801039e04000a53dc7b8a61ee3f39cff1fe39e7f8fc
  | 0, 15 => 0xe73fc7f8e79fe3f3ffff1fe3ffff8fca500c018a600603000f41e80007a0f0e73fc7f8e79fe3f3ff08e11fff84703003d07a0001e83c294a3146298518cc
  | 1, 0 => 0xe73fc7f8e79fe3f39c0801039e04000ffc23847ffe11c0c000000000000000ffc20040ffe100016b08e11d6784703003d07a0001e83c16b5ceb9d67ae733
  | 1, 1 => 0xffc23847ffe11c0ffffffffffffffffffeac558fff56333ff08e11fff847030000000000000003fffffffffffffff00000000000000039c0801039e04000
  | 1, 2 => 0x18c0380718601c0c00f41e80007a0f0a528c518a61463306300e01c6180703ffc23847ffe11c0f9c0801039e04000fffffffffffffffe94a3146298518cc
  | 1, 3 => 0x3d07a0001e83c39cff1fe39e7f8fca528c518a614633000f41e80007a0f0a528c518a6146333fffffffffffffffa528c518a614633294f71ee2987b8fc
  | 1, 4 => 0x3d07a0001e83c3ff08e11fff84703003d07a0001e83c39cff1fe39e7f8fce73fc7f8e79fe3f3fffffffffffffff18c0380718601c0ffffffffffffffff
  | 1, 5 => 0xa53dc7b8a61ee3f39cff1fe39e7f8fc18c0380718601c0c000000000000000a528c518a6146330000000000000000003d07a0001e83c3ff08e11fff84703
  | 1, 6 => 0xffffffffffffffffff08e11fff84703e73fc7f8e79fe3f000f41e80007a0f0a53dc7b8a61ee3f3ff08e11fff84703ffffffff054002abe0ffe003eafff55
  | 1, 7 => 0xfffffffffffffffc00000000000000018c0380718601c0f9cff1fe39e7f8fc003dffbf001efffffffffffffffffffa528c518a61463306300e01c6180703
  | 1, 8 => 0x39cff1fe39e7f8fce73fc7f8e79fe3f294f71ee2987b8fc0000000000000000000000000000000ffc23847ffe11c0f9cff1fe39e7f8fc
  | 1, 9 => 0x3ff08e11fff84703ffc20040ffe100039cff1fe39e7f8fcffc20040ffe10000000000000000000423f07e0419f83c39cff1fe39e7f8fc
  | 1, 10 => 0x5ac2384759e11c0f9cff1fe39e7f8fc0000000000000003fffffffffffffffa528c518a61463339cff1fe39e7f8fc003dc7b8001ee3f294a3146298518cc
  | 1, 11 => 0xe73fc7f8e79fe3f3ff080103ff84000ffc23847ffe11c0ffffffffffffffffe702c058e7816033ff0be17fff85f0fe73fc7f8e79fe3f3ffff1fe3ffff8fc
  | 1, 12 => 0xfffffffffffffffc6300e01c618070318c0380718601c0c6300e01c6180703003d07a0001e83c3ffff1fe3ffff8fca528c518a61463306300e01c6180703
  | 1, 13 => 0xa53dc7b8a61ee3f3ff080103ff84000bde8fd1fbe747f3e94f71ee2987b8fc18c0380718601c0c000000000000000e73fffffe79ffffc63f4fe9c61fa7f3
  | 1, 14 => 0xa528c518a6146333fffffffffffffff421702e0418b80c294a3146298518cc003d07a0001e83c39cff1fe39e7f8fc5ad73ae759eb9ccf9cff1fe39e7f8fc
  | 1, 15 => 0xfffffffffffffffc6300e01c6180703a528c518a61463339c0801039e04000a53dc7b8a61ee3f3ff08e11fff84703ffc20040ffe10003fffc1f83fffe0f0
  | 2, 0 => 0xffc23847ffe11c0ef7a3f47ef9d1fcf003d07a0001e83c3ff08e11fff8470318c0380718601c0ef7a3f47ef9d1fcfffc20040ffe10003fffffffffffffff
  | 2, 1 => 0x3d07a0001e83c3ffabf57fffd5fcfbdfdffbfbe7efffc00f41e80007a0f0ffc23847ffe11c0f9cff1fe39e7f8fcffc20040ffe1000294f71ee2987b8fc
  | 2, 2 => 0xfffffffffffffffc6300e01c61807030000380700001c0fffabf57fffd5fcfffffffff054002a80000e01c0000703fffffffffffffffc6300e01c6180703
  | 2, 3 => 0xffff3fe7ffff9fcc000000000000000bde8fd1fbe747f3c6300e01c61807030000380700001c0f9cff1fe39e7f8fc18c0380718601c0f9cff1fe39e7f8fc
  | 2, 4 => 0xe73fc7f8e79fe3f3fffffffffffffff00000000000000039cff1fe39e7f8fc4202004041810003fffffffffffffffbde8fd1fbe747f3fe0ffe003eafff55
  | 2, 5 => 0x6300e01c6180703e73fc7f8e79fe3f3fffffffffffffffe73fc7f8e79fe3f00000e01c0000703e73fc7f8e79fe3f06300e01c6180703
  | 2, 6 => 0xfffffffffffffffc000000000000000e73fc7f8e79fe3f0000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad684d09ae1427335af09e135ff84ffc6339672c799cbf318c018031e600fcad684d09aff427fffff1be37e078d00fffc6f8df81e3403fff1be37e1f8df3
  | 0, 1 => 0xfff00600fff80000e731a634ff98dffd6bc2784d01e13c318ce59cb0067200000ff9ff0007ffffffc01803ffe00fffff84f09fffc27ffffc01803ffe00fc
  | 0, 2 => 0xd6b00600d7f80003fff1be37fff8dff39cc698d3866340fffc01803ffe0003d6bc2784d07e13cffff1be37fff8dff2943d87b2801ec00003fe7fc001ff00
  | 0, 3 => 0x5297b2f651ebd8cce731a634fe18dfcfff00600f8180002b5a13426b9d09cffffffffff81ffc03fff1be37fff8d03fffc6f8dfe1e37f3fff1be37e078df0
  | 0, 4 => 0xad684d09aff4273f18ce59cb1fe720f000390720001c803fff1be37e078d00fffc6f8dfffe37f318ce59cb1fe7200c6339672c079c80f18c018030060000
  | 0, 5 => 0xc6300600c7f803fca5012024a000900fffc6f8dfffe3400e731a634e018d00ad684d09a81424035af09e1340784005297b2f6500bd803ffc01803ffe000f
  | 0, 6 => 0x2943d87b2f81ec30e73fe7fce19ff035297b2f6518bd8c2b5a13426b9d09cf000390720001cbf318ce59cb1e672000003907201e1c80f5af09e135e784fc
  | 0, 7 => 0xc6300600c7980003ffc01803ffe00fcfffc6f8dff9e3400a50f61ecbf87b0f294048092fe027fc000e41c80007200c6339672c7f9cbfeb5813026b8409cc
  | 0, 8 => 0xef784f09e81c2403bde13c27be709fcfff39672fff9cbfc000e41c81f872ff39cc698d3f8637f3fff1be37fe78dfcd6bc2784d1fe13cfffc01803ffe00fc
  | 0, 9 => 0xfff00600ff9800035af09e1341f84f3d6b39672d7f9cbfffff1be37e078df0d6b00600d7f803fffff1be37f878dccfff00600fff803f35afedfdb407f600
  | 0, 10 => 0xef784f09ef9c27f3bde13c27bff09ff2943d87b2e01ec335afedfdb407f6f0fff00600fff800cf18c018031fe0000d6b42684d01a13c35af09e1340784f0
  | 0, 11 => 0xfff00600ff9803f3fff1be37e7f8d03fff42684f81a1003fff1be37f9f8dffc6300600c0780003fff1be37f878d005297b2f6500bd8c2b5a13426b8509cc
  | 0, 12 => 0xfffc6f8df81e37c2b5a13426be509fc000ff9ff0007fc0f18c018031fe0003ad684d09a874240f5af09e1340784c0d6bc2784d7fe13f0e731a634e198dff
  | 0, 13 => 0x39cc698d3f8637f0000e41c81f872fffffc6f8df81e37c35afedfdb467f6f0ad684d09a8142700a5012024b80090c2943d87b2f81ec3318ce59cb00672f0
  | 0, 14 => 0xfffc6f8dfffe37ffbdc01803bfe0000c6339672c619cb3318c0180319e00ffd6b00600d7f803ff18c0180301e0003fffc6f8dfffe340318ce59cb07e7233
  | 0, 15 => 0xc6339672c079c80fffce59cbffe72fc294048092fe0243f5af09e1341f8403d6bfb7f6d7ffdbffffc13827e060900c6300600c79803f2b5a13426bfd090f
  | 1, 0 => 0xc6339672c079c80fbdc01803be600fcfffc6f8df81e3400000000001f800fffffc6f8dfffe3400000e41c80607200d6bc2784d1fe10cd4a5ecbd9462f630
  | 1, 1 => 0xfff42684fffa100fffffffffe07fff0fff84f09fffc27ffffc13827ffe0903000000000060000fffffffffe1fff0300000000078003f35ac018035e600fc
  | 1, 2 => 0x108420841062100f5af09e135e784fcad684d09ae142400e731a634e018d00fff42684fffa10cf18c018031e6000cffffffffff9ffff2b5a13426be509fc
  | 1, 3 => 0xd6bc2784d01e13c3bdef7defa077b0084200400879003f35af09e134078400ad684d09a8142403fffffffffe7fffcad684d09ae14273318c0180318600fc
  | 1, 4 => 0xd6bc2784d19e13c3fff1be37fff8d33d6bc2784d01e13ffbdef7defbe77bfcc6339672c019cbc3fffffffff87ffcc39cc698d39e634cffffffffffe7fffc
  | 1, 5 => 0xfffc6f8dff9e37f35afedfdb407f6f039cc698d38063400000000000780033ad684d09af942730000000001f8000fd6bc2784d01e1003ffc13827ffe0900
  | 1, 6 => 0xfffffffffffffc03fff1be37e1f8d03c6339672c619cbf35af09e135e784fcfffc6f8dfe1e37f3ffc13827ffe090fffffffff00000003e0ffe003e07ff00
  | 1, 7 => 0xfffffffffe1ffff000000000018000339cc698d3e06373318ce59cb1e672fc000ff9ff0007fff3ffffffffe07ff00ad684d09a81427c0e731a634e798d03
  | 1, 8 => 0x39cc698d3806340318ce59cb1fe72ffef7bdf7bee1def3318c0180300600000000000007e003f00000000018000fcfffc6f8dfffe340318ce59cb1fe72ff
  | 1, 9 => 0x78003f3fff1be37fff8d00fff00600f87800035afedfdb5e7f6fcfff00600fff80030000000001e000fcd6bfb7f6d19fdbc318ce59cb1fe72ff
  | 1, 10 => 0x3907207e1c83f18ce59cb18672cc0000000001e0000ffffffffff87fffcad684d09ae1427ff18ce59cb1e672ff000390720001cbfeb5a13426b8509cf
  | 1, 11 => 0xfffffffffe1ffff3ffc01803ffe0003fff42684fffa1003bdcf79efbe67bfc000390720001c800a50f61eca187b03fffffffff81ffc03ffce59cbffe7200
  | 1, 12 => 0xfffffffff81ffff0e731a634e018d0039cc698d38663400e731a634ff98d0fd6bc2784d01e1303ffce59cbe067200ad684d09af9427f0000000000180003
  | 1, 13 => 0xfffc6f8dfe1e37f3ffc01803ffe0003bdec6d8dbe163733fff1be37e078d0039cc698d380637c0000000000180003c63fffffc79ffff35af09e1341f84f3
  | 1, 14 => 0xad684d09ae1427f35adedbdb5e6f6fc421392724009c802b5a13426bfd09fcd6bc2784d01e13cf18ce59cb00672ff5297b2f6506bd80fbdef7defbff7bff
  | 1, 15 => 0xffffffffff9ffff0e731a634ff98d00ad684d09a814270318c018031e60030fffc6f8df81e37c3ffc01803ffe0003fff00600f878000ffff09e13fff84ff
  | 2, 0 => 0xfff42684fffa13fef7b1b636f9d8dcfd6bc2784d01e13f3fff1be37fff8d0f2940480928002402f7b1b636e058d00fff00600fff8000ffffffffffffff03
  | 2, 1 => 0xd6bc2784d61e13f2b5af75eeb857bccfffc6f8dfe7e37ff5af09e1358784ccfff04e09fff827fffffffffffe7fffcfff00600fff800c3fff1be37f878dff
  | 2, 2 => 0xfffffffffe7fff3ca5012024a180903000c698d07e637fffff1be37fff8dcfffffffff380634000031a6340018d03fffffffffffffff0421082104008400
  | 2, 3 => 0xfffc6f8dfffe37cc0000000000000fcbdec6d8dbff637fca5012024bf809ff000c698d000637ffbdef7defa077bf0294048092fe0243fbdef7defb877bfc
  | 2, 4 => 0xfffffffffe1fff33ffffffffe1ffff300000000000003fffffffffffe7fffc000390720181c803ffffffffe1fff03ad684d09ae74273fe7ffe637e07ff00
  | 2, 5 => 0x18000c0421082104788433fffffffff81fffc3ffffffffe07ff03ffffffffff9ffff00031a6340018d00d6bfb7f6d61fdbf0421082105f884ff
  | 2, 6 => 0xfffffffff87ffc0c000000000000003d6bfb7f6d61fdb30000000001e0000c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 308 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 308 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 308 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 308 then wireAt i else 0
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
  | 3 => 1
  | 4 => 276
  | 5 => 2654
  | 6 => 3300
  | 7 => 1338
  | 8 => 395
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8f9c8cc6
  | 4, 0 => 0x42be6b8b40c062773fd2fcd43f6ae0be3f671a173ed5fdc43e5a10763d807c0b3afaee1339475b4038e3775638b163ba36ab443c36439c223526906a347a2c9233757d703303d691307e4c452fed18db2eb120a52d7b025e2caba2b92ae73189274f834526d9b276262164d125bf5eea23679dc622c42d7e22b064e621e259d22125bcdf208cd8191fe0e0bb1f7cfcd11f2ec4f91d76ceb91ce498531c80b4691c1de6941806ea071428c98913d34db213ba8138133758241114ff9e0f72aad50ecec1110e090ab20da526c80d8730b10cf162240bd8afb20bcef995085df9aa05a37a7c0401dd9f03fe509703a740d6039a6cad02b76c0f01c7ccc4004b6f83
  | 4, 1 => 0x7831f74777f94093776c7b0e7535182b7526025b74c21e71745fa4e97452106b73fad6b3736b1d5672f8747172d53d6b7284e4cb72346354714ec6846f3a9f236dbc8b8b6d324baf6cd5e8846ccc32676c72049a6c684e7d6bdcc9f66ada9f6b695b327c68f74e9265c93b646561ca726302891f61f051f661d8e144617f059d61519afc5f02ffe55cee48ae5c5e75385bab84c85a619a4259b3dfac59347c1b582462bf57fc8daf57c07ed557a8e092578637e45730679356368b5854b4430d536d10ce53092ce44fac73d84fa2bdbb4d6811414cf3a6b94c31bdd04bc7ad0a4b76a86447cd6d9a47a31e824780a7ff474b3aba45f5b9014554156b43e04afb
  | 4, 2 => 0xaf2f6f06aeae6391adef726bad96c118ad724761ad0bd1e0aca55415ac824f08ac63e5acabbfd2eca92915dca764adafa6586939a2e23ab4a2578b5aa12e77dca0006eff9f7cc5ad9e5abd389b0f13b09b02f8c399ac38cc98253a3497a87d0e9744992496d1690a967cac1095ce184e94ddcb0f94d125b29341bba192c42de8922fe3cc9224848b921532739197db18917b8517912b70c79117a12d90cf8a3e90cb9ca78fd5ef0e8fae59778fa9880b8f4a758d8ed6aaa08e783b308e2928f68e1457468df2b2848a4b087887cb6b548586a151832246e581687d9680d8162f802bfdcb7fc819e17f53dd1d7b6d7a167a7f08627917631d78eb781e785fe26d
  | 4, 3 => 0xf2c938b4f29c8daaf26fd7fcf0df9606efd3e372efcd8c60ef6fff88eee862fdee0aa9d9ec70550deb48414aeae45d60e9cc04efe7ae4c31e6d4dbebe6c8bb08e64b1998e3f56b14e3e6aa51e32fdb5bded8c158dbf8fe5ad9a30a93d9a1dc74d95d1b3fd8f93755d84a226ed66e6ac7d603a7f2d55cddbbd5327b1bd4f8f9d1d2ffdba3d2aa6ec6d157d74dd13c78cccf76c7a4ce9b43c3ce98f57ece1ecc9ece0998c1cc5cbe33cbff641fcbd7d83dcb73f453ca5d991dca4b5aa6c9d1599fc8f5d8edc53c41bcc3b7afbbc315e5a8c0ca5daabfbd5f47bf5e5f1abee3a7e9bd538301bc33a693bbe75f81b833690fb589e298b5280f2fb43460dfb0dfa8c9
  | 4, 4 => 0xffbb23a7fd5c857ffad35a4df93a16cff9227306f8be8f1cf7ec81e7f79cdf0bf7721458f72729edf6df832ff6cb5120f6c67fb4f6676d36f5d15105f51e4a2af48b8badf459cfa8f3f20f63f32d1c9e
  | 5, 0 => 0x6440ebd063d8ab506221694062146e30618f31605d8ebce05c6811905a32d63058daa3e056044800540e1da053b84ed0529c65404f87f2904d7a10304ab53cd04a9fb8a0494267a046ed02d040aec4303eaf88503d28b9b03c560370398baf7035f2b5b0351d25f034454c2032b1a37031fb1850305ae6102fb477102a1ec73029f0664026e6692025c60d40247efcd02269886021aace7020ea99501f4c90901dde8df01ce17e601c5904c01a44656019398da019235820169b4d40169b31e0161ac62015d16b3015cf22e0155268001401bd501274a6a011853ab0113cfc900efff6500ec52d300e652d700a41d32003e7813001bdd5b000ad71700042155
  | 5, 1 => 0xca3855b0c8b5d4d0c36952b0c2779630c1be2860bcce5390ba5b29f0b8c7aec0b4398240b3392480b158f2e0b0f20f20af0a97f0ae7df020adf6f320aa9bf120a75f9470a69f7aa0a6373730a25d9650a12155d0a09e5220a012db909e1519d09dfeb2409de108f09a6a31609925d4909639a9c09519d2c094a6209094a1b730938e1520932193109309a3809106e3508f7ce3208f1683408ce354708c0c3dd08a7f0f8086a6490080bd70b080680a607fd746007dd77bf07cbed0107c4ac0d07be719407aea324079fc3bc07999076078e359b0772179a076c91d40708adea0705475f06dce16206a8547306a7f2a7064f5d0b06477f240645580506447089
  | 5, 2 => 0x1247d311123211311222b209121e35cd1219062d12021b05119c02ec1186330c1184b1f21174073d1151a676114990ef113f4e0a1136cec61131c4181124ee171121f26f1116ff751110a86310eba92f10c734b210b31b8b108f530710817d7210719a9610652e190fdcff540fd82de80fa1a6960f92283c0f7c053c0f791b6a0f3aa7360f05c9c40ef8a2ec0eea1dc40ec0bbb50eaad4160e997f460e59dca50e29c4b70e27ab4d0e170d7d0e16384d0e1207a80e0978a30dfca29e0dd369a30dc5e0cd0db371100dad068f0d7df4290d6b39fc0d1c48230d1a086d0d1618d60cf92e530ce902160cd836560ccd9e810cb8d63c0cb864390cb0c4ed0ca7998a
  | 5, 3 => 0x16484ca0162c54b41626cf9f15cadf5715cac57f15c2ebb515b739a515a92d23159cebab1596334c1578ea96156ba1d81565a4d315604edb155355bb1549dadf1546e4cd15248995151d48171516a5c3151188be1504758e14f7b58e14efe48414e3217814ce35dd14b9642d148ae76a14847088147de88d147038a114639ae71453ab6a1441b7661438b2de142c4ed71420176c141a04a31416201f140c54b71409d40e13dfa9ad13da951813b57a2513ac1931138dbc9f138b89ab138aebb61388579d133573f61330d505131d087d130e4fa212c6b06e12b9fd3812ab2a1c12a2c373128219b7127e1e6d126e386f126a43231262e582124e8e4a124ad582
  | 5, 4 => 0x1c7b89ff1c4cecc21c404ae31c3b78751c1de6941c1676501bda1c001bc974b31baf81ef1b456bb81b387f571afb6cbe1aef9f0c1ae550151ac81c281a97eada1a6d43401a658f091a5ff06a1a5073b01a01ab1f19fff8fc19ff1e6c19f05a7019e6c88819e542f619bba83a19ba8faf199fc0a2198653821971c57919575a90194d956318d9fbeb18ce428c18b5305b18a1ae1f1896188f188e1dd51884317818654f6f1862e7231857722e184da0ec183dca35182a39eb180e6d2317f2a30717b9a50117aa8939178147151775546e173932c7171ec94216f3ffdd16bc4daf16b8bc2516b14cd516a331da16a0f613167f0e2f167afbf51657e146164dda20
  | 5, 5 => 0x21e46b9e21e3463e21ce440821c1a31b21b420972189bc40216ef5502158053f211b6ff520fe3faa20fd56e820eeb1ae20baf46220ae5e49206dc96e2068dd9e20548ee320538e38205145b3203909cd202f230d2009e5841ff0aaf91fe6aabd1fe44c751fcb3f231f99f86b1f992ff51f3370f91f10bbcd1ee712101ee5fa341ecc25431ebc65171eb142a21eadb2021e9fa1821e9f0c931e9327ca1e8174cb1e7a94fd1e7407221e50bf161e509aeb1e495d021e48b59f1e2f43e01e24f9961e0f180e1decdb2c1de5f5581dc2a0c81d93a6501d7675f11d68e5f71d2fe8011cf1deb81ceda23f1cdaceea1cd3c3351cc5f2501cad91711ca2447c1c7dbbd1
  | 5, 6 => 0x281e6316280d36f72807112327e7f22e27d4c37427d384c327cf3bca27b84ac7278af5822756ef082745aaad27095fd026fc392626c2827226a57be626a0550626763766262948cc2621d2942621494925e3004025df3c8b25abe20a258cca8e25736a46253d7ff52520649b2518dfa324e7e64024c611ff24a6ea392491f0b824840256246843d82444cd8c242edd67241ab4652419bf612407414e23fa881223f5f8f423f3956f23f1dcfc23d44398239366952374312f236eccb1235b4184234305c8234267c2232ccdc7230ae8c7230ade2a22e4961e22de83d822c11c932292baec225ecc1e224d38982242ae90223f5d85223a18ec2230939c220c1fac
  | 5, 7 => 0x2ee19d6a2eca4cb42ec577982e9422a22e87052a2e7563872e6193ae2e3997ff2e347e272de4cf122ddd56f22d7d76512d7b025e2d779df72d5db1342d32066a2d3183712d0c68742cd72afe2ccc2f6c2cbac4ac2cb898f82c9b42bc2c85b0812c53f6202c4a542c2c312e572c2cdb2b2c26276d2c09b87f2b8f191b2b8962c92b8351512b5a76a82b42809b2b1f6d672b138e6c2b0eda982aa7beb32aa768d52a67abc12a4384eb2a119aed29f03db429ec410c29cc6cd829c86c4c2996fcae2989c5eb2987479b2957c28329508f8d2945b09e2931e696292eb8592921070b2918237e28fa111928d7f8e328bc193428b6a26a289b6516285ddec02853251c
  | 5, 8 => 0x354335173531eb4d3518e580351669b534b48ecc34947f5234772e903462b33d3462a773345762e73429e45c34020bb333fec38933e39a9e33dd9d3433dc699433ccd89a33bc528e33acff4433991a91339450e33384b4a6338286a3334c19ad334298043320adc8328f20c2328e9213328a91b2327951b23270d3a232661f8a3264dfd33263d96d323906f1321f71f031d9a6bb31c8e5fd318dad993185700b31482b45312c5b9b31292ba93121300b311155e130f245ba30dec1093049077f3042585330412bcf3010bf842ff0251a2feb53ae2fe9a45b2f93b7cf2f8c41302f8a0f582f700b6f2f6ffa682f5c0ebb2f5986962f4c26b52f2fd3e52ee842cb
  | 5, 9 => 0x3c47e58c3c443d623c2ddfe73c1336373c0597013ba409a93b9461533b7cae3b3b51118e3b4ce2f03b497e7a3b4025bf3b14b2e83aba55ca3a9736883a82e2003a5f167d3a1bdeaa3a06c6a039f8fbec39d7061d39c4071139b92455399c4de2397322333964ed21394ac7f8394a060a39475b40390390ac3901093738e3775638c75f8538b6bbb9389facc2389bc83e387d52cd386e8558384a7aed3846f233380ec4c137d704e037c1447a37aae0d737986667377aef96374c588d3746b63a3742630e372143c9371366e837112cef36caef4536829724366e6739362aee4736142395360ec034360a108536048b1235f1c7a535d47bed356f1e1135537078
  | 5, 10 => 0x414648ee413064c44123fcbe40d294e140c8a2a240c018d440b7674540b5253740a8576e4064b4dc40643a9c4044203a40352a0e402381c03ffffa303fef42c23fc6cdb93fbe27763fae324a3fa71e9e3f87199f3f77036c3f4fe8703f0e692e3f0baafe3ef9a10a3eeb17c73ec354473eb9eabc3e8dc22c3e8ae81b3e8733dd3e6c2a9d3e6aed153e59ac8a3e48bfa93e2ff4e43e27b4563e227ad03e11a1e93e0fa6773dea40493dc3d06c3dbde04a3daf5c9e3d88ea3d3d853f303d79dc7b3d7961503d6102973d2d721b3d22d3683d101f693cf2d91a3cef92b33cef2e9e3cc2f3e83cbc30283cacf63c3cac3b7f3ca693473c94699a3c8d8add3c8d8815
  | 5, 11 => 0x47f2632b47d91f2e47cb009c47ca9b014791206d478c4f01476f6a914741d202473bf6cc472d3c8347027aed46fbb2f946c856af46bf6b7f46bd1e6d46b6e134467ddcc946474b3a46385a7546333e0446239d664605c85646036c0145d5797a45698bdb453abc134530dad94525e0f444e3391544b048564479ba4b4474ea24446a10be442e06a1441ed8144407498143f2becf43e95f6343ddaab543ce9210439f098e439a8a43437a02e34378ef1d436addef43420d3643339f504324389243220b204321e60a4308b13742f1226d42ecd56942b7453b42a4cd4d4268d8e242502956423407144225f72c4225efff4220bdaa420ce8fe41cff41c4174d77b
  | 5, 12 => 0x4e4473744e2c09464dd6f0c24d97881a4d6c28a24d5588884d4d9d834d47ff464d0c94964d0ab6ad4cf669c14cf42def4cd245cb4c7623e34c6d9a4d4c2b67444c2a4d8c4c109da14c0b12164c04dcb14be74a724bce41474bc6990e4ba72e2c4b9ab96f4b54cf194b49a3a64b462d164b45dbc04b113a944aff77e94af79e0d4ae5a8b04ae4e4984adc89494ad848f94ac3eb124aa2d3724a9cfb1d4a7887b84a5cbca24a42df9d4a378b654a009faa49fbce3e49be32f7499cbbc0497aa20e4955851e492dfb7f49217cde49211dc2491bea484916d9024909824548ff6f4548ed2ba148e7508048b25134484c5ed04845baa5483d03184802b11948000365
  | 5, 13 => 0x5558678055436339551b124354d54d3c54c3d98554c1db1354b8997354b4ed3754a10dc1549667a35475cd395467600a545df729545aff3754296f175411e94f53eca3af53dafb825393220f5385c0ef5319cac1530360375301cb1a52e0887f52afa78f52929185527f2ed5527ce5245254db885219013a51e3595351d1ca65515cd31d51513b245144b88551170f96510b58a05108c38150ef751e50c28f3d50abfb4f509d160b509a2350505eab5350481765504432e1502731255017b6334fe01ec74fc59ca44faa15884f9ae5d44f48e69c4f4415304f41926c4f2934114f28fbb44f20b6144ef4c3304ee502b24ed153b54ebe1e614ea67dcb4e9863f7
  | 5, 14 => 0x5bd255ad5bd13bc05bce30535bc742b75bc270355bafab335bae21875b990f075b6a53f25b5adc255b5097645b3434855b132c655aea77d95ac18bbb5abc1c495a9ff2b65a8a77435a631c075a56e6c75a52155b5a35af215a2693595a1610245a13812f59f47fbd59f302dd59e6db9859c3b13d5998ad51594edd395927311a591334a358a3d88a587aff8458634553586211b358237deb581c106f57fce43457f933b957f1956057dd94b15786b8255766921957621942575eafdc572f01ed57155f2456ba7a6156a51a0f568dc15e5668797f565f991f565f4eda56431ae5561e7c2555eea2ce55cf20de55cbd60a55cae57355bd489555b8111a558ee5ca
  | 5, 15 => 0x60aa361a60a3778f6098de56607ebfde606ea0e36046e95b603f93a5602a84116027beb060164a15601293d1600ea73d5ffa94245fd6b9ad5fb2662b5fa373e95f94a36a5f914c585f75a1cc5f5b1c965f4c2bc75f25a5c75f0cc6d05ef076fb5eeeb41d5edaffe25ec3980e5ec319bd5e9029a35e63dee95e617a285e3bca9f5e1ba8c15e18bde45ddd70755dd070175dd048ff5d97aef15d73dbe25d620cce5d5491825d5263ac5d50df495d4229a35d30521b5d0d1ce25d0c19df5d02faec5cf42d775cc26fde5cbfd5ab5cba76765ca206b25c76b1175c5ed9b65c57f59e5c43e85d5c3e0a165c3b80185c351faa5c170d745c0e2f015bda47df5bd78802
  | 5, 16 => 0x66efcfc266d9080866bdef766697316e6694e0b9667064086651f04966060e16660290f565f6783e65f28c8a65b57a99653d0f646524064d652366fe64ee98d664ea5cfb64b3215064b08c5d64aa40f06466add564656b78644795426442d193643baeb46401878e63e055e063d24e1063baf18c63b90844639a4bae63961633637c71f66370bfe6634d1212630cdbfc62ff950862f2e8ec62e92e2862bf918d62af2420629ca7b9628506c862838ee1625d90f0625a4f8562507d666247b32e6244ce67622e6c8a621d21e2621d2128621d063d61fcc3c661f66b9b61b31a3a61a0f61d61923c286174d6bd611618d7610f89a960bedcd460aecdb860adfcc1
  | 5, 17 => 0x6e4d84b26e3689c76e2263df6e07b97d6dfc0a356df413be6deb69a86da030fe6d85c7796d74d9d36d72d3c06d5889886d0ac90d6d05aabc6cdad1746ccb62c46c9e07416c85ab846c4d56596c1e37dc6bbe079f6bba53f26ba748e96ba575146ba216946b908aad6b7ae3fa6b59bb0e6b3adcb26aff66816aa8b59d6aa2d2be6a4693af6a00634769b682f869aa7b2b698bc3f6696fd78d6965632c6960ee3b694ce9696938a3c76910899d68ed0b9668b3c34368aae18e686f506c686352d4684c51c2681976ab680b6c8267fe973c67db057467c8fa8e67a9e0b167a78e29679ecb376788896a67709adc676c54496745800b6738d50467158b766708705f
  | 5, 18 => 0x753a1ecc74ff30ee74db0c4e74b02cd174ab658f749c981a74882488744c48e77448d4867424409e73ce8ebb73b7360a73899c31736aaad17353522073436b2473355a8772fbd77872c61ecc72ad9f45728d7964728cdb6f7281dc2c726ad98572534fc87244009c721df84271ed4e3171ba843a71ab3e2771896a477187193871820af0714ec68471368f3b7120c57870fe792370ef8fdb70e5d9be70de9dad70d9e17f70c6f727708323a470731bba704c412d702cd4e3700a7c566ff0fc8f6fefbc3f6fd26c4f6fc8f0f96fc41bee6f5859766f55ac7d6f4e894d6f36ed4b6f2081c06f0bba316eab2d446e86e53f6e8647c96e840fab6e6a921d6e535918
  | 5, 19 => 0x7c4f40657c45a0607c3caeeb7c1e3f137c19eba77bcebfdc7bb607bd7bb30cf77b88b9aa7b426ceb7b27da667b0da4677b0420c77afedc8f7af824307acd92bc7a972ba47a8265be7a7acd3f7a77981e7a59c5a57a54c8fd7a475b717a45125c79e4df0c79d84f3879cb7b5e79816a4a7967977479677ec2795b84dd795b0f4779419a91793fa9b2791e2cb3791d8660791d416079039ad878ed7a8f78e2d4a478c145537892c5e9787e3fe3784148f977f1fc8377ed62a2777f311d7770e2cc77673f287764d6dc771e01dd76fdf3d076ed25e976d1a9bf76b6bbae768941ff761b092f75f75f1075ed6c7975bbae107580fde8757d07af7578daba754a3c59
  | 5, 20 => 0x82f7e8ad82c221a082bc090082b932618292f8a88261865281ee9d5f81e36a9d81d6876881d1cbcf81c111798166858581652360815eed9b812573828118f7388103336981013f7680f2ae9580a8a762809a703b8096b80e8048185480461be88022a180801d5fae8015d9ae800bbd777ff54d777fd26ee07fb53a237fa701df7f5327e37f4ff8cc7f4733da7f4104127f1510e87eebef3c7edc8ee67ed9c7d07e78aafc7e6588527e56a6267e5651077e1ed90d7e049c297e036d487da301477da1913b7d98dcc27d75f6db7d70eb6f7d705e077d6987bf7d218bfd7d0c7a1d7cc501a07cbae1957cb99f117c9b23ab7c92c79e7c9047037c8c8b457c80ba26
  | 5, 21 => 0x8799c7c28799778c876e109087590db5875514d587524cec874c7c528736e4518710cc5c870010f286edfbc186dff7a486b9f62386a7ba04868e75cc868ce53b867c13ba8659b9c58650a29286434fe88625aae78612a2b385b5cddf85abe860859dfe41859afab18588b5ad8566d061856237b98551d1bd85489ba1853e09bc85252c2685047a2084ffa8b484e12c4484d4a2d584a2e1cf84a0963684983bf0848eba4784803c43847c1b9484604c26844902f484487c8884445529843d7533842fc151841aabcd8415b45583be556583a8ed5b83a8c2758386ea7a837366ab835a717b8342c83d83336df9832454c5831fecea831c8ec6831bfd47830240f3
  | 5, 22 => 0x8cd903058c8d2dc78c8ad3cb8c8a43de8c80edf28c5c113e8c5aac808c4c2d6a8c3a874a8c33732a8bead6718bcb282a8bc627518bbf5a808bac91038b76f95e8b6e70dc8b50e45f8b428a158b412d6f8b37ac0e8b32e7918b22415f8b1a88d88b14de548b1315748b09fb778adbc7f98ab0fa6a8a9e4e7f8a7c84318a64ba448a4cd1998a3a6a958a2f1f688a2ed3f38a2a4dfc8a1eeb478a1967ad89cb3b7e89c7e23489a9ae6c89765d198973887d895c78f6894de7948936631b8936347c89153e9188d6221388d0bd9588cb8b4088bcfd5988a458a68874f2b8886cd9ab8867a7568864d5b88850bcc9884074bc87fd3bbd87f4abd087bd498c87bd2389
  | 5, 23 => 0x937dd9ae935266c9934bde519345f2d3932bd41592de594d92dc1d8b92aeeefd9293aac59291e287923b069f922e2050922208c4921cf22891d395ad91ca673091ca351d91b5e70491aeb4969193fd83918b52db9176f13b91624a989155572291419c1f91308e37912161a99121540190fcd8b090f3cb27907dbb26907a1bd190421db08fff2b6a8ff6b4278feadfce8fac828e8fac1b828fa4422a8f7ea6248f7cc4748f4dff1f8f366f178f33de618f18e08a8ef8e1368e783b308e5cdd7e8e411bd48e1904878e1457468e0f4e6a8debbe8b8db5209d8dab6a808d88f4e38d889e608d7753408d31c8df8d3089ad8d1fe5f98d0db2228d04ac0b8cdf46ab
  | 5, 24 => 0x992a69d9990f221a98f641c798f29c1598e3cfd598c5878f98af971198642c8b9859cfa79856815e9853f06a9851881e984dc8c397f082f797d3f32197d2c486979af7d5977f4286974c6aa697457a92972fa0d996fd265d96e0434596980b9c968b1c8d9684f989967bec919678342e96731c7096691e5e964a9b41963295549621159f9614563c96131ca896053a7495e3664a95de01a395bc375a95aaf86395952c6e9584e43d958486dd95414765953df2b69516134e94df74d094ae3959945b6c7e9438fc699433db06942c3f23942c3d989427687c9418596e93c800ce93c3849293bea21c93b5e53f93acdf8a93a48c1a93966f0b938f6a919387b102
  | 5, 25 => 0x9f8cbe3b9f8afafe9f4f34af9f4962e99f480aa69f4253e39f41b4839f38f5159f2717149f25f7f59f0e34bc9edb10a29ec9796b9ebb77b69eac51969eabf6ee9e8862479e709ab79e6590af9e415bf89e2de08e9e247e5d9df456b29df3e1309de911be9de0b7669dd0763c9dcae59e9d80d48a9d1b0b789d1196309d0dd96c9cc4c40e9c91d6d09c8ad9f69c5508b69c40a6939c31a7f69c2fb59a9c28a6e69beddb819bc224659b8f77ce9b801ad29b5e78ba9b1c36e89b1525f09aec90299ad63b3a9a999f899a96aa049a93dc319a753dd99a5a7f209a32f0119a16df0b99f1def899ea786e998e7d33997ef20b9960b46d9947b3bf993c5c969939e273
  | 5, 26 => 0xa5293277a520185aa4e69835a49f3cd5a482b44ba47dfa40a46b0bcea45164f3a4493242a4426509a43db17ba425452ba41c2165a41bdba0a403bea8a3d80266a3d6f06ea3ce1b81a3cb09c6a3b7ea78a3ae7d51a3934114a37392cda354068ea318bd2ea3170fcaa3114d82a2f969eda2dbf926a2d3f238a2c2f37ba2b534c7a27565a0a272104da261f289a246e71fa20f550fa20e2c63a20aa0f0a1d71038a1a6bd06a1a629f0a1a59040a18fd0cba17b990da166e9dfa152190fa141ac56a13f4730a126d27ba124a56ba1099649a10305f5a0fc995ea0ed6c27a0a7e9d3a09a0ec0a096f920a08b53cda01955e7a00e61c99ffe539c9fc540879fb93b9d
  | 5, 27 => 0xab082224aadf61e4aadf04d5aac6a323aab71e9eaa9fb087aa8915b2aa7f54a0aa4c4226aa2e4f0daa0e5dcca9c3b1dba9beee43a9aa629ea9a07cf3a980c8f8a9755134a9467eb4a9432974a933bd7ea91fb900a91bacbda8ef9bfda8e151d5a8db8806a8c9fd48a8c25cfca88bb813a86aa21ba8455ffaa843fd84a835203fa834e05fa82a1674a8271e13a81ca248a818c8bba806be31a7e94039a7e0199aa7cac9c6a7a061d9a7871132a77d4ab9a75e8888a74ed409a731e500a71f572aa71e4f80a6d6f6d6a6b88ffba6920fe8a685eda2a643c1bba6373f7da62209b8a61df09ea617161ba5bf0e26a5aab9d5a588db88a5683699a56147b4a547ce2e
  | 5, 28 => 0xb0c924ebb0b91b49b0a74e5ab08d9190b06168cdb05548c1b051a868b0436a70b0114bdcb004f63cb003b3efaff418fbaff164d7afda789cafbb5733af9f05c4af85c44baf6c44f9af577349af4ee8f9af203dd9af144894aedfc682aed37b56aed32aa7aeb4c787aea27bf9ae7c79c3ae7c0470ae6b70bfae50e39dae4ad655ae49d0ddae4604e9ae092769ade6f26bade38369adcaaba3adbb1799adb8af4dadb417fbadb2cc90ad68f529ad64a1fdad417f51ad36b3c1ad28a016ad22bfffad2028d3acd79ce8acd60978accaf580acc4bc2cacbc44e9aca3c2e6ac6a3137ac5da3ddac5d2707abd4d659ab6543ceab3c4b73ab2d6223ab128d5aab0ed22f
  | 5, 29 => 0xb80d5921b80381cdb7ed4fceb7b6cc6cb7a57933b77d14bcb764016cb74f9401b679007ab6683bf4b6609f95b6516602b61441b5b5c56811b5ba78a8b5a709c8b5997bdab58280cfb58083e0b532322ab4e38016b4e06f25b4d23d49b4ba00d3b4a2da93b48e698cb48b24f5b4859f82b484d7a4b46683f7b464f6efb43b42c8b431c3a1b3eba47fb3c9cf4cb3c4c0b5b3b02cddb3a86c5cb39ba03fb39b86a7b38dfa2ab38838e4b380afbbb37c2eb4b3116d8db2e2859db2daf71bb2c6c3f3b2bea11ab2b62143b297947fb29511c8b25abd30b2491cb3b23e5643b221983fb21703c9b20eb8aab19ed5e2b17477cdb166cd95b156cb41b1190b11b0f1757a
  | 5, 30 => 0xbfbefaafbf9ace0fbf88843dbf7f8512bf70909cbf575611bf2c73cabf27df29bf1eb015bea563a2be947d63be2d89cbbe2874a1be142552bde114e4bdaa99abbd7a7094bd373e29bd31462bbd0f32bebcba38ebbc7bec16bc6c5324bc522fb3bc04eaa5bbe4ec62bbc5c0a9bbc12d6fbbaf793abb8a8885bb810878bb806d09bb3e8d72bb2b3f05bb25cd10bb101ebabb06ecbabaf8c48fbaf2248bbaef54cfbae292b8bad17859bac5f5d3ba8463c9ba752411ba6aae16ba151c1eb9ee38bab9c950eeb9afeb9fb9ac8260b98a54d0b966933fb954de0db91c1224b8f0b34eb8ec04ffb8eb9911b8e7b1d3b8d7c4e2b8bea488b887b527b84ef9c8b814850d
  | 5, 31 => 0xc6caea47c6c783fac6717a8dc65d322ac655e433c651b2bec60feda5c60c26fec5f94e40c5ec04bec5ebd1a8c5e08fb7c5a4fa80c587edbec580d692c566541fc549be21c517cfa8c50e6009c4f937a8c42588f2c42556b7c3dccd54c3cb2bb1c3c3004cc3a91bfbc36b478ec354b186c34676d3c3331f1cc33222eec318b43dc2d5ccc6c2bfb362c2baf7fdc2ad8bf6c2a8b710c287cc87c2874b9bc279894fc27193dfc2561e5bc2424986c1b6c86fc1a76eecc16c1c7ec16bd9b5c152a6cac1526d1fc14af322c1438b02c12d3354c107f5cbc0c94f6ac0bfe1b0c0b75015c0b0f9c3c022de99c0196486c01745e5c0117962bfec6827bfe0db65bfcf88b6
  | 5, 32 => 0xcc85cd41cc777c5acc2bbcb5cc07b5e2cbfc9f53cbe63a61cbda2e44cbd9e167cbd85f4ecbc77cdacbb26362cba5ee6fcba5791ccba11d03cb98bb69cb98197dcb7ac541cb7aa66fcb648cebcb420a85cb419532cb0a7850caea5153cad306f2cabc201cca927a66ca8af040ca86187fca8557e2ca723f53ca6f2e96ca6c31dfca41fbadca3b842eca360d1bca214a49ca1962d5c9ba3a6bc9a4c277c97fac86c93a9487c9346cf7c93231bec90b473ec902c76ec8fb9403c8f7c694c8e60275c8a7c9b2c87be8c8c821831dc7ff0811c7e6f7acc7d01586c7a92f93c79e654dc79c839ec785f6ecc77f120cc77cb181c77bcefdc774c3fec76a0d81c6e348d1
  | 5, 33 => 0xd1e94792d1e3503fd1e0722ad1d1ea22d197ce0bd15d4507d106214bd0ee3561d0e963f5d0e58652d0d9a189d0bf66fdd08a5177d08908f1d075bd9fd0728b09d035c01ed025cfd3d0091a87cff17f94cfb5c3c4cfabec70cf8dca43cf85135dcf7c0209cf67caefcf328e6ecf1c0a9bcf0c6c0fcf06bc6bcf03e705cef2ec48ceef085bceb56364ce997cb4ce86c4a2ce81a9bace7bac50ce727a81ce192139cde87018cde37b6bcdd31af7cdc56b0bcda701afcda04317cd979723cd967e72cd8c5c8fcd7b674fcd54b431cd4f746bcd4db62ecd393c03cd2f3e9ecd2aeb72cd07c8c6cd02eeefccfdf9eecce25b73ccce9729ccc71f36cc9ac5e8cc8f31c4
  | 5, 34 => 0xd8293891d7ef6a48d7d7cdd2d7d65a1bd7c3350cd7a2bc5fd79e98bdd79715acd793ffded7926642d744a263d74338b2d740ef5fd73ab4d3d72b99f9d7118befd6fe89c5d6fdb645d6755726d66b2b32d653e4f4d65180bfd634d2c0d603fe6fd5fa3cc7d5dc4782d5bc8ff5d5777ce2d52cf679d5260cd2d4ef2ad5d4c9128fd4ba4a5ad496f3fbd485d744d47b51bed447fc0dd42ae55dd41668b3d40d1e28d3eafcced3d38ea9d3ad5548d3a5e5f8d3a0ebbad38a1441d3895ea6d375c37ed3656ea1d361e9b4d35604a2d3263057d30a333dd30221e2d2e5014fd2d7b702d2d07e74d2b6abc8d2a12f32d26cb9f1d26c9a8ad21bfb36d20f6628d1fbb1f5
  | 5, 35 => 0xddc247aedd946f61dd76c296dd768a85dd67780bdd5840c0dd54f9f8dd4b2836dd42d932dd120eb1dd05f725dcf50cf5dcf35221dce4b71fdcdef548dcc95351dcaaf81adca08114dc92a2f7dc7ff2c1dc6f2651dc4b5afcdc2b2152dbd7b988dbb8cff4dbad14e7dba13a41db8c2a5ddb594ff4db202eccdb04d6e7daa7f9f6daa6d0d7da8aa963da60b2d5da3d9a61da32fb5dda2dad2cda21f3f2d9fcceebd9ecebc6d9df004fd9a9c14dd9845577d9661744d957e568d94ad7d4d91f5941d8ef3555d8e6cec5d8dc7aeed8d9cd4bd8d8ede6d8b83a77d8954e3ad892885ed88b516bd87509fcd860bc3ed85fbab8d84a68d4d84a226ed83e5695d83826e1
  | 5, 36 => 0xe43ca8e9e42248d9e3fc9b3fe3f9713fe3b9f964e3a79161e3a4d188e3a42ef9e3717303e34644e2e341db60e32b0bc1e31a2582e317a40ee3164a81e304f22be298fb11e27f9f40e222ac54e21b9760e20d79ade1e9ff45e1e08df0e1d08917e1bec86ae1bb221ae1b7e296e184f073e15d7a9be1310e0ee130b0c0e11a42c8e1019435e0ffbd8fe0e55a56e0a17b1de09bbe5be094bc3ae068753ee0686882e05e923ae04b68c8e034795de030d850e006659cdffcbc16dfe9280edf854424df6a3ae4df46cff0df1bd0d9df17c967df081fdaded97119dea19a96de9a0966de759705de385b86de08ed0bddfba3f1ddeddef5ddeda2fadde34917ddda6e6f
  | 5, 37 => 0xea15052de9eb3be8e97edfc7e97e7dfbe917fefbe905afaae90366d8e8c910e3e8a41b1be8955edde8951e87e8784cd2e8643592e85d1954e85254eae8403731e82ec41ae815b2cde8121041e7f2ae53e7afaf0be7aaa3b2e7a89a56e7a6a351e78e2759e766c571e7655c06e75ac95ee7455b81e73eec7de73c655de693e79be6640933e64e6c0be6453d48e638d40ae638a5a0e635b6afe627aa73e627a9ebe60fda4de6050b19e6002549e5d50509e5b63fa2e5a80ccce5a03146e58911c3e57a9865e577ca92e55ba97ee54af7c9e50f5d92e4facbbee4e713dfe4de9533e4cddd05e4a886b8e4a6262de49c1ba0e47701cce45cb5ace444a2cee4424243
  | 5, 38 => 0xf0663f31f02b968ef0297af6effec869eff2d377efde5fc6efcf63fcefc7b2a4efc5566bef7b5891ef61e8a1ef608835ef3f804fef208c85ef182285eec31358eea6f268ee548b8cee4badcaedfad0efedddae38edc22af2edba1516edb7d9dded9fda36ed5f2ca1ed5b2ca7ed4c849bed428022ed3c28e5ed1af440ed1a081bed0190e7ecff09d3ecd5611ceccbfe57ecb71056ec9dfcddec970135ec8abdfbec717d32ec6201d6ec09aae8ec08a485ebfae239ebf58080ebebe274ebe078b4eba0b520eb9dd3a2eb40efe4eb2771aeeb17a919eb0dd944eb0c801dead3ffb4eac4289deaa314f6ea971bbaea78e917ea783b0fea431d28ea38f4f0ea1d7e9f
  | 5, 39 => 0xf6e5c811f6cea564f6b8c4baf6b51c90f682032bf6815a14f675971ef66551d3f6476a4bf6286304f61d762af6127724f5c4690df5c415e6f573dd80f55f9ad7f558a50bf53f4eb3f51a1883f50ff996f4f93c13f4d90bc9f4bbdaeef4af9d3ff4a32b3ef4a0fcedf457f704f4272af1f3ed8ac9f3d38bf5f3cb414ff3c54036f3c4a241f3c34707f3835c00f37af56bf3508cecf32e2edcf3171181f301546ff2b38aa8f29af350f281d6ddf27ba3cdf25dcb45f258c316f22ba4b6f204a135f1e2479df1b5a979f19c782ef1983397f17170b9f1680392f120d007f10e81e7f10d8ccff106889bf100500bf0fda83bf0dc3c10f083b0daf071f299f069e526
  | 5, 40 => 0xfcff04e7fcfca4d1fcf28e13fcd85826fcccd557fccc409afc82c443fc5f1741fc58ec6cfc3dc7b1fc1cfb31fbe29d5ffbcb0f42fbbdbd4cfb9e02fdfb783973fb672b58fb64a929fb14504cfb0c2edcfaf0ec2efae6d521fae4f877fac29025faba7adffaa03742fa92d88ffa89a68efa749ce2fa5f8873fa3c5358fa15f2f6fa10b8f8fa102a3df9ee7fe2f9ca72fdf995cbeaf98d3e71f97f1408f959adf5f9579b0bf9441477f8fd5af3f8ed7ccff8a9fed8f89f05faf89c9daef88dc4f9f85936c8f849a378f8461191f8404a31f835be0df805c867f7f3d36bf7eeb0adf7e8775cf7e5bf8ef7b186caf783f9a8f75d5f21f7588592f75473e1f746c3f5
  | 5, 41 => 0xfffe0874fffb906dfff89ae8ff9c0247ff94e0f5ff51306cff4e9b79ff4c6952ff48500cff1b45a0ff105182feb4140cfeadb580fea260e5fe9e4d7afe82ab2cfe601d15fe006d78fdef675efdd07ff3fdb39609fdb1283ffd8cbee4fd74dd74fd68b3e9fd5a85fbfd3c1a5dfd2b5e57fd1ec2b8fd10f98a
  | 6, 0 => 0x3d0a59203c0dca003c0453d03a34cdc039fe88e038d3547036e306f0361a2790354e511032e490f032d2e73032d1b48032b40c10323a9f302f2a2b702e94f5702a0661302742a1102599b880249012e0247efcd023cda53022ea9d3022dc36b020c20c00208f94401e1c66b01e1836c01deda5e01b60b0f01ac5343018ddede017eea96017de28101764e8b0169000d015ed87b014c73e50147a279012c4411011777b5010c9b300100226800e88ffb00de996800da49c200d8b16700d77bef00c8602700c64d7300a8b746008b101f008a92ca0066f34d00640018006269890056ed6500442d8a002d2180001d0ad7001bbae700149251000838150005f4e1
  | 6, 1 => 0x87f81600852f8640851cc21083ae9a9082b8f9908031cf607daa59107d0014d07c738e507a7253607a18ed6078f6135077bc1a30778d2b20776c1a7076d1684076ac5ee0769c4d2076971e00752f6500743414c06f170d206ee371a06eb657506ddae7e06dce16206c7ae6706bc46f8067f41710658630e061fb8a2061aac2706147ace0606f8ea05d8ebce05bbd4b8058d02a705713c07056f35c4056564dc056044800556ae0e05507f070546c4b90545bbfb052ac63c05265c80050b51da0505abb7050336bf04ff6e3e04ec9b1d04e8f7e504dfddfc04dda6ba04b8d5c204b843b804b0eb2704992fd1048960e50464a6ee044417d10429d3120403cc78
  | 6, 2 => 0xd40f8700d2d13ab0cf95e610cea3afb0cd408630c9fa5c70c9be1c90c7ed0960c6c14d20c5893560c4f9c200c369fe30c13c65c0bb7f2590b9ee46a0b5980d70b4904880b2e57eb0b0749a70b05590d0af67f050aed896f0ae5f2f90ae4add40ade58f80ad8441b0ad0b1660acc3ce10ac199fe0aa9bf120aa88b720a9f31ac0a673e0e0a64f5800a5efd730a58cb110a40fd970a2c628c09f382cf09ddecb209dca6e309d61b6709c521da09bfda5509aee6ad09a8568f098f2c1b097a08c80964be0c09613df0095022a309479736093ee3fb0935ca56092456e50919715e0914e7ff08fa4c8908eb93ce08c072fb08bc8d6b08b5b00b08a5c899088978c4
  | 6, 3 => 0x10e13d6610cf9f1910c8cbd110b8fa2510a3bfce10a3a438108b85ed1086469510827e1410371a701016e9d61012de0f10062f5b0ffc02600fe7789e0fd82de80fd34a180fcf32160fc207a00f78b8ee0f6f20f00f5e23b60f5db0ec0f5b48a00f4974ab0f3decf20f3aa7360f3429ab0f3147000f24f1930f24539e0ef9cd020ef859ce0ef764b60eee4daa0ee6e3a20ed7730d0eccb7400ea7e6c80e93c9850e7f44e80e5bca800e53bd0d0e4225d60e22ebad0e19524e0e11f88e0dfe42a50dfdf6fd0de3d1b50ddf88c60dc001ce0db3f0d80daa19410da5ba970d9a13130d98101b0d9711230d87fc260d8265b60d7bec150d6530780d4cc6eb0d4bc088
  | 6, 4 => 0x159b13071596ed23158aa44c1582df6b157139321570e108155355bb15496b3015423b48152b666515298c7614fce2db14b740b314b2685a1498fef11476dfc5146a4426145c1b711451a0bb1439bc3f13feb75713fc4f0b13fb286b13ea718b13dfa9ad13cea50413bb507c1397b2311396d1b71394696b137ab40e136ec0b91348e9d41333ce471330dbbe12fdfda012fc37ca12df581512db4f9a12d8801112c3f93f12997526127bc56512516a85121d336c12187617120f730811e1b48811de59fd11ddde8611dcb8f511d530f311b50e9c11af853b11a2c878119df70c1194ac4611820db1116c96f91145215011400ca1113ee48e1108a48610e35045
  | 6, 5 => 0x1aa66adc1a93ce041a6c9c2a1a4510fb1a2491891a069c9319f05a7019ecd0ff19e9842d19e542f619cd652219cb423119c83a0d199a1d53198cbf7b1989fe5819836634198353211981527b1970d50e1936edf6193603a61928db911928ca6d1911ac6418fefbeb18e4bffa18d6451018c4190118baf6e118aea18d18a452c6187c89a51876bab2184f80101846d112180efa8b17ecc15e17c40c571796d63217838923176b7f071768ebef174c8567173932c71730d6ba171ec9421717391f170750af169c59c8167759c8163ea99c162b1d091627681b160f95ea15fef6f115f3379815f2b94215e0e5e415d7450215cebae615b739a515a298ce159dee1d
  | 6, 6 => 0x1f8f60dc1f8a471c1f8310341f7e38411f7d70c11f4f44221f326df01f1f2c4a1f11dc831ee8f51e1ed954f71ed5c7ef1ed55e661ece8a061ecc25431eabcfec1e9da1fe1e9b7a561e99db751e8bda2f1e77a7af1e71e4051e3fc0d41e35aa161e33f18c1e32cc181e0ff15a1e03692d1df229df1dde90b81dc5e0461db068cf1d9ff41e1d85502c1d7eb8dc1d7e9edc1d6b3dc21d5c2fd41d5a517b1d3d18831d20f9781d1e47881d17a0671d03e2201cf8e9aa1ce8e7321ce30f241cb3bc7d1c9cc6aa1c9505c01c7b88461c7283ac1c5f20951c2a5c381c0b9b861bfcfcb71b8a80061b839dda1b590ef91b387f571b1c9a861b15363e1afd4fb41aa9cc93
  | 6, 7 => 0x24579813243e63742432a7462431b16323f5173423ebccf323eab8fe23e888fe23e2226723d4439823bc30ff2353e2d2234f95ec234a625a23245d6a2319d99d231133e9230ee8ba22f27e8822e7625922e488af22de3cb222dc3b7222a351f52292baec228337d8227bdc1d2270826322296eda221ff364221cd892220c1fac21f40ce021c9599221bc638221b5791821a493e4219d85e82178a473216fca81216d8c7d216c15752155aefb2150c13221473d58213c98002133bf76211fd68c2111b3b02109a8932105b95f20f4490820d7f77320ccc18820bd59c420b8b0fb20a2b72c2068dd9e2054b56d204596a62037153c1ff0d1831fe3544c1fb94d7f
  | 6, 8 => 0x2a1092432a05ba6d29ec0e3b29dbbff329b9b9dd29b7ddab29a84542299851442995091a298f8a8629728625296ea00429306ba42918f1102911c4dd290c75cf28e2dfbf2893c36a27eb0eaa27d988ae27c5898b27b0a2f027872ac0276c3f59276a7243275a16a7272790522719b44127068e5927061b8f2705d70f26a237a5269f180f2691c8df2683d0ea267e61472673e6fd26710be22615087a260e01da260d27f825e6021725c6837c25c012f825b2ed7025b1249025a6ad4825821e2d254f098625332513252d787f2522670d251468bc24f591a424f43a9924a2475e249ef1722498ee1724968b30248dd638247dd4e424757010246e363a2462ea55
  | 6, 9 => 0x2f97ecac2f8487b72f5578bc2f48205a2f46672c2f3f40d52f0040e12ef022922ed70b852ed581162eae55ff2e9ce9732e91f8902e85ce522e7cd3282e792aee2e733ebb2e6135582e14d43a2df7b1032deab58d2ddedec82dcfd2be2dc48c1a2db8d9d82d4cecb92d42358a2d2ef03b2d17d0282cde26b32cd3d1082ccf96ef2ccc2f6c2cc67e5e2cbb01442c9b42bc2c7d73e92c228b352c1701f52bef8c1d2baf1c552ba68f762ba543db2ba3930e2b3f3c5a2b212c922b0d46612af154772ae031652ad946612ad5794c2aaa2cad2aa962772aa668432aa560c12aa4a26d2a8d5d422a7831132a7535342a748c612a417cd72a206d122a1f22e22a11514a
  | 6, 10 => 0x355002cc35448b90353782a7352967ed351db11b35112e0c35107da634dfb32534b4ee2734b37b7a3491712d34674be33464357d345e1b1e3458f2373452bbd1344d95cb343cbfa5341d012733f6ef0c33e3e2d533d88edc33b6ef1f338df1853368d564335d1b2c335c2230335ab2e0332e53c6332d8ee732f3b87732e67dcb32b7234032989c2e328e92133274bf513270d3a2323671ca321db83a321c17fa321bff0c3210689d320684f131f54e0131ad8b7d318dad99315af5bb3129bd1e31095a2630df3be130cb533530bc480230ba17073098ff9a304cbd6930218d533010e60e2fef3bb52fedf0192fdf56812fc34c442fa0c4c12f9bd66c2f98b08f
  | 6, 11 => 0x3a1d17ee3a1cd7703a151ed13a125bde3a08878a3a015b6039ecd84739b3917639ae77f439a90e5f397837ec39613c3b395986d23942e175392671633922522538fc4d1b38c28d7938b978e238b8ff2438b87071386e85583861f621384de5863849c85138371be038160ad837f8c4fa37da325737d2a30f37b01bef37ac9e1f3790f6233787670437861530376f70b7372b722b3726a2e436f6b54f36de6b3b36dd829436d3767f36c6b60236c23ec3369ba9d8367ff076367865c03672041036414a15362d3c833628709736279f8b35d8163935d344cd35c5b4c035c48cad35a4648035a042ef359a94823596c76d3584d3693574324f3563336f35603538
  | 6, 12 => 0x3ea4bf2a3ea2191f3e9d21ea3e8ad1683e7d49523e732cb63e7304043e6fa1343e530d413e4b7ca93e3e35353e3c209e3e36d6953e3150303e1fc5723e11a1e93e0f66603dd2f9a53dbea6023d9779093d857edd3d80d3b13d6102973d6089e83d5bf6eb3d51bb3e3d3449ac3d2d053f3d2bed9f3cd566513cac68cc3c9a1a103c8887bb3c1269ca3c02c9a33bf0282b3bdb06dd3bd5fbc93bc255273bae85e03ba11c5b3b9ee5b93b8bb4513b7cae3b3b5be8ff3b5742013b468ce73b4314ff3b3d39543b3d38713b2f8d7e3b0a03d63afec43d3ae2db743ac977023ac4a6d13abd9b1c3a953e093a83c6273a7f3c4c3a7ef4bb3a668e033a444d483a1fe23d
  | 6, 13 => 0x432122754304bf1e42fd4fce42d5322f42b7314342b5ff8042b23a3042b027e0429e1fef429d5b614290c2204256ed2b4256865542521bbf421d3fb54218b54e41fe106541f3094141dff99a4197aae64196aa3b4194fb044190310d418fb92d418fa307418f65e4418c83c14186b747416d7a83415b260f415654a34133c6fc4127687841211489412046fe41170aa740f7422540e3af2a40b7103940b5253740a87c9340a4e378404e4e15404b8a95404027e0403bea6e401028253ff839a03fda3d263fccc6a13fc490ce3fbe27763fbdb1003fb8967d3f8bd1a23f77036c3f68e2b73f6693643f5234113f4c9bef3eef740f3ee9a4973edb00963ebce6f2
  | 6, 14 => 0x492b0e314927697f49245e87491a88df4913c6e248fb66ca48f6b51948dd047148bcac1e48b759824891b6584864b2a54838012c48233d9c4802b11947be121947b0d43a47aa058947aa028a47a67b03479072e3478d22ae4785f7d3472ad7ef4728fa14471ca442471890404701843c46f5d15046be716d46900df6467026a8463fd964461cc55446092e0246078fce46024c2245bbfeba45a63140459b1f52459446da456cf6bd455dd068454301e3450ead5e44d46da944b040ea44a31c5844838b53446fe9ca44541fad4427c3c64427b22144263fa5441fa769440fef3b43d1cc9a43ae6e274398f4154385ca93436add1743603bfa4353997b43508eed
  | 6, 15 => 0x4e5a93a84e4f84774e467b784e1a47014e14f2584e1237704dee43704dd615274dadbfc44da7af824da360c94d787f644d6e1f634d3f0a154d35a39b4d2da8aa4d0b56ed4cd1d2904cb998af4ca38e834c88dd064c83740e4c5f30cd4c4dd1e24c095b794c015cda4bef6cf04bce57494bbefa444baac7c44ba72e2c4b7565ca4b6882954b54c8e54b2a72744b0853744b0585cf4af880b24ae24e844ada18b14ad5f98a4aaf5af84aa46f8a4a93a9f94a8d94b04a7e6a9a4a7175a54a7076224a6baa364a4c2b9b4a1b14e64a07c64c49ff353749fee90d49ce8c7f49c622dd49be006249b3209e49b257b049628ce8495025a249473550492c5882492c4e16
  | 6, 16 => 0x5450156b543fbbf4543f7ecd541d94cb5413125653fc07eb53f102ed53cb06ba5385c0ef535f3fd5535cb3a45335a30553354b99530cd8f653027b4752f817c452dfe2c152c7465152aaa3415254db88524999dd523e81f7523da8ac52363b825226675f52131dcc5212532f520ef8a651fc125951c10e4b51b0f22d5196d72b518daa29517813d951770a775153db87515179025129c63f5122defd51174c3a5113268d5101a1e650e4481950a2c78950968e725052b94a502db052502731255022ded8502070f94fd73ea54fd6720a4fd041464faefc324f8b0f5c4f7cb4024f580fef4f514f0c4f0e69cf4f0cb0a14eebc5274ea4cb014e8631614e749f74
  | 6, 17 => 0x599db5eb5988643d597e393a595cae5e593ae975592319d75919e2865906392d58e54ce458db826a58d4a2e358cfb48e58c97f2c58904c73585682eb582bf1e3581b4f31580e0b4857cf554757b892c857b3fbe557a961c75772f63f576dc1f4576692195764dca457573f98574a839c5724c9bf5709de0a5706d3c456b876b156b71d8a56ac944d569fad4f5699bff4568c2d105686511a5682fb7e565c0183565a7fd25652c088564d8856563d6f38561f179455feccd355fb77e455f7aacf55de1f8d55da6d6655b1520b55b02b42558f02455520b937550ca8c354fd3ecf54dcb44f54b04d17549bf6a454782391547814cb546dc3265463c9cb5454e6d7
  | 6, 18 => 0x5ea9eedf5ea58a5c5e9ccfe95e7fe19b5e716ffd5e65ef6b5e610f685e4a56275e11c61e5dc889945d73dbe25d5dc27e5d5907195d3edab75d25dba35d00d9ba5cf42d775ceb6c865ce725ac5ccb0cc15cbbe78d5cbad2ba5ca8f8435c942d915c86e20e5c8341c25c35c40e5c32463e5c3096485c0a2b9a5c0808cb5bdc71ee5bc742b75bb403f15bb11a4a5baff33d5b9d57f65b8b8c5c5b6a4fec5b43bed65b3c17ef5b1077075b0e62c75afc6e515ac98d185ac0edb55aab37175aa5ba715a988a675a93c94a5a906b2e5a8a77435a789b905a6d97d25a5dbe585a5d09cb5a582c965a4cac1f5a3f1e915a3e916f5a26935959f9da6e59d7807959af4024
  | 6, 19 => 0x628506c8627a95da62639232623c149c623a92ba621d2128620b26fc620a550c61fa834861f4963e61eb3f1061e12b4861bee28861a0ae8c6167cb1661669dc3615b8b416154b5d6615138726136ae8d610e10796103883b60fb414660ed548860ea3aa160bd193560975d5c609451c3608f8057606173db605fc425604ece346040197d60306dd9602e33ca602806bf6026c47a6012495d6011d40a600754a160061c1e600233e35fec4d025fd96ba85fca4fe05fc2e0905fa0869b5f9cc88d5f604e405f52702c5f4e32875f461d435f3962ec5f358f1c5f1daaa05f16df6a5f096e465f04e46b5efd579b5ed164b75ec85b335ebcf87e5ebae74a5eb89e78
  | 6, 20 => 0x66aef75e66ad06a566a2e7d4669fd499667a86416678b16066783d60667050fd6656bf3b6643fd8b663f2c1f663c3aa6662f779f6615614c660ed8dc660c5f66660088e765f3645965f322a265e0ce2e65e019a165b8402765b317fa65a9512d657cea44655a904f655a2f386554a6746545fc77653cb858652ba9e96528ff5c6523d63a651aed5665197ab7650d3db264f4b7ef64d2c3db64d0bf60649ab71e64675495645fe54564526ec06411177864079b706401840e63f82fdd63ee8ad663eae79e63e7e61963d27c1363ba33716384022f63800ef5636f4cb663626276634acbcc63463a0063428f11632a674962ff950862fbc18962e2561662c2cc59
  | 6, 21 => 0x6b906aff6b8a64776b43bbad6b3f48756b38251d6b15b6156b07c61f6b051e476aeef38b6adfd7c36ac245e56abdbe116abd68616ab89ef26ab6a0986aae43346aaae5ea6a87f4416a839f846a6d72d06a66bbcc6a6480606a5ffbca6a53d2e06a49fb8c6a3047a46a2c09ed6a2bd95f6a20c7716a19eef96a025fa569ecac1369e6ec9a69bc45f769aa7b2b69904ec96988d6a869431f686939ef676910899d6907b83368ec749f68d43c7068cebc7f688f0c2c6882f59368807a11687058866840d3b4683f889967f0853667ed838767d3572567d1000c67c8fa8e67be7d2467845b8e6781da54677fee30677f5acb67652e52673cd96266dc954a66c3b987
  | 6, 22 => 0x71ae9d7571a2451171a201a37190ff0c717356b5716bdf4e714416ef710d6913710ae1ed70fed91a70f0c5c070eae1227097c2f3705a9f11705533d17053ff687050826470238ae270218c706fbda8866fb92bbd6f8fb7906f82dfd36f67f6a36f5c66886f3503176f2f338c6f07bdb46f0412b96f00e77d6f006f816ee968576edaa41d6ecd18826ec191bb6eb9d75c6eb37c736ea5a2aa6e91ea096e8b1b496e84912c6e4b64646e4b07126e1561ce6dd962c66dd8543c6dad119e6da030fe6d95b93e6d49e5a56d3f3e4e6d29a58d6d130bf86cffe6b66cddd5726cddb2876cccb6d26cb4e7346caeb5446c9c02cc6c8cbfa96c8949196c88f7c36bc5ff6e
  | 6, 23 => 0x77123ce176faf05676ef1fc376dc820a76d37a7e76c8b6ac76c5fc1076b1d8e976ad4f0e7698c5eb7695367f765a8994764df4ff7631530a76209f127618693f7604f71675de442575abcb2675a1132c757674b77570f43775685bf07560ce037526599e74c0030e74bf5d50749fddd6749c981a7490fcab7486e27774589e50743a2688742ef2c6742b7c2f740eed9a73de2eb173dab0e173b5adf173a416ba737a8a0a7376fd0273684e6f735984ed73565b977328417f73131918730bf71273026aa172fdc9d472d4050772cdeefd72c45d9572adb16c724c2bdf7234c49d7232cf4572320ea3720628fb71fe278371e2cc6f71e147ce71dd3f5371b350c9
  | 6, 24 => 0x7b3cc5a97b3832d67b17b7597b0672fa7b0635ba7af95d157af6f4c97aeaf9b47ade52ec7ad32a167ad2d1ec7a87372a7a8557247a7436dd7a608b6d7a36fa2a7a2353407a01b73c79fef03a79e4df0c79da773d79d4123479c58bcb79b752b77986976c7982e6ee797510ed7958978f7953415d792dccfb7922f7d3790b1cc7790b09b47909bb437901775e78fdcbb078da8ef678c6cca278ab766b78ab412178a5354578a1cbdf788bee117876ab0c78721df07862e8b8784cf3ee78327e7d78173af377fd966477e1df1177d0dd6177cf2f1d77c5c00677b7a6fb77b01dcd777620cb776b4b337761624a774d12c6774aaa7a7748d07a77482682771b5cf1
  | 6, 25 => 0x7fcd9e167f9a464e7f98efd97f5f78777f47865f7f4695d47f147bfc7ee544057ee2b1ea7ec4398e7ec057f57e97ad857e84ffed7e5d28987e58185c7e529a497e4f35e27e4cc3c57e4b52777e211c037df87f247df752be7de522b57de099b97dd89a887dd16e557dcd45337dcd3df57dca6c2c7dc091947dbdcbef7db4ca097da8c1f67d9b11a17d8938d17d8381db7d7e7b517d7cd2857d61f6a97d61116e7d2554e77d1040f17cffed6d7cf2c7367cede2e37ce522fb7cc7c94e7cae441a7cad6ff57c2cc4fc7c084fe87c04a7be7bfad9637bed90397bbf35607bb137447baf41967b96f5797b8be2f17b804a717b7d77ff7b71f5d27b5db3c97b569d32
  | 6, 26 => 0x85489ba18544ab6c852c45b785252c268521d98e8519f9e28516f83384e7f1d084e136cb84c3e0fb84bd3a3284b615f884b314498497f17c849708d5848abfbc84840de6844240e984262eba83c7a76c83b15f4983a3bec683a175f48394bcfc83939969838033e7837792db8371888d8364528183332da3832826118301564682e4122082d5582b82d0f3c482d04c3982be20b882a2c0538257c4a082510d788244620282409c7582305ee48219269d81fd5d4e81e36a9d81e07e1881d4440281c9321481c2599c81bc25f781ab43a681a4c973814deb9780e68fec80dd658e8088b0b9803e87b98003c2017ffe9d027feff80b7fec8f8a7fec54d37fe1cf07
  | 6, 27 => 0x89b26c6f89a69226898f4cfb897bdb688963fdba895be4e1895bbb6c894e8885893f943e893969af8921129b891e217788e1a72a88b9da56889d724e8896bf9788942c62889385df888713c78882fd438876c4d988708fbd88582432884fbf6a8835a99f8828499287fc6a0b87bae1a187ba6fce8777a108877370388745a4408732516c87106146870f8c4e86dd6dba86da955786b5d35c86b4414e86af46e586ac7d5c86a7ba048681c7708672b995867285658663641386610836865639ec86448aa7863236e0862cfbcf86034e9285ff802985f3a86085ec5fb785ea534985deb4cd85b3d57b85abe86085aa8f3985a9c9d88593b898857a5e1985557c41
  | 6, 28 => 0x8f79a5ca8f73422e8f6f85908f6355c18f4929488f33eb538f237d0c8ef5c4318ee0f7d08edd2f4f8e87db308e7254328e719b118e4294ae8e41308e8de123448d9c1a568d4cff8e8cf0c5c78ce91ba48ce6acb38cd3a6b08cc710688cc67bd38cc530b88cc41e1b8cbc45888ca659b98c9cd7118c9a173b8c6a8b238c58a8388c4425438c0b847c8bf68d2e8bf4c44e8bf05cd68bb251e38bacc2648bac91038b92a9448b7542c18b540f9c8b3a59f28afc1c6d8ac9a5aa8ac8a5ab8ab2f3908aa87f2f8a9c84de8a98a4bf8a9515f78a90e2938a66ff998a66eac78a65c1c08a3f26af8a2ed3f38a016a4b89f0f75789edfd9189e0386e89dd8f6b89dacffb
  | 6, 29 => 0x957183119571072d95708941956a5a7b95675ca195609f4195298f44951aab4394fa520d94e7ebcb94e11ba794d62a8394a357d494966e23947d37bd9462e9a294467b49943fad6d94397260941046e39405f6b693b55be793a212cc938619d4938617a0934c359893480df4934739da931e73529311a7b392e5304c92e1cfe492dee27a92be62fb9294c29b9291e287925f0ae5925ca299923b96559232f371922ec035922208c492076b1b91df64cd916dc82d9161d10d9151a92291386246911e07b390d47e5c90a636539092f70290831d769082f999903cd2b990376a30902ce964901f15af8ffd79b38ff8a8478fd726188fca01428fb0f3798f9995c9
  | 6, 30 => 0x9a3ec00f9a24a3e29a0e0be29a0601459a04615699e4cb2d99cfb38899c2e1ba99b897c399a245f1998bd540993e820999307ea59916a4ca98ecbaaa98da88ae98c015ca98be131498b1244e98ad1cc998959983983f1781982dd2d7981342f3980620bd97fe3cd497f4ce8e97df830c97dc03b697cb8649979862ae978812c097837ba8977ee534977786a397766742975e25329759ad269727abbf9709abe396fd86e096ef007796c139cb96ab1d3a9699c3f39699a2f6968b1c8d9688e84596820c3b967208b59631eb3a962d44199623606b96224552961e28519617c86e960eaf969605933b95f1876d95d4eb1795cb408b9584e43d9573f3c995718580
  | 6, 31 => 0x9ee816f19ee254359ed82a069eb7700c9ea8fb5f9e94ac259e927f499e8126029e74a0649e601f5c9e2e28959e1a61559e0c3f8b9e081da39dffb1959decf54a9dd9f73a9dd8e97c9d90c4e69d90b1d39d615b169d0a55c09ceac76f9cd1ec429cd1619b9cc636e29cc264859cbfbc999caa2fdc9c88ed239c5e809b9c5993879c473cca9c3ff4ee9c31a7f69c2509399befa3ad9bce995d9bc559869baef07c9b8a77749b758b0b9b726d579b68a2bf9b36a7ab9b0e97619b020f349afae3019af8b8519af88de59ad1180d9ac4864d9abb2d069ab6fb299aaab3779aa647319a9e2b4a9a99738b9a96ff179a8c3ad79a77817f9a753dd99a63ec449a60a263
  | 6, 32 => 0xa3560f66a3460014a33f6d1ea311643aa305107da28d75cda28cd46aa28c629ea272104da26eb98fa25c133ba2274967a215117aa2124549a20e2c63a20aab77a1ebc365a1e6b98da1dd8c3ea1d721e8a1ae940da1a6c78da195e910a188a311a1738b02a165bd83a16337fba15e9c44a15de678a14d716da133ec39a117e7a0a115bd33a0f4fa30a0f492e7a0ed6c27a0c20deea0be65c4a0a50806a04f3b13a044dd7fa03f2a3aa018fa60a0118b10a0075253a0008ed59fdbccf19fc98b1f9fc914a19fa3bad39f9d26909f99c2299f8bddd99f7bb5d69f7a82249f6a11219f505d6c9f4efa439f47b82c9f3b2fff9f169e3a9f0cdf499f062d379ef30e89
  | 6, 33 => 0xa8bf0306a8b7be00a8b44769a8a56266a84d4f8ba844c9b4a8033f94a7f8a4d2a7ba573fa77f9e27a77e1d9da7567355a755beb6a737bf7ba706fd94a6ee74a5a6dc55f6a6d6b597a6d368c7a6b9b781a6a7906da697f252a68665afa6479623a643cc42a63e3cdca630ea32a61abed5a60b1bd6a5e713a4a5e3b239a5d393b6a5a737eca5a36829a5911bb8a58b988ba587712ca5840215a582bcf0a573d096a5630dada55d7044a547ce2ea5227fd0a513f649a5077831a4faa443a4bdee73a4b682aea4b450daa49f3cd5a487f53aa4784db3a474efeea46ee676a41882caa4040a03a3db18c7a3d614aba3c22757a3b3a2efa3a4a255a3a02619a35c4709
  | 6, 34 => 0xadad8239ada8a14fada6babaad9ba540ad99f210ad8c3cf3ad8b6c6cad768f2dad19d481ad18f3e4ad14f3a5ad094354ad00f49eacfa78c3acf79aaeaceca9cbacd0204dacc89e88ac7e9526ac7ac811ac6204b2ac3967dcac2af63eabe7769caba6ff45ab6305c7ab39e96dab34ef04ab341b93ab2e8243ab2d6223ab218e93ab16eba0ab0385e6aafd77ffaaf78a09aaefa47daaef75c8aabe3fd5aab713a2aaad6666aa9fb087aa9cacf7aa938f62aa7f54a0aa62ce53aa443ca1aa303758aa077588a9bef34da9b1edd6a9a3d8e0a989a305a97265dba96d99efa949891aa937be43a909b605a9003f8ca8fc3611a8e151d5a8e0b3e0a8dc938fa8c59fe0
  | 6, 35 => 0xb25f65ccb25b0c10b24eb1d4b24a3062b23259d4b21ecb38b20c56e7b1f8d2bdb1ef1481b1eacdeab1d15070b1c6dc18b1c0d0c0b1afc2c6b185053bb1700567b156cb41b137b6bbb131e5dbb11be8b7b106492eb104520db0fac781b0f9c817b0f6c7b9b0a58fa6b098c6e4b097065bb076c935b07202a1b05f296fb03bfd39b0326e77b016f9b2b014ae2bb006841dafe4f3e9afbb5733afaf97daaf9cffc8af846e59af842d8daf670036af61261baf5e289daf577349af507776af307d63af27736faeefafd7aeead643aedfc682aecbba63aebe589aae7232cdae6b9749ae2b2e51ae2262aeae105988ae0ea05aade100dbadc53c5dadbb1799adb9c840
  | 6, 36 => 0xb80560f6b7fabe39b7ed4822b7db279fb7bf0894b7b75e43b7af8b75b7982c66b7677803b749d50ab734487cb71bcaedb6cfab9cb6b549ecb692602ab66c9ee5b66ad0e3b6592f51b6516602b628e861b60369e3b5b4aa2eb59bafadb58cdd66b584cfbcb581541fb57c186cb57273e1b5662b44b54aaa2db53cb79fb5391c76b537cc86b4e6dfd2b4d8d3b5b4d28694b4ccb54bb4a293adb48e698cb48a1b36b487edbeb48321d2b478c455b46a9a41b45cf457b4351023b42f14c7b427d935b41f3de8b41c6d3bb3e843b1b3d69058b3af79ccb39ac8e9b3503454b310daf4b30e2cb5b30d834fb2ff82b8b2c83ccdb2ad6d0cb2a121c8b284f1d2b2801df8
  | 6, 37 => 0xbccdddf1bcc69b3cbcc336d5bca15db3bc912814bc6d02b4bc6c5324bc69b23cbc68c4a8bc62b752bc5fb237bc5f52ebbc5a729ebc42a300bc27cb5cbc19573dbc02c973bbbdf267bba7b7afbb969c62bb6aac71bb60bdb7bb599bb3bb36f8d5bb22a1d0bb1342efbb036be6baef2117baee6ab7baa9088abaa1a64fba96a67cba9457b5ba8acfc2ba858744ba81767bba816368ba68faa5ba678007ba511b38ba45ae8fba35b818ba32edaaba26ebd8ba1266c0ba08a392ba032953b9d45557b9c6d524b9b93282b9a05362b98f2430b9781d3bb94bc11eb924283db91bf5a5b8f8ceb6b8eece32b8dc56dcb8d97032b89e078eb88aea48b8235f48b81cc7f8
  | 6, 38 => 0xc1a1c25fc157dcd5c152b182c13dde75c12fd7fbc113612ec111f180c110b0bbc10a06b9c1048d73c0fc57a0c0f1f3bdc0ce1701c0b13790c0a0a989c09250b2c0885763c077c33ec06a3317c060a091c030bf06c0235b46c014eff9c013fe58bff5ba2ebfefac3fbfecc305bfb5d74abfb105debfae9d03bfa8acb2bfa47251bf70fc91bf51f360bf28eca2bf13c3c3bf13923fbf137f2cbf0e01a1bf04239cbf017974bf0176cabef2dbfbbed149e0bec3f08dbea27654be8caca7be7f203abe748e55be591b4abe32f81abe28c8bdbe0eba12bdf690bdbdccef28bda8ed46bd6ebb2dbd4f5301bd1f2e95bd15572dbd13b5d7bd0b7850bd05419dbce0bdac
  | 6, 39 => 0xc629b438c6148bc8c6067a2fc5fd4f05c5f96a81c5f3a1ebc5dae32ac5c5d04ec5c14359c5ae27d1c59d8fbfc58d71a9c58c4e45c573d310c5440de3c4fe5c90c4f8e840c4e8c945c4c4447fc4c23f24c49b4118c48e4cd0c45cfd5dc45c8008c43c85f0c430eca3c42d99a2c424d3bcc411bb5cc4002a43c3eef815c3cb2bb1c3c018f9c3b881a3c3a1623cc39ca6d7c39c4659c3982035c38f64ccc388321ec379ec64c36dc578c364cc1dc354b186c3520e80c3331f1cc331d286c321e231c30a03dfc2edb7ccc2e99638c2dd59a7c2d5ccc6c2beb510c2a5ad2bc297fdb4c27d942fc253bf42c24dcb58c2310127c22e98dbc1d8a1fbc1c0706bc1a81ae3
  | 6, 40 => 0xcb69ebbfcb614e73cb36906ecb085902cafbb001cab5edf2cab0fa60caa5caf6ca9a53baca8d9acdca8d4ad1ca7253ffca62d503ca32b800ca23cfe3ca19ab7fca0a8616ca0578ffc9f978b5c9dd4ff1c9ced416c9c819a7c9c11a12c97fac86c93231bec91a8fe3c9173a0ac8f7c694c8dc23b1c8c8a686c8c4881ac8b2e356c8b07b0ac8a1a48bc8a130aec860c0e6c84c8004c8394b0ec825a099c81bf513c816050fc7de1e34c7bdeb82c7a87e86c7a73e8cc792327bc78d9875c784e54cc78361b8c7753a1ac7431c2cc7120abdc6caea47c6bd5984c6b0bde5c6ab529cc697ed68c6974a44c6864b47c68054d4c66132efc65e3bc7c641a22ac62b88c6
  | 6, 41 => 0xd0e7acd1d0add473d09faf79d097729ed096c0d6d08fd6c1d07a6b85d06dcf07d0662572d06359dcd03a4fa0d01646aad0106497cfd7c1b1cfbf95c6cfae8cc2cf83201ecf7c0209cf6ae6fbcf5e4fb4cf483fe4cf4603a8cf352890cf330e85cf0fe2a6cf0c6c0fcf055affcee45bfaceb04636cea5104cce9723dace7bac50ce79cfc4ce711eeace48dd48ce312345ce27f580ce2095bfce12ead5ce09ad6dcddb03facdae9421cda8ce10cd92cc51cd6aea99ccf2f78eccef7238ccece49bccea9101ccada239cc879d49cc7f6776cc66f519cc4b3e27cc49be4fcc334abecc2bbcb5cc23b95fcc0061bfcbcd5b50cbc270a3cb9054d6cb86c436cb6c9f1a
  | 6, 42 => 0xd6b801f3d6ac039ad6a5c143d6a51eefd69e3ecfd69b2d6bd6633acfd624f62fd61d6390d61abd57d612482ed60d0496d5ef20aad5a812f2d59bf09ad58bf14dd57c9320d54ad928d5261b73d4dadd67d4d83ee3d4b6fc22d4786470d462d861d462589dd41aeda8d400ad8ad3fbf2d7d3f93d46d3e3d0bcd3ad1b8ed39be04fd385d03bd3817246d38160afd36759fed3656ea1d34400b9d3410e2ed317c1d4d2e1f1e5d2cc7a6ed2ca470cd2a6f0abd29a6d2fd2784173d274fcdcd251732dd233b58ad210a628d1eae8a7d1e0722ad1d2b1ead1b17604d19a4988d194c46bd17c7a57d168fe61d15467dfd14e46a7d148be05d112e5aed111b85dd0e870cd
  | 6, 43 => 0xdca50762dc742dc5dc1c50a7dc12e697dc00339cdbfd7b5bdbcb901cdbb86cbddba894e6db828ff6db76e563db557661db52a95adb44b0fcdb25bdfcdb1eac0cdb1e72a5daf24704dab8e35ddab3ed9cdaa3e389da7da45cda64dcd5da35d672da2da639da0aa478d9c72baad9be29c8d9ba9cc0d9a9e7d7d996b3f0d99215cbd98926e3d9868d55d9790fb2d973a9b2d96648a5d956b8d6d92542f9d915230cd908fc31d8e6cec5d8e29c76d8dbfc72d8d8429ed8ca4aa9d88a3263d8892df1d87e22e5d87108c1d82afa59d8264e79d824e78cd8238df9d819cc31d81895c3d7b4b1d9d7a3bb98d799ba1fd7926f51d77e059cd73eb5f4d72e8b67d7192aac
  | 6, 44 => 0xe159b459e155f716e11bfad5e111327ae10216b2e0f01452e0eb3c65e0e98da5e0e55a56e0e4bc39e0d9af5ee0cb2df4e0cad6e8e0c2a115e0b8d978e0b0c46fe085a9bbe066f2fee05ded3de054f58ee04e48dce013b914e0092b89dfe87fa5dfe1b5b1dfda47cddfc63e4cdfc3f010dfc27c51dfc17260dfacbc7adf98eb0edf5d8e76df25e09fdf081fdadee9e517decf8dcfdecf3cf2debc2516deba7560deb895c9deb11ab9dea127fcde90cdebde8e97c4de86012dde761e3bde6db0b4de6cfa98de6ca12cde6bc455de4c7d43de40580bde1492ebddf59614ddcf9e8fddc247aedd5f1851dd555457dd45fa62dcf94277dcee3872dcd811afdcc3532e
  | 6, 45 => 0xe5d4d927e5b51139e5a12c9fe58a3592e55b6fe0e53f79bbe53aa84fe52651a8e522ae70e4ec37fee4e9efa6e4e0d786e4db95d1e4d59a81e4b851bfe4b70d21e4a97d58e49eaec6e499dd5ae477633ce4763b1fe474a46ae46ad6f7e46278cbe4532937e44bc075e43fbc1ae43b7f69e43acadce422ff39e402cf65e3fa932be3e32684e3d79b7fe3cd5045e3ca679ee3ca5d32e3b5418ae39cd8c7e38ed267e3856589e357c3fee354fd72e3502c06e3281e73e3162726e2fa3674e2f11988e2e3c9c1e2dec369e2958922e28e4154e26bc8b3e2529747e20f60d9e1f74a9ce1f4e250e1f409e6e1a1e358e16665cbe165fa9ce165df79e15d7a9be15c8089
  | 6, 46 => 0xeafe0066eaf6b407eaec6b5ceae62681eae241fdeadbf905ead87b97ead808cdead33761eab130e5ea945f45ea83ca72ea7db08aea7788faea77327aea7424e3ea609d2fea4e3efcea307b5bea291e78e9fe0c26e9e515b2e99c3b49e992d24ce97e905fe9789a86e9649d28e9448ce7e9422414e92e48b9e92e3601e92bf398e913502de8f6b14ae8f643f6e8f02dece8e2a57ce8e22827e8a2b6fae8901774e874a034e84bcee0e845c118e83107c0e8270a5be82664d4e7ff9483e7d4c664e7aaa3b2e78e1e3de7665583e74e9ff2e72eedabe72b8ac1e6f9f539e6da57cce6cb09c1e6a92132e68d7c0ce64793f9e6453d48e62e9eb6e5f2de35e5d859a1
  | 6, 47 => 0xef5c3d3cef58e96bef4fee75ef145d53ef11bf7fef112998eee35f1aeedab326eecd8010eec341b5eeb07969eeae8071eeab339fee785581ee768fabee606c96ee1f9805edd9e5efedc0d894edb7d9dded89cae9ed687ba6ed663ec5ed4ad1e5ed3fbb56ed345bf0ed319b7fed148897ecf57f65eced3cb1ece90a72ecdbd76cecdb3580ecb47806ecac94caeca366e0ec9bad2eec98aa3fec944250ec852688ec5f1d67ec17da9aec1622f5ec13f024ebfae239ebe2c7a1ebdf59c0ebd59669ebcd2c7aebb55b56eba7ae6aeb9e1ad9eb8c3b5feb763476eb68cbe4eb5d0201eb5a97f1eb558631eb4a0a6beb3c5f81eb378e15eb1cf263eb11ddc2eb0dd944
  | 6, 48 => 0xf44d4f40f439b9e0f41eaaa7f41baca4f3d2b3eff3c4a217f3c128f3f3b1e1fcf3a8b388f38beceef360be2df35f1739f357ae05f347aa24f335ee55f3190ea0f3150625f3112e13f301546ff2f6c709f2cf3093f29ab1a7f29892f4f27ba3cdf247ff3ef2417b7bf2343c40f231d3f4f204a135f1fec7f5f1f1b20af1cc7c07f1ba890df1b05e43f1a317f0f1a1bffcf18ac3a1f178dc21f12a2236f10d4568f104fc2df0f0cfa4f0e12a01f0d48251f0c63e4cf0b5a60bf0ad0c79f0aae6f2f0a9617ef0a5be46f08b0719f068f48ff05f269ef0562036f0470308f0413680f0212f29efe6f692efdd5296efc9fd27efb2ee17ef7da301ef75804cef681a4e
  | 6, 49 => 0xf8b9b7ddf8946e88f88dc4f9f87c1e06f865a882f855c4bff8183a1cf7fdc2e2f7de6724f7d36e2ff7c6b64df7b96d00f7a64590f77cbb6af776ca3ff76e9a13f74fef2bf73d58caf67f2621f67bcd92f67856fbf6708922f66e3d85f66551d3f661006cf64a9425f649929ff6371e23f6299b78f60e25e5f60c738bf5f4e7e6f5eea680f5dc4f59f5d5e6e7f5c0f517f5ad0cf3f59a7d6df5988dcdf58886f5f5634301f55f9ad7f557fc0df5369983f52e7a4af52e18d1f516aaacf513a71cf511229df50782f4f4fbaa5cf4f64ec5f4f37726f4e407bdf4cd3044f4b53acff4b145d7f48c0445f482a503f47a574bf47953ccf4733dc2f4694c5af45f2f0d
  | 6, 50 => 0xfd3d2dc0fd32a035fd1ec2b8fd0ed610fd01a14efcfbebf7fce45644fcd949d6fccebc4bfcc01616fcb53ed1fca93618fc977e80fc899ca3fc892327fc634acffc5a5639fc524f54fc211beffc15d43cfc05da32fc02cecffbf81ab7fbf2c4f2fbe3ea0cfbd4bda9fbc8269bfba9475efba43efffb8c3847fb800622fb544b32fb45c334fb3d2ed8fb375feafb2f0c33faf89022fad08916fab32b38faa2a117fa7b1144fa777ac4fa74c8c9fa70bc36fa508fe6f9fb01eaf9e34dc7f9d44598f9d39e38f9c3b4e3f9a8ad44f9a54665f99b6344f97b42e4f96c81c0f947fdfbf934ea51f90ed06ef906510ff8ee09e8f8eb81c3f8e80ab8f8d58245f8d1c666
  | 6, 51 => 0xfffd6721ffee2bbbffdb1e80ffcf74feffa7ff26ffa4542bffa41ac4ff9718f1ff5d143cff58d451ff4e9b79ff4aae71ff1a88a7fef13cfcfee47613febb7e91feb4140cfe9f932afe9815fbfe85f535fe7895aefe571760fe52aa85fe524d25fe3f4bc8fe27d322fe22114bfe0ecf02fde88f4cfdd8bdbdfdbbdf89fdaaeb18fd9636bffd80c444fd568609fd3efa71
  | 7, 0 => 0xe74b7820e6668d60df794090db9bef30d2f75e70ca438170c40542d0c3207be0c3025590baab07b0b71f4c70afb36990adf574c0a96dfe50a75aa570a7164bc0a7152040a6c80af0a3a77c00a36dea509fa75a409f7460b098a34cd095022a308f88e91089d8c4e086df8bb07e5086e07d5316f07ce1bcb07c8d1c207a1618d0712cede06c644d906a08edc0694c2350674bcee06640e8a063e63f9062c153d05dba0bf05cff7de05a32d63055450540548f5060532d2370525c6ab04fe50d30484fbb60474d6a10455f553039a82b70313d48a02975820028e4848024afa5101dfe0b301c41ae1018e690b0118105d00cfda9500a864bd0058b12f001528ba
  | 7, 1 => 0x17681054176707ad17355bf6171ec23816f028f616d1054216c4ecbb16b0bcf016a65f0416a2410f1698e87f168e4be616350495161b607615f461da15b5c675159b56a6158908d01570e10815653d6815236640149a4ea114639ae71451a0bb1425a5261420f60a141f8fdd140370d213fda56313b009e013a474e1134ffb8f12e220cf12cf697112cddfa41288b046126d3e3912095a4f11ccceba11c9fc5911bd92421194ac4611500d46114fe805114b5e2a113c00b611387630112ec5f51127b80a1117f30010ec041b10ac6f65108dfb0010694624100f03530fd1d4910f62b4080f4df9e70f3aa7360f1d01f20ed4fd100e7c3dcd0e791c2b0e78bffd
  | 7, 2 => 0x20e3b9e320dc7ec920cb0aeb20a4dc1d2076b11e2051e4972031c7b4201e283d1ff38b5d1fec7aff1fe6aabd1fca54d31f6c68931f3600981df94f411dc9b08e1daf8ff81d956b571d5c2fd41d1ff9bc1ceeaed11cce6e001c9ed4231c9b6c6a1c9476741c918d961c72531e1c6ef0421c6741301c6686f61c6068b81be0e6681bd07d241bb8628c1ba028781b5e8fd81b5c6cde1b401b731b28d2581b01564c1a939d131a5073b01a36fef51a28899f19ecd0ff19e4b4771983532119230f09191f047118e9619318bf2b1f18a064fc189eabce188c8d0c185ea0b0185bdb0b1852d9251836c62e182747ed181c66c017ec8ed517c36403178332171769b970
  | 7, 3 => 0x2c002f4b2bc960ad2baf1c552ba508042b44456f2b4228192b369ed22b32a9b92b2108b52ae3339f2ad2481e2abd24cb2a7126642a20277c29b0a1112935e746291ab76a28f2496d28df3faa28db9d7228b615bd289b69732896df9828938c3a27c003a92726dd472718a7692705d70f266de23f26604f6625c7bf3b25b376bf2539a5f9252f532324f9dce224d5ba03249ef1722469d4a12444a142242944c223f9ca8823efb98523dda35a23d778cb23ab3eec234f3cc3232f93e22310346722abddb3229a7927225a93b8224f3b572233ccc621eb576d21ae7062218a6456217f69ff217b7cd621770d2e214a8c78213b5cf42125b167211b861521125065
  | 7, 4 => 0x37cf4715376a4f69376073a13722316636fc8fb736de6b3b36d1397b36bba0ba36b24fbe366ca879363957f735d151bd359077123545db6c352d8d8e34ea9d8534d143a23429e45c33f8b6f933f67b8d33dc912933bdd48c33b2c29e33945ad232798d69327951d13276ea7c3260b7ac323671ca322c2f1a320f04dc318d0f9331828063315af5bb31292ba9311656bb30a3a25730070b532ffaf41a2fef3bb52fa75c792fa0d4092f9ee6832f9284142f4a3b542f472c512f2b22c22ee6a1a12eace8832e2cb24b2e1b0bab2e11824d2dd5e4112d8a2b0a2d8663ca2d833f682d7eac952d5d0d202d0147e32cf45da32cd48a3e2c7d73e92c51898f2c1701f5
  | 7, 5 => 0x44b0b53e44a584a4448b58424488eff64482e00b444ffcf243a70ae5437e915243660d614313322442bfc828429bb6704258c7cf423d7198423d3c4e41deef1b417a651240c8a2a240b8cdf140811af0406e7d373f21acbb3f0cf5923ef9a10a3ef2c9303e51fe3b3e43b4d13dc5aefb3da0e8c73d290aef3d101f693cfa499c3cc1254f3cc0bad23cac3b7f3c83af333c5fea2a3c26b22d3bd827d03bafb82d3b22fa393b2204c23b0e5e343add39563aba80133ab7097c3ab3f1113a9e9df13a1fbb533a046aa1397efc3739613c3b38f9f1d038d3faad38c12eb93899b8e13897bfdb388b046638880484384577a03830cd0838168c59380acf4537da3257
  | 7, 6 => 0x4fc4320d4f8c06244f7da1224ed6a6994eabf50f4e7331f84d9176274d098e084d05e0e44cfd74e84cecc0f04cba213e4caa66034ca4bd904c6a421a4c05eb664bd65d2f4bb7a8644b7565ca4b6117a74b4480574b36c4a04b3334694b1336884af79e0d4aad2e1c4aa7d1b74a227d754a117e8249f621b149ce8c7f497e8ab7496b0a7848ef7cc048d8cc2148d89101486b9cc548634b794838012c4808fac947ef23c547debef247d4af5047b7030047a798f0477294e6474dc920471ca442470ecdb246f3f1d646da15bd4691e89a466d5c54462698db4605121e45cc915f45bec02945bd00e645a12e34458db39945433271453abc134512459e44efaef6
  | 7, 7 => 0x5a93c94a5a429d3f5a24f22f59c6fbbe599f85e6594545ac591d2f5658fc5c9c58f72a6658c5e68058789f6e58039e4a57a9876c57106ce856590b9556572be556566524564e40b5562c12685604f29955ec56f355eaa36555e554dc55be63295596ed51558c79d35582580355506f10553ebd9155073dee54cc551f548e179a542d334c542a9fec53ba04c153b0cae153817aaf537a65f8530dd69552f5f8e752f0a780528b573e5273a2575271f78f525804cf51ea1f5f51e1ba9751d54e5151d2579851cea8ce51ba44bf5153590850ef751e50c02e3050b3e63f505bd77c5052b94a5047ce89501f633b500480924ff05cd84fd73ea54fd72b924fd685d4
  | 7, 8 => 0x667cc29c6658320f657a4aca655754b36553fd0e654da47864d9641d64c8a2d86438425e63e13bf263a0070f6397fc726354dce762d07d3662a89ff7623f17f6622d0e09621d063d6215c44361ef1f5f61d112ae61c76273616dfee3616990216119fd27610981d060eba853609ba710608f820d600bb61c600403e25fcded6b5fa64a485f9c6bac5f83829a5f66e6445f604e405f2bf4dd5f2844725f16df6a5f037e3e5ed434e15ec89ae05e9f12ee5e454f145d97f1e35d7b68c35d73dbe25d2da2335d2418025cda09215cd935075c876ec45c8704475c76b1175bf867955bb403f15b9966485b9002d95b87694b5b6d297d5b5ff3735aef23a75aca5d73
  | 7, 9 => 0x74bf5d5074898536747604f7743b33c77411ae4373d637ce737651ba736cfd00735640057327349572e7d7d572db844772b363237283f3eb72579b0d70c9baa87098f8c17068b0c4706563f46fffc4eb6fd5c76f6f9d17036f658ee36f43ea976ea5f1766e8c9f706e464c076e19f0676e0a48e06cef82496cdad1746cd7fb416cd1684b6c8ea2e86c7982e66c6b07056be6cd216ba70ca76b9ca6a46b78b4ba6b408f3a6b27e43d6b05862f6aefe1a56ae8dddb6ac5e76669d6d8ac69c1909169bc6b2669b9a14269adf1c269904ec969548d2468e2589968badc8d689eda76688509b667d6a2c867d19928679e3ab8676ae4a96752dea36722ad00669c50ed
  | 7, 10 => 0x828ac9e38280c95f8277192482512c7c8243cba181c999dd81975c23818cb96681556560814fd14e80939098807a9eb38032d812803070bd7f6c93bd7f18940b7f020d067edca55a7ec9c7b37e5eb0787e151cff7d7cd2857d4a419d7ca027e27c9f7e7c7c3ff2747c3f68397b9b48997b8acdea7ac9b1e87ac3e1087aade3e47aa73aa57a88c2e67a7fc4cd7a7e05787a6635da7a0b0fd079cbc2de79c469a47976ef1679757cdd7958847c790b09b478de672778b0ddf77862d689784cfa0d77e4097e77bd297e7772fc08774d12c6771e382076abcfae76a6eed2768995db7668f3307646a40276405ad276209f1275e2c01875d2427775bcbb2875253466
  | 7, 11 => 0x91625a62911f93a29100c48990ff0f8890e7a1bb90a405ea9092f7029061903f8fd39d578fa592108f98755c8f8b65ae8f6cde578f533e868f2f8aec8dbdf8cf8da3b6898d9225708d38c0c38d2939978d215ff98ce6acb38c839dfd8c29f8e18c0f8f5c8ba1dbf28b526b988b33bd8c8b2916358ae291308ac1d3288aa2abe88a47480889ae061d89ab48308991ae11897ebe3288fe7bb28884d72887d26b0c87888bea8738fb498700b65a86b129c286b039ef865fd91e865c96ba864cf5ee86453eb98633f981862a4a7b85fefde185f3954d85abe860858a7a788428a1a984135e9583cc57d58394c066836650848351b4d683324e8f832e269082b6236a
  | 7, 12 => 0x9ae041d49abb19f39aa647319a8c3ad79a6d841a9a460e429a4263479a31aaa69a28bc039971689f994e82a69916a4ca99151b4b98fac2fe98f04ae198d07cd098c509b298a20661981ed36097d0af519773fe1a9773f442976ccb679735be709705f8d296fce5c69681f92896816d65967edfc8967c8c2e965105b0961e153e9601915a95720ec9956e98329553881e9540b03395253d28952250039500b1f19499110694602690944f131593acdf8a939c8143938b73e29353153f932bd4159311a7b392fe575092aff38b92ac8b1092a93537926e1ede925aa1b3925683479244de839242763792332bdb9227ce5f91f2bc1391df64cd91cb463b9164a873
  | 7, 13 => 0xa42d3b37a3f6d802a3b74bbea39c9fa5a384cfc4a353bf27a2f843d2a2efdb3da2e78caba28908a8a27497a3a25c45d6a22d7051a2101e12a1abc75ea158caaea124eb0aa11000c9a0f473faa08e7e01a037bc70a02d2898a01eb416a00794d69ffe539c9facb8849f9effc39f3a6ec19f37c37e9f2debc79f1dec7a9f1061369f0e8e4d9ee226ed9e6a3a109e5e54599e5912e49e48f74f9e415bf89e0c3f8b9da4135f9d90b1d39d402f759d3f16bb9d3e8f329d17cb689cf7aaa49cd5fbe69ccefef49caa2fdc9ca61f269c5e759b9c216eef9bc9ea309bb1a8c09bab3d6d9b837b049b726d579b6f9ad19b5be4e89b2c44b59b291f3b9b28a1e69afa18d8
  | 7, 14 => 0xaf1c30bfaeefafd7ae7bead3ae6795aeae49084eadf473f8adcd7a96ad8c8e58ad19d481acca639aacbb4288ac8c31a1ac203c81ac04c400ab51733aab4fcc22aaf860f8aaef75c8aae7f243aaadf602aa82b041aa820f7faa6baa8baa4ad4a5aa0d300ca99668eaa9744f92a9536d8da89b90c0a87d97e2a87be044a851fff4a84a90f6a84315e6a835203fa822c918a7df078ca7de7870a7dabbdaa778c454a76199bca739f0e5a721d0d0a70aea82a6def4bea6bd7a1ca680339fa6768364a66f61baa60f2366a5b17c3ea5ae4bd4a57c6814a547ce2ea53d40c8a5295b17a508e090a4fd0c8fa4df0cb3a4b7b929a4ab5541a49191eba47ab5ffa4626ff5
  | 7, 15 => 0xbba7b7afbb969c62bb6ad0a4bb49c479bb40c648bb35131dbb06ecbaba816368ba47a138ba211f50ba1b7fddb9d8b586b9bd3b66b9afeb9fb978f1bfb95bf854b937ea91b90ea24cb8fa157bb8a2641cb85f7b3db7ee393db7b5af83b796f8c6b751cb99b749d50ab73314dcb63e8ff7b62da85bb62437aab5c053c0b5a9d5c7b59b5ed0b58cdd66b58b1f69b582c970b574c2ceb57154edb5391c76b4aeed90b48e698cb4743d2ab4432c12b4265a72b3c56455b3842a74b292ea5eb2822919b274a0a9b24eb1d4b221983fb2069b61b1eacdeab1ea9483b1b90588b1918fb0b05548c1b041fa42b03b1c5faff164d7af6a54ceaf554fcfaf470c66af3327cc
  | 7, 16 => 0xc771e024c6d9a3e1c6b0bde5c69e7be3c641a22ac61b1e54c6182072c5dd4b76c5a7cf69c58f6393c577557dc56be349c54b9becc544775fc542b189c53b428bc4d7be61c4cf2a05c455ecc7c42da429c406c3f6c3cff06dc3bd6b9dc35cbd48c2c6e57ec208815fc1f7a3afc1e7bfecc1c2345cc1a49d75c1a42aabc18fbe0fc165695cc158b17ac14046c1c12fd7fbc1009540c082312dc058724dc044bc64c011214ec00038b2bffa6a97bfd59b4cbfc91950bf7fc0f7bf714498bf60cf14bf52f044bf1a8222be5a401bbe19ea45be14a030bdf12a3abd569d44bcc7e982bc2a8e21bc0b9b99bbeed04ebbecc5edbbd376a8bbc6376dbbc3cf21bbbca07b
  | 7, 17 => 0xd462ac93d43a869fd3eac63ed3571d07d31e7132d2b65212d2a6e32cd28c47b6d27d8efbd23c9e1fd1cce4d6d1c4b200d1951823d16ca0bed0ff11b1d06fa9abd038a39ed00c3f9fd00843b7cffd51e2cf6ae6fbcf3c6e47cee27a34ce4ad0efce4a3ee5ce2cf911cd52d7cdcce6e03eccbf29a0ccbb9347cc7b4a84cc334abecc2bbcb5cc150638cbf8f118cbc7cc3acbb65389cbb0af84cb9af471cb9092a1cb7d67b5cb737e99cb69ce5ecb582623cb291fc0caeacc85ca94cb85ca8d4ad1c9f8ee7ac9f3d846c9e8e892c9dd4ff1c9adb614c93615f1c9173a0ac90b667ac8b2e356c8833829c86de1dac84d79bec7fa3757c7e9128dc7e4a5b2c7a30502
  | 7, 18 => 0xe57408a6e5159907e4ae95b3e4a7316be4952a83e46431f9e43bc7c0e4386609e430d3cfe3deb834e38f2d78e385f4c2e302c1c1e2c7fed3e2a3a791e1560784e0cb2df4e0bfa4ade0b0c46fe05b4df9e00b05d9dfe154a0dfd0a4c9dfb96348df9c374ddf74ae62df1c9f79de8ede08de4c7d43dd90b284dd8e4a38dd8d2398dd29ad5edd28cce4dd266498dcc2d6ebdcadc874dc8e32f7dc8a43c0dc565ef2dc265fd6dbe068a4dbc688f1dbb519c3db73afb5db6fd9b3d9c9159dd95402cdd8efac19d8ed43cdd8d8429ed8c624d8d825c4b2d7903dd2d775cce2d719f753d71460e3d70de742d6827ea1d631a0f4d61abd57d5fe0fffd5a5c189d4887a32
  | 7, 19 => 0xf4267359f3d8f891f3c21666f3a28d70f3835c00f3733036f3678e48f32a4c71f3270447f2e2e158f2c266d1f256a1e4f22b8cd0f204a135f1fe0360f1bd8788f15784b8f153809af0a03154f0998700f0663f31f015cc17efaec7dfefa703a7ef9b4debef7ac36bef520e25eeb4623aeea663e9ee28865dedf34286edbe5572ed7dc820ed663ec5ecdc5d87ecdbb7c8ecad07c2ecabd4caec8479b5ec6e369fec6286aeec4f0149ec027d90ebef881eebaed3bfeb9e1ad9eb01c5aeea783b0fea35fc83e9ea32a0e9d791d3e9840b59e8e13f4fe8c4691de8227d93e80c2e7fe784250ce76fe1ace757a7cbe74263fce69f6bf6e6538932e5a394ebe59d96b3
  | 7, 20 => 0xffb0169bff57afedfea5aa8cfe3c5e7afe236c5afdf0164bfdeaed64fdaefc54fd88ea39fd48ea4cfd40975efcfad091fcef1659fcecae0dfcda23b8fcc5abf9fc92a55afc61c80ffc02cecffbf99a5dfbafb367fbadfa39fbac1f95fb844ff1fafdd341fab05879fa4e432ffa2afac7f9f07f48f9b38880f97151aef96f73d3f9554771f947fdfbf92dd199f8da1b87f8d86259f8735858f8677c43f80539e8f7f33085f789ac30f7897ba2f777913cf770d9f5f7568747f6d430b7f6cea564f6a9cb55f67021e0f6693776f64cfc71f5c50b11f5679c34f543c98df5373f08f49f418ef4375bee
  | 8, 0 => 0x1c1d526b1c02e4e51b9b06e31ae554351a52295d1a44266019edd2a919e4b47719b15e68196926bf17c0281517941e371742223f17237154167ebc1d14f312d414c25be7147387c8144456111439cce41435991e140ddc3213b478a212fd05a512a036a6128177ed126ac74e11f546a611ecc40711c9fc59116ebe31116093e110dfc44d10bcd6ce10af57190f970d4b0f741bf20f1faec60ecd7e060eccb7400e62c7b30de1f81f0db3a33c0d359d660d2c2e290cd4669f0bedd9ed0b8d2fd30b8bbf6b0b0c603f0af1fed60a4a180909d69a710769545207540f080701029104be9b5d0499b2c10430991e021cff93020fff7e01c0cf2f00f26ece002f4827
  | 8, 1 => 0x3eb72f933e0800243da3a9703d9f9c853d084ce73ce83b323c79d3023c5cd0913bcc4b8e3b6b92a338f6b3ae386dc675382614fb36aa157736209e1535982e953578c84e34bd92e333c0c90033ac49493263f9b8321505a531c32ec331b30d7c315f0dca30d6b16930a33131307f0a6530452eee3002663c2fc34c442f21b87a2ee5f83b2ea7d59d2c9d909e2c33b3742aa95048292e66d928f2496d28b52a302818739c2705d70f2521fe06249d63ef2492319723d4986c23937e852358f6eb2331811322af2a8322463eaa220a9a9b212bd5321f96edc61f505e561f28e87e1f1e75001ebffca51eb180c41dbf2e791d4bffee1d42c60e1d0c61251c3bd1d8
  | 8, 2 => 0x630363cc62a89ff76288740161b0ce8d6162aa7e6013f4555f938c875f10dd595ed2ab605db7a25f5d3edab75b8a9b545a9879b35a910ab55a24f22f59bf3e1358bcfd2356cff38d56a65876562852a05619d07f55fdc57d55da7180555e780a552e066a54bb1162545907f853d94335533d435d52652dd551646639509f8ca34fd72b924fc5f4ae4f85907a4f1c75a54d2e4be94d26bb934cecc0f04c8d80f44c88dd064b5b950a4a258bc54a0c99e0497c382f4749554c470ecdb2467e6c0145d1eda1443935d24411bffa43a8d42143a4cbbe4307780a42ea7fa942a809fe417604ab40f62fdf4004728e3ff1a89f3fd89f2f3f6fb3563f643da43eca17bc
  | 8, 3 => 0x87abe5728646d6de859d96c684fccbd184d2c17584135e9583b31a7d83490ab0824ebd768128f3f38077f719807372d07f2d59fd7db0481d7c3a52057b7c8fb07b5db3c97af95d157a51c3047985c09778e4f5a277b25d0876abcfae764d3db5764401fc75a337077596bf2d74e1c74f742c1b03739f2b39737651ba720f930f71e3fb2170e422b0705ab05b6f1f7e7a6f0e63416e8f07bc6e7107e06e0cb12c6cd46e566bbf6b7e6aeac5db6a866f276a20792e6999900369904ec96874221a685bd80f67f04f8667d35725679e3ab867360e8c6722ad006689a5d1655e0be1655be55d64ede01564bb1a68644d15206438425e63ff7f4763d8096f636f1d96
  | 8, 4 => 0xb750509fb5f481dbb5e0fc76b3c7f7b0b19e29acb0316723af359018af0a244eadf62d26ad70b361ad1f9a1cac94bceea99d0106a906a98fa888922ba7de7870a7420870a61c3eeda57263d1a558841ea156df12a039bc459facb8849ee8568d9d3b975e9c6b500d9bed4a379bea8a5f9bce994c9bca85189b4c7f4299f9d8c399ca9ecb999e3acc9914f27f95a70165958aec459542aab194ffe11f94ea215094dbd1b49492ddb292a935379244de8391ffdd0791bd45d28fd39d578faa1b9f8f6f46a38f0950aa8ed4acb68dbf9f568d8425078d4f66ca8b9a7c8c8b3625d88ac1d32889d6b7918969c3558911bc2488f2ca4188c8f8608862689087ec3b48
  | 8, 5 => 0xed6973f8ed070007ed03ec8bec663512ebe13684eb406b8fea5d0618ea36d74ae9e3dfc4e72b167be62388c3e6044e4be5f93c5de4ee680be3c8fa22e1f09bdde1edd638e0b0bd65e042b81ddf47c1a2df1b03fdddf59614ddb2f137dd88a1d8dae1e332dadd5957da025fd3d80e38fad6363344d48d31c6d428db12d2784173d17c7a57cff609b7cf352890cedaf033ceb7c1d8ce904c00ce16f6e3cca5cfb7caa51a6fca62e07fca1e5d15c6dc9e7ac66c1ee5c6676fc9c52d073fc5164b1ec3827a75c3753fb4c2d474bfc11b76cfc060a091c02126d4bfa320febdb86e86bd541193bd15572dbb969c62ba322c81ba2b822db940c30cb90cbe98b8db3bf4
  | 8, 6 => 0xfeeb374ffdbbdf89fb1f0ac0fab21684faa9c538fa359d84f98cef47f69676b1f26d989ff08a2e90eecba126
  | 9, 0 => 0xf9554771ee12c54dc708d5a6c68acfd0c43bc065c02871deb40748eea4234630a0e187959437159c8ff96af677cbd18269904ec95d017f515b40b6ca4e31041e46d9577144efaef6448b58423d084ce7358f846f242a74e0196926bf17a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xca880b212806d916416425014006c82c84981801440590930300208801926040050016424c0c0028a006498100104414c93002aa126a80480a0005414424c14b2a002c84a028005550109305c03288480c80bc126416435004000b2086498000100404c93022aa000919280400424d5018c0c00000246490000000048c9202000006480c400195101643500400820246498000100414c9302a02a06480c805846510900900daa848a801202a65440590d4010aa08091928000040012324c08b26c82c84a02d115032402400
  | 1 => 0x1b20b21260a0061109008c1400ca212031828014132406302c23288681480200000003144183c8222805202001445010930500202801926040051016434c04000000000003e04d525412404e092a8202480815410123250080020a006498100051410c9300002806480c60455400123250000082a0864980000990590d301000aa801926040040012324c00002a8a88498180016400c9302a22a06480480400540c9008c000082a0064981000c914002300a02a06480c8000015412324c0a088c0040520200011400c9302
  | 2 => 0x192030046000061109008c0c00002120110280000410c92000021a0b10a6020041054048c10002a8246498000194424023050028a0b21a6020006944424c0c000302464980000190590930300034a0a1260a00514c9018c0000c021203182801513240630000034a2a1260a0065109018c0c00849aa01182801804240630300282a021260a00000c900880800a89920118100144404c930200000801924040000816434c0400010246498000104404c9302001aa8480c6060006416424c1400a0a88849818014450109303
  | 3 => 0xa221240a0051540424c140080a0864981000003244020200034a021260a0001812324c0800a028a849828019442441303000b20b212606000005442480c000020a649000000e0590930500000011924040053016424c140082a00649803741a50109405000b20b21a6020050540424c0c000021a0310080015048c9302002820b2126060000016434804000302c8498180000404c9202002a06480c6000050105324c0800a8192031810014132402302000000b21240a0000816424c0c00c2282849818001531012304
  | 4 => 0x300a2a1260a0060145424c0c002c02c84981800814340630100200821926000020504048c10008c0140918200145404c93026e8040b21280a0061509008c0c00a2a88849818001a5110d301002120100c60a0051016424c1400002888490180002059093050028a64804601090081403901400ca21201181a050d254064010000028992404004100e048c1000c220209182001455110d30100218820246080041412324c0000a002c84982801954240630300000a021240a0050505324c0800a22026498000104048c9302
  | 5 => 0x308848086060040412324c0800848a8011828014432406300003020b2126060000144434804006aa1201182801403240630000000000000120050144424c0c00c221a031808018041412304000006480c4040040504324c00008a88264981000190590d3010032a8480460a0061509018c0c00ca21a03180800580590d3016ca120100c80a0050105324c00006200c09182000004240620300000031924000016416424c140000000000040000e05909303001026a8246080006016424c1400a402c869808000605909305
  | 6 => 0xc070246080043406028c040082a02649810010c01812304002080502460800544c9010c01324082c86a0080000059092030028a0b2126060020416434c040002a12021818018443412304003108680c6020025481048c10008480c0118180140324023020000c0b21a60200104c9008c080020a8084981b558042402405000000000c2000005412324c0000000a00110000015038123040002a860246080051540424c0c00c202c84981800d54001230400308a0a1260a006010d018c0400822000918200101400c9300
  | 7 => 0x6a8828480480ad54245500901400648040318161194434024014a9026a80c80800540c9104c0800848aa01182800d54200630400004091926040005900324c0000c2a80849818010001812304000002aa1240a0000006324808008480803181801503240230200310828246080010412324c0800a2a00649800018c4141230400210010246080050141424c1400a002c86980f51804240e40500102030246080005504324c0000a2192011810010d00806301001b2030146080045041324c08006a814091820018142402303
  | 8 => 0xa21240a0042402018c0c008282464981000180590930300230010246080050416424c1400c0a1203181801450590930500000089924040060105410c1000c42020918200000414c9202000006a80c4060001504324c0000c0a1203182800812540630400034a6a126060000104324809aac2212012028010002812304000080b212606000180a048c1000a21920118000118018123040002a8480c6060035402018c1000a2992011810018142402305000140b21a6020006881048c1000c2a120118280000104c9202
  | 9 => 0xa648086000000000000008000c2888498180005048c9300001b02a82460800544c9104c09024c82c86a008004151109303001aa840246080061115204c10008682c2098080108410123040e01c0b21280ad565109009014006202c849818014051509303003008a80c6080062105410c10000d280849818018c415043040032a8680c6020062101410c10006002c849828018c454063040000a6480c60000540c9014c0000a099220981000d901812304eab188480480a0006944424c14000000c849028004142404303
  | 10 => 0xa648046000060545424c0c0020a12031818001a5250d30100210030246080065109014c0c00a0992031800001a53509305000b00b21260a0036104048c1000c22120318180180424023050012a4080c6080041016424c13b0849aa012028014c0590930300034a0a1a6020042415018c0c00a899202980701090500e405002304082460800254c4048c10000d282849818018151109303002120a00c6060000000000010008c90282182000d50081230400034a2a1a6020051141424c15baca212012028010400812304
  | 11 => 0x282648046000060109048c10008202c829820011803812304002a2648806040046016410c1000c221209182254814540640a00004050246080051541424c1400c092a09182000d540006304000820b2126060015509008c1400c422a0318200000144c9200001aa2a00460a0050544424c14000d28a8498180101048c9300003080b21a6020046055048c1000409aa031820008125412304ce1aa8480480a0041016404c112a40a1a0320080002018123040012a07024609d842414039014004aa18091820010840012304
  | 12 => 0x848084060046416214c28006a92a03182000000180a204001024a80c6140000041008808000028a869008000045006204001b0a021260a0001816204c10008682c409808000051509205001b20b10a6080000000008408000000403100801844240e30300298a2212606006114d424c0c00ac1028698080000424052030000084804406001600e048c12126c8040320280055354023050030084a086080050504324c080020a1201181801043101230400132800246080001500324c000082228031820018543406301
  | 13 => 0x80192400000014142480c00c2a1a05180801090080e305000008480c40a0050544434c0400c62120118280000000000050000c0b102614000000001840c000000064881001804340a301000000200c40600000001004080040a88869808000035402205000000000000c0000144424810000001409102000c10590930500000a02124060000000018404000002c82902001090180e30300300a6a1260a0063109018c0c000020264900001152540630a0000c2a01c608000000e04881000002122090180194424c1305
  | 14 => 0x8488040a0010544434c04000019202900001485110d3010000403014608006510d028c0400c028a869808000010509205003028498060a0065509314c0c006a90a03182000000000000300182a021260a000001504881000c0212601828000005406204003288481c6060065504018c280000210091020000042002204001aa2080460a0035455008c14008a902031850000050509205000000100c404006510d008c0400000aa0110280000000c91000031a8480c6060065109038c140000192209010000051509203
  | 15 => 0x308a4a1a6020051140434c04008498001182800c5511093030021a428046020042416314c0c004ca88869808000010404203003028481c60a005054c424c1400c0212071828014c50109305001b20b18a6080046406028c280000004031018000035406204000000100c40a0000000000000000010a09102001091500e303000000000c2040043495018c0400a2a88409820018443402301000004080c4020053416424c0c00a4a88869808019543485301002120a01c60a00000c900880000c2212621818000000812204
  | 16 => 0x21a208146020000108018810002ca8084982800410590d3010032a8498260a0036540424c14000000000000800c142402305003028680c602006050d204c04006c82c20982001944344130100308868146020000144404810004aa1a20980800000000210500290a021a6020065509104c14000000a03100000000180a201000008488240a000550d018c04008498803181800002541220400318a2a1260600000020288100020a1a03180800000180220300310a2a1a6020010540424c140040a1a20980801845050d301
  | 17 => 0x28044000052416434c04000000000005800001040620300132a021a6020010416424c1400caa1a40980800c5059093030000403014614006150d008c04000018809102001814340a30100000820044080036144424c0c00a4a8086980800004100e2040000062824408000010404881000a082c869808000005406203000000b21a4080043402028c0400a2a90869808000000806204003128680c602000001401880c00c029286980800414240230500082a210261400000050108000062a1203181800814540630a
  | 18 => 0x2080440600001414108100042a1a03180800c5354063040029aa021260a0000006008800000012a82102001152140630a0012a4080c614000000501080c000020009102001815110d301002120b18260a0045402018c280086a8a40980800004100a204000004082440800000060388100000288409020010d5108130100000030244080001854048c28000002c409020010d05406301000006a824408000010c0488100042a88869808018c50509305003288498a606000005404881000ca212209828009520406301
  | 19 => 0x32a848826060000081018810004aa1a031808019531006304000006aa08408000010c01881000ca21a429808018d42402305000040a01c60a0020495018c0400a0a90869808019543441301002120b0826060036544424c0c00c2a1262181800850590d30100310a0a1a602006210d008c04008c82c829850000005909204002b240a1a60200001142048100000200051020000025406204001b20100c60a0042416104c1400c421a209808000032404200000006200c4080021540434c0400a2a88409850000045481204
  | 20 => 0x100c4140000016204828000000020881000000000610500000a210241400000060288280000000010800000005885204000004a8824080000085018828000021a011008000000109103000008a80c4140000081018828000012a03105000000010d10100000a221a4080051540434c0400ca21a4098080189434023010029a0b21260a000004104881000c2a1207181800815150d3010028aa6212606000010001881000a6a8884981801190584130a000002a00440a0043481018c04000002c821020000005901204
  | 21 => 0x2080c40800000020388140000004051050000020441204000006080440a000000001040c000029a84902800005250d201000000000a2060000016214828000002a03105000004240e20300000a6212406000010931480c000008205102000005210d201000000008220a00001452048100000212071028000010406201000008280c414000014c42481400002080310500000000411030000000004206000010930481400000a807102000005050d201000004088240200000c00088140000000848828000021402201
  | 22 => 0x40a1a402000005403880c000002807102800000000a104000008690a4020000145204804000002a0310080000424c420300000869024020000109300814000010a01105000000001210400000000042080000000038410000021a20900800000004010500000a6a1240600000c401880c00000a809105000000180e203000006280c4080000002028804000010a031020000005841204000000b18a4080000000000028000002c409008000010402205000006280c4060000041028804000000c09105000000584120a
  | 23 => 0x102202000000030041400000000108500000000c110500000000822020000000310410000000062881800000010410a00000000822140000000204410000000005085000000010510a000000010a2080000000204428000000020882000000000610a000004a80c4020000016414828000028a40905000005108120100000208144140000016304814000021a051008000000006104000004a8824140000000010400000008203105000002044120a000000000a2000000140434804000010a031008000021402204
  | 24 => 0x2101000000010a202000000003840c000000005080800000000e105000000018a2080000000048428000000062081800000008510a
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xc0f00c030440a040100240203c0603c0e0340c02c0701c0a024030200701804010050100300801
  | 4, 1 => 0x281e020150101d0741c06c090240603c00068130640a0601701c020580701801018150481404c12
  | 4, 2 => 0x7c040541f02c240080f06c0f06c1f08c0d0241f0000000c0803c2201c1f0882101004004150801f
  | 4, 3 => 0x34030181003c0f0a0180180909c0601c1f008130982200c0800c0803c0301c070280a0440f04c25
  | 4, 4 => 0x1c2e03c2d0601e060070181501c1301c19008090080d024130182c0102b044110182a03c130a403
  | 4, 5 => 0x803024320c4070c01300c04018150281f0740a024040341507c020bc0f03c1f0380f0181902809
  | 4, 6 => 0x90190d80403c13088090d41f04c0300c0600422054040080d028130240301003040280d0130cc26
  | 4, 7 => 0x1c3900007064060641505438024090601f0103701c060100a04c2f0280f00c030240601c2800c28
  | 4, 8 => 0x401f01c1f0bc2f03c0104c1b0e80f0540f04c2600c0407407
  | 5, 0 => 0x144431404c13c381384d1304b1202d0700d12849120471180b0404511043108411003f0f83d0f03b
  | 5, 1 => 0x103e178591645d1705b0b05a164280b0580a00c15c5615455150420a0310dc53044021481b0dc2d
  | 5, 2 => 0x1b0091706b0b4540246a1a4671a0670b01b0f847164661702c1940a164591906317c04188611805f
  | 5, 3 => 0x1380d0340d1e04e1dc2d1d82c044751840111c6a1d04d104731c86d0684c034041c4151c06f1b86d
  | 5, 4 => 0x18c861ec8507408210282007720c1c2085e2040d2007f1f87d0707a1f07b15842128560b07a1b079
  | 5, 5 => 0x24c921946c00c581b091240881484723c6c1b8482388b2348c1648b1a4420dc1b228892205516087
  | 5, 6 => 0x3c36188562549b268652349925422100671642f184981dc972581b0dc542546c1840e2506b0a041
  | 5, 7 => 0x10c851402b03050290220b042068a328894284222809f030310d89e1ec9e2740d0304e02c9b1949c
  | 5, 8 => 0x2b0470b43d06c562a82d2ac431842806caa0881b088222501f2a4a81040b034a70e884074a629447
  | 5, 9 => 0x100472e46c170652e0b72d8062d46c0fc1121825120b3210b42ccb22c41a2c0691f8af2b81a2b454
  | 5, 10 => 0x18cbf2d4be150bd124410205e1146f2f0951246f12c452485027cbb0fc47004ba1847b1a4470d436
  | 5, 11 => 0x14095030092981a3141d02c680b4c40dcc30444600847030a606c11008c21701b128c1278431bcc0
  | 5, 12 => 0x164610b00e04c1b0dcca0f0c92b49317877320b91dc59018c7214851645c0683831802128281bc6d
  | 5, 13 => 0x338380301c104b01982d0bc2b2dc0d334bc0343e0b4cc0b0090d4592545c068cb0b07d164251585e
  | 5, 14 => 0xa07e348280b0bc3447d0947d004a00e0d00447e0945403447124371847710c860c41533c7b0e051
  | 5, 15 => 0x2a4b01b08a074a01b0880340b1445211c35020420704b008d42d80b1a84b1bc4a34c0d340432b42c
  | 5, 16 => 0xb00b3642f0b4853604035c773584306c62354b01b84b2141b0e06a2501b1609f0ac4d02c6525065
  | 5, 17 => 0xdce10708d0540d120e037c41378dd3702c0d8db0446610c281504e0a8c6140953440d3687d1744d
  | 5, 18 => 0x33c062e0e72d8850b46f0444a1881111ce6394e40304e07051008e3074480bce2004ad0240c100ca
  | 5, 19 => 0x158561642f1840810ca0214470e8082e45802c251705e1f48811c3f3a0ce11c6c0940c170b81b05c
  | 5, 20 => 0x3ac093a892360683400c2f0981a01c2745012c251280d094411d077354372b4431dce90fc4b1089e
  | 5, 21 => 0xe89f3284a3bcca00894044b61d46d130060e8943b86d1f8513b4d80a06c120ec0246f2c03b1ec09
  | 5, 22 => 0x70a83d0f303009144021dc713c825150f11981c10841164f01f009164ca1882d2e4c81380c04802
  | 5, 23 => 0x402c3e01b0947e2c0772c0252981d3dc0d0bc50278552787b3d8130340d3d45d11c86158410749e
  | 5, 24 => 0x3e8f91646d3c01c1b45903067188022146a0082d0fc1a044421bc2f03048178770940e0242c02c85
  | 5, 25 => 0x27c593f82d19c4306c131a8ad02cfa0b40d1a428194fd37c1d1a048100dc3f085254ea028fb298d8
  | 5, 26 => 0x3dc613b8a64106640c280a8510b4280a9021a863404ad0b4a60bc51400773fc662002f140470246c
  | 5, 27 => 0x3c04d0687e0344722c77034903941d11c65034e541c350444a37c66151061848120cca034ca41461
  | 5, 28 => 0x1782b030cf4284d1086a089090682633c880bc4b4202d3f4371bc6c148362b0b60d81d0083d0249f
  | 5, 29 => 0x19c484350c17037208690705c3dca50bd0b0708319c0d41c251f80d034480e08d094493004219859
  | 5, 30 => 0x2511035052b40c1846110440144b72b5100944c2409e074590b50f2b42d0750e1b84807456024ca
  | 5, 31 => 0xb0f23f47b044223c8750387c0e113448901f0401381d220413c0091f466150663605e1bcd811c1c
  | 5, 32 => 0x140553d855360473d840220841b46602c4714488458372509c4546811d050e07e191144307f398a6
  | 5, 33 => 0x8661fd17170471083f1a86f2ccf03dc5e150251306f2146c254b00f4593c0b0140582a07a0e056
  | 5, 34 => 0x4781d1284e47495104b0470f046c634681c028931fc84029050dc0b1a519025180746711ca60fc67
  | 5, 35 => 0x1e8063dc8644477024c21306547894150371a8551049007080038800304e19c40164852401b00859
  | 5, 36 => 0x47c471709e06cca450aa2546724c0d130664282f2b4681983f1b049124651202c088253dc4d0b454
  | 5, 37 => 0x214490d826068630bc262482f3f4371dcfd0dd200345c1989e1641b3c058199023c00d070b9034a0
  | 5, 38 => 0x3602202c2d2f90e1640d104774847a11c0935868434430346c30043214c000854170110743147443
  | 5, 39 => 0xd4021502d19877198831701d488701042c1080d100512cc22250cf0189d280ad0b42d0b50e47436
  | 5, 40 => 0x1ec6b1a45e28809414944143c094b6490950b46c150d1178020889f12c221792311ccf068b916069
  | 5, 41 => 0x111141bc2f2203b074de24c700240e3c00c424952d8f0498410d8ad29c2c0700b074a0494951291d
  | 5, 42 => 0x4a03712c590b1210dc3e17127044151bc04144472bc954805c170481bc4b1704e0882b1bcb00f4e9
  | 5, 43 => 0x2501333c590e05d4b41d02c0d4b04a074bf02c1b128400306a0dc4b0792b0b0a6254b21b12a4a431
  | 5, 44 => 0x26c650dd2f12c251dc37184d1280dd3280e1dc9011c77030674b8591d40c19cca02c590741a15009
  | 5, 45 => 0x158011592d4c49d138514841c340730402c3d47a2d8384c0590544a160a70247a1b4b90246518c3a
  | 5, 46 => 0x128281b0751f83811c9e1981c0d92d1981f11cb2100ca11d14208ca4501d06c9216069088a813838
  | 5, 47 => 0xb47b27cc64c5341b0431bc0c2203613533220a21b06f2e85619068138614c8c306c58170ad0f450
  | 5, 48 => 0x474220e0222dc1a02cb01d4a802c622341b02c0d0f4094dc402c06c234651b0fc4d9350880d0dc1b
  | 5, 49 => 0x11c3f150250b42d2349f4e86d48c0b4380d4e8904e4400b50330c6f07c853591d214684e0221d441
  | 5, 50 => 0x4fd3e1406f2493d1713c22022278251242506c6e178774ec0d0343d1dc362ec6c0dca033c2d3289f
  | 5, 51 => 0x5043b1f94450d422509f0ec3f0fc1d298025040c0304211ce40940c069401d4cf21495254932f03a
  | 5, 52 => 0x4c740dd48138e91646f16547044591f84718811128410387b11c66188961288d06c4029d4615145
  | 5, 53 => 0x530cf0254b0254a0b402254110d46f30cb00bd2b1b0621000b524020300b144f0274091306e03441
  | 5, 54 => 0x24433414e06c591dca7328491085812c6c048590dd0e0e14d32877100ca1643606c04130950446a
  | 5, 55 => 0x704c551532506a3015210c352b8ce204a42c090545500e8be070ad0dd3b0bc93094101643a29d4f
  | 5, 56 => 0xa0380fc1b3602b2e40b1f8612700d10c070a0151b0374384e0a06c1dc1f0744e034591f8f139555
  | 5, 57 => 0x210690b46555ca40242d070c32884c28459030380fc0d030ca2d81c5583706c64520020f0851901b
  | 5, 58 => 0xf8ac1782f1240202c111643526c610b5591d44c1d425068111d4470b5581988d254a80740d29865
  | 5, 59 => 0x394520300d0942b56c35298ad06d0322c94004e51b00b1081c11c9506c091415a1dc482c043054b9
  | 5, 60 => 0x1a043504561195d2540c2e8610e81a2b46106d3f0755c0d53f068610f42f3082203066154220dc54
  | 5, 61 => 0x24e503441044021d53f128400dc9457c641dc282ec810684919c51030a61300211c400d95e008ac
  | 5, 62 => 0x42c09200942981a071642c09012cd758cee0440d0e1625842f0442f0b155120090089f5800d23402
  | 5, 63 => 0x2c28280be578582982c2f8bc0956815825360612782f59d0936054034632145c0446d0e96659466
  | 5, 64 => 0x1a01d0445e12c0b1656b2c8365a8515a4920341c298884385c33c42184930681d1545c1089507441
  | 5, 65 => 0x2e43f3603706d6d248c349088104020f08506c3752067298020f09e1440a070405b0282ec1f0688d
  | 5, 66 => 0x17100388b90b03618c2d5c0b01003d3288804c2d158660e8801856f3780d10c2c5b8412bc0229811
  | 5, 67 => 0x2bc9e1282d06c640882f14572124ad0bc921240c10425140ca200861a43e5c42d0342556c3a0b41b
  | 5, 68 => 0x1b0695d04002c5031822254360684c2541b138622d40b1dc1b0d8f71bc2d394665ccbb3942d0bc1b
  | 5, 69 => 0x11c591613d104a62b4524b4fc0fc80044ad108110acf010c3d088ca104381f8882f9751483f10c52
  | 5, 70 => 0x205c2052d3281b5dc815d93a214382b8e5100a611c920d8470d8581344e11c3632c1c3f45c0b047
  | 5, 71 => 0x2d809328481f4b60dc6600809134362502500913030631700d5087b414670e05e0dc491502d0f0ad
  | 5, 72 => 0x24c0d34c0d1f8110384058c4a0dc111985c024095dca01381d5e47b0882d0b0b51504a024d55e048
  | 5, 73 => 0xe81c2784d1bc0c4b4682dc380344c191201586c02c10424422c01f008584241b0e06d02d7a1dc5e
  | 5, 74 => 0x2c92d2b41d0543713885028c32c8d52882c11ca51641d1010e2dc0c4382c1585517048288591545c
  | 5, 75 => 0x2005e17c04124be008e319c22008920b0b92446729c470a17d30d7c2e57b004ca2c0f01546622025
  | 5, 76 => 0x600852182d3286f0ad7f2180d070093907e1311e2346a19c4b3e8360242c1b0b92c0805f8592984a
  | 5, 77 => 0x18cf70dc5c1e83d140f70a077034412180d130884783f0bc1f1b85133d811501d2e5290f4883284e
  | 5, 78 => 0x11cf01b4ca2e440328cf6106a089832344c1706d1f8ad2982d02d19198d702c6f2006c195822541d
  | 5, 79 => 0xe8a80741d10ce532858284413940b250c33f41c1b00e254fd61c353f04b619853f0f022d1d18459
  | 5, 80 => 0x1980d1b8a60345c6202510ced14059280b90393133c2d27c1c03043030592942d234971485926c65
  | 5, 81 => 0xa04022009255892546f1702b0f8d80886819c1b088aa11c281b069088be464ca10c3e1985e32837
  | 5, 82 => 0xdc774ec431dcad1446c1b04029cd82205632884184944b44c0340c2784a0dc2d2cd726284a
  | 6, 0 => 0x2a047171922e84720c0d2450e158474406f6440d03590438622485d1a98f2a18e63463630e333d8b
  | 6, 1 => 0x6759c0340c2b59b1a41d1759a128546640c2418b175984c5972a05c2e9960719511d8b651932e847
  | 6, 2 => 0x34771745c030911b4d86881a378476847e44c6d36091244de171a02885d67c4627c7f6786a450ad
  | 6, 3 => 0x6645d3a4936398c6a05c69da5158d8298686984a18c4e02cb06945d16091128633610e6910e171a3
  | 6, 4 => 0x4507f6b04a4c5ab070474a5aa1b48327c0b214472446d6a8ba171a91285c684a82cc4a170e91d45c
  | 6, 5 => 0x5414311c426cd9f189b202c91035b12a1b020c3a0758b0e8a662c2c2b03f031af62dae0b06a6b457
  | 6, 6 => 0x35c0b11c7f145b81700b66495074634185c6dc0b6d06d361b63dc836d5b411c0c1746d02c773600d
  | 6, 7 => 0x6fc0d1fc912e9be2449f100a84506a664476f4832e9a76a10e1a9a66f00b6ac5418dbb2e86f6e9b9
  | 6, 8 => 0x4044a175c33f4b31d4d811c4b241c218c0d0f80b44dc129875700f011c834f8911a1bf2444720c6a
  | 6, 9 => 0x718582a091358ba0345c1b44a2440b18cb002dc56a999361a12e40b2a0832950e1a04a174a81fdc4
  | 6, 10 => 0xe9ab54ccf11c5c24c4c031be728741b5ab2a1c962c83160431d46d2e9c62e9c811c7b6f80d71c54
  | 6, 11 => 0x740a82551473da7361ce20ca820c47438831d45c735cc1284b174a81d5c21284a6ad9f6ddcb11d19
  | 6, 12 => 0x754541ddd474dab745d218c831a8ad40dd16846a5250324506171942a1b520da11a0ba0d57218dbb
  | 6, 13 => 0x764912904c071d865550035d72e8ba6c19518c681d44b18cba170ba6acba758427000d128837003a
  | 6, 14 => 0x76dc9109b01bc941bc3a1a98b4380d7685c1a80d6f86a244e91b40c1445c3600c665bb71d992818b
  | 6, 15 => 0x6fc68129d1751df1709e6ec5d3605d245c1779b57205c7747511c5d62ddc6ac682440b6505c6ec6d
  | 6, 16 => 0x44069134632e8ba2cc472e85c245e2170b30345c1703f784a8479ab68068739e0128751706303091
  | 6, 17 => 0x40078245e444c926c86d654776940b2700c20c3e710420b09178c0d0b04e290ba1fd145407475072
  | 6, 18 => 0x2e86a78c6a18db56a8cb79dbe174d818c2c1b5182e8632985c1b5e602c7a138d8035e502c0d2440d
  | 6, 19 => 0x171eb62db502c1a11d94171ea361e311de924469039c1240b9651c11a80b7a1d402d9916cb303075
  | 6, 20 => 0x664917104e174ba128b37c058245ef6e8d87b80c1705c1a89c0303a1adbb1a06a4518b2e8477b5ec
  | 6, 21 => 0x44dab40c6d700a818c9f2e8c22a06a6358b1b45d171ab6ec0b221f11b5be67c93328a82440b20c7f
  | 6, 22 => 0x6d5ab1b46311c1a034637c9b17747f1fc5673cb318447129bb11c832a04a03491030221a84770091
  | 6, 23 => 0x6d4917bdf52a0a82449f7d0b520df311cba6d52b2a1b57204a150836d46d211be6c03a361c174dba
  | 6, 24 => 0x235f72e98b45196175f6170ba1706312c836f9a56c05c650a6650b3128611ec6d7d49120c4a795f4
  | 6, 25 => 0x2e86f2e82d171ab6d514174831bdc112847175b56ed316ac5c0704d711c712dab1298e6adf8789c1
  | 6, 26 => 0x7115411c0d7d0a82e8ba7edbb245c84505c175fa245dc6f86d45091700d87703a721f911cba07483
  | 6, 27 => 0x4100d02c5c0e1ab361ee12c3a159907f86120c0e1a18f7f40c6d47b1fdfc7c87f108912e9f520c0c
  | 6, 28 => 0x685d1452031018b2460220c0d0f49303601800a82e88d1d44a18d992e8a81a0cf7fc0c11cba20de2
  | 6, 29 => 0x361e513c476ac75378ba171fd81cd68185c711b538e052b5e22443a6860434c83184a811c0c2458d
  | 6, 30 => 0x7bc635b5c1281137a194034917044a82de87605c02ca87040b2988320c0c82a092447f2a13e8201d
  | 6, 31 => 0xe9c811c0c2460d1a9b5165f862c1b361bb6ac836406a360831a8912a06c1746a0303811d141aa0c
  | 6, 32 => 0x634b0170630d98d1a8541718b840cb6eca86606a0b0cb68a0f245ab361991720e2cc0b0d4a8158d8
  | 6, 33 => 0x8484711c0b2446811c3a6d48302c756398c2a1ba44c471fdc4244e41a86a844406380c0e84236043
  | 6, 34 => 0x172146da132a06811cd87041d2e83a11d2918ca62458b2149102c6a6ac1c030686a8911fdb070047
  | 6, 35 => 0x7212910e16214362e4681a9b511c912145c362156fc0c6ac632a19f69de51a8472ce0b2e9e50fcba
  | 6, 36 => 0x18db0129ab1b4922e9bb665bb2e8a44685c1fc0d540910fdc41a8471285c1f86a34cba7104a2446a
  | 6, 37 => 0x361b9868587b9be20da71446d67c5c43a196adbb174a0451001ed991fc6311d14862173610025106
  | 6, 38 => 0x20c470361d02c85445b17005c2e80d0340b245c81761c32d8e438d8631b66f0a87fca17211486d97
  | 6, 39 => 0x1b4ba0740c6ac0b1a453030d862c3f244a80fc8d4c4541289d071ab1a04a6ec471a04720dab4a463
  | 6, 40 => 0x11db5095ab1a0ba8821f360a834c8336042038d31700c2e99f0307b1b46d1b5f51746d3606d7d21e
  | 6, 41 => 0x45ef175af031a61fc478884720c6f20e211b4a80d5be1b5bc11e0b0e85e6e451244e42bc6d1dda5
  | 6, 42 => 0x1185c7354603463170b720c91450f91505c7e514170471290e644ba7105c2ccd888c8311c3e6a1c0
  | 6, 43 => 0x11dfe0300b898a87200d0300c1ec752b41a44c913604c20e252cd950350e1d58b648a88905d70483
  | 6, 44 => 0x1d5ff20dab1b49120c3d175ab170750e22889c4a02ccb685bb1de0f718a618cb010a0f701c82c00d
  | 6, 45 => 0x8b00c761a82445e11c5d8ad9411cba174681383e20c2c6e9ba2445c880e4360a88a98b390a611e29
  | 6, 46 => 0x2dc5c245006b22d074632e8ba1740c11c742e88320c9111d1e1c80d1089168623030e520d0e1d45d
  | 6, 47 => 0x1a9e762cb344c470f8743604c8ca311c8478c1946d4916fdb52446a2a22f245e06cc5418e2e1bd53
  | 6, 48 => 0x8cda11fca81286d1f04a664b31704a7206d41c5c6ac7520c68034832205c1a80d18db032c9171047
  | 6, 49 => 0x2e371a9b62e85d2a06311cd61a85c0d8750fc90171bf8d9bb2ea090347f554696d6351787c8d22e
  | 6, 50 => 0x33c751d0471386d2a0ba1c89102c682e86a11c473600e360d8284ba7444d034a1171c1244a577c7f
  | 6, 51 => 0x84c7f0305c1fc0b32c9202c6d245be290a825a004519f18d5044c911d5df1a84720db06f8908e0d8
  | 6, 52 => 0x1fd948ec0d361ff8c85c6d63b069ab2140b6d4d88e863161ab2a0836ac478e45c82dab1b4a82e85c
  | 6, 53 => 0x31c40263d0304a4385c2cde144c4a438907ca3c170ba2a091188b711c426ee226ec682e847175a7
  | 6, 54 => 0x30461d4d81bca811c8311891034751285c43ce92a05d18c84170636ae37244632e85c700691fa3e
  | 6, 55 => 0x2c0801385d8621d18cb0214a4244687f6222445d5505862c4a6f80b1b46d6ac0b248a88fda71d451
  | 6, 56 => 0x2ddb7fe2a1285c2e5c07fdbb11c4d6ec4a1d5c06f8914003f2ccba2444a8c8b724447360931d597
  | 6, 57 => 0x2340d6f8837c8a81fcd827c5e1445d4505c069be1fc2c9042c6a9ab6ec0b12a40710ba18c7c0fe2a
  | 6, 58 => 0x1a8475a5b50f8a820cba18c4d82c6320c5c20d00439003606d0b00c360a61700c11c83035141a047
  | 6, 59 => 0x6847c1b5aa2cc681fe451a0912205d17068222446ac47284d82ce432ce42129ee6ec5d246190345c
  | 6, 60 => 0x7085c9205c0304a280a86a00d8304144da6034916890030e4720c75919b02e8d84787c2cca8439ab
  | 6, 61 => 0x2e8479364c6f90e0d45d1dc660343a0364b9299720cca2a18b11e4918c47700a820c5c1284b1a85d
  | 6, 62 => 0x6f8ba2445c20cd8789a12340d4f8912a0751a847088ba1707593c4a1d64e1a90311cba6e1c42a075
  | 6, 63 => 0x86863761c802cba1051320c6d20c542a18b074d832d1e92e281d6516ed1418c0b0318d9405c03083
  | 6, 64 => 0x20e527618b244911dc477f4630340b44c6a2507f8c8d8801141b4a21723b038467000d1700b8ec6d
  | 6, 65 => 0x1d4a84d5ab20db50ddd103199245b094df4030b36f86d1a85c174b32a0a01b4d811dab6844a12883
  | 6, 66 => 0x6e4a677c2c6ecac0fc911285c1a85c6d4ba02d8b7219f6ac4302e540345c1bdb1665bb245da1bc6a
  | 6, 67 => 0x4505c244632a0d81dcd32ce5620cb37200e82c423600b1344c361b066468686551a8636f01d1a05d
  | 6, 68 => 0x864ba2e8a818dee0308320c6a18def244911740b248681547518c5c02e094380b035db8f4470f4b9
  | 6, 69 => 0x19cd82a05c188b96c0d81746a82c686f83578c471fc9118ca611c5832dab11dbb1285d7000c2a257
  | 6, 70 => 0x705ab171006edb52e8b903100958a67f9b52c06320cd8030ba43883720686847f4380b7b0902e5a1
  | 6, 71 => 0x30e36889120c5c361a16c06a965bb1606c2505c7105d6ec6d20c6d6ac5c6544710c3a2ce5863854
  | 6, 72 => 0x6845d11c682cc836ae0011c4a6ec5c4e1b07011412841170d84f8911aa5a390932bc0b1745c1fc91
  | 6, 73 => 0x6ec3a4a46318c917106a02e5c1a8ba11c0d2ea5b1a90e036326ac69771910b062035f1295e211de0
  | 6, 74 => 0x1b47520dad819e12445c1fd1420c751fc7527d9f2d46a9746a170681286a02de203091245e215077
  | 6, 75 => 0x62e00450942e86d6d45c0fe00171141086f6ad8b1fcd82ea19255292988373c8532c473605d9786d
  | 6, 76 => 0x451f41a96e18c637005c0340d775137009111c0d1703697c47139a12e88312868686190e00c25047
  | 6, 77 => 0x2e616c40b6705c1a18b20db198131769e86c594245af769d45203a451133607b62df520c6a6d4cb
  | 6, 78 => 0x2e83d84e6502c75991b5244472446d25483108a873c4b44c633619470a632a0b3989b044c0d7885c
  | 6, 79 => 0x34915390e93dab2a00d9987517483700ba2a0d820c5c0e8900e9bb178380345c1dd139900b20c63
  | 6, 80 => 0x9a1c802c9c11ca86ee1a2e9b5170832445c8245c11c470fdfd711b868dc06e4ba4399443a6767de1
  | 6, 81 => 0x11c91571ab648a00a1139a8771a8833606811c4724d142a2691a0ba82e358b9b52a1c462c6d67c5d
  | 6, 82 => 0x1948820e6e245bf7858b6add19507f1b4756ec5d685007f99420cd84026d361fe44cd89b18b6c26b
  | 6, 83 => 0x1285c77e6f7b05c2445e701ab9690e1f9b5030631b4a5840a81707f8645d034d81a85c11c631d4ba
  | 6, 84 => 0x94c752458b1b45d2ea717003a255ab11cd81dc636ac422c1b52e8911280d18c47360a89c18f17091
  | 6, 85 => 0x175b278c5c9d1fd11cba1fdbb665a120ca69cc5d774911f84782c0b244a69c8ad171b0450c217619
  | 6, 86 => 0x171970750e134ba171971707f574956b4b91d0837b1312e8729d41c78c4711d0e6ed909906163dab
  | 6, 87 => 0x69c6a7744744c7e245dd03436270471700d704367d67825277172767045c1718b11cba2e99917068
  | 6, 88 => 0x9e85c245e27708362d2917595555b5451e29e4562144720c6d1c9bf79c5d244a8170632458b1a863
  | 6, 89 => 0x8c9dd9f40d0345d244ba02c471767c84dbe991b62ea1365e6432cba359ab361139ec750fe4e03490
  | 6, 90 => 0x439b920cd8074517845620dd8640612a05c02d8f170cf1fdbb20c6d3626744c633604a034917100c
  | 6, 91 => 0x5603a2a09c6e0ba11c9c171c4930d82e98b11da8a044720c47a009120c6d698479fdbc11c470367e
  | 6, 92 => 0x188d8170a84783e44c0c174591b683379be2a0838f4912e8404506a308ad451a20303891a1a20e82
  | 6, 93 => 0xa126e18dbf93c5c63df520e091b40c6946a1fdf46ac471b4d81fde81050e1745c5205c7100220d92
  | 6, 94 => 0x1a0471b47b1b4910300c1080b2c0ba1290082dab1a054401aa3a4564ac689b8636fd901846d1ec6a
  | 6, 95 => 0x1d447360b01d4836643d02c7e2c25220e850bc631048344e4b0e0837bc68438632218b6f9b00310e
  | 6, 96 => 0x6f99a1b4ba255be170c22441d2e9b41728a6ac75308475cc474505c1d689a20a8a1e0b1a2862445d
  | 6, 97 => 0x1aa04105bf171bc0d9a16edc86e47511c91129b51d4401b5802468b825ab6ac0e7f40b1b46311c3f
  | 6, 98 => 0x1299227dbb104a46999f244912e9500fdc01a863244d811c91479c043a8c20c4777dc011c4c43843
  | 6, 99 => 0x171ab0345c1340b1705d0d40b1b43a20c8332c6d2b9941345c171e512a5518ccb070a8248916eccf
  | 6, 100 => 0x134de6ac91100d844c0d6ec0d176561286a18dc23605c2e847285b511c916840c6f9b032e427180c
  | 6, 101 => 0x2e8d68f45d0747f1a0ba3580c24469650a0174750e8ba811bb0fe106c0541d09d02dbba3a8d1c94f
  | 6, 102 => 0x360cf6f047700ba20c7f1dc5d1700b360421a00c92cb32a00e6ad140300b1fa8f8300b9c8d613513
  | 6, 103 => 0x3186a12903
  | 7, 0 => 0x6c192a6e9a819c4a653ea6297711b8a5296a41c4a55eb2e9b6a52936d9926aa92a4619a41c44fa06
  | 7, 1 => 0x666a36d5928a1b56d69393913a8a946fa0b6d80ca864da829ca5146751aa6be49a7e10a7a9d64a9c
  | 7, 2 => 0x7524d7020c711c4a4e06ab9ee4faada52aca66aba96a8aaaa9a7e7ea42a86faa7a86a17bea6a96a4
  | 7, 3 => 0x4fa4ea9da16fa9ca46a1a52b1ac1f0ac19ca86906e2a1a429a2ea9d710d8648a8abeaf32e9367219
  | 7, 4 => 0x646199faa9a869f44eb5a9cb76d69ca4dd41feb4a7aa1acdeb32e49176b2a51b6ab6a96beaaa4206
  | 7, 5 => 0xae6afa86a1a7aa12a1b6ae13e6d45ca9c5da42a532e90a529a32dabadc836da94a529e82eb6a86ab
  | 7, 6 => 0xa99aaa4e9ca4c8343aa5a859220eb4a94d8685136c07fa5290a8690a569a2ea94a4695aea682ea9f
  | 7, 7 => 0xb00d832e90a5263361d46d59218db5a4e06aa6bf8a1b86ac6d6d6be6da638a2bdad9d4652bcaeeb5
  | 7, 8 => 0x649ee711eba5063a406ab0daa701afabe9e11d914fac2aa693b0513925c4af6496aa1984063a4daa
  | 7, 9 => 0xaa6286d6c76d4637529cb02949a1f0b1ac1a869232dc47aec5721b6b129d7c228a4dc5a42aea49c4
  | 7, 10 => 0xa4a7e6d6c97c5bb7c1c0b32936d6a1711c4722908a2cba49f06469eb2aa7b2694b05aaaf610b20d8
  | 7, 11 => 0x8187f6e1b6b3c0b8a1f0b3acd6c9d46a9b2649d4a50a5a86a77aea17123db1e0698e63a76936d610
  | 7, 12 => 0x2a05dac8cb9385d62c916dabaa96909f9b86d6a16a9d4b04cba42b11b5b544e4e1b6a16c2a1a76d0
  | 7, 13 => 0x6e083a49ee649eb6d69c7c1b5b4a10a527eb3eb94fab832ea1b05d4b3692a5263b45b59267ea85b6
  | 7, 14 => 0xa429da404a925b5842bba92d6a8ad5711aa6aa9aa414632dc4712b2abaa62a1b662d92246d4b4db6
  | 7, 15 => 0xa520b866907129a712c62e9b6176926d606a7192a95ee6ca947c2cab36d7a529464a4d6c29c6c29c
  | 7, 16 => 0x9fa947c5b2176c79f9b6aa2cd361c8ae5eba8694aa6d56e210a699c2940d6c1b8b62b893a9493a9d
  | 7, 17 => 0xa70cb246996eea9b19d4939c893619841af93aa7938a5a52639269264a9382ed9649b6b3063a7475
  | 7, 18 => 0x864a8a499cb6db87adaa841b66aaa851992a8ad56724971146a7d13ad4cb8664e741b67c69e8a2da
  | 7, 19 => 0x6d9b62a2a4175b8b72b50ea9eb5ecea4ed76c113abccb6c2a9aa2be8429a4f8cbae91332ea1a41b6
  | 7, 20 => 0xb7ec5a50631aa937c29da71b5b5883aaab8a7eb8a86a8b79b06e2106e2dd925c4360ba712a12e83a
  | 7, 21 => 0x32e99b04d87c290a71af18e49a86d18a2936724ea4e99aa1eb6486db81917be9484194752106e1aa
  | 7, 22 => 0x82ee41b5f0a9ea1b8ea1aa26364aa8a4aa745249af694b89aaa8690a861981847a52ba9fae16d592
  | 7, 23 => 0xa4acea92a1246a21b59c752948b2496d9b8842a9b98cbae6c1b99aab96636da9fa64cb68693672a7
  | 7, 24 => 0x711c4a52bd7106aa9e93a42e4a85b57bdb66e1c498e93b353e6daa76a9b88426832df079c636daa4
  | 7, 25 => 0x6daa11b690ba6941b6d0b7a94926e86a9996da49842e7b5edfb3d46b7ee56d5aaab69c842a8b3eaa
  | 7, 26 => 0xb8e90abdc4afccb6d4a8b445db4610a6eeab621071091b19af6d6b2ae5f0af13ea79b56498b1fc91
  | 7, 27 => 0x20d3eb06a7b3ee26c2e2a4ab98f1b0a52deb7694712e6a86a1b76a2a6aa6519b87529420dd4842a1
  | 7, 28 => 0x842196d53eacdaaacaab8418ba5091a9994a9e9a034830eae36d690665f079ea6b629d7c091b5a4e
  | 7, 29 => 0x79cd8bb2a7b31aaafa7e176a9a84cba720bb36a1649eeb8e1918e106e2e6a41c0bae4e9fa94a644a
  | 7, 30 => 0xa8592741b5866af18daaa5249b39aaa5146ad5b67c46a2de101aaad831b67127e939c479ea16bdb6
  | 7, 31 => 0xa42196d6b1a51aa6d5bbac6b4245b5acdc46daafa85c88426832dbea42e9a424eba5aa6a999664cb
  | 7, 32 => 0x32daaaa8a86a8baa79c46c192031be6d8a8a86dba71d4a52d7b4113af992b3a907129f44ea232e9b
  | 7, 33 => 0x6d69786628a52106d6a16e194a86a9a4ecf2ce9c6c20c1fda1840681769faa2b46c0cb6d6b3ab610
  | 7, 34 => 0xa51a1a41b5ae6a1b14a8a86a7a59b5171be1746a842c16d9abadebe2a29117610a40cb20deb6da90
  | 7, 35 => 0xa9d9c649aaa4192aa1b67adb57bdabadecc649926d6a6671f084083831b8aea926721064a93a9e93
  | 7, 36 => 0x64a106da10701c7b6c63b6da1711c432d3e6daccaf8cb3629c32ccb6aa10864cb8a2baa84cb6daa7
  | 7, 37 => 0x711d46bdb8701b5a71d0722a681aedb7db6649ef6a8d86d863711f0751aa1aa0b6d8cb1b5b032db6
  | 7, 38 => 0xb4210a76906d53eb8ea7a529432cbaa71aa6bcb770649a7228abec5a6e9464a90a51afa429e6edb6
  | 7, 39 => 0xb58831769da420620daab15f079ea1a5290bba94b7594a86a1a85b002deb245b5a65b67c592a6ab2
  | 7, 40 => 0x79dafb469ca9eb086694a613e32e94bbd13a75b06eea1a74cb32e94865eb652dd7c1c8712106a8cb
  | 7, 41 => 0x18db6a5294752a76aa9c32daa652ba7bdb66d46aa506a842d8649f0246dbb5883
  | 8, 0 => 0x4fae8bd9aabe1b8b71b8ba0cbb4ad2bcaf7bcaf6bd5d4bd2f2bc2f3b4af2bc6f0865d4bc6e84faf0
  | 8, 1 => 0xbfadcbf5eebe6e8bf1d4a9ed3bc6f8bc53eb49b8ba2d2ba2fbbeaf24f9b6bce10be610bdaa7bdaf1
  | 8, 2 => 0xa72f0c0af1bf5d46e2fabe1d4c0700bcaafbd2197b9eebe210519d4bfdd4752f2b7219865924faf4
  | 8, 3 => 0x6bdb6842f6b71afbfefdbc2f1bcae8bcef76daf686702bcef0bd2f2bf6dcb4af2c0f00bcad3a42f4
  | 8, 4 => 0xa85d46e1b8c0dd4a42d3a42196e2fbbdef06aaf0752ff752f2bcd3ebfadc6e2f3be2f07bb026e2f7
  | 8, 5 => 0x752e8bda19bff047baf87bae8866f26d5b8866c6bd6e8bcef3bc302bd2dcbc9d4ba2af6aaf56e2f1
  | 8, 6 => 0x64ae8be2c64fafcc06febc9d4751b86e2fc51a19bc5ee4f9b6bee10c06e8be53ea9db86ab05752f5
  | 8, 7 => 0xbfef78653e7529cc1af0b7305bd2f26e300c0b04a52a1bcf03b4ef8841b8bd2fdabdb8bca19a51d4
  | 8, 8 => 0x4fafcbcaa8865b8b193ec0af06da10866f27513e6e1b87aea8c0a10c1b046d9eec0db6c1ed3c01d4
  | 8, 9 => 0xbe5d47529d75219a71464fafcba2ff7baafbcdaabcf07aa1eebc6f56e2f7ba303c0ef04fad3b4ef0
  | 8, 10 => 0xa85ee865d4865eec21d4a86f8bdaf24fa94c0307866f4bf69c752e8ba2fe84219865b86e0cb4faf5
  | 8, 11 => 0xc1b03bdad3867086e1b86e2f0751d46e1b84fa10752a86e2196e1ee6dafac11d4bd9b84f9d4abe94
  | 8, 12 => 0x2f67b9eeb4aa175219711aabeafc
  | 9, 0 => 0x219b1946519b87b94651ac66e1d451946b1946b1ac6751b8752c64f9b851a19
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 6 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 7 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 8 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 9 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 10 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 11 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 391 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 384 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 391 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176)))) (range_split (range_split (range_split z4_192 (range_split z4_208 z4_224)) (range_split z4_240 (range_split z4_256 z4_272))) (range_split (range_split z4_288 (range_split z4_304 z4_320)) (range_split (range_split z4_336 z4_352) (range_split z4_368 z4_384)))))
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
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1824 : ∀ i, 1824 ≤ i → i < 1826 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 1824 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1826 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832)) (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896)))))) (range_split (range_split (range_split (range_split (range_split z5_912 (range_split z5_928 z5_944)) (range_split (range_split z5_960 z5_976) (range_split z5_992 z5_1008))) (range_split (range_split z5_1024 (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 z5_1120)))) (range_split (range_split (range_split z5_1136 (range_split z5_1152 z5_1168)) (range_split (range_split z5_1184 z5_1200) (range_split z5_1216 z5_1232))) (range_split (range_split (range_split z5_1248 z5_1264) (range_split z5_1280 z5_1296)) (range_split (range_split z5_1312 z5_1328) (range_split z5_1344 z5_1360))))) (range_split (range_split (range_split (range_split z5_1376 (range_split z5_1392 z5_1408)) (range_split (range_split z5_1424 z5_1440) (range_split z5_1456 z5_1472))) (range_split (range_split z5_1488 (range_split z5_1504 z5_1520)) (range_split (range_split z5_1536 z5_1552) (range_split z5_1568 z5_1584)))) (range_split (range_split (range_split z5_1600 (range_split z5_1616 z5_1632)) (range_split (range_split z5_1648 z5_1664) (range_split z5_1680 z5_1696))) (range_split (range_split (range_split z5_1712 z5_1728) (range_split z5_1744 z5_1760)) (range_split (range_split z5_1776 z5_1792) (range_split z5_1808 z5_1824)))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1495 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1488 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1495 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736)))))) (range_split (range_split (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 (range_split z6_848 z6_864)) (range_split z6_880 (range_split z6_896 z6_912)))) (range_split (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split z6_976 (range_split z6_992 z6_1008))) (range_split (range_split z6_1024 (range_split z6_1040 z6_1056)) (range_split z6_1072 (range_split z6_1088 z6_1104))))) (range_split (range_split (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split z6_1168 (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296)))) (range_split (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split z6_1360 (range_split z6_1376 z6_1392))) (range_split (range_split z6_1408 (range_split z6_1424 z6_1440)) (range_split z6_1456 (range_split z6_1472 z6_1488)))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 371 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 371 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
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
private theorem z8_64 : ∀ i, 64 ≤ i → i < 74 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 64 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 74 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (17506114311175485183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 11]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131938__k11_aux

theorem PEqualNP.Outside.V_meta_131938__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506114311175485183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17506114311175485183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131938__k11_aux.upper, PEqualNP.Outside.V_meta_131938__k11_aux.lower⟩
