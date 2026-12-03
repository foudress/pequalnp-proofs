import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131895__k11_aux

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

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x11111111aaaaaaaa11111111aaaaaaaa11111111aaaaaaaa11111111aaaaaaaa
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x33333333cc00cc0033333333cc00cc0033333333cc00cc0033333333cc00cc00
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0x5050505aaaaaaaa05050505aaaaaaaa05050505aaaaaaaa05050505aaaaaaaa
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x1010101aaaaaaaa01010101aaaaaaaa01010101aaaaaaaa01010101aaaaaaaa
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x11111111eeaaeeaa11111111eeaaeeaa11111111eeaaeeaa11111111eeaaeeaa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x55055505faaafaaa55055505faaafaaa55055505faaafaaa55055505faaafaaa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33033303fc00fc0033033303fc00fc0033033303fc00fc0033033303fc00fc00
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x11011101feaafeaa11011101feaafeaa11011101feaafeaa11011101feaafeaa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x110111011000feaa110111011000feaa110111011000feaa110111011000feaa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (33, 1), (2, 3), (35, 3), (33, 32), (34, 32)]
def r1sG : List Nat := [0, 0, 33, 2, 35, 33, 34]
def r2sG : List Nat := [1, 32, 1, 3, 3, 32, 32]
def mpG : Nat := 0x7f
def pool6G : List Nat := [38633818095873]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4cf978cf
  | 3, 0 => 0xf5c548ddaf40b95da048987550bec38936d64f1e1f74f149
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0000000ec00000000300000003c0000000ca0000000a00000000ff00000000e0000000a
  | 0, 1 => 0x500000005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148317331433163313534323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9413d8682fa74
  | 0, 1 => 0x4b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a033983a7711d
  | 0, 1 => 0x62
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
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

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

namespace S_42
def pairsG : List (Nat × Nat) := [(0, 32), (2, 10), (8, 10), (8, 40), (42, 10), (34, 32), (42, 40)]
def r1sG : List Nat := [0, 2, 8, 8, 42, 34, 42]
def r2sG : List Nat := [32, 10, 10, 40, 10, 32, 40]
def mpG : Nat := 0x7f
def pool6G : List Nat := [46360583741472]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x555978ee
  | 3, 0 => 0xff0e8adfedfa8c967dd0b8ef4758da60472023434002564a
  | 4, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80000000801414000014000000000282d00000005008080000080801400000016828000000040400000400
  | 0, 1 => 0x10100000101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148313736133435314331323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa1f07dce48f870
  | 0, 1 => 0xd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2dfcb5e2c87496
  | 0, 1 => 0x69
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 5 := S_42.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 32), (4, 12), (8, 12), (8, 40), (36, 32), (36, 44)]
def r1sG : List Nat := [0, 4, 8, 8, 36, 36]
def r2sG : List Nat := [32, 12, 12, 40, 32, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39737643507744]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

def isoMv_37 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_37 : Lower dom_37 roots_37 goal_37 5 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35

theorem low_39 : Lower dom_39 roots_39 goal_39 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc, 32, 34)] (by decide +kernel) (by decide +kernel) low_37

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (33, 1), (2, 3), (2, 10), (35, 3), (8, 9), (8, 10), (8, 40), (41, 9), (42, 10), (43, 11), (33, 32), (34, 32), (41, 40), (42, 40)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 35, 8, 8, 8, 41, 42, 43, 33, 34, 41, 42]
def r2sG : List Nat := [1, 32, 1, 3, 10, 3, 9, 10, 40, 9, 10, 11, 32, 32, 40, 40]
def mpG : Nat := 0xffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 2
  | 3 => 6
  | 4 => 12
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe0849f210fa1c50b
  | 3, 0 => 0xc3034706ad3549ca78ea00bb7365c8605ce0234554358c10
  | 4, 0 => 0xf036248feea3f8e0e6c3c5e6ca5d30faa940a0568fb3f1af751fc4b14526896f4144b9063f5ecb2a3ed274e436b433f5
  | 5, 0 => 0xde0dcf38bda03d2abc0e117bb9e75b0cb4f5a5f57b039cff6aff7d04
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c00a0a00000a0a3030000030fc0c00000c0ce0e00000e0a00000000f0ff0f0000000010100000105
  | 0, 1 => 0xf0f00000c0cc0c00000000e0e00000a0af0300000f03f0000000f00303000003030000000000ff0f00000f00
  | 0, 2 => 0xf0c00000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1888202
  | 3, 0, 0 => 0xe611a023308ce61314c011904643
  | 4, 0, 0 => 0x404ca4410c240c08640b0ca47adc64404e640ada440b0864599424004e63090c94090e64
  | 5, 0, 0 => 0x564719401599480590c247856432856432942b2184a0404864
  | 6, 0, 0 => 0xac864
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
  | 0, 0 => 0xac205a2453dfac38fe2401dbfe2401db
  | 0, 1 => 0xfe3cac20fe24dfc7cfc053c7001bffe4
  | 0, 2 => 0xefe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc900a6df36f0cb80efd0efdf102f102
  | 0, 1 => 0xfdba00000a6dffd7cfd0f347002dffd2
  | 0, 2 => 0xcfd0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 3 => 4
  | 4 => 18
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe245abdbc13f8575543b1a123f5ecb2a
  | 4, 0 => 0xef738ad9e09b6446dba090a2d27c8c12d0ea6063bbba077aba27dbcb8a91fc2b7fdbcbec73b6a316643fe02258c21590572fe9e14b33b6623869959f221b8d1f2089617010da1176
  | 5, 0 => 0xf14aad25d38b6e05c26cf6d0baa424b4b1a546b7a82f04c79ce4e59488bebc24859934fd57fc14c654429f0f4f517d914d45e4874c77250b3869959f36835fef1ecaff54126ce0d7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x214400000000100028400000000000018404000a101000084030484201c02148000084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2110
  | 4, 0 => 0x987375499843706543
  | 5, 0 => 0x666866886686686868
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (33, 1), (4, 5), (4, 12), (37, 5), (8, 9), (8, 12), (8, 40), (41, 9), (45, 13), (33, 32), (36, 32), (36, 44), (41, 40), (45, 44)]
def r1sG : List Nat := [0, 0, 33, 4, 4, 37, 8, 8, 8, 41, 45, 33, 36, 36, 41, 45]
def r2sG : List Nat := [1, 32, 1, 5, 12, 5, 9, 12, 40, 9, 13, 32, 32, 44, 40, 44]
def mpG : Nat := 0xffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 13
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xde4e60a0b1f91fd695b0734f938898618325b32f5c81ec145bb0169456bd88064e1dbbd0492556742cd3d3e614bd502e01bc364e
  | 5, 0 => 0xddb0cf78b77acba7a69388dd9877aea97fefc1c26f5bcf956d6501a26c932c223db6e9741ab71f560d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c80000c8c800000003333cc000000cc0010100000101cccc0000000330300003303c0c00000c0c222200002222
  | 0, 1 => 0xcccc0000c0c3030000000008c8c00008c8d11100001111c0800000c08001100000011cc880000cc8830300000303
  | 0, 2 => 0x333300002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188084795c04285864195a041958842810644840641856041840a41a408429c064194044188204
  | 5, 0, 0 => 0xca70815e32840a01942c480ca10280a1019065080ca019408400d210200653810650b80a3284085
  | 6, 0, 0 => 0x194204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe3c01dbc7c001c3fe24cfc7b438ce24
  | 0, 1 => 0xfe3cb420cfe731db8420301bcfe44bc7
  | 0, 2 => 0xfe24
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6fd06fde7d05902f902ffd7a4b8066d
  | 0, 1 => 0xfdbaa0005f6ff992a4b81802e7fd5b47
  | 0, 2 => 0xff6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf09a6cbcdd531378d86a95a8c9f6a5a1c4c41d31bbebc898b76be5819ea7503d96742cca90d2d75087bdcd538253ddaf6fd065af5d674b9b5d45a58f53779b014b8b62612d978d611bc82dc619773e46
  | 5, 0 => 0xdad9bb2fda2fe0cab229b2e9a8aa46bb90d2d7508c23bb3080b37b3d8009a0d86be951bd5044673d47453ff3376cf2bb111e7452
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100021000a10006100411000000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa2cc19a50818488
  | 5, 0 => 0x1241249208
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (2, 10), (4, 12), (6, 14), (8, 10), (8, 12), (8, 40), (42, 10), (46, 14), (34, 32), (36, 32), (36, 44), (42, 40), (46, 44)]
def r1sG : List Nat := [0, 2, 4, 6, 8, 8, 8, 42, 46, 34, 36, 36, 42, 46]
def r2sG : List Nat := [32, 10, 12, 14, 10, 12, 40, 10, 14, 32, 32, 44, 40, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [50775877230624]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 9
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc35f6814b77e07599cbec01e80b394d5662cfb1255b9f1a64a21cfc93713f7912669d756
  | 5, 0 => 0xd97ab5ead9456f18c44c091aadd82a4b9b4ce1c85fba8dea528307633743dafd3677dc1a0fd73424
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa000000ab555400015402a8000000000505000005050aaaa0000000154000001540222200002222010100000101
  | 0, 1 => 0x1551000015512aaa80002222540000005400a8a80000a8a8000000015556aa800002828111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x417a43bc142b1a43b174248a439214348746541432104
  | 5, 0, 0 => 0x3241750324843e24153241a53254156324150241a4d32415034174032b14
  | 6, 0, 0 => 0x32414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x383fff0c602d0cfe031f0ce28071
  | 0, 1 => 0x33fafe2b180fe3807ff630c75
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1807fffe10292cf9079fe0669641
  | 0, 1 => 0x39feff6e9bea6f81bee5b3e65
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
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xece8dcc2ec9d8a3dcc5d2063c59b7b698fddffb58f6b1d3b8bedc36c73140e8561a2135f238127d308a8b58600459c72
  | 5, 0 => 0xf007c948dd72ead4d2ed3719c59b7b69c28cd7a4ba375f737bc1298c72c78a1561d03a913ed72c811b93d66012a8842b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610100012101a1010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x503680008
  | 5, 0 => 0x61b61b6c3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 32), (33, 1), (2, 3), (2, 10), (35, 3), (4, 5), (4, 12), (37, 5), (6, 7), (6, 14), (39, 7), (8, 9), (8, 10), (8, 12), (8, 40), (41, 9), (42, 10), (43, 11), (45, 13), (46, 14), (47, 15), (33, 32), (34, 32), (36, 32), (36, 44), (41, 40), (42, 40), (45, 44), (46, 44)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 35, 4, 4, 37, 6, 6, 39, 8, 8, 8, 8, 41, 42, 43, 45, 46, 47, 33, 34, 36, 36, 41, 42, 45, 46]
def r2sG : List Nat := [1, 32, 1, 3, 10, 3, 5, 12, 5, 7, 14, 7, 9, 10, 12, 40, 9, 10, 11, 13, 14, 15, 32, 32, 32, 44, 40, 40, 44, 44]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 4
  | 4 => 239
  | 5 => 877
  | 6 => 978
  | 7 => 250
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd57f88b1ab0fbf8771d8bc255547618c
  | 4, 0 => 0x3b7da2023b6bbc3c3b3b48b9384f42de383c6acd3832088e368a8ebe35e9266c332be9ac3231acbb3080f6cd307e5c7730292b732f5f723a2ec27d142dba2f7c2dad87372d1cb0d92c5d0b6f2a9fb6702a71db3c2998fae827355f7f25cd216b25076c39247e79b52403c7cd2380c8c622f8fc5622b3db48227001622259db4721bd0f3b218e59e92052a7911de7ab321a37711817eb5a4a17820c181762ad85160662e5151d0dce1439b7d8139a44b01293e2191051e34f0f8221d10eb426180ddfc0d40d8bd3070d48a5620b9d6f930a8f72a7096657e408b2692908807ae106303f8c0623a8860588964404dea28904735e73039ce5840374fe2b007f7378
  | 4, 1 => 0x78ebe2f177bfad767726502e76c8c3f175dd896d743c11717323d68570f4f77b6efe39b86ef9f2d46e859c026e5373e46dda74a56d6f1fec6b8f26a36b8527686ace5f3768c73d5e689bde546844b33867dc83df666b73a466412bcc65f056d665b53cc0658dbcad6326a8f662da5441621a0a9d6178d9975fb64d515facfc005ed2d85c5e3bf62a5c5213a45bdf94db5af4099a5a0b54b858dd43585874e3ba581b508056e97a0a56e3886d554d040454bb204e54864026542043a35387fd4b4f7d195c4f5355854e6a2bf24d20621d4b66998648ca6024465ca5e04401035b431e48ec40e009544011e72c3f652c6a3e1eb5ca3dbd672a3da89cf93d299f51
  | 4, 2 => 0xcaa520b4c9e95dbdc86ca368c705e1b3c2fe29d9c2e7562fc0781a52be7f927dbd25c6b1bcb3a75cbc633ddfbaebc4fabac1bc11ba83b80bb879c36fb75a4a46b3527992ada21bf5ad02d331acc5e9aea9b4b761a9ad1ad0a832c3a9a503ad50a431931da2365041a2121dffa1fed63f9d1d09ae9c6923479a86c4e799a6e1109998f9a09973e6db96205163961c4dd293753430929a82ad919641c090add2be903675a690283b308ec112eb8dd377288d6872cd8cf3cd1a8c5f0d048b8532f88afed41e87c7a5e1875faa98853216388496236d8480e6ee839ed03081bbed9a80c9b5df807eb62b802043fe7f2e3a637c287a3a7b64035479cd1b3f79563fb9
  | 4, 3 => 0xf98976cff8e685ddf8021258f6f9a0b0f3babb6df1605b7cefb21950ef55578aef3a523bedc6f5ffed928cfbec93fd76ec836c71ec5091b4ec1ce5a4eb171fbdea796ae7e7004476e68a294ee500eb85e4fe4da1e47622e5e3b95fcae3684ea0e2d2f83fe27eb826e2199238e15ba00fe07b0dbddbd65d9fdb43410ada315d85d989fb47d8b482f1d6bb8bafd655da83d651a184d57d3c40d4f5a19dd1c9ec29d0f586e5d027cd62cff06991ce3a2388ce353248cbcf1cf0cab49d4c
  | 5, 0 => 0x140ea10913b05cb513a67ae3138502e912c930271222b2f711f3a64811b4d0651162828a1156bf0e1153ce2811179f4e11074f5a10c64cc9107b4d50103ab46e0fc7fa940fb0dd990f7092790f660e890f6472fc0efd4d8e0ee494260ed294800ea7aaa30ea1ea170e3bde410df4397b0ca245fd0bf6f00a0bf4b9d60aab63690a9b44020a893b3909d53a5309231638090ea2f508a4c6050830136f08057ef3076ee74807613b20074f557206e7de2206d4c02106b32e7f06aeb6db06884153066b30680613541205a79032052ca7d3050e39c504c5554e047dcff4044981df038daf1d0384ae5a036cb7f70366500d028e81cf01a9954101a2b6ce017012be
  | 5, 1 => 0x27ed2a2c27bd0b1327a8d0432781c2da2743ffc32717cdb12703f96d26b3a0b226ae57c52664b79a264f34cd2616d80625b97fd7257f865e254be1542503b8e824dfeace24c9bd49241f4dc92412f43d240e3f5323b9f7bc239a9c012362d95422e4689c225b66ed220d75c221dd023f20d760651ff072691f398c3f1efc9d6a1ede24531ea0c0981e6a49f61d8976e61d54ea421d11be5d1bd87a861b63b3731ae182131ac2b97d1a84ca401a74e80f1a601cd81a05af41197e2392191ee2aa190a04e218b6b3511896566418838b751858bfaf1853734d1836aa0216e02e2e16d5685a16cf30cd163b04221634852915b86bac1591a9dd14450f3c1410a66c
  | 5, 2 => 0x3c645a853c4a06663b6bbc3c3a71d89a3a0b57623989a0d338f2fc95389d4ca4383e154e380e883137e54e2137b7d04637b573a0378b691f377acc0e3772547937558e9e37149de9363d88e136321f3335baf1543573cd5d353ef95c352e6857350bfc4c35074de134fb8d9a34d5c0ba34c45a4d33ecce3d33c21ba333abad1e333ead3832d747da3270d6c231a6dfea30d8d323304d165e303ca4f2302e43bd2ff6f12c2f986e0c2f5bbe182f14ef6f2e8c68712e393e272de786592de085052dc3cc222dba50692d8a499f2cae419c2c645bb02c0110782b9c47322ad9e1842ac48e1e2aa58e642a43900c2a2c83c52a15123329c00272292609a328d9ffc2
  | 5, 3 => 0x4d1c03c14c7b2f4e4c12ebbf4c09ae4d4be8d1284b796fa74adfbc324a0926b049d28e3249b33eae49a276344991d360497c0dc7497715c748f9531e48c3c699489fd132486bea43486001ae485dff1f47cd4b2447611bcd4749e1934705b85646b17605465806d7462d1e2b45a522f245a4e71b4561a61f450e8e9043900d2c4341abab4324b8a44306f1d142c22c3842bbf7a9425cceb241faa340419181c3415d797b4139892c4110a51841074dfe41043f1040b5977740b32feb40818b0f3feb386d3fdda7963fb1cc0c3f969be73f74e69b3f6e317d3f4a62b63f169d403ecd1a3d3de0f3a73d999ae83d7cb96b3d7c23273cea37a73cbeb3743c8656e6
  | 5, 4 => 0x5f21068f5ee810245ec6ff6a5eb15ecb5dd459475db48d1b5d7d518f5d6c72f65d5a6a2d5d164c575c9a66725c1980765bb2a4ed5a91eb975a81e2025a57bb2959675ff8595cdc08592f9acc58fcdf35589a9d8d57bfd07f57b67e1357900c00578f980257404e2c562aee45560a363c55bda0305576d3bb553d1fa354a7e57154a230e8547ac43554486b79542ba0a853d2b4245390fada533d3b4053253e11531e141652fa32e852d80c0b52a1bc80527fd7845193da4551834849512b76c7512699d4511c133050b747a750aa18c5509163a8500d447f4fff52f14ff684b64fc25a3f4f0bbdb44ed8c3544ecea46c4e75be6b4dd5d7c44dae53d64d1e5a59
  | 5, 5 => 0x7300c68a72b65b7a728657d37243f6ce71ed61d371d41a3d71c88b787190e28b714463bd711e2ef771068fee70da04b770059f736faacf1b6f6efeaa6f199b616e5394d16dab8f646d2184df6cad2f1c6c71339c6bbcb1c26b9d00826b5ed72e6b07d8f66b04d72d6ad348046a7386426a47065c6a3955cf69ec65ae6950fba468b09d3368311d3e681dd529677425ca66ddf54566c91ee36652c43f66436e3e65b55dad657ea67965666f4f64ebbc3b649543d364690d596426b66a641b2ba763e3667b638b5636637729ea63732914634a085162e477d9627cebc760dfbbb260deb9f460d50d06608118886001717c5ff0eb525faab1465f8d9c775f3ad3fb
  | 5, 6 => 0x831db21482d37a8b827e78f882069abc8172bfca81700543813c2401812bb54b80c6a84480ba3d0980aba9a6809ade768094fb168082818d8076ebfe7ff80a647fc858687fae7e0a7fac66277fa509d77f92b9467f5772217f358aa47f20adff7eb2d8367e5ca9457e2c73e67dac256e7da030367d8f15db7d71e8c97d61204f7d5e083c7d4c0bc97d44b2677c277b607befd01e7bc457f57bc156547b1fc5e87adca8a17ac015bc7a3fec6279cd1b3f798a14407963cd0d790fc984789a13d577e352a877d8b4da779fc605776d78fa76c403f87680d653767cacbd76652b6275c7acbf7508075574f8334774b9c0b874add4a57478360074270fd9731cd722
  | 5, 7 => 0x91553d2f9141332f9097773b9023ebaa90018c5d8fe9cf658f9bf0718f5785da8f07a1c68f056c9e8e8735368e71c8bb8e4a6ac98e1665448db64b918d71e0ff8cf8f0d58cbba2798cabff418c9264a18c5acfc78c372fac8c23d0f28c1586e38b838eb38b58f9dd8b3056ab8b2ab7ad8afb0c8f8af5402c8a86a29489fa4ad389dea2b689b55483898b053a897e558d8917207488f3e83c88e88d8b88668f8c8831cc5e8814ebfe8810285087ffd778871fdc2386e92d2e86db470f86686310865398df863e675a862426888541f26484e3adf48480e6ee844b55bc840dc23a83f6b7bb83e6449f83bec33483bdfd0c836fa209833c02658327d619831e4552
  | 5, 8 => 0xa35de3cba34cbd4da336aa00a2e90ef3a2bed9d7a2634c04a1dceca8a1883f3ea18773cfa1749bbea16a397fa146ed5fa1403687a11fdfa0a100c161a0fe4d15a0c3e3d29ff193079fed32b59f99746e9f8e84539e4d0f629d9eb5aa9d1d09ae9ceb094e9ce3bf1f9c97a4079c641a9d9c4b91799b69ddac9b2f2e139abb95e59a9436cc99f6207099b23d7d9999913b998768d39982a4f99942031b99374f93992546ca990ff1659897a32b9876160f97faae0597a21096974fbc53971527d89610182395cb5e03955fa7929511dbe094136db09411956c939e0dbe939943b3937875a3931a5b3b92f97e1692f4efae921c8cb191a9916b916d52e99157e94c
  | 5, 9 => 0xb4e14e6bb4dbf3ddb4dbdd0eb4d5fcc4b47e267eb430234eb40343e6b3f153fdb38275a5b34eb9edb33f90a5b2989bd8b227eabdb2029115b1e904ddb1dda825b1982e5eb15eda51b146da3ab0efaf1eb0af3e34b0877fc5b06ca687b037bd74b0197097aeaf4901add55f11ad82b207ad5b309cad1a1b50acc95220acc60a9bac5679ddabc8b4ebabbf40b8ab855027aa99039daa83a197a99f8b35a98befcfa94a181da93f7101a91124cea8b9830da857f7e6a8132ea6a7e5b9f4a7cf8496a72c99cca6fccf9ca6c30510a6aa7f25a6a4b6bea60e6a34a5f2022ca58500a3a565a4e8a55304f9a4c53a09a4b5d2f3a4a9ec1fa48a90c1a46de0b8a44e88a8
  | 5, 10 => 0xc8cbf3fbc85901d9c7d93649c7b39b4cc796fdb5c776757ac774271bc74964f4c69e8633c645780dc5db36ccc57c6b74c55b1613c4d37620c4b36a28c4b0dd24c445f26dc41784c7c40eff3ac3b03d77c3ab33abc391ce9fc34385a9c2e73cb8c2c07ae9c2484377c204a8e8c1e0da21c1980e46c196ded7c1538171c12c12c1c0c9d119c02bb4cdc01db71fbf73bfd7bee961c8be888553be2ca850be1ddd58bdb8244abdabb456bd3cffa8bcddf2a2bc9173d4bbe806eabbbe8193bb795aa7bb661e68bb4a132abafd5d6dbace87cfb9fd1175b949908cb900fc76b8f2af4ab8b54a4db828fb69b6fe6fcab69224a6b65c852ab5fc7588b5c18487b54d8de5
  | 5, 11 => 0xdceb5948dccd9f7cdccb79c7dca1d6b1dc537d52dc0e8547dba25bcedb457e93dae90088da8a5e46da4b6147da2d286cd9c5139dd9be8b32d8e1718cd8a57fbdd868963ad82120f5d7f05e92d7db9ab2d67e730ed581ea97d54d85dfd521852cd4f99495d4cfa864d4828dedd46818c8d45fe55ed4302eded42ed2add4069028d3fce43fd3d3a36dd2f24b3ad2d6b870d2a6a838d2a59520d290f792d228a115d20bb97dd1f6a4f7d17ce429d142c65fd141c549d114b4d0d08f027bd03534d9d00ee1c2cf795cbdcf2887c7cddd121ecd76339dcd411f53cd111b56ccca480accaaa77ccbfbdc76cb1d0185cac65dc8ca59f106c90f5554c8ee7e42c8d54373
  | 5, 12 => 0xf339ff69f25fb347f18c6124f0df5c63f09c9cbdf097db89f066fd41f0501defef874a87ef1cc06def001200eeaa4466ee8d31eaee5a33b9ee57926eee3377edede200f7ece09513ecd70121ec9c7c70ec13320febbe96e3eb67cc10eb4f10e9eb4a0651eabab151ea31e5f7ea16b7b1ea138d53e99d78d1e9365a79e8d189f9e8538567e7ffe450e7939188e721259be66f3cb2e621cda1e5c80594e5c080c7e5141f2de494c932e331c0cde31de4f6e30e2f43e30bdc2de2c7ac39e2712718e22413e2e1ff0babe0982355e035b646e03352d5e007a94adf9cac86df883f63df30dddddec749b8deb4ddc7de7544f8de3ff6deddb346f5dd5a73e7dd4e123d
  | 5, 13 => 0xfff797baffeb4a44ff905bdbfefdcd7afed67952fecfcb16fec665dffea1c642fe4ae43cfe3cdc75fe27ac04fd530bb1fd15eebcfcfe7337fc3b3b53fbff62d0fbfd7578fbe8ced5fbbb876dfbab4abbfba640effb8ab201fa1ef350f96ea697f8cff2a3f8021258f76f9f51f70fbbf8f6f39cd5f6e7a10af6b8dc98f6a5e6d3f6770418f65bda17f5ec7915f59f843cf5973df5f539bf58f52c5e1bf47cb4f2f437050ff3ea2628f3b2d3cbf38555a8f3612bac
  | 6, 0 => 0x1304ecec12c420c01277a1f2121a8d4711ba513a117b9b0a1176efe1114b5f971141c387111deae5109c2655105e9732102112421015036d0fe6b86b0f8615460f780c640f6108aa0e83ca1e0e27675a0db987370da611a90c5b395d0c562f910c2e373e0c1b28770bd862d20b5be1ec0b31ea9b0b151d990a7363370a0492da09fc14c309ca2f7909a0b14c08fd207308bc714b07f02b2906d7b5b906c8d93e06c7cf5b06922bef068bad14066320300651032d05ebaddc05c645750588ee880583c26a048f422a04111a4e03a8595303a5716602bad5ea02a5a4c702056cf9014fc6f0012b00940101d65e00f83cf200edfc5c0087ed44005a20ce002ed057
  | 6, 1 => 0x243565342406b8c023d094b423c29b162393fc6e2335426622fc448722f65d2d22ca52e522700f83226b11fd220d75c221de4b0821c8c83b2179b58e2134335320e183fd20ada2c3209b5a7820976a3f20940e151fed9efe1fca55971f8cd2b41ecefe571ebfb3971ebe96981e78525e1e7334c91e50ccdf1e429d8a1dcc81121d5b1b9c1d43eef41ce265bc1cb048c41ca7e0251ca526cc1c9ad84a1c77c1961c1586e31bf58f361b15d9161ad010b41aa1a0dd1a970b421a0abc5e19ecc12f18e030bf18d3664117e779f216cdb3051698aab21603506515e5e4df15bc173c15830703157543f01564369a14893fdf1435616113c8488013bea74b1337fc17
  | 6, 2 => 0x371896cc364e0ff5363b1350361093a234431d5d3421f46e3412c7f633bfb2c633ada9fd3365ad3732e895803270c3703255db0b3205e4bd31f0a2b731e1565f31d73ed5317c85df315cb0ff312c4739312baa3830fe814d30748fec30698f8d30378bb42f8deeaf2f01bb342de90e152d4c41cd2d3fc5182cfec27a2cc6641f2c4d75402bf8fe4e2ad03f372a9dd8ee2a515a202a0b91be29e43aaa2955e81028bd821a28a5170a288e6e1b27db42b227234495272040de26e3e54726a0d28e269ce53926929e19267f611c2616239325c9a4c525aaceb9257675ad256ed3c32565c5342554b7cc252878ec252037db25013f4b24f6b28424f3264d24c8fdad
  | 6, 3 => 0x4776c68c46f5e02246ea479546e7d85b46768a27465417d64625a08e46238a3945fe079745c70ab4451e82c244ed9d2244bf25da44aa5eb644668353441f0b1542fd448e42f49d6e42afbb074299dca042818b6f426df2034217773b418ef737417aee894050c54d4021b7d3400e55bb3fe8808f3fbbd1853f929cf03f3c34dc3f39e39e3f21fffe3e9774fb3e353e473de4bb3e3dbabede3d95d1eb3d4535a23d3a40dc3d3515303cf49b233ccac17d3ca7f3e73c95220e3c5dcfb13c30518e3c0ee9613bc928833ba04c273b6df7fb3b133f053af6a2753a79f63a3a72435639ad88ec399112ed398a584938e49d5f38355f5837c7bc5337afc4ef3748cd9b
  | 6, 4 => 0x59884ee0597148af5926493658bcdcd0588f1b5958110a6f580f6ee257c562db57a84974579264aa578c603c577d9066574ce5fd5625c89f5618c6045601bdda55cbe71d5567169d555e236954a1ebf0549ffd01535a8c1f5329f93752b71c1a52928e33526e8b6a5209baea5202ca4351e2b8fe51b99edb519e1344518bb6585142afcd51356abd5113558c50b07ad95059568c4fe91c144f7fbc074f5e2a654ef7528f4ee66cbe4ed2d6c44e7e3d654e19fc474e0d0b184d42742e4d3b9ed24d03dbba4cf47dc54c13a43c4a9409a14a6f9d344a5cd46b4a4db2b449d05446497f39b5496b83c648a411eb4829ebc5480fc61747e8534847afdf30478beee1
  | 6, 5 => 0x6a9871416a2d1a136941f367692fc8ab68c99f1768c36672689b6e4f6894ef74681479506807fc0767fe96d06788fbf367750d66674bbc7e6718a58467001b33667f58fb663472cc65994885658d39b0644cc9fe6441e9bc641b4c9463edc54f63de082e63d33330638b56366351d3b3632fc626630cc189630b18be62657a4162630fda625788b361f5c09961aa0c746199edce6141524a60f0f2af60e1a5e860aa20de6070ebc76033e78f5f940b085f7f8cde5f7a2cb35f3bcd5b5f3afbed5eea8fcd5df55e6a5d44922b5d2257195cf00b225cbd86995cb99cef5c5176c95c2ffecf5c1a7c025bfaabf65b4f8e2b5a8973355a01baf459feca0e59d4cdae
  | 6, 6 => 0x7adafec67a8eefff7a79758e79edb54079b37e41796e87d978a1ed12787afa22786b49b5781cc517781629a2779a2ca1773930c1771968eb76dbe08576d82f2c76785d3776654c4f7654268e763ea3c175f061fe754522c0750b2ff774af79fc74ac0c5e74139a85740473ec73e3945a7384dd6a7372dd2a735d5bff73508a4a7344437f727e0865727de74a7246d3e6723fd76f72055ae071cc7133718fc58c7184fba87177f3cd7152536e714f7e1c7147cf7e70df0e8370b06abd70233bc16ea190fe6e647bbd6e059f626df6dd3a6df6530a6db822146d91828a6cdf70616cdc35b86cbdf0236cb0e8486ca9fa8a6ca6eb9c6c9e80fe6c8d245e6c6afc2e
  | 6, 7 => 0x8e3be9d98dce9b868dad959b8d7e08278d73380f8d4b252e8c9b0a458bd7cfe68b9397de8b07ca988aa2fa358a9f430f8a877a328a0d60988a0875618a05310a89f7fbc789e48512892c86f58929364a8925e0408905058a889245b98888a37c881fe28187d8f189877e1b0087659d5886d4e742868bef8d868500fe86271f0d862489c384f5024c84de057c84d713b184a180ef849be46484404e5983bec33483984dc9831acfd782fcd50682ed4aff824d38428249247e821bf4bb8213bc09801d70c17ff8ee6f7f62b4217f3856a27eec798a7e35b85d7e1ec9437d7d402d7d500f6c7d31d4147cb5699e7c56a9047c1ba1ea7c061f1d7be9a91e7b6395e0
  | 6, 8 => 0x9c7db00a9c76de299c41fb829c3b81269bcc4e199b77b64a9b4ff8989ab9823c9a8baaf59a1fd6439a1089eb99f15efb99c70f1699abb96b996cdfa8992db4d9990507cd98f65ede98aced7a98aa4ed798969d1c987f61ab987c5c4a97b6b99a9750f7ba9720ba5196e9dcf096b781af964c5fbd95c6ffa795a07ec595510287953b45e19539416994dd9d5394af9a38945297b7942e475494246b8d9412127593d3c9ca9388a0df934bd77f932389599321f441930e082e927d8a18925650e1921230b3917a2f01910afd9490e1013490d7c117907c30b4904ffea2902dcd7c902da9558fe12a878fbdd8338f8613078f76baa08f5c71eb8ecbc1d88e501ed8
  | 6, 9 => 0xad4ada1aacf73a6bac8e6261ac1e24faab9dfee2ab94ffa3ab8f73bfab843729ab8006afab4c8ad7ab27e7adaa95aa6caa3c7001a94c0af5a942dcc2a8d2eccea839c7cca80edf20a8054b2ea7f1deb6a7e86e84a7e5cfe1a7bae2b5a786e3e7a72b278ea7164987a6bae610a67f552da5f7f6b0a5eaf852a563bd27a4e60e66a4e38ca9a4d65e63a4c4559aa4a3ed2da474c273a4724ee5a45f851aa44d6ddca3e48480a3332d5aa330ebeda31b4a21a302b70fa2e90ef3a2e60005a2ce4bcba29df72ea207d7eea1da96b2a1704155a151cefaa12c23ab9f1c01d19f1360509f0c3b679e4d304f9e21cfa19da222089d87fc5a9d6538959d52e1579ca93c7a
  | 6, 10 => 0xbcd20bbfbca2d123bc94df95bc865b24bc397c1ebb45b021ba3bde71b9e8d267b9b18bd4b985009db932b118b8602b0ab84b1684b843eea5b81f6bc3b7ebf731b7dd3665b7625c80b70e08b5b6fe90b7b6cd6439b6a46224b689a666b65c852ab63802d8b54b1cb0b548be64b5210219b51efc35b4c8843ab4b25630b4218f70b40686c5b3e48b38b3b7988ab3b2d4dcb3a28404b3a247bcb365093eb31eb997b3172bb2b2f51681b2daa725b299089cb20cfc4fb1fbf78ab1ef0574b1e113e6b1563b22b070877cb03de947afe9a6f6af88f12baf654f1caf170be7aefdc025aedd53e3aec4255cae762717ae1be28dadeb6f42ad99f853ad675019ad5aa229
  | 6, 11 => 0xcb716e96cb2974deca4432e0ca1dbbb0ca12de33ca0d3df7ca0a5fb5c9efbbeec9d6b131c956a58cc92d7d73c921e7e4c87304ecc83db52cc7eccc91c7b80db2c76a2f79c71cc743c6b58280c63a11c1c62e8af3c61d720cc609b3a1c5fcec9cc5f707afc5d27ceac5c52770c5a8a2dfc51f3eaec484844cc46f53dbc46c523ac38fec1ac38d12cec37baec3c354266ec3305857c2eae848c2c07ae9c2891e45c252acbcc2163a1bc216282fc1e33271c1d2ac47c1557cc2c13d7215c120ed84c11c94f0c0f80170c0ed1acdc08e4e8ec079b372bf52ced6bf3c2b22bf0db3dabecbe1cebeaf04acbe960f5fbe921818be78a512be56136bbd3900e2bcfe4907
  | 6, 12 => 0xdffab839dfe0928bdf81f12bdf70320adee88f23dee5f34bdebb1409de5a7b44dde60596dd5f40cadd5822a9dcdb3feadcd65ffedcbe6996dc8e329bdc8a8f24dbdb78dedbb410f6db6374addb2592c4dae92175dac9137cda7c94aeda548d51da36cc4cd9b42f34d98186fad975ad84d9562ff2d8faa5b2d846ec57d7942afed78115e9d75bfec9d6f566afd608d0ced5f1038ad5be79f3d5669e5fd4fbed3fd4ed23afd3db5291d3d5b393d3cbb645d3abb733d2e850e3d2a546b9d1ddf1d1d1694e2fd10f22ded0c2a4cdd0aad35ed0504bdacff923f1cf7af00aceecd0decee96340cea8869acdc2df21cca1b3a1cc66905ecc1ca8cacb7f9debcb7e7671
  | 6, 13 => 0xec16c0f4ec0bab7ceb8a9380eb60b339eb601682eb19c6dbeb1517f9eb0e47eaeaaaf0bbea87e88eea7ae0b3ea7406aeea704a4cea63e63cea55d396ea080993e9fed935e9f6acf3e9f4df0fe9f1e945e9e1986de9bab27ee96edfb8e90918bae8bd0804e8982e9be88e90bce8809f2ee8447054e8342060e820284fe7b08ef1e7a4706ae726a9f0e6ff7648e6d86127e6995140e6843cbae671345be6136e6be5c80594e5960534e5681f65e4f68d5fe4b53b80e43552a9e418dcaae406db61e3f4c537e3cba7f5e369e45ce2a11c56e29bfdfee25d3963e22da0dfe223c271e1d743a3e1d244c6e1903effe186cacce11b8399e0177952e017668ce014579e
  | 6, 14 => 0xfa483469fa3c8bddfa1139a2f9d7bb5df9cfa82cf95a3a1af95958b3f8e2b95af8c925a4f7f87894f7f587aef7c56813f78ba577f74e9635f731c218f6f39cd5f6aa11f0f6915b2df67f5264f650db1cf62dadedf6062c82f5f3d36af5d4d24af5bfbdc4f5aa9f47f5744e06f4fc1c30f4a915dcf4417049f4070372f3fe4da6f38adcc3f336fe24f2d3f3fef2b9b32cf299ab09f237a8edf2370fdcf1c71a93f14d1ceff1380869f0f26d41f0a01b43f09360d7f07a807cf05389b0efd95a13efd795b2efb05c7bef980c86ef76984bef0cb01aeea5eb1cee66bb09ee075b1fedf3fd50ed8386aded738b50ed54e805ed2931aeed0c78a2ecf9848eecdcb2e0
  | 6, 15 => 0xffe5ed26ff484914fec44138feb21955fe52269afe0b2773fd80f8aafd4b9ea1fd08ced8fc6e2d39fc6a82bbfc31af07fc084311fb0f75cefb0707bffad89077fa8eae6ffa796420
  | 7, 0 => 0x32320ccf312b9b1430ce91d330cb24352f41e4922e6961b52d6037662d532f8b2d2846762c46dc782a54c5e129ce8d8628fe883827ff33012571ad0f2512194c23f7e92423941d5b231f330a2302ae7921de4b082037d4601facb8561f7033c91eb3ccb41e8492181e76a08a1b934cc91af698e819fcdcbd19e066be19ba1ec41819c3cd167dd83815118c4414bc681a12a2c9fe117b9b0a1147101110bf14d80f7bb9480f49110e0f37dd2f0e7023560d2f80320c1e30f60ab4adc309e86dfb09c790d608f80a7c06a6168f06779f470641460f062b20790612cec705427a1e053fdb7b0514ee4f04e478040447b54c0352024a02a5109901cece0d008b727d
  | 7, 1 => 0x7ab527367946e4da7764c7f874b7e80b735d5bff71f6c4627167d63b6dfce96c6d13ab906ce0611a6ce020e06c7b909a6bddd5b8697534116837ce9a67cd6ed16779fa3d676aaf7d67243b13638da07f6093da4a5e850c2e5c1e4cd25c0c24ef5bb97c525ac8c95f5861135958329c115623313e54b5b4f35406ddd2532edde45319c95e515859404f36a8fa4ded6c714b5bf3624b50a0ad4b0f74944aead9af4986315f4970cc8e494c888f4942554648ba221c47fb747d47e3055c462662154617139e45e89c5645dc8d8140f974af407063f93f4101bf3c188d413b7eefe43adc66a73654b14c35d42d9435b7748835ad773a3587aec6334b0f24328c9453
  | 7, 2 => 0xc066cd23bfbf85dbbf04180ebe9f478ebe9b5de4bdcaf761bdc0bc7ebd52b618ba9e9dc5b9f2cb64b98a0a69b7e37ecfb73e4428b587319eb37fd439b3515cf1b13feb5ab0b497b9afab1719aee8949fac515e29ab05233cab028499a96dafd6a835d8cba8076183a7a8cba9a6c6be5fa50cf6aaa3ae2370a37fac28a23286429ee902d19e76e3039e1212839da04c4f9b8f49e1994ca46b98fa57c198e7d3eb958f6af2935188d792ce85cf8fcacf0a8f21860d8bed52b389bd03a7887ea62e87f7e48887ab65ba87659d58870a39e186e3004085e879b58575bd63804e88cc80245e7f7fe9b84c7f3856a27df175d97dd7502b7cb1d1a97c1ba1ea7b00d6f1
  | 7, 3 => 0xff78601fff34a24cfdae0f0efd31b98dfc6d6beafc4d7feafbc9b57dfae6c8c2fa8c0fccf92659b3f8333900f7ccf55ef75d2e2ff72122fdf71d06d6f503b536f031dfcdefb05c7bed1d4acbebc64607eb9f369feb07a135ea5d9077e9fccae0e9475e4de6bc1dcde68341e4e5543860e4de95fbe1daaf64e14790c3e1419902df139509ddfd62dfdde7e012dcbcbfbbdc5b3683dc175a6ada8bdfaeda270f2ed975ad84d8bda17ad8310eedd5c5554fd3ae3228d34df61bd2098596d08351f3cfd813ffcf99e309cf73437fcef53eedcaa52767c76efaa5c623aab1c5acfdc7c532dce7c28be1d3
  | 8, 0 => 0xe9475e4dddfd62dfd975ad84cec1e1d5cb56f506bdede5e4bcaa8a54a7be4e76a2db35a49d60b0d9983672418e289d6d8151f4be7f3856a27bde9db26bca2ef067219c705b081aa83c6da0a33c08d0233b576e79058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfefe0000fefeeeff00000055ffaa00000055eeee0000eeee00550000ffaaffaa0000ffaaf0f00000f0f0eeee00001111
  | 0, 1 => 0xbaba0000babaf0f00000f000ffee0000ffeeeeaa0000eeaaf0f00000fefe00000000ffff001100000055ffff00000000
  | 0, 2 => 0xffff00000055005500000000ffab0000ffabfcfc0000fcfc015500000155abab0000abab111100001111ff000000ff00
  | 0, 3 => 0xeeee0000eeff010100000101fffc0000fffcfca80000fca8fefa0000fefa00ff000000fffffe0000fffefeaa0000feaa
  | 0, 4 => 0xfff00000f0f0fc000000fc00ffff0000aaaaeeee00000000f0f00000f0fffffa0000fffafe000000fe00eeee0000aaaa
  | 0, 5 => 0xf0a00000ffaaeeee0000ffff00000000eeeeffff0000fefe0f0f00000f0f111100000000f0f00000f0a0eeee0000eeaa
  | 0, 6 => 0xaaaa0000aaaaffff0000ffaaffaa00000000fafa0000faaaeeee0000ee00005500000055faaa0000ffaa050500000505
  | 0, 7 => 0xfff00000f0ffcccc0000ccccfef00000fef0fcfc0000fc00ffaa0000fca8cccc0000ccfff0f00000f0f5ff00000000ff
  | 0, 8 => 0xffff0000eeeefffa0000f0f0000000001111fefe0000fe00005400000054fffa0000fefaffff0000f0f0030300000303
  | 0, 9 => 0xafaf0000afaaee000000ee00000000000055010100000f0ffffa0000fcf8fefe00000000fcfc00000000fafa0000fa00
  | 0, 10 => 0xff030000ff03fffe0000fcfcffee0000ffaa035700000357ee110000ee11cccc0000ffffff030000fc00fcfc0000fca8
  | 0, 11 => 0xfcfc000003030f0f00000f00fefe0000aaaa111100001155fffa00000000fefe0000f0f0101000001010fefe0000feaa
  | 0, 12 => 0xeeff0000eeff03030000fcfcfffe0000f0f0fcfc0000a8a8ff000000ffff00000000ffaafefe0000fefa555500005555
  | 0, 13 => 0xffaa0000f0a0fff00000fff0ff010000ff01ffff0000fcfc001100000011ffaa0000fffffffe0000fefe00550000ffff
  | 0, 14 => 0xeeff000000ff010500000105111100001100110000001100ffee00000000ffff0000ff00000000005555fafa0000fafa
  | 0, 15 => 0x333300003300aaff0000aaaacccc0000ccc0cccc0000cc00000500000f0fffaa0000feaa0f0f00000f0aff0000000000
  | 1, 0 => 0x500000505ccdd0000ccdd0303000003ffffff0000ffcc333300003333f0000000ff00cccc0000cc880000000000ff
  | 1, 1 => 0xaaaa0000aaff303000003000ffff0000fafaffee0000ff00fcfc0000fcff00000000ff00ffaa0000aaaa00fe000000fe
  | 1, 2 => 0xaaff0000aaffff030000ff00333300003330bbbb0000bbaaffff0000ccccffcc0000ffcc000000003333fff00000faf0
  | 1, 3 => 0xfc000000ff00ff000000fe00fefe0000fafabbbb0000aaaaaafe0000aafecccc0000dddd00fc000000fcff000000fc00
  | 1, 4 => 0xfffa0000fafacfcf0000cfccffff0000030333330000332200ff000000aaff000000ff03aaaa0000afaf00ff00000000
  | 1, 5 => 0xcccc0000cccffa000000ff00cccc0000ccdd00ff000000fc0011000000ffffff0000eeaa030300000000f0fe0000f0fe
  | 1, 6 => 0xfcfc0000fffff0f00000ffff03030000030000f0000000fffffc00000000ffaa0000eeaaaaaa0000ffaacccc0000cfcf
  | 1, 7 => 0x303ffff0000fff0f0f00000f0f3ffee0000ccccffff0000ffee00000000fcfccccc0000fcfcff000000aa00
  | 1, 8 => 0xf0f00000f0cffff0000ee0003030000ffffccfc0000ccfcbbaa0000bbaaf0f50000f0f5000000000f0fffaa0000cc88
  | 1, 9 => 0x500000005fafa0000fafffcfc0000fccc050500000500cfcf0000cccc01ff000001ffff000000ff55ffee0000eeee
  | 1, 10 => 0xee000000eefff00000ffffff000000ff33aaaa0000fffff0f00000f0c0ffff0000fffaaaaa0000bbbb005500005555
  | 1, 11 => 0x505ff000000ff0f00000000000fffcc0000ffffffff0000fffcf0f00000f3f3fafa0000fffffffc0000ff00
  | 1, 12 => 0xf0f00000f5f5aa000000ff00000000000033000300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x807063050104301040330201003
  | 4, 0, 0 => 0x807212040802011f40802111e4081d1c044021b040a408040f1a408191804417010416408150704408140413408101211410040f0a4020e040a40d010c0a4020b040a4080104094
  | 4, 0, 1 => 0x2072e0a40229040a4081c0111402012e2d42c020124410282b0a40214110a40802072a4081b18044081029284082702114252601244250721244080223044082218044082104124
  | 4, 0, 2 => 0x818012443635042b4083b0104438013a3740827043240802390440718040a438010437402070c0a436350704408103433408041e3240818141143101040a408102830408012f044
  | 4, 0, 3 => 0x4702242b40802041e44602040a402012445408024404408020e1140814044340842020444102072440204400a40801283240807180c43f383e374023d040a408023c0441404320a4
  | 4, 0, 4 => 0x207110a408513e374080e043240802500440810044f408024e1e43501044d41034040a40802044c4084b020442c024a044141c040a408070413408491c044081804404081048284
  | 4, 0, 5 => 0x38233e3740211590a408105828408570412408071811408020e28408191c04408560204402112b0a408550e284080104544080229114080153374081b04324492652374084a18044
  | 4, 0, 6 => 0x802241e4105f3e3740810580444102490440802045e42514262440802332b40802114040704320a4085d2104408105c2b4415b020440815041e4081411324025a040a408221c044
  | 4, 0, 7 => 0x865020440810341140802292840864260446301046241061280a408141c1140201330a408070c324084602114080704434042b320a410015c0a438013e604363501114082904324
  | 4, 0, 8 => 0x2074e0a42521012440869020440846043243601046841001280a40802072e408076732408100c1e4081814244103e37664083b140440804403240815010440810282b4083d04324
  | 4, 0, 9 => 0x81034284080711324100e280a408226f0442510241e4086e1c044086d041240801060446c02490444701243240810201e4081c0440436350128408010c6b40204590a46a0104624
  | 4, 0, 10 => 0x80104134254a210440207240a40111320a4081404544085a043240811593242c02072441070280a42514241a408112b3240810232840846020441801040a4082604124080207674
  | 4, 0, 11 => 0x8025804408104428436352904436730104410070c0a438703e374012f040a410010037472350128408183e124081504124080133324081504404013e37034080718244101424714
  | 4, 0, 12 => 0x2507241a402041e0a40855282b4100f110a40804593240804121a40807201a408074e3241004120a41007200a408180111408020476441024a044081514044080201754080207744
  | 4, 0, 13 => 0x810500447273012843678013340201280a40818041e40855042b408020e3340801044345501280a408020c1e408077737436463504408100e5c42702040a40802282b4080f111a4
  | 4, 0, 14 => 0x810285e40802047b408100e28408072432405013e374085d260445501040a41007247141814040a4087a070440818490441c01040a4363514044080204794251024404
  | 5, 0, 0 => 0x810703e7e5000810702840821493e375080210041e508153e123750807010432510017d370a5360810042b52510243e2b5013a371a0a508153e37405080207041e5086d04371e557013e370a536080229045107c372b0a5
  | 5, 0, 1 => 0x826015237526013e600a5250810041e5012f3e370a5080201048050801823e60510293e370a508010432165080281372b578703e3780521143e370a5073e371a0a541080104325020104320a50810377f2b547080104325
  | 5, 0, 2 => 0x25104a010453673013e3750237832b0a5021014040a508020104625361001040a5000802072441708020104500080111324360878010452c1007243750810703e125080229378350801047e1a508107c37305020104110a5
  | 5, 0, 3 => 0x251014040a508103e3787508020104865360801041a52501243e1a5020181370a508103e37855086e6f3e3751001377f0a5080201046b5410235010453635293e3754702350104525082710045840802010450810393e375
  | 5, 0, 4 => 0x63703e378a508103e605e5250814041a535013e378056c08573e3750889100111508101c010450815143e3752508100128536727801045100724370a508010437885142604370a50810143a3757208020e04508492604375
  | 5, 0, 5 => 0x810443e375020104520a508073e37885081001044d572783e37305018237830a5086d01043752c08020704508108b3a375080724371a508105d14045103e12370a50873020104508017c373256c493e371a54110493e605
  | 5, 0, 6 => 0x810070c40802013a3750810377f8e508021404405086d073e37572350e3e37508100e81375080207040a536350137835088c020104508103e371e546103e370a58d5b103e3750802010416508558c01045083e12371a5
  | 5, 0, 7 => 0x1001243e715720810282b593080201115084b103e375089202011150819020704525088c010452c104a3e3750810487c37508463e371a508460237835100124379153608021404508570437405250890100450802013e8f5
  | 5, 0, 8 => 0x857013e6050810140471508107c602b50810243740508013e374350802042b0a5100e37830a5026301040a53646353e37572088901045081001280a50801040c3250802180104508103e374c527023e370a5086e0214045
  | 5, 0, 9 => 0x802010491500081007204721001280a5013e97320a508013e7e3250896013e37510483e370a5081001379554108220204549263e370a514823e370a50810343783508100752375081001943750822020704508071821045
  | 5, 0, 10 => 0x1452371a0a5210104370a50818493e3750802101b04572780137115084602350451c013e370a53635143e3750898073e3750810013775508023e377950d014e370a508483e371a5081007377450810503e37500081004124
  | 5, 0, 11 => 0x810149a37536080d01045000802041e408020111325085d263e3756c100124375085714043750008100f11410017c600a57278483e37518143e370a5233e371a0a508010437995002510072440810233783541104a04375
  | 5, 0, 12 => 0x8073e3799508023514045089e073e3752508109d045360835010457273013e37507213e370a50856103e3750802012e045930801043250810019c115081001607f508920104325080167043252510140124508013e9b375
  | 5, 0, 13 => 0x810700128508021014115257310010451004371e0a5360810011150008270204441083e3799508023e377b508020104a05220201040a56c10493e605573e37400a50207043e0a508102981375149f3e370a56a0201040a5
  | 5, 0, 14 => 0x81014372a5000802012849302350104598013e370a525081014115021007040a50804371e1a5080278070456c080201045105a3e370a50201044e0a5000214040a408a2013e3750810703ea15081028372b508020e7c375
  | 5, 0, 15 => 0x8106401045080718043e508020701245251007040a5080207041a51001040a625085a3e371a508020137a450801041aa35271004370a502043e2b0a502013e970a5415b103e375081426371150838013e3750802013e7e5
  | 5, 1, 0 => 0x7238013e37500081814044a7103e370a5080210070c5250807041a537832b1a0a50210042b0a50810a63e375100128370a5081d0201045a508573e37508143e3713500081c010444708020124508100e33375020e3e370a5
  | 5, 1, 1 => 0x801041132557143e370a5081d1c3e375082601243757208103404508263e37a95013e37990a50807212437508a804371a510142e370a508100718045723501378350810075d045000855010441404371a0a517013e37165
  | 5, 1, 2 => 0x837832b325081014043252508042b1a50802233e375080214523750802011174508100e60835081004121e538013e37805aa08100104508103a372b5103783300a508213e3740572080214045088c04372b52510042b0a5
  | 5, 1, 3 => 0x18204370a5101452600a508013e37ac5081b183e3750802100440536080207045080204242b50814265237514263e600a5363501043e508013e37ab5080181373250849263e605083783301a57246353e375027801040a5
  | 5, 1, 4 => 0x2501041a0a50857013e375ae013e370a5363510010452508100720541086e0204525081004405080201ad37510013a370a5086e0207045084602043e526703e370a58c0104370a52508103d0450865103e3750201041a0a5
  | 5, 1, 5 => 0x7278013a375020104240a50802b20104510703eb10a508460210045081014b0375360802042b5081001af3750810070471500080d010c408013a371a57235143e375360810012854110142437508260437405013783320a5
  | 5, 1, 6 => 0x810042b715100e04370a508573e60405100b04370a50008021b044081001049c5084a213e37531013e370a50810141c04508012f3e37508210137115080201110a57801043780502293e370a56c083e37995081001047e5
  | 5, 1, 7 => 0x103e37590a508103e37b55013e37b40a50802393e3750802074a0454702100124547081001205410802140454708021404541b3103e375360201040a5081001041250810070120508963e37405a5103e37a9578013a37805
  | 5, 1, 8 => 0x2b601040a5080235070451060832b0a508023c3e3750810011f375081037111e547251001245143e37320a536353e372b5083b013e3750822020111525100701245080d02070450898013e6056e0201040a508273e37325
  | 5, 1, 9 => 0x8550201045080d02042b5101449523750860832b1a5630104378a53608b801045085b020104508021007115023e37400a5b7263e370a508021c01045000810282b408102304375000802141140810073e125080201041e5
  | 5, 1, 10 => 0x25081007115263e37400a5082104371e5100e7c370a5080201044d508013e6099508143e3743510b73e37ba51014b9370a50810233a3751001040c0a5720810015c5000207040a40801041a7150827103711508023e112b5
  | 5, 1, 11 => 0x810347c375021401040a53608100e04525085501045bb080201045081004202b5105237400a50802490104572080201335101437110a5080104320a5081007372a50857143e60508020104525080235042b5086d3e371e5
  | 5, 1, 12 => 0x8183e374050002042b0a4251004242b5081437111a508100e377f5001001280a4080207210457208106128508bc020104546023e370a50846103e375080210112b52c1001243750857703e37570ae3e370a50896143e375
  | 5, 1, 13 => 0x802101159508101486375084b023e3750704371a0a5000807180442508072104508263e371e5250810112b526b63e370a502013e110a5141c3e370a50d0201040a510012e372d5000802070c40160831a0a508491c3e375
  | 5, 1, 14 => 0x810013a6050802630104510343e370a510b63e37ba56c1014243758d104a3e375100104200a50810bd3e3750810237c3750802105a04508220104325023501040a50807043e32510072e370a50814043799525082601045
  | 5, 1, 15 => 0x27103e600a50008023d0442c0802010450801044e3252508105a045be0810012850008140432408143e9b37535013e374d5081037835e525081011595021001110a5081814010450802780111510707c370a572080207045
  | 5, 2, 0 => 0x720802042b50802503e375250104241a510233e370a50008020440408103e4f37508013e3788508043e2b32508108b3e375251001110a5080201111a5081070377f504372b1a0a508c0100104510493e37bf508100704325
  | 5, 2, 1 => 0x2510074a0450810042b3250036350104408233e371a50898493e3756c080214045086d013e375081452371a5143e601a0a56cb3103e375103d04370a508a2143e37508103c04375250801111a508020104c15080e3e37325
  | 5, 2, 2 => 0x720201040a5080437401a5081014640453608102904508013e3754501043e320a5081001c31150008460204408c201043257278233e375080210013354110072437508190201045100437400a598143e370a508100128805
  | 5, 2, 3 => 0x819210437578233e378050038013e37408573e3740508022981375086a0201045081d021404508191c3e375100124374550810440437508100e371150008141c044250810013350856023e375080704378850814c437995
  | 5, 2, 4 => 0x8100104a350814262437501823e600a57235017c375086d0704375143e37990a57208100e28572353e372b5081081372b52508101424536080201115471024372b5100104320a508573e12375080201112a508780104325
  | 5, 2, 5 => 0x81004374c508263e6040508100e7c605415b023e375081029378351001042471508021b01045410802070452c104a043754708020704508703e7e1a5260152370a508221c3e37500470201244086e020111536089201045
  | 5, 2, 6 => 0x8143e37ac5000802071140810583e3754102493e37508026f0104508023e375e54108100128508100412405100181370a508020104455932510012450201040a6250810010462510015237ba51708100104508100111715
  | 5, 2, 7 => 0x80207180450810142e37541104a3e3750802c20104521013e370a508293e3732572081070285470124371a5103c3e370a508703e37885c608020104541103e37c550801042432508104e371e578013e60805470802042b5
  | 5, 2, 8 => 0x8021404325250810074e536080104325020701040a5000802112b4aa08020104536350181375086d703e375100737110a53e37301a0a53e372b320a5080214011150857143e37508103e37c754149263e375100e3e600a5
  | 5, 2, 9 => 0x8101452605103e371e0a5000802115940864263e3750802350111563013e3762508014e376b5086e010432508a789100450201040a2d5080737111a5410201040a5470201040a508c80201045080d02011153e37401a0a5
  | 5, 2, 10 => 0x8461037835080207010c50815013e375360810140450810140412563013e608a508100e28375260104370a50810013a375089e070437572730104375072104370a50008025a0440865023e3751037112b0a50810233e605
  | 5, 2, 11 => 0x8c9100104508210124375083b143e37508105d010450008070432410493e37c15103711590a50898143e60536080201285080718010450837112b1a53602350104508027c372b5083e3740325083e371e1a5000201110a4
  | 5, 2, 12 => 0x2017c370a5081033372b50810371140508463e37325085a04371a536013e376850802141c04508140104325100752370a5083711591a507263e370a508070437ca5100104b10a572257801045105a04370a5100152372d5
  | 5, 2, 13 => 0x80214490450814863732508103e3779500080201334088c3e372b508104837835080201042a508143e6099508013e11325080d0104325411049043750889100704508020104405081004375e50137111a0a50008042b324
  | 5, 2, 14 => 0x810011132508103e37cc5080201046850810cb37405081c3e374050802040c2b5080201377f50835010432508103e121e508703e379957208020111508013e37b4508100e3a3756a013e3762521703e370a5081024371e5
  | 5, 2, 15 => 0x2012e040a56c104a3e3752508142604508b7263e3757037831a0a5931024372b590103e370a5086e1c3e375000104320a46c103e37c5508460201045100133370a50802b6010453e602b1a0a56c02493e37508021007245
  | 5, 3, 0 => 0x865100437572780133375930802070450201040c0a50892020704510cd3e370a508103c3e60508103e377b508010437ab508226f3e375080133371a508141c01045101424370a56c49263e3758c013e370a525081007245
  | 5, 3, 1 => 0x201040a8a508100137a45083e60401a508024a0104508143e37885085701043750846023e3756c98493e37518013e370a5891001040a508263e123750810523740508107c375e5103e60400a5081424371a50810703a375
  | 5, 3, 2 => 0x9f013e370a5000802074e40810072e375103e375e0a5086d143e37508021486375080214040a5081014cb375930124371a5720801043250810ce3e375100b3e370a50826b63e37508983e37405930802042b5089202042b5
  | 5, 3, 3 => 0x7208550128508143e3754541493e371a508020104cf541080201115086910043754108573e3754708020111508020e3783508190214045360810013357278070437508020701115410201042450857073e375084a2104375
  | 5, 3, 4 => 0x17080104325021452370a50826013711508100104d05720802012850822021404508072137115100437590a57202350104508263e37c55083e374099510074e370a5930201040a50802c001045920201040a508020704325
  | 5, 3, 5 => 0x72013e3768570823e370a50802042b32508013e3713525080d014e5080104863253608100704508100704125142652370a5080437591a56c10490437508100104d150008100e284084a263e3750810043e1250810233e375
  | 5, 3, 6 => 0x80204112b510145237ba50025101424410d33e370a5081001ad3750802043e1e508025a010450810297c37500081801044be08020104525082101045d208020104508213e371e5
  | 6, 0, 0 => 0x819100104376be0810703e3760802143e373263608013e37326d20810703e3766c0810140437600720802010452c0810073e37608100e3e37806b6013e371a0a6087310013e376007278703e3750810b601378360810010437c16250810017c376000801043e325
  | 6, 0, 1 => 0x72100104370a60801523e371a67208780104376088c10013e3768408100e3e3760008143e379956c1014493e376086e013e373260863103e372b60810013e37166000810010432508a789103e376720810143e6061049013e370a60810b7143e3764102013e370a6
  | 6, 0, 2 => 0x8a710703e3760810703e3780672080104371a6360235013e376081910073e37608100137112a6360810143e3760810143e123767208013e37a0614013e371a0a608021001040c625081001047161078013e600a6081d1014043760849013e371a60810073e370a6
  | 6, 0, 3 => 0x10013eb1370a641081007043764708100704376007235013e375722578013e3766310013e370a608c910013e37600471001243757208107c372b6086e10013711610143ed4370a608105d013e376410810016083610013e601a0a6be0810017d376003e372b1a0a5
  | 6, 0, 4 => 0x83e372b32500103e37400a50810010437456840810703e376410822103e3760863013e371a625081001243e60802141c3e37600103e37300a50814013e373260008103c3e375082210073e37608351001378360810017c370a641086e103e606081014b63e376
  | 6, 0, 5 => 0x83e37401a58d08100137836086e1070378360008020701045080214493e376840810d33e3766c0810493e376c608100104376084635103e3767210017c370a647081004372b672103e372b0a6080d013e37326000810073711500083e37301a50802013e37406
  | 6, 0, 6 => 0x8d086e103e37608d610013e3760802013e3768608013e371ac1608104a143e37608d510013e37608101401371169308021001046367208100104600410802010450826013e37406250810010420600470802010450810143e37c566c10143e370a60835013e37326
  | 6, 0, 7 => 0x932508100104610070104370a62508921001046000807210437500013e37320a500081037112b52510013ed40a6084602013e3766c08143e371a60802b6013e376410810143e6060008103e371e508013e371a0a608020137830a6081449263e37672081001377f6
  | 6, 0, 8 => 0x1d10143e370a60000080201114083510143e37641100104370a647100104370a6080104371ad76250814263e3760810012e3e376be081001378367208103e373067278013e370a608c81001043766e10013e600a6080d1001371161070523e370a60008260104375
  | 6, 0, 9 => 0x822020137836080201043e3260008105a0437541080104371a647080104371a672013e371a0a60810013e37a96000810371159510b6013e600a67208103e3740608070104371a62210013e370a66a10013e370a608141c013e376100104370a2d60892013e37806
  | 6, 0, 10 => 0x7208920e3e3760892023e372b6081001523e6066310703e370a6080721143e37602013e370a8a6013e371a0a806410810017d37608100137838068d0810143e376933510013e37600100137110a5085710013e3768910013e370a6000807263e375081070017c376
  | 6, 0, 11 => 0x103e602b0a5080210010411608d810143e376000821703e37536081001043e6081023013e3760802143e370a608101401523761014013e600a67208013e373260857143e3740600080137111a50802100104326081049013e606000802017c3759308023e372b6
  | 6, 0, 12 => 0x810013337508100104372a600083e602b1a57208100e3783608021037832b62508100104116081001043740608101452370a600107037830a50810703e379160802013e37cf60814263e370a60814013e601a6081902143e376be0810143e37672080d0104376
  | 6, 0, 13 => 0x810d9013e3760810013e37d06082202143e37600087037831a5720235013e3767208100137116086310013e6060810143e37ba663013e370a8a608101449043768d0810703783600000801043240810013ed47169302013e370a60802c0013e3769202013e370a6
  | 6, 0, 14 => 0x810b6010437693100152370a60810073e374060810da013e3760810143e37806250810018137600080201040c508703e371a0a60810013ed13760026013e370a50008101424375720810483e376720892703e37625081037832b61708013e3732600088c013e375
  | 6, 0, 15 => 0x86e10073e376000818013e3757208103e602b6be0802013e376000889100104500013e601a0a541013e371a0a610012e04370a6d20802013e37602100137830a60814013e379960008103e604054108103e3740608023e372b3260801863e373260810243e372b6
  | 6, 1, 0 => 0x6c0810703e3763608103e372b60822703e371a6db0810013e37625100137830a66c0810143e606360802293e37693081007043767208107037836089210070437600931001243750810013e60c16720810017c6060810013e37bf60810703e37a062210703e370a6
  | 6, 1, 1 => 0x720878013e606103ed4372b0a610b7013e370a608013e373216608104a010437608dc10013e3764108013e3732602013e37320a625080137831a6004110493e3751001243e370a60008103e375e5360810017c3769308100e3e376410810b63e376080104371aa06
  | 6, 1, 2 => 0x930802010450008920201045081d10703e37608013e7e371a608101404370a60801243e371a6081037832b0a6081d10143e60608103c013e37693081004372b608921004372b663100137830a6081426703e3760802013e378067210013e600a6100104370a8a6
  | 6, 1, 3 => 0x4708100137116250827103e376840802013e3761014493e370a60810074a3e3760210143e370a60802013e3762608100701371163610013e370a64110010424376720863013e376170802013e376360878013e3767208013e601a6000810074e37510013e37400a6
  | 6, 1, 4 => 0x810d9703e3760863013e378060814493e371a693100104370a67208020e3e37692100104370a62510143e370a6080201863e3763608013e371a63608020137836080201043e0a6080d10073e37608013e37401a60802013e376b6410235013e3764108100137116
  | 6, 1, 5 => 0x85b10013e37608021001040a6930810d33e37693080104371a6b601823e370a62508143e371a6080721010437608101c013e3761078703e370a6013ed4371a0a6081001d43783672081001283760810013e37dd6367278013e3760810013e371e6086e020137836
  | 6, 1, 6 => 0x8220201043e60810013e374d6410810703783610703e371a0a66310143e370a60010073e370a50810013783716080d103e372b60072780104375a50810013e376000857013e3750008107c372b508105d143e37608b6013e371a6087302013e376080137831a0a6
  | 6, 1, 7 => 0x8bc10013e376080726013e37608103e3740a9608100437112b60008073e371a5013e371aa00a60802013e371660008020104325bb0810013e3760810043e371e608105a01043768d0810073e376be081001043760201523e370a60835103e372b625081001040a6
  | 6, 1, 8 => 0xd10013e370a6360802143e3760010017c370a5250890103e37693103e372b0a64110013e600a692103e372b0a60827103e370a608220210010460802143e374066c08103e374060857103e3740608021007043e608100704371e60008020104115000826013e605
  | 6, 1, 9 => 0x81001377f593083e372b1a60810143ed437608100104378064108013e601a608de10013e3763510013e370a60814263e37406086e02143e3766c086e103e37600080237832b525081007043e600080210140450036081001045720810013a37600251001243e5
  | 6, 1, 10 => 0x25081001044e60810143e377160835013e371a608023501378360025081014045080210043e2b6081d103e3740608143e371a0a608023e372b0a6720810073e376000802018137510010437110a60263013e370a60810013e37df6086310013e376720889013e376
  | 6, 1, 11 => 0x8d10013e370a608100104376b66e10703e370a6250810043e2b68408100104376be0810017c376410822023e3769308103e3730608010437111a600081007243750892103e3730600081426043752c0810013e3760810013a3780610700137830a6006c10493e375
  | 6, 1, 12 => 0x85710143e376021001043e0a68d08013e371a60810013e370a60810703e371e61070b63e370a6084602353e3767208100e04376081014012437693013e371a0a60810143e37a960008103e1237500013e371a0a500020137830a50802013e3791608700137831a6
  | 6, 1, 13 => 0x810013a3e37636080d013e376250810013ed46081014493e606251001043e0a62c081007043760810017c37806000846103e375087310010437608103e372b806be10013e370a6081910013e3760801823e370a608100152379160810013e60406085b10703e376
  | 6, 1, 14 => 0x8100160830a62202013e370a66a02013e370a6250801043e1a61014703e370a6086a10013e37610013e370aba6080235143e376360835013e37610010452370a6081049703e3767210013e370a6081070523e3769308013e373260810013e37e060892013e37326
  | 6, 1, 15 => 0x810013e8f37610013e370a8060814703e371a60008100e378350878013e37806081014043740608100704370a67208020137836088c100104376000827023e37525081078010460810b6013e6068408103e372b641086e10378360802013e37a0608b310013e376
  | 6, 2, 0 => 0x86e101404376000849263e375930235013e376930810013711608100e3e370a6089210013711608191007043763608100181376410810073e376470810073e376081001378332625081001041a67208100e7c3766c0802013e37608013e97370a60002143e370a5
  | 6, 2, 1 => 0x8410013e370a6081004372b0a608013e601aa0600101452370a500720810012856c0826013e37610013e370a62663100104370a608021001042460008013e973250810013e37e160810703e37df60014263e370a5086310703e37608013e371aa3608013e371a806
  | 6, 2, 2 => 0x72100e3e370a6000821010437510523e372b0a602103e372b0a600080201040a54708103e372b62508100104246081d02013e376086f10013e37600081c013e3752c0810703e37600080d014e37536080201043e6081064013e3767278013e378060810013e37456
  | 6, 2, 3 => 0x720810343e37608100104379160810143e600a66c0898013e37600703e371a0a50810c2013e3766e100137830a60810143e37bf68d10703e370a6000810017c6059308103e602b6410810017c376000818143e3750892103e602b6086e0201043e610013e600a8a6
  | 6, 2, 4 => 0x81910703e3760810143e3732625083e372b1a61007013e370a63625081001046000807213e3750863013e378a68d08703e371a610b60137830a6081001043e716720802143e3760810703e37c16720810707c376db0810143e37625103e372b0a63608021001046
  | 6, 2, 5 => 0x720810233e37693081001523769310013e600a600081004371e5080104371a0a625086e10010469210013e600a610013e370a2d610b7143e370a64710013e370a6a508103e3740600082202010450278013e370a60008573e3740500080207043e57208920104376
  | 6, 2, 6 => 0x8105a3e37500080201044e50810012e04376410802013783601523e371a0a602013e371a0a64708013e371a600000802140440810493e374067210703e370a6720878703e3760802103e374060807013e371a6080d1014043760810143c3e37663103e372b0a6
  | 6, 2, 7 => 0x8103e372b9160810019a3e37625013e371a0a6363510013e3767208703e371a6000827100437541086e023e376000802043e2b5007278013e6050810233e378062508103e374060810010437a061007043e370a69308013e601a6000802100704510143e37400a6
  | 6, 2, 8 => 0x1014b63e370a608023501043e608107807043766c08100104376084602103e3761001044e370a6be0810013e6063608023e372b600101404370a50807043e371a6080210140104610b8013e370a600250810070456e10143e370a6001037832b0a508143e37401a6
  | 6, 2, 9 => 0x6c1049013e3760863100137836080210013e1160810141c3e376080d0210010467208923e372b600081404371a5250810140104608103ed4372b60810b7013e37610043e372b0a60008a7103e3750810143e371e60810013e7e376000837832b1a500080210042b5
  | 6, 2, 10 => 0x720835013e37608043e372b1a6470810012437608103e372b7160802351001046a50810143e37600250810042b5000857143e375000201043e0a50810070124376083e372b1a0a608100704371a60008013e37995081426010437672080d013e37663013e371a0a6
  | 6, 2, 11 => 0x6e02013e370a6000137831a0a500021001040a508013e371a916000802780104508103e37300a6410802143e3760810013e608063602013e370a60810013e123760810013e372a6250810013e11625080d1001046081d1001043766c0810073e3760008103783305
  | 6, 2, 12 => 0x80201041a50810013711746084610013e37602b6013e370a6081d10073e3760802013e97326000814263e605410814263e376d610013e370a6720810140437608103e37400a60810013e376860810013783c167292013e370a672081037832b6080714263e376
  | 6, 2, 13 => 0x10780104370a610012e3e370a608b601823e3767208103c3e3764110703e370a608021c013e376000810013a37541081d103e37608013ed4371a6086e103e37c1601043e371a0a6000826703e37500088c0104375840810013e60600251001040a51007703e370a6
  | 6, 2, 14 => 0x86e1001608360027103e370a508100424372b608013e371a716086310143e37610013e37a00a672080201043e60008013783325080d023e372b60810b63e37c1600250801041a50807703e371a67208100e3e6068d250810010463608b8013e376085b02013e376
  | 6, 2, 15 => 0x6c10013e370a63608100e3e3760822100137836bb0802013e3760008020104245086e1007043762c0810143e376081001043e326080249013e37608013e37320a6080201523e3760802353e372b6100104371a0a60802013e374d672100137830a64108703e371a6
  | 6, 3, 0 => 0x10010424370a672250810010460810143e37c160d02013e370a61426013e370a66c08013e371a61001523e600a600143e371a0a500023e372b0a5084926013e37608104a013e37608bc02013e376720802100104641086e10043760810013e37c560214013e370a6
  | 6, 3, 1 => 0x810013e37cf6081001b03e376081814013e37600086e020104508010424371a6081910143e376080263013e376411001243e3760810143e604060822013e373260235013e370a61d10013e370a608100137110a60036080201045250826013e37610140152370a6
  | 6, 3, 2 => 0x723510013e3766310013e600a610143e370aba60810074a0437600081001047154108101404376470810140437608c010013e3767210143e370a6086e10143e60600081060832b50010013e370a50810143e37e0670013e371a0a60008143e373250810703e37406
  | 6, 3, 3 => 0x802013e37c16720802017c376000008020704408107037830a60810783e37306411014493e3767208023e372b6080721013e376080d1007043766e100104370a610d9013e370a608103e602b0a608b310143e3760008023e37405082210143e3760001823e370a5
  | 6, 3, 4 => 0xd20810013e37608103e37301a608d810013e37608103e372b3260008101437115003635013e3756c0802143e37641080201043e647080201043e608100104371e60008263e374050008100e7c37510b60104370a6081070b63e3760857013e3740608020701043e6
  | 6, 3, 5 => 0x416e103e370a6080721043e3766c0814263e37600100704370a508103e37112b6080d1004372b608021007010460826013e370a6000846023e37508c2013e3732608105a013e376081902013e376000802140104500100160830a50810013e6091641100137830a6
  | 6, 3, 6 => 0x7208100133376000802013e11508221070378360008141c3e37500080d020104508100104523767202013e370a600013e97370a500080160831a5081014643e37641080137831a64108021001046360810293e376470802100104600000802042b40078013e37805
  | 6, 3, 7 => 0x8013e601a0a610140104370a610013e37e20a64110b63e370a600080704371a5250810070104600100e3e370a5086a02013e376bb08100104376081d02143e3766c081d103e3760810013e37ba6720892013e606081049010437608703e371aa060810073e371e6
  | 6, 3, 8 => 0x810013e37a360810013e37806000810707c375001004372b0a56c0898143e37610703e370a8a69308100124376dc10013e370a68d0822103e376081007210437608104a703e37610013e37320a6412508100104600080235010450878013e373264725081001046
  | 6, 3, 9 => 0x85714013e376000827103e60500000201040a40025100104245081007493e3760810013e60a063608020181376080201378332610013e37110a60d100104370a60810013ea13760810e3013e37608140104371a6360892013e3760008021001115720810cd3e376
  | 6, 3, 10 => 0x720810070437600081014523750010143e600a54110143e370a602013e370a6260810013e37626086310010437608013e37111a6080d0104371a67263013e370a6170810013e3760025081001115410810493e3761007143e370a67208100160836000804372b1a5
  | 6, 3, 11 => 0x81001863e3769310703e370a636081001378369210703e370a62c0810010437608026f013e3760063013e378a508103e12374060807143e371a60810013e376b6413510013e376250810b8010466c0810013e60608107801371160810703e37cf6000810233e375
  | 6, 3, 12 => 0x9308703e371a6000104371a0a51001d437830a6080721703e3760802c2013e376000810043740510d9703e370a67208103e375e6081426013e60608100137111a6086e103e374060810013e608a60008143e601a54108143e371a60810523e372b60008103d04375
  | 6, 3, 13 => 0x81d10013e60672081004372b6
  | 7, 0, 0 => 0x802013e371a600720810703e37600930810013e60641930810013e37700089210013e60647930810013e37741089210013e377001001523e370a6000210013e370a600470810013e37600080278013e3760810b6013e370a700081007013e376086e1001043e3770008100104370a6086e10013e370a7
  | 7, 0, 1 => 0x80201043e5080d1001043e37772080210013e377000810043e372b60008103e372b0a6006310013e370a600081001044e37600000810140437500086e10143e3760000081037832b5081014013e370a7002508013e371a68d250810013e37700081007043e376000810143e37406002510013e370a6
  | 7, 0, 2 => 0x801043e371a6000810013e3771600002508100104500081007703e3760008013e371a0a600720892013e376000810013ed4376001001043e370a600086e02013e3760000080137831a500000802100104500360802013e376930810013e379170000100137830a5000810013e3791672250810013e377
  | 7, 0, 3 => 0x81426013e37641080210013e377000008143e371a5000008023e372b572081001043e3776c930810013e37700080214013e376006c0810013e376720810013e370a7000010143e370a50008100104371a600720810013783600000827103e375000810013e37a0600081078010437600410810703e376
  | 7, 0, 4 => 0x81001608350041081001378360010013e371a0a6001078013e370a6250810b8013e37700086e10010437600720810143e376000002013e370a5000870013e371a6001070013e370a641250810013e37700080235013e37600081d10013e37647250810013e37700081001042437600080d02013e376
  | 7, 0, 5 => 0x80d1001043760000081004372b5000810013e3732600081014010437641081001043e37700720802013e37647081001043e377000008013e973750041086e103e376000810013e600a608100701043e377410810013e370a7000008100704375410810013e37c17081014013e3740772081070013e377
  | 7, 0, 6 => 0x36720810013e37700410802013e37600081001523e3760810013ed4370a70000080104371a50010b6013e370a600930810703e3760000100104370a500089210703e376006e10013e370a600000810143e60500410810143e37600081007143e376000000080201044250810013e37717000810013e37116
  | 7, 0, 7 => 0x8103e3740572081014013e377000008103e373050810013e370a8a700086310013e376000810013e601a60000083e372b1a5000814013e371a600081078013e60693250810013e3770000103e372b0a525089210013e377007208100104376001014013e370a693080210013e37700081049013e376
  | 7, 0, 8 => 0x4108100104376004708100104376007210013e370a600720878013e37600086e10013e606000810070104376000008013e37325930810013e370a7006c0810143e376089210013e370a7000810013e370a6000810013e37c1600720810017c376007208103e372b60000013e371a0a5080210013e37327
  | 7, 0, 9 => 0x810703e370a600930802013e37600089202013e376720810013e3780700000810703783593081070013e377000008103e602b508921070013e37700081014013e60608100714013e377be720810013e37700000810013711500088910013e376007208013e371a600082210013e37600081d10143e376
  | 7, 0, 10 => 0x802013e3732600081001243e376250810013e370a7be410810013e377002508100137836081001523e370a7080210013e370a700082210703e376000008013e601a5004108013e371a60008021001378368d410810013e37784720810013e377000010013e600a5004110013e370a600000826013e375
  | 7, 0, 11 => 0x810b6013e3760008100137830a600930810010437600089210010437600250810143e3760010013ed4370a693086e10013e3776c081014013e37700081014493e37600080210143e37600360810013e376000810013e37406086310013e370a708220210013e37700720810013e60672410810013e377
  | 7, 0, 12 => 0x250810013e371a700081001043711600083510013e37625081078013e377000810143e370a600080d10013e376009308103e372b600410810013e606000892103e372b60010013e370a8a60008013e371aa06000810703e371a600000810073e375081d1014013e377081001043e370a700081078703e376
  | 7, 0, 13 => 0x25081001043e636080210013e37700be0810013e3760008021001043e600007278013e375000802013e370a6009308013e371a6000008013e371a5000008020137835008d0810013e37600086e10703e376081070013e370a7009310013e370a6009210013e370a6000010013e370a5000810700137836
  | 7, 0, 14 => 0x84930810013e37708101449013e3776c410810013e37708021014013e37700840810013e37600000814263e37500000802143e375000810013e3780625086e10013e37700082202013e3760810013e371a0a700081014703e37672930810013e37736250810013e37700720810013e376081078013e370a7
  | 7, 0, 15 => 0x8023510013e377002508103e372b6000008703e371a500086e100137836008d0810703e376080d0210013e37725081014013e377007208100e3e376000802103e372b6000010703e370a5
  | 8, 0, 0 => 0x810013e371a6081078013e376000802013e375081070013e376000810143e375081001043e3760810013e370a60008100137835250810013e376080210013e376000810703e375930810013e376089210013e376000810013e375000810013e605410810013e376
  | 8, 0, 1 => 0x720810013e3760008013e371a50010013e370a50008103e372b5081014013e3760008100104375086e10013e376
  | 9, 0, 0 => 0x810013e375
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc3ff3fff0ffff1fc3fffcff0f3c0e03c003c7ff924cce03f03cfff9e7
  | 0, 1 => 0x5db427933380900f3fffcf3c7f0924cce03f60000f6db0c001b6ffff0924
  | 0, 2 => 0xfffc3ffc3800000f1ffe49fbbe0ff80e03db6d46df9270c03c30fc3ff000
  | 0, 3 => 0xf3fc3ffc000f003feffffe383e0920fdfc3f903c00ffffffffff3c7f0924
  | 0, 4 => 0xfcfc3f0383e0000fffc2493cff0924cce03f6ff7fffe4f0fc0003cff0924
  | 0, 5 => 0xc0e3e403cffffff00001863fff0ffc331fc0fc3000000cce02403cff0924
  | 0, 6 => 0x51b42493ffff924f1fc249377d0924f3fc249038006dbd1f7e490882f01b
  | 0, 7 => 0xfcfc3f6e8b60e38fcfc3f03bbe0920f1fc24928b60efbcce03f6fc3f06db
  | 0, 8 => 0xfffc3cf3f7f0fe40003c30ffff09240e001b63f7f0fe4fffc3f90441f007
  | 0, 9 => 0x73bfe493c3f000000001b6c000f01bfdfc3f93fff0924eef8248377d0924
  | 0, 10 => 0xf1ffc01ffff0ffcf3ffe4907c1f6dffcfc030e8b6fefbf1fc0013bbe0920
  | 0, 11 => 0xeefbe48ccc7f024fffc2490300f6dbfdfc2493fff0fe40c000303fff0924
  | 0, 12 => 0xfffc3ffc44106dcfffc3f93bbe0920f0ffdb6c000f000fffc3f92b92f6db
  | 0, 13 => 0xf1fc2493f3fffc0f0ffc00ffff0ffc0c00030fc7ffffffffc3ff0380f6db
  | 0, 14 => 0xfffc3ffc080f01b0c03c000000f000f3fc2493ffff9240003db6f77d0fe4
  | 0, 15 => 0x5d27c4117ed0924a2d838828b608200203c06fc7f0924331fc093c3f0000
  | 1, 0 => 0x203c06ebb60efb1107db7ffffff3c5d27c71f038f000a2d8208000006db
  | 1, 1 => 0x51b43ffd3080100fffc3f93cfff924eef83fec000f000f1fc24903c00ffc
  | 1, 2 => 0x5fb43fffc7ff0045d27c71176df924fffc3cf3cbffe380003c30ff3f0fc0
  | 1, 3 => 0xe0fbc003c3f0000fffc3f9176d09245fb43ff28b6fefb0e003fe3c3f0000
  | 1, 4 => 0xfdfc3f92cf7fe3cffffe49d749f1040f002493c3ff00351b7e4fc3c00924
  | 1, 5 => 0xa2d838ef43df000a2d83bec3c00ffc0c001b6ffff0924110400133f80ffc
  | 1, 6 => 0xeefbffef338ffdb1107c0103000fdbfefc2483c7f092451b7e4928b6fe3b
  | 1, 7 => 0x3c00ffffffe4cce03f0fcff0f3cfffffcf000006d8a2d83be3c3f0000
  | 1, 8 => 0x331fc0f3fff09241107db7ebb60ff851b7e4933b80fdb0003c06fc7f0924
  | 1, 9 => 0x200006f77d0fffeef83ce0882f000b3dc38f03c0fffff0ffdb6fcff0f3c
  | 1, 10 => 0x3003cf3f3fffdbf0ffc30d46dffffcce03c03fffffe451b7e79c380f6db
  | 1, 11 => 0x3c06fc3ff01b0000006fcbffefbfffffff3338ffc3ddf7fffffbff920
  | 1, 12 => 0xcce3ff6d42df0000000030c0400007
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc8fdfff41c00002f802000003f3f7d07fdffffe3ffffdc8e13f000004080
  | 0, 1 => 0xc8b56fb72384480f8fffff403f3f7dc8fdfff403f7ffd0700000bfc08002
  | 0, 2 => 0xff0200081c00002ffffffff23e6ff837020008ded9b6fff03020be3ff490
  | 0, 3 => 0xfcfdf4dc08002f8ffffe323e6ff8c8fdfff41c00b6ff8fffff723f7ffd
  | 0, 4 => 0xf8e33f0323e6490ffb66dbc0000000c8e13fb7e3ffffdc8fdd24002d1b6d
  | 0, 5 => 0xc8fdfff403f7ffd00fcfdf7fffffff371ec0fffc08002c8e13f0003f3f7d
  | 0, 6 => 0xb46db7ffffffff802000323d5fed00fcd0401c00002c8fdfff4dc2a012
  | 0, 7 => 0xf8e33fb40362e38c8fdff4323e6490f8fbbfe00362f7dc8e13f03e008b6d
  | 0, 8 => 0xfffefdffe38cfc00001020323f749000000003e3ffffdffe33f08dc19007
  | 0, 9 => 0x37beedfc03f341000000000dc7b03ff8fbbfe32000000c800000323d5480
  | 0, 10 => 0xffffd25fe3eeff8f8fffff4dc1900707fcd04803f7ffdfffb924b23e6ff8
  | 0, 11 => 0xc8044014dc7b012c8b46db7fc0c082f80200032384fc0c801020323f7ffd
  | 0, 12 => 0x7fcfdfcdfeeffaf8e33f0322c0b68f8fffff403f7ffdc8fdfff7fd2e492
  | 0, 13 => 0xf8e33f03e3fffd0ffffd24bffeeffa0700000be3ffffdf8fffff41ff7fff
  | 0, 14 => 0x7002dbcdc08002ff03020be00c080f8020003ffff4920049924323d5fed
  | 0, 15 => 0xff2742081ed1b6f00d8b8400362410071cc0ffe3ffffd371ec0ffe008000
  | 1, 0 => 0x70880481f62e3a37066dbfffffebaff27471f23f749000d8b8e00000b6d
  | 1, 1 => 0xb46db72084080fff77fbfe3ff490c8f9bff403f7490f8b66db40000b6d
  | 1, 2 => 0x7b46dbfffff492ff27470bfeddbefffdab8ebe3ffeb800254717e3ddfc0
  | 1, 3 => 0xc8fdd243e3ff490c8f57fb7fed9b6f00b46db40366eb800002da3e3ee490
  | 1, 4 => 0xf8f77fb4df7be3aff06401ffc9d1c707002dbfe3ff49500bcedf41c00002
  | 1, 5 => 0xd8b8f723f749000d8b8e01c00b6a07002dbffffbf7f3702000b2384fed
  | 1, 6 => 0xc8fdfff723f7ffd370640080000b6df8020003e3fbf7d00fdfff40373e3d
  | 1, 7 => 0x44017fffffd2c8e13f17e36ae38fffffffc03e6ff800f9bfe3e2d9000
  | 1, 8 => 0x371ec0ebfffb41237fffffc0362f78f8b76fb73f84fc2001cc0f7e36ae38
  | 1, 9 => 0x700000b23d5fedc8f9bae0dc2a01237dab8e8dc08b6ff8ffd243e3fbf7d
  | 1, 10 => 0x2db7e3ffffdf8ffd75403f7ffdc8e13a03fffffff00b56fb41d26492
  | 1, 11 => 0x88043e3ff4bd000000b7e3ffffdffffffeb2395fc5c8fdfff7e3ff490
  | 1, 12 => 0xc8e9bf4003f7490000005141c00007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 228 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 228 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 228 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 228 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
  | 4 => 231
  | 5 => 1661
  | 6 => 2544
  | 7 => 546
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x48ae2962486bea4347b69e45474c44a447204fea46d815ae454a0f9542e98a69426fa87e425cceb23e4e1cc23d184eb83cdf8a823ccac17d3b7aa9b33b702f823933d6d7382714c637c69bde378b691f37032c7436feea1836a11d5c36334dde32df6ade32d747da31c577fa3044556c2fd5bd282d563aee2be676e4287decfd279373472726db5426929e1925a7e76424dfeace248834642370c36b1fbd3d891dd4fd461d531df61d4a19691c9c41bf1c730fa51c10bb2414f587f914f32f321216058511c5377f0f1ccc0c0ee6236b0ee494260e5011000bc2b9780afec4cc06f607e9068341ce06395a0304a24bdd044db24e0375223e030de58c0256d69a
  | 4, 1 => 0x91b557989189364c9141332f90efa75a90bca7329068278f8e0f3c328d423a768c52ca2d8c2e207d8b493fc48b031c9589eb123f89d0190c891920eb8917207489089c4986e92d2e8577065884f0d4aa8313849c802fe9f1802131067dc8c7507da030367d3a25227c0df4b07baf0dc87b4f1bf17a3dd4e975ac57e4712ee41b70b77b607040db856f2263b46e11069b6c71339c6a381d3268ff4a4968429c63674a545566c0637e66a72b3e64fabbc4646e9805631e1c5562fab9c761b7525f61abd3cc5e20a2df5da2f4a85d66f5395c9688a65bd060e154667f2953f8518253210b8c5303c6da5193da454e75be6b4c6286eb4bd2e69a4bba35ea49c0e056
  | 4, 2 => 0xd61dd266d447a9b6d3e1dfbed35a975ad338267bd2d6b870cfb4ddc2cef6b22ecbf74f16cb8dde0acb09f11dc796fdb5c785df34c490a2a1c2cfd6aac1980e46c0a3d62ac01db71fbfd8d263bf29dc78be8b1598bb37e4a9b6243f3eb4d61475b3ee940cb22bfc6bb1cd9fc6b08d9f2db0344490aebe4cd4ae4447e0ac03765cabe3ac5eaa83aae2a8b94878a786e3e7a56e2b64a4f153f8a1c16189a1721198a146ed5f9fdf7c769df874f99df234a29d822efc9d32409b9cfa94599bd3d6979b3d19379b08fe709aa806be99b23d7d98fa79a19742c4a89675c45c9659546a961bb02395c4edec9562027d9374f76c92bbc85b92b990089286945091beaf8c
  | 4, 3 => 0xffe863c8febb0bcefe4ae43cfae45d9afadc3a96f8fb1648f8e919d5f8834f33f8720014f607d8f4f42a4ab5f3218139f2d3f3fef04ae2b1ef6ce1c9ee40cdf9ed0c5ef5ece09513ecc96fe8ea476e46e94aab23e895ebfae86db58ae820284fe768c45fe662a7e3e49689dee3deb9a2e3bdd939e1e031c7e0e04809e013696adfcf7e66df81f12bdc60167dda9166e5d9bc6ecdd9716753d941faa3
  | 5, 0 => 0xacffbc40aba712b0ab94ae50aaa42890a78c6890a78a5e60a5a2dbf0a430a2c099680aa098d59870974aac8095ff27b094a6fae0941f5fd090931cc08e9c98a08bfcdd708b9c4e90883ce49086db43307f02b2907b6bec807a3f67c0779e1440724aadd06fb9ad006c8027606ad2f8d066a718c06553a9f06475f4d063413710631958a06183d64061492c905f7c81905df676f05c0dd8c058df9f5058093a404de0fdf04d83d200470ca990453a3fb03e5fed803debff503ae00a4034c6fee02df120102ccdc7002c265e302b12d4d026a61aa0243d8e0024301bc020de59201be2a9c01154d8a0109349e0106449a00e0c4df0049098e0018571400059804
  | 5, 1 => 0x156b2f581564369a153025fa15102d6f14a24afc1480220a1445b0d6142a76b01405e14b13f4606113edc3e413c5f6e113ad5d94137fdc2e13159bae12dc87d712cc991c1254416f122cd5da121a8d4711d9cd45114b5f97112e560e112b6fc110fae6d210e6964310bf14d810ab93c81066a034105a85051041f99b1001f6ae0fbf616f0f8849140f8615460f7400170f70d7d60f6ba50b0f56bd430f49110e0f4519140f2bf1fc0f0aab120f076faa0efdcb670ea65c550e4f55990e44e3c10e150ee20ddbd8dd0d9e42030d8d743f0d638c720d16a48c0d0bf2cf0cf7a48f0cb7c8ca0cab994a0c986a910c1dba490bdf91f00bcff91d0b7ad2900adca5f1
  | 5, 2 => 0x1f9c9feb1f8d754b1f78654b1f6e5f8e1f5c702f1f40027f1f0c288c1ef97c851edc7c441e8492181e76a08a1e7334c91e62c5841e3f81531e2f8b5b1d7ec17b1d4598cf1ce40d271cd54d961cb048c41c8009fc1c7ab7341c768c441c5d86811bce423c1bb548441b9605fe1b8d3af71b54c5dc1b168ac81ad5ff031a970b421a5cf1c319fcdcbd19f5399119f528a819cca96219c5d01e19b731bc19ad0544193465c91912023118dd5d5318d13eb518ce1b9018af0b81187740df183bf0b2182680381819c3cd180b97f417e440d017c851ae17a20de1177c78d1176aaec417468ce116feaaee16f7d93916daf36216a1871a1603302015ea37e515d42456
  | 5, 3 => 0x2a8b2dad2a7ddc2c2a79187e2a21f50b2a1335232a0eecac29dc071b29b92e4229ac7d4c2992ad56299047f3297a67ca2955e81029126df62911035428fe883828fb2acd28c87b0728be655028bcc5ee28bc154928ba3aa62837be2a27ab665727a974732797250827786917272dde8c272d6c0526facd8026f3143b26e8bedd2688829926357008259d7a832566673f2562a32b254e7fe825214b8224d00ea724a791cd24880f622470159a246fe43123c29b162370e670233c62cb231f330a22da4be722b88f4b22176e3821ecf6892183bde721131c2720daedd020da27d620c76c6020c261c120a549802069408f2052800e20513bf0204c145d2007819f
  | 5, 4 => 0x3302150332df63cf32db1b5832588e67324bcc6b3222b2903215734b3208265031cb397631c75979317acda03167b20b31213efe3116592930fc0bc630ce91d330cb243530c019ca309806d5307f1839305146323023fc8d301dcbdb30160aff3015a8e0300d7d1f2f3f92102f2513772f08278d2ee6e79c2ed820f52ecec8092ebe1d252eb5d9502e7a5fa82e3432a72e2d4e0f2e1f74712e1b661c2e167e1a2dda31452dc209702dc1003c2d90204a2d689edf2d207b7b2d0d630f2cfec27a2cde22a82cd6df882cd6377f2cb9a7fc2c77e3812c60d23a2c5d2e282c46dc782bf8ce082be1a9422bb348812b8df3852b6f25922b4efb0d2b18045b2ad03f37
  | 5, 5 => 0x3cc5caa93cb2c7613caa2d903c92c84b3c8e60453c7ed71d3c7327da3c30b62b3c2e994f3c0ee9613bda47ae3bd074a13b8e36f83b8ac95a3b7eefe43b79527c3b576e793b4355ed3a90ef8b3a81bde53a5fabd13a0a0fc239e087ec39d24c3a398628fe396cdb2a39071088390151de38f7115d38bc47ff3882f81e383be46c38398eed382ee31f380a922f37e75f93378bf5cc377c073f3748bf46371a0e623706819d36f88c1d36f5378636dcd79e3685bd7d35ffa47d358dd6683575eecb353eee5e353069f1352f80073504006b34c60efb34be9d7f34b7abbb3442220e3400cc0834006b0633be2d5d33b42f11338caafd336e2a71336e065533044071
  | 5, 6 => 0x4766eadd472985db4700e11446f5e02246d429b8468f1ef0465417d64643a326463e9509462aaf8e4617139e458ae220455f6c594530ff6f45195c4c44a5405e4479a9dc4420a6d9441f5ad644067e3643ec7e7b43c997d64360c3c24344a89d4317faa542c619c542c1561742553b0342260177421d670141e96a3f41d2a28d41bbedcb417f6c2b41630b9a412a645040d6c0db40c95f8a40b64eaa40b5ff9040a550654076c7e74047e54f400ff88d3ffa21903ff3afc43f6bed2a3f3c34dc3eea7a0b3ede07b13e87fe9e3e6c50193e46253c3e3ce9d83e0dde593d8c786a3d8907393d841cc33d7fdaa73d2a12e03ced70883cd9af073cd5469b3cc7dbe7
  | 5, 7 => 0x5116112650e8476250de7b3d5097c0c8502be3b2502482634ff613104fe4cb1e4fc6550f4fc3c1ec4faf84b04fa3ef7a4f75ca3c4f748f584f4ebf364f1220f34f0d09414f00a01b4eee1fea4e7e3d654e3af4094e2d1e214e0e02e24df739204dd0a1fe4d99ba444d4d47c34d4c97744d3106754cf6d8ee4ceebcb54cd7770d4c9ee87f4c921bc44c88d84e4c54acad4c2a87a74b97974e4b88966f4b48c91d4b3e9fb44b3d69494b01d2804aead9af4ad17e074ac4389b4a5835714a4d3c084a35465c4a27271e49e721b44907af5748eba79f48e1a38748dd25c248ba221c48896f9148775a62486cc17848514d31484a103e48344a44482fe65d47e98189
  | 5, 8 => 0x59648c8c595a957a58fe3d2958d5fb1458892ae6588894c458611359584edb71584d8d5257ced75657a2886457943d7e5778feea57777c8a56f901fd56bd4f735698f602568d83cd568b70dc56485ad65627ce605618c6045613b5c456139e715601a0d955eb65d355b4a3d85578044a5556987455404084553efd02553b6b15551430b05503422e54e1d12954df1a6b54d52b1d54b5b4f35487084c5477eafa546c8079545893c553a9c0b2538405f2536e3caa5316aea15312ed2252ffff4b52eb732c52afe79b52ab8c56526f4c97526d40f252216f9f51d998f551b99b7351abdd5451a5e67b51a14ee651a01905518521ed517fdaab515859405149fa30
  | 5, 9 => 0x66551f68663997236604c40565d908c464f3b0ce64d1eccc64cc608064aafc39645f12486441e9bc64365e75641c8e8b63ff850263fa6f8b63d914d1632ed4ca630f86fa62e8058f62a4f9de6294a4fb620e4267618179196167ce9f6159303d610d7b3a60eff79b60ebc47660de15636093da4a607380756023c86c600264035f9c0c7f5f54e1015eece10b5eb5baec5e9b634d5e918ebb5e1cfc485e0754ca5de24ad55d9f3edb5d9e2b185d7d03895d69c2485d627ba65d5db06f5d3723e25d2a25055ce133ff5c82a6805c59b22a5c0c24ef5bbf95905b9c13115b021ec65aed79595add63c25ac1016b5ab39c8f5a84abb55a3c33d45a2e059159d2f5e4
  | 5, 10 => 0x6fded4da6f8177b86f57879a6f49388e6edc63196ea4b3606e99dec16e8677386e758d1e6e5e69eb6e33a36c6e059f626e01641e6de242b86dda7cce6d89f9236d85f1b36d7023f06d44d3196d41664d6d33304a6ce254ae6ce020e06cc09c9a6c8d245e6c8860b06c13ccfb6be022736bae8c476b9f90256b9004686b773d806b6a5fa76b6499976b43d6056ada71136acfd23f6a1cfe056a0c7a4169ec881f69c2bba969b4d84d6985b7716973442a6902dc4b68f8300268edc1ef68d45f1468c99f1768b4066568a43f576894ef74688dd1f1685e7cff6854be1a67f33cbf67e15c6367b3e5086767713c672c99d466fe6eb066fba5a466e17f8066a68c51
  | 5, 11 => 0x78d5a74e78d1ce1f78bbbdee7880b90e78593ce27854fcfd783914fb782aefd27823ef9f781faedc781cc5177805337777e4f11577e2ecb577e203ae77b352ca77a8771577a56827778c496377887be5778841f17786edc97764c7f87757a02a7741132576f1ee6476d82f2c769b120c7697c2db76662eb67646f56275eb8bcd75d482ab75cd758f757d72a37501be9674fc5a7e74c2e92b74b0f5b87408022473d187877390c99a7378a8377368dea17361c47c7354a1f77344437f72ff5f7472723db8723344bf71b7bd3a71a856ba71a2d31371a1136f717a1a3671751ff97167d63b714efc3f70e2993e70df0e83708ebe637063a8ee703963d66ff50280
  | 5, 12 => 0x82b4294182671e7982572d81824b018482246d1d822279cf821294d181de2d1281b8169080dc947980d7f486809263718080238a805e468080439f4b803457817fc364157fa766737f8b264b7f6082707f49a6607ef37f527ee2d7427ede49c47edd12d57ed85e4a7ea673667ea627ba7e894c5c7e2db8ea7e1e96527de47e2e7d9d7f2a7d85ef647d2560ff7d09ca1c7cf1f5887cd17e887cadc5f77caba4fa7ca04da27c738c167c6af4f47c69b9097c56a9047c54df1e7c4080cf7c3f4e637c1ba1ea7c018b7a7bfe6b087bae4e217b1b024d7adce2947ab527367a5b21e77a4813b179ece00379ebc8467915c9cf7907608078ea434678d8d14c78d80667
  | 5, 13 => 0x8c1c77838c1ba85d8c0fe4ea8c0b22338bf669e68b7208e88b6b96578b5f2a708b516af48b46236c8b1bed4c8b1bb0568b07ca988af76afa8aabc59c8a7c36ae8a48926c89eff9298962446e8936ae658931eab78920a6c388e63c988898965b8788daaf877d0f5b8776ed168770d780876eb48b874010af87253e5f871d84b8870d2e378706f9cf86f8332e8678a5d38658c14a86572ad086383b2a86103d1885e2e75985ce2f4c85cbaf4285b70a048575bd638574cc5b8551b8538551a648853e84c6851e23c084cba08884c1d1ab84bc0cdc849d25588475898f84554b16842cbf328416b82283e50eaa83ce2e91838eb45d8381c5f983701ade82e36a36
  | 5, 14 => 0x94eab8da94e8a62f94e6016694c2857394c02acb94b104b294af9a38947de28094702cee945297b79404738593fb934493b5201b93af956d9321f44192c5efb9927aa7ef92564d79923e00ec921e65e7920d63d091b61dee9148d470913d7f0d90f27f9d90df0d4d90cba43890ab864d90473e3c90442f4e9036906f903562888ff7408a8ff34bb28ff250758fcacf0a8f75f3c38f71e13f8f6d9bf78f5abd2c8f3c2c328f1029cb8ee018558e8a52f48e88e1678e69e6668e6670888e4259788e1484e18ddb00068dce981e8dc36a378dbb0c5f8d9735e58d9509768d85c9038d093c178cd981978cc3cc0f8cb444808c5757f28c52ca2d8c3ea5dc8c322c8f
  | 5, 15 => 0x9f6ed1c99f5e3a409f5d36809f0f1eef9f0d03af9ebb23e59e8bee859e315cb29e182bc19ddef5219dbd09f49dbc08a39dad02339da567709d79bb689d1f58869cefdafe9cc5f8c49ca133c99c9a31eb9c40341b9c179bcf9befc7599bcc4e199bb6cb4c9b933aca9b8f49e19b76a82a9b5b3fbd9b52583a9afdc8739ae312d39ac2da539ac2ac0c9a8fc3ff9a4249c69a3ed62b99c70f1699abb407997c865d995d03f99947e0269927206e9921d92c98fa57c198e619fe98969d1c989653af98197e6e980ba1ae97f7b99097959d449720ba5196a29e9c96a29a93963ac74a95efd8cf95dcf28a95c0350395a7733b9595f00695898f8995882ed094ee95f5
  | 5, 16 => 0xa9c6b6bda9b2ca7ea99fd8dba960054ea950ce50a942dcc2a931a17aa9213dcca8c1372ca87fcc87a859e0b9a839c7cca835d8cba834711aa827c768a8279dfba80fce0ca80edf20a7ef4543a7b5d990a7960c5aa77e3186a777b926a7412d4ea72ed2e6a715b3d3a6f6df82a6b55c24a6ab7a7fa67a8be9a67558c8a6470679a62a73d9a617bb73a5850667a575b9c0a541848ca5047a27a4f61575a4f2595aa4c918f5a4a3ed2da412856fa3bab473a3ae2370a3ac3900a3963221a3837701a31b4a21a31448cda294f0e0a2844884a27f6243a2328642a22afa33a19955e3a17dff32a17ac769a12c23aba1013fd5a0a0d6eda05feafba05b3eea9fdada64
  | 5, 17 => 0xb2a6cb77b299089cb278e0fbb22f9790b22a26f3b2242056b211d1ffb1eb1e01b1a41b34b17dd1b8b110d713b0eecf36b0d84cffb0aa6afab08fc070b05880dbb04e327db044a3edb031c12eb01abc20b0138939b0007b80aff5503bafea7d58afb262f3afa62509af9539e5af8039c1af3aa25eaf30e20eaea26293ae4447e0ae24d236ae155b15adfb2fb5adeb6f42adcf8fefadc3d6efad8a1ca4ad346910ad065479acf22b67acd473eaaca9b5abac9a5a6bac9a0b2fac95af4fac47d0afabd2967dab94ffa3ab792cbeab739455ab6dddc3ab528cb4ab22b517ab0c0137aae66822aacebbd4aaad544baaa7514faa85cc87aa7e31a5a9f42878a9e095dd
  | 5, 18 => 0xbb2d5ea6bb2835ecba9e4907ba98f63fba53c03cba36514bba309c66ba226d37b9ee04ebb9e8ceffb9d54340b9d08272b9af0e37b930bfddb906f233b8e2db11b8d7d0a6b8a70b0db85ad2ddb8337109b8220864b80a2b00b801b990b7eb53d6b79561c3b75f5e65b75a3042b742a9d2b711cc85b7009656b6d16680b6b42a05b6af3722b6a180aab6682ddeb64fa721b623fa1eb6104dc7b60b6c3eb59ab7dcb5988c6eb58dbecbb588ae91b5866b3eb57c7b4fb5393358b51efc35b4e58fd4b4e587cfb4a125f2b491a890b42a5f31b3f3019cb3e3559eb3b1f13ab369c3d7b3418ea6b327122eb3039456b2e97867b2db69aab2d27ae7b2c37533b2b79bbd
  | 5, 19 => 0xc784148dc758d3d0c71cc743c6f10385c6db2599c6d5a2e0c64b2c1cc623aab1c61dade7c5bad5c6c5a51ba0c5a03213c558eadfc4f147efc4df7c7dc4b1da0cc4969c52c466c2d4c43d936fc42f675bc396a6c0c3801c3cc36cbef3c2f46ab5c2e8d0cfc2d230bdc2a64e6dc20f57e3c1d2ac47c1aef316c1646edbc1626cb3c133206bc102c784c0d6ce56c09e7277c0167f42c016020dbfe27b0dbfafeb47bfa28adabf5e5352bf3c2b22bef866e1beb61515beb15167be3c2f99be36c392bdf9a2aabd9eb01abd7740e2bd1f7124bd11568ebd04cd51bcddd83dbcaa4c10bca2d123bc5ac308bc4b0027bc3bf7cbbc397c1ebb90a1b4bb8351b9bb5458e4
  | 5, 20 => 0xd23eb3b2d2015e3ad1d1e07fd1c21c5ad1c11bf7d154c763d1104c56d10424a9d0ae7d44d09160f3d067fdd6cfe76057cfc66fe1cfc1409dcfa79bfecf31502fceee6e48ceecd0deced74e11ceb382c5ce81846ece6f8ac8ce33e7ebcd778e6fcd71c55dcce3b373ccdc5c30ccd32f69ccb95bc8cca73657cc971423cc78ec5dcc5debf8cc564d46cc4b8d1acc3bc332cbe0487bcb8ef9d1cb86ddeacb3eba86cb30b2decad1cf2ccabd48c5cab62009ca94ad18ca474afaca1c98dfc9f92c02c9f06c43c9df617ec9dd76f4c9c31d58c993f249c98c578dc97d0df9c974a140c9429235c92c154ac90d48efc8f2a893c8ea8f41c8dae5d7c868d349c80bcfd3
  | 5, 21 => 0xdc74e7a6dc595c5fdc530333dc47991edbee997edb83d583db319036db28131ddac5a2b0da8eaf77da654ec1da60537eda504fc1da4e3e4fda343232da260777d9e0fd83d9a45385d982cc04d9790c76d975ad84d949d4c7d93f0119d9034753d8aa15dcd848c9f9d822e747d7f08b45d7b687ecd7a7e98ad78e0364d78d3bd0d771821bd754dc3cd750188ed73f0531d6ba3818d6a05dc2d694ec6ed6795c1dd5ed365cd5b715e7d5a9648dd581dd1ad557a8b0d52615d6d4ee3879d4963c03d4683e24d45f8108d40fd018d3f43baad3cc26bad3bb38a9d3ac6c6ed3a9237ad387989bd3849408d3704e23d3644114d342ffebd2e850e3d2a0cbc6d248a300
  | 5, 22 => 0xe6f80a3fe6d86127e6b87fe8e6a41444e692595be662a7e3e659cfd3e6370c0be5ad98cbe550de42e547c4e6e534e35fe5212914e51a3782e509970ee4e73eb9e4cf812ee4b9a7d2e49a5d5ce491d97fe4874ce2e443324ae3f455c6e3e363c6e3dd81ade37605dae3703e2ce36d2f3ee369c3bde318a6abe2a235a1e273bc30e25d3963e211aae6e1f6b888e1f0aed5e1b352e4e1903effe1835876e14790c3e094992be040e36ee01cbf17e00e27b9e003659fdfedc08edfc55b0fdfbb7cefdf81f12bdf75911adf035b83ded1ad88de5feb64de554d0bde3fdfc1ddfd62dfdde7e012ddde64aadd66296fdd4d27fddd1b2320dd145654dd059514dcaf934b
  | 5, 23 => 0xf0292c4af0215e1ff007fa42efca1c5fef017399eefb0bf2eebd86e0eebbc822eeaf3749ee648456ee40cdf9ee19274aee0db4ebedfb1102edcc725aedc673f4ed92ce63ed8cffa0ed6db852ed6201eaed4d574cecf10537ece4dd8aeccdb80dec9a4f7cec750856ec66ac71ec497391ec45ebaeec1ad4dfec190f1aec0b6662ec0735e8ebfac38eebf16113ebccd334eb831a28eb601682eb21e223eb1cd8d5eb1517f9eaf12e27ea5e0f66ea499bd3ea239ebce9f1e945e9e1986de997c68ee988b0a3e95961f7e91c7e8de90918bae8f2290be8c0f705e8baf63be8653708e843f9a8e842d56ee7d98c89e7b08ef1e7ad7037e79159bfe7914b58e71f8baa
  | 5, 24 => 0xf95958b3f955523df94ff966f9389b13f92659b3f8df4076f8beba6af88c49c9f8726b74f865c3fbf8218401f7f91b2ff7aaf88bf770b3f3f7638a91f7596096f755f82af7487b8af7403c55f7373866f72b690ef6f5c992f6e3b463f6ccdde4f6bf3211f6acffcdf69f0e3ff69e798ff6915b2df63b56b4f5e849e3f5a62b6ef58ec962f566516ef54e5a72f54b4eeef51dec61f508b523f503b536f4f7626ef4f64341f4db8e7ef47c9a06f46e5faff431dd7cf38e5dfcf36ec1eaf336fe24f3234330f32037d5f2fc468af2f48b35f2b9b32cf252a78af21a83bef213df68f210bb7ef12431cbf0e230ccf0c3776cf08dd7f0f04ba75bf0423182f031dfcd
  | 5, 25 => 0xffd736b4ffd56f8affc35a5bff8bbcf7ff8779d1ff872865ff53e114ff3065b5ff081041feed206ffed98dd8fed1941efecf3b24feb21955fe5135a3fe44c349fe35fddbfe18bb2bfdbc2385fdb01239fdae0f0efd787675fd4c0eb8fcd23729fcce52a0fcbb1761fcb2c06cfcad285dfca9482dfca9395cfca003c5fc96f5bffc7c9e20fc7107cffc4714cafc2918a3fbf86762fbf1c0f9fbc86c84fbbec541fbb87bc5fbb56cd7fb95fc7bfb6435cffb607fe8fb49eff3fb47a0bffaff730afaef77f9fae00e14fadc3a96fad6f851fa7b6880fa796420fa5d8123fa27d84bf9fb907df9f4d823f9cc4c35f9a5a1bcf97f1984
  | 6, 0 => 0x79572450771b6e207644e8506f174f106e1bf7806d7d66a06aad9ea062f2ed106180ec005e9081b05e5b50005cddb0305b765d005afc937058fe465058df9f5057b9d40057b86150577f3160574b3cc05616d1d056137be05427a1e053fdb7b0527f84a0514ee4f0514dc93050397dc04e4780404d83d20044b1edc04407216043f57a20435f96403c39208038afbb30385c6ad0313110c02ea018702e789ba02ccca4002a0b3db029534ea028586c3028297e2027cfacf025a0a1d023cffdf021f9f88021297ad01cece0d01ce84a001994d21017d83020171f03a01675cc801487c400106449a00f24531008d2738007e1eec0072984b007238fe006ca870
  | 6, 1 => 0xd11beba0cdeb1350cce63120ccaab9c0cc53ca80cbeea360cbba7f20ca0a5620c97f5190c8240e80c678d7c0c655b790c537b120c41349c0c1e30f60c1d021b0c17bad90c0820c50bdc0e820bd2f9590bb393cd0b76f2360b52e0810b2c56a00b0d76590b0c4c850aec0c210ab4adc30a745a140a70bd760a6d4fd80a55905e0a5222c00a22e8a00a11b0e40a00665909e86dfb09da990109d10638098b4d370984048b097b2278097977ab0968ea900967f838095ff27b09496e5d092d1693092933950927d4630923517c08fca0ad08f80a7c08ef83cc088e27220888f35c082d3bb00828c76e080c34ce07f629de07f354d607e477a207baffa207a13658
  | 6, 2 => 0x130e81c812f2980812eafb6f12e1a01512d89e3212c2383612bdda1912bc980612a2c9fe1290b4cf128872da12550207123608d9121f9d261210df1811fb318c11d7113011b7fd7811b6fdcd119c997211958b271187e5fe115fceec115be935115886ef1156186d1153ddcf113730e2110a812c1101e1dc10d7f56310b2eba110634feb105f4338104de4c41047ecf1102f1073101459470ffda3820ffa72b80fb99ff60f9401e00f883ef40f8610520f7c6e260f73c17c0f6bdd990f2a314a0f1cec940ef839870ecf7e430ec2d0550ebd3c3e0e9f36a90e88dd680e7023560e5aa0890e28fd9a0e10540d0df09feb0dee37fb0dbb5ba00d955a9e0d8a7863
  | 6, 3 => 0x195302581952ed1119320129192ff5f7192a54c918eeca4e18dd5d5318d472af18cb257718ca193a18bb7a5318b491b91882748e186912ff184a1d881849264d1825e25d1801c43817da74521796bfd1177c78d1176acab6172f4eda171b592b1700d79216dcb76216bf856116afde9316aa420d16934367165fe773161cc143161976bb16009fe815f226d115f0710615e1e69c158916991559d55f15597b3315234f9b15211b871505ee6f14f99a1c14f4d85314ef6d5d14cafaf914bd2a9f14b43bdc14abc54614a9ede914995cb214960e58145aa1f0144f80bd143f18e614313dd8142ea2d2140197f113e581fa13bdfd781377275b136e0a971318c6ce
  | 6, 4 => 0x1f2802341f17085a1ef317831eeef0571ee68e461eb522651e8492181e42a4901e2cc11c1e1db8c01e1cfc8a1e1b95bf1e0a5f821dc24d771db20a241d99345f1d96f10c1d76565b1d6753d01d564c401d523f4a1d2777031d09f6e11cd0dba81c139a9b1c0fb4e41c0501e01bf470101b9a2bbf1b934cc91b90cf2c1b83a4a41b77164e1b6caeea1b6257e41b5c51471b4bc7ac1b1c3c631b1be4471b130ee71b0ac53d1aefa6a01ae6a9b31abe66af1aae3e671aac3c611a8df55c1a74ad3d1a63bc301a5963931a5847001a4d739c1a3969c51a1ccfc71a134b7219fcdcbd19e18aba19d207ad19a50bc1197e6ec9197cd4de196f1ee6196b3a75195a4f7b
  | 6, 5 => 0x24c565e924952433248d05522471d83a242b138a23f7e92423e9c98723e4002023cd840723c6430a23a286aa237b1c7623709e96235480e72339ab5d2314e1602302ae792301f35422f97e8222f5e20822b88f4b22b2bac722b1fda822a4b1e5229797a22291ecac228bf969228b14462261de9d225c4dbf224a02d2224120a7221b0c0221f4ab7221e5d39421de019b21cebffc21c66de121ba2313219303ce2185dc32217f7a3c2168edd5210d5a6e20da27d620cde32d20a889ee20a4a044209b4ff6207d4491205ba72a2049fd76204542d9203837b62037d460200036d91fd439c11facb8561f9f0b141f9ac4421f903c181f7033c91f5901d71f57c60f
  | 6, 6 => 0x2b13ed9b2afa84e32ae299602adf57cb2ad8f2682ad312412acc50362ac4b39d2ac37c4c2abca6cc2a941d432a54c5e12a3e7b422a14ba6229ce8d8629c39fc329bd076e29afe9e229991a2a2995cecc299096fc2988f4a629783d052976bc8a2952bec5291b230128fe883828f9de4e28bc154928b9239f289684432846b1d628436f922842b05128399f8b282ced112822a75028208d0027ff330127f6552627ee4606274709eb2742170827396d18272ff8042723b553270a711d26ed09f426b5e28d2656c2be264c146926449adb263cfe4225f1f23e257867b5255da87e254e8b89254e7fe82544b847251e7d0d251cb63825157a3824f087aa24c59a7e
  | 6, 7 => 0x30f7bc4030ddb4f430d6ffe230ce91d330b90f0630b5a7a730816d8f30730705306555bd305d61bf3050d727304f465f3042cb2d303c473e303af15830321a8b3015a8e0301552d12ff133382fc6f8942fa39d302f7931982f64f1df2eea24e32ecb2d4e2ea08e6e2e2d4e0f2e20cf852e1d84272dc209702db5bf032da771dc2d9ef3c52d8b6c982d689edf2d64a3b82d5d0ea22d532f8b2d207b7b2d08502e2cf83e222cf204332ce9c64b2cdeb0ac2cdde00d2cced7b12ccb24ed2ca4efe42c999f432c8e5fac2c66de412c62f80d2c5399fb2c46dc782c2ba6c32c0427412bd5ac642bbb15d22b8ed06e2b8df3852b7765592b6770802b4d31872b249a94
  | 6, 8 => 0x372fd5873726836636ea1f8436dcd79e36c63be936b08dcd36a8aba23654b14c3643ef963637fb86362c6612362be7c5361783c236164ba435f1639735b7748835ae509235a2d593359cf99e3593237a358ae46f3583217135745e4b3527df7d351e7a0c3511a85734cad06c34b9cfe634b6624834abde5834a85e03345c7175344d3f793418bfb73400e6f333d662c533c28353339d354d33675f08334b0f2433392e533327d38a331424d132f67c0032f201fe32acd231328c9453328a8aae32731c7c323d745e32320ccf3205ae3631f4d5ad31e4c3fd31d28e0831c77a7331a3256931a30192316d00883169ae3c3165f221312ca53f311dcebd3109331e
  | 6, 9 => 0x3d62b6533d5213f53cf201d13c9c72053c8942cf3c887afd3c6da0a33c699caa3c5d3d903c2081d43c19bdd03c188d413c08d0233bfd31913bfa49773bec054f3bd8fcb73bd19a6c3ba6b5dd3b892fe53b80d3f13b7eefe43b71d4df3b6bce423b6818073b64af123b5fa44e3b576e793b502d9f3b43f8f83b2eca0a3b28c1d23b26d2b43afe3b7b3adc66a73ac6e3da3aaa1c363a55fd3e3a3f46a13a3605ed3a1ad8d539e8311739e6ae3539e4241039c991e439b8682739677f95395470d8393b917b390e61663904469838f6a34138d108ad38821eb73812241037ebb3b637ce97af37ac6f7f37a7bbb937a4360f37929e37376882c63763c881374878f8
  | 6, 10 => 0x44e6008944bd1c3743f29ca543daf33c43d9318343d70e0743d6193343c6e06843b395bf43aa6ef043a895534391b9cc438880b2438160874344c98a43324c7a430718c442bc518e4288a1e24281e07d4277320a426d2679424fa5db423b7844420b546841b6074f41a71c04419d3de441792011416ec69c415b18384131d54f40f974af40cf1e2140b36e7d40a9b30c40a4171540a1732b408d0d2d40616ecc40594fc7401bafd94000f4103fb0ef7b3f986e383f6a2df73f5f5bc93f5d64853f52aeb63f4a0a253f20dff83ed68a613ecc5f133ec6021b3e72efb63e6f38e83e6c50193e6478e33e349c333e26948b3e084d953df64ad43dc55f833da13f27
  | 6, 11 => 0x4b4df22b4b3bdcfc4b38b29b4b0a4fd94b0a01de4aeed4c64aedfda24aead9af4abc2d084a9c29114a71c08b4a4ec00f4a3ee4304a378aeb4a37336b4a2496634a05721049f357ec49ee35ca498bc0c549731ab44970cc8e49708321496127cd49014c9f48dd25c248ba221c48adc20b48836b2b487a5824483786244832244b48201bb64793ef18476f8371472d45c8470ab2f146c8754846b0fd4046a41d8946a26d304692482846824c83467dcc6d46671f6b465599c9464c7b3d4620bd9f461c283945dc8d8145d2da7a45cfb2b645c9a95745c524bb45bf42a2459c1d88457236f4456d3939456ba73d4566134745448baa453203e44522593e4508c8af
  | 6, 12 => 0x5319c95e52fbbb5352f4c46552d5f01952b15e9c529ced27529ada14523d408252305a7451e3dba651c3ce2251a34a125106f39b50ebc68350d3c354509d89175087ac115084d2bb50524d50503fa742502276165020efa15002e8814ffd802d4ff25d8b4fae334f4fa696b64f9553574f748f584f45f8dd4f3abcab4eee124f4edf0f574ed617c24eb8e0a84e9eec544e8a63554e7f1ab04e7cf8734e6d14504e3499d14e2b8f8a4df0b5984dd322084dd28e4d4d890bc54d868cf94d81105f4d78c9c54d6c54754d694edd4d3c18c74d1b94b74d10e3954cfe9fe14cfe99ca4cf6d8ee4cb46cdf4ca5602f4c7768a74c58fc8a4c010bd94ba6bac14b50a0ad
  | 6, 13 => 0x5959fbf95932ccd6591275035902bf6758f9fee058f816ee58b3d62458a0f3065813a91257efe34557e61d4357e5053057b5a6f857b26b9057a8c74d5779b31e5778feea57739fe057733f9357708a575760c4575745e5dc573913f756ffad5656f5181f56ea267d56d3635a56c9ebf15686d4c3565a86705644a9935623313e5619e38e56139e71560e885855d2806d55bdcd8d55bb59ff55b6eeb555a2a07555818e65556ff8b7556820b7555082df554397535505042554e3c6a154c8b62f5483fc3e547061935460e8b7545da673545752d9544ebf1b543c25c154295f1854070b6753f5799353ef73e453d1407f539d3304538c3adb5387a1d753767504
  | 6, 14 => 0x5f4ea8085f3b19fb5f32d0da5f207ad45f17e9065f10b2e15efcbbee5ef358bb5ef1adee5eca14305e850c2e5e837fdf5e81c4ba5e76ae4a5e5e49815e4721ad5e11e6f05e0f9ac35e09a81d5dee83095ddc3dc15db8f9c45daa2d795d83e51d5d77bd705d747a785d6620b95d498c765d3e0e505d07e83c5ce2dfd85ce133ff5cbe457c5cb119c15cb0dd315c98bfca5c8e8f155c6be1a35c5a6db85c54592b5c4c516c5c216f1c5c1f20165c0c24ef5be879b25b9d93ee5b5b18b55b4c10595b3b1a985b38b71b5b2f9c135b081aa85ae23bcb5ac8c95f5abac54f5a8c2bac5a6795f75a384e7a5a1b90895a0344f659fba85d598508f1597a627359774583
  | 6, 15 => 0x66a95d4466843fa9665f90e9664ca8b26629bd6165fe5af165fc78d765f3485265c7bfcd65c0233465b2cf09657ecc5b656e6e64655b44aa6531d639652630fb65231956650a93d964ed9dc864cbc27c647f185d6467c4b1643bcb12643589ab64183f0563d8106d6389ddb263841a956362bb27635b1b1f634917dd63047d266304566562fe4fc862e8058f62ced27662b74a7562915d78625fb24961d226a761b818056174691e615f549861453bf4613de4ac611226aa60df8e6f60d17c1e60bf039960b350746093da4a6091918760786d46606399ff604338f96024ee795ffd47f85ff763025fe6e6e45f9de47a5f91d32e5f63c78a5f5a376a5f533726
  | 6, 16 => 0x6c3c69696c2814d66bf35fce6bf1b05b6be2e9026bddd5b86bca2ef06bc496fe6b8547cd6b7cec296b72edfa6b6f1a7c6b4bdbc06b2d61ab6b014cdc6aed0f426aeaf2c16acb8ac86acb8a7f6abdef546a9b85de6a96f6786a5f2c1b6a51b0296a4ed3146a18f5d06a11d46469c77762698be1a86985b77169753411696cfaad696676a86951cd9569361a1c6935906969311667692178bd690f67a568bd3f0668af58ef6886623a68753454684b261a684a886f684041326813567f6809c50f67eafe6567d2b18067d0303f67c775f5676b5fbf67542b2d6741099567341cf767243b1367219c70671e30af66f5c98966c4266566b9fe1566b00a0066ac3273
  | 6, 17 => 0x72c8573872b93c08728d54bd7266b21e72620acb724162bd723c45fa722cd1ce721937e571f6c46271e1419571cfcab7719b3353719924807167d63b715e2f1b7155c10c7147175070e9309f70cb5ef370be075c70bc08d870833918702733177026a4b66fc353656f93bac36f577bd06f506e556f1798606ef90e7d6ef6a50c6eef96c16ee755296edf22116ed965846ed1592b6eb8c4956e5cbd726e2773566e1640d06dfce96c6df97bce6de7669f6ddefcc36dda5ec46d9e18a06d8bd4ec6d828dc86d31bc8e6d2b11b26d0187496ce631956ce020e06cd9f4b06cce0bb16cb81a816cb195b26c9efa7d6c84a0df6c635f956c512b576c4dc3746c3c84e6
  | 6, 18 => 0x7791e382773843f9772f8192770e328a7702dc7c76f1ee6476e9c02676e5e8d476e1241876ccd83976c9181876c5aa7a76c17a0076baf87b76b507a67689d41576852d2b767fc3f97656d111764423c07634a6737620d9db75e12d5a75dcd57775d782a175cd8f6675891e8e75649b587553144e7540f246753efa3075347fec75317584752a9aed74b2041f74b153a074948f0574845013748264ae745e446774570b267449beb87446ee657439b3117436c2fc74044da77400abab73a8733e73a625c273a54848739c31ca7393cc0273805da673774c1c7361c94f7350527173364b25732946597313c38c730903547303f72a72df8a1372cb513772ca758d
  | 6, 19 => 0x7feb15de7f9d8af87f8cc0867f5941997f380d357f353db17f30b9637f03e3557f012ae97ed5739d7ea065497e473de77e1bcae37e01af837de1c6167dd7502b7dd631057dc0ae387d6999657d62a7a17d3e123c7d25f4d57d2287377cf011a97ccd03947cc86b287cb1d1a97c9fbc7a7bde9db27bd4b1e57bd21b4b7bcb59607bbcd11e7bb984cd7baff10b7b7861467b6688e07b5d9a267b506fd77b50060b7aed0da57ad601e67ad061f57abdd4197abdbfc77a68e2b57a4ed0b27a2360f27a134c4a7a0b477f796b07bf794e7baa792ce293792a141f79284dd678cea3c078c9855278c8c7c178c106e5784909577842dc03783fa09b77e4f11577d9f843
  | 6, 20 => 0x877aef6f8752edfc871b5bac870a39e186b8da3f86a1724d8663bcba862fa438861c3e188619c52a8602c54d85fa67b585ec493485e879b585d6c66785abc90a85a0bd70859d5fbb8597c8e4855dc3478556609f85309337851e23c08516494a850bf0d984c5bcaa84bc0cdc8480a3ca8472cb3984319e29842b415083ff3c1183c2805583a82ed68383750b837afb38834534f08304da5382ed9a3b82cc691e82bcaec582582df8823124e482096fa681cb19b781b5fab68180a3e8817b0ff281797629816493d98151f4be81502083812df40481205ee9811ab0d6810252a180e48ad380e1e2e080db3d7a80da3ed280538a1c8044867980245e7f8006dffd
  | 6, 21 => 0x8cc457bf8cc1c2728ca2e6f18c9eb9a98c9a1bf18c977a618c8dc1eb8c7ee5668c5e08418c322c8f8c28f16b8c14c4578c12e91f8c0fe4ea8bed52b38bead2528be4cc038bd521648bacf8b48ba41e088b8e81e78b8e3e418b7208e88b68dee98b5c01258b1b0bd68b0179a18afb57b48add80878aceb8458a9f60008a7d9e738a5cc5678a408c358a3a39708a37eba78a343b478a2cf1638a2872cb8a253087899e087089745b708960fb768941eb67893c8dfa8928d2178926020a89139c8c88fd16b988eade5988d7bd7a88d6629e88d3d3d088c5a63c887ea62e886df935885556c9884d5a9488036d4d87d652e687d58b1487ab65ba87a2f95b87848a61
  | 6, 22 => 0x94a75683942e04ef93e76f2b93caa3a393b60d1d939843a4936f3481935ac606934cddf9934b6f3193471d9d9341f60a93412b549327f84b92f15f3392e468d192e0424292d2230492842c0c9238cf4292335bbe92330727921e65e79209cee691cbeb6091a77091916febaf916dcdb69149d0af9146b2d49146a8809135630091069ac190e55ff490d7b0e1909dd7ea909c2ce990824f63905c209d90548404904fc08c903fdc74900aadf3900a2c4e8f71e13f8f6da0f98f5e05e78f21860d8ed5ab748ebfa1028eb233868ea042f08e9e98308e86b0d98e7ce40c8e289d6d8e083f988d76ed0d8d6fb47a8d40dfab8d272c328cf5ae908cdc54a18cca56bc
  | 6, 23 => 0x99b7492a99a54ddc9993434899897723995c0b6a994548939942bcae993dc5af992a803b98ff27d998ed572d98e8429298cf7e4998c5d9dc98b9cb4a98adbc7598a9a45698a4096e98a08e689880de4e986b3908985df3ac984f1d96984eeb60984365e8983672419820c62297b8052797b7a7229790118797423cb197348d9e972f58b3972cbe8c970fbc6596e8a2e296bc75a696ac916196aa6077967b9de49653a0bb963d6fc29630702896165399960f470395f5c93595f5831195f0f0f495dc025b95d1860a95ca5a1c9595f006958f34ab9565683595545184954fc74a952a866595215002951aef4894eb797294e7fa1394e6016694dc835c94bd9338
  | 6, 24 => 0xa0ebc566a0c21c28a0a46b22a0977373a0523f53a048818fa02d6877a02712c2a0165d28a004364b9ffdcb3b9fd7adf39fc9bc659fc5d6549faf69ae9faef6e69faaa93c9fa0f1b69f74bc289ee902d19e723cc89e29c4349e25bdfa9e2300309e105a449e0de6089de6a8149dc57b0a9dbf2c969dbd74859dbc08a39da607bf9d8cbd289d86dd349d823e5f9d69bf6e9d60b0d99d4d8f379d3204329d27d37d9d0d29209d0893a99ce595d49cc5f8c49ca57c0b9c888f039c40ab8b9c1938909c134c499be1daf39bdd201e9bc1aa879b9f5d679b67e9f39b5ae3819aff8a6a9ae56f7c9ae312d39ad885129abcc1ed9abbc7df9a8494db99c9208899c2fb3c
  | 6, 25 => 0xa7c9dd77a7be4e76a7ab6a4ca7a890b7a7996183a75c11e9a750faada7412d4ea7402bfda6fdba88a6fb1d41a6f535a7a6c8edb8a6a73267a693ac6fa65f6e00a64b7abba638fe15a62a94c6a6257e60a61dc455a60267cea6000cd8a5c5f359a5bf7563a5b3b150a5ab58cba59e4e2ea59925e4a58c5973a58c2fe5a54723e5a541ae18a5266992a50d899aa4ead9a6a4c2fa4ba4b1836da4977c21a48beba6a4470ef7a3ae2370a3a686d7a39daec0a37fac28a37243b5a36816dea348b86ca32ef5efa314574ea2f61766a2f3a50aa2db35a4a289c070a2869209a2432fc1a2209275a1a9390fa16c3686a14beeeca14a441fa145a79aa11f9084a0f41df0
  | 6, 26 => 0xae704d31ae518d3dae2c0c67ae1b8f93ae09cb05adfa5152addd1872ad9adac9ad9546d3ad578bc7ad54fc4fad4b6c31ad45a747ad24af6cad2060a9ad1f2a3eacb4845aaca56b71ac635487ac2116deac054cbfabfe4ab6abf98d2dab957832ab7a0eeeab739455ab55f23eab518f67ab512a96ab4fa82cab087c5aaaf71750aac3647caa9ae63eaa652c20aa51a413aa3fc014aa0e7879aa01a6dda9fc634aa9e897d6a9dd8156a9d91efaa9d5dcb6a9781364a96dafd6a91e7c5ba90e732da8e73a75a8e2a209a8dbd142a8cec452a8c52d0da8b42ac1a880f475a8549e0aa835d8cba82055fea8194a5aa818b965a8076183a7fccd0ea7db9f2ca7d7886f
  | 6, 27 => 0xb4883016b46a9230b43b004eb3fe7b55b3efc1f5b3ed0477b3d2fd2bb3b63641b381d9fab37fd439b3719ddcb36d774db3619ba0b317d927b31467edb2fcac0fb2fc1b60b2dcbe3db2d94298b2ca0451b2c03c32b2c03144b2bbf311b2b77627b2b25d85b2a397e8b27df39bb221adaeb21e4010b1e05bb8b1d3dd8bb1c68c13b1baf451b1a8cab5b1717a88b169a0c1b14f3b3db13feb5ab130802bb11e79e5b11c7d80b10b9ebcb10208e3b097e2feb05ee0eeb03d3ac9b018361baff6aed1af8a52bfaf7b7b39af7a2840af76c5faaf4b47d0af477f8caf25881faf2020e7af001b4eaef29e10aed2323cae966fb7ae962dd4ae8418a5ae80ab07ae73dcb9
  | 6, 28 => 0xba9e9dc5ba822b21ba6a55b9ba62b920ba4c0f55ba37939ab9f9f825b9f6c2c1b9f56a07b9e94075b9d5aae3b9cff1b9b9c6c625b98aedf5b98a0a69b9844959b97d6167b97a8c38b955fa0bb9470538b939e271b939ba49b8fe5a7fb8eb28b7b8dc206bb876860bb84debf3b82c739eb7fea5c9b7f046b8b79f8e82b79cf170b78a0bb5b784616ab759c53fb751b9acb7331a79b6b996e1b69a1786b68d3e9eb65ac316b656a56fb626eda6b625d094b61dc206b61a46d1b5febbf3b5ec6233b5e87ddab5b83f51b5b7bb70b5a62f40b56b9880b5401721b53f10cab5382044b52dd36db5234b8ab5230bbeb4faf66db4e52d70b4c7c63eb4995e1cb488e924
  | 6, 29 => 0xc01c0cb1c008aa22bff3a7e5bfeb2160bfe4da84bfe19f1cbfd7bef1bfc70957bfbf85dbbfa500d9bf80ffd0bf702971bf67b4dfbf348e89beecd4c9bea00671be7e781cbe787175be6601eebe6381e4be5d603ebe3b731fbe278f32be174b5cbe15674fbe0d5c0ebdfb267dbdf8ab5dbdede5e4bde62241bde274f1bdcaf761bdc2beb2bdbf393dbdb0e0cfbd7dd406bd72de12bd5f4e3dbd0703b0bcde0249bcbc36e3bcb93fd8bcaa8a54bca7e6cfbca4ed06bc4edf92bc24632fbc15134cbc0fc686bbf56ee7bbd0492fbba77d88bb9986d2bb94fd01bb769134bb69a65dbb500996bb42aa06bb3c566fbae9bc66bace8f4ebab7bc09bab377c4bab2167b
  | 6, 30 => 0xc7502f59c739dcdbc707f1f0c6d50c5bc6d1da9fc6a5e1d6c66586dfc657de96c6487b10c6450d72c640e65bc640d33dc623aab1c608b07dc5e6a6bcc5e40ca4c5d05ce5c5ca5d26c5bad5c6c59c802bc53d8c08c53cdc14c4ffdb04c4f147efc4eb5f49c4e010bdc4c7f356c4c485b8c49b647ac49b152fc46a5374c4695477c441733ec4152159c3da31d1c3cd08a0c35ecf9fc3573306c32f70f4c320f7ddc31f4212c31a444ac2aff8f4c244a0e3c238e1ddc2125477c1c0c5b5c1b25c66c18dd3e2c16fcc02c133206bc121ff34c0dab955c0caaac2c0bda2e7c0afad7bc0ab8db8c09cdba3c0734fb0c0678be1c066cd23c0481fa2c03d8f81c02b3da5
  | 6, 31 => 0xcd5ba52bcd53ede5ccfc1636ccb19334cca038d8cc792a77cc7481eccc6a28b0cc438379cc1faa9ecc1b16c4cc0743f9cc020a58cbfebefacbfdeb76cbd69ce5cbce4914cba47c9ecb7043a8cb56f506cab92889cab62009caafa204caac5fc0caa52767ca851d4cca6ff9d0ca631276ca3be544ca0ee8c4c9d40b70c9cab4bac9c31d58c9bf24a8c9b8de58c987905fc981a1adc96d1838c93e3c83c93a94f4c917ea96c905d567c8f208cfc8ee9b31c8e1bb57c8df5367c8dc01f0c8d8a2fcc8c34075c8bc95dac8ac770cc881a544c849636fc8362231c817a175c80b7e56c7e684fac7ac6d22c791691ac775590bc76efaa5c762af4ec75977d8c756fa31
  | 6, 32 => 0xd2c4479fd2ad583ed2ad1fe8d2ab751bd2753d60d257008bd24569e3d20ac5e0d2098596d1f0a4f2d1dc7048d1cd2065d1cc95c5d1a6a291d192e7add17462e7d1509ca3d13f8310d104d134d0fd9281d0f8d921d0f09789d0a87f1fd0a75ff9d0a61bdcd06543e8d0515167d033d695d01787cacff45cc6cfe76057cfdc64d0cfc706f5cfaecda2cfa8b546cf8d5059cf8a4c08cf785167cf652ca9cf5877eacf4d643bcf4cbd80cf38deadcf1cedf0cf0cd2a7cef74fdacef53eedceeeaa82cec1e1d5cea5e0d9ce99db76ce8ab3c1ce7ebe67ce6d856ace46da03ce3e9c92cdfcb439cdfca22ecde71818cdbdb488cd8a7836cd81511acd73a207cd6708c2
  | 6, 33 => 0xd9d45671d9c6ef54d9c3c4a3d98a0933d9777254d975dc3dd96e0a58d9530fb2d94d0915d94700ddd93ab698d8f3cb51d8c3a632d8b9a8a9d8a89942d8536ba0d82e0c5fd8116a6cd7a900cdd7a6bacdd7503ab1d7350d99d714e24cd70265dbd6ee780cd6e37f8bd6927b3bd679973ed658d7d4d656a6e2d640055cd628af5ad6287913d6169a2bd5c7386bd5c5554fd5b3487cd57e704ed5710815d55f4066d557b959d52d886ad5199fced50253d8d4ebf4d8d4e2877fd4af6e71d463e80bd443cbc0d420e3e7d40006c2d3e1712dd3ae3228d3a266e0d391f1cfd3849408d37cf448d37ae575d36a3abfd344ab32d3308068d324b910d2cfec73d2c88556
  | 6, 34 => 0xdffe9df0dff5af2ddfe804c8df9e5fa7df9c1541df9bb28ddf833448df7415e5df4cd23ddf139509defe123cdef4de06debe81a7deb4c43dde9bd194de9ad4b5de9941bcde7e1636de64a094de554d0bde4ff3bdde36a013de348b6fde340b59de26f9f0de1cd909ddfd62dfddfb1a1cddb8521add900f16dd8f6551dd7ba390dd6e79f4dd60eb97dd3e05addd38391bdd15581edd091a9bdcf9a1bfdcf65f7bdcf4c96cdcea9e1edcbcbfbbdcb207f4dc9f80bcdc8d77f3dc3ce2dcdbeb5971db7f85fddb657eb1db57be0adb414ac4daf78ac4daefee2bdaea603cdae087abdacc043bda8bdfaeda270f2eda05b094d9f8bd70d9f4505dd9df6eb4d9db68d5
  | 6, 35 => 0xe6506356e61c9e25e6135f1ee61324fee610f9a2e608eb82e5cbc2b5e5a9c9c7e5734da4e54e83b7e532ced6e4de95fbe4ae2a13e49a1c49e4779052e448df6ee43b216ae42db610e41ed0a4e40c1ef4e3dbdd98e39f6915e36dd639e35abf3ee32707bae326a8b6e323f937e30e50abe2b9b57be261e47fe25dc2ede25ccc7ce257265de254c12be24a9d20e23e5c81e238ee61e2161876e211023de2103758e207ffdfe1f2b501e1e8a0f2e1e6f625e190cff6e15947abe157dfcde14e1300e14790c3e1419902e1414f95e13447bae0eb83bbe0e1152ce0dd9918e0dc44c2e0cc43bce0cc0659e0a6e0ede0a36057e064c2ece030e0aee020d30ae00e34db
  | 6, 36 => 0xed500c5ded4d574ced3b2465ed17b4f1ed065f82ecd92befecc9bbcdecbd7b82ecb9f6eaeca9d2d2ec46986fec412e07ec2e72e7ec2c25c5ec06e3c7ebc64607eb9f4f6aeb9708d0eb8fab93eb878de8eb440563eb2f446aeac7fd8deac3a7d5ea95a7b2ea61407bea4fba2aea4eb842ea4d81d7ea35c97bea0126e8e9fcc277e9e52e42e9ca9462e9c0510ee9b74c09e9b4a81ae9ac3bbbe9a8a9b5e97bd03ce9507580e9475e4de919ed6ee8ff45ade8ec42a0e8eb3cb1e8c3573ce8b28ec2e8a779dde892f042e86d4209e8457dafe82d0c87e819cdafe81543c6e7f1bc15e7ea8010e7cb4b19e7661fcbe71c0733e6d2427de6bd360de6676291e6574a84
  | 6, 37 => 0xf365579cf36434edf35ede57f354282df32465b6f30886dcf2fb56ecf2e6fb38f28b91c3f27ae069f258d7b4f20b0134f2015edef1ef7f8af1edd8a8f1ebed43f1e63184f1dc9d60f1d4116af1860e2cf14811f7f13bc6f2f12ac86df105962af0e34177f0ccadb9f0b03193f09d89fff0848a55f033fe22f02704c5f0204a37efe6b45aefd9c29defc76035efc0afb9efb05913efaa22fbefa508f5ef9ccd54ef97feb4ef78f6daef706c1bef59bdf7ef4a8f38ef39534cef1d5d0def1b184aef0f6b7feefd69afeebd7ed6ee9fcee0ee89e944ee750a47ee5ed7c4ee3918e7ee333cbbee305f10ee0591e7ee03d179edf0947dededb37fedcc9347ed6437e8
  | 6, 38 => 0xfa79fa9dfa4df55efa4cf9fdfa40e678fa1933f9f9fb3f63f9c9b485f99d597df97c603ff95670f4f92659b3f906e46df8eef349f8dac983f8d242d3f8b7e3d3f8b75146f8ae24b4f885d502f86aae08f85d5ed9f83635d8f826bdbbf812dd0cf803156bf7e59e44f7de6fbef7d8e8e5f7cc09e0f7c2169bf7c11258f798ad52f7665bf7f72fb610f71d06d6f6f995def6cd3a67f6bfae11f6a1ebc0f6966b28f67e0070f677b5cbf619e760f60dc387f5a92930f576017ef554b191f54eb6f4f51a4ecaf503b536f4e82afcf4cff08bf4c6adedf48d3bcdf47d9263f44f7aa9f449411bf42f9bebf42ca7bff41d1de0f416d68ef3b7fdfff39f0860f37132a9
  | 6, 39 => 0xffefea74ffd17f39ffc0b616ffb7a247ff72f83bff228d1dff118a0aff034658fed4d303feb51ee1fe5f70b8fe24fcc1fdd9ab4efdcf2765fdae0f0efda2d08dfda1a749fd988c41fd838510fd6ebdc5fd3ca476fd1197c6fd10ef08fd04d013fcdfa76dfccec7c2fcc50a3ffca49b48fc6d6beafbe4f315fbb18e4efbae903cfbad17d2fb9db4a3fb8a11d5fb63ed29fb56b67efb522369fb4fd5fcfb37e22dfb25ccfefb039a21faff730afae6c8c2fad522d9facf1c3cfaa79ad1fa8f7d6a
  | 7, 0 => 0x22bc7a4a21c360112194e8c9212ac2e41ff728441f1124c81db20a241d31ca8b1c8c6d131bd883b61bb76bd81acce9ac19898e1c19756bba17e3da93175bcd9e1720d1bf16cbddfb160fcc4615f49f2e15aafbc6158fceae14f99a1c14de6d0414b23fdf14abc546137fdc2e13003ada12a80b881255020711722359115886ef11517b4b112d08c510334e320ffda3820f4215a10f1082c50dff79080d066b980ca19b180bf0396e0bde243f0bca58cb0ba2fd160b101f8209bd6021097b2278094cab3006fa6a96069e79f60639a9760628cfec058fe465058847cc057ad9f905616d1d049d523e03eda5ec0349ac300301517901e5f7400144182d0004c125
  | 7, 1 => 0x3d3837b33d1f024d3c6da0a33c62f9e53c08d0233b576e793b28c1d23afeaca0399bc38338551ee1384fac783815205b380f406737bdd50337ba67653752c90a37397a4e36e414cd369b9063365ed8e43645a9003602a4dc35fb0843358427d535067a0534aa464b348f193333ec86d53321440532dabc3132da9a16321432e1316976a1315a125c315275c330d6ffe23059e93d2ffa94c52f9f757d2f3d66202ece6e812e016b932db05b7e2d7d106b2d183feb2c66de412ba0e59d2b3f99ab2ac1145c2a8e380129116a512835f8ce282fd15627f7ce2326e19bf926cd203e264c14692616333a254090942538f3fb242e517f242661d823a286aa2314e160
  | 7, 2 => 0x58a11c4f58808c99585976c0583c4bcf58310c38578aea25573077e956115ce055ae3e4a5580c95554ce01505494817d53e95e6253e31fd3539d73c75367cf21530390905224739151eabfb351d3815550cb257850ae33c7502e92735014fdb04fd121974f66dc0f4f45f8dd4e9c2b0e4e22eefc4d81105f4cf6d8ee4caa10e14c7768a74c178a704b8a6aaa4b82ce114a08bc2349b9123c49ad0c0e49692ff548f8b06447971c9c46595147460f770545812a0a456c5a9345512d7b454f972e443e8d7143aa6ef042be05b742b403ca428384d8413b5f0540c3c81340a89afb4058deb63ff40e363fe1c5723f42ac8c3f144ed93eeadb903e8882fa3d397eff
  | 7, 3 => 0x73774c1c73740099726164867234d19e71ef27c971d89de471c84d1a71bd70cc719924807047c66a6fb56d036eef96c16eb024076df97bce6d6cc8776d0c0ef76cee0d7a6ce534486ccdcd166bf371d96bca2ef06b6a5fa76b4aab856b2fc32c6b0cda836a9a7a286a6fe81768cf3d3667d2fe1a67cac91067af9bf8679926c567918a2c67219c7066e558d166c97f4066b9fe156631b1d6662cdfd164cbc27c643bcb12638866ec637a6c0262e8058f626ee82d62674b94624070e56199633c60e5074d60d0de43603106125f8491825f507eba5ef358bb5ec168625dc6b40a5cd99eb85c83587a5b081aa85af420615ad8f3495a60222458da824558bf552d
  | 7, 4 => 0x8e86b0d98e7b60388e7020a18e289d6d8db76d598d9cd6c78d6fb47a8d4355498b7adb1f8b778fc18a37eba78a2872cb8a25308789f567b68945e20989202c7388265bd0881ebf3787fdaa9c86db63a786d2489f86b488f8855cdd6b853d32d184db3f7784546d548387b1bc8355181c832394b5826826e882035668816ad54981607a198151f4be81454d018112a54380538a1c7ffebd7f7fec20777fa40e6c7f380d357ec1478a7df55b907dd631057cf4cfdc7c8fff5c7c7d61477c62342f7c1933297bde9db27b86ccb67b34c34d7b0c15be7a2ae742794e7baa78fd1a207857196b773b96547702dc7c76e7af647620d9db759fbe6d7436c2fc74126c66
  | 7, 5 => 0xab087c5aaa5c1919aa0e7879a8d480a0a892be35a86fb020a8640d78a848e060a82e3c32a7be4e76a6c673b7a58c2fe5a53a3b43a4f920a9a4ddf391a3f167cea3a686d7a38c974ea2db35a4a14beeeca102a0eda0165d289fa9b1759dfb7ec59db35b619d85706a9d84e4199d60b0d99d0893a99c21b0549befbffb9bc5e5059b6bd24e9adb565a9a099c709929642998cdbe3e98cbe07998c5d9dc9836724197945ce7979011879774e46f9727f45996c12d4b964cb5f7963188df9587ce599560f3aa94d83cf5946612fe93eaa56c934b6f319213db80920c23b3915af28d90824f6390253ae58f977ff88f6d2d8d8f3ecf978ed9ff178ebfa1028eb098a6
  | 7, 6 => 0xcf924670cf423319cf0cd2a7cec1e1d5ceafcca6cea5639bcdd37150cdb0a6fccd6708c2cc6d2730cc33711ecc0856b0cb56f506cb17515eca851d4cc9c5acbcc8a932b8c8a5e75ac70858adc6174aa0c400a038c3f1ca22c2e989f0c2ce5cd8c1d923f7c13068fdc095c867bfeb6912bf0eb150bec4a0cdbdede5e4bd5bebfebd1a7810bd115d08bcaa8a54bc6664cebbacd8dab9e02942b9c6c625b9942c85b942854cb8b5244fb83c4765b817ab25b79f8e82b784616ab751b9acb7009315b6522288b623ab40b4931f91b469ededb37837a0b317d927b2fcac0fb1c4b535b0165ac6af1dd9bcaefd55acae962dd4adb9fa1cad1c22b5ac3f49b5aba98c89
  | 7, 7 => 0xec4c3155ec224d2aec19ac9ceb7fc965eaf55d81ea4fba2ae9f8bff7e9b813dbe9b74c09e96d180ee8d5bbe9e874b84be8457dafe78a70b2e7827e65e772f5bbe6f80a3fe69c076fe412e5d9e36264dde35cd0e7e35b371ee34b7d3be34654cee2e6acbbe2354b11e1e8a0f2e1ccd6d3df0398c0dee86ba8ded1d29edeaec489deaa2c1dde30f886dd9e9213dd60eb97dc9e6a1edc466ec9dbed0874dbe19e49db303c9fda56ce15da216190d8de0600d88393c4d7c2ee4fd628af5ad5fa3812d4ab1eebd491179fd4683e24d443cbc0d42c471fd42323b2d3975d0cd3887c6dd37ae575d2ad1fe8d1e789e0d182b960d134b39dd0d157b6cfe76057cfc0bdb8
  | 7, 8 => 0xffba396cff45136cfd811e5cfc9b85adfc1c99c2fbf2f866fb710033fb6b3818fb1f86a4fae0e8cefaa79ad1fa8f7d6afa629f43fa3fb4a1fa30de8bf7ce6880f6af1dfef6a54d38f69f542df670dce5f5ac6498f5a92930f3adac55f34f8eabf32b91a4f1ebed43f08203e5ee60a65bedb8d4bbed387f54ed329c60ed2fdec6eccb0e46ec8120f5
  | 8, 0 => 0xec19ac9ce2354b11db303c9fd37ae575d0d157b6578aea253f42ac8c2c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x681024060010481038c0400000000108100000410812030000040980406000000000001c000019240901800002040a205000000501c40a000008101880c0000082601028000004881203000004808240a0000000028418000020064902800000000a102000000101c40a00204d0104c040000000010838000000000002000000000c2040000091104800002082440980800000000000500000421804060020412104c0400000000000180141410c9301000000008220c0000000000010008a082409808004141081301
  | 1 => 0x6088240a0000105320814000008205102e054432481401000000908240a0000090038814000020a40901800003000a20300000689024060000081008814000019264102800003000e2030008268102602000000021040800a09202098080000204c4203001022081c6020000000000000000008240102e05443240e401000002081c40a00000001044080000122209028000030085207000004081c406000008103881400000a0011028000000000006000828090860200000810188140000102209018000020441205
  | 2 => 0x60882402000009010480c000000007080000000180a203000002898040a00000410188040000122601028000000806205000006481c406000000202881400000a0051018000004841203000004280440a0000081104804000000c07101800001048120100000620144060010481320c0400001220310080000410c9203000000301440a000004121080c00000040710180000144c0203000006201c406000000010440000002024210180000214812030000020902406000000603881400001800310180000104c9203
  | 3 => 0xc20e00000810388040000108031018000031084203000002081c40600000c90388040000108011008000034441205000006401c40a0000000304414000000403100800001440e205000000008220a000008500880c0000004031018000021441205000000001c20a000000020440c00000820110280000410c9201000004201c40600000c8018814000018260102800000280e201000000501c40600000121048040000192031018000024406203000000001420a00000410388040000000000008000021002203
  | 4 => 0x4080c402000008501880c00000a00710180114104c9301000000101440600000c102880c000010a07102800001040a201000002099240a000000003840c0000208649028000032402203000006808240200000c103880c0000122071028000020480205000824081460200000412148000000188011018000000002103000004808240200000500388040000000608818000041081201000000000420a000000002841c0000000200838000020402203000000000420c000004102880c0000000030828000032402205
  | 5 => 0x6281440a000001220480400000a240102800003140e205000000101c40200001013108000000000408828000000009100000000300440200000c500881400001800510280041414813010000048882406000001101880c00001820310180041204c5301000006001c40a00000c401880c00209a240980800000440620100000629884060000085038800000000c05100800001400a201000000010220000000c110480c000008262901800000180e201000006000c40a0000084018804000018201101800002400e201
  | 6 => 0x19220200000000384040000182421008008124041301000002090a406000001002881400000a2071008000010484201000006481c40a0000010038814000010a05102800003040a2050000001014402000009130080c000018207102800002140e203000006480c40a0000085008800000018a421018000014002203000006080c40a00000c520480c00000006488280000000c0103000002080c40600510c9038c040000000028810000021441200000824290260200000110388140000082609008000010402203
  | 7 => 0x10268882602000000030041400001a0409008000020485203000008090840200000c500880c000000003083000002100e201000002099040a00000c90288140000000420818000032406201000004881c40600000c8008814000018a0510180000304c0203000006080440a00510c9204c0400001a220901800003140e2030000060908406000000032041400000004008280000244c42010008264902602000000021441400001026490180000104c4203002886480460200000122148000000102629018000000002100
  | 8 => 0x8299040600000c9028804000010a01100800000440a201000000000c202000000020440400000220510180000000851010000000004202000000031040c000018a2090280000000c9103000000018a20a000000021440c00001a00510080000104c9201000000000c206000000021440000001a240900800000000a103000000018a20200000c10288040000000628818000000041101000000008220600000c50088040000000050808000034041205000006280c406000001232480400000a2071018014434481301
  | 9 => 0x2099040600000c51048040000122071008000021481201000006400440200000110388040000182031008000031441203000006801440600001052048040000102629008000000085107000000018820200000c8038804000010205100800002400e203000002099040200000c800880c00001920110080000344412010000040990402000000030440400001020510180000000c4100000000001420000000c803880c00001926410180000324852010000064814406000000021040400000000308000000324c8201
  | 10 => 0x6408080000000c8103000006081c402000008132080c000010a07100800002144120300000628144020000085104804000018a07100800000440e203000006490240200000d00288140000000640800000024441201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10401e0205024040b070141a0c058280409040100607010180405010100403008080200
  | 4, 1 => 0xe06c0c090d00832020603004180105c2c020280820150a04c2408010080406048102208
  | 4, 2 => 0x140184e150100804021309418020b0081807060900423110840420008403e130f00c081d
  | 4, 3 => 0x118701802030a034080601838271784c5c13060b4042c060780c02158085408148683a02
  | 4, 4 => 0x1030542b0f008720b0983404321c0083a021b8d864351a0cc1409018c86202080306002
  | 4, 5 => 0x20028123f0104404021f038143d050f07602010183402020083c120308c6e031d0100c2a
  | 4, 6 => 0x2281020441305c86021289c5a02010080222211040a0c010400002098805602178082c13
  | 4, 7 => 0x280c01010143616
  | 5, 0 => 0x28808180b280309e0c271089a16078948c2e05054982a2512c26352512490472304c0413
  | 5, 1 => 0x2f174b80b0992c2a5b2d0d0b24b2c02c4e571705c34562a83020022a024a63b010f82252
  | 5, 2 => 0x90f4d06701150cc5132990182731988020f1c1407c1d048c8a41712044c246300dc765f
  | 5, 3 => 0x8930046b1f114d4080f008183b0898492692b0e418350e1a42608260ac56100a1087a24
  | 5, 4 => 0x2519cb0160100c2671061c0de020a1b8986d25820c04d2e818cc0d23814106c2a040186c
  | 5, 5 => 0x21008f0673114080770599c10760b9d476740b008b273028200413279147c13060b8e46d
  | 5, 6 => 0x201cc4402412041a803f814041309808fc080b814fa13011f0f65815040167a1e8b4f211
  | 5, 7 => 0x4421c38030280c041a3d874208633014342e29050266f171c4205a060a80485420950608
  | 5, 8 => 0x79a0568206130bc3504951042702a346a1328230184c0622c0a67192284e0f03224345b
  | 5, 9 => 0x1e814041a38a4418131a948b03505050d26721240048f130c8a01a2b22cdc5d470302e19
  | 5, 10 => 0x48080a994c0305697248300496280ec2c95360107c9449868100a190f83a92098c89262
  | 5, 11 => 0xe9b93a3f09a70a44007844203d4d9602e030404d08103e8a8200c158588a7b01260109a
  | 5, 12 => 0x158a8046002940ac1401284181d06008d00241890d8a04f8447a20410b8149e148a48884
  | 5, 13 => 0x5282092130d0ec2e3d078881e025228c3c6d0989c1002061891a17512103815108749813
  | 5, 14 => 0x1264044c082ad366407aa91017040581a21061e15220028ad2c2b541554e98530085432
  | 5, 15 => 0x592c44cb00602498af2b0b95803282b8926156918dc24232a1583e1583c480c0d184b08b
  | 5, 16 => 0x98216c020602006085a84c0a08062d166140b2450c0242958349f04088227b231088403
  | 5, 17 => 0x7944287b538ac56961e8081e0c1285816052b1ed44bb41029747c011317227098f970b7
  | 5, 18 => 0x10ecb2bf3fa9048402e09d7c130f8150463430217a260b8452446120f41040170a17802
  | 5, 19 => 0xd1f02e151ab000a1c4c8ad560209820d01313814345401985061359a4096160b821340c
  | 5, 20 => 0x284d3e021583ca02b2eac818501f84418101e8148c633d8f8d26635b0418325d8a48413
  | 5, 21 => 0x11cc7ac71d9580a456304c9810628cc06c4251c4dac35f0f4d0084384c541c1585d8402
  | 5, 22 => 0x28f8068604008c20215b300646089a418022d80ca05228b2c04ca342b46ec90185d90a0
  | 5, 23 => 0x400990be1e80c1405249402a50170b884cf3208484243305084ce099f1562e2f0099a5e
  | 5, 24 => 0x1e809824c0c8f9829b36848984b1db442032340082c2709150a2a40c0a0042b37b402206
  | 5, 25 => 0x2335c18612c2c5acd506350d60235b4c2c17690300608190315208281f11c130c8088c61
  | 5, 26 => 0x498509613028308c0206128563b0b9c4181f2c05810196d0d820d9190edb0501a8083458
  | 5, 27 => 0x3704dbc592595976251bb74c8391709cea40059f424840e370f6db149146452211fc8a17
  | 5, 28 => 0x5f34c1e0f2307156a102824045e04108040d098b948610903c4e9f1516c240515831be6f
  | 5, 29 => 0x11b8c204158d52c2404030106008808d6654aaa4549569020dc0c260f4040c320841856
  | 5, 30 => 0xf2f9c6650f84dc466708f5c0422109cde5021348a62a09b80940202b80bc0b02820541d
  | 5, 31 => 0xa158264c010300a9f08848e23d0605cae460637896842a8080417079c41e4b42b9410e4
  | 5, 32 => 0xb8081450111c8ae163d8ecc8640b99c4ee77303018501e9ac2a563097026503106420a0
  | 5, 33 => 0x2949d608411ccc60530ba8b0020b8082658363a50cab0a1a0a85804140761274184ea49
  | 5, 34 => 0x5bb85c737682dd8130a180dae5300a86a4228030dc6312118ac1113a6cd286210089846
  | 5, 35 => 0x22091786128079e20208858566625bc03a1a098a81652778f84c651589c2611379482a50
  | 5, 36 => 0x6029207d1927d2c621e94828024182c182e0603010132b0f464c50b8c8723b07aecb017
  | 5, 37 => 0x2c188ae740e97c0a98251d5061121014ae0b2304c76d8168c8340c2b2ada60b012fc2602
  | 5, 38 => 0x28830aead121b4049820008265142070024b1a8081e833d879641a33990ce10750ec2e32
  | 5, 39 => 0x1d8902402010dc562b0a9702805170c010bd01119ea11081703cf00d3d1e63e2c9147cf2
  | 5, 40 => 0x7b0082017430304e491a855080c061442c83120f5727c4a04cb0031f020e2f00b9f8180c
  | 5, 41 => 0x171f0101332845280501148fe054d8ad56023e99c4e240300cce14040081e2407821483e
  | 5, 42 => 0x121038050d0ac7c4c040f57a0c2eac82824041983a1c693e1ee6b06190040823324a002
  | 5, 43 => 0x2b8686a511a9a4603d1dbf0b6fb29914381501be8ce660b84d0e0e6c26c18107c870ac3d
  | 5, 44 => 0x1a940d80c2f02cb22e309b442143e3f4d6423985856271d92d0a1707ab06ea4060a80455
  | 5, 45 => 0x28ad280c7f0143a612b008e8024a0284808368248c1d1492c101e24868c8213292c0a37
  | 5, 46 => 0xe830d652338f4187e093fc867c2604d724a061988c174b1202c9b10aec645d158ac1027
  | 5, 47 => 0x800b4d8910994c6ed0010b8347e0104c2e2428850b00538a500a7c380088c351da9c7a16
  | 5, 48 => 0x4c998aa0c1596cd6020440496247c0944e83313142ce07f04cb80c6f0902c0626908a42b
  | 5, 49 => 0x2e80824240b8e814111a8741e144c02204020400c8c1303190c85413aa4a0024b2992a55
  | 5, 50 => 0x2b1456c0d758302303061f80a641089c180536305ac0206015f60c06068045e331407a0c
  | 5, 51 => 0x163c980f03b0b80c2e501d904047e0b87418650a9084e1708018ac6e280dc0504
  | 6, 0 => 0x850201063640a8de24170f80a3e8402c842e37424df084141e0d0517258de6f41ad99263
  | 6, 1 => 0x418c34f5258160e02768ac202b379f8110c859b8dc2e30a0d2c6f011d8c6517537824b9
  | 6, 2 => 0x40c3820a7378305c5c6421dcc966fc161a8729015187364a9dbc1a17014c62a060310e51
  | 6, 3 => 0x172052ce60d11a200c82a25026e73258e62e3f3205c2a6f398100c39a90df0f370f5023d
  | 6, 4 => 0x89c3e10751d9bdd50f702a4a8500818c0b0f44a5849120643e226343ae6190c2b4310208
  | 6, 5 => 0x409ce1073879b9fd156f259729640890c205043a916a70b814b0de43c31d4f537186290f
  | 6, 6 => 0x1243a2c0c02b24f719319bcde081221c1a878b98dbe088582018678c3040b17210ba2c46
  | 6, 7 => 0x4b421d46e2e820de1a3706a2805124210e6f398905d0784224346f3099e34753f8685c08
  | 6, 8 => 0x3998610628d39810960618e2e6e4b068762439830c3170d29d0496410912ce01518e3714
  | 6, 9 => 0x637e0e61281b2188186031d91d6f1be1814010310ede5cc68c26307b78dc1706325031c
  | 6, 10 => 0x58221f0506040c23b061bd06768783172732b030e602040f6288c379be190c7a9bd0e24
  | 6, 11 => 0x87ba8c6638798c5d1b4fc3ce6121d9b8890f39a042e6e029bc10f10445c4896371ccc673
  | 6, 12 => 0x3d43c3473040585d074600818738a3f912c9329d80a6f312e45c76319410e6104090de76
  | 6, 13 => 0x2ea060e814b18cc69802c68e6637a03228050e8b8de6f0420cc714374385d1717050045d
  | 6, 14 => 0x232180abe4b425191b4b4263e61338423c624b1f8c22431a592ce66f18a0e96879cc0a0c
  | 6, 15 => 0x74c1c5d0c371da3e5c41c1572054c021be968648004e643a58de6164974186331868de2a
  | 6, 16 => 0x3703218630d1cc8cfe7989102960600d722a9098dea7b37c31bc2e899cdea570b260e287
  | 6, 17 => 0x11d5bc9630bf90e6f0d050e61d30b2646ea37a32446f7aa3212892e8b8df0c0b1ba2e63
  | 6, 18 => 0x33bd4c687373d418633198c0526841859289928305c421702248244384c0714170dc0a08
  | 6, 19 => 0x539b8480839b7c0a084c3244f1402a0638ea841250f07011be0a6843bfa2808893254905
  | 6, 20 => 0x2e98cdc020a4a5186f4d82011089409c346f44c68de6130c4e4e49173992c24068301808
  | 6, 21 => 0x8dc3a540583c1cdc05061bcc66329c1cdf0989c31bc0843a1cc69309c95ea810d0681873
  | 6, 22 => 0x31b98ec8c5ca30de2e828208507213a8d00504174103a4b141188909a30191a7047dd40c
  | 6, 23 => 0x87c3cc62e2592c266393820100c15459f51731a5a282e399be2ec137258e70f082581817
  | 6, 24 => 0x8d4640adf8d41cc602090b8e6f5234adcc08308b9bc86311cc2d1a309a20f0f1703102c9
  | 6, 25 => 0x5cbf9ea6e4344d92b9899d94e9840a050e0512030350b171ce24633098d7c83878b81008
  | 6, 26 => 0x6f4897c700bb9a341789975d40587c22122e30925c12d1d890772c8db98dcde839be5408
  | 6, 27 => 0x751b9180c02a6d186e4b45d12680609cc7090d1bc5c086f008fe73371852c618d1bdd473
  | 6, 28 => 0x379ccfc0c39ca4182e4641e246f829ce180c19378de0831b79c02e4b18418873325a108c
  | 6, 29 => 0x680b80a9531a30c6877318dbc0c87c4dd5074b09178872e834c2940282212e0890082008
  | 6, 30 => 0x8baec0a0c062fc24080d21d720c4098cc24b8a118c6022319a1ee6892580a81374501913
  | 6, 31 => 0x41980a613a4b8e70843c6ce661809cd4e96120220e08861cd0251061be0f0f011bc1108
  | 6, 32 => 0x3721c5c96061be1e5c3b03239125cc221e028d206162e8c18536024b020ecde37a043408
  | 6, 33 => 0x8dc6c0a6f30b24111b0b814180531a05922a370140aea31814a46f46118c208170312c87
  | 6, 34 => 0x3798ce66339831cc7397c31026e5dc24e70f84820d073233785c962ea585c2e7a8162122
  | 6, 35 => 0x39bd418d343259022e0598d0e462ea5a0a0c86030dc5198142192a439b8100b0142018a7
  | 6, 36 => 0x43820482e461cc8c27060917661028685c58734305c613798d0ee937030dd141721e44b9
  | 6, 37 => 0x171da2863043d4ff071202e18811ac38c6875f014190889430df120644e34c12e3805c2e
  | 6, 38 => 0x3784c16638798cc2547f014186e4b18d06c93b0424a6f39cc40ad31746834df062585d1b
  | 6, 39 => 0x4b030162e8b0aa3513123d61e6c83820dd1431a1c340831031026f08259bf140284e0f0f
  | 6, 40 => 0x64831131743809189602b245602409bc20de379f8110c040d4dd0b5f01410663798e1267
  | 6, 41 => 0x7545e262e1e9cc206e0144e0a46989cd3e732e9bc106e938ee349639a1cc60c8603ce6d3
  | 6, 42 => 0xd040de968dc6a0a6199468286e3b040c2510e821726e3980a245d37068de6f3d1da3424
  | 6, 43 => 0x753261f1b8a030ec6f319bd7333043785c6f1743e282a64c1c18723741deb0723091bc13
  | 6, 44 => 0x3198cdd2a8d8b8e708388b8e65d371ce2cea11430dc6f012062405400090f057a8b8c608
  | 6, 45 => 0x331ccf610439502c899a01407220418c34b9171e102c98402035256f18e407b3d820111b
  | 6, 46 => 0x12204e70f840220e2b82c4e0f08899b904760d2081805398b9fc8c40c240a968a18426bb
  | 6, 47 => 0x4c015622640b4e6a6f399bce68c5f37a1210120ed02676f1bcce2409822350d7c820c66e
  | 6, 48 => 0x1218dd48c041a0488106430e2de838320e0c01225133643021230883c1cc2a75c868100c
  | 6, 49 => 0x41bd4e1a4b918047f029bd0e0c019ce70c939c3e6e6f89b24ec2743985d463098901887
  | 6, 50 => 0x8798c484c2c00e1e63491bdbc736f01448f5408310e0c17032126f9c8510e8773015326e
  | 6, 51 => 0x318b92d13249d8dd1b30868a1134b219cc0c091ccde1d7a9b918f5289be1116399b81087
  | 6, 52 => 0x39b785c2e1737848963d8094e610439810ea0ea32269a8c4245d1631a1cdc9f82c58de81
  | 6, 53 => 0x4118a0ea004119d41d8b8210f14370310f0e40820c69b4623112a7378b8182405ba45d1b
  | 6, 54 => 0x70090ba051718d187b93a1e1273951b85c730421dbc0f4b068193a0d41dd50982c313e08
  | 6, 55 => 0x7018584569691a187383b25720c409be1e6f201d9305d0418dcd1a040b83a0c8d4801008
  | 6, 56 => 0x4398cdc638445cdcfd0e814b105011cdcd3c31ced0282041ccd08738ca97267954500507
  | 6, 57 => 0x8b00ce71a65c3e1a964b2041f3e82cf59287821cd66fe43890dc6f01b79d4734b048c673
  | 6, 58 => 0x5c80c0a0531a05be6f04208c34137d01c06304068ba0230a1e7e24432261e351ac1c7c87
  | 6, 59 => 0x61492c0c0e924ff074b184dc0c4b3d5726f860f9ea6f2b020ec0237919fc0b0445d0e6f
  | 6, 60 => 0x121845cde37b785d1617176309687984566f0637dbd1f07c6a170f84c5a36ea6f0690e87
  | 6, 61 => 0x2c1c0b070644ca0861ea04de0839a26100c9506a0b22a1021a26e4b2ec3a8182a6d2c9b
  | 6, 62 => 0x7ab78e6d417205bc0c8c44a18164b05cdd1440c1c2073838908c0831b98194331b990f0f
  | 6, 63 => 0x3b9b8e60837468182e840ac346f43a1c5c02398b8c6055383242f41737a280c02c1ce624
  | 6, 64 => 0x12480181a029bd406f3b068dcea82a7cba2e3084c5c13175120b1b1707d926f3998cdc63
  | 6, 65 => 0x29be1f0839c80c6964b4488c63373d4c30c4b109be053798e283d043f85c29040340a3e
  | 6, 66 => 0x40a309687399d9bc05a28d5722b029840412409bcc6897509c5d0f170150f08648ac0a6f
  | 6, 67 => 0x4480d023d82c25031b520499309731ccc60c0641d02243198c84631706a1946399cc4e81
  | 6, 68 => 0x12258dc051725a1c616f37a26024b126360574a30deea39c20190802a592c8c82b7a8e0c
  | 6, 69 => 0x43a04ec020441d730f3b430dc81061d9ea053721e26245c8201073060b85c028b9b9926f
  | 6, 70 => 0x8398ca41a0582022667083218038634e1112171be350b67d220e6f641cdbd0f31a1c5c05
  | 6, 71 => 0xb8141f224602193080137e4adf02868de0889290de2402974fc540821c05197abd4186f
  | 6, 72 => 0x378085cdf3b468df0f408b90e63731600652281ce0f0c7a8521073703785c0b408140a2e
  | 6, 73 => 0x60c5ce663841b9bd120121e2827a189216e66bb7a42de1246a0e63521cc5c878737a2661
  | 6, 74 => 0x9430491a30ba81a2439a1c8c0c898b9520c2806a0a960618518736f18c0a084498cde5d
  | 6, 75 => 0x2a1dd50506091d424171cd1608a4b78e62e0298d0e6f37321d48c370160ef9462e5ed02
  | 6, 76 => 0x8b326287f028a810736fb79ea634b21c321206bd5b3330e98e348164a585c6e02b041e35
  | 6, 77 => 0x372a4c29617206360883890de8c7a8b85c1a861192d0f15a04ad0f0d1bcc72102c1c1073
  | 6, 78 => 0x8da1dfc12041ec18a76f0157250899bc18398c8a912736fc3a3d338b204dedf8d1f8c30c
  | 6, 79 => 0x750a85d4b01226446f87c3c548c87528c610
  | 7, 0 => 0x2816102e17468110b8c1840b0704090108c84822171802820c31430891134c04020106e
  | 7, 1 => 0x43a321208041bc5c1a448150e0830814dc9630820ec765cae41008378b8c307042583487
  | 7, 2 => 0x12022342e83a581008029cc110b8c184c20c040305c61041d81005029bc106117014e661
  | 7, 3 => 0x318140b2a02820494c0d3aa16df040323461309cd120c12022546e398201005408301005
  | 7, 4 => 0x8d984110884ba8c2de8398c111b17020111a041bc10ea89450100802816180504015bc08
  | 7, 5 => 0x2c30c2058d01448051721e2518171869808a6b9a102e171860e616f0905c6337020c261
  | 7, 6 => 0x8d0221f0c30890480840b980a0504184c261041cc340c1241cc20895398100804068de6f
  | 7, 7 => 0x31d3610738282048084b379126f02c6a254d8d890102e040140a7337090c261061cce608
  | 7, 8 => 0x31820c62e37814c20830b250e6302815d4ea028140a0517020de0882c1c1008862040a73
  | 7, 9 => 0x840163405309840a61040212c2e30c4cc2c9044211261041845c0531b9a0a6e4b0140b14
  | 7, 10 => 0x4b44e280282985bc0804020106375399cc61308145d4d02816540517324102e02816182e
  | 7, 11 => 0x17015bc0c040b90281828ba9808899cce60c6f0b85c6e0401410054601612088641cc205
  | 7, 12 => 0x30820c2611737e0a6e3081410963198c5c244642435076f9bcde081206a110530822270c
  | 7, 13 => 0x308160a61028b8102e31814100502815bc6e040205d0f0443192c9028162408a6030100c
  | 7, 14 => 0x28201096061d818b90437c0b12120222e6106014101a02816102e02c3cecb9060200b17
  | 7, 15 => 0xd0b80a61878b818086f9bc1824060145c2e02868100c30820ec615c822180589c4c100c
  | 7, 16 => 0xd021720c648201008308300a0886030042e8b9841896308160e2e04020180c8a0140a61
  | 7, 17 => 0x486e
  | 8, 0 => 0x28201005040140a6104020c261
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 2 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 4 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 6 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 7 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 239 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 239 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_864 : ∀ i, 864 ≤ i → i < 877 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 864 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 877 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split (range_split z5_480 z5_496) (range_split z5_512 z5_528))) (range_split (range_split z5_544 (range_split z5_560 z5_576)) (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)))) (range_split (range_split (range_split z5_656 (range_split z5_672 z5_688)) (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752))) (range_split (range_split z5_768 (range_split z5_784 z5_800)) (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864))))))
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
private theorem z6_976 : ∀ i, 976 ≤ i → i < 978 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 976 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 978 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592))) (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)))) (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))))))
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
private theorem z7_240 : ∀ i, 240 ≤ i → i < 250 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 250 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (1225279269882625706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131895__k11_aux

theorem PEqualNP.Outside.V_meta_131895__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225279269882625706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1225279269882625706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131895__k11_aux.upper, PEqualNP.Outside.V_meta_131895__k11_aux.lower⟩
