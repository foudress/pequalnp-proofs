import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100611__k11_aux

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
def goal_127 : Nat := 0xfeaacc00f00000008080000000000000feaacc00f00000008080000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_127
def pairsG : List (Nat × Nat) := [(23, 55), (28, 92), (29, 93), (30, 94), (31, 63), (31, 95), (39, 55), (42, 106), (43, 107), (46, 110), (47, 63), (47, 111), (49, 113), (51, 55), (51, 115), (53, 55), (53, 117), (54, 55), (57, 121), (58, 122), (59, 63), (59, 123), (60, 124), (61, 63), (61, 125), (62, 63), (62, 126), (74, 106), (75, 107), (76, 92), (77, 93), (78, 94), (78, 110), (79, 95), (79, 111), (81, 113), (83, 115), (84, 92), (85, 93), (85, 117), (86, 94), (87, 95), (87, 119), (88, 92), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (97, 113), (98, 106), (99, 107), (99, 115), (101, 117), (102, 110), (103, 111), (103, 119), (104, 106), (105, 107), (105, 121), (108, 110), (108, 124), (109, 111), (109, 125), (112, 113), (114, 115), (114, 122), (116, 117), (116, 124), (118, 119), (118, 126), (120, 121), (120, 122), (120, 124)]
def r1sG : List Nat := [23, 28, 29, 30, 31, 31, 39, 42, 43, 46, 47, 47, 49, 51, 51, 53, 53, 54, 57, 58, 59, 59, 60, 61, 61, 62, 62, 74, 75, 76, 77, 78, 78, 79, 79, 81, 83, 84, 85, 85, 86, 87, 87, 88, 89, 89, 90, 90, 91, 91, 97, 98, 99, 99, 101, 102, 103, 103, 104, 105, 105, 108, 108, 109, 109, 112, 114, 114, 116, 116, 118, 118, 120, 120, 120]
def r2sG : List Nat := [55, 92, 93, 94, 63, 95, 55, 106, 107, 110, 63, 111, 113, 55, 115, 55, 117, 55, 121, 122, 63, 123, 124, 63, 125, 63, 126, 106, 107, 92, 93, 94, 110, 95, 111, 113, 115, 92, 93, 117, 94, 95, 119, 92, 93, 121, 94, 122, 95, 123, 113, 106, 107, 115, 117, 110, 111, 119, 106, 107, 121, 110, 124, 111, 125, 113, 115, 122, 117, 124, 119, 126, 121, 122, 124]
def mpG : Nat := 0x7ffffffffffffffffff
def pool6G : List Nat := [68425144687671, 120049657934186, 130083141540970, 95998549309276, 100189696125532, 129996818963569, 67325632601143, 68433734625847, 113624692186225, 86270448202076, 120109556184924, 99223328484188, 85891551541084, 120109553117788, 86995355266652, 86028990756700]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 28
  | 6 => 513
  | 7 => 1655
  | 8 => 843
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa9d5d1fe
  | 5, 0 => 0xf8b3643fe7f674bda98dcb14a6cfbfa08f9a2d1a830152cf816449627620bbb56e58ecff63cca112602e71ac5c45b4c65ad8cbcf5152fa034726bc563b8d5ee93b27f06c3873a01a366f4e693015e4f020335db71badc1f8175bcbb60f840aa806734677056e6d25043bb4e300f75599
  | 6, 0 => 0x1063eb9210459ded0fdaa4220fa9bf150f16fb550ec867210eb459e70ea0893e0dfdc9e40db140450dad44c40d9ca19b0d2123a70d1abe440cf95e9b0bafa45a0b1fe2b00a84fe450a380ef10a2f024c0a256a5c09fb626609d210e409baf7d209a901a908ef80ba08e56ae908e35b4008d0c58a08af32320863b3ff085353ab085083590750ceff073533b6071aca5f06cd1f9405e47fa905730ba204ee6d67047c4d100473cc2e0453b61d03fb1c9e03eb20ac035fcde102fbebd2025851570239c64c022c861e0227baa101ecd2db01e321f501c6b55201b1e652018c655f018581f701735e1801665c9a00ff2c7900edbce50086150e003fdc58001079ea
  | 6, 1 => 0x21fe232b21b9a97121b77141217e88a6217804da212d66b820ee335520e5f252202af72b1fb82d731fa2bcfb1f94a1201f4d9f861f45397f1ea0c4001e73b4f61e0f05271dc119841db701da1ce065791c8bfb3f1c1ed71c1babb2231b98aa761b963a721b5e16071b5d86931adedf7d1addb07d1a7343021a2adf8919d7d27918ab15f717f6bf5a17f2eab217acd70617a6e83e17a17a77177f13601734fb3f16560c4615d61504153271cb148fac9f148eaf8814820ea5146f783c1466fab313dccd1c13863b641346b5fc133958aa12cfb5ff12a3172312a2a6f512971e5612855b04123f87e111cc76e71182fb251127472c110cc9d310fb507610a91f81
  | 6, 2 => 0x324e6df0319ed997318269ce3176536d31107bd830d6b87e3081ff09307309c3300c10622fae443d2f8e83012f654a5b2f55647e2f3f2c502f0c67022eb0eeff2e9800da2e83dff52e69cbf72db2f07e2da74bb62d5d3ef72d05baa12c5aabf92c14dabd2c0753bf2bcb138e2bbbdd222b6147192afe22fe2ac488a42a7904972a2c95cd2a164d3b299bc1e0296bc30b295071f8289b413a28963566284fbc1328351231280315b127a69e8a2774c7c6275e69d9274de056273d6f48273c54d62730545a267411a2266796a2266637452640582125c037e42492db0523c6f6a1232f8d6f232b6cc7229f3d38225ba2a7222fd1bd222ae81c220dc53821ff6a30
  | 6, 3 => 0x475664004724945d470dc9af46d9b8fa4624709c462302e246194a9e45cedbce459499ec4539c60b44c1aaaa44b9040a441ee50343d4d00943d1983343a498a0436ce6d04325bb7e42f75c9f4288700f4247a0a1418159fb415717af410eccb240f9514040de287b40803fe4403d35b23f9176583f8ac88b3f65e7f43ee3005d3dd8cb843d06b18d3c95122a3c7af0b93c4a03b63c394d9b3bf33cf83b96a0e83b8820f93a7f170239ce080a38d0e92b38acef77381e986637e1ea7f37aecd1437a6a9f93701c37136c17b2736b32cef3651b677363c029d3603aac235dc2a1435db947c357ac8c53516b214342d865d33c5ecb53367634332e7a91e32b5acb2
  | 6, 4 => 0x63436ce0624d001760b9032d60b30b4160a1fd48607454a36060114a605dd7ca5f4d35705e0cd01e5dd2273d5d7662ae5d3febd55c59d1a25be9065f5bcd175f5bbe0abb5b2875e95aa5c45959e3d0d55960bc74594311d4593f7089591bd103589b160b583bf508575116b157106d49567bf216564b8a375647c1e854eaa604543927a55400518352df668651feace251fa9e5f51df0e0a51c871dc5017abc2500f703950068fd84fc31a094f7833134f2ce9444e8cb96a4e36fd8f4e2c07c74da6124e4d7b9ec24c7a59644c04072a4a722e714a65481c4a219f0049ae2e9e497a1cd3496d719649316ef048a461d4487d0113480c8c2347d8738847b0c794
  | 6, 5 => 0x836b2d9e835527ed82e3f6ce82c3d7f782c2fc9a8246d5288033a8577f54d1e87ebc179b7e47644d7de5584d7c6b488c7c1f55087b0719517ad33f027a9fdb987a57d5bc7a1415af79fe80ce799b9cfb7923f44978d0532d784c4c4976e9c1b176b616c676ab129a766e88ec7636276475e43537756eef2c7550939d744968b7725d2b1671e1099271c6f1b7719e4bcd71543d5f711096da7009635a6f6c7b246f5bc5096f0b996a6edb0ff36eabfa7b6e8706d56b2492186aefc79d6ae8eaa56abead6b6a82a47d6a0c9de56a01ee9269d919a4694126cd693f9a5e68f3fbec665bf373664343a1659a4dd064a1566a646f4b6d64413ea863b2fb9c63984df3
  | 6, 6 => 0xae62b3d4adf4fb33adf114dcacc0c69dabf2ca9ba853ad5fa6f8ae38a6c58daaa54fc23ea48539f2a3b96852a312812ba2792b4d9f51bf269d3a01dc9d32eb259d0b7e099c4c29e19be0c4d59b8f1bdd9b1b0f589aa0f1cd9a9d509b9a634d6a9a0aa27599ac3eed99a7d87c97d18a0a97a2a73396c08b9395932e6094c53d63937ce1dd92a1684a9283f14e91baca78913108d49098da1c907e80cf906e65aa8ff4f07d8e4273158d199a378cf978fa8cdb9e198c98cfbe8bfbc27e8b72df238b162eb78adb39318a2595e589e945bc89479fb988cdb97c87d998d987376d1c86c0838b8666e3e1861924cd85ee5414853bfdba849d57a9842a9ca083a2fa8e
  | 6, 7 => 0xf74b0d6af6a5c1adf5474467f3ff57c7f0b49784ef1694dfeb39915feb0d498eea946691e7f674bde6c9c847e34217c4e1e52835dff59ba7dfc21766df650e40df2a248fdf1b6584dbdee6b7dba1636fda55e741d5c0e3d2d41b7b93cf9fc8e7cebdc6aacc13dbc4ca2017aec9439cb4c8425451c69342fec66b6c2fc628a444c5e2a70ac5c77d1ac5681336c2727a90c25bd0fac2469262c0f4f264bf778c79bf191d62be57dd98bbdce0babb3f0778babd3c41ba1a5619b9e1d70db9da2dcdb96108cfb94a2160b85fbaf0b7c42d0ab71bc37bb6a1cfa8b64b8be7b5f8c31eb3bf29e7b383e033b36cc8c7b2b15729b28487b4b24c7f97b1c02771af1f097c
  | 6, 8 => 0xfba35066
  | 7, 0 => 0x534e27e052a474c05154b0104f27c6e04efe59204d30b6e04d04f7504c9cdcd04c274a204bc7839049854cd045ad59204597f0c041491590409a9b203e5d37903d8d98203d7999b03d1490503b6601303ab2eb5039d8bc8039ca40c037b898703652a720357ab1f034829b8034602490310ecb70307533202dd727602d6b59702cd2a1102c3a51a02c14a7a02af43b6029d95b70285c8da027bfc24025be68502451e7e023627df0220a752021931bd01db182601d9bbc601c4277f01c0a2e7016eee090153bb15014b17eb01314bf4010daddf00fe0bba00e3454100ddacaa00bd337000bc689c009d9877008cadbf002bd691002734cd00086ca600026d3f
  | 7, 1 => 0x98f4acd098bc15f097dd11a0975d7d209717e6809380fd4092ba000091783d6090bc32608ff05a508ec05ad08e35b4008b8619108b4d95c089a90f10894db8b0891d3ec087b95a008740a7a08730c6c085814c60854b3340827b3a10810f86f080ed28007f001d107cfc75b07c4f17b07b3f6a507986884079798d6078b162f07778738076ca8b507689f95074f5184073ebfe6072f7f9a071b81b706f32c2d06f1647006e6a5af06e6829306d3d5a706cb4f9006a079db06931115068465340679547206702c4b064302cb0630f1ee061fa530060a6a3f05d2cba305b0d54a05af99e505adbcb6059368410587632c056c0a580562d82e05521b86053fd139
  | 7, 2 => 0xf3385cf0f2360c70efe9d130e9bbe830e977a600e6fa2b50e64937e0e41ea2f0e3737650e18e35e0e150fb00de589d40d6cdfe80d69f8b30d4eb07c0d4d055b0d37c6c30d1cb5990d16d6460cfefdb80cfb183d0ced781e0ce706bd0cd661dd0cd582ae0ccb350e0c7697f70c5937bf0c530b5b0c52c6710c51f0e90c33e2950c18ba750bfe21200be626c50bd97f010b9faaee0b9cd77b0b9916730b90e4b00b802fe30b5aefaf0b4e86960b37ca880b20270b0b1def470ab9361b0a9c659f0a91bd830a7fa2dc0a6e173a0a5779500a51f6cf0a4866b60a3ba75e0a3b04730a35e04f0a1983df0a15f3e709ec861709e8b8d709e6949509a901a90998f671
  | 7, 3 => 0x14fb826a14e9bf2214c4ec8a14c0bcb214a27132146ac20b1424bc5813f1825713ef030c13e7346713db80c413cca60e13b0044513a9910b13a885501399e5af138e48961383946d137d159a134d365e130fd46b1302902812e1a7ed12ba189012a1df221268587c124acf14124a94ac12373fbc12344f221224450012210860120e29b0120d0f3e11ed677b11ec4a09119b4df51192bda4118eddee1184775f116fd0db113ef7131129b4bb111834c710fb507610f75cf310e7060f10c2f50510820ec21067e67b1019c3b41012983e1002ae950fec53740fde9e740fd0eae90fd04d310facef040faae4700fa5401f0fa26a3a0f9a2e550f744e900f3ad1d2
  | 7, 4 => 0x1a8ed1bd1a8af6b41a609bfb1a48036e1a468bb51a1219a919f6988819edad7f19a37236198d37cb195e111b19542f8a194a4127193520121931313f191cc7be19011df9188fb14f188bb0621884713a1874ded01838238b1827dd851815c0da17e67a6017d0b1b817cf9f0c17c43b9017bf34b4179f56e0179e03941776e90c1775f57017732fe5175e0d31175808f0173f6a22173278ed1720c06617115e691707735716fa6d0e16db87d516d9da4616ac241d1677a176166030cc165ad6cc1656649f165248d9163d2d17163044fe162304d0161db57d160187df15e7beba15e1007b15c4d827156458fb155cd01c15568145154aff0b1525feb91515822c
  | 7, 5 => 0x200418631fe187871fd4b6831faac7411f9ae7d91f7542f01f6543ba1f5c86281f53d4e01f303c131f259a1e1f1952bd1efb0e661ed15e401ec9a6f71ec5cdd51ebb6f221e8148d51e6bce7c1e14bd7d1dff30a61df8bd821dd37b561dd253aa1dc5bfeb1d9eec041d9e8e0a1d8e46ca1d71e87e1d5ce7251d524b421d48f2521d3c2d0e1d1a6fe91d1043301cf51ab41ceaccc41cadccc41c9b82401c8e841f1c8014c21c71e4881c6614f51c402d061c1b4f211bf5e1041bea47711be51b771bd7173a1bc856901bbca6341ba8c3501b81a0291b56186d1b28e6421b1bdf051b11a84e1b02b2151aefe2661acadce91abfa9ea1abab8251aaaa2731a91231c
  | 7, 6 => 0x254d36b02529338924fb646024e08d7224c9371824b2ba81248b05f62465667b244f0573243de9892426f1ca24115f1d23f4142323dab2aa23daaaca23d66c0123af8cc423981680237cdf75236221852355f387233bb589231f235d231a64bb2315b2e2231151c22307a13a22ee679722ebc6ca229f3d382290d02822853e74227eed50227764612271615e225358f3224692d022296db42220601b221f1fc421fd997521f97daf21b9a97121af3d442192358f21833ea12180fbc1214ee9ae2119934a210621ad20f3be7620e5525020d44a1520c57e8d20ae554020a2b740208cfc252086e9f02078117a206c21602022f7f5201b7f3d2014f6c6200d1e75
  | 7, 7 => 0x2ab34bc72aafe87f2aa9d01f2a9d14172a71b0ff2a6230c02a4e6ff52a2fc90329ffda8d29e3487529c0dace2992d30e293cc1c129019fa529018c1128e70e2428dcf65528d8faf328c82b4228ab0abf28a985ec289b556e285987202837ab342822d25f28181b2a27ed577827eb5c7527c49a3a27b7cc6d27b71d74279ef905279ce962279bda77278b7ca52774c7c62757fe6827531fb9273c54d627127599270a080326d01b1826c7c58d26b70f7226a0a84a269b28e9268b5817267a268c267858ab266796a2265d76572636069326332fcf261f05832616ccf426089d152604191425de164a25d19b4025b8ea7e25a9658c259602d1258993a2256d331d
  | 7, 8 => 0x305d900f3051c2d53043c96530285f0f30166e862ff1a14d2fce003c2fcb2f6b2fc5a7dc2fab20bf2fa7ad192fa77c282fa1bc442f9746aa2f8cd8d72f86f8c52f4f3ae72f40f00d2f3605002f2ce4cc2efc0c8a2ea2529b2e51cea52e4f5a0a2e30869a2e2af0ab2e17c79a2e018f942dcabd7e2dc2dfc42dc2b55f2db8c1c32d9b49592d964cd22d94e5da2d920e5c2d8fa4172d7716ed2d6bd8602d62ead42d3c4e342d2626e52cf1b2a32cee312a2cd3970b2cc663a72c8ff57a2c76e7bc2c5edd722c4f33532bef5f272bc41b672bbf38c12bbd11232bb7946e2ba14e5f2b895bc02b6264c42b4fb9e82b4a4e572b3d4ba92b2ee6b12b03ffa72ae90742
  | 7, 9 => 0x38e8bcf2388c8e933844886a37e1107f37235dc336fff84636e0461736c2c61036b910d836b585e236a54b32369f19953698b3b83652973f364a8554362ac5c0362166ce362058003615600935d32f583582d56735548116352a871634fd8f9434fb3b3334ee810e34d458c734c0a980347febe23416970033f5fcc533be657933b6e42433af252d33a2557d336bcf10335a973e33476c9133215d3932f7a62632efd1de32e7a91e32ca9fd232869453328181fc327e91ab327dfa05327a358732607e9c32574ada322e896b31da967a31d1dc0f311bb38730fdb59830f8a76830ea050630d7436830c1874830bf7da730a3dd943096061d306f2de530672346
  | 7, 10 => 0x40e4afa3407c8821406ff8b6406732c94062af3140438986403d35b2403878c840383abf400ff3e13ffa846c3fd77e7f3fd7371e3fa462ac3f9d43603f8a34523f66c3a93f4384b93f4290713f2e5e1d3ef08c283eca3a3f3ec2225c3eb9fe2e3e9706b43e87bd2c3e4b1ee13e29e5f33e06d4c33df1af803dab0aa53da1925e3d79f0be3d57ec1e3d536e2e3d459d153d2edc593d0b30453c58ab683c1464d73c0f25153bf33cf83bce382f3ba5cbe53ba3065a3b8dcaae3b772aa23b56b80b3b4f2ebc3b30234f3b2e2d9b3af7f12a3abcb91e3a6dfa2b3a619ab639c3ebeb39b58883398866643976a0a93971f254395d73d239529d45390a1faa390150a3
  | 7, 11 => 0x4846a5004816ac1647f5327947f4ffc147f4248547deb86147629c2a4747644a47325cd347227eea470492d146b9c0c7469484c74691bf3c466de167466083eb464570ed463433174624709c4611317c4605893145eb763a45d8022045ca2a9945553f88454df6fc452fd3f844c5664a44c3d0ab44b8afa144a83e89449cab7f448f6a414461faaf446036eb4416cac84412fe8643f68e9f43ce907843c3903843b21e80436c9d5f4361a93f42e5da0542b550e6428bfec142890576425cbab8424d1e51421dfd1941e127b141c8b94d41bfbb2641af5a81419026f04164619d41597799413e9ec7413538524128b8584112e01640fea27240f555e240ebd220
  | 7, 12 => 0x4f794c924f6ec1b74f56601e4f52bb704f475a144f3dc68f4f29e0d14f2366ae4f18773d4efdf19c4e6690584e5062214e0cadc64e04f6154ded20334deb8f024dd2f6ac4dcababa4d9dd3c94d599d444cbfb1264cafc42b4ca055284c9f76b04c83a5fa4c76b6584c62234b4c4da15a4c30b8a94c29d6ab4bf060da4be2eb4c4bdc2bbb4bd606374ba183034b8939094b5b394b4b4903c74b01ae4b4af7ca634a9be0704a9105ab4a49732f49a519424991c11b4982a83a4974c047496f69e7496638ed495d7fa1494dc8ea494534e1493c1125492d7257491384b748f03d5148eba98648d1af4748a0f85a48a074f04889dd0b485aadf0484b38dc48471d16
  | 7, 13 => 0x56c6985856b5173b56b3e7e055eca32755e3890655cf1240557e61a3556ef3b35566d9d9556324d5554f9bc45511d2055506e36754984cb35497707f548979ee5471611c546b02085462dc16545d04a75455a11554357bce5428944e5400518353fe502253f4d42853e2c52953d69f4a53c2497f53be1ef953b74a9a539ffbf05357a39c53489516533f520a533d8a4952e892b352bede4352b0354c529265b7528d876d5283bea7525010cd5249aa2d5238f412520bfec0520939355205269551bceae6517d032a516870d551326014512a4ed8510ba27b5105728150a89573507784f94ff74e764fe661fa4fe461ae4fdc9dd44fd735c54f96f76b4f95f291
  | 7, 14 => 0x5e0501665dfc1d035de5ef405ddd22a35dd1ec855db06e0b5d448e255d2a089a5d2738d75d2251fb5cc574705cbea7345ca815a85c10f28a5c09abb45bf685265bf3cfaa5beec3b25be9bf4c5bd404c65bc1c96e5bc0aead5bb5aa935bac8a5f5b7aa5f55b72c7095b5bdba75b4549cd5b2f385c5b2597be5b21f82e5b0e71645af9d14a5ae63bb05acaf7bb5ab49b4a5aa9b1995a9e3d925a659f515a50481d5a3f1ea55a2c7f715a25d2055a04736659d13eaa59c7dc1a59b96e7759b2f5d35991bd9f59775ad45973576b5908c12d5890a389588dd5fc580f9c8b57fffcde5783654a57836091577cac4657725e5657628f55575a42055756bf365744d1d6
  | 7, 15 => 0x66e53e0866dbb40166b227d9669225b26689ded7664bf569664343a166411bde66028f3c65ed416b65cc0cbf65a3f96a65a1aa9e65a0717365148ae764e7d4c564cfb05664b2fce3643c4cfc640b0b216401096263ede77363e67dd563e1f51563e0daa363d4da2762f3446462ed7c3f62e9a1cf62d1bbfe626fbeda6214d4956213a72061f1b53461c4ca0961ba7c19610e0eaf610723526105ed176101f15c60fd27c860ed95f060c7496560b4ef9f60ad96c660927ba8608021b660755279607454a3600736a45ff81b615fc444005f9e2a595f80e1005f57bf115ef28c9d5ee6686b5ee1b02f5ece017d5ecb3bf25ec6fa7f5e253fc65e211ece5e168d08
  | 7, 16 => 0x6f5bc5096f2616a76e93a4626e7d88a06e7d7d3d6e6c0d696e3149cd6e295eb96da735336d97da976d7e288e6d61a6ed6cfe579d6cf2dada6cf2899a6cec92016cb60a406c85ab036c37439b6bf5dc346bdbbe3f6bc734426b9c4fa86b9178b06b56c2126b34f9f16b0f69a26af397156aeb39ee6acac4746ac05b686a7398016a5d6d8d6a5b11cf69fe468069fa57be6989a0f66983ba13692016786900398868f7627768da98a768cf74db68afb5526889e0736884795d6880bd9d687ffb5a6810f87c67f6d03567d199da67d0742167ced44f67be211367ba188f679e922067886c83678286006760805467607f7d674c191667429e446706b16a66f00f70
  | 7, 17 => 0x78bfb3597897571878869379786ac26e78273e627806fb3477e914aa7792520777919002776d562d775bb9297713c9a176e2be9a767eba037655c9c176547652764e922d75eb62dc75e24ff775dd795275b5bd05758df98c7567283f75517b8274ffc07c74c31e33747cec9a744b2fc6743ee0ce7376092573631c917340f0747318b35072f1848772edbd6672bce2ca7265fc27725cb801724f393672395a88722188bb71f0a60171b70596719899b97188028c717cb6c07154a61b713c407e711e87ac70f0696570d40c7e70c409cc70bf0e7c70abd6ca709007b3708c04e0705a60a2705096567016c77e6febd4686fd68da76fbe69386f836e926f6c7b24
  | 7, 18 => 0x82649a2082483f678246d528823ec0d7823aeeab81d4f8b68142ead8812d36fe80b0623380761e007fca414b7fb9bcc77f7740317f34ac6f7f1ebabe7eb5b3787e1cc0b37e0913087de39d737dc6b32f7dbea5f77d6d98b07d6c15fc7d4e079d7d2177ed7d1437bf7d0df1417d0a8db37cfd474b7cea26557cd4847c7c35fc257c2c008d7bfd909a7bf5e21c7ba893367ba719f27b92d5907b87862a7b7562417b7453dc7b6994847b6057077b5f54757b4e07a07b3f20127b3c6fc47b35e3317b1716597ad33f027ad042277ab94d377aac74f27a7d51517a665f637a43d35479f6d08479e783ce79e43c8079a807f8799058d5798b3f537918179b790cbf1e
  | 7, 19 => 0x8de4625f8da15e9c8d6196138d5a122c8d4f442b8d4c72af8d44168d8d31ab898d2739828c5bedf68c492e8e8c484c108b7973b78b7174458aa875a98a88b5ec8a6c67b38a1cea3289a815928973e9a489602e078951777288d88a2d8889514788856b3a887a3a62884e307c882df2678822531b88100a5d8805ca0187df43fd87acb578873708008706894b86cc72ee86a72d5f8698f625868e90528687d549865fd6458653a9c88645f25586388b148611d767860495ee85ad787d859960f1858b4554857a9b8084b54a5f84a63bd9848f9194847892e4840328a083cb0ce183b1fbbd83adc45383969ad58386b1e282bdd06b82af60f18269d1828268524c
  | 7, 20 => 0x9a3a2cdd9a383f6a993a6305991a769d98d1428798a8cb25988d8c2c9876011e9865aac097acbdb197a2a733979656a2975d36c29737e77096dbb83896c5a9eb96c38503967dec13963ad88e961fefa295fee26795ee74c195cf48e894fe525c94b41c9b94b35c5a94880f3c946084ed93c53f1393b4f316938c4e499334d6a19331cd6c92cbdb9a92b87b089248a43491eef7d391c827d091c014fc915194519148ac6d9117501e9113a2ba9110daea90f0952e90e37b619098da1c9063f77e90361c49901edd4290154be98f7661298f156fc48f0e14ce8eec82708eadb4b58eac1c1c8e51afca8e4a8ecf8e1d882c8e0f87228e0ae66d8df3f5888deb1aab
  | 7, 21 => 0xa7012062a6daaecca6d67604a6971700a5ecd2b1a5d11986a5c41861a596f8baa56db6dba5131d6fa4d3afe8a4bc5e18a49e2640a44f2b4aa4291be7a3d65963a39e92f7a36dbfe0a364ba00a3120dc9a2e4e408a2d4b0bba2d128c4a2af6169a23591f7a209c314a20951b7a13bc272a112ac66a11191f4a0801229a020cf0ba01b88d49fa2d57d9f4f3b7b9f2dd7079ebf4db09e937c8b9e7e74ea9e7a98829e7342159e4b06549e1e2fe69dede79d9dbfc3e49d94ea5e9d693aad9d1299bd9cf576d99ce7d7389cc42ee09cb6e0b29c7455d99c663a479c542b6c9c1303029c1267809c03925b9b7673659b0e5f319b02a3d69a9a9c9d9a5a1d339a552cae
  | 7, 22 => 0xb777c4cfb71e3614b710088cb6c11026b608be74b5f12616b5a4d64fb5a3bbd3b50f4362b4f05d68b44b4698b426bb7db4098ec8b38e477eb383e033b2b65ccfb2754e97b203ce36b17be717b135f105b134eff2b06b73f1b03068afafc067caafa095e0af95b2a8af7d8e39af607fceaf4ca8e9af18598aaedc33f9aeb1f0d4aea20834ae608c11adc0bf04adbfe1a6ad97e07ead977fb2acbd1471acadb6c1ac9e83a4ac9d4b7eac65e7a8ac2a7b54ac124d99ac004ad6abd0ec60abb50135ab7527d1ab5b74a9ab303e34ab1a4f76aa5056b2aa331753a9c70475a98b533fa8984b13a890d603a82e5aaba82d0691a7ce4ed5a7a2f1cea73b2015a71f7285
  | 7, 23 => 0xc74dacedc72e71cbc5e9779bc5e03566c58e4a6ec56630fac55a2346c5464492c537b917c5049210c4c0e300c48290e4c463f80ac439c78cc4198dc8c4105186c3a682a9c38904b7c3569fdbc3325963c3246cf4c31dbbbfc313fc70c29cc184c292d9e1c24e5a2fc1bd966dc1afc908c11c134cc0b3447cc0ad0e6bc03ea5a9bfee87bcbfeb7082bfc77b96bf4c849dbe2ad96ebda6d551bd816734bd4b99ecbd3559e1bc74fcc6bc62989dbc42ac35bba7e2a8bb45d26abb20bbcabb0557aabace1b3bbabe8c3abaae640cbaa00935ba1a5619b98de3f4b94cd0e8b93df7dfb9344ae2b8c3dad5b89c9b0fb89a4bd5b874fc83b7dc5233b7ae08a2b7a1f54d
  | 7, 24 => 0xdb89aee9db6cb036db57c61adb2d59dedb234179daa84752da1b93c2d9fa87a1d9ec8cf9d936c051d8b84927d8b3a6c1d833a1aad823e535d71006a7d6f70c71d6e6c563d6cee20ad654ba97d64c5e49d63069a2d600ba5dd5be437dd5aab7c9d5966211d4d7b492d46da0e1d4550fcad43ee6d4d3ceed02d317b4a8d2c617f7d275bea4d140a754d130158dd0e5aa67d0d19668d0100f4bcfed7128cf007eb0ce143b7dcdd53e1bcdd1fc9ccdb5eb8acd8b460ccd7581b5cd679067cd3d5fe9ccf20270ccb0237dcc9ce5a2cc88d239cc478247cbedf5bbcbea7d14cb64243acadd409eca679aaaca2017aec9dbe0cfc91bed65c8425451c7bf2e41c74f970a
  | 7, 25 => 0xffc39132fe724f09fde618fefd3aee6dfcef2995fc5978d2f8b84f4ff84907b6f7a652a3f76ac41ff72cb833f5f49226f55246cef51d4c03f4a87c20f417d57ff3667e36f3643e79f22a66b7f0befecff0af8180f09c7637efd9d97ded4a3ecaecfb6a2aeceadfc1ecdbce4bebc08a49eb8a2c20ea86bbdde96eb876e9310227e87bdcd7e7f9ecdfe7e61875e7bf7392e6b2ecbee692b248e668c321e603d098e58bbf71e4ae3a4ae3d9d697e32ee5ede323df01e2f11c14e2e37376e1ed1569dfb706f8df752a01deea97d0debad3e1dd34b1b8dc185a64dbd46349
  | 8, 0 => 0xb0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d60a1983df09de22d109d68ccf09c00ece09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b07b290a5078c230207778738074f616d074f5184072f7f9a069910f8068a02260632ec640630f1ee0611f02b05dedabf0542e9eb053879fc04d9263804c063540449746d03c5ab7203b7b653039fa6b50373a7290335e21d030b9f2e02c61e3b02aad2c5029f3d0302364b0c02211b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x155cd01c1527ed7e1526407d143b447a13f1825713e213d413e03d4013d5d67113b9b2991398ef5013753dcd13741cbf136e7e03134c04e31344524f13172ba712dcf80212afea60127e0843120d0f3e120700081203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100ddd37100673930fd78a7a0fccaf800fc3b1df0f5790440f3fa5900f3ad1d20f2555520f1efb710f0eb80d0ebf39420ebc67fb0e5a47ce0e0815b50dd52f760dc84fe20dadfa5a0d8df5e50d3268a60cf90b1c0ce9471e0c96cc030c7be21b0c773f860c61d3620c5d09e50c5937bf0c51f0e90c3965cf0c0d30c80bfe0a830b179fc8
  | 8, 2 => 0x24bbdf5924582c842406283b23d66c0123d4433c23c8f7f1239cfdf3237cdf7523511c7e227957f7224ab55922406769211ed87820e76f1520d44a152073dbac1f6c42e51f598dcd1f521a9e1f233dd11f1de2f31ec5cdd51e6c691a1e57e5a11dedaf2f1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b458e0c1afe2ed51aea0a4d1ac0a6871ab26ac11a8a871e1a69146e1a468bb51a0a904719d9378519cec22119adf713194af0fa19056fde18f6971718d249fc182316f117e236e617d0b1b8179e92531795e89716fa6d0e168f19c1166637bb16410bfc15ecdf7b15d5932115c9f8f4
  | 8, 3 => 0x2f2a78582ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42dbc729b2d9c2f0a2d964cd22d8fa4172d85324f2d616a342d5db3a82d194d4a2c54b4db2c1b908a2c07c3d52bef5f272b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a4383fa2a2fc9032a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb298a64c92946da27292cd5a028e43b1e28d33cda28c93b4a28c7ba932837ab34281f543527fbd72727b71d74279ef9052788a41f27700177273c54d626e916e926bb1858264ef7d726404a90263c19f42629e4ba2617efd52603f20d25ece7b725c7729b25b8ea7e258b089325050bbd24ebbc02
  | 8, 4 => 0x3d79f0be3d4653de3d421e443d09ae7a3cecc7523ceb48163c82caf53c1a0eb13bef7fd43b7a38d33b772aa23b26574a3ad1ad2e3ac240543ab903833a5d6d8d3a4adc8f39b588833958a0f3394f079338e1339038b5980338334b8d378e462f375cae673758d8c136b8da2f36703f89362d840b360b263135d682b235a63ddb35758c3a353ad8eb351f28e734fd8f9434ee810e34b61b21342fa7293415ef49340a2dc333af252d3320e7c332f7a62632ebe77732624d2e326090e2321af59831f62cad31e4c1ee31cf51d531cd2cc231caa44b316461b03157935130f8a76830f503c130ef0df930dfb2f830a3dd9430672346304d10ac2fa0f73f2f407caf
  | 8, 5 => 0x4d0926484c976bcf4c197ce34beff0934b8bd0864b68370a4a46c8134a3e12424a13c5714999d4f84982a83a4974c047493fdda948ecdfec4881287348729a87485d335648262bfc47fa03ff47aa8650479eb2bf475dbbe84747e7a84732c7a14729fcca4719203d467d24f346710d20465f8381462e36a145f211654553225e4518904744fac76444bce07c44a1f91243cfec72431145a443007ac4428905764273a13c426ce2424210a9cf41bedf3841a7931141a5e610416b83fa4123d2d440fbaa5140c7e707404f1c0b404bf1993f6bf1183f3c68383f2f8ff33f22939f3f2081f13ef803273ebff62d3ea9d6383e8e344a3e70b6583e26646d3dd5d1c1
  | 8, 6 => 0x5c0969285be9bf4c5b9c324c5b94ae005b642e405b4549cd5b03cc9f5abc8ed05ab1743c5a659f515a2c7f715a126cd759e10fc759d44cdb58d9d41758afec95586cdc5d583fe4dd5783654a57071c3856f6dacc56dea97556cab36256bc14ea5682191155eec6f455ce8c7e55ca6f1f55802c5955432b30551c322b54faa4b65497707f547a381d5471611c53a138d553064a7252f4ce4052d9dbb352993f32529774c25288adbf5259d3f6520cb61851e8ca4851b693ab5184b15050a5f51e50a4bc875024b8534fd860234f47666b4f3dc68f4f23b3f54f18773d4ef8d9b44eca5aec4ea4dd984d8b8bdc4d654bd94d625a1e4d54562f4d4d1ae64d1f0d0a
  | 8, 7 => 0x686b79bd6810f87c67fd978d67f6d03567c38335670c27f966a83bea66a00faf66963696668492776673a3f36633c4bb65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced648b31c7640b0b2163edca6b63e1f51563e0daa3632cf89862e4a8246256236e623d59bb61ea5a3f61c4ca0961acaf4061aab76f6182ff09615fcb716123ef47610435b360de9ed760800df65ffebdc45f0070025ee1b02f5ed814615ec4e5225e76f40d5e48a0085e46c38d5e10b92b5dfdfb1f5df503545df314645dd1ec855d9313835d7a95f95d2251fb5cd9d4965ccd19515c99a7b05c83f2055c6d87de5c4f4d0e5c09abb4
  | 8, 8 => 0x799058d5796de2c779413ee278684b4e781bbe887806fb347761408c775fe21d7703944876f5200b76ce827376c6f065769239d8762e800a75a3384475835276757c98e9757993917546e97a7506df3b74c2d76b748f851c744b2fc67433b9e77432ac4a73effae773d8428573ce2ab672f0848b72de8bd972b23c177265fc27724be98d723112c2712eded37124643070c409cc709f29e0709007b36ffb47d66ffad12e6fe72bac6fe334a96f18262b6efb5b9c6e9f6f316deb298d6ddf9bf86ddf391b6db13d6a6c9dac1a6c6fb5386be756ea6bdfc9916bc50eb06aad1ab56aa6156169dfb63469a020e96990f250698745fb696c7d4d6905f1de687be4eb
  | 8, 9 => 0x8f7d2c1b8f532f108f07ff298ebfc4d98e51afca8d7d2b808d6ad0bf8d6196138cf9d90f8cf5db518bf9ac1f8bf8ef468aebb8cd8a5c003189e55ab88900296988895147887fc31787eccaff873ff22486b12f5d8679d8ee85e9baae85618e7785096e75848e733984833e2e847427a683f51b8583cb0ce18379858d82bdd06b8269d1828245fc6c823aeeab81825f168166b81280f8674380bf2f2980761e00805cdfa17fdacc907f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107df89e587cd1c3137c64df8a7c5139427c35fc257bf5a68f7be7163e7be06ce07b9511f57b71e4607b6994847b4f81ea7a915ed17a7d51517a72d5957a4a86af
  | 8, 10 => 0xa7d6ccb2a7b45779a69ea38aa61d6b52a6132c8fa5b90342a5979a20a5131d6fa4bc5e18a3bc95ada11191f4a0cdf1f5a08c4c909fdffdca9f796eda9ea809f79e937c8b9e7342159e3da5289d9b0b2d9d88b8ae9d74f3089b2729919af4a6149ac5a49b9a412a4699f3538199d191d899a889eb9980045f99563c299953801d98a02c33988d8c2c988a940b980b9786971b78fa971b0b0c96d0746a961097e395beaa369575775e94964da3943c37c09403e07a93ef512a93b4f316936e5d7d92e93b1e92e0a5cc92b87b0892b76c1d925f47ca924c0e4492251e76922391349222e7709176e311913294779117501e90f3b9b090bdf75290bb5efa904481bd
  | 8, 11 => 0xc4068671c401c7bcc3b48228c3951c46c31a71ffc319c056c2f82f95c292d9e1c28895cfc23db30dc1c961a3c1a17268c174ce48c0b1d38bc05ae385bf203be4be3cff8dbda2c2a9bceb6dddbca76cc7bc493651bbec2fc5bb73ec4eba84f501ba0d321fb94a71c2b9344ae2b917cd8fb91526ddb8d96746b8c5c946b8c3dad5b7f3667ab777c4cfb5fea94eb54ee1f2b5416367b38e477eb38bd90ab36f1e86b3294770b2eae545b2c58594b2840b19b1c03c6db1b9b89caf18598aaec60e88ad3efc7bad2b887fac905a35ac040c56ac03c689ac004ad6aba938e9aba72f48ab8343f3ab623f55aaf8f363aa8f5ebaa9dcb0daa9167427a87d0737a854886d
  | 8, 12 => 0xecdca221ea6b2033ea52f08fe9310227e90c618ae6c9add1e5439b84e4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1b418c1e02ff8c6dff6d8e6df995cf2df752a01def13f23deea97d0ded08536ddcd7784dd4e61d9db9cc1d4db8dcdb0da4257a3d980a4dad8a058a1d886ad6cd863f1f0d85ec19bd833a1aad64c5e49d5785759d54d50f2d4950c5cd4289873d4029aa7d3261dd9d2ef6187d292fa8ed1bae1c4d0a04b2ccf7e006acf539ec1cf2bfc21cf1e1ca8ce092ae1cd75390ecd3d5fe9ccf7257bcb64243acb0bf4d2caff024acacc134fcaada87dca6f605dc9c2ec3ac7bf2e41c749d4ecc6ff1725c665ab70c4c3a943c439c78c
  | 8, 13 => 0xfe724f09fde618fefbb07c3ff76ac41ff4ea3e47f4d53b27f4a87c20f2721ab8efced22eef463ff4eef680fb
  | 9, 0 => 0xfbb07c3ff4ea3e47ddcd7784d54d50f2d292fa8ecd3d5fe9c439c78cc2f82f95b777c4cfac905a35ac004ad6a11191f49222e770904481bd85e9baae823aeeab7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c13d421e4431caa44b2eaf12402a92cbe4227957f719d9378515d5932113753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaa0a000000000aaaaa0a000000000ff00ff00ff00ff00ff00ff00ff00ff000f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffff0000000000000000f0f00000f0f00000f0f00000f0f00000cccccccc00000000cccccccc00000000aaaa000000000000aaaa000000000000ffaaff00ff00ff000000000000000000
  | 0, 1 => 0xff00ff00ff00ff000000000000000000f0f00000f0f00000f0f0000000000000aaaa0000aaaa0000aaaa0000aaaa0000ffffffff000000000000000000000000eeeecccc00000000eeeecccc0000000088880000888800008888000088880000ccccccccccccccccccccccccccccccccfffffffff0f000000000000000000000
  | 0, 2 => 0xfc00fc00f000f000fc00fc00f000f000c0c0c0c000000000c0c0c0c000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000000000000000000000000000ff00ff0000000000ff00ff0000000000f0f00000f0000000f0f00000f0000000aaaa0000aa000000aaaa0000aa000000
  | 0, 3 => 0xf0f0c0c0f0f00000f0f0c0c0f0f000000000000000000000ffffffffffffffffaaaa0000aaaa0000aaaa00000000000000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc000000000000cccc000000000000ffffccccffff00000000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 4 => 0xcc00cc00cc00cc00cc00cc00cc00cc00f0f0a0a0f0f00000f0f0a0a0f0f00000fafa0000f0f00000f0f00000f0f00000ffaaff00ff00ff00ffaaff00ff00ff00ff00cc00ff000000ff00cc00ff000000cccccccc00000000c0c0c0c000000000aaaaaaaa00000000a0a0a0a000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 5 => 0xffff0000ffff0000ffff0000000000005555ffffffffffff5555fffffffffffff0c0f0c0f000f000f0c0f0c0f000f000cc00cc0000000000cc00cc0000000000ffff0000ffff0000cccc000000000000cccccccc000000000000000000000000ffffffff00000000ffffffff00000000f0c00000f0c00000f0c00000f0c00000
  | 0, 6 => 0xf000f000f000f000f0f0f0f0f0f0f0f0cc00cc00cc00cc00ccccccccccccccccaaaaaaaa80808080aaaaaaaa80808080ffff000000000000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ff000000ffff0000ff0000003333333333333333333333333333333300000000ffffffffffffffffffffffff
  | 0, 7 => 0xff00ff00f000f000ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ff000000ff000000eeeeeeee00000000eeeeeeee0000000077777777777777777777777777777777ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 8 => 0xffff0000f0f00000ffff0000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33ffffffff00000000f0f0000000000000f0f00000f0f000000000000000000000aaaaaaaa000000000000000000000000aaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff
  | 0, 9 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc055555555555555555555555555555555ccccccccc0c0c0c0ccccccccc0c0c0c0cccccccccccccccccccccccc00000000ffffffffaaaa0000ffffffffaaaa0000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000000000000000
  | 0, 10 => 0x33333333cccccccc33333333ccccccccf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0f0000000f0000000f0000000f0000000ccc0cc00ccc0cc00ccc0cc00ccc0cc00f0f0f0f0f0f0f0f0f0f0f0f000000000ccc0ccc000000000ccc0ccc000000000aaaa000088880000aaaa000088880000f000f000f000f000f000f000f000f000
  | 0, 11 => 0xffffccccffffcccc00000000000000008888888888888888888888888888888855555555ffffffff55555555ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffff0000ffff00008888000088880000cccccccccccccccc0000000000000000
  | 0, 12 => 0xffffffffff000000fffffffffff0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff0000fffffffffffffffffffff0f0f0f00000000000000000ffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000cccccc0000000000cccccc0000000000cccc0000cccc0000cccc0000cccc0000
  | 0, 13 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffff00000000ffff000000000000cccccccc00000000cccc000000000000cccccccc88888888cccccccc88888888ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f00055555555777777775555555577777777ffff0000ffff0000c0c00000c0c00000
  | 0, 14 => 0xff00cc00ff00cc00ff00cc00ff00cc00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ccccccccccccccccc0c00000c0c00000f0f0f0f0f0f0f0f0c0c0c0c000000000ffffccccffff0000ffffccccffff0000aaaa0000ffff0000aaaa0000ffff0000ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 15 => 0xcccccccccccccccccccc0000cccc0000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffff00ffffff000000000000000000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a00ff00ff00ff00ff00ff00ff00ff00ff033333333ffffffff33333333ffffffffffffcccc00000000ffffcccc00000000
  | 1, 0 => 0xffffffffffffffffff00ff00ff00ff00ffff0000f0f00000ffff000000000000ffffff00ffff00000000000000000000ffaaffaaffaaffaa0000000000000000aaaaaaaa00000000aaaa000000000000ffaaff00ffaaff000000000000000000ff00ff0000ff00ffff00ff0000ff00ffffffcc0000000000ffffcc0000000000
  | 1, 1 => 0xffffffffaaaaaaaa0000000000000000ff00ff00ff00ff00aa00aa0000000000ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0ffff0000ffff0000aaaa000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a05555ffff5555ffff5555ffff5555ffffffffffffcccccccc0000000000000000
  | 1, 2 => 0xf080f080f080f080f080f080f080f080ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000cccccccccccc0000cccccccccccc0000
  | 1, 3 => 0xff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00cccccccccccccccc888888888888888800000000ffffffff0f0f0f0fffffffff55aa55aa55aa55aa55aa55aa55aa55aaffffffff00000000ff00ff0000000000eeeeeeee00000000cccccccc000000003333ffff3333ffff3333ffff3333ffff
  | 1, 4 => 0xaaaa8888aaaa8888aaaa8888aaaa88883333cccc3333cccc3333cccc3333ccccffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffcc00ffffcc000000000000000000cccccc00cccccc00cccccc00cccccc00ffffffff00000000aaaa000000000000
  | 1, 5 => 0xcccccccc88880000cccccccc88880000cccccccc00cc00cccccccccc00cc00ccffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa00000000000000000000ff00ff00ff00ff00cc00cc0000000000cccccccc00000000ccccccccccccccccaaaa0000aaaa00008888000088880000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 1, 6 => 0xff00ff00ff00fffffffffffffffffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaa0000aaaa0000aaaaaaaaaaaaaaaaf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0cc00cc00cc00cc000000000000000000eeaaeeaa00000000aaaaaaaa00000000cccccccc88888888cccccccc00000000aa55aa55aa55aa55aa55aa55aa55aa55
  | 1, 7 => 0xf0f0f000f0f0f000f0f0f000f0f0f000ff00ff00ff00ff00aa000000aa000000ffccffccffccffccffccffccffccffccffff0000ffff00000000ffff0000ffffaaaa0000aaaa0000a0a00000a0a00000fc00cc00fc00cc00fc00cc00fc00cc00c0c00000c0c00000c0c00000c0c00000f0f00000f0f00000c0c00000c0c00000
  | 1, 8 => 0xf0f00000f0f00000f0f00000f0f0000cccccccccc00cc00cccccccccc00cc00ff00ff00ff00ff00f0000000f0000000ffffffffccccccccffffffffccccccccaaaaa000aaaaa000aaaaa000aaaaa000fafa0000fafa0000fafa0000fafa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a033333333777777773333333377777777
  | 1, 9 => 0xffffff0000000000ffff000000000000eeeecccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffffcccccccc00000000ffaaff0000000000ffaaff0000000000a0a00000a0a00000a0a00000a0a00000ff00ff00ff00ff00fffffffffffffffffc00fc00fc00fc00cc00cc00cc00cc00
  | 1, 10 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0a000f0f0a000f0f0a000f0f0a0003333333333333333fffffffffffffffff0f0000000000000f0f0000000000000ffffffffff00ff000000000000000000aaaaffff0000ffffaaaaffff0000ffffffff0000cccc0000ffff0000cccc0000
  | 1, 11 => 0xaaaaaaaaaa00aa00aaaaaaaa00000000ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0a0a0a0a000000000ffffffffff00ff00ffffffffff00ff00ffaaff00ffaaff00ffaaff00ffaaff00aa000000aa000000aa000000aa000000ccccccccc0c00000ccccccccc0c00000cccccccc000000008888888800000000
  | 1, 12 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000000000ffffffffffffffff00000000eeeecccceeeecccceeeecccceeeecccccccccccccccc0000cccc0000cccc0000ffffffff00000000c0c0c0c000000000ff00cc00ff00cc000000000000000000cccccccccc00cc00cccccccc000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f
  | 1, 13 => 0xcc88cc8888888888cc88cc8888888888aaaaffff00000000aaaaffff00000000aaaaaaaaaaaaaaaa80808080808080800f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3faaaaaaaa55555555aaaaaaaa5555555511111111ffffffff11111111ffffffffff00ff00ff000000ff00ff0000000000ffaaffaa00000000ffaaffaa00000000
  | 1, 14 => 0x333300003333ffffffffffffffffaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a00000ffffffffffff0000ffffffffffffaaaaaaaa88880000aaaaaaaa88880000fafa0000f0f00000fafa0000f0f00000a0a0a0a000000000a0a0a0a000000000cccccc00cccccc00cccc0000cccc0000ffaa0000ffaa0000ffaa0000ffaa0000
  | 1, 15 => 0xccccccccffffffffccccccccffffffffcccccccc80808080cccccccc80808080fafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f000f000f0a0f0a0f000f000eeeeeeeeeeeeeeee00000000000000000000ffffffff00000000ffffffff00000fff0fff0fff0fff0fff0fff0fff0fffaaaaaa0000000000aaaaaa0000000000
  | 2, 0 => 0xfff0ff00fff0ff00fff0ff00fff0ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaa888800000000aaaa888800000000ff00ff00f0000000ff00ff00f000000000ff00ff00ff00ff0000000000000000ff00ff00ff000000000000000000000000ff00ffffffffff00ff00ffffffffff
  | 2, 1 => 0xfaaa0000faaa0000aaaa0000aaaa00003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fffffffff0f00000fffffffff0f00000aaaa8800aaaa8800aaaa8800aaaa8800ffff0000ffff0000f0f0000000000000
  | 2, 2 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0a00000f0a00000f0a00000f0a00000ccc0ccc0cc00cc00ccc0ccc0cc00cc005555aaaa5555aaaa5555aaaa5555aaaafaaa0000faaa0000faaa0000faaa0000ffffffffffffffffffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00000ffff0000ffffffffffffffffffff
  | 2, 3 => 0xff00ff00ff00ff0000ff00ff00ff00ffffff0000ff000000ffff000000000000ff00ff000000000000000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fff0fff000000000fff0fff000000000
  | 2, 4 => 0xfffffffffffffffff0f0f0f0f0f0f0f0cc88cc00cc88cc00cc88cc00cc88cc00ffaaffaa00000000aaaaaaaa00000000cccccccccccccccc88880000888800000f0f0f0f0f0f0f0f0f0f0f0fffffffff000000000000ffffffffffffffffffffffffffff00000000aaaaaaaa0000000055550000ffff000055550000ffff0000
  | 2, 5 => 0x5555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa000000ff00ff00ffffff00ff00ff00fffffff0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0fafa0000fafa0000aaaa0000aaaa000003ff03ff03ff03ff03ff03ff03ff03fffcfcccccfcfccccccccccccccccccccc00ffff0000ffff0000ffff0000ffff00
  | 2, 6 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000f0f0fffff0f0fffff0f0fffff0f0ffffffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffff5555ffff5555aaaaaaaaaaaa8888aaaaaaaaaaaa8888555555555555ffff555555555555fffffc00fc00fc00fc000000000000000000
  | 2, 7 => 0xffffcc00ffffcc00ffffcc00ffffcc00cccccccccccccccccccc0000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affaa0000ff000000ffaa0000ff000000ffffffffffffffff5555555555555555cccccccccccc8888cccccccccccc8888aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0cccccccccccccccccccccc00cccccc00
  | 2, 8 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0ff00cc00ff00cc00cc00cc00cc00cc00aaaaaa00aa00aa00aaaaaa00aa00aa00aaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5faaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffaaaaffffaaaaffffaaaaffff
  | 2, 9 => 0xffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd44444444444444444444444444444444fafafafafafafafafafafafafafafafaccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa00000000000000000f0f0f0f0f0fffff0f0f0f0f0f0fffff
  | 2, 10 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafafffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffff00ff00ff00ffffff00ff00ff0033333333000000003333333300000000fffffffff0f0f0f0fffffffff0f0f0f0ffaaffaaff00ff00ffaaffaaff00ff00
  | 2, 11 => 0xffffffffffff0000ffffffffffff0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000ffff0000a0a00000a0a00000f0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffff00000000
  | 2, 12 => 0xffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffccccaaaa888888888888aaaa888888888888aaaaaaaa22222222aaaaaaaa22222222ff00ff00ff000000ff000000ff000000fffffffff000f0000000000000000000ccccccccccccccccccccccccffffffffaaaaaaaaaaaaaaaa8888000088880000
  | 2, 13 => 0xcccccccceeeeeeeecccccccceeeeeeeeff00ff00aa00aa00ff00ff00aa00aa00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffffffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555550000555500005555000055550000ff00ff00ff00ff00ffccffccffccffccffffff00ffffff00ffffff00ffffff00
  | 2, 14 => 0xaaaaaaaaffffffffaaaaaaaaffffffffeeeeeeeecccccccceeeeeeeecccccccc88888888000000008888888800000000aaaaaaaaa0a00000aaaaaaaaa0a00000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0ff00cc00ff00cc00ff000000ff000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0af0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 15 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0aaaaaaaa88888888aaaaaaaa00000000333333333333333333333333ffffffffffff0000f0000000ffff0000f0000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff
  | 3, 0 => 0xffccffcc00000000ffccffcc00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f000f000f000f0f0f000f000f00000ff00ff00ff00ff00aa00aa00aa00aa00000000aaaaaaaa00000000aaaaaaaa
  | 3, 1 => 0xfafafafafafafafa0000000000000000fefefefe00000000fefefefe00000000cccccccccccccccccccc8888cccc8888ffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 3, 2 => 0xffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff000000ff0000000000000000000000ffffffff88888888ffffffff88888888cc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ffffffffffffffffcccccccccccccccc
  | 3, 3 => 0xffff0000ffff00ffffff0000ffff00ffffffccccffffccccffff0000ffff0000fffffffffffff0f00000000000000000ffff0505ffff0505ffff0505ffff050500ffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f
  | 3, 4 => 0xaaaaaaaaaaaaaaaaa0a00000a0a00000aaaaaaaaaaaaaaaa888888880000000055555555000000005555555500000000cccccccccccccccc8888888800000000aaaaaaaa000000008888888800000000ff00ff00ff00ff000000ff000000ff000000000000000000fffffffff0f0f0f033333333333333333333ffff3333ffff
  | 3, 5 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000ffffff0000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccc0c0c0c0ccccccccc0c0c0c0c0000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa0000ffffaaaa00000000ffffaaaa00000000
  | 3, 6 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0ffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f000000000ffff000000000000ffff0000aaaaaaaaaa88aa88aaaaaaaaaa88aa88fffff0f0fffff0f00000000000000000ff00ff00ff00ff00ff00cc00ff00cc00
  | 3, 7 => 0xccccccccc000c000ccccccccc000c00005050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c000ff00ff00ff00ff55ff55ff55ff55ff00000000ffffffff00000000ccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0fafafafa00000000fafafafa00000000ffaaffaaffaaffaaff00ff00ff00ff00
  | 3, 8 => 0xf0f05050f0f05050f0f05050f0f05050ffffccccffffccccffffccccffffccccffffccccffffcccccccccccccccccccc0000ffff0000ff000000ffff0000ff00fcfcfcfc00000000fcfcfcfc0000000055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 3, 9 => 0xffffffffffffffffcc00cc00cc00cc00aaaa2222aaaa2222aaaa2222aaaa2222f0f000f0f0f000f0f0f000f0f0f000f00000ffff0000ffff000000000000000055550000000000005555000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffccffccff00ff00ffccffccff00ff000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 3, 10 => 0xffff5555ffff5555ffff5555ffff555533ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa0000aaaa8888aaaa0000f0f00000f0f00000f0f0f0f0f0f0f0f0ffff0000ffff0000fff00000fff00000
  | 3, 11 => 0x33333333333333333030303030303030ccccccccffccffccccccccccffccffccaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaaccccccccccccccccccc0ccc0ccc0ccc0000000ff000000fffffffffffffffffffe00fe00fe00fe00fe00fe00fe00fe00f0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 3, 12 => 0xccccccccc0c0c0c0cccccccc00000000000000000000000000ff00ff00ff00ffffffffff00000000fffffffffffffffffffffffffafafafa0000000000000000aa00aa0000000000aa00aa0000000000ccccccc0ccccccc0ccccccc0ccccccc0ffffffffffffffffaaaaaaaa00000000aaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 3, 13 => 0xff00ff00ff00ff00880088008800880000005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a000550055ffffffff00550055ffffffff00000000ffffffff0000000000000000ffffaaaaffff0000ffffaaaaffff0000ccccccccccccccccccccccccc0c0c0c0ffffffffffffffffaa00aa00aa00aa00
  | 3, 14 => 0xccccccccccccccccccccffffccccffffffffffff55555555ffffffff555555550000ffaa0000ffaa0000ffaa0000ffaafffff0f0fffff0f0ffff0000ffff00005555555555ff55ff5555555555ff55ffffffffff33333333ffffffff3333333355555555550055005555555555005500aaaaffffffffffffaaaaffffffffffff
  | 3, 15 => 0xff00ff00ff00ffffff00ff00ff00ffffccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c8fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0303030303030303030303030303030300000000ffffffff55555555ffffffff
  | 4, 0 => 0xffffffff00000000fffff0f000000000fffff0f000000000f0f0f0f0f0000000f0f0f0f0f0000000fefefefefefefefe000000000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ff
  | 4, 1 => 0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfccccccccc88008800cccccccc88008800aaaaaa88aaaaaa88aaaaaa88aaaaaa8800ff00ff00ff00ff0fff0fff0fff0ffff0f00000f0f00000a0a00000a0a00000ffff0000ffff0f0fffff0000ffff0f0f55555555555555550000000000000000ffaaffaaff00ff000000000000000000
  | 4, 2 => 0xffff0000ffff0000ffff0000aaaa0000ffffffffffffffffcccc0000cccc0000fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f08080f0f08080f0f08080f0f08080eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0afffffffff000f000fffffffff000f000f0f0f0f0f000f000f0f0f0f000000000
  | 4, 3 => 0xffffffffffffffff0000ffff0000fffffffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc0000ffffcccc00000000ffff000000000000eeaaeeaa00000000eeaaeeaa00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff00000000000000005555555555555555
  | 4, 4 => 0xffccffccffccffccccccccccccccccccff00ff00ff00ff00f000f00000000000cccccccccccccccccc88cc88cc88cc88ff00ff00ff00ff00ff55ff55ff55ff550000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333
  | 4, 5 => 0xfc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaa0000aaaaaaaa00000000ff00ff00fc00fc00ff00ff00fc00fc00fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000aaaa00aaaaaa00aaaaaa00aaaaaa00aaffff8888ffff8888ffff8888ffff8888
  | 4, 6 => 0xffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc5555777755557777555577775555777733333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff0000000000ffffcccc00000000ffffcccc
  | 4, 7 => 0xfff0fff0ff00ff00fff0fff0ff00ff00cccccccc888888888888888888888888ffeeffee00000000ffeeffee00000000ff33ff33ff33ff33ff33ff33ff33ff33330033003300330033003300330033000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff0f0a0a0f0f0a0a0f0f00000f0f000000000ffff0000ffff0000aaaa0000aaaa
  | 4, 8 => 0xcc88cc88cc00cc00cc88cc88cc00cc00ffffffff0000ffffffffffff0000ffffffccccccffccccccffccccccffccccccaaaaaaaaaaaaaaaaaaaaaaaa88888888f0f0f0f0f0f00000f0f00000f0f00000ff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff005500000000000000003333333333333333
  | 4, 9 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ff00ff00ff00ff00ffaaffaaffaaffaaf0f0f000f0f00000f0f0f000f0f0000055555555555555555f5f5f5f5f5f5f5f0000ff000000ff000000ff000000ff00aaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 4, 10 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff0000ffff0000ffffffffffffffffccccccccc0c0c0c0c0c0c0c0c0c0c0c0ffffff00ffffff00ffff0000ffff000055555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500
  | 4, 11 => 0xffffffffff00ff00ff00ff000f000f000f000f00f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ccccccccccccccccc0c0c0c000000000ff00ffffff00ffffff00ffffff00ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaaaaaaaaaaaaaa000000000000
  | 4, 12 => 0xff00ff00ff00ff0033003300330033005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffeeeeeeeeeeeeeeeecccccccccccccccceeeecccceeeeccccccccccccccccccccaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00
  | 4, 13 => 0x5555555555550000555555555555000000000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaaf0f0f000f0f0f000f0f00000f0f00000fffffffffffffffff0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00fffffffff0f0f0f0ffffffff00000000
  | 4, 14 => 0xff00ff00ff00ff00ffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaa00aaaaaa00aaaa0000aaaa0000f0a0f000f0a0f000f0a0f000f0a0f000ff00ff00ff00ff00fc00fc00fc00fc00aaaa0000ffffffffaaaa0000ffffffffffffffffffffffff0000000000ff00ffffffffffff000000ffffffffff000000
  | 4, 15 => 0xffff0000ffff0000ccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33fffafffafffafffa0000000000000000fafafafafafafafaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccffff0000f0f00000f0f00000f0f00000ff00ee00ff00ee00ff00ee00ff00ee00
  | 5, 0 => 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000cc80cc80cc80cc80cc80cc80cc80cc80ffffff00ff00ff000000000000000000ffffffffffff0000ffff0000ffff0000ffffffffffffffff00000000ffffffffffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ffffffccffffffcc0000000000000000
  | 5, 1 => 0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffff0000ffff0000ffaa0000ffaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f08080808080808080f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 5, 2 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff3333ffff3333ffffffffcccc0000ffffffffcccc000055555555555555555555ffff5555ffffffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 5, 3 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0055005500550055ffffffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaa000000aaaaaaaaaa000000ff00ff00ff00ff005500550055005500aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fafaaaaafafaaaaafafaaaaafafaaaaa00003333ffffffff00003333ffffffff
  | 5, 4 => 0xff00ff00f000f000000000000000000000ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffffffff00ff00ffffffff00000000
  | 5, 5 => 0xaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ff55ff55ff55ff55ff55ff55ff55ff55ffaa00aa00aa00aa000000000000000000cccccccccfcfcfcfcccccccccfcfcfcfffffaa00ffffaa00ffffaa00ffffaa00aaaa0000a0a00000aaaa0000a0a00000ffffffffc0c0c0c0ffffffffc0c0c0c0
  | 5, 6 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00fffffffffff0fffffff00000000000000000ffffffffffffffff00ff00ff00ff00fffcfcfcfcfcfcfcfc0000000000000000ffffffff00000000eeeeeeee00000000
  | 5, 7 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffccccccccccccccccccccc0c0ccccc0c0f0c0f000f0c0f000f0c0f000f0c0f000ffffffffffffffff0055005500550055
  | 5, 8 => 0x5555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000fffffffffcfcfcfc0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00333333333f3f3f3f333333333f3f3f3f555555555555555555555555000000000505ffff0505ffff0505ffff0505fffff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
  | 5, 9 => 0xff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c00000ff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffffffffffffffffff00ff0000000000ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000
  | 5, 10 => 0x33333333333333330000000000000000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000005500550055005500550055005500550f0f0f0f0fff0fff0f0f0f0f0fff0fff0000000000000000ffffff00ffffff00
  | 5, 11 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8000000000000ffff000000000000ffffffffffffffffffff3333333333333333
  | 5, 12 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000ff00ff0000000000ff00ff0000000000000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f000f000f000f000eecceecceecceecceecceecceecceecc
  | 5, 13 => 0xffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaa88888888888888880000000000000000
  | 5, 14 => 0xffffffff0f0f0f0fffffffff0f0f0f0f000f000f000f000f000f000f000f000ffaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0fff0fff0fff0fff0fff0fff0fff0f000000005555555500000000555555555f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffccffccffccffcc0000000000000000
  | 5, 15 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000
  | 6, 0 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 6, 1 => 0xf000f000f000f0000000000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeecc000000cc000000cc000000cc00000000000000000000000f0f0f0f0f0f0f0f
  | 6, 2 => 0xff00f000ff00f000ff00f000ff00f000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 6, 3 => 0xf0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 6, 4 => 0x50505050505050505050505050505050ffffffffffffff00ffffffffffffff0080808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaafffffcfcfffffcfcfffffcfcfffffcfc
  | 6, 5 => 0xffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000c000c000c000c000c000c000c000c000fffffffffffffffffffff0f0fffff0f0ffffffffffffffff8888888888888888ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffcc
  | 6, 6 => 0xc0c0c0c0c0c0c0c0000000000000000000000000f0f0f0f000000000f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0x181f0080101141e018030080150180e0241d031403008010700450601b0081500140606c1a0541950601705815011403008010100f500c020501303d4120440904004500c020340c03d406038090340c50180302c0a01140600c09004085018030080701140600801014045
  | 5, 0, 1 => 0x18030082e01140600c020040450602d0b015011403024010300f50181b0ac150a94290a0270340450182600801011406094020540450601b0080100142400c0200404508c1b0080101141801822084205
  | 6, 0, 0 => 0xbc1b024140300f606c02050400300f60603f0f8090540460a43d00c090500f60600606c3c0ec0460bc3a06c090500c60d03906c090503860a4180dc360500460600606c020d40460181b0082b0500c6018030240200404607818018030081560d0060cc020500460c81206c140c40460c02f0181b0241460601b00801070046
  | 6, 0, 1 => 0xa418154540500460600614c091380c60a418140520500460d003008140700460a40600c09144046018030f0090340460a4181404f13804611c060f84d0500460bc0606c4c0500c612c0600c090040460a44a1240905048611c0606c020540460a41806c4605004606006114090504460601b0081503c4360180302442104046
  | 6, 0, 2 => 0x1881b0241419c0460600607c0205404606006198090500c60181b02414194486060060f80903464618c6206c610500460bc0606c140c40c60a41b1801417c0f60d00606c090503860601b0f05e0100f6060060085d1700460a41b0240d1200f60605b168141040460a40606c141645860600606c1415c0460a4060240d158046
  | 6, 0, 3 => 0xa40606c711c05860c018018530241460602306c02054046018030246f1040461b80606c140c44861b80606c6d050486060061b0151700460181b0085d1000460606b1a8090502060bc1b024140700c60601706c020540460600606c021a40460181200c09004046018090340510404611c060f8090506460a40606c68050586
  | 6, 0, 4 => 0xd00600c020540460a46206c091f47c60a40600c091ec0460a418024141e80460600600c151e40461e07706c600500460600606c02054196060061d8160540460a40600c7503404606053024140300f60603a14c090500c606006024740500c60c81206c090540461cc0606c020040460d03906c090500460a40600c091c8046
  | 6, 0, 5 => 0xa40600c090348260608106c090500460a40600c09034386060060b4020540460a46200c090507c60486206c090040462000600c090500460a40600c7f0504860a40607c02034046078180181b0080160a41b180140705f6060061f8020540460a41b024011200f60600614c4c0500c60181b1b0151000460601b0f05e070046
  | 6, 0, 6 => 0x601b008142200f60a48700c090340f606053024140700c60783401803008146060060f84d0506462180606c090500c60a42306c020340460600606c020546460a403008141200f60a406038090740460d00606c090508560a40600c090348460600606c0220c0460bc0606c090540c6078320481b0241460600614c140c40c6
  | 6, 0, 7 => 0xd00606c90050386060060081517004601803024010100c60601b0241523c0f61e00600c600500460a45b00c090340460a44a00c090504860601b024152380c60a4062348c0502061b80606c090544860181b0081522c0460a406228092240460601b0245d0300f60a43900c090340460a40600c0d1e40460a40606c02034196
  | 6, 0, 8 => 0x18030080d0040460600606c991780460a40606c710505860d00607c020500460a40606c142605f60a41806c090500060a41825c270500460a418140960500460bc0606c092540c60a46206c090348260600606c022500460a40606c7f24c4860a403024890100f60601b130140300f60a4180249203c9162006206c09050046
  | 6, 0, 9 => 0x78180181b0f05e60181b0240d2804860a4180249f248916060121f8092780460d03906c900500460a4181404f0540460a418018922749160602406c0200404606006024142702060d00600c090503860600606c011e40460181b008151000460a41806c0926c0460609a06c090540f60a4030240d1200f60a40600c09034046
  | 6, 0, 10 => 0xa4182a0270540460d00606c020501960a47706c6029c0460a40606c142980460a40302489070046060061ac220502060c81206c020500460601b294a40505860a44a06c0924c4860a4180180928c0460181b0080d0304860d02306c020500460a40600c09050a260a46206ca10340460781806c020540f60600614c090540c6
  | 6, 0, 11 => 0xa4182d014010b36078290605013c1460601b024b20100f60600606cb105404606006098020540460a41806c092c00460600606caf0540460183e024141006460600606cae05404601803008150104860a40600c092b4ac60601b008ab0500c60d03900c09050046078180181b2a81560a40606c712a45860d00600c141e4046
  | 6, 0, 12 => 0xa4bd00c270340460a40606c09050bc60a47700c090340460a40600c092ec0460bc0606c020500c60781806c020541c60181b0241422c0c60a4182e8b90500460a406024b80340460a40600c091080462dc2906c09034486060062d8020540460782901803024b560a4180b4270500460a40600c090040460a40606c6029c5f6
  | 6, 0, 13 => 0x3100600c020340460181b008710540460601b054790100f60a40600c0930c046018c2024c110404600c09034410100f60a41816c5a0500461b80606c020504860600606c153000460a4622fc090507c60a40606c60050a260600606c0b1780460c81206c090340460a4030240d2f80460186b234090502060603a06c090540c6
  | 6, 0, 14 => 0x78290180302489632c0600c090340460604a06c020540460a40600c750504860a406308093280460a406044090340463241e0601b0081560a4183205a0500460600600c022500460601b024950300f6060060081531c0460a4060240d0140460a40600c900340460c81206cc605004618c6206ca10500460a40331409034046
  | 6, 0, 15 => 0x3400600c020500460a40606c600501960d00600c020040460d00606c0913838618c6206c0905004633c0606c090504860a40600c8c03404601803008151000460600606c020840460600606cce0340460a40600c710505860600606c023340460603f0f8090506460600606ccc0542a601803034311040460a40600c090b8046
  | 6, 1, 0 => 0x32c6206c090340460600606cd90540460600606c6d0540460600606c153600460a41835c1b0241460601b1a80205404606006358090500460a406354090340460a40606c600345f60a48d0241403c206350290181b1c41460600634c090500860601206c09054d260601b054790700460181b008d110004600c090341c104046
  | 6, 1, 1 => 0xa40606ce40504860601b008140300f60601b024e30500f60600614c090340c60a41b1801417ce260a4060a0090340460d01b024140e00f60601b384140300f60a41816c143800460601b024df0300f60a41b024de03c91606006024153740c60a40600c0901c0463701200c090340460a4db00c093680460d03906c09138046
  | 6, 1, 2 => 0x60061ac8c0502060d0e906c090500460181b00801100046060e82d80939c0460d00606c140c4386398180181b0241460c812024141700460a40600ce50280460a41b034311200f60a40606c2b0505860a41b024de27c9160a40600c09034d2606003024150300f60a40606cde2749160a40600c022240460600600801170046
  | 6, 1, 3 => 0x181b008ee1000460a4030240d0300f60a406094090500460d03906c140c40460a41806c093b40f60600606c021740460a4182e85a05004618c6206c091f40460a41809c143b00460600606c093ac046078180181b0547960780600c090344160d01b024140703860600606c5e3a80460a4030240d03c9160a4060246f014046
  | 6, 1, 4 => 0x601b008940100f606006038090500c60a406180141705f60d00606c09054386060020545c0100f6060060f05e1700460a40600c093d804601803008143d40460600606c023d00460600606c6c0540460a4063cc093c80460a40606cf10504863c00606c020540460600606cef0540460600606caf0040460a40606c71138586
  | 6, 1, 5 => 0xd003024140300f6060123f0090540460c80606c020540460a40600c4c0340460d03906c090540460a41806c5e03cfb60181b024143e80460a406308093040460a4030240d0100f60a41813c143e40460181b0082b0540460600606c023e00460a41b1c41403c5860a4030241404c0f63dc290181b18014607829060370d8146
  | 6, 1, 6 => 0x78340e41b0241460c81b024144000460a41b1c4140705860bc0606c090740c60a41816c5a138046018033fc0d10404601853024141000c60a4030240d27c0460600606cfe0540460a40600c090347c60a45013c141000460601b008940700460a40600c0d274046060063f402054046060020545c0700460181b23402054046
  | 6, 1, 7 => 0x60121f809050d2618c6206c091380460a418019061c05860a4181a8094142060600606c02410046060060f8090506462dc1806c020500c61b80606c7f0504860610306c090540460c01806c090540f60180302c090340460a4a809c141000460a4030240d0110260a403024010100f60a4030240d0700460d01b024140e1016
  | 6, 1, 8 => 0x7818018020545c64280634c090340463a0f006c0939c0460d01b024140110160a40600c094240460607706c020540460601b054310300f60a4182d80939c8460a40606c710545860181b420090500c60a41806c090540063242900c090340460181b0242b0500c60600600c6c0540460a507154090340460601b2b815070046
  | 6, 1, 9 => 0x4402900c090500f6060e806c0939c8460a40600c6f0c40460a40606c0943c0460601b0084e0300f607829018030240d60a418018144380460a40600c6c0340460a4060343101404633c1b024141200f60600606c020545f60a406434090500464300606c09050046060061ac140c4206078180181b0089460a4180181b0250b6
  | 6, 1, 10 => 0xd0060cc900500460a41816c5a05404618c6206c093e00462dc2900c0903404601803008140101360a40606c094500460d10306c090500460a4030241403cac60a40644c093040460600606c023440464480600c090340c606006444020540460600600c020540460600606c0905408618c6206c090507c60a41806c7003c586
  | 6, 1, 11 => 0x601b1b0150100f60a4180191905004606118140090540460a41b3c4141200f60a40600cff0340460a40600c0945c0460a41809cb40500460a40645809034046078290605b1681460d03906c090040460bc0606c020540460a42400c090340460a418141150500460180300814004046060061ac090542060d00606c09004386
  | 6, 1, 12 => 0xa41806c090511f60a41806c090040060a409050051200f64781b024140111d633c6206c090500460a406024b82a40460600606c613e00460a40600cc60340460600614c020540460d00600c020500460a4180191c0241460a4180180946c046060062a0020540460d00606c090501960a4180181b0511a60a40600c02004046
  | 6, 1, 13 => 0x600606caa05404632c6206c090500460601b0252503c9160a40600c0d49004618c6206c0205004601803008140304860603a06c02054046060060f8091386460181b024143d4386060060241448c0c6488340181b0241460181b024010304860181b025213789160bc0606c090500c60600606c024800460601b1b015070046
  | 6, 1, 14 => 0x600600c3c1780460a4060252b3040460601b0080d0300f60600606c5d1e4046018030252103404606c09034411200f60a40606c14490486078180181b1b01560a418168144a80460a40600d290340460600614c090500c60a41b024144a00460a4181404f0500460600649c020542060e41b024143d40460a40600d26034046
  | 6, 1, 15 => 0xbc0606c091380c60a418168140113060601b008a405404601803008150340460d00600c021380460a403050311200f606003008150700460186b024141002060d03906c094b80460000600c020040450a4180181b0252f60d00606c094b83860d01b024144b40460a40600c600505f606003008150100f60a4180252c03c916
  | 6, 2, 0 => 0xd003008140100f6
  | 7, 0, 0 => 0xa4064d40903440011c780601b024140100f70600606ca505031011d340a40600c090340470a5330181b02414011c290600606c0930c0470a4180192705031081c290600606c094c80474482f0181b02414031c1806c09034410100f70a40600c090341c011c1806c020501c1040470a4180181b02531011c630600606c090500470a4180181b024ee011c290181b0080d010487
  | 7, 0, 1 => 0xa4180181b49814011c290181b024141003870600606c150c404031c290601b025390700470a4090505c1000403dc290600606d380500470a40600c0903404161cc40600606c020340470a4180182d02414011c290601b0509f27404707829018c206c09051c291881b024270340470601b1a80905041011c290601b130140700470a4180191602414011c294dc1b024144d8047
  | 7, 0, 2 => 0xa4180181b02541011c29060064d409500047078180181b1ac09051c2906006050791700470a53f1881b02414011c290600606d3e0500470a41806c022ac14011c1e0a418018094181470a418018090513d011c294f00606c09054047078290181b0240d101c290601b0509f0c40470a41806c094ec4e03dc290600606c140c47c70a4180181b4e814011c2906087024141700f7
  | 7, 0, 3 => 0xa41806c0951414011c1806c09294140700470a4180180905492011c290600606c095100470a4180188a0244e011c290600606c094800470a432018090505c011c290600606c271c00470a41849c090501c081c290600606c0950c047078290600602414015c2906039024141700470a4180180905142011c290600606c900340470a4180186b02414081c290610300c09050047
  | 7, 0, 4 => 0x7829060062a009051c290614e140140c40470a41816c090505c011c290600606c090506470a41806c142741c011c290600606d4d5300470a4180194b024ca011c1e0a4180181b0254070a40606c0905040211c290600606d4a0500470a418018a10505c011c290600606c090514970a418018bf02415011c290600602414520047061470181b02415011c295180600c02050047
  | 7, 0, 5 => 0xa4180181b05152011c290600614c09254047370180481b00814011c290600606c091bc0470a4061881b03431011c290601b05031070047544180181b00815011c185401206c090500470a418018033fc14011d4f0600606c090500470a41806c090501c1f1c29018030241431c047488290600606c09051c1806c090541c0100c70600606c0927841011c292f40600c09034047
  | 7, 0, 6 => 0xa48706c090504003dc290601b050310110270a40600c090340a011c290181b024144ac0470a4180181b02555245c180181b034311040470a4180181b0242e011c290601b0241417ce27544180183e13414011c1e0a4180181b024897078180181206c09055c290600606c09550917078290600614c09051d530601206c090500470a53f0181b18014011c29060030244e0100f7
  | 7, 0, 7 => 0xa4180181b0515d011c290600606d5c1780470a40606c090515b011c2906006568090500470a40606c141e440011c180181b5645e104047061180181b02415011d580600606c090540470601b3fc1407041011c2955c0606c0924c4871e0180181b05031011c000a41b0240d1200f60a4180181b4a414011c181b80600c090500470a4180181b02556011c29060064d409138047
  | 7, 0, 8 => 0x57c340181b0252e011c294dc0606c09034047078290600606c09139c180181b0252e1040470600606c0205440011c2906006444090340470a40606c8d02505011c290181b0241422c0470a4060503117040011c290600600c090340470a43906c0905040011c293c0062d8090500470600606c0957841011c290181b02414164047000340181b024140e18290600606c0224c047
  | 7, 0, 9 => 0x600606c0213804031c2916c1b024141000470a4180e81b02415011c183400606c020500470600606d6605041011c290600606c095940470a4180181b02564011c180d00606c020040470a41858c1b02414011c290600606c090516270a40606ca105040011c290600606d610500470a4180181b02560011c291881b0240d0700470a4060f8030240d011c290600606c8c034047
  | 7, 0, 10 => 0xa40600c090500c121c29060065ac090500470a40606c092256a011c290181b22809034047078290616906c09051c2911c0600c090500470a40606c091a014011d6818c6206c090500470a418018330244e011c780601b024140700470a4180181b33014161c290601b024150100f70a418024141704803dc290616706c090500f70a418018090505c011c1806c090341c104047
  | 7, 0, 11 => 0x600606c0948404245c290600600c4e0c40470a418018095c45c011c290600606c4c0540470a4065c00905040011c1e0a418018bf024147440290180302414011c180181b5bc14104047060065b81b02415011c1e0a418018090509270a4090505c07040011c180181b024151e40470a56d018090345c011d6c0a418019270241470600606c0205441011c2918c6206c09050047
  | 7, 0, 12 => 0xa418018095dc5c011c29060060080d170047544180183e02414191c340181b008140104870a4180181b5d975011c290600606c02050d270a418228090500403dc290600606c095d00470a4180197302414011c290600606c700105870a4063081b024c1011c290617206c090500470a40606c093784e011c2906c030240d0100f70a41806c093040f245c290600606c09414047
  | 7, 0, 13 => 0xa41b024141004803dc290181b024141000470a4180181b0517b011c180181b024a50540470a40606c091c470011c180181b008140302070a4063cc1b02415011c290600649c090542070a57a0181b02414011c29060065e4090500470a4180181b024145e1c180181b0085a054047000340e41b024140118290600600cc60500470a546018030240d011d120600614c090500c7
  | 7, 0, 14 => 0xa41806c0905181011c2906135024140100f7448180181b0244e031c2901809050de248047370180481b0240d011c29060030244e0700470a4180181b0549d011c29060db06c093680470600606c0205180011c29060062d8090508470a40606c091fc14121cc90a41806c140c40470a4065fc5a05040011c290600606c095f80470a4180197d02414011c290600606c095f0047
  | 7, 0, 15 => 0xa4063081b00814011c1e0a4180e81b0241470a41806c020500f245c2906118140090500470a4180e81b02495011c290618602414614047060340181b24014011c290600606c150c4047060060481b0249e011c290601b0241527c0470606e0181b02493011c2901849024141000470a4180181b02407011c290600606d8460c0470a4180181b024151f1c290600660809050047
  | 7, 1, 0 => 0xa4180180241814011c1e0600606c020504170a40606c095dc40011c290bc0606c090340470a40606c0203440011c2906009291060500470a418018092505c011c290601b024146240470a4180180905188011c290600600c090040472dc290601b0244e011c1e0a41806c090500f73a0f00181b02414011c290180302414010ac7061870181b02415011c290601b024950100f7
  | 7, 1, 1 => 0xa4340180905005011c2906006008140140470181b0254010041011c290600606c4c2540470a41806c090500f63dc290181b00c0d0c4047060066381b02414011c290614e140090540470601b008140100c03dc180181b02414484047428180183e02414011c290600606d8d0500470600606c6b00814011c290600606c09630917060060244e17041011c290181b62c14628047
  | 7, 1, 2 => 0xa568188090505c011c2906c090340403d9570a4180181b00940011c290601b02414011307078290600606c094e5d940600606c090540470a4f00181b64c14011c296480606c09050487644180181b02414011c290601b024150700470600606c020505d011c2906033024140100f70a4180181b64070161c1e0a4180181b1301470600606c0206815011c2906006228140c4047
  | 7, 1, 3 => 0xa4180185300814011c290600606c090519d718c180181b0247d011c296700606c090500470a40600c0905004121c2906003050310100f70a56806c090519b011cdc0601206cc60500470a4180199a05199011c780600606c090540470a4180180905198011c29060062a0020500470a40600c0903489011c2965c060240d1700470a4180199602414011c290601b02415011027
  | 7, 1, 4 => 0xa4181dc090505c011c29018030240d1380470a40606c0925040011c2906006098090500470a59e0181b02414121c290608a024140700470a41806c020500c03dc29060064d4140c40470a41b00c090341c011c180181b5643c178047078180181b024a5051c290600606c022240470a4180487e02414011c180181b02470104047060060481b00815011c2906c09050de0100f7
  | 7, 1, 5 => 0x684290600606c09051c290601b024a70100f70a41806c092904e011c1e0a4180181b050317078290601b0241427dc290600606c950c40470a4180181b051a0011c2967c0606c090500470a4180180313414011c30448180181b024147078180181b02415031c290600600c095a80470181b0244e10041011d510183e024141000470a4180180302414021cf00181b02414104047
  | 7, 1, 6 => 0xa5a90181b02414011c630600600c090500474481806c090500c03dda80600606c020500470a41801803025a7011d120603a06c090500c70a4180181b025a6011c183a00606c090508470a41801803025a5011c290600606ce50280470600606c6c05015011c290600606c156900470a418018fc02415011c290600606c0968c0470a41b02414101a2011c290600606c02138047
  | 7, 1, 7 => 0x6b4180181b02414011d570600606c020540470a40602414014c7011c290194b00c090340470600606dac00815011c290181b154090340473241e0a41806c36051c29060060cc140c40470a418019ab0505c011c290600606caf0340474d01806c090540403dc180181b0f0020540470a4184d4090501c011c1e0600606cff0504170a40606c09051aa011c29060062d809050047
  | 7, 1, 8 => 0xa40606c143789d011cf70a4180181b0241470a4180180205092011c290600606c096c8047078290601b02414071c290180302414011b17448180181b13014031c29018c206c090340470a41806c092541c011c29061b006c0905004706034018020505c011c290601b0240d03c9170a418018090505c17dc29061af14009050047078290614e14009051c29060066b8b9050047
  | 7, 1, 9 => 0x601b0081407004031c292f41b09c141000470a4180181b31814349c180181b1ac090340470a5b50180302414011c290181b050de0c4047078290601b02414409c2906c09050de27c0470a418018094180d011c1e0600606c0903441700018018020545c01195f0d00606c090503870a47706c0905040011c296d00600c090500470600606c02051b3011c1802414170410100f7
  | 7, 1, 10 => 0xa41801809054dd011c2965c0606c092240470a4180181b13c14011c290600606c090740470a4186e01b0241403dc2906033024140700470a4066dc0302414011c29060060240d0140470600606ccc00815011c2901935024146d80471e0180181b02504011cc40600600814170047324290601b02415011c000600606c02250046078780600606c09051c180181b0f809050647
  | 7, 1, 11 => 0xa41801809305be011c2901803024141200f70a418018a80240d011c290600606dbd050587060e80181b024e7011c290600606ca70c40470a4180180302414191c290601b024146f00470a41806ce10500403dc290601b024df0100f70600649c1b00815011c180181b024146ec0470a418019ba02414011c18019b906c0205004707829018090505c101c290600606c7f050047
  | 7, 1, 12 => 0x370180487e02414011c000a40606c71050586704290600670009051c290600614c090340470d00606c0205040011c290600600c095509170a4180181b6fc14011c2906c09050de070047448180181b05031031c290181b024141005f70a4180180305152011c290603f06c090500470a418018030246f011c29060061247f0500470a41800c140c41c011c290181b02493010487
  | 7, 1, 13 => 0xa4180181b0085d011c290600606dc50505870606e0181b0244e011c000181b008151000460a40606c09051c4011c290615006c0939c04700029018030240d0118290600600d2905004706c09050401040403dc290601b0240d0300f70a40630809050c1011c2900c090500d0100f70600670c1b02415011c180181b0082c0540470a418018091f45c011c290600606c09708047
  | 7, 1, 14 => 0x600606c0205404245c29061c906c2c050047078290600600c09139c2906006024147200473100606c0205040011c290600671c090500470a40600c09034ca011c290601b008140100f70600606c141e441011c290600622809054047060061881b00815011cb70a41806c140c40470a4180e81b00814011c290600606c610500470a5c60181b18014011c290181b02471050047
  | 7, 1, 15 => 0xa41800c090540403dc290601b025cf0500f70a4180181b025ce011d340601b024150700470a418734090501c011c290181b240141000471e0180181b024a7011c183a00606c090500470600606ca105041011d120601b024140700c70a40600c0905004731c290600606c0972c0470c80606c0905041011c630606206c0905004757c340e41b02414011c18019ca06c02054047
  | 7, 2, 0 => 0xa4187641b02414011c29061d8024140700473241e0a41806c09051c2911c0606c091380470181b2340905041011c29060064d4090540470a5d70181b0256a011c29060bd06c147580470a41801809051d5011dd40a4180181b025d370a4180181b00939011c290600606c027480470600606c02054e7011c2906006230141700470a418019d102414011c297400606c09050047
  | 7, 2, 1 => 0xa4187600905004409c1e0a4180181b0241570a4180180302505011c1806c09294a40500470a4181281b02414011c180181b008143d40470a4180181b1b015011c290600649c020502070a4180181b76c14011c290600606d761780470a418018bf0240d011c29018030240d0102070a41806c090512d011c18024141701c104047768290600606c09051c295180600c091bc047
  | 7, 2, 2 => 0xa4181284902414011c180181b008150100c70a5570181b05031121c29061dc06ce70c40470a4180187e02414349c0606c140c4401040470a4180181b025dd011c29018030500d0c40470a4180181b0252e0e1c2906006024143b00470a4180181b23105011c297700600c090340470600606ca500814011c290600606d900505870a4180181b024f6011c290600606c092b4917
  | 7, 2, 3 => 0xa4180181b02414791c180181b0081578c0470a40606c091c4a9011c187240606c020540470a4180181b78814011c290600606c097844370a4180181b3184e011c29019ae00c090340470a41806c020509f011c290600606c097800470a41806c090501303dc290600606c1477c047544180fc3e02414011c290601b290140c40470a4180181b77814011c290600606c020507c7
  | 7, 2, 4 => 0xa4180181b7a414011c290601b024147a00f70a403024140341c011c180181b025e10540c70a4470183e02414011c1e0a4180188a0241470a4180181b79c14011d5f0d00606c090500470a40606c8c05040011c1e0a40606c030240d70a41806c09051e603dc1806c09050411200f70600606c0205015011c2901911024141000477941e0600606c09055c290180302414100047
  | 7, 2, 5 => 0x7829060030241403dc290601b0081407004737018048090505c011c290603a06c090340470a418019ed02414011c2901809050050104870600606c09051ec011c290600652c093040470a4185385000814011c000a40600c090040460a40606c09054de011c180181b02415011eb706c090501c10041011c297a80606c09034047060061240905041011c181b81b024140100f7
  | 7, 2, 6 => 0xa4180181b1300d011c290600600c540500470a4180181b025f0011c290601b024147bc0470a4180e41b0252e011c1801803024144840470600606c0905065011c290601b1a8090500470a41806c0205004409c180181b025771040470600606c0203441011c1e0a418019350241470a40606c09035ee011d940600606c02050047428180181b02415011c290186206c02034047
  | 7, 2, 7 => 0xa41806c4e0c40403dcb70a41806c09054047078180181b00814031c180181b00c020540470a5f40180302414011c290600606c097cc0470603406c090500c03dc290bc06024141700477c8180181b02415011c29018020505c100047448180181b02415031c290181b024890104870c8060481b02414011c1e0a4180181b0249570a4180181b025f1011c290600302415070047
  | 7, 2, 8 => 0x78290600600c140c5c180181b024147e00470a4180181b0240d1f1c290600606df70500470a41806cc60500403dc180181b024941040477d8180181b00814011c181b80606c6d0500470a4180181b0249e011c18018090545c1040470600606c0933014031c180181b024a50340473701206c0905040011c290181b024147d40470a418019270240d081c1e0a41801833024147
  | 7, 2, 9 => 0xa4180181b0252e011c630600606c091380470600606cff03441011dfb0600606c020500470a41801809051fa011c290600606c095780470a4180187e0244e011c2906006168147e40470600606c0900894011c000a41816c5a050046078290181b02414379c290d00600c091380470a418018030084e011c290181b024931000470a4180181b03431011c290600606c4d138047
  | 7, 2, 10 => 0xa4187fc1b02414011c0606c090544010404757c29018030240d011c1e0a41800c090501c70a40600c090540d011cc90a41806c020500470a4180181b59814011c2906006038090500470a418538500240d011c290600606dfe0500470a4470181b05031011c297a80606c090040470a4180181b7f414011c181b81b024140700477f0180181b02414011d970181b0240d104047
  | 7, 2, 11 => 0x181b0240205440011c290601b0241480c0470a6020181b02414011c180181b02414804047079340600606c09055c181dc1b024141040470002901809034050118290601b024a40540474d0180181b1b015011c290602406c090540475a0180181b00815011c290181b024710505870a5570181b02415121c290600606c148000470a41b00c090504803dc290601b024010100f7
  | 7, 2, 12 => 0xa60a0181b02414011c290600606c094ee0970a40606c0905040349c290600606c090560870a6070601b0241403de060600606c020500472dc1e0a41806c09051c290600606d6f05004718c18018bf02414011c2906006814090500470a406308090505c011c182f41b09c141040471e0180181b0240d011c29060090505c03c9170a4180181b02414811c290181b18014120587
  | 7, 2, 13 => 0x600606c090504117dc180181b640020540470a41806c4e0c41c011c180181b140020540470a4180fc0302414011c2906006228020500470d0061881b00814011c290601b024148300470a40606c030080d011c290181b0240d6d80470a4180181b0244e191c180186b024141700470a418018090520b011c1e06006024141704170600606c3c02414011c29018090345c100047
  | 7, 2, 14 => 0xa41806c4d0500403dc290601b31814070047000631881b024140118297180600c600500470a41806c095a80403dc290600606c0984c0470a418018098485c011e110600606c020500476d40606c09051b3011c180183e024140106470a41801a1002414011c2906006025401700470a41801a0f02414011c290600606e0e0500470a4180181b13952011c290600606c09834047
  | 7, 2, 15 => 0x18c1806c090500403dc180181b024144940470a41806c09554e7011c290181b02616050487078290180302414035c2901a1500c090340470a418024141700c03dc290607e024140100f70600606c020540403dc290600606c010c40470a418018092245c011c2906c090504003c9170a43400c090500403dc2906003008140100f7019350241410041011c290600685009050047
  | 7, 3, 0 => 0xa4180181b86414011c290600606c4d4e404757c340181b24014011c290197f00c09034047078290601b024a4051c290600606c022540470600606c9005041011c290600606cff0540470a4180181b02618245c1e0a4187701b024e770181b1ac0905040011c290600602554248917060e80180302414011c2985c0606c090500470a4060250605040011c1e0181b02414100417
  | 7, 3, 1 => 0xa4180183300814011c2901a1d06c090500470621c0181b02414011c180181b86c090500470a4180180364c14011c29018a8024141000470a41806c090041c011c180181b0247d1040470a40600c0905401011c29060066b85a0500473241e0a41800c09051c180181b008270540470a41801a1a02414011c29060060244e170047078290600606c02051c29060060f809050647
  | 7, 3, 2 => 0xa42f0181b0241d011c290600606c094240470a4180181b5a831011c291cc0606c1a0500470a40606c0922440011c290181b180148800470a4180e41b024140e1c060481b024151000470a40614c0905040011c290600606c090d40470a41b0241487c4003dde5078180181b008147878180181b02414011cdc0600606c02054047078290600600c09055c29061c906c27050047
  | 7, 3, 3 => 0xa4180181b89414011c290601b0246f0100f70a4188901b02414011d5f0d00600c09050047060064440905041011c290181b0244e1000470a4180181b1d414011c290600606da50c40470600600c0905041011c1801803008140540470a40606c0905223011c290601b024141900f70a4180185013c14011c298880606c090500470a41806c090540f10dc290622106c09050047
  | 7, 3, 4 => 0xa41806c4d0501c011c290601b0256a0700470a4180181b02539191c290600606c0229c0470a41806c098a41c011c290600609d060500470a6280181b0240d011c0606c09034410104870a41806c095540f245c180181b024156940470a41806e27050042cdc290601b0255403c9170a41806e2602414011d0a0d00606c090500470a41806c145480403dc630600606c090507c7
  | 7, 3, 5 => 0xa41800c6a02414011c1801803025771040470a4062fc0905040011d340600606c020540470a4060241424840011c290607e024140700470a4188b05002414011c290181b024148ac047078290601b0244e03dd120600606c020500c7428180180302415011c2906006308093040470a41800c090340403dc290d003024140700470a41800c020501c011c298a80606c09050047
  | 7, 3, 6 => 0xa418024141700403dcb70a41806c020500470a4180181b05232011c290600606c22050047078298c41806c09051c180181b024148c00470a41806c090522f011c000601b008140300f60a4180e8090505c011c290600606c098b80470a4188b41b02414011c29060060245d1700470d00606c0300814011c630601b02414070047078181b80606c09051c1e0a40600c09034047
  | 7, 3, 7 => 0x600606c0203404031c298dc0606c090500470a4180184c0505c011e360600606c090500c718c180181b024f8011c290600606c904b80470a40600c09034c1011c290600606c098d4047060060081417041011c290605b0245a0500470a4180181b02414209c180181b0240d2800470a40606e3405040011c29018091c4b80500470a4180181b024140e1c290600606c098cc047
  | 7, 3, 8 => 0xa40606c0917440011c29060066bc5a0500470a40606c090ac14011c29060068e409050047060bd0181b00815011c290600606c091a40470a418018030249e011d100a41806c090500f70a4180181b02414211c29060060cc090340470a4180181b55031245c290601b0255427c9170a4181402716814011c290601b025050100f70a4180181b0d814011c290181b024148e0047
  | 7, 3, 9 => 0xa418018142745c011c290601b0246f0700470623d0181b02414011c290600600d591780470a4188f01b0523b011c290181b420090500470a41821c1b0241403dc290181b024de0340470600606c0924c41011c2906c09050400100f7078290600606c4e0c5c1801809294141700470a4180180303431011c290601b024140706470a43a06c0905040011c2906006024148e8047
  | 7, 3, 10 => 0xa6410181b02414011c2906006418140105870a4180e41b02414011c290600600c094b80470a4180181b05240161c2906006024141707c70a5570181b00814121c29061dc06c0239c047060060241517004031c290623f140090500470a41806c095501c245c290600606c141e40470bc0606c0905041011c290600606c148f80470181b0081410041011c290601b05152070047
  | 7, 3, 11 => 0x78290601b0244e071c290617f16c5a050047060063fc1417041011c29018091c5060500470a41816c1b02414011c29060030240d0700470a40606c094e440011c290624506c270500470a4180181b02644011c290600606ca10500470600606c3e00815011c290600690c090500470a41806e4202414011c290601b054310100f70a418018140c45c011c29060062d809138047
  | 7, 3, 12 => 0x180181b0085d011829060063f4090500470a406188090345c011c290600606c099200470600606c020500404dc29060061f8090540470a40649c0905040081c290600606d050c40470a41806c090500f2b1c290181b234090500470a4340180302415011c290600600c020540470a4180181b91c14011e460181b0081410004742829018030240d011c294dc1b0240d070047
  | 7, 3, 13 => 0xa418018090512c011c2906006008740500470a40606c140c440011c2906c090509f100047060060240d17041011c290600606c7f138047370180481b0249e011c290600692c090500470a4180181b0264a011c290181b0240d66c047078290600606c09005c290181b0509d1000470a4180181b13c4e011c180181b02414104d2718c180181b02415011c290181b0240d924047
  | 7, 3, 14 => 0xa40606c091c44e011c290625106c099400470600606c0993c15011c29060065fc5a0500470a4180199041814161c180181b5d8020500470a64e0181b0524d011c290601b024141200f70a4180181b02414011c180181b00814004047518180181b00815011c290601b024c80500470a4180fc1b0244e011c290601b025050700470a4180181b14814011c1e0a4189301b024147
  | 7, 3, 15 => 0xa4182d8090500403dc290600606e540500470600606c1448431011c181b80606c020500470a4180181b02415191c290600606c09050857000180181b1b01501182994c0606c090504870a4180181b02652011c180181b051213600470a418019c70244e011c2906c090501c100047018c206c0905041011c290600612409050047078290601b0503103dc297180606c60138047
  | 7, 4, 0 => 0xa4180181b02577011c290600606c02034047078290d00600c09051c290600606c15548047078290600600c02051c290601b024a40340470a40606c0995c40011c2906006958090500470a41806c150c41c011c1e0a4180181b134147060e80181b0244e011c780181b02414100047061500481b02415011c1e0a4180181b0256a7954290181b0240d011c2906c0905040011027
  | 7, 4, 1 => 0xa65a06c0905249011c290186206c092240470a40600c140c404121c18018a8024141040470a4180181b0249e349c1e18c180181b0241473241e0a41806c09139c290601b024142200f70a4180fc3e02414011c2901803025401000470a418018093040463dc2906006024149640470a4180181b02658011c1e0a4180187e0241470a41806c5013c14011c180181b29427050047
  | 7, 4, 2 => 0xa418024141725e011c290600606c092a40470a4180180302470011c290601b1fc140100f70a41801a5d02414011c2906006970090502070a41806c4f0500403dc1806c6b1a8090500470a4180181b6b175011c1801853024141040470600606c09295a3011c290600606d901385870600606c090540c121c2911c0606c020500470a4181281b0244e011c290600606e5b050047
  | 7, 4, 3 => 0x2900c090340403d8290601b024146880470a4180181b02665011c29060062d8140c40470a41806ca809c14011c290600606e64050047428340180302414011d5f0d00606c091380470a4180181b98c5e011c29018030244e1000470a4180181b9880d011c293c00600c090500470600606c0998441011c290626006c090500470600606c090525f031c290600606c90050387
  | 7, 4, 4 => 0x60cf0181b02414011c290603f06c094e4047078290600606c14549c2965c0606c090340473242906c0905040011c1e0a4180181b0246f70a5681881b02414011c1e0a41806c140c41c70a4180180905269011e68060060f8090500470a41806c0905267011c29018030240d1700470a5c606c600500403dc2906c091c4140100f7998290601b0241403dc000a40630809304046
  | 7, 4, 5 => 0xa40600c090526e011c290600600c090503870a4189b40606c09051c290181b714600500470a40606c0905440011c29060b602414070047060e806c090500403dc181b80606c090340470a40600c0903401011c18018bf024141040470600652c1b00815011c29060069b0090500470a4069ac0302414121c290600606c090400470a4180181f00814011c290600606c099a8047
  | 7, 4, 6 => 0xa40600c090345e011c290188a024141000470a41806d900500f161c290600600c09050847078290601b0241503de700601206c090500470a418018092545c011c0606c09294710500470a4180181b0266f011c290601b024142f80470a41805c1b00814011c29060bd06c270500470a4180e41b24014011c1e0a418018030240d70600606ca505004161c290602406c09004047
  | 7, 4, 7 => 0xa41821c030241403dc1e0a4180181b0250570a403024141000403dc180e81b024141040470a4180197f050e0011c180d00606c02050047440290181b0240d011df60600606c021380470a4180181b024149c5c290601b1fc140700470a4180181b2847d011c290601b13c140700470a4180181b6ac14011c180181b024150102a70a40606c09550de245c290614e1404f050047
  | 7, 4, 8 => 0xa41852c093040403dc000a4030240d0700460a418018140c4c7011c290c80600c090500470a4340180300814011cc40600606c020500470a41801a740240d011c290603900c090500477c8180181b05152011c183a00606c140c40470600606c090085d011c290627306c090500470a4064d40905040011c180181b0267210404757c3406c090500403dc180181b024150111d7
  | 7, 4, 9 => 0xa41816c0302414011c29060069e85a0500470600606c094e441011c290181b9e4090500473241e0a41806c140c5c290627806c090500470a41806cc502414011c180181b640a50505879dc290601b02414011c1e0a40606c090504070a4189d81b09c14011c29060061f8020500470a5c606c600501c011c290181b1b0141000470a4180181b02675011c2906c091c414070047
  | 7, 4, 10 => 0xa4189f41b02414011c1801927024141042070600606c020540410dc183a01b024140700470a40606c8d23014011c290600606d590ec0470a4180180929c5c011c1e0a4180181b0543170bc0606c0905004031c0606c02050400100c70601b025771040403ddc61e00606c600500470a4180181b024149f1c29060060267b3040470a4060f40302414011c290600606c90050047
  | 7, 4, 11 => 0x954299fc0606c09051c29061271a809050207000180183e02414191829060ba06c090500470a4180180302414011c290601b0249e0100f70a42f0181b02414031c1e0a41806c090541c757c340181b05031011c180181b05031104047060cb0181b02414011c180181b0f0091380474d018018090545c011c290600606ce40500470a418018b602415011c180181b9f814104047
  | 7, 4, 12 => 0x181b02414484de011c290628106c090500470a41806c6a05031011c180181b5dc3110404757c3406c090501c011d120181b024141000c70a4180181b02414a01c290181b0240d0104870a418018090518c081c290601b0241439c8470a41806c0d0c40403dc290600606c021bc0470a4180181b23014011c290600652cc10c40470a4180191102414011c290600606c02050647
  | 7, 4, 13 => 0xa4180181b02414a15c290607706c090505f70a4180187e0240d011c340181b024140304870a41806dfe0500403dcb70a41821c1b0241470a41852c093041c011c291b80606c090504872dc2906c0905040011c290d00600c09034047a10340181b02414011c290601b02414a0c0f70a4180fc1b02415011c290600606c4d0340470a4180181b02414a09c290601b0252e0100f7
  | 7, 4, 14 => 0xa4180181b0268c011c180181b008151e40470a4180181b0268b011c29a280606c090500470a4180180905289011c2906006a20090500470a4470181b13414011c2906006008141700470601b0257707041011c290600606dac1780470a41806c090508f03dc290600606c09a1c04707829060062d809051c297180606c6005404718c180181b0240d011c290600606e86050047
  | 7, 4, 15 => 0xa4180187e31814011c297701b024e71000470a4180181b02493011c290600606d930540470a418840090500403dc290601b0249e0700470a68d0181b02414011c290600606d2e0c40470600614c0905004031c297180606c142600470600600c0913841011cc9078290601b0241570a4180181b3945e011c29060060241531c0470601b0f0090500403dc183a00606c09054047
  | 7, 5, 0 => 0x601b024144940403de920600606c020500472dc290601b02414121c290181b02401010487078290603f06c09051c290601b034310700470a4180181b024b5011c290181b0240d1200f70a4180181b02691011c290bc0606c090500470a418a405002414011c290609a06c090500f70a4180181b0240d191c290601b026130100f70a41801a8f02414011c2906006a3809050047
  | 7, 5, 1 => 0x600606c0205121011c181b806024141700470600606c0900815011c2906006a50090500470a4181dd1102414011c290600606c091383870a4181dc0302414011d5f0d00606c090540470a4180185302414031c180181b02415104047078297180606c60051c290601b0252e0700470a6930181b02414011c2911c0606c090506470001e0a40600c09035829018030240d0c4047
  | 7, 5, 2 => 0xa40606cff05040011c2901803008140104870a418019110241417dc1806c3c024140700470a406a641b0240d011c2901803025540340470600606c0905298011c290c806044090500470a4180181b0244e211c2906006a5c090500470a40600c092e40d011c1e0a418019d10241470a4180181b02414a59c290600606c09050d27078183a00606c09051c290181ba5409050047
  | 7, 5, 3 => 0xa4180181b0269c011c290181b500311000470a4180184e0c45c011c290603906c091380470a5c60181b180a7011c2921c0600c090340470a41806c090500f245c290600606c4e1e40470a41806c090529b011c290600606c09a680470001801803008150118290608706c091380f70a41b0244e1000403dc1800c09050410100f70a4180181b2b814011c340183906c09050047
  | 7, 5, 4 => 0xa4180180924804245ea00601b024140111d70a418018090529f011c290601b024140e00f70a418018030247d011c180181b024150108f7078290600652c09305e9e0a4180181b0241470a40606c8d0244e011c290181b0240d1205870a40606c09a7440011c2906006318141700470a41816c1b0244e011c180181b025776000470a418770b6024e7011c1e57c340181b024147
  | 7, 5, 5 => 0xa41806c090509f245c290601b024142100f70181b0241437841011c180181b02414a940470a4f00181b05031011c290600606c092240470a4180e81b02414031c2936c0600c09034047060060481b02415011c1e0600606c095dc4170600606c09a9041011c290601b09c14a8c0470a418a881b02414011c290600606c700c40470a4180181b026a1011c180181b130140100c7
  | 7, 5, 6 => 0xa4185a41b02414011c290601b02414012a770a41806c141e40403dc1e0a4180181b0249e77a8180181b00815011c2906c091381c1000470a418018490244e011c1800c090501c104047060062681b02415011c180181b024721040470a5460180905005011c29060065fc5a1380470a41806c091384803dc290600606c091380470a41806c09052a6011c290600606c09984047
  | 7, 5, 7 => 0xa41b234090500403dc290600606e34050047078290600606c094b9c2906006134141700470a4180181baac14011c29aa80606c09034047061dc3a01b024e7011c290181b024011000470a4180181b026a9011c29060062fc09050047078290600606c0d0c5c290600602414248047aa0180181b00814011c290600606c140c43870a418050311700403dc290181b00871050047
  | 7, 5, 8 => 0x18030241403441011c290600606c4f0340470a41806c096f41403dc290601b024140708470606e0181b1fc14011c29060090512c0100f70a4181281b00814011cdc0601200c0905004718c18018090505c011c29061dc06c09ab40470a41806c090501c0e1c180181b024990500470a41801a6b02414111c290601b02555012ac70a4180181b05031211c290193500c09050047
  | 7, 5, 9 => 0xa418018090505c191c2994c1b024141200f70a5681881b0244e011c2906049024140100f70a40606c0969440011c290603f06c090340470601b024a405041011c290600606c099c80470a40600c0205040011c291881b02414ab80470600606c09052837adc290617f168140100f70a40606c095a840011c290601b024140100f70600606c1405479011c290600606c7f034047
  | 7, 5, 10 => 0x600606eb002414011c2901935025401000470a4182f41b09c4e011c29018f306c090500470a41806c6a00814011c2911c3f06c090500470a41806c095dc0403dc29060060246f1700470a418050311701c011c297180606c600340470a40606c091c40d011c293c00606c090540470a4180481b02414349c290600606c094e40470a41806c141e41c011c180181b026af104047
  | 7, 5, 11 => 0xa41806c090501c011c29018c200c090500470a4180181b02414acdc29019350244e100047324290601b0d814011c290181b025541009170a41806c09052b2409c290181b0515210004754429018030240d011c290600606c090543870a4180181b36414011c29018030240d0104470606e1281b02414011c290601b0241427c0470003401803008140118290600616814012b17
  | 7, 5, 12 => 0x32429062b606c09051c290608706c090540f70a4180180302540011c180181bad4141040470002f0181b024140318290600606c0995c0470a418ad01b02414011c1833c1b024140100f71e0180181b02414011c290601b024140110270600606c095dc15011c1e0a40606c09138407078180180302414105c290600606c09054847310180181b0084e011c290617f16814070047
  | 7, 5, 13 => 0xa4180181b2304e011d120600606c020540470a4180181b02414ae1c29060062fc091f40470a41816c1b02415011c180181b13831104047544180183e05031011c2906003024140300f70a4180181b051a4011c290601b02414adc0f70a418018150c45c011c290603906c090540470a41806c095dc1c011c1806c3e024140300f70600606c0278415011cdc0601206c09050d27
  | 7, 5, 14 => 0xa41806c090500f409c1e0a41b024141000f70a41801809050dd011c290186206c090040470a4180181b026bc011c290607706c140c40470600606c09052bb011cc40601b008140100f7324290601b02414011ea00601206c090500470a4180185b16814011c294d409050400100f70a4180181bae814011c1e0a4180181b0d81470a41801ab902414011c2906c090500d1200f7
  | 7, 5, 15 => 0x60121881b02415011c1e0a41816c1b0241470600606c0900801011c290601b024144ec0f70a41806c0905038405c1e0a418018140c45c7062bf0181b02414011c1e0a4180e41b0241470a4180181b026be011c180186b140090500472dc290601b02414245d5f0d00606c090040470a4180197f16815011c290600606c090540470a418af41b02414011c290601b0241474c0f7
  | 7, 6, 0 => 0xa4062d80905040011c340181b024140103870a4180180313014011c290600606c09b080470a4180187f0505c011c290600613c141700470a41b0240d0104803dc29060064d4090500470a41806c8c0500403dc180181b0f0090340470001801853024140318290601b024a41c00470a40606c09052c1011c000a4181404f0500460a4180188a02414011c2906006b0009050047
  | 7, 6, 1 => 0xa41806c09052c6011c290600606c09a900470a4180181b02414b15c290600606c09138d270a4340181b024140e1c29018091c4141700470600600c0929414011c1e0a41b024140704073101806c020501c011c29062c406c090500470a4180181b1f431011c290600606c14b0c0470a40606c09050ad121cc90a41806c090500f707829060065fc5a051c1e0a4180181b024147
  | 7, 6, 2 => 0xa4180181b052cb011c29062ca06c090500f70a41806c8c0501c011d120600606c090500c79c0340181b02414011c290604a024141700470a41806c091380f245c290181b0082b0500470a41806c0913a9b011c290601b024140110170a4180181bb2414011c180181b051521040470a4180181b02414b21c18018033fc141040470a4187701b024e7211c290600606c09b1c047
  | 7, 6, 3 => 0xa4180181b024ed011c29b40180181b0241470a418b3c1b02414011c290181b64c141000470a41806c09b3814011c290601b02414b340473241e0a41b02414101c180181b00814250047078295a06206c09051c1806c09054410100f70a418019d802414011c290bc0606c4c0500472dc290601b02414011c290d03906c090500470a41806c09052cc011c18018030240d104047
  | 7, 6, 4 => 0xa4180e85302414011c290610306c090500470601b0241507041011c1e310180181b0081470d0121881b02414011c290600606c0d1e4047794180181b00814011c290600602414b440470a418018092484e011c290602406c090500470a4187701b024e7011c0606c0905040104047998290600606c09551c29018030240d0100c70600606c0941441011c290601b024143480f7
  | 7, 6, 5 => 0xa4180181b0269d011c2965c0606c020340470a4f00191602414011c2906009050920100f70a41806c090344803dcdc0601206c090540470a40606d5917840011c290181b1c4140105870a41806c091380403dc29018c206c140c40470a4180183324014011c29060062d9930500470600649c6b02414081c290601b024890100f70601206c090540403dd5f0181b024143d4047
  | 7, 6, 6 => 0x78290600606c092d5c290c8061f8090500470a4180181b02401011c290600606c14b62d770a41806c0913804409c290601b026d6b540470a41806c090548e011c290601b0244e0700470a418b501b02414011ed30a4180181b0241470a418018142489d011c290601b024890700470a41806c0927c4e011c290601b024e7b480470a41806c090512a011cb70a41806c09051027
  | 7, 6, 7 => 0xc90a41806c091380470a4180180300814011c290600606c095a80470a4180181b02414065c290600606c09b680470d00606c09052d9011c290624c06c09050047
  | 8, 0, 0 => 0xa4180181b0505e0c4048310290600606c091380480a4180181b0241a0500480a4180197f06c020500480a4180181b3fc090500480a40606c09500141000480a41801adc06c090500480a4180181b02414a0c0480600606c0909c141040480a4180181b02414b6c0480a4180181b02414b540480a418018090504e1700480a6aa0600606c090500480a4180d00606c091380480a41806c090505c070048000630600606c09050047
  | 8, 0, 1 => 0xa41806d59024140100f8000290600606c090506470a4180181b025e10540480a4180181b124090500480a4180181206c090500480a4180181b024141c00480a4180181b026df0500480a4180194b024141700480a4180197f06c5a05004857c290600606c090340480a4180181bb7809050048370180181b024141040480a4180181b024150340480a4180181b024140108f80a418b740606c090500480a4180181b02414880048
  | 8, 0, 2 => 0xa4180181b0f0090500480a4180181b02414b8c0480a4180189a06c090500480a5970600606c091380480a4180181b02414b880480a4188f00606c140c40480a4180181bb8409050048000290600606c095509170a41806c090500403cb380a4180181bb8009050048000290600606c145480470a4180181b02584050048000290600606c091bc047000290601b050310700470a40606c090504e1000480a41806c090505e070048
  | 8, 0, 3 => 0xa40606c0905040b98048448290600606c090540484d0180181b024141040480a5c60600606c600500480a4180181b024710500480a40652c1b024141000480a5570600606c090500480a4180181b024600540480001e0a4180181b0244e70a4180181b0244e0c40480a4180181b6b0090500480600606c090501c104048000290600600c090340470a41801ae506c090500480a4180181bb90090500480a40649c1b23409050048
  | 8, 0, 4 => 0xa4180181b024cc050048310290601b024140100f80a4180181b394090500480a41841c0600c090500480a4180181b02415170048370290600606c09278048078290600606c02050048078290600606c090500d80a41801a1506c090340480a418b9c0606c09050048000290601b024150100f70002906006024141700470a55706006124090500480a4180181b024c60500480600606c09050410105880a4180d01b024140100f8
  | 8, 0, 5 => 0x60bd0181b02414104048bac290600606c090500480a4180181b024143800480a4180181b025541380480a41801a9900c090500480a4180181b026ea050048000290600606c094140470a41801803024140104480a4180181b024150040480a40606c0905040ba40480a4180192706c090500480a4180181b024142600480a4180181b00814304048544180181b0f8090500480a4180181b02414012e880a4180197f06c09034048
  | 8, 0, 6 => 0xa4185400606c090540480a4180d00606c140c40480a41821c0606c09138048000290181b024141000470a4180181b008145d40480a418018090505c0102080a6ef0600606c090500480a4180181b052d80c40480a4185380606c090500480a41806d59024140700480a41801aee06c09050048bb4290600606c090500480a4180181b0242c050048370180181206c090500480a4180181b02414bb0048544290600600c09050048
  | 8, 0, 7 => 0x1e0a41806c090500f70a41806c09050310100f8310290600606c140c40480600606c3e02414104048000290600606c150c40470a5970601b024140100f8079120a4180181b02414857c180d00606c090500480a4180181b02414860048448290600606c092540480a4180181b02414010918078290600606c091801480a41801809550142480480a4180181b024151780480a41801803024141000480a4187700602414170048
  | 8, 0, 8 => 0xa4180198606c09050048310290601b024140700480a4180181b640091c00480a5dc0181b02414100048078290600606c090340480a4180180302402050048000290601b024150700470a4180181b024140103880a4180181b0244d050048000180181b024144840470a4180d01b024140700480a4180181b02414bc40480a4180180302414104048078290600606c090505c80a4180181b0241439c0480a4180181b02414012f08
  | 8, 0, 9 => 0xa41801af406c090500480a4180181b0244e0104880a5970600606c140c40480a418bcc0606c090500480a41806c09554140100f80a5c60600606c091380480a4180181b0241478c0480a4187240606c090500480a41806c09550140100f80a4180181b02414010848518180181b024141040480002901803024140104870a418018030245a0500480a4180181b024140100c80a4064d41b024141000480a4180181b02414bc8048
  | 8, 0, 10 => 0xa4180181b025770500480a5970601b024140700480a4180181b008140340480a41801ab606c090500480a4180181b02414be004800029060062d8090500470a4180181b564090540480a4180181b0241403c918bdc2906006024141700480a41821c1b024140100f8000290600606c021380470a4180181b02414bd80480001e0a4180181b0503170a4180181b0244e0120980a41801af506c09050048078290600606c090505e8
  | 8, 0, 11 => 0xa4180181b024140300f857c2906006024141700480a4180180905015170048000290600606c7f0500470a5680600606ca10500480a4180181b02414ac80480a4180181200c09050048000290600606c4f0500470a4180d00606c090540480a4180181b00c090500480a4180181b550140c40480a41806c095501427c0489c0290600606c090500480a4180181b024145480480001e0a41806c090501c70a4180181bbe409050048
  | 8, 0, 12 => 0x78290600606d59024148000000a40600c090340460a41806c09050041200f8448290600606c020500480a4180181b008600500480a418018500245a0500480a6fa0600606c090500480a41806c09550140700480a4180181b025bd0500480782981c180181b0241480a5c60601b024140100f8310290600606c09054048000290603f06c090500470a418770062d8090500480a41821c0606c140c40480a4180181b02414250048
  | 8, 0, 13 => 0xa40606c09050151000480a4180181bbf4090500480a65a0181b024141000480a4180181b02414bf00480a5460181b00c090500480600652c1b024141040480a41821c1b024140700480a4180181b714090500480a41801afb06c090500480a4180181b00814170048000290601b008140100f70a5970181b024140340480a41806c090500403d1d8000297180606c60050047000290181b024710500470a4730600606c02050048
  | 8, 0, 14 => 0xa4180192700c0905004807829060340181b0241480a5970600606c090540480a4189140606c09050048000c9078290601b0241470a7020600606c090500480a4180181b024140119589541e0a4180181b0241480a4180181b02414c040480a7000600606c090500480a5680600606c090500480a4180181bbfc09050048000183a00606c090500478d8290600606c0905004857c290181b024141000480a6fe0600606c09050048
  | 8, 0, 15 => 0xa4180181b00814178048078c40a4180181b0241480a4180181b140090500480a4180181b050310104880a4180197f024141700480a4180181b0244e5300480a4180486206c09050048794290600606c09050048000290600606d900505870a41801b0306c091380480a4180192706c8c0500480001e0a4180181b024157000290604a06c090500470a5c60600606c140c40480a4180181b024150c40480a4180181b02540100048
  | 8, 1, 0 => 0xa4180181b024600340480a4183c00606c090500480a41801803024140109180a4180181b02414c140480a4180181b024140100f80a5c60601b024140700480a4180183a06c090500480015f0d00606c09050047061dc3a00606c09050048c10290600606c090500480a4180186200c09050048000180181b008140540470002901803024141000470a4185380600c090500480a5970600622809050048370290c80606c09050048
  | 8, 1, 1 => 0xa4180181b024141f40480a4180181b02414c180480782965c180181b024148000290601b1a809050047000180181b025771040470a4180180334c090500480a418018030241439c0480a4065fc1b024141000487501e0a4180181b024148000290601b00814070047718780600606c09050048000290600652c093040470a4180181b02554054048448290600606c090340480a41806c090501c0104880a4180181b0244e100048
  | 8, 1, 2 => 0xa4180181b56402050048000290600606c092780470a4180181b0241427c0480a41801927140090500480a4180181b0245a1380480782906006024141700480a41801803024140100c80a4180181b027090500480a4180181b02414adc0480a4180181b02414c200480a4180181b024021380480600606c09050410102080600606c3e024140100c8078290600606dc00241480a41801b0706c090500480a41821c0606c09054048
  | 8, 1, 3 => 0x290600606c094b80470a4180181b0247f0500480a4180181b024140700480a41806c09050400100f80a4180181b0244f050048544290600606c094e40480a41853806140090500480a4180181b02414c2c048078290600606c095501480a4180181b02414014048000290600606c0d0c40470a40606c090500d0104880a4180181b0240d1780480a418c280606c090500480a4180181b024140105f80a4180181b02506050048
  | 8, 1, 4 => 0xa4180199a024141700480a4180181b024144ec0480a40606c09050c11000480a4180181b050319340480a418c300606c090500480a4180c80606c090500480a4180d00606c020500480a4180181b024150104880a4180181b024140105880a4180181b0241474c0480a4180181b0081605004807829060870181b0241480a4180181b02414011028078290181b024141000480a5c60600606c090540484d0290600606c09050048
  | 8, 1, 5 => 0xa4180181b024140280480a4180181b024142480480a4180181b0241424c0480a4180181b050311000480a41806c09168140100f80a4186480606c090500480a4180181b024140130f8000180181b0f0090500470a4180181206c091380480a4180181bc3809050048c34290600606c090500480a4180181b234090500480a41806c09008140100f8310290600606c02050048544290600606c140c40480a40606c0955014378048
  | 8, 1, 6 => 0x324290600606c09050048078290600606c090504880a5970600606c020500480a5570600606c091380480a4180181b050311040480a4180181b0f8090500480a4180181b02414b640480a4180181b6400905058807829718180181b0241480a418018090505c6640480a59e0600606c090500480a4180181b025930500480a4180181b027110500480a418c400606c090500480a4180181b564090340480600649c1b1ac09050048
  | 8, 1, 7 => 0xa41801803140090500480a40606c09050406d80480a41801b1206c090500480a4180192706c091380480a418018090500d1700480a4180181b168140c40480a4180481b140090500480a4189d80606c090500480600606c09008140540480a4180181b5340905004800029060060244e1700470001e0a4180181b0081470a4180181b008140c40480a5680600600c090500480a41806c090501c1000480600606c0905015104048
  | 8, 1, 8 => 0xa4180187606c020500480a41801803024140100f8c54290600606c090500480a41806c0916814070048000290181b0244e1000470a4185380606c09138048000180180302414104047c50290600606c090500480a4180181b009540500480a4180181b024146f80480a5460600606c090500480a41801b1306c090500480a4180481b024140100f80a4180180364009050048310290600606c090340480a41806c0900814070048
  | 8, 1, 9 => 0x290600606c090503870a41806c090501cb5404800029060090505c0100f70a5970600606c090340480a4180181b024e71380484482906006024141700480a41806f16024140700480a5570601b024140100f80a41801803024270500480a4180180918014170048370290601206c09050048544290600606c090540480a40606d8b024141000480a41801aca06c090500480a41821c0606c020500480a4180181b0244e010918
  | 8, 1, 10 => 0xa4180181b024141380480a4180181b02415104048000290600606c090508470a4180181b610140c40480a4185381b140090500480a41849c1b024140100f80a4183400606c090500480a4180181b02414010d280a4180d00606c090040480a4180181b02414224048060060481b024140540480a4180181b5640917804857c290600606c094b80480a4180181b02415100048370290600600c090500480a4180181206c140c4048
  | 8, 1, 11 => 0xa4180181b0245a054048000290603906c090500470a41801803024140700480a41806c090500403c9180a418018090505e170048000290600606c141e40470a4340181b024140104880a40606c090505c1000480a41801b1706c09050048000290608706c090500f70002906c09050400100f70a4185381b024140100f80a4180181b024020540480a41801803024140140480a4180481b02414070048448290181b02414100048
  | 8, 1, 12 => 0x78290600606c090504080a5570601b024140700482dc290600606c090500480a41806c09050e70100f80a4180181b024147e4048000290605b06c090500470a4180181b024146000480a4180180302414010588000290600606ca10500470a4180181b02414b980480a41806c090501cb8c0480a7180600606c090500480a4180181b024140302080a41801935024141000480a4180194b06c09050048000290600605031170047
  | 8, 1, 13 => 0x290181b050311000470a4180181b0240d010ac80a4185380606c140c40480a4182f40600c090500480a4180181bc70090500480a41801809168140102080a4180181b18027050048c6c290600606c090500480a4180181b0240d3680480c0290600606c090500480600606c09050c1104048000290181b234090500470a418c680606c09050048c64290600606c090500480a4180192706c140c40480a4187700606c09050848
  | 8, 1, 14 => 0xa4180181b050e70c40480a4185381b024140700480a5370600606c090500480a4187700606c0939c048078290600606c091681480a4180181b024143280480a71e0600606c0905004800029060065fc5a0500470a418c740606c09050048000290601b024141200f7000290600606c090500470a4180181b05031010918078290600606c090081480a41849c1b024140700480a4180186206c140c4048350290600606c09050048
  | 8, 1, 15 => 0xa56d0600602414170048000290600606c095dc0470a4180181b22809050048000290600606c020340470a5680600606c091380480a41806c090501c0109180a4180181b0240d0104880a4180181b02414ab8048370290600606c09050d280a41801959024141700480a4180181b024144e40480600606c0905041011eb80a4180181b024a40500480002906c090501c1000470002906006124090500470a4180181206c09054048
  | 8, 2, 0 => 0xa80290600606c090500480a4180181b02414010fb857c290600606c090503880a418019ae06c090500480a4180181b180140105880a4180181b140091380480a568060062fc090500480a7200600606c090500480a4187700606c090500480a4180181b09c141780480a40606c09050409240480a4180181b050310100c80a418018090505c0131f80a41806c09050e70700480a5a80600606c090500480a4180181b02414010438
  | 8, 2, 1 => 0xa4185380606c090540480a4180181b00c140c40480a4180bc0606c090500480a4340181b024141000480002965c0606c090340470a4180181b05031548048000295a06206c090500470a4184600606c090500480a4189440606c09050048560290600606c090500480a4180181b0cc090500480a4180192706c090540480a4180181b0244e0100f807829060060481b024148544290600606c02050048310290600602414170048
  | 8, 2, 2 => 0xbdc290600606c090500480a41801809050311700480a4180181b02414012d780a4180196e06c090500480a4180181b0505e0105880a5d70600606c0905004800029060bd06c270500470a59706006024141700480a418019270241401020857c290603906c090500480a418019ca06c090540480a4180181b024150109180a4180181b026160500480a4180186206c090540480a5680601b024140100f8000290181b02415100047
  | 8, 2, 3 => 0x2901935024141000470600606c090505c1040480a41806c50024270500480a4180181b024143d4048078290600649c1b024148000180d00606c02050047448180181b024141040480a41806c09052b2070048c88290600606c090500480600606c09180141040480a41806c50024140100f80a41801803024141380480a4180181b024a10500480a4180181b0241539c0480a418c840606c090500480a4180181b02414012ac8
  | 8, 2, 4 => 0xa4180181b0253b138048078290600606c090509180a4182f4062a0090500480a4180181b0244e010588000290600606c900500470a41861c0606c0905004857c290600606c090500480a4180181b02414b480480a4180181b024140540480a4189680606c090500480001e0a40606c09050407078290614e0181b024148bb41e0a4180181b024148000c40600606c020500470a4180181b0244e0700480a5680600606c140c4048
  | 8, 2, 5 => 0x2906006444090500470a41806c5002414070048000290600600c090500470a4180181b050310100f80a4180181b024020340480a40606c09050406280480a40606c0955014100048000180181b050311040470a4780600606c090500480a4185fc5b06c09050048078290600606c09050e78650290600606c090500480a4180181b640140c40480a4180181b140140c40480a41801b2306c090500480a5680601b02414070048
  | 8, 2, 6 => 0x2906006008141700470782906006ad81b0241480a41801803024140102080a41806c090500403c5880a5570600606c02050048370290600606c140c40480a4180197f06c090500480a41806c090501c0100f80a4180181b024146140480a4180181b0f8091380480a41801a1506c0905004812c290600606c090340480a4180181b09c140c4048000290181b0240d0104870a4870181b02414100048000290600606c8c050047
  | 8, 2, 7 => 0xa41806c3e024140100f80a4180181b640090540480a4180181b140090540480a4340186206c09050048000290bc0606c090500470a5ea0600606c090500480a4180181b0082c050048000290600606c0924c0470a4180181b050310700480a40606c09050400104880a5c60181b02414100048544290600606c4d0500480a5680600606c090540480a4180181b024c10109180a4180181b330020500480a4187700600c09050048
  | 8, 2, 8 => 0xa4180181b02414c940480a4182f40606c140c4048000180181b024020540470a41806c090501c0105880a7240600606c09050048310180181b024141040480a41806c090501c0110280a4180181b024150100f80a4180181b02414304048060340181b024020500480a40652cc206c09050048000180181b0241510404755c181b80606c090500480a4180181b0503160c048844290600606c09050048078290600606c09050048
  | 8, 2, 9 => 0x65c180181b02414104048000290601b0241403c9170a4180181b66809050048078290600606c50024148c98290600606c09050048370290600606c090540480a4187701b0241439c0480a4180181b008140100c80a4180181b024149400480a4180181b026d60500480a4180181b0242705404857c290600606c90050048544290600606c09050648078295a0180181b024148000290600606c09050d270a4180181b89c09050048
  | 8, 2, 10 => 0x290600606c09224047000180181206c090540470a4186e00606c090500480a4180181b024150700487c8290600606c09050048448290600606c090500c8078290600606c090500f80a41806c3e02414070048428290600606c0905004857c290600600c090500480a418ca00606c090500480a4185380606c090340480a4180181b02414c9c0480a4180194b06c091380480a4180181b02414011eb8448180181b024140100c8
  | 8, 2, 11 => 0xa4187700606c091380480a40606c0900814100048078290600606c090501c82dc290601b024140100f80a40606c09050401040480a4180181b024147840480a4180181b025cf05004800029060062fc090500470002906006024142480470a4180181b62c09050048000290600606c091380470a418ca40606c090500480a41806c090504e0100f8544290181b024141000480a4180181b024150105880a4180181b02414664048
  | 8, 2, 12 => 0xa4180181b024147a00480a4189440606c091380480a4180181b024141700480a6280600606c090500480a41806c090504e070048000290601b024140100f70a4180181b024147980480600606c09050410104880a4180183f06c090500480a4180181b02414ca80480a41806d90024a40500480a4180181b024140101380a40606c0916814100048918290181b02414100048078290600606c09050588078290600606c09051d38
  | 8, 2, 13 => 0xa72b0600606c09050048000290601b02414070047a80290601b024140100f80a4180181b024143780480a4180181b024145a8048000290601b0241427c047544290603f06c090500480a4060481b024141000480a5530600606c090500480a55706006024141700480a4187701b024140100f80a4185400606c090500480a5d70600606c091380483241e0a4180181b024148000290600606c094e40470a4180181b02414004048
  | 8, 2, 14 => 0xa4187701b024140700480a41806c090500403eac80a40649c1b024141000480a6070600606c090500480a4180181b024140132d80a4180181b0241466c0480a4180181b024149240480a40606c03024140104884d0290600606c020500480a4180181b05031010208000780600606c0905004757c290600606c091380480a5370601b024140700480a4180181b0272c0500480a4180181b02415138048000290601b02414011027
  | 8, 2, 15 => 0x57c290601b024140100f80a40606c09050e71000480a41806c09050150100f80a4180181b0f8020500480a4180197f06c091380480a4180181b024151740480a4180d00606c09050048000c90a41806c090500470a4180181b024160500480a4180181b02414b60048078290600606c090504e80a40606c09050400109180a41801803024140340480a4061881b024141000480a41801b2e06c090500480a4180181b02554050918
  | 8, 3, 0 => 0x78290600606c091380480001e0a4180181b0241470a4180181b0240d02804800029060064d4090500470a4180181b0264f0500480a4187700606c090540480a4180181b02554010918750290600606c090500480a5570600606c7f0500480a5460600606c020500480002906006228090500470a40606c090521f1000480a4180181b0240d0105880600606c0900814104048cbc290600606c09050048000290600606c09054047
  | 8, 3, 1 => 0x1120600606c090500c70a4180181b024143e40480a41821c0606c090500480a4180181b02414012b180a5570604a06c0905004807829061dc0181b0241480a4180181b025550500480a4180181b0244e9400480a4180181b025540500480a4180181b024140304880a4180181b02414cc004857c290601b024140700480a4180181b024c11380480a41806c0905015070048310290600606c092500480a4185fc1b024140100f8
  | 8, 3, 2 => 0xa4180181b0241401209800029061dc06c0939c0470a4180181b02414ab40480000606c09050401040470614e0181b024141040480a5c60600606c090500480a4180181b024140102a80600649c1b024141040480a41806e27024140100f80a41806c09050c10100f80a4185fc1b024140700480a41806c090501c6140480a4180194b06c02050048078290601b024140100f80a4180181b02414013318000b70a41806c09050047
  | 8, 3, 3 => 0xa4180181b0240d328048998290600606c090500480a4180194b02414304048000290601b0244e0100f70a41806c09b58140700480a5b50600606c090500480795f0a4180181b024148370290181b024141000480a418018090505cc2c0480a4180181b02414010888078290601b024140700480a4180185b06c090500480a40606c0909c141000480a4180183906c090500480a41821c0606c090500f80a40606c09050400100f8
  | 8, 3, 4 => 0x290600600c02050047000290600606c095a80470a4180181b0245a050048000290600606c090040470a4180181b024141000480a4180181b024144b8048000290601b0244e0700470a4180181b0244e5a80480a4180183e0241417004807829060065fc1b0241483241e0a41806c09050048
  | 9, 0, 0 => 0xa4180181b024140105884d0290600606c090500480a4180181b024140700480a4180181b024140100f80a4180181b140090500480a5680600606c090500480a4180181b00c090500480a4180181b024140100c80a4180181b0241439c0480a4180181b02414010918000290181b024141000470a4185380606c090500480a4180192706c090500480002906006024141700470a5570600606c090500480a4180181206c09050048
  | 9, 0, 1 => 0x290601b024140700470a4180181b02414170048000290601b024140100f7000290600606c091380470a4180181b02414304048078290600606c090500480a4180197f06c09050048000290600600c0905004757c290600606c090500480a4180181b024140540480a4187700606c09050048000290600606c090500470a4180194b06c090500480a4180181b024141380480a5460600606c090500480a4180181b0f809050048
  | 9, 0, 2 => 0xa4180181b0245a0500480a4180181b024141000480a5c60600606c090500480a41821c0606c090500480a4180181b025540500480001e0a4180181b024147000290600606c090540470a4180d00606c09050048
  | 10, 0, 0 => 0x290600606c09050047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0x306800000036bf881c07f00fe01ffff03efb87fffffc0ffc1e3fe07fffffffffff80000001e000000fc00f87007e3300ee0000018e9bf00000000000000daf800701fc03f807f8000000
  | 0, 1 => 0xe03f807f00ff00000003c000001f801f0e00000000019b6c00daf81affffffc000000000000198077000000f7fff80000000c184000c180c46601dde38bcf1d37fcffffffc07e000000000
  | 0, 2 => 0x3c000000fcff01f7c3000e0000001808390000cdba000000dafea00019b7736de51b5fd75ffc0000000000000001c07f00000001ff03e00780000000003e1c01f0000003300001b5f034
  | 0, 3 => 0x1e007000fc00f871cfe000000000001ffffffc0000019b6c00daf8000fe03fc07f80003f0411e3c7800fcfcf871cfe3300000000018e98003ff01ddfffc000000007fe0003fff807fff03f
  | 0, 4 => 0x7800f3c701f703c60d001f801f0e31fc78000003f003e1c01ff01fc03f807fffdffbee000007f0000ff81f7c3300ee000001808390000cdba000000c0c6200f1e3c007e7e0000000
  | 0, 5 => 0xffc0007fff00fffe001ffffffffffff9283ffc60f1c00003f3e1073f0000000000006380f80ffc0007fff00c74c0003300ee0000000000003fffffe000003ffffe00c00000070007c2003f
  | 0, 6 => 0x3c000000fcf871cfe000000f001e78e9bfe400cdba030300dafeb8ffe0000000007fff0001e3c7800fc00f871cffff8000fe0001fffc0fb99fe221c7430e2c8030000003ffffffffffff
  | 0, 7 => 0xe03f800000fcff81f7c3c78f0000001f0e3903ff0001fffc03fe001f0cd9bfc000007bfffc0ffff999f3d3df9f251dc07f00fe01ffff03e0380fe01fc0003fe07df7fffffffff800000000
  | 0, 8 => 0xffc00000fc00fffe07e0c8011f03be78e67ee3fffffe000003e1c0000f0000007e00000000000336e8000000000000000000cdb7946d7c0d4000001fffffc00001f801fffc0007f8000fc0
  | 0, 9 => 0x18007078e0f3c741ff3ff992232486b9280a286601dc0383c31d37fc8cc03bbc7179e3a6fc0ffffffe6db00fffffebc07f00fe01ffff000f878f1e003f3f3e1c01fffe0003fff800000000
  | 0, 10 => 0xe67f88f8e2f338b20723c60d001f99060631d4000000000003e0001f0c00003c7079e3a0fb91e3c7800fcfcf871c803000e00000018e83f00000001830800daf818801e0000007e7c00e3e
  | 0, 11 => 0xffc0777ffff300000000000ccc185840c1b5c7ff3245ffffff25015ff0e1c3ff818183c7180003c007800ffff01f7c3000e001c1e180839e7ff0001fffc001830188cc03bbc71798000000
  | 0, 12 => 0x7fffffff00000fe3c78f001f9f9f0e0000000001fffffc0007ffffffffc07e7e0000000ffff80000000fffff01c00000fe0001ff000f86600000000031d37c00cc0003c710063a6039
  | 0, 13 => 0x306866dbc836bf8ebffffff000001fffc0006601dc0000031d30000cc03bb0616163a6ff1ffffff800000f871c81c07f00fe01fff0038fbff32447cf4f72501477fe0003fff806020039
  | 0, 14 => 0xe000007f00f3ff81f7c3f78fe01f9f9fefbffc6601dde38bcf01001c8f1e3c007e7e6020e40ffc0777fff00ffffffe000000fffe006d7c0ffff0001fffc031d301c8019b7736de50306d71
  | 0, 15 => 0x19807778e2f3c74c0723c78f00001f9f0e39f800cc019b6f28dafe9affffc03fffff800000000306800d8c836bf8ebfc07f0fff8060fe070799fe23fffffce2c81fffe03b8000007ffffc0
  | 1, 0 => 0xffffffffffffff81f7dff800001f801fffc003fffe01fffc00000000701ff77fedff800000000336e80000036be001c07f00ffb7fe000000380fe0003fc03fe07c0ffe0000000007ffff80
  | 1, 1 => 0xffffffe6dbca0000001c07f00fe01fe6d03403ff0001fffc03e1c01f8cc03bbc7179e020e79ffc0007fff0036be0003c60d001f991f0e31fffffffe6493ff2507e57ffffffc71798000000
  | 1, 2 => 0x3c6000c0fcf801cfe3000e001c1e18e83fe400cdbb9b6f28dafea00019b77061611b5fd7100336ee6dbca36be06a3c78f001f9f860631d400cdbb9b6f280000000cc03bbc710063a6ff9
  | 1, 3 => 0xe03f807f00ff3681a680066ddcc01946d7f5d06601dde38bcc1836b88000003fffff83c71bfe00cee99db35c93e597ffffff000001ff03e0066cdfe0000031d37e0733fffc38eff9c59fc6
  | 1, 4 => 0x6666dbc236bfaebcc80ee0e3be67167f1bfffffe0000031d37e0701fc03f807fe380fb8e1f0e919d8c931319ebff8000ffffe60000000660001e38bcf1d37dcffffffc000001b5f000
  | 1, 5 => 0x19807760c200c74dfe23300ee01c4018e9bf07fffffffffffcdaf81a800000336d800000000e03f807f00ffc701f003300ee0000018e9bfe40000019b6c001830188c1e3800707e7c20e7f
  | 1, 6 => 0x1fc07f80ff00ffffffe0078d001b1f9f0639fc0000019b6c00dafeba8c1e3800707e6020e790000007800f300000000066dd0000006d7f5006601dd830b0b1d37e00ff988b312651b60d34
  | 1, 7 => 0x1e3c0000fcfcf871c7fc07f00fe01fe6d000d3e6ffddff8bffff37ffffe0003fff800000fc000000066db00303006a000000f001e7fe03ef860000003800301001c8f0000007e006020039
  | 1, 8 => 0xe1c0007f0300078e0003300eef001e78e9bfe380fe01fc03ffe0001f7ffffffc7179ffffff900300066dbc836bf86a3c0000cdfe01fdfc0fc00c1a0036320c0c63af33fc44f9e9e9c5900e
  | 1, 9 => 0xffff80000000fffe0003300ee0000018e9bf0000cdba000000dafebaffffffffffffe3a6fc0e03f80000000ffbff0000000001b00060600d780fe01fc03ffffffff801e003c007fe380fb8
  | 1, 10 => 0x1fc07f80ff00ff81f7c3c78f0fe0607f0e390078c00003f323e1c61ff33fc4438e867ffffff1e0000000000f870001fffffffe01fe000000000fffe0003fcdaffe07fe0003c71007fff039
  | 1, 11 => 0x336ee600ca36bfa81ff8000fffe006d7c0d478f1e003f3f0c0c6207fffffff807fffffffee03f807fdbffffbff7e000000cc00006d000d06601dc0380031d37fc8cc03b8000000306d40
  | 1, 12 => 0x33006600ca3681a68000000fffffffffff006601ddfbefcfdffffe8cc03bbc710063a6039ffffff800000c041c81c00000fe01e600000006601dde003cf1d37e073ffc7ff8f879fdf186
  | 1, 13 => 0x6660c2c2c70dfe2007fff0000006d7ff0000cdbb9b6f28000638f3e1c7ff8f8183df18000336e99243536bfa95cc9900fffffe10000ff80fe01fc0003fe07c0701ff74000007fdffc0
  | 1, 14 => 0x3f8880000cffffffe0060d0cdb79060631d400fffffffffc0007ff8019b77061001b5fd711e000000fc00fefe07e0060d00000006063100660001e38bcf1d301cf000003fed807fdf03f
  | 1, 15 => 0x1980777fffffc74dffe3300ee0181818e9bfc478fdfa03f3f3e1c73f801e3400007e7c18e7e19b37ffefbfb0000000007ffffffe000003fffff0ffffffc0c1ff8e08019800000001b5fd00
  | 2, 0 => 0xfe3f807ffcfffff1f7e3c78f001f9f980839e400cdbb9b6f28c0c63a8000330000001b5fd40e03f80000000ff81f7c3f80ff01fe00000000380fe01fc00000000000fe03fffffff803f07f
  | 2, 1 => 0x66db0036be06a0f781ef03c1e7e78618780e1e03f00fe1c0dfffe00000007fffff00000336ee6dbcac940515ffffff01f801ffffffc0000019b6f08dafe9affe0003fff807c38000
  | 2, 2 => 0x306866dbc836be06a00000001b001f0600fc6001c1e003cf1d07fc7ff9b74c926564a0d4a00000066db00febe07ffffffffffffffffff007801c003f3c3e1c73f801fffc0007ffffffff
  | 2, 3 => 0xe03f807f00ff007e083ff8000fe0001fffc00380fe0000000000000070e1c3ff8181fc38e7f1e0f16e62736cece6143300eef1c5e6716401be10fc21f87c3030f3cff1ffc0000007ff8fc0
  | 2, 4 => 0xfffffffffffff871cfe000000f185e78e1bee780ffba000000dafea00cc03bbc71798306031e1c387ff0303078e37e0000000001ffffffffffffffe000000dafea07fe0003fff8064a003f
  | 2, 5 => 0xffcc9119243536bfaea0066ddcdb6006d7f5d47f01fe03fffc01f820801e34006c7e1818c751e000066ff0036be06bff87ff0ffe0001fc1047e01dde3fbcf1d37fc8fffc0007fff803ff81
  | 2, 6 => 0xffc07fffff00fffe0fe3f800001fe0000fc00478fffe03f3ffe1c7fffffffff36de57fffff5ffc0007fff00fffe57e0066ddcdb7846d7f5d7ff32446493ff250145001e003c007f8000000
  | 2, 7 => 0xffc0007ffff3fffff7e3300eef1c5e78e98003870e1ffc0c0c1a38807000003f80007fdf03effffffffffffc9405143300eef1c5858e9bfe400cdba036320dafeba8cc03bbc7179e3a6fb9
  | 2, 8 => 0xe03feee6dbcaffbffebfff8f0fffff9ffff9ff800001fc03cf1c07dc0019803300651b5fd3400336ee6dbca36bfaebc3870ffe06079f9ce2800cdff9b6fecdafffa801ffff36dff9b5fff5
  | 2, 9 => 0xffffff800000fffff81fc7ff0fff9ffffe3fffff33dde79bdf3d37fd8cc0088c1018e0a02881e3f7ee6fffefeffefe3000ecf1c5e78e9bfe7ffffbbfffffc00000070e1c3ff81ff83c7180
  | 2, 10 => 0xfffffffffffffffe07e0066ddffb7966d7f5d780ffbbff6ffcdafebaffffffffffff9b5fd75ffff807f00fffffff7dccff110000007164003fffffe03f3f3fffffff01ff77f807fffdfffe
  | 2, 11 => 0xffffffffff00ffffffe0066ddffb7fe6d7f5ff99fe221c7400e2c8030019b77f6dfdfbdfffdffc0007fff00303006a3c78f001f9f9f0e39fc66cdfffbefefdffffefffffff36de57ffffc0
  | 2, 12 => 0xffffffff00ffff81f7c3300eeffffe78e9bffc000199830b08dafeb88019b7430c841b5fd44e03f807f0000ff8007dffffff0001f800000006601dde38bcf1d37ff8019b7736de50306031
  | 2, 13 => 0x1980777efbfbc74dffbc07f00cc0195ff03ed3ff0e1ffffc0ffff8dff0e1c3ff8181fffffff1e3cf900fcfdf871dffff8000324801928002b80fe01fc03ffff37ffffffc03ffffffffffbf
  | 2, 14 => 0x336effffff36bfafe3366fff1c5e7effffe40001980000001836a00019b7406c001b5fd7518007000e0f0f841cffc00000fe01e7ff000f800cdbb980c08dafea00f1ffc007e7ffc38fff
  | 2, 15 => 0x1fbc7f78feffff7dffe0066ddcdb7946d7f5d478f1e003f3f3e1c63f8019b77061611b5fd40e67f88871d0c38b207fff8000000001fffc0f878fffe03f3ffe1c73fffffffffffff8000000
  | 3, 0 => 0xf9bff7000000ffcdf803ff8ff01fff9f0ff9fc7801e003f00001c020f33ff773efe71f5fd7700330886190830b20083c78000001f9f0e38f87f01fe03fc0000f820800000336de50000035
  | 3, 1 => 0x1e3f7ee6fffe00000003f7eff000001fffff006601dde38bcf1d36bcffffffffffff9818c7519bffff8e2ffc74dff20000ee0001e60003f007f01fe03fc0001ffe0f0e1c3ff818183c7180
  | 3, 2 => 0xfff36effffcaffffafe3c78f001f9f9f0e39ff800001fc00000000007ffffff061617fffff100006678c2f3c70dff3fffffffffffffffc003ffffdc000003ffffe07fffffffffffe3a6ff9
  | 3, 3 => 0xffc0007fff00fffe07fff80eeffffe7fffc0fffffffffffff00000007fe040bfff80ffff0bf1fffff80ffff007ff83f387efffc7e78f9ffe406001de0080c1c30c070e1c3ff81819fdf186
  | 3, 4 => 0x336ee6dbca303006a0066ddcdb7940c1b503ff32440000032501400cc03bbc71798306d4000336e800000060da81c07f00fe01fe0003e00000000000003fffffff33fc4438e861c59fc6
  | 3, 5 => 0x1e3c7878fcffff71ffe3f00eef1fde7fefbffffffffe000003ffffc00cd9bff36de57bffff5198077780203c74df80007fff01fffe0003f07ff00019bfc03fff81ffff9b74000007fffd40
  | 3, 6 => 0xfffc787ffffcf871cfe0078f00001f80003903ff0001fffffffff81ffffe3c007e7e7fffe7f0000007fff00000007e0066ddcd85946d7f5d7fff1e1fffff0000000701fc03f807fffc0fbe
  | 3, 7 => 0x1980770000f0c74dff1c381023200020200203ffffffffffff01073c8fe03fc07f8064bf2cb0000007fffff00000723c78f001f9e1f0e39fc78fdfa000003fbffa0701ff77fedffffc0fbe
  | 3, 8 => 0x1e0c1000fc34f87047fff80eeffffe7fffffffff01ddffffcf1d37fc801fffc0007f8000fc01fbc7f000000ff7df81ff80223248639280a2878f1e003f3f3ffffff8000000000007c38e7f
  | 3, 9 => 0xffffffffffffc701f70006611cdb6106d7c0d47801e003f003e1c03f801fffc0007f8000000ffc000000000c9400003c7efd01f9f9fdffdffe6ffddfc03ffff37ff7fe1cbff938183e7180
  | 3, 10 => 0xffcc917fff35fffe57fffffff0ffe1871fc11f870e1ffc0c0c1e38000019b7736de57ffffff00000000000036bfaea0000cccdb6006d7f5d478000003f003e1c73fffe0003fff807ff803f
  | 3, 11 => 0xe67f88871d0c383000c3300eeffc5ff8e9bffc00cdba036320c0c63af01ff77fedffffdffff19807778e2f3c741ff20000ff000001ffffffc00fc01f803fffe07df0ffe3fc07ffe7c38e7f
  | 3, 12 => 0x19807700e0f0c74df8000000000000000fc107fffffe000003fffffffffffff37fff00000000033000000003681a003300e0f1c5e78e9bfe7fffffffffffcdafea00019b7406d801b5fd41
  | 3, 13 => 0xe03f807f00ff0601a6000192200006a0000a0078f1a003f3f3e1c73f8fe008bfffff802003f0000007fffff0000001ffe6ddfffe01ffff5fc6601dde38bcf1d37fcffffffffffff9b40d34
  | 3, 14 => 0x19807778e2f3c74dff3ffffff32486bfffff2800ffba0003fc0007e07ffe3c3ffffe7fff03fffcc9119ff35c940517ffffff0e3a19fffff1bff32446400d7250145001fffffffff9b5ffff
  | 3, 15 => 0xe03f807f00ffff81f7c3000e0f1c1e780839e46601dde38bcf1937bcfffe3f8000007ffffc0fffffff800f3ffffff1c3800efe06060f1c603810e021c04000208000000003fffffe4a02bf
  | 4, 0 => 0xfffff81fff8f0000001ffff90078f1e0000003e1c73f0fdfbfff7fff80000001fc07fffff03007e083ff8000ffb601fffc0fc000001fffffc00001ff33fc443ff861c59007
  | 4, 1 => 0x1e3c7f00fcfff871ffe3300eec001858e9bfc000cd999b6f28dafeba8fe03fc07f8003ff1c11e000000fc00303006bff8000fffe07fffc0ffff32446490d4000000701ff77f807f8000000
  | 4, 2 => 0xffc0007fff00fffe06bffffffffffff8e980e478f1e19bfff3fbff3f8f0030007e607c38c7f00336efedbfb36bfaea00060dcdb6046d7c4d7fffffe0003f3ffffff0f1e3c00007e7c38e40
  | 4, 3 => 0xffffffffffff0001f81fffff0000001fffff03ff0001fffc03fdf01fffe03b8000007fff00000336e800000f7bff803cf8f101fbf9f0e79fc6601dde3ffcf1d37fc80000000000064a028a
  | 4, 4 => 0xf9bff77fe2ffc74dff3c07f00fe01fff0038006601dde38bcf1c37fcf01fc03f807fffe0fbe003f7e8000fe0001e81ff8000fffe01fffc0ff80fe01fc03f3fe07df001fc44000060000000
  | 4, 5 => 0x1f807f00fe00007c0820066ddcdb6006d7f50380fe01e003fffe07df7f1ffc3ffe7ffc38e7f003fff8000ff38b3f8df30000fff601fffc0fc0001bb9b6c00daf83affe0333fffe17fffd7f
  | 4, 6 => 0xffc0007fff00fffe073fffffffffe01fffff0000cfbf9b6f2cdafefa8cc03b800079e3a6fc0ffff9999243dc940515ccff000e3a18716401b80fe01fc03ffffffdf8000003ffff9800003f
  | 4, 7 => 0xfe3ff87f00fffff1ffc3300eec185840c1b5c7e6fffe000003ffffe0733fc47f8effffd9fbee03f8007000c388000dc39f2ffe066e0f1ce0078c1a003f323e1c01f801fffc0007f8000d40
  | 4, 8 => 0x667800f3c70dff1ffffff0001fffffff03e601ddff8bcfff37ff8019b7736de51b5fd711e3c7800fc00f87007fc07f00fe01ffef03ef3ff0045fffc03fff81f8000000000001c59006
  | 4, 9 => 0xffffffe6dbca36bfaebffff11fffe19fffc0ff9900001c7400e2c803701fc03f807fffdffff1e3c0000fc00f871c7fff992232486b9f9ce2800fe000003fc0007c00019b7406c641b5fd40
  | 4, 10 => 0x336e8000ca36bfa803c78f001f9f9f0e38ffff0001fffc03ffffff8cc03b8070786020e79ffff807ffffffffe07fff992232486b8280a23fffe45fc93ffff07df7006400c801ae48028a
  | 4, 11 => 0x7fc07f00fe01fe0f0060078f1e00363f3e1c73ffffffffffffffc38e4019807778e2f3c041c81c07ffffe01ffff03ffb800e1bfc0c0c1e38c00019b7736de51b5f000
  | 4, 12 => 0xe03f807f00ff388000dff992232486bffffffc00cdbb9b6f28dafffa8cc03ffc7179e3a6ff919b37ffefbfbc74dff23300eefdf7e78e9bfe400cdbbfbefecdafebef01fc03f807fffc0d3e
  | 4, 13 => 0xffcc91192400c94051400070f0000060000600000000000003feffff8f1e00007e7e7c3803ffffffffffffff87007e0066ffcdb7946d7f5d7870e01fc0c0c1e38c07fffffc07e7e7ffffc0
  | 4, 14 => 0xe03f807f00ffffffffdf07fe0ffc1ffff83ffc00cc019b6f28daf81a801e00006c7e7c18e3fe03f807f00ffff01f7c000000fffffe6d7c0fffffffffffffc000000ffffffff80007fffffe
  | 4, 15 => 0xfffe07e3300eef1fdff8e9bfff80fe01fc03fffecfdf7f1fff7fffff80000001e3f7ee6fffe36bfaea3f78fef1fdff8e9bfe7ff000003f003e1c01ff019803f807dffc0fbe
  | 5, 0 => 0x306866db0036bf8ea0000c0f181e78e03fe7fffe01fc03fc0000007fffffffff807fff03fffffffffffff000007fffffffffff94000000380fe01fc03fffe00007ffffbbfffff8000000
  | 5, 1 => 0x1e307800fcf8f871cfe3c78e001f9f9f0e39ffff0001fffc03fef81f8019b7736de51b5fd7500336ee6dbca36bfa6bff8000fffe01fffc6fc78f1e003f3f00006388f1e3c007e7e7c79e7f
  | 5, 2 => 0x1e3c7800fcfcf971dfffffffffffffe0000003ff0001fffc03dff81e8f1e3c007e7ffc38e7fffc0007fff00fffe07ffffffff1c401fffffe7ff32446490d72507e5701ff43fec7fffd8fff
  | 5, 3 => 0xe183877f0203078c3003f8022004801ffffffc00ffff9b6ffcdafeba8019b77300001b5fd74e03f807f00ffc9005140060dccdb7946d7f5d478cdbb9bff2bfbfebf801fc47fffff800003f
  | 5, 4 => 0xe03f800000fc00000003f80ff01f80000fc104000001fffffc00001f8019b77fffe51b5fd7f064008801d000032001c07f00fe01ffff03ee000cdbb9b6f28dac6baffffffff807ffffffc0
  | 5, 5 => 0x336ee6fffe36bfafe0000ff0000000000103ff33fe67fcd725f96580198033006500000001980777fe3f3c74dff3ffe600ffff95ffff4fc000000036000daf81affffffc070787fffff9
  | 5, 6 => 0x336ee6dbca3681a68000000000001ff03ef86601ddffffff1d37fcf01fc03f807fffc0ffefffff87fffff0000001fffffffffffe00fc1047ef1fde3fbfc0000007fffffc000007bfffc0
  | 5, 7 => 0xffffff800000fff1f800066ddcdb7fe6d7f5d780fe23fc03fffe07df0019b7736de51f5fd770000007fffff38b207e3300eef1c5e78e9b9e460f0000383f3e1071fffffffffffff8020000
  | 5, 8 => 0xffcc91182031c9405103f80ff01fe0000fc007ffffffe3fbfc000000701fc03f80657fc0fbee67f88ff1f0f38b200dff992232486b9280a0387fffe6403fc0407e0001834006c647c18c7f
  | 5, 9 => 0xe03f807f00ffff81f7dc07f00fe01ff80038e07f01fe03fc0001f8208fe03fc07f800026041e67f8886190838b2009ffffffffffffff03e007f01dde39bcf1d37fcffffffffffff8000000
  | 5, 10 => 0xe67f88871d0c00000003fe6ffcdff946dff5d40001ba036c0000f820f03fc07f80ffffc1fbe000000000000ffffffe3f80220048000080003870e1ffffc0c1e38c08000000000007ffffbf
  | 5, 11 => 0x19807078e2f0c74dcf23c78f001b191f0e39d780cdbbff6f2bfefebf8f1fbf736de57f7ff750030000000c830018680066ddcdb7946c7b5d40000000003fc0000007fffffffffff9c59006
  | 5, 12 => 0xffbfff7ffefffffdffe007fff0000000003f0066f1dde38bfffd37ff8c183c007c7c7838e7d1fc07f800000007e080000000f1c5e600000e478f1e003f3f3e0071f0cd9bbbf717dfbe6ffd
  | 5, 13 => 0xfffff77fffffffffffe3f78fef1fdfff0e39fc6601dde38bcfffffff8000000000000000fc0fffffffefbfbffffffa0000000000018e9bfe400cdba0003280006a00000333061610000000
  | 5, 14 => 0xffffffff0303fffff8003800f000600001c00000fdbb9b6ffbfaffbf8f1e3f307f7f7f3ef7fe1ff87ff03ffff8ff7c00000032486a000002bff3e5ffc9cdf3f39c57cdffbbff17f8000000
  | 5, 15 => 0xfffffffffffff7ffffbff80eef1c5e7fffffe460cdfb9befebdbffbe8019b4336c651b58d751f800078fe00ff7c07ffff800fffff9ffff8ffffffffe38bcf1d37fcf0e1c3c0000003c7180
  | 6, 0 => 0x1fbc7878fefcff7dcfe0060dcc1b5946c7b5d4000c1b980c081a38807ffffffc7179fffffc0fffcf919fcfdf971dffffffddffffffffffffc0000001c74300000037fffffffffffffffd7f
  | 6, 1 => 0x3c000000fc0000000330000fdf601effc0f7ffffffff8bffffffffff1ffc3ffe7fffc0fbee003807f00030780301f37ffffff7ffffffffc000001e000031c001c00000000000003c7180
  | 6, 2 => 0xe03c007f00fcff81c7c3f80fff1ffe78efffe7ffffffffffffffffffffffffffffffffffffee00000000000ff800003f7efffdffffffffffc66cdfffbefecdafebaff1e3c3ffe7e7ff8e7f
  | 6, 3 => 0xe1c387ff03030000001fff8f0fffe01ffff9ff80ff99ff0bfffe37ff8019803f007dfbc0fbcfffffffffff3fffffffffff00ffffffff03efbffffffffff2bfffffffff9b7736de57fffd75
  | 6, 4 => 0x1e0c10002434c840415ffffffffffffffffffc000180030300000638ffe0383ffff87fffe7fffffffffffffff7dfffffffffcdfffdffffffffffffffffffffefffffffe3fbffffffffffff
  | 6, 5 => 0xffffffffffffffffffe3c7efdcdfffdf0e39fc78f1e00000000000000000000000786000e38ffffffffffffffffcfffffffffffffe0c1b5c7e6fe01ff8bffff37dfffffffffffffffe6fff
  | 6, 6 => 0x6001c00383c0000000000000007e7e000003f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2af26cc4938076ff8a3ea7f66fed9ffff03ef9875edf500e8c162dc07fffffffffffd6d5bae9e28482bfc5cfa748feb32beea10547aebbf44ab8933124c01dbfa28ffffffffffffd6d5bae
  | 0, 1 => 0xf53fb37f6cffad8175d3c509057f8b9f4e91fcab89339b6d21dbfa3affffffea49d1d6d5b807bf7ffd493a3f7fffa2110088c18480acb91c56657dde38bcf5d77fcffffffffffffd6d5bae
  | 0, 2 => 0xd53db37b6cffff01f7c3028e0010141a4ab944abcdbb124e09dbfea89579b7736de53b7fd75ffea4cd49300adaa001ea7f66a80147ff03e4278a120aff173e9d23f957126736da43b7f475
  | 0, 3 => 0x9e3c782bfcfcfa75cfe000000000000a4a9144ab89339b6d21dbfa3a856026404980003f0419e3c782bfcfcfa75cfeb30088a10401aeb9147fffffffffffeb6add77ff5267fffae7fff47f
  | 0, 4 => 0x5115b37860f3d701f713c70d057f9b9f4eb1fefba933bffd73fbfa3fffffffffffffffffffff53fb37f6cffff81f7cb32beea10547aebbf44abcdbb124e09dbfea8cf1e3c15fe7e5410a2e
  | 0, 5 => 0xffea4cffff5cfffe8ffaa3b6676d9ff1202eba70f1c0afb3f3e9573fa88ad9a80051eb80f90ffea4cffff5cfffe8feb32beea105470a12e03ffffff524e8fffffe8ce142015f62e7d2a47f
  | 0, 6 => 0x943c302b6cfcfa55cfea22b66f0c1e7aeabfe4abcdbb934f09dbfeb8fff5266a49807fff4519e3c782bfcfcfa75cffffd499fffeb9fffd1fe99a8221c7430a2880300000015b62e292a47f
  | 0, 7 => 0xf53fb37f6cffff81f7d3c78f0012141f4eb947ffa933fffd73feaa1f3dfbffea49d1fbfffd1f76e999f3d3da9a251dea7f66fed9ffff03efbd4fecdfdb3fffe07df7fffffffffffd6d5bae
  | 0, 8 => 0xffea4cffff5cfffe8fea6ab77f0e3e7ae47ee3ffffff524e8fffffe8cf142415fe2e541002e2af36ec4938224ab20055c499cdb690edfd1d4000000adb170000017000ad98000518000b80
  | 0, 9 => 0x5915f378e0f3d755ff3aa192232486b1200a296657dde38bcf5d77fcaccafbbc7179ebaeff9fffffff6dbebfffffebea7f66fed9ffff03efa78f1e0aff3f3e9d73ffff5267fffae56d502e
  | 0, 10 => 0xa66a08ac715028a20513c70d057f9b9f4eb1fe50a000adb173e8021f2c8af9bc7079ebaaff99e3c782bfcfcfa75cfeb22be6a10147aeabf44ab8933934d01dbfa38ca1e1815b67e7d00e3e
  | 0, 11 => 0xffffffffffffadab75c1122ccc18584acbb5c7543244edb1f624015730e1c3ea018182c5180d53db37b6cffff01f7c3028e051c1e1a4ab9e7ffa933fffd73fffa3faccafbbc7179c284ba8
  | 0, 12 => 0x2b6c5c000005d3c78f057f9f9f4eb9fc000000adb1700000177fffffffffffd6d5baeffffffd493a3fffffa3ea5400fed8b9ff010f96657dd420a8f5d77e8acc0223c71286bae479
  | 0, 13 => 0x2af26ce6dbc876ff8ebffffffa92747fffff456657dd420a8f5d77e8accafbb86171ebaeff1ffffffd493a3fffffa3ea7f66fed9ffff03efb5432446cb0f62401477ff5267fffae7fff47f
  | 0, 14 => 0xf53fb37f6cffff81f7dbf7bfef7fdfffefbffd6657dde38bcf5d77fccf1e3c15fe7e7d3ae7fffffffffffffffffffe55c499dffeb8edfd1ffffa933fffd73fffa3f9579b7736de53b7fd75
  | 0, 15 => 0x5995f778e2f3d75dff33c78f057f9f9f4eb9fcabcdbb9b6f29dbfebaffffffffffffd6d5bae2af26ce6dbc876ff8ead60796a920060be870699a822bdf570a288177fffffea49d1fffffd1
  | 1, 0 => 0xffffffffffffffabf7dffd499fffeb9fffd1fffffffffffffeb6add77fffffffffffd6d5bae2af36ec4938276ffaa3ffffffffffff5b56ebbd4fecd50028ffe07c87fffffea49d1fffffd1
  | 1, 1 => 0xfffffff6dbebadab749ea7f66fed9ffff03efbffa933fffd73fffa3faccafbbc7179ebaeff9ffea4cffff5cfffe8ff3c70d057f9b9f4eb1ff5476cc6492de2405c57ffffffe79f9d6d5ba8
  | 1, 2 => 0x9c3c702becfcfa55cfeb22be6f1c1e7aeabfe4abcdbb9b6f29dbfeba9579b77269e13b7fd712af36ee6dbca76ffaeb3c78f057f9f9f4eb9fcabcdbb9b6f2892ac922ccafbbc7179ebaeff9
  | 1, 3 => 0xf53fb37f6cffff81f7c55e6ddcdb794edff5d56657dde38bcf5d77fc80000015b62e000002edfccdd99b735897e597ffffffa92747ff57e41efdfff524e8fdfffe8d33fddc38ed79451b86
  | 1, 4 => 0x2af36ee6dbca76ffaeb4cff770e3b5e5146e1bffffff524e8fffffe8fa9fd9bfb67fffc0fbe4b30e932d8c973759ebffffffffffff5b56eb96657dde38bcf5d77fcffffffea49d1fffffd1
  | 1, 5 => 0x5995f770c2e3d75dfe2b32beea10547aebbf47ffffffffffffffffff957126736da41255024f53fb37f6cffff81f7cb32beea10547aebbf44ab89339b6d21dbfa3ace1e3815f67e7d2ae7f
  | 1, 6 => 0xac04c809300527e8a33c78f057f9f9f4eb9fcab89339b6d21dbfa3ace1e3815f67e7d2ae7f5115b37860f38501750f7efffa92747effff456657ddc30b8f5d77f89019913324653b40d34
  | 1, 7 => 0x9e3c782bfcfcfa75cffea7f66fed9ffff03efbf6ffddffbbffff77fffff5267fffae56d502e2ae24ce6db4876fe8ebaa7b66f6d9fffe03ef8600100a3814349523ccf142415fe2e7d3a47f
  | 1, 8 => 0x61c204d40300058a000b32beef1c5e7aebbfe7d4fecdfdb3fffe07df7ffffffe79f9ffffff92af26ce6dbc876ff8eb7dd499dffeb9fdfd1fc28c1a08b6321c9d63ad33504479e8e145100e
  | 1, 9 => 0xffffffd493a3fffffa2f7efffa92747effff44abcdbb124e09dbfea8fffffffffffffffffffffffffd493a3fffffa214409045b090e4e91d7d4fecdfdb3ffff57ffea9ed9bdb67fff80fbe
  | 1, 10 => 0xac04c809300522a8213c78f0012141f4eb94678e1a0aff373e9d63fd33504438e863d7b4579e2848009000fa748a3ffffffffffff5b56eb8abdfff124e8ddbffe8fff5267e79a87fff479
  | 1, 11 => 0x2af36ee6dbca76ffaebffd499fffeb9fffd1fe78f1e0aff3f3e9d73ffffffffffffffffffffffffffffffffffffffe404400cc9090ed010d16657dde38bcf5d77fcaccafba84151ebaefd1
  | 1, 12 => 0x2033226648ca7681a6800000056d8b8a4a91fdefdffffbefefdffffeaccafbbc7179ebaeff9ffffffd493a3fffffa3ea7f66fed9ff5b02eb96657dde38bcf5d77fcf3f5c7eb8f8796d5186
  | 1, 13 => 0x5995f770c2e3d75dfe255efff892746edfff44abcdbb9b6f29dbfebab1e1c7ea098182d51802af36ecdb79676ffab708100056d8b810000bbd4fecdfdb3fffe07df7fffffea49d1fffffd1
  | 1, 14 => 0x52548a255e4d9cdb790edff1d40056ccadb3fc0005d71579b77269e13b7fd71beea4cefff5cfefe8fe1460d0012100e4eb1456657dde38bcf5d77fcfff5267fffae7fff47f
  | 1, 15 => 0x5995f77beeffd75dffeb32beee185c7aebbfc6fbfdfbbffffbfbffbfcf1e3c15fe7e7d3ae7f7bf7fffefbfba5ab758002b6656d9fe0002eb9af0f3f524c0c17f8e09579b76249c13b7fd51
  | 2, 0 => 0xff3ffb7ffcfffff5fff3c78f057f9f9f4eb9fcabcdbb9b6f29dbfeba9579b76249c13b7fd51f53fb37f6cffff81f7c1580990126000054003d4fecdfdb3feb605d705602655ffae003f06f
  | 2, 1 => 0xbeea4cefff5cfefe8ff8f531ea63c1e5a5061a78a72caff17fe9d2fffff5266a49807fff4512af36ee6dbca24ab249ffffffffffffffffffcabcdbb9b6f29dbfebafff5267fffae7fff47f
  | 2, 2 => 0x2af26ce6dbc876ff8eb3c509057f8b9f4e91fd6457cde383cf5d57fcea8c910c924b448090abeea4cefff5cfefe8ffffffffffffffffffffe78f1e0aff3f3e9d73f800ad9800051a92afd1
  | 2, 3 => 0xf53fb37f6cffadd57dfffd499fffeb9fffd1ffd4fecd50028eb605c030e1c3ea0181abef5d1b4cf16cd27368c8a614b32beef1c5e70a12ea0e159c2b387c34b5f3cff9ffdaa4851fffafd1
  | 2, 4 => 0xffffffffffffffffffeb32beef1c5e7aebbfe7ffffff524e8fffffe8accafbbc7179ebaeff961c387d40303058a300000000000000a4a9147ffffff524e8fffffe8ea84001db62e448002e
  | 2, 5 => 0xd50c91192435db54db655e6ddcdb794edff5d42b0132024c0001f820cf1e3c15fe7e7d3ae7fbeea4cefff5cfefe8fe55849909260001fc1077ef7fdeffbfffdf7ff856affc049d1803fbc1
  | 2, 6 => 0xffea4cffff5cfffe8fe15809901260000fc10678f7ecaff3ffe9d7fffffffffb6df5ffffff5ffea4cffff5cfffe8fe55e6ddcdb794edff5d75432446490d62401456a9ed9bdb67fd680bae
  | 2, 7 => 0xffffffffffffffffffeb32beef1c5e7aebbfe5870e1f500c0c1628c07ff5267fffae7fff47fffffffffffffadab75cb32beef1c5e7aebbfe4abcdbb9b6f29dbfebaaccafbbc7179ebaeff9
  | 2, 8 => 0xfffffff6dbebfffffebfffcf9fffff9ffff9ffd4fecdfdb3fffe07df1579b7736de53b7fd752af36ee6dbca76ffaeac3870fa806060b14600abdfff9b6faddbfffa957bfff36df5bb7fff5
  | 2, 9 => 0xffffffd493a3fffffa3fe7ff6fff9ffffebfff7677dde79bdf7d77fda882488c1018c080288beff7eeffffefeffefeb32beef1c5e7aebbfe7fffffffffffeb6add730e1c3ea018182c5180
  | 2, 10 => 0xffffffffffffffffffe55e6ddcdb794edff5d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff4cd4110822005144003fffffffffffffffffffffffffffffffffffff
  | 2, 11 => 0xffffffffffffffffffe55e6dddfffbcedff5fe99a8221c7430a288033dfbffff7dfdfbffffdffea4cffff5cfffe8ff3c78f057f9f9f4eb9fdefdffffbefefdffffefffffffb6df5ffffff5
  | 2, 12 => 0xffffffffffffffabf7cb32beef7ddffaebbffcabcdbb934f09dbfeb89579b7634dc53b7fd55f53fb37f6cffff81f7dffffffffffff5b56eb96657dde38bcf5d77fc9579b7736de53b7fd75
  | 2, 13 => 0x5995f77aeafbd75dffbea7f66ec91d7ff03ed3ffaf3ffffd7ffffaffb0e1c3ea0181abef5d19e3cf92bfcfdfa75dffaa1000324829120002bd4fecdfdb3ffff57fffffffffffffffffffff
  | 2, 14 => 0x2af36eefffde76ffafef7effff9e7e7effffe4224599020a095976a89579b7736de53b7fd759c3c702becfcfa55cffea7f66fed9ffff03ef8abcdbb124e09dbfea8cf1efd95fe7ffd3afff
  | 2, 15 => 0xdfbdff7bfeffff7dffe55e6ddcdb794edff5d678f1e0aff3f3e9d73f9579b77269e13b7fd71a66a08871d0c28a200dffd499fffeb9fffd1fe78f7ecaff3ffe9d7ffffffffffffffd6d5bae
  | 3, 0 => 0xfdbff75482a3ffddfa33df8f957fff9f4ff9fc28012002400001d020d77db773efe73f7fd7722620886190820a20093c78f057f9f9f4eb9fc2b0132024c0001f8208000001124240000024
  | 3, 1 => 0xbeff7eeffffeacab65dffffffa92747fffff456657dde38bcf5d77fcfffffffffffffffffff5995f778e2f3d75dff2002b660001460002e002b0132024c0001f820b0e1c3ea018182c5180
  | 3, 2 => 0xfffb6effffdeffffaff3c78f057f9f9f4eb9ffd4a801fdb172b600177ffffffa69f1ffffff15995f778e2f3d75dff3fffffffffffffffffffffffff524e8fffffe8fffffffffffffffffff
  | 3, 3 => 0xffea4cffff5cfffe8ffffffffffffffffffffffffffffffffeb6add77ff566ffffaeffff4ff0ad5ff8093a3007f782f3afeff9c7e7afbffe506061d40080c1420c030e1c3ea018182c5180
  | 3, 4 => 0x2af36ee6dbca76ffaea55e6ddcdb794edff5d75432444000862401402ccafbbc7179ebaeff92af36ec4938276ffaa3ea7f66fed9ff5b02eb8000000000001495228d33504438e861451006
  | 3, 5 => 0xdf3dfb7bfcffff75fffbf7bfef7fdfffefbfffffffff524e8fffffe8bdfbfffb6df5fbffff55995f75082a3d75dfa2002b660001460002e03ffa933fffd73fffa3ffffdb76a49c17fffd51
  | 3, 6 => 0xfffe7cfffffcffffcfe0028600001400002803ffa933fffd73fffa3fffff3e7ffffe7fffe7f0000002b6c5c000005c55e6ddcdb794edff5d7fff9f3fffff2b6ad177a9fd9bfb67fffc0fbe
  | 3, 7 => 0x5995f778e2f3d75dff28201022000020200203ffffffffffffffffff856026404980003f0410000002b6c5c000005d3c78f057f9f9f4eb9fefbfdfb124e8bfbffa8ffffffffffffffd5fbe
  | 3, 8 => 0x9e2c582bfc7cfa74cfffffffffffffffffffffffffffffffffffffff800ad98000518000b80dfbdff5092a3ff7dfa3aa192232486b1200a2a78f1e0aff3f3e9d73f800000000000292a451
  | 3, 9 => 0xffffffffffffffabf7c55c499cdb690edfd1d678a120aff173e9d23f800ad98000518000b80d5080010000089000017dfefddffffdfdffdfff6ffddffbbffff77ffb0e1c3ea018182c5180
  | 3, 10 => 0xffeeddffff7dfffedff5dd4990f3e1851fc11d870e1f500c0c1628c01579b7736de53b7fd7500000000000052548a255e6ddcdb794edff5d678a120aff173e9d23ffff5267fffae7fff47f
  | 3, 11 => 0xa66a08871d0c28a200cb32beef7ddffaebbffcabcdbb9b6f29dbfebafffffffffffffffffff5995f778e2f3d75dff2000000000000a4a9147d4fecdfdb3fffe07df4f7e3e55fffe7d3fe7f
  | 3, 12 => 0x5995f778e2f3d75dff200000000000000a8107ffffff524e8fffffe8ffffffffffffd6d5bae2033224400827681a20b32beef1c5e7aebbfe7ffffffffffffffffff9579b76249c13b7fd51
  | 3, 13 => 0xf53fb37f6cffff81f7c0009220000420000a0278f1e0aff3f3e9d73f80000015b62e000002e0000002b6c5c000005dfff6ddffffbdffff5fd6657dde38bcf5d77fcffffffffffffffd5fbe
  | 3, 14 => 0x5995f778e2f3d75dff3ffffffbb6f6ffffff6c0056cc00028c0005c07fff3e7ffffe7fffe7fd50c911924358900515ffffffaf3f5ffffff5f5432446490d6240145157bfff7ffffbb7ffff
  | 3, 15 => 0xf53fb37f6cffff81f7cb22be6f1c1e7aeabfe56657dde38bcf5d77fcffffffea49d1fffffd1fffffffcf3f3ffffff2c3870fa806060b1460081080210040002080000000015b62e000002e
  | 4, 0 => 0x52548a3fffcf9a92741ffff94678f1e0aff3f3e9d73fffffffffffffd6d5bae0ac04c809300007e083ffd499fffeb9fffd1fc000000adb170000017533504438e861451006
  | 4, 1 => 0x9e3dfb2bfcfffa75ffeb32beee185c7aebbfc4abcdbb9b6f29dbfeba856026404980003f0419e28482bfc5cfa748ffffd499fffeb9fffd1ff5432446490d62401457fffffffffffd6d5bae
  | 4, 2 => 0xffea4cffff5cfffe8ffffffffffffffffffffefbf9f3bffff3fbff3fcf1c3415fe6e7d3ac7f7bf7fffefbfbf7ffffa55c69dcdb694edfd5d7ffffffffffffffffffcf1e3c15fe7e7d3ae7f
  | 4, 3 => 0xffffffffffffadab75dffffffa92747fffff47ffa933fffd73fffa3fffffffea49d1fffffd17bf7ffd493a3f7fffa33cf8f157fbf9f4ef9fd6657dde38bcf5d77fc8000000000000000000
  | 4, 4 => 0xfdbff77feeffffddfffea7f66fed9ffff03ef96657dde38bcf5d77fcfa9fd9bfb67fffc0fbe0015320000a20001601ffd499fffeb9fffd1ffd4fecdfdb3fffe07df0000000000000000000
  | 4, 5 => 0xa804c009200007c08255e6ddcdb794edff5d7d4fecdfdb3fffe07df7f9ffdbffe7ffffafff0015b30000a30001701ffd499fffeb9fffd1fcab89339b6d21dbfa3afffdb77fffef7fffd7f
  | 4, 6 => 0xffea4cffff5cfffe8ffffffffffffffffffffcabcfbf9b6f2ddbfefaaccafba84151ebaefd1d50c9119243589005154cd4110e3a18514401bd4fecdfdb3ffff57ff80000015b62e000002e
  | 4, 7 => 0xff3ffb7ffcfffff5ffeb32beee185c7aebbfc7ffffff524e8fffffe8fbbfddffbeffffd1fbea42a00070c0c288000cc38f2fa806460b14e0278e1a0aff373e9d63f800ad98000518000b80
  | 4, 8 => 0x5995f778e2f3d75dff3ffffffa92747fffff47f6ffddffbbffff77ff9579b7736de53b7fd759e3c782bfcfcfa75cffea7f66fed9ffff03efbffa933fffd73fffa3f8000000000000000000
  | 4, 9 => 0xfffffff6dbebfffffebffd499fffeb9fffd1fe99a8221c7430a288037a9fd9bfb67fffeafff9e3c782bfcfcfa75cffaa192232486b1200a280056cc00028c0005c01579b7736de53b7fd75
  | 4, 10 => 0x2af36ec4938276ffaa33c78f057f9f9f4eb9ffffa933fffd73fffa3faccafbbc7179ebaeff9fffffffffffffffffffaa192232486b1200a2bd4fecdfdb3fffe07df6a86488c921ac48028a
  | 4, 11 => 0x1ea7f66fed9ff5b02eba78f1e0aff3f3e9d73ffffffffffffffffffff5995f778e2f3d75dff3ea7f66fed9ffff03ef9870e1f500c0c1628c01579b7736de53b7fd75
  | 4, 12 => 0xf53fb37f6cffad8175daa192232486bb6a9b6cabcdbb9b6f29dbfebaaccafbbc7179ebaeff97bf7fffefbfbf7ffffaf7effffdf7f7efffff4abcdbbbbef69dbfebefa9fd9bfb67fffc0fbe
  | 4, 13 => 0xd50c9119243589005140003060000060000600000000000001495228cf1e3c15fe7e7d3ae7fffffffffffffffffffe55e6ddcdb794edff5d5870e1f500c0c1628c07ffffffffffffffffff
  | 4, 14 => 0xf53fb37f6cffffd5ffffa7fe6ffd9ffffabffcabcdbb9b6f29dbfebacf1e3c15fe7e7d3ae7ff53fb37f6cffff81f7c55c499dffeb8edfd1fffffffffffffeb6add77ffffffffffffffffff
  | 4, 15 => 0x52548a2b32beef7ddffaebbfffd4fecdfdb3fffe07df7fffffffffffd6d5baebeff7eeffffefeffeffbf7bfef7fdfffefbfffffa933fffd73fffa3ffa9fd9bfb67fffc0fbe
  | 5, 0 => 0x2af26ce6dbc876ff8eab22be6f1c1e7aeabfe7fffffffffffeb6add77ffffffffffffffffffffffffffffffadab75dffffffffffff5b56ebbd4fecdfdb3fffe07df7fffffffffffd6d5bae
  | 5, 1 => 0x9e3c782bfcfcfa75cff3c78f057f9f9f4eb9ffffa933fffd73fffa3f9579b7736de53b7fd752af36ee6dbca76ffaebffd499fffeb9fffd1fe78f1e0aff3f3e9d73fcf1e3c15fe7e7d3ae7f
  | 5, 2 => 0x9e3c782bfcfcfa75cffffffffffffff5b56ebbffa933fffd73fffa3fcf1e3c15fe7e7d3ae7fffea4cffff5cfffe8fffffffff9e7e7fffffe75432446490d62401457f9ffdbffe7ffffafff
  | 5, 3 => 0x6183875402030588300000000000000a4a9144abdfff9b6faddbfffa9579b7736de53b7fd75f53fb37f6cffad8175c55e6ddcdb794edff5d6fbedbbbfff7bfbfebf80000015b62e000002e
  | 5, 4 => 0xf53fb37f6cffad8175c15809901260000fc104000000adb1700000171579b777ffef3b7fd7f0240088011000022001ea7f66fed9ffff03ef8abcdbb9b6f29dbfebafffffffffffffffffff
  | 5, 5 => 0x2af36eefffde76ffafe00000000000000000037f337666dcd625f96590199133246512409245995f778e2f3d75dff3fff6ddffffbdffff5fcab89339b6d21dbfa3afffffffe79f9ffffff9
  | 5, 6 => 0x2af36ee6dbca76aba68000000000000a4010416657ddefbbff5d77fffa9fd9bfb67fffc0fbeffffffffffffadab75dffffffffffff5bfefbf7ef7fdeffbfeb4a5d77fffffea49d1fffffd1
  | 5, 7 => 0xffffffd493a3fffffa255e6ddcdb794edff5d7d4fecdfdb3fffe07df1579b7736de53b7fd750000002b6c5c000005cb32beef1c5e7aebbfe670f1c0afb3f3e9573fffffffffffffd6d5bae
  | 5, 8 => 0xd50c91182031890051015809901260000fc107fffffffffffeb6add77a9fd9bfb67fffc0fbea66a08871d0c28a200daa192232486b1200a290456cc40028c0405c04f1c3415fe6e7d3ac7f
  | 5, 9 => 0xf53fb37f6cffff81f7dea7f66fed9ffff03ef82b0132024c0001f820856026404980003f041a66a0886190828a2009ffffffffffffff57ef96657dde38bcf5d77fcffffffffffffd6d5bae
  | 5, 10 => 0xa66a08871d0c28a200c55e6ddcdb794edff5d42b0132024c0001f820fabfd9ffb6ffffc1fbe00000000000052548a20000000000000000001870e1f500c0c1628c0000000000000292a451
  | 5, 11 => 0x59947478e2f0d75dcf33c78f045b1d1f4eb9d7ffedbbffff7bfffebfdf7fbf736df57f7ff750030202248c8720186855e6ddcdb794edff5d40000000000000000007fffffffffffd6d5bae
  | 5, 12 => 0xffbfff7ffefffffdffe002b660001460002e0376f7ddefbbfffd77ff8d1a3c157c7c793ae7d0ac04c809300007e08200000050c0a000000a278f1e0aff3f3e8871f3cdbfbbf757dfbeeffd
  | 5, 13 => 0xfffffffffffffffffffbf7bfef7fdfffefbffd6657dde38bcf5d77fc8000000000000000000fffffffefbfbffffffa000000000000a4a91440044880002080004800448b33061610204920
  | 5, 14 => 0xffffffd493a3fffffa20180090006000014002fbfdfbbffffbfbffbfcf5ebf35ff7f7f3ef7ff5ffb7ff6fffff8bf7c000000124828000002bd73e5f749cde3629c57edffbbff77fd6c4bae
  | 5, 15 => 0xffffffffffffffffffffffffff9e7e7fffffe4ebddfbbbefebdbffbe9519b5336c653b7ad75dfa84c7bfe5cff7c8fffffcf9fffff9ffff9fffffffff3cfcffffffcb0e1c3ea018182c5180
  | 6, 0 => 0xdfbc7c7bfefcff7dcfe1562dcc5b594ecfb5d4830c1b100c081228807ffffffe79f9ffffff9df3cf93bfcfdfb75dffffffffffffffffffffc0000000c30300000037ffffffffffffffffff
  | 6, 1 => 0x943c302b6cfca80145cf7c499fdf6b1effd1f7ffffffffffffffffffff9ffdbffe7fffd0fbe6103835400030580301ffffffffffffffffffd440001e181435c021c0000000000000000000
  | 6, 2 => 0xf53e307f6cfcff81c7cb7abfff1e7e7aefffe7ffffffffffffffffffffffffffffffffffffff52a00540000ff80821ffffffffffffffffffdefdffffbefefdffffeff9f3c3ffe7e7ffae7f
  | 6, 3 => 0x61c387d40303058a301fffcf9fffff9ffff9fff6ffddffbbffff77ffb89bd9bf347dfbc0fbcfffffffffffffffffffffffffffffffff57efbfffffffffffffffffffffdb77b6de57fffd75
  | 6, 4 => 0x940c100924348800415ffffffffffffffffffc204180830301495638ffff3e7ffffe7fffe7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 5 => 0xfffffffffffffffffff7dfefddffffdfdffdfe78f1e0024282a08500080a181430786900e38fffffffffffffffffffffffffffffffffffffff6ffddffbbffff77fffffffffffffffffffff
  | 6, 6 => 0x6051c0a383c200051400000015b62e000002e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 75 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 75 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 818 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 818 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 818 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 818 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_512 : ∀ i, 512 ≤ i → i < 513 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 512 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 513 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))))))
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
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1655 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1648 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1655 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648)))))))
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
private theorem z8_832 : ∀ i, 832 ≤ i → i < 843 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 832 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 843 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720))) (range_split (range_split z8_736 (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))))))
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

def target (x : Fin 7 → Bool) : Bool := (338510739081155099721565880254258479104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100611__k11_aux

theorem PEqualNP.Outside.V_meta_100611__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338510739081155099721565880254258479104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338510739081155099721565880254258479104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100611__k11_aux.upper, PEqualNP.Outside.V_meta_100611__k11_aux.lower⟩
