import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128968__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xf505f505f505f505f505f505f505f505f505f505f505f505f505f505f505f505
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x3333dddd3333dddd3333dddd3333dddd3333dddd3333dddd3333dddd3333dddd
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x303cfcf0303cfcf0303cfcf0303cfcf0303cfcf0303cfcf0303cfcf0303cfcf
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xafaf0505afaf0505afaf0505afaf0505afaf0505afaf0505afaf0505afaf0505
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcdfdcd
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x2323cdcd2323cdcd2323cdcd2323cdcd2323cdcd2323cdcd2323cdcd2323cdcd
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xffaff505ffaff505ffaff505ffaff505ffaff505ffaff505ffaff505ffaff505
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf303ffcff303ffcff303ffcff303ffcff303ffcff303ffcff303ffcff303ffcf
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf323fdcdf323fdcdf323fdcdf323fdcdf323fdcdf323fdcdf323fdcdf323fdcd
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf000f000f323fdcdf000f000f323fdcdf000f000f323fdcdf000f000f323fdcd
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (4, 12), (5, 13), (9, 8), (9, 13)]
def r1sG : List Nat := [1, 4, 4, 5, 9, 9]
def r2sG : List Nat := [0, 0, 12, 13, 8, 13]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x303b9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb28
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 0), (1, 3), (1, 17), (18, 2), (19, 3), (18, 16), (19, 17)]
def r1sG : List Nat := [1, 1, 1, 18, 19, 18, 19]
def r2sG : List Nat := [0, 3, 17, 2, 3, 16, 17]
def mpG : Nat := 0x7f
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee7bbcbb59ab6d0b2468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50005f000af0000c000ca000a0000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6a9c68da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x147ff1e2b87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x14f6c86ab1b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(4, 0), (18, 2), (4, 6), (22, 6), (18, 16), (20, 16)]
def r1sG : List Nat := [4, 18, 4, 22, 18, 20]
def r2sG : List Nat := [0, 2, 6, 6, 16, 16]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1cae543ee46287ed16e9930a19e93881ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a800015488008c40000a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1726ce34e9b30d326883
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
  | 0, 0 => 0xfc595ab7a692
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38fc403303b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_13

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 3), (1, 17), (18, 2), (19, 3), (4, 6), (5, 7), (5, 21), (22, 6), (23, 7), (18, 16), (20, 16), (19, 17), (20, 21), (23, 21)]
def r1sG : List Nat := [1, 4, 1, 1, 18, 19, 4, 5, 5, 22, 23, 18, 20, 19, 20, 23]
def r2sG : List Nat := [0, 0, 3, 17, 2, 3, 6, 7, 21, 6, 7, 16, 16, 17, 21, 21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3bff93bc
  | 4, 0 => 0xc6beb3aebfc1f9b6b428cc38514c12073966542c319304d226824834
  | 5, 0 => 0xaf9c5d5fa7c90e056de027f764332150435130c235f802e9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300330000ffff0000f000f0110011fe00feee0000cc00cc
  | 0, 1 => 0xff00ccee00ee030003fc00fcaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x4b1044b06452b04508a4908644876454034
  | 5, 0, 0 => 0x59084054874540865c54085040864054b04
  | 6, 0, 0 => 0x54084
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
  | 0, 0 => 0x51cf01cffe30d7c25042ffffae30ae30
  | 0, 1 => 0xfe30afbd000dfff2a5ad
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf90b06f7f908c7c01803e7fce10806f4
  | 0, 1 => 0xfffce7fc380bc7f4e5ac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 16
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe34d4612dd55ef28b98739f59dde316f7e0bc6c6785844d07638776c4ba2125c47c523554403d0a237b803442c0d26532439d6f913e0678d11c09a29068739b4
  | 5, 0 => 0xfe4b2921e75ece4ed0b7ba92c2772336bf0ce86ebe8db99ab98739f5b9049c2f9b50d43d9907ccfb8a1670c089d416e187f6a35c6874ab8059834f45521f5dd5155da4021475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2000020840430814110100000284085080c1102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1673456365433210
  | 5, 0 => 0x778738773888777787
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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

namespace S_29
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 17), (4, 12), (5, 13), (5, 21), (9, 8), (9, 13), (9, 25), (20, 16), (20, 21), (20, 28)]
def r1sG : List Nat := [1, 4, 1, 4, 5, 5, 9, 9, 9, 20, 20, 20]
def r2sG : List Nat := [0, 0, 17, 12, 13, 21, 8, 13, 25, 16, 21, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30303030cccc00033003300888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3ae001c01f51c5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcb8f249d85b4347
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8658056657a08a9111a1f25e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 0), (18, 2), (4, 6), (4, 12), (22, 6), (26, 10), (18, 16), (20, 16), (20, 28), (22, 30), (26, 24), (26, 30)]
def r1sG : List Nat := [4, 18, 4, 4, 22, 26, 18, 20, 20, 22, 26, 26]
def r2sG : List Nat := [0, 2, 6, 12, 6, 10, 16, 16, 28, 30, 24, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdef16efbc4e6c204bd212104aa01aa0c943eba597c8566f2601c8662487511da3f3835163d4dffb6389e7edf36ae4fe3322ed38424531d1e1cd96c19190396641373430703f3aa1e
  | 5, 0 => 0xe7827bf7e374b20ede11ff24c9b6fb73c84f0f71aeb30c78ad69f7798908f220586372364f93a7ba4f658861360efcfa268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888889555444448888888c0404040aaaa888954015402828282844440000
  | 0, 1 => 0xaa0aaa0b11110102aaa8000545444442222aaaa141414140002aaad4540000
  | 0, 2 => 0xaaaaa0a141400002a2a2a2a00004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68a24411c0a4688aa46bc274104f046bcea4104a946882e4689814104eb430827411d494120274308254104044188204
  | 4, 0, 1 => 0x98a474104054
  | 5, 0, 0 => 0xd104e559b4413a80413811a209d2a0688254688275281a23a91a2884ea0104e94688323ab4413815a209c8a3688275
  | 6, 0, 0 => 0x688274
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe72fff18d210ff2c2039de72
  | 0, 1 => 0xc62e72ff2ff218dc6200dff2
  | 0, 2 => 0xfff390fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa36fc95c9a14ff6f28b1ca00
  | 0, 1 => 0xfeba14fc0b365ff4e303fb00
  | 0, 2 => 0xfdcb00b3e036
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 13
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9564709e5abb6e8e17a4c91d3935756b8ae3f5eb64f4bfd63a7ba1b3bfdd8eb3861949b329236f62d73ec1c263ae9380b55d140
  | 5, 0 => 0xecbe9476e17a4c91bc639874a757d74d8f1068275afd4e8e571d9d083f6626583c68d64536e74ff5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x411000a10080100000000210006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3a8891b488
  | 5, 0 => 0x12492492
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 3), (1, 17), (18, 2), (19, 3), (4, 6), (4, 12), (5, 7), (5, 13), (5, 21), (22, 6), (23, 7), (9, 8), (9, 11), (9, 13), (9, 25), (26, 10), (27, 11), (18, 16), (20, 16), (19, 17), (20, 21), (20, 28), (23, 21), (22, 30), (23, 31), (26, 24), (27, 25), (26, 30), (27, 31)]
def r1sG : List Nat := [1, 4, 1, 1, 18, 19, 4, 4, 5, 5, 5, 22, 23, 9, 9, 9, 9, 26, 27, 18, 20, 19, 20, 20, 23, 22, 23, 26, 27, 26, 27]
def r2sG : List Nat := [0, 0, 3, 17, 2, 3, 6, 12, 7, 13, 21, 6, 7, 8, 11, 13, 25, 10, 11, 16, 16, 17, 21, 28, 21, 30, 31, 24, 25, 30, 31]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 6
  | 4 => 38
  | 5 => 485
  | 6 => 889
  | 7 => 285
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd49406dcc6147abcbfc09093f85ab9523707d27102b480d
  | 4, 0 => 0xf3f71487ed4226d6ebe0a44ae0c965dede3d89f3d53b305dd4bcccd7ccf9c86ccb07806ec1d59ac2c13ec734c075bd82b9b49352b7576f39ae42cd45a6d28bb2a3b382cba1e97c21a0b62ef59a73899195e1526f8adcff9e8ad25a8375ea92f07585544e73fa075d5ea57bb443b98efb420f423f2cfff73f2a175fd62863976f0fc1eab50f35db0e0d97ed7b0bbb7ff008a4f363049c2f10
  | 5, 0 => 0x256d419c24a8d9db2491385524396b4e2427c15b22dca83c1d8352a21d7fe32c19cbb1cf18b71ce11822217f17e0b9e017d489ad17a29dc5177c2d831771b5ea1766a2d716ac27f0166c5884162c6fad15431ffa1499e390144489bd13ad80e7139bbb2c1278d2a511cbd0e1118941ab104a0633102f40be0fcaf4aa0ee9ff420e96493d0e2cfd870df1b08f0d44f9f00cf5e6a00bef8b9b0b659c720908d21b08b667a50873633a082ec6f90790221e06c2784606a418cc068cadb706361385060cf8c105ddd9e605d0ed4905bfe6d905bc2993058742ff0437cb1204298f1e040bccbc02bffa0302be0ac102b8873e01f5b689012a0515005c271f002ef320
  | 5, 1 => 0x43e253b843b98efb433779564318ad7d42f79b5f428992f3420c4943411c3d9440d6e976406a389f40143f073fbc47653f8b39fd3f6a9db43ef6087f3d45aba83d0221863c5b39773c05c0643be479c63bd71de33b683e493b5b1e463ae367bb3ab00bde3a63e40139a75e66392d9ec038ce1e9c38563b8738474d12382b7d17379e536437943705373ceefd36aae7523667385b358909ec3567072d352deccf33ecb4c73358ff2c33024cfa32e99c1c31fd52f831e9092330c088123083f1fe3064a87e2e1294702de8708e2db9676b2d08630e2ce636772ca7ac082a9a7ccf2a70997329903c4a28f7e97628bf11b627c88be5267f508d260371f8259f926a
  | 5, 2 => 0x680641b76747742d65eb15e663f3945563c0074b63b1185b6396dc66639149236374109b634dd56f62fc0d5c626e7aa9623f718662010fbe61240ebd60e0ba7e5ef73a5c5ead73005d4294b25b9948195b8ea9785b0f25be5aea15a05aac51fb59b4034858ed1ad6580ab8e45729561456f8fd8155e83ad955534fce5533a3365351b89852984e9f524f0070524c26f852284f6a51cf4b7a5146ec9a5131d99550d6e3ec4fc7e1b54f9834de4e6867cf4e16ec144db809424d3cce104d370e104d2dcd814c034ee04ba66a6d4b72c7664b0f95cd4ab8d80c496234cc4810f9df47b30ae446336cfe4610a13345acdbf7454761ae44f947e6443b372e43fcd4d6
  | 5, 3 => 0x86d50a8b8689008586725e97861bb9e18569b11f8527cea38515425e8502f7c284b029ac84099fcb835dca3e83012306829cf62f7f3ee2277f251ea87eaa5c0a7e5f90477dab5bdc7da204fd7ca4c8677b969dc57a32e61279dca86878911d6c77f03f0a777f1efa7711094b765ccf8875986977755f68497534417275129b9574c7e5537353d041731b92fe72ccfeb771c442fe71c08d0e717a67e77124900070ccd64a70ac659e705f695e6ffbbe076f9216036f4b97996f4268d16f23e7886e486e2b6dd54ff06d17bb376cf4e6e26c5e19346c2b3c3a6c237b086beb10696b77b4f66ac9fc246ac812796a51fda169ff08c769da213b69d3864f6902bf81
  | 5, 4 => 0xa75c02eca6e6852ea6d17877a68b6779a5fd669ba55e779aa55e3c6ba538cdfda3fa14c2a3de4d45a3887126a3722b4aa2ce7846a1a4c9c09f70643e9f140b519e9975f49e16fac89daa163f9d805fcc9cf42c4e9ce3cfdb9c95c9b49c1220669bb367c89ba9c0629b8a346e9a15d9c399dd02e49884fd16983269a09643b1b795fdbc8d95e4c0549565c3899511b840950713259486747d943bae23922f10d6921e49559109b467906dec7e9020cbb48ede38a28e87ff688e7f07338e3a16318d8b42608d8242eb8d69920d8ca095d88b8015478b58921f8b4f9e208b407e038a65efb88a4fd68b8a07c429896e090f889c9db9881d8c3087c6d53887353f5b
  | 5, 5 => 0xcba4501ecb6cdff1cb01915aca21e300c9861b17c7d96873c6a370f9c694ba45c5a9417bc58fbe82c585a3c4c539742cc5253621c408a1f1c2224795c1e9ae85c1b4cc52c15abc30c0f6942bc02dfba0bf4bbbdebdaad25dbd22a7d4bc98f982bc598182bc3daab0bc27bd59bb5468bcbb00258dbae63a41ba0e9a90b8bcd025b81210f8b6b68dbbb6638cedb5da316ab59c73f4b595d908b566cfe5b544cb35b4b897b7b4551482b3cecf2eb38745a9b35ba2ccb311c6c0b2c79f6ab177276eafe6ce8baf539bdcaf3767b2aeb09810ae257a55ae01c43fad2f5d46acc8eea8abe52d50ab67bcc6ab66f537ab3c33a2aaf98da7aadcb08baac40436a84f0ec1
  | 5, 6 => 0xe8fefd24e74ea04de74a3da7e6ed6b1ce66adef5e63b003fe632d46ee627e776e5ed6e6be5d82c7ce4d700d2e476128ee46b2409e31c93aae2ff2f66e2c1c7c6e2a49527e28e7864e2261dd5e16c36d3e1281642dd8aea58dd6b15cedd5429ebd9fc68ead940dec4d8d864a7d862e891d821faeed7cb5445d7a11a85d71ae4d8d60c5ae7d5d83b5dd5c4548ed53c3910d4db35fbd4c36a24d4798e18d47721d1d46801b4d3ebdf9fd3a27e8fd2664086d207c91cd13c7bb4d1250926d0d79517d0727c65cff5d1e3cfcef32fcf93b581cf601d89cee04818ce8828c7ce30b600cdd3c632cdba86aacd5a4471cd4cf4a8cd39c9f0ccf4ca28cc1e6727cbaf6331
  | 5, 7 => 0xff80cce7fe556198fe3d3118fd0cd0c3fc092fcefb15035afa72eac9fa5a748cfa52e3cdf87c9b55f8290d25f74002b5f72947f0f6c35c55f6bfdceef663b64cf5f5d6a5f48ad6cdf404343cf3c6acf9f36daf46f2c2fee6f294cf8ef014cb2aee9feb1cedf2c26cedd0c650edbf2d90ed6b4c07ed42da40ed1501b1ec99aefbebef8747eaf99f58eaa975d6e9fdd51ae9d94d81
  | 6, 0 => 0x103326670eb86e870e7c7a850e6c83b40e524e120e32073d0df4d7b40dcd89130d7cdf9a0d7a72cd0d2027ab0d0b0fbd0cfd5be00c5fb18f0c59feb70c57b3560b40bd110b24e6530b183cd30b15c6360ac1b0090a7b6f510a62d5c60a2eeead09f7608009b26f1e09a0ff5b09861b9309774aba0976a6d00904989008cd2c840890cd080871e9ba08543588082f08e2080ea58f07ff066807e92f2506687d6d0656ebd40654425d063034fb05e661c2055f435505346cec0517f4bd04efebed04db290a04987103040405ed03e02f24038db67d033d4e8d02f13d20027e1df80276661b025dc5c701eff17a01e0d14e0174bb5700f814f700b2a159002a5a39
  | 6, 1 => 0x2221f285221a68b121c0536b21b0e6252061284f1fe940211fc5c33c1f33bf081f3178c81ebd8cb71e3c08f31e2551cb1d917e1b1d85073f1d153ea81cb457561ca642361c9469691c1b15b61b8933b41b2ce8521b0ec2551ae126f51aadf1911a0e1e011a017b371985094c18fc1ca918906699185dc12a17f89e0017b1bde217a29dc5172a9f4216bf64c016ac27f016a1067c167e3227166a1b4616233bc515fd83de15e7d96d15d708f515b4877f15acc64d154541ff15128339146267861434b78c13f6e81613f0992913db48e61382dce41359a3941319fc1a12eb204712a81bdc1286439111f3001b11cbd0e111b0f6881149bb3c111ab21910f82fb0
  | 6, 2 => 0x36332ad535b04b1e359c7ee4352342d834d8e965349a0a603482e1623481c37233df811f32f3ca58325ff70831faa9a731a38b0931a116a1319dc963319386a4313b98a831255c9e3113944e30f87bda30f1e3fb308f182f2fd44b0c2f9634912f85b4322ef2fc642eb067292ea791052e440af22e322e792e2fcfe22dd70c722db55c1f2d2a35522c9a21ca2c9245e32c4f21532c1ec3872be711222ba71cdc2a28b71e29bc5ed329a8ccd129567bcf293ef0cb291f354b290e26a528f7e97628ae69ed28a8ac5c28a52ac72852620627b9bfe12780e5cb267c5f24258255562442023a243c5d792436027924298d692404385c23e5e55022f6327922b77649
  | 6, 3 => 0x45bdca25456d0ba0456bffb4454fe98a445df9d14426b100441f3da14371aa2f43664e29433e56724325aa37431c535842c5acaf42973adb427374de426ee0ca41ea7b7641d8989441c8efa741c0e20541ae5c73414a591640aa368140a33cfc402292853fd684e43fbdc28e3f7656533f73e6823eef0ece3eb4bd733e8a56bd3e3cbfd83dc91b5e3da0d34f3cf96d553c94afaa3c5f44973c5ca76f3c5ab0113b6583fa3b14c2363b12b7d23b0cbf523aa316733a63e4013a6200253a4233ae39b568b439828131392b0e6a391cb616391a552638ce1df338474d1238386ec03824e1f738114aad37ec6321373ed04d373e915937148da536ad09573691b31d
  | 6, 4 => 0x58b1525d588eb7005878319e581a060f577b86cb5731a6be56ad6a62568402c255dd411155b9b33955b299f75497372e544d4f7b53f9558e53b6e3b4538d03785382dcac5344c32d532e7696531539a8530590bb520444a351e7c38651d85a0651a9b8d950c68eb150a60a2b505ac3bc4ff15e874fe4d6334fabd24a4f9df95b4f1921214ee958f44eb239ba4e7adee24e16ec144ddbe63d4dc0d3ee4d67988a4d0e9fcf4d08c7c24cf280764c71d22d4c2ed2744becacf24bd22be64b7f60474ab70a4d49f33c604930c4e948bc4cf6488542c247f930a847c66398473b908a47357e654732490847265e48470d064d4678b92c461b49e645f25b6d45efc26c
  | 6, 5 => 0x6c245d7f6bab92da6b6e814a6b4d37b46b36c96b6af611c16a7fdf706a2bc2e769e7a48469c608fb6937535968f6c7c068d5072368d445576885c4066876aa0f68112fc667b21269678b05ae67640716671f8e17671c8b9c66f5d4c366ef3b0b66dc5ccc66d4d2f866c290d0660f5bc465cfffb765b1089e64eab2996452b95263fc720b6352a3c0634f6d18633877d862b6f1306294c3f2627b75b6626e7aa9623f718661b03f6d615e0eb661534b90612db62360e30496603fd9005fecd8325fa419185f580b8f5f25078f5ef01b2a5ec437df5e0eb85a5db524615ae5dcc15a7a454e5a6ef1c65a50092d59f6b9fb59ce329358ef21d358c905b058c0b2f7
  | 6, 6 => 0x7f104e897ef39ffb7ea9835a7e6481407e006d167cf926837c736a7f7c43110c7c40495c7bef8bcb7be04e037bd1b70d7af0c72d7ae11e407a56e92b7a3466c27a3368d47a32e61279f4813279cd6bc979772173796a729a790fcc1b78eeb37d7845c5d27811740c77ccec0c7743d1ef771a614f770aa113767e156d765ff4dc7638fe7f7616911f75d6908d7577733075611ce67525a7617501438474b8adda746aff15743e165d73eb4b3a73b0c00f737c129a735aedcc73109e807276965071803f0f714cb02a70e1439270e0ba2c70d8325070b681fd6f71e89e6f23e7886f0dd68d6e708f1a6e5446b16dd999856d6979df6d39f33e6c942cd66c293cae
  | 6, 7 => 0x93de5da893bb83619387205f9348193992d1c915927b3e35926f1883924fe66491c3320991801cde91123c4390d388ec90759de5906ac0ad902ac01b8fc44b848fbc1fb38fbc0e098f33c2bf8f2219c58ef56faa8e4314e28e3f7ac88d89874d8d4b149e8d0cabcf8cb4ff0c8c692c978b967e3e8b938a3f8b2dd0538b2aefdc8b0a0cdd8ab161878a23523589ed8b5e8919d9c18913063088570263883876f18740af3586d50a8b86cf120b869fc56486202099855da743831a224382e1163782c5d60e829cf62f8289513e827ee24d8261afec81bfc41e81b3d79c81549f8a814d64868118530b80b2dc808053bf238005b3d07f7e09867f767fb27f3ee227
  | 6, 8 => 0xaa64dec3aa187b12a9f066d0a9f060e9a9e57264a9e39ea7a8fc8faca8fad4d3a89d62efa8078cbca78e95c0a6e12782a6e0e9aea6a4a923a6857731a646d908a6319f7ca59d6edda55e3c6ba4e4dd69a44ef804a3a78eb8a3368cc4a2ce7846a28e8f6fa27861ada20ef659a1bb867ba1a53fbca1295e5fa0448d3d9fed01919f7c1bdc9f4ebd9a9ebb2d1f9d7cd1db9d3ca2d59c4c4a2b9c35f1129c1e1ad39c04db8f9bc5fa859bac9a199ba1ab8a9b070c0e9a567ad59a558456995bcc949934b36498b3bfd59829366197e08ee197821777977c0db196e9d2bd96df3a8896a0826696434ae995e579eb95bfd2c39578d28c956af1dd950771c094c2b524
  | 6, 9 => 0xbd467f62bd2f62d5bd22a7d4bcece01ebca3964bbbfe3c36bb7d8dedbb551c26bb36063cbb02a347bac393ecba240f09ba1b872dba177be1ba13798bb9d35178b9b88c03b99cf09cb96bcd2ab8752a0bb831667ab8064da0b7f1043eb7dddbd9b7c8edd9b793f47db77afbd4b7408745b6fda74ab6bbcb3fb5ac750fb59c7568b526a223b5213178b4eee7b7b4d79dccb4830305b44d4225b36f17c4b32af961b2e59a62b2b497abb27d65efb2499691b07d5c4bb07a8ec2b066581eb05d3702b04ffbeab0328fe8afaef8bcaf621250af11bfd1af091b21ae85c25badf59f28ad99ae17ad729226ad0cb583acba9654abe9c5f3abd6f5e3abd44c6cab666bd1
  | 6, 10 => 0xce6e6905ce413506ce32d042ce0cd204cdc2b693cd39c9f0cd320089cc6047d2cc1e6727cbcca61bcb975ab3cb795abacb739af6cb582841cb269c0bcb1f12a9cafd1207cab5f2b4ca60e90cc9a7cb6ac982ef46c942eeb4c93a6d6dc9192637c86da1abc850a576c7c08a2bc79a72c0c757a961c6a45370c68cfe75c67dde58c6097e28c5cc6c5ac5b6bf5cc5a6aa65c58fbe82c5876883c5303db5c4d21ed4c408188bc305114ec2ba27ccc2406826c232085ac1d8e3d8c1c660dac1835c6fc15dd4f2c10578c8c0cdf160c082c748bfb5baf2bfad9df3bf8e2810bf2e5eb4becb50b2bebff4acbe3f1b97be24dce1bdf5a666bdcd39d9bdb4f801bdb4a4bc
  | 6, 11 => 0xdfc23dbddf6f2322df3178fbdeaf8b9fdeae46bade316b3cde2d405ddde67a18ddd80f85dd93eb79dce55545dc72e761dc2d1366dc03f275dbcafc70dba6be08db869e3ddb59c1c8db1c88f3daf34872da7a3d0ada60938dda58f374da01cd81d9bed818d96e14f8d87e4608d8656ea2d8239297d7ef3f4cd7e00117d7d9ff22d7d32a09d6c6899bd68e697bd6614fe0d632a430d61e0092d5d2a139d5c4548ed54e1fabd5400ad3d49fe8f0d431abc3d41f3aa7d40ed843d3afd9f1d37dd545d328a7acd319878fd2e37ddad2ccdcd4d2a2a0b3d25e5f80d1d7174cd169d9f6d0cac924d0bf6d1ed0aa9e98d06e8865d058c2fdd02b721dcfa6f5fecf8cbd3d
  | 6, 12 => 0xf022270def08b4aaeea19148ee93368cee6e1e36ee3ab466ee259996edfb7b70edb6f9f3edb53f1aed42da40ed3243ddeca1f8c2ec47bcf0ec2950bbebd4ade8eb959488eb633606eb4b34d6eb000c3aeaec09c3eaeab69eeadbca4aeab32b26eaaab60cea8616c0e9edf865e9d56903e9b4a354e9a4b474e99f47b0e99d8a4ce93f2494e9148542e8bf70b9e81e543be8072edae7bfa2fae709ec39e6a6de37e690f62fe68b62bae61a10e0e5a71b7be59dc49ce4e4698be4c86da3e47e9a6ae46cd8a6e464cb04e420e79de40a1b75e38b75d6e349d21de330a9abe2f3ddf8e2c67b84e2ac2576e1a66e70e11d824ae0c63a42e03c1f7ae00cf3ffdfdd9d34
  | 6, 13 => 0xffde325cfef4b794fedc9b13fec2dfb9fea7ed1bfe930854fdd9677ffdbf33d2fd0e8560fcf3f22cfcd7f509fc28aad7fbeb7ed7fbc0baccfb1aa4f4fadf57fcfadbe8c4fad037dffa3008b4f9b7f1e1f9057406f8a656a9f8859acaf863ea77f8584b56f806ffa2f7d0a10cf7c9302cf7c91738f763577ef6c3ddf8f6b5e703f6ab19b3f649f68af63ad66df5e8ac2cf5dacdcbf5a5f160f58854ecf58701fff52fb5b2f52bdc59f517a149f4686179f42e44f7f4209027f36a77b0f3515acdf333b5c6f31be9c4f2faa02ef2b5ba17f2a37a3bf18358eff0a4303af0985d58f081add1
  | 7, 0 => 0x431efabb4207508d41fd8d204188c1e53fd137863f47ba243c94afaa39e54d7038df2825372727c736c6fe85365280ab33445ff732ab719231c1c2363161aefe30b117c62f61f2df2e71161b2e2b57032d8b7e212d2c60c42cde55712c56ab272c4f21532b490f63289999ce27b9bfe125bdec56251e67732515df9722fed1a022474c8e1fe940211fc249c41e69702e1e2ba0b81e2551cb1b578f6c1b2ce8521ad5fb6f19d648321843313c1463a74f13f52d3d13d00c0b13622b701301e5261288ee2a117fcf9b0cb5dee50b13579c0ae759fb08f6698f08211c8607d6cfc00752e6ef07433e020728aace0550d33f042f0bce01d992f200dfd255001d64ce
  | 7, 1 => 0x7529471774efc037748073fd736c0bfb7308fdf97151443e714e9ac7712a8d6570e0ba2c701649ba6f92c96d6f54f8096efe5e576e312aad6c18702d6b17bd386ad88ac66a2a8369696d3037695536606808ddca66bb133662f7203662c36fa261b03f6d60815a696011f9b35f247df25e59933f5e2e0e305deb9c565dd68d6a5c5b1f095bd2e1d6599be9b258e6f25c58c2679458af9784573d80645606e48855e50f0855a50e7655604128551e732d54cfc16d53b9c92352b9fb64513ae4334f6731104ea7eb694e94281c4dc3a3e64cee56dd4c17dab44ad7f59e49a89f2447dfadaf472e25f74543d86944b930824490575344686d624428d305435fc70c
  | 7, 2 => 0xa9df3dc2a8c42078a78f0814a6a2b5e6a55e3c6ba53c8c18a4a088c4a468a341a385b72da25fa3a0a20ee60fa1cb2f68a1a761c1a096d74e9ff48b659fd341cf9f7c1bdc9ee863539ea754479e13164a9dbf89be9d7cd1db9d5a4f729a2d7b7f992a284c990f53ed981c81d197d8addb974979bd95d2cc119515d9ac94580ad792b4184b925b8bc490a071368fe463b18ee03dba8d14c11b8c7d293d8b0a0cdd887f5fa9858d3dba8508766b84691f64839f2b3c82ac164c829cf62f8215fd6d81788a9180f7dc4880c5dacf7f95d5887f5cbff07f5bec7e7e17e89f7de578b17d809bfb7ce14cc37cb1f2f17cab4ef278a547bc77f7b44a77a09d66776eabe0
  | 7, 3 => 0xeb523aecea70d81cea290f74ea15b027e9a3dbc4e95dcf15e7c60b1de73aa1c6e5db76aae5514195e39fa026e30bcc76e214b9b9e20eb7c4e05b7550de766b04dc66beb4db2a61e6d96ae784d8d3f1efd8344ba8d6950074d36f260fd2855e18d1e36423d1cf2b62d0acc847ce6c23d6cd96d6cdcd39c9f0cb3a316ac9ea7394c7c55438c5375be9c13b0927c0049087bf55ea1abdffe925bc666fa9bb551c26baa62ab4ba91efa4b9e3b15eb9ac9224b8a22e58b7eab974b6945b02b61e7e95b5e349fcb4ae3198b41bdfa3b331484eb32f8d75b1734439b115a250b066581eaf58523baf19960baeb972efae64744fae36bc5dae051815acc34811a9e72701
  | 7, 4 => 0xffde325cffbd0d8efed8b612fd9f3052fd6f68affb6ff64ffab66673f96e2178f93d6d4cf7af5776f75132b1f68de2a9f65e095df609668af53a7fdff4e7e3c8f414322bf3515acdf0c4dbcff0bec9aaeeac7819eea19148ee9983a6ee32119cee22fab7edc02e78ecfb3426ec4ef7f4eb6ff03d
  | 8, 0 => 0xea902df2e39fa026e269044ac3e14ac6b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f5dffb9723d966c6ad88ac662f72036599be9b2564c93562c356191258c480e1f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcdcdcdcdefef0101f101f101cccccccc1010fefef000f000eeee000032323232
  | 0, 1 => 0xff00ff00f0f00f0faaaaaaaa33333333fefefefe1111ffffffff1111dcdcdcdc
  | 0, 2 => 0xffffcccc33330f0f0f0ff0f0f0f0eeee1111eeeeeeeeffff000011111111
  | 0, 3 => 0xc8c8c8c855555555fafafafa10101010ff00ff0ff000fcccccccffffc3c3c3c3
  | 0, 4 => 0xf010f010e1e1e1e1a0a00a0a05050505ff03ff03fefefafa0101010100ff00ff
  | 0, 5 => 0xfc00fc00ff05ff05ffff1010ffffaaaafe00f00022222222ff0fff0f0e0e0e0e
  | 0, 6 => 0xffffcccccccc0000aaaafafa0000eeeeff00ff030000ffeefa00fa00ff0fff0a
  | 0, 7 => 0xfefe0000fe00fe0011115555fcfcfcfcf0f0fcfcffffeeee0303030300f000f0
  | 0, 8 => 0xafafaaaae0e0e0e0eeeeaaaaaaaaffff0000fafa00fe00fecccccdcdabababab
  | 0, 9 => 0xf300f300003333ff0eff0e00000f0fff11ff11f0f00000fffff0f030303030
  | 0, 10 => 0xeeeefefe00fc00fc00fa00fa00ff00fc333332323333303050505555ffee0000
  | 0, 11 => 0xfffffcfca0a0aaaaf000ff0ff000f0c000f000fffffffafaff0fff00fcfc0000
  | 0, 12 => 0xff00f00000ff003300ff00f0ff00ffcc0000cccc00fc00f0efefeeeef303f303
  | 0, 13 => 0xccccddddddddccccffaaffaaaaaaeeeeeaeafafa0000fefeffeeaaaaf000fc00
  | 0, 14 => 0xaaaafefe33332222fefef0f000115555cccc8888ccccc8c8fcfcf0f0c0c0c0c0
  | 0, 15 => 0xf0f0a0afffffefeff03ff0feeeeeaeaffff001100005555ff01ff01f1f1f1f1
  | 1, 0 => 0xff00faff00fc00f000ff00eeeeeeaaff0cff0ca0a0f0f0ff0fff0cffff0101
  | 1, 1 => 0x15151515babababaf100f1000f0fcfcff505f505ff00ff05ffeeffeefc00f000
  | 1, 2 => 0x5151515103030f0ffafa000055551111ff00fa0055550505e0e0a0a00f0f0303
  | 1, 3 => 0xfffcf0f0eaeaeaea11110000aeaeaeaeafafaeaef0f0ffff0000f0f000001111
  | 1, 4 => 0xccccccfffffefffeffff0c0cffeeff00ffeeffaaffccff00ffccffccfffcfffc
  | 1, 5 => 0x110011f0f0e0e0ffffeaeaff00ffffccccc0c0fff0fff0ffffff00000000ff
  | 1, 6 => 0x303cccccfcf33330000fffaff00ffcc0000fffffff0ffffffcccccccc00
  | 1, 7 => 0xffffffaafffffffa0033003333333300f3f3f0f0aaaaaaffbbbbaaaaffff0505
  | 1, 8 => 0x505fafafa00000000550f0f0000fafaaaaaeeeeee000000000ff0f0a0a0
  | 1, 9 => 0xfcfccccc00000033c0c0f0f00000fcfcff33ff00ffff0303fffcff000f0f0c0c
  | 1, 10 => 0xccccfcfcf0f0f5f5f0f0c0c0ffff3030000500050c0c0c0cfffafffafcfcfc00
  | 1, 11 => 0xaaaaafaffffffffcffffe0e0ff00ff55ffffffeeeeeee0e0fefeaaaafefeeeee
  | 1, 12 => 0x5055555fcfca8a8cfcfccccffffc0c0fffcfff0f0f0f0ff000300030000ffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x90208302010730206043050104302040330201003
  | 4, 0, 0 => 0xf0e041e40f14010740f14060441d02010c40902041c40b02010441b0e040d4141a190d40f180d1741402160d40f160d1540f14130441105120441102081040f0e0d0c40b02040a4
  | 4, 0, 1 => 0xf0e042540f14040340f14161e41105040d41d02040a40201042440f14010040b02010c41123180d4090f1408422020104402010421414160d2041102120741d02011f4110f181e4
  | 4, 0, 2 => 0x110212084290104284090f270440f0e12044110212004110f26044
  | 5, 0, 0 => 0x1402010d0c5120415201750f14120432511311404105140c2a201751130040d155112f141e0c52e14040d17511290c2a155112914120c52d0f14041052c1401042052b1401040d50f042a15175001d02010440f010415285
  | 5, 0, 1 => 0x1114043d205311412010453c0201040d5110f3c180d50f3b041e1753a0f010415502040d391751114120c38529041e151753714361e205090f14041c5110f14350c52f141201045111b040d15514040d20345113314040d5
  | 5, 0, 2 => 0x1412040a205090f14040d50f14010c10511021e0c155110f470c1550f0b01460450f4504151750f14044443511141204425110f14410d5110b0212045141a040d17511020410155110204400d53f1402120453e14040d175
  | 5, 0, 3 => 0x94b0f14045110f1d460c53a1402010451102040d21529141204175490f4a041050f1d14010c5490f0e040d51402042a17502120104155110f141f105111b14120450b3f02040d50f14041017511021e0c4853f3e1412045
  | 5, 0, 4 => 0x14450104205112314041e5091412042050d0c15201751d3114010451402450417514360d204e5114d040d15514120438175110b02041050f140435175490f4a1e0c50f0b01041551b4a040d4c5112202040d52f14041e175
  | 5, 0, 5 => 0x11042a1520502041e15175495802040d50f044715175110f14570451114041e565111412045551114040d545110f140d535110f14522a5110f045115511020c2a1550b021201045500f040d155110f0c1015511040d154f5
  | 5, 0, 6 => 0x110f045e1553f14040d20511145d040d511591204155114d1412045145c040d175110207040d5110f121f1550f040d0a1550f120415175110b020d0c50f12010c1551114040d5b55a0f1401045112314040d511590447155
  | 5, 0, 7 => 0x110f0e040d5000b0201044090f140104502040d481750f190d156351114040d625111d02120c5110f6104155116014040d50b1402010455f5802040d5111b140d0c53f3c02040d50f1d14011f514120c201751129120c155
  | 5, 0, 8 => 0x37360d1520529140d0c175112202450450f14010421514040d66175114504152051114020c1050b3e14010451114041e6550f0b3f460450f1d46041750914041020501040d152051160040d3951164040d155110f1412075
  | 5, 0, 9 => 0x1402040d0a5110f460421514120420345140d0c381750f041015175140212010c5113c0204105090f040d1550f146b041750f14040d6a511690f041551468040d175111404102052b1412010450f22140104567141204175
  | 5, 0, 10 => 0x96d0f140452912041517511140d0c5551402190d635110b021f0d50b02040d175500f14041053e1412041753c021201045111d02044450f1e0c15175113c021e0c50f14361e4e5112914042a5110212041c50f046c15175
  | 5, 0, 11 => 0x110f0b460c5110f14126f5110f146e105111d02121f511590d0c1550f14040a1050b3f0212045291401040d51d0212041750f1401043d514045e20175090f14120450f0d0c15175500f1d140451b14040d1750f0b14010c5
  | 5, 0, 12 => 0x140104102051402046c175110204101c57102040d175491b4a040d51102041e3951102120c15511233c700d5372914360d5140204101750f1d14040a53b02040d1750f1401042451401040d385091402040d511291445045
  | 5, 0, 13 => 0xf0c2a1517511040d155b5110f14047451123040d1552c0f01041553714360d385110f1473105110f4604245110f720d15514021e0c1750f700d39175110212042151129040d285111445043850f4a041e4c5112e14040d5
  | 5, 0, 14 => 0x14010d0c205500f1204155110f043d1550f7814010452f141204175090f14041050f1404771753c02041e175110f3b041e5370f361e155110f1412765114d12041550f040d153451d140104205117502040d567140d0c175
  | 5, 0, 15 => 0xf141204345290d0c151750f12040a155110f7c04155110b02120c559040d151757b0f14040d50f1401047a5117914040d5112314120456d0f140434531141204175110f1404105110f45041551102040d00514040d55175
  | 5, 1, 0 => 0x21204151750f14045117514020c2a175671401040d511141204565800f14040d51d020d0c1750f140c101752c1402010451129040d7f57e0f14010450f0b4604175110410152053f141204205110f1412005117d14040d5
  | 5, 1, 1 => 0x83040d15175110f180d395750201040d500110f180d4000f0e040d46414041e175110f12731550f1d048217514042a20175120104152051129042a155371402361e51181040d15511021204245111e0c152051402040d345
  | 5, 1, 2 => 0xf1404103452901040d15511141204655110f1412085090f12041553a1401042050f14350c1751485041e1750f360d154e51b040d151750f1412046a53e1401040d5111d02720d5110f8404155090f1446045111402043d5
  | 5, 1, 3 => 0x8814040d175112914041050b0212041751114040d8753729360d155500f0b14045110f1204155144504201758614040d1751102041e485112945041552f140d0c1750f1401041050f14046c3450f450104155140212040a5
  | 5, 1, 4 => 0x41e152017529141201045111d02010450f140d0c3450f0b14040a50f120c15175111404103851129141e0c51123140d0c5115914041e50f3f040d155110c2a1520509890f1404531140d0c175371d02360d5111d0245045
  | 5, 1, 5 => 0x14024501045020d0c4817511020d0c245118d14041051412010438509140212045020d0c15175110f1408105090f04101551402360d4e50f040d8c175118b040d24511140d0c56511141e0c385118a14040d53b68040d175
  | 5, 1, 6 => 0x11140c102050f12041534511750212045110f046c1551102042a1550f14048f175110f04101550f144604345113c60040d5118314041e511028e0d0c5112912042852f1401040d5112e14120450f14040d3250b140104205
  | 5, 1, 7 => 0x14040d0a2050f145704175113014040d51412010c2051129140c2a51114040d4251402120c175110f22910450f1401042850f12010415511140d0c6550f4a12044c50f040d901753f1402040d511021204395111b14041e5
  | 5, 1, 8 => 0x117914120451167140410511140c2a3859314040d175890f14043450f1404921753c0212041752914041e17514040d5b175117102041e5091402041052314040d175110f0d0c1550201040d155111b14040d53f3e14040d5
  | 5, 1, 9 => 0x90f14120c51167141e0c511140204105000f14160d43702360d15514040d5617514041e381753f1d02040d50f3f140410514190d206350f140494175110245041550f045e151750f1d0146045110f701e3957b0f1412045
  | 5, 1, 10 => 0x3b040d20175110f27120450914040d20511290410155750212010450f3c701e175113e14041050f0104101551402120434564040d15175499502040d5671412010450f14043d17502040d241750f0e040d4c5800f1412045
  | 5, 1, 11 => 0x141e0c2017511291e0c1551102040d96514040d6517511230d0c1550b0201040d5111d020410514046c201751159041e1553e141201045110f140477511120c152050f1d010415514041020175118b14040d5112e140d0c5
  | 5, 1, 12 => 0x11020d0c005110b0201045114d14040d51d0212010451d020444175090f140c105110f04971550f010d0c1550f0b14010450f4a0d0c4c53f2f14040d55a9502040d52d0f14120451402045e17511020d0c39529120104155
  | 5, 1, 13 => 0xf049c151750f14120c345110f049b155110f2704105110f14045150f9a041e9956714041e1750f3f12041551183041e1550f1401049853c020d0c175140201041051123700d3953f3114040d5110f78041c5111d8b040d5
  | 5, 1, 14 => 0x116414041e5112f14041050f14191e6351d140201045090f14049d5
  | 6, 0, 0 => 0x111d02041f0d60f0b14040d176000f149e0417511890f0b140465f111402040d60f3c1412010465a116d0f14046110f1412460c6110f1d1404446000f9a040d995490f4a040d4c61114021204176006714040d175001183040d155110f3c141e0c6000f14040d0a5
  | 6, 0, 1 => 0x110f049c0d156000f14190d63511a20f14041e6110f146f040d64914040d201765a116714040d637112914040d65a110f1412046140204360d176a10f141204176a00f14040d1760f141204101761114120104206119f0f14040d6110f0b141f0d6090f1412040d6
  | 6, 0, 2 => 0x110f1445043d649111d02040d600490f4a1204549110f1404106001401040d205110f1404109d6110f3c12460460f14041e0c17611a60f14040d6a5110f040d156110f1404470d66d0f1d140417611a40f14120462c110f149e04611a30f14040d6113c2f14041e6
  | 6, 0, 3 => 0x11144504205111b14040d4c6110b14021204600112f140d0c5a9110f1404106371114040d386110f040d15a865a111402040d6110f1d14121f6110f14040d5260f0b3f14120461102040d0c1560f1d141204176110f14a7040d6111d9502040d67e110f14040d6
  | 6, 0, 4 => 0xa9110f141e0c611ac0f14041e637110f041e1560f3b14040d176490f1412010461112040d152063a110f14120c60029040d15175003714360d2056d0f140d0c176110f1404ab1e600110b0212045aa0f140d0c17609110f1412046110f0d0c1517649110f141e0c6
  | 6, 0, 5 => 0xf140410175000f3b040d175a90f14120104600090f14040d5110f1404101c60f7114040d176110f14ae12046110b3e14120460f14120d0c176ad110f14040d6001131140d0c5110f14041e396110f14120c15611890f14120c60011690f140451d1402040d176
  | 6, 0, 6 => 0x11230f14040d611b30f040d156114b0f1412046b2110f14041e649110f140d0c6110f149e048f60011041e15205000f14046c1752c14040d20176b1110f14b00d6110f14120421600110f120c155110f14040daf62c1129040d156110f14040d766001d02040d175
  | 6, 0, 7 => 0x110f14041eb560f3c14041e176110f45040d1560011020d0c4850011020d0c155110f14040d39611b40f14040d63a1114040d206110f141204a86110f7514040d65a111d02040d637110f040d156110f3c1204156000f141e0c1752c110f1404106090f14040d106
  | 6, 0, 8 => 0x110f14040d006110f01040d15600110f14048f5110f4a040d4c6000f140d0c1750f040d1517636b1110f14041e62c0f1412010460f14040d821761114041e20176110f14b6040d61104360d152065f110f140d0c60f14124604176111d31140d0c63711140d0c206
  | 6, 0, 9 => 0x49110f140c2a61114040d204c6b8110f14040d637111402041e60f3c14040d1765f112f14040d611953114040d6110f14040db76110f1412049961114020d0c176a40f1412010460f1412040d346aa0f1401040d6110f9a040d15609110f1404106000f140435175
  | 6, 0, 10 => 0xf040d15174c637aa0f14360d6a9110f120415637116714040d6a9110f140c2a637110f360d156002f14040d175110f04b00d156116d0f1445046110f0b14120c611aa0f144504611a30f14450465a110f140d0c689500f14040d6a10f140d0c17649110f1204156
  | 6, 0, 11 => 0x113c140212046110f141204346a90f14041e176110f04730d1560f1d140d0c176116d0f1404246110f9a040d4c63a0f141204176114b0f140410600490f4a0d0c5490f14041e176376d0f14360d611291412040d6113c02040d17600111402120c5110f14b90d0c6
  | 6, 0, 12 => 0x11a10f140d39600113c021204500112914041e5110f14040dbc6112314040d396110fbb140d0c600112314040d5110f1404ba0d6110f040d154e6110f141204246111412040d386003114040d175002c0f14010450f14120415176890f141204176111419040d206
  | 6, 0, 13 => 0x110b3c02040d65a113114040d6be110f14040d600370f14361e5490f14040d1762c116d0f04156112e14040d2461114120410206110f040d15bd62c110f1446046000f14040d345110b14040d2060f19040d15176000f12041517511140245040d6000f140c2a175
  | 6, 0, 14 => 0x110f14c012046110f040d157a60002040d15175119a1402040d6110f58040d15611140201040d649116714120461114041e0c2061402040d176362c110f1204156001114040d565111402040d246001114041e3850f751401040d6bf110f040d156a90f14040d4c6
  | 6, 0, 15 => 0xa10f1401040d6110f3c0d0c1565f0f14040d1760f1401040d1061d3114040d176110f04470d1563714040d20176111d141204206110f1d14720d6110f14040dc1600500f141204500110f14043d5001102040d2453a110f14730d611291404360d6371129040d156
  | 6, 1, 0 => 0x110f781412046110f14040dc5637111402360d6111404360d38600110f3c701e5110f14040d286110f044715c462c1102040d15637111d02040d6110fc3141204637110f1404106110f140d0ca864911140212046a10f3c140d176110f1412c2046110f144a04106
  | 6, 1, 1 => 0x9a14040d201760f040d0c151760f1404701e176110f04361e15600111404102052c11890f14046110f14041e636110f14041e48611a20f040d15637110f141e0c6117114040d2061114120d0c206110fc614040d6000f1412040a5110f144a1e0c6110f120415c46
  | 6, 1, 2 => 0x112e0f14040d6140219040d1760f14124501046110f1412047a60014021204175110f140d0c996001114040d655110f1d1445046110f140104106111402040d4e65f490f4a040d60f0b141204176bf110f1412046111d02040d2465a0f14040d176116d0f14047a6
  | 6, 1, 3 => 0x11ac0f040d156113c14041e2062c111402120467e110f1412046110f14041e4c6110f14040dc76110f04ab0d156001412010420511a10f041e15611a60f141204649110f0d0c15649111b14040d6370f1d14360d60011141e0c205110f3c4a041e6110f3c700d396
  | 6, 1, 4 => 0x110f040d1015637112f14040d60f3f1412040d60f140d0c15176113c2f1412046113c14020d0c611c90f14040d65a490f4a040d6111402040d7a6110f040d1539611581402040d6110f040d15c86492c0f4a040d6a9110f0d0c156b1370f14360d6110f1d1401046
  | 6, 1, 5 => 0x49110f4a041e6111404440d2060f140146040d60f14040d17cc6110f14040d7f611cb0f14040d6110f78140410600090f1412045000f0d0c15175110f14040d4c600113c020d0c5ca110f14040d6000f14360d4e5110f1419041e60f140d0c48176110f140d0c246
  | 6, 1, 6 => 0xf1201040d1562c110f0d0c1561402040d0c1760f04440d1517600110f140447511140204361e611a00f14041e649110f14120c6110f040db51560f3c040d1517637113114040d600110f049c155ad110f149e046110f148e0d0c6000f144501045110f141204af6
  | 6, 1, 7 => 0x110f042a155110f14120439611140d0cb5206111d140d0c206b1110f040d1563a11141204206110f751412046a9110f14120c637110f1204156110f14c00d0c60f14041e1799611040d1520176110f14042a156491114041e206491167140d0c6090f141204106
  | 6, 1, 8 => 0xb2110f1412046371102040d156000f3f14040d5110f14120410600111204152050011140c2a205113114040d24600112e14040d5110fc3140d0c6370f14041e176491114020d0c61412040d20176116d0f14041060f144a041e17611aa0f1404106112912040d156
  | 6, 1, 9 => 0x49113c02040d6890f1401040d66d0f1412010462c116d0f140c60014041e201750f1404cd0d176aa0f14120104611718814040d6110f120104156119514040d2063a0f1401040d6001129041e155000f14120c175110f0d0c15c46111402040d39611aa0f141e0c6
  | 6, 1, 10 => 0x111412042017600090f140410589500f1412046000f01040d155000f4a040d4c50f9a14041e176110f14040d9862c110f14120c6111402040d1060f3c141204176bf110f140d0c6110f7114041e6490f040d15176110f14040dce60f1401040d156001102040d395
  | 6, 1, 11 => 0x5f113c02040d60f14040d173461404360d20176370f14360d1560f3f1d14040d6112904360d156b1110f1412046112e1d14040d60f1445040d176110f1445041565f1114040d2063a370f14360d6110f140d0c7a60014020d0c175a90f040d15176a9490f14041e6
  | 6, 1, 12 => 0x3c02040d17500110f14041053711140212046110f040d15286490f9514040d6111d0204360d600370f360d1550f14040d241760f14040d17436110f140d0c52614021201040d62c1114020d0c6140204440d176111402040db563c1402040d17600110f4504155
  | 6, 1, 13 => 0xf1412010450f75141201046110fcf14041e6496714040d1762c0f040d1517611a10f1404106490f1412041762c113c02040d6112914040d176000f141204345110b141204206113c2f140d0c65a1114040d20611040d0c15206640f14040d17611582f14040d6
  | 6, 1, 14 => 0x110f1d1404106491402040d17611aa0f140c2a6001129141204511a10f141e0c60f040d15d21763a110f040d1561114040d3817611d10f141204611140212010461d14040d20176110f3c140dbd6110f140d0c766a90f1412041760f14c0040d176110fd014040d6
  | 6, 1, 15 => 0xaa0f14041e176110f141204286110f140d0c396110f041e15176d4110f140d0c6110f040d1563600140201040d5110f14040dd3637110f0d0c156a10f1412010460f14120104106110f14040d9660fc314040d17611890f040d156116d0f12041560f0b1401040d6
  | 6, 2, 0 => 0xbf0f14040d17600110d0c152050f1d1412010460011140245045000f14045e1750f1d140444176110f0b46040d62c6d0f1404176110f14d5041e61159040d15c460f14040dbd176110f141e0cb565a0f9514040d600111412043855a110fc0040d60f040d15c4176
  | 6, 2, 1 => 0x3a110f1412046110f1d1246046006414040d175110f040d15176110f040d157f6110f140d0c006110f040d154c6110f0b14010463a116d0f140460f14d7040d176110fd614040d6112f14040d396110212040d1562c0f14120417600371402360d5b2110f140d0c6
  | 6, 2, 2 => 0x5f110f14041e6110f19040d15600110f1204155371114041e206b1110f140d0c6112914040d0c6110f0b3c700d6000f140104105001102041e155110fd814040d611140d0c201762c1402040d17600110f04471550f1412010d0c65f118614040d60f3c140d0c176
  | 6, 2, 3 => 0x371114020d0c6110f0b040d1561114040d0c386001114120c205000f1d1401045110f14da040d6ac0f14041e1760f1404361e176110fd914040d63c2f14040d176a20f14040d1763a111402040d611a10f3c141e6110f1446041060f149e040d176001485040d175
  | 6, 2, 4 => 0x116714040d176490f140d0c176110f041e0c15611dc0f14040d60f14120146046116714040d4c6113c141204206db110f14040d6490f4a12040d6110f1412044c6490f14040da86110f140d0cbc6111402041e176110204360d15611a10f1204156110f120410156
  | 6, 2, 5 => 0x11d10f140d0c600490f4a041e50f14040d39176111402040d4c6110f14041ed26110b0212040d6a90f140d0c176370f040d15176000f14010d0c5111445040d206110f1d120415637113c02040d6111b0f14040d611233c14040d65f110f14040d6a10f14041e176
  | 6, 2, 6 => 0x110f1404400d6111401040d20611890f140410614040d20176360011671412045116d0f0d0c156113c14040d566116d0f0b140461114040d2420611690f14040d60f3c1401040d63a110f1404106001129140d0c5110f14460d0c6dd110f141204600115914040d5
  | 6, 2, 7 => 0x11140d0c3850f14046c0d17600110f041015511a00f1412046000f3f1412045110f71040d156110f120d0c156110f0b1412046de110f14040d6110f14041ec46b20f14040d1760f14040d1017600040d152017549110f14042a6119a14040d206110f140410156
  | 6, 2, 8 => 0xf0b3f14040d6110f141e0c4865f110f14ab0d611890f1d14046110f141e0c1563a0f1412010462c11040d152060f14120417996491114120420649110f14720d611140219040d60f9a040d15176110f1404b90d60f14040d17e0611a40f14040d6110f1404df0d6
  | 6, 2, 9 => 0x110b02040d5110f14040de16b10f14040d17600113e1412045000f12010415509110f14040d6110fbb14040d6110f141204986111402120410600110f1e0c155110b1402040d60f141201041562c0f140d0c176890f1412010461129040d15176371114360d206
  | 6, 2, 10 => 0xa90f1401040d60f14120417346110b3e14040d6001129120415511890f140d0c6116d0f14120c6110f14041ea861114040d204e611aa0f14120c6111402041e0c6490f1401040d6110f3c041e1563a110f140d0c6000f14042a175111d02040d176110f140410176
  | 6, 2, 11 => 0x111d0212045110f120415286110f14040dcc6110f0d0c15396110f14040d21600110f0d0c15549110f1445046110f141e0c17600111b14040d5371402040d1761419040d201760f1404350d176a90f9a14040d60014120420175110f14040d8f6111d140212046
  | 6, 2, 12 => 0x110b1d02040d6110f0b1404106a9370f14360d61114040d207a6115814040d206110f04440d1565a110f14720d6003a0f14010452c111412042062c110f14720d6110fe214040d6a9110f1445046114b0f14040d6a9490f141204649370f14360d6110f2214040d6
  | 6, 2, 13 => 0x110f1404351769a1402040d176d10f14040d176113c140d0c20611cb0f140d0c65a119314040d6113c5802040d60011140204105110f140d0c4c63a110f144604611711402040d6110f14041e996111402120d0c649110f147c04611a10f0d0c15637118614040d6
  | 6, 2, 14 => 0xf0b14120104600110f700d395a9110f041e156110f144591046110f0d0cb5156491114040d656110f1d0d0c1563a110f1204156000f1445041756d0f040d151765f370f14360d6002914040d1750f1446040d17600117102040d549110f041e15611b30f14041e6
  | 6, 2, 15 => 0x110f0c2a155111404361e2062c110f1445046112f14040d1760014040d3817500140212010451129040d0c156a40f1401040d62c112914040d6110f1404447a60f12040d15176110f140c2a15611890f1204156113c0212040d6110f041f0d156001114021e0c5
  | 6, 3, 0 => 0xf041e15175110f9a14041e62c1114040d3865f110f3c700d600113c02041e5110f95040d156110f0b140d0c6111d02040d0c60f14041e17636110f0b1246046372c0f14360d60f14041e15176490f5814040d6113c1402041e6001167140d0c514040d0c20176
  | 6, 3, 1 => 0x110f1204151760f3f3c14040d63a0f14040d176116d0f1d140c63a11890f14046000f3c700d1750f140d0c179964911140d0c20600112f1412045110f4a040d396113114040d176500f1412040d6110f14040d3d6110f1407040d611a00f140d0c6110f14120c106
  | 6, 3, 2 => 0x110f1d14120c61114040d39206110b2f14040d611140204440d65f110f040d156890f14040d176110f1404b01e649116714041e66d0f14120417611e30f14040d6110f14040d346aa0f141204176a9110f1484046001114040d5553711040d152065f0f5814040d6
  | 6, 3, 3 => 0x1159040d155110f041e15d26000f040d15175113c02040d3960f1412040d0a6110fd8141204611ac14040da860011311412045ac0f040d151760f04360d15176000f0b14010452c110f3c700d60f14040d48176110f14040d436e4110f14041e637110f14361e6
  | 6, 3, 4 => 0x5a110f040d156a10f040d1517600110f0b460452c110f1412736110fe5040d156110f14041e4e649110f141204600140d0c201751114020d0cb56111d14020d0c6110b3114040d63a111402120460011290d0c1551102040d151761114040d1020649111402041e6
  | 6, 3, 5 => 0xa9490f140d0c61114040db520649ac0f14040d63c14040d2017600500f14040d5111d14040d5560f14040d174c6110f14041ebd600111d020d0c500110f140c1050f1419041e176110f0b1204156110f1412da046110f041e15c46140212040d176110f221445046
  | 6, 3, 6 => 0x110f5814041e611a10f3c141265f110f141204611951402040d60f1d040d15176111d311412046113c1d02040d63711141204206110f3c1404106110f14c2040d6db110f1412046141201040d2062c11140d0c2060011021204155001114020c2a51404440d20176
  | 6, 3, 7 => 0xf141204175110f7814040d6110f1412041c6110f14040de76000f1412010c5110fe614040d650a10f14040d65f116714040d6001402041e175
  | 7, 0, 0 => 0x11a20f14040d600110f149e040d6002c111402040d6a9110f14040d0c700110f3c140d0c6116d0f1404360d711aa0f1404360d749110f14040d0c700110f14040d7a600001402040d17500110f5814040d6002c110f141204600bf110f14040d6002c116d0f1404600110f14040dbd6000f1419040d176
  | 7, 0, 1 => 0x110f14040d1799700110f14040d39649110f3c14040d700a9110f140d0c60011ac0f14040d60037110f040d1560011a10f14041e60049110f140d0c637110f14040d1572c110f14040d0c73a37110f14040d7000f14040d0c17600110f1404361e611a10f1412040d7110f1412040d10700113c2f14040d6
  | 7, 0, 2 => 0xb1110f14040d60037110f1412046001114040d2017600110f144a12046000f141201040d6002c110f140d0c6000f1404440d17600110f14040db56000f3c14040d176110f1d1404360d75f110f3c14040d700000f140d0c17500b2110f14040d600110f14040d106000011040d15205a9110f3c14040d7
  | 7, 0, 3 => 0x5a49110f14040d7492c110f14040d73a110f1412040d70011d10f14040d600a90f14040d17600000f1401040d500490f14040d17600110f1412010465f49110f14040d7b111a10f14040d70037111402040d6000011141204205a949110f14040d711a10f1d14040d72c110f3c14040d7110f141246040d7
  | 7, 0, 4 => 0x110f041e15511d10f1d14040d7002c0f14040d176116d0f14040d17711aa0f14040d17700110f14041e156001114040d0c20600001114040d38500110f12040d1560000370f14360d5a92c110f14040d70000110f1445045110f1412040d15700116d0f040d15611890f1412040d70000112914040d5
  | 7, 0, 5 => 0x1189a10f14040d737110f3c14040d70000110f040d155000f1404700d17600110f14041e17600110f04360d1560037110f140d0c600110f144a0d0c60011890f14040d600116d0f1412046110f1404360d1575a2c110f14040d70011aa0f1412046003a110f14040d60000110f3c700d5110f1412040d177
  | 7, 0, 6 => 0x110f1412045116d0f14040d0c711a10f14040d17711aa0f14040d0c70000111402041e500110f1d040d15600110f14040d17600113c14040d20600110f14040d4c60011140212040d60011a10f040d156a9110f14040da872c110f1404700d7000011140d0c20500110f3c4a040d6110f0b1412040d7
  | 7, 0, 7 => 0x110f14041e0c65f37110f14040d700116d0f1d14046000f14040d1799600491114040d2060011140204360d60011a10f14120460011a00f14040d600110f141204106110f1d14040d17700110f0b14040d6a937110f14040d70000110f149e0450049110f4a040d64937110f14040d700110f1419040d6
  | 7, 0, 8 => 0x110f7114040d600110f14120d0c6a9110f1404b00d7000014040d2017500111d1402040d6110f3c5814040d7372c110f14040d700001129040d15500116d0f140d0c62c110f144a040d7110f0b1d14040d70011aa0f140d0c600370f14040d17600110f1d141204611a0a10f14040d7000f144a040d176
  | 7, 0, 9 => 0x110f140d0c549116d0f14040d72c110f14c0040d7bfa9110f14040d700110f14124604600110f3c14041e6110f1d14040d0c700000f1412010450000110f141e0c5110f3c1412040d7002c1114040d20600a9490f14040d6000f9a14040d1760000111d02040d50000110f1404105116d0f3c14040d7
  | 7, 0, 10 => 0x3a110f1412046006d0f14040d176bf2c110f14040d700aa0f14040d17611a10f3c14040d700110f040d151760049110f14041e6110f14040d151770011a10f140d0c6a9110f1412040d7110f3c14040d39700110f1404440d600110f3c14040d649110f1412040d72c110f1404730d700110fcf14040d6
  | 7, 0, 11 => 0xa9110f1404360d700110f9514040d60049110f14040d649110f1404360d70000110f12041550000110f140c2a549110f1404ab0d7110f3c1d14040d72c11aa0f14040d7000f1412040d17600110f1412041562c110f14040d7a70011890f141204600a9110f14041e600110f140d0cb5600110f1d140d0c6
  | 7, 0, 12 => 0x110f1d9514040d749110f1d14040d700000f14040d17500ac0f14040d176000f1404360d176b2a9110f14040d70011a10f3c140d6005f110f14040d600111d3114040d600371114040d20600110f141204176110f1d14041f0d7b249110f14040d74911a10f14040d700001102040d15500000f14041e175
  | 7, 0, 13 => 0x5a110f1d14040d700110f14040dc46000f1d14040d1762c11a10f14040d70000490f4a040d5000011140212045b1a9110f14040d700110f0b1412046005a110f14040d600a10f14040d17600110f040d0c15600110f1404701e62c110f1404360d7a9110f1d14040d7110f14040d0c15700111402040d176
  | 7, 0, 14 => 0x110f141201040d7110f3c14040d1770037110f14041e600111412040d20600110f144a041e600110f140d0c17600110f14040da8600111402040d0c637110f1412040d700110f3c040d156110f144a12040d737116d0f14040d73711aa0f14040d70000110f0d0c15500110f140d0c48600110f140d0c156
  | 7, 0, 15 => 0xf14040d1517600113c1402040d649110f14040d4c73711a10f14040d700111404360d20611a00f3c14040d7110f0b3c14040d700110f1445040d600001114020d0c500a9110f040d1560037110f14040d600110f3c14120460049110f040d1560011b30f14040d600001114041e2050000110f14120c5
  | 7, 1, 0 => 0x37110f14360d6b137110f14040d70049116714040d6002c110f040d1560049110f14120462c110f14040d15737110f1d14040d7a9110f14040d17700000f040d1517500110f9a14040d63a2c110f14040d700110f1401040d60000113c02040d5000f14040d1763600110f14040d24649110f14040d177
  | 7, 1, 1 => 0xf14120417500110f040d15c460011aa0f14041e600110f14040d4e62c110f14040d17700110fc314040d60049111402040d6110f1d14040d24700110f040d15d2600111d14040d20611aa0f1412040d700a9110f141204600e4110f14040d6
  | 8, 0, 0 => 0x110f3c14040d600110f140d0c5110f14040d0c600111402040d500110f1412045110f14040d17600110f040d155110f14040d156110f1d14040d611a10f14040d600110f14040d5110f1404360d600110f14041e5110f1412040d6116d0f14040d611aa0f14040d6
  | 8, 0, 1 => 0x1114040d20537110f14040d6110f144a040d6110f1404700d62c110f14040d6000f14040d175a9110f14040d649110f14040d6
  | 9, 0, 0 => 0x110f14040d5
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
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe5c3061fcb860c000000007f2e183001a3cf9e00000003f970c1800d1e7cf
  | 0, 1 => 0xf00fc0001f47e036a92fb9680d1e7cffffffffe03479f3ffff0c797ffe18f2
  | 0, 2 => 0x3cf9ffcbfffffc17f01e87d01fc2fe5c31e5fcbffcf7fff0c1800d000c2
  | 0, 3 => 0xae483040ab68234abfafff780d000c2f00fc01a00000003f97ffff8701f80d
  | 0, 4 => 0x1a001841c007c00280f806a80a0010f00fc01bfffffffc000000007f81fff
  | 0, 5 => 0xf00c0001e03f8043fff0c797fffff3df00c000000079c37c17f01ef82fe03d
  | 0, 6 => 0xfffc3061fcb860c2a92fbf78001e70df00fc01a00079c36802f000782fe03d
  | 0, 7 => 0xfffc3061e01f800006800617ffe1ff20fa03f85fffffcf4000f00687d01fc2
  | 0, 8 => 0xfa5fee7a1c007c03f97ff9ed525f7ef0003cf9e1fe07ffff970c185525f72d
  | 0, 9 => 0xfa03f9e00079f3fc17f01e8001e00df1afc1841f406003fff0ff900d007c2
  | 0, 10 => 0xfe5ffffe1fe07fc83f80ff787f81ff201a3cf9e03401f0816804617f2e1830
  | 0, 11 => 0xfffc3fe41407dc34000f006800000000fa03f9fffffffffc17f0187ffe1830
  | 0, 12 => 0xf00c00001fe07ffc3fc0ff97807e000000000001fe07fcbf97ff9e8001e00d
  | 0, 13 => 0xfe5c31e5fff860c3e93fb96d525f72dae4bffde00079f3ff97ff9e80000000
  | 0, 14 => 0xaa4befde03479c37fff0ff900d000c2fe5c3061fcb860c3fff0ff907001800
  | 0, 15 => 0xf05fc07bffffffffc03f006ff2fff3dfffc31e40000030bc03f00007d01fc2
  | 1, 0 => 0xff03fffe0180000000f0007f2fff3df05fc06014005f0bc17f0187ffe1830
  | 1, 1 => 0x51b401a557d7dfbc0000000782fe03d50140021e01f8003f97ff9ef8060000
  | 1, 2 => 0x5a0118400078036bfa0c102ada08d2f00fc000ab6820403800f80782fe03d
  | 1, 3 => 0xfffc3fe55c97fcb406800007d2ff73dfa5fee7a1f47ff3c00003e1000000c2
  | 1, 4 => 0xfe5c3ffffffffffffff0c187f2ff830fe5ffe7bfcbfe0c3f97fc187ffffff2
  | 1, 5 => 0x1a001841f407c03fffff9ef807e7cffe5c3061ff5fff0bffffc18000007cf
  | 1, 6 => 0x3c01bfcbfe0f406800007ff7f820fe5c3061ffffffcbffffc187f2e1830
  | 1, 7 => 0xfffffe7bfffffffc06803e780d1e0000fa03f855497dfbeafafb96fffe1830
  | 1, 8 => 0x15fd7e0800000061782e0030afebfe5bfcbfe0c0000000687d01f00
  | 1, 9 => 0xfffc306000001f3c3800fe1000007c2f1afc001ffffe0f7ffffc18782e0030
  | 1, 10 => 0xfe5c3fe41f407f083e80c007ffe1ff200100021e0b800c3ffbfff7fffe1830
  | 1, 11 => 0xaa4bee5bffffffcbfff0f987807e0c2fffffe7bfcb87cc3fffff9effffff3d
  | 1, 12 => 0x501401a5fff87cc3f970c187ffe1830ffffffe41f407f3c00000068001e000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdc3cf2effde4902f74c5141e6065974010db7e99a020a03bb0820411e18688
  | 0, 1 => 0xfd0fc5019f1990deab2eb9619f9a68befcfbff8227befdfffc9245e68659f4
  | 0, 2 => 0xdf7ef98028a0cc1fb01fe7c09fc0eec24917dd9f7df3ffc820408982083
  | 0, 3 => 0xcc08b2c8aa68a34fbf2eff600800080fd0fc56f9a1b6fd33037dfbfe39394b
  | 0, 4 => 0xcd010501bd62fd0e2a22212081a2013fd7fc517df977fb040c100181781d7f
  | 0, 5 => 0xcd0d8501fa7f8a4fffc82447ffdd72ced03050045861823f5ff15f9027403c
  | 0, 6 => 0xfffebaf998000002ab2eff60006db74fd0fc506001befd3b42e1407ebfe2ac
  | 0, 7 => 0xefc20811da1f0a0044d1469e7c6dff4cf8dbfe9ffff7df0c1c900581401d40
  | 0, 8 => 0xbafbae599d027d03bb2eb965567ffff0009b7c8058075f33033cbbdd7df72f
  | 0, 9 => 0x2f03a9600028a0ff53f15e00066037fd3fc5079f001003ffccfe401c08680
  | 0, 10 => 0xeecfbff8050075d00b00eb601781d7c33f30d1067e61a211411469ffe10408
  | 0, 11 => 0xffffbff915135c93343715be6809bc002803aeffff77fb3f5ff14467c00400
  | 0, 12 => 0xfd03050005e0102c0bc0ea47e87fbf4000cb2e805007503fbfefbe7eb9a28b
  | 0, 13 => 0xcc0cf3efba7965d3ff3fbd65567df7ceecbbfd8001b6fd3ff2eb966686c280
  | 0, 14 => 0xaacfbff867e61823bf0cfe4001a28d3cc08a249981165933e04fe066001940
  | 0, 15 => 0x307a8059ffff7ff3f5ff15ff765df6cfff208160008a34ff4ff141efd8bfc3
  | 1, 0 => 0x2f03ad9fa1f0a0334371407767d72cfd0fc56915027f03f5ff15e7ff9240b
  | 1, 1 => 0x1134412757975eb37405140183f797fdd354527fa1f8a4fff3fffe66808280
  | 1, 2 => 0x5530518660fd80ffbf082042a982083fd0b8500aa68804f3a04b801839200b
  | 1, 3 => 0xff833f81dd977db044c00005567d73cbaffae799f1bffdc0004de000002083
  | 1, 4 => 0xcc0cb2efff9ffff3fffa21e7fe7e688ffcfef59fa1f8a03f43fdfa7fc7fff4
  | 1, 5 => 0x3000079f027d03ffeefb67e87fbf7cc003281ff1fff03ffff34400001977
  | 1, 6 => 0x40079819e5dccfc82047fe7e688fd020001ffffff23ffffffe66064000
  | 1, 7 => 0xffffef59ffffffb00bc020599f9a688fff33f9155977dfeefeeb967ffb241b
  | 1, 8 => 0x44027df971a20000042998390008efcbae59dd9f1820000001be7c09700
  | 1, 9 => 0xcf8cbae80000000f3004de00006dbf4ffffcd11ffe4902ffe3f340183f403c
  | 1, 10 => 0xcc0db7e99f0aff4f3e00ea07ff9868800300026001900d3ff3fff667c6c680
  | 1, 11 => 0xaacfee7ffffffff3ffccfa47e87ead3fffffff9dd867d23bf2eb9677e7df7c
  | 1, 12 => 0x103451a79f135c93f1facbe7ff91d48ff8fff819f027fdc01c00058006fbf4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 232 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 232 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 232 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 232 then wireAt i else 0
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
  | 4 => 18
  | 5 => 989
  | 6 => 2341
  | 7 => 515
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901fbd52c55e25feed9bb627323b877c479a69fc391929d4a4d9161d164792e9c556adcfa6563425bb5608bae256081090a4f3fe27135d13479279c4dab10ca23a9005c271f
  | 5, 0 => 0xef46d2c0eece0ea0e9fa01c0e5490940e31bd630dc4602d0d7d05400d3bd85e0cf53aa50c94a4800c8701ff0c776f4e0c39d32b0c021f4a0ba250530b9d56de0b7e6f1f0b3744290b1ff7b50b183cd30ae520680ac1b0090a16fef909b585890990fd150950590808d8015408d26a5708488fd70821a2b407433e02073a8aef07376f06070c78d006968bef068d55f706666ee20574c4050500253f04bfb48a043257fc040405ed03d81bcf038bc5380383484003321eaf02ff9af50287d9bc027c6fe1027a0d2c01fa217e01c11a8a01a6f0bb018304950174bb57015ec82100ad24cf008cf767005d1ec200541227002c5c0a002a5a390012b15b00072d36
  | 5, 1 => 0x20e18585208f382d202872801f8bd85a1f87dcae1f7f21bb1f5a9c301f16380d1ee456661ec927981e57a51d1dd4d9451dd4c7581dc10e181d85073f1d5224571d064ff31c687d771c4321151b28fcef1b1b4dc01b05ee071aadf1911a92a5a41a34b9861a2e259a19e4b94619837b441933f85f18fc1ca918d8e38a18541d751808b74c17f20b8417b1bde217ac2d6f172a9f421713e85716f97c031657662b15d81c6215b47d841512833914ed397a13ff38a713ab3b0613a67896136394d9136326ed133b188112eb204712e6d9b512c9d83612590d5d1215d6141153bc5c114131721133b43f1119cc7d11034de5103ab2ed103326670f99d7b00f2e1f4e
  | 5, 2 => 0x345a1128343959f2342dea473381f5b332f3ca58329983fc326f312831d9831c31a27a45319eabda318951a9317c0cbe31549d9b30ddff3030cfefef304176892fd44b0c2e8120272e6231302d9bc8892d86872b2d72d6272d15268e2d0a17ab2d051e362cfe7fc42c9f0b812c4ce7c02c123da02c01e78e2bcf46b82b89aa1f2b41e8122a089cbe293a55a628f81fa828efb2be28812d152880a94d285f7cc22818841f27b9bfe1271c148126d2fa9e26b54792263b70bc261a36e225cd52ae252ff263252dadda251faf6a2515df9724f22c8024a80fe0242a66192409e63023b19205233d5e99232f49252214ec2721c9711421b0e6252116a7d420f4f781
  | 5, 3 => 0x4325aa3742e82fb342c5acaf42b8add2429830834206451c41d238bc4122b40e41179fd24101cad440fccb7b404c1dbe402a9ada3fbdc28e3fab73c93f73e6823f4f968e3f47ba243f2ea1053f14726f3e9508f63e8cf29e3e89b7923d941f613d88b0413d4fae3d3cb8897a3c6db55f3bfa6cfc3bb5d1ae3b78296d3b3f225e3b12b7d23ae701593ad573e23a82c7723a78543c3a4233ae3a27bb9c39dccaf9399c60293982813139448aa3392b0e6a38aa89243890f40d386c629e384b145137c021cd37bcaef437bbec9637a7c944373e915937160e17370c5b163709acd336c18a5736868e6e36846ebd365280ab364724a536349eed3598f60b3574b181
  | 5, 4 => 0x5479190553851475536a0a80534ea9c4530590bb52f6de4852f1cb5c52b9fb645253734851e7c38651befa8350e9b78250d7d76f50ce5d4850c63043505cba9a4f8e8e404f6731104f3681184eda9d7f4ed383dc4e2018804df2210c4d87b32a4d838b774d7c87c94d5e76d44d5cb8564cdc0cfb4cc3699f4cba67b04c342a904bf240b24becacf24bc6e3174b96083c4b8d1f8a4afcf3d24afb293d4aa21cfe4a8ab5dd4a1f895549a89f2449a0739f497a1ed14940862f48f23559478fbfd84769561c472e25f746c07aba4671aa6c45b9be5a45ace20f457c3e25457724084507ba3444f1175844b93082441fe1cb43ee72934393fe12435fc70c433db3aa
  | 5, 5 => 0x632adc6c6320cb5762ecf1fb62868bef61f99b7e61de6bec61995bae615e0eb6613af937613610b660ca080460af8c33606e153b605c4ccd5ffcd04e5ff4b9f65fd5b8075f694c9b5f5a4d3f5eecb0505e97e5595e6a6e955e45dc735e407e805e3f9b325e2e0e305e221b615e0bbb295dff4b715ddbd00f5d7e29c35d4762405d3e61dd5ca6e9b65c3112f15bea1d1a5bdf60645bab21a75b6bcf605b4a1f0d5ab6bfe55a56e3df5a2ed66d5a23ed0e59f9b41e59d602b559c460c8599be9b25982d09359302b20587118875859df6257954a12572b644c57122d31568402c2565aaf445615c92d55e8765455a3ce4055852426551419a6549ac95854877b0d
  | 5, 6 => 0x7400b84973e6828373c83a7773b0c00f737c129a736185e5731cf6f172eb7d7b723d966c71ecc13071c481f270ffa87470e2022370e1439270d8325070b681fd7004212d6f98b3276f03fba86efe5e576eb248e26e8aa6df6dbe3a0e6d9bf1e86d7338de6d1f35a16c6f13c16c245d7f6bc02e716b80a9596b4174746b0583256b0137bc6af3a29d6ad88ac66ab6d05c6a943b576a59fcb169f64402687803d3686970ca6839e198682842126827ab436808ddca679e09386787014e67753096671f8e1766ac8af0669df12d66957934660f5bc465eb407165b73a1a64ef2ee664eab299645163e263e29e6363c53abd6394b5bd637d9b1b63780e63636e8028
  | 5, 7 => 0x82ac164c82924d6a8246c1768224f7ac8209775e81b3d79c815b48c4809b275d804ca60c803f6fff7fffa8197fddf7c67fb5a5867f95d5887f89e2b97ef7878e7eb8065e7eb61d117ea593707de578b17dc403d97dafabda7d8d03ee7d8a34257d45345d7c84ef827c7656dd7c3ec70a7c2ab3557c1f47d57bcc89267bac93557b9f4e597b84b6357b617b767aef09347ae11e407a97f2787a43743379f9982779e77e9579dca5f179cd6bc97977217379200722787764c1785e46d878519c7277c2769c77a1e62b7739cf9a76de1a8476dd75d176bce0aa765ff4dc763c43c875fba60575a188597569191b751f51757513bf9074b205777495f535745ea5a0
  | 5, 8 => 0x92b4184b9298e8cc926f188392634987924c7a0b92120c369200225691a96801916f34c890e34b9a90acaaf9902c1d6f8fee56508feb91488fc289f78f30abc28f2fe06e8f2219c58ea285ed8e4bd1cf8db2f7f18c6d752b8c2baa488b4a0dad8b3123778b10bf1b8b105b0a8b0a0cdd8ac87f808a81054f8a58eac38a4a082e89f632d989857750896e83048960a2ec88b06377887f5fa9887adc3388663c83883a5fe1879c11598714730c86d0ae98869fe1c3865fe6c88656418f865060a4862f4aef861b28b785a849fb8547d22b852ba03085271be484c60a3984971abb83d106a583a000598380a6c083475ce5834559c88337b7ee82d9205782c5d60e
  | 5, 9 => 0xa2dd9863a2d66569a2c62570a23928b7a1e94c0da1a53fbca14070aba12224c1a083e6729fbcb6859fb61fc69f7f29479ef4cfa09ef1fb7d9ebb2d1f9e7c4e1d9e15c6019dbda99b9cc8838e9cc00cc49cace4569c9cd2af9c91fea19c68b5c79c5b8cba9c430b059baca1219b48673a9b44aa669b23708c9acea3769a5327d0995c899a9945de309903374698eee3f098e11cb998b3bfd59838f87b9803db6897e08ee197c944179747402a9713ad8a96cc25ab96843c07964d089695f96385956af1dd95635dac9542d97a95348a199520e4dc950b7dca94a2c5379493a9e4948ece24948701ab9483fdf994471f5e9410476893f241e093ba9ea193347581
  | 5, 10 => 0xb6792315b64bbc2cb640b986b5ebc551b59c7568b5427a8db46a0951b469d263b41bdfa3b402c684b3c53155b33998dfb2d74e17b0df9a02b0a58822af970908af341f39ae2bee29ae1305e7ad881b03ad20616facdd5addacc34811acb77915acb1d505ac3067f4ab87eba6aadc7197aab4e419aa98ab1baa661367aa182acfa9f99167a9e72701a9e57264a9da91b8a9a9992da9840ffca936d649a92af374a8b0e1c0a807a91ba7db359ea7be08e7a79ad794a7680dc9a756d011a7548224a740063fa6d3b7ada6c65d3fa68cb6eda5d607aea5abe145a585999ba53c8c18a50e0bf3a4af243da49f7f46a48506e9a4599ddaa3c5d8e7a391b9a0a2ef226f
  | 5, 11 => 0xc7542152c6cffd27c6a45370c6726352c6097e28c5fb2c88c5eecebbc5a6aa65c59835e7c56e0e2fc543b02ec48797c0c444434cc43dae2bc36bcc95c34ce748c33a39f0c30ae191c305114ec2e69160c2dd4d63c2c55b26c22f6a18c225bcb6c0fc8e80c0b4d6c1c04e948fbff87ccbbfe2575ebfa4d19cbf8a8d30bf5d3644bf55ea1abeadd034be14abaebdffe925bd6c897ebd467f62bce70b4fbcc1fb2dbca93bd9bca3964bbbebef9bbbd4c586baf6ae0fba59df90ba46ec76ba1b872db9d9bbbcb9bc4618b96a154fb94ac24db93713f3b921b422b917d6b2b876e033b85710c0b83be141b831667ab7ad5e91b73e1821b6fda74ab6c38a75b6ba3396
  | 5, 12 => 0xd9462972d9258961d8fb9e0ad894d366d88892d7d8656ea2d7ef3f4cd6f65520d6f649ecd6ba86dbd69232b8d686d6b2d5ab395bd56eff25d44fe6e2d431f7ead3e23b3fd3df7b04d39115ddd2d1f7b4d2943c96d216f84ed1de5de7d1ccf1cfd1a99160d19247afd169d9f6d1363c51d1133626d006ea9dcff0a382cfd6fba7cf7dfbd2cf11921ecead46cace6e6905cdf665c6cdd7bbaccd762a55ccb7cd27cc9e7fd2cc85ce39cbd7abfbcb77f83fcb582841cb4ccc3bcb1f9c79cb184fb0cb165cd0ca9e9da1ca5116a1ca3fb9fec9f7c3a4c9b0d7a9c9a7cb6ac9923dc3c8ed4b0bc85b0dd4c83e2fffc81413a3c7ffc392c7e425ddc7ddaa61c7dc212c
  | 5, 13 => 0xe9140821e8d81c05e8c69b1fe8af37a1e85f2568e7bfa2fae6c44a33e617d70fe5ef5f18e5db76aae5d979d1e5c3fd9be5ac0aa4e5aa777ae4f8e28fe4e9c926e4bb1c43e4b4aea0e47f23d0e46cd8a6e45f93d8e3c1c959e38b75d6e2dfe152e29c3e95e28d2eb9e2630d46e1e2cbd2e1c43472e194c4a4e1607c2ce152d3d5e13c2d0be1201264e0e33795e0cc8aade0c4fd9ce08c791ee05b7550e03f2963e00cf3ffdfc7c81cdfc23dbddfa32022df6ffbd2def088b3deae46bade766b04de316b3cde176b45ddc752d6dcde0780db59c1c8dacdbff8dabf65f0dabd6e55dab289a5da733140da6754e8da3e5bd2da067800d9ff5e5dd9bed818d9ad3c02
  | 5, 14 => 0xf621e6c9f5f5a197f5554d19f4b1ea82f488bf2cf471df5bf4686179f45aa78ef41f20acf3f5bd6ff36c4e4cf333b5c6f32a6082f3113736f2f1ea55f2dcc265f2b7181ff2a10b17f29567ccf283d159f2529815f24f09a6f24373aef22f3d77f22a31a4f2277593f2214f01f2092bc1f1d35129f1d1cca8f1a3ac7cf18358eff1724ac1f0c9fc47f0795976f022270df021cdc1f0150e22ef5a2eb3ef3d2e97eecbd261eec8ee78eebba414eea19148ee56c38bee1b48c2ee029520edd6ba0dedc02e78ed8237eaed5fa2aaed2e9edcecc1a277ecb9e661ec153de8ebd5ba49eb366f15ea9a57f2ea94bc2fea9071f5ea7d7fd8ea551263ea33f469e9a4b474
  | 5, 15 => 0xffde325cffb48858feb27e4efea7ed1bfea3bdfdfe6dc03dfe45ced8fe27c7bafdda022bfd7adeb8fd579e69fd3bb8ecfd3a7028fd296940fd18a1bffc2535adfb8bd0e4fad6a223fac6c377f8d8e1a2f863ea77f821316ef7cc3107f763577ef725dcfaf6f65b19f6ca53c0f649f68af63ad66d
  | 6, 0 => 0x728aace06efd96a06eb4e7b06e75c3a06d6cd3f06b29349069d02690663b024065e48b80658a6ad0642b826063becaa06289bd10618b573060fdb49060de89705ee31b205c1d47605bfe30f05b0df5e05a604170578eca70514b3d4050239e704ef4e1e04c01d730496729d048f4957047f43f1043d00af043c24ca043b779204362bd2042f0bce03d1223d03b86fbb03732ac503600225035f4dfa035c14120336d243033350e5033084f203138d6303110f5002f920e902b3f8ad029a86610292e66d028126430280f063027c6fe1027565e302705c5a025ffa9d01fab9ea01df929b01c0ae8f015456e80106404d00f7b9a500e9e491005db616001d64ce
  | 6, 1 => 0xd94723f0d6df93c0d6be9a80d59fc0a0d40b1f30d2b81f70d02b7ca0cfb6b610ce3a4770cd5b6210cd3f0830caec5ce0c3ac9150c2a1dd30c14f5d50bf2d4d40ba7065c0b768e190b4b2d6b0b04c0d00afd82840aea6c850ae759fb0ae321810ade87150addd8b70ad595070a8a4f0e0a80f2340a7a0e600a6110d40a60b3610a26239b0a09a3300a03e2b509ec53e709e2bbbd09d5680009c96b1c09c16d96099ad094097b66250974d4bb095f6f720942989b090d6eb408d8769f08b8020508a949e408a877ea086a275f085cc54b080bfcbf07f5eb1507cbafd707c8e67707c8b25707c0faa8078c570b0772ae08076c23dd074b16f907433e020736c062
  | 6, 2 => 0x14d7b51a1495c97614731b461469b9c61463a74f144dd237143340301424f735141bd5751406f3c513c9812313c9711013c5f32c137692ce13711278134f0d691337f341130995df130201851301e52612b9fd4d12b8615112a8ee771288ee2a127d487912565b5612564ce21233ad231201859111c48365119299121141317210f9aea210e9d43d10e5398910d02a87108c470f1070a54c105d5473105287fc10273c721008f6b61003a36a0fe263470fa97ca70fa39d7f0f9bc9eb0f99d7b00f690af50f67519f0f528fb00f46d4390f2df21d0f14f6730f0bfb1b0f0a69570ef46d2c0ea5cec30e97e0e60e616e2f0e5acd930ddb4a700dc07dda0db94e03
  | 6, 3 => 0x1c8d6d621c6b2f8a1c6200b61c57d3141c30c48c1c27b8bd1c204c9e1bd0cad71bac5eff1b9dc5711b95e2811b716d8c1b4ac88a1b3ab03e1af96f9c1af8ceee1ae9aed11ae49aed1ab6e36e1ab175cf1a93696b1a6c6a671a525d171a1517b319f57c10199f39401949af1519435912191b5bbf19142d201904b32b18ec160a18ce8c0b189da5cf185eba48180e40ae17e28e2a1792c8a71791d0991752c8151743637d173153cf17260a01171bb45e170b7d6b16fc842316f49d6616f24c1216e0048016dbe4e816ace8fd169f858c167f9671166c11a616323153161d4ee515fcbe8715b1772f159ef96015982d791578c5de152a45d114e32b0914e17f6b
  | 6, 4 => 0x24069c8d23c2c0ad236f8275235ed6af2356c57f2347737d2316471122f7a82222f10c1322a99ccf2257532d2243e26921f76a5921ed36e921c6893b219d1a5f2199f5872180da6d2169196a215f04ed214bc1e1211f045b2115b8de2104986a20fd10f420e61dbb204e41f82049b752204089a81fbc84251f9db1c61f8726571f7108561f55dfec1f2ad39e1f16380d1efd1eee1eed030f1ed749601e8bef141e869cd11e69702e1e618fc91e50a10f1e47b0d11e3bac671e33f1491e2ba0b81e29e5df1dedd7871de176551d8a038e1d86fc4b1d825a8b1d6fcdc81d6c0d851d39514a1d245ec51d189e651d11d1f31cd6d2541cd1c9521cb3947c1c9ff0f7
  | 6, 5 => 0x2ab1f8be2aa85f2e2a51d5e52a4be9df2a143dd42a01ccb429da46e329d57b0529c3318f29bbdef929a354c32992f3a62965923b295db26d294dd13829141a62290f041828d3472a28c7924328a9a4f2289e87ba283a925227da73d12795355427772905276b24d7276808e827477b7d2729d2b42724a1d326ec1b1c26d7e46526d4a99926cf288c26cd6db326b547922696846e2683fb59267fe363264f9a5c262f66e02627e4cb2611cae625bfc91825bdec5625b95ee125b71e3c258c480e256f68e025500662254f218d2535f11e2515df9724f689c124daf21d24d52ca624cb56f3249b183d24683b752463b4342460e84124159d2424157c5a240d8b88
  | 6, 6 => 0x32519b9532512a9432459d3f3241397e3235091b321bd09f31f5e56f319eabda318dc2c43182cd6d3152f94b3116bba03100485330e3bb0230c4203430b117c630adda623084056f306478043014fc942fe0ddd02fd51f962fa473fc2f93f8cc2f7e16752f6d956d2f61f2df2f61f1a42f0915632efbc28d2ebefb9f2eb518e42ea1a60e2e9aa8242e9a8ca62e71161b2e2f4aaa2e2b57032e1718722dee809a2dd10a7d2da820352da2906d2d8b7e212d7ff8962d4a72622d2c60c42d133efd2cde55712ccea50d2cce0db92c9d616b2c56ab272c3561912c183f882be4164f2b8bef982b5baa072b5199d62b48ecf92b42ebdb2b25634e2b0f472d2b00d0ed
  | 6, 7 => 0x3954936e39398c843938a8d538e4aaa938d53c2738d448ec38c0c70e38bd86df389c65b438584ab23814857937d9369a37d3d8fe37892bca3783a576376c07f4376485df3758a0b837578c1837540943372d9bce36d177ef36c6fe8536920d29365280ab364af261364724a53623390135f5a7f435dae29e3574b1753571e9f4356b92ae35662e7d3546ebef353c181835361623352f2a30351585553513018234fa32fb34f8b46c34a462df3497bce434637c9f343d5560341abc95340a509433eec38a33d80d6533be143a3387c6703343e39a33388869333516253315d7a832fcf47f32fc546632d3405c32a50cd23275e13832746f503263a5c832559be5
  | 6, 8 => 0x4061416d4042bb953ffa69e23ff7a8783fe00d1e3fd9bb9f3fd749383fd483d03fd137863fb4d4913fa373bf3f63e2d23f47ba243f4269ec3f40ca6a3f1826db3ee601e03ed3abbe3ebdd55e3eaa30213e8876823e85f6523e79994b3e5b67f63e4f75373e1cf5293e0d4ad33df8dc6a3dd06aa33dc9c80e3dad1d9b3daaf50d3d988be43d867f143d5453633cf885d13cc890ac3ca4834a3ca3e9ca3c22e08b3c15c8033bb649563b49ff043b2e37d43af8800d3ae2f7e63acc6e253aa0dc143a8e0deb3a78543c3a6c96df3a5bd65f3a3a53b33a33b4c03a1ad52f3a0e2e943a0388bb39e54d7039ae5ff139ab2092398e074e395e67b7395e60f039589ce0
  | 6, 9 => 0x481aad2a47e1d63d47dfadaf47bdfd5c47ad376f4788d300474b5a80473cff17472fd02a472e25f746f2fd0b46ec485246e3787b469950434696769c468606aa466d2e50465fe3ec463eadf046261df445fee28945f1f10a45d2b7cb45bd03da45b9be5a45ace20f4579f6744543dce64535ec66452392f2451000b344ffc00544ce56ea44b930824489945a44794e5544686d62445f6f7a441fe1cb43d192ba43ccde5443bb08bb43b11064435fc70c43338f9d431deb0142f73de342f19a6e42e8a1c542d0e0c2429af6de428d035442205c1641fb1dfc41f0a53841d9e42241cd0b3641cbb94341cb779e4169a65940fdbf6140d2d5a540b9f3f54069578f
  | 6, 10 => 0x4dc7e76c4dc4ef924da435f84d9f1c664d9f0dca4d9a61264d8796cb4d8640f64d5f819f4d570cb24d2fc3374d2f2b684ca2250e4c9f68ef4c8ec1674c7b51494c7936224c6898454c66e3a84c64cbab4c5fb0ae4c52d1e34c3ac9224c25c57e4c17dab44c1113e34c06f15e4c0581404bf12aa94bdfb7874bc1edc04bb056664b6e0de54b6aeb2e4b64397b4b5776434b2f40834b0b41fd4af656f14aeff2e24ad7f59e4ac2266d4ac220864aab70064a95f1cc4a9023c44a591dcc4a294f244a28113149c04ff549b5410849a89f2449a52f42499a21c5498567bc498510814975830c4961830b494f871c49492b1148fa91e048c1ab40485001e4482544d7
  | 6, 11 => 0x55e50f0855c6356e55ac9802556b85ef555f6b0d554f6acd55372774551577215500f15154ea5b3954e24da654d1bbd154cfc16d54c4ef5e5424eae5541ed8c0540730b453cf60ba53bd633d53b9c923538d4614534617a153322eb452eafd8752e46bed52b9fb6452559912525123475200147151ebccc751c7b8e551b5d46851aefe8d5171b7b9512422d951165cb350ff824c50e9b78250ce08e550c9518450b0460f50a6630e507ef09050321f92500a7aab5009f3c54fe315494faf070a4fa4d6cc4f9374f64f7324a94f6aa5084f6731104f357d7e4f1b7b1b4ecdcc364e9754ae4e94281c4e5cd91a4e54ed4b4e07f6244e056df84dd79d914dd78f05
  | 6, 12 => 0x5bbd99445bb39c3c5ba44ac45b999a375b80af095b73b1e05b0f668c5ad882045abeea005ab570fb5ab2d7be5aa3dacd5a87ab0d5a5a339f5a53c4045a3d037f5a288e665a1cc70359ff6b6759f696eb59cae20759c346e259c0120a59bc7fc259b5fc7e59b08543599be9b259704c87596861d9595e5af259300b6558fdc3c458f594fe58e6f25c58d652b458c2679458c15e0c58af9784586c713e58618538580fb53357f58c9057c0103057b5278d57b46a9a57a41dad57a2a2bc579c512c57715f4357566a2d573d8064573b977156cb950156c7c8a856bde1a756a9acb4569a892456832b8c5673f086565981d8564ca1c7564c93565626f9545606e488
  | 6, 13 => 0x63551b60632c138f62ffb6df62f7203662d40d9262cafbde62c36fa262446dd5623a5b1f623763e46209b01662017ed161e5a07861d85d1f61c8fb6461c0daf561af84596169b13060e177e060c0382e60a891c260a495d36099146460581c2f60439dfb603956e36025fa086011f9b35ff5b7315ff03dda5ff012fe5fd924e85fd200bc5fb4c41f5f60a3c25f4795795f4013645f3ff98c5ee600e35edbaede5e97d1415e7f40f25e4b40e35e434cd05e2e0e305deb9c565d9c9b095d7e29c35d6197275d60696b5d4222545d41bc025d2b41145d2650f05d0363f15cfe4b205cf6ce0f5cce308e5cc8b9795c865a945c4f4d8a5c2760185c1fa72c5bfdf6d9
  | 6, 14 => 0x6add4a646adb23cc6ad88ac66a6259386a4e82cf6a32dbca6a3262896a2972986a1c1bb26a12f3c869fdff2069fbe99b69edf37169ec389869c5f43169a14e6c698d0c2f6980947169762fd46951f2c969402742693f6148693aca896925c4b468cb0d7368b1fc6168b108a868ae632a688f5855687537226874cda568548ee6684073cb682a51de68281ba967ea0b7667d4cacc67d1ce1167b2d6bd679d2b4c67639fa96724cb326705631066d7558c669bb37b6695dfaa666183d765fb51eb65b04c896594f8d265868292655e10cb6554e91f654f3c7a6525e0c664ecbd9864cff18e64b906e264a72dfa64a6390c64a41e316464de7f6421cea563f4caac
  | 6, 15 => 0x71908855717827d37177ff6e717242037152ff17714e9ac7713d1090712a8d6570efda4970dd6c97709d44d6706169b37017e5a06fe9a6886f9c137b6f92c96d6f89a1c16f7717e56f4f171c6f367d346f2ed5236f0625746efe5e576eca9dac6e9a9d966e7eedcb6e5dbf0a6e48274d6e463ba56e3b71716e312aad6e120c296e10e3056dfd2ce96df9f35f6dccef076db314ae6dae51176da3b4166d88dbf46d8232266d6ab4c46d58f2016d5583f96d2157a66d1f6a6b6ce49fc56cdb4d8a6cd11e6c6cc7a71a6cc6979f6cbf40b06ca149256c710d746c6f13c16c4f30ed6c12b7dc6c10cd336be43cfb6b8c9de96b82c1936b7ed6de6b1cb35a6b17bd38
  | 6, 16 => 0x78775daa7824af427818fde078147fc57802507c77e8d6d477d957d077c3088977b7c4e9778f0ba97780337d777e3776776eabe077145f5a770d051477087ab776fde26376fc77b476e9837376ce0da776c323a676a7fdce7627cb17761754db75ca24a175a40bc0757e31b275746e58753b0f24753a3bc7752a8495752947177528074e7511576374f8dff874f0fa4474e8015f74a19af574a13adf7480d3d0747db2937470036073cf4bd473bb450c73ad215873a7b60873810ee9736c0bfb734be359733303c8731d9bc07316c80a7308fdf972f94ceb72e523c272470d28723d966c7234ab517231c7707204dca971fb98f671eae56b71aac0c97190ce8d
  | 6, 17 => 0x7f540a177f2d989a7f162ddf7efefffa7eb4797a7eab3e337ea593707e9593157e528ff97e3570eb7e282f4c7de578b17dbbf3e27da39ca67da1c2f37d9af01d7d95f3717d809bfb7d7934447d692b8c7d674b5a7d20de0f7d12b4f97ce33d587cad49567cab4ef27c8f98357c8f18667c61f1177c5e6bc47c3f84057c26cabd7c1d87db7c0e738a7ba5ef557b8599947b848e5b7b563d147b4ee99d7b47ce557b17bb967ae61a8f7ad3bdc97ac68b0c7ac6224a7abf87967a9622557a776b9d7a61aa097a38d9cf79f82a8c79eed6eb79e457ac79d9cce8798e3d457975865b792fe1c6790be50578f1ea3878e54ab578d526dc78a547bc78a2a6ce78a0a82a
  | 6, 18 => 0x863d0f8f8626ce68860ce71a860be58985be3aa285aab9d7859b272685505a07853e404a852f202d85268809851dafd984c60a398498f1d984920124848319c784691f64845b88b2843bd4ea842e50c9840e858a83fb34b183df523383d8762583c59d9583b67d78839f2b3c837817ed833d4ca78328a24d832851d28320c26b82fada9482dce69482ccbb3b82b2d6b182ac164c82abb2fc826787e28243af01823073c28227ff8681f04f2081dc774381d69f5c81c2b0bc81b0a4018187b92381788a918157da568152b562811c8b7780defa6d80af5cd180abcf998070fc6a8070b39d8047fec380451a898025cf587f9a601e7f95d5887f5dffb97f5cbff0
  | 6, 19 => 0x8e8731c38e66ee7e8e6481688e4f560d8df0f1508da3f5398d9c36db8d3d197e8d14c11b8cf465418ce78f538cd6d4ec8cafea5b8cabab228c5695ee8c44f81c8c2394268bf7695e8b63b0f38b53ba8a8b26358b8b0f0e208b0c90b08b04a2358acfdfff8aa689638aa5ce2c8a6c82da8a51f6aa8a1dbaaf8a162a8289c874a8896ca201894af97989360db78924a1b68922264d891a9e1589126773890f178088e3cbea88dd452488d0988e88c1c1b288bd0565889a18ab887f5fa988625c368833a9b4882cb6918800c9f487c94b2f87930d7b878089a38765ed6c873d1d23873c4a508727aedc8703813086ff6bc486ee49ea86ed849386be98d286b73c63
  | 6, 20 => 0x95d4f211959e892d956a02a79564697995464249953c154d9537d5c594cc472194b3aab194b02044949acb209461285e94580ad794322a3f942fec34940192f0939c72a993805015936ca4019337e70693173b5d9306114b930355a692f895e592f078b092ed4ba092e46e7292dc2d1392b47f7092b4184b92a4d7e892967d77929678d7928b4131923bd7069227074a9223d5e3922202d191ee814d91e870ad91e6738691dc540391c980f691ad54b191a0bc9e9176d39691516de090b151ce9099ead4908c962d9069c14a90090fc88fd54a878fcf85108fc598fb8fa56b4c8fa338c98f7ba52a8f78aa5d8f5573128f3c5aa48ee03dba8ea91e798e878f0f
  | 6, 21 => 0x9e5e2bac9e1510ae9e13164a9dec8b6f9d7a49429d5a4f729d59bf379d4921479d340a729cc58c569c9cd2af9c905b9e9c5e0ec49c588e859c43ad669c2e52649c2602879bf9ff8e9bd872909bafa85c9b5c9c6e9b383dea9b2cf7c19ae55bbb9acea3769ac5089d9a7b68d69a59b1909a2e6e1599fb6a8c99ad331b99833cc8997d9f7d997cc6bd98f9c12d98f1d36a98bc47b198a6a78c987a51009878d25b983da402983789b1982aeafe981c6cc697ff76a097d8addb97c4344e97b096a997a18fab979963eb976d3d3397526026974979bd9747402a97454143970c960a96f43cb396b4274f96a2d67c969ae38d969a48579696f95796454960960b80a8
  | 6, 22 => 0xa471ea3da46ad70ea467a977a44d0fd9a3f289aba3b7df49a3ae418da396808aa3817cdaa3650b98a34fdd95a326ce92a2ffd31da2e1b633a2ce3168a2b11961a2a221aea2920367a27343a0a25fa3a0a25ede49a252f922a23f864ca231298da2117339a20ee60fa1db5db7a1c93741a1afc61ba1a761c1a14cd689a1454acba144b377a104baa7a0f49a6fa0d53b08a0b11f3ba0a4a05fa0999891a08e387ca08716f7a07c35afa0691387a05eb50b9ff48b659ff071979fd341cf9f9a13039f8ff6a49f8f81d09f79acb89f7003209f66b86a9f5dd5099f3f39139f1172df9f098a4b9ee91bf49ee863539edebc499eb86ca49e8f67d69e7c4e1d9e7a7c51
  | 6, 23 => 0xa9acbe1da99b710ca990787ba985995fa9840ffca973f1b5a92e42e7a91e73ada90c6d67a8cf18a6a8cc6cd5a8c7aab2a8c42078a8af38b8a87d017ca84eabcda81f03bba818b9e6a802226fa7f71fcca7f06669a7edccfaa7e69052a7e004aca7b89cd3a7b6aa4fa7b2cc2fa7b112ffa798fb65a78f0814a77aa980a76a516aa742fea4a7119325a6f4c566a6f4b12fa6c1d13ba690455ca684b1daa677c3b4a671209aa63e9811a634b9a0a625a067a5eae11fa5e159c3a5d19baca5d11e0ba5b4c229a57f0931a57d1fdca5764ce2a562fc09a560d571a53c8c18a5239999a51ea024a500f82ea4fde125a4fc6b94a4f55e98a4ce50bca4a94515a4a17999
  | 6, 24 => 0xb112fab5b10af99db0f079f8b0d6726db0cb377ab0c3d634b0b0bd70b084cadfb0717212b040f85db00ac050b006cc9eb002d1d9b0020f6baff50db8afb71d65af803354af6515bbaf561ddcaf19960baf0625a2af059accaebc3a59aeb972efaea4e0d6ae8e567cae4f56abae24336aae1305e7ae08a91fae06c08eadf1bda0addccf5aadcc37bbadbba341adba73dfad8eaf9ead88ada9ad832daead7a49fead6508b7ace159bface12362acaa6cb9aca6f943ac63fec3ac0e50bbac003744abb29c19abb03f0aab87adabab467628ab303c00ab1ceaefaacb8ff0aac3af8baa68734caa24ccbdaa226dcaaa0f5366aa059f89a9e72701a9e05a4aa9adef0f
  | 6, 25 => 0xb7ed3871b7bdc209b7b3b732b7a68fb4b7818fa0b780f8d1b74dab72b7310097b7065085b6ec991cb6da0ff1b6cf437bb6cc30d1b6ae09a1b69f9d1db69ba12eb67e85eab61e7e95b617019cb60a4000b5f80412b5affb01b57842fcb56bcc34b5504ffdb545393bb539d295b5398d2eb53566ecb49acc09b48a7366b4783a4fb41ed986b41bdfa3b405ee3cb3ebbbb7b3d47379b3ca81ddb3af112fb381053cb36b98bbb34153fdb331484eb32f8d75b31a485ab2e81e35b2df4680b2d15bf1b2cd5e29b2c7ff8eb2bebc7eb2b16c8fb27cff32b25bb59cb207fa7fb1f45d85b1ed5575b1d1db1cb19b561fb194ffe4b139065ab12d6053b12d12abb115a250
  | 6, 26 => 0xbf55ea1abf19706ebeeed109bee8cf14bec30c54bec1868fbeb7bba7bea0830dbe94372fbe6997ecbe410bd4be39b90cbe09b4eabe04fe4bbdffe925bdff1addbdb6cc26bda72566bd983225bd92c046bd8b3859bd629839bd5b79f2bd5403bdbd1396f7bcec7232bcc463c6bc9688f7bc7024fabc676acabc53237bbc4e3470bc4daddcbc0693bebb9308bcbb8a0661bb858af9bb7fb67bbb502a77bb4bf47abb1c4e3bbaf8cfedbaa62ab4ba91efa4ba8c992aba67b19eba2349b2b9ff81bdb9f37d66b9e3b15eb9e27195b9d4f5e9b9cddc46b9c3fe32b9b34a3fb99bdf84b99ade82b9968efbb98e8086b988e236b901642eb90061c5b85710c0b803f3d9
  | 6, 27 => 0xc5375be9c50f97f7c4f2347fc4e94432c4ba6a74c4b76331c4abb28fc475f926c475c942c46be923c469f4bcc4679a75c4577aa2c451ebc4c451e493c41e0c58c3f297b6c3e14ac6c3d0ab1ec3bac07ac395a59bc3790ddec378272dc370913bc36bcc95c3678effc334f240c330fe99c32912cac306ddf2c301fba3c2e817d0c2d1a0f8c2906060c251d361c2449abac2339e8bc225bcb6c207d88ec1dbe0d4c1d7ff42c1a21ea2c17e9032c16d9a04c15c52bdc158890cc13b0927c12d900bc11dcf80c0baba4dc0b5dda2c0921323c081b166c06f7163c057416cc034ff90c0067883c005b32cbfcbeb1bbfa6035cbf9be436bf8267b0bf6a08c1bf6167a7
  | 6, 28 => 0xcc98b1d2cc84d29acc75139ecc6f0993cc6e2252cc6c252bcc59c83acc4d77c2cc16f453cbd89713cb6a63b2cb63b748cb3a316acb370373cb231071cb205272cb025c17caf728b8caefeb53caef1260cadd32d3cad88098caa7c88dca960a3fca5afc2cca52abf7ca4256e5ca3a6bcec9ea7394c9c7b516c9b67325c9ad9785c98c361dc965ef5fc936b8d6c91a9387c90c7cb5c9061393c8fe3146c8f05846c8ed28f2c8bcfecec803a936c7ea6afac7c5bc2fc7b6a933c7a7d25cc7a14220c79b7cfbc79aa72cc76d40f8c71c8981c70c771cc6e9ec34c6936a5ac66432ecc658750ec6178718c5fd9e63c5ecf8acc5cbfa1bc5c818f4c5c7147ac5820377
  | 6, 29 => 0xd42b46f5d3e33b88d3d32df8d377850fd37658d0d3703f9fd3551ccdd34247f2d33820add3284025d3229a7cd32203add2855e18d27d11ded26f8900d25a7094d23d8c3ed2216f2bd21f239cd1ffbb7ad1cf2b62d1c1fb18d1960be5d18fd19ed1897c94d159016ad0b19284d0a7fa5ad02401b1d0234ea9d013ffb2d0087832cfd539aecfd2ad51cfd0d843cfcbf3eecfc4bc01cfa901b3cfa38227cf617df5cf462603cf371ce3cf07779bceed20aaceeaf506cee33047ceddbc7cce9f394dce99b0ccce900a5ece7266cdce535139ce46469cce407b42ce1e91c9ce175221cd98f215cd6672cccd5388d7cd3add4acd39339bccf6b593ccf00397ccb6db6d
  | 6, 30 => 0xdb979d40db71ee7edb5aecaddb591624db55503ddb32cb6bdb2bc58adb1d9364db13ea21daf3801bdaf0a98edaa8ebaeda246ceed9c4f616d9c0029dd9aee793d9a8e6b1d9a407bfd98366b8d96ae784d95c6707d9258961d908a030d8e8c029d8d285ead8a9e20cd898c7efd8964a52d88cb228d8534a6bd829a178d80b02f0d80a6b6cd8048efbd7fce579d7d09b3dd7b9bc17d79a81a2d79472c6d792aaead7907dc3d71220f7d702ed1ed6ba86dbd6950074d671f4bfd5e24e13d5d7a2ced5b9f9add5908825d57dd89ad5747fe5d554551bd548632bd546f3f6d50d4c32d5065664d4fa7943d4f07d9cd49f97ddd4811c31d4698a68d44fe58dd43778d4
  | 6, 31 => 0xe21a3f52e214b9b9e20eb7c4e207bbbde2079c19e2005b25e1f557c6e1e46545e1e22b3fe1cf0aebe1ad067fe1a48a4fe16d7a84e15b9b72e122397de116bb79e1089502e0f83345e0c47d0be0bd0580e059f5b9e024dcffe01fffcbe01a5d90e0120207e00eedb2dfeda4b3dfbd70d1df821d39df7ade99df6d78aadf66f12adf1ec7bddeb59d76deaad6d8de95aa1ade7b2aa2de772eb3de766b04de6f5347de666465de58d030de02e40fddc2a537ddb751e9dd53e30ddd05e924dcf9c580dce77dd3dce48feedcd8aac7dcc3a4f2dcc2df9bdcbeda5cdcb37b25dc9724dedc943f54dc8e7a96dc7dd100dc7257d8dc4a2e23dc121738dbe92011dbac7fae
  | 6, 32 => 0xe84815cee83b2f9ee82ad9c5e7fb67b8e7a1aea2e77f6936e73aa1c6e73a01ade731a007e72fe04ce7037f10e6f4fdf3e6d18551e6a1530fe67ee6c5e6775f4fe65eb8bde65be681e65bd3e0e62d350fe619d1ece5db76aae5d3b07be5ca819be5924ae2e58c824de567d70be5570a1be55468e7e5514195e54d7817e5307e86e5237dcee5192f25e50dd1e5e50745d4e50174b2e4f282f6e4ef247ce4ec7b05e4eb63c7e4d5abeee4c3a4fae4a27a01e4a25571e48cdc77e4704c9ee42122b1e412ccdde3ee4215e39fa026e39b0094e36eb5c0e32781ffe325ab6ee31895f3e30bcc76e2e4bddbe2d45d72e2bccf06e29c3e95e26c3903e269044ae242f486
  | 6, 33 => 0xee9983a6ee908421ee73b1ddee573519ee3af611ee340293ee22fab7ee154bdbedc02e78edba0509edb5bf10eda2a1ffed7a9ed4ed4eb84ced4391caed376bc3ed079d84ecfb3426ece2f8ceecda12fbecd3dc4aec978dc1ec73071aec6a236fec5186abec4327faebeb4c2febc152bdebb6de1eeba23326eb9b53f5eb95395feb60e8c7eb523aeceb51d489eb4987d9eb2027c2eb0c8c1eeb06b406eaad2e7deaa7fc35ea902df2ea843b23ea7abf5dea70d81cea2dfc1ae9e36613e9df7989e9de03e0e9ca96f4e9b3e61fe9a5969de99cf978e98feb7fe984433be96583b3e951663ae91d7441e90e46b8e8eaf484e8af1290e88eeaf7e86da0a8e850ead1
  | 6, 34 => 0xf4921b8bf491a599f489cb05f4867331f46ca92af466fa6bf4621271f4553707f449afd7f4363e79f43243c9f414322bf410fe86f4073968f3fc9967f3c06a82f3be35adf3801733f36b28c6f35c08a9f3536250f2f143ecf2cb78d8f2b703e8f2b40e1df230784ef21f72fef21959dcf217995cf2170da8f20fcc9df20fc1b2f200eacaf1e8a254f1dfcb03f1c4d2d2f184ddc5f16fe0c6f16c2f4cf13b3dadf13a74a9f137e23bf133bb46f12d7115f1190b1df10dbaf2f0cbe5cbf099be39f05d80aff054e802f0525876f015dc6befdd3853efcacb4eefbb1891ef96ad97ef82eb19ef4cd18bef362d54ef20a52def1032abeed9b5c1eebcb49beea48b2b
  | 6, 35 => 0xfb6ff64ffb6a01fafb5d4ea8fb4bcd24fae231f1fadeaafcfac7ed85fab66673fab3b63afa9d9133fa7302c7fa706788fa6a6548fa35fe19fa2f0ec9f9fc6be8f9fa532cf9d2e8e6f9a54ce8f99168d0f98d8be5f93d6d4cf9386295f8fc8db7f8e4b083f8cb518df8246ba4f8055e75f7bcdf4af7a364a7f78bfabff77b6c51f7772e5ef77033caf76bd6d6f7687644f74a156bf73d0b7af7071100f6f65b19f6e9dcbbf6b5507af68de2a9f67ac6d2f65e095df62ac605f62828bdf618ba61f609668af60924e5f6056820f5f58fc7f5a02696f57a5781f55dc3c5f536446ef535d4def51bd128f5166acff51082ecf4e7e3c8f4cec020f4b8d797f499cb45
  | 6, 36 => 0xffff9b07ffe3fa89ffdef60bffbd0d8effa89875ff95499cff8ee1d6ff64fa8aff52034aff401c19ff21c348ff0e6f6bfef39b07fef1e02efed2eb3bfea975f1fe8a5247fe740cd7fdef90b8fde95c94fdce8535fdafa82efd9f3052fd90d7d0fd90d141fd1e2e4dfd18a1bffce8d9b7fcc0b2a0fcacf7befc2b0dabfc10b306fbd848e7fbc91f57fba70363fb9b8740fb7a9b43
  | 7, 0 => 0x1e3bac671e29e5df1ceeb5ef1c27b8bd1b8aa26a1b25f3a91b0173181ab175cf1a79258e19ef57cd19b88af7199f5f93199f39401949af15184e1a8e17aab85b1708a9251701e541162c9838162a946a1600da76151f252714e17f6b1495c97613c9711013195c2512d00b3f119c9bfc116b790410e539891070a54c105d54731058cbbe0fec26080fb522fd0fa39d7f0f837eb50e7383530d59fc0a0d0dfe170caa1e850c74e5bb0c6da9dc0b9f98b20afc43060ae593d50aa4161f0a8a4f0e0a26f5fd0a03e2b509e2bbbd0974d4bb090f6918090d6eb408088c3707c232ef078efde60755e25606257e5f055409fa045f366803732ac503254368019d2ee6
  | 7, 1 => 0x3f63e2d23f4a3df73e4f75373c148c763b26db903b1e5a1b3845e13f377f2b04361f6a7a359062a9357eca0434b0cb8f34a05d4034868e873467e4ca3414ebf1341309da33d80d6533c4796132d3405c327a6bcf3216e1eb319eabda315e8b562fe39c9c2f96325f2f36eac22ec78b8f2eb518e42d4ee8da2c5545952c3561912b7ff88c2b00d0ed2a4d930029bbdef92982f0a92941749e292bcfa329014be2281e720c27bebc302780884f26a5cf57266c889d2649ec73264668cd258c480e24daf21d249ff5e02429127222f48f8c2200a8ef21c99be521c6893b21a8620b2199f58720bc0fdd202fbf561f7d4f3f1f436d281f16380d1ea802361e50a10f
  | 7, 2 => 0x5ef517795e5072d55d13b2465d129b915d0a1a1c5cc2a3575c34cd135c2e13b05c2e03685b4f406c5b21c40c5ab570fb5aa47af95a9c45fa58debd545876b19f57f58c9057aad714579c512c5767f31d57661a9f57647bd9569c8b90564c935655b03962545eb2a0532816c4522a38b651db39285171b7b950ce08e54f96a2a94f6aa5084e0ae47e4c6898454c67d2ee4c5a1acd4bb75dea4acb0bbc4975830c47e1d63d47bdfd5c472264c646261df445eb01f844e04f8d441fe1cb43e767d243e3189343ccde5443932059431deb014318489242b0cbf64298ab7f428d035441cff51341690f40415bb2804119170640b192b84093c2374043c9fd3fdbc0b6
  | 7, 3 => 0x7f2d989a7f162ddf7e71ad8b7e190e847d5c793d7d2e058d7cfbddfb7bec58c87b72526d7ab5bcec7aa2b5877aa1ce377a9622557a04c1c179cc812e799176c178b3a66d7891b3b8770f4e3f764585d575ff193a74cfc06a73ba35cf73571db5723d966c70b86cf8704feb476f89a1c16f367d346e1e5c2d6da1c3b66d6ab4c46d5a53076c6f13c16bf2120f6be726d86be43cfb6ae1d4516add4a646ad94e7569ec389869676b8f6894e69f670b0b7065d9036665894a34656abff2655ea32164ecb13864d14571648bc13a6432baff6410a77f63f4caac63bbb514636bbcda625700df62446dd5620c88e1620ace08618cfab1612065035f9423af5f84236f
  | 7, 4 => 0x9e973ce39dcd98c69d4bf3ff9cf4740b9ce146989bd674b99b6916489b291c169acea3769a7d73b99a610ae799dba3bb992a6f0b989ce8d798630106965d278f964b5a88959813a09546424994f8933b94c2c69793cd9f9493b7475f9398e02493788b2f9241ef5391e6738691c7c61d91863ebb91223d3590b3b74b8fd54a878f9570a78f5b40ab8efce0908ee8f8598dd2e6d98ce78f538c9e72d38c58e9438c461a4b8c115cc38bf7695e894af97988a81302889a1c76886ab2df87cc21bc87c4cf6d87adece68734170386981ddb863508a885d40fba840e858a82dce69481f029b78140b06480abcf99808c38638077870280731e487f5dffb97f482aa1
  | 7, 5 => 0xbec2c28cbeb7bba7bdd900b0bd32e713bd299b96bce62531bc20aa84bc0693bebaa807cfb9bba6c6b98e8086b8e659bdb7e418d8b799c159b762f0afb6e4533cb6ae09a1b6769e81b64ae254b6166fd6b53566ecb366aacdb2b1ba1eb2250ec3b1ed5575b1419ff1af69b01eaf59c7e4aef8a561aeadce76ade2fa2fadd8816dadcb392cad5db9eeace40d3fabe51739aaecc24aaacb8ff0aa9dcc29aa213212a9d1b302a99b710ca973f1b5a8a88f5da892e44ea84eabcda7d24483a6f26c63a5a6b4aca45b0436a443a8c7a2ce3168a25ede49a252f922a23928b7a22f745fa18c6593a15a2756a1454acba0d53b089fcc52739f9ebb499eb86ca49eb2691b
  | 7, 6 => 0xe17cb21ce00db7c6df155b97dec5635dde666465de17f42adc6c9a6ddc4db2cfdc0e4c9adbb99604db979d40d97bde48d951a140d946d8ecd8f0e129d8534a6bd5d7a2ced5653317d55cb1a2d523cb02d503f40fd4eb50a0d4876499d4201d1ed3b632b0d33acc35d21f239cd160a645d100744acfb7b15bcf291408ceef2316cecfcd40ce8d4acece7fd506ce52c4face02d0e8cd3587facd2be1a2cc603af1cba2ea2ccb205272caea9644ca5afc2cca575ac7ca3a6bcec9b67325c70ba5d0c6adaa0ac67374c4c522e6d0c4fad20fc4ba6a74c4821a33c41b66cbc3e14ac6c33ee7e2c2f4f898c228986bc12151bec0a4267ec0662372bfe4b3a3bfced975
  | 7, 7 => 0xfe66fc6bfe156072fdf2ee4ffde5dfd5fc6db732fc4bc64afb679e49fb5f741cfb43d8d8fb17a60ffa9d9133fa8b0680fa7302c7f9b7a3bbf9818a2df93a33a8f8267fbaf80397ccf7eebdabf7914169f760da4af62828bdf5ee16f0f51082ecf414f67ff3dbecc8f3d9f264f33668d9f2c3a399f1e8a254f12017d5f114d409f1063df3f01d1233ef882dceef362d54eefb8f7eee994bf8ed2257f0ecace8f6ec5232c0ec16e3e1eba9b53beba23326ea902df2e98feb7fe8df144be88e01bae884c7c5e67ee6c5e64e4f98e631ca24e5c07ab4e4fb2e48e4b9276fe4063d6fe3828b93e2fca8e6e2f6cc52e2b34df8e269044ae251e373e201eb39e1ae80ef
  | 7, 8 => 0xffae031bff95238afe96cb13
  | 8, 0 => 0xd5d7a2ceceef2316b762f0af9dcd98c68fd54a87569c8b9034b0cb8f21a8620b202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x400e20200104402020021002202000280e200000000a107003404120000048c0202000080a200001400a202002140e200002040e20000000000020000000005002100e202000000000700000000040020406200003000a202001048520000314c420000000411030000000006003000e20200000841010000000003000000000191340413000000002103000000a1038134041300000000610300210c0202
  | 1 => 0x61070004841200001040a20000314c42020010406200002440e2000004881200000080e20200300062020004885200000180a202000000210100324062000000006101000008010700104812000020441200000180e2020010484202000000e101001400e200000080a202000000000000404852000024441200003108420200404c4200002100620200240062000034402202000180a200001040e200
  | 2 => 0xc0101000008110300340412020000002107000000e10000424c4200003408120200400c520200300022020004006200003040a200001400e202000080e20000000021020000806202003148420200104c92000032402200003240e2000021406200000000a101002440620200000c0102000080620000000091030021402200000000510300304c0202001440e202000180e20000244c4200000000e102
  | 3 => 0x61000000006102000000a102001400a20000000c1102000004110200000c510200000c410200000401020000081100000000a100003140e20000000c910200000c1100000004110000000c51000021484200000000210000000c910000028062000034006202000008410200404c42020030484202001000e20200104c12000004006202003040e200003444120000000851000030406200000280e202
  | 4 => 0x2040e202002400e200003200e2000030402202002140e2020034006200001040a20200214c8200002040220200320062000031402200002140220200304412000000081102003140a2020030406202002040a20000104c820000324c8200001040e202003100e20000204062020000085102002440e202002100220000000491000024041202003400a20000404842000010402202003140e20200000c4100
  | 5 => 0x8410000000c8100003240e2020031402202003400220200320022000031406200001440e2000010406202003100a2000032402202003040a20200420c5202002100e200003100e202002404120000104c52000031406202002140a200003140a20000310022020014002202000440e2000032406202003040e2020031002200003240a200000440e202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x70503060205050605040201030202010100
  | 5, 0 => 0x1b11101a10181911071012181708161514041113121103100f0e0d0c0b0a0908
  | 5, 1 => 0x290d1a2827261225241e23221e031d0f0821100b1d0e2006071f1e1d04111c07
  | 5, 2 => 0x2a2912291025302f08290a27042e1a0d081c032d2d2c2b10292a102401132a0b
  | 5, 3 => 0x3d10100a3c0a25143b073a391107382f0a373635343310010833100603321031
  | 5, 4 => 0x3218102a270b101d05423241402d2d0a133f0a1c0b3e070708070b1510080b08
  | 5, 5 => 0x308072c0147463e0314451c2f1f441016014339113b1a12151a1c12383e1306
  | 5, 6 => 0x1f03410307382732070d13043e241b4b4a3e482c490413013e300a200648290d
  | 5, 7 => 0x1a1a2420070604371a1f412050074f042c0e1a4e0f4803100c220a4d0322044c
  | 5, 8 => 0x5310070608520a0a1a352916071a010b3d065146140710061003061407420737
  | 5, 9 => 0x5613570d20335606290713260f142901042e0b202e102d5527541a2c0738324c
  | 5, 10 => 0x3e161106005a3d56112708173b01002e3d0f0b035903011a1d2d2f1103223d58
  | 5, 11 => 0x4482c2a440d134c2e365627271915533241321e1f4b5c340b420f530606525b
  | 5, 12 => 0x100e140742034b1e4a252e42121033125e5d24150b57424a49572d463d03032f
  | 5, 13 => 0x180810042c07365f294d0307105d3d2a04372c0617175116084729512c2c1046
  | 5, 14 => 0x294b202142150704491237030a080614122c03223e223653100703530727324d
  | 5, 15 => 0x1213100606320d0401513d561a1c1511161051070f57030f1a07212360030436
  | 5, 16 => 0x5c1013231338100d000c512c611d1d11060106350c251d234b131321132a2916
  | 5, 17 => 0x38290031101329390b1d1c364c3c1514100b222c3b073b0f2939011a2c2d4522
  | 5, 18 => 0x142710131d213851130b1d14070a1a240b101a1d074f105e10133b2d47076227
  | 5, 19 => 0x241c12205e38003a4a1d4c40151006110963043b24160d4e3404041f1f2938
  | 5, 20 => 0x396049174a074c23576421122d2932102d01582934390b38101c601048554a4a
  | 5, 21 => 0xb2534200766073c2e20100365271d3d0713230708131c3f15271a103401460a
  | 5, 22 => 0x75f20204601330b4d104c2d1c0b471c1c0d130104063b1406134f4457011034
  | 5, 23 => 0x40338062d0b470b0c57361d4c040751063e51081a4129070d4467080b01104c
  | 5, 24 => 0x31d2a6a110332690334131a20100468201613393d060b14480b384f5d1a1913
  | 5, 25 => 0x363807105f0313592d060b100c422c0e6b271024070e1024165110075d290b0b
  | 5, 26 => 0x1a0f0b031625601d3360514a173503061a4a426132073810030606061a370a32
  | 5, 27 => 0x6c4c393b0b2c25081242440a16560a22022e102e3c2f464c0607013729075d1a
  | 5, 28 => 0x184b120758600a132c03101c1929270116130a5953191d102e015e322c531d07
  | 5, 29 => 0x1a191a2903030b3d04251a424f2c42320b0013384f11516010070710210a0801
  | 5, 30 => 0x20442a5f18016413362c460c4a072a0a1416253c1d0a01591a5b2f1d52
  | 6, 0 => 0xa731072520601710a526270034b0a0a6f6a13146e4040140a6d3e5e401c060a
  | 6, 1 => 0xa13111176074907075b103418072372077101323207085b2c21757429622e29
  | 6, 2 => 0x7671142914124b1a076f7507062975147b7106120a10490b7a79627849775b48
  | 6, 3 => 0x7b2914140a297607710604075211601a71105b40736e0606064b076a0a06537c
  | 6, 4 => 0x1001717a107f75067e106a757506037d6a0a064b0734061b29510776084b755b
  | 6, 5 => 0x62910062c401652814807060a7e291f2a072962046a07800729515b40770729
  | 6, 6 => 0x775077960710471060e0b5b7606837e29790b715c824a7e3b036a06405c0614
  | 6, 7 => 0x71410077f06140a061511147340106a520779713707147107140678842c5b07
  | 6, 8 => 0x103c07147129837e857f0140087f075b06130d0407240632426a760110405b7e
  | 6, 9 => 0x7291329490707520640100a7b2c757071017f714071790703710771060a1004
  | 6, 10 => 0x7e102c405b29067f351c5b836d6710294006860a7507400a76401306033d6270
  | 6, 11 => 0x72987384906712913073406071062072938133e5329141f0729341d18392c24
  | 6, 12 => 0x78a7f5b5b0b8929132940498834527f4006620706146a14750407147f790752
  | 6, 13 => 0x307290b0744071407144b1a10075670077f073c6d5f016a130706296d076a52
  | 6, 14 => 0x7f4b110780340449107e8b070a7534145b062e060614000606715b103e751406
  | 6, 15 => 0x6207527d107d3b2c63486a0b8c071a7d202c10896a32701b7110062907101006
  | 6, 16 => 0x5b07384a71626275016e7d140b1a100629075210067e750343106e0752043e6b
  | 6, 17 => 0x4910767f105514625b52420649714829030a1407018e0349065e8d517a0a347e
  | 6, 18 => 0x1306904a7e40147b0607710749770a06035b787f06497f498f061a5b0606107f
  | 6, 19 => 0xa067e520706490475062c7d294e066207060a7e074a494c1407717104062432
  | 6, 20 => 0x623d2b71060732147f177d4992910b3252447129296d077b7f1007297f7f077f
  | 6, 21 => 0x711306293f6a071471620452135b5229074049077e0a17077e29070721105292
  | 6, 22 => 0x7d077a930a6a297a7e620701522c6d7e751008067e521c0a0740104908072c62
  | 6, 23 => 0x92141329046e3d56725b490b71607e7b7f32107b2c7d4010070672076e5b107f
  | 6, 24 => 0x72c2e402132714b04067d1a14523c06077206296d0710061d1407766a075b01
  | 6, 25 => 0xa6d3472786a7d06367e11290a0b490a20017f7b070753400607077106940629
  | 6, 26 => 0x7012e2a42290606802d06297f076d52144b064b687b0611107e447e7e803d56
  | 6, 27 => 0x71140a5b0108627511107007620707101879712a536e2c2007072c7506031d07
  | 6, 28 => 0x5b6f11062d6d971340160a14400a96118007517a952906145b5207737f14065b
  | 6, 29 => 0x5b07145b7376355b10403b06100606625b13776a2989323872070b0610065b1e
  | 6, 30 => 0x522c294b720a060b76141c7f717f073206526a136a082907546e757f13100a0a
  | 6, 31 => 0x772d12405b7110626a0440047706727a2907137e8d7d061b7e6e329998060706
  | 6, 32 => 0x6a71466a141414797f29441007070b03527f5b6d6d6e2907290106321162077f
  | 6, 33 => 0x6a79060712529a140714174a030a14100607071a5214038d0a7e0b067f624052
  | 6, 34 => 0x7071406037e067662757d109b0707060a070a29293407620740616d32105e10
  | 6, 35 => 0x5b29144a0c5b7e2032751d0777079c076a526e114b3d2107017f62066d76250b
  | 6, 36 => 0x787d49346a5b32516d6007080704341406120b0307607e5b757f1010065b066a
  | 6, 37 => 0x37062d5b927029526a5204061177073b6d0703077f2110706a520a62070a7207
  | 6, 38 => 0xa0140614769f11297971299e7f0a52924262409d340714066a0707082e180706
  | 6, 39 => 0x5b10923b064049527a5b06077507070a490710a1060a0b0707083a0b135f1052
  | 6, 40 => 0x30834324007380b5201107129082c0711011452140a06711014400b070b4952
  | 6, 41 => 0x3552a20152703b0640765b78070a72290352030604078d5b067f067014061014
  | 6, 42 => 0x76062907520714383e524076764070490c750714066a065208015b104b060792
  | 6, 43 => 0x6e035b717b7901070b70074f0740780a7b067f07017f061d2914326476077011
  | 6, 44 => 0x29145b077f4932141410483206a4522a125f4906530a047ea35b40007e78061c
  | 6, 45 => 0x327d52805906046ea75b7706061114a606070740715201a5070b10105b711377
  | 6, 46 => 0x77d070a0a29837e420a070620075b075207072c1c07526a7606142107072c29
  | 6, 47 => 0x65b062307750149712c716978296e521b7173717e077d7e3414520629070707
  | 6, 48 => 0x24620707078010726e80a9298029036206070e7140132907275b07a827400710
  | 6, 49 => 0x707400a7507407e79070649783e14207d717670070a5210407f2c0707140b03
  | 6, 50 => 0x4a5b297b0a7b060772425b2c0701106f2f49066e06528903060406350a101462
  | 6, 51 => 0x4452753d7e7f1401406e1040034020717e5b92037e6e497507076a5240293f49
  | 6, 52 => 0x2907070710062cab087e795b7e173e29103207297e01a9aa107d147f76080607
  | 6, 53 => 0x76a07807e030607320a70767313711a070b064929357f11080603717a107a41
  | 6, 54 => 0x7d1a7e6575077107070771620a0740408f7e046a6a3c038038487f0629750b06
  | 6, 55 => 0x7010bad7d077671063329101e625b6e62062e2c141eac2507715b1040074a89
  | 6, 56 => 0xae0b40405d6e9271100632464b0c7662060632402907031c0b13077d077f110a
  | 6, 57 => 0x792c07af0b327f32140707070607070606760d6e291407037e6e077f01144078
  | 6, 58 => 0x737f06517a727a10060a2c2a1029077d6a140751297618860b80720603060613
  | 6, 59 => 0x66e070740712c7f07147e7f7f066a2f5007620a076d147610297f7f403c7714
  | 6, 60 => 0x1490a510b2c49426d070806101e01291440b01107106214116d3c71072c0380
  | 6, 61 => 0x147607075b07034b7e6a5b0fb21149072507097b6a40b15b2c0603626275520a
  | 6, 62 => 0x7105b29427f06070714800614b349072c3d32385607070707104012043f5b4a
  | 6, 63 => 0x7e0780070b07170704107d7d530614b452520a09761407107a08707721446a92
  | 6, 64 => 0x217d0829040a080680704b110729031c5f49061007b507750634516a06140776
  | 6, 65 => 0x314077113074929065b7e1d6e140703066271620a7f4d06766d14071a750703
  | 6, 66 => 0xb7035f0710101e2a1129297e626a7f7e0760145b5271060607100b770ab61d75
  | 6, 67 => 0xa14071414014906626e835c7d117d75062c6229081032037f106229065b070a
  | 6, 68 => 0x107e24310b2929785b6d2e060b8d7f520a602d8052892e626e6e071a522d6d4a
  | 6, 69 => 0x25405b10131404710162047e5206076a6e716a5229104c10b87e755b0734145b
  | 6, 70 => 0x707756e03100c5b5b29712a06277807061a322d2908200b072c06806d712903
  | 6, 71 => 0x7852107f072c106d074914b9750f4b7273520b4071322e0a5280290a1376727a
  | 6, 72 => 0x17d2c4b181003102c141410710c522906107d074011386a7f70150749750a25
  | 6, 73 => 0x52525b073d
  | 7, 0 => 0x291407062914147529140689147f066a8914147507297a107913752906521429
  | 7, 1 => 0x7f06070673707a7114ba5b0714067952071407146229142906065b067f710675
  | 7, 2 => 0x75214072907070792071092070a6d2940060614141407147149141449148940
  | 7, 3 => 0x6070606921472067f077714772952147006495b0a141429147a7f1406141114
  | 7, 4 => 0x762406e0714497f0652620729711406290607077310bb7f1429070711290779
  | 7, 5 => 0x76d29292907297e777d077e29077e5b0607076d7e062907807b782914072907
  | 7, 6 => 0x1429147e75075b29067275760640141006111414405b760770070a0a29ba0729
  | 7, 7 => 0x291406140729147b1478bb140711890629407d29146abb6a290672297e070614
  | 7, 8 => 0x14070649750606111471071407290614292907291406067d5207070652140614
  | 7, 9 => 0x629071480107e06295b707aba147a06922952522952766e70ba060607751414
  | 7, 10 => 0x29737a7376292979075b07792952141014142914710629141189060772297e80
  | 7, 11 => 0x706927179291407142914290629147f404906ba40712906062907140a070707
  | 7, 12 => 0x627b0729800740076e06077e067f407e147729776e1471061006102929732929
  | 7, 13 => 0xa496d0707291429760a1477bb6d147529292929758029144029620707891429
  | 7, 14 => 0x29520707117e7d066a077d5b297107071307067b14787b14786a76060729075b
  | 7, 15 => 0x77f29110706bb06400706921429297b147829066207070614072978297e7372
  | 7, 16 => 0x142907
  | 8, 0 => 0x292914291429141414
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 3 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 4 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 5 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 7 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_480 : ∀ i, 480 ≤ i → i < 485 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 480 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 485 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split (range_split z5_240 z5_256) (range_split z5_272 z5_288)) (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352))) (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)) (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)))))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 889 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 889 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 285 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 285 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (17294086455972593101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 6]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128968__k11_aux

theorem PEqualNP.Outside.V_meta_128968__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455972593101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455972593101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128968__k11_aux.upper, PEqualNP.Outside.V_meta_128968__k11_aux.lower⟩
