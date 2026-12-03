import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131926__k11_aux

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
def goal_35 : Nat := 0x9999999900000000999999990000000099999999000000009999999900000000
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x8989898980808080898989898080808089898989808080808989898980808080
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbb99bb9900000000bb99bb9900000000bb99bb9900000000bb99bb9900000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xff05ff05f000f000ff05ff05f000f000ff05ff05f000f000ff05ff05f000f000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33033303f000f00033033303f000f00033033303f000f00033033303f000f000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xbb89bb89f080f080bb89bb89f080f080bb89bb89f080f080bb89bb89f080f080
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xbbbb8989f0f08080bbbb8989f0f08080bbbb8989f0f08080bbbb8989f0f08080
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xbbbbbb89f0f0f080bbbbbb89f0f0f080bbbbbb89f0f0f080bbbbbb89f0f0f080
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 32), (3, 35), (33, 32), (34, 32), (33, 35), (34, 35)]
def r1sG : List Nat := [0, 3, 33, 34, 33, 34]
def r2sG : List Nat := [32, 35, 32, 32, 35, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36425670074400]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa048987536d64f1e1f74f14911b060e8
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x300000003a0000000a00000000ff00000000c0000000ca00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x461a94cc66883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5560fca94
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x37203fcb2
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 32), (3, 7), (3, 35), (5, 7), (6, 7), (33, 32), (34, 32), (36, 32), (33, 35), (34, 35), (37, 39), (38, 39)]
def r1sG : List Nat := [0, 3, 3, 5, 6, 33, 34, 36, 33, 34, 37, 38]
def r2sG : List Nat := [32, 7, 35, 7, 7, 32, 32, 32, 35, 35, 39, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [40841466880032]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 6
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb872bd779d44298630cbc933694e4722ffd691d2d3420b5
  | 5, 0 => 0x9b5b9319661cc8033e9727f53bfcf2ea385d57c42b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000f0000000f0ee000000ee8800000088ff00000000fc000000f0cc000000ccaa000000aa
  | 0, 1 => 0xcc000000003300000033cc00000088550000005500000000ffff000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x36ac436b0461a94861743654432104
  | 5, 0, 0 => 0x361a43610c5061094365105361d05836105361095361045
  | 6, 0, 0 => 0x36104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x520c98f7e006fe0ed8a5652e
  | 0, 1 => 0xa405a9a46ad101ffee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf04c1af1ef1efe5f1ef1ef1e
  | 0, 1 => 0xf040e1f1e0e101afff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 6
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xed0fcfd9db6b3943a85d267f7ea6ce1f76e5fe7b6feb97c7
  | 5, 0 => 0xb6f5a4a5a7717904a25e479892bf07eb8fe2317a83e791e176e5fe7b708f5669
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a1000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x690
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 33, 41)] (by decide +kernel) (by decide +kernel) low_35

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 32, 33)] (by decide +kernel) (by decide +kernel) low_44

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 32), (4, 12), (6, 14), (8, 12), (8, 40), (10, 14), (46, 14), (34, 32), (36, 32), (36, 44), (42, 40), (46, 44)]
def r1sG : List Nat := [0, 4, 6, 8, 8, 10, 46, 34, 36, 36, 42, 46]
def r2sG : List Nat := [32, 12, 14, 12, 40, 14, 14, 32, 32, 44, 40, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775877230624]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xec9d8a3de2f1436cd9ec7b72c35f6814a7c1c9919a767e9a9740a83390721d768fddffb58f6b1d3b7bc1298c6fd8cf666d424e9e6c2f91da662cfb1260aee32755b9f1a652830763509c2cbd4d04ef784aace5974a21cfc942f16fb13f49424c3d7357c6371afb2f3713f7913677dc1a2edc15c926e644682623abab1e076f0908a8b586032a9d9b
  | 5, 0 => 0xf007c948d97ab5ead9456f18d2ed3719c59b7b69c44c091ab609e3b7add82a4b9b4ce1c87bc1298c72c78a1561d03a915fba8dea528307634d04ef783ed72c813743dafd3677dc1a12a8842b
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a0014000000142a8000002a80000000005555aaaa0000000140000001400222200002222050500000505
  | 0, 1 => 0x222200000001554000015542aaa80002a80550000000000aa000000a00111100000000002a8000002ad05000000000
  | 0, 2 => 0xaaaa0000a0a141400001400222200002aaad40000005400aaa00000a0a15414000154142aa800002aa911100001111
  | 0, 3 => 0x1551000015512aaa80002222545400005454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c820419c41419c31419e09429d444194ef419c4a41b84146b0e1419c2941ace1419d4941a041419c264284044188204
  | 4, 0, 1 => 0x388244385244b94ea41c8e141e0414b95014196c1419600419420429ea441d0e1419540429e04419c5041cca1429c244
  | 4, 0, 2 => 0x184094194f54
  | 5, 0, 0 => 0x197070a806538507a29c2a0194ea4194e1228cac385403284083714e15194e80ab46538540538488019c414194e102e465385403385297194e15
  | 5, 0, 1 => 0xca71054653852a0194f04
  | 6, 0, 0 => 0x194e14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb46306c7803ffc0840ce44b9
  | 0, 1 => 0x300f7eff8c40c40cc0387b40
  | 0, 2 => 0xfc6b40cffc60f46cf97bf31b
  | 0, 3 => 0xcfcfe4fe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6e000e7e06ef91a6e064591
  | 0, 1 => 0xf91e7efffe10e7e000181a00
  | 0, 2 => 0xfffa6e06ea6ee7efff591f9b
  | 0, 3 => 0xe7eff5a6e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9456f18cc5d2063ca5da89bc59b7b69b609e3b78bedc36c73140e85706915914919b39f35a1bb3e089b14a3
  | 5, 0 => 0xdd72ead4c28cd7a4ba375f731b93d660
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
def pairsG : List (Nat × Nat) := [(0, 32), (3, 7), (3, 35), (4, 12), (5, 7), (5, 13), (6, 7), (6, 14), (8, 12), (8, 40), (9, 13), (9, 41), (10, 14), (11, 15), (11, 43), (46, 14), (33, 32), (34, 32), (36, 32), (33, 35), (33, 41), (34, 35), (36, 44), (37, 39), (37, 45), (38, 39), (42, 40), (42, 43), (46, 44), (46, 47)]
def r1sG : List Nat := [0, 3, 3, 4, 5, 5, 6, 6, 8, 8, 9, 9, 10, 11, 11, 46, 33, 34, 36, 33, 33, 34, 36, 37, 37, 38, 42, 42, 46, 46]
def r2sG : List Nat := [32, 7, 35, 12, 7, 13, 7, 14, 12, 40, 13, 41, 14, 15, 43, 14, 32, 32, 32, 35, 41, 35, 44, 39, 45, 39, 40, 43, 44, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [50775877230624]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 19
  | 5 => 460
  | 6 => 1043
  | 7 => 305
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7f2c614bbde6fd55fc3926793b20a03c89bffe60d8cc465037e78c3d36e98d2785f5d516e5bdc6006525e8cf24a2356053bbb4a7b372ad104343bfe662ad55bd728ce0dad19a2abd6
  | 5, 0 => 0x1c61e04d1c50a1dd1bce423c1b03a2cb1aed2ec71ace32641a3d97ed19893b27198111a6191ee2aa18df6f9e18932a53176e5cec1765752517468ce117457dad1640366914f95c4b14ca00b81457ba43140b74f813f7efef13bcc19e13159bae130cb8271302aa5412ddbfca11d14bea103ab46e0fc6b1370f49110e0f0c39510ede0ee40e99ea760d5992af0d5325160d1520d30c5befcf0bff5b700bacef850b79d89b0b3efbdc09b20afe09a3ee94095e19db0957a94908e9c98a0838f4060830136f0829f41b07aedd510717a7ec06f6f79206d921df0658bdcd06441ea30631958a04a4bc2a047dcff4037d215301bc694801154d8a008b302d000d4ddc
  | 5, 1 => 0x4353da8642f3f8344141485c4113932c40b597773ecd4c473ebd2d143e6644163dd1995f3d6787453cb993013be687ed3bc697f23baee2a53b8cd3333b1eb95d3a4596ec39ca45de387b381436dcd79e359ef691357850bc356e293234e9b7d833c8965d32f358c0324bcc6b3205c7523162210230cc5e3d302e43bd2f91cb3d2e590e3c2e48ef092c77e3812b8300402b42706f2b406e582b18045b29c002722987af75297918f728b0f4ec288c209327375f1d2632a82825b0f9f025214b8224f1639c24e8e5332492621823f2a6cb22822d61224589f5223e2b5e2211769e21dd023f20c7289f20c261c11f1d8d321edfd7511e49232f1e3f81531db67603
  | 5, 2 => 0x66fe6eb066436e3e6638292965dd5c7564de9fa464b0666064394c8964365e756392475c637729ea6227257361df72e56196f6916119dd8c5fc8f8505f8d9c775efb92465ec6ff6a5d2a25055c8fde2f5c70fa045c5571755bf7a3785bebff875bd8979e5b4142f55ae092cc5ab8edb057eddb3e57cdbc1a574b0d085739ac5756e716ac56c765a256485ad655be250054dee97c54a6e65052ae933b51238e5d511adae6508d7746501fb3c2500d447f500374ba4ee66cbe4e9c64424e15a3a24ce7ee744be1336a4adfbc32497c0dc74970f8c348dd25c2485dff1f47e8a6aa477e26cb46baa8e74662ae54465806d745a4e71b4580a25645626c32443fd474
  | 5, 3 => 0x917d68a39168125790fc21d490f27f9d8fb060f48f99029d8f6d9bf78d28db0f8c8eefb68c391ff78c1586e38b95498e8adeafd38a3d6afd8939906288d9804188a4b79d87a827a1874010af86db470f86ae051f853c440584644f2283bf328183bec3348388f4838128489e80e4f0bf806cdcfe80034ba77ff1802d7fdc99c77f5e68d17e25b4927d25cd457cfd9eed7cdffd947c98a8be7c277b607ab0115d78d528d4785141c8780fbf7677a45cc1779fc60576db1d4076c3c1ab7669706176397b387528ce1874783600744d7379736eae83727ce53571b587307182d48f717f26fd711e2ef76eeeefc66cff12ba6c093b31695759f06925dff168d3c9e2
  | 5, 4 => 0xb4404de7b41cdbefb3d80a5cb33ec206b3203fcfb2989bd8b2162efab211d1ffb1115729b0e693fbb0197097afa62509af4ba5faadc3d6efadbb23adad8a1ca4ad675019ad582734abc70a09ab30dadaaa99039da942120da8446f49a818a5ffa762634ba6f43a1ca6ee0e6ea68cfe0da6802190a65d8b7aa64f3946a64c6c66a5f57d4ba565a4e8a515369da4f61575a4f2595aa451b03aa3836455a347d712a1fbd717a1a10cc5a17ac769a166bda89f1c9ac59e9b53f69d44bb969d1182689c645c199c543ce69a4249c69a4160189942031b9889cd0d97d23c419729ba8c954b719f943c734a93d29e9d939e0dbe92c834cc929dfac091b0906a91a20a1f
  | 5, 5 => 0xd862d8e6d848c9f9d7e2e9ecd7d71960d34f6405d3359265d3223f76d3058530d2f24b3ad029aceacf80e868cf2af019ce7dcfd5cd4a7737cd09103ccc971423cbf2de12cb19e51acaf97bf0ca96228cca887a43ca474afac9f5a155c921a2b7c90d48efc89b9856c86e73c7c856ee56c7bfa810c78f4959c776757ac65b96f9c5a9481dc4eb1d8fc445f26dc408e668c3cf38fbc3ca0426c309446dc14269e5c12192c2bf7682b7bde453d4bd2303eabcbe0081bcb4dec8bc01ab52baf0d451b9ec8147b9dd458cb91b6d4cb7cf3972b7624c79b727fadab6c0aa71b69de455b66dc713b60b6c3eb5fc7588b575a855b4f3b722b4dbdd0eb47e267eb476df84
  | 5, 6 => 0xfa978a24fa7689f4fa7023d1f9f6d6a9f9be67b3f96cd131f959f1a7f9355256f8fce5baf81e5d6cf777951ff74a4020f7089d99f6b0596df631b948f5bf3324f56f804df55d3e48f504041af311e05df1c7ffbdf18c6124ef6216d4eebb19f0ee8186a7ee23610cec831afcec205da4ebaee302eb831a28eb068caaeac6ef4deabb4136eab58064e9932b91e8cb9e82e7ffe450e7d47acfe75099f3e714340ee606b828e491d97fe3e2ad98e3dd81ade3a7d25ae1be5abce17f02cddf9c1f54df883f63decb6636debc6972de3065dbddd385ffdd4d27fddc47991edbe4ac03dafd710bdab0097cda52b142da466b4dd9cd21b0d9be8b32d982cc04d975ad84
  | 5, 7 => 0xfffdb1f0fefdcd7afed67952fed4d303fe517b66fe35fddbfdd967a5fdaa3323fd5ee216fc3be42afbf86762fb2bc16c
  | 6, 0 => 0x1154c4a2112d08c5110a812c105f4338105e9732105607d1102112420ffa72b80fe6b86b0f8615460f6bdd990f49110e0f3319780efe943c0ebd3c3e0e10540d0df09feb0ccebfb60c8240e80c41349c0c1b28770bf8e2700bde243f0bbbcef60b61247a0b504e090b0c4c850a7363370a6f6a6209ca2f790990187c098d2a1f098b4d370968ea900927d46308fd207308e9c98a08a18d320888f35c07a13658076177710759537606f6f79206e930a406d7d66a06c7cf5b06a1f4e5069e79d906922bef0633712f05ebaddc057b9d4005427a1e050397dc04bf074c02d8b8a7019678190171f03a012b00940101d65e00edfc5c007b96ce004340da00345dfa
  | 6, 1 => 0x226b11fd21c873e221b8d82e20ada2c320976a3f1fed9efe1fb3fd691f9ac4421f6d56951e53b2071e1cfc8a1d6aac491d43eef41ca526cc1c8765521c7437ad1c1586e31c0fb4e41bce423c1b130ee71b0ac53d1ad010b41aae3e671a5963931a0f20a51a05ec0819fcdcbd19e066be19a50bc11979b26d195a4f7b18bb7a53186784b21821ab9517acad221772e72a176b1a411765c10517468ce116dcb76216afde931698aab216934367166de8e615dd75ef14960e58144f80bd143f18e61435616114094a4813f7efef13bea74b13a479c8136930db135d8c0712a2c9fe12550207124deffe11fb318c1187e5fe118523591176efe1115be9351155c094
  | 6, 2 => 0x3421f46e3400e6f333d430da33ccde0933ada9fd33392e5332b778dc325198d43205e4bd31d28e08317c85df3175c2f43169ae3c3165f221315cb0ff3145bafd311dcebd30698f8d305f90ca30378bb42f7931982f01bb342da828e12d532f8b2d4c41cd2d29452b2d20e6362d1e11ab2c77e3812c38f39d2c2ba6c32bd5ac642bbb15d22b7765592b016ff42ac37c4c2a70257229e43aaa294aa1af28f9de4e28bd821a27db42b227365701272ff8042723449527183daa26b5e28d26a0d28e25b0f9f025aa274c256ed3c32565c534254381bf2542f1e225013f4b24d7fee224c565e924c2ec5423c42f83237bf7d2230353b722fc448722f8830422a4b1e5
  | 6, 3 => 0x424539e5417aee8941792011416ec69c4110937940ad272b40a124cb40594fc7403c544b3ff734913fbbd1853f63e6a53f39e39e3ef877c03ee7f30e3ec97f633e084d953dc55f833d95d1eb3d5213f53cdf32003ca7f3e73c6da0a33c30518e3c19bdd03c16750c3c032a9c3be6ff3d3bd19a6c3ba04c273b6455743b2eca0a3b133f053b034c3f3ad429363a85c5783a2920ed390e6166388addea38496a3438355f5837ed8b3037a4360f3799e59b37916e363743fd213740918037268366371896cc36ea1f8436dcd79e36a852593689a14335a2d59335931a583583217135745e4b3549d974353124fa3527df7d350f8dcb3504006b34d5892334b01af6
  | 6, 4 => 0x52928e33521e67c15209baea5202ca43519e134451356abd5113558c50dd2335503fa742500522014ff2fe904fe91c144fde66644f9403b04efde8224ef7528f4ee66cbe4ed2d6c44e9917a24d9be9ba4d42742e4cf47dc54caf98704c9a35324b4df22b4b16e47c4a9409a14a9369ef4a6f9d3449f357ec49c118cb48dd25c24829ebc547e8534847db72e1472d45c846ea479546ccef4046c87548465417d64625a08e45e89c5645c9a95745c70ab445bf42a2459c1d884508c8af44bf25da441f0b1543f40ddc43f29ca543eb9c0043daf33c43d9318343816087437622bc4360c3c243324c7a42fc45d242f49d6e4299dca0428fccee4288a1e2426df203
  | 6, 5 => 0x607463d36070ebc76033e78f60104b9f5ff763025f7f8cde5f40a30b5f3bcd5b5ef753c95e850c2e5dffffe75df55e6a5dcfb8f25d6620b95d0143165cd233705cbd86995c79cf6f5c5a6db85c518a525be1f0cf5bdafa475b17134b5af7e3535ab8edb05a8973355a6795f759ba30df598508f1597a62735966bcbc592498da58fc99d558d4a7685833dc5b58329c1158272b3457efe34557a84974578c603c5782347d5760c457573913f756f5181f5691f74f5619e38e5601bdda5543975354dfc56454c2737d549c52a654826a5c5474e47a5470619354070b6753d1407f53bf68d053a9c0b2538378885376142e535a8c1f5329f93752dc314052b15e9c
  | 6, 6 => 0x6ce020e06c97dbdf6c2814d66c1bc1516be1bca96b7cec296b6a5fa76b4aab856b3fdad06af061096acb8a7f6a9871416a96f6786a8a9e796a37bd9e69a63b1a697534116906b5d568bae2d468a5529a68759f9c684b0150681479506813567f6810cf1c67cd6ed16793ec5b674c6b7c67243b136718a58467119338670c169866e558d166bb41d1669d1fcd66867d1f665f90e9663472cc6621d62765994885656e6e64649f6744647f185d643589ab641b4c9463ffc1c263edc54f63d5fb5a63d3333063ca8101639e2a3d631274f7630cc1896304566562fe4fc862657a4162630fda61ff62d061f5c09961df72e56159e8cb60e1a5e860cfa8bd60bf0399
  | 6, 7 => 0x7b6395e07b1f274f7adafec67abdbfc77a3e80007a28fc3b7a0b477f79d9af8079d8852979b0646179aaad77796f938879284dd6792521a079057b277806be5677c0a987774fad62773930c1772f819276dbe08576db1d4076397b387634a67375ed35ed75d5b2e9759e82937557fc177553144e75374a2f7513a54f74ee791c74661b6e7446ee6573fde09d7372dd2a733a260d732e8fd472ff181372d17aa572950c94727e0865725d5573724e6ded723fd76f72055ae071f5857771ccea3671cc71337199248071095d1870cb5ef3705243b7702733176fc353656f577bd06ea190fe6df6530a6dda5ec46db822146d91828a6d828dc86d676eba6d20bcd1
  | 6, 8 => 0x8bacf8b48b89d3c28b2cae578a9f430f8a92b5e18a877a328a5cc5678a0d60988a05310a89f7fbc78905058a88dad8c2889245b9883566a18814691d87d5f1d9872d028e8728a10886d3249186cfcaf886ba020786a5a93b86a4ad49868500fe86271f0d862489c385d467c084fd115684de057c84a97c4e8472cb398464301084420302841c812983bec3348383750b837afb38831acfd782fcd50682ed4aff82deb83282cc691e8249247e821bf4bb81dcde95808f1b5b803572fc8032a8aa80183b378006dffd7feb15de7fe2577f7f9836f87f77f8b57f62b4217df175d97de20a7d7dce9c877da462287d31d4147cf4cfdc7c9cfee07bde9db27b8a7b78
  | 6, 9 => 0x9d52e1579d3d8a0b9ce595d49cc5f8c49c3b81269c2757e19c1938909bdd201e9b9f5d679b77b64a9b4ff8989b4dea5b9b3e4af69b01eb149ade7bad9a8494db9a682f619a1089eb99abb96b9993434898b9cb4a98aced7a98aa4ed7987f61ab987e1882986b3908977ed70f9750f7ba974fea2797379c1997348d9e96bc75a69695b876965974d7960b4c0295f5831195c6ffa795849b0295510287953b45e194fd2eef94c31c5a94bd933894246b8d9373ddc8934bd77f92c834cc918396a7916dcdb690eb91b8907c30b4904fc08c902dcd7c902da9558fbdd8338e3be9d98e2116248da6d5c78c977a618c8eefb68c14c4578c0fe4ea8bd521648bb319d6
  | 6, 10 => 0xacf73a6bacd85a90ac8e6261ac2116deac1e24faabf98d2daba3532aab55f23eab52b9b8a9fc634aa99b0e4da94c0af5a93b3f04a8cec452a8b42ac1a89c69dca8549e0aa8446f49a839c7cca7fccd0ea7e86e84a7bae2b5a7ab6a4ca7996183a76c880aa6a73267a6555978a6257e60a5f7f6b0a5bf7563a59e4e2ea589ca69a5569ca7a4f27bcda4e60e66a4d65e63a4c4559aa4977c21a4718de3a45f851aa44d6ddca4470ef7a432aba1a37fac28a3332d5aa2ce4bcba299e595a2869209a2209275a1da96b2a1704155a10d4086a0977373a02712c29f8110d19f6ab3669f48979b9f0c3b679ebac1659ea3d7ca9e9b53f69e311d439da222089d937d48
  | 6, 11 => 0xbd0935ffbcd533e6bcb223febca2d123bc9aaea5bc865b24bbf5bbecbb84c236ba37939aba2ab198b9f6c2c1b9e8d267b9af7d0fb985009db932b118b876860bb7fea5c9b7e37ecfb7625c80b6fe90b7b6a80914b656a56fb559476bb548be64b5234b8ab4faf66db4e52d70b4c7c63eb47c2ccdb467ada8b40974d9b40686c5b3f1b938b3e48b38b3d2fd2bb3a247bcb3172bb2b2f51681b2daa725b2c79b01b22053b9b1ef0574b15c7dfab114c243b010bc9fb00af76faf88f12baf7a2840af6a03ddaf66ecc9af4b47d0af2020e7af170be7aee67750aeac72a8ae966fb7ae8418a5adfa6a99ad97b2e6ad675019ad4ada1aad24af6cad24208fad1f0b18
  | 6, 12 => 0xcac9718bcabf1ae0ca4432e0ca1b0129c9bf24a8c9978009c8e1bb57c8bc95dac8ac770cc86e5060c849636fc7f6e972c7eccc91c7b80db2c7aa8e47c76a2f79c756fa31c6c27420c63a11c1c62d1fb1c5d27ceac5d05ce5c4eb5f49c4e010bdc4856fe9c4758ca6c468a4f9c417dcedc38d12cec38718e3c3305857c320f7ddc2891e45c252acbcc238e1ddc2163a1bc216282fc1fab0e7c19ed1e3c1557cc2c0f75d02c0ed1acdc0e307f2c0bda2e7c0a984c9c066cd23c01c0cb1bfeb2160bfeb065ebfbf85dbbf872fe7bf67b4dfbf225a4bbecbe1cebe921818be78a512be66b88fbe56136bbe2defa8bdf8ab5dbdb0e0cfbd4c104fbd3900e2bd2303ea
  | 6, 13 => 0xdcdb3feadc9f80bcdc8d77f3dbba461edbb410f6db657eb1db00ae31daccf9beda8bdfaeda548d51d98186fad975dc3dd9568233d9530fb2d94d0915d8faa5b2d8771f6cd78115e9d75bfec9d6927b3bd62f346ed6169a2bd607519ed557b959d5506f78d51050c9d4fbed3fd4e8ad65d4ceccd8d44058ddd43648b8d3d7d664d3cbb645d2ce0e4cd2c4479fd2ad1fe8d2aab521d20ac5e0d1cfda73d17462e7d0fd9281d0cb164fd0c2a4cdd0b7e329d098b3afcff923f1cfd813ffcf7af00acf4cbd80cf0226b6ceb8b07bceabea3fce6d856ace3e9c92ce04df4bcdc2df21cd6970b2cd0d7d7cccd26376cc6a83cbcc25c419cbdc6ef8cb7f9debcb716e96
  | 6, 14 => 0xed0d525becbd7b82ecadc7dbec1ea65aec16c0f4ec0eb24bec06e3c7eb9faf35eb9708d0eb60b339eb1b8d06eade76a9eabb4136ea95a7b2ea7406aeea704a4ce9932b91e8bd0804e88e90bce864dc9ce8447054e7a4706ae771b9a9e7146a29e6a5b6d3e6995140e669969de610f9a2e5cac175e5a9c9c7e56ab578e5681f65e49a1c49e43e36b0e43552a9e42a1254e418dcaae406db61e3f4c537e3f048d3e3eeff18e369e45ce32707bae2e2b36ae2d48ce6e2a11c56e27153cbe1d91e2ae1be5abce1744daae0e3001de0a6e0ede0a36057df2b0703dee5f34bde9941bcde8b121bde5a7b44de01ee93ddb8521add60eb97dd5822a9dd091a9bdcf34483
  | 6, 15 => 0xfb69e634fb37e22dfad89077fad499ddfacb110cfa8eae6ffa7b69b1fa6b8e02fa483469fa40e678fa1139a2f9c9b485f9be67b3f923c680f885d502f86aae08f812dd0cf7f87894f7f587aef7e613a2f7cee0c7f7c23afbf78ba577f70142b0f6ddd4a8f650db1cf6062c82f5d4d24af5c027ebf5aa9f47f5744e06f55b576bf51a4ecaf4fbf238f4f73c82f4eedce1f4e82afcf4c6adedf4a915dcf461457cf4070372f379b7baf2a0a967f1eff7b3f1ef7f8af1e3ad33f1da5436f14d1ceff0f26d41f0b4b0e6f0a01b43f07a807cf020ce2eefbaf894ef4c642bef45b81cef0a9c04eef2025fee9fcee0ee075b1fee01ea89ed946b83ed54e805ed0d6f1c
  | 6, 16 => 0xffe5ed26ffb7a247ff7cd9fdff5c4f38ff4da023ff3b239eff34b605fef96de2fed4d303fec4ec02feb51ee1fe92a2defe52269afe461d0efe35fddbfe35f934fcdfa76dfc62677bfc23210d
  | 7, 0 => 0x2d2846762ca0dbd52ba0e59d2b3f99ab2ac37c4c2a8e380129ce8d862835f8ce26cd203e2512194c23f7e92423941d5b228b45be21de4b08204879842037d4601facb8561f7033c91e8492181c8c6d131bd883b61af698e819fcdcbd19e066be19ba1ec4175bcd9e167dd83814bc681a140214ae137fdc2e12a2c9fe12550207117b9b0a1172235911517b4b114bc4d2112d08c510c838450fdb77810f49110e0f37dd2f0e7023560d2f80320d066b980bde243f09e86dfb097b2278094cab3006a6168f06779f470641460f062b20790628cfec0612cec705616d1d05427a1e053fdb7b0514ee4f0447b54c03eda5ec0352024a02ef017b02a51099008b727d
  | 7, 1 => 0x624070e5603106125ec168625e850c2e5cd99eb85cb65ad25ac8c95f5a60222458329c1154ce01505406ddd2532edde451eabfb350d3c354502e92734fd121974f36a8fa4e7a1c6b4c7768a74b5bf3624b0f74944a08bc234986315f4970cc8e494c888f4942554647fb747d47e3055c462662154617139e45e89c5642c4c112413b5f054058deb63ff40e363f42ac8c3eeadb903e8882fa3d1f024d3c6da0a33c62f9e53adc66a7399bc383384fac7836b08dcd369b9063365ed8e43654b14c35d42d9435ad773a3587aec6348c761633ec86d532acd744312b9b143059e93d30521c542ffa94c52f41e4922ece6e812eaeba5f2e6961b52d7d106b2d532f8b
  | 7, 2 => 0x98fa57c198e7d3eb98cbe07998c5d9dc958f6af29560f3aa935188d7934b6f3192ce85cf920c23b3915af28d901184768db76d598a37eba789bd03a787659d5886e3004086a4ad4985a5f078832394b5826826e882035668816ad549804e88cc7ffebd7f7fe9b84c7f3856a27df175d97cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb67b00d6f17946e4da79284dd67620d9db7436c2fc735d5bff7337818972616486719924807167d63b7047c66a6fb56d036dfce96c6cee0d7a6ce0611a6ce020e06c7b909a6c512b576b6a5fa76b4aab856b0cda836acb8a7f697534116837ce9a67cd6ed16779fa3d67243b1366e558d1638da07f637a6c02
  | 7, 3 => 0xd2ad1fe8d134b39dd08351f3cfd813ffcf99e309cf73437fcf423319cec1e1d5ccafed12cc6d2730cc0856b0cb56f506ca851d4cc9c5acbcc6174aa0c5acfdc7c532dce7c48a553dc1d923f7c0d914bec095c867c066cd23bfbf85dbbeb3f465be9f478ebdcaf761bdc0bc7ebd52b618bc9aaea5b98a0a69b942854cb817ab25b7e37ecfb73e4428b656a56fb6522288b587319eb4931f91b37fd439b3515cf1b0b497b9afab1719aee8949fac515e29ab05233cab028499aa0e7879a835d8cba8076183a7a8cba9a6c6be5fa50cf6aaa426fadaa413b06aa3ae2370a37fac28a145a79a9e1212839dfb7ec59db35b619da04c4f9d84e4199c21b054994ca46b
  | 7, 4 => 0xff78601fff45136cff34a24cfd811e5cfd31b98dfc4d7feafbc9b57dfa8c0fccfa4cf9fdf8333900f7ce6880f7ccf55ef7c23afbf7665bf7f75d2e2ff72122fdf71d06d6f69f542df365579cf34f8eabefb05c7bed329c60ed2fdec6ed1d4acbea5d9077e9fccae0e69c076fe645f105e5543860e4de95fbe3be9f8ae1e8a0f2e1ccd6d3df3c9290df139509dd60eb97dcbcbfbbdc9e6a1edc175a6adbed0874da8bdfaeda270f2ed975ad84d8bda17ad628af5ad491179fd42c471fd3ae3228d37ae575
  | 8, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a54983672418151f4be7f3856a27bde9db26bca2ef067219c703f42ac8c3c6da0a33c08d0233b576e792c66de410bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccaaaa0000a0a0ffcc0000ff00aaaa0000aaaaff000000ff00f0f00000f0f0cccc00003333aaaa00008888
  | 0, 1 => 0xaaaa0000afafc3c30000c3c300000000ffffcccc0000cfcf555500005555fcfc0000f0f0aaaa0000bbbbf0f000000f0f
  | 0, 2 => 0x3300000033cccc0000c0c0ff000000ff0f333300003333ffff0000000000ff000000ff33330000cccc0f0f00000f0f
  | 0, 3 => 0xc0c00000c0c0cccc0000ccc0fa000000fa00333300003f3fcccc0000ffff00000000cccc333300007777cc880000cc88
  | 0, 4 => 0xf0f00000f0a0aaaa0000a8a800000000ffccff000000f000ff050000ff05ff0c0000ff0ccccc00000000030300000303
  | 0, 5 => 0x333300003232ffff0000ff00fffc0000f0f0ffcc00000000cccc0000888800ff000000f0ffff0000f0f0fcfc00000000
  | 0, 6 => 0xb0b00000b0b0f0f000000000000000000f0fffff00003333333300000000050500005555f3f30000f0f0303000003030
  | 0, 7 => 0xffff0000cccc555500004444f0f00000f0f5bbbb0000bbbb323200003232fefe0000f0f0fe000000f000fafa0000fafa
  | 0, 8 => 0xfa000000faffff00003030030300000f0ffffc0000fff0f0c00000f000f3000000f300000000003333333300002222
  | 0, 9 => 0xff333300003030cfcf0000ccccff0c0000ff00ffff0000fcfcf0f00000c0c00033000000ff33330000ffff
  | 0, 10 => 0x10100000f0faaaa0000bfbffafa00000000ffcc0000ffccffaa0000ffaacfcf00000f0ff0f00000fffffffa0000f0f0
  | 0, 11 => 0xaaaa0000aa88fac80000fa00ff000000fa00cccc0000c8c8333300003330ff000000fc00ffcc0000f000f0f00000f0c0
  | 0, 12 => 0xff000000ff03fcfc0000fcfccccc0000cc8855550000545455550000505000330000007730300000fffffe000000fa00
  | 0, 13 => 0xf3000000f3fe000000fe00ffff0000b0b033000000ff00f0f00000a0a0f3000000f000fffa00000000fafa0000aaaa
  | 0, 14 => 0xfa000000ff00baba0000baba30300000f0f0fffe0000f0f000ff000000fcf0f0000030300f0f00000000aaaa0000ffff
  | 0, 15 => 0x555500004040cccc0000ddddfcfc0000a8a8fffc0000000055550000554400000000ffaa00000000f0f0cccc0000cccf
  | 1, 0 => 0xff010000ff0100fe000000feaaaa0000aaa0f0f00000f0f300000000cfcfcccc0000cdcd555500005550ffcc0000ff88
  | 1, 1 => 0xfff00000fff0aaaa0000ababff050000ff00aaaa0000aabb00ff000000fa000000003f3f332200003322cccc0000cc00
  | 1, 2 => 0xfcfc0000f8f88a8a00008888ffff0000aaaa0f0f00000f0cfefe00000000fcfc0000cccca0a00000f0f003030000ffff
  | 1, 3 => 0xf3f30000f3f3ff000000ff05000300000f0fcfcf0000cfcf0f0f00000f0a45450000454500330000ffff05050000ffff
  | 1, 4 => 0xffee00000000cccc0000ccddfecc0000fa00fefe0000aaaaaaaa0000aaafaaaa00008080333300003322000500000f0f
  | 1, 5 => 0xffff00000c0cffff0000c0c0ffee0000ff0000000000fafaff000000ffff0c0c00000c0c005500000000eeee0000eeee
  | 1, 6 => 0xfac80000fac8ffaa00000000ff000000ff55ffee0000ffeeffff0000fff0ff330000ff00ffff0000eeeeff330000ff33
  | 1, 7 => 0xffaa0000ffffeeee0000ffff0f0f00000a0afff00000ffffff000000ff33ffff0000fafaffff0000ffccfffa0000fffa
  | 1, 8 => 0xf0f00000f0ffaabb0000aabbcc000000ccccbbbb00000000ff030000ff03e0e00000e0e0000000005555030300000000
  | 1, 9 => 0xeeee00000000fefe0000fefef0f00000f3f3fafa0000ffff050500000505ff3300000000ffcc0000f0c0333300003300
  | 1, 10 => 0xfcfc0000fc00fcfc0000ffff0f0f00000c0cffcc0000fffff0f30000f0f3ffff0000ffaaffff0000fffc000000000303
  | 1, 11 => 0xfca80000fca8ff000000ffcc00000000000f010100000101eeee0000aaaa030300003333003300000000ffff0000c8c8
  | 1, 12 => 0xcdcd0000cdcdffee0000ccccffff0000ffeeaeae0000aeae000000000055c0c00000ccccffee0000ffaaffff00000303
  | 1, 13 => 0xfffc0000fffc0c0c00000000000000000505050500000000c0c00000ffffafaf0000aaaaffc80000ffc8aaaa0000fafa
  | 1, 14 => 0xcccc0000ccfffffe0000fffeeaea0000eaeafefe0000eeeec8c80000c8c8ffcc0000ffc0f0f00000fcfcffff0000fefe
  | 1, 15 => 0x1111fefe0000fafa000000000033111100001111aaaa0000aaff00000000fcfc000300000003005500000055
  | 2, 0 => 0xbbbb0000aaaafefe0000cccc00000000eeeefafa0000c8c8f3f300000000ffcc0000aa88f0f50000f0f5ffaa0000f0a0
  | 2, 1 => 0x88880000ccccfffa0000ff00fcfc0000fcf000550000ffffffff00000505abab0000abab111100000000fcf80000fcf8
  | 2, 2 => 0xffff00000033fffc0000ff00ffff0000cc88ffaa0000cc88000500000005aaaa0000eeeefafa0000fa00ffee0000aaaa
  | 2, 3 => 0xffff0000eaeaffff00000055c0c00000f0f000000000c0c0f0f00000f5f5cccc0000fcfc0e0e00000e0effff0000fffa
  | 2, 4 => 0xccdd0000ccdd001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1808020b40182008144010040812401804081040980c1c0b401010221240181022104018200e0f401838080d40182018044018200e0b401828020440180802094018200e06402808020440180802004
  | 4, 0, 1 => 0x180802044018202c0440a8200e044
  | 5, 0, 0 => 0x189c0e0406a84c060713041406020d8104aa13120082c0b50988c04070228880e0408035406020608408a1301010381250187c082006a80c141f02035406020f0101aa13050740e04501808081c06a80c041b05869426030206420a130106008175
  | 5, 0, 1 => 0x98e8720702284c06381b851452031b01828a031b058083551a00c08330828a40607020c9426031881060a1301808082f5170b4580702280c04040c835452021581024a130181c121050101c082a06a84c06160304140a02038101aa29018a00e065
  | 5, 0, 2 => 0x2300c040705a80c0e0422835426442181c08a030101c120d5018082c0606a84c06020601148402020501aa030108416415120080e0606a84c06042004140602038981aa3f01808423e50980c7a0702284c04040c849426030205020a1301808783b5
  | 5, 0, 3 => 0x99300e040828d00404198494260a0381024a4b01928420451480c6c2b0228fc042102125426030b02c20a0301010904150981c08450928a406280382d426020382424a13010580c1251484c0e0423a84c0407130494060a038101aa13018200e045
  | 5, 0, 4 => 0x18082c0b06a84ca853010f1426020381854a240101c160d5019480e0406a84c06021f051426020210024a0328808560452800c0e0406a91806021081145802038109ea3f018840010509890040427280c9a2102041452031b02c28a0301010800d5
  | 5, 0, 5 => 0x1f80842000928fc0a21020414262d0181c08a132d0082c04509808081424a84cb20203811426032c01c16a130181c0857509854041602284c041605849404070211c1aa130501c084950980c04072b280c0e0608035426030101c1ea290195408145
  | 5, 0, 6 => 0x1808001406a84cc00a03811426032c01cbea030106c081a50980cb02102284c0407058a940407030481aa132f0080e0451480c6c0700284c440705841426030f82c40a13018109c10509974045c02284c060e020814260301010b6a130180028105
  | 5, 0, 7 => 0x980856043128a40a3603811426020213824a130181c164550980c4e6502284c04000a049426050205020a13018082c6350980c040732284c48020398d40602021381aa130101c086251480c6c040e284c2a0702041452030401c08a030101028615
  | 5, 0, 8 => 0x1480c6c071328fc1421020494263a0381024a293480c0e04502808081406a80c0421021054b402038101aa29019a0081450988c04040a281414070203542a02038101aa031d01c080d50999c040702280c18040803540636038186aa13019981c045
  | 5, 0, 9 => 0x99b804040a2918060205851406360382c6aa13018280830501808121406a8a40602108014da030101028a132e808560450101c086c06a84c06073184145203358ac08a040a040240d5099a804040a28a4062803811426032901c16a29018d82c065
  | 5, 0, 10 => 0x1480c6c1605a84c0407021cd40655038106aa13120e02c0451480ce4040a284c14040a0494060215810e2a13168140e0450980c042b38280c04073183545c2c0101028a0301058080d50980c040627280c14040a0354260203810dea030383c200d5
  | 5, 0, 11 => 0x19440e0b3ca84c06023c011426030103c28a29019542c04514890aa0702280c6c0c020d5426030f8108aa4b018a03e0450996804070329dc040702035406020d8001aa1301808ec14509854040703280c0e043a835426020398c24a133a00c0e045
  | 5, 0, 12 => 0x980c040704a84c06071f0414265a0101c16a0315810200d5110080e0406a84c2a020382d426030101022a00018200e0440980c4e2b0228a4f80303811452550e81c08a131680c081450980c04073da80c0407381e9406021080082a1301808164e5
  | 5, 0, 13 => 0x14a00042b02284c0e0408125426030101cfea13019f8081051480cfa0702292c0602108014260b0a04024a13120282c045098ac081009281404210210548c030101066a130181c1c0450182c281006a84c060702115452031b0109ca031b01c1e355
  | 5, 0, 14 => 0x1480cd01602284c0602000cd452550381024a0205850240d501828420420a84c06024101142602038f824a030108412415099400607022808560409035426032c01c00a130a80818045148546c0702284c060203a0540668038106aa030101c7c0d5
  | 5, 0, 15 => 0x180802210228a406020206540602108109ca3f019604204509890cc1602280c040742835452031401028a0303800200d52300c04040a284c047e02049426034201c08a030101028835018089a2102284cba0202051452033581028a0203810920d5
  | 5, 1, 0 => 0x101c001206a8140e0408035426544401020a2401010280d509a1c040702280c1416020354260202050dea2901884083051480c6c0731a84c480206011452131181c08a130101c08865018080e0606a84c2a020383d426070004024a0202050d80d5
  | 5, 1, 1 => 0x9890040707a84c06650204144602038101aa5401220080d509950300408287404040a035426020381116a1312008b804501808420445280c08143a83547e210204024a1301960081450980c040102284c06020213942603010f112a130505808125
  | 5, 1, 2 => 0x1810281006a84c3a022e011426020205054a294780c560450980c4e040a284c44040a041426150101c08a13018080e8e50980c180408284c06020b03d47e03108108aa13468080e0450980c040746284c06072f84142605038108aa3f0180842095
  | 5, 1, 3 => 0x4c060e02200c1007020d5426052901c08a2901a4842045019440e0448a8a406070224140602060101aa133305808125018080e5f06a8d006020213940602328101aa5401060080d52300c04042728b85807020414262d0185808a0333058080d5
  | 5, 1, 4 => 0x501c081206a8a4066615811426030383c20a130181d2c1050980c081422aa545a0303811426030102428a1301030081250980cb8040828d006020d811426030381128a13120080c145098080e0b24a8a40693038114dc02038101aa3f0194842045
  | 5, 1, 5 => 0x9808b80409284c065202051426500181028a130180836005018080e0f06a84c06210004142624010ac08a033581c0835501808b80406a80c04073b03545c020381132a13018080e635018080e0102292c06360b011452030381130a2901a5c56045
  | 5, 1, 6 => 0xc040408a04c04040a11d4265d0105808a2d0181c080d509968040700280c360408069452033585808a1301809341451f80c420b08284c06060a041426050382c20a130101c1e12509890cc07032a5448020b01140628038106aa131200816145
  | 5, 1, 7 => 0x980d380422a8fc042105849406020081082a130101828125018080c1406a90804070203540a020382c1aa1301084001250980c0e044da8a406280b01147e030212020a29120a00e04501808420006a84c06020601947e030101022a031b01028355
  | 5, 1, 8 => 0x980c0e0450280d3e041803547e020212024a1301808180b509a78040702280ca2040a1e5406210204082a13120080e005120082c0406a84c060a4e01147e5a0108408a130181c089d50a81c081006a81c1610090354041b0204834a030101c080d5
  | 5, 1, 9 => 0x98080e0424a84c0e04081bd42603011f808a130a808081450980c040450a97404070203545224010ac08a134001c08105098280e0b0928b858020382d426240101038a033307c160d509968040713284c0602038f94060a0382c1aa03010ac08355
  | 5, 1, 10 => 0x980cb08802284c04880205d426240101c4ca290192842045400080e0406a8a45007020494062b02040e2a290980cec14509a00560408280c2c0408035426020b01054a29018d8180451f89004210228084204091054060203a881aa132d00808145
  | 5, 1, 11 => 0x18080e0430a8a4062b0204147e030100408a03010ace00d5018080e0006a84c480a03811400030100408880010ac080d50a8d80e041aa84c061602115452035201c08a13018080ea350980c081c08284c5a030382d42624010580ca3f0e80842045
  | 5, 1, 12 => 0x1808ec1406a80cb00702035426030129808a3f01884081050980c040c07a84c0a0702041452031b01c1ea1301808c614501058081206a84d4a0203811426030b01040a29018d8b8045
  | 6, 0, 0 => 0x980c0407022a5800130e80808145018a004070203589629018d80e046018083607020358060710810200d60980ccc0203899852134780c0e0660989004a80381182603011280e0b6288080e0409035826a7018080e0460980ca202020518260301058080d60989004070b0118522c018080e046
  | 6, 0, 1 => 0x981c4204080498060202050660d60980ccc0a03811826ad018080e0460001404070203552a030101c083560980c0407022b18260303810201a6000a40668038114260301010663060004c46020381145213120082c0460004ca80244011426ab0181c081064a84c062b02041826030205020aa6
  | 6, 0, 2 => 0x98080814198498521301808560465884c060215811806020388408416330080e04090358260301128420460980ccc0202051826b00101c081760981458020381195e13018080e046018086c040a035826280101c081265700c040702035826020d81c081261704c0602038018261d0101c080d6
  | 6, 0, 3 => 0x14a5406020b01187e13018084204609ad006020205187e1301810281060980d48020381185295120080e0461484c0602058518265401810281065984c06020f0118000702040240d50004c06660b01140013018102810509ac80602020518260303884084561704c04070205d8003f0108408125
  | 6, 0, 4 => 0x9ad806020205187e13018080e5f60004c060206011452134780c0e0b60995006020397d8260303858081060980c042b020418260303810200d6018080e0406869826b001808083360004c060232811400132a008300451484c066603819826b5018080e0460980c0e04080d592a03010ac080d6
  | 6, 0, 5 => 0x4a80c0e04081c5826030107c08336148d0060203811852031c01c420461480c6c070205197213018080e0060000c1407020354260203810241a60980c040b0a041852135c00c0e0460980d6e0203811826030101c088964a84c042b020498523f018d80e0461704c06020f0118040710810240d6
  | 6, 0, 6 => 0x99416c030381180602038101a3560004c14070204947e0301010280d61715058020381185c0303810200d62a00c04040a0358002e160080e0451484c06160204192a1301808fc0460000c04040a035426030101c084160000ccc1f02035426031c0082c046170fc06021081185c13028080e046
  | 6, 0, 7 => 0x1484c06660382d852032a8080e0460980c0407022f5826bc018080e046098080e04090d5826bb018080e0462580c04071081187e1301010281261a04c0602020cd8a6030101ce00d6018080e160203582680018080e0465d04c06020205197213019600e0460980ca407108118262c0180808146
  | 6, 0, 8 => 0x4c06020383d45213018080e0060980c04be038119661301808081460980c04073b051826030101c083264780c0407058358268001808560460980c78040a0418520301058080d614890040702035852950181c081060004c06022e01152a030101ce00d60980c70021e051826020385808126
  | 6, 0, 9 => 0x1809840702035826030387c082060980c042b02305826030101c083361480c040715811826030101c08c061484c041602049826033301c1610601944040705835970030101c080d6148140407108119723f01808420465f80c04070203585c13018280e0460980c0e8802041826540101c084f6
  | 6, 0, 10 => 0x980c0e210584185213018083c0460004c0602108014260301010284f60180878040a03587eb6018080e0461484c06020207189613018080e04609b0c0602038118262d2a00c0e0460980c047602051826050110c0e0460004c5a0303811426030101c001061a00c0407021058060702040e20d6
  | 6, 0, 11 => 0x980d8e0203811826021e010281260980c043615811826030101d8c046019980407058358060203b14080d614a5404070204988c1301808081460980c50020382d826031b01c0835609950a6070204187e130180842006018080e88020358260303860081060980c041b0382d826030101d88046
  | 6, 0, 12 => 0xc0e0b080354520303810200d60000c041b02069426030101c08c865704c06020382d8003f01808420b51480c140710811826030102c28336148fc060210811852130101c082a60004c0602030515623f01808420461495006021081180013028080e0b51484c0a0203811826034f81c08106
  | 6, 0, 13 => 0x994c06040a041826ca018080e0460980c04040a1c585213018d82c0460980c040700105826c9018080e0460980c040703035852030108408146099980407058498260349008081465c84c06020205182603050082c0460980c0e0424041826030101c0c3561f8b006020381182603010d816146
  | 6, 0, 14 => 0x980caa02020518265301808ca04609aac06020382d8265429808300460004c48020b011426030101ce0c161f84c0602038118a8530101c080d6018080e18020358003f01808084851f80c0421020418528f0181c42046018080e2105835800130382c2012509814040702041826030101028796
  | 6, 0, 15 => 0x18080e0424035826030101c120461480c705503811852130181c08cb65704c0602108118001301a7c083051f84c0a0210811826020388416126099500a021081185213018082c0664a84c06040a0418069f0101c080d60980d98020381185213120080e0660987404070232d85213018080e266
  | 6, 1, 0 => 0x980d9e0702041852030101ce004614a540636038118269f0101c081261f84c0602158118260367008081460980d9c660f8118265401808560460004c060a0382d45213018280e0460980c04070210187e030106c080d60980d9a02038118a8030106c080d60980ca207021e592a1301808ca046
  | 6, 1, 1 => 0x980c0407058d5826030101c08d061480c04070230587e1301808161461704c06070584182602038109012609950060205851800020382c240d5148080e04090358521301808081460180836040a0358a60301010280d60004c06660f82d5621301808081460980c040702095852130181c08206
  | 6, 1, 2 => 0xa4062803811406026781c080d609950060a1081189613018080e0061484c0651038119a4130181c081060980c04360380182603330082c0460980c0e040808192a03288080e0466884c060203811852033301c420464a80c04040a03587e0301084084160980c140702041800030108408415
  | 6, 1, 3 => 0x980dae0203811852130181c0c1060995006a8020419560301010280d61700c0407058358060738010200d601b5804070203585213018082c0b60980c0e04083558001301858081052300c040702051826d4018080e0461484c48020382d82603698080e0461f84c060a1081192a130101028126
  | 6, 1, 4 => 0x980c040702365826030101c124166c04c060203811826030106c3e04601828040702035806020387c160d6000a4063602051426032881c081060989004071081180013400080e0450194404070206992a1301808b8046098099e07020498260302050200d6018080814068698060203811960d6
  | 6, 1, 5 => 0x982804070204987e032a8080e046148d006020205185213019980e0461480c6c070b011826030382c207166900c04070203585c13558080e0460980c044a03801852031b01c080d6098080e04658498260301010288960980c040c020d5852031b01c08356018080e0410035826035401028106
  | 6, 1, 6 => 0x2a00c04a80203587e03010d842046099b804a80381182654018080e0060980c044d0381182605010d80e0460004d000215811452030136c0e0460000c0416020354260203810401260980c04040a105800240101c080d501808360710811852031b2a00e04609910060203811826030101c08da6
  | 6, 1, 7 => 0x9b780602038118040738010240d60980c047002051826220381020aa60180950040a035826030101c08dd60004c041602049426030101c08dc601808421f02035806510101c080d65d04c06020b011826ab0101c084f6098740407108118963f01808420465d04c480203811852030101c0c0d6
  | 6, 1, 8 => 0x7004c0602038118001d0101c080d50004c060202071426380e8080814609944040702049852130181c16106018080e0b069e58260202050240d6099a4060203811826030101c084e61f84c0658038118001301808ec1451484c040703049826036f8080e0460980cd0020205185c132a00808146
  | 6, 1, 9 => 0x980c0e210204189613018080e2664a8b006020381180013018283e0450004c06020f011426030101c08e365984c06020b01185213018e008146018080ee20203587e0501808420460980950040a0498060702041540d60980c04040a305826e1018080e04609ad0060702041826231c0080e046
  | 6, 1, 10 => 0x199804070203582603011ac560460004c4407020414521301808084e61f84c0602020cd826030101c1e3567284c060203811800130187c08205099500602020cd82603140080e0460980c0ee40204187e0301128420460980c041b03811826b60181c081065d04c3a0203811800290180856045
  | 6, 1, 11 => 0xc0e040803542603188080e0460980c70040a04187e5401808420461f84c0a020381182654028080e046000fc0602108114260301010283360004c0407020a9426030139c0e0460004c0a0203811426e6018080e0460980ccc020c01185c13018082c0460980c1436038118262d018080e046
  | 6, 1, 12 => 0x5b00c0407020358060203884080d609ba40602038118060702050200d6018080e21020d5974130181c0810609ad006020c0118262c0181c081065a00c04070203587e0303810200d62584c060202051852030101c160d62a00c0e040803589613019983e046018080ee802035800130180808195
  | 6, 1, 13 => 0x980c0e04083b9806020382c200d60995006026d811826030101c08ed60980c0407023b18060203bac080d60980c0407022298265429808420461484c06360381987e13038102012609814060a03811852130a8080e0461484c04070584982615018080e0460980c0eea02041826030131008146
  | 6, 1, 14 => 0x980c044a0205187e13018080e0967804c060203811826030101028c86018e004040a035800130181c084550004c060203825426ef01808081460004c06020b01947e13018080e2660004c84020205142603011c8081460981c081408049826034f810281060981406020205180013120080e065
  | 6, 1, 15 => 0x98e004040a049826f2018080e0465d00c040702035806020d8101a1a61f84c060a0381192a132e8080e0461600c04070203582654018280e04601bc4040702035826b00181c08106000d00602020cd4060203810600d60004c060a0381145295019ac0e0461480c041610811852240101c42046
  | 6, 2, 0 => 0x181c4204081c58040702050240d601a7c04040a035826031c008b80460004c060202101426030101c089965d04c040702049826030101c083565704c060203a89826037a0080e0460987404077981187e0203810240d61f84c06020205187e13019983e0460004c060202051426ca0180808146
  | 6, 2, 1 => 0x1484c06920381192a13400080e0460004ca003038114260301010284061484c06360382d8260303810204f65980c040702035826f6018080e046098080e21021258060202120280d60980c041b02105826030101c1620601809ea070203582603050080e0b60994c0602039c1826230101c08cb6
  | 6, 2, 2 => 0x1484c06020398d852130181c087160004c06020b02d468130181c081060980c0ef30204182603010ac080d61484c06020b011826030101c08f96099500407023e182603013dc0e0460004c48020382d52a030101c087164a84c0602039c182603330080e06609a7c04040a049960030101c080d6
  | 6, 2, 3 => 0x5c84c06024401192a1340008560461480c0e210204182603288080e0b60004c04070211d572130181c081061484c065503811852134780c08146099f0060203811826030102c280d609afc06020381182644028080e046018080e0406be9826030101c083b60004c060703041426550e8080e046
  | 6, 2, 4 => 0x18080ef302035826032a81c08106099500602023f1826030382c20aa66904c0602328118521301b380e0460980c04040a3e1826030101df60460995006021e011826ce0e8080e0460994c04070205d8004601808081451480c500203811800031b01c083550980c0814080818003f0180842005
  | 6, 2, 5 => 0x9814a602038118260503884081061a04c0407020498260203bcc081260980cfa0203811806920101c080d60980c0407023fd972030101c080d60980dfc020381180029018d82c045018086c070583580602038101a7a609b840a0203811826030101c08fd60000c040703035468030101c080d6
  | 6, 2, 6 => 0x148080e210204987e130181c161060995006070584182603038ac081061484c0666020518061b03810200d62980c0e0408035962130181c081061480c0407020698060203810e20d614a5406021581182700018080e0460004c04070304942644018280e0461f94c060210811826036701c08106
  | 6, 2, 7 => 0x4a80c0e040803587e1301808001460980c0e0b0a041800032881c087952584cb4020381180013018080014509c0806020381187e9501808420460195404070203582603808080e0464780c04040a035800ae01808420454a84c0a020381196613018080e856000fc0a021081152a130189c0e046
  | 6, 2, 8 => 0x980c046b0205192a13038102012601b3804070203580a0203884080d60980e080203811826550101c081260980c04070003585c13018080e8560980ccc040a0418065101010280d65784c06070204182603818080e0460004c06020213956613018080e0660980c7007020d592a130180808196
  | 6, 2, 9 => 0x1484c48380381182653018280e0465580c0e040803587e1301808360461f80c04070583587e1301884081060995006020d8118a8030101c160d6018080e0406c1580602038ac080d609950062102041852030101c080d65880c04070203585c132a009500461704c0602038198260301010284e6
  | 6, 2, 10 => 0x980c500202051800130a8080e0450004c063a0381142603330a03e0460106c0e0409035962130101c081260980c041b02051806020382c280d60980c42040a04180602038101aac61484c06380b0118262c018080e0b609b3804070204980607020401a1a60980c142803811826030101c16306
  | 6, 2, 11 => 0x980c047e0381195c1301808081464a8080e0409035826020382c28126692d806020381192a13019983e0461480c6c071081187e132d0080e0460004c0a02020514066601010280d64a84c060a0381187e130101c16126000fc060a1081142602038ac081261484c06040a0c180013028280e045
  | 6, 2, 12 => 0x18280e2102035852131c0740e0461f80c0421020358060203811220d65984c06020382d8a80301084080d60981404070203589613018082c0460999804040a04982603830080e0462584c4802038118000302050200d50980c0e040810582603012a0081761484c066803811826031880808146
  | 6, 2, 13 => 0x98280e2102049826ab01808081461f84c04210204985c132a01c081060980c0e7002041826036b0080e04601aa00e0408035806510101c420460180842040a0358001302050201250994c0602038f1852030101c420660980c0421020c192a13018080840609940a6030381180607020401a356
  | 6, 2, 14 => 0x18080e0406905826030101c0820609aa00e0408049826030381020c160980842040a04982603050080e0460980e1002038118260702040240d60980c0e04082f580407020481a1a65d0a406360381185c132a009100460980c040702125826030101e0e0460980c04070211589603140080e046
  | 6, 2, 15 => 0x980c140702035826030101c08d561f84c4802038118000202050240d50004c06020b0114260203810244168584c06020381185213018080e85609ac006040a04182603010dc0814601808081418035826030101c164f60004c060a02051426030101e140460980c04070242580638038101a796
  | 6, 3, 0 => 0x980ccc02798118260301010280d609890040702051826033307c080d65704c066603811978030101c080d60980c040702431826030101028356019a004070203585c540101c080d60980c0e04198418260303810201761f84c06020b01182654018082c0461704c06040a04180013018080e635
  | 6, 3, 1 => 0x1484dde030381182602039c0081261f80c0e21020418268f0181c08356012a00e0409035852030101c420b60980d24020382d97213018080e0b66904c06021581182650018080e0461704c06020397d896130181c081061c07404070203582603288080e0461704c58020381185c1301808ca046
  | 6, 3, 2 => 0x1a04c06040a04187e130e8080e046098080e04093058521312008081460980ca207020d597413019ac0e0465800c04040a035826030101c167960980c0407059c585213018282c0465d04c06022e0118268f0180856046018097c070203582603868080e0461480c70070203587e03140080e046
  | 6, 3, 3 => 0x1484d1e030b011806020f810280d609ae0060202051826036d81c08106018e00e04080358261d0101c08146018080e04198358260301010283b6018080e040b835852030101c084861f80c700210811826050181c081061700c04040a035852131c01c08126098147002038118268f0180816146
  | 6, 3, 4 => 0x980e22020381182710018080e0465c84c06020397d826b2018080e046018080e048783582603020502071609c3806020381182603498080e046098080e04198498262d1600c0e046000a4063603819426034b8080e0460980d2402108119721301808420460980c040702241896030101c080d6
  | 6, 3, 5 => 0x7780c040702035826037f0280e0460980ccc02158118260303810281060280c0407020358680301010280d60980c047e0230587e0203884081261f84c0602440118060203811540d60980ccc07020d582623018080e04614a54060202051896130101c081261f84c060702041806020d81c160d6
  | 6, 3, 6 => 0x1484c486603811826030101c091360980c040c038118681301010281260004c062b020414260333008161460980c143803811806022501c080d60004c440203811426030101dd60461480c04cf03811826030101c0898601809b607020358060203c48080d614a551e0303811826034b80856046
  | 6, 3, 7 => 0x980c0e0b08035826030106c081a6018080e0b0686982603788080e0465580c04070583587e1301808420b60995006021082da2a13018080e0461f80c04070203582714018080e0460004c060b0a04145213019982c04609809b60702049852130181028106018080814069e58700203810240d6
  | 6, 3, 8 => 0x4c0602038f94265401808084860000c042b0203540651038101a7960980d3e07020818260381808081461480ccc28038118265429808081460980c040775011826ce370080e0461484c06020601180029018d80e0b5018080e040a035806cc0101c080d6019980e1f020358268f018080e006
  | 6, 3, 9 => 0xa406550381142603038f0081060000c040b0a0355741301808560460980c0407059058520301010280d68c04c060203811826050101c084968b84c06020381182716018080e046018080e040689585295019980e0461f84c0602038f9826030381020f860980c7002038f187e130180808486
  | 6, 3, 10 => 0x4c06023f011400130102c281251484c04040a04982653018082c0466904c0627038118528f0181c080d6098e004070211d80602108101a1a62584c0602038198260303811f81061f80c140210811826030102c28306098141402038118260303810211960004c042b02049426031d0080e046
  | 6, 3, 11 => 0x1484c06022e01187e8f0180842046018080e21021c58268f028080e046098080e0b0903592a13120080e0462584c064a0381182603330080e006019980e04069e5852032881c080d65d04cba0203811826150101c083560004c0407021254060202050200d60980c0407023e985c132a0080e0b6
  | 6, 3, 12 => 0x980c04070781185c1301808560460980e3602038119a4132a0080e0461f84c06070004185213018080e0f60980c9a0702041806028d01c080d60004c06070004140602038f0080d60980c0421021059a8030101c080d60995006026781195c13018082c046018080e047c03592a13018082c046
  | 6, 3, 13 => 0x980c04040a32d826030101c163361704ca80210811826030141c08146018080f1d02035826030101c161761484c06280381180602038101b1c61704c06020585182602038f00812601808361f020359722c018080e046019440e04080358265301808781460980c1407021158060203811f80d6
  | 6, 3, 14 => 0x980ccc1f02081826030101c0920614ad80602038118260367009e60468f84c060203811852030101c420462584c06020382d95c95018080e0460980c140202051852033301c080d60980c0407021e98260203811f81261f84c06020381985cab0101c080d68f04c06020381182654018080e066
  | 6, 3, 15 => 0x1f80ccc0210811826031401c081061484ccc070204987e030101c000d609814cc0203811826030d81c0810609a3c060a0381180013018282c0450980c052103811806020d81c081a66904c06020205185213018d8081460000c040700035574032a8080e04601808081406905826030101028206
  | 6, 4, 0 => 0x1f84c0407000498260301084081761484c060203051826030105808356019440407380118003f01884081050981406020382d8260302050661066f00c0407020358060238010280d60004c040700049400130281c08105098900407020d58066603810200d609bc806020b011800131200808145
  | 6, 4, 1 => 0x26ef018080e0b601808d60702035826240101c080d6
  | 7, 0, 0 => 0xfc26030101c16c291f84c060203811c00132a00c040705b2c47e13018080e0470004c0602038ac08c2909950060203811c00290980c040702300006020d81c080d60014c0602038101ac005884c06020381182603288080e0406ba5426030101c420470004c06ce0101c08c00098140407108118268f01809500702384d1e030101c080d7
  | 7, 0, 1 => 0x2ac0602038101ac13018e004070232dc260333009500702380026030501c42046000fc26030108408c0009950060210811826030101c0814083800001301810281050980ccc02038101ae004a84c040702049974950980c04070238fc26030101c081070004c06660101028c004a80c04070203580013018080e0b0a30a426030101c08147
  | 7, 0, 2 => 0x4c0602039c008c000180950070203580000098080814092a5426030101c3e0470004c06020205060c3f0980c040702105c000001808081406a80026030101c084161725426030101c08e13018080e2102035c26b401809500702380026035401c081060004c06021081028c00000a4063603811400130181c081006b0000602038101a1a6
  | 7, 0, 3 => 0x1704c0602038101ae000980c041f0205180013018e00e0408304ca8030101c081770004c06020381066c000980c04070205d8002e0980c04040a304c06661c0080e0470004d60030101028c001484c06380381180013012a00e0409300026030101c08c160004c701d0101c08c00098080e040903580013019a004070230005c132a0080e046
  | 7, 0, 4 => 0x14a5426030101c08e0009bbc060203811962950980c04070238002605018080e046000d026030101028c000980c0407022a9852132980c040702384c06380101c420470980c04360381028e13018080e1f02035c5c130180950070238007e030101c420460980c04070205066e4b1f84c060203811c7e13018086c070238009613018080e046
  | 7, 0, 5 => 0x1704c060203a2008e3f0980c040702051c2654018080e040a380026030101c081460004c06660387c08c13018080e04069e5c7e132a00c04070238007e13018080e0464a84c06020381020e00098e004070204997413018e004070238fc2603011280e0470004c06026d81c08c950980c040715811c26ef2a00c040702380006380101c080d6
  | 7, 0, 6 => 0x4c060203811f0c1301828040710811c00130180808140830a42603012a00e0475884c06025401c08e290980c04070b011c002909a3c060702300026030101c160d60980d9c025401c08e290980c040702035c5213018080e041ab84c06660101c082071704c06380101c08e000004c060205851400290980c04040a300000130180856045
  | 7, 0, 7 => 0x1484c06380101c08e1301b38700203811c0013019980e0408300006510101c080d64a84c06021b01c08e001f84c0602038018008f018080e0406b04c06382a8080e047000a426033301c08c134780c040710811d2a13018080e0460b80026030101c08fc60980c04a80381020e000980c04071e011826031c0080ef302384c060203810200d7
  | 7, 0, 8 => 0x1fa5426030101c08e000000c0e040803552a132a00c04070238015c13018080e046000007e030108408a000980c04040a0cd82653018080e040a38000013028080e0450000ccc02038101ac3f0994c060203811c0013018a004070233485c13018080e0470004c06020d81c08c000980c0e2102041826030101ce00406b84c06660101c42047
  | 7, 0, 9 => 0x26030101028a000004c06660f81142653018080e047c38b82603330080e0470000026030501c08a00098080e210204980013018080e040d300026ab018080e046002542603010ac08c13018086ca803811c00030101c420406b000001303810201250980c0436038101ae950980c040702051c0013330080e040930002603010d808146
  | 7, 0, 10 => 0x4d1e030101c16c001484c06020b0118002909890040702304c060203810280d71f84c06025401c08e132a00c04a803811c5c13018080e210238fc26030101c080d70004c06020385808c132a00c040702035c0013018080e0406b00026030101c08356000fc26030101028c001704c060702041800132a00c04040a3000000203810240d5
  | 7, 0, 11 => 0x26030382c20a132a00c700203811c00290980c0e040830000602038101a7960004c06660101c16c290980ccc0203811c260367198040702380026030101d10046598b826030101c08e950980c046b03811c00130180878040a30005295018080e0460004c060702040e2c00018080e1f02035800135c00c04070230005c030101c080d6
  | 7, 0, 12 => 0xa426020381024c000994c060202051974290980c0407023ae45c13018080e0470004c06020381090c13018080e2102041c0000018080e0b06a80052030101c080d60004c069f0101c08c0009950a6020381180013018080e1802300026030101c420b61704c0602038109ee290980c040710811c26031c0080e040a38fc26031c0080e047
  | 7, 0, 13 => 0x4c06020381040c135580c040702035c001301828040702300026030101c3e0b609ae0a6030101c08e000980c04070232d8002e0980c040705b0b85213018080e0470004c06026781c08c950980c040702035d66290980c04070238012a1301808081460980c041b038101ae132980c040702035c00030101c081006b00000130101c16125
  | 7, 0, 14 => 0x980c04a8038101ae13018086c0710811c00130180950040a30002603010843e04609a3c06020381028e000980ca202038118001301808081406b0005213018080e0660004ca803012a008c00018080e700203587e134780c040702392c2603330080e0470000026030105808a006904c060203811800290980c6c0702304c0602038101a1a7
  | 7, 0, 15 => 0x4c06070205020c135a150060203811c00135a00c04070230007e130181c08106000a426030101c16c000995006070204182603330080e040a380000130181c081050981406020388408e3f0980ccc0203811c26540199804070238002603330080e0460000c0436038101ac132980c04070c011c00130181c081055304dde03330080e047
  | 7, 1, 0 => 0x980c04070205060e001f84c040702049800030101c081406b0017413018080e0460995058030101c08e13018e0040702035c00131600c04070230007e030101c080d6001500602038101ac000000c04070203540013018e004040a300026030101c161061f84c06020388408e132a00c040710811c00135b00c040702300026030101c42046
  | 7, 1, 1 => 0x4c06021b01c16c001a04c06020381180013018080ef302300026030101c084f61704c06020381028e3f0980c04070f811d2a134780c04070238b87e13018080e0476925426030101c08e135c00c700203811c00135800c04070233482653018080e047002cc26030101c08c000980c04f503811800130101c081409300026034f80808146
  | 7, 1, 2 => 0x994c06020388408e004a84c06070204180013019540407023000268f018080814609ad0a6030101c08e950980ccc0203811c00132980c0e0408300026030101c087165c8fc26030101c08eb909950060203811c2603330a0040702380052030101c420460004c06920101c08c4b1484c060203811c26530199804070238017213018080e046
  | 7, 1, 3 => 0x4ca6b6018080e047
  | 8, 0, 0 => 0x980ccc02038118268f018080e0460980c70020381182603012a00e0460980c0407020358001301808081454a84c06020381182653018080e0460980c04070205187e13018080e0460995006020381180013018080e0450980c043603811826030101c081060004c06020382d45213018080e046
  | 8, 0, 1 => 0x980c04070f81185c13018080e0460004c040702049400030101c080d50980c040710811800130181c08105
  | 9, 0, 0 => 0x13018080e045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf88bc3181990030f88bfc001996c36f003fc033c480f8f88a3ce41996006
  | 0, 1 => 0x665fcdf2198fc10001ffffe22ffc7f99a4f27fe680f80665bcff3c4ff07
  | 0, 2 => 0x77400e7e2280c0f003fc1c1dd0f39fffe00003ff00ff0775c318c3b7f07
  | 0, 3 => 0xc8020303e22f0c0c003b0001dd7f3ff88bfffc00070c607747fe7c00f006
  | 0, 4 => 0xcf1200c019960360001ff1bc008000f08bfc07c22ff06f88a00000190f01
  | 0, 5 => 0x77430e3fffff00ff9a03e3e228000f88b80183ff00f8fffe03e3fe68000
  | 0, 6 => 0x71000e33c480000001fc1ffff8f3907740000c2213c9cf7603e01c40038
  | 0, 7 => 0xffffc31be6690c0cf1203e41dd6f3f077430e3fff80f8f00200033ddecfe
  | 0, 8 => 0xf7403fbfff80380065fc1ffe6fff8c80200030008f0000003ce41dd0c30
  | 0, 9 => 0x3fc1dd0038f8efc31bc22ff00ffffc3fb3c480c0077403fc1dd7fff
  | 0, 10 => 0x1fc1c1997f3fcf760003e22ffc6f667fcdbe3bff07cf13fffffdd80f8
  | 0, 11 => 0x665b01b200ec00f003b003e22e0c607743ce3c00f000f88a00033c480c0
  | 0, 12 => 0xf003fc07fe6f0fef88bc01be6690c8f99a03201dd00f90711ffffc00ec00
  | 0, 13 => 0xf7403e7c00fc00fffe00e00007f00cf1200c30008000ff7600033ddec36
  | 0, 14 => 0xc003fc001dd6c3e071003e3fff80f80ffc03fb3c4803830ec00001997fff
  | 0, 15 => 0xf99a0303e22f3cfff9b80dbfe68000f99a4f000007f36000003e3e22f0c7
  | 1, 0 => 0xf003fc043ff00fe0665b0c33c480f90001ff1fe22f3c7f99a4f23e22ff06
  | 1, 1 => 0xff13ffe01996f37f08bfc001996c3f0ffc03f80007f3f06643cc3e22f000
  | 1, 2 => 0xff9b83f80196006ffffb0d8c3b7f06fffe0003fe6f0c6060003e00197fff
  | 1, 3 => 0xcf763fe7c00ff010065fc1fe3bffc730edfc1be2293c10775fffcc227fff
  | 1, 4 => 0xfeee0003e22f0cff88bb003fffec360665b0dc199000007743cc00227f07
  | 1, 5 => 0xffffc01bfff80c0feeffc000006cfef003fffcc22700609980003fbbfcf6
  | 1, 6 => 0xc803b31bd998000f003ff27fbbfff6ffffffe3dddff00fffff3dbdddff39
  | 1, 7 => 0xf667fffffbbffff30edb01bfc4fffff003fce7fffecfeffffff1bfddfffe
  | 1, 8 => 0xcf1203fc1dd6c3ff003c3181dd0000f067fc0738080f000004f240190000
  | 1, 9 => 0xfeee0003ffffcfecf123fe73ddffff30884c07ddd8000f88a03001dd0f00
  | 1, 10 => 0xff9bc003fe6ffff30edc01be22ffffcf7603e7fffff36fffffff80000f01
  | 1, 11 => 0xf603c0dbc00ffc60000001c0000301feefb0d80190f3907740003fffe0c6
  | 1, 12 => 0xf88bcf1ffbbf0c6ffffffd8dbb7c3600000327200f0c6feeffcdbfff8f01
  | 1, 13 => 0xff9bfff8c22000000004c04c220000c803fffcdbb6c36f803ff181996cfe
  | 1, 14 => 0xf88bc3ffffffffece67b3dbffffcf6c803831be22ffc0cf13c3fbffffcfe
  | 1, 15 => 0xc27fffecfe000000e404403090665b3fc00070fe0064000426600c9
  | 2, 0 => 0x775b0dbffff0c60001f3db3dde0c6cf760003e22ec06cf9a03e7d998030
  | 2, 1 => 0x1c31bfddff00ff9bc3e02667ffffffe4c041996f3701100003fc4f0fe
  | 2, 2 => 0xfffe00e7fe6ff00ffffc01bd99f006008800041997cf6cf77b003fbbec36
  | 2, 3 => 0xffffb3dbfff80c9c80203e000000c0cf124fe7e22f0fe30edf01bffffffe
  | 2, 4 => 0xf99bc33c0440009
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaa3c35abb86c76ffe3feb2bb86c76f543fea33c0b5faaaa114b2bb86856
  | 0, 1 => 0xaee1b1da697bad30002d7eaaa8f0d6511e4e27be8f5feaee1b5fb3c00000
  | 0, 2 => 0x1c0006aa8f0d6f543fea15570f29fffd28142af0057555eeb4cc3f4a05
  | 0, 3 => 0x8a02c34aaa8f0d6e543f6a15570f29aaa3d7f8000b0d2555e7ea6aa8f0d6
  | 0, 4 => 0xcf02d7eabb86c760002d7ebd50ffa8f55ffea7d78ffacaaa100104170a01
  | 0, 5 => 0x555c3ca7fffffadffe3fffbff84a04aaa181582af0057ffffffffbe84004
  | 0, 6 => 0xcf0095eb3c0000000000003fff4f2d555c28044079389df5effed1400528
  | 0, 7 => 0xffffeb5d4479281cf02d7ebfff6f7f454034a3bf8fdfee543f6a3bf8fdfe
  | 0, 8 => 0xaa0015bfff4f2d105c2807ff8fffecf02d6a3550bfa8000014a15570e21
  | 0, 9 => 0x1495570f29baffeb5fd78ffacffffffff3c0b0d2001c014d557bffb
  | 0, 10 => 0x101c0806bb86d7eefe12013ff8fffeffe3fffaebf4a05cf02d7ebff8fffe
  | 0, 11 => 0xaee1b1dbbf8fdacf543fea2aa8f0d6555c3ca7d50ffa8ffe3feb33c0b5fa
  | 0, 12 => 0xf543fea3be8f5feaaa3c3594479389511e4e2400700014502d7eb950fda8
  | 0, 13 => 0xa1c014f950fda8fffdbdfd550bfa8cf0091cb550bfa8ffe12813bf86c76
  | 0, 14 => 0xe543f6a3bf86d7e4502d7ebff8fffe0abc015f3c0052830fd2816bb8fdfe
  | 0, 15 => 0x511e4a06aa8f1deefa191dbff84a04511e4e24000b5fa0002d7eaaa8f0d6
  | 1, 0 => 0xf55ffea42a80056aee1b1db3c0b5fa0002c34aaa8f0d6511e4e27ff8fffe
  | 1, 1 => 0xff43ffeabb86c76f55ffea6bb86c760abc015c000052855403ca2aa8f084
  | 1, 2 => 0xefa3d7faab86856fffdb9dcc3f4a05efe12013be8f0d68e02d7e8417bffb
  | 1, 3 => 0xdf5effefd50ffa8001c0006ebffad730fd28144079281001ed7ec407b7fb
  | 1, 4 => 0xffe12812aa8f0d6efe3f6b3bf86c76aee1b1dabb86856555c3ca40070001
  | 1, 5 => 0xfffd2817ffffad7ffe3feb0000b5faf543ffe88284004001c0006bb8fcf6
  | 1, 6 => 0xefe3f7fbff84a04f543fea3ff8fffeffffffffd57ffa9fffffbdfd57ffa9
  | 1, 7 => 0xffe3fffabb8fdfe30fd2817fd0fffaf543fea3fffffffffffffffff8fffe
  | 1, 8 => 0xcf02d7eabbf6c77a003c34bfff4a05f55ffea6380b4f2000246204170a01
  | 1, 9 => 0xaee12013bf8fdfecf02d7ebbf8fdfe101c0807d574a01ffe3fff95570f29
  | 1, 10 => 0xefa3d6b3be8f5fe30fd2817ff8fffecf1ed7efffffffffffffffc0000000
  | 1, 11 => 0xefa3d7fbd50fffa000000004070201aee1b1d84170f29001c0007ffffad7
  | 1, 12 => 0xbabfcb5fff8fad6fffffffebb86c7600000002280b0d2ffe3fffbfff4a05
  | 1, 13 => 0xffe3fff882840040000000040702018a02d7eafbf6e77ffe3fffabb8fdfe
  | 1, 14 => 0xaaa3c35bff8fffeaee3f3dbbf8fcf6aaa3c35bff8fffecf02d7ebfffffff
  | 1, 15 => 0x423bf8fdfe000000014470309aee1b1d8000b5fa001c00040070001
  | 2, 0 => 0xfffdb9dfbf8f8d60002d3cbbf8f8d6df5c2807ff86e76cf1ed7efff8fffe
  | 2, 1 => 0xaaa3c35bff8ffacefa3d7f8007b5fbfffd2816fbf6e77511c0807be8f5fe
  | 2, 2 => 0xfffd2817ff8ffacffffeb5fff8fad6001c0006bb8fcf6efe3f6b3ff86e76
  | 2, 3 => 0xfffffbdffff4a058a02d7e8000b0d2cf02d7eaaa8f5fe20e12013fffffff
  | 2, 4 => 0xaabfc35c0070001
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 290 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 290 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 290 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 290 then wireAt i else 0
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
  | 4 => 8
  | 5 => 682
  | 6 => 1657
  | 7 => 422
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1c757eaec3b9841cbf2de12962b53fe56e6424d5038272225d675151428c8f5
  | 5, 0 => 0x1808423417c851ae179babe6174b5abb15d79eb115c22fc315a702ab153c82cc15079fb514fc7d8914979c6113c8551e13808cd9137fdc2e12cc991c12c9100612c480761270b44312391d8111fb318c11ca533511a0cde80fbf616f0f8615460f7c45810f6bdd990e6eda8d0e6e8f2e0e44e3c10e10540d0d23b8f40cf7a48f0c5468450c4fb3330b151dae0ae59d170ab94ae50a78a5e60a592c580a2da88a0a0b8bf109c9b8c2092c71850908f5ef0905854f08e830bb0858ec780761777106d7d66a064eeaf80649603606318c7c0485674b04142d780403468f03dc5a2a0322a40f031a2e0702c265e30243d8e001904af2018ac59f010ba62f009d4d46
  | 5, 1 => 0x2ce7d13d2aba5d832a864bbf2a4d83c529dfaa0829db428f297d07f82948289428cf914b28bcc5ee28ba3aa6286928d42837be2a27d8e95b27a6843227203f0d2709e2bc26adfc5e2664b79a259d7a83254f893724f0433624bce6ef2464c6162437fe93241e11c7235f0355230353b72200018021dea97921c1ee4a21a7b5c1215843ac213eb13d205e9de0205be9de200c855d1ff963121fe89e501fdd699f1fb218311fb049381f9c9feb1f3ef5151f1870201e95f39e1e8492181dfd293d1df193591de2369e1cf0b1851ca852df1c82e6021c1b9f081be9cacb1a59639319fcdcbd19a50bc1193edb1c19105f3718dd5d5318a906a3187298df18684f48
  | 5, 2 => 0x42c4c11241b3bf16416f4d92414502d040b64eaa4047e54f3fd6f87f3f97a8c93f6bed2a3eea7a0b3e87fe9e3df3dec13daa33703d5306b23d114a7c3cdf32003c5449e13c449c073c2e994f3c16750c3b9d39803b5cabc43b576e793a6de9a73a6d0c0c3a06bf1f39e087ec38b0729d376910c0375932bd3723fb85371896cc365bc01735e8236e35a2d593353124fa3517535a3504006b34d953fe34c26a73342bc440336e0655333c968032e9df2532c9d8ee327ad51e3201f2cb31d40abc317acda031448c8430bef30b30b74f40309806d5305f90ca305146322f34e41c2ed820f52eb85db72eb5d9502e6e6c192e02f6ed2dd6a0292dbc04cf2d407629
  | 5, 3 => 0x5dfcd5755cbd8ade5c5f2f3b5c59b22a5ba028a85b17134b5a2e059159ba30df59648c8c58e3602158c3ce4b5812880557baf84757af726357a28864568f45b055ab7e5054e1d12954cb2bcd54acc17f545a678254070b6753a9c0b2537a47575370800f528e2f2e525e40695227fd2151a5e67b515d792f50de7b3d5081dffb500522014fa0dd334f71ad454e39b15f4df739204d16e6d14d072c984ceebcb54ce84d9f4cc821884c77f4794c07c07d4bd79c3a49d0ace4492b551948fd445148eba79f4895639c48383e5747e9818947c3799b47614a9e46ef822246670f3746649a03462aaf8e4617139e447e462243e32363436848854360c3c24306094c
  | 5, 4 => 0x72723db87238dd1871bf46ed717937c17167d63b7063a8ee705050236f7857dc6f4004196e3070276dbc5f2e6d20bcd16ce020e06c7e17916bf9ffc06b8a91126b6a5fa76b3fdad06acb8a7f6a058d566985b7716977cb9d68f3745068c3edda68bae2d4687533d3681f4e73681ed5416813567f6749f933670c169866f26f4966eaf36d66b5c0bc66867d1f665f90e965a192e7658660476516f19965028c0a64fd73c564d7eba8639e2a3d63297b3d630d7b41629592db62924457628ad0ef62633e126254638a620a790461b714b9618c4f146167ce9f60d4331460435e785fd3acd05fb266ab5f5204915f40a30b5f1391835eb5baec5e918ebb5e5347c0
  | 5, 5 => 0x8b5f865b8b1444ae8aabc59c8a92b5e189b2845289acefa788dda17a88bf6d9087fa92dd87b16a9c87a5facc8759731086d3249186c75fb386bcc2c785730f0a8505bbe2849d25588469d8a68463ee5683e7f2fb83d52f2883ad2b2a839911aa82a3fb3c82682dc98252628f819ed1158103f64280fe78ee80b4b8cb8095a06f805e46807f9836f87edabce57e7b85237de47e2e7c9a5b7b7c2d03707c1ba1ea7bde9db27b86ccb67b8175237b1b024d7a4fa6107a4813b179e7546979aaad7779284dd6780dce5077fefb5e75ed35ed758b2fa4756cceea7520501c74f71dd674bf80bf74b0f5b873b6f093737b817f7373b4f072ff5f7472d4dfc872be03be
  | 5, 6 => 0xa4d271eda4af8efea45bded3a458218ca4307046a42db614a3ae2370a2b2fb03a1fbb591a19955e3a16f099aa1024a77a0ca8db1a067aa5aa05b3eeaa034daa69f88e5649eaf756d9e3c087f9deca3919ddef5219d96d0bc9cc5f8c49c4597fa9c2757e19bcf86e59b4dea5b9ade7bad9a9a180b9a616aee99b45324999de48b9971080598fa57c198f3227398d8411b98d59dd9976ae5dc9684143895fa992595d3acef95a7733b959de21c94e72a1794de24bb94c31c5a949f254b9430efeb93b5cbb1939f7f28928514f292044e6e90fbde09908cc9bc8f8d94698f4f16de8f0087758d6f7cd88cc3cc0f8c8352068c322c8f8c0fe4ea8bb319d68b9ed12c
  | 5, 7 => 0xbb2735dcbb0fa823b9af7d0fb99cb93cb931771eb9133d5eb8e33a68b7eb53d6b79561c3b7323898b7009656b6cdf97db67f5306b66f5931b637321ab5e97d07b5a55f38b546aff8b5393358b4eedefcb4e58fd4b4a125f2b3cba17db3be154ab3bba26eb278e0fbb22f9790b1ef0574b1e904ddb0e2b5a9afff11a5aff5503bafbf0cf3afa32b64af424680aed29235acdec981acbc66dcac792d84ac790270ac47d0afab52b9b8ab1b7609ab0c0137aafae8bcaa85cc87aa41c864aa3fc014aa076bd7a9ca5acfa9a53a90a93b3f04a92c756aa9100b4ea8ab43dca859e0b9a839c7cca835d8cba78309fca73bea18a67a8be9a5d95fb3a541848ca50b4144
  | 5, 8 => 0xd6ac259ed650f64ad640381dd62f346ed5506f78d4683e24d44b8ec2d43cfaead30c442bd2ba3660d21456d5d20cff13d199ed5dd12f6d7ed1104c56d06be71bd049a55ccfbcf72ecf1dd7e7cec1e1d5ce3a191ace2b8dcbce12bb3dcdfbd4d2cd6fe86cccb95bc8cc1b974ecb42d52ccb1cda7dcac20661caa5aecfc9f92c02c9a33147c983f933c97b7e83c8f6e484c8be64e1c881c6b6c81ce2a1c71cc743c669b8a8c60295d3c5c4c33dc5ac41f6c5a03213c59f0ba7c558eadfc54f354fc4a403eec3c8bcdfc3baa514c391ce9fc1646edbc0b3feb9bfe13c53bdf9a2aabca2d123bc9aaea5bc4b0027bc37c666bc142362bc0fd264bb9bf1d4bb8351b9
  | 5, 9 => 0xf0c04a2ff049eeabf0301a86ef43b86fef0a9c04eea21733ee1f194fed7e4b88ed3bc9a3ed34d596ed24a43becba905dec0ecaabec0735e8ebe18f8beb600b8deb58558fea6f1e51ea1a61d8e9ca3acce9239915e8c0f705e8b4e35ce8949147e8653708e842d56ee7b28040e7b08ef1e742f407e6a41444e6967952e6567d62e5f4fc25e56ab578e49a1c49e48fecc0e43552a9e4342384e3531b91e2c70b6fe2510f80e222df2de14790c3e0e3001de0a52ebde06f6ee1de42ca7ede0ec465dd20af20dce368d4dc5cfbb9dc55daffdc33a778dbd943d4dbc05bead9a45385d98186fad91ec9b8d8dc27e2d8af5b0ad81b3b5fd7b687ecd79864f8d743f161
  | 5, 10 => 0xff9e9075ff3065b5feaa4e2cfe619d83fdbc2385fd237d68fca003c5fc96f5bffc23210dfc17485afbf96681fb3efe96fa7c18d7fa7b7833fa6b8e02fa405a4cf9ca0445f97f8fe6f95958b3f863f58ef734f45df6acffcdf6a58dfaf6955b3af62f5e44f602c0ebf5ee95caf5a6d129f549e641f5247a5cf4a9f5c1f4901f81f47c9a06f427e2f6f3cb6dcaf336fe24f2dfa783f2ab1667f210bb7ef1f4895ff0ff3c50f0c267bd
  | 6, 0 => 0xaba589b0aa458a50aa1e3370a325a5e0a11b0e40a00bb0f09e86dfb09dfeacd09cc2b73097b2278092d16930923517c08fca0ad08ecc81e08d19b06088e2722082d3bb007baffa207a9ba6307a4266d06e1bf7806b133cb06a6168f06a01d97062f2ed10628cfec05e5b50005c2e5b8058fe465057104a105616d1d056137be053fdb7b05361b0c0514ee4f0514dc93050d3e6804e60a0004407216043f57a20435f96404113605038afbb30352024a02ef017b02ccca40029534ea028140a0025a0a1d023cffdf01d958e901b7983601675cc801487c4000e903b900e448e400cb9b6a008d2738007e1eec0072984b007238fe005880d6004573bc0029f61a
  | 6, 1 => 0x128872da12483c3f12423cfb123608d9122d94791210df1811eb88c611d7113011ba513a11a9671711a0cde811978d8411958b27117b9b0a115fceec115886ef1153ddcf114bc4d2113826011120911c1111d7a3110ad0fb1101e1dc1100b5f310c838451047ecf11023b56e1015036d101459470ff7f6d70f9401e00f7c6e260f73c17c0f2a314a0ef839870ef71fbd0ecf7e430ea237130e9f36a90e28fd9a0dee37fb0de52aac0dbb5ba00d955a9e0d8a78630cfd36fe0cf59a650cb8ef060ca0a5620c70a7320c6b07590c678d7c0c6266cb0c1405810c0820c50bf0396e0bdc0e820bc6a9960bb393cd0b474f6c0b432dcd0b31ea9b0b2c56a00aec0c21
  | 6, 2 => 0x1bcc283c1bb76bd81b8dc8a21b6caeea1b6569cf1b0c39401ae6a9b31a74ad3d1a6a4a2b1a5847001a4d739c1a36cae11a2ad37719f3ba1e19d207ad19a24083196f1ee6196b3a75195302581911f12c191063d419011bfc18eeca4e18dd5d5318c750c71882748e187af59c186912ff184a1d881849264d1829c0f0180f97731801c438178ca3f4176af61b173d961e171b592b1700d792165fe773163342c9161cc1431603506514f99a1c14ef6d5d14e255c614de6d0414bc681a14abc5461489883e145aa1f014313dd81411d724140214ae13e581fa13c03a6813bdfd7813aa43b213a093cd138566b5137fdc2e1377275b130e81c812f3181e12e1a015
  | 6, 3 => 0x249a15122445cec324424416241e75d023edfdc723e9c98723e4002023cd8407237b1c76234f23852312c33d2301f35422d7a0e922bc7a4a2278b91d2264a94e224a02d2223807c6221b0c0221e5d39421de4b0821cebffc21ba23132185dc322168edd521074a2320a889ee209b4ff62091f630207423b8204879842034cc34200b068d20062a6e1facb8561f9f0b141f7033c91f612e861f57c60f1f35f3c21f17085a1eeef0571edc98511e8492181e7b22251e2cc11c1e1b95bf1e0a5f821dc24d771da25f031d96f10c1d6753d01d3667181d2777031d27567b1d244a2a1cd0dba81c66ecb51c4bbf9d1c353e581c2c9dca1c139a9b1bf470101bd883b6
  | 6, 4 => 0x2eea24e32ece6e812ea931d62e9caf902e8e04be2e1249642df243902ddfeca12db5bf032d8b6c982d08502e2cdeb0ac2cdde00d2cced7b12ca97c632ca0dbd52c999f432c88d5ba2c66de412c62f80d2c5399fb2c478f282c304d382c06f89e2bf6e8582bcb2ae22b7c8cba2b4d31872b13ed9b2afe25bd2adf57cb2ad312412a9948692a7baee52a14fa352a0b91be29ea8bf929ce8d8629c39fc32988f4a62976bc8a29018ea228fe883828cdfb6928b930c128a287f52846b1d628436f922842b05127ff330127f65526279f0646276eb483274709eb274217082702391726e19bf926cd203e255da87e252878ec251e7d0d251cb63825157a382512194c
  | 6, 5 => 0x3763c8813752c90a374878f837397a4e3710fa3336c63be936b25e0b36b08dcd3654b14c3645a90036305869362be7c5362219d2361d64f6361783c235f894c035f1639735ad773a359b38fa3593237a3585e6253544dd9d351e7a0c3517535a3502a11b34fc63d234d0ccde34cad06c34a85e03349e05c7348c76163444f9083434db8e33ec86d533d6bde4338ab3903357a48633214405331e190f331424d132f67c0032ea8ff432acd744327bce6b32731c7c32510655323d745e31f4d5ad30e710b830d6ffe230d0d0f830c3fcb930b5a7a73084cbab30748fec30730705305d61bf3050d727304f465f3042cb2d303c473e2fb357da2f64f1df2f305861
  | 6, 6 => 0x40f974af40e66bfd40bfe0d840a1732b402fec6d401bafd94000f4103fb293e63f84ea353f6c4c723f5f6e2a3f4a0a253f42ac8c3f155dd73eeadb903ed68a613ecc5f133eaf64b33e8750fd3e72efb63e6f38e83e26948b3e1de0663dedca803dd50fb43da13f273d6ff7753d6e2c573d3a40dc3d0ebc513cf201d13c699caa3c5b1d4e3c08d0233bfd31913bf267513ba6b5dd3b71d4df3b6bce423b6818073b64af123b576e793b502d9f3b388eb53b28c1d23b26d2b43af491993ae9ce7c3aad94143aa47c063a3f46a13a1ad8d539e670d739e4241039b86827398708a7395144c7393b917b3904469838f6a341385e37063847be1037f21e4437ebb3b6
  | 6, 7 => 0x4b0a01de4aeed4c64abc2d084aa1b13d4a9c29114a9b806b4a4ec00f4a448f5a4a37336b4a268fcc4a24966349bc95e449b63bc4498a56104986315f4970cc8e49640bbe4921f1e148f62b1e48b2612948836b2b4872c2944865cb56483786244832244b47fd92ed47670e85470ab2f146b0fd4046afff2546a41d8946a26d3046824c8346671f6b4617139e460f770545dc8d8145d2da7a4599c0a74590cb5a456d39394511461f450c8b4a44f6190744f15e32449ba07f449a3c864498653e448fcf0a446db6224452890a43aa6ef04391b9cc438880b2437630b443592729430718c442fc5ada42d8c28742c4c1124277320a424fa5db420694b9412ea93e
  | 6, 8 => 0x562f31165625c89f55bdcd8d55bb59ff55abc88355a2a07555818e655580c955556ff8b755659c3d552b9e1a5528f859551e5568550dcb4154fcb94b54be25a15483fc3e5460e8b7545da6735443881a53f57993538c3adb537675045355dc6e52ca797952af4c61529ced27529ada14523f566b521497e251e2937551d2f40b5188f9895142afcd5125796450fc70ea50d3c35450ae33c75097bce75084d2bb4ff25d8b4f9553574f788b664f64fde54f45f8dd4f1728b04f0665304eb8e0a84e3499d14d868cf94d78c9c54d6c54754cef03354ce84d9f4cd37d7e4cb46cdf4ca6f20b4c7768a74c4f03154c4079e34c10287e4bfc22cd4ba6bac14b9b7861
  | 6, 9 => 0x5ecbf8cd5ec168625eb1f9355e81c4ba5e5e49815e428a875e39395d5e0f9ac35e09a81d5def90a85dee83095ddc3dc15dbd96515dab79635d97614c5d854b205d83e51d5d7c34345d747a785d498c765d07e83c5cbe457c5cb65ad25c737ccb5c625a425c54592b5c32f7ab5c2ffecf5c105ab65c0581cd5be879b25be4493d5ba028a85b9368795b8fce7e5b5b18b55b38b71b5b16d7eb5ae23bcb5ac8c95f5a8cfe865a8c2bac5a49fa625a1b90895929e4ca5916b55258f816ee58c5430658b3d62458771c2f57e5053057b66df357a8c74d578aea2557739fe057733f9357063b5156f48d2756d5f54b56d3635a56c9ebf1566d0687565a867056430671
  | 6, 10 => 0x6935906968e12d1968dc687068c3667268bd3f06684a886f6833f4b1682cfb8867d2b18067c775f56768cb3267542b2d6741099567341cf767219c7066f6b30566c4266566c37efb66ac3273664ca8b2664153766629bd616624a9d365fe5af1657ecc5b652319566467c4b1643bcb12641f28df63f7f19063e11bc6637f092463788b3d634917dd634254ed633ac85a632b311462d82a1362915d78625fb249624a8f4a61d226a76199633c6190f0196174691e6173da80615f549861453bf4611226aa60df8e6f60d17c1e604338f9604334d85f9de47a5f8b66bb5f8491825f7a2cb35f63c78a5f4ea8085f347ba65f32d0da5f22c40c5f10b2e15ef83cbe
  | 6, 11 => 0x7449beb87439b3117436c2fc7400abab73cd49bb73a8733e73a54848739c31ca7393cc0273805da673774c1c735d5bff734d0a37733eeb3b733781897334067d7329465972bae6e7721937e571f6c46271e1419571c7fbcb7167d63b715e2f1b7147175070be075c705edff67026a4b66fa309ba6f93bac36f559dba6eef96c16ed965846ebbc7d96eb6c8926e8eef096e5f70c66dfce96c6ddefcc36d5cecc86d2b11b26cf46a376cee0d7a6cd9f4b06c9f4dde6c8bb5206c84a0df6c512b576bf371d96bf35fce6bca2ef06baceb596b8547cd6b7e1d866b4bdbc06b2d61ab6b15673a6a6fe8176a51b0296a11d46469c77762698be1a869762b506951cd95
  | 6, 12 => 0x7cffed187ce858337ce24c877ccd03947cbd87727cb1d1a97c8fff5c7c382e607c1ba1ea7bbfbdee7baff10b7b86ccb67b67ecf27b506fd77b3b659d7b34c34d7b0c15be7b03a3597aed0da57ad601e67a9d1ebb7a4ed0b27a2360f27a134c4a79a3825f796b07bf794e7baa78cea3c0785ab0c47849095777fae6e477d9f84377c0b9cb777d593577398d44773843f97737bd06772912e6770e328a76ccd8397689d415767fc3f97654268e76244b0c7620d9db75e6061675e12d5a75dcd57775cd8f6675b0765075a48cf1759fbe6d758254c2756727aa7540f246753efa3075347fec752a9aed7523b3c675082a0e74bf80bf74b2041f74816d2a747b217c
  | 6, 13 => 0x86dce9bb86cb87f886b8da3f866493f08663bcba8619c52a8602c54d85e0b8c285a5f078857e0638855cdd6b8556609f8535bc4b852c5cd3852a7c4784c5bcaa8463ee5684319e2983ff3c1183d75e8a83c28055839484ba83838a13835da4d3834534f082ed9a3b82582df8823124e48227eb30819f81f9819839db81920a2d8180a3e8817b0ff2816493d98151f4be812df404810252a180a99e7a8075127280538a1c800c196e7ffebd7f7fe6bc2b7faaf1c17f8cc0867f720ac97f5a0d1a7f3856a27ecb957d7e92fcda7e3976697e07ade57e050aab7e01af837df748e37df55b907ddb7ec47d95eb8a7d62a7a17d472ac47d138be97d0848827d00c816
  | 6, 14 => 0x8fb6409a8f8672588f6c6a408f40c2178f400fe18f21860d8ed5ab748ea3d6e38e89fa008e120e2d8e09bda98e083f988dce9b868db76d598d9cd6c78d73380f8d40dfab8d33799a8d08c88f8cfbaf878cf5ae908cdc54a18ccd6cbd8c43c98c8c322c8f8c12e91f8c1199e38bf6bb2a8bead2528be4cc038b84ab8c8b68dee98b2d67068b118aaa8ad2158a8ad0cf538aceb8458a9f60008a408c358a37eba78a343b478a0aa9428a09c7898a01a16c899e0870893cd5f8892a7a668926020a89139c8c88ebe56b88d7bd7a88bf4757889e00d0883135b588036d4d87fe801e87bc143187a2f95b879ddb5387848a61876a569f87659d588752edfc86ff062b
  | 6, 15 => 0x99630dda99454893993dc5af992db4d99901af0398ff27d998fa57c198cbe07998c5d9dc98a08e68983672419813d6c79812195e98028ee197ba486297b7a722972f58b396fac42796f435c096ac916196610f809653a0bb963d6fc2963cda489621ad30960f470396093e8495f0f0f495efd11f95ee77e795dc025b95a07ec5958f6af2955bc982954fc74a95215002951aef4894dd9d5394cbfddb946a4f0c942e04ef93c45f8993b60d1d934b6f3193412b5492e468d1928f04fe928514f2927d8a1892625236925650e19233072791cbeb609185cfda91852a23916c85bd915b0116915af28d9146b2d491356300909c2ce990798cc490118476900a2c4e
  | 6, 16 => 0xa63606d4a58c2fe5a541ae18a5010919a4e1025da4c2fa4ba426fadaa4161404a3e855aea3b4d4b8a3ae2370a3a686d7a37f62bba36816dea314574ea2f61766a2e3e7eca2db35a4a2c38c7fa1c4a38da19aaeeda16c3686a1605e2aa145a79aa13deaa7a11f9084a0ca68329fd7adf39fbbaadf9faef6e69fa3c4da9f74bc289f399f979f1c01d19f115b0f9e723cc89e25bdfa9e105a449e0de6089de6a8149dc57b0a9db35b619d86dd349d69bf6e9d4d8f379d3204329d27d37d9d0d29209cf2ee639ccc3c139cb6d6749cb109e29c888f039bc5e5059b5ae3819b058c7b9abbc7df9a8045109a0c505d99c2fb3c99b1140399a54ddc999ddcd299897723
  | 6, 17 => 0xafc230a5af76c5faaf42f712af2ba10faf21df34aed0c42aae962dd4ae88b300ae1be28dae1b8f93adf71576adaa1e6dad9adac9ad9546d3ad54fc4fac808994ac7aa112ac72cad5ac635487ac5c3717ac579dbdac515e29ac22d016ac0f1778ac054cbfab8006afab6c1705ab518f67ab1cdda1ab044efcaaf71750aa652c20aa51a413aa48883daa3fc014aa0e7879a9c444e4a96e5ee2a91e7c5ba8f9c56ba8e73a75a8db2695a8c52d0da8640d78a848e060a8457943a818c309a8076183a7eccc30a7e5cfe1a7db9f2ca7a8cba9a750faada74d65bfa7402bfda717040ea6f535a7a6ded06ca6b44ec7a69fb408a6953f8ca67bfd7ba65f6e00a64b7abb
  | 6, 18 => 0xbc09ac58bbd0492fbb9bf1d4bb9986d2bb6ad730bb055927bab2167bba5db8c6ba4e1ae6ba4c0f55ba49ea8bba05fa9ab9f448fab9d5aae3b9b29f70b99cb93cb9902437b98aedf5b98a0a69b9844959b942854cb8b5244fb87f2c70b859688eb855fa5fb7f046b8b7b061ddb79df201b744daa7b6b996e1b65ac316b626eda6b625d094b60983fbb5f5b91ab5ee56e3b5b83f51b56b9880b52dd36db4bdf235b43b004eb4218f70b3fe7b55b3b2ece0b3719ddcb36e2cabb317d927b2fcac0fb2fc9bdbb2c03c32b2bbf311b2b25d85b27df39bb228b8a4b1717a88b164e5ecb15f024bb11c7d80b0c610c4b0b497b9b08bcef4b07e66f1b05ee0eeb03e10b0
  | 6, 19 => 0xc3da31d1c3d08adcc3cd08a0c3a8371ac31f4212c31a444ac303226bc2fb9e81c2ee6deac2d8aacbc2bf8b37c29dbc62c245eb66c2125477c1f89051c1d923f7c1c05db1c1b25c66c19245efc18152fbc16fcc02c115a69ac0dab955c0d914bec085ecb8c0734fb0c0492408c02b3da5c00d3a8bc00b4f31c004a3c2bfeb6912bfe19f1cbfcbdb66bfa500d9bf9efc0abf677cd8bf22d41bbf0f354abefa22f3beecd4c9beb3f465bea00671be7e781cbe5d603ebe3b731fbde62241bdcf9cdcbdcaf761bd9dcd88bd91fd8ebd880497bd42e0e6bd226240bd0703b0bcde0249bcbc36e3bcaa8a54bca4ed06bc4d537ebc24632fbc15134cbc0fc686bc0e180a
  | 6, 20 => 0xcce4d2c8cca5d843cc7dea63cc7481eccc2d8388cc261967cc10829bcbfdeb76cbd8d633cbd69ce5cb8cd648cb56f506cb3a010bcb36eb97caafa204caac5fc0caa5aecfcaa3edaaca88d0a5ca851d4cca3be544c9cab4bac9c79a87c987905fc981a1adc97314a4c96d1838c93e3c83c917ea96c8f05981c86d1477c8303d1ac824bfbec80ef6cdc80b7e56c7eac2bbc7ea7446c7c2ec79c7b99448c791691ac762af4ec7502f59c733d069c7228b2ac6d7876ac65da3a0c61d720cc6174aa0c5e6a6bcc5e40ca4c5a10eb9c577adecc56d5a1fc55acfaac555a841c53bb67fc53ba72cc4ffdb04c4c485b8c49b647ac46f53dbc444ff07c441733ec4152159
  | 6, 21 => 0xd7a6bacdd7326a7cd714e24cd64335e3d628af5ad6287913d5c7386bd57e704ed5710815d55f4066d552cbaad5199fced4ebf4d8d4af6e71d463e80bd439ec08d42978ffd420e3e7d3d29e6ad39b16e0d37ae575d2ee26d2d2e23556d2cfec73d29fc851d24f51aad24569e3d2187931d21458ffd1f173f3d1b99176d192e7add1577f64d13f8310d104c6bfd0f2b722d0d89fb3d0a61bdcd098c201d08351f3d06145d8d0515167d02aa03acff45cc6cf99e309cf8ec9accf8a4c08cf785167cf73437fcf4d643bcf46d03bcf37c7dfcf028f71cef53eedcec1e1d5cea30211ce46da03ce240600ce180770cdbdb488cd8a7836cd49a348cd342c67cd277767
  | 6, 22 => 0xe03dffe2e030e0aee020d30ae01420bddfe418d6df9c1541df833448df139509def4de06dec8dd2dde9ee2e2de9ad4b5de82adfede64a094de3a8a9ade348b6fde26f9f0de1cd909ddfd62dfdd8fc2e2dd8f6551dd5423e4dd3e05addd38391bdcf4c96cdcea9e1edcbcbfbbdca02742dc5cf630dc4d143edbed0874dbdb78dedbd590bddba12a6cdb97fcc7db8cbbb4db8c6b62db843abedb51547ddb48d195dae8380edacd8ba8da96fceada270f2ed9f8bd70d9f4505dd9df6eb4d996c462d979ea61d975ad84d956cdc0d94700ddd91337d5d8f9ae1fd8ce2a51d8cbd31fd8bda17ad8a89942d865d07ed8537c37d8536ba0d83eaa4fd7d13fa4d7a900cd
  | 6, 23 => 0xeaf55d81ea80ef70e9e52e42e9a8a9b5e9a29daae99dd526e9475e4de919ed6ee8eb3cb1e8d00f99e8457dafe7edacb3e7ea8010e7e5fc7be7cb4b19e7b08ef1e79795afe7661fcbe7032cb4e6d33759e6bd360de6676291e6506356e645f105e6135f1ee608eb82e5e6c969e58f2dd3e5734da4e532ced6e5206a44e4de95fbe4c48b40e4ae2a13e49d433de46f84e7e42db610e41ed0a4e41a4f2ae412e5d9e40c1ef4e3dbdd98e3d856bfe3be9f8ae36264dde35cd0e7e30a93e1e2cf7141e29d8f38e27a0903e25dc2ede25ccc7ce1f7da37e1f3bd62e1f189e4e1e8a0f2e1ccd6d3e190cff6e0fba812e0eb83bbe0dc44c2e0cc0659e0ac1501e06e05bb
  | 6, 24 => 0xf6dc9948f6d951c1f67e0070f5d95b89f5a92930f54eb6f4f503d698f4dfd459f4a9f5c1f47d9263f44f7aa9f444132bf42ca7bff416d68ef3f81f52f3c39fa4f3adac55f39f0860f386ff35f383db48f365579cf354282df34f8eabf322a839f30886dcf2042ac4f2015edef1e63184f1dc9d60f1c9d71cf1c92560f17ac392f14b846ff13bc6f2f105962af09d89fff04d30c4f00f0d44ef4a8f38ef1d5d0deea96a11ee750a47ee519915ee333cbbee305f10ee109c96ee03d179edd05f8fedcc9347ed2f832aed2207d1ed1ee004ed06dab9ecc9bbcdecc3bbaaec945826ec8120f5ec2c25c5ec224d2aec19ac9cebf3463eeb9f4f6aeb8fab93eb8a9380
  | 6, 25 => 0xffc0b616ffbb9eb3ff7a83e6ff72f83bff5de535ff34a24cff034658fed83ef1fea9f41bfe617804fe4d396bfe24fcc1fda9f5a5fda1a749fd9febcffd811e5cfd6ebdc5fd3ca476fd31b98dfce54d30fc8fb34dfc2a3ab4fbcfd930fba1041bfb961419fb8a11d5fb0f75cefac8fe66faaa32e7faa79ad1fa8c0fccfa629f43fa4df55efa4cf9fdfa2bc86ff9a97421f99d597df95958b3f95670f4f93e1e1ff906e46df8c3769ef89533d4f870e739f826bdbbf80b90a3f7e59e44f7d8e8e5f7cc09e0f79a094ef7665bf7f74823d5f734eca4f72fb610f722a093f71d06d6f6f995de
  | 7, 0 => 0x30d6ffe22f9f757d2db05b7e2d183feb2c66de4129af788e29116a51282fd1562823b51a27f7ce2326e19bf92616333a242e517f241a322622bc7a4a21c360112194e8c9212ac2e4208b28801f1124c81db20a241d13697a1bb76bd819898e1c19756bba18e4d82f18c9ab1717e3da9316cbddfb160fcc4615f49f2e15aafbc6158fceae15118c4414f99a1c14de6d0414b23fdf12a80b88115886ef1157e94c0ffda3820f1082c50dff79080ca19b180bf0396e0ba2fd160b101f8209c790d609bd6021097385df084d284806fa6a96069e79f6069c1e6a0639a976060909e405eddccc058fe465058847cc057ad9f9049d523e0345a239030151790144182d
  | 7, 1 => 0x5580c95555659c3d54bf01675494817d53e31fd3539d73c75224739150cb257850ae33c75014fdb04ff25d8b4f66dc0f4d81105f4caa10e14b8a6aaa4b82ce1149ad0c0e49692ff548f8b064489a59ed460f770545dc8d81456c5a9345512d7b443e8d7143aa6ef042be05b7428384d841596a6a40f974af40c3c81340a89afb407063f93fe1c5723f144ed93e98d2273d6e2c573cb8f94d3c78bddf3c4a71d63c08d0233b576e793b388eb53b28c1d23afeaca03aad94143815205b380f406737bdd50337ba67653752c90a37397a4e3645a9003602a4dc35fb084333e95c013321440532dabc3132d8cb4c321432e1316976a1315a125c315275c330dc03ee
  | 7, 2 => 0x7b34c34d7a58c20d7a2ae742794e7baa78fd1a207857196b759fbe6d758254c2756727aa74b7e80b748120a374126c6673774c1c737400997353b39b7234d19e71f6c46271d89de471c84d1a71bd70cc704f9b9e6eef96c16e9aaffb6d6cc8776d13ab906ce534486ccdcd166bf371d96bca2ef06b2fc32c6a9a7a286a6fe81768f4ceb268cf3d3667d2fe1a67219c706631b1d6643bcb12638866ec626ee82d62674b946199633c60e5074d60d0de43604338f95f507eba5ee478fb5c83587a5ba028a85b7628385af420615ad8f3495929e4ca5916ad9958da824558bf552d58a11c4f58808c99583c4bcf58310c38578aea25573077e955d9e04755ae3e4a
  | 7, 3 => 0x9fb6d0a99fa9b1759dabbec89d85706a9d0893a99c7b86cd9befbffb9bc5e5059b6bd24e9adb565a9a099c709929642998f2bb2898cdbe3e983672419812195e97945ce79774e46f964cb5f7963188df9587ce5994d83cf59480ddad93eaa56c92f7893490253ae58f977ff88f6d2d8d8ebfa1028eb098a68e7b60388d9cd6c78d4355498bf6bb2a8bf27ac28bed52b38aafbc5e8a2872cb8a25308789f567b68945e20989202c7387fdaa9c870a39e186db63a786b488f8855cdd6b853d32d184546d54843d23988355181c82168d29819395d98151f4be80538a1c7fec20777fa40e6c7f841ff87ec1478a7df55b907dd631057d062af27c1933297bbf2c26
  | 7, 4 => 0xc5a0ab27c400a038c2e989f0c2ce5cd8c1e0c77ec13068fdbfeb6912bfd1519dbdc60a32bd5bebfebd1a7810bcb27791bcaa8a54bc6664cebb9bf1d4b9e02942b9c6c625b8b5244fb83c4765b79f8e82b784616ab751b9acb7009315b64a85efb623ab40b469ededb37837a0b317d927b2fcac0fb2ce1606b1c4b535b0165ac6aed579faae962dd4ae223ad8adb9fa1cad1d1118ad1c22b5ad01e400ac3f49b5abc90794aba98c89ab6c1705ab087c5aa8d480a0a892be35a86fb020a8640d78a848e060a7be4e76a79e3fb0a6c673b7a67bfd7ba58c2fe5a53a3b43a530e5ada4f920a9a4ddf391a3f167cea3e855aea3a686d7a38c974ea2db35a4a16a22ab
  | 7, 5 => 0xe875cbbfe874b84be8457dafe78a70b2e6bc1dcde6208924e5926511e57737f9e412e5d9e36264dde35cd0e7e34b7d3be34654cee2e6acbbe2354b11e14790c3df1b7ab2df0398c0dee86ba8deaec489de30f886ddfd62dfdd291c64dc8f392ddc466ec9dbe19e49db51547ddb303c9fda56ce15d8de0600d88393c4d8310eedd7c2ee4fd7662388d70574bbd62112c1d5fa3812d4bc95c9d4ab1eebd4683e24d3975d0cd3887c6dd34df61bd344bad9d1e789e0d182b960d0d157b6cfc0bdb8cf924670cf0cd2a7cef53eedced404c9cea5639bcd6708c2cc3fac67cc33711ecb17515ecae5c4f2caa52767c8a932b8c8a5e75ac7228b2ac5bbd83fc5ac41f6
  | 7, 6 => 0xffba396cfcffa936fc9b85adfc1c99c2fbf2f866fb710033fb6b3818fb1f86a4fae0e8cefaa79ad1f75095aff6af1dfef697b794f670dce5f5a92930f4a9f5c1f3adac55f1ebed43f14d5bc6f004eaafefae6121edb8d4bbed387f54eccb0e46ec8120f5ec4c3155ec224d2aec19ac9cebfaccd8eb9f369feb7fc965eaf55d81ea312f18e9f8bff7e99dd526e96d180ee9475e4de8d5bbe9
  | 8, 0 => 0xe2354b11db303c9fd0d157b6a7be4e76a2db35a4578aea2514f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6480440a513008120860902c20c52040501c40a000000160a641020440e2040101c408c531081414071020000e1008219240a913108158a62102000c410509180408d00088121260102a44c0204821924080020040c00420818180a2048018a40b00324816006290200000002000000020001840c00000000000a103
  | 1 => 0x4081c408840388102203102c24c42050101440ac1018811020310200000004600144080000840200649020000610040900408c530081180071020180e20462108408c500881000000018180e205000042068130081000070823140a2040001c20a9101881180031021044020400188200c5038810040510231406204
  | 2 => 0x62908408c430081000030829040a2050800c40ac930081004031028440e205408144090830481424649028008510062014408c4038810a005102204022046200c40ac43148101403102c20c52050801c40ac903881592031029440e20428004408c10288119262102800c01000101c40ac10388100403102304c0204
  | 3 => 0x42080000841400608820008110400014208001044100020082000c01040019220881038814a0071021040620542182408910188158801102a100620460804408c40088110801102000c91052801c40ac030481192641021440e2050301440a800388118807102a40412044000c408c402881502031029040e205
  | 4 => 0x801c408840388150a01102000041056800c408850088159260902800841046499040ad12108158a03102b200620560080408410088110205102b40062050010a20a002004100005082b24852056481440a003144100040882b00022040018220a003204100020882a440e2050018a20a003104110a0710280006104
  | 5 => 0x6480c40800320401a203102800491054800c40ac50088159001102b040e2054801c40a850188158205102a140e2044881c408852108148001102324022046281c40ac80388148205102244022042081c408c502881508011029040620428804408003004140005080040062042801440ac1018815a00510280085104
  | 6 => 0x19020a002104150a051029000e2044200c40ac90388119240902b4402204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3040302010100
  | 5, 0 => 0x131403020813130404090213120a1110030a0f020e0d0c0b0a090807060305
  | 5, 1 => 0x28272605041111260925242322012105201f1e1d1c1a001b1a04191817161615
  | 5, 2 => 0x1363235203433320331302f122e2c2d1a0c0312032301102c142b2a290e0904
  | 5, 3 => 0x3c0a1304040403040a293b0c2c0e1a3a2d340d390c20033837030104282d1203
  | 5, 4 => 0x4645402e1a0344042843221e2d0303424132032003403f02152300113e033d04
  | 5, 5 => 0x3116041e21490338003b09092d0519131c2317040448381804472c38090f2230
  | 5, 6 => 0x2335124e190a4d4138321c01440e1a0104381a4c4b4a092d2f391738032d0303
  | 5, 7 => 0x2b36033f380c52001735013e2c41172d052e511c40340403041d504f39343f0a
  | 5, 8 => 0x210b23042d0303340c0404164006141317320c041e2b041a034005090c532c1c
  | 5, 9 => 0x1e0c06201b15180a250304041b340404042d0455490c2d145440382a3404322a
  | 5, 10 => 0x2b0e51370104221b17010f1b2d57040404010905033240563801041f03030303
  | 5, 11 => 0x2e03592d5b5a114901182d1d033232041a50060103591604182d58331316281e
  | 5, 12 => 0x3305e515d063804045c051136231c04383101192411022425031b412914400c
  | 5, 13 => 0x32d1123041115071a21042d61256007035f37114a0114330303040406263102
  | 5, 14 => 0x65370111033c1d40300431350430131a2d2d1a041c4001410315036401326362
  | 5, 15 => 0x340045d1106071d2134281e1e044e2e230367031a1d18030422016743051666
  | 5, 16 => 0xa03132d032d134a041a6b3e04341a1a036a044319112e692c04003c05681a15
  | 5, 17 => 0x1700c255438026f3450016e1126036d096c3c30090301041d17051a1c04011f
  | 5, 18 => 0x73371125171a021c062a1a31042d20382d03720535713303410432044002382d
  | 5, 19 => 0x91a03313a080428051a000c045967072d2d304904031d032b43032701132a4a
  | 5, 20 => 0x1a26046d0405093827400002052c3603751c34143801080c371f110914045474
  | 5, 21 => 0x1c152d7630321b6e4932
  | 6, 0 => 0x29387d7b1d597c2d38047b7a041a0379301a34042d1a78400c293b2e77340c01
  | 6, 1 => 0x10c1a2d814429382d7f7f037a8080141a7f4901087e7d13037827343836013b
  | 6, 2 => 0x7b34272d2d1e677c21325d8038781d3083050780030403011a82146c40435d29
  | 6, 3 => 0x7c406c8088012738870c1a7a1527417f86041078852d0124105984432923022c
  | 6, 4 => 0x2d341d8029011a6c3827387f8a38807b78382d89047e2d30042929011a80387a
  | 6, 5 => 0x47f0401187f368d01012b2d368c2d047b342c0c2d1e38298b2d2d037f293810
  | 6, 6 => 0x11e298529018d5d2d011a5d042d2b272914037f042d04047b78781604171534
  | 6, 7 => 0x92032413011a34024a3b1a80917f90247b5d5c8d275d018f2b017c218e388200
  | 6, 8 => 0x93361427045d047e2d131a528e0927008d1a89011e038504385d7d2701382d8a
  | 6, 9 => 0x104822d8296291e2976670100609534273401897b03149401046704275d807b
  | 6, 10 => 0x3404047f8a801a802738012d5d0e7b29381a98017d04278d2d7c042d38972962
  | 6, 11 => 0x48038011b013878298d2c9a038f0104108f16290104271a2310012936041099
  | 6, 12 => 0x11a80507f2d007f783802018d27385d1a382d7b8065012d03101a300401042d
  | 6, 13 => 0x270e049c1c383855388a722d045d010101069b8d038978093038783827042d38
  | 6, 14 => 0x30307f5d273801015978407840382904010c0c297b9d04128a382d787f7b1405
  | 6, 15 => 0x8088d2d38385d7f03787e361a146c298a7b04016812138515806c7c29041a6c
  | 6, 16 => 0x387e78a37f0138a2011fa11a1a032d0400a0011a9f38780014342b9e2380802d
  | 6, 17 => 0x367e15a02d158a7f277f23244a240104017e2b23a02938201e1e8a7703053604
  | 6, 18 => 0x387f8aa5278f7b278b1a8a85382d2ba47e5d271a7b8e291a01400914011a2901
  | 6, 19 => 0x3801048d86045d8d22147f2704047b97037b387e03297d055d1a7a8780382d00
  | 6, 20 => 0x53838103b11281b5938822d7f017c857b0108018580031a875d007f041a7e1d
  | 6, 21 => 0x270403272d7c8e01801a6f017e03387f290338011a480371016c7a8001010109
  | 6, 22 => 0x7b010478038f43230080341a04781a011a04381015037b805d8d2901381a0e7f
  | 6, 23 => 0x2d01041a27415d1a01297b276c2d780485048d7b7f108d2c8f6b017f01380429
  | 6, 24 => 0x1aa8a77d03017b677f04a6381079292d8a38368038387e1a1a381403388d038e
  | 6, 25 => 0x5d7f02271a8d5d2d273467010101785d1a97781a032b777d0110292ba92d1a34
  | 6, 26 => 0x2c14003838830406297f04972daa0438278010821aa0382d7f3404381804255d
  | 6, 27 => 0x8313ad2d2c8aa5016c041a8d988a797f01177e5d7701ac5d7f3677ab84387878
  | 6, 28 => 0x380304016c1baf145d01361aae4080011b5d7c780c82292b312d166c38277e10
  | 6, 29 => 0x2d7f340404863934800101b0270179278d2338781a7b033729387f01291a042b
  | 6, 30 => 0x7a127e6c047e7d027a2d7f10387c040187292738143804751f7f383402348a27
  | 6, 31 => 0x1a2b294338298001148038115da0b2022d1e3d38b1a58a05058a247d04012d27
  | 6, 32 => 0x78272d8a7d7f01867b787b032d8d80832d801a048f1ab3047c2d2d838804673f
  | 6, 33 => 0x43834801a4104388023292701b5857f1a1a0182387f540436b4345d7f777810
  | 6, 34 => 0x1a1d1a14103538117e802d8080048a6c0127297f2d0401788a5d016c2d382d84
  | 6, 35 => 0x8a17341d41388d01b8b7792359367f01b67c7b8e7c7fb202037e016c3803341a
  | 6, 36 => 0x2d7f2d7fb9383b04182721017c1029291a38a03859382703048d037878038701
  | 6, 37 => 0x4271a1a04047f115d3a0f389817385d0100777f0101381a79000301043bba41
  | 6, 38 => 0x4304017a380385787c8a29022138360429031a7982892d29381a291a7e7b38a1
  | 6, 39 => 0x1a3827971a2703012d8004020101387f382901032d2d1723045d017f45343838
  | 6, 40 => 0x40438771a78825da004386c781a270185491a82bc387c01bb42808d877f1b01
  | 6, 41 => 0x7c04345d8301291a16030401106e5d020101bd14046c04461a5d80142d01237f
  | 6, 42 => 0x38308abe4138107c781a2a618a0104298d7d02745d2701012d0367297a7d5d03
  | 6, 43 => 0x6c10302d8080087d14042d7c04031b0403290404041601041a107b8201230101
  | 6, 44 => 0x788e38041703019c78042727a5142d126727141b1a13132c7f7b017f8f781680
  | 6, 45 => 0x417f1a2104387c83807c1a04048a0338831a1a5d771a5d0414008a04104f10a6
  | 6, 46 => 0x104c0342c2910382d0401795d01b2a17804832904861a5d042d04bf297a1201
  | 6, 47 => 0x8d82292978781a7f41415db27e012727791a7fc10404155d17381a12035d236c
  | 6, 48 => 0x403030204388a02c301b2007b14380429001101111498258d6c1a0134c25d58
  | 6, 49 => 0x4032d8027000182382d80291a04c4030117041704a579016c7900047b388238
  | 6, 50 => 0x87432d8201801a5d01788a38272d38037f03012121295d047a01311b77988389
  | 6, 51 => 0x1a010403c580291a04140203015d1a8227385d030147374078
  | 7, 0 => 0x7c1a383829387f011a2d382d01382d1a385dc63883791a8282381a1a89013838
  | 7, 1 => 0x1a38382d018d1a388d7d38291a047f7e6c3801291a017f2d037f7f2d387d7d7c
  | 7, 2 => 0x8710385d38011a041a38018d101a2d388f2d01018d388710808f01032d381a01
  | 7, 3 => 0x7f7f042d01c6a01a012d016c382d38851a2701c75d2738383829382d7f273838
  | 7, 4 => 0x78011a382d80a0388901387a011ac6a0385d3838381a292983c61a2d1a2d381a
  | 7, 5 => 0x5d783829388d80383827017a7b8d787a7e386c38802980017e6c381a387a1a01
  | 7, 6 => 0x101791a381a018a0177871a1a2d1a03a0041a2d7938291a3801777f7b010182
  | 7, 7 => 0x383810851a01011a278a2d038dc7385d3838a0a08f1a01c77977381a2d1a1a01
  | 7, 8 => 0x12d1a017838788a805d011a83381a80801a015d38388a047a7a8301271a1a80
  | 7, 9 => 0x79387777822d38012d1a1a011a011a2d1a01387b7b1a2dc601891a292980382d
  | 7, 10 => 0x3804018d017f8538031a87827d7c387e6c2d27031a7b82381a011a38386c791a
  | 7, 11 => 0x11a5d8f277f8080385d017d017c381a7f8a8a1a381a01c77d7c01382d1a2d87
  | 7, 12 => 0x383838010403c7012738011a78041085832d8d891a0101271a8d041a78291a85
  | 7, 13 => 0x8901387c8f77
  | 8, 0 => 0x3838381a1a1a38381a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 460 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 460 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1043 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1043 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 305 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 305 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 10 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (13527612106864652416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131926__k11_aux

theorem PEqualNP.Outside.V_meta_131926__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612106864652416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612106864652416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131926__k11_aux.upper, PEqualNP.Outside.V_meta_131926__k11_aux.lower⟩
